/*
 * Dungeon Lead - Autonomous Living 5-Man LFG Ecosystem (Soulcore Stage 2 - #1059 / #1062)
 * Licensed under the GNU General Public License, version 2, or (at your option) any later version.
 */

#include "DungeonAutonomousEcosystem.h"

#include "DungeonLeadActions.h"
#include "DungeonLeadCanary.h"
#include "DungeonLeadConfig.h"
#include "DungeonRouteMgr.h"
#include "DungeonSimPlayer.h"

#if __has_include("../../../mod-playerbots-city-life/src/LifeBotReservation.h")
#include "../../../mod-playerbots-city-life/src/LifeBotReservation.h"
#define DL_HAS_CITY_LIFE_RESERVATIONS 1
#elif __has_include("../../mod-playerbots-city-life/src/LifeBotReservation.h")
#include "../../mod-playerbots-city-life/src/LifeBotReservation.h"
#define DL_HAS_CITY_LIFE_RESERVATIONS 1
#endif

#include "AiFactory.h"
#include "DBCStores.h"
#include "Group.h"
#include "GroupMgr.h"
#include "Item.h"
#include "LFGMgr.h"
#include "Log.h"
#include "Map.h"
#include "ObjectAccessor.h"
#include "Opcodes.h"
#include "Player.h"
#include "PlayerbotAIConfig.h"
#include "Playerbots.h"
#include "Random.h"
#include "RandomPlayerbotMgr.h"
#include "Timer.h"
#include "UpdateTime.h"
#include "WorldPacket.h"
#include "WorldSession.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdio>
#include <ctime>
#include <mutex>
#include <random>
#include <shared_mutex>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace
{
    constexpr uint32 kEcosystemTickMs = 10000;
    constexpr uint32 kEconomyReportMs = 5 * MINUTE * IN_MILLISECONDS;
    constexpr uint32 kOrphanBotDungeonGraceMs = 90 * IN_MILLISECONDS;
    constexpr uint32 kStaleLfgQueueTimeoutMs = 240 * IN_MILLISECONDS;
    constexpr size_t kDiffWindowSize = 256;

    bool IsCityOrPvpReserved(uint32 guidLow)
    {
#ifdef DL_HAS_CITY_LIFE_RESERVATIONS
        return PlayerbotsLife::IsReserved(guidLow);
#else
        (void)guidLow;
        return false;
#endif
    }

    bool GroupHasRealHuman(Group* group)
    {
        if (!group)
            return false;
        for (GroupReference* ref = group->GetFirstMember(); ref; ref = ref->next())
        {
            Player* m = ref->GetSource();
            if (m && (!GET_PLAYERBOT_AI(m) || !DungeonLead::IsBotActor(m)) && !DungeonLead::IsSimulatedPlayer(m))
                return true;
        }
        return false;
    }

    uint32 RoleMaskForRandomBot(Player* bot)
    {
        uint8 const spec = AiFactory::GetPlayerSpecTab(bot);
        switch (bot->getClass())
        {
            case CLASS_DRUID:
                if (spec == 2)
                    return lfg::PLAYER_ROLE_HEALER;
                if (spec == 1 && bot->HasAura(16931))
                    return lfg::PLAYER_ROLE_TANK;
                return lfg::PLAYER_ROLE_DAMAGE;
            case CLASS_PALADIN:
                if (spec == 1)
                    return lfg::PLAYER_ROLE_TANK;
                if (spec == 0)
                    return lfg::PLAYER_ROLE_HEALER;
                return lfg::PLAYER_ROLE_DAMAGE;
            case CLASS_PRIEST:
                return spec != 2 ? lfg::PLAYER_ROLE_HEALER : lfg::PLAYER_ROLE_DAMAGE;
            case CLASS_SHAMAN:
                return spec == 2 ? lfg::PLAYER_ROLE_HEALER : lfg::PLAYER_ROLE_DAMAGE;
            case CLASS_WARRIOR:
                return spec == 2 ? lfg::PLAYER_ROLE_TANK : lfg::PLAYER_ROLE_DAMAGE;
            case CLASS_DEATH_KNIGHT:
                return spec == 0 ? lfg::PLAYER_ROLE_TANK : lfg::PLAYER_ROLE_DAMAGE;
            default:
                return lfg::PLAYER_ROLE_DAMAGE;
        }
    }

    void QueueBotForLfgSet(PlayerbotAI* botAI, Player* bot, std::vector<uint32> const& lfgIds, uint32 roleMask)
    {
        if (!botAI || !bot || !bot->GetSession() || lfgIds.empty())
            return;
        std::string const gs = std::to_string(botAI->GetEquipGearScore(bot));
        uint8 const count = static_cast<uint8>(std::min<size_t>(lfgIds.size(), 16));

        WorldPacket* data = new WorldPacket(CMSG_LFG_JOIN);
        *data << uint32(roleMask);
        *data << bool(false);
        *data << bool(false);
        *data << count;
        for (uint8 i = 0; i < count; ++i)
            *data << uint32(lfgIds[i]);
        *data << uint8(3) << uint8(0) << uint8(0) << uint8(0);
        *data << gs;
        bot->GetSession()->QueuePacket(data);
    }

    void QueueBotLfgTeleportOut(Player* bot)
    {
        if (!bot || !bot->GetSession() || !bot->IsInWorld())
            return;
        bot->ClearUnitState(UNIT_STATE_ALL_STATE);
        WorldPacket* tp = new WorldPacket(CMSG_LFG_TELEPORT);
        *tp << bool(true);
        bot->GetSession()->QueuePacket(tp);

        if (sLFGMgr->GetState(bot->GetGUID()) != lfg::LFG_STATE_NONE)
        {
            WorldPacket* lv = new WorldPacket(CMSG_LFG_LEAVE);
            bot->GetSession()->QueuePacket(lv);
        }
    }

    float ReadLinuxLoad1m()
    {
#if defined(__linux__)
        if (FILE* fp = std::fopen("/proc/loadavg", "r"))
        {
            float load1 = 0.0f;
            int const n = std::fscanf(fp, "%f", &load1);
            std::fclose(fp);
            if (n == 1 && load1 >= 0.0f)
                return load1;
        }
#endif
        return 0.0f;
    }

    // Rolling 256-tick world diff ring buffer (world thread only)
    std::array<uint32, kDiffWindowSize> g_diffRing{};
    size_t g_diffWriteIdx = 0;
    size_t g_diffCount = 0;
    bool g_circuitOpen = false;

    uint32 ComputeP95DiffMs()
    {
        if (g_diffCount == 0)
            return 0;
        std::vector<uint32> copy(g_diffRing.begin(), g_diffRing.begin() + g_diffCount);
        std::sort(copy.begin(), copy.end());
        size_t const idx = std::min(copy.size() - 1, (copy.size() * 95) / 100);
        return copy[idx];
    }

    // Thread-safe set of active autonomous pure-bot 5-man instance IDs (updated on world thread, read on map threads)
    std::mutex g_autoInstMtx;
    std::unordered_set<uint32> g_activeAutoInstances;

    bool IsActiveAutoInstance(uint32 instanceId)
    {
        if (!instanceId)
            return false;
        std::lock_guard<std::mutex> lock(g_autoInstMtx);
        return g_activeAutoInstances.count(instanceId) != 0;
    }

    // Thread-safe economy & guardrail telemetry counters (#1080)
    std::atomic<int64_t> g_winCopper{0};
    std::atomic<uint64_t> g_winItems{0};
    std::atomic<uint32_t> g_winRunsCompleted{0};
    std::atomic<uint32_t> g_winRunsTimedOut{0};
    std::atomic<uint32_t> g_winFifthFilled{0};
    std::atomic<uint32_t> g_winFifthPreemptedByHuman{0};
    std::atomic<uint32_t> g_winRealMatches{0};
    std::atomic<uint32_t> g_winReal4eq1Hits{0};
    std::atomic<uint32_t> g_winOrphanGroupsSwept{0};
    std::atomic<uint32_t> g_winStaleQueuesSwept{0};

    // Thread-safe scheduled post-run exits (scheduled from world or map thread, executed on world thread)
    struct ScheduledGroupExit
    {
        ObjectGuid groupGuid;
        uint32 dueTs = 0;
        bool completed = false;
    };
    std::mutex g_exitMtx;
    std::vector<ScheduledGroupExit> g_scheduledExits;

    // Staggered 5th-member completions (world thread only): keeps genuine 4=1 LFG queues waiting in LFGMgr
    struct PendingFifthCompletion
    {
        ObjectGuid botGuid;
        std::array<ObjectGuid, 4> seededPeers{};
        uint32 lfgId = 0;
        uint32 roleMask = 0;
        uint32 dueTs = 0;
    };
    std::vector<PendingFifthCompletion> g_pendingFifths;

    // Orphan pure-bot dungeon group tracker (world thread only): groupCounter -> firstUnledSeenTs
    std::unordered_map<uint32, uint32> g_orphanGroupSince;
    // Stale LFG queue watchdog (world thread only): botGuidCounter -> firstNonDungeonLfgSeenTs (#1080 Guardrail 4)
    std::unordered_map<uint32, uint32> g_lfgQueuedSince;

    // Real-player LFG wait latency tracker (world thread only): playerGuid -> queueStartTs
    struct RealQueueWatch
    {
        uint32 queuedSinceTs = 0;
        uint32 lastHelperSeedTs = 0;
        bool reportedPop = false;
    };
    std::unordered_map<ObjectGuid, RealQueueWatch> g_realQueueWatches;

    bool IsEligibleSoloLfgBot(Player* bot)
    {
        if (!bot || !bot->IsInWorld() || !bot->IsAlive() || bot->IsBeingTeleported())
            return false;
        if (bot->GetLevel() < 15 || bot->GetGroup() || bot->IsInCombat())
            return false;
        if (bot->InBattleground() || bot->InBattlegroundQueue() || bot->IsDeserter())
            return false;
        if (DungeonLead::InFiveMan(bot))
            return false;
        Map* map = bot->FindMap();
        if (map && map->Instanceable())
            return false;
        if (DungeonLead::IsSimulatedPlayer(bot))
            return false;
        if (!sRandomPlayerbotMgr.IsRandomBot(bot))
            return false;
        if (!bot->GetSession() || !sPlayerbotAIConfig.IsInRandomAccountList(bot->GetSession()->GetAccountId()))
            return false;
        if (IsCityOrPvpReserved(bot->GetGUID().GetCounter()))
            return false;
        if (sLFGMgr->GetState(bot->GetGUID()) != lfg::LFG_STATE_NONE)
            return false;
        PlayerbotAI* ai = GET_PLAYERBOT_AI(bot);
        if (!ai || ai->HasGameClientMaster())
            return false;
        return true;
    }

    enum class DungeonTier : uint8
    {
        Classic = 0,     // Lv 15-58
        Tbc = 1,         // Lv 58-68
        WotlkNormal = 2, // Lv 68-79
        WotlkHeroic = 3, // Lv 80 Heroic
        Count = 4
    };

    DungeonTier ClassifyLfgDungeon(LFGDungeonEntry const* d, DungeonRoute const* route)
    {
        if ((route && route->difficulty > 0) || d->Difficulty > 0 || d->TypeID == lfg::LFG_TYPE_HEROIC)
            return DungeonTier::WotlkHeroic;
        if (d->ExpansionLevel >= 2 || d->MinLevel >= 68)
            return DungeonTier::WotlkNormal;
        if (d->ExpansionLevel == 1 || d->MinLevel >= 58)
            return DungeonTier::Tbc;
        return DungeonTier::Classic;
    }

    void RunScheduledGroupExits(uint32 now)
    {
        std::vector<ScheduledGroupExit> due;
        {
            std::lock_guard<std::mutex> lock(g_exitMtx);
            for (auto it = g_scheduledExits.begin(); it != g_scheduledExits.end();)
            {
                if (now >= it->dueTs || getMSTimeDiff(now, it->dueTs) > 10 * MINUTE * IN_MILLISECONDS)
                {
                    due.push_back(*it);
                    it = g_scheduledExits.erase(it);
                }
                else
                    ++it;
            }
        }

        for (ScheduledGroupExit const& item : due)
        {
            Group* group = sGroupMgr->GetGroupByGUID(item.groupGuid.GetCounter());
            if (!group)
                continue;
            if (GroupHasRealHuman(group))
                continue; // never disband a group a real human joined

            std::vector<Player*> members;
            for (GroupReference* ref = group->GetFirstMember(); ref; ref = ref->next())
                if (Player* m = ref->GetSource())
                    members.push_back(m);

            for (Player* m : members)
                QueueBotLfgTeleportOut(m);

            LOG_INFO("playerbots.dungeonlead",
                     "[DungeonLead][AutoEcosystem] disbanding completed={} pure-bot 5-man group (members={})",
                     item.completed, members.size());
            group->Disband();
        }
    }

    void SweepOrphanBotDungeonGroups(uint32 now)
    {
        std::unordered_set<uint32> seenGroups;
        std::vector<ObjectGuid> toExit;

        for (auto itB = sRandomPlayerbotMgr.GetPlayerBotsBegin(); itB != sRandomPlayerbotMgr.GetPlayerBotsEnd(); ++itB)
        {
            Player* bot = itB->second;
            if (!bot || !bot->IsInWorld() || !DungeonLead::InFiveMan(bot))
                continue;
            Group* group = bot->GetGroup();
            if (!group)
            {
                // Solo random bot stranded inside a 5-man dungeon after group disband -> teleport out
                QueueBotLfgTeleportOut(bot);
                continue;
            }
            uint32 const gCounter = group->GetGUID().GetCounter();
            if (!seenGroups.insert(gCounter).second)
                continue;
            if (GroupHasRealHuman(group))
            {
                g_orphanGroupSince.erase(gCounter);
                continue;
            }

            bool hasActiveLead = false;
            for (GroupReference* ref = group->GetFirstMember(); ref; ref = ref->next())
                if (Player* m = ref->GetSource())
                    if (PlayerbotAI* ai = GET_PLAYERBOT_AI(m))
                        if (DungeonLead::HasSession(ai) || DungeonLead::IsOn(ai))
                        {
                            hasActiveLead = true;
                            break;
                        }

            if (hasActiveLead)
            {
                g_orphanGroupSince.erase(gCounter);
                continue;
            }

            auto [it, inserted] = g_orphanGroupSince.emplace(gCounter, now);
            if (!inserted && getMSTimeDiff(it->second, now) >= kOrphanBotDungeonGraceMs)
            {
                g_orphanGroupSince.erase(it);
                toExit.push_back(group->GetGUID());
            }
        }

        for (auto it = g_orphanGroupSince.begin(); it != g_orphanGroupSince.end();)
        {
            if (!seenGroups.count(it->first))
                it = g_orphanGroupSince.erase(it);
            else
                ++it;
        }

        for (ObjectGuid const& gg : toExit)
        {
            ++g_winOrphanGroupsSwept;
            LOG_INFO("playerbots.dungeonlead",
                     "[DungeonLead][AutoEcosystem][OrphanSweep] sweeping unled pure-bot 5-man group guid={}",
                     gg.GetCounter());
            DungeonLead::ScheduleAutonomousGroupExit(gg, 0, false);
        }

        // Guardrail 4 (#1080): sweep any random bot stuck in non-dungeon LFG queue/rolecheck/proposal >= 240s
        // so PlayerbotAI::AllowActive LFG keep-awake can never pin a stalled bot active indefinitely.
        std::unordered_set<uint32> seenQueuedBots;
        for (auto itB = sRandomPlayerbotMgr.GetPlayerBotsBegin(); itB != sRandomPlayerbotMgr.GetPlayerBotsEnd(); ++itB)
        {
            Player* bot = itB->second;
            if (!bot || !bot->IsInWorld() || !bot->GetSession())
                continue;
            if (!sPlayerbotAIConfig.IsInRandomAccountList(bot->GetSession()->GetAccountId()))
                continue;
            lfg::LfgState const st = sLFGMgr->GetState(bot->GetGUID());
            if (st == lfg::LFG_STATE_NONE || st == lfg::LFG_STATE_DUNGEON || st == lfg::LFG_STATE_FINISHED_DUNGEON)
                continue;
            if (Group* grp = bot->GetGroup(); grp && GroupHasRealHuman(grp))
                continue;

            uint32 const bLow = bot->GetGUID().GetCounter();
            seenQueuedBots.insert(bLow);
            auto [it, ins] = g_lfgQueuedSince.emplace(bLow, now);
            if (!ins && getMSTimeDiff(it->second, now) >= kStaleLfgQueueTimeoutMs)
            {
                g_lfgQueuedSince.erase(it);
                WorldPacket* lv = new WorldPacket(CMSG_LFG_LEAVE);
                bot->GetSession()->QueuePacket(lv);
                ++g_winStaleQueuesSwept;
                LOG_INFO("playerbots.dungeonlead",
                         "[DungeonLead][AutoEcosystem][StaleLFGSweep] cleared stalled LFG state={} for bot={} after {}s",
                         uint32(st), bot->GetName(), kStaleLfgQueueTimeoutMs / IN_MILLISECONDS);
            }
        }
        for (auto it = g_lfgQueuedSince.begin(); it != g_lfgQueuedSince.end();)
        {
            if (!seenQueuedBots.count(it->first))
                it = g_lfgQueuedSince.erase(it);
            else
                ++it;
        }
    }

    void RefreshActiveAutoInstanceSet(std::unordered_map<uint32, uint32>& activeCountByLfg,
                                      std::array<uint32, size_t(DungeonTier::Count)>& activeByTier)
    {
        std::unordered_set<uint32> instSet;
        activeCountByLfg.clear();
        activeByTier.fill(0);

        for (ObjectGuid const& guid : sDungeonRouteMgr.GetActiveSessionGuids())
        {
            Player* bot = ObjectAccessor::FindPlayer(guid);
            if (!bot || !bot->IsInWorld())
                continue;
            DungeonLeadState const& st = sDungeonRouteMgr.State(guid);
            if (st.origin != DungeonLeadSessionOrigin::AutoCanary)
                continue;
            if (uint32 const instId = bot->GetInstanceId())
                instSet.insert(instId);
            if (st.lfgId)
            {
                ++activeCountByLfg[st.lfgId];
                if (LFGDungeonEntry const* d = sLFGDungeonStore.LookupEntry(st.lfgId))
                    ++activeByTier[size_t(ClassifyLfgDungeon(d, sDungeonRouteMgr.GetByLfgId(st.lfgId)))];
            }
        }

        std::lock_guard<std::mutex> lock(g_autoInstMtx);
        g_activeAutoInstances.swap(instSet);
    }

    void PrioritizeRealPlayerQueues(uint32 now)
    {
        std::vector<Player*> realPlayers;
        {
            std::shared_lock<std::shared_mutex> lock(*HashMapHolder<Player>::GetLock());
            for (auto const& kv : ObjectAccessor::GetPlayers())
            {
                Player* p = kv.second;
                if (p && p->IsInWorld() && !GET_PLAYERBOT_AI(p) && !DungeonLead::IsSimulatedPlayer(p))
                    realPlayers.push_back(p);
            }
        }

        std::unordered_set<ObjectGuid> activeReal;
        for (Player* p : realPlayers)
        {
            Group* grp = p->GetGroup();
            ObjectGuid const qGuid = grp ? grp->GetGUID() : p->GetGUID();
            lfg::LfgState const st = sLFGMgr->GetState(qGuid);

            if (st == lfg::LFG_STATE_NONE || st >= lfg::LFG_STATE_FINISHED_DUNGEON)
                continue;

            activeReal.insert(p->GetGUID());
            RealQueueWatch& w = g_realQueueWatches[p->GetGUID()];
            if (!w.queuedSinceTs)
                w.queuedSinceTs = now;

            if ((st == lfg::LFG_STATE_PROPOSAL || st == lfg::LFG_STATE_DUNGEON) && !w.reportedPop)
            {
                w.reportedPop = true;
                uint32 const waitedMs = getMSTimeDiff(w.queuedSinceTs, now);
                bool const instant4eq1Hit = (waitedMs <= 8000) || (w.lastHelperSeedTs == 0);
                ++g_winRealMatches;
                if (instant4eq1Hit)
                    ++g_winReal4eq1Hits;
                LOG_INFO("playerbots.dungeonlead",
                         "[DungeonLead][AutoEcosystem][RealPlayerLFG] player={} lv={} matched state={} waited_ms={} hit_4eq1={}",
                         p->GetName(), p->GetLevel(), uint32(st), waitedMs, instant4eq1Hit);
                continue;
            }

            if (st != lfg::LFG_STATE_QUEUED)
                continue;

            // Every 10s while a real player is still waiting in LFG_STATE_QUEUED, ensure complementary solo bots
            // of the same faction & level range are queued into the exact dungeons the player selected!
            if (w.lastHelperSeedTs && getMSTimeDiff(w.lastHelperSeedTs, now) < kEcosystemTickMs)
                continue;
            w.lastHelperSeedTs = now;

            lfg::LfgDungeonSet const& sel = sLFGMgr->GetSelectedDungeons(p->GetGUID());
            if (sel.empty())
                continue;
            std::vector<uint32> dVec(sel.begin(), sel.end());

            uint8 const playerRoles = sLFGMgr->GetRoles(p->GetGUID());
            bool needTank = (playerRoles & lfg::PLAYER_ROLE_TANK) == 0;
            bool needHeal = (playerRoles & lfg::PLAYER_ROLE_HEALER) == 0;
            uint32 needDps = 3;
            if (grp)
            {
                uint32 curDps = 0;
                for (GroupReference* ref = grp->GetFirstMember(); ref; ref = ref->next())
                    if (Player* m = ref->GetSource())
                    {
                        uint8 const r = sLFGMgr->GetRoles(m->GetGUID());
                        if (r & lfg::PLAYER_ROLE_TANK) needTank = false;
                        else if (r & lfg::PLAYER_ROLE_HEALER) needHeal = false;
                        else ++curDps;
                    }
                needDps = curDps >= 3 ? 0 : (3 - curDps);
            }
            else if ((playerRoles & (lfg::PLAYER_ROLE_TANK | lfg::PLAYER_ROLE_HEALER)) == 0)
            {
                needDps = 2;
            }

            uint8 const pLevel = p->GetLevel();
            TeamId const pTeam = p->GetTeamId();
            for (auto itB = sRandomPlayerbotMgr.GetPlayerBotsBegin(); itB != sRandomPlayerbotMgr.GetPlayerBotsEnd(); ++itB)
            {
                Player* bot = itB->second;
                if (!needTank && !needHeal && needDps == 0)
                    break;
                if (!IsEligibleSoloLfgBot(bot) || bot->GetTeamId() != pTeam)
                    continue;
                uint8 const bLv = bot->GetLevel();
                if (bLv + 5 < pLevel || bLv > pLevel + 5)
                    continue;
                // Check bot meets at least one selected dungeon's level range
                bool levelFits = false;
                for (uint32 did : dVec)
                    if (LFGDungeonEntry const* de = sLFGDungeonStore.LookupEntry(did))
                        if (!de->MinLevel || (bLv >= de->MinLevel && bLv <= de->MaxLevel))
                        {
                            levelFits = true;
                            break;
                        }
                if (!levelFits)
                    continue;

                uint32 const rMask = RoleMaskForRandomBot(bot);
                PlayerbotAI* ai = GET_PLAYERBOT_AI(bot);
                if (needTank && (rMask & lfg::PLAYER_ROLE_TANK))
                {
                    QueueBotForLfgSet(ai, bot, dVec, lfg::PLAYER_ROLE_TANK);
                    needTank = false;
                }
                else if (needHeal && (rMask & lfg::PLAYER_ROLE_HEALER))
                {
                    QueueBotForLfgSet(ai, bot, dVec, lfg::PLAYER_ROLE_HEALER);
                    needHeal = false;
                }
                else if (needDps > 0 && (rMask & lfg::PLAYER_ROLE_DAMAGE))
                {
                    QueueBotForLfgSet(ai, bot, dVec, lfg::PLAYER_ROLE_DAMAGE);
                    --needDps;
                }
            }
        }

        for (auto it = g_realQueueWatches.begin(); it != g_realQueueWatches.end();)
        {
            if (!activeReal.count(it->first))
                it = g_realQueueWatches.erase(it);
            else
                ++it;
        }
    }

    void FlushPendingFifthCompletions(uint32 now)
    {
        for (auto it = g_pendingFifths.begin(); it != g_pendingFifths.end();)
        {
            if (now < it->dueTs && getMSTimeDiff(now, it->dueTs) < 10 * MINUTE * IN_MILLISECONDS)
            {
                ++it;
                continue;
            }

            // Check if the 4=1 queue already popped into Proposal/Dungeon (e.g. a real player or solo queue filled the 5th slot!)
            bool peersAlreadyMatched = false;
            for (ObjectGuid const& peerGuid : it->seededPeers)
            {
                if (peerGuid.IsEmpty())
                    continue;
                lfg::LfgState const pst = sLFGMgr->GetState(peerGuid);
                if (pst == lfg::LFG_STATE_PROPOSAL || pst == lfg::LFG_STATE_DUNGEON)
                {
                    peersAlreadyMatched = true;
                    break;
                }
            }

            if (peersAlreadyMatched)
            {
                ++g_winFifthPreemptedByHuman;
                LOG_INFO("playerbots.dungeonlead",
                         "[DungeonLead][AutoEcosystem][4eq1] pending 4=1 for lfg={} missing_role={} already matched before 5th bot needed",
                         it->lfgId, it->roleMask);
                it = g_pendingFifths.erase(it);
                continue;
            }

            Player* bot = ObjectAccessor::FindPlayer(it->botGuid);
            if (bot && IsEligibleSoloLfgBot(bot))
            {
                if (PlayerbotAI* ai = GET_PLAYERBOT_AI(bot))
                {
                    DungeonLead::QueueBotForLfg(ai, bot, it->lfgId, it->roleMask);
                    ++g_winFifthFilled;
                    LOG_DEBUG("playerbots.dungeonlead",
                              "[DungeonLead][AutoEcosystem][4eq1] 35s hold expired -> queued 5th bot={} role={} for lfg={}",
                              bot->GetName(), it->roleMask, it->lfgId);
                }
            }
            it = g_pendingFifths.erase(it);
        }
    }

    void CountEcosystemHeadcount(uint32& outDungeonBots, uint32& outQueuedLfgBots,
                                 uint32& outBgArenaBots, uint32& outBgArenaMaps)
    {
        outDungeonBots = 0;
        outQueuedLfgBots = 0;
        outBgArenaBots = 0;
        std::unordered_set<uint64> bgInstances;
        for (auto itB = sRandomPlayerbotMgr.GetPlayerBotsBegin(); itB != sRandomPlayerbotMgr.GetPlayerBotsEnd(); ++itB)
        {
            Player* bot = itB->second;
            if (!bot || !bot->IsInWorld() || !bot->GetSession())
                continue;
            if (!sPlayerbotAIConfig.IsInRandomAccountList(bot->GetSession()->GetAccountId()))
                continue;
            if (bot->InBattleground())
            {
                ++outBgArenaBots;
                bgInstances.insert((uint64(bot->GetMapId()) << 32) | uint64(bot->GetInstanceId()));
                continue;
            }
            if (DungeonLead::InFiveMan(bot))
            {
                if (Group* grp = bot->GetGroup(); grp && GroupHasRealHuman(grp))
                    continue;
                ++outDungeonBots;
            }
            else
            {
                lfg::LfgState const st = sLFGMgr->GetState(bot->GetGUID());
                if (st != lfg::LFG_STATE_NONE && st != lfg::LFG_STATE_FINISHED_DUNGEON)
                    ++outQueuedLfgBots;
            }
        }
        outBgArenaMaps = static_cast<uint32>(bgInstances.size());
    }
}

void DungeonLead::NoteAutonomousWorldDiff(uint32 diffMs)
{
    g_diffRing[g_diffWriteIdx] = diffMs;
    g_diffWriteIdx = (g_diffWriteIdx + 1) % kDiffWindowSize;
    if (g_diffCount < kDiffWindowSize)
        ++g_diffCount;
}

uint32 DungeonLead::EffectiveAutoEcosystemTargetGroups()
{
    uint32 const base = sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxGroups;
    if (!base)
        return 0;
    std::time_t const t = std::time(nullptr);
    struct tm tmLocal {};
#if defined(_WIN32)
    localtime_s(&tmLocal, &t);
#else
    localtime_r(&t, &tmLocal);
#endif
    int const hr = tmLocal.tm_hour;
    uint32 const peakPct = sDungeonLeadConfig.dungeonLeadAutoEcosystemPeakBonusPct;
    if (hr >= 19 && hr <= 23)
        return std::min<uint32>(250, (base * (100 + peakPct)) / 100);
    if (hr >= 2 && hr <= 7)
        return std::max<uint32>(10, (base * 75) / 100);
    return base;
}

uint32 DungeonLead::EffectiveAutoEcosystemTargetBots()
{
    uint32 const base = sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxTotalBots;
    if (!base)
        return 0;
    std::time_t const t = std::time(nullptr);
    struct tm tmLocal {};
#if defined(_WIN32)
    localtime_s(&tmLocal, &t);
#else
    localtime_r(&t, &tmLocal);
#endif
    int const hr = tmLocal.tm_hour;
    uint32 const peakPct = sDungeonLeadConfig.dungeonLeadAutoEcosystemPeakBonusPct;
    if (hr >= 19 && hr <= 23)
        return std::min<uint32>(1500, (base * (100 + peakPct)) / 100);
    if (hr >= 2 && hr <= 7)
        return std::max<uint32>(50, (base * 75) / 100);
    return base;
}

void DungeonLead::ScheduleAutonomousGroupExit(ObjectGuid groupGuid, uint32 delayMs, bool completed)
{
    if (groupGuid.IsEmpty())
        return;
    if (completed)
        ++g_winRunsCompleted;
    else
        ++g_winRunsTimedOut;

    uint32 const due = getMSTime() + delayMs;
    std::lock_guard<std::mutex> lock(g_exitMtx);
    for (ScheduledGroupExit& ex : g_scheduledExits)
        if (ex.groupGuid == groupGuid)
        {
            ex.dueTs = std::min(ex.dueTs, due);
            return;
        }
    g_scheduledExits.push_back({groupGuid, due, completed});
}

void DungeonLead::NoteAutonomousDungeonMoney(Player* player, int32& amount)
{
    if (amount <= 0 || !player || !player->IsInWorld())
        return;
    if (!IsActiveAutoInstance(player->GetInstanceId()))
        return;
    uint32 const scalePct = sDungeonLeadConfig.dungeonLeadAutoEcosystemGoldScalePct;
    if (scalePct != 100)
        amount = static_cast<int32>((int64_t(amount) * int64_t(scalePct)) / 100);
    if (amount > 0)
        g_winCopper.fetch_add(amount, std::memory_order_relaxed);
}

void DungeonLead::NoteAutonomousDungeonLootItem(Player* player, Item* item, uint32 count)
{
    if (!player || !item || !count || !player->IsInWorld())
        return;
    if (!IsActiveAutoInstance(player->GetInstanceId()))
        return;
    g_winItems.fetch_add(count, std::memory_order_relaxed);
}

void DungeonLead::AutonomousEcosystemTick()
{
    static bool s_loggedInit = false;
    if (!s_loggedInit)
    {
        s_loggedInit = true;
#ifdef DL_HAS_CITY_LIFE_RESERVATIONS
        bool const hasCityLock = true;
#else
        bool const hasCityLock = false;
#endif
        LOG_INFO("playerbots",
                 "[DungeonLead][AutoEcosystem] initialized enabled={} target_groups={} max_total_bots={} hold_4eq1_s={} "
                 "gold_scale_pct={} max_load1m={:.1f} max_p95_diff_ms={} city_life_reservation_lock={}",
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemEnabled,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxGroups,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxTotalBots,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemFourthHoldSeconds,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemGoldScalePct,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxLoad1m,
                 sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxP95DiffMs,
                 hasCityLock);
    }

    static uint32 s_lastTickTs = 0;
    static uint32 s_lastEconReportTs = 0;
    uint32 const now = getMSTime();
    if (s_lastTickTs && getMSTimeDiff(s_lastTickTs, now) < kEcosystemTickMs)
        return;
    s_lastTickTs = now;
    if (!s_lastEconReportTs)
        s_lastEconReportTs = now;

    // 1) Always execute scheduled pure-bot group exits & orphan sweep so instances never leak
    RunScheduledGroupExits(now);
    SweepOrphanBotDungeonGroups(now);

    std::unordered_map<uint32, uint32> activeByLfg;
    std::array<uint32, size_t(DungeonTier::Count)> activeByTier{};
    RefreshActiveAutoInstanceSet(activeByLfg, activeByTier);
    uint32 const activeTotal = DungeonLead::ActiveCanaryCount();

    uint32 activeDungeonBots = 0;
    uint32 queuedLfgBots = 0;
    uint32 bgArenaBots = 0;
    uint32 bgArenaMaps = 0;
    CountEcosystemHeadcount(activeDungeonBots, queuedLfgBots, bgArenaBots, bgArenaMaps);
    uint32 const totalEcoBots = activeDungeonBots + queuedLfgBots + static_cast<uint32>(g_pendingFifths.size());
    float const load1m = ReadLinuxLoad1m();
    uint32 const p95Diff = ComputeP95DiffMs();

    // 2) Always prioritize real human LFG queues & log their match wait latency
    if (sPlayerbotAIConfig.RandomBotJoinLfg)
        PrioritizeRealPlayerQueues(now);

    // 3) 5-minute economy & health ledger (#1080 / #1133 full headcount + BG/Arena + SmartScale feedback telemetry)
    if (getMSTimeDiff(s_lastEconReportTs, now) >= kEconomyReportMs)
    {
        s_lastEconReportTs = now;
        int64_t const copper = g_winCopper.exchange(0, std::memory_order_relaxed);
        uint64_t const items = g_winItems.exchange(0, std::memory_order_relaxed);
        uint32 const doneRuns = g_winRunsCompleted.exchange(0, std::memory_order_relaxed);
        uint32 const timeoutRuns = g_winRunsTimedOut.exchange(0, std::memory_order_relaxed);
        uint32 const fifthFilled = g_winFifthFilled.exchange(0, std::memory_order_relaxed);
        uint32 const fifthPreempted = g_winFifthPreemptedByHuman.exchange(0, std::memory_order_relaxed);
        uint32 const realMatches = g_winRealMatches.exchange(0, std::memory_order_relaxed);
        uint32 const real4eq1Hits = g_winReal4eq1Hits.exchange(0, std::memory_order_relaxed);
        uint32 const orphansSwept = g_winOrphanGroupsSwept.exchange(0, std::memory_order_relaxed);
        uint32 const staleQueuesSwept = g_winStaleQueuesSwept.exchange(0, std::memory_order_relaxed);
        uint32 const meanDiff = sWorldUpdateTime.GetAverageUpdateTime();
        uint32 const maxDiffWin = sWorldUpdateTime.GetMaxUpdateTimeOfCurrentTable();
        uint32 const aloneModPct = sPlayerbotAIConfig.BotActiveAloneSmartScale
                                       ? PlayerbotAI::AutoScaleActivity(sPlayerbotAIConfig.BotActiveAlone)
                                       : sPlayerbotAIConfig.BotActiveAlone;
        char const* const spikeGate = PlayerbotAI::GetSmartScaleSpikeGateState();
        LOG_INFO("playerbots.dungeonlead",
                 "[DungeonLead][AutoEcosystem][Economy] window_s=300 active_groups={} active_bots={} queued_lfg_bots={} "
                 "pending_4eq1={} total_eco_bots={}/{} bg_arena_maps={} bg_arena_bots={} runs_completed={} runs_stopped={} "
                 "fifth_filled={} fifth_preempted={} real_matches={} real_4eq1_hits={} orphans_swept={} stale_lfg_swept={} "
                 "gold_g={:.2f} gold_scale_pct={} items_looted={} load1m={:.2f} alone_mod_pct={} spike_gate={} "
                 "mean_diff_ms={} p95_diff_ms={} max_diff_ms={} circuit_open={}",
                 activeTotal, activeDungeonBots, queuedLfgBots, g_pendingFifths.size(), totalEcoBots,
                 DungeonLead::EffectiveAutoEcosystemTargetBots(), bgArenaMaps, bgArenaBots, doneRuns, timeoutRuns,
                 fifthFilled, fifthPreempted, realMatches, real4eq1Hits, orphansSwept, staleQueuesSwept,
                 double(copper) / 10000.0, sDungeonLeadConfig.dungeonLeadAutoEcosystemGoldScalePct, items, load1m,
                 aloneModPct, spikeGate, meanDiff, p95Diff, maxDiffWin, g_circuitOpen);
    }

    if (!sDungeonLeadConfig.dungeonLeadAutoEcosystemEnabled)
        return;

    // 4) Flush due 5th-member completions for existing 4=1 queues
    FlushPendingFifthCompletions(now);

    // Wait until at least 40% of allowed random bots are online after server startup
    if (size_t(sRandomPlayerbotMgr.GetPlayerbotsCount()) * 100 < size_t(sRandomPlayerbotMgr.GetMaxAllowedBotCount()) * 40)
        return;

    // 5) Load / world-diff circuit breaker with 85% hysteresis
    float const maxLoad = sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxLoad1m;
    uint32 const maxDiff = sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxP95DiffMs;

    if (!g_circuitOpen)
    {
        if ((load1m > 0.0f && load1m > maxLoad) || p95Diff > maxDiff)
        {
            g_circuitOpen = true;
            LOG_WARN("playerbots.dungeonlead",
                     "[DungeonLead][AutoEcosystem][CircuitBreaker] OPEN - pausing new bot LFG queues "
                     "(load1m={:.2f}/{:.2f}, p95_diff_ms={}/{}, active_groups={})",
                     load1m, maxLoad, p95Diff, maxDiff, activeTotal);
        }
    }
    else
    {
        if ((load1m <= 0.0f || load1m <= maxLoad * 0.85f) && p95Diff <= (maxDiff * 85) / 100)
        {
            g_circuitOpen = false;
            LOG_INFO("playerbots.dungeonlead",
                     "[DungeonLead][AutoEcosystem][CircuitBreaker] CLOSED - resuming bot LFG queues "
                     "(load1m={:.2f}, p95_diff_ms={}, active_groups={})",
                     load1m, p95Diff, activeTotal);
        }
    }

    if (g_circuitOpen)
        return;

    uint32 const targetTotal = DungeonLead::EffectiveAutoEcosystemTargetGroups();
    uint32 const targetTotalBots = DungeonLead::EffectiveAutoEcosystemTargetBots();
    uint32 const inFlightTotal = activeTotal + static_cast<uint32>(g_pendingFifths.size());
    if (inFlightTotal >= targetTotal || totalEcoBots + 5 > targetTotalBots)
        return;

    // 6) Collect eligible unreserved solo random bots bucketed by team & role
    struct BotCand
    {
        Player* bot;
        PlayerbotAI* ai;
        uint32 role;
        uint8 level;
    };
    std::vector<BotCand> tanks[2], heals[2], dps[2];
    std::unordered_set<ObjectGuid> reservedFifthGuids;
    for (PendingFifthCompletion const& pf : g_pendingFifths)
        reservedFifthGuids.insert(pf.botGuid);

    for (auto itB = sRandomPlayerbotMgr.GetPlayerBotsBegin(); itB != sRandomPlayerbotMgr.GetPlayerBotsEnd(); ++itB)
    {
        Player* bot = itB->second;
        if (!IsEligibleSoloLfgBot(bot) || reservedFifthGuids.count(bot->GetGUID()))
            continue;
        TeamId const t = bot->GetTeamId();
        if (t != TEAM_ALLIANCE && t != TEAM_HORDE)
            continue;
        PlayerbotAI* ai = GET_PLAYERBOT_AI(bot);
        uint32 const role = RoleMaskForRandomBot(bot);
        BotCand const c{bot, ai, role, bot->GetLevel()};
        if (role & lfg::PLAYER_ROLE_TANK)
            tanks[t].push_back(c);
        else if (role & lfg::PLAYER_ROLE_HEALER)
            heals[t].push_back(c);
        else
            dps[t].push_back(c);
    }

    // Shuffle candidate pools so all zones/classes rotate naturally
    std::mt19937 rng(now ^ 0x9E3779B9u);
    for (int t = 0; t < 2; ++t)
    {
        std::shuffle(tanks[t].begin(), tanks[t].end(), rng);
        std::shuffle(heals[t].begin(), heals[t].end(), rng);
        std::shuffle(dps[t].begin(), dps[t].end(), rng);
    }

    // Build modeled dungeon list bucketed by tier, sorted by least active instances first
    std::vector<uint32> const allLfgIds = sDungeonRouteMgr.GetAllLfgIds();
    if (allLfgIds.empty())
        return;

    std::vector<uint32> tierLfg[size_t(DungeonTier::Count)];
    for (uint32 lfgId : allLfgIds)
    {
        LFGDungeonEntry const* d = sLFGDungeonStore.LookupEntry(lfgId);
        if (!d || d->TypeID == lfg::LFG_TYPE_RAID)
            continue;
        DungeonTier const tier = ClassifyLfgDungeon(d, sDungeonRouteMgr.GetByLfgId(lfgId));
        tierLfg[size_t(tier)].push_back(lfgId);
    }
    for (size_t ti = 0; ti < size_t(DungeonTier::Count); ++ti)
    {
        std::shuffle(tierLfg[ti].begin(), tierLfg[ti].end(), rng);
        std::stable_sort(tierLfg[ti].begin(), tierLfg[ti].end(),
                         [&](uint32 a, uint32 b) { return activeByLfg[a] < activeByLfg[b]; });
    }

    // Target share across 4 tiers: Classic 32%, TBC 16%, WotLK Normal 20%, WotLK Heroic 32%
    uint32 const tierTarget[4] = {
        std::max<uint32>(1, (targetTotal * 32) / 100),
        std::max<uint32>(1, (targetTotal * 16) / 100),
        std::max<uint32>(1, (targetTotal * 20) / 100),
        std::max<uint32>(1, targetTotal - ((targetTotal * 32) / 100) - ((targetTotal * 16) / 100) - ((targetTotal * 20) / 100)),
    };

    uint32 const maxNew = std::min(sDungeonLeadConfig.dungeonLeadAutoEcosystemMaxNewPerTick, targetTotal - inFlightTotal);
    uint32 seeded = 0;
    std::unordered_set<ObjectGuid> usedBots;

    auto pickFrom = [&](std::vector<BotCand>& pool, uint8 minLv, uint8 maxLv) -> BotCand const*
    {
        for (BotCand const& c : pool)
        {
            if (usedBots.count(c.bot->GetGUID()))
                continue;
            if (minLv && (c.level < minLv || c.level > maxLv))
                continue;
            return &c;
        }
        return nullptr;
    };

    static uint8 s_teamToggle = 0;
    for (uint32 attempt = 0; attempt < 8 && seeded < maxNew; ++attempt)
    {
        // Choose the tier furthest below its target share
        int bestTier = -1;
        int bestDeficit = -9999;
        for (int ti = 0; ti < 4; ++ti)
        {
            if (tierLfg[ti].empty())
                continue;
            int const def = int(tierTarget[ti]) - int(activeByTier[ti]);
            if (def > bestDeficit)
            {
                bestDeficit = def;
                bestTier = ti;
            }
        }
        if (bestTier < 0)
            break;

        TeamId const team = ((s_teamToggle++ + attempt) % 2 == 0) ? TEAM_ALLIANCE : TEAM_HORDE;
        bool queuedThisAttempt = false;

        for (uint32 lfgId : tierLfg[bestTier])
        {
            LFGDungeonEntry const* d = sLFGDungeonStore.LookupEntry(lfgId);
            if (!d)
                continue;
            uint8 const minLv = d->MinLevel ? uint8(d->MinLevel) : 15;
            uint8 const maxLv = d->MaxLevel ? uint8(d->MaxLevel) : 80;

            BotCand const* tank = pickFrom(tanks[team], minLv, maxLv);
            if (!tank)
                continue;
            usedBots.insert(tank->bot->GetGUID());

            BotCand const* heal = pickFrom(heals[team], minLv, maxLv);
            if (!heal)
            {
                usedBots.erase(tank->bot->GetGUID());
                continue;
            }
            usedBots.insert(heal->bot->GetGUID());

            std::vector<BotCand const*> pickedDps;
            for (int k = 0; k < 3; ++k)
            {
                BotCand const* dc = pickFrom(dps[team], minLv, maxLv);
                if (!dc)
                    break;
                usedBots.insert(dc->bot->GetGUID());
                pickedDps.push_back(dc);
            }
            if (pickedDps.size() < 3)
            {
                usedBots.erase(tank->bot->GetGUID());
                usedBots.erase(heal->bot->GetGUID());
                for (BotCand const* dc : pickedDps)
                    usedBots.erase(dc->bot->GetGUID());
                continue;
            }

            // Diversified 4=1 missing-role rotation (#1080 Guardrail 1: 40% Healer, 30% Tank, 30% DPS,
            // rotating deterministically and avoiding duplicate pending (lfgId, missingRole) slots)
            static constexpr uint8 kRolePattern[10] = {0, 1, 2, 0, 1, 2, 0, 1, 2, 0}; // 0=Heal(4), 1=Tank(3), 2=DPS(3)
            static uint32 s_roleRotIdx = 0;
            uint32 const holdSec = sDungeonLeadConfig.dungeonLeadAutoEcosystemFourthHoldSeconds;
            BotCand const* roleChoices[3] = {heal, tank, pickedDps.back()};
            uint8 chosenKind = kRolePattern[(s_roleRotIdx++) % 10];
            for (uint8 probe = 0; probe < 3; ++probe)
            {
                uint8 const candKind = (chosenKind + probe) % 3;
                uint32 const candRoleMask = roleChoices[candKind]->role;
                bool dupPending = false;
                for (PendingFifthCompletion const& pf : g_pendingFifths)
                    if (pf.lfgId == lfgId && pf.roleMask == candRoleMask)
                    {
                        dupPending = true;
                        break;
                    }
                if (!dupPending)
                {
                    chosenKind = candKind;
                    break;
                }
            }
            BotCand const* heldMember = roleChoices[chosenKind];

            std::vector<BotCand const*> allFive = {tank, heal, pickedDps[0], pickedDps[1], pickedDps[2]};
            std::array<ObjectGuid, 4> peerGuids{};
            size_t peerIdx = 0;
            for (BotCand const* m : allFive)
            {
                if (holdSec > 0 && m != heldMember && peerIdx < 4)
                    peerGuids[peerIdx++] = m->bot->GetGUID();
            }
            for (BotCand const* m : allFive)
            {
                if (holdSec > 0 && m == heldMember)
                {
                    g_pendingFifths.push_back({m->bot->GetGUID(), peerGuids, lfgId, m->role, now + holdSec * IN_MILLISECONDS});
                }
                else
                {
                    DungeonLead::QueueBotForLfg(m->ai, m->bot, lfgId, m->role);
                }
            }

            ++activeByTier[bestTier];
            ++activeByLfg[lfgId];
            ++seeded;
            queuedThisAttempt = true;
            LOG_DEBUG("playerbots.dungeonlead",
                      "[DungeonLead][AutoEcosystem] seeded 4=1 LFG party for lfg={} ({}) team={} missing_role={} hold_s={}",
                      lfgId, d->Name[0], team == TEAM_ALLIANCE ? "A" : "H", heldMember->role, holdSec);
            break;
        }

        if (!queuedThisAttempt)
            tierLfg[bestTier].clear(); // no eligible 1T+1H+3D in this tier right now, try next tier
    }
}

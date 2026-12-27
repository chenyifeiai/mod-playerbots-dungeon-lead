/*
 * Dungeon Lead - Autonomous Living 5-Man LFG Ecosystem (Soulcore Stage 2 - #1059 / #1062)
 * Licensed under the GNU General Public License, version 2, or (at your option) any later version.
 */

#ifndef PLAYERBOTS_DUNGEON_AUTONOMOUS_ECOSYSTEM_H
#define PLAYERBOTS_DUNGEON_AUTONOMOUS_ECOSYSTEM_H

#include "Common.h"
#include "ObjectGuid.h"

class Item;
class Player;

namespace DungeonLead
{
    // Record each world update tick diff (ms) for the p95 diff circuit breaker.
    void NoteAutonomousWorldDiff(uint32 diffMs);

    // Periodic world-thread scheduler:
    //  1) Prioritizes real human LFG queues & logs exact match wait latency;
    //  2) Evaluates Linux 1-min loadavg & rolling p95 world diff circuit breaker (with 85% hysteresis);
    //  3) Flushes staggered 5th-member completions for pending 4=1 LFG queues;
    //  4) Seeds fresh 4=1 LFG queues across Classic / TBC / WotLK Normal / WotLK Heroic modeled routes,
    //     skipping CityLife & PvPLife reserved bots (PlayerbotsLife::IsReserved);
    //  5) Teleports out & disbands finished/timed-out/orphaned pure-bot 5-man groups cleanly.
    void AutonomousEcosystemTick();

    // Effective time-of-day scaled target concurrent group count & total bot headcount budget (active + LFG queued).
    uint32 EffectiveAutoEcosystemTargetGroups();
    uint32 EffectiveAutoEcosystemTargetBots();

    // Schedule a pure-bot 5-man LFG group to teleport out of the dungeon & disband after `delayMs`
    // (gives bots time to roll & equip final boss loot before leaving).
    void ScheduleAutonomousGroupExit(ObjectGuid groupGuid, uint32 delayMs, bool completed);

    // Economy ledger hooks for pure-bot AutoCanary dungeon runs (5-minute rolling log + optional gold scale).
    void NoteAutonomousDungeonMoney(Player* player, int32& amount);
    void NoteAutonomousDungeonLootItem(Player* player, Item* item, uint32 count);
}

#endif

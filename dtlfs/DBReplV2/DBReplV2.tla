---- MODULE DBReplV2 ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Value, max_num_action, nil

VARIABLES
    global_config,
    local_config, local_epoch,
    is_leader, leader_ready_pos, leader_is_ready,
    log, god_log,
    commit_pos, retention_pos,
    leader_pos_map, leader_syncing, follower_commit_map,
    leader_need_add, valid_log_pos,
    leader_runners, follower_synced,
    num_action

vars == <<
    global_config,
    local_config, local_epoch,
    is_leader, leader_ready_pos, leader_is_ready,
    log, god_log,
    commit_pos, retention_pos,
    leader_pos_map, leader_syncing, follower_commit_map,
    leader_need_add, valid_log_pos,
    leader_runners, follower_synced,
    num_action
>>

----------------------------------------------------------------------

NonEmpty(S) == (SUBSET S) \ {{}}

ASSUME NonEmpty({11, 12}) = {{11}, {12}, {11, 12}}

Null(S) == S \union {nil}

Min(S) == CHOOSE x \in S: \A y \in S: x <= y

ASSUME Min({11, 12, 13}) = 11

Max(S) == CHOOSE x \in S: \A y \in S: x >= y

ASSUME Max({11, 12, 13}) = 13

IsSubSeq(from_pos, s1, s2) ==
    LET
        len == Len(s1)
    IN
    /\ len <= Len(s2)
    /\ SubSeq(s1, from_pos, len) = SubSeq(s2, from_pos, len)

----------------------------------------------------------------------

Epoch == 10..(11 + max_num_action)

Revision == 20..99

LogPos == 0..max_num_action

--------------------

Config == [
    epoch: Epoch,
    isr: NonEmpty(Node),
    adding: SUBSET Node,
    leader: Node,
    revision: Revision
]

init_config(nodes, l) == [
    epoch |-> 11,
    isr |-> nodes,
    adding |-> {},
    leader |-> l,
    revision |-> 20
]

--------------------

LogEntry == [
    pos: LogPos,
    epoch: Epoch,
    value: Value
]

----------------------------------------------------------------------

TypeOK ==
    /\ global_config \in Config

    /\ local_config \in [Node -> Null(Config)]
    /\ local_epoch \in [Node -> Epoch]
    /\ is_leader \in [Node -> BOOLEAN]
    /\ leader_ready_pos \in [Node -> Null(LogPos)]
    /\ leader_is_ready \in [Node -> BOOLEAN]

    /\ log \in [Node -> Seq(Null(LogEntry))]
    /\ god_log \in Seq(LogEntry)

    /\ commit_pos \in [Node -> LogPos]
    /\ retention_pos \in [Node -> LogPos]

    /\ leader_syncing \in [Node -> SUBSET Node]
    /\ leader_need_add \in [Node -> SUBSET Node]
    /\ leader_runners \in [Node -> SUBSET Node]
    /\ follower_synced \in [Node -> BOOLEAN]

    /\ valid_log_pos \in [Node -> LogPos]

    /\ num_action \in 0..max_num_action

Init ==
    /\ \E nodes \in NonEmpty(Node): \E l \in nodes:
            global_config = init_config(nodes, l)

    /\ local_config = [n \in Node |-> nil]
    /\ local_epoch = [n \in Node |-> 10]
    /\ is_leader = [n \in Node |-> FALSE]
    /\ leader_ready_pos = [n \in Node |-> nil]
    /\ leader_is_ready = [n \in Node |-> FALSE]

    /\ log = [n \in Node |-> <<>>]
    /\ god_log = <<>>

    /\ commit_pos = [n \in Node |-> 0]
    /\ retention_pos = [n \in Node |-> 0]

    /\ leader_pos_map = [n \in Node |-> nil]
    /\ follower_commit_map = [n \in Node |-> nil]
    /\ leader_syncing = [n \in Node |-> {}]
    /\ leader_need_add = [n \in Node |-> {}]
    /\ leader_runners = [n \in Node |-> {}]
    /\ follower_synced = [n \in Node |-> FALSE]

    /\ valid_log_pos = [n \in Node |-> 0]

    /\ num_action = 0

----------------------------------------------------------------------

isLocalLeader(n) ==
    /\ local_config[n] # nil
    /\ local_config[n].epoch = local_epoch[n]
    /\ n = local_config[n].leader

--------------------

updateLocalEpoch(n, new_epoch) ==
    IF new_epoch > local_epoch[n] THEN
        local_epoch' = [local_epoch EXCEPT ![n] = new_epoch]
    ELSE
        UNCHANGED local_epoch

--------------------

updateCommitPos(n, isr) ==
    LET
        self_pos == Len(log'[n])
        pos_map == leader_pos_map'[n]
        check_set == isr \ {n}

        pos_list == {pos_map[x]: x \in check_set}
        new_pos == Min({self_pos} \union pos_list)

        new_god_entries ==
            IF new_pos > Len(god_log) THEN
                SubSeq(log'[n], Len(god_log) + 1, new_pos)
            ELSE
                <<>>
    IN
    /\ commit_pos' = [commit_pos EXCEPT ![n] = new_pos]
    /\ god_log' = god_log \o new_god_entries

--------------------

updateLeaderNeedAdd(l, conf) ==
    LET
        pos_map == leader_pos_map'[l]

        allow_add(x) ==
            /\ leader_syncing'[l] \intersect conf.isr = {}
            /\ x \notin leader_syncing'[l]
            /\ pos_map[x] >= commit_pos'[l]

        add_set == {x \in conf.adding: allow_add(x)}
    IN
    /\ leader_need_add' = [leader_need_add EXCEPT ![l] = add_set]

--------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

--------------------

getEffectiveISR(n) ==
    local_config[n].isr \union leader_need_add[n]

--------------------

getConfFollowers(l, conf) ==
    (conf.isr \union conf.adding) \ {l}

--------------------

getFollowerSet(n) ==
    getConfFollowers(n, local_config[n])

--------------------

isFollowerOf(l, x) ==
    /\ isLocalLeader(l)
    /\ local_epoch[l] = local_epoch[x]
    /\ x \in getFollowerSet(l)

----------------------------------------------------------------------

initLeaderPosMap(n, conf) ==
    LET
        new_domain == getConfFollowers(n, conf)

        init_fn(x) ==
            IF x \in conf.isr
                THEN commit_pos[n]
                ELSE retention_pos[n]
    IN
        [x \in new_domain |-> init_fn(x)]

----------------------------------------------------------------------

initFollowerCommitMap(n, conf) ==
    LET
        new_domain == getConfFollowers(n, conf)
    IN
        [x \in new_domain |-> 0]

----------------------------------------------------------------------

updateLeaderPosMap(n, conf) ==
    LET
        new_domain == getConfFollowers(n, conf)

        pos_map == leader_pos_map[n]
        old_domain == DOMAIN pos_map

        update_fn(x) ==
            IF x \in old_domain THEN
                pos_map[x]
            ELSE
                retention_pos[n]

        new_map == [x \in new_domain |-> update_fn(x)]
    IN
    /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = new_map]

----------------------------------------------------------------------

updateFollowerCommitMap(n, conf) ==
    LET
        new_domain == getConfFollowers(n, conf)
        commit_map == follower_commit_map[n]
        old_domain == DOMAIN commit_map

        update_fn(x) ==
            IF x \in old_domain THEN
                commit_map[x]
            ELSE
                0

        new_map == [x \in new_domain |-> update_fn(x)]
    IN
    /\ follower_commit_map' = [follower_commit_map EXCEPT ![n] = new_map]

----------------------------------------------------------------------

updateLeaderIsReady(n) ==
    LET
        val ==
            /\ is_leader'[n]
            /\ leader_ready_pos'[n] <= commit_pos'[n]
            /\ leader_syncing'[n] \intersect local_config'[n].isr = {}
    IN
    /\ leader_is_ready' = [leader_is_ready EXCEPT ![n] = val]

----------------------------------------------------------------------

updateLeaderRunners(l) ==
    LET
        follower_set == getConfFollowers(l, local_config'[l])

        last_pos == Len(log'[l])

        is_running(x) ==
            \/ leader_pos_map'[l][x] < last_pos
            \/ follower_commit_map'[l][x] < commit_pos'[l]
            \/ x \in leader_syncing'[l]

        runner_set == {x \in follower_set: is_running(x)}

        is_synced ==
            runner_set = {}
    IN
    IF is_leader'[l] THEN
        /\ leader_runners' = [leader_runners EXCEPT ![l] = runner_set]
        /\ follower_synced' = [follower_synced EXCEPT ![l] = is_synced]
    ELSE
        /\ leader_runners' = [leader_runners EXCEPT ![l] = {}]
        /\ follower_synced' = [follower_synced EXCEPT ![l] = FALSE]

----------------------------------------------------------------------

onLeaderDeferCalls(n, conf) ==
    /\ updateCommitPos(n, conf.isr)
    /\ updateLeaderNeedAdd(n, conf)
    /\ updateLeaderIsReady(n)
    /\ updateLeaderRunners(n)

----------------------------------------------------------------------

onLeaderEpochChanged(n, conf) ==
    LET
        conf_followers == getConfFollowers(n, conf)

        init_pos_map == initLeaderPosMap(n, conf)
        init_follower_commit == initFollowerCommitMap(n, conf)

        last_pos == Len(log[n])
    IN
    /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = init_pos_map]
    /\ follower_commit_map' = [follower_commit_map EXCEPT
            ![n] = init_follower_commit
        ]
    /\ leader_syncing' = [leader_syncing EXCEPT
            ![n] = conf_followers
        ]
    /\ is_leader' = [is_leader EXCEPT ![n] = TRUE]
    /\ leader_ready_pos' = [leader_ready_pos EXCEPT ![n] = last_pos]
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![n] = last_pos]

    /\ onLeaderDeferCalls(n, conf)

----------------------------------------------------------------------

followerClearVars(n, conf) ==
    /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = nil]
    /\ follower_commit_map' = [follower_commit_map EXCEPT ![n] = nil]
    /\ leader_syncing' = [leader_syncing EXCEPT ![n] = {}]
    /\ leader_ready_pos' = [leader_ready_pos EXCEPT ![n] = nil]

onFollowerEpochChanged(n, conf) ==
    /\ followerClearVars(n, conf)
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![n] = commit_pos[n]]
    /\ is_leader' = [is_leader EXCEPT ![n] = FALSE]
    /\ leader_need_add' = [leader_need_add EXCEPT ![n] = {}]
    /\ updateLeaderIsReady(n)
    /\ updateLeaderRunners(n)

----------------------------------------------------------------------

SyncConfig(n) ==
    LET
        conf == global_config
        conf_followers == getConfFollowers(n, conf)

        is_config_leader ==
            /\ conf.epoch = local_epoch'[n]
            /\ n = conf.leader

        epoch_changed ==
            local_epoch[n] < conf.epoch

        old_synced_set ==
            getConfFollowers(n, local_config[n]) \ leader_syncing[n]

        on_leader_epoch_same ==
            /\ updateLeaderPosMap(n, conf)
            /\ updateFollowerCommitMap(n, conf)
            /\ leader_syncing' = [leader_syncing EXCEPT
                    ![n] = conf_followers \ old_synced_set
                ]

            /\ UNCHANGED is_leader
            /\ UNCHANGED leader_ready_pos
            /\ UNCHANGED valid_log_pos

            /\ onLeaderDeferCalls(n, conf)

        on_leader ==
            /\ IF epoch_changed
                THEN onLeaderEpochChanged(n, conf)
                ELSE on_leader_epoch_same

        on_follower_epoch_same ==
            /\ followerClearVars(n, conf)

            /\ UNCHANGED valid_log_pos
            /\ UNCHANGED is_leader
            /\ UNCHANGED leader_is_ready
            /\ UNCHANGED leader_need_add
            /\ UNCHANGED <<leader_runners, follower_synced>>

        on_follower ==
            /\ UNCHANGED commit_pos
            /\ UNCHANGED god_log
            /\ IF epoch_changed
                THEN onFollowerEpochChanged(n, conf)
                ELSE on_follower_epoch_same

    IN
    /\ local_config[n] # nil => local_config[n].revision < conf.revision

    /\ local_config' = [local_config EXCEPT ![n] = conf]
    /\ updateLocalEpoch(n, conf.epoch)

    /\ UNCHANGED log

    /\ IF is_config_leader
        THEN on_leader
        ELSE on_follower

    /\ UNCHANGED retention_pos
    /\ UNCHANGED num_action
    /\ UNCHANGED global_config

----------------------------------------------------------------------

RestartNode(n) ==
    LET
        conf == local_config[n]

        follower_set == getConfFollowers(n, conf)

        at_commit_map == [x \in follower_set |-> commit_pos[n]]

        on_leader_already_synced ==
            /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = at_commit_map]
            /\ follower_commit_map' = [follower_commit_map EXCEPT
                    ![n] = at_commit_map
                ]
            /\ leader_syncing' = [leader_syncing EXCEPT ![n] = {}]
            /\ leader_is_ready' = [leader_is_ready EXCEPT ![n] = TRUE]
            /\ updateCommitPos(n, conf.isr)
            /\ updateLeaderNeedAdd(n, conf)
            /\ leader_runners' = [leader_runners EXCEPT ![n] = {}]
            /\ UNCHANGED follower_synced

        init_pos_map == initLeaderPosMap(n, conf)
        init_follower_commit == initFollowerCommitMap(n, conf)

        on_leader_normal ==
            /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = init_pos_map]
            /\ follower_commit_map' = [follower_commit_map EXCEPT
                    ![n] = init_follower_commit
                ]
            /\ leader_syncing' = [leader_syncing EXCEPT ![n] = follower_set]
            /\ updateCommitPos(n, conf.isr)
            /\ updateLeaderNeedAdd(n, conf)
            /\ updateLeaderRunners(n)
            /\ updateLeaderIsReady(n)

        last_pos == Len(log[n])

        on_leader ==
            /\ leader_ready_pos' = [leader_ready_pos EXCEPT ![n] = last_pos]
            /\ IF follower_synced[n]
                THEN on_leader_already_synced
                ELSE on_leader_normal

        on_follower ==
            /\ leader_pos_map' = [leader_pos_map EXCEPT ![n] = nil]
            /\ follower_commit_map' = [follower_commit_map EXCEPT ![n] = nil]
            /\ leader_syncing' = [leader_syncing EXCEPT ![n] = {}]
            /\ leader_need_add' = [leader_need_add EXCEPT ![n] = {}]
            /\ leader_runners' = [leader_runners EXCEPT ![n] = {}]
            /\ leader_ready_pos' = [leader_ready_pos EXCEPT ![n] = nil]
            /\ leader_is_ready' = [leader_is_ready EXCEPT ![n] = FALSE]

            /\ UNCHANGED follower_synced
            /\ UNCHANGED <<commit_pos, god_log>>
    IN
    /\ allowAction

    /\ is_leader' = [is_leader EXCEPT ![n] = isLocalLeader(n)]
    /\ UNCHANGED log
    /\ UNCHANGED local_config

    /\ IF isLocalLeader(n)
        THEN on_leader
        ELSE on_follower

    /\ UNCHANGED local_epoch
    /\ UNCHANGED retention_pos
    /\ UNCHANGED valid_log_pos
    /\ UNCHANGED global_config

----------------------------------------------------------------------

AddLogEntry(n, v) ==
    LET
        pos == Len(log[n]) + 1

        entry == [
            pos |-> pos,
            epoch |-> local_epoch[n],
            value |-> v
        ]
    IN
    /\ isLocalLeader(n)
    /\ local_epoch[n] = global_config.epoch
    /\ allowAction

    /\ log' = [log EXCEPT ![n] = Append(@, entry)]
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![n] = pos]

    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED is_leader
    /\ UNCHANGED local_config

    /\ updateCommitPos(n, getEffectiveISR(n))
    /\ updateLeaderRunners(n)

    /\ UNCHANGED leader_need_add
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready

    /\ UNCHANGED retention_pos
    /\ UNCHANGED local_epoch
    /\ UNCHANGED global_config

----------------------------------------------------------------------

configUnchanged ==
    /\ UNCHANGED num_action
    /\ UNCHANGED retention_pos
    /\ UNCHANGED local_epoch
    /\ UNCHANGED local_config
    /\ UNCHANGED global_config

getEntryEpoch(n, pos) ==
    IF pos < 1
        THEN 0
        ELSE log[n][pos].epoch

followerLogUpToDate(l, x, pos) ==
    pos > commit_pos[x] =>
        /\ pos <= Len(log[x]) + 1 \* follower log is not deleted too much
        /\ getEntryEpoch(l, pos - 1) = getEntryEpoch(x, pos - 1)

SyncLogEntry(l, x) ==
    LET
        pos_map == leader_pos_map[l]
        pos == pos_map[x] + 1

        entry == log[l][pos]

        on_append ==
            /\ log' = [log EXCEPT ![x] = Append(@, entry)]

        epoch_match ==
            log[x][pos].epoch = entry.epoch

        log_updated == [log EXCEPT ![x][pos] = entry]

        on_update ==
            IF epoch_match THEN
                log' = log_updated
            ELSE
                log' = [log_updated EXCEPT ![x] = SubSeq(@, 1, pos)]
    IN
    /\ isFollowerOf(l, x)
    /\ pos <= Len(log[l])
    /\ pos > valid_log_pos[x]
    /\ followerLogUpToDate(l, x, pos)

    /\ valid_log_pos' = [valid_log_pos EXCEPT ![x] = pos]
    /\ IF pos > Len(log[x])
        THEN on_append
        ELSE on_update

    /\ UNCHANGED commit_pos
    /\ UNCHANGED god_log

    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced

    /\ configUnchanged

----------------------------------------------------------------------

SyncLatestLogPos(l, x) ==
    LET
        pos_map == leader_pos_map[l]
        pos == pos_map[x]

        base_cond ==
            /\ pos >= valid_log_pos[x]

        allow_cond ==
            /\ base_cond
            /\ \/ Len(log[x]) > pos
               \/ pos > valid_log_pos[x]
    IN
    /\ isFollowerOf(l, x)
    /\ pos = Len(log[l]) \* is last log entry
    /\ x \in leader_syncing[l]
    /\ followerLogUpToDate(l, x, pos + 1)
    /\ allow_cond

    /\ log' = [log EXCEPT ![x] = SubSeq(@, 1, pos)]
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![x] = pos]

    /\ UNCHANGED commit_pos
    /\ UNCHANGED god_log

    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced

    /\ configUnchanged

----------------------------------------------------------------------

SyncFollowerEpoch(l, x) ==
    /\ isLocalLeader(l)
    /\ x \in getFollowerSet(l)
    /\ local_epoch[x] < local_epoch[l]

    /\ local_epoch' = [local_epoch EXCEPT ![x] = local_epoch[l]]

    /\ leader_pos_map' = [leader_pos_map EXCEPT ![x] = nil]
    /\ follower_commit_map' = [follower_commit_map EXCEPT ![x] = nil]
    /\ leader_syncing' = [leader_syncing EXCEPT ![x] = {}]
    /\ leader_need_add' = [leader_need_add EXCEPT ![x] = {}]
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![x] = commit_pos[x]]
    /\ is_leader' = [is_leader EXCEPT ![x] = FALSE]
    /\ leader_ready_pos' = [leader_ready_pos EXCEPT ![x] = nil]

    /\ updateLeaderIsReady(x)
    /\ updateLeaderRunners(x)

    /\ UNCHANGED log
    /\ UNCHANGED commit_pos
    /\ UNCHANGED god_log
    /\ UNCHANGED num_action
    /\ UNCHANGED retention_pos
    /\ UNCHANGED local_config
    /\ UNCHANGED global_config

----------------------------------------------------------------------

copyFromLeader(var, l, x) ==
    var' = [var EXCEPT ![x] = var[l]]

CopyFullDBToFollower(l, x) ==
    LET
        pos_map == leader_pos_map[l]
        pos == pos_map[x] + 1
    IN
    /\ isFollowerOf(l, x)
    /\ ~followerLogUpToDate(l, x, pos)

    /\ copyFromLeader(commit_pos, l, x)
    /\ copyFromLeader(local_config, l, x)
    /\ copyFromLeader(local_epoch, l, x)
    /\ copyFromLeader(retention_pos, l, x)
    /\ copyFromLeader(valid_log_pos, l, x)
    /\ copyFromLeader(log, l, x)
    /\ copyFromLeader(follower_synced, l, x)

    \* in-mem only fields
    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners

    /\ UNCHANGED god_log

    /\ UNCHANGED num_action
    /\ UNCHANGED global_config

----------------------------------------------------------------------

UpdateLeaderPosMap(l, x) ==
    LET
        pos == valid_log_pos[x]
        pos_map == leader_pos_map[l]

        new_follower_commit == Min({commit_pos[l], commit_pos[x]})

        extra_allow_conds ==
            \/ x \in leader_syncing[l]
            \/ follower_commit_map[l][x] < new_follower_commit

        allow_cond ==
            \/ pos > pos_map[x]
            \/ /\ pos = pos_map[x]
               /\ extra_allow_conds

        update_follower_commit ==
            IF follower_commit_map[l][x] < new_follower_commit THEN
                follower_commit_map' = [follower_commit_map EXCEPT
                    ![l][x] = new_follower_commit
                ]
            ELSE
                UNCHANGED follower_commit_map

        is_last_entry ==
            /\ pos = Len(log[x])
            /\ x \in leader_syncing[l]

        clear_syncing ==
            leader_syncing' = [leader_syncing EXCEPT ![l] = @ \ {x}]
    IN
    /\ isFollowerOf(l, x)
    /\ allow_cond

    /\ leader_pos_map' = [leader_pos_map EXCEPT ![l][x] = pos]
    /\ update_follower_commit

    /\ UNCHANGED log
    /\ configUnchanged
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos

    /\ updateCommitPos(l, getEffectiveISR(l))
    /\ IF is_last_entry THEN
            /\ clear_syncing
        ELSE
            /\ UNCHANGED leader_syncing
    /\ updateLeaderNeedAdd(l, local_config[l])
    /\ updateLeaderRunners(l)
    /\ updateLeaderIsReady(l)

    /\ UNCHANGED valid_log_pos

----------------------------------------------------------------------

FollowerSyncCommitPos(l, x) ==
    LET
        pos == commit_pos[l]
        new_valid_pos == Max({valid_log_pos[x], pos})
    IN
    /\ isFollowerOf(l, x)
    /\ pos > commit_pos[x]
    /\ pos <= valid_log_pos[x]

    /\ commit_pos' = [commit_pos EXCEPT ![x] = pos]
    /\ valid_log_pos' = [valid_log_pos EXCEPT ![x] = new_valid_pos]

    /\ UNCHANGED log
    /\ UNCHANGED god_log
    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced
    /\ configUnchanged

----------------------------------------------------------------------

UpdateGlobalConfig(nodes) ==
    LET
        old_nodes == global_config.isr \union global_config.adding

        old_isr == global_config.isr
        new_isr == old_isr \intersect nodes

        new_adding == nodes \ new_isr

        leader_unchanged ==
            global_config.leader \in new_isr

        update_member_only ==
            global_config' = [global_config EXCEPT
                !.isr = new_isr,
                !.adding = new_adding,
                !.revision = @ + 1
            ]

        update_leader(l) ==
            global_config' = [
                epoch |-> global_config.epoch + 1,
                isr |-> new_isr,
                adding |-> new_adding,
                leader |-> l,
                revision |-> global_config.revision + 1
            ]
    IN
    /\ allowAction
    /\ nodes # old_nodes
    /\ new_isr # {}

    /\ IF leader_unchanged
        THEN update_member_only
        ELSE \E l \in new_isr: update_leader(l)

    /\ UNCHANGED commit_pos
    /\ UNCHANGED retention_pos
    /\ UNCHANGED log
    /\ UNCHANGED god_log

    /\ UNCHANGED local_config
    /\ UNCHANGED local_epoch
    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED valid_log_pos

----------------------------------------------------------------------

AddToGlobalISR(l, x) ==
    /\ isLocalLeader(l)
    /\ local_config[l].revision = global_config.revision
    /\ x \in leader_need_add[l]

    /\ leader_need_add' = [leader_need_add EXCEPT ![l] = @ \ {x}]
    /\ local_config' = [local_config EXCEPT
            ![l].adding = @ \ {x},
            ![l].isr = @ \union {x}
        ]
    /\ global_config' = [global_config EXCEPT
            !.adding = @ \ {x},
            !.isr = @ \union {x},
            !.revision = @ + 1
        ]

    /\ UNCHANGED log
    /\ UNCHANGED god_log
    /\ UNCHANGED local_epoch
    /\ UNCHANGED commit_pos
    /\ UNCHANGED num_action
    /\ UNCHANGED valid_log_pos
    /\ UNCHANGED retention_pos
    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced

----------------------------------------------------------------------

DeleteOldLog(n) ==
    LET
        new_pos == retention_pos[n] + 1

        allow_cond ==
            isLocalLeader(n) =>
                \A x \in DOMAIN leader_pos_map[n]:
                    leader_pos_map[n][x] >= new_pos

        when_pos_invalid ==
            /\ UNCHANGED log
    IN
    /\ new_pos <= commit_pos[n]
    /\ allow_cond

    /\ retention_pos' = [retention_pos EXCEPT ![n] = new_pos]
    /\ IF new_pos > 1
        THEN log' = [log EXCEPT ![n][new_pos - 1] = nil]
        ELSE UNCHANGED log

    /\ UNCHANGED commit_pos
    /\ UNCHANGED god_log

    /\ UNCHANGED leader_pos_map
    /\ UNCHANGED follower_commit_map
    /\ UNCHANGED leader_need_add
    /\ UNCHANGED leader_syncing
    /\ UNCHANGED valid_log_pos
    /\ UNCHANGED is_leader
    /\ UNCHANGED leader_ready_pos
    /\ UNCHANGED leader_is_ready
    /\ UNCHANGED leader_runners
    /\ UNCHANGED follower_synced

    /\ UNCHANGED num_action
    /\ UNCHANGED local_epoch
    /\ UNCHANGED local_config
    /\ UNCHANGED global_config

----------------------------------------------------------------------

TerminateCond ==
    LET
        leader == global_config.leader
        isr == global_config.isr
    IN
    /\ num_action = max_num_action
    /\ global_config.adding = {}
    /\ Len(log[leader]) = commit_pos[leader]
    /\ leader_need_add[leader] = {}
    /\ leader_syncing[leader] = {}
    /\ \A n \in isr:
        /\ local_config[n] # nil
        /\ local_config[n] = global_config
        /\ local_epoch[n] = global_config.epoch
        /\ Len(log[n]) = commit_pos[n]
        /\ commit_pos[n] = commit_pos[leader]

    /\ is_leader[leader]
    /\ \A x \in DOMAIN leader_pos_map[leader]:
        /\ commit_pos[leader] = leader_pos_map[leader][x]
        /\ commit_pos[leader] = follower_commit_map[leader][x]

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

----------------------------------------------------------------------

Next ==
    \/ \E n \in Node:
        \/ SyncConfig(n)
        \/ DeleteOldLog(n)
        \/ RestartNode(n)
    \/ \E n \in Node, v \in Value:
        \/ AddLogEntry(n, v)
    \/ \E l, x \in Node:
        \/ SyncLogEntry(l, x)
        \/ SyncLatestLogPos(l, x)
        \/ SyncFollowerEpoch(l, x)
        \/ CopyFullDBToFollower(l, x)
        \/ UpdateLeaderPosMap(l, x)
        \/ FollowerSyncCommitPos(l, x)
        \/ AddToGlobalISR(l, x)
    \/ \E nodes \in NonEmpty(Node):
        \/ UpdateGlobalConfig(nodes)
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

----------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

--------------------

isValidConfig(conf) ==
    /\ conf.leader \in conf.isr
    /\ conf.isr \intersect conf.adding = {}

ConfigInv ==
    /\ isValidConfig(global_config)
    /\ \A n \in Node:
        local_config[n] # nil => isValidConfig(local_config[n])

--------------------

LeaderPosMapInv ==
    \A n \in Node:
        /\ isLocalLeader(n) <=> leader_pos_map[n] # nil
        /\ isLocalLeader(n) <=> follower_commit_map[n] # nil

--------------------

LeaderPosMapDomainInv ==
    \A n \in Node:
        LET
            conf == local_config[n]
            expected == getConfFollowers(n, conf)
        IN
        isLocalLeader(n) =>
            /\ DOMAIN leader_pos_map[n] = expected
            /\ DOMAIN follower_commit_map[n] = expected

--------------------

LeaderCommitPosInv ==
    \A n \in Node:
        LET
            self_pos == Len(log[n])
            pos_map == leader_pos_map[n]

            check_set == getEffectiveISR(n) \ {n}
            pos_list == {pos_map[x]: x \in check_set}

            expected == Min({self_pos} \union pos_list)
        IN
        /\ isLocalLeader(n) => commit_pos[n] = expected

--------------------

NodeLogPosInv ==
    \A n \in Node:
        /\ commit_pos[n] <= Len(log[n])
        /\ valid_log_pos[n] <= Len(log[n])
        /\ valid_log_pos[n] >= commit_pos[n]
        /\ retention_pos[n] <= commit_pos[n]

--------------------

FollowerInv ==
    \A n \in Node:
        ~isLocalLeader(n) =>
            /\ leader_need_add[n] = {}
            /\ leader_syncing[n] = {}
            /\ leader_ready_pos[n] = nil

--------------------

LeaderInv ==
    \A n \in Node:
        isLocalLeader(n) =>
            /\ leader_need_add[n] \subseteq local_config[n].adding
            /\ leader_syncing[n] \subseteq getFollowerSet(n)
            /\ n \notin leader_syncing[n]
            /\ valid_log_pos[n] = Len(log[n])
            /\ leader_ready_pos[n] # nil

--------------------

LocalEpochInv ==
    \A n \in Node:
        local_config[n] # nil => local_config[n].epoch <= local_epoch[n]

--------------------

GodLogMatchISR ==
    \A n \in Node:
        LET
            from_pos == Max({retention_pos[n], 1})

            log1 == SubSeq(god_log, from_pos, Len(god_log))
            log2 == SubSeq(log[n], from_pos, Len(god_log))
        IN
        n \in global_config.isr =>
            /\ Len(god_log) <= Len(log[n])
            /\ log1 = log2

--------------------

GodLogLenMatchCommitPos ==
    \A n \in Node:
        isLocalLeader(n) =>
            commit_pos[n] <= Len(god_log)

--------------------

LogPosInv ==
    \A n \in Node:
        \A pos \in DOMAIN log[n]:
            log[n][pos] # nil => log[n][pos].pos = pos

--------------------

FollowerValidLogMatching ==
    \A l \in Node, x \in Node:
        LET
            end_pos == valid_log_pos[x]
            from_pos == Max({retention_pos[l], retention_pos[x], 1})

            leader_log == SubSeq(log[l], from_pos, end_pos)
            follower_log == SubSeq(log[x], from_pos, end_pos)
        IN
        isFollowerOf(l, x) =>
            /\ valid_log_pos[x] <= Len(log[l])
            /\ leader_log = follower_log

--------------------

LeaderNeedAddAndSyncingNodes ==
    \A n \in Node:
        leader_need_add[n] \intersect leader_syncing[n] = {}

--------------------

LeaderNeedAddSetMatchLeaderPos ==
    \A n \in Node:
        LET
            pre_cond ==
                /\ isLocalLeader(n)
                /\ leader_syncing[n] = {}

            pos_map == leader_pos_map[n]

            adding_set ==
                local_config[n].adding \ leader_need_add[n]

            cond ==
                \A x \in adding_set:
                    /\ pos_map[x] < commit_pos[n]
        IN
            pre_cond => cond

--------------------

getNullEpoch(e) ==
    IF e = nil
        THEN 0
        ELSE e.epoch

LogPosAndEpochInv ==
    \A n \in Node:
        \A i, j \in DOMAIN log[n]:
            i < j => getNullEpoch(log[n][i]) <= getNullEpoch(log[n][j])

--------------------

WhenLeaderSyncingEmptyInv ==
    \A l \in Node:
        LET
            pre_cond ==
                /\ isLocalLeader(l)
                /\ leader_syncing[l] = {}

            from_pos(x) == Max({retention_pos[l], retention_pos[x]}) + 1

            cond ==
                \A x \in Node:
                    isFollowerOf(l, x) =>
                        /\ IsSubSeq(from_pos(x), log[x], log[l])
                        /\ Len(log[x]) = valid_log_pos[x]
        IN
        pre_cond => cond

--------------------

commitPosNeverDecStep ==
    \A n \in Node: commit_pos[n] <= commit_pos'[n]

CommitPosNeverDec ==
    [][commitPosNeverDecStep]_commit_pos

--------------------

LeaderPosMapAndRetentionLogPos ==
    \A l \in Node:
        LET
            cond ==
                \A x \in getFollowerSet(l):
                    leader_pos_map[l][x] >= retention_pos[l]
        IN
        isLocalLeader(l) => cond

--------------------

LogNullAndRetentionPosInv ==
    \A n \in Node:
        \A pos \in DOMAIN log[n]:
            pos >= retention_pos[n] <=> log[n][pos] # nil

--------------------

IsLeaderVarInv ==
    \A n \in Node:
        isLocalLeader(n) <=> is_leader[n]

--------------------

LeaderIsReadyInv ==
    \A n \in Node:
        LET
            left_cond == leader_is_ready[n]

            right_cond ==
                /\ isLocalLeader(n)
                /\ leader_ready_pos[n] <= commit_pos[n]
                /\ local_config[n].isr \intersect leader_syncing[n] = {}
        IN
        /\ left_cond <=> right_cond

--------------------

LeaderFollowerCommitMapInv ==
    \A l \in Node:
        LET
            cond ==
                \A x \in DOMAIN follower_commit_map[l]:
                    /\ follower_commit_map[l][x] <= leader_pos_map[l][x]
                    /\ follower_commit_map[l][x] <= commit_pos[l]
        IN
        isLocalLeader(l) => cond

--------------------

LeaderRunnersInv ==
    \A l \in Node:
        LET
            follower_set == getFollowerSet(l)

            last_pos == Len(log[l])

            is_running(x) ==
                \/ leader_pos_map[l][x] < last_pos
                \/ follower_commit_map[l][x] < commit_pos[l]
                \/ x \in leader_syncing[l]

            runner_set == {x \in follower_set: is_running(x)}
        IN
        IF isLocalLeader(l) THEN
            leader_runners[l] = runner_set
        ELSE
            leader_runners[l] = {}

--------------------

LeaderRunnersAndSyncingInv ==
    \A n \in Node:
        leader_syncing[n] \subseteq leader_runners[n]

--------------------

LeaderRunnersAndFollowerSynced ==
    \A n \in Node:
        LET
            cond ==
                /\ follower_synced[n] <=> leader_runners[n] = {}
                /\ follower_synced[n] => leader_is_ready[n]
        IN
        isLocalLeader(n) => cond

--------------------

====

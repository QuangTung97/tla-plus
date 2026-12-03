------ MODULE InMemLog ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Value, max_num_action, nil

VARIABLES
    num_action,
    ref_log, db_log, mem_log,
    ref_retention, db_retention, mem_last_db_pos,
    mem_after_pos, mem_last_pos,
    insert_list, update_list, new_value_map,
    need_sync

db_vars == <<
    db_log, db_retention, mem_last_db_pos
>>

mem_vars == <<
    mem_log, mem_after_pos, mem_last_pos,
    insert_list, update_list, new_value_map
>>

vars == <<
    num_action,
    ref_log,
    ref_retention,
    need_sync,
    mem_vars,
    db_vars
>>

---------------------------------------------------------------

Null(S) == S \union {nil}

Max(S) == CHOOSE x \in S: \A y \in S: x >= y

ASSUME Max({11, 12, 13}) = 13

Min(S) == CHOOSE x \in S: \A y \in S: x <= y

ASSUME Min({11, 12, 13}) = 11

Range(f) == {f[x]: x \in DOMAIN f}

---------------------------------------------------------------

mem_size == 3

LogPos == 0..max_num_action

PositivePos == 1..max_num_action

LogEntry == [
    pos: LogPos,
    value: Value
]

---------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action

    /\ ref_log \in Seq(Null(LogEntry))
    /\ db_log \in Seq(Null(LogEntry))
    /\ mem_log \in [1..mem_size -> Null(LogEntry)]

    /\ ref_retention \in LogPos
    /\ db_retention \in LogPos

    /\ mem_after_pos \in LogPos
    /\ mem_last_pos \in LogPos
    /\ mem_last_db_pos \in LogPos

    /\ insert_list \in Seq(LogPos)
    /\ update_list \in Seq(LogPos)
    /\ new_value_map \in [PositivePos -> Null(Value)]

    /\ need_sync \in BOOLEAN

Init ==
    /\ num_action = 0

    /\ ref_log = <<>>
    /\ db_log = <<>>
    /\ mem_log = [x \in 1..mem_size |-> nil]

    /\ ref_retention = 0
    /\ db_retention = 0
    /\ mem_after_pos = 0
    /\ mem_last_pos = 0
    /\ mem_last_db_pos = 0

    /\ insert_list = <<>>
    /\ update_list = <<>>
    /\ new_value_map = [p \in PositivePos |-> nil]

    /\ need_sync = FALSE

---------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

-------------------------

posToMemIndex(pos) ==
    ((pos - 1) % mem_size) + 1

-------------------------

ASSUME posToMemIndex(1) = 1
ASSUME posToMemIndex(3) = 3
ASSUME posToMemIndex(4) = 1

-------------------------

appendToUpdateList(pos) ==
    IF pos \in Range(update_list) THEN
        UNCHANGED update_list
    ELSE
        update_list' = Append(update_list, pos)

---------------------------------------------------------------

InsertLogEntry(v) ==
    LET
        pos == Len(ref_log) + 1
        entry == [
            pos |-> pos,
            value |-> v
        ]
        index == posToMemIndex(pos)

        change_list ==
            IF pos <= mem_last_db_pos THEN
                /\ appendToUpdateList(pos)
                /\ UNCHANGED insert_list
            ELSE
                /\ insert_list' = Append(insert_list, pos)
                /\ UNCHANGED update_list
    IN
    /\ allowAction

    /\ ref_log' = Append(ref_log, entry)
    /\ mem_log' = [mem_log EXCEPT ![index] = entry]

    /\ need_sync' = TRUE
    /\ mem_last_pos' = pos
    /\ mem_after_pos' = Max({mem_after_pos, pos - mem_size})

    /\ change_list
    /\ new_value_map' = [new_value_map EXCEPT ![pos] = v]

    /\ UNCHANGED ref_retention
    /\ UNCHANGED db_vars

---------------------------------------------------------------

minLogPos == Max({ref_retention, 1})

doUpdateLogEntry(pos, v) ==
    LET
        need_update_db ==
            Len(insert_list) > 0 =>
                pos < insert_list[1]


        need_update_mem ==
            pos > mem_after_pos

        index == posToMemIndex(pos)

        update_mem_log ==
            mem_log' = [mem_log EXCEPT ![index].value = v]
    IN
    /\ ref_log[pos].value # v

    /\ ref_log' = [ref_log EXCEPT ![pos].value = v]
    /\ need_sync' = TRUE

    /\ IF need_update_db
        THEN appendToUpdateList(pos)
        ELSE UNCHANGED update_list

    /\ new_value_map' = [new_value_map EXCEPT ![pos] = v]
    /\ IF need_update_mem
        THEN update_mem_log
        ELSE UNCHANGED mem_log

    /\ UNCHANGED insert_list
    /\ UNCHANGED mem_after_pos
    /\ UNCHANGED mem_last_pos

UpdateLogEntry(v) ==
    /\ allowAction
    /\ \E pos \in minLogPos..mem_last_pos:
        doUpdateLogEntry(pos, v)

    /\ UNCHANGED ref_retention
    /\ UNCHANGED db_vars

---------------------------------------------------------------

doDeleteBeforePos(pos) ==
    LET
        update_fn(x, old) ==
            IF x < pos
                THEN nil
                ELSE old
    IN
    /\ ref_retention' = pos
    /\ need_sync' = TRUE
    /\ ref_log' = [x \in DOMAIN ref_log |-> update_fn(x, ref_log[x])]
    /\ mem_after_pos' = Max({mem_after_pos, ref_retention' - 1})

    /\ UNCHANGED mem_log
    /\ UNCHANGED new_value_map
    /\ UNCHANGED mem_last_pos
    /\ UNCHANGED insert_list
    /\ UNCHANGED update_list

DeleteBeforePos ==
    /\ allowAction
    /\ \E pos \in (ref_retention + 1)..mem_last_pos:
        doDeleteBeforePos(pos)
    /\ UNCHANGED db_vars

---------------------------------------------------------------

doDeleteFromPos(pos) ==
    LET
        keep_fn(x) == x < pos
    IN
    /\ ref_log' = SubSeq(ref_log, 1, pos - 1)
    /\ need_sync' = TRUE
    /\ mem_last_pos' = pos - 1
    /\ mem_after_pos' = Min({mem_after_pos, mem_last_pos'})
    /\ insert_list' = SelectSeq(insert_list, keep_fn)
    /\ update_list' = SelectSeq(update_list, keep_fn)

    /\ UNCHANGED ref_retention
    /\ UNCHANGED mem_log
    /\ UNCHANGED new_value_map

DeleteFromPos ==
    /\ allowAction
    /\ \E pos \in (ref_retention + 1)..mem_last_pos:
        doDeleteFromPos(pos)
    /\ UNCHANGED db_vars

---------------------------------------------------------------

RestartMemLog ==
    /\ allowAction

    /\ mem_after_pos' = mem_last_pos

    /\ UNCHANGED mem_last_pos
    /\ UNCHANGED mem_log
    /\ UNCHANGED need_sync
    /\ UNCHANGED <<insert_list, update_list, new_value_map>>
    /\ UNCHANGED <<ref_log, ref_retention>>
    /\ UNCHANGED db_vars

---------------------------------------------------------------

SyncToDB ==
    LET
        entry_of(pos) == [
            pos |-> pos,
            value |-> new_value_map[pos]
        ]

        insert_entries == [
            i \in DOMAIN insert_list |-> entry_of(insert_list[i])
        ]

        db_after_insert == db_log \o insert_entries

        update_fn(pos, old) ==
            IF pos \in Range(update_list)
                THEN [old EXCEPT !.value = new_value_map[pos]]
                ELSE old

        db_updated == [
            pos \in DOMAIN db_after_insert |->
                update_fn(pos, db_after_insert[pos])
        ]

        delete_fn(pos, old) ==
            IF pos < ref_retention
                THEN nil
                ELSE old

        db_deleted == [
            pos \in DOMAIN db_updated |->
                delete_fn(pos, db_updated[pos])
        ]

        db_truncated == SubSeq(db_deleted, 1, mem_last_pos)
    IN
    /\ need_sync
    /\ need_sync' = FALSE

    /\ insert_list' = <<>>
    /\ update_list' = <<>>
    /\ new_value_map' = [pos \in PositivePos |-> nil]

    /\ db_log' = db_truncated
    /\ db_retention' = ref_retention
    /\ mem_last_db_pos' = Len(db_log')

    /\ UNCHANGED mem_log
    /\ UNCHANGED mem_after_pos
    /\ UNCHANGED mem_last_pos

    /\ UNCHANGED num_action
    /\ UNCHANGED <<ref_log, ref_retention>>

---------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ need_sync = FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------

Next ==
    \/ \E v \in Value:
        \/ InsertLogEntry(v)
        \/ UpdateLogEntry(v)
    \/ DeleteBeforePos
    \/ DeleteFromPos
    \/ RestartMemLog
    \/ SyncToDB
    \/ Terminated

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------

MemPosInv ==
    /\ mem_after_pos + mem_size >= mem_last_pos
    /\ mem_after_pos <= mem_last_pos
    /\ mem_last_pos = Len(ref_log)
    /\ mem_after_pos + 1 >= ref_retention

-------------------------

RefMatchDBWhenSynced ==
    ~need_sync =>
        /\ ref_log = db_log
        /\ ref_retention = db_retention

-------------------------

UpdateListNotIntersectInsertList ==
    Range(insert_list) \intersect Range(update_list) = {}

-------------------------

MemLogMatchRefLog ==
    \A pos \in minLogPos..Len(ref_log):
        pos > mem_after_pos =>
            ref_log[pos] = mem_log[posToMemIndex(pos)]

-------------------------

RefLogAndRetentionInv ==
    \A pos \in DOMAIN ref_log:
        pos < ref_retention <=> ref_log[pos] = nil

-------------------------

InsertListInv ==
    Cardinality(Range(insert_list)) = Len(insert_list)

-------------------------

UpdateListInv ==
    Cardinality(Range(update_list)) = Len(update_list)

-------------------------

MemLastDBPosInv ==
    mem_last_db_pos = Len(db_log)

====

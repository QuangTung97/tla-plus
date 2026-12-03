------ MODULE InMemLog ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Value, max_num_action, nil

VARIABLES
    num_action,
    ref_log, db_log, mem_log,
    ref_retention, db_retention,
    mem_retention, mem_after_pos, mem_last_pos,
    need_sync

db_vars == <<
    db_log, db_retention
>>

mem_vars == <<
    mem_log, mem_retention,
    mem_after_pos, mem_last_pos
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

---------------------------------------------------------------

mem_size == 3

LogPos == 0..9

LogEntry == [
    pos: LogPos,
    value: Value
]

---------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action

    /\ ref_log \in Seq(LogEntry)
    /\ db_log \in Seq(LogEntry)
    /\ mem_log \in [1..mem_size -> Null(LogEntry)]

    /\ ref_retention \in LogPos
    /\ db_retention \in LogPos

    /\ mem_retention \in LogPos
    /\ mem_after_pos \in LogPos
    /\ mem_last_pos \in LogPos

    /\ need_sync \in BOOLEAN

Init ==
    /\ num_action = 0

    /\ ref_log = <<>>
    /\ db_log = <<>>
    /\ mem_log = [x \in 1..mem_size |-> nil]

    /\ ref_retention = 0
    /\ db_retention = 0
    /\ mem_retention = 0
    /\ mem_after_pos = 0
    /\ mem_last_pos = 0

    /\ need_sync = FALSE

---------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

posToMemIndex(pos) ==
    ((pos - 1) % mem_size) + 1

ASSUME posToMemIndex(1) = 1
ASSUME posToMemIndex(3) = 3
ASSUME posToMemIndex(4) = 1

---------------------------------------------------------------

InsertLogEntry(v) ==
    LET
        pos == Len(ref_log) + 1
        entry == [
            pos |-> pos,
            value |-> v
        ]
        index == posToMemIndex(pos)
    IN
    /\ allowAction

    /\ ref_log' = Append(ref_log, entry)
    /\ mem_log' = [mem_log EXCEPT ![index] = entry]
    /\ need_sync' = TRUE
    /\ mem_last_pos' = pos
    /\ mem_after_pos' = Max({mem_after_pos, pos - mem_size})

    /\ UNCHANGED mem_retention
    /\ UNCHANGED ref_retention

    /\ UNCHANGED db_vars

---------------------------------------------------------------

Terminated ==
    /\ FALSE
    /\ UNCHANGED vars

---------------------------------------------------------------

Next ==
    \/ \E v \in Value:
        \/ InsertLogEntry(v)
    \/ Terminated

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------

MemPosInv ==
    /\ mem_after_pos + mem_size >= mem_last_pos
    /\ mem_after_pos <= mem_last_pos
    /\ mem_retention <= mem_after_pos
    /\ mem_last_pos = Len(ref_log)

====

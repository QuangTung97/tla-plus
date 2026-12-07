---- MODULE CmdCore ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Value, max_num_action, nil

VARIABLES
    is_leader, epoch, db_log, commit_pos,
    num_action, cmd_buffer, cmd_sema_list,
    cmd_current_sema, db_locked,
    pc, local_log

local_vars == <<
    pc, local_log
>>

vars == <<
    is_leader, epoch, db_log, commit_pos,
    num_action, cmd_buffer, cmd_sema_list,
    cmd_current_sema, db_locked,
    local_vars
>>

----------------------------------------------------------------------------

MapSeq(s, fn(_)) ==
    [i \in DOMAIN s |-> fn(s[i])]

----------------------------------------------------------------------------

LogPos == 0..9

Epoch == 10..19

Sema == 0..9

LogEntry == [
    epoch: Epoch,
    value: Value
]

PC == {
    "Init", "LockDB", "ClearCmdBuffer",
    "AddToDBLog", "WaitCommitPos"
}

----------------------------------------------------------------------------

TypeOK ==
    /\ is_leader \in BOOLEAN
    /\ epoch \in Epoch
    /\ db_log \in Seq(LogEntry)
    /\ commit_pos \in LogPos

    /\ num_action \in 0..max_num_action
    /\ cmd_buffer \in Seq(Value)
    /\ cmd_sema_list \in [1..2 -> Sema]
    /\ cmd_current_sema \in (DOMAIN cmd_sema_list)
    /\ db_locked \in 0..1

    /\ pc \in [Node -> PC]
    /\ local_log \in [Node -> Seq(LogEntry)]

Init ==
    /\ is_leader = FALSE
    /\ epoch = 10
    /\ db_log = <<>>
    /\ commit_pos = 0

    /\ num_action = 0
    /\ cmd_buffer = <<>>
    /\ cmd_sema_list = [i \in 1..2 |-> 0]
    /\ cmd_current_sema = 1
    /\ db_locked = 0

    /\ pc = [n \in Node |-> "Init"]
    /\ local_log = [n \in Node |-> <<>>]

----------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

setLocal(n, var, x) ==
    var' = [var EXCEPT ![n] = x]

----------------------------------------------------------------------------

ChangeLeader ==
    LET
        to_leader ==
            /\ is_leader' = TRUE

        to_follower ==
            /\ is_leader' = FALSE \* TODO clear cmd buffer
    IN
    /\ allowAction
    /\ epoch' = epoch + 1
    /\ IF is_leader
        THEN to_follower
        ELSE to_leader

    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED local_vars
    /\ UNCHANGED <<db_log, commit_pos>>
    /\ UNCHANGED db_locked

----------------------------------------------------------------------------

AddCommand(n, v) ==
    /\ allowAction
    /\ is_leader
    /\ pc[n] = "Init"

    /\ goto(n, "LockDB")
    /\ cmd_buffer' = Append(cmd_buffer, v)
    /\ cmd_sema_list' = [cmd_sema_list EXCEPT ![cmd_current_sema] = @ + 1]
    \* TODO get epoch

    /\ UNCHANGED local_log
    /\ UNCHANGED cmd_current_sema
    /\ UNCHANGED db_locked
    /\ UNCHANGED <<is_leader, epoch>>
    /\ UNCHANGED <<db_log, commit_pos>>

----------------------------------------------------------------------------

LockDB(n) ==
    /\ pc[n] = "LockDB"
    /\ db_locked = 0
    /\ db_locked' = db_locked + 1
    /\ goto(n, "ClearCmdBuffer")

    /\ UNCHANGED local_log
    /\ UNCHANGED num_action
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED <<is_leader, epoch>>
    /\ UNCHANGED <<db_log, commit_pos>>

----------------------------------------------------------------------------

ClearCmdBuffer(n) ==
    LET
        i == cmd_current_sema
        next_index == (i % 2) + 1

        map_fn(v) == [
            epoch |-> epoch,
            value |-> v
        ]

        mem_log == MapSeq(cmd_buffer, map_fn)
    IN
    /\ pc[n] = "ClearCmdBuffer"
    /\ goto(n, "AddToDBLog")
    \* TODO check epoch

    /\ cmd_buffer' = <<>>
    /\ cmd_current_sema' = next_index
    /\ local_log' = [local_log EXCEPT ![n] = mem_log]

    /\ UNCHANGED db_locked
    /\ UNCHANGED num_action
    /\ UNCHANGED cmd_sema_list
    /\ UNCHANGED <<is_leader, epoch>>
    /\ UNCHANGED <<db_log, commit_pos>>

----------------------------------------------------------------------------

AddToDBLog(n) ==
    /\ pc[n] = "AddToDBLog"

    /\ db_log' = db_log \o local_log[n] \* TODO check epoch
    /\ setLocal(n, local_log, <<>>)
    /\ goto(n, "WaitCommitPos")

    /\ UNCHANGED num_action
    /\ UNCHANGED db_locked
    /\ UNCHANGED commit_pos
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED <<is_leader, epoch>>

----------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ db_locked = 0
    /\ \A n \in Node:
        /\ pc[n] = "Init"
    /\ \A i \in DOMAIN cmd_sema_list:
        /\ cmd_sema_list[i] = 0

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

----------------------------------------------------------------------------

Next ==
    \/ ChangeLeader
    \/ \E n \in Node, v \in Value:
        \/ AddCommand(n, v)
    \/ \E n \in Node:
        \/ LockDB(n)
        \/ ClearCmdBuffer(n)
        \/ AddToDBLog(n)
    \/ Terminated

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

====

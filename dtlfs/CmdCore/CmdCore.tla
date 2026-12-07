---- MODULE CmdCore ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Value, max_num_action, nil

VARIABLES
    is_leader, epoch, db_log, commit_pos,
    num_action, cmd_buffer,
    pc

local_vars == <<
    pc
>>

vars == <<
    is_leader, epoch, db_log, commit_pos,
    num_action, cmd_buffer,
    local_vars
>>

----------------------------------------------------------------------------

LogPos == 0..9

Epoch == 10..19

LogEntry == [
    epoch: Epoch,
    value: Value
]

PC == {"Init"}

----------------------------------------------------------------------------

TypeOK ==
    /\ is_leader \in BOOLEAN
    /\ epoch \in Epoch
    /\ db_log \in Seq(LogEntry)
    /\ commit_pos \in LogPos

    /\ num_action \in 0..max_num_action
    /\ cmd_buffer \in Seq(Value)

    /\ pc \in [Node -> PC]

Init ==
    /\ is_leader = FALSE
    /\ epoch = 10
    /\ db_log = <<>>
    /\ commit_pos = 0

    /\ num_action = 0
    /\ cmd_buffer = <<>>

    /\ pc = [n \in Node |-> "Init"]

----------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

----------------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

----------------------------------------------------------------------------

Next ==
    \/ Terminated

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

====

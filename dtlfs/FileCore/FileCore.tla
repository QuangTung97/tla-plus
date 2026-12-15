---- MODULE FileCore ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, File, max_num_action, nil

VARIABLES
    num_action, used_files,
    mem_file, db_file

vars == <<
    num_action, used_files,
    mem_file, db_file
>>

-------------------------------------------------------------------------

Null(S) == S \union {nil}

-------------------------------------------------------------------------

BlockNum == 1..3

Revision == 20..29

MemState == [
    revision: Revision
]

DBState == [
    revision: Revision
]

PC == {"Init"}

-------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ used_files \subseteq File
    /\ mem_file \in [File -> Null(MemState)]
    /\ db_file \in [File -> Null(DBState)]

Init ==
    /\ num_action = 0
    /\ used_files = {}
    /\ mem_file = [f \in File |-> nil]
    /\ db_file = [f \in File |-> nil]

-------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

-------------------------------------------------------------------------

-------------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

-------------------------------------------------------------------------

Next ==
    \/ Terminated

Spec == Init /\ [][Next]_vars

-------------------------------------------------------------------------

====

---- MODULE InMemProcess ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Key, max_num_action, nil

VARIABLES
    pc, local_key,
    state_map, num_action

local_vars == <<
    pc, local_key
>>

vars == <<
    state_map, num_action,
    local_vars
>>

-------------------------------------------------------------------------------

Null(S) == S \union {nil}

-------------------------------------------------------------------------------

PC == {"Init"}

-------------------------------------------------------------------------------

TypeOK ==
    /\ pc \in [Node -> PC]
    /\ local_key \in [Node -> Null(Key)]

    /\ state_map \in [Key -> Null(Nat)]
    /\ num_action \in 0..max_num_action

Init ==
    /\ pc = [n \in Node |-> "Init"]
    /\ local_key = [n \in Node |-> nil]

    /\ state_map = [k \in Key |-> nil]
    /\ num_action = 0

-------------------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

-------------------------------------------------------------------------------

Next ==
    \/ Terminated

Spec == Init /\ [][Next]_vars

-------------------------------------------------------------------------------

====

---- MODULE SystemRunner ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Key, max_num_action, max_wait_size, nil

VARIABLES
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_key_map

vars == <<
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_key_map
>>

ASSUME Cardinality(Node) >= Cardinality(Key)

---------------------------------------------------------------------------------

Null(S) == S \union {nil}

Range(f) == {f[x]: x \in DOMAIN f}

---------------------------------------------------------------------------------

Value == 21..29

PC == {"Terminated", "Ready", "Running", "BeforeFinish"}

SemaNum == 0..1

---------------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ state_map \in [Key -> Null(Value)]
    /\ last_value \in (Value \union {20})
    /\ waiting_nodes \subseteq Node

    /\ pc \in [Node -> PC]
    /\ node_sema \in [Node -> Null(SemaNum)]
    /\ running_map \in [Key -> Null(Node)]
    /\ node_key_map \in [Node -> Null(Key)]

Init ==
    /\ num_action = 0
    /\ state_map = [k \in Key |-> nil]
    /\ last_value = 20
    /\ waiting_nodes = {}

    /\ pc = [n \in Node |-> "Terminated"]
    /\ node_sema = [n \in Node |-> nil]
    /\ running_map = [k \in Key |-> nil]
    /\ node_key_map = [n \in Node |-> nil]

---------------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

setLocal(n, var, x) ==
    var' = [var EXCEPT ![n] = x]

---------------------------------------------------------------------------------

PutKey(k) ==
    LET
        do_nothing ==
            /\ UNCHANGED running_map
            /\ UNCHANGED node_key_map
            /\ UNCHANGED node_sema
            /\ UNCHANGED pc
            /\ UNCHANGED waiting_nodes

        new_thread(n) ==
            /\ waiting_nodes = {}
            /\ node_sema' = [node_sema EXCEPT ![n] = 1]
            /\ pc' = [pc EXCEPT ![n] = "Ready"]
            /\ UNCHANGED waiting_nodes

        reuse_thread(n) ==
            /\ n \in waiting_nodes
            /\ node_sema' = [node_sema EXCEPT ![n] = @ + 1]
            /\ waiting_nodes' = waiting_nodes \ {n}
            /\ UNCHANGED pc

        on_start(n) ==
            /\ n \notin Range(running_map)
            /\ running_map' = [running_map EXCEPT ![k] = n]
            /\ node_key_map' = [node_key_map EXCEPT ![n] = k]
            /\ \/ new_thread(n)
               \/ reuse_thread(n)
    IN
    /\ allowAction
    /\ last_value' = last_value + 1
    /\ state_map' = [state_map EXCEPT ![k] = last_value']
    /\ IF running_map[k] = nil
        THEN \E n \in Node: on_start(n)
        ELSE do_nothing


---------------------------------------------------------------------------------

DeleteKey(k) ==
    /\ allowAction
    /\ state_map[k] # nil

    /\ state_map' = [state_map EXCEPT ![k] = nil]

    /\ UNCHANGED running_map
    /\ UNCHANGED node_key_map
    /\ UNCHANGED node_sema
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED last_value
    /\ UNCHANGED pc

---------------------------------------------------------------------------------

RunJob(n) ==
    /\ pc[n] = "Ready"
    /\ node_sema[n] = 1

    /\ node_sema' = [node_sema EXCEPT ![n] = @ - 1]
    /\ pc' = [pc EXCEPT ![n] = "Running"]

    /\ UNCHANGED <<running_map, node_key_map>>
    /\ UNCHANGED state_map
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action

---------------------------------------------------------------------------------

BeforeFinish(n) ==
    /\ pc[n] = "Running"
    /\ pc' = [pc EXCEPT ![n] = "BeforeFinish"]

    /\ UNCHANGED node_sema
    /\ UNCHANGED <<running_map, node_key_map>>
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED state_map
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action

---------------------------------------------------------------------------------

FinishJob(n) ==
    LET
        k == node_key_map[n]

        on_reuse ==
            /\ pc' = [pc EXCEPT ![n] = "Ready"]
            /\ waiting_nodes' = waiting_nodes \union {n}
            /\ UNCHANGED node_sema

        on_finish ==
            /\ pc' = [pc EXCEPT ![n] = "Terminated"]
            /\ setLocal(n, node_sema, nil)
            /\ UNCHANGED waiting_nodes

        terminate ==
            /\ state_map[k] = nil
            /\ running_map' = [running_map EXCEPT ![k] = nil]
            /\ node_key_map' = [node_key_map EXCEPT ![n] = nil]
            /\ IF Cardinality(waiting_nodes) < max_wait_size
                THEN on_reuse
                ELSE on_finish
            /\ UNCHANGED num_action

        retry ==
            /\ allowAction
            /\ state_map[k] # nil
            /\ pc' = [pc EXCEPT ![n] = "Running"]
            /\ UNCHANGED <<running_map, node_key_map>>
            /\ UNCHANGED waiting_nodes
            /\ UNCHANGED node_sema
    IN
    /\ pc[n] = "BeforeFinish"
    /\ \/ terminate
       \/ retry

    /\ UNCHANGED state_map
    /\ UNCHANGED last_value

---------------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ \A n \in Node:
        LET
            on_running ==
                /\ node_sema[n] = 0
                /\ pc[n] \in {"BeforeFinish", "Ready"}

            on_terminated ==
                /\ node_sema[n] = nil
                /\ pc[n] = "Terminated"
        IN
        /\ node_sema[n] \in {nil, 0}
        /\ \/ on_running
           \/ on_terminated
    /\ \A k \in Key:
        /\ state_map[k] = nil <=> running_map[k] = nil

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------------------------

Next ==
    \/ \E k \in Key:
        \/ PutKey(k)
        \/ DeleteKey(k)
    \/ \E n \in Node:
        \/ RunJob(n)
        \/ BeforeFinish(n)
        \/ FinishJob(n)
    \/ Terminated

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------------

pcAllowRunStep ==
    LET
        pc_unchanged(n) ==
            /\ pc'[n] = pc[n]

        new_thread(n) ==
            /\ pc[n] = "Terminated"
            /\ pc'[n] = "Ready"

        run_job(n) ==
            /\ pc[n] = "Ready"
            /\ pc'[n] = "Running"

        before_finish(n) ==
            /\ pc[n] = "Running"
            /\ pc'[n] = "BeforeFinish"

        retry(n) ==
            /\ pc[n] = "BeforeFinish"
            /\ pc'[n] = "Running"

        to_queue(n) ==
            /\ pc[n] = "BeforeFinish"
            /\ pc'[n] = "Ready"

        finish(n) ==
            /\ pc[n] = "BeforeFinish"
            /\ pc'[n] = "Terminated"
    IN
    \A n \in Node:
        \/ new_thread(n)
        \/ run_job(n)
        \/ before_finish(n)
        \/ retry(n)
        \/ to_queue(n)
        \/ finish(n)
        \/ pc_unchanged(n)

PCAllowRunProperty ==
    [][pcAllowRunStep]_vars

-----------------------------

RunningMapMatchNodeKeyMap ==
    /\ \A k \in Key:
        LET n == running_map[k] IN
            n # nil => node_key_map[n] = k
    /\ \A n \in Node:
        LET k == node_key_map[n] IN
            k # nil => running_map[k] = n

-----------------------------

PutKeyEnableCond ==
    \A k \in Key:
        num_action < max_num_action => ENABLED PutKey(k)

-----------------------------

WaitingNodesInv ==
    \A n \in Node:
        n \in waiting_nodes => pc[n] = "Ready"

-----------------------------

WaitingNodesSize ==
    Cardinality(waiting_nodes) <= max_wait_size

-----------------------------

NodeSemaInv ==
    \A n \in Node:
        node_sema[n] = nil <=> pc[n] = "Terminated"

====

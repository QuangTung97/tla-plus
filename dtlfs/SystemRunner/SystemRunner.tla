---- MODULE SystemRunner ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Key, max_num_action, max_wait_size, nil

VARIABLES
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_kv_map, delay_keys

vars == <<
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_kv_map, delay_keys
>>

ASSUME Cardinality(Node) >= Cardinality(Key)

---------------------------------------------------------------------------------

Null(S) == S \union {nil}

Range(f) == {f[x]: x \in DOMAIN f}

---------------------------------------------------------------------------------

Value == 21..29

PC == {"Terminated", "Ready", "Running", "BeforeFinish"}

SemaNum == 0..1

KeyValue == [
    key: Key
]

---------------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ state_map \in [Key -> Null(Value)]
    /\ last_value \in (Value \union {20})
    /\ waiting_nodes \subseteq Node
    /\ delay_keys \subseteq Key

    /\ pc \in [Node -> PC]
    /\ node_sema \in [Node -> Null(SemaNum)]
    /\ running_map \in [Key -> Null(Node)]
    /\ node_kv_map \in [Node -> Null(KeyValue)]

Init ==
    /\ num_action = 0
    /\ state_map = [k \in Key |-> nil]
    /\ last_value = 20
    /\ waiting_nodes = {}
    /\ delay_keys = {}

    /\ pc = [n \in Node |-> "Terminated"]
    /\ node_sema = [n \in Node |-> nil]
    /\ running_map = [k \in Key |-> nil]
    /\ node_kv_map = [n \in Node |-> nil]

---------------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

setLocal(n, var, x) ==
    var' = [var EXCEPT ![n] = x]

---------------------------------------------------------------------------------

runNewThread(n) ==
    /\ waiting_nodes = {}
    /\ node_sema' = [node_sema EXCEPT ![n] = 1]
    /\ pc' = [pc EXCEPT ![n] = "Ready"]
    /\ UNCHANGED waiting_nodes

reuseExistedThread(n) ==
    /\ n \in waiting_nodes
    /\ node_sema' = [node_sema EXCEPT ![n] = @ + 1]
    /\ waiting_nodes' = waiting_nodes \ {n}
    /\ UNCHANGED pc

runOrReuseThread(n) ==
    \/ runNewThread(n)
    \/ reuseExistedThread(n)

---------------------------------------------------------------------------------

PutKey(k) ==
    LET
        do_nothing ==
            /\ UNCHANGED running_map
            /\ UNCHANGED node_kv_map
            /\ UNCHANGED node_sema
            /\ UNCHANGED pc
            /\ UNCHANGED waiting_nodes
            /\ UNCHANGED delay_keys

        kv == [
            key |-> k
        ]

        on_start(n) ==
            /\ node_kv_map[n] = nil
            /\ running_map' = [running_map EXCEPT ![k] = n]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = kv]
            /\ runOrReuseThread(n)
            /\ delay_keys' = delay_keys \ {k}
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
    /\ delay_keys' = delay_keys \ {k}

    /\ UNCHANGED running_map
    /\ UNCHANGED node_kv_map
    /\ UNCHANGED node_sema
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED last_value
    /\ UNCHANGED pc

---------------------------------------------------------------------------------

RerunDelayKey(k) ==
    LET
        kv == [
            key |-> k
        ]
    IN
    /\ k \in delay_keys

    /\ delay_keys' = delay_keys \ {k}
    /\ \E n \in Node:
        /\ node_kv_map[n] = nil
        /\ running_map' = [running_map EXCEPT ![k] = n]
        /\ node_kv_map' = [node_kv_map EXCEPT ![n] = kv]
        /\ runOrReuseThread(n)

    /\ UNCHANGED state_map
    /\ UNCHANGED num_action
    /\ UNCHANGED last_value

---------------------------------------------------------------------------------

RunJob(n) ==
    /\ pc[n] = "Ready"
    /\ node_sema[n] = 1

    /\ node_sema' = [node_sema EXCEPT ![n] = @ - 1]
    /\ pc' = [pc EXCEPT ![n] = "Running"]

    /\ UNCHANGED <<running_map, node_kv_map, delay_keys>>
    /\ UNCHANGED state_map
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action

---------------------------------------------------------------------------------

BeforeFinish(n) ==
    /\ pc[n] = "Running"
    /\ pc' = [pc EXCEPT ![n] = "BeforeFinish"]

    /\ UNCHANGED node_sema
    /\ UNCHANGED <<running_map, node_kv_map, delay_keys>>
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED state_map
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action

---------------------------------------------------------------------------------

FinishJob(n) ==
    LET
        k == node_kv_map[n].key

        on_reuse ==
            /\ pc' = [pc EXCEPT ![n] = "Ready"]
            /\ waiting_nodes' = waiting_nodes \union {n}
            /\ UNCHANGED node_sema

        on_finish ==
            /\ pc' = [pc EXCEPT ![n] = "Terminated"]
            /\ setLocal(n, node_sema, nil)
            /\ UNCHANGED waiting_nodes

        finish_or_reuse ==
            IF Cardinality(waiting_nodes) < max_wait_size
                THEN on_reuse
                ELSE on_finish

        terminate ==
            /\ state_map[k] = nil
            /\ running_map' = [running_map EXCEPT ![k] = nil]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = nil]
            /\ finish_or_reuse
            /\ UNCHANGED num_action
            /\ UNCHANGED delay_keys

        on_retry ==
            /\ pc' = [pc EXCEPT ![n] = "Running"]
            /\ UNCHANGED <<running_map, node_kv_map, delay_keys>>
            /\ UNCHANGED waiting_nodes
            /\ UNCHANGED node_sema

        on_delay ==
            /\ delay_keys' = delay_keys \union {k}
            /\ finish_or_reuse
            /\ running_map' = [running_map EXCEPT ![k] = nil]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = nil]

        on_continue ==
            /\ allowAction
            /\ state_map[k] # nil
            /\ \/ on_retry
               \/ on_delay
    IN
    /\ pc[n] = "BeforeFinish"
    /\ \/ terminate
       \/ on_continue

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
    /\ delay_keys = {}

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------------------------

Next ==
    \/ \E k \in Key:
        \/ PutKey(k)
        \/ DeleteKey(k)
        \/ RerunDelayKey(k)
    \/ \E n \in Node:
        \/ RunJob(n)
        \/ BeforeFinish(n)
        \/ FinishJob(n)
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

---------------------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

-----------------------------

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
            n # nil => node_kv_map[n].key = k
    /\ \A n \in Node:
        LET k == node_kv_map[n].key IN
            node_kv_map[n] # nil => running_map[k] = n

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

-----------------------------

DelayKeysInv ==
    \A k \in delay_keys:
        /\ state_map[k] # nil
        /\ running_map[k] = nil

-----------------------------

NodeReadyInv ==
    \A n \in Node:
        pc[n] = "Ready" =>
            /\ node_sema[n] # nil
            /\ node_sema[n] > 0 => node_kv_map[n] # nil

-----------------------------

NoNodeKeyDuplication ==
    \A n1, n2 \in Node:
        LET
            pre_cond ==
                /\ n1 # n2
                /\ node_kv_map[n1] # nil
                /\ node_kv_map[n2] # nil
        IN
        pre_cond => node_kv_map[n1].key # node_kv_map[n2].key

-----------------------------

RerunEnableCond ==
    \A k \in delay_keys: ENABLED RerunDelayKey(k)

====

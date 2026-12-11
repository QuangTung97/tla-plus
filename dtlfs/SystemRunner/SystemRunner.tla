---- MODULE SystemRunner ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Key, max_num_action, max_wait_size, nil

VARIABLES
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_kv_map, delay_keys,
    local_value, is_shutdown

vars == <<
    num_action, state_map, last_value, waiting_nodes,
    pc, node_sema, running_map, node_kv_map, delay_keys,
    local_value, is_shutdown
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
    key: Key,
    value: Value
]

---------------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ state_map \in [Key -> Null(Value)]
    /\ last_value \in (Value \union {20})
    /\ waiting_nodes \subseteq Node
    /\ delay_keys \subseteq Key
    /\ is_shutdown \in BOOLEAN

    /\ pc \in [Node -> PC]
    /\ node_sema \in [Node -> Null(SemaNum)]
    /\ running_map \in [Key -> Null(Node)]
    /\ node_kv_map \in [Node -> Null(KeyValue)]
    /\ local_value \in [Node -> Null(Value)]

Init ==
    /\ num_action = 0
    /\ state_map = [k \in Key |-> nil]
    /\ last_value = 20
    /\ waiting_nodes = {}
    /\ delay_keys = {}
    /\ is_shutdown = FALSE

    /\ pc = [n \in Node |-> "Terminated"]
    /\ node_sema = [n \in Node |-> nil]
    /\ running_map = [k \in Key |-> nil]
    /\ node_kv_map = [n \in Node |-> nil]
    /\ local_value = [n \in Node |-> nil]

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
            key |-> k,
            value |-> last_value'
        ]

        on_start(n) ==
            /\ node_kv_map[n] = nil
            /\ running_map' = [running_map EXCEPT ![k] = n]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = kv]
            /\ runOrReuseThread(n)
    IN
    /\ allowAction
    /\ last_value' = last_value + 1
    /\ state_map' = [state_map EXCEPT ![k] = last_value']
    /\ delay_keys' = delay_keys \ {k}
    /\ IF running_map[k] = nil
        THEN \E n \in Node: on_start(n)
        ELSE do_nothing
    /\ UNCHANGED local_value
    /\ UNCHANGED is_shutdown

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
    /\ UNCHANGED local_value
    /\ UNCHANGED is_shutdown

---------------------------------------------------------------------------------

RerunDelayKey(k) ==
    LET
        kv == [
            key |-> k,
            value |-> state_map[k]
        ]
    IN
    /\ k \in delay_keys

    /\ delay_keys' = delay_keys \ {k}
    /\ \E n \in Node:
        /\ node_kv_map[n] = nil
        /\ running_map' = [running_map EXCEPT ![k] = n]
        /\ node_kv_map' = [node_kv_map EXCEPT ![n] = kv]
        /\ runOrReuseThread(n)

    /\ UNCHANGED local_value
    /\ UNCHANGED state_map
    /\ UNCHANGED num_action
    /\ UNCHANGED last_value
    /\ UNCHANGED is_shutdown

---------------------------------------------------------------------------------

RunJob(n) ==
    LET
        on_normal ==
            /\ pc' = [pc EXCEPT ![n] = "Running"]
            /\ node_sema' = [node_sema EXCEPT ![n] = @ - 1]
            /\ setLocal(n, local_value, node_kv_map[n].value)
            /\ UNCHANGED node_kv_map
            /\ UNCHANGED running_map

        k == node_kv_map[n].key
        remove_running ==
            IF node_kv_map[n] # nil THEN
                running_map' = [running_map EXCEPT ![k] = nil]
            ELSE
                UNCHANGED running_map

        on_shutdown ==
            /\ pc' = [pc EXCEPT ![n] = "Terminated"]
            /\ node_sema' = [node_sema EXCEPT ![n] = nil]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = nil]
            /\ remove_running
            /\ UNCHANGED local_value
    IN
    /\ pc[n] = "Ready"
    /\ node_sema[n] = 1

    /\ IF is_shutdown
        THEN on_shutdown
        ELSE on_normal

    /\ UNCHANGED delay_keys
    /\ UNCHANGED state_map
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action
    /\ UNCHANGED is_shutdown

---------------------------------------------------------------------------------

BeforeFinish(n) ==
    /\ pc[n] = "Running"
    /\ pc' = [pc EXCEPT ![n] = "BeforeFinish"]

    /\ UNCHANGED local_value
    /\ UNCHANGED node_sema
    /\ UNCHANGED <<running_map, node_kv_map, delay_keys>>
    /\ UNCHANGED waiting_nodes
    /\ UNCHANGED state_map
    /\ UNCHANGED last_value
    /\ UNCHANGED num_action
    /\ UNCHANGED is_shutdown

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
            /\ IF is_shutdown THEN
                    on_finish
                ELSE IF Cardinality(waiting_nodes) < max_wait_size THEN
                    on_reuse
                ELSE
                    on_finish
            /\ running_map' = [running_map EXCEPT ![k] = nil]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = nil]
            /\ setLocal(n, local_value, nil)

        terminate ==
            /\ state_map[k] = nil
            /\ finish_or_reuse
            /\ UNCHANGED num_action
            /\ UNCHANGED delay_keys

        on_retry ==
            /\ allowAction
            /\ pc' = [pc EXCEPT ![n] = "Running"]
            /\ UNCHANGED local_value
            /\ UNCHANGED <<running_map, node_kv_map, delay_keys>>
            /\ UNCHANGED waiting_nodes
            /\ UNCHANGED node_sema

        on_delay ==
            /\ allowAction
            /\ delay_keys' = delay_keys \union {k}
            /\ finish_or_reuse

        kv == [
            key |-> k,
            value |-> state_map[k]
        ]

        on_value_changed ==
            /\ node_kv_map[n].value # state_map[k]

            /\ pc' = [pc EXCEPT ![n] = "Ready"]
            /\ node_sema' = [node_sema EXCEPT ![n] = @ + 1]
            /\ node_kv_map' = [node_kv_map EXCEPT ![n] = kv]
            /\ setLocal(n, local_value, nil)

            /\ UNCHANGED running_map
            /\ UNCHANGED delay_keys
            /\ UNCHANGED waiting_nodes
            /\ UNCHANGED num_action

        on_continue ==
            /\ state_map[k] # nil
            /\ \/ on_retry
               \/ on_delay
               \/ on_value_changed
    IN
    /\ pc[n] = "BeforeFinish"
    /\ \/ terminate
       \/ on_continue

    /\ UNCHANGED state_map
    /\ UNCHANGED last_value
    /\ UNCHANGED is_shutdown

---------------------------------------------------------------------------------

Shutdown ==
    LET
        update_sema(n, old) ==
            IF n \in waiting_nodes
                THEN 1
                ELSE old
    IN
    /\ ~is_shutdown
    /\ is_shutdown' = TRUE

    /\ delay_keys' = {}
    /\ node_sema' = [n \in Node |-> update_sema(n, node_sema[n])]

    /\ num_action' = max_num_action
    /\ waiting_nodes' = {}
    /\ state_map' = [k \in Key |-> nil]

    /\ UNCHANGED running_map
    /\ UNCHANGED node_kv_map
    /\ UNCHANGED local_value
    /\ UNCHANGED pc
    /\ UNCHANGED last_value

---------------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ is_shutdown
    /\ \A n \in Node:
        /\ node_sema[n] = nil
        /\ pc[n] = "Terminated"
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
    \/ Shutdown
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

        shutdown(n) ==
            /\ pc[n] = "Ready"
            /\ pc'[n] = "Terminated"
    IN
    \A n \in Node:
        \/ new_thread(n)
        \/ run_job(n)
        \/ before_finish(n)
        \/ retry(n)
        \/ to_queue(n)
        \/ finish(n)
        \/ shutdown(n)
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
        n \in waiting_nodes =>
            /\ pc[n] = "Ready"
            /\ node_kv_map[n] = nil
            /\ node_sema[n] = 0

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
        pc[n] = "Ready" /\ ~is_shutdown =>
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

-----------------------------

NodeKVMapNonNullWhenRunJob ==
    \A n \in Node:
        ENABLED RunJob(n) /\ ~is_shutdown => node_kv_map[n] # nil

-----------------------------

LocalValueMatchNodeKVMap ==
    \A n \in Node:
        local_value[n] # nil => local_value[n] = node_kv_map[n].value

-----------------------------

NodeKVMapAndSemaInv ==
    \A n \in Node:
        node_kv_map[n] # nil => node_sema[n] # nil

====

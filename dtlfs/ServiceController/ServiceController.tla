---- MODULE ServiceController ----
EXTENDS TLC, Naturals, FiniteSets, Sequences

CONSTANTS Node, Key, max_num_action, limit_num_state, nil

VARIABLES
    pc, state_map, active_keys, num_action,
    local_key, num_open_conn, num_can_delete,
    wait_sema, global_sema,
    background_pc, background_key

local_vars == <<
    pc, local_key
>>

background_vars == <<
    background_pc, background_key
>>

vars == <<
    state_map, active_keys, num_action,
    num_open_conn, num_can_delete,
    wait_sema, global_sema,
    local_vars,
    background_vars
>>


------------------------------------------------------------------------------

Null(S) == S \union {nil}

------------------------------------------------------------------------------

PC == {
    "Init", "LockToSetup", "SetupKey",
    "UseKey", "DecRef"
}

State == [
    locked: 0..1,
    status: {"Pending", "OK"},
    refcount: Nat,
    can_delete: BOOLEAN
]

SemaAddr == DOMAIN global_sema

------------------------------------------------------------------------------

TypeOK ==
    /\ pc \in [Node -> PC]
    /\ state_map \in [Key -> Null(State)]
    /\ active_keys \subseteq Key

    /\ num_action \in 0..max_num_action
    /\ local_key \in [Node -> Null(Key)]
    /\ num_open_conn \in Nat
    /\ num_can_delete \in Nat

    /\ wait_sema \in Null(SemaAddr)
    /\ global_sema \in Seq(0..1)

    /\ background_pc \in {"Init", "CloseAndDelete"}
    /\ background_key \in Null(Key)

Init ==
    /\ pc = [n \in Node |-> "Init"]
    /\ state_map = [k \in Key |-> nil]
    /\ active_keys = {}

    /\ num_action = 0
    /\ local_key = [n \in Node |-> nil]
    /\ num_open_conn = 0
    /\ num_can_delete = 0

    /\ wait_sema = nil
    /\ global_sema = <<>>

    /\ background_pc = "Init"
    /\ background_key = nil

------------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

checkCanDeleteKey(input_state) ==
    /\ input_state # nil
    /\ input_state.refcount = 1
    /\ input_state.can_delete

waitSemaBeNil ==
    /\ Cardinality(active_keys) >= limit_num_state
    /\ num_can_delete > 0

waitSemaBeNilNextState ==
    /\ Cardinality(active_keys') >= limit_num_state
    /\ num_can_delete' > 0

updateWaitSema ==
    IF wait_sema = nil THEN
        /\ UNCHANGED wait_sema
        /\ UNCHANGED global_sema
    ELSE IF waitSemaBeNilNextState THEN
        /\ wait_sema' = nil
        /\ global_sema' = [global_sema EXCEPT ![wait_sema] = @ + 1]
    ELSE
        /\ UNCHANGED wait_sema
        /\ UNCHANGED global_sema

------------------------------------------------------------------------------

GetKey(n, k) ==
    LET
        state == [
            locked |-> 0,
            status |-> "Pending",
            refcount |-> 2,
            can_delete |-> TRUE
        ]

        on_new_state ==
            /\ state_map' = [state_map EXCEPT ![k] = state]
            /\ active_keys' = active_keys \union {k}
            /\ goto(n, "LockToSetup")
            /\ UNCHANGED num_can_delete

        on_inc ==
            /\ state_map' = [state_map EXCEPT ![k].refcount = @ + 1]
            /\ IF checkCanDeleteKey(state_map[k])
                THEN num_can_delete' = num_can_delete - 1
                ELSE UNCHANGED num_can_delete
            /\ IF state_map[k].status = "Pending"
                THEN goto(n, "LockToSetup")
                ELSE goto(n, "UseKey")
            /\ UNCHANGED active_keys
    IN
    /\ allowAction
    /\ pc[n] = "Init"

    /\ IF state_map[k] = nil
        THEN on_new_state
        ELSE on_inc
    /\ local_key' = [local_key EXCEPT ![n] = k]

    /\ UNCHANGED num_open_conn
    /\ UNCHANGED background_vars

    /\ updateWaitSema

------------------------------------------------------------------------------

LockToSetup(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "LockToSetup"
    /\ state_map[k].locked = 0

    /\ state_map' = [state_map EXCEPT ![k].locked = @ + 1]
    /\ goto(n, "SetupKey")

    /\ UNCHANGED num_can_delete
    /\ UNCHANGED local_key
    /\ UNCHANGED num_action
    /\ UNCHANGED num_open_conn
    /\ UNCHANGED active_keys
    /\ UNCHANGED background_vars
    /\ UNCHANGED <<wait_sema, global_sema>>

------------------------------------------------------------------------------

SetupKey(n) ==
    LET
        k == local_key[n]

        on_normal ==
            /\ num_open_conn' = num_open_conn + 1
            /\ state_map' = [state_map EXCEPT
                    ![k].locked = @ - 1,
                    ![k].status = "OK"
                ]
            /\ goto(n, "UseKey")
            /\ UNCHANGED active_keys

        dec_refcount_only ==
            /\ state_map' = [state_map EXCEPT
                    ![k].locked = @ - 1,
                    ![k].refcount = @ - 1
                ]
            /\ UNCHANGED active_keys

        delete_state_map ==
            /\ state_map' = [state_map EXCEPT ![k] = nil]
            /\ active_keys' = active_keys \ {k}

        on_setup_fail ==
            /\ IF state_map[k].refcount = 2
                THEN delete_state_map
                ELSE dec_refcount_only
            /\ goto(n, "Init")
            /\ UNCHANGED num_open_conn

        on_pending ==
            \/ on_normal
            \/ on_setup_fail

        on_already_ready ==
            /\ state_map' = [state_map EXCEPT ![k].locked = @ - 1]
            /\ goto(n, "UseKey")
            /\ UNCHANGED num_open_conn
            /\ UNCHANGED active_keys
    IN
    /\ pc[n] = "SetupKey"

    /\ IF state_map[k].status = "OK"
        THEN on_already_ready
        ELSE on_pending

    /\ UNCHANGED num_can_delete
    /\ UNCHANGED local_key
    /\ UNCHANGED num_action
    /\ UNCHANGED background_vars
    /\ UNCHANGED <<wait_sema, global_sema>>

------------------------------------------------------------------------------

UseKey(n) ==
    /\ pc[n] = "UseKey"
    /\ goto(n, "DecRef")

    /\ UNCHANGED num_can_delete
    /\ UNCHANGED active_keys
    /\ UNCHANGED state_map
    /\ UNCHANGED num_open_conn
    /\ UNCHANGED local_key
    /\ UNCHANGED num_action
    /\ UNCHANGED background_vars
    /\ UNCHANGED <<wait_sema, global_sema>>

------------------------------------------------------------------------------

DecRef(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "DecRef"

    /\ state_map' = [state_map EXCEPT ![k].refcount = @ - 1]
    /\ goto(n, "Init")
    /\ local_key' = [local_key EXCEPT ![n] = nil]

    /\ IF checkCanDeleteKey(state_map'[k])
        THEN num_can_delete' = num_can_delete + 1
        ELSE UNCHANGED num_can_delete

    /\ UNCHANGED num_open_conn
    /\ UNCHANGED active_keys
    /\ UNCHANGED num_action
    /\ UNCHANGED background_vars

    /\ updateWaitSema

------------------------------------------------------------------------------

canDeleteKey(k) ==
    checkCanDeleteKey(state_map[k])

DeleteKey(k) ==
    /\ background_pc = "Init"
    /\ allowAction
    /\ canDeleteKey(k)

    /\ state_map' = [state_map EXCEPT
            ![k].status = "Pending",
            ![k].locked = @ + 1,
            ![k].refcount = @ + 1
        ]
    /\ background_pc' = "CloseAndDelete"
    /\ background_key' = k
    /\ num_can_delete' = num_can_delete - 1

    /\ UNCHANGED active_keys
    /\ UNCHANGED num_open_conn
    /\ UNCHANGED local_vars
    /\ UNCHANGED <<wait_sema, global_sema>>

------------------------------------------------------------------------------

CloseAndDelete ==
    LET
        k == background_key

        on_normal ==
            /\ state_map' = [state_map EXCEPT ![k] = nil]
            /\ active_keys' = active_keys \ {k}
            /\ UNCHANGED num_can_delete

        on_keep_state ==
            /\ state_map' = [state_map EXCEPT
                    ![k].refcount = @ - 1,
                    ![k].locked = @ - 1
                ]
            /\ UNCHANGED num_can_delete
            /\ UNCHANGED active_keys

        do_delete ==
            /\ num_open_conn' = num_open_conn - 1
            /\ IF state_map[k].refcount = 2
                THEN on_normal
                ELSE on_keep_state

        delete_fail ==
            /\ state_map' = [state_map EXCEPT
                    ![k].status = "OK",
                    ![k].refcount = @ - 1,
                    ![k].locked = @ - 1
                ]

            /\ IF checkCanDeleteKey(state_map'[k])
                THEN num_can_delete' = num_can_delete + 1
                ELSE UNCHANGED num_can_delete

            /\ UNCHANGED active_keys
            /\ UNCHANGED num_open_conn
    IN
    /\ background_pc = "CloseAndDelete"

    /\ background_pc' = "Init"
    /\ \/ do_delete
       \/ delete_fail

    /\ background_key' = nil

    /\ UNCHANGED num_action
    /\ UNCHANGED local_vars

    /\ updateWaitSema

------------------------------------------------------------------------------

UpdateCanDelete(k) ==
    LET
        val == ~state_map[k].can_delete

        prev_can_delete == checkCanDeleteKey(state_map[k])
        curr_can_delete == checkCanDeleteKey(state_map'[k])

        on_change_can_delete ==
            IF prev_can_delete
                THEN num_can_delete' = num_can_delete - 1
                ELSE num_can_delete' = num_can_delete + 1
    IN
    /\ allowAction
    /\ state_map[k] # nil

    /\ state_map' = [state_map EXCEPT ![k].can_delete = val]
    /\ IF prev_can_delete = curr_can_delete
        THEN UNCHANGED num_can_delete
        ELSE on_change_can_delete

    /\ UNCHANGED num_open_conn
    /\ UNCHANGED local_vars
    /\ UNCHANGED active_keys
    /\ UNCHANGED background_vars

    /\ updateWaitSema

------------------------------------------------------------------------------

AddWaitSema ==
    LET
        addr == Len(global_sema')
    IN
    /\ wait_sema = nil
    /\ allowAction
    /\ ~waitSemaBeNil

    /\ global_sema' = Append(global_sema, 0)
    /\ wait_sema' = addr

    /\ UNCHANGED num_can_delete
    /\ UNCHANGED num_open_conn
    /\ UNCHANGED state_map
    /\ UNCHANGED active_keys
    /\ UNCHANGED local_vars
    /\ UNCHANGED background_vars

------------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ num_open_conn = Cardinality(active_keys)
    /\ \A n \in Node:
        /\ pc[n] = "Init"
    /\ \A k \in Key:
        state_map[k] # nil =>
            /\ state_map[k].refcount = 1
            /\ state_map[k].status = "OK"
            /\ state_map[k].locked = 0
    /\ background_pc = "Init"

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

------------------------------------------------------------------------------

Next ==
    \/ \E n \in Node, k \in Key:
        \/ GetKey(n, k)
    \/ \E n \in Node:
        \/ LockToSetup(n)
        \/ SetupKey(n)
        \/ UseKey(n)
        \/ DecRef(n)
    \/ \E k \in Key:
        \/ DeleteKey(k)
        \/ UpdateCanDelete(k)
    \/ CloseAndDelete
    \/ AddWaitSema
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

------------------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

-----------------

ActiveKeysMatchState ==
    LET
        set == {k \in Key: state_map[k] # nil}
    IN
        set = active_keys

-----------------

UseKeyInv ==
    \A n \in Node:
        pc[n] = "UseKey" => state_map[local_key[n]].status = "OK"

-----------------

StateIsNotLockedWhenRefcountOne ==
    \A k \in Key:
        canDeleteKey(k) => state_map[k].locked = 0

-----------------

NumCanDeleteInv ==
    LET
        set == {k \in Key: canDeleteKey(k)}
    IN
        num_can_delete = Cardinality(set)

-----------------

WaitSemaInv ==
    waitSemaBeNil => wait_sema = nil

-----------------

StateMapInv ==
    \A k \in Key:
        state_map[k] # nil =>
            state_map[k].refcount >= 1

-----------------

IsPendingAndRefcount ==
    \A k \in Key:
        LET
            pre_cond ==
                /\ state_map[k] # nil
                /\ state_map[k].status = "Pending"
        IN
        pre_cond =>
            /\ state_map[k].refcount >= 2
            /\ ~checkCanDeleteKey(state_map[k])

====

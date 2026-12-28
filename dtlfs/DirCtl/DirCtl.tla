---- MODULE DirCtl ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Key, max_num_action, nil

VARIABLES
    pc, local_key,
    num_action, recovering,
    mem_keys, db_keys,
    mem_tmp_keys, db_tmp_keys,
    running_keys

local_vars == <<
    pc, local_key
>>

vars == <<
    local_vars,
    num_action, recovering,
    mem_keys, db_keys,
    mem_tmp_keys, db_tmp_keys,
    running_keys
>>

--------------------------------------------------------------------------------

Null(S) == S \union {nil}

--------------------------------------------------------------------------------

PC == {
    "Init",
    "AddMemTmpKey", "FlushMemTmpKey",
    "AddMemKey", "FlushMemKey",
    "DeleteMemTmpKey",
    "UseKey",
    "FlushDeleteMemKey", "FlushDeleteTmpKey",
    "AfterDelete"
}

--------------------------------------------------------------------------------

TypeOK ==
    /\ pc \in [Node -> PC]
    /\ local_key \in [Node -> Null(Key)]

    /\ num_action \in 0..max_num_action
    /\ recovering \in BOOLEAN

    /\ mem_keys \subseteq Key
    /\ db_keys \subseteq Key
    /\ mem_tmp_keys \subseteq Key
    /\ db_tmp_keys \subseteq Key

    /\ running_keys \subseteq Key

Init ==
    /\ pc = [n \in Node |-> "Init"]
    /\ local_key = [n \in Node |-> nil]

    /\ num_action = 0
    /\ recovering = TRUE

    /\ mem_keys = {}
    /\ db_keys = {}
    /\ mem_tmp_keys = {}
    /\ db_tmp_keys = {}

    /\ running_keys = {}

--------------------------------------------------------------------------------

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

--------------------------------------------------------------------------------

DoRecovering ==
    LET
        on_empty ==
            /\ recovering' = FALSE
            /\ UNCHANGED db_keys
            /\ UNCHANGED mem_tmp_keys

        on_fsync(k) ==
            /\ IF k \in mem_keys
                THEN db_keys' = db_keys \union {k}
                ELSE UNCHANGED db_keys
            /\ mem_tmp_keys' = mem_tmp_keys \ {k}
            /\ UNCHANGED recovering
    IN
    /\ recovering

    /\ IF mem_tmp_keys = {}
        THEN on_empty
        ELSE \E k \in mem_tmp_keys: on_fsync(k)

    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_tmp_keys

    /\ UNCHANGED running_keys
    /\ UNCHANGED num_action
    /\ UNCHANGED local_vars

--------------------------------------------------------------------------------

AddKey(n, k) ==
    LET
        on_not_found ==
            /\ goto(n, "AddMemTmpKey")

        on_exist ==
            /\ goto(n, "UseKey")
    IN
    /\ allowAction
    /\ ~recovering
    /\ pc[n] = "Init"
    /\ k \notin running_keys

    /\ local_key' = [local_key EXCEPT ![n] = k]
    /\ running_keys' = running_keys \union {k}

    /\ IF k \in mem_keys
        THEN on_exist
        ELSE on_not_found

    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ UNCHANGED db_tmp_keys
    /\ UNCHANGED recovering

--------------------------------------------------------------------------------

DeleteKey(n, k) ==
    /\ allowAction
    /\ ~recovering
    /\ pc[n] = "Init"
    /\ k \notin running_keys
    /\ k \in mem_keys

    /\ local_key' = [local_key EXCEPT ![n] = k]
    /\ running_keys' = running_keys \union {k}

    /\ mem_keys' = mem_keys \ {k}
    /\ goto(n, "FlushDeleteMemKey")

    /\ UNCHANGED db_keys
    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED db_tmp_keys

    /\ UNCHANGED recovering

--------------------------------------------------------------------------------

keyActionUnchanged ==
    /\ UNCHANGED num_action
    /\ UNCHANGED running_keys
    /\ UNCHANGED local_key
    /\ UNCHANGED recovering

--------------------------------------------------------------------------------

AddMemTmpKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "AddMemTmpKey"

    /\ mem_tmp_keys' = mem_tmp_keys \union {k}
    /\ goto(n, "FlushMemTmpKey")

    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ UNCHANGED db_tmp_keys
    /\ keyActionUnchanged

--------------------------------------------------------------------------------

FlushMemTmpKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "FlushMemTmpKey"

    /\ goto(n, "AddMemKey")
    /\ db_tmp_keys' = db_tmp_keys \union {k}

    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ keyActionUnchanged

--------------------------------------------------------------------------------

AddMemKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "AddMemKey"

    /\ mem_keys' = mem_keys \union {k}
    /\ goto(n, "FlushMemKey")

    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED db_tmp_keys
    /\ UNCHANGED db_keys
    /\ keyActionUnchanged

--------------------------------------------------------------------------------

FlushMemKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "FlushMemKey"

    /\ goto(n, "DeleteMemTmpKey")
    /\ db_keys' = db_keys \union {k}

    /\ UNCHANGED mem_keys
    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED db_tmp_keys

    /\ keyActionUnchanged

--------------------------------------------------------------------------------

DeleteMemTmpKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "DeleteMemTmpKey"

    /\ goto(n, "UseKey")
    /\ mem_tmp_keys' = mem_tmp_keys \ {k}

    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ UNCHANGED db_tmp_keys

    /\ keyActionUnchanged

--------------------------------------------------------------------------------

doLoopBack(n) ==
    LET
        k == local_key[n]
    IN
    /\ goto(n, "Init")
    /\ running_keys' = running_keys \ {k}
    /\ local_key' = [local_key EXCEPT ![n] = nil]
    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED db_tmp_keys
    /\ UNCHANGED recovering
    /\ UNCHANGED num_action

--------------------------------------------------------------------------------

UseKey(n) ==
    /\ pc[n] = "UseKey"
    /\ doLoopBack(n)

--------------------------------------------------------------------------------

FlushDeleteMemKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "FlushDeleteMemKey"

    /\ db_keys' = db_keys \ {k}
    /\ goto(n, "FlushDeleteTmpKey")

    /\ UNCHANGED mem_keys
    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED db_tmp_keys

    /\ keyActionUnchanged

--------------------------------------------------------------------------------

FlushDeleteTmpKey(n) ==
    LET
        k == local_key[n]
    IN
    /\ pc[n] = "FlushDeleteTmpKey"

    /\ goto(n, "AfterDelete")
    /\ db_tmp_keys' = db_tmp_keys \ {k}

    /\ UNCHANGED mem_keys
    /\ UNCHANGED db_keys
    /\ UNCHANGED mem_tmp_keys

    /\ keyActionUnchanged

--------------------------------------------------------------------------------

AfterDelete(n) ==
    /\ pc[n] = "AfterDelete"
    /\ doLoopBack(n)

--------------------------------------------------------------------------------

RandomFlushToDB ==
    LET
        flush_tmp ==
            /\ db_tmp_keys # mem_tmp_keys
            /\ db_tmp_keys' = mem_tmp_keys
            /\ UNCHANGED db_keys

        flush_normal ==
            /\ db_keys # mem_keys
            /\ db_keys' = mem_keys
            /\ UNCHANGED db_tmp_keys
    IN
    /\ \/ flush_tmp
       \/ flush_normal

    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED mem_keys

    /\ UNCHANGED recovering
    /\ UNCHANGED running_keys
    /\ UNCHANGED num_action
    /\ UNCHANGED mem_tmp_keys
    /\ UNCHANGED local_vars

--------------------------------------------------------------------------------

Restart ==
    LET
        on_keep_mem ==
            /\ UNCHANGED mem_keys
            /\ UNCHANGED mem_tmp_keys

        on_machine_restart ==
            /\ mem_keys' = db_keys
            /\ mem_tmp_keys' = db_tmp_keys
    IN
    /\ allowAction

    /\ recovering' = TRUE
    /\ pc' = [n \in Node |-> "Init"]
    /\ local_key' = [n \in Node |-> nil]
    /\ running_keys' = {}

    /\ \/ on_keep_mem
       \/ on_machine_restart

    /\ UNCHANGED db_keys
    /\ UNCHANGED db_tmp_keys

--------------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ recovering = FALSE
    /\ \A n \in Node:
        /\ pc[n] = "Init"
    /\ mem_tmp_keys = {}
    /\ db_tmp_keys = {}

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

--------------------------------------------------------------------------------

Next ==
    \/ DoRecovering
    \/ \E n \in Node, k \in Key:
        \/ AddKey(n, k)
        \/ DeleteKey(n, k)
    \/ \E n \in Node:
        \/ AddMemTmpKey(n)
        \/ FlushMemTmpKey(n)
        \/ AddMemKey(n)
        \/ FlushMemKey(n)
        \/ DeleteMemTmpKey(n)
        \/ UseKey(n)
        \/ FlushDeleteMemKey(n)
        \/ FlushDeleteTmpKey(n)
        \/ AfterDelete(n)
    \/ RandomFlushToDB
    \/ Restart
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

--------------------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

-------------------

UseKeyWhenAlreadyPersisted ==
    \A n \in Node:
        pc[n] = "UseKey" =>
            local_key[n] \in db_keys

-------------------

AfterDeleteInv ==
    \A n \in Node:
        LET
            k == local_key[n]
        IN
        pc[n] = "AfterDelete" =>
            /\ k \notin mem_keys
            /\ k \notin db_keys
            /\ k \notin mem_tmp_keys
            /\ k \notin db_tmp_keys

-------------------

FlushDeleteTmpKeyInv ==
    \A n \in Node:
        pc[n] = "FlushDeleteTmpKey" =>
            /\ local_key[n] # nil
            /\ local_key[n] \notin mem_tmp_keys

====

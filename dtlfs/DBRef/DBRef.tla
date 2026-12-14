---- MODULE DBRef ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Conn, max_num_active, nil

VARIABLES
    active_conn, pc, local_conn

vars == <<
    active_conn, pc, local_conn
>>

-----------------------------------------------------------------------

Null(S) == S \union {nil}

-----------------------------------------------------------------------

State == [
    refcount: Nat,
    status: {"Init", "Ready", "Closing"},
    locked: 0..1
]

PC == {
    "Init", "SetupDB", "FinishSetup",
    "UseConn", "DecRef", "ShutdownDB",
    "DoDelete"
}

-----------------------------------------------------------------------

TypeOK ==
    /\ active_conn \in [Conn -> Null(State)]
    /\ pc \in [Node -> PC]
    /\ local_conn \in [Node -> Null(Conn)]

Init ==
    /\ active_conn = [c \in Conn |-> nil]
    /\ pc = [n \in Node |-> "Init"]
    /\ local_conn = [n \in Node |-> nil]

-----------------------------------------------------------------------

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

-----------------------------------------------------------------------

InitConn(n, c) ==
    LET
        state == [
            refcount |-> 1,
            status |-> "Init",
            locked |-> 0
        ]
    IN
    /\ pc[n] = "Init"
    /\ active_conn[c] = nil

    /\ goto(n, "SetupDB")
    /\ active_conn' = [active_conn EXCEPT ![c] = state]
    /\ local_conn' = [local_conn EXCEPT ![n] = c]

-----------------------------------------------------------------------

GetConn(n, c) ==
    LET
        on_normal ==
            /\ goto(n, "UseConn")
            /\ active_conn' = [active_conn EXCEPT ![c].refcount = @ + 1]

        on_setup ==
            /\ goto(n, "SetupDB")
            /\ active_conn' = [active_conn EXCEPT
                    ![c].refcount = @ + 1,
                    ![c].status = "Init"
                ]
    IN
    /\ pc[n] = "Init"
    /\ active_conn[c] # nil

    /\ IF active_conn[c].status = "Ready"
        THEN on_normal
        ELSE on_setup

    /\ local_conn' = [local_conn EXCEPT ![n] = c]

-----------------------------------------------------------------------

SetupDB(n) ==
    LET
        c == local_conn[n]

        on_do_setup ==
            /\ active_conn' = [active_conn EXCEPT ![c].locked = @ + 1]
            /\ goto(n, "FinishSetup")

        on_waiting ==
            /\ goto(n, "UseConn")
            /\ UNCHANGED active_conn
    IN
    /\ pc[n] = "SetupDB"
    /\ active_conn[c].locked = 0

    /\ IF active_conn[c].status = "Init"
        THEN on_do_setup
        ELSE on_waiting

    /\ UNCHANGED local_conn

-----------------------------------------------------------------------

FinishSetup(n) ==
    LET
        c == local_conn[n]
    IN
    /\ pc[n] = "FinishSetup"
    /\ active_conn' = [active_conn EXCEPT
            ![c].status = "Ready",
            ![c].locked = @ - 1
        ]
    /\ goto(n, "UseConn")
    /\ UNCHANGED local_conn

-----------------------------------------------------------------------

UseConn(n) ==
    LET
        c == local_conn[n]
    IN
    /\ pc[n] = "UseConn"
    /\ goto(n, "DecRef")
    /\ UNCHANGED active_conn
    /\ UNCHANGED local_conn

-----------------------------------------------------------------------

DecRef(n) ==
    LET
        c == local_conn[n]

        on_normal_dec ==
            /\ goto(n, "Init")
            /\ active_conn' = [active_conn EXCEPT ![c].refcount = @ - 1]
            /\ local_conn' = [local_conn EXCEPT ![n] = nil]

        on_shutdown ==
            /\ goto(n, "ShutdownDB")
            /\ active_conn' = [active_conn EXCEPT ![c].status = "Closing"]
            /\ UNCHANGED local_conn
    IN
    /\ pc[n] = "DecRef"
    /\ IF active_conn[c].refcount > 1
        THEN on_normal_dec
        ELSE on_shutdown

-----------------------------------------------------------------------

ShutdownDB(n) ==
    LET
        c == local_conn[n]

        on_normal ==
            /\ active_conn' = [active_conn EXCEPT ![c].locked = @ + 1]
            /\ goto(n, "DoDelete")
            /\ UNCHANGED local_conn

        on_reject ==
            /\ active_conn' = [active_conn EXCEPT ![c].refcount = @ - 1]
            /\ goto(n, "Init")
            /\ local_conn' = [local_conn EXCEPT ![n] = nil]
    IN
    /\ pc[n] = "ShutdownDB"
    /\ active_conn[c].locked = 0
    /\ IF active_conn[c].refcount = 1
        THEN on_normal
        ELSE on_reject

-----------------------------------------------------------------------

DoDelete(n) ==
    LET
        c == local_conn[n]

        on_delete ==
            /\ active_conn' = [active_conn EXCEPT ![c] = nil]

        on_init ==
            /\ active_conn' = [active_conn EXCEPT
                    ![c].status = "Init",
                    ![c].refcount = @ - 1,
                    ![c].locked = @ - 1
                ]
    IN
    /\ pc[n] = "DoDelete"
    /\ IF active_conn[c].refcount = 1
        THEN on_delete
        ELSE on_init
    /\ local_conn' = [local_conn EXCEPT ![n] = nil]
    /\ goto(n, "Init")

-----------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

-----------------------------------------------------------------------

Next ==
    \/ \E n \in Node, c \in Conn:
        \/ InitConn(n, c)
        \/ GetConn(n, c)
    \/ \E n \in Node:
        \/ SetupDB(n)
        \/ FinishSetup(n)
        \/ UseConn(n)
        \/ DecRef(n)
        \/ ShutdownDB(n)
        \/ DoDelete(n)
    \/ Terminated

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------

UseConnWhenReady ==
    \A n \in Node:
        LET
            c == local_conn[n]
        IN
        pc[n] = "UseConn" =>
            /\ active_conn[c] # nil
            /\ active_conn[c].status = "Ready"

----------------------

FinishSetupOnlyWhenInit ==
    \A n \in Node:
        pc[n] = "FinishSetup" => active_conn[local_conn[n]].status = "Init"

----------------------

ActiveConnRefcountInv ==
    \A c \in Conn:
        active_conn[c] # nil => active_conn[c].refcount > 0

----------------------

StatusInitWhenSetup ==
    \A n \in Node:
        LET
            status == active_conn[local_conn[n]].status
        IN
        pc[n] = "SetupDB" => status \in {"Init", "Ready"}

====

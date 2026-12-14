---- MODULE DBRef ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Conn, max_num_active, max_num_action, nil

VARIABLES
    active_conn, pc, local_conn, num_action

vars == <<
    active_conn, pc, local_conn, num_action
>>

-----------------------------------------------------------------------

Null(S) == S \union {nil}

-----------------------------------------------------------------------

State == [
    refcount: Nat,
    status: {"Pending", "Ready"},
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
    /\ num_action \in 0..max_num_action

Init ==
    /\ active_conn = [c \in Conn |-> nil]
    /\ pc = [n \in Node |-> "Init"]
    /\ local_conn = [n \in Node |-> nil]
    /\ num_action = 0

-----------------------------------------------------------------------

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

-----------------------------------------------------------------------

InitConn(n, c) ==
    LET
        state == [
            refcount |-> 1,
            status |-> "Pending",
            locked |-> 0
        ]
    IN
    /\ pc[n] = "Init"
    /\ active_conn[c] = nil
    /\ allowAction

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
                    ![c].refcount = @ + 1
                ]
    IN
    /\ pc[n] = "Init"
    /\ active_conn[c] # nil
    /\ allowAction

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

        on_ready ==
            /\ goto(n, "UseConn")
            /\ UNCHANGED active_conn
    IN
    /\ pc[n] = "SetupDB"
    /\ active_conn[c].locked = 0

    /\ IF active_conn[c].status = "Ready"
        THEN on_ready
        ELSE on_do_setup

    /\ UNCHANGED local_conn
    /\ UNCHANGED num_action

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
    /\ UNCHANGED num_action

-----------------------------------------------------------------------

UseConn(n) ==
    LET
        c == local_conn[n]
    IN
    /\ pc[n] = "UseConn"
    /\ goto(n, "DecRef")
    /\ UNCHANGED active_conn
    /\ UNCHANGED local_conn
    /\ UNCHANGED num_action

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
            /\ UNCHANGED active_conn
            /\ UNCHANGED local_conn
    IN
    /\ pc[n] = "DecRef"
    /\ IF active_conn[c].refcount > 1
        THEN on_normal_dec
        ELSE on_shutdown
    /\ UNCHANGED num_action

-----------------------------------------------------------------------

ShutdownDB(n) ==
    LET
        c == local_conn[n]

        on_normal ==
            /\ active_conn' = [active_conn EXCEPT
                    ![c].locked = @ + 1,
                    ![c].status = "Pending"
                ]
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
    /\ UNCHANGED num_action

-----------------------------------------------------------------------

DoDelete(n) ==
    LET
        c == local_conn[n]

        on_delete ==
            /\ active_conn' = [active_conn EXCEPT ![c] = nil]

        on_still_valid ==
            /\ active_conn' = [active_conn EXCEPT
                    ![c].refcount = @ - 1,
                    ![c].locked = @ - 1
                ]
    IN
    /\ pc[n] = "DoDelete"
    /\ IF active_conn[c].refcount = 1
        THEN on_delete
        ELSE on_still_valid
    /\ local_conn' = [local_conn EXCEPT ![n] = nil]
    /\ goto(n, "Init")
    /\ UNCHANGED num_action

-----------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ \A n \in Node:
        /\ pc[n] = "Init"
    /\ \A c \in Conn:
        /\ active_conn[c] = nil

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

FairSpec == Spec /\ WF_vars(Next)

-----------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

----------------------

UseConnWhenReady ==
    \A n \in Node:
        LET
            c == local_conn[n]
        IN
        pc[n] = "UseConn" =>
            /\ active_conn[c] # nil
            /\ active_conn[c].status = "Ready"

----------------------

FinishSetupOnlyWhenPending ==
    \A n \in Node:
        pc[n] = "FinishSetup" => active_conn[local_conn[n]].status = "Pending"

----------------------

ActiveConnRefcountInv ==
    \A c \in Conn:
        active_conn[c] # nil => active_conn[c].refcount > 0

----------------------

DeleteOnlyWhenPending ==
    \A n \in Node:
        pc[n] = "DoDelete" => active_conn[local_conn[n]].status = "Pending"

====

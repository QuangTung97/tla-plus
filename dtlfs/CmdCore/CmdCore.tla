---- MODULE CmdCore ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, Value, max_num_action, nil

VARIABLES
    is_leader, epoch, db_log,
    commit_pos, commit_sema,
    num_action, cmd_buffer, cmd_sema_list,
    cmd_current_sema, db_locked,
    pc, local_epoch, local_sema,
    local_log, local_commit_pos

leader_vars == <<
    is_leader, epoch
>>

local_vars == <<
    pc, local_epoch, local_sema,
    local_log, local_commit_pos
>>

vars == <<
    leader_vars, db_log,
    commit_pos, commit_sema,
    num_action, cmd_buffer, cmd_sema_list,
    cmd_current_sema, db_locked,
    local_vars
>>

----------------------------------------------------------------------------

Null(S) == S \union {nil}

MapSeq(s, fn(_)) ==
    [i \in DOMAIN s |-> fn(s[i])]

----------------------------------------------------------------------------

LogPos == 0..9

Epoch == 10..19

SemaNum == 0..9

SemaAddr == 1..2

LogEntry == [
    epoch: Epoch,
    value: Value
]

PC == {
    "Init", "LockDB", "ClearCmdBuffer",
    "AddToDBLog", "WaitCommitPos",
    "WaitOnSema"
}

----------------------------------------------------------------------------

TypeOK ==
    /\ is_leader \in BOOLEAN
    /\ epoch \in Epoch
    /\ db_log \in Seq(LogEntry)
    /\ commit_pos \in LogPos
    /\ commit_sema \in SemaNum

    /\ num_action \in 0..max_num_action
    /\ cmd_buffer \in Seq(Value)
    /\ cmd_sema_list \in [SemaAddr -> SemaNum]
    /\ cmd_current_sema \in SemaAddr
    /\ db_locked \in 0..1

    /\ pc \in [Node -> PC]
    /\ local_epoch \in [Node -> Null(Epoch)]
    /\ local_sema \in [Node -> Null(SemaAddr)]
    /\ local_log \in [Node -> Seq(LogEntry)]
    /\ local_commit_pos \in [Node -> Null(LogPos)]

Init ==
    /\ is_leader = FALSE
    /\ epoch = 10
    /\ db_log = <<>>
    /\ commit_pos = 0
    /\ commit_sema = 0

    /\ num_action = 0
    /\ cmd_buffer = <<>>
    /\ cmd_sema_list = [i \in SemaAddr |-> 0]
    /\ cmd_current_sema = 1
    /\ db_locked = 0

    /\ pc = [n \in Node |-> "Init"]
    /\ local_epoch = [n \in Node |-> nil]
    /\ local_sema = [n \in Node |-> nil]
    /\ local_log = [n \in Node |-> <<>>]
    /\ local_commit_pos = [n \in Node |-> nil]

----------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

setLocal(n, var, x) ==
    var' = [var EXCEPT ![n] = x]

----------------------------------------------------------------------------

ChangeLeader ==
    LET
        to_leader ==
            /\ is_leader' = TRUE
            /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
            /\ UNCHANGED commit_sema

        to_follower ==
            /\ is_leader' = FALSE
            /\ cmd_sema_list' = [i \in SemaAddr |-> 0]
            /\ cmd_buffer' = <<>>
            /\ commit_sema' = 0
            /\ UNCHANGED cmd_current_sema
    IN
    /\ allowAction
    /\ epoch' = epoch + 1
    /\ IF is_leader
        THEN to_follower
        ELSE to_leader

    /\ UNCHANGED local_vars
    /\ UNCHANGED <<db_log, commit_pos>>
    /\ UNCHANGED db_locked

----------------------------------------------------------------------------

AddCommand(n, v) ==
    LET
        on_cmd_leader ==
            /\ goto(n, "LockDB")

        on_cmd_follower ==
            /\ goto(n, "WaitOnSema")
    IN
    /\ allowAction
    /\ is_leader
    /\ pc[n] = "Init"

    /\ cmd_buffer' = Append(cmd_buffer, v)
    /\ cmd_sema_list' = [cmd_sema_list EXCEPT ![cmd_current_sema] = @ + 1]
    /\ IF Len(cmd_buffer) = 0
        THEN on_cmd_leader
        ELSE on_cmd_follower

    /\ setLocal(n, local_epoch, epoch)
    /\ setLocal(n, local_sema, cmd_current_sema)
    /\ setLocal(n, local_commit_pos, Len(db_log) + Len(cmd_buffer'))

    /\ UNCHANGED local_log
    /\ UNCHANGED cmd_current_sema
    /\ UNCHANGED db_locked
    /\ UNCHANGED leader_vars
    /\ UNCHANGED <<db_log, commit_pos, commit_sema>>

----------------------------------------------------------------------------

LockDB(n) ==
    /\ pc[n] = "LockDB"
    /\ db_locked = 0
    /\ db_locked' = db_locked + 1
    /\ goto(n, "ClearCmdBuffer")

    /\ UNCHANGED <<local_epoch, local_sema, local_log, local_commit_pos>>
    /\ UNCHANGED num_action
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED leader_vars
    /\ UNCHANGED <<db_log, commit_pos, commit_sema>>

----------------------------------------------------------------------------

ClearCmdBuffer(n) ==
    LET
        on_reject ==
            /\ goto(n, "WaitOnSema")
            /\ db_locked' = db_locked - 1
            /\ UNCHANGED <<cmd_buffer, cmd_current_sema>>
            /\ UNCHANGED local_log
            /\ UNCHANGED commit_sema

        i == cmd_current_sema
        next_index == (i % 2) + 1

        map_fn(v) == [
            epoch |-> epoch,
            value |-> v
        ]

        mem_log == MapSeq(cmd_buffer, map_fn)

        epoch_match ==
            epoch = local_epoch[n]

        on_normal ==
            /\ cmd_buffer' = <<>>
            /\ cmd_current_sema' = next_index
            /\ local_log' = [local_log EXCEPT ![n] = mem_log]
            /\ commit_sema' = commit_sema + 1
            /\ goto(n, "AddToDBLog")
            /\ UNCHANGED db_locked
    IN
    /\ pc[n] = "ClearCmdBuffer"

    /\ IF epoch_match
        THEN on_normal
        ELSE on_reject

    /\ UNCHANGED <<local_epoch, local_sema>>
    /\ UNCHANGED local_commit_pos
    /\ UNCHANGED num_action
    /\ UNCHANGED cmd_sema_list
    /\ UNCHANGED leader_vars
    /\ UNCHANGED <<db_log, commit_pos>>

----------------------------------------------------------------------------

AddToDBLog(n) ==
    LET
        on_normal ==
            /\ db_log' = db_log \o local_log[n]
            /\ goto(n, "WaitCommitPos")
            /\ UNCHANGED db_locked

        on_fail ==
            /\ goto(n, "WaitOnSema")
            /\ db_locked' = db_locked - 1
            /\ UNCHANGED db_log
    IN
    /\ pc[n] = "AddToDBLog"

    /\ IF local_epoch[n] = epoch
        THEN on_normal
        ELSE on_fail
    /\ setLocal(n, local_log, <<>>)

    /\ UNCHANGED commit_sema
    /\ UNCHANGED local_commit_pos
    /\ UNCHANGED <<local_epoch, local_sema>>
    /\ UNCHANGED num_action
    /\ UNCHANGED commit_pos
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED leader_vars

----------------------------------------------------------------------------

IncCommitPos ==
    /\ Len(db_log) > commit_pos
    /\ is_leader

    /\ commit_pos' = Len(db_log)
    /\ commit_sema' = 0

    /\ UNCHANGED leader_vars
    /\ UNCHANGED db_locked
    /\ UNCHANGED db_log
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED num_action
    /\ UNCHANGED local_vars

----------------------------------------------------------------------------

WaitOnSema(n) ==
    LET
        sem == local_sema[n]

        wait_cond ==
            local_epoch[n] = epoch =>
                cmd_sema_list[sem] = 0
    IN
    /\ pc[n] = "WaitOnSema"
    /\ wait_cond

    /\ goto(n, "Init")
    /\ setLocal(n, local_epoch, nil)
    /\ setLocal(n, local_sema, nil)
    /\ setLocal(n, local_commit_pos, nil)

    /\ UNCHANGED local_log
    /\ UNCHANGED db_locked
    /\ UNCHANGED <<cmd_buffer, cmd_sema_list, cmd_current_sema>>
    /\ UNCHANGED <<db_log, commit_pos, commit_sema>>
    /\ UNCHANGED num_action
    /\ UNCHANGED leader_vars

----------------------------------------------------------------------------

WaitCommitPos(n) ==
    LET
        epoch_matched == epoch = local_epoch[n]

        wait_cond ==
            epoch_matched =>
                /\ commit_sema = 0
                /\ local_commit_pos[n] <= commit_pos

        sem == local_sema[n]

        on_normal ==
            /\ cmd_sema_list' = [cmd_sema_list EXCEPT ![sem] = 0]

        on_reject ==
            /\ UNCHANGED cmd_sema_list
    IN
    /\ pc[n] = "WaitCommitPos"
    /\ wait_cond

    /\ goto(n, "WaitOnSema")
    /\ IF epoch_matched
        THEN on_normal
        ELSE on_reject
    /\ db_locked' = db_locked - 1

    /\ UNCHANGED <<local_commit_pos, local_epoch, local_sema, local_log>>
    /\ UNCHANGED <<db_log, commit_pos, commit_sema>>
    /\ UNCHANGED <<cmd_buffer, cmd_current_sema>>
    /\ UNCHANGED num_action
    /\ UNCHANGED leader_vars

----------------------------------------------------------------------------

TerminateCond ==
    /\ num_action = max_num_action
    /\ db_locked = 0
    /\ commit_sema = 0
    /\ \A n \in Node:
        /\ pc[n] = "Init"
    /\ \A i \in DOMAIN cmd_sema_list:
        /\ cmd_sema_list[i] = 0
    /\ cmd_buffer = <<>>

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

----------------------------------------------------------------------------

Next ==
    \/ ChangeLeader
    \/ \E n \in Node, v \in Value:
        \/ AddCommand(n, v)
    \/ \E n \in Node:
        \/ LockDB(n)
        \/ ClearCmdBuffer(n)
        \/ AddToDBLog(n)
        \/ WaitCommitPos(n)
        \/ WaitOnSema(n)
    \/ IncCommitPos
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

----------------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

------------------------

onlyLeaderCanChangeDBStep ==
    LET
        add_to_log ==
            /\ is_leader
            /\ Len(db_log') > Len(db_log)
            /\ UNCHANGED commit_pos

        inc_pos ==
            /\ is_leader
            /\ commit_pos' > commit_pos
            /\ UNCHANGED db_log

        unchanged_step ==
            /\ UNCHANGED db_log
            /\ UNCHANGED commit_pos
    IN
    \/ add_to_log
    \/ inc_pos
    \/ unchanged_step

OnlyLeaderCanChangeDB ==
    [][onlyLeaderCanChangeDBStep]_vars

------------------------

AddToDBLogMustNotEmpty ==
    \A n \in Node:
        pc[n] = "AddToDBLog" => Len(local_log[n]) > 0

------------------------

NotAllowConcurrentAddLog ==
    LET
        is_running(n) ==
            \/ pc[n] = "AddToDBLog"
            \/ pc[n] = "WaitCommitPos"

        running == {n \in Node: is_running(n)}
    IN
        Cardinality(running) <= 1

------------------------

CommitPosValidAfterWaitSema ==
    \A n \in Node:
        LET
            pre_cond ==
                /\ ENABLED WaitOnSema(n)
                /\ epoch = local_epoch[n]
        IN
        pre_cond => local_commit_pos[n] <= commit_pos

----------------------------------------------------------------------------

====

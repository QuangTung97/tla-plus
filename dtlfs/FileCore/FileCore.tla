---- MODULE FileCore ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Node, File, max_num_action, nil

VARIABLES
    num_action, used_files,
    mem_file, db_file,
    pc, local_file,
    last_seq, action_list

vars == <<
    num_action, used_files,
    mem_file, db_file,
    pc, local_file,
    last_seq, action_list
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

SeqNum == 10..19

Action ==
    LET
        put_file == [
            seq: SeqNum,
            type: {"PutFile"},
            file: File
        ]
    IN
    UNION {put_file}

PC == {"Init", "CreateFileLoadDB", "CreateFileMem"}

-------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ used_files \subseteq File
    /\ mem_file \in [File -> Null(MemState)]
    /\ db_file \in [File -> Null(DBState)]

    /\ pc \in [Node -> PC]
    /\ local_file \in [Node -> Null(File)]

    /\ last_seq \in SeqNum
    /\ action_list \in Seq(Action)

Init ==
    /\ num_action = 0
    /\ used_files = {}
    /\ mem_file = [f \in File |-> nil]
    /\ db_file = [f \in File |-> nil]

    /\ pc = [n \in Node |-> "Init"]
    /\ local_file = [n \in Node |-> nil]

    /\ last_seq = 10
    /\ action_list = <<>>

-------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

goto(n, l) ==
    pc' = [pc EXCEPT ![n] = l]

-------------------------------------------------------------------------

CreateFile(n, f) ==
    /\ allowAction
    /\ pc[n] = "Init"
    /\ mem_file[f] = nil

    /\ local_file' = [local_file EXCEPT ![n] = f]
    /\ goto(n, "CreateFileLoadDB")

    /\ UNCHANGED mem_file
    /\ UNCHANGED db_file
    /\ UNCHANGED used_files
    /\ UNCHANGED <<last_seq, action_list>>

-------------------------------------------------------------------------

CreateFileLoadDB(n) ==
    /\ pc[n] = "CreateFileLoadDB"

    /\ goto(n, "CreateFileMem")

    /\ UNCHANGED num_action
    /\ UNCHANGED used_files
    /\ UNCHANGED local_file
    /\ UNCHANGED mem_file
    /\ UNCHANGED db_file
    /\ UNCHANGED <<last_seq, action_list>>

-------------------------------------------------------------------------

CreateFileMem(n) ==
    LET
        f == local_file[n]

        state == [
            revision |-> 21
        ]

        action == [
            seq |-> last_seq',
            type |-> "PutFile",
            file |-> f
        ]
    IN
    /\ pc[n] = "CreateFileMem"

    /\ mem_file' = [mem_file EXCEPT ![f] = state]
    /\ used_files' = used_files \union {f}
    /\ last_seq' = last_seq + 1
    /\ action_list' = Append(action_list, action)
    /\ goto(n, "Init")

    /\ UNCHANGED num_action
    /\ UNCHANGED local_file
    /\ UNCHANGED db_file

-------------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

-------------------------------------------------------------------------

Next ==
    \/ \E n \in Node, f \in File:
        \/ CreateFile(n, f)
    \/ \E n \in Node:
        \/ CreateFileLoadDB(n)
        \/ CreateFileMem(n)
    \/ Terminated

Spec == Init /\ [][Next]_vars

-------------------------------------------------------------------------

====

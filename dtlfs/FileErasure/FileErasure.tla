---- MODULE FileErasure ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS File, Storage, Value, max_num_blocks, num_parity, nil

VARIABLES
    db_file, file_groups, file_blocks, tmp_values

vars == <<
    db_file, file_groups, file_blocks, tmp_values
>>

----------------------------------------------------------------------------------

ASSUME Cardinality(Storage) >= max_num_blocks + num_parity

----------------------------------------------------------------------------------

Null(S) == S \union {nil}

----------------------------------------------------------------------------------

FileInfo == [
    num_blocks: Nat,
    size: Nat
]

GroupInfo == [
    version: Nat,
    num_blocks: Nat,
    num_written: Nat
]

BlockInfo == [
    storage: Storage
]

BlockNum == 1..9

TmpValue == [
    file: File,
    block: BlockNum,
    value: Value
]

----------------------------------------------------------------------------------

TypeOK ==
    /\ db_file \in [File -> Null(FileInfo)]
    /\ file_groups \in [File -> Seq(GroupInfo)]
    /\ file_blocks \in [File -> Seq(BlockInfo)]
    /\ tmp_values \subseteq TmpValue

Init ==
    /\ db_file = [f \in File |-> nil]
    /\ file_groups = [f \in File |-> <<>>]
    /\ file_blocks = [f \in File |-> <<>>]
    /\ tmp_values = {}

----------------------------------------------------------------------------------

CreateFile(f) ==
    LET
        info == [
            num_blocks |-> 0,
            size |-> 0
        ]
    IN
    /\ db_file[f] = nil
    /\ db_file' = [db_file EXCEPT ![f] = info]
    /\ UNCHANGED file_groups
    /\ UNCHANGED file_blocks
    /\ UNCHANGED tmp_values

----------------------------------------------------------------------------------

TerminateCond ==
    /\ FALSE

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

----------------------------------------------------------------------------------

Next ==
    \/ \E f \in File:
        \/ CreateFile(f)
    \/ Terminated

Spec == Init /\ [][Next]_vars

====

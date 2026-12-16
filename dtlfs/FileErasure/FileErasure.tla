---- MODULE FileErasure ----
EXTENDS TLC, Integers, Sequences, FiniteSets

CONSTANTS File, Storage, max_num_blocks, num_parity, nil

VARIABLES
    db_file, file_groups, tmp_values

vars == <<
    db_file, file_groups, tmp_values
>>

----------------------------------------------------------------------------------

ASSUME Cardinality(Storage) >= max_num_blocks + num_parity

----------------------------------------------------------------------------------

Null(S) == S \union {nil}

----------------------

MapSeq(values, fn(_)) ==
    [i \in DOMAIN values |-> fn(values[i])]

ASSUME MapSeq(<<11, 12, 13>>, LAMBDA x: x + 2) = <<13, 14, 15>>

----------------------

DeleteSeq(values, index) ==
    LET
        new_len == Len(values) - 1

        fn(i) ==
            IF i < index
                THEN values[i]
                ELSE values[i + 1]
    IN
    [i \in 1..new_len |-> fn(i)]

ASSUME DeleteSeq(<<11, 12, 13>>, 1) = <<12, 13>>
ASSUME DeleteSeq(<<11, 12, 13>>, 2) = <<11, 13>>

----------------------

RECURSIVE SumSeq(_)

SumSeq(values) ==
    IF Len(values) = 0
        THEN 0
        ELSE values[1] + SumSeq(Tail(values))

ASSUME SumSeq(<<11, 12, 13>>) = 36
ASSUME SumSeq(<<>>) = 0

----------------------

RECURSIVE MulSeq(_)

MulSeq(values) ==
    IF Len(values) = 0
        THEN 1
        ELSE values[1] * MulSeq(Tail(values))

ASSUME MulSeq(<<3, 4, 5>>) = 60
ASSUME MulSeq(<<>>) = 1

----------------------------------------------------------------------------------

\* values is a sequence of <<chunk, value>>
computeReedSolomonElem(values, i, new_pos) ==
    LET
        xi == values[i][1] \* pos at i

        pos_list == DeleteSeq(MapSeq(values, LAMBDA x: x[1]), i)

        upper_list == MapSeq(pos_list, LAMBDA x: new_pos - x)
        lower_list == MapSeq(pos_list, LAMBDA x: xi - x)

        top_val == values[i][2] * MulSeq(upper_list)
        bottom_val == MulSeq(lower_list)
    IN
        <<top_val, bottom_val>>

ASSUME computeReedSolomonElem(<<<<1, 13>>, <<2, 14>>>>, 1, 3) = <<13, -1>>
ASSUME computeReedSolomonElem(<<<<1, 13>>, <<2, 14>>>>, 2, 3) = <<28, 1>>
ASSUME computeReedSolomonElem(<<<<1, 13>>, <<2, 14>>>>, 1, 4) = <<26, -1>>
ASSUME computeReedSolomonElem(<<<<1, 13>>, <<2, 14>>>>, 1, 1) = <<-13, -1>>

----------------------

computeReedSolomon(values, new_pos) ==
    LET
        elem_fn(i) ==
            computeReedSolomonElem(values, i, new_pos)

        elems == [i \in DOMAIN values |-> elem_fn(i)]

        bot_total == MulSeq(MapSeq(elems, LAMBDA x: x[2]))
        top_total == SumSeq(MapSeq(elems, LAMBDA x: x[1] * (bot_total \div x[2])))
    IN
        top_total \div bot_total

----------------------

ASSUME computeReedSolomon(<<<<1, 13>>, <<2, 14>>>>, 3) = 15
ASSUME computeReedSolomon(<<<<1, 13>>, <<2, 14>>>>, 1) = 13
ASSUME computeReedSolomon(<<<<1, 13>>, <<2, 14>>>>, 2) = 14
ASSUME computeReedSolomon(<<<<1, 13>>, <<2, 14>>>>, 4) = 16
ASSUME computeReedSolomon(<<<<1, 13>>, <<4, 16>>>>, 2) = 14
ASSUME computeReedSolomon(<<<<1, 13>>, <<2, 14>>, <<3, 18>>>>, 4) = 25
ASSUME computeReedSolomon(<<<<1, 13>>, <<4, 25>>, <<3, 18>>>>, 2) = 14
ASSUME computeReedSolomon(<<<<1, 13>>>>, 2) = 13
ASSUME computeReedSolomon(<<<<2, 13>>>>, 1) = 13

----------------------------------------------------------------------------------

Value == 31..32

FileInfo == [
    num_blocks: Nat,
    size: Nat
]

GroupNum == 1..3

ChunkNum == 1..(max_num_blocks + num_parity)

ChunkInfo == [
    num: ChunkNum,
    status: {"Writing"}
]

GroupInfo == [
    num: GroupNum,
    version: Nat,
    num_blocks: Nat,
    chunks: Seq(ChunkInfo)
]

TmpValue == [
    file: File,
    group: GroupNum,
    chunk: ChunkNum,
    value: Value
]

----------------------------------------------------------------------------------

TypeOK ==
    /\ db_file \in [File -> Null(FileInfo)]
    /\ file_groups \in [File -> Seq(GroupInfo)]
    /\ tmp_values \subseteq TmpValue

Init ==
    /\ db_file = [f \in File |-> nil]
    /\ file_groups = [f \in File |-> <<>>]
    /\ tmp_values = {}

----------------------------------------------------------------------------------

groupNumFromBlockNum(block) ==
    ((block - 1) \div max_num_blocks) + 1

ASSUME groupNumFromBlockNum(1) = 1
ASSUME groupNumFromBlockNum(2) = 1
ASSUME groupNumFromBlockNum(3) = 2
ASSUME groupNumFromBlockNum(4) = 2
ASSUME groupNumFromBlockNum(5) = 3

----------------------

chunkNumFromBlockNum(block) ==
    ((block - 1) % max_num_blocks) + 1

ASSUME chunkNumFromBlockNum(1) = 1
ASSUME chunkNumFromBlockNum(2) = 2
ASSUME chunkNumFromBlockNum(3) = 1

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
    /\ UNCHANGED tmp_values

----------------------------------------------------------------------------------

writeNewBlock(f, v) ==
    LET
        block == db_file[f].size + 1
        group == groupNumFromBlockNum(block)
        chunk == chunkNumFromBlockNum(block)

        tmp_entry == [
            file |-> f,
            group |-> group,
            chunk |-> chunk,
            value |-> v
        ]

        new_chunk == [
            num |-> chunk,
            status |-> "Writing"
        ]

        new_info == [
            num |-> group,
            version |-> 1,
            num_blocks |-> 1,
            chunks |-> <<new_chunk>>
        ]
    IN
    /\ block <= 3
    /\ db_file' = [db_file EXCEPT ![f].size = block]
    /\ file_groups' = [file_groups EXCEPT ![f] = Append(@, new_info)]
    /\ tmp_values' = tmp_values \union {tmp_entry}

WriteBlock(f, v) ==
    /\ db_file[f] # nil
    /\ writeNewBlock(f, v)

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
    \/ \E f \in File, v \in Value:
        \/ WriteBlock(f, v)
    \/ Terminated

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------------

GroupInfoInv ==
    \A f \in File:
        \A num \in DOMAIN file_groups[f]:
            LET
                group_info == file_groups[f][num]
            IN
            /\ num = group_info.num
            /\ \A chunk \in DOMAIN group_info.chunks:
                    chunk = group_info.chunks[chunk].num
            /\ Len(group_info.chunks) = group_info.num_blocks + num_parity

====

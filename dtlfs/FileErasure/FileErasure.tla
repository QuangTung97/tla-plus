---- MODULE FileErasure ----
EXTENDS TLC, Integers, Sequences, FiniteSets

CONSTANTS
    File, Storage, max_num_action,
    max_num_blocks, num_parity, max_file_size,
    nil

VARIABLES
    num_action,
    db_file, last_version, file_groups, tmp_values,
    storage_file, storage_chunk

core_vars == <<
    db_file, last_version, file_groups, tmp_values
>>

storage_vars == <<
    storage_file, storage_chunk
>>

vars == <<
    num_action,
    core_vars,
    storage_vars
>>

----------------------------------------------------------------------------------

ASSUME Cardinality(Storage) >= max_num_blocks + num_parity

----------------------------------------------------------------------------------

Null(S) == S \union {nil}

----------------------

Range(f) == {f[x]: x \in DOMAIN f}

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

RECURSIVE FindSeq(_, _)

FindSeq(pred(_), values) ==
    IF Len(values) = 0 THEN
        1
    ELSE IF pred(values[1]) THEN
        1
    ELSE
        1 + FindSeq(pred, Tail(values))

ASSUME FindSeq(LAMBDA x: x = 12, <<11, 12, 13>>) = 2
ASSUME FindSeq(LAMBDA x: x = 14, <<11, 12, 13>>) = 4
ASSUME FindSeq(LAMBDA x: x = 12, <<>>) = 1

----------------------

DeleteFrom(values, fn(_)) ==
    LET
        last == FindSeq(fn, values) - 1
    IN
        [i \in 1..last |-> values[i]]

ASSUME DeleteFrom(<<11, 12, nil, 13, nil>>, LAMBDA x: x = nil) = <<11, 12>>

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

----------------------

ceilDiv(a, b) ==
    (a + (b - 1)) \div b

ASSUME ceilDiv(3, 2) = 2
ASSUME ceilDiv(4, 2) = 2
ASSUME ceilDiv(5, 2) = 3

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

IsMapOf(f, A, B) ==
    /\ DOMAIN f \subseteq A
    /\ Range(f) \subseteq B

MapPut(f, k, v) ==
    LET
        old_domain == DOMAIN f
        new_domain == old_domain \union {k}
        value_fn(x) ==
            IF x \in old_domain
                THEN f[x]
                ELSE v
    IN
        [x \in new_domain |-> value_fn(x)]

----------------------------------------------------------------------------------

Value == 31..32

Version == 40..49

FileInfo == [
    deleted: BOOLEAN,
    written_size: Nat,
    expected_size: Nat,
    version: Version,
    storages: Seq(Storage)
]

GroupNum == 1..ceilDiv(max_file_size, max_num_blocks)

ChunkNum == 1..(max_num_blocks + num_parity)

FileChunk == File \X GroupNum \X ChunkNum

ChunkInfo == [
    num: ChunkNum,
    version: Version,
    status: {"Writing", "Ready"}
]

GroupInfo == [
    num: GroupNum,
    num_blocks: Nat,
    storages: Seq(Storage),
    chunks: Seq(ChunkInfo)
]

StorageFile == [
    expected_size: Nat,
    version: Version
]

StorageChunk == [
    version: Version,
    value: Value
]

----------------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ db_file \in [File -> Null(FileInfo)]
    /\ last_version \in Version
    /\ file_groups \in [File -> Seq(GroupInfo)]

    /\ IsMapOf(tmp_values, Version, Value)

    /\ storage_file \in [Storage -> [File -> Null(StorageFile)]]
    /\ /\ DOMAIN storage_chunk = Storage
       /\ \A s \in Storage:
            IsMapOf(storage_chunk[s], FileChunk, StorageChunk)

Init ==
    /\ num_action = 0
    /\ db_file = [f \in File |-> nil]
    /\ last_version = 40
    /\ file_groups = [f \in File |-> <<>>]

    /\ tmp_values = <<>>

    /\ storage_file = [s \in Storage |-> [f \in File |-> nil]]
    /\ storage_chunk = [s \in Storage |-> <<>>]

----------------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

----------------------

groupNumFromBlockNum(block) ==
    ((block - 1) \div max_num_blocks) + 1

----------------------

chunkNumFromBlockNum(block) ==
    ((block - 1) % max_num_blocks) + 1

----------------------

StorageListMap ==
    LET num_elem == max_num_blocks + num_parity IN
    [1..num_elem -> Storage]

----------------------

isStorageList(storages) ==
    Cardinality(Range(storages)) = Len(storages)

----------------------------------------------------------------------------------

CreateFile(f) ==
    LET
        info(storages) == [
            deleted |-> FALSE,
            written_size |-> 0,
            expected_size |-> 0,
            version |-> last_version',
            storages |-> storages
        ]
    IN
    /\ db_file[f] = nil
    /\ allowAction
    /\ last_version' = last_version + 1
    /\ \E storages \in StorageListMap:
        /\ isStorageList(storages)
        /\ db_file' = [db_file EXCEPT ![f] = info(storages)]
    /\ UNCHANGED file_groups
    /\ UNCHANGED tmp_values
    /\ UNCHANGED storage_vars

----------------------------------------------------------------------------------

buildParityChunks(current, version) ==
    LET
        info(i) == [
            num |-> Len(current) + i,
            version |-> version,
            status |-> "Writing"
        ]

        parity_chunks == [i \in 1..num_parity |-> info(i)]
    IN
    current \o parity_chunks

----------------------------------------------------------------------------------

writeNewBlock(f, v) ==
    LET
        block == db_file[f].expected_size + 1
        g == groupNumFromBlockNum(block)
        c == chunkNumFromBlockNum(block)

        new_chunk == [
            num |-> c,
            version |-> last_version',
            status |-> "Writing"
        ]

        insert_chunks == buildParityChunks(<<new_chunk>>, last_version')

        new_group == [
            num |-> g,
            num_blocks |-> 1,
            storages |-> SubSeq(db_file[f].storages, 1, Len(insert_chunks)),
            chunks |-> insert_chunks
        ]

        on_new_group ==
            /\ file_groups' = [file_groups EXCEPT ![f] = Append(@, new_group)]

        old_group == file_groups[f][g]
        old_chunks ==
            SubSeq(old_group.chunks, 1, old_group.num_blocks)

        updated_chunks ==
            buildParityChunks(Append(old_chunks, new_chunk), last_version')

        on_update_group ==
            /\ file_groups' = [file_groups EXCEPT
                    ![f][g].num_blocks = @ + 1,
                    ![f][g].chunks = updated_chunks,
                    ![f][g].storages = Append(@, db_file[f].storages[c])
                ]
    IN
    /\ block <= max_file_size
    /\ db_file' = [db_file EXCEPT ![f].expected_size = block]
    /\ last_version' = last_version + 1
    /\ IF g > Len(file_groups[f])
        THEN on_new_group
        ELSE on_update_group
    /\ tmp_values' = MapPut(tmp_values, last_version', v)

WriteBlock(f, v) ==
    /\ allowAction
    /\ db_file[f] # nil
    /\ ~db_file[f].deleted

    /\ writeNewBlock(f, v)
    /\ UNCHANGED storage_vars

----------------------------------------------------------------------------------

doWriteChunk(s, f, g, c) ==
    LET
        info == file_groups[f][g].chunks[c]
        version == info.version

        fc == <<f, g, c>>

        new_file_info == [
            expected_size |-> db_file[f].expected_size,
            version |-> version
        ]

        new_chunk_info == [
            version |-> version,
            value |-> tmp_values[version]
        ]
    IN
    /\ info.status = "Writing"
    /\ db_file[f].storages[c] = s
    /\ version \in DOMAIN tmp_values
    /\ fc \in DOMAIN storage_chunk[s] =>
            storage_chunk[s][fc].version < version

    /\ storage_file' = [storage_file EXCEPT ![s][f] = new_file_info]
    /\ storage_chunk' = [storage_chunk EXCEPT
            ![s] = MapPut(@, fc, new_chunk_info)
        ]

    /\ UNCHANGED tmp_values
    /\ UNCHANGED db_file
    /\ UNCHANGED file_groups
    /\ UNCHANGED last_version

WriteChunk(s, f) ==
    /\ db_file[f] # nil
    /\ \E g \in DOMAIN file_groups[f]:
            \E c \in DOMAIN file_groups[f][g].chunks:
                doWriteChunk(s, f, g, c)
    /\ UNCHANGED num_action

----------------------------------------------------------------------------------

RECURSIVE increaseNumWritten(_, _)

increaseNumWritten(sum, input_groups) ==
    LET
        group == input_groups[1]

        written_chunks == {
            c \in DOMAIN group.chunks:
                group.chunks[c].status = "Ready"
        }
    IN
    IF Len(input_groups) = 0 THEN
        sum
    ELSE IF Cardinality(written_chunks) < group.num_blocks THEN
        sum
    ELSE
        increaseNumWritten(sum + group.num_blocks, Tail(input_groups))

----------------------------------------------------------------------------------

doFinishWriting(f, g, c) ==
    LET
        fc == <<f, g, c>>

        group == file_groups[f][g]
        s == group.storages[c]

        new_size == increaseNumWritten(0, file_groups'[f])
    IN
    /\ fc \in DOMAIN storage_chunk[s]
    /\ group.chunks[c].status = "Writing"

    /\ file_groups' = [file_groups EXCEPT ![f][g].chunks[c].status = "Ready"]
    /\ db_file' = [db_file EXCEPT ![f].written_size = new_size]

    /\ UNCHANGED last_version
    /\ UNCHANGED num_action
    /\ UNCHANGED tmp_values

FinishWriting(f) ==
    /\ db_file[f] # nil
    /\ \E g \in DOMAIN file_groups[f]:
            \E c \in DOMAIN file_groups[f][g].chunks:
                doFinishWriting(f, g, c)
    /\ UNCHANGED storage_vars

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
        \/ FinishWriting(f)
    \/ \E f \in File, v \in Value:
        \/ WriteBlock(f, v)
    \/ \E s \in Storage, f \in File:
        \/ WriteChunk(s, f)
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
            /\ Len(group_info.storages) = Len(group_info.chunks)

----------------------

WrittenSizeAndChunkReadyInv ==
    \A f \in File:
        LET
            pre_cond ==
                /\ db_file[f] # nil

            groups == file_groups[f]

            is_fully_written(group) ==
                LET
                    ready_chunks == {
                        c \in DOMAIN group.chunks:
                        group.chunks[c].status = "Ready"
                    }
                IN
                Cardinality(ready_chunks) = group.num_blocks

            map_fn(group) ==
                IF is_fully_written(group)
                    THEN group.num_blocks
                    ELSE 0

            written_blocks == DeleteFrom(
                MapSeq(groups, map_fn), LAMBDA x: x = nil
            )
        IN
        pre_cond => SumSeq(written_blocks) = db_file[f].written_size

----------------------

\* TODO add delete logic
\* TODO add inv between expected_size and deleted
\* TODO add proper terminated condition
\* TODO add migrate storages logic
\* TODO how to deal with error when write chunk? => update expected size?

====

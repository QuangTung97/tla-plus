---- MODULE SimpleErasure ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Storage, Value, max_num_blocks, max_num_action, nil

VARIABLES
    num_action,
    db_file, file_blocks, last_version,
    storage_file, storage_blocks

core_vars == <<
    num_action,
    db_file, file_blocks, last_version
>>

storage_vars == <<
    storage_file, storage_blocks
>>

vars == <<
    core_vars,
    storage_vars
>>

---------------------------------------------------------------------------

Null(S) == S \union {nil}

-------------------

Range(f) == {f[x]: x \in DOMAIN f}

-------------------

IsMapOf(f, A, B) ==
    /\ DOMAIN f \subseteq A
    /\ Range(f) \subseteq B

-------------------

MapPut(f, k, v) ==
    LET
        old_domain == DOMAIN f
        new_domain == old_domain \union {k}
        set_fn(x) ==
            IF x = k
                THEN v
                ELSE f[x]
    IN
    [x \in new_domain |-> set_fn(x)]

---------------------------------------------------------------------------

Version == 10..19

FileInfo == [
    written_size: Nat,
    expected_size: Nat,
    version: Version,
    storage: Storage
]

BlockInfo == [
    storage: Storage,
    version: Version,
    value: Value,
    status: {"Writing", "Ready"}
]

StorageFile == [
    version: Version,
    size: Nat
]

StorageBlock == [
    version: Version,
    value: Value
]

---------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ db_file \in Null(FileInfo)
    /\ file_blocks \in Seq(BlockInfo)
    /\ last_version \in Version

    /\ storage_file \in [Storage -> Null(StorageFile)]

Init ==
    /\ num_action = 0
    /\ db_file = nil
    /\ file_blocks = <<>>
    /\ last_version = 10

    /\ storage_file = [s \in Storage |-> nil]
    /\ storage_blocks = [s \in Storage |-> <<>>]

---------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

---------------------------------------------------------------------------

CreateFile(s) ==
    LET
        info == [
            expected_size |-> 0,
            written_size |-> 0,
            storage |-> s,
            version |-> 10
        ]
    IN
    /\ db_file = nil
    /\ db_file' = info

    /\ UNCHANGED num_action
    /\ UNCHANGED last_version
    /\ UNCHANGED file_blocks
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

WriteNewBlock(v) ==
    LET
        b == Len(file_blocks) + 1
        s == db_file.storage

        block == [
            storage |-> s,
            version |-> last_version',
            value |-> v,
            status |-> "Writing"
        ]
    IN
    /\ allowAction
    /\ db_file # nil
    /\ Len(file_blocks) < max_num_blocks

    /\ last_version' = last_version + 1
    /\ db_file' = [db_file EXCEPT
            !.expected_size = @ + 1,
            !.version = last_version'
        ]
    /\ file_blocks' = Append(file_blocks, block)

    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

doUpdateBlock(b, v) ==
    LET
        block == file_blocks[b]
    IN
    /\ block.value # v

    /\ last_version' = last_version + 1
    /\ file_blocks' = [file_blocks EXCEPT
            ![b].version = last_version',
            ![b].value = v,
            ![b].status = "Writing"
        ]

    /\ UNCHANGED db_file
    /\ UNCHANGED storage_vars

UpdateBlock(v) ==
    /\ db_file # nil
    /\ allowAction
    /\ \E b \in DOMAIN file_blocks:
        /\ doUpdateBlock(b, v)

---------------------------------------------------------------------------

doStorageWriteBlock(s, b) ==
    LET
        block == file_blocks[b]

        disabled_cond ==
            /\ storage_file[s] # nil
            /\ b \in DOMAIN storage_blocks[s]
            /\ storage_blocks[s][b].version >= block.version

        file_info == [
            version |-> db_file.version,
            size |-> db_file.expected_size
        ]

        block_info == [
            version |-> block.version,
            value |-> block.value
        ]
    IN
    /\ ~disabled_cond
    /\ block.storage = s

    /\ storage_file' = [storage_file EXCEPT ![s] = file_info]
    /\ storage_blocks' = [storage_blocks EXCEPT ![s] = MapPut(@, b, block_info)]

    /\ UNCHANGED core_vars

StorageWriteBlock(s) ==
    /\ db_file # nil
    /\ \E b \in DOMAIN file_blocks:
        /\ doStorageWriteBlock(s, b)

---------------------------------------------------------------------------

doFinishWrite(s, b) ==
    /\ file_blocks[b].status = "Writing"
    /\ b \in DOMAIN storage_blocks[s]
    /\ file_blocks[b].version = storage_blocks[s][b].version

    /\ file_blocks' = [file_blocks EXCEPT ![b].status = "Ready"]
    /\ db_file' = [db_file EXCEPT !.written_size = @ + 1]

    /\ UNCHANGED last_version
    /\ UNCHANGED storage_vars
    /\ UNCHANGED num_action

FinishWrite(s) ==
    /\ db_file # nil
    /\ \E b \in DOMAIN file_blocks:
        doFinishWrite(s, b)

---------------------------------------------------------------------------

TerminateCond ==
    /\ db_file # nil
    /\ db_file.expected_size = db_file.written_size
    /\ \A b \in DOMAIN file_blocks:
        /\ file_blocks[b].status = "Ready"

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------------------

Next ==
    \/ \E s \in Storage:
        \/ CreateFile(s)
        \/ StorageWriteBlock(s)
        \/ FinishWrite(s)
    \/ \E v \in Value:
        \/ WriteNewBlock(v)
        \/ UpdateBlock(v)
    \/ Terminated

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------

StorageBlockTypeOK ==
    /\ DOMAIN storage_blocks = Storage
    /\ \A s \in Storage: IsMapOf(storage_blocks[s], Nat, StorageBlock)

-------------------

FileExpectedSizeInv ==
    db_file # nil =>
        /\ db_file.expected_size = Len(file_blocks)

-------------------

VersionValueMatchWhenReady ==
    \A b \in DOMAIN file_blocks:
        LET
            block == file_blocks[b]
            s == block.storage

            pre_cond ==
                block.status = "Ready"

            cond ==
                /\ b \in DOMAIN storage_blocks[s]
                /\ storage_blocks[s][b].version = block.version
                /\ storage_blocks[s][b].value = block.value
        IN
            pre_cond => cond

-------------------

FileWrittenSizeInv ==
    LET
        new_size == db_file.written_size + 1

        pre_cond ==
            /\ db_file # nil
            /\ new_size <= Len(file_blocks)

        cond ==
            /\ file_blocks[new_size].status = "Writing"
    IN
        pre_cond => cond


====

---- MODULE SimpleErasure ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS Storage, Value, max_num_blocks, max_num_action, nil

VARIABLES
    num_action,
    db_file, file_blocks, last_version,
    storage_file, storage_blocks, storage_versions

core_vars == <<
    num_action,
    db_file, file_blocks, last_version
>>

storage_vars == <<
    storage_file, storage_blocks, storage_versions
>>

vars == <<
    core_vars,
    storage_vars
>>

---------------------------------------------------------------------------

Null(S) == S \union {nil}

-------------------

Min(S) == CHOOSE x \in S: \A y \in S: y >= x

Max(S) == CHOOSE x \in S: \A y \in S: y <= x

ASSUME Min({11, 12, 13}) = 11
ASSUME Max({11, 12, 13}) = 13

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

-------------------

MapDeleteFn(m, delete_fn(_)) ==
    LET
        new_domain == {x \in DOMAIN m: ~delete_fn(x)}
    IN
    [x \in new_domain |-> m[x]]

ASSUME MapDeleteFn(<<11, 12, 13>>, LAMBDA k: k = 3) = <<11, 12>>
ASSUME MapDeleteFn(<<11, 12, 13>>, LAMBDA k: k < 3) = (3 :> 13)

-------------------

MapDomainSize(m) == Cardinality(DOMAIN m)

---------------------------------------------------------------------------

Version == 10..19

FileInfo == [
    written_size: Nat,
    expected_size: Nat,
    version: Version,
    storage: Storage,
    truncating: BOOLEAN,
    syncing: SUBSET Storage,
    migrated_at: Null(Nat),
    deleting: SUBSET Storage,
    deleted: BOOLEAN
]

BlockVersion == [
    storage: Storage,
    value: Value,
    status: {"Writing", "Ready"}
]

BlockVersionNum == Nat \X Version

StorageFile == [
    version: Version,
    size: Nat,
    truncating: BOOLEAN
]

---------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ db_file \in Null(FileInfo)
    /\ last_version \in Version

    /\ storage_file \in [Storage -> Null(StorageFile)]

Init ==
    /\ num_action = 0
    /\ db_file = nil
    /\ file_blocks = <<>>
    /\ last_version = 10

    /\ storage_file = [s \in Storage |-> nil]
    /\ storage_blocks = [s \in Storage |-> <<>>]
    /\ storage_versions = [s \in Storage |-> <<>>]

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
            version |-> 10,
            truncating |-> FALSE,
            syncing |-> {},
            migrated_at |-> nil,
            deleting |-> {},
            deleted |-> FALSE
        ]
    IN
    /\ db_file = nil
    /\ db_file' = info

    /\ UNCHANGED num_action
    /\ UNCHANGED last_version
    /\ UNCHANGED file_blocks
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

fileNotDeleted ==
    /\ db_file # nil
    /\ ~db_file.deleted

---------------------------------------------------------------------------

WriteNewBlock(v) ==
    LET
        b == db_file.expected_size + 1
        s == db_file.storage

        block_version == [
            storage |-> s,
            value |-> v,
            status |-> "Writing"
        ]

        \* delete all previous versions (MUST BE CAREFUL HERE)
        block == MapPut(<<>>, last_version', block_version)

        clear_truncating ==
            b = Len(file_blocks)
    IN
    /\ allowAction
    /\ fileNotDeleted
    /\ b <= max_num_blocks

    /\ last_version' = last_version + 1
    /\ db_file' = [db_file EXCEPT
            !.expected_size = @ + 1,
            !.version = last_version',
            !.truncating = @ /\ ~clear_truncating
        ]
    /\ IF b > Len(file_blocks)
        THEN file_blocks' = Append(file_blocks, block)
        ELSE file_blocks' = [file_blocks EXCEPT ![b] = block]

    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

doUpdateBlock(b, val) ==
    LET
        max_v == Max(DOMAIN file_blocks[b])
        max_version == file_blocks[b][max_v]

        s == db_file.storage
        v == last_version'

        block_version == [
            storage |-> s,
            value |-> val,
            status |-> "Writing"
        ]
    IN
    /\ max_version.value # val

    /\ last_version' = last_version + 1
    /\ file_blocks' = [file_blocks EXCEPT ![b] = MapPut(@, v, block_version)]

    /\ UNCHANGED db_file
    /\ UNCHANGED storage_vars

UpdateBlock(val) ==
    /\ allowAction
    /\ fileNotDeleted
    /\ \E b \in 1..db_file.expected_size:
        /\ doUpdateBlock(b, val)

---------------------------------------------------------------------------

updateFileDeleting(input_file) ==
    LET
        old_deleting == input_file.deleting

        new_file == [input_file EXCEPT
            !.syncing = @ \ old_deleting,
            !.deleting = @ \ {input_file.storage}
        ]
    IN
    IF input_file.migrated_at = nil THEN
        input_file
    ELSE IF input_file.migrated_at < input_file.expected_size THEN
        new_file
    ELSE
        [new_file EXCEPT
            !.migrated_at = nil,
            !.deleting = {},
            !.syncing = @ \union old_deleting
        ]

---------------------------------------------------------------------------

doDeleteFile(input_file) ==
    LET
        ready_to_delete ==
            /\ input_file.deleted
            /\ input_file.expected_size = 0
            /\ input_file.syncing = {}
            /\ input_file.migrated_at = nil
            /\ ~input_file.truncating
    IN
    IF ready_to_delete
        THEN nil
        ELSE input_file

---------------------------------------------------------------------------

doTruncateFile(new_size) ==
    LET
        new_file == [db_file EXCEPT
            !.expected_size = new_size,
            !.written_size = Min({@, new_size}),
            !.version = last_version',
            !.truncating = TRUE,
            !.syncing = @ \union {db_file.storage}
        ]
    IN
    /\ db_file' = updateFileDeleting(new_file)

TruncateFile ==
    /\ db_file # nil
    /\ allowAction

    /\ last_version' = last_version + 1
    /\ \E size \in 0..(db_file.expected_size - 1):
        /\ doTruncateFile(size)

    /\ UNCHANGED file_blocks
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

DeleteBlock ==
    LET
        new_size == Len(file_blocks) - 1

        file01 == [db_file EXCEPT !.truncating = FALSE]
    IN
    /\ db_file # nil
    /\ db_file.truncating

    /\ file_blocks' = SubSeq(file_blocks, 1, new_size)
    /\ IF new_size = db_file.expected_size
        THEN db_file' = doDeleteFile(file01)
        ELSE UNCHANGED db_file

    /\ UNCHANGED last_version
    /\ UNCHANGED num_action
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

SwitchStorage(s) ==
    LET
        new_file == [db_file EXCEPT
            !.storage = s,
            !.migrated_at = 0,
            !.deleting = @ \union {db_file.storage},
            !.version = last_version'
        ]
    IN
    /\ allowAction
    /\ db_file # nil
    /\ db_file.storage # s

    /\ last_version' = last_version + 1
    /\ db_file' = updateFileDeleting(new_file)

    /\ UNCHANGED file_blocks
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

MigrateBlock ==
    LET
        b == db_file.migrated_at + 1

        file == [db_file EXCEPT !.migrated_at = @ + 1]

        max_v == Max(DOMAIN file_blocks[b])
        max_val == file_blocks[b][max_v].value

        block_version == [
            storage |-> db_file.storage,
            value |-> max_val,
            status |-> "Writing"
        ]

    IN
    /\ db_file # nil
    /\ db_file.migrated_at # nil

    /\ last_version' = last_version + 1
    /\ db_file' = updateFileDeleting(file)
    /\ file_blocks' = [file_blocks EXCEPT
            ![b] = MapPut(@, last_version', block_version)
        ]

    /\ UNCHANGED num_action
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

DeleteFile ==
    LET
        file == [db_file EXCEPT !.deleted = TRUE]
    IN
    /\ allowAction
    /\ db_file # nil
    /\ ~db_file.deleted
    /\ db_file.expected_size = 0

    /\ db_file' = doDeleteFile(file)

    /\ UNCHANGED file_blocks
    /\ UNCHANGED last_version
    /\ UNCHANGED storage_vars

---------------------------------------------------------------------------

getReadyVersion(input_block) ==
    LET
        min_version == Min(DOMAIN input_block)
    IN
        IF input_block[min_version].status = "Ready"
            THEN min_version
            ELSE nil

---------------------------------------------------------------------------

getStorageTruncating(input_blocks, new_size) ==
    LET
        old_size ==
            IF input_blocks = <<>>
                THEN 0
                ELSE Max(DOMAIN input_blocks)
    IN
        new_size < old_size

---------------------------------------------------------------------------

updateStorageFile(s, new_size) ==
    LET
        file_info == [
            version |-> db_file.version,
            size |-> new_size,
            truncating |-> getStorageTruncating(storage_blocks[s], new_size)
        ]

        allow_update ==
            storage_file[s] # nil =>
                storage_file[s].version < db_file.version
    IN
    IF allow_update THEN
        file_info
    ELSE
        storage_file[s]

updateStorageReadyVersion(s, b, new_version) ==
    LET
        old_version ==
            IF b \in DOMAIN storage_blocks[s]
                THEN storage_blocks[s][b]
                ELSE nil

        do_update ==
            storage_blocks' = [storage_blocks EXCEPT
                ![s] = MapPut(@, b, new_version)
            ]
    IN
    IF old_version = nil THEN
        do_update
    ELSE IF new_version = nil THEN
        UNCHANGED storage_blocks
    ELSE
        do_update

---------------------------------------------------------------------------

doStorageWriteBlock(s, b, v) ==
    LET
        bv == <<b, v>>

        block == file_blocks[b][v]
        val == block.value

        file_info == updateStorageFile(s, db_file.expected_size)

        ready_version == getReadyVersion(file_blocks[b])

        update_versions(old) ==
            LET
                updated == MapPut(old, bv, val)
            IN
            IF ready_version = nil THEN
                updated
            ELSE
                MapDeleteFn(updated, LAMBDA k: k[1] = b /\ k[2] < ready_version)
    IN
    /\ bv \notin DOMAIN storage_versions[s]
    /\ b <= file_info.size
    /\ block.storage = s
    /\ db_file.storage = s

    /\ storage_file' = [storage_file EXCEPT ![s] = file_info]
    /\ updateStorageReadyVersion(s, b, ready_version)
    /\ storage_versions' = [storage_versions EXCEPT ![s] = update_versions(@)]

    /\ UNCHANGED core_vars

StorageWriteBlock(s) ==
    /\ db_file # nil
    /\ \E b \in DOMAIN file_blocks:
        \E v \in DOMAIN file_blocks[b]:
            doStorageWriteBlock(s, b, v)

---------------------------------------------------------------------------

StorageSyncInfo(s) ==
    LET
        new_size ==
            IF db_file.storage = s
                THEN db_file.expected_size
                ELSE 0

        file_info == updateStorageFile(s, new_size)

        file01 == [db_file EXCEPT !.syncing = @ \ {s}]
    IN
    /\ db_file # nil
    /\ s \in db_file.syncing

    /\ db_file' = doDeleteFile(file01)
    /\ storage_file' = [storage_file EXCEPT ![s] = file_info]

    /\ UNCHANGED storage_blocks
    /\ UNCHANGED storage_versions
    /\ UNCHANGED num_action
    /\ UNCHANGED file_blocks
    /\ UNCHANGED last_version

---------------------------------------------------------------------------

StorageDeleteBlock(s) ==
    LET
        b == Max(DOMAIN storage_blocks[s])

        new_truncating ==
            getStorageTruncating(storage_blocks'[s], storage_file[s].size)
    IN
    /\ storage_file[s] # nil
    /\ storage_file[s].truncating

    /\ storage_blocks' = [storage_blocks EXCEPT
            ![s] = MapDeleteFn(@, LAMBDA k: k = b)
        ]
    /\ storage_versions' = [storage_versions EXCEPT
            ![s] = MapDeleteFn(@, LAMBDA k: k[1] = b)
        ]
    /\ storage_file' = [storage_file EXCEPT
            ![s].truncating = new_truncating
        ]

    /\ UNCHANGED core_vars

---------------------------------------------------------------------------

blockIsReady(block) ==
    LET
        version_set == DOMAIN block
        min_v == Min(version_set)
    IN
        block[min_v].status = "Ready"

RECURSIVE computeWrittenSize(_)

computeWrittenSize(input_blocks) ==
    LET
        block == input_blocks[1]
    IN
    IF Len(input_blocks) = 0 THEN
        0
    ELSE IF blockIsReady(block) THEN
        1 + computeWrittenSize(Tail(input_blocks))
    ELSE
        0

---------------------------------------------------------------------------

doFinishWrite(s, b, v) ==
    LET
        bv == <<b, v>>

        updated_status ==
            [file_blocks EXCEPT ![b][v].status = "Ready"]

        delete_smaller ==
            [updated_status EXCEPT ![b] = MapDeleteFn(@, LAMBDA k: k < v)]

        new_written_size ==
            Min({
                computeWrittenSize(file_blocks'),
                db_file.expected_size
            })
    IN
    /\ b <= db_file.expected_size
    /\ file_blocks[b][v].status = "Writing"
    /\ bv \in DOMAIN storage_versions[s]

    /\ file_blocks' = delete_smaller
    /\ db_file' = [db_file EXCEPT
            !.written_size = new_written_size
        ]

    /\ UNCHANGED last_version
    /\ UNCHANGED storage_vars
    /\ UNCHANGED num_action

FinishWrite(s) ==
    /\ db_file # nil
    /\ \E b \in DOMAIN file_blocks:
        \E v \in DOMAIN file_blocks[b]:
            doFinishWrite(s, b, v)

---------------------------------------------------------------------------

dbFileTerminateCond ==
    /\ ~db_file.truncating
    /\ db_file.syncing = {}
    /\ db_file.expected_size = db_file.written_size
    /\ db_file.migrated_at = nil
    /\ ~db_file.deleted

    /\ MapDomainSize(storage_blocks[db_file.storage]) = db_file.expected_size
    /\ \A s \in Storage:
        s # db_file.storage =>
            MapDomainSize(storage_blocks[s]) = 0

TerminateCond ==
    /\ \A b \in DOMAIN file_blocks:
        LET
            version_set == DOMAIN file_blocks[b]
            min_v == Min(version_set)
        IN
        /\ Cardinality(version_set) = 1
        /\ file_blocks[b][min_v].status = "Ready"

    /\ db_file # nil => dbFileTerminateCond

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------------------

Next ==
    \/ \E s \in Storage:
        \/ CreateFile(s)
        \/ StorageWriteBlock(s)
        \/ StorageSyncInfo(s)
        \/ StorageDeleteBlock(s)
        \/ FinishWrite(s)
        \/ SwitchStorage(s)
    \/ \E v \in Value:
        \/ WriteNewBlock(v)
        \/ UpdateBlock(v)
    \/ TruncateFile
    \/ DeleteBlock
    \/ MigrateBlock
    \/ DeleteFile
    \/ Terminated

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Next)

---------------------------------------------------------------------------

AlwaysTerminated == []<>TerminateCond

-------------------

FileBlocksTypeOK ==
    \A b \in DOMAIN file_blocks:
        IsMapOf(file_blocks[b], Version, BlockVersion)

-------------------

StorageBlocksTypeOK ==
    /\ DOMAIN storage_blocks = Storage
    /\ \A s \in Storage: IsMapOf(storage_blocks[s], Nat, Null(Version))

-------------------

StorageVersionsTypeOK ==
    /\ DOMAIN storage_versions = Storage
    /\ \A s \in Storage: IsMapOf(storage_versions[s], BlockVersionNum, Value)

-------------------

FileExpectedSizeInv ==
    db_file # nil =>
        /\ ~db_file.truncating <=> db_file.expected_size = Len(file_blocks)
        /\ db_file.expected_size <= Len(file_blocks)
        /\ db_file.written_size <= db_file.expected_size

-------------------

FileBlocksInv ==
    \A b \in DOMAIN file_blocks:
        LET
            block == file_blocks[b]
            version_set == DOMAIN block
            min_v == Min(version_set)
        IN
        \A v \in version_set:
            v # min_v => block[v].status = "Writing"

-------------------

VersionValueMatchWhenReady ==
    \A b \in DOMAIN file_blocks:
        LET
            version_set == DOMAIN file_blocks[b]
            min_v == Min(version_set)

            block == file_blocks[b][min_v]
            s == block.storage

            bv == <<b, min_v>>

            pre_cond ==
                /\ b <= db_file.expected_size
                /\ Cardinality(version_set) = 1
                /\ block.status = "Ready"

            cond ==
                /\ bv \in DOMAIN storage_versions[s]
                /\ storage_versions[s][bv] = block.value
        IN
            pre_cond => cond

-------------------

FileWrittenSizeInv ==
    LET
        new_size == db_file.written_size + 1

        version_set == DOMAIN file_blocks[new_size]
        min_version == Min(version_set)

        pre_cond ==
            /\ db_file # nil
            /\ new_size <= db_file.expected_size

        cond ==
            /\ file_blocks[new_size][min_version].status = "Writing"
    IN
        pre_cond => cond

-------------------

getAllBlocksOf(versions) ==
    {bv[1]: bv \in DOMAIN versions}

StorageBlocksMatchStorageVersions ==
    \A s \in Storage:
        (DOMAIN storage_blocks[s]) = getAllBlocksOf(storage_versions[s])

-------------------

StorageVersionMustNotSmallerThanReadyVersion ==
    \A s \in Storage:
        \A b \in DOMAIN storage_blocks[s]:
            LET
                ready_version == storage_blocks[s][b]

                cond ==
                    \A bv \in DOMAIN storage_versions[s]:
                        bv[1] = b =>
                            bv[2] >= ready_version
            IN
            ready_version # nil => cond

-------------------

storageReadyVersionAlwaysIncStep ==
    \A s \in Storage:
        LET
            old_len == MapDomainSize(storage_blocks[s])
            new_len == MapDomainSize(storage_blocks'[s])
        IN
        \A b \in DOMAIN storage_blocks'[s]:
            LET
                old_version ==
                    IF b \in DOMAIN storage_blocks[s]
                        THEN storage_blocks[s][b]
                        ELSE nil

                new_version == storage_blocks'[s][b]

                case1 ==
                    /\ old_version = nil
                    /\ new_version # nil

                case2 ==
                    /\ old_version # nil
                    /\ new_version # nil
                    /\ new_version > old_version

                same ==
                    old_version = new_version
            IN
            old_len <= new_len =>
                \/ case1
                \/ case2
                \/ same

StorageReadyVersionAlwaysInc ==
    [][storageReadyVersionAlwaysIncStep]_vars

-------------------

storageFileVersionAlwaysIncStep ==
    \A s \in Storage:
        LET
            case1 ==
                /\ storage_file[s] = nil
                /\ storage_file'[s] # nil

            case2 ==
                /\ storage_file[s] # nil
                /\ storage_file'[s] # nil
                /\ storage_file'[s].version >= storage_file[s].version

            same ==
                storage_file'[s] = storage_file[s]
        IN
        \/ case1
        \/ case2
        \/ same

StorageFileVersionAlwaysInc ==
    [][storageFileVersionAlwaysIncStep]_vars

-------------------

StorageTruncatingInv ==
    \A s \in Storage:
        LET
            curr_size ==
                IF storage_blocks[s] = <<>>
                    THEN 0
                    ELSE Max(DOMAIN storage_blocks[s])

            cond == storage_file[s].size >= curr_size
        IN
        storage_file[s] # nil =>
            ~storage_file[s].truncating <=> cond

-------------------

FileMigratedAtInv ==
    LET
        pre_cond ==
            /\ db_file # nil
            /\ db_file.migrated_at # nil
    IN
    pre_cond =>
            db_file.migrated_at < db_file.expected_size

-------------------

FileDeletingSetInv ==
    db_file # nil =>
        /\ db_file.migrated_at # nil <=> db_file.deleting # {}
        /\ db_file.storage \notin db_file.deleting
        /\ db_file.deleting \intersect db_file.syncing = {}

-------------------

FileDeletedInv ==
    LET
        pre_cond ==
            /\ db_file # nil
            /\ db_file.syncing = {}
            /\ db_file.deleting = {}
            /\ db_file.expected_size = 0
            /\ db_file.migrated_at = nil
            /\ ~db_file.truncating
    IN
    /\ pre_cond => ~db_file.deleted
    /\ db_file = nil => Len(file_blocks) = 0

-------------------

====

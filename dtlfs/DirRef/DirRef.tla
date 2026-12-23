---- MODULE DirRef ----
EXTENDS TLC, Naturals, Sequences, FiniteSets

CONSTANTS File, max_num_action, nil

VARIABLES
    num_action,
    dir_entries, used_files, last_config,
    tmp_config_map, new_files, deleted_files,
    global_file_config, local_file_config,
    events

vars == <<
    num_action,
    dir_entries, used_files, last_config,
    tmp_config_map, new_files, deleted_files,
    global_file_config, local_file_config,
    events
>>

---------------------------------------------------------------------------

Null(S) == S \union {nil}

---------------------------------------------------------------------------

Config == 10..19

NewFile == [
    file: File,
    conf: Config
]

LocalFile == [
    conf: Config,
    deleted: BOOLEAN
]

Event ==
    LET
        new_file == [
            type: {"NewFile"},
            file: File,
            conf: Config
        ]

        delete_file == [
            type: {"DeleteFile"},
            file: File
        ]
    IN
    UNION {new_file, delete_file}

---------------------------------------------------------------------------

TypeOK ==
    /\ num_action \in 0..max_num_action
    /\ dir_entries \subseteq File
    /\ used_files \subseteq File
    /\ last_config \in Config
    /\ tmp_config_map \in [File -> Null(Config)]
    /\ new_files \in Seq(NewFile) \* TODO
    /\ deleted_files \subseteq File

    /\ global_file_config \in [File -> Null(Config)]
    /\ events \in Seq(Event)
    /\ local_file_config \in [File -> Null(LocalFile)]

Init ==
    /\ num_action = 0
    /\ dir_entries = {}
    /\ used_files = {}
    /\ last_config = 10
    /\ tmp_config_map = [f \in File |-> nil]
    /\ new_files = <<>>
    /\ deleted_files = {}

    /\ global_file_config = [f \in File |-> nil]
    /\ events = <<>>
    /\ local_file_config = [f \in File |-> nil]

---------------------------------------------------------------------------

allowAction ==
    /\ num_action < max_num_action
    /\ num_action' = num_action + 1

---------------------------------------------------------------------------

AddNewFile(f) ==
    LET
        conf == last_config'

        info == [
            file |-> f,
            conf |-> conf
        ]
    IN
    /\ f \notin used_files
    /\ f \notin dir_entries

    /\ last_config' = last_config + 1
    /\ used_files' = used_files \union {f}
    /\ dir_entries' = dir_entries \union {f}
    /\ tmp_config_map' = [tmp_config_map EXCEPT ![f] = conf]
    /\ new_files' = Append(new_files, info)

    /\ UNCHANGED deleted_files
    /\ UNCHANGED num_action
    /\ UNCHANGED global_file_config
    /\ UNCHANGED events
    /\ UNCHANGED local_file_config

---------------------------------------------------------------------------

SyncToGlobal ==
    LET
        info == new_files[1]
        f == info.file
        conf == info.conf

        event == [
            type |-> "NewFile",
            file |-> f,
            conf |-> conf
        ]
    IN
    /\ new_files # <<>>

    /\ global_file_config' = [global_file_config EXCEPT ![f] = conf]
    /\ new_files' = Tail(new_files)
    /\ events' = Append(events, event)

    /\ UNCHANGED deleted_files
    /\ UNCHANGED num_action
    /\ UNCHANGED last_config
    /\ UNCHANGED <<used_files, dir_entries>>
    /\ UNCHANGED tmp_config_map
    /\ UNCHANGED local_file_config

---------------------------------------------------------------------------

ApplyTmpConfig(f) ==
    LET
        conf == tmp_config_map[f]

        file == [
            conf |-> conf,
            deleted |-> FALSE
        ]
    IN
    /\ tmp_config_map[f] # nil
    /\ local_file_config[f] = nil

    /\ tmp_config_map' = [tmp_config_map EXCEPT ![f] = nil]
    /\ local_file_config' = [local_file_config EXCEPT ![f] = file]

    /\ UNCHANGED deleted_files
    /\ UNCHANGED num_action
    /\ UNCHANGED new_files
    /\ UNCHANGED <<used_files, dir_entries>>
    /\ UNCHANGED last_config
    /\ UNCHANGED global_file_config
    /\ UNCHANGED events

---------------------------------------------------------------------------

doConsumeNewFileEvent(e) ==
    LET
        f == e.file
        conf == e.conf

        new_file == [
            conf |-> conf,
            deleted |-> FALSE
        ]
    IN
    /\ e.type = "NewFile"
    /\ tmp_config_map' = [tmp_config_map EXCEPT ![f] = nil]

    /\ IF local_file_config[f] = nil
        THEN local_file_config' = [local_file_config EXCEPT ![f] = new_file]
        ELSE local_file_config' = [local_file_config EXCEPT ![f].conf = conf]

    /\ UNCHANGED dir_entries

doConsumeDeleteFileEvent(e) ==
    LET
        f == e.file
    IN
    /\ e.type = "DeleteFile"
    /\ dir_entries' = dir_entries \ {f}
    /\ UNCHANGED local_file_config
    /\ UNCHANGED tmp_config_map

ConsumeEvent ==
    LET
        e == events[1]
    IN
    /\ events # <<>>
    /\ events' = Tail(events)

    /\ \/ doConsumeNewFileEvent(e)
       \/ doConsumeDeleteFileEvent(e)

    /\ UNCHANGED deleted_files
    /\ UNCHANGED new_files
    /\ UNCHANGED used_files
    /\ UNCHANGED global_file_config
    /\ UNCHANGED last_config
    /\ UNCHANGED num_action

---------------------------------------------------------------------------

UpdateConfig(f) ==
    LET
        conf == last_config'

        ev == [
            type |-> "NewFile",
            file |-> f,
            conf |-> conf
        ]
    IN
    /\ global_file_config[f] # nil
    /\ allowAction

    /\ last_config' = last_config + 1
    /\ global_file_config' = [global_file_config EXCEPT ![f] = conf]
    /\ events' = Append(events, ev)

    /\ UNCHANGED deleted_files
    /\ UNCHANGED tmp_config_map
    /\ UNCHANGED used_files
    /\ UNCHANGED dir_entries
    /\ UNCHANGED local_file_config
    /\ UNCHANGED new_files

---------------------------------------------------------------------------

DeleteFile(f) ==
    /\ allowAction
    /\ local_file_config[f] # nil
    /\ ~local_file_config[f].deleted

    /\ local_file_config' = [local_file_config EXCEPT ![f].deleted = TRUE]
    /\ deleted_files' = deleted_files \union {f}

    /\ UNCHANGED tmp_config_map
    /\ UNCHANGED dir_entries
    /\ UNCHANGED new_files
    /\ UNCHANGED used_files
    /\ UNCHANGED global_file_config
    /\ UNCHANGED events
    /\ UNCHANGED last_config

---------------------------------------------------------------------------

DeleteGlobal(f) ==
    LET
        ev == [
            type |-> "DeleteFile",
            file |-> f
        ]
    IN
    /\ f \in deleted_files
    /\ global_file_config[f] # nil

    /\ global_file_config' = [global_file_config EXCEPT ![f] = nil]
    /\ events' = Append(events, ev)

    /\ UNCHANGED deleted_files
    /\ UNCHANGED num_action
    /\ UNCHANGED new_files
    /\ UNCHANGED dir_entries
    /\ UNCHANGED used_files
    /\ UNCHANGED local_file_config
    /\ UNCHANGED tmp_config_map
    /\ UNCHANGED last_config

---------------------------------------------------------------------------

localFileDeleted(f) ==
    local_file_config[f] # nil => local_file_config[f].deleted


localFileMatchGlobal(f) ==
    IF global_file_config[f] = nil THEN
        localFileDeleted(f)
    ELSE
        /\ ~localFileDeleted(f)
        /\ global_file_config[f] = local_file_config[f].conf

TerminateCond ==
    /\ new_files = <<>>
    /\ events = <<>>
    /\ used_files = File
    /\ \A f \in File:
        /\ tmp_config_map[f] = nil
        /\ localFileMatchGlobal(f)
        /\ localFileDeleted(f) <=> f \notin dir_entries

Terminated ==
    /\ TerminateCond
    /\ UNCHANGED vars

---------------------------------------------------------------------------

Next ==
    \/ \E f \in File:
        \/ AddNewFile(f)
        \/ ApplyTmpConfig(f)
        \/ UpdateConfig(f)
        \/ DeleteFile(f)
        \/ DeleteGlobal(f)
    \/ SyncToGlobal
    \/ ConsumeEvent
    \/ Terminated

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------

TmpConfigInv ==
    \A f \in File:
        tmp_config_map[f] # nil =>
            /\ local_file_config[f] = nil
            /\ f \in dir_entries

--------------------

localConfAlwaysIncStep ==
    \A f \in File:
        LET
            add_new ==
                /\ local_file_config[f] = nil
                /\ local_file_config'[f] # nil
                /\ local_file_config'[f].deleted = FALSE

            delete ==
                /\ local_file_config[f] # nil
                /\ local_file_config[f].deleted = FALSE
                /\ local_file_config'[f] # nil
                /\ local_file_config'[f].deleted = TRUE

            update ==
                /\ local_file_config[f] # nil
                /\ local_file_config'[f] # nil
                /\ local_file_config'[f].conf > local_file_config[f].conf

            same ==
                /\ local_file_config'[f] = local_file_config[f]
        IN
        \/ add_new
        \/ delete
        \/ update
        \/ same

LocalConfAlwaysInc == [][localConfAlwaysIncStep]_vars

====

#!/bin/bash
set -euo pipefail

SEARCH_DIR="$HOME/.vscode/extensions"
EXTENSION_PATH=("$SEARCH_DIR/tlaplus.vscode-ide-"*)
TOOL_PATH="$EXTENSION_PATH/tools/tla2tools.jar"

MODEL_NAME=DBReplV2
SEED_VALUE=10001

OPTIONS="num=10"
OPTIONS=""

set -x

java \
    -Xmx12g \
    -cp "$TOOL_PATH" \
    -XX:+UseParallelGC \
    -DTLA-Library= tlc2.TLC $MODEL_NAME.tla \
    -tool -simulate $OPTIONS -seed $SEED_VALUE \
    -config $MODEL_NAME.cfg \
    -workers 10

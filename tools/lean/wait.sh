#!/bin/sh
# wait.sh BELL LANE   the sleeping half of `incoming.py wait LANE`: one cat on a named pipe until the background process rings
cat "$1" > /dev/null
exec python3 -S "${0%/*}/incoming.py" wait "$2" again

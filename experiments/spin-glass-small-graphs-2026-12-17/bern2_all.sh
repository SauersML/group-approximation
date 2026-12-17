#!/bin/sh
# bern2_all.sh : control, then all signed directions at once for R = 2, 3, 4; well under a minute
cd "$(dirname "$0")" || exit 1
clang -O2 -o bern2 bern2.c -lm || exit 1
nice -n 19 ./bern2 3 2 600 9 ctl
nice -n 19 ./bern2 2 4 40 2
nice -n 19 ./bern2 3 2 600 9
nice -n 19 ./bern2 3 3 60 4
nice -n 19 ./bern2 3 4 15 5
nice -n 19 ./bern2 4 2 60 6
nice -n 19 ./bern2 4 3 10 7

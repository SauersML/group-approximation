"""Hand in the Lean files of a lane: they go to main under incoming/LANE/, where the workflow lean-lanes builds them on top of main.
  lane.py push LANE     notes the job  $GA_WORK/tt/jobs/LANE.txt , or every .txt in the folder  $GA_WORK/tt/jobs/LANE/ , and ends at once;
                        within two minutes the background process (incoming.py) puts everything that was noted on main, the files as they lie there then
  lane.py wait LANE     sleeps until the log is there, or a refusal: start it in the background after the push
  lane.py log LANE      the newest log
DRY=1 checks everything and pushes nothing. REPLACE=1 has a lane built again although nothing in it has changed.
A job has lines of four kinds; # starts a comment:
  msg   one line for the commit
  file  LOCAL-PATH  GroupApproximation/X/Y.lean        a file and the place it is meant for; not needed for files that lie in incoming/LANE/ already
  check GroupApproximation.X.Y  theorem1 theorem2      a module to build, and the theorems whose axioms the log shows
  drop  GroupApproximation/X/Y.lean                    a file that should leave incoming/LANE/; a job with nothing but drop lines is fine
main is public: no sorry, no axiom, no raised limit, no `set_option warningAsError false`; the push is refused otherwise."""
import os, re, sys, time
import incoming
SHARED = {"smoothcat": "fm-djl", "hopf": "fm-hopf", "borsuk": "ga-lists-dyn", "brown": "fm-djl"}   # lanes of several authors: only this one pushes, for everybody (PUSHER=NAME)
if len(sys.argv) != 3 or sys.argv[1] not in ("push", "wait", "log"): sys.exit(__doc__)
cmd, lane = sys.argv[1:]
if not re.fullmatch(r"[a-z0-9-]+", lane): sys.exit("a lane is named with small letters, digits and -")
if cmd == "wait": incoming.wait(lane); sys.exit()
if cmd == "log": t = incoming.log(lane) or "no log yet"; print(t[:60000] + ("\n[log cut]" if len(t) > 60000 else "")); sys.exit()
who = SHARED.get(lane)
if who and os.environ.get("PUSHER") != who: sys.exit(f"Nothing was noted. In the shared lane {lane} only {who} pushes, for everybody (PUSHER={who}).")
try:
    if os.environ.get("DRY"):
        put, gone, msg, new, say = incoming.Main().ready(lane, os.environ.get("REPLACE")); print(*say, sep="\n"); sys.exit(f"dry run, nothing pushed: {len(put)} files would go to incoming/{lane}/, {len(gone)} would leave it")
    files, listing, msg, drop = incoming.job(lane)
except incoming.No as x: sys.exit(f"Nothing was noted: {x}")
incoming.note(lane); t = incoming.hold()
print(f"noted: {len(files)} files, {len(drop)} to take out; they go up " + (f"after {time.strftime('%H:%M', time.localtime(t))}, no pushes before" if t else "within two minutes") + f", as they lie there then. nx {lane} wait in the background wakes you when the log is there or if something is refused. " + incoming.place(lane))

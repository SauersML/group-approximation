"""Put the Lean files of a lane on main under incoming/LANE/, where the workflow lean-check builds them on top of main.
  lane.py push LANE     reads the job  $GA_WORK/tt/jobs/LANE.txt , or every .txt in the folder  $GA_WORK/tt/jobs/LANE/  and pushes once
  lane.py log LANE      the newest log
DRY=1 checks everything and pushes nothing. REPLACE=1 replaces files that still wait for their log.
A job has lines of four kinds; # starts a comment:
  msg   one line for the commit
  file  LOCAL-PATH  GroupApproximation/X/Y.lean        a file and the place it is meant for; not needed for files that lie in incoming/LANE/ already
  check GroupApproximation.X.Y  theorem1 theorem2      a module to build, and the theorems whose axioms the log shows
  drop  GroupApproximation/X/Y.lean                    a file that should leave incoming/LANE/; a job with nothing but drop lines is fine
main is public: no sorry, no axiom, no raised limit, no `set_option warningAsError false`; the push is refused otherwise."""
import glob, os, re, sys, time
import incoming, names
from work import G, JOBS, M, git
SHARED = {"smoothcat": "fm-djl", "hopf": "fm-hopf", "borsuk": "ga-lists-dyn", "brown": "fm-djl"}   # lanes of several authors: only this one pushes, for everybody (PUSHER=NAME)
if len(sys.argv) != 3 or sys.argv[1] not in ("push", "log"): sys.exit(__doc__)
cmd, lane = sys.argv[1:]
if not re.fullmatch(r"[a-z0-9-]+", lane): sys.exit("a lane is named with small letters, digits and -")
def show(t): print(t[:60000] + ("\n[log cut]" if len(t) > 60000 else ""))
if cmd == "log": show(incoming.log(lane) or "no log yet"); sys.exit()
who = SHARED.get(lane)
if who and os.environ.get("PUSHER") != who: sys.exit(f"Nothing was pushed. In the shared lane {lane} only {who} pushes, for everybody (PUSHER={who}).")
if incoming.hold() and not os.environ.get("BATCH") and not os.environ.get("DRY"):   # the Mac needs rest: all pushes go up together later
    import json; f = incoming.D + "/held.json"; h = json.load(open(f)) if os.path.exists(f) else {}
    h[lane] = {k: os.environ[k] for k in ("PUSHER", "REPLACE") if os.environ.get(k)}; json.dump(h, open(f, "w")); t = time.strftime("%H:%M", time.localtime(incoming.hold()))
    sys.exit(f"Noted, nothing was pushed yet: lanes are held until {t}, because the machines on GitHub or this Mac are needed for something else. At {t} your job goes up as it lies there then, together with all others in one push. Do not call nx again, just keep the job and its files in order; tt-group does the push and tells you if something in it is refused.")
jobs = sorted(glob.glob(f"{JOBS}/{lane}/*.txt")) or [p for p in [f"{JOBS}/{lane}.txt"] if os.path.exists(p)]
if not jobs: sys.exit(f"there is no job {JOBS}/{lane}.txt and none in {JOBS}/{lane}/\n\n{__doc__}")
files, mods, msgs, drop = {}, {}, [], []; PLACE = r"GroupApproximation(/[A-Za-z0-9_]+)+\.lean"
for p in jobs:
    for n, l in enumerate(open(p), 1):
        k, _, v = l.strip().partition(" "); v = v.strip(); x = v.replace(",", " ").split()
        if not k or k.startswith("#"): continue
        if k == "msg": msgs.append(v.replace("[skip ci]", ""))
        elif k == "file" and len(x) == 2 and re.fullmatch(PLACE, x[1]) and os.path.isfile(x[0]):
            b = open(x[0], "rb").read()
            if files.get(x[1], b) != b: sys.exit(f"{x[1]} is given twice, with different texts ({p}:{n})")
            files[x[1]] = b
        elif k == "check" and x and re.fullmatch(r"GroupApproximation(\.[A-Za-z0-9_]+)*", x[0]): mods.setdefault(x[0], []); mods[x[0]] += [t for t in x[1:] if t not in mods[x[0]]]
        elif k == "drop" and len(x) == 1 and re.fullmatch(PLACE, x[0]): drop.append(x[0])
        else: sys.exit(f"wrong line, or no such local file, in {p}:{n}\n{l}")
if not mods and (files or not drop): sys.exit("the job names no module to build (check ...)")
if set(drop) & set(files): sys.exit(f"both file and drop: {sorted(set(drop) & set(files))}")
two = names.clashes({f: v.decode("utf-8", "replace") for f, v in files.items() if f.endswith(".lean")})
if two: print("Warning, this cannot land as it is: these names are declared in another file of the library too.\n" + "\n".join(f"  {n}: {f} and {g}" for n, f, g in two))
incoming.push(lane, files, "".join(" ".join([m, *t]) + "\n" for m, t in mods.items()), "; ".join(msgs) or lane, drop)
if mods: print("read the log with: nx", lane, "log")

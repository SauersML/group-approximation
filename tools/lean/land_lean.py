"""Move Lean files from incoming/LANE/ to their places on main after a green check (plain git, hooks on).
  land_lean.py LANE -m MSG --read-by NAME [--as NAME] [--commit SHA] [--only FILE,FILE] [--lines-read] [--changes-read] [--comments-behind] [--new] [--moved-read]    DRY=1 in front checks everything and lands nothing
--read-by: who, other than the author, has read the statements; nobody: the commit says that they are not read yet. --commit: an earlier green build instead of the newest. --only: some of its files. --new: only those that the library does not have.
--lines-read: the log lists lines that main's source check looks at, and you have read them.
--changes-read: the landing changes files that main already has, and you have read the difference.
--moved-read: main has a newer text of some of them than the build started from, you have read both, and this one is to replace it.
--comments-behind: files behind the landed ones may differ from the build in comments only; compared here, and printed. A later build confirms it.
Rule: every project file behind the landed ones is either landed too or the same on main as in the build, and no landed name is declared elsewhere in the library (names.py)."""
import fcntl, os, re, subprocess, sys, time, tomllib
import codediff, incoming, names, private
from work import CHECKS, G, LOCK, M, R, TRAILER, fresh
TOOL = {".github/workflows/lean-next.yml", "scripts/lean_lane.txt", "scripts/two_tapes_ci.sh"}
def git(*x, inp=None, ok=False, cwd=R, raw=False):
    p = subprocess.run(["git", *x], cwd=cwd, capture_output=True, input=inp)
    if p.returncode and not ok: sys.exit(f"git {x[0]} failed: {p.stderr.decode()[-1500:]}")
    return p if ok else p.stdout if raw else p.stdout.decode("utf-8", "replace")
a = sys.argv[1:]
def opt(n):
    if n not in a: return None
    i = a.index(n); v = a[i + 1]; del a[i:i + 2]; return v
msg, reader, who, C, only = opt("-m"), opt("--read-by"), opt("--as") or "tt-group", opt("--commit"), opt("--only"); lines_read, changes_read, comments_behind, new_only, moved_read = "--lines-read" in a, "--changes-read" in a, "--comments-behind" in a, "--new" in a, "--moved-read" in a; a = [x for x in a if x not in ("--lines-read", "--changes-read", "--comments-behind", "--new", "--moved-read")]
if len(a) != 1 or not msg or not reader: sys.exit(__doc__)
lane = a[0]; T, L = f"refs/remotes/origin/lean-next/{lane}", f"refs/remotes/origin/lean-next-log/{lane}"
def stop(*x): sys.exit("not landed: " + " ".join(map(str, x)))
p = os.environ["GA_WORK"] + "/tt/noland.txt"   # lines LANE|REASON: lanes that are only built
if os.path.exists(p): [stop("build only,", r.strip()) for n, _, r in (x.partition("|") for x in open(p)) if n == lane]
incoming.frame(lane)   # the newest log and its state, as local commits
if git("rev-parse", "-q", "--verify", L, ok=True, cwd=G).returncode: stop("there is no log of", lane, "yet")   # incoming.py makes the commit and its log here
def fetch(cwd):
    """The newest main; another program may fetch into the same clone at the same moment, then git refuses one of the two."""
    for i in range(6):
        p = git("fetch", "-q", "origin", f"+refs/heads/main:{M}", ok=True, **({"cwd": cwd} if cwd else {}))
        if p.returncode == 0: return
        time.sleep(2 + i)
    sys.exit("git fetch failed: " + p.stderr.decode()[-400:])
fetch(G)
C = git("rev-parse", (C or T) + "^{commit}", cwd=G).strip()
logs = [git("rev-parse", L, cwd=G).strip()] + git("log", "-g", "--format=%H", L, cwd=G).split()   # the reflog keeps the logs of earlier builds
log = next((t for t in (git("show", f"{h}:log.txt", cwd=G) for h in dict.fromkeys(logs)) if t.startswith(f"sha {C}\n")), None)
if log is None: stop("no log found for", C)
if not log.startswith(f"sha {C}\nexit 0\n") or "\nerrors 0  sorries 0\n" not in log: stop("the log of", C[:9], "is not green")
flat = re.sub(r"\s+", " ", log.split("--- axioms", 1)[1]) if "--- axioms" in log else ""
if "not checked" in flat: stop("the log has a gap in its list of axioms")
listed = "depend" in flat   # without a list only files may land that the library has already and in which nothing but imports and comments changes; see below
odd = {x.strip() for l in re.findall(r"depends on axioms: \[([^\]]*)\]", flat) for x in l.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
if odd: stop("other axioms:", odd)
if "--- lines that the source check" in log and not lines_read: stop("read these lines first, then use --lines-read\n" + log.split("--- lines that the source check", 1)[1])
B = re.search(r"^parent (\w+)", git("cat-file", "commit", C, cwd=G), re.M)[1]
built = [f for f in git("diff", "--name-only", "--no-renames", B, C, cwd=G).split("\n") if f and f not in TOOL and not f.endswith(".md")]
files = sorted(only.split(",")) if only else sorted(built)
if new_only:   # what the library has already stays as it is there; the check of what lies behind the rest still sees every difference in code
    fetch(G); have = set(git("ls-tree", "-r", "--name-only", M, "--", "GroupApproximation", cwd=G).split("\n")); files = [f for f in files if f not in have]
    if not files: stop("the library has all of these files")
if not files or [f for f in files if f not in built or not re.fullmatch(r"GroupApproximation(/[A-Za-z0-9_]+)+\.lean", f)]: stop("not files of this build:", files, "it has", built)
mod = lambda f: f[:-5].replace("/", "."); named = {l.split()[0] for l in git("show", f"{C}:scripts/lean_lane.txt", cwd=G).split("\n") if l.strip() and not l.startswith("#")}
SETUP = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
def tree(rev): return {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", rev, "--", "GroupApproximation", *SETUP, cwd=G).split("\n") if l}
mine = tree(C)
if [f for f in files if f not in mine]: stop("the build takes files away")
cat = subprocess.Popen(["git", "cat-file", "--batch"], cwd=G, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
def content(h):
    cat.stdin.write((h + "\n").encode()); cat.stdin.flush(); n = int(cat.stdout.readline().split()[2]); return cat.stdout.read(n + 1)[:-1]
def lake(h):
    """The lakefile without the other libraries in it: one more of them changes nothing for these files."""
    d = tomllib.loads(content(h).decode()); d["lean_lib"] = [x for x in d.get("lean_lib", []) if x["name"] == "GroupApproximation"]; return d
def behind(fs):
    s, todo = set(), list(fs)
    while todo:
        f = todo.pop()
        if f not in s: s.add(f); todo += [m.decode().replace(".", "/") + ".lean" for m in re.findall(rb"^(?:public )?import (GroupApproximation[\w.]*)", content(mine[f]), re.M)]
    return s
rest = [f for f in files if mod(f) not in named]   # built only because a named module imports them, so the log has no source lines for them
if rest:
    lost = sorted(set(rest) - behind(n.replace(".", "/") + ".lean" for n in named))
    if lost: print("not compiled, since neither named in the lane's list nor imported by a named module, so they stay behind:", *lost); files = [f for f in files if f not in lost]; rest = [f for f in rest if f not in lost]
    WORDS = rb"\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|warningAsError|maxHeartbeats|maxRecDepth)\b"
    lines = [f"{f}: {l.decode()[:150]}" for f in rest for l in content(mine[f]).split(b"\n") if re.search(WORDS, l)]
    print("built through imports, not named:", len(rest), "files"); print("\n".join(lines) or "  no line in them that main's source check looks at")
    if lines and not lines_read: stop("read these lines first, then use --lines-read")
seen, todo = set(), list(files)
while todo:
    f = todo.pop()
    if f in seen: continue
    seen.add(f); todo += [m.decode().replace(".", "/") + ".lean" for m in re.findall(rb"^(?:public )?import (GroupApproximation[\w.]*)", content(mine[f]), re.M)]
DRY = bool(os.environ.get("DRY")); lock = open(LOCK, "w"); fcntl.flock(lock, fcntl.LOCK_EX)
for i in range(2):   # one more try, no more
    fetch(G); fetch(None)
    main = tree(M)
    differ = sorted(f for f in [*seen, *SETUP] if f not in files and main.get(f) != mine.get(f) and not (f == "lakefile.toml" and lake(main[f]) == lake(mine[f])))
    if differ and comments_behind:
        text = lambda h: content(h).decode()
        same = [f for f in differ if f in main and f in mine and f not in SETUP and codediff.differs(text(main[f]), text(mine[f])) is None]
        print("behind them, only comments differ from the build:", *same); differ = [f for f in differ if f not in same]
    if differ: stop("these files behind them are not on main, or differ from the build; land them first or push the lane again:", differ)
    over = [f for f in files if f in main]; base = tree(B)
    if not listed:
        code = lambda h: re.sub(rb"(?m)^(?:public )?import .*\n", b"", content(h)).decode()
        other = [f for f in files if f not in main or codediff.differs(code(main[f]), code(mine[f])) is not None]
        if other: stop("the log has no list of axioms, and here more than imports and comments is new:", other)
    bare = lambda h: re.sub(rb"(?m)^(?:public )?import .*\n", b"", content(h))   # main's newer text is in the build, only the import lines differ: nothing gets lost
    moved = [f for f in over if main[f] not in (base.get(f), mine[f]) and bare(main[f]) != bare(mine[f])]
    if moved and not moved_read: stop("changed on main since that build:", moved)
    two = names.clashes({f: content(mine[f]).decode("utf-8", "replace") for f in files})
    if two: stop("these names are declared in another file of the library too, so GroupApproximation.lean could not import both; rename them and build again:\n" + "\n".join(f"  {n}: {f} and {g}" for n, f, g in two))
    change = [f for f in over if main[f] != mine[f]]
    bad = [f"{f}:{n}: {t}" for f, b in [*((f, content(mine[f])) for f in files if main.get(f) != mine[f]), ("the message", msg.encode())] for n, t in private.found(b, f)]
    if bad: stop("these strings belong to one computer or person and not into a public repository; write /MAC/home, /MAC/tmp, /CLUSTER/scratch, USER, NODE ... instead:\n  " + "\n  ".join(bad[:40]))
    if change and not changes_read:
        d = git("diff", "--no-color", "--no-ext-diff", M, C, "--", *change, cwd=G)
        stop("main has these files already, and this landing changes them:", change, "\nRead the difference first, above all the lines that go away: if the lane only has an older copy, take the file out with `drop` and build again. Then use --changes-read.\n" + d[:20000] + ("\n[cut]" if len(d) > 20000 else ""))
    lines = git("show", f"{M}:GroupApproximation.lean").split("\n"); new = []
    for f in files:
        l = "import " + mod(f)
        if l in lines: continue
        up = l   # next to the modules of the same folder, or of the nearest folder above it
        while True:
            up = up.rpartition(".")[0]; near = [j for j, x in enumerate(lines) if x.startswith(up + ".")]
            if near: break
        at = max((j + 1 for j in near if lines[j] < l), default=near[0]); lines.insert(at, l); new.append(l)
    print(f"build {C[:9]} on main {B[:9]}; {len(files)} of its {len(built)} files, {len(seen)} project modules in all; replaced: {over or 'none'}"); print("\n".join("  " + f for f in files)); print("\n".join(f"  GroupApproximation.lean:{lines.index(l) + 1}: {l}" for l in new))
    if DRY: print("dry run, nothing landed"); sys.exit()
    fresh()
    put = {f: git("hash-object", "-w", "--stdin", inp=content(mine[f])).strip() for f in files}
    if any(put[f] != mine[f] for f in files): stop("a file came out different")
    put["GroupApproximation.lean"] = git("hash-object", "-w", "--stdin", inp="\n".join(lines).encode()).strip()
    lie = {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", M, "--", f"incoming/{lane}/").split("\n") if l}; own = f"incoming/{lane}/"
    away = [p for p, h in lie.items() if (put.get(p[len(own):]) or main.get(p[len(own):])) == h]   # what is in the library now leaves incoming/, and the list with the last file
    state = re.search(rf"^folder incoming/{lane}, state (\w+)$", log, re.M)
    if any(p.endswith(".lean") for p in lie if p not in away) and state and state[1] == git("rev-parse", f"{M}:incoming/{lane}").strip(): away = []   # but a folder that is built stays whole while others of its files wait: a smaller one would be built again for nothing
    c = own + "check.txt"   # notes may stay, but a list without Lean files would be built again with every change of a note
    if c in lie and not any(p.endswith(".lean") for p in lie if p not in away): away.append(c)
    git("update-index", "--index-info", inp=("".join(f"0 {'0' * 40}\t{p}\n" for p in away) + "".join(f"100644 {h}\t{d}\n" for d, h in put.items())).encode())
    r = re.search(r"^checked on main (\w+), run (\w+)$", log, re.M)   # a lane can have logs of both builders
    how = f"incoming/{lane} laid over main {r[1]}, run {r[2]} on GitHub" if r else f"commit {C} on lean-next/{lane}"
    text = f"{msg} [skip ci]\n\nStrict build of these files, warnings as errors: {how}, exit 0; {'only the axioms propext, Classical.choice, Quot.sound' if listed else 'only imports and comments differ from the library'}.\n{f'Statements read by {reader}.' if reader != 'nobody' else 'Compiled; the statements have not been read yet.'}\n\nAgent: {who}\n{TRAILER}"
    p = git("-c", "rerere.enabled=false", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "commit", "-q", "-m", text, ok=True)
    if p.returncode: stop("commit refused:\n" + (p.stdout + p.stderr).decode())
    p = git("push", "-q", "--no-thin", "origin", "HEAD:refs/heads/main", ok=True)
    if p.returncode == 0: h = git("rev-parse", "HEAD").strip(); print("landed", h); os.environ.get("TEMPO") and subprocess.run([sys.executable, "-S", os.environ["TEMPO"], "lane", lane, h]); sys.exit()
    if b"BLOCKED" in p.stderr: break
    time.sleep(2 + i)
stop("push failed:\n" + p.stderr.decode()[-1000:])

"""Lean checks from main, without branches: the part behind lane.py.
  incoming.py serve       one background process for all lanes; ends after 40 idle minutes. Every two minutes it
                            puts all noted lanes on main under incoming/LANE/, in one commit [skip ci],
                            fetches the new logs and PDFs,
                            and sees to it that up to MOST machines of the workflow lean-lanes work on what waits.
  incoming.py wait LANE   sleeps until the log for the newest files of LANE is there, or a refusal, prints it and ends (no loop; the sleeper is one cat)
  incoming.py news        the same for everything new of all lanes
Nobody else pushes lanes, so many authors at the same time cost no more git than one.
A push never takes a file away unless the job names it with `drop`. A newer push takes the place of one that has not been built yet,
and the lane keeps the time of its first push without an answer (incoming/SINCE): repairing early costs no lane its place."""
import calendar, fcntl, fnmatch, importlib.util, io, json, os, re, shlex, subprocess, sys, tempfile, time, zipfile
from pathlib import Path
import private
from work import CHECKS as D, G, HERE, JOBS, LOCK, M, R, REPO, SET, TRAILER, fresh, git
MOST = 4   # machines at once; all repositories of the account share twenty
class No(Exception): """A lane that cannot go to main, with the reason."""
class Same(No): """Nothing in the lane has changed: its log is there or will come."""

def fetch(cwd=G):
    """The newest main. Another program may fetch into the same clone at the same moment, then git refuses one of the two."""
    for _ in range(4):
        p = git("fetch", "-q", "origin", f"+refs/heads/main:{M}", ok=True, cwd=cwd)
        if p.returncode == 0: return
        time.sleep(1.5)
    sys.exit("git fetch failed: " + p.stderr.decode()[-400:])
def tree(lane): p = git("rev-parse", f"{M}:incoming/{lane}", ok=True); return p.stdout.decode().strip() if p.returncode == 0 else ""
def log(lane): p = f"{D}/logs/{lane}.txt"; return open(p).read() if os.path.exists(p) else ""
def built(lane, t): return f"\nfolder incoming/{lane}, state {t}\n" in log(lane)
def texts(paths, cwd=G):
    """The files of main with these paths, read by one git process; "" for one that is not there."""
    raw, i, out = git("cat-file", "--batch", inp="".join(f"{M}:{p}\n" for p in paths).encode(), ok=True, cwd=cwd).stdout, 0, []
    for _ in paths:
        j = raw.index(b"\n", i); head = raw[i:j]; i = j + 1
        if head.endswith(b" missing"): out.append(b""); continue
        n = int(head.split()[2]); out.append(raw[i:i + n]); i += n + 1
    return out
def lines(b): return [l for l in b.decode().split("\n") if l and l[0] != "#"]
def hold():
    """checks/hold holds a time (seconds). Before it nothing is pushed."""
    p = D + "/hold"; t = float(open(p).read().split()[0]) if os.path.exists(p) else 0; return t if t > time.time() else 0
def held(change=None, name="held"):
    """The noted lanes, or with name="refused" the refusals. change(table) alters them, under a lock: many call nx at the same moment."""
    p = f"{D}/{name}.json"; load = lambda: json.load(open(p)) if os.path.exists(p) else {}
    if change is None: return load()
    with open(D + "/held.lock", "w") as l:
        fcntl.flock(l, fcntl.LOCK_EX); h = load(); change(h)
        with open(p + ".new", "w") as f: json.dump(h, f)
        os.replace(p + ".new", p)
    return h
def note(lane):
    held(lambda h: h.pop(lane, None), "refused"); held(lambda h: h.update({lane: {"at": time.time(), **({"REPLACE": "1"} if os.environ.get("REPLACE") else {})}})); serve_soon()

def since(lanes=(), answered=None, at=None):
    """{lane: time of its first push that has no log yet}. lanes are being pushed now; a log for `answered` has come, and files pushed at `at` still wait."""
    def change(h):
        for l in lanes: h.setdefault(l, int(time.time()))
        if answered: h.pop(answered, None)
        if answered and at: h[answered] = at
    return held(change, "since")
def order(first, old):
    """The key by which lanes are chosen: the first line of ORDER that fits, then the time since when the lane waits (the same as in scripts/lean_next.sh)."""
    return lambda x: (next((i for i, p in enumerate(first) if any(fnmatch.fnmatch(x, q) for q in p.split())), len(first)), old.get(x, time.time()))
def place(lane):
    """In words, for the author: where the lane stands and since when."""
    old = since(); t = old.setdefault(lane, time.time()); k = sorted(old, key=order(lines(texts(["incoming/ORDER"])[0]), old))
    return f"It waits since {time.strftime('%H:%M', time.localtime(t))} and stands at place {k.index(lane) + 1} of {len(k)}. Handing in again costs no lane its place: the first push without a log counts, and the newest files are built."
def pushed(check):
    """The time in the first line of a check.txt."""
    m = re.match(rb"# [a-z0-9-]+, (\d{4}-\d\d-\d\dT\d\d:\d\dZ): ", check); return calendar.timegm(time.strptime(m[1].decode(), "%Y-%m-%dT%H:%MZ")) if m else int(time.time())

def job(lane):
    """(files, list of the modules to build, message, files to take out) from the job of the lane; only local files are read."""
    ps = sorted(str(p) for p in Path(f"{JOBS}/{lane}").glob("*.txt")) or [p for p in [f"{JOBS}/{lane}.txt"] if os.path.exists(p)]
    if not ps: raise No(f"there is no job {JOBS}/{lane}.txt and none in {JOBS}/{lane}/")
    files, mods, msgs, drop, limit = {}, {}, [], [], ""; PLACE = r"GroupApproximation(/[A-Za-z0-9_]+)+\.lean"
    for p in ps:
        for n, l in enumerate(open(p), 1):
            k, _, v = l.strip().partition(" "); v = v.strip(); x = v.replace(",", " ").split()
            if not k or k.startswith("#"): continue
            if k == "msg": msgs.append(v.replace("[skip ci]", ""))
            elif k == "file" and len(x) == 2 and re.fullmatch(PLACE, x[1]) and os.path.isfile(x[0]):
                b = open(x[0], "rb").read()
                if files.get(x[1], b) != b: raise No(f"{x[1]} is given twice, with different texts ({p}:{n})")
                files[x[1]] = b
            elif k == "check" and x and re.fullmatch(r"[A-Z][A-Za-z0-9]*(\.[A-Za-z0-9_]+)*", x[0]): mods.setdefault(x[0], []); mods[x[0]] += [t for t in x[1:] if t not in mods[x[0]]]
            elif k == "limit" and re.fullmatch(r"[0-9]{2,5}", v): limit = f"# limit {v}\n"   # seconds, for a large lane
            elif k == "drop" and len(x) == 1 and re.fullmatch(PLACE, x[0]): drop.append(x[0])
            else: raise No(f"wrong line, or no such local file, in {p}:{n}\n{l}")
    if not mods and (files or not drop): raise No("the job names no module to build (check ...)")
    if set(drop) & set(files): raise No(f"both file and drop: {sorted(set(drop) & set(files))}")
    return files, limit * bool(mods) + "".join(" ".join([m, *t]) + "\n" for m, t in mods.items()), "; ".join(msgs) or lane, drop

class Main:
    """What the checks need of main, read once for all lanes of a push."""
    def __init__(self):
        import names; self.names = importlib.reload(names); names.library, names.imported = (lambda L, I: (lambda: L, lambda: I))(names.library(), names.imported())
        self.have = {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", M, "--", "incoming/").split("\n") if l}
        p = D + "/mathlib.txt"; self.mathlib = set(open(p).read().split()) if os.path.exists(p) else None   # the files of our version of Mathlib, one path in a line
        self.paused = lines(texts(["incoming/PAUSED"])[0]); self.dir = tempfile.TemporaryDirectory(); s = self.dir.name + "/s/scripts"; os.makedirs(s)
        for f, b in zip(F := ("check.py", "claim_map.py", "lean_decls.py"), texts(["scripts/" + f for f in F])): open(f"{s}/{f}", "wb").write(b)
        sys.path.insert(0, s); sys.dont_write_bytecode = True
        sp = importlib.util.spec_from_file_location("check", s + "/check.py"); self.check = importlib.util.module_from_spec(sp); sys.modules["check"] = self.check; sp.loader.exec_module(self.check); sys.path.remove(s)
    def scan(self, files):
        """Main's own source scan, on these files alone: what it would find on main is refused here."""
        out = []
        class F:
            def add(self, tag, text): out.append(f"{tag}: {text}")
        with tempfile.TemporaryDirectory() as d:
            for k, v in files.items(): p = Path(d + "/" + k); p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(v)
            self.check.check_forbidden(Path(d), F()); self.check.check_fabricated_citations(Path(d), F())
        return out
    def ready(self, lane, again):
        """(files to put on main, files to take away, message, has it something to build, remarks) for the lane."""
        if lane in self.paused: raise No(f"{lane} pauses, see incoming/PAUSED on main." + (" Its files are part of ising-t2: after a repair push that lane (nx ising-t2), its log shows the errors of all layers." if lane.startswith("ising-") else ""))
        files, listing, msg, drop = job(lane); own = f"incoming/{lane}/"; say = []
        two = self.names.clashes({f: v.decode("utf-8", "replace") for f, v in files.items()})
        if two: say.append("Warning, this cannot land as it is: these names are declared in another file of the library too.\n" + "\n".join(f"  {n}: {f} and {g}" for n, f, g in two))
        bad = self.scan({own + k: v for k, v in files.items()})
        if bad: raise No("main's source scan refuses these lines, in incoming/ too (no sorry, no axiom, no raised limit):\n  " + "\n  ".join(bad[:40]) + "\nReplace a stand-in by a proof or by a named hypothesis of the theorem.")
        gone = [own + f for f in drop if own + f in self.have]; rest = [f for f in self.have if f.startswith(own) and f.endswith(".lean") and f[len(own):] not in files and f not in gone]
        if rest: say.append(" ".join([f"these files lie in {own} too and stay there:", *[f.split("GroupApproximation/")[-1] for f in rest]]))
        if not listing:   # only drop lines
            if not gone: raise No(f"none of these files lies in {own}.")
            return {}, gone + [own + "check.txt"] * (not rest and own + "check.txt" in self.have), msg, False, say
        there = lambda f: f in files or f in self.names.library() or own + f in self.have and own + f not in gone if f.startswith("GroupApproximation/") else self.mathlib is None or not f.startswith("Mathlib/") or f in self.mathlib
        lost = [f"{k}: {m}" for k, v in files.items() for m in re.findall(r"^(?:public )?(?:meta )?import +([\w.]+)", v.decode("utf-8", "replace"), re.M) if not there(m.replace(".", "/") + ".lean")]
        if lost: raise No("these imports exist neither in our Mathlib (the version in lean-toolchain and lake-manifest.json) nor in the library nor in the lane:\n  " + "\n  ".join(lost))
        put = {own + k: v for k, v in files.items()}; h = blobs(put, G)
        bad = [f"{k}:{n}: {t}" for k, v in [*((k, v) for k, v in put.items() if self.have.get(k) != h[k]), ("the message", msg.encode())] for n, t in private.found(v, k)]
        if bad: raise No("these strings belong to one computer or person and not into a public repository; write /MAC/home, /MAC/tmp, /CLUSTER/scratch, USER, NODE ... instead:\n  " + "\n  ".join(bad[:40]))
        if not again and not gone and own + "check.txt" in self.have and texts([own + "check.txt"])[0].decode().partition("\n")[2] == listing and all(self.have.get(k) == h for k, h in blobs(put, G).items()):
            raise Same("nothing has changed since the last push of this lane. If it has to be built again, because the library has changed under it: REPLACE=1.")
        if not again and built(lane, tree(lane)) and all(self.have.get(k) == h for k, h in blobs(put, G).items()) and set(listing.split("\n")) <= set(texts([own + "check.txt"])[0].decode().split("\n")):
            there = {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", M, "--", *(f[len(own):] for f in gone)).split("\n") if l}
            if all(there.get(f[len(own):]) == self.have[f] for f in gone): raise Same("the job only takes out files that are in the library by now, and the rest is built. They go out with your next change, so that nothing is built twice.")
        put[own + "check.txt"] = f"# {lane}, {time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime())}: {msg}\n{listing}".encode()   # the machines read this time
        return put, gone, msg, True, say

def blobs(files, cwd):
    """The ids of many texts, with one git process."""
    with tempfile.TemporaryDirectory() as d:
        ps = [f"{d}/{i}" for i in range(len(files))]
        for p, v in zip(ps, files.values()): open(p, "wb").write(v)
        return dict(zip(files, git("hash-object", "-w", "--no-filters", "--stdin-paths", inp="".join(p + "\n" for p in ps).encode(), cwd=cwd).split()))

def commit(lanes):
    """One commit and one push for {lane: (put, gone, msg, new, remarks)}. Returns the commit, or what git or a hook says against it."""
    wait = "# Lanes that wait for their log, and since when. The first push without an answer counts, a newer one does not move it.\n" + "".join(f"{l} {time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime(t))}\n" for l, t in sorted(since([l for l, x in lanes.items() if x[3]]).items(), key=lambda x: x[1]))
    ids = blobs({"incoming/SINCE": wait.encode(), **{k: v for x in lanes.values() for k, v in x[0].items()}}, R)
    what = [f"incoming/{l}, {'not built yet' if x[3] else 'files taken out'}: {x[2]}" for l, x in lanes.items()]; head = what[0] if len(what) == 1 else "incoming: " + ", ".join(lanes)
    text = f"{head} [skip ci]\n\n" + ("" if len(what) == 1 else "\n".join(what) + "\n\n") + "".join(f"Agent: {l}\n" for l in lanes) + TRAILER
    with open(LOCK, "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for i in range(2):   # one more try, no more
            fetch(R); fresh()
            have = set(git("ls-tree", "-r", "--name-only", M, "--", "incoming/", cwd=R).split("\n"))
            git("update-index", "--index-info", cwd=R, inp=("".join(f"0 {'0' * 40}\t{f}\n" for x in lanes.values() for f in x[1] if f in have) + "".join(f"100644 {h}\t{k}\n" for k, h in ids.items())).encode())
            p = git("-c", "rerere.enabled=false", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "commit", "-q", "-m", text, ok=True, cwd=R)
            if p.returncode: return None, (p.stdout + p.stderr).decode()[-800:]
            p = git("push", "-q", "--no-thin", "origin", "HEAD:refs/heads/main", ok=True, cwd=R)
            if p.returncode == 0: return git("rev-parse", "HEAD", cwd=R), ""
            if b"BLOCKED" in p.stderr: break
            time.sleep(2 + i)
    return None, p.stderr.decode()[-800:]

def copies(lanes, main):
    """What goes up now also replaces its older copy in every other lane that still waits for its log and whose job names the same local file."""
    T = {l.split("\t")[1].split("/")[1]: l.split()[2] for l in git("ls-tree", M, "incoming/").split("\n") if l.split()[1:2] == ["tree"]}
    new = {(k.split("/", 2)[2], where.get(k.split("/", 2)[2])): v for l, x in lanes.items() for where in [places(l)] for k, v in x[0].items() if k.endswith(".lean")}
    for l, t in T.items():
        if l in lanes or l in main.paused or built(l, t) or f"incoming/{l}/check.txt" not in main.have: continue
        own = {f"incoming/{l}/{d}": new[d, p] for d, p in places(l).items() if (d, p) in new and f"incoming/{l}/{d}" in main.have}
        ids = blobs(own, R) if own else {}; own = {k: v for k, v in own.items() if ids[k] != main.have[k]}
        if own: lanes[l] = (own, [], "newer copies of " + ", ".join(k.split("/")[-1] for k in own), True, [])
def places(lane):
    """{place in the library: local file} from the job of the lane."""
    ps = sorted(Path(f"{JOBS}/{lane}").glob("*.txt")) or [p for p in [Path(f"{JOBS}/{lane}.txt")] if p.exists()]
    return {x[2]: os.path.realpath(x[1]) for p in ps for l in open(p) if (x := l.split())[:1] == ["file"] and len(x) == 3}

def flush():
    """Everything that was noted goes to main."""
    noted = held()
    if not noted or hold(): return
    if os.environ.get("GA_TURN"): subprocess.run(shlex.split(os.environ["GA_TURN"]), capture_output=True, timeout=900)   # on a machine where only one git shall work at a time
    fetch(); main, lanes = Main(), {}
    def done(lane, why=None):
        held(lambda h: h.pop(lane, None) if h.get(lane) == noted.get(lane) else None)   # unless it was noted again meanwhile
        if why: held(lambda h: h.update({lane: why}), "refused"); news(f"incoming/{lane} was not pushed: {why[:300]}")
    for l, e in noted.items():
        try: lanes[l] = main.ready(l, e.get("REPLACE"))
        except Same: done(l); print(time.strftime("%T"), l, "has not changed", flush=True)
        except (No, OSError, UnicodeDecodeError) as x: done(l, str(x))
    if lanes: copies(lanes, main)
    parts = [lanes] if lanes else []
    while parts:
        part = parts.pop(0); sha, why = commit(part)
        if sha: print(time.strftime("%T"), "pushed", sha, *part, flush=True); [done(l) for l in part]; [print(l, *x[4], sep="\n  ", flush=True) for l, x in part.items() if x[4]]
        elif len(part) > 1 and "BLOCKED" in why: parts = [{l: x} for l, x in part.items()] + parts   # a hook refuses one of them: each alone
        elif "BLOCKED" in why or "commit" in why: [done(l, why) for l in part]
        else: print(time.strftime("%T"), "push failed, next time again:", why, flush=True)

def serve_soon():
    """Start the background process if none runs."""
    if os.path.exists(D + "/silent"): return   # nobody asks GitHub anything for now; what is noted stays noted
    open(D + "/want", "w").close(); l = open(D + "/lock", "w")
    try: fcntl.flock(l, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError: return
    fcntl.flock(l, fcntl.LOCK_UN); l.close()
    subprocess.Popen([sys.executable, "-S", os.path.abspath(__file__), "serve"], stdin=subprocess.DEVNULL, stdout=open(D + "/serve.log", "a"), stderr=subprocess.STDOUT, start_new_session=True)

QUIET = [0]
def gh(*a):
    """None if GitHub refused. When too much was asked, or the login on this machine is gone, nothing at all is asked for the next ten minutes."""
    if time.time() < QUIET[0]: return None
    p = subprocess.run(["gh", *a], capture_output=True, text=True, cwd=G)
    if p.returncode: print(time.strftime("%T"), "gh failed:", p.stderr.strip()[:300], flush=True)
    if p.returncode and re.search(r"rate limit|auth|token|key ?(ring|chain)|log ?in|credentials|HTTP 401", p.stderr, re.I): QUIET[0] = time.time() + 600; print(time.strftime("%T"), "no questions to GitHub for ten minutes", flush=True)
    return p.stdout if p.returncode == 0 else None

def logs(seen, T):
    """New logs: artifacts of the repository with names like lane-LANE-STATE (from the builder before: logs-N)."""
    fresh = []
    for page in range(1, 6):
        a = gh("api", f"repos/{REPO[1]}/actions/artifacts?per_page=100&page={page}")
        new = [x for x in json.loads(a or '{"artifacts": []}')["artifacts"] if re.match(r"lane-|logs-\d", x["name"]) and f"artifact{x['id']}" not in seen and not x["expired"]]; fresh += new
        if not new: break
    for x in sorted(fresh, key=lambda x: x["created_at"]):   # the oldest first, so that the newest log of a lane stays
        b = subprocess.run(["gh", "api", f"repos/{REPO[1]}/actions/artifacts/{x['id']}/zip"], capture_output=True)
        if b.returncode: continue   # next time
        with zipfile.ZipFile(io.BytesIO(b.stdout)) as z:
            for f in sorted(z.namelist()):
                if f.endswith(".txt"): take(f.split("/")[-1].split(".")[0], z.read(f).decode("utf-8", "replace"), x["workflow_run"]["id"], T)
        k = f"artifact{x['id']}"; seen.add(k); open(D + "/runs", "a").write(k + "\n")
    return bool(fresh)

def take(lane, text, run, T):
    B, t = text.split("\n", 1)[0][4:], re.search(rf"\nfolder incoming/{lane}, state (\w+)\n", text)[1]
    text = text.replace(f", state {t}\n", f", state {t}\nchecked on main {B}, run {run}\n", 1); os.makedirs(D + "/built", exist_ok=True); open(f"{D}/built/{lane}-{t[:9]}.txt", "w").write(text)
    if t != T.get(lane) and built(lane, T.get(lane)): return   # an older state that took longer
    since(answered=lane, at=pushed(texts([f"incoming/{lane}/check.txt"])[0]) if T.get(lane) not in (None, t) else None)
    open(f"{D}/logs/{lane}.new", "w").write(text); os.replace(f"{D}/logs/{lane}.new", f"{D}/logs/{lane}.txt")
    news(f"incoming/{lane}: " + " ".join(text.split("\n")[1:4]) + ("" if t == T.get(lane) else "  (a newer state is on main)"))

def frame(lane):
    """For a landing: the state of the newest log becomes a local commit, main as it was plus these files at their places, and the log is kept beside it."""
    text = log(lane); m = re.search(rf"\nfolder incoming/{lane}, state (\w+)\nchecked on main (\w+), run ", text)
    if not m or not text.startswith(f"sha {m[2]}\n"): return   # no log, or done already
    t, B = m[1], m[2]
    if git("cat-file", "-e", B + "^{commit}", ok=True, env={"GIT_NO_LAZY_FETCH": "1"}).returncode: fetch()   # never one commit of main with --depth: that cuts its history here
    if git("rev-parse", f"{B}:incoming/{lane}") != t: sys.exit(f"the log of {lane} does not belong to incoming/{lane} in {B}")
    ls = [l.split("\t") for l in git("ls-tree", "-r", B, "--", f"incoming/{lane}/").split("\n")]; n = len(f"incoming/{lane}/")
    e = {"GIT_INDEX_FILE": D + "/index"}; git("read-tree", B, env=e); when = git("log", "-1", "--format=%cI", B)
    git("update-index", "--index-info", env=e, inp="".join(f"100644 {m.split()[2]}\t{'scripts/lean_lane.txt' if p[n:] == 'check.txt' else p[n:]}\n" for m, p in ls).encode())
    d = {"GIT_AUTHOR_DATE": when, "GIT_COMMITTER_DATE": when}
    C = git("commit-tree", git("write-tree", env=e), "-p", B, "-m", f"incoming/{lane} laid over main {B[:9]}", env=d); text = f"sha {C}\n" + text.split("\n", 1)[1]
    h = git("hash-object", "-w", "--stdin", inp=text.encode()); L = git("commit-tree", git("mktree", inp=f"100644 blob {h}\tlog.txt\n".encode()), "-m", f"log for {C}")
    git("update-ref", f"refs/remotes/origin/lean-next/{lane}", C); git("update-ref", "--create-reflog", f"refs/remotes/origin/lean-next-log/{lane}", L)
    open(f"{D}/logs/{lane}.new", "w").write(text); os.replace(f"{D}/logs/{lane}.new", f"{D}/logs/{lane}.txt")

def machines(want, first):
    """Machines for what waits. One that has finished its lane goes on with others by itself, so only what is missing up to MOST is started."""
    if os.path.exists(D + "/noround") or not (o := gh("run", "list", *REPO, "--workflow", "lean-lanes.yml", "--limit", "30", "--json", "databaseId,status")): return
    busy = []
    for r in json.loads(o):
        if r["status"] == "completed": continue
        j = gh("api", f"repos/{REPO[1]}/actions/runs/{r['databaseId']}/jobs?per_page=100", "-q", '.jobs[]|select(.status!="completed")|.name')
        if j is None: return
        busy += j.split() or ["?"]
    rank = order(first, since()); n = min(MOST, len(want)) - len(busy)
    go = [x for x in sorted(want, key=rank) if x not in busy][:max(n, 0)]
    if go and gh("workflow", "run", "lean-lanes.yml", *REPO, "-f", "lanes=" + json.dumps(go)) is not None: print(time.strftime("%T"), "machines started for", *go, "| there were", *busy, flush=True)

def news(line):
    open(D + "/news.txt", "a").write(time.strftime("%H:%M ") + line + "\n"); print(time.strftime("%T"), "news:", line, flush=True)
def wake(bell):
    if not os.path.exists(bell): return
    try: f = os.open(bell, os.O_WRONLY | os.O_NONBLOCK); os.write(f, b"new\n"); os.close(f)
    except OSError: pass   # nobody listens
def ring():
    """Wake the listener (warm/news.sh) if something is unread. Without a listener nothing happens; the next round rings again."""
    n = len(open(D + "/news.txt").readlines()) if os.path.exists(D + "/news.txt") else 0; s = int(open(D + "/news.seen").read() or 0) if os.path.exists(D + "/news.seen") else 0
    if n > s: wake(D + "/bell")
def papers():
    """Typesetting runs that were started and are not fetched yet."""
    T = SET
    load = lambda: json.load(open(T + "/wait.json")) if os.path.exists(T + "/wait.json") else {}
    def drop(k):   # read again: somebody may have added a paper since
        w = load(); w.pop(k, None); W.pop(k, None); json.dump(w, open(T + "/wait.new", "w")); os.replace(T + "/wait.new", T + "/wait.json")
    W = load()
    if time.time() < QUIET[0]: return bool(W)
    for k in [] if os.path.exists(D + "/noround") else list(W):   # typeset.py refuses while a run for the registry waits or one of the same label is open; then the next round tries again
        p = subprocess.run([sys.executable, HERE + "/typeset.py", "start", "--github", k, *W[k]], capture_output=True, text=True); print(time.strftime("%T"), "typeset", k, (p.stdout + p.stderr).strip()[-160:], flush=True)
        if p.returncode == 0: drop(k)
        elif "nothing started" not in p.stderr: news(f"typeset {k} could not be started: " + p.stderr.strip()[-160:]); drop(k)
    if not os.path.exists(T + "/open.json") or not json.load(open(T + "/open.json")): return bool(W)
    p = subprocess.run([sys.executable, HERE + "/typeset.py", "get"], capture_output=True, text=True)
    for l in p.stdout.split("\n"):
        if l.startswith("=="): news("typeset " + l[3:])
    if p.returncode: print(time.strftime("%T"), "typeset:", p.stderr.strip()[-200:], flush=True)
    return True
def whole(seen=[0]):
    """Every fetch of main with --depth cuts its history in this clone, for everybody. Take such cuts out of git's list again, if the commits behind them are here."""
    f = git("rev-parse", "--path-format=absolute", "--git-common-dir").strip() + "/shallow"; here = {"GIT_NO_LAZY_FETCH": "1"}
    if not os.path.exists(f) or os.stat(f).st_mtime_ns == seen[0]: return
    for _ in range(60):
        cut = set(open(f).read().split()) & set(git("rev-list", M, env=here).split())
        parents = lambda c: re.findall(r"^parent (\w+)$", git("cat-file", "commit", c).split("\n\n")[0], re.M)
        good = {c for c in cut if all(git("cat-file", "-e", p, ok=True, env=here).returncode == 0 for p in parents(c))}
        if not good: break
        try: h = os.open(f + ".lock", os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)   # git's own lock for this list
        except FileExistsError: return
        os.write(h, "".join(c + "\n" for c in open(f).read().split() if c not in good).encode()); os.close(h); os.replace(f + ".lock", f)
        print(time.strftime("%T"), "history of main was cut at", *[c[:9] for c in good], "- repaired", flush=True)
    seen[0] = os.stat(f).st_mtime_ns
def serve():
    if os.path.exists(D + "/silent"): return
    l = open(D + "/lock", "w")
    try: fcntl.flock(l, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError: return
    os.nice(5); seen = set(open(D + "/runs").read().split()) if os.path.exists(D + "/runs") else set(); idle = time.time(); paper = 0; left = {}
    print(time.strftime("%F %T"), "serving", flush=True)
    while time.time() - idle < 2400 or os.path.exists(D + "/until") and time.time() < float(open(D + "/until").read() or 0):
        begin = time.time()
        try:
            if held(): idle = time.time()
            flush()
            if time.time() - paper > 280:
                paper = time.time()
                if papers(): idle = time.time()
            fetch(); whole()
            T = {l.split("\t")[1].split("/")[1]: l.split()[2] for l in git("ls-tree", M, "incoming/").split("\n") if l.split()[1:2] == ["tree"]}
            if logs(seen, T): idle = time.time()
            off, first, *listed = texts(["incoming/PAUSED", "incoming/ORDER"] + [f"incoming/{x}/check.txt" for x in T])
            want = [x for x, c in zip(T, listed) if c and x not in lines(off) and not built(x, T[x])]
            if want: idle = time.time(); machines(want, lines(first))
            no, noted = held(name="refused"), held()
            for x in os.listdir(D + "/bells") if os.path.isdir(D + "/bells") else []:
                left[x] = 0 if x in T else left.get(x, 0) + 1   # rounds since the lane has left incoming/
                if x not in noted and (x in no or x in T and built(x, T[x]) or 0 < left[x] < 4): wake(f"{D}/bells/{x}")
        except (SystemExit, Exception) as x: print(time.strftime("%T"), "round broken off:", type(x).__name__, x, flush=True)   # the next one tries again
        ring(); time.sleep(max(10, 300 - (time.time() - begin)))   # one look in five minutes for all lanes together

def listen():
    """Sleep on the named pipe until something is unread."""
    f, s = D + "/news.txt", D + "/news.seen"; open(f, "a").close(); old = int(open(s).read() or 0) if os.path.exists(s) else 0
    if not os.path.exists(D + "/bell"): os.mkfifo(D + "/bell")
    if len(open(f).readlines()) <= old: open(D + "/bell").read()
    new = open(f).readlines(); print("".join(new[old:]), end=""); open(s, "w").write(str(len(new)))

def wait(lane, again=False):
    """Until the newest files of the lane have a log, were refused, or have left incoming/: sleep on the lane's own named pipe.
    The sleeper is one `cat` (wait.sh), not a Python. It starts nothing and asks nobody; the background process rings."""
    os.makedirs(D + "/bells", exist_ok=True); bell = f"{D}/bells/{lane}"
    if not os.path.exists(bell): os.mkfifo(bell)
    serve_soon()
    if lane not in held():
        if why := held(name="refused").get(lane): sys.exit(f"{lane} was not pushed: {why}")
        t = tree(lane)
        if t and built(lane, t): print(log(lane)[:60000]); return
        if not t: print(f"incoming/{lane} is not on main any more: its files have landed or were taken out. Nothing is left to wait for. The last log began:\n" + "\n".join(log(lane).split("\n")[:6])); return
    if not again:
        o = subprocess.run(["pgrep", "-f", f"(incoming.py wait {lane}|^cat .*/bells/{lane})$"], capture_output=True, text=True).stdout.split(); o = [x for x in o if int(x) != os.getpid()]
        if o: print(f"There is a waiter for {lane} already (pid {', '.join(o)}). If it is yours, one is enough: it wakes you too.", flush=True)
    os.execv("/bin/sh", ["sh", os.path.join(os.path.dirname(os.path.abspath(__file__)), "wait.sh"), bell, lane])

if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["serve"]: serve()
    elif a == ["start"]: serve_soon()
    elif a == ["news"]: listen()
    elif len(a) in (2, 3) and a[0] == "wait": wait(a[1], a[2:] == ["again"])
    else: sys.exit(__doc__)

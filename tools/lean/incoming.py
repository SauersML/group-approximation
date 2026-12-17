"""Lean checks from main, without branches: the part behind lane.py.
  incoming.py serve       one background process for all lanes: fetches logs and PDFs, starts what a push could not start; ends after 40 idle minutes
  incoming.py wait LANE   sleeps until the log for the files of LANE on main is there, prints it and ends (no loop)
  incoming.py news        the same for everything new of all lanes
A push puts files on main under incoming/LANE/ in one commit [skip ci] and starts the workflow lean-lanes, which gives every lane a machine of its own.
It never takes a file away unless the job names it with `drop`. While a state waits for its log, the next push is refused (REPLACE=1 if the waiting one is wrong)."""
import fcntl, importlib.util, io, json, os, re, subprocess, sys, tempfile, time, zipfile
from pathlib import Path
from work import CHECKS as D, G, HERE, LOCK, M, R, REPO, SET, TRAILER, git, registry
def tree(lane): p = git("rev-parse", f"{M}:incoming/{lane}", ok=True); return p.stdout.decode().strip() if p.returncode == 0 else ""
def log(lane): p = f"{D}/logs/{lane}.txt"; return open(p).read() if os.path.exists(p) else ""
def hold():
    """checks/hold holds a time (seconds). Before it nothing is pushed; the pushes are collected and go up together."""
    p = D + "/hold"; t = float(open(p).read().split()[0]) if os.path.exists(p) else 0; return t if t > time.time() else 0
def held(change=None):
    """The noted lanes. change(table) alters them, under a lock: many call nx at the same moment."""
    p = D + "/held.json"; load = lambda: json.load(open(p)) if os.path.exists(p) else {}
    if change is None: return load()
    with open(D + "/held.lock", "w") as l:
        fcntl.flock(l, fcntl.LOCK_EX); h = load(); change(h)
        with open(p + ".new", "w") as f: json.dump(h, f)
        os.replace(p + ".new", p)
    return h
def blobs(files, cwd):
    """The ids of many texts, with one git process."""
    with tempfile.TemporaryDirectory() as d:
        ps = [f"{d}/{i}" for i in range(len(files))]
        for p, v in zip(ps, files.values()): open(p, "wb").write(v)
        return dict(zip(files, git("hash-object", "-w", "--no-filters", "--stdin-paths", inp="".join(p + "\n" for p in ps).encode(), cwd=cwd).split()))
def built(lane, t): return f"\nfolder incoming/{lane}, state {t}\n" in log(lane)

def scan(files):
    """Main's own source scan, on these files alone: what it would find on main is refused here."""
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(d + "/s/scripts"); os.makedirs(d + "/t")
        for f in ("check.py", "claim_map.py", "lean_decls.py"): open(f"{d}/s/scripts/{f}", "wb").write(git("show", f"{M}:scripts/{f}", ok=True).stdout)
        for k, v in files.items(): p = Path(d + "/t/" + k); p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(v)
        sys.path.insert(0, d + "/s/scripts"); sys.dont_write_bytecode = True
        sp = importlib.util.spec_from_file_location("check", d + "/s/scripts/check.py"); m = importlib.util.module_from_spec(sp); sys.modules["check"] = m; sp.loader.exec_module(m)
        out = []
        class F:
            def add(self, tag, text): out.append(f"{tag}: {text}")
        m.check_forbidden(Path(d + "/t"), F()); m.check_fabricated_citations(Path(d + "/t"), F()); return out

def push(lane, files, listing, msg, drop=()):
    git("fetch", "-q", "origin", f"+refs/heads/main:{M}"); now = tree(lane)
    if listing and now and not built(lane, now) and not os.environ.get("REPLACE"):
        serve_soon(); sys.exit(f"Nothing was pushed: the files of {lane} that lie on main have no log yet. If the waiting ones are wrong, use REPLACE=1.")
    bad = scan({f"incoming/{lane}/{k}": v for k, v in files.items()})
    if bad: sys.exit("Nothing was pushed. main's source scan refuses these lines, in incoming/ too (no sorry, no axiom, no raised limit):\n  " + "\n  ".join(bad[:40]) + "\nReplace a stand-in by a proof or by a named hypothesis of the theorem.")
    put = {f"incoming/{lane}/{k}": v for k, v in files.items()}; stamp = time.strftime("%Y-%m-%d %H:%M")
    put[f"incoming/{lane}/check.txt"] = f"# {lane}, {stamp}: {msg}\n{listing}".encode()
    gone = [f"incoming/{lane}/{f}" for f in drop]; rest = [f for f in git("ls-tree", "-r", "--name-only", M, "--", f"incoming/{lane}/").split("\n") if f.endswith(".lean") and f not in put and f not in gone]
    if not listing:   # only drop lines
        put = {}; gone += [f"incoming/{lane}/check.txt"] * (not rest)
        if not set(gone) & set(git("ls-tree", "-r", "--name-only", M, "--", f"incoming/{lane}/").split("\n")): sys.exit(f"Nothing was pushed: none of these files lies in incoming/{lane}/.")
    if rest: print(f"these files lie in incoming/{lane}/ too and stay there:", *[f.split("GroupApproximation/")[-1] for f in rest])
    if os.environ.get("DRY"): print(f"dry run, nothing pushed: {len(files)} files would go to incoming/{lane}/, {len(gone)} would leave it"); sys.exit()
    if os.environ.get("BATCH"):   # collected: pushheld.py puts all lanes into one commit
        import pickle; pickle.dump((lane, put, gone, msg), open(os.environ["BATCH"], "wb")); print("ready:", lane, len(files), "files"); sys.exit()
    ids = blobs(put, R) if put else {}
    lock = open(LOCK, "w"); fcntl.flock(lock, fcntl.LOCK_EX)
    for i in range(6):
        git("fetch", "-q", "origin", f"+refs/heads/main:{M}", cwd=R); git("update-ref", "--no-deref", "HEAD", M, cwd=R); git("read-tree", M, cwd=R)
        old = [f for f in gone if git("cat-file", "-e", f"{M}:{f}", ok=True, cwd=R).returncode == 0]
        git("update-index", "--index-info", cwd=R, inp=("".join(f"0 {'0' * 40}\t{f}\n" for f in old) + "".join(f"100644 {h}\t{k}\n" for k, h in ids.items())).encode())
        git("-c", "rerere.enabled=false", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "commit", "-q", "-m", f"incoming/{lane}, {'not built yet' if listing else 'files taken out'}: {msg} [skip ci]\n\nAgent: {lane}\n{TRAILER}", cwd=R)
        p = git("push", "-q", "origin", "HEAD:refs/heads/main", ok=True, cwd=R)
        if p.returncode == 0: break
        if b"BLOCKED" in p.stderr or i == 5: sys.exit("push failed: " + p.stderr.decode()[-800:])
        time.sleep(2 + i)
    sha = git("rev-parse", "HEAD", cwd=R); fcntl.flock(lock, fcntl.LOCK_UN); git("fetch", "-q", "origin", f"+refs/heads/main:{M}"); t = tree(lane)
    if not listing: print(f"pushed {sha} - taken out of incoming/{lane}/: {len(old)} files"); return t
    print(f"pushed {sha} - {len(files)} files are on main in incoming/{lane}/ (state {t[:9]})", flush=True)
    start([lane]); return t

def start(lanes):
    """A machine for each of these lanes, all at the same time. If GitHub refuses, the background process tries again later."""
    ok = not os.path.exists(D + "/noround") and gh("workflow", "run", "lean-lanes.yml", *REPO, "-f", "lanes=" + json.dumps(lanes)) is not None
    if ok: open(D + "/started", "a").write("".join(f"{int(time.time())} {l} {tree(l)}\n" for l in lanes))
    print(f"{len(lanes)} builds started" if ok else "not started yet, the background process does it", flush=True); serve_soon(); return ok

def serve_soon():
    """Start the background process if none runs."""
    open(D + "/want", "w").close(); l = open(D + "/lock", "w")
    try: fcntl.flock(l, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError: return
    fcntl.flock(l, fcntl.LOCK_UN); l.close()
    subprocess.Popen([sys.executable, "-S", os.path.abspath(__file__), "serve"], stdin=subprocess.DEVNULL, stdout=open(D + "/serve.log", "a"), stderr=subprocess.STDOUT, start_new_session=True)

def gh(*a):
    p = subprocess.run(["gh", *a], capture_output=True, text=True, cwd=G)
    if p.returncode: print(time.strftime("%T"), "gh failed:", p.stderr.strip()[-200:], flush=True)
    return p.stdout if p.returncode == 0 else None

def take(lane, text, run):
    """A fetched log. The state it belongs to becomes a local commit, main plus these files at their places, so that the tools for reading and landing work as before."""
    B, t = text.split("\n", 1)[0][4:], re.search(rf"\nfolder incoming/{lane}, state (\w+)\n", text)[1]
    if git("cat-file", "-e", B + "^{commit}", ok=True, env={"GIT_NO_LAZY_FETCH": "1"}).returncode: git("fetch", "-q", "origin", f"+refs/heads/main:{M}")   # never one commit of main with --depth: that cuts its history here
    if git("rev-parse", f"{B}:incoming/{lane}") != t: print("state does not match", lane); return
    ls = [l.split("\t") for l in git("ls-tree", "-r", B, "--", f"incoming/{lane}/").split("\n")]; n = len(f"incoming/{lane}/")
    e = {"GIT_INDEX_FILE": D + "/index"}; git("read-tree", B, env=e); when = git("log", "-1", "--format=%cI", B)
    git("update-index", "--index-info", env=e, inp="".join(f"100644 {m.split()[2]}\t{'scripts/lean_lane.txt' if p[n:] == 'check.txt' else p[n:]}\n" for m, p in ls).encode())
    d = {"GIT_AUTHOR_DATE": when, "GIT_COMMITTER_DATE": when}
    C = git("commit-tree", git("write-tree", env=e), "-p", B, "-m", f"incoming/{lane} laid over main {B[:9]}", env=d)
    text = f"sha {C}\n" + text.split("\n", 1)[1].replace(f", state {t}\n", f", state {t}\nchecked on main {B}, run {run}\n", 1)
    h = git("hash-object", "-w", "--stdin", inp=text.encode()); L = git("commit-tree", git("mktree", inp=f"100644 blob {h}\tlog.txt\n".encode()), "-m", f"log for {C}")
    git("update-ref", f"refs/remotes/origin/lean-next/{lane}", C); git("update-ref", "--create-reflog", f"refs/remotes/origin/lean-next-log/{lane}", L)
    open(f"{D}/logs/{lane}.new", "w").write(text); os.replace(f"{D}/logs/{lane}.new", f"{D}/logs/{lane}.txt"); os.makedirs(D + "/built", exist_ok=True); open(f"{D}/built/{lane}-{C[:9]}.txt", "w").write(text); news(f"incoming/{lane}: " + " ".join(text.split("\n")[1:4])); wake(f"{D}/bells/{lane}")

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
    for k in list(W):   # typeset.py refuses while a run for the registry waits; then the next round tries again
        p = subprocess.run([sys.executable, HERE + "/typeset.py", "start", k, *W[k]], capture_output=True, text=True); print(time.strftime("%T"), "typeset", k, (p.stdout + p.stderr).strip()[-160:], flush=True)
        if p.returncode == 0: drop(k)
        elif "these go first" not in p.stderr: news(f"typeset {k} could not be started: " + p.stderr.strip()[-160:]); drop(k)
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
    l = open(D + "/lock", "w")
    try: fcntl.flock(l, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError: return
    os.nice(19); seen = set(open(D + "/runs").read().split()) if os.path.exists(D + "/runs") else set(); idle = time.time()
    print(time.strftime("%F %T"), "serving", flush=True)
    while time.time() - idle < 2400 or os.path.exists(D + "/until") and time.time() < float(open(D + "/until").read() or 0):
        if papers(): idle = time.time()
        git("fetch", "-q", "origin", f"+refs/heads/main:{M}", ok=True); whole()
        T = {l.split("\t")[1].split("/")[1]: l.split()[2] for l in git("ls-tree", "-d", M, "incoming/", ok=True).stdout.decode().split("\n") if l}
        skip = git("show", f"{M}:incoming/PAUSED", ok=True).stdout.decode().split("\n"); fresh = []
        for page in range(1, 6):   # the newest artifacts of the repository: logs of lanes are named lane-LANE-STATE (one builder for all: logs-N)
            a = gh("api", f"repos/{REPO[1]}/actions/artifacts?per_page=100&page={page}")
            new = [x for x in json.loads(a or '{"artifacts": []}')["artifacts"] if re.match(r"lane-|logs-\d", x["name"]) and f"artifact{x['id']}" not in seen and not x["expired"]]; fresh += new
            if not new: break
        for x in sorted(fresh, key=lambda x: x["created_at"]):   # the oldest first, so that the newest log of a lane stays
            b = subprocess.run(["gh", "api", f"repos/{REPO[1]}/actions/artifacts/{x['id']}/zip"], capture_output=True)
            if b.returncode: continue   # next time
            with zipfile.ZipFile(io.BytesIO(b.stdout)) as z:
                for f in sorted(z.namelist()):
                    if f.endswith(".txt"): take(f.split("/")[-1].split(".")[0], z.read(f).decode("utf-8", "replace"), x["workflow_run"]["id"])
            k = f"artifact{x['id']}"; seen.add(k); open(D + "/runs", "a").write(k + "\n"); idle = time.time()
        want = [x for x in T if x not in skip and not built(x, T[x]) and git("cat-file", "-e", f"{M}:incoming/{x}/check.txt", ok=True).returncode == 0]
        if want: idle = time.time()
        # What nobody has started, or what brought no log in three hours.
        S = {tuple(l.split()[1:]): float(l.split()[0]) for l in open(D + "/started")} if os.path.exists(D + "/started") else {}
        late = [x for x in want if S.get((x, T[x]), 0) < time.time() - 10800]
        if late and not hold(): start(late)
        ring(); time.sleep(300)

def listen():
    """Sleep on the named pipe until something is unread."""
    f, s = D + "/news.txt", D + "/news.seen"; open(f, "a").close(); old = int(open(s).read() or 0) if os.path.exists(s) else 0
    if not os.path.exists(D + "/bell"): os.mkfifo(D + "/bell")
    if len(open(f).readlines()) <= old: open(D + "/bell").read()
    new = open(f).readlines(); print("".join(new[old:]), end=""); open(s, "w").write(str(len(new)))

def wait(lane):
    """Sleep on the lane's own named pipe until the log for its files on main is there."""
    os.makedirs(D + "/bells", exist_ok=True); bell = f"{D}/bells/{lane}"
    if not os.path.exists(bell): os.mkfifo(bell)
    serve_soon()
    while not (tree(lane) and built(lane, tree(lane))): open(bell).read()
    print(log(lane)[:60000])

if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["serve"]: serve()
    elif a == ["start"]: serve_soon()
    elif a == ["news"]: listen()
    elif len(a) == 2 and a[0] == "wait": wait(a[1])
    else: sys.exit(__doc__)

"""Typeset papers, several at once. SVG pictures become PNG.
  typeset.py start LABEL ITEM...   here, with the command in $GA_TEX. ITEM = main:PATH.tex (as on main) or a local file (every .tex with a document class is a
                                   paper; what it reads in goes along). The results lie in $GA_WORK/tt/typeset/out/LABEL/ when it ends
  typeset.py start --github LABEL ITEM...   a run of the workflow typeset instead (pdfLaTeX, as arXiv does it): only for what the command here can't do. Runs are
                                   scarce, so it starts nothing while a run of the same LABEL is open
  typeset.py wait --github LABEL ITEM...    the same, but the background process of incoming.py starts it once no package run for the registry waits for a machine
  typeset.py get                   fetches every finished run that is not here yet into $GA_WORK/tt/typeset/out/LABEL/: NAME.pdf, NAME.log, NAME.txt (summary), NAME-page-1.png ...
  typeset.py land LABEL/NAME DEST.tex [LOCAL.tex] [LOCAL=DEST...]   puts the PDF on main beside DEST.tex, with LOCAL.tex and other files; only if that is the text that was typeset
This repository is public: whoever is signed in to GitHub can fetch sources and results of a run for one day, drafts too."""
import base64, fcntl, hashlib, io, json, os, re, shlex, shutil, subprocess, sys, tarfile, tempfile, time
import private
from work import G, LOCK, M, R, REPO, SET, TRAILER, fresh, git, registry
OPEN, WAIT = SET + "/open.json", SET + "/wait.json"
def gh(*a):
    r = subprocess.run(["gh", *a], cwd=G, capture_output=True, text=True)
    if r.returncode: sys.exit(f"gh {' '.join(a[:2])} failed: {(r.stderr or r.stdout)[-600:]}")
    return r.stdout
def main(p, ok=False):
    git("fetch", "-q", "origin", f"+refs/heads/main:{M}"); r = git("show", f"{M}:{p}", ok=True)
    if r.returncode and not ok: sys.exit(f"{p} is not on main")
    return r.stdout if r.returncode == 0 else None
def table(p): return json.load(open(p)) if os.path.exists(p) else {}
BAD = r"LaTeX Warning: .*(?:undefined|multiply defined)|Rerun to get|Missing character"
def show(label, how):
    o = f"{SET}/out/{label}"; print(f"== {label}: {how}, {o}/: " + ", ".join(sorted(f for f in os.listdir(o) if "-page-" not in f)))
    for f in sorted(os.listdir(o)):
        if f.endswith(".txt"): print(f"-- {f[:-4]}\n" + open(f"{o}/{f}").read()[:1200])
def here(label, local, texts):
    """The steps of the workflow typeset on this machine, with the same files as results."""
    tex = shlex.split(os.environ.get("GA_TEX", "")) or sys.exit("GA_TEX is not set. It is the command that typesets one .tex file here, see work.py. A run on GitHub needs --github.")
    lines = lambda p, s: "".join(l + "\n" for l in s.split("\n") if re.search(p, l)); worst, o = 0, f"{SET}/out/{label}"
    with tempfile.TemporaryDirectory(dir=SET) as w:
        os.mkdir(w + "/out"); todo = {}
        for p in texts:   # a text of main, with everything that lies beside it there
            if not re.fullmatch(r"(papers|notes)/[A-Za-z0-9_/-]+\.tex", p): sys.exit(f"not a text in papers/ or notes/: {p}")
            n = todo[p] = os.path.basename(p)[:-4]; r = git("archive", "--format=tar", f"{M}:{os.path.dirname(p)}", ok=True)
            if r.returncode: sys.exit(r.stderr.decode()[-600:])
            tarfile.open(fileobj=io.BytesIO(r.stdout)).extractall(f"{w}/{n}", filter="data")
        for p in local:
            if not p.endswith(".tex") or "documentclass" not in open(p, encoding="utf-8", errors="replace").read(): continue
            n = todo[p] = os.path.basename(p)[:-4]; os.makedirs(f"{w}/{n}", exist_ok=True)
            for q in local: shutil.copy(q, f"{w}/{n}")
        for p in local:
            if p.endswith(".svg") and subprocess.run(["rsvg-convert", "-w", "1520", p, "-o", f"{w}/out/{os.path.basename(p)[:-4]}.png"]).returncode: worst = 1
        commit, when = git("log", "-1", "--format=%H %ct", M).split()
        for n in todo.values():
            d, f = f"{w}/{n}", f"{w}/out/{n}"
            if os.path.exists(f"{d}/{n}.pdf"): os.remove(f"{d}/{n}.pdf")
            r = subprocess.run([*tex, "--keep-logs", n + ".tex"], cwd=d, capture_output=True, text=True, errors="replace", env={**os.environ, "SOURCE_DATE_EPOCH": when})
            if r.returncode == 75: sys.exit("nothing typeset, there was no room for it: " + r.stderr.strip()[-300:])
            log = open(f"{d}/{n}.log", encoding="utf-8", errors="replace").read() if os.path.exists(f"{d}/{n}.log") else ""; code = r.returncode or (3 if re.search(BAD, log) else 0); worst = max(worst, code)
            open(f + ".txt", "w").write(f"typeset here, main was {commit}\nexit {code}\n{hashlib.sha256(open(f'{d}/{n}.tex', 'rb').read()).hexdigest()}  {n}.tex\n" + lines("^Output written", log)
                + "--- unresolved references, missing characters\n" + lines(BAD, log) + "--- lines that do not fit\n" + lines("^(Over|Under)full", log) + ("--- the end of the TeX output\n" + (r.stdout + r.stderr)[-3000:] if code else ""))
            if log: shutil.copy(f"{d}/{n}.log", f + ".log")
            if os.path.exists(f"{d}/{n}.pdf"): shutil.copy(f"{d}/{n}.pdf", f + ".pdf"); subprocess.run(["pdftoppm", "-r", "110", "-png", f + ".pdf", f + "-page"])
        shutil.rmtree(o + ".before", ignore_errors=True)   # of the results made here only the last ones are kept
        if os.path.isdir(o): os.replace(o, o + ".before")
        os.replace(w + "/out", o)
    show(label, f"exit {worst}"); sys.exit(worst)
a = sys.argv[1:]; github = "--github" in a; a = [x for x in a if x != "--github"]
if a and a[0] == "wait" and not github: sys.exit("wait is for runs on GitHub and needs --github; without it: start")
if not a or a[0] not in ("start", "wait", "get", "land") or a[0] in ("start", "wait") and (len(a) < 3 or not re.fullmatch(r"[a-z0-9-]+", a[1])) or a[0] == "land" and len(a) < 3: sys.exit(__doc__)
if a[0] in ("start", "wait"):
    f = [p for p in a[2:] if not p.startswith("main:")]; m = [p[5:] for p in a[2:] if p.startswith("main:")]; x = []
    for p in m: main(p)
    if not github: here(a[1], f, m)
    if m: x += ["-f", "texts=" + " ".join(m)]
    if f:
        b = io.BytesIO(); t = tarfile.open(fileobj=b, mode="w:xz", format=tarfile.USTAR_FORMAT)
        for p in f:
            i = tarfile.TarInfo(os.path.basename(p)); i.size = os.path.getsize(p); t.addfile(i, open(p, "rb"))
        t.close(); c = base64.b64encode(b.getvalue()).decode()
        if len(c) > 60000: sys.exit(f"{len(c)} characters packed, GitHub takes at most 65535: fewer files in one run, or put the text on main first")
        x += ["-f", "files=" + c]
    if a[0] == "wait": json.dump({**table(WAIT), a[1]: a[2:]}, open(WAIT, "w")); print("waiting:", a[1]); sys.exit()
    w = [] if os.environ.get("NOW") else registry()   # NOW=1: somebody who keeps the order of the machines has said yes
    if w is None or w: sys.exit("nothing started, these go first: " + (", ".join(w) if w else "not known, GitHub did not answer"))
    if not os.environ.get("NOW") and any(r["status"] != "completed" and r["displayTitle"].split()[-1] == a[1] for r in json.loads(gh("run", "list", *REPO, "--workflow", "typeset.yml", "--limit", "30", "--json", "displayTitle,status"))):
        sys.exit(f"nothing started, a run of {a[1]} is still open: read its result first, then start once with everything that is to change")
    gh("workflow", "run", "typeset.yml", *REPO, "-f", f"paper={a[1]}", *x)
    json.dump({**table(OPEN), a[1]: time.strftime("%F %T")}, open(OPEN, "w")); print("started", a[1], len(m), "texts of main,", len(f), "local files,", sum(map(len, x)), "characters")
elif a[0] == "get":
    for r in json.loads(gh("run", "list", *REPO, "--workflow", "typeset.yml", "--limit", "20", "--json", "databaseId,displayTitle,status,conclusion")):
        i, n = str(r["databaseId"]), r["displayTitle"].split()[-1]; o, done = f"{SET}/out/{n}", f"{SET}/out/.{i}"
        if n not in table(OPEN) or r["status"] != "completed" or os.path.exists(done) or r["conclusion"] == "cancelled": continue
        if os.path.isdir(o): os.replace(o, f"{SET}/out/{n}.before-{i}")
        os.makedirs(o); gh("run", "download", i, *REPO, "-n", "paper", "-D", o); open(done, "w").close()
        json.dump({k: v for k, v in table(OPEN).items() if k != n}, open(OPEN, "w")); show(n, r["conclusion"])
else:
    o, tex = f"{SET}/out/{a[1]}", a[2]; log = open(o + ".txt").read(); local = [p for p in a[3:] if "=" not in p]
    if not tex.endswith(".tex") or "\nexit 0\n" not in log: sys.exit("the log does not say exit 0, or the destination is no .tex")
    text = open(local[0], "rb").read() if local else main(tex)
    if hashlib.sha256(text).hexdigest() not in log: sys.exit("the text has changed since: typeset it again")
    put = {tex[:-4] + ".pdf": o + ".pdf", **({tex: local[0]} if local else {}), **{p.split("=", 1)[1]: p.split("=", 1)[0] for p in a[3:] if "=" in p}}
    if local and not os.environ.get("OVER"):   # somebody may have changed the text on main in the meantime
        old = main(tex, ok=True)
        if old is not None and old != text: sys.exit(f"{tex} on main is another text; last commit: {git('log', '-1', '--format=%h %cI %s', M, '--', tex)}\nLook at it, then OVER=1 replaces it.")
    bad = [f"{l}:{n}: {t}" for d, l in put.items() if not d.endswith(".pdf") for n, t in private.found(open(l, "rb").read(), d)]
    if bad: sys.exit("these strings belong to one computer or person and not into a public repository; write /MAC/home, /MAC/tmp, /CLUSTER/scratch, USER, NODE ... instead:\n  " + "\n  ".join(bad[:40]))
    ids = {d: git("hash-object", "-w", "--stdin", inp=open(l, "rb").read(), cwd=R) for d, l in put.items()}
    lock = open(LOCK, "w"); fcntl.flock(lock, fcntl.LOCK_EX)
    for i in range(6):
        git("fetch", "-q", "origin", f"+refs/heads/main:{M}", cwd=R); fresh()
        git("update-index", "--index-info", cwd=R, inp="".join(f"100644 {h}\t{d}\n" for d, h in ids.items()).encode())
        git("commit", "-q", "-m", f"PDF of {tex[:-4]}{', typeset with pdfLaTeX on GitHub' if log.startswith('commit ') else ''} [skip ci]\n\n{TRAILER}", cwd=R); p = git("push", "-q", "--no-thin", "origin", "HEAD:refs/heads/main", ok=True, cwd=R)
        if p.returncode == 0: print("landed", git("rev-parse", "HEAD", cwd=R), *put); sys.exit()
        if b"BLOCKED" in p.stderr: break
        time.sleep(2 + i)
    sys.exit("push failed: " + p.stderr.decode()[-800:])

"""Typeset papers on GitHub with the workflow typeset (pdfLaTeX, as arXiv does it), several in one run. SVG pictures become PNG.
  typeset.py start LABEL ITEM...   ITEM = main:PATH.tex (as on main) or a local file (every .tex with a document class is a paper; what it reads in goes along)
  typeset.py wait LABEL ITEM...    the same, but the background process of incoming.py starts it once no package run for the registry waits for a machine
  typeset.py get                   fetches every finished run that is not here yet into $GA_WORK/tt/typeset/out/LABEL/: NAME.pdf, NAME.log, NAME.txt (summary), NAME-page-1.png ...
  typeset.py land LABEL/NAME DEST.tex [LOCAL.tex] [LOCAL=DEST...]   puts the PDF on main beside DEST.tex, with LOCAL.tex and other files; only if that is the text that was typeset
This repository is public: whoever is signed in to GitHub can fetch sources and results of a run for one day, drafts too."""
import base64, fcntl, hashlib, io, json, os, re, subprocess, sys, tarfile, time
from work import G, LOCK, M, R, REPO, SET, TRAILER, git, registry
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
a = sys.argv[1:]
if not a or a[0] not in ("start", "wait", "get", "land") or a[0] in ("start", "wait") and (len(a) < 3 or not re.fullmatch(r"[a-z0-9-]+", a[1])) or a[0] == "land" and len(a) < 3: sys.exit(__doc__)
if a[0] in ("start", "wait"):
    f = [p for p in a[2:] if not p.startswith("main:")]; m = [p[5:] for p in a[2:] if p.startswith("main:")]; x = []
    for p in m: main(p)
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
    gh("workflow", "run", "typeset.yml", *REPO, "-f", f"paper={a[1]}", *x)
    json.dump({**table(OPEN), a[1]: time.strftime("%F %T")}, open(OPEN, "w")); print("started", a[1], len(m), "texts of main,", len(f), "local files,", sum(map(len, x)), "characters")
elif a[0] == "get":
    for r in json.loads(gh("run", "list", *REPO, "--workflow", "typeset.yml", "--limit", "20", "--json", "databaseId,displayTitle,status,conclusion")):
        i, n = str(r["databaseId"]), r["displayTitle"].split()[-1]; o, done = f"{SET}/out/{n}", f"{SET}/out/.{i}"
        if n not in table(OPEN) or r["status"] != "completed" or os.path.exists(done) or r["conclusion"] == "cancelled": continue
        if os.path.isdir(o): os.replace(o, f"{SET}/out/{n}.before-{i}")
        os.makedirs(o); gh("run", "download", i, *REPO, "-n", "paper", "-D", o); open(done, "w").close()
        json.dump({k: v for k, v in table(OPEN).items() if k != n}, open(OPEN, "w")); print(f"== {n}: {r['conclusion']}, {o}/: " + ", ".join(sorted(f for f in os.listdir(o) if "-page-" not in f)))
        for f in sorted(os.listdir(o)):
            if f.endswith(".txt"): print(f"-- {f[:-4]}\n" + open(f"{o}/{f}").read()[:1200])
else:
    o, tex = f"{SET}/out/{a[1]}", a[2]; log = open(o + ".txt").read(); local = [p for p in a[3:] if "=" not in p]
    if not tex.endswith(".tex") or "\nexit 0\n" not in log: sys.exit("the log does not say exit 0, or the destination is no .tex")
    text = open(local[0], "rb").read() if local else main(tex)
    if hashlib.sha256(text).hexdigest() not in log: sys.exit("the text has changed since: typeset it again")
    put = {tex[:-4] + ".pdf": o + ".pdf", **({tex: local[0]} if local else {}), **{p.split("=", 1)[1]: p.split("=", 1)[0] for p in a[3:] if "=" in p}}
    if local and not os.environ.get("OVER"):   # somebody may have changed the text on main in the meantime
        old = main(tex, ok=True)
        if old is not None and old != text: sys.exit(f"{tex} on main is another text; last commit: {git('log', '-1', '--format=%h %cI %s', M, '--', tex)}\nLook at it, then OVER=1 replaces it.")
    ids = {d: git("hash-object", "-w", "--stdin", inp=open(l, "rb").read(), cwd=R) for d, l in put.items()}
    lock = open(LOCK, "w"); fcntl.flock(lock, fcntl.LOCK_EX)
    for i in range(6):
        git("fetch", "-q", "origin", f"+refs/heads/main:{M}", cwd=R); git("update-ref", "--no-deref", "HEAD", M, cwd=R); git("read-tree", M, cwd=R)
        git("update-index", "--index-info", cwd=R, inp="".join(f"100644 {h}\t{d}\n" for d, h in ids.items()).encode())
        git("commit", "-q", "-m", f"PDF of {tex[:-4]}, typeset with pdfLaTeX on GitHub [skip ci]\n\n{TRAILER}", cwd=R); p = git("push", "-q", "origin", "HEAD:refs/heads/main", ok=True, cwd=R)
        if p.returncode == 0: print("landed", git("rev-parse", "HEAD", cwd=R), *put); sys.exit()
        if b"BLOCKED" in p.stderr: break
        time.sleep(2 + i)
    sys.exit("push failed: " + p.stderr.decode()[-800:])

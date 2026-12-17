"""What stood on the manuscript lines that a Lean comment names?

scripts/check_manuscript_claims.py refuses comments that locate a passage of the paper by its line
number. To replace such a number by the label or the wording it means, this program looks up, for each
place that the check reports,
  * the commit that wrote the comment (git blame),
  * the text of the named lines in the manuscript as it was in that commit,
  * the row of the sentence census that has this wording today: key, label, first words.
It changes nothing. Output: table.tsv in the folder $OUT.
"""
import collections, csv, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

OUT = os.environ.get("OUT", "."); URL = "https://github.com/SauersML/group-approximation"
W = os.path.join(tempfile.mkdtemp(), "ga")
subprocess.run(["git", "clone", "-q", "--single-branch", "-b", "main", URL, W], check=True)


def git(*a, ok=False):
    r = subprocess.run(["git", "-C", W, *a], capture_output=True, text=True, errors="replace")
    if r.returncode and not ok:
        raise SystemExit(f"git {a}: {r.stderr[:400]}")
    return r.stdout if r.returncode == 0 else None


sys.path.insert(0, W + "/scripts")
import check_manuscript_claims as check  # noqa: E402

PAPER = {"main": "non_mf_groups_exist.tex", "notes": "non_mf_group_notes.tex"}
CENSUS = {"main": "metadata/NON_MF_SENTENCE_CENSUS.tsv", "notes": "metadata/NON_MF_NOTES_SENTENCE_CENSUS.tsv"}
flat = lambda s: " ".join(s.split())
letters = lambda s: re.sub(r"[^a-z0-9]", "", s.lower())

places = []
for p in check.lean_files(check.DEFAULT_LEAN):
    t = p.read_text(encoding="utf-8", errors="replace")
    if not check.FRAMING.search(t):
        continue
    for m in check.LINE_CITE.finditer(t):
        if check.LEAN_TARGET.search(t[max(0, m.start() - 160):m.start()]):
            continue
        n = [int(x) for x in re.findall(r"\d{2,6}", m[0])]
        before = t[:m.start()]; a, b = before.rfind(PAPER["main"]), before.rfind(PAPER["notes"])
        which = "notes" if b > a or (a < 0 and b < 0 and "NonMFNotes" in str(p)) else "main"
        places.append((str(p.relative_to(check.REPO)), t.count("\n", 0, m.start()) + 1, flat(m[0]), n[0], n[-1], which))
print(len(places), "places in", len({x[0] for x in places}), "files", flush=True)


def blame(f):
    r, now = {}, None
    for l in (git("blame", "--line-porcelain", "HEAD", "--", f) or "").split("\n"):
        m = re.match(r"([0-9a-f]{40}) \d+ (\d+)", l)
        if m:
            now = (m[1], int(m[2]))
        elif l.startswith("author-time ") and now:
            r[now[1]] = (now[0], int(l.split()[1]))
    return f, r


with ThreadPoolExecutor(4) as pool:
    B = dict(pool.map(blame, sorted({x[0] for x in places})))
print("blame done", flush=True)

rows = {}
for w, f in CENSUS.items():
    body = [l for l in git("show", "HEAD:" + f).split("\n") if l and not l.startswith("#")]
    rows[w] = list(csv.DictReader(body, delimiter="\t", quoting=csv.QUOTE_NONE))
old = {}


def paper(sha, w):
    if (sha, w) not in old:
        old[sha, w] = git("show", f"{sha}:{PAPER[w]}", ok=True)
    return old[sha, w]


def where(L, n):
    """the label or the section that line n belongs to"""
    env, stack = "", []
    for i, l in enumerate(L[:n], 1):
        s = re.search(r"\\(?:sub)*section\*?\{(.*)", l)
        if s:
            env = "section " + flat(s[1])[:60]
        for m in re.finditer(r"\\(begin|end)\{(\w+\*?)\}|\\label\{([^}]+)\}", l):
            if m[1] == "begin":
                stack.append([m[2], ""])
            elif m[1] == "end" and stack:
                k = stack.pop()
                if k[1]:
                    env = "after " + k[1]
            elif m[3]:
                if stack:
                    stack[-1][1] = m[3]
                else:
                    env = m[3]
    if stack and not stack[-1][1]:   # the label often stands on the line after \\begin
        m = re.search(r"\\label\{([^}]+)\}", " ".join(L[n:n + 3]).split("\\begin")[0])
        stack[-1][1] = m[1] if m else ""
    names = [f"{a} {b}".strip() for a, b in stack if a not in ("document", "abstract", "itemize", "enumerate")]
    return " > ".join([env, *names])


with open(os.path.join(OUT, "table.tsv"), "w") as o:
    w_ = csv.writer(o, delimiter="\t", quoting=csv.QUOTE_NONE, escapechar="\\")
    w_.writerow("file line cited paper commit where text keys".split())
    seen = collections.Counter()
    for f, n, s, a, b, w in places:
        sha = B[f].get(n, ("", 0))[0]; t = paper(sha, w) if sha else None
        if t is None:
            seen["no paper at that commit"] += 1; w_.writerow([f, n, s, w, sha[:12], "", "", ""]); continue
        L = t.split("\n"); part = L[a - 1:min(b, a + 60)]; hay = letters("\n".join(L[max(0, a - 4):min(b, a + 60) + 4]))
        k = []
        for r in rows[w]:
            z = letters(r["sentence"])
            if len(z) > 30 and z[:60] in hay and letters(" ".join(part)) and (z in letters(" ".join(part)) or z[:25] in letters(" ".join(part)) or letters(" ".join(part)) in z):
                k.append(f"{r['key']} [{r['label'] or r['section']}] {flat(r['sentence'])[:90]}")
        seen["a sentence of today" if k else "no sentence of today"] += 1
        w_.writerow([f, n, s, w, sha[:12], where(L, a), flat(" ".join(part))[:700], " || ".join(k[:8])])
print(dict(seen))

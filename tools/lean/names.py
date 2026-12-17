"""Names that Lean files declare, read from the text. A lane is built without the rest of the library, so two green lanes can
declare the same name; then GroupApproximation.lean cannot import both. land_lean.py asks here before it lands.
  names.py            all names that two files imported by GroupApproximation.lean on main declare
Not seen: names that Lean makes itself (unnamed instances, fields, constructors) and names inside macros. After op-squarepeg's dups_library.py."""
import collections, os, pickle, re, subprocess, sys
from work import CHECKS, G, M
CACHE = CHECKS + "/names2.pickle"; NOLAZY = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
MOD = r"(?:(?:private|protected|public|noncomputable|scoped|local|unsafe|partial|nonrec|meta)\s+)*"
DECL = re.compile(rf"\s*(?:@\[[^\]]*\]\s*)*({MOD})(?:theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|instance|opaque|axiom)\s+(?:\(priority[^)]*\)\s*)?([^\s:({{\[⦃]+)")
OPEN = re.compile(r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|public|meta)\s+)*(namespace|section|mutual)\b[ \t]*(\S*)")

IN, OUT = re.compile(r"/-|-/"), re.compile(r"/-|--[^\n]*|'\\?[\"]'|\"(?:\\.|[^\"\\])*\"", re.S)
def plain(t):
    """The text without comments and strings; line breaks stay."""
    out, i, d = [], 0, 0
    while m := (IN if d else OUT).search(t, i):
        if not d: out.append(t[i:m.start()])
        out.append("\n" * t.count("\n", i if d else m.start(), m.end())); i = m.end()
        d += {"/-": 1, "-/": -1}.get(m[0], 0)
    return "".join(out) + ("" if d else t[i:])

def names(t):
    stack, out = [], []
    for l in plain(t).split("\n"):
        m = OPEN.match(l)
        if m: stack.append(m[2] if m[1] == "namespace" else None); continue
        if re.match(r"\s*end\b(?!\s*:)", l) and stack: stack.pop(); continue
        m = DECL.match(l)
        if m and "private" not in m[1] and "local" not in m[1]:
            n = m[2]; out.append(n[7:] if n.startswith("_root_.") else ".".join([s for s in stack if s] + [n]))
    return out

def git(*a, inp=None, env=None): return subprocess.run(["git", *a], cwd=G, capture_output=True, input=inp, env=env, check=True).stdout
def library():
    """{file: names} for the files of the library on main; what was read once is kept by the id of the text."""
    T = {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", M, "--", "GroupApproximation").decode().split("\n") if l.endswith(".lean")}
    try: C = pickle.load(open(CACHE, "rb"))
    except (OSError, EOFError, pickle.UnpicklingError): C = {}
    new = sorted({h for h in T.values() if h not in C}); ask = ("\n".join(new) + "\n").encode()
    if new:
        gone = [l.split()[0] for l in git("cat-file", "--batch-check", inp=ask, env=NOLAZY).decode().split("\n") if l.endswith(" missing")]
        if gone: git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "origin", "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "--stdin", inp=("\n".join(gone) + "\n").encode())
        raw, i = git("cat-file", "--batch", inp=ask), 0
        while i < len(raw): j = raw.index(b"\n", i); h, _, n = raw[i:j].decode().split(); C[h] = names(raw[j + 1:j + 1 + int(n)].decode("utf-8", "replace")); i = j + 2 + int(n)
        C = {h: C[h] for h in set(T.values())}; tmp = f"{CACHE}.{os.getpid()}"; pickle.dump(C, open(tmp, "wb")); os.replace(tmp, CACHE)
    return {f: C[h] for f, h in T.items()}
def imported():
    return {l.split()[-1].replace(".", "/") + ".lean" for l in git("show", f"{M}:GroupApproximation.lean").decode().split("\n") if re.match(r"\s*(public\s+)?import\s", l)}

def clashes(mine):
    """mine: {file: text} of what is to land. Names that another file of the library declares too, as (name, file, other file).
    Pairs that main has already are left out: Lean lets two theorems with the same name and statement pass."""
    L, listed = library(), imported(); own = {f: names(t) for f, t in mine.items()}; at = collections.defaultdict(set)
    for f, ns in L.items():
        if f in listed and f not in mine:
            for n in ns: at[n].add(f)
    out = []
    for f, ns in own.items():
        for n in dict.fromkeys(ns): out += [(n, f, g) for g in sorted(at[n]) if n not in L.get(f, ()) or g in mine and n not in L.get(g, ())]; at[n].add(f)
    return out

if __name__ == "__main__":
    L, listed = library(), imported(); at = collections.defaultdict(set)
    for f, ns in L.items():
        if f in listed:
            for n in ns: at[n].add(f)
    two = {n: sorted(fs) for n, fs in at.items() if len(fs) > 1}
    print(len(listed & set(L)), "files,", len(at), "names,", len(two), "declared twice"); [print(n, *fs) for n, fs in sorted(two.items())]

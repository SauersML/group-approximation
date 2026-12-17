import subprocess
import sys
import time
import regina
from build2 import build, parse


def to_regina(X):
    t = regina.Triangulation4()
    s = [t.newPentachoron() for _ in X.g]
    for p, fs in enumerate(X.g):
        for f, (q, pm) in enumerate(fs):
            if (q, pm[f]) > (p, f):
                s[p].join(f, s[q], regina.Perm5(*pm))
    return t


def table(t):
    out = [str(t.size())]
    for i in range(t.size()):
        s = t.simplex(i)
        out.append(" ".join(f"{s.adjacentSimplex(f).index()} {''.join(str(s.adjacentGluing(f)[k]) for k in range(5))}" for f in range(5)))
    return "\n".join(out) + "\n"


def call(o, *names):
    for n in names:
        if hasattr(o, n):
            return getattr(o, n)()
    raise AttributeError(names)


def homology(t, k):
    try:
        return t.homology(k).str()
    except (AttributeError, TypeError):
        return (t.homologyH1() if k == 1 else t.homologyH2()).str()


def group(t):
    g = regina.GroupPresentation(call(t, "group", "fundamentalGroup"))
    call(g, "simplify", "intelligentSimplify")
    return g


def morse(t, secs, seed=1):
    r = subprocess.run(["./morse", str(secs), str(seed)], input=table(t), capture_output=True, text=True)
    return r.stdout.strip().replace("\n", "\n      ")


if __name__ == "__main__":
    blocks = open(sys.argv[1]).read().split("CONF")[1:]
    part, parts, secs, total = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
    t00 = time.time()
    print("regina", regina.versionString())
    for n, bl in list(enumerate(blocks))[part::parts]:
        if time.time() - t00 > total:
            break
        try:
            t0 = time.time()
            X, G = build(*parse(bl))
        except Exception as e:
            print("==", n, "not built:", type(e).__name__, e, flush=True)
            continue
        t = to_regina(X)
        print("==", n, "size", t.size(), "built in", round(time.time() - t0, 1), "valid", t.isValid(), "closed", t.isClosed(), "orientable", t.isOrientable(), "euler", t.eulerCharTri(), "H1", homology(t, 1), flush=True)
        t0 = time.time()
        while True:
            a = t.size()
            call(t, "simplify", "intelligentSimplify")
            if t.size() >= a or time.time() - t0 > secs:
                break
        g = group(t)
        print("   shrunk to", t.size(), "in", round(time.time() - t0), "s, vertices", t.countVertices(), "H2", homology(t, 2), "group", g.countGenerators(), "generators", g.countRelations(), "relators", g.recogniseGroup() or "?", flush=True)
        print("     ", morse(t, min(20, secs)), flush=True)
        if t.size() < 400:
            print("   sig", t.isoSig(), flush=True)

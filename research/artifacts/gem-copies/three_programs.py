"""Test of the formulas on the page three-programs-are-enough-for-the-hotel-proof (python3, no packages, about a second).

A room is (i, k): corridor i = 1..8, k an integer. A word in the letters a, b, t is
applied from the right, as on the page. It is evaluated on a room: the new room, and the word that is run inside this room,
shortened by aa = bb = tt = 1 only. The letter b of the page is b'z with z central, so z is counted apart: a word
with an even number of letters b contains no z. Tested for |k| <= 12. A test of the formulas, not a part of the proof.
"""
import sys
MOVE_A = {1: 2, 2: 1, 3: 4, 4: 3, 6: 7, 7: 6}
MOVE_B = {2: 3, 3: 2, 4: 5, 5: 4, 7: 8, 8: 7}
THREE = {"t": {2: "b", 3: "t", 4: "a"}}                                 # what is run in the corridors, for k >= 0
KS = range(-12, 13)
ROOMS = [(i, k) for i in range(1, 9) for k in KS]

def step(x, i, k, runs):
    if x == "a": return MOVE_A.get(i, i), k, ""
    if x == "b": return MOVE_B.get(i, i), k, ""
    if x == "t":
        if i == 5: return 6, k, ""
        if i == 6: return 5, k, ""
        if i == 7: return 7, -k, ""
        if i == 8: return 8, 1 - k, ""
    return i, k, runs[x].get(i, "") if k >= 0 else ""

def run(word, i, k, runs):
    inside = []
    for x in reversed(word):
        i, k, s = step(x, i, k, runs)
        if s and inside and inside[-1] == s: inside.pop()
        elif s: inside.append(s)
    return i, k, "".join(inside)

def changed(word, runs):
    """All rooms in which the word does something: moves the room, or runs something in it."""
    out = {}
    for r in ROOMS:
        e = run(word, *r, runs)
        if e != (*r, ""): out[r] = e
    return out

def inv(w): return w[::-1]                                              # every letter has square 1
def power(w, n): return w * n if n >= 0 else inv(w) * -n
def conj(w, x): return w + x + inv(w)

good = True
def test(name, ok):
    global good
    good = good and bool(ok)
    print("ok  " if ok else "FAIL", name)

def no_z(w): return w.count("b") % 2 == 0

rho = "ab"
u, v = power(rho, -5), power(rho, 3)
T = [conj(power(u, i), "t") for i in range(3)]
h = T[0] + T[1] + T[2] + T[0]
H = {1: conj(power(v, 4), h), 2: conj(v, h), 3: conj(power(v, 2), h), 4: conj(power(v, 3), h)}

for name, runs in (("three programs", THREE),):
    print(name)
    test("all letters have square 1", all(not changed(x + x, runs) for x in "ab" + "".join(runs)))
    test("(ab)^15 moves nothing, and b occurs an odd number of times: it is z", not changed(power(rho, 15), runs) and not no_z(power(rho, 15)))
    test("rho: 1->2->4->5->3->1 and 6->7->8->6", all(run(rho, i, 0, runs)[0] == j for i, j in ((1, 2), (2, 4), (4, 5), (5, 3), (3, 1), (6, 7), (7, 8), (8, 6))))
    test("u leaves 1..5 alone, 6->7->8->6", all(r[0] > 5 for r in changed(u, runs)) and [run(u, i, 0, runs)[0] for i in (6, 7, 8)] == [7, 8, 6])
    test("v leaves 6, 7, 8 alone, 5->2->3->4->1->5", all(r[0] < 6 for r in changed(v, runs)) and [run(v, i, 0, runs)[0] for i in (5, 2, 3, 4, 1)] == [2, 3, 4, 1, 5])
    test("h pushes corridor 5 one step, runs nothing, leaves 1..4 alone", all(run(h, 5, k, runs) == (5, k + 1, "") for k in KS) and all(r[0] > 4 and e[2] == "" for r, e in changed(h, runs).items()))
    for j in (2, 3, 4):
        g = H[j] + inv(H[1])
        want = {(j, k): (j, k + 1, "") for k in KS} | {(1, k): (1, k - 1, "") for k in KS}
        test(f"g_{j} pushes corridor {j} right and corridor 1 left, nothing else", changed(g, runs) == want and no_z(g))
        for x in runs:
            f = runs[x].get(j)
            if f:
                w = x + g + x + inv(g)
                test(f"{x} g_{j} {x} g_{j}^-1 runs {f} in the room ({j},0) and does nothing else", changed(w, runs) == {(j, 0): (j, 0, f)} and no_z(w))
    everywhere = {"a": "ata", "b": "btb", "t": "t"}
    for s, w in everywhere.items():
        test(f"{w} has square 1 and runs {s} in all rooms (3,k), k >= 0", not changed(w + w, runs) and no_z(w) and all(run(w, 3, k, runs) == (3, k, s) for k in KS if k >= 0))
print("two programs, ab and t")
B = {"a": inv(v) + "t" + v, "b": v + "t" + inv(v)}
for s, w in B.items():
    test(f"{'v^-1 t v' if s == 'a' else 'v t v^-1'} runs {s} in all rooms (3,k), k >= 0", no_z(w) and all(run(w, 3, k, THREE) == (3, k, s) for k in KS if k >= 0))
test("a_* b_* sends (8,k) to (8,k+1)", all(run("atabtb", 8, k, THREE) == (8, k + 1, "") for k in KS))
print("ALL RIGHT" if good else "SOMETHING FAILS")
sys.exit(0 if good else 1)

"""Test of the two formulas with six programs: z, a, a' (= A), f, f' (= F), h in six corridors. python3, no packages.
A room is (i, k), i = 1..6, k >= 1. A word is applied from the right and evaluated on a room: the new room, the word that is
run inside it (shortened by ss = 1 only), and how often the check z occurs in the word itself (z is central)."""
import sys
SW = {"a": {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5}, "A": {2: 3, 3: 2, 4: 5, 5: 4}}
RUN = {1: "z", 2: "a", 3: "A", 4: "f", 5: "F", 6: "h"}
def step(x, i, k):
    if x in SW: return SW[x].get(i, i), k, ""
    if x == "f" and i == 1: return 1, k + 1 if k % 2 else k - 1, ""
    if x == "F" and i == 1: return 1, 1 if k == 1 else k + 1 if k % 2 == 0 else k - 1, ""
    if x == "h" and k % 2 == 0: return i, k, RUN[i]
    return i, k, ""
def run(w, i, k):
    inside = []
    for x in reversed(w):
        i, k, s = step(x, i, k)
        if s and inside and inside[-1] == s: inside.pop()
        elif s: inside.append(s)
    return i, k, "".join(inside)
ROOMS = [(i, k) for i in range(1, 7) for k in range(1, 41)]
def changed(w): return {r: run(w, *r) for r in ROOMS if run(w, *r) != (*r, "")}
good, longest = True, 0
def test(name, ok):
    global good
    good = good and bool(ok); print("ok  " if ok else "FAIL", name)
test("every letter has square 1", all(not changed(x + x) for x in "zaAfFh"))
test("ff' is a step to the right: 5->3->1->2->4->6", [run("fF", 1, k)[1] for k in (5, 3, 1, 2, 4)] == [3, 1, 2, 4, 6])
w = ""
for i in range(1, 7):
    if i > 1: w += "a" if i % 2 == 0 else "A"
    s, u = RUN[i], w + "h" + w[::-1]
    alls, one = u + "f" + u + "f", u + "fF" + u + "Ff"
    longest = max(longest, len(alls))
    test(f"corridor {i}, w = {w or '1'}: all rooms, {s}, {len(alls)} letters", changed(alls) == {(1, k): (1, k, s) for k in range(1, 41)})
    test(f"corridor {i}: room 2 alone, {s}", changed(one) == {(1, 2): (1, 2, s)})
    test(f"corridor {i}: room 1 alone, {s}", changed("Ff" + one + "fF") == {(1, 1): (1, 1, s)})
K = (longest ** 2 + 1) * 6
print("longest", longest, " K", K, " 12K", 12 * K, " 36K/eta", 36 * K * 1e10)
print("ALL RIGHT" if good else "SOMETHING FAILS"); sys.exit(0 if good else 1)

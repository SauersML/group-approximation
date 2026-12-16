"""Six programs that also give "s in every room 1, 2, 3, ...". python3, no packages; signs included.
Rooms are plain numbers k = 8(m-1)+j: place m of corridor j. A program is known by what it does to each address:
where the lamp goes, and whether it is counted there. An address is a tuple of rooms, followed by room 8 for ever."""
import random
import sys
import time

random.seed(168)
T0 = time.time()
END = 8
pair = lambda k: ((k - 1) % 8 + 1, (k - 1) // 8 + 1)
room = lambda j, m: 8 * (m - 1) + j
RUNS = {1: "z", 2: "a", 3: "A", 4: "f", 5: "F", 6: "h"}
SWAP = {"a": {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5}, "A": {2: 3, 3: 2, 4: 5, 5: 4, 6: 7, 7: 6}, "f": {1: 8, 8: 1}}


def norm(t):
    n = len(t)
    while n and t[n - 1] == END:
        n -= 1
    return t[:n]


def one(s, t):
    if s == "z":
        return t, 1
    if s == "h":
        i = 0
        while i < len(t) and pair(t[i])[0] == 6:
            i += 1
        j = pair(t[i])[0] if i < len(t) else 8
        if j > 6:
            return t, 0
        q, c = one(RUNS[j], t[i + 1:])
        return norm(t[:i + 1] + q), c
    j, m = pair(t[0] if t else END)
    if s == "F":
        if j == 1:
            j, m = 8, m + 1
        elif j == 8 and m > 1:
            j, m = 1, m - 1
    else:
        j = SWAP[s].get(j, j)
    return norm((room(j, m),) + t[1:]), 0


def word(w, t):
    c = 0
    for s in reversed(w):
        t, e = one(s, t)
        c ^= e
    return t, c


def inside(w, rooms, t):
    """w run in each room k with rooms(k), nothing elsewhere"""
    k = t[0] if t else END
    if not rooms(k):
        return t, 0
    q, c = word(w, t[1:])
    return norm((k,) + q), c


T = {norm((k,)) for k in range(1, 33)} | {norm((k, l)) for k in range(1, 25) for l in range(1, 17)}
while len(T) < 1300:
    T.add(norm(tuple(random.choice((6, 14, 1, 8, random.randint(1, 40))) for _ in range(random.randint(3, 9)))))
T = sorted(T)
good = True


def say(what, yes):
    global good
    good = good and yes
    print("ok  " if yes else "FAIL", what, flush=True)


inv = lambda w: w[::-1]
same = lambda v, w: all(word(v, t) == word(w, t) for t in T)
runs = lambda v, w, rooms: all(word(v, t) == inside(w, rooms, t) for t in T)
g = {j: ("aA" * 4)[:j - 1] for j in range(1, 8)}
W, V, C = "fF", "Ff", "aAf"
say("each of the six undoes itself", all(same(s + s, "") for s in "zaAfFh"))
say("g_j: corridor j -> 1, place kept, corridor 8 stays", all(
    word(g[j], (room(j, m),)) == ((room(1, m),), 0) and word(g[j], (room(8, m), 1)) == ((room(8, m), 1), 0) for j in g for m in range(1, 6)))
say("W_k as in the text: 1t -> kt, not counted", all(
    word((inv(g[j]) if j < 8 else "f") + W * (m - 1), norm((1,) + t)) == (norm((room(j, m),) + t), 0)
    for j in range(1, 9) for m in (1, 2, 3, 4) for t in T[::60]))
circle = [8]
while len(circle) < 9:
    circle.append(pair(word(C, (room(circle[-1], 3),))[0][0])[0])
print("     the circle of a a' f:", circle)
say("(a a' f)^8 = 1, and it is one circle of eight", same(C * 8, "") and sorted(circle[:8]) == list(range(1, 9)))
power = {circle[(circle.index(1) + e) % 8]: e for e in range(8)}
say("W_k = (a a' f)^e W^(m-1) for all eight corridors", all(
    word(C * power[j] + W * (m - 1), norm((1,) + t)) == (norm((room(j, m),) + t), 0)
    for j in range(1, 9) for m in (1, 2, 3, 4) for t in T[::60]))
la = lb = 0
for i in sorted(RUNS):
    s = RUNS[i]
    u = g[i] + "h" + inv(g[i])
    say("%s: u runs it in corridor 1, nothing in corridor 8, u^2 = 1" % s, same(u + u, "") and all(
        word(u, t) == inside(s, lambda k: k % 8 == 1, t) for t in T if pair(t[0] if t else END)[0] in (1, 8)))
    say("%s_1 = u W u W^-1" % s, runs(u + W + u + V, s, lambda k: k == 1))
    r = u + "f" + u + "f"
    say("%s: r = u f u f runs it in corridors 1 and 8 only" % s, runs(r, s, lambda k: k % 8 in (0, 1)))
    say("%s: r_j runs it in corridors j and 8 only" % s, all(runs(inv(g[j]) + r + g[j], s, lambda k: k % 8 in (0, j)) for j in (2, 5, 7)))
    long = "".join(inv(g[j]) + r + g[j] for j in range(1, 8))
    short = (r + C + C) * 4
    say("%s_oo = r_1 ... r_7 runs it in every room" % s, runs(long, s, lambda k: True))
    say("%s_oo = (r (a a' f)^2)^4 runs it in every room" % s, runs(short, s, lambda k: True))
    la, lb = max(la, len(long)), max(lb, len(short))
for name, l in (("r_1 ... r_7", la), ("(r (a a' f)^2)^4", lb)):
    K = (l * l + 1) * 6
    print(name, " l", l, " K", K, " 12K", 12 * K, " 36K/eta %.2g" % (36e10 * K))
print("ALL RIGHT" if good else "SOMETHING FAILS", "%.1f s" % (time.time() - T0), len(T), "addresses")
sys.exit(0 if good else 1)

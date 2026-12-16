"""1. The game on subsets C of Z that differ from N = {0, 1, ...} in finitely many places (proof for topological full groups).
   Mistake: a permutation s of Z with bounded steps. Answer: any permutation of a window, chosen from C alone.
   Rule: sites that are in every s C go right, sites that are in none go left, the mixed ones are sorted by their pattern.
2. Grigorchuk's group: does a g of length r ever have an answer inside the ball of radius r?
"""
import os
import random
import runpy
import time


def a(i):
    return i + 1 if i % 2 == 0 else i - 1


def x(i):
    return i - 1 if i % 2 == 0 else i + 1


def three(i):
    return i + (1, 1, -2)[i % 3]


def answer(C, S, M):
    """C is given by its members in [-M, M). Returns the permutation u of the window and the number of mixed sites."""
    sets = [{s(i) for i in range(-M - 9, M + 9) if (i in C or i >= M)} for s in S]
    pat = {i: tuple(i in D for D in sets) for i in range(-M, M)}
    order = sorted(range(-M, M), key=lambda i: (all(pat[i]), any(pat[i]), pat[i]))
    u = {i: k - M for k, i in enumerate(order)}
    mixed = sum(1 for p in pat.values() if any(p) and not all(p))
    return u, sets, mixed


def play(S, steps, M, greedy):
    C, worst, far = set(range(M)), 0, 0
    for _ in range(steps):
        u, sets, mixed = answer(C, S, M)
        new = [{u[i] for i in D if i in u} for D in sets]
        for D in new:
            off = [i for i in range(-M, M) if (i in D) != (i >= 0)]
            far = max([far] + [abs(i) + 1 for i in off])
        worst = max(worst, mixed)
        C = max(new, key=lambda D: answer(D, S, M)[2]) if greedy else random.choice(new)
    return worst, far


random.seed(1)
one = (lambda i: i)
for name, S in (("a, x", [one, a, x]), ("a, x, ax, xa", [one, a, x, lambda i: a(x(i)), lambda i: x(a(i))]),
                ("a, x, a 3-cycle", [one, a, x, three])):
    for greedy in (False, True):
        w, far = play(S, 60 if greedy else 300, 60, greedy)
        print(f"mistakes {name}, {'worst' if greedy else 'random'} choice: at most {w} mixed sites, C = N outside [-{far}, {far}]", flush=True)

m = runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), "late_shelter.py"), run_name="tools")
one, S, mul, inv = m["grigorchuk"]()
t, B, last = time.time(), {one}, [one]
for r in range(1, 17):
    new = {mul(g, s) for g in last for s in S} - B
    B |= new
    last, good = list(new), 0
    for g in last:
        c = [mul(mul(g, s), inv(g)) for s in S]
        good += any(all(mul(k, f) in B for k in c) for f in B)
    print(f"Grigorchuk, length {r}: {len(last)} elements, {good} with an answer inside the ball of {len(B)}, {time.time() - t:.1f} s", flush=True)
    if time.time() - t > 4:
        break

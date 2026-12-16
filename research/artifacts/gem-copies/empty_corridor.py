"""Six, five and four programs with an empty corridor, all tested in one way, signs included. python3, no packages.
A program is known if we know, for each address, where its lamp goes and whether the lamp is counted there.
So two words are the same program (signs included) if they agree on all addresses. Words act from the right.
An address is a tuple of rooms (corridor, number); after it comes the empty corridor's room 1 for ever."""
import itertools
import random
import sys

random.seed(1216)


class Plan:
    def __init__(self, name, empty, corridors, swaps, shifted, counts, runs, z, W):
        self.name, self.empty, self.cor = name, empty, corridors
        self.swaps, self.shifted, self.counts, self.runs = swaps, shifted, counts, runs
        self.z, self.W, self.tail = z, W, (empty, 1)

    def norm(self, t):
        t = list(t)
        while t and t[-1] == self.tail:
            t.pop()
        return tuple(t)

    def one(self, s, t):
        if s == "h":
            i, skipped = 0, []
            while i < len(t) and self.runs.get(t[i][0]) == "h":
                i += 1
            if i == len(t) or t[i][0] == self.empty:
                return t, 0
            q, c = self.one(self.runs[t[i][0]], t[i + 1:])
            return self.norm(t[:i + 1] + q), c
        c = 1 if s in self.counts else 0
        (j, m), r = (t[0], t[1:]) if t else (self.tail, ())
        for u, v in self.swaps.get(s, ()):
            if (u, v) in self.shifted.get(s, ()):        # room k of u <-> room k+1 of v
                if j == u:
                    return self.norm(((v, m + 1),) + r), c
                if j == v:
                    return (t, c) if m == 1 else (self.norm(((u, m - 1),) + r), c)
            elif j == u:
                return self.norm(((v, m),) + r), c
            elif j == v:
                return self.norm(((u, m),) + r), c
        return self.norm(((j, m),) + r), c

    def word(self, w, t):
        c = 0
        for s in reversed(w):
            t, e = self.one(s, t)
            c ^= e
        return t, c

    def copy(self, w, k, t):
        """the true copy of the word w in room k of corridor 1"""
        if t and t[0] == (1, k):
            q, c = self.word(w, t[1:])
            return self.norm((t[0],) + q), c
        return t, 0

    def addresses(self):
        rooms = [(j, m) for j in self.cor for m in (1, 2, 3)]
        out = {self.norm(t) for d in (1, 2) for t in itertools.product(rooms, repeat=d)}
        deep = [j for j in self.cor if self.runs.get(j) == "h"][0]
        for _ in range(4000):
            n = random.randint(3, 12)
            out.add(self.norm([(random.choice(list(self.cor) + [deep, deep, 1]), random.randint(1, 4)) for _ in range(n)]))
        return sorted(out)

    def carriers(self, moves):
        """shortest words in the unshifted swaps that carry corridor i to corridor 1"""
        best, todo = {1: ""}, [1]
        while todo:
            i = todo.pop(0)
            for s in moves:
                for u, v in self.swaps[s]:
                    j = v if i == u else u if i == v else None
                    if j is not None and j != self.empty and j not in best:
                        best[j] = best[i] + s
                        todo.append(j)
        return best

    def test(self, moves):
        T = self.addresses()
        same = lambda v, w: all(self.word(v, t) == self.word(w, t) for t in T)
        ok = True

        def say(what, yes):
            nonlocal ok
            ok = ok and yes
            print("  ok  " if yes else "  FAIL", what)

        print(self.name, "-", len(T), "addresses")
        S = [self.runs[j] for j in sorted(self.runs)]
        say("each program undoes itself", all(same(s + s, "") for s in S))
        true_z = all(self.word(self.z, t) == (t, 1) for t in T)
        say("z = %s moves nothing and counts every lamp" % self.z, true_z)
        W, V = self.W, self.W[::-1]
        say("W carries room k to room k+1, no sign; it moves only corridor 1 and the empty one",
            all(self.word(W, ((1, k), (2, 2))) == (((1, k + 1), (2, 2)), 0) for k in range(1, 9))
            and all(self.word(W, t)[0] == t for t in T if t and t[0][0] not in (1, self.empty))
            and all(self.word(W, t)[1] == 0 for t in T))
        w = self.carriers(moves)
        ell, one = 0, {}
        for i in sorted(self.runs):
            s = self.runs[i]
            u = w[i] + "h" + w[i][::-1]
            ell = max(ell, len(u))
            say("%s_oo = %s runs %s in every room of corridor 1, square 1" % (s, u, s), same(u + u, "") and all(
                self.word(u, t) == self.copy(s, t[0][1], t) for t in T if t and t[0][0] == 1))
            # what u runs in the empty corridor: the program of the corridor that w carries there
            e = self.word(w[i][::-1], ((self.empty, 2),))[0][0][0]
            r = self.runs.get(e, "")
            one[s] = u + W + u + V + (one[r] if r else "")
            say("%s_1 = u W u W^-1%s" % (s, " " + r + "_1" if r else ""), all(self.word(one[s], t) == self.copy(s, 1, t) for t in T))
            some = T[::7]
            for k in (1, 2, 3):
                sk = W * (k - 1) + one[s] + V * (k - 1)
                g = u + sk
                fine = all(self.word(sk, t) == self.copy(s, k, t) for t in some)
                fine = fine and all(self.word(g + g, t) == (t, 0) for t in some)
                fine = fine and all(self.word(g, t) == (t, 0) for t in some if t and t[0] == (1, k))
                if not fine:
                    say("room %d: copy, and s_oo s_k does nothing there" % k, False)
        K = (ell ** 2 + 1) * len(S)
        print("  programs", len(S), " corridors", len(self.cor), " l", ell, " K", K, " 12K", 12 * K)
        return ok


six = Plan("SIX programs, seven corridors", 7, range(1, 8),
           {"a": [(1, 2), (3, 4), (5, 6)], "A": [(2, 3), (4, 5)], "f": [(1, 7)], "F": [(1, 7)]},
           {"F": [(1, 7)]}, "z", {1: "z", 2: "a", 3: "A", 4: "f", 5: "F", 6: "h"}, "z", "fF")
five = Plan("FIVE programs, six corridors", 0, range(0, 6),
            {"a": [(1, 2), (3, 4)], "b": [(1, 0), (2, 3), (4, 5)], "B": [(1, 0), (2, 3), (4, 5)]},
            {"B": [(1, 0)]}, "z", {1: "z", 2: "a", 3: "b", 4: "B", 5: "h"}, "z", "bB")
four = Plan("FOUR programs, five corridors", 0, range(0, 5),
            {"a": [(1, 2), (3, 4)], "b": [(1, 0), (2, 3)], "B": [(1, 0), (2, 3)]},
            {"B": [(1, 0)]}, "a", {1: "a", 2: "b", 3: "B", 4: "h"}, "ab" * 5, "bB")
good = [six.test("aA"), five.test("ab"), four.test("ab")]
print("ALL RIGHT" if all(good) else "SOMETHING FAILS")
sys.exit(0 if all(good) else 1)

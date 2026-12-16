"""Count the solutions of w(a, b) = 1 in Sym(n), n <= 5, divided by n!.

Compared with the numbers that the page word-solutions-in-symmetric-groups-have-a-gap gives.
A capital letter is the inverse. A list with two words means two equations.
Run: python3 word_solutions_in_sym_n.py"""
from itertools import permutations
from math import factorial, gcd

N = 5


def partitions(n, part_ok, largest=None):
    if n == 0:
        return 1
    top = n if largest is None else min(n, largest)
    return sum(partitions(n - k, part_ok, k) for k in range(1, top + 1) if part_ok(k))


def mul(p, q):
    return tuple(q[i] for i in p)


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def count(words, n):
    perms = list(permutations(range(n)))
    one = tuple(range(n))
    inverse = {p: inv(p) for p in perms}
    total = 0
    for a in perms:
        for b in perms:
            letter = {'a': a, 'b': b, 'A': inverse[a], 'B': inverse[b]}
            for w in words:
                p = one
                for x in w:
                    p = mul(p, letter[x])
                if p != one:
                    break
            else:
                total += 1
    assert total % factorial(n) == 0
    return total // factorial(n)


c, C = 'Bab', 'BAb'
CASES = [
    ('primitive: aab', ['aab'], lambda n: 1),
    ("Baumslag's word", [C + 'a' + c + 'AA'], lambda n: 1),
    ('ab = ba', ['abAB'], lambda n: partitions(n, lambda k: True)),
    ('aabb = 1', ['aabb'], lambda n: partitions(n, lambda k: True)),
    ('Bab = aa', ['BabAA'], lambda n: partitions(n, lambda k: gcd(k, 2) == 1)),
    ('Bab = aaa', ['BabAAA'], lambda n: partitions(n, lambda k: gcd(k, 3) == 1)),
    ('aa = 1 and ab = ba', ['aa', 'abAB'], lambda n: n // 2 + 1),
    ('aa = 1', ['aa'], None),
    ('Caca^-3, c = Bab', [C + 'a' + c + 'AAA'], None),
    ('[a,b] = a^2', ['ABabAA'], None),
]

if __name__ == '__main__':
    bad = 0
    for name, words, expected in CASES:
        found = [count(words, n) for n in range(1, N + 1)]
        line = '%-22s %s' % (name, found)
        if expected:
            want = [expected(n) for n in range(1, N + 1)]
            line += '  as expected' if want == found else '  EXPECTED %s' % want
            bad += want != found
        assert all(x <= y for x, y in zip(found, found[1:])) and found[0] >= 1
        print(line)
    print('differences:', bad)

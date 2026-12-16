"""Exotic near actions X(L; m, s) of the Heisenberg group, L = <x>.

The group: x, y, z with z central and xy = z yx.
The true action on G/<x>: points (j, n), z: n+1, y: j+1, x: (j, n) -> (j, n+j).
X(L; m, s): points (i, j, n), i = 0..m-1.  The vertical lines (i, j, *) are the
lines of z.  Far up (n >= 0) the sheet is i.  Far down (n < 0) the right half
j >= 1 of sheet i is joined with the left half j <= 0 of sheet i-1; at the step
from sheet m-1 to sheet 0 the height is moved by s.
Test 1: the number of pairs (point, relation) that fail does not grow with the
box.
Test 2: the walk  right, up, left, down  around the bad place comes back to its
sheet only after m rounds, and then the height is moved by s.
Usage: python3 near-actions-of-the-heisenberg-group.py
"""


def model(m, s):
    def low(i, j, n):                   # names in the lower true action
        if j >= 1: return i, j, n
        return (i + 1) % m, j, n + (s if i == m - 1 else 0)

    def back(i, j, n):                  # from the lower names to the names of X
        if j >= 1: return i, j, n
        k = (i - 1) % m
        return k, j, n - (s if k == m - 1 else 0)

    true = {'x': lambda j, n: (j, n + j), 'X': lambda j, n: (j, n - j),
            'y': lambda j, n: (j + 1, n), 'Y': lambda j, n: (j - 1, n),
            'z': lambda j, n: (j, n + 1), 'Z': lambda j, n: (j, n - 1)}

    def act(g, p):
        i, j, n = p
        if n >= 0:
            return (i,) + true[g](j, n)
        i, j, n = low(i, j, n)
        return back(i, *true[g](j, n))
    return act


def word(act, w, p):
    for g in reversed(w): p = act(g, p)
    return p


REL = [('xz', 'zx'), ('yz', 'zy'), ('xy', 'zyx'), ('xX', ''), ('Xx', ''),
       ('yY', ''), ('Yy', ''), ('zZ', ''), ('Zz', '')]


def main():
    print('failures of all relations in boxes |j|, |n| <= R, R = 12, 24, 48')
    for m, s in [(1, 0), (1, 1), (1, 3), (1, -2), (2, 0), (2, 1), (3, 0), (3, -4)]:
        act = model(m, s)
        row = []
        for R in (12, 24, 48):
            bad = 0
            for i in range(m):
                for j in range(-R, R + 1):
                    for n in range(-R, R + 1):
                        for u, v in REL:
                            if word(act, u, (i, j, n)) != word(act, v, (i, j, n)):
                                bad += 1
            row.append(bad)
        k = 20
        p = q = (0, -k, -k)
        w = 'Z' * (2 * k) + 'Y' * (2 * k) + 'z' * (2 * k) + 'y' * (2 * k)   # read from the right
        path = []
        for _ in range(m):
            q = word(act, w, q); path.append((q[0], q[1] - p[1], q[2] - p[2]))
        print('m=%d s=%2d failures %s; after each round (sheet, dj, dn): %s'
              % (m, s, row, path))
        assert row[0] == row[1] == row[2]
        assert path[-1] == (0, 0, s)
        assert all(t[0] != 0 for t in path[:-1])


if __name__ == '__main__':
    main()

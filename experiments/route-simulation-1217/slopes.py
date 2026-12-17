# Tables from the output of routes.cpp (plain or .gz; standard library only)
#   python3 slopes.py main FILE...      r = 16, 32, ..., 16384: values, local slopes between r and 4r, sideways steps
#   python3 slopes.py control FILE...   the range of Phys. Rev. E 100, 032315: one pure power over all distances
#                                       (the control and the box of 2019 are evaluated in two separate calls)
import gzip, math, random, sys
if len(sys.argv) < 3 or sys.argv[1] not in ('main', 'control'):
    sys.exit(__doc__ or 'slopes.py main|control FILE...')
data, step, line, wide = {}, {}, {}, {}
for f in sys.argv[2:]:
    with (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)) as h:
        for l in h:
            w = l.split()
            if w and w[0] == 'line':
                line.setdefault(w[3], {}).setdefault(int(w[1]), {})[int(w[2])] = [float(z) for z in w[4:]]
            elif w and w[0] == 'wide':
                k = wide.setdefault((w[3], int(w[1])), [0, 0, 0, 0.0])
                k[0] += 1; k[1] += w[6] == '1'; k[2] += float(w[5]) - float(w[4]) > 1e-7; k[3] = max(k[3], float(w[5]) - float(w[4]))
            elif w and w[0] == 'step':
                step.setdefault(w[3], {}).setdefault(int(w[1]), {})[int(w[2])] = [float(z) for z in w[4:]]
            elif len(w) == 8:
                d = data.setdefault(w[2], {}).setdefault(int(w[0]), {})
                if int(w[1]) in d and d[int(w[1])][0] != float(w[3]):
                    sys.exit('two different results for run %s at r = %s' % (w[1], w[0]))
                d[int(w[1])] = tuple(float(z) for z in w[3:7])
def moments(v):
    n = len(v); m = sum(v) / n
    c = [sum((x - m) ** k for x in v) / n for k in (2, 3, 4)]
    return n, m, math.sqrt(c[0] * n / (n - 1)), c[1] / c[0] ** 1.5, c[2] / c[0] ** 2
def fit(rs, ys):  # least squares without weights for a r^b
    def err(b):
        p = [r ** b for r in rs]
        a = sum(x * y for x, y in zip(p, ys)) / sum(x * x for x in p)
        return sum((a * x - y) ** 2 for x, y in zip(p, ys))
    lo, hi = 0.0, 1.5
    for _ in range(60):
        s, t = lo + (hi - lo) * .382, lo + (hi - lo) * .618
        if err(s) < err(t): hi = t
        else: lo = s
    return (lo + hi) / 2
def table(net, show):
    S, eS, D, eD = {}, {}, {}, {}
    if show:
        print('%6s %7s %10s %9s %8s %7s %6s %7s %9s %8s %8s' % ('r', 'runs', 'mean/r', 'sd', '+-', 'skew', '+-', 'kurt', 'stray', '+-', 'clear'))
    for r in sorted(data[net]):
        v = list(data[net][r].values())
        n, m, sd, sk, ku = moments([x[0] for x in v])
        _, dm, dsd, _, _ = moments([x[1] for x in v])
        S[r], eS[r], D[r], eD[r] = sd, sd * math.sqrt((ku - 1) / (4 * n)), dm, dsd / math.sqrt(n)
        if show:
            print('%6d %7d %10.6f %9.4f %8.4f %7.3f %6.3f %7.3f %9.3f %8.3f %8.1f' % (r, n, m / r, sd, eS[r], sk, math.sqrt(6 / n), ku, dm, eD[r], min(x[3] for x in v)))
    return S, eS, D, eD
def slope(Y, e, a, b):
    return math.log(Y[b] / Y[a]) / math.log(b / a), math.hypot(e[a] / Y[a], e[b] / Y[b]) / math.log(b / a)
def steps(net):
    print('sideways steps: variance of d_b divided by b (standard error); in brackets the mean of d_b^2 divided by b')
    for r in sorted(step.get(net, {})):
        rows = [step[net][r][k] for k in sorted(step[net][r])]
        n, B = len(rows), len(rows[0])
        def var(rr, i):
            m = sum(x[i] for x in rr) / len(rr)
            return sum((x[i] - m) ** 2 for x in rr) / (len(rr) - 1)
        G = 20
        V = [var(rows, i) for i in range(B)]
        J = [[var([x for k, x in enumerate(rows) if k % G != g], i) for i in range(B)] for g in range(G)]
        def se(full, parts):
            return math.sqrt((G - 1) / G * sum((p - full) ** 2 for p in parts))
        print('%6d ' % r + '  '.join('b=%d: %.4f (%.4f) [%.4f]' % (2 ** i, V[i] / 2 ** i, se(V[i], [j[i] for j in J]) / 2 ** i, sum(x[i] ** 2 for x in rows) / n / 2 ** i) for i in range(B)))
        s = []
        for i in range(2, B - 2):  # slope between b and 4b, from b = 4 on
            f = lambda v: math.log(v[i + 2] / v[i]) / math.log(4)
            s.append('%d-%d: %.3f (%.3f)' % (2 ** i, 2 ** (i + 2), f(V), se(f(V), [f(j) for j in J])))
        if s:
            print('       slopes of the variance in b:  ' + '  '.join(s))
for (net, r), k in sorted(wide.items()):
    print('large box, %s, r = %d: %d maps, %d certain, strip changes the length in %d, by at most %.4f' % (net, r, k[0], k[1], k[2], k[3]))
for net in sorted(line):
    print('\n' + net + ', start from a line: mean of (V(y+b)-V(y))^2 divided by b (standard error over the maps)')
    for n in sorted(line[net]):
        rows = list(line[net][n].values()); N = len(rows)
        out = []
        for i in range(len(rows[0])):
            v = [x[i] / 2 ** i for x in rows]; m = sum(v) / N
            out.append('b=%d: %.4f (%.4f)' % (2 ** i, m, math.sqrt(sum((x - m) ** 2 for x in v) / (N - 1) / N) if N > 1 else 0))
        print('%6d %5d maps  ' % (n, N) + '  '.join(out))
for net in sorted(data):
    print('\n' + net)
    if sys.argv[1] == 'main':
        S, eS, D, eD = table(net, True)
        print('slope between      sd of length        mean largest distance from the segment')
        for a in sorted(S):
            for b in ([4 * a] if a != 2048 else [4 * a, 8 * a]):
                if b in S:
                    print('%6d %6d   %7.4f +- %6.4f    %7.4f +- %6.4f' % ((a, b) + slope(S, eS, a, b) + slope(D, eD, a, b)))
        print('slope between r and 2r, standard deviation: ' + '  '.join('%d: %.3f (%.3f)' % ((a,) + slope(S, eS, a, 2 * a)) for a in sorted(S) if 2 * a in S))
        M = {r: moments([x[0] for x in data[net][r].values()])[:3] for r in S}
        print('second test, 2 E D_r - E D_2r (standard error): ' + '  '.join('%d: %.3f (%.3f)' % (a, 2 * M[a][1] - M[2 * a][1],
              math.hypot(2 * M[a][2] / math.sqrt(M[a][0]), M[2 * a][2] / math.sqrt(M[2 * a][0]))) for a in sorted(S) if 2 * a in S))
        steps(net)
    else:
        S, eS, D, eD = table(net, False)
        rs = sorted(S)
        print('%d distances from %d to %d, %d to %d runs for each' % (len(rs), rs[0], rs[-1], min(len(v) for v in data[net].values()), max(len(v) for v in data[net].values())))
        for part in (rs[:len(rs) // 3], rs[len(rs) // 3:2 * len(rs) // 3], rs[2 * len(rs) // 3:]):
            v = [x for r in part for x in data[net][r].values()]
            sk = [moments([x[0] for x in data[net][r].values()])[3] for r in part]
            print('   r = %d to %d: %.1f per cent of the routes come within 2 of the border; mean skewness of the length %.3f +- %.3f'
                  % (part[0], part[-1], 100 * sum(x[3] < 2 for x in v) / len(v), sum(sk) / len(sk), math.sqrt(6 / len(v))))
        random.seed(1)
        for name, Y, e in (('sd of length', S, eS), ('mean largest distance', D, eD)):
            b = fit(rs, [Y[r] for r in rs])
            again = [fit(rs, [random.gauss(Y[r], e[r]) for r in rs]) for _ in range(200)]
            m = sum(again) / 200
            print('one pure power, %s: %.4f +- %.4f' % (name, b, math.sqrt(sum((x - m) ** 2 for x in again) / 199)))
            k = len(rs) // 2
            print('   the same for the smaller half of the distances %.4f, for the larger half %.4f' % (fit(rs[:k], [Y[r] for r in rs[:k]]), fit(rs[k:], [Y[r] for r in rs[k:]])))

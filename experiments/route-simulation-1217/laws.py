# Evaluation of the main run: which law fits, 1/3 or 2/5 for the length, 2/3 or 7/10 for the largest distance?
#   python3 laws.py FILE...             output of routes.cpp (plain or .gz; standard library only)
# Law: A r^p (1 + b r^-(1/3) + c r^-(2/3)), with b or c or both free. Fit in the logarithm over all distances r >= 256.
# Only if neither law fits there with one correction: r >= 512, and then r >= 1024. The first limit with a good fit counts.
# Error of a standard deviation: sqrt((k-1)/(4n)) with the mean kurtosis k of all distances; of a mean: relative deviation / sqrt(n).
import gzip, math, sys
def solve(M, v):
    n = len(v); A = [M[i][:] + [v[i]] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(A[k][i])); A[i], A[p] = A[p], A[i]
        for k in range(n):
            if k != i:
                f = A[k][i] / A[i][i]
                for j in range(i, n + 1): A[k][j] -= f * A[i][j]
    return [A[i][n] / A[i][i] for i in range(n)]
def fit(R, y, w, p, qs):                        # least squares by Gauss and Newton; returns chi2 and the coefficients
    factor = lambda th, r: 1 + sum(b * r ** -q for b, q in zip(th[1:], qs))
    chi = lambda th: sum(wi * (yi - th[0] - p * math.log(r) - math.log(factor(th, r))) ** 2 for r, yi, wi in zip(R, y, w))
    th = [sum(wi * (yi - p * math.log(r)) for r, yi, wi in zip(R, y, w)) / sum(w)] + [0.0] * len(qs)
    for _ in range(200):
        d = [yi - th[0] - p * math.log(r) - math.log(factor(th, r)) for r, yi in zip(R, y)]
        J = [[1.0] + [r ** -q / factor(th, r) for q in qs] for r in R]; n = len(th)
        s = solve([[sum(wi * Ji[a] * Ji[b] for wi, Ji in zip(w, J)) for b in range(n)] for a in range(n)],
                  [sum(wi * Ji[a] * di for wi, Ji, di in zip(w, J, d)) for a in range(n)])
        t, old = 1.0, chi(th)
        while t > 1e-9:
            new = [a + t * b for a, b in zip(th, s)]
            if min(factor(new, r) for r in R) > .02 and chi(new) <= old: break
            t /= 2
        else: break
        th = new
        if old - chi(th) < 1e-10: break
    return chi(th), th[1:]
def laws(R, y, w, one, two):                    # prints the table, returns the best chi2 with one correction for each of the two laws
    best = {}
    for name, p in (one, two):
        for text, qs in (('r^-(1/3)', (1 / 3,)), ('r^-(2/3)', (2 / 3,)), ('both', (1 / 3, 2 / 3))):
            c, b = fit(R, y, w, p, qs)
            print('   %-5s with %-9s chi2 %7.1f for %d degrees of freedom, coefficient(s) %s' % (name, text, c, len(R) - 1 - len(qs), ' '.join('%.2f' % z for z in b)))
            if len(qs) == 1: best[name] = min(best.get(name, 1e99), c)
    return best[one[0]], best[two[0]]
# chi2 that is exceeded with probability 0.001, for 1, 2, ... degrees of freedom
LIMIT = [10.8, 13.8, 16.3, 18.5, 20.5, 22.5, 24.3, 26.1, 27.9, 29.6]
def main():
    data = {}
    for f in sys.argv[1:]:
        with (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)) as h:
            for l in h:
                w = l.split()
                if len(w) == 8 and int(w[0]) >= 256: data.setdefault((w[2], int(w[0])), {})[int(w[1])] = (float(w[3]), float(w[4]))
    out = {}
    for net, rmin in [(net, rmin) for net in ('gabriel', 'rng') for rmin in (256, 512, 1024)]:
        R = sorted(r for k, r in data if k == net and r >= rmin)
        for i, name, one, two in ((0, 'length', ('1/3', 1 / 3), ('2/5', .4)), (1, 'distance', ('2/3', 2 / 3), ('7/10', .7))):
            N, S, K, M = [], [], [], []
            for r in R:
                v = [x[i] for x in data[net, r].values()]; n = len(v); m = math.fsum(v) / n; s2 = math.fsum((x - m) ** 2 for x in v) / (n - 1)
                N.append(n); M.append(m); S.append(math.sqrt(s2)); K.append(math.fsum((x - m) ** 4 for x in v) / n / s2 ** 2)
            k = sum(K) / len(K)
            y = [math.log(z) for z in (S if i == 0 else M)]
            w = [4 * n / (k - 1) for n in N] if i == 0 else [n * (m / s) ** 2 for n, m, s in zip(N, M, S)]
            print('\n%s, %s: r = %s; maps %s' % (net, name, ' '.join(map(str, R)), ' '.join(map(str, N))))
            for a, b in ((R[-4], R[-1]),) if len(R) > 3 else ():
                u, v = R.index(a), R.index(b)
                print('   slope between %d and %d: %.4f +- %.4f' % (a, b, (y[v] - y[u]) / math.log(b / a), math.sqrt(1 / w[u] + 1 / w[v]) / math.log(b / a)))
            c1, c2 = laws(R, y, w, one, two)
            k = len(R) - 2; ok = LIMIT[k - 1] if k <= 10 else k + 3.1 * math.sqrt(2 * k) + 6
            case = 'undecided: neither law fits with one correction' if min(c1, c2) > ok else \
                   'for %s, against %s' % (one[0], two[0]) if c2 - c1 >= 9 else 'for %s, against %s' % (two[0], one[0]) if c1 - c2 >= 9 else 'undecided'
            print('   chi2(%s) - chi2(%s) = %+.1f, limit for a good fit %.1f: %s' % (two[0], one[0], c2 - c1, ok, case))
            if (net, name) not in out or out[net, name].startswith('undecided: neither'): out[net, name] = case
    L = [out['gabriel', 'length'], out['rng', 'length']]
    print('\noutcome (see README.md): ' + ('I' if all(z.startswith('for 1/3') for z in L) else 'II' if any(z.startswith('for 2/5') for z in L) else 'III'))
if __name__ == '__main__': main()

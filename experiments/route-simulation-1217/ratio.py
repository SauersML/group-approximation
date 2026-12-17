# Evaluation of the second test: python3 ratio.py FILE...   (output of ratio.sh; standard library only)
# E(b,n) = mean of (V(y+b)-V(y))^2, G(b,n) = (E(b,n) - E(b/2,n)) / (b/2): a part of E that does not depend on b cancels.
# As 8^(2/3) = 4, the pairs (b,n) and (4b,8n) have the same b/n^(2/3).
import gzip, math, sys
data = {}
for f in sys.argv[1:]:
    with gzip.open(f, 'rt') as h:
        for l in h:
            w = l.split()
            assert w[0] == 'line' and int(w[2]) >= 100000
            data.setdefault((w[3], int(w[1])), {})[int(w[2])] = [float(z) for z in w[4:]]
def G(net, n, b):
    i = int(math.log2(b)); v = [(x[i] - x[i - 1]) / (b / 2) for x in data[net, n].values()]; m = sum(v) / len(v)
    return m, math.sqrt(sum((x - m) ** 2 for x in v) / (len(v) - 1) / len(v)), len(v)
last = {}
for net in ('gabriel', 'rng'):
    for n, bs in ((512, (16, 32)), (1024, (16, 32)), (2048, (32, 64))):
        for b in bs:
            q, e, k = G(net, n, b); q8, e8, k8 = G(net, 8 * n, 4 * b)
            R = q8 / q; s = R * math.hypot(e / q, e8 / q8)
            print('%-7s n = %4d -> %5d (%d and %d maps), b/n^(2/3) = %.2f:  %.4f (%.4f) -> %.4f (%.4f)   R = %.3f +- %.3f   (R-1)/se = %+.1f   (R-1.219)/se = %+.1f'
                  % (net, n, 8 * n, k, k8, b / n ** (2 / 3), q, e, q8, e8, R, s, (R - 1) / s, (R - 4 ** (1 / 7)) / s))
            if n == 2048: last.setdefault(net, []).append(((R - 1) / s, (R - 4 ** (1 / 7)) / s))
grows = any(min(x[0] for x in v) > 3 for v in last.values())
excluded = max(x[1] for v in last.values() for x in v) < -3
high = max(x[0] for v in last.values() for x in v) > 2
print('largest pair: R above 1 by more than three standard errors at both ratios of a network: %s;  1.219 excluded at all four ratios: %s;  some R above 1 by more than two: %s' % (grows, excluded, high))
print('outcome (see README.md):', 'C' if grows and not excluded else 'B' if grows else 'A' if excluded and not high else 'D')

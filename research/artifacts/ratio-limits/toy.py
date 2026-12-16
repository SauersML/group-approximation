"""Toy curve for the picture. The free product formulas are exact, the return
probabilities of the two factors are INVENTED (nonnegative, summable, mixtures of
rates), not those of a real group:
   g_A(y) = 1 + kap * sum_j w_j phi(r_j y),  phi(y) = (1-y)^b - 1 + b y,  1 < b < 2.
Solve the functional equations on a circle |z| = r, read off coefficients by FFT."""
import cmath, math, json, os
b, kap, al = 1.2, 0.05, 0.5
rA = [0.5000, 0.9400, 1.0000]
rB = [0.7000, 0.9930]
e = math.exp(-2.3)
wA = [1.0, e, e ** 3]
wB = [1.0, e ** 2]
def phi(y):
    return (1 - y) ** b - 1 + b * y
def g(rs, ws, y):
    return 1 + kap * sum(w * phi(r * y) for r, w in zip(rs, ws))
def th(rs, ws):
    R = 1 / max(rs)
    return R * g(rs, ws, R)
tA, tB = th(rA, wA) / al, th(rB, wB) / (1 - al)
t = min(tA, tB)
def inv(rs, ws, target):
    lo, hi = 0.0, 1 / max(rs)
    for _ in range(200):
        m = (lo + hi) / 2
        if m * g(rs, ws, m) < target:
            lo = m
        else:
            hi = m
    return lo
G = g(rA, wA, inv(rA, wA, al * t)) + g(rB, wB, inv(rB, wB, (1 - al) * t)) - 1
R = t / G
print("theta/alpha:", tA, tB, "R", R, "G", G)
M = 1 << 14
rad = R * math.exp(-6.0 / M)
gv, kv = [0j] * M, [0j] * M
for i in range(M // 2 + 1):
    z = rad * cmath.exp(2j * math.pi * i / M)
    pa = pb = gg = 1 + 0j
    for _ in range(16):
        za, zb = al * z * gg / pa, (1 - al) * z * gg / pb
        pa, pb = g(rA, wA, za), g(rB, wB, zb)
        gg = pa + pb - 1
    gv[i], kv[i] = gg, gg / pa
    if 0 < i < M // 2:
        gv[M - i], kv[M - i] = gv[i].conjugate(), kv[i].conjugate()
def fft(x):
    n = len(x)
    x = x[:]
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            x[i], x[j] = x[j], x[i]
    L = 2
    while L <= n:
        w = [cmath.exp(-2j * math.pi * k / L) for k in range(L // 2)]
        h = L // 2
        for s in range(0, n, L):
            for k in range(h):
                u, v = x[s + k], x[s + k + h] * w[k]
                x[s + k], x[s + k + h] = u + v, u - v
        L *= 2
    return x
cg = [c.real / M for c in fft(gv)]
ck = [c.real / M for c in fft(kv)]
out = []
n = 2.0
while n < M / 3:
    k = int(round(n))
    if not out or out[-1][0] != k:
        out.append((k, 1 - ck[k] / cg[k], cg[k]))
    n *= 1.07
D = os.path.dirname(os.path.abspath(__file__))
json.dump(out, open(D + "/toy.json", "w"))
for o in out[::4]:
    print(o[0], round(o[1], 3), "%.2e" % o[2])

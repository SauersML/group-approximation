"""Certified tables for one Brownian path in a wedge (python-flint, ball arithmetic).
    python3 tables.py A out.bin        opening = A/1000 degrees, A an integer, 5000 <= A <= 360000
Start at radius 1 at gap g (angle to the nearer wall / opening).  T lifetime, B = log r at the exit, times u = exp(k/100).
    S = P(T > u),  M = E[B; T > u],  Q = E[B^2; T > u].
Every number written differs from the true one by less than 1e-8 (checked at the end; the program stops otherwise).

Series (u not small), nu = k pi/alpha, k odd, z = 1/(2u):
    S = sum (4/(k pi)) sin(k pi g) R0,   M the same with R1,   Q with R2 + 2 alpha^2/(k pi)^2 R0,
    Rj = sum_n t_n w_j,  t_n = Gamma(nu/2+1+n)/Gamma(nu+1+n) z^(n+nu/2) e^(-z)/n!,  w_0 = 1, w_1 = (psi - log z)/2, w_2 = w_1^2 + psi'/4  (psi, psi' at nu/2+1+n).
 Rest over n: t_n/t_(n-1) falls in n, and so does t_(n-1)/t_n when n falls; |w_1| changes by at most j/2 + 1/2 over j steps upwards.
 Rest over k: Rj comes from E[(log r_u)^j exp(-nu^2 A/2)], A = int_0^u ds/r^2 >= u/max r^2, so R0 <= exp(-nu^2 u/(2 p^2)) + 4 exp(-(p-1)^2/(4u)) for every p > 1.
   With p(p-1) = sqrt(2) nu u both exponents are x = (p-1)^2/(4u), and x/nu = (p-1)/(2 sqrt(2) p) grows with nu.  R2 <= sqrt(R0 E log^4 r_u), |R1| <= sqrt(R0 R2).
Small times u <= min(D^2/200, 1/2200), D = sin(alpha/2) (1 if alpha >= pi): the wall as a line, exit point s + W with s = cos(theta), d = sin(theta), W normal with variance T.
 log|1+w| = w - w^2/2 + w^3/3 - w^4/4 + w^5/5 -+ w^6/3 and log^2(1+w) = w^2 - w^3 + 11/12 w^4 - 5/6 w^5 -+ 1.53 w^6 for |w| <= 1/2; everything else (|w| > 1/2, other walls) is below 1e-10."""
import struct
import sys
from math import ceil, floor

import numpy as np
from flint import arb, ctx

ctx.prec = 80
A = int(sys.argv[1]); OUT = sys.argv[2]
assert 5000 <= A <= 360000
PI = arb.pi(); AL = PI * A / 180000; AF = A / 180000 * 3.141592653589793
EG = 2e-4; H = 100; BOUND = 1e-8


def lo(x): return float(x.mid()) - float(x.rad()) * 1.001 - abs(float(x.mid())) * 1e-15
def hi(x): return float(x.mid()) + float(x.rad()) * 1.001 + abs(float(x.mid())) * 1e-15


# ---- grids (the gaps are the doubles written into the file)
from math import exp, log, sin, sqrt, pi
LOW = 32 * ceil(log(.16 / EG) * 64 / 32); UP = 128
GAPS = [.16 * exp(-i / 64) for i in range(LOW, 0, -1)] + [.16 + .34 * i / UP for i in range(UP + 1)]
GAPS[-1] = .5
assert GAPS[0] <= EG
K0 = floor(H * log(sin(EG * AF / 1.12) ** 2 / 70)); K1 = ceil(H * max(9.3, 26 * AF * 1.12 / pi + 6.3))      # room for ranges of openings up to a ratio of 1.12
D = AF < pi and sin(AF / 2) or 1.0
US = min(D * D / 200.5, 1 / 2201)

S = np.zeros((len(GAPS), K1 - K0 + 1)); M = S.copy(); Q = S.copy(); worst = 0.0


def note(e):
    global worst
    if not e < BOUND: raise SystemExit("error bound %r too large" % e)
    worst = max(worst, e)


# ---- small times
GEO = []
for g in GAPS:
    th = arb(g) * AL; q = th * (AL - th)
    if g * AF < 0.927: d = th.sin(); s = th.cos(); GEO.append((q, d, s, s.log()))        # d <= .8
    else: GEO.append((q, None, None, None))


def small(k):
    u = (arb(k) / H).exp(); r = u.sqrt()
    for i, (q, d, s, L) in enumerate(GEO):
        if d is None: vals = (arb(1), arb(0), q); extra = 1e-10
        else:
            y2 = d * d / (2 * u)
            if lo(y2) > 60: vals = (arb(1), arb(0), q); extra = 1e-10       # erfc(sqrt 60) < 1e-27
            else:
                e = (-y2).exp() / (2 * PI).sqrt() * d; F = y2.sqrt().erfc()
                E1 = 2 * r * e - d * d * F; E2 = (u * r * e - d * d / 2 * E1) * 2 / 3; E3 = (u * u * r * e - d * d / 2 * E2) * 2 / 5
                a1 = -E1 / (2 * s ** 2) - 3 * E2 / (4 * s ** 4); a2 = E1 / s ** 2 + 11 * E2 / (4 * s ** 4); rest = max(0.0, hi(E3 / s ** 6))
                vals = (1 - F, -(L * F + a1), q - (L * L * F + 2 * L * a1 + a2)); extra = 29 * rest + 1e-10
        for T, v in zip((S, M, Q), vals):
            T[i, k - K0] = float(v.mid()); note(float(v.rad()) * 1.001 + extra + 1e-15)


# ---- series
def radial(nu, z, lz):
    """R0, R1, R2 as balls that contain the true values"""
    p1 = nu / 2 + 1; b = nu + 1; zf = float(z.mid()); nf = float(nu.mid()); B = nf + 2 - zf
    n0 = int(max(0.0, (-B + sqrt(max(0.0, B * B - 4 * (nf + 1 - (nf / 2 + 1) * zf)))) / 2))
    t0 = ((p1 + n0).lgamma() - (b + n0).lgamma() - arb(n0 + 1).lgamma() + (nu / 2 + n0) * lz - z).exp()
    P0 = (p1 + n0).digamma(); Q0 = trigamma(p1 + n0)
    R0 = arb(0); R1 = arb(0); R2 = arb(0); half = arb(0.5); quarter = arb(0.25); cut = 1e-22
    t, P, q, n = t0, P0, Q0, n0
    while True:                                                             # upwards
        w = (P - lz) * half; R0 += t; tw = t * w; R1 += tw; R2 += tw * w + t * q * quarter
        c = p1 + n; ratio = c * z / ((b + n) * (n + 1)); P = P + 1 / c; q = q - 1 / (c * c); t = t * ratio; n += 1
        if (n - n0) % 8 == 0:
            rho = hi(ratio); tt = hi(t)
            if rho < .97 and tt < cut * (1 - rho) ** 3:
                W = abs(hi(w)) + abs(lo(w)) + 2; tail = tt * (W + 1) ** 2 * (1 + rho) / (1 - rho) ** 3; break
    up = tail; t, P, q, n = t0, P0, Q0, n0; tail = 0.0
    while n > 0:                                                            # downwards
        c = p1 + (n - 1); ratio = (b + (n - 1)) * n / (c * z); t = t * ratio; P = P - 1 / c; q = q + 1 / (c * c); n -= 1
        w = (P - lz) * half; R0 += t; tw = t * w; R1 += tw; R2 += tw * w + t * q * quarter
        if n % 8 == 0 and n > 0:
            rho = hi(ratio); tt = hi(t)
            if rho < .97 and tt < cut * (1 - rho):
                W = abs(log(zf)) / 2 + abs(hi(P)) / 2 + abs(float(p1.digamma().mid())) / 2 + 2; tail = tt * W * W * rho / (1 - rho); break
    e = arb(0, up + tail)
    return R0 + e, R1 + e, R2 + e


def trigamma(x):
    """psi'(x) for x >= 1: shift to x >= 20, then the asymptotic series, whose error is below the first term left out"""
    r = arb(0)
    while lo(x) < 20: r += 1 / (x * x); x = x + 1
    y = 1 / (x * x); B2 = [arb(1) / 6, arb(-1) / 30, arb(1) / 42, arb(-1) / 30, arb(5) / 66, arb(-691) / 2730, arb(7) / 6]
    r += 1 / x + y / 2; f = y / x
    for c in B2: r += c * f; f = f * y
    return r + arb(0, 7.1 * hi(f))


def nmodes(u, target=64.0):
    """number of odd k used, and the bound for the rest of R0 (summed with 4/pi), as described at the top"""
    j = 0
    while True:
        nu = (2 * j + 1) * pi / AF; v = 1.41421356 * nu * u; p = (1 + sqrt(1 + 4 * v)) / 2; x = (p - 1) ** 2 / (4 * u) if v > 1e-6 else (v * (1 - v)) ** 2 / (4 * u)
        if x > target: sl = .999 * x / nu; dl = 2 * pi / AF; return j + 1, x * .999, sl * dl
        j += 1


SN = None
def series(ks):
    global SN
    us = [exp(k / H) for k in ks]; J = max(nmodes(u)[0] for u in us)
    if SN is None or SN.shape[1] < J:
        SN = np.array([[float((4 / ((2 * j + 1) * PI) * (arb(g) * (2 * j + 1)).sin_pi()).mid()) for j in range(J)] for g in GAPS])
    X = [np.zeros((J, len(ks))) for _ in range(3)]
    for c, k in enumerate(ks):
        z = (-(arb(k) / H)).exp() / 2; lz = -(arb(k) / H) - arb(2).log(); J1, x, step = nmodes(us[c]); er = 0.0; mass = 0.0
        for j in range(J1):
            m = 2 * j + 1; R0, R1, R2 = radial(m * PI / AL, z, lz); R2 = R2 + 2 * AL ** 2 / (m * PI) ** 2 * R0
            for Y, R in zip(X, (R0, R1, R2)): Y[j, c] = float(R.mid()); er += 1.28 / m * float(R.rad()) * 1.001; mass += 1.28 / m * abs(float(R.mid()))
        l4 = 8 * ((k / H / 2) ** 4 + 1.4 + .3 / us[c]); r0 = 5 * exp(-x); g0 = 1.28 / (1 - exp(-step)) * r0; g2 = 1.28 / (1 - exp(-step / 2)) * sqrt(r0 * l4)
        note(er + g0 * (1 + .21 * AF ** 2) + 2 * g2 + 1e-15 * (J + 5) * mass)
    for T, Y in zip((S, M, Q), X): T[:, ks[0] - K0:ks[-1] - K0 + 1] = SN[:, :J] @ Y


k = K0
while exp(k / H) < US: small(k); k += 1
first = k; note_small = worst
while k <= K1: ks = list(range(k, min(K1, k + 49) + 1)); series(ks); k += 50
with open(OUT, "wb") as f:
    f.write(struct.pack("<8q", 20261218, A, len(GAPS), K0, K1, H, first, 0)); f.write(np.array(GAPS).tobytes())
    for T in (S, M, Q): f.write(T.tobytes())
print("opening %d/1000 degrees: %d gaps, times exp(%d/100) to exp(%d/100), series from %d; error of every number < %.2e (small times %.2e)" % (A, len(GAPS), K0, K1, first, worst, note_small))

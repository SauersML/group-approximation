"""Finite graphs for part (b) of bk-inequality-fails-for-merging-regions-at-rate-one, no limits, nothing simulated.
Evaluates the inequalities of the proof for given integers d, K, l0, l and a given t, with 50 digits; s is the time sigma at which z_1, z_2 merge.
P(a~x) <= free + hub,
  free <= int e^-s min over r of [first moment(r, s) + (t - r)] ds     (falls in s: left end points give an upper bound)
  hub  <= first moment for the first contact by s0 + 2 (t^2 - s0^2) + 2 (t - s0)^2
Left side >= int_0^t e^-s [ e^(-2 Lam(t)) (1 - (1 - J th)^K) (1 - e^-(t-r)) ]^2 ds   (falls in s: right end points give a lower bound), any r = r(s);
  th = a lower bound for the survival chance with Bin(d, J) children (checked: 1 - (1 - J th)^d >= th)."""
from decimal import Decimal as D, getcontext
getcontext().prec = 50


def J(r, s):
    s = min(r, s)
    return (1 - (-3 * s).exp()) / 3 + (-s).exp() * ((-2 * s).exp() - (-2 * r).exp()) / 2


def one_minus_pow(x, n):        # 1 - (1-x)^n
    return 1 - ((1 - x).ln() * n).exp()


def bounds(d, tt, K, l0, l, N=300):
    t = D(tt)
    p = lambda r: 1 - (-r).exp()
    lnfirst = lambda r, s: D(K).ln() + (l - 1) * D(d).ln() + D(l + 1).ln() + l0 * p(r).ln() + (l - l0 - 1) * J(r, s).ln()

    def free(s):
        best = D(1)
        lo, hi = D(0), 8 * t * t           # r = t - w
        for i in range(161):
            w = hi * i / 160
            f = lnfirst(t - w, s)
            v = (f.exp() if f < 0 else D(1)) + w
            best = min(best, v)
        return best
    F1 = sum(((-t * i / N).exp() - (-t * (i + 1) / N).exp()) * free(t * i / N) for i in range(N)) + (-t).exp() * free(t)
    hub = D(1)
    for i in range(1, 200):
        s0 = t - t * t * i / 20
        e = D(K).ln() + (l0 - 1) * D(d).ln() + (l0 - 1) * p(s0).ln() + (p(s0) + l0).ln()
        hub = min(hub, (e.exp() if e < 0 else D(1)) + 2 * (t * t - s0 * s0) + 2 * (t - s0)**2)
    F = F1 + hub
    L = D(0)
    for i in range(N):
        s = t * (i + 1) / N
        best = D(0)
        for j in range(1, 60):
            r = t - t * t * j / 80
            q = J(r, s)
            mu = d * q
            if mu <= 1:
                break
            th = 2 * (mu - 1) / mu**2
            if one_minus_pow(q * th, d) < th:
                th = th * D('0.9')
                if one_minus_pow(q * th, d) < th:
                    continue
            best = max(best, one_minus_pow(q * th, K) * (1 - (-(t - r)).exp()))
        L += ((-t * i / N).exp() - (-s).exp()) * ((-2 * (2 * s + t - s)).exp() * best)**2
    return L, F, F1, hub


for d, K, l0, l in ((10**4, 10**11, 10**6, 10**10), (10**5, 10**13, 10**7, 10**11), (10**6, 10**15, 10**8, 10**12)):
    for c in ('1.35', '1.4', '1.45', '1.48', '1.49'):      # t = 1/d + c/d^2; without the early merger the trees connect only from c = 1.5 on
        t = (D(1) / d + D(c) / D(d)**2)
        L, F, F1, hub = bounds(d, t, K, l0, l)
        print('d %.0e t = 1/d + %s/d^2, K %.0e l0 %.0e l %.0e: left >= %.4e  P(a~x) <= %.4e (%.3f t^3: free %.3f, hub %.3f)  right <= %.4e  left/right >= %.4f'
              % (d, c, K, l0, l, L, F, F / t**3, F1 / t**3, hub / t**3, F * F, L / F**2), flush=True)

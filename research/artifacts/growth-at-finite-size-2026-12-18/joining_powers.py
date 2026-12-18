"""Powers on 05-joining-meeting-product.md, as exact fractions.
Each number is N^(-exponent). Every condition must hold with room to spare."""
from fractions import Fraction as F

def numbers(m, g, tight=False):
    xi = g / (2 + g)                    # gamma/(2+gamma)
    th = min(F(1, 7), xi / 2)           # slabs last N^(-th)
    k = 8 / xi                          # near ties: probability Q r
    B1 = 2 + k / 2
    c0 = th / (1200 * B1 ** 2)          # defect N^(-c0)
    cs = c0 / 100                       # density: intervals N^(-cs)
    a5 = c0 / (k + 1)                   # distance of the joinings
    a1 = a5 / (k + 1) if tight else a5 / (2 * (k + 1))   # r'
    a = a1 / 2                          # r
    return xi, th, k, c0, cs, a5, a1, a

def tie(x, k):                          # exponent of t(r) = r^((k+1)/2)
    return x * (k + 1) / 2

def conditions(m, g, tight=False):
    xi, th, k, c0, cs, a5, a1, a = numbers(m, g, tight)
    err = th / (2 + m) + F(1, 28)       # err <= n(kappa) N^(-1/28)
    # t^nu <= n(t) for the upper bound n(kappa) <= kappa^(1/(2+m))
    return {
        "separation page asks c0 <= th/(160(k+2)^2)": c0 <= th / (160 * (k + 2) ** 2),
        "defect of the joinings above N^(-c0)": tie(a5, k) < c0,
        "slabs for ties at r5 above kappa": a5 * (k + 2) < th,
        "err below ties at r5": tie(a5, k) < err,
        "joining error below a tie at r'": tie(a1, k) < a5 / 2,
        "joining error below a tie at r": tie(a, k) < a5 / 2,
        "r' below r": a < a1,
        "defect after the meeting above N^(-c0)": tie(a, k) < c0,
        "density fine enough for case 3": a / 2 < cs,
        "density fine enough for Lemma 5": a < cs / 2,
        "the smallest error is r^(1/2)": a / 2 <= min(a5 / 2, cs, a1 - a),
    }

def main():
    n = 0
    for mm in (F(101, 100), F(5, 4), F(3, 2), F(7, 4), F(199, 100)):
        for gg in (F(1, 100), F(1, 10), F(1, 4), F(1, 2), F(1), F(5, 4), F(199, 100)):
            if gg > mm:
                continue
            bad = [x for x, ok in conditions(mm, gg).items() if not ok]
            assert not bad, (mm, gg, bad)
            n += 1
    print("pairs (m, gamma), all conditions hold:", n)
    bad = [x for x, ok in conditions(F(5, 4), F(1, 10), tight=True).items() if not ok]
    print("control, r' without the factor 2 fails at:", bad)
    for mm, gg in ((F(1), F(1)), (F(5, 4), F(1, 10))):
        xi, th, k, c0, cs, a5, a1, a = numbers(mm, gg)
        print("m", mm, "gamma", gg, "k", k, "c0", c0, "= %.2e" % c0, "a = %.2e" % a, "a/c0 = 1/%s" % (c0 / a))

main()

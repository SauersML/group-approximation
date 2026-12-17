"""Compare the ring rates of ringsector.py with what KPZ scaling theory predicts, with no free constant.

Rate of the slowest mode on a half filled ring: 6.509 * (|J''| / 2) * sqrt(K / (1/4)) / L^1.5  (continuous TASEP: |J''| = 2, K = 1/4).
Parallel update with probability p: J(r) = (1 - sqrt(1 - 4 p r (1-r))) / 2, so |J''(1/2)| = 2p/sqrt(1-p); K(1/2) = sqrt(1-p)/4.
Stirring for the time e (heat bath at rate 1 per bond, so diffusion constant 1/2) adds e (2 pi / L)^2 / 2 to the rate in first order.
"""
import math

RATE = {  # rate * L^1.5, p = 0.5, e = 0
    8: 4.74827, 10: 4.57084, 12: 4.45245, 14: 4.36813, 16: 4.30508, 18: 4.25619}
P06 = {8: 1.29224, 10: 1.28611, 12: 1.28225, 14: 1.27970, 16: 1.27791, 18: 1.27661}
E = {0.1: {8: .5072, 10: .5011, 12: .4847, 14: .4648, 16: .4441, 18: .4239},
     0.3: {8: 1.5603, 10: 1.5771, 12: 1.5595, 14: 1.5266, 16: 1.4870, 18: 1.4450},
     1.0: {8: 5.5422, 10: 5.7769, 12: 5.8737, 14: 5.8987, 16: 5.8840, 18: 5.8462}}


def const(p):
    return 6.509 * (p / math.sqrt(1 - p)) * (1 - p) ** 0.25


c = const(0.5)
print("p = 0.5, e = 0: predicted limit of rate*L^1.5: %.3f" % c)
Ls = sorted(RATE)
for a, b in zip(Ls, Ls[1:]):
    # assume the correction falls like 1/L
    print("   from L = %d, %d: %.3f" % (a, b, (b * RATE[b] - a * RATE[a]) / (b - a)))
r = const(0.6) / c
print("p = 0.6 against p = 0.5: predicted ratio %.4f" % r)
for a, b in zip(Ls, Ls[1:]):
    print("   from L = %d, %d: %.4f" % (a, b, (b * P06[b] - a * P06[a]) / (b - a)))
print("stirring: ratio - 1 should fall like (2 pi^2 e / %.3f) / sqrt(L)" % c)
for e, row in E.items():
    print("   e = %.1f: predicted %.2f, found" % (e, 2 * math.pi ** 2 * e / c), [row[L] for L in Ls])

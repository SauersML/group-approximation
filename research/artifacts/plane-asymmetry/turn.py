# turning point: 3 sqrt(c) + sqrt(1-3c) = (c + 1/c)/2 on (1/4, 1/3), and the polynomial for s = sqrt(c)
from decimal import Decimal as D, getcontext
getcontext().prec = 40
def h(c): return 3 * c.sqrt() + (1 - 3 * c).sqrt() - (c + 1 / c) / 2
lo, hi = D(1) / 4, D(33) / 100
print("h at ends", h(lo) < 0, h(hi) > 0)
for _ in range(120):
    m = (lo + hi) / 2
    if h(m) < 0: lo = m
    else: hi = m
c = lo; s = c.sqrt()
print("c*", c); print("s*", s)
print("distance 2(1-c)", 2 * (1 - c)); print("excess", (c + 1 / c) / 2 - 1)
print("polynomial", s**8 - 12 * s**7 + 48 * s**6 - 2 * s**4 - 12 * s**3 + 1)
print("small square area", 1 - 3 * c, "side", (1 - 3 * c).sqrt(), "big side", s, "rectangle", 1 / c, "x", c)
signs = [h(D(1) / 4 + D(i) / 12000) > 0 for i in range(1000)]
print("sign changes on a grid", sum(signs[i] != signs[i + 1] for i in range(999)))

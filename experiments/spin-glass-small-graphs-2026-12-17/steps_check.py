"""steps_check.py : exact value (fractions) of the counterexample for general steps on (Z/2)^3: planted mean of |g| and of g^2 minus the fair mean."""
from fractions import Fraction as F

S = "1+:0.9973 1-:0.5949 2+:0.9958 2-:0.5429 3+:0.0024 3-:0.0023 4+:0.9970 4-:0.4903 5+:0.0026 5-:0.0024 6-:0.8973 7+:0.6800 7-:0.9956"
a, b = [F(1)] + [F(0)] * 7, [F(1)] + [F(0)] * 7
for x in S.split():
    v, e, u = int(x[0]), 1 if x[1] == "+" else -1, F(x[3:])
    p, q = (1 + u) / 2, (1 - u) / 2
    a, b = [p * a[w] + q * a[w ^ v] for w in range(8)], [p * b[w] + e * q * b[w ^ v] for w in range(8)]
g = [abs(y / x) for x, y in zip(a, b)]
for name, f in (("|g|", lambda t: t), ("g^2", lambda t: t * t)):
    fair, planted = sum(map(f, g)) / 8, sum(x * f(t) for x, t in zip(a, g))
    print(name, "fair %.6e planted %.6e  planted/fair - 1 = %.4e" % (fair, planted, planted / fair - 1), "NEGATIVE" if planted < fair else "")

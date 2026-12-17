"""Bridge 0-1 (p), 1-x (q), 0-2 (r), 2-x (s), 1-2 (u). Checks the steps of bridge.md at random strengths. A few seconds."""
import random
random.seed(5)
F = [(1, 1), (-1, -1), (1, -1), (-1, 1)]


def data(p, q, r, s, u):
    out = []
    for f1, f2 in F:
        z = 1 + f1*p*r*u + f2*q*s*u + f1*f2*p*q*r*s
        n = p*q + f1*f2*r*s + f2*p*u*s + f1*r*u*q
        out.append((n, z))
    return out


def strength():
    k = random.random()
    if k < .3:
        return 1 - random.random()**4 * .5
    if k < .6:
        return random.random()**3
    return random.random()


def phi(w, th, p, r, u):
    T = p*r*u
    a, b, c = (p+r*u)/(1+T), (r+p*u)/(1+T), (u+p*r)/(1+T)
    a1, b1, c1 = (p-r*u)/(1-T), (r-p*u)/(1-T), (u-p*r)/(1-T)
    return (T*(a-th*b1) + th*th*c*w*(b-w*a*c)/(1-(th*w*c)**2)
            - th*c1*w*(a1+th*th*w*b1*c1)/(1-(th*w*c1)**2))


worst = {"linear": 9, "convex": 9, "rule": 9, "one": 9, "concave": 9, "identity": 0}
count = {}
for _ in range(150000):
    p, q, r, s, u = [min(strength(), .999) for _ in range(5)]
    d = data(p, q, r, s, u)
    g = [abs(n)/z for n, z in d]
    lin = sum(abs(n) for n, z in d) - sum(g)
    worst["linear"] = min(worst["linear"], lin)
    c = random.random()
    worst["convex"] = min(worst["convex"], sum((z-1)*max(x-c, 0) for (n, z), x in zip(d, g)))
    sign = tuple(1 if n >= 0 else -1 for n, z in d)
    count[sign] = count.get(sign, 0) + 1
    paths = {(1, 1, 1, 1): p*q, (1, 1, -1, -1): r*s, (1, -1, -1, 1): p*u*s, (1, -1, 1, -1): r*u*q}
    if sign in paths:
        worst["rule"] = min(worst["rule"], paths[sign] - sum(g)/4)
    if sign == (1, 1, 1, -1):
        th, w = s/q, q*q
        v = phi(w, th, p, r, u)
        worst["one"] = min(worst["one"], v)
        worst["identity"] = max(worst["identity"], abs(2*q*v - lin))
        x, y = sorted((random.random(), random.random()))
        m = phi((x+y)/2, th, p, r, u) - (phi(x, th, p, r, u) + phi(y, th, p, r, u))/2
        worst["concave"] = min(worst["concave"], m)
        assert th <= 1 + 1e-9 and p <= r + 1e-9
print(worst)
print("signs of N at ++, --, +-, -+ :", count)

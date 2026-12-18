"""Three particles in a plane wedge: is the chance to win the race with reset concave in the own angle?
The race: three independent Brownian motions in the wedge; one that hits a side is reborn at one of the two others, each with chance 1/2; after every death both survivors are put back to distance 1 from the tip.
Here V(X1,X2) = 2 P(the family of X2 wins against X1, just before the rebirth) - 1, X = angle/opening. This V is convex in X1 exactly if the chance of X1 to win is concave in X1.
Way: survival S and density f from Bessel functions, odd modes, V as the fixed point of one round of the race.
The second derivative twice: term by term from the equation, and by second differences of V between neighbouring places.
Printed for places X >= .03: smallest V''; smallest X1^2 V''/(1 - V^2); V'' at some places; controls ("mass" = error of the total probability; "two ways" = largest relative difference of the two second derivatives).
"twins" is another quantity, not used on the page.
Floating point at points, no proof.     Run: python3 concave_winner.py        needs numpy, scipy
"""
import sys
import time
import numpy as np
from scipy.special import ive

pi = np.pi
H = .05


def own(deg, J, J2=640):
    t0 = time.time()
    om = deg * pi / 180
    nu1 = pi / om
    X = (np.arange(J) + .5) / (2 * J)
    beta = np.arange(-16 / nu1 - .5, np.log(700 / om), H)                                       # log(1/sqrt t)
    many = 2 * np.arange(J2) + 1.0
    a, z = ((many * nu1 - 1) / 2)[:, None], np.exp(2 * beta)[None] / 4
    Ia, Ib = ive(a, z), ive(a + 1, z)
    root = np.sqrt(pi / 8) * np.exp(beta)[None]
    s, e = root * (Ia + Ib), root * (many * nu1)[:, None] * (Ia - Ib)                           # one mode: survival, d survival/d beta
    w, k = 4 / (many * pi), many * pi
    sn2, cs2 = np.sin(np.outer(X, k)), np.cos(np.outer(X, k))
    S, S1, S2 = (sn2 * w) @ s, (cs2 * w * k) @ s, -(sn2 * w * k ** 2) @ s
    f, f1, f2 = (sn2 * w) @ e, (cs2 * w * k) @ e, -(sn2 * w * k ** 2) @ e
    near = np.where(X * om < pi / 2, np.sin(np.minimum(X * om, pi / 2)), 1.0)                   # distance from the walls; beyond 90 degrees it is the distance from the tip
    early = np.exp(-2 * beta)[None] < near[:, None] ** 2 / 66                                   # nothing has reached the walls yet, below exp(-33)
    S = np.where(early, 1.0, S)
    S1, S2, f, f1, f2 = (np.where(early, 0.0, F) for F in (S1, S2, f, f1, f2))
    sn, cs, n = sn2[:, :J], cs2[:, :J], k[:J]
    sm = s[:J]
    pairs = lambda F: H * np.stack([(sm * F[x]) @ sm.T for x in range(J)])                      # [x, i, j]
    G, G1, G2 = pairs(f), pairs(f1), pairs(f2)
    I = lambda p, q: H * p @ q.T
    v0 = (I(f, S ** 2) - I(S ** 2, f)) / 2
    mass = abs(I(f * S, S) + I(S, f * S) + (I(f, S ** 2) + I(S ** 2, f)) / 2 - 1)[X >= .03][:, X >= .03].max()
    V = v0.copy()
    for step in range(300):
        c = (2 / J) ** 2 * sn.T @ V @ sn
        one = np.einsum('xij,zj->xz', (sn[:, :, None] * G * c[None]).sum(1)[:, None, :], sn)
        new = one - one.T + v0
        gap = abs(new - V).max()
        V = new
        if gap < 1e-13:
            break
    c = (2 / J) ** 2 * sn.T @ V @ sn
    first = ((-(n ** 2 * sn)[:, :, None] * G + 2 * (n * cs)[:, :, None] * G1 + sn[:, :, None] * G2) * c[None]).sum(1) @ sn.T
    second = np.einsum('zxj,zj->xz', (-(n ** 2) * sn) @ (G * c[None]), sn)
    conv = first + second + (I(f2, S ** 2) - I(2 * S1 ** 2 + 2 * S * S2, f)) / 2
    D = I(f1 * S1, S) + (((n * cs)[:, :, None] * G1) * c[None]).sum(1) @ sn.T                    # twins at X1, single one at X2: d d' (chance of the single one)
    d = 1 / (2 * J)
    up, down = np.concatenate([V[1:], V[-1:]]), np.concatenate([2 - V[:1], V[:-1]])             # V = 1 at X1 = 0 (odd about it), even about 1/2
    diff = (up - 2 * V + down) / d ** 2
    ok = np.flatnonzero(X >= .03)
    C, Q, Vk = conv[np.ix_(ok, ok)], diff[np.ix_(ok, ok)], V[np.ix_(ok, ok)]
    Y = X[ok]
    rel = Y[:, None] ** 2 * C / (1 - Vk ** 2)
    a1, a2, a3 = (np.unravel_index(F.argmin(), F.shape) for F in (C, rel, Q))
    far = np.ix_(X >= .1, X >= .1)
    at = lambda x: np.argmin(abs(X - x))
    print(f'== opening {deg}, {J} modes: smallest V\'\' {C[a1]: .4f} at X1 {Y[a1[0]]:.3f} X2 {Y[a1[1]]:.3f};  smallest X1^2 V\'\'/(1-V^2) {rel[a2]: .5f} at X1 {Y[a2[0]]:.3f} X2 {Y[a2[1]]:.3f};  by differences: smallest {Q[a3]: .4f} at X1 {Y[a3[0]]:.3f} X2 {Y[a3[1]]:.3f}')
    print(f'   controls: last step {gap:.1e}, mass {mass:.1e}, V + V^T {abs(V + V.T).max():.1e}, two ways for X >= .1 {(abs(conv - diff) / abs(conv))[far].max():.1e}, {time.time() - t0:.0f} s')
    Dk = D[np.ix_(ok, ok)]
    rd = Y[:, None] ** 2 * Dk / (1 - Vk ** 2)
    a4 = np.unravel_index(rd.argmin(), rd.shape)
    print(f'   twins: smallest D {Dk.min(): .4f}, smallest X1^2 D/(1-V^2) {rd[a4]: .5f} at X1 {Y[a4[0]]:.3f} X2 {Y[a4[1]]:.3f};  X1^2 D/(1-V^2) at (.1,.1) {.01 * D[at(.1), at(.1)] / (1 - V[at(.1), at(.1)] ** 2):.4f}, (.5,.5) {.25 * D[-1, -1] / (1 - V[-1, -1] ** 2):.4f}')
    print('   V\'\' at (X1,X2): ' + '  '.join(f'({x},{y}) {conv[at(x), at(y)]:.3f}' for x in (.05, .1, .25, .5) for y in (.05, .1, .25, .5)) + f';  V(.1,.4) {V[at(.1), at(.4)]:.5f}', flush=True)


for J in (40, 80, 120):
    for deg in (3, 45, 90, 135, 180, 210, 240, 270, 300, 330, 345, 360):
        try:
            own(deg, J)
        except Exception as err:
            print('opening', deg, 'failed:', repr(err), 'line', sys.exc_info()[2].tb_next.tb_lineno, flush=True)

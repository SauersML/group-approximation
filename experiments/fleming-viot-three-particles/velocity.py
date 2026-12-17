"""N Fleming-Viot particles in an infinite wedge: does the cloud drift outwards or towards the tip?   v_N(alpha) = mean change of log(scale) per death.

Coordinates U = log(r) / q and an angle in (0, pi), q = opening / pi.  There a particle is a Brownian motion with clock exp(-2 q U), killed at the angles 0 and pi.
Grid: m steps from the wall to the middle, the same step d = pi / (2 m) for U, and U runs over ALL multiples of d: the chain is exactly invariant under scaling, nothing is cut off.
A particle hops at a rate proportional to exp(-2 q U), to each of its four neighbours with chance 1/4.  At the wall it dies and jumps onto one of the N-1 others.
U is a martingale for each particle.  So in the long run
  v_N = q / N * mean over the deaths of (mean U of the survivors - U of the dead one):
v_N > 0 exactly if the particles that die lie, on average, further in than the survivors.  This is the number printed, with its standard error.
Controls: the direct change of the mean of log r per death ("direct", much noisier); opening 0 (all clocks equal), where the mean must be 0 by symmetry
(there the factor q is left out, or the number would be 0 in any case); N = 2, where v_2 >= 0 is known.
Second identity, phi = 1 - (angle from the middle / half opening)^2, s = the survivors, D = the dead one, means over the deaths:
  E[mean_s(phi) (mean_s(b) - b_D) - Cov_s(phi, b)] = positive constant * E_time[sum over i<j of (r_i^-2 - r_j^-2)(b_j - b_i)] > 0,   b = log r.
It holds exactly on the grid; both sides are printed as "identity" (a control: they must agree).  Printed too: "Cov" = E Cov_s(phi, b), "weight" = the covariance of
mean_s(phi) and mean_s(b) - b_D over the deaths, "phi" = E mean_s(phi).  So phi * N v_N + weight - Cov = the identity.  Units: log r (U at opening 0).
For narrow wedges v_N / q^2 * (deaths per unit of time) should tend to Sbar_N of speed.py; printed as "Sbar?" (only meaningful for small openings).
Random simulation, floating point: signs and sizes on grids, not proofs.
Run: python3 velocity.py [MINUTES]        (default 45, all processors)
"""
import multiprocessing
import os
import sys
import time
import numpy as np

ROWS = 4000


def case(job):
    degrees, N, m, seconds, seed = job
    q = degrees / 180
    d = np.pi / (2 * m)
    rng = np.random.default_rng(seed)
    I = np.full((ROWS, N), m - 1)                                                     # steps to the wall, minus 1
    U = np.zeros((ROWS, N), dtype=np.int64)
    fi, fu = I.reshape(-1), U.reshape(-1)                                             # views, not copies
    first = np.arange(ROWS) * N
    factor = np.array([np.exp(-2 * q * d), np.exp(2 * q * d), 1.0, 1.0])
    up = np.array([1, -1, 0, 0])
    side = np.array([0, 0, -1, 1])
    gain, deaths, clock, level, product, cov, pull = (np.zeros(ROWS) for j in range(7))
    start = time.time()
    warm, hops = True, 0
    begin = None
    while True:
        now = time.time() - start
        if warm and now > seconds / 4:                                                # forget the beginning
            warm = False
            for x in (gain, deaths, clock, level, product, cov, pull):
                x[:] = 0
            hops = 0
            begin = U.mean(1)
        if now > seconds:
            break
        for block in range(5):
            w = np.exp(-2 * q * d * (U - U.min(1, keepdims=True)))
            fw = w.reshape(-1)
            pull += U.mean(1) - (w * U).sum(1) / w.sum(1)                             # one look every 50 hops
            scale = np.exp(-2 * q * d * (U.mean(1) - U.min(1)))
            for hop in range(50):
                c = np.cumsum(w, axis=1)
                clock += scale / c[:, -1]
                k = (c < (rng.random(ROWS) * c[:, -1])[:, None]).sum(1)
                np.minimum(k, N - 1, out=k)
                at = first + k
                way = rng.integers(0, 4, ROWS)
                fu[at] += up[way]
                fw[at] *= factor[way]
                i = fi[at] + side[way]
                i[i == m] = m - 2
                fi[at] = i
                dead = np.flatnonzero(i < 0)
                if len(dead):
                    a = at[dead]
                    x = fu[a]
                    V, P = U[dead], 1 - ((m - 1 - I[dead]) / m) ** 2                  # P = 0 for the dead one
                    rest, p = (V.sum(1) - x) / (N - 1), P.sum(1) / (N - 1)
                    gain[dead] += rest - x
                    level[dead] += p
                    product[dead] += p * (rest - x)
                    cov[dead] += (P * V).sum(1) / (N - 1) - p * rest
                    deaths[dead] += 1
                    b = first[dead] + (k[dead] + rng.integers(1, N, len(dead))) % N
                    fi[a], fu[a], fw[a] = fi[b], fu[b], fw[b]
            hops += 50
    total = deaths.sum()

    def ratio(x):
        r = x.sum() / total
        return r, (x - r * deaths).std() * np.sqrt(ROWS) / total
    unit = q if q else 1.0                                                            # opening 0: without the factor q, so that the control can fail
    v, e = ratio(gain * unit * d / N)
    vd, ed = ratio((U.mean(1) - begin) * unit * d)
    p, g = level.sum() / total, gain.sum() / total
    together = ratio((product - p * gain - g * level) * unit * d)
    weight = (together[0] + p * g * unit * d, together[1])
    left, right = ratio((product - cov) * unit * d), ratio(pull * 50 * N / (2 * m ** 2 * (N - 1)) * unit * d)
    c = ratio(cov * unit * d)
    spread = (U.max(1) - U.min(1)) * d
    line = (f'opening {degrees:5.1f} N={N:2d} m={m:2d}: v = {v:+.6f} +- {e:.6f} ({v / max(e, 1e-300):+7.1f} s.e.)  direct {vd:+.5f} +- {ed:.5f}  ')
    if q:
        line += f'v/q^2 = {v / q ** 2:+.4f}  '
        if degrees <= 20:
            per_time = total / (clock.sum() * d ** 2 / 2)                             # one particle at U = mean hops at rate 2 / d^2
            line += f'Sbar? {v / q ** 2 * per_time:+.4f} +- {e / q ** 2 * per_time:.4f}  '
    line += f'phi {p:.4f}  Cov {c[0]:+.5f} +- {c[1]:.5f}  weight {weight[0]:+.5f} +- {weight[1]:.5f}  identity {left[0]:.5f} +- {left[1]:.5f} = {right[0]:.5f} +- {right[1]:.5f}  '
    return line + f'deaths {total:.2e}, hops per death {ROWS * hops / total:.0f}, spread of U: mean {spread.mean():.2f}, largest {spread.max():.1f}'


if __name__ == '__main__':
    minutes = float(sys.argv[1]) if len(sys.argv) > 1 else 45.0
    cpus = os.cpu_count() or 1
    cases = [(0.0, 3, 4), (0.0, 5, 4)]
    for m in (4, 8):
        for N in (3, 4, 5, 2, 6, 8, 12, 20):
            for degrees in (10.0, 20.0, 45.0, 90.0, 135.0, 180.0, 270.0, 360.0):
                cases.append((degrees, N, m))
    cases += [(degrees, N, 16) for N in (3, 4, 5) for degrees in (45.0, 90.0, 180.0, 360.0)]
    seconds = minutes * 60 * cpus / len(cases)
    print(f'{len(cases)} cases, {cpus} processors, {seconds:.0f} seconds each, {ROWS} independent clouds at once', flush=True)
    with multiprocessing.Pool(cpus) as pool:
        for text in pool.imap(case, [c + (seconds, 1000 + j) for j, c in enumerate(cases)]):
            print(text, flush=True)

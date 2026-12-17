"""Prototype, floating point, NOT a proof. Nearest-neighbour bond percolation on Z^d, p < p_c.
Question: does the comparison system for (loops T, spread a, kurtosis, Fourier ratio r_k, diagrams X_i) stay bounded as chi -> infinity?
Time is l = log chi. All quantities are meant as one-sided bounds; the places where the prototype is not yet rigorous are marked (H).

  G' = G*N*G + K - E,   0 <= E <= G*H*G,  |H| = Omega T  (loops through the pivotal edge),  0 <= K, |K| <= Omega chi^2 T_K
  N^(k)/Omega = nu - eta0 mu,  nu = 1/(1+p)^2,  eta0 = (1+p^2)/(1-p^2)^2,  mu = 1 - (1/d) sum cos k_i
Usage: proto.py d1,d2,... [j] [lmax] [scale of T, default 1]"""
import sys
import numpy as np
from math import comb, gamma, pi, log, exp, sqrt
from scipy.special import j0

def density(d, mu):
    """density of mu = (1/d) sum (1-cos k_i), k uniform"""
    U = d*mu; out = np.zeros_like(mu)
    # series for small U: [e^-s I0(s)]^d ~ (2 pi s)^(-d/2) (sum c_j s^-j)^d
    c = [1.0]
    for n in range(1, 9): c.append(c[-1]*(2*n-1)**2/(8.0*n))
    P = np.zeros(9); P[0] = 1
    for _ in range(d): P = np.convolve(P, c)[:9]
    sm = U <= 0.6
    for n in range(9): out[sm] += P[n]*U[sm]**(d/2+n-1)/gamma(d/2+n)
    out[sm] *= (2*pi)**(-d/2)
    t = np.linspace(0, 60*np.sqrt(d), 24001); f = j0(t)**d; w = np.full_like(t, t[1]); w[0] = w[-1] = t[1]/2
    for i in np.where(~sm)[0]: out[i] = max(0.0, np.sum(w*f*np.cos(t*(d-U[i])))/pi)
    return out*d

def run(d, j, lmax, scale):
    Om = 2*d
    mu = np.concatenate([np.logspace(-11, -1.3, 900), np.linspace(10**-1.3, 2, 900)[1:]])
    rho = density(d, mu); wq = np.zeros_like(mu)
    dm = np.diff(mu); wq[:-1] += dm/2; wq[1:] += dm/2; wq *= rho
    norm = wq.sum(); lam = 1-mu
    b = [np.ones_like(mu), Om*lam, (Om*lam)**2-Om]
    for n in range(3, j+1): b.append(Om*lam*b[-1]-(Om-1)*b[-2])
    B = b[j]**2*wq
    C2, C3, C4 = comb(d, 2), comb(d, 3), comb(d, 4)
    pol = {4: C2, 6: 2*C2+16*C3, 8: 7*C2+186*C3+648*C4}
    NL = {L: pol[L]*L/d for L in pol if L <= 2*j-2}
    chi, l, dl, p = 1.0, 0.0, 0.004, 0.0
    v, q, W = 1e-9, 1e-9, 0.0
    r = np.ones_like(mu); X = [B.sum()]*5; X[0] = None
    print(f"\nd={d} j={j} loops counted exactly up to {2*j-2}; density check {norm:.6f}")
    print("      chi        p      T_sh    T_lo     T_K     v/chi  kurt   theta    X3      X4   cut  mh/v")
    nxt = 0.0; ok = True; cut = 1.0
    while l < lmax:
        nu = 1/(1+p)**2; eta = (1+p*p)/(1-p*p)**2
        Tsh = sum(L*(L+1)/2*n*p**(L-1) for L, n in NL.items())
        Tlo = p**(2*j-1)/Om*(X[3]+2*j*X[2]+j*(2*j+1)*X[1])
        T = scale*(Tsh+Tlo)
        kap = sum(L*n*p**(L-1) for L, n in NL.items())+p**(2*j-1)/Om*(X[2]+2*j*X[1])
        TK = 2*p/(1+p)*kap
        if T > 0.6 or not np.isfinite(T): ok = False
        D = nu-T
        if D <= 0.05: ok = False
        # second moment of the loop displacement (H): short loops ~ L/6, long loops by the scale at which they arise
        mh = (sum(L*(L+1)/2*n*p**(L-1)*L/6 for L, n in NL.items())+W)/max(T, 1e-300) if T > 0 else 0.0
        var = 2*(q-v*v)+4*v*v/d+8*v*mh/d+4*mh*mh
        dev2 = T*0.5*(mh+sqrt(var+mh*mh))+TK*0.5*sqrt(var)
        th = r[-1]
        sat = np.min(r)
        if l >= nxt-1e-9 or not ok:
            print(f"{chi:10.3g} {p:9.6f} {Tsh:7.4f} {Tlo:7.4f} {TK:7.4f} {v/chi:8.4f} {q/max(v*v,1e-300):6.2f} {sat:7.4f} {X[3]:9.4g} {X[4]:9.4g} {cut:6.3f} {mh/max(v,1e-9):6.3f}")
            nxt += 1.0
        if not ok: print("  FAILS here"); return
        # derivatives in l
        dv = v+(eta-dev2)/D
        dq = (nu*(2*q+2*v*v*(1+2/d))+eta*(4*(1+2/d)*v+1))/D-q
        hh = np.minimum(2.0, mh*mu)
        # variance of cos kx: (1+r_{2k}^2)/2 - r^4. With flag GEN: r_{2k} <= max(r_k, cut) for all k outside a set as small as the small-k region (H)
        top = (1+np.maximum(r, 0.3)**2)/2 if GEN else 1.0
        vr = np.where(r > 0.6, 1-r**4, np.minimum(1-r**4, top-r**4))
        w1 = 0.5*(r*r*hh+np.sqrt(np.maximum(0, vr+(r*r*hh)**2)))
        dr = -r*(1-r)-r*r*eta*mu/(nu+TK)+(T*w1+TK*0.5*np.sqrt(np.maximum(0, 1-r**4)))/D
        # diagrams
        nk = np.maximum(0, nu-eta*mu)
        G = chi*r
        o = np.argsort(-r); c5 = np.cumsum((B*G**5*nk)[o]); ro = r[o]
        Y = c5[:-1]+chi*ro[1:]*nu*X[4]          # cut anywhere: r above the cut by the integral, below it by X4
        m = int(np.argmin(Y)); Y5 = min(Y[m], c5[-1]); cut = ro[m+1]
        dX = [None, 1*X[2]*nu, 2*X[3]*nu, 3*X[4]*nu, 4*Y5]
        dX = [None]+[x*(1+TK/nu)/(chi*D) for x in dX[1:]]
        T_old = Tlo
        p += dl/(Om*chi*D); v += dl*dv; q += dl*dq; r = np.clip(r+dl*dr, 0, 1)
        l += dl; chi = exp(l)
        # small k: s >= y/2 - kurt4 y^2/24, y = |k|^2 a, |k|^2 >= 2 d mu, a = v/d; isotropic kurtosis 3 q/(d(d+2)) (H)
        a = v/d; k4 = 3*q/(d*(d+2))/max(a*a, 1e-300); y = np.minimum(2*d*mu*a, 6/k4)
        r = np.minimum(r, 1-np.clip(y/2-k4*y*y/24, 0, 1))
        for i in (1, 2, 3, 4): X[i] = min(X[i]+dl*dX[i], np.sum(B*(chi*r)**i))
        Tn = p**(2*j-1)/Om*(X[3]+2*j*X[2]+j*(2*j+1)*X[1])
        W += max(0.0, Tn-T_old)*v
    print(f"  CLOSES up to chi={chi:.3g}: T={T:.4f}, bound for p_c {p:.6f}")

ds = [int(x) for x in sys.argv[1].split(",")]
j = int(sys.argv[2]) if len(sys.argv) > 2 else 5
lmax = float(sys.argv[3]) if len(sys.argv) > 3 else 16
sc = float(sys.argv[4]) if len(sys.argv) > 4 else 1.0
GEN = len(sys.argv) > 5 and sys.argv[5] == "gen"
for GEN in ((False, True) if len(sys.argv) > 5 and sys.argv[5] == "both" else (GEN,)):
    print("\n##### sharper variance:", GEN)
    for d in ds: run(d, j, lmax, sc)

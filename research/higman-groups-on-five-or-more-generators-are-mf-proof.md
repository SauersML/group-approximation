---
rg: 2
id: higman-groups-on-five-or-more-generators-are-mf-proof
kind: route
title: The approximating amalgams of two amenable groups are MF, and the MF property passes to groups that are locally embeddable into MF groups
target: higman-groups-on-five-or-more-generators-are-mf
requires:
  - higman-groups-on-five-or-more-generators-are-sofic
  - long-cyclic-amalgams-are-sofic
  - amalgams-with-retract-kernels-are-sofic
  - amenable-amalgams-have-mf-full-cstar
---
**Step 1: the quotients.** The proof of `long-cyclic-amalgams-are-sofic` writes `Hig` as `V *_E V'` with subgroups
`U`, `U'` satisfying the hypotheses of `amalgams-with-retract-kernels-are-sofic`; the proof of
`higman-groups-on-five-or-more-generators-are-sofic` checks the input. So `Hig` has quotients
`pi_n : Hig -> Gamma_n`, each an amalgam of two countable amenable groups, such that every finite subset of `Hig`
is mapped injectively by `pi_n` for some `n`. Each `Gamma_n` is operator MF by `amenable-amalgams-have-mf-full-cstar`.

**Step 2: a uniform lower bound.** Let `Lambda` be operator MF, `F` a finite subset of `Lambda`, `eps > 0`. Claim: there are `d`
and a map `psi : Lambda -> U(d)` with `|| psi(g) psi(h) - psi(gh) || < eps` for `g, h` in `F` and
`|| psi(g) - 1 || >= 1` for `g` in `F`, `g` different from `1`.

Lift an injective homomorphism to a corona to maps `theta_n : Lambda -> U(d_n)`. So
`|| theta_n(g) theta_n(h) - theta_n(gh) || -> 0` for all `g, h`, and `limsup || theta_n(g) - 1 || > 0` for `g` different from
`1`. Choose `delta` in `(0, 1)` with `limsup || theta_n(g) - 1 || > delta` for all nontrivial `g` in `F`. If `u` is a unitary matrix with
`|| u - 1 || >= delta`, it has an eigenvalue `e^(i t)` with `delta <= |t| <= pi`. Let `j >= 1` be least with
`j |t| >= pi/3`. If `j = 1` then `pi/3 <= |t| <= pi`, and if `j > 1` then `pi/3 <= j|t| < 2 pi/3`. In both cases
`|e^(i j t) - 1| >= 1`, so the `j`-th tensor power of `u` has distance at least `1` from the identity. Also
`j <= J := ceil(pi/(3 delta)) + 1`. Let `psi_n` be the direct sum of the tensor powers of `theta_n` with exponents `1, ..., J`. Its multiplicative
defect at `(g, h)` is at most `J` times that of `theta_n`. For each nontrivial `g` in `F` choose `n(g)` with
`|| theta_(n(g))(g) - 1 || >= delta` and with defects of `theta_(n(g))` on `F x F` below `eps/J`. The direct sum of the
`psi_(n(g))` over these `g` is the required `psi`.

**Step 3: conclusion.** Let `F_1 <= F_2 <= ...` be finite sets with union `Hig`. For each `j` choose `n_j` such that `pi_(n_j)` is injective
on `F_j ∪ {1}`, and apply Step 2 to `Lambda = Gamma_(n_j)`, the image of `F_j`, and `eps = 1/j`. This gives
`psi_j`. The sequence `(psi_j pi_(n_j))_j` defines a homomorphism of `Hig` to a corona, and for every nontrivial `g` it
has `|| psi_j(pi_(n_j)(g)) - 1 || >= 1` for all large `j`. So it is injective.

**The consequence.** Take all `(m_i, n_i) = (1, 2)`, evaluate this sequence at the generators, and drop finitely many terms. The
generators have infinite order, so they are nontrivial.

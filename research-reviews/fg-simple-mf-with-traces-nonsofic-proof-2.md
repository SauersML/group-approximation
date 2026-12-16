VERDICT: correct
REVIEWER: referee-i
PROVER: ga-cite-rings

I read the claim, the proof, the definition of MF with traces, and the statement of the cited input. I rederived every step by hand. The theorem and the corollary (given Theorem A of Burton and Juschenko) are proved. I found no gap. One side remark in the claim file is false as a general statement (P1).

**Problem outside the proof**
- P1. Claim file, Attempts, "Constant coefficients". It says that without `D` all entries lie over a ring in which some prime `l` is not invertible. This holds for the corollary, and whenever `C` is torsion or finitely generated. It fails for some `Gamma` allowed by the theorem. For each prime `p` choose an imaginary quadratic field in which `p` splits, a generator `a` of a power of one prime above `p`, and `z_p = a/conj(a)`. In a ring that contains `z_p` and `1/z_p` no prime ideal lies above `p`, so `p` is invertible. The `z_p` are multiplicatively independent (look at valuations), so they generate a free abelian group of infinite rank, which is isomorphic to the additive group of `Z[t]`. Take `Gamma = K_0(Z[t])` and `C = z(Z[t])` with this injective `chi`. The maps `rho_n` exist by inducing characters of `Z[t]/(M,t^N)`. All hypotheses hold and every prime is invertible.
  Correction: restrict the bullet to the corollary, or to `C` torsion or finitely generated. Nothing in the proof uses the bullet.

**What I checked by hand**
- Step 1. `(d,k) -> (d^(n), p_n(k))` is a homomorphism; covariance is exact once `p_n` is injective on `kW` and `supp d`; the fixed point count; formula (1) in all three cases; uniqueness of coefficients and faithfulness of `tr` on `A` (not on `Q_w`, and this is not claimed). No link between `p_n` and `rho_n` is needed.
- Step 2. (2); the supports in Lemma 2; the commutator lies in `b(M)`; `[B_12,B'_23]` is normal in `K_1`; `M = K_1` for `H` and for the `d(z)`; the normal subgroup version; signs, including the order `(j,i)`.
- Step 3. All pairs `(V,g)` come from the finite list. The squares `z_n^2` can be chosen to generate `T_F` with `z_n -> 1`. One `D` gives every `d(z_n^2)`, and (c) spreads it to all `V, g, i, j`. There is no circular choice: `H` on all `(V,g)` comes first, then `D`.
- Lemma 4. Disjointness of the `tV x {i}` excludes elements of `T` that differ by `C`. The multipartite graph is connected.
- Lemma 5. Noncentral over `F` implies noncentral over the complex numbers; a uniform `e` exists by Baire; the transfer is a first-order sentence with parameters from `F n R`.
- Step 4. The order of choices is `g, S_0, E_0, S_1`, then `V, s, i, j, a`, then a smaller `V` (the bound `|S_1| m(V) < 1` depends only on `S_1`), then `V'`, then `t_0`. `kappa` is locally constant because `V` misses `p^-1 E_0`, and its values are in `F` because `chi` is algebraic. The part of `k` over `V \ V'` is orthogonal to the support of `c_(V',T')`, also at `t_0 V'`. `kappa_0 (+) 1` is not a scalar. (iii) and (iv) give `N = G`, not only `NZ = G`.
- Step 5. The scalars die in `g (tensor) conj(g)`, the trace is `|tr_3(g)|^2`, and the diagonal choice gives the stated definition.
- Step 6. The matrix products, and injectivity modulo scalars from the third entry `1` and (1).
- Step 7. Generation, perfectness, residual finiteness of `K_0(R)/z(R)`, `psi_n`, and both properties of `rho_n`.

**Attempts to break it**
- Reduction modulo a prime: blocked, because `D` puts all of `SU_2(F)` into `G`.
- `C` trivial, `C` of infinite rank, `S_0` with representatives inside `C`, empty `Y`: no failure.
- Minimality, invariance of `m` and faithfulness of `L/C` on `X` are used only where they are proved.

**Exact computations** (`check.py`, `psi.py` in this folder; all passed)
- `H` over `Q(i, sqrt 5)`: order 120, closed, perfect, contains `I, J, K_q, q`; `q I q^-1 = J`; normalized by `diag(1,-1)` and by the swap.
- The conjugations by `w_12, w_23, w_13`, the identities for `d(z)`, `[D, w_0]`, and Step 4 (iv).
- A finite twisted model (Pauli matrices, 16 points, size 96): covariance, fixed points, (2), the commutator formula of Lemma 2 (25 random cases), Step 6, and Step 4 (ii) (12 random cases: `k = c(kappa)`, `kappa` unitary, the commutator with `c(b)`).
- `psi_n` for `n = 2,...,15` with the stated error bound; commutators and centrality in `K_0(Z/M)`.

**Small corrections (optional)**
- Step 4, "Good sets": density also uses that `X` has no isolated points (`G'` is infinite), so that the finite sets `p^-1 E_0` have empty interior.
- Step 4 (ii): say that the pieces are chosen small enough, which is possible because `m` has no atoms.
- Step 3: the generators `alpha_ij(X \ P,1)(H)` are redundant by (2).

**Not checked**
- Theorem A of Burton and Juschenko (taken as given), the literature and novelty statements, the first Attempts bullet, and the other claims named in the files. Used as standard facts: Tarski's theorem, simplicity of `SU_r` modulo its center, finite generation of `SL_3(Z[1/2])`.

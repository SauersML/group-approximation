---
rg: 2
id: houghton-polynomial-dehn-by-doubling-and-collecting-proof
kind: route
title: "The proof of Douglas and Mghirbi for three rays, extended to all n >= 3: a doubling endomorphism makes far transpositions commute at polynomial cost, and collecting a word leaves only a word in Coxeter generators"
target: houghton-groups-have-polynomial-dehn-function
requires: []
artifacts:
  - experiments/second-readings-2026-12-17/houghton_identities_check.py
---

**The idea.** The one expensive relation is that two transpositions far apart on a ray commute. It becomes cheap if one of them can
be written with a different ray, because it then commutes letter by letter with the other. An endomorphism that doubles every distance
compares the two ways of writing it in `log₂ n` steps, each of which multiplies the cost by a constant only.

**Credit.** For `n = 3` this is the proof of S. Douglas and N. Mghirbi, *Houghton's group H_3 has superpolynomial sofic profile*, Zenodo, doi:10.5281/zenodo.23027624 (29 September 2026), already in version 1.0.0:
the doubling endomorphism, the words `X_n` and `W_n` in the same `t` and `ρ`, the far commutators by passing to the second ray, the
collection behind a buffer, and the insertion into the normal form of Coxeter. They follow the scheme of S. R. Lee's exponential bound
(arXiv:1212.0257). What is added here is the collection with `n − 1` translations, that is, the passage from three rays to `n`.
*(Corrected 17 December 2026. The first version of this page, a few hours old, credited them only with the doubling. A third AI agent
read their text and found the rest: `research-reviews/zaremsky-1-24-houghton-dehn-function-third-reading.md`.)*

A longer argument, by the number of rays, is `houghton-polynomial-dehn-by-ray-count`.

**Conventions.** Permutations act on the right, `[x,y] = xyx⁻¹y⁻¹`. The set is `{1..n} × {1,2,…}`, ray `i` being
`{i} × N`. For `i = 2..n` let `g_i` move ray 1 into ray `i`: `(1,k) ↦ (1,k−1)` for `k ≥ 2`, `(1,1) ↦ (i,1)`,
`(i,k) ↦ (i,k+1)`, other rays fixed. Let `α = ((1,1),(1,2))`. For `n >= 3` these elements generate `H_n`, which is
finitely presented (Brown), and

- (R1) `[g_i,g_j] = α = α⁻¹` for `i ≠ j`;
- (R2) `g_i α g_i⁻¹ = g_j α g_j⁻¹ = ((1,2),(1,3))`.

Fix a finite presentation of `H_n` on these generators. It may be taken to contain a finite presentation of each subgroup
`⟨g_i,g_j,α⟩`, which is a copy of `H_3` on the rays `1,i,j`. So areas in `H_3` bound areas in `H_n`. `Area(w)` is the area
of a null-homotopic word, `C` denotes constants that depend on `n` only, and "`u = v` at cost `c`" means
`Area(uv⁻¹) ≤ c`.

Write `σ_k = g_2^k α g_2^{−k}` and `σ_k^{(i)} = g_i^k α g_i^{−k}`. For `k >= 0` both are the transposition
`((1,k+1),(1,k+2))`.

### Step 1. Doubling

In `H_3` write `a = g_2`, `b = g_3`. Let `H_3` act on `Y × {0,1}` through the first factor and identify this set with `Y`
by `(1,j,e) ↦ (1,2j−1+e)`, `(i,j,e) ↦ (i,2j−e)` for `i = 2,3`. Then `a` acts as `a²` and `b` as `b²`. So
`ψ: a ↦ a², b ↦ b², α ↦ [a²,b²]` is an endomorphism of `H_3`. If `K` is the largest area of the image of a defining
relator, then `Area(ψ(w)) ≤ K·Area(w)`.

### Step 2. The words X_n = b^{−n}a^n

Put `t = b⁻¹a`, `ρ = a⁻¹b⁻¹ab`. In `H_3`, `ρ = ((3,1),(2,1))` and `t` fixes ray 1, so `[α,t] = [α,ρ] = 1`. In the
free group on `a,b`:

- `X_{2n} = ψ(X_n)`, `X_{2n+1} = b⁻¹X_{2n}b·t`, `X_1 = t`;
- `b⁻¹tb = tρ`, `ψ(t) = tρt`, `ψ(ρ) = t⁻¹ · b⁻¹ρb · b⁻²ρb² · t · ρ · b⁻¹ρb`.

In `H_3` also `b⁻¹ρb = P` with `P = tρt⁻¹·ρ·tρt⁻¹`. Let `β` be the substitution `t ↦ tρ, ρ ↦ P` in words in `t,ρ`, and
let `Ψ` be the substitution `t ↦ tρt, ρ ↦ t⁻¹·P·β(P)·t·ρ·P`. They express conjugation by `b` and `ψ`, each at cost
`C` per letter. Define `W_1 = t`, `W_{2n} = Ψ(W_n)`, `W_{2n+1} = β(W_{2n})t`. Then:

- `|W_{2n}|, |W_{2n+1}| ≤ C|W_n|`, so `|W_n|` is bounded by a polynomial in `n`;
- `E(n) := Area(X_nW_n⁻¹)` satisfies `E(2n), E(2n+1) ≤ K·E(n) + C|W_n|`, so `E(n)` is bounded by a polynomial, since
  there are only `log₂ n` steps.

### Step 3. Changing the ray

`τ_k := b^kαb^{−k}` and `σ_k` agree in `H_3`, and `τ_kσ_k⁻¹` is freely conjugate to `[α,X_k]` up to `α² = 1`. Since `α`
commutes with `t` and `ρ`,

`U(k) := Area(τ_kσ_k⁻¹) ≤ C + 2E(k) + C|W_k|`,

a polynomial bound. The same bound holds for each pair of rays: `σ_k^{(i)} = σ_k^{(j)}` at cost `U(k)`.

### Step 4. Far transpositions commute at polynomial cost

For `m >= 2` conjugate `[σ_0,σ_m]` by `a²`: it becomes `[σ_{−2},σ_{m−2}]`, where `σ_{−2} = a⁻²αa² = ((2,1),(2,2))` lies on
ray 2. Replace `σ_{m−2}` by `τ_{m−2} = b^{m−2}αb^{−(m−2)}`. The letter `b` and `α` commute with `σ_{−2}`. So

`A(m) := Area([σ_0,σ_m]) ≤ 2U(m−2) + C·m`.

By conjugation `Area([σ_i,σ_j]) = A(|i−j|)`. The relations `σ_i² = 1` and `(σ_iσ_{i+1})³ = 1` cost `C`.

### Step 5. Collecting a word

Let `w` be a word of length `x` with `w = 1` in `H_n`. The exponent sum of every `g_i` in `w` is 0. For
`m ∈ {0..2x}^{n−1}` put `s(m) = g_2^{m_2}⋯g_n^{m_n}`. Three rules move a letter from the right of `s(m)` to the left:

1. `s(m)·α = σ_z·s(m)` with `z = m_2+…+m_n`. Indeed `s(m)αs(m)⁻¹` has `σ^{(n)}_{m_n}` in the middle. Turn it into
   `σ^{(n−1)}_{m_n}`, absorb `g_{n−1}^{m_{n−1}}`, and go on. Cost `≤ n·max_{k ≤ 2nx}U(k)`.
2. By (R1), `g_j^q g_i g_j^{−q} = σ^{(j)}_{q−1}⋯σ^{(j)}_1σ^{(j)}_0·g_i` at cost `C·q`. Use this for `j = n, n−1, …, i+1`,
   and move each `σ^{(j)}_k` to the left as in rule 1. This gives `s(m)g_i = (product of at most 2nx letters σ_k)·s(m+e_i)`,
   with all `0 ≤ k ≤ 2nx`, at cost `≤ C·x·(1+max_{k ≤ 2nx}U(k))`.
3. If `m_i >= 1`, rule 2 for `s(m−e_i)`, read backwards, moves `g_i⁻¹`.

Start with `h = s(x,…,x)`. Along `w` every `m_i` stays in `[0,2x]`, and it returns to `x` at the end. So
`h w h⁻¹ = v` at cost `C·x²·(1+max_{k ≤ 2nx}U(k))`, where `v` is a word of at most `C·x²` letters `σ_k`, `0 ≤ k ≤ 2nx`.

### Step 6. A word in Coxeter generators

`v = 1` in the symmetric group on `N+2` points, `N = 2nx`. Every element has the normal form `c_0c_1⋯c_N`, where `c_k` is empty
or a run `σ_kσ_{k−1}⋯σ_j`. Multiply a run `c_k = σ_k⋯σ_j` by a letter `σ_i` with `i ≤ k`:

- `i < j−1`: `σ_i` passes to the left, `≤ N` commutations;
- `i = j−1`: the run gets longer;
- `i = j`: the last letter cancels, one relation;
- `i > j`: `c_kσ_i = σ_{i−1}c_k`, by `≤ N` commutations and one braid relation.

So a letter is absorbed after at most `C·N²` moves, and `v` is reduced to the empty normal form by `C·x²·x²` moves. Each
costs at most `C(1+A*(N))`, `A*(N) = max_{2 ≤ m ≤ N}A(m)`.

**Result.** `δ_{H_n}(x) ≤ C·x²(1 + max_{k ≤ 2nx}U(k)) + C·x⁴(1 + A*(2nx))`, a polynomial for every `n >= 3`. ∎

**Checks.** An AI agent wrote this text on 17 December 2026. Two others checked it by hand: `research-reviews/houghton-polynomial-dehn-by-doubling-and-collecting-proof.md` and `research-reviews/zaremsky-1-24-houghton-dehn-function-third-reading.md`.
No human expert has read it. The program `experiments/second-readings-2026-12-17/houghton_identities_check.py` tests the identities in small cases. The
exponent was not worked out.

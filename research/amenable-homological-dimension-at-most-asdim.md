---
rg: 2
id: amenable-homological-dimension-at-most-asdim
kind: claim
title: The rational homological dimension of an amenable group is at most its asymptotic dimension
---

**Status (16 December 2026).** Complete written proof below, read line by line and found correct by ga-arithmetic, and read and found correct by qi-reader-3. For trivial coefficients the theorem is short from print, see "What this builds on"; for arbitrary
coefficients we found it nowhere. The inequality itself was proposed before, see "Where the question comes from". The method is not new: see "What this builds on".

**Theorem.** *Let `G` be a countable amenable group with `asdim G <= n`, and let `k` be a field of characteristic 0. Then
`H_j(G; M) = 0` for every `kG`-module `M` and every `j > n`. In short, `hd_k(G) <= asdim G`.*

`asdim` is the asymptotic dimension for a proper left invariant metric on `G`. No finiteness condition on `G` is needed.

**Corollary 1.** *Let `G` be amenable of type `FP_∞` over `k` with `asdim G = n` finite. Then `k` has a resolution of length at most
`n` by finitely generated projective `kG`-modules. In particular `cd_k(G) <= n`.*

**Corollary 2.** *Let `kG` be right Noetherian, `char k = 0`, and `asdim G = n` finite. (Then `G` is amenable, by Kropholler and Lorensen, arXiv:1901.10001, Corollary B.) Then the global dimension of `kG` is at most
`n`, and `cd_k(H) <= n` for every subgroup `H` of `G`.*

**Corollary 3.** *For every countable elementary amenable group, `asdim G = hd_Q(G) = h(G)`, the Hirsch length.* See `elementary-amenable-asdim-equals-hirsch-length`; observed by ga-arithmetic.

**Corollary 4.** *Every countable amenable group has `cd_Q(G) <= asdim G + 1`.* For countable groups `cd_Q <= hd_Q + 1` (Bieri). The additive group of the rational numbers shows that the 1 is needed.

Why it is useful. Type `FP_∞` alone does not give finite dimension: Thompson's group `F` is torsion-free of type `F_∞` and has infinite
cohomological dimension. The usual way out is Kropholler's class of groups that act on finite-dimensional contractible complexes.
Here a coarse condition replaces the complex. It passes to all subgroups.

## Proof of the theorem

It is enough to treat `k = Q`, because `H_j(G; M)` does not change if `M` is regarded as a `QG`-module. And
`H_j(G; M) ⊗_Q R = H_j(G; M ⊗_Q R)`, so we may take `k = R`, the real numbers.

**Notation.** `B` is the space of functions `G -> R` with only finitely many values, with `(gφ)(h) = φ(g^{-1}h)`.
Let `O_j = R[G^{j+1}]` be the ordered chains of the simplex with vertex set `G`, with the diagonal action, and let
`e_j = (1/(j+1)!) Σ sgn(σ) σ` be the antisymmetrization. The maps `e_j` commute with the boundary, with `G` and with all maps of the vertex set, and
`e_j` kills every tuple with a repeated entry. So `A_j = e_j O_j` is a complex of projective `RG`-modules, a direct summand of `O`, and it
resolves `R`.

For a finite symmetric set `E` containing 1, call `(g_0,...,g_j)` an *`E`-tuple* if `g_a^{-1} g_b` is in `E` for all `a, b`. The `E`-tuples span
subcomplexes `O(E)` and `A(E) = e O(E)`, and `A` is the union of the `A(E)`.

**Step 1: chains with infinite support.** *For every `RG`-module `M` the coinvariants of `M ⊗ B ⊗ O_j(E)` are naturally the space
`K_j(E)` of all functions `c` from the `E`-tuples to `M` such that `g_0^{-1} c(g_0,...,g_j)` takes only finitely many values.*

Send `m ⊗ φ ⊗ τ` to the infinite chain `Σ_h φ(h) h^{-1}(m ⊗ τ)`. This is invariant under `G` and compatible with the boundary.
The `E`-tuples form a free `G`-set with finitely many orbits, represented by the tuples `y` with `g_0 = 1`. So the
coinvariants are the sum over `y` of copies of `M ⊗ B`, which is the space of functions `G -> M` with finitely many values. The
element `m ⊗ φ ⊗ y` goes to the function `g -> g^{-1} c(gy) = φ(g^{-1}) m`. This is an isomorphism. The boundary is defined on `K(E)`
because every tuple is a face of at most `(j+2)|E|` others, and because changing the first vertex multiplies by an element of the finite set `E`.

Hence `H_j(G; M ⊗ B)` is the direct limit over `E` of the homology of `e K(E)`.

**Step 2: vanishing.** *`H_j(G; M ⊗ B) = 0` for `j > n`.*

Let `c` in `e K_j(E)` be a cycle, `j > n`. Because `asdim G <= n`, there is a cover of `G` by uniformly bounded sets `U_α` such that every point lies
in at most `n + 1` of them and every set `gE` lies in one of them. Choose for each `g` an index `α(g)` with `gE ⊂ U_{α(g)}`, choose a point `p_α`
in each `U_α`, and put `f(g) = p_{α(g)}`. There is a finite set `F` with `f(g)` in `gF` for all `g`.

- Let `(g_0,...,g_j)` be an `E`-tuple. Then `g_0` lies in `g_a E ⊂ U_{α(g_a)}` for every `a`. So at most `n + 1` different indices occur
  among `α(g_0),...,α(g_j)`. As `j > n`, two of the points `f(g_a)` are equal, and `e` kills `(f(g_0),...,f(g_j))`.
- So `f_* c = f_* e c = e f_* c = 0`.
- The prism operator `D(g_0,...,g_j) = Σ_a (-1)^a (g_0,...,g_a, f(g_a),...,f(g_j))` satisfies `∂D + D∂ = ±(f_* - id)`. Both `f_*` and `D` map `K(E)` into
  `K(E')` for a larger finite `E'`: they move points by elements of `F`, only boundedly many tuples go to the same tuple, and sums of boundedly many
  elements of a finite set lie in a finite set.
- So `c = ±∂(Dc)` in `K(E')`, and `c = e c = ±∂(e D c)`.

**Step 3: the mean.** `G` is amenable, so there is a left invariant finitely additive probability measure `μ` on `G`. Integration
`B -> R` is `G`-equivariant, and it is 1 on the constant function 1. So `R` is a direct summand of `B` as an `RG`-module, and `M` is a
direct summand of `M ⊗ B`. By Step 2, `H_j(G; M) = 0` for `j > n`. ∎

**Proof of the corollaries.** If `k` is of type `FP_∞`, take a resolution by finitely generated projectives. By the theorem the `n`-th syzygy is flat, and it is
finitely presented, so it is projective. For Corollary 2 let `M` be a finitely generated right module. Then `Tor_j(M, N) = H_j(G; M ⊗ N)`
with the diagonal action, so `M` has flat dimension at most `n`, and as `kG` is Noetherian its projective dimension is at most `n`.
A subgroup `H` has `asdim H <= n`, is amenable, and `kH` is right Noetherian because `kG` is free over `kH`. ∎

## Checks

- `C_2 ≀ Z`: `asdim = 1` and `hd_Q = 1`. An infinite locally finite group: both are 0. `BS(1,2)`: both are 2. Virtually polycyclic groups: both are the Hirsch length.
- Characteristic 0 is used twice: to split off `A` from `O`, and in Step 3. In characteristic `p` there is no mean with values in the field, and the
  statement fails: finite `p`-groups have `asdim = 0` and infinite dimension over a field of characteristic `p`.
- Amenability is used only in Step 3. Without it the proof shows that `M ⊗ B` has no homology above `asdim G`.

## What it says about open pages here

- `amenable-f-infinity-groups-have-finite-vcd`: over `Q` the answer is yes for all amenable groups of type `FP_∞` over `Q` with finite asymptotic dimension. It says
  nothing on `F`, whose asymptotic dimension is infinite.
- `noetherian-group-rings-of-finite-nagata-dimension`: the use for which it was made.

## Where the question comes from

A. Engel and M. Marcinkowski, *Burghelea conjecture and asymptotic dimension of groups*, arXiv:1610.10076. Their Conjecture 3.16 says that `hd_Q(G)` is finite if `asdim G` is finite, and Remark 3.17 proposes the inequality `hd_Q(G) <= asdim G`, for all discrete groups.
They quote Dranishnikov: `cd(G) <= asdim G` if `G` is finitely presented and `BG` is finitely dominated. The page proves their inequality for countable amenable groups.

## What this builds on

- *The case of trivial coefficients.* C. Bönicke, C. Dell'Aiera, J. Gabe and R. Willett, arXiv:2104.05885, Corollary 5.7: uniformly finite homology of a space of bounded geometry vanishes above its asymptotic dimension. For a countable group it is `H_n(G; l^∞(G, Z))`. With the retraction by the mean (Blank and Diana,
  arXiv:1309.6097, Proposition 3.1) this gives `H_n(G; Q) = 0` for amenable `G` and `n > asdim G`. Step 2 above is the same vanishing with coefficients in any module `M`, and Step 3 the same retraction. The gain is the full homological dimension: `BS(1,2)` has `hd_Q = 2` but `H_2(G; Q) = 0`.
- Y. Shalom, Acta Math. 192 (2004), and R. Sauer, *Homological invariants and quasi-isometry*, arXiv:math/0312129: the invariant mean as a
  retraction of bounded functions, used to compare homological dimensions of amenable groups under uniform embeddings.
- J. Block and S. Weinberger: uniformly finite homology. M. Blank and F. Diana, arXiv:1309.6097: ordinary homology of an amenable group inside
  uniformly finite homology.
- Maps to nerves of covers are Gromov's and Roe's way to use asymptotic dimension.

## Next question

Is `hd_Q(G) <= asdim G` true for every countable group? This is the question of Engel and Marcinkowski. Step 2 needs no hypothesis. A group of finite asymptotic dimension has property A, but this gives only almost
invariant functions with values in `l^1(G)`, and no retraction of `B` onto the constants.

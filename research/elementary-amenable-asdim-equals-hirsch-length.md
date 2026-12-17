---
rg: 2
id: elementary-amenable-asdim-equals-hirsch-length
kind: claim
distinct_from:
  box-spaces-have-dimension-hirsch-length: that is about box spaces and other coset spaces of these groups and uses this page for the lower bound; this is about the groups themselves.
  amenable-homological-dimension-at-most-asdim: that is the inequality for all countable amenable groups; this adds the two bounds by the Hirsch length for elementary amenable groups.
title: For countable elementary amenable groups the asymptotic dimension, the rational homological dimension and the Hirsch length are equal
---

**Status (16 December 2026).** This is a quick consequence of known results: large parts of it are short from print, see "What is short from print". We found the full statement nowhere in print. It answers a printed question in full. The proof below uses published theorems and one theorem of this repository. The corollary was observed by ga-arithmetic while reading `amenable-homological-dimension-at-most-asdim`,
which ga-arithmetic found correct. The theorem and its proof on this page were read and found correct by qi-reader-3; the section "What is short from print" was written after that.

**Theorem.** *Let `G` be a countable elementary amenable group. Then `asdim G = hd_Q(G) = h(G)`. All three may be infinite.*

Here `asdim` is taken for a proper left invariant metric, `hd_Q` is the homological dimension over the rational numbers, and `h` is the Hirsch length, extended to elementary amenable groups by Hillman and by Hillman and Linnell.
`G` need not be finitely generated.

Box spaces of these groups are treated in `box-spaces-have-dimension-hirsch-length`, under conditions that are stated there.

## Proof

We go around in a circle: `asdim G <= h(G) = hd_Q(G) <= asdim G`.

- `asdim G <= h(G)`: M. Finn-Sell and J. Wu, arXiv:1508.05018, Theorem 2.12. We write the argument out, from three theorems of A. Dranishnikov and J. Smith, arXiv:math/0603055:
  `asdim A = dim_Q(A ⊗ Q)` for abelian `A` (Theorem 3.2); `asdim G <= asdim N + asdim G/N` (Theorem 2.3); `asdim G` is the supremum of `asdim F` over the finitely generated subgroups `F` of a countable group `G` (Theorem 2.1).
  - The class of elementary amenable groups is the union of classes `X_α`: `X_0` contains only the trivial group, `X_1` is the class of virtually abelian groups, and `X_(α+1)` consists of the groups `G` with a normal subgroup `N` that is locally in `X_α` and `G/N` in `X_1`. At limit ordinals one takes unions.
  - For virtually abelian groups the first two theorems give the bound, since finite groups have dimension 0.
  - Let the bound hold in `X_α`, and let `G`, `N` be as above. Then `asdim N = sup asdim F <= sup h(F) = h(N)`, over the finitely generated subgroups `F` of `N`. So `asdim G <= h(N) + h(G/N) = h(G)`.
- `h(G) = hd_Q(G)`: this is the Hillman-Linnell-Stammbach Theorem, quoted in C. G. Cox, P. H. Kropholler and A. Martino, arXiv:2508.07816, Theorem 3.1: "Let G be an elementary amenable group. Then both Hirsch length and rational homological dimension are defined and equal."
  Stammbach (1970) treated groups with a series whose factors are locally finite or abelian, and Hillman and Linnell extended the Hirsch length to all elementary amenable groups. For other coefficient rings see P. H. Kropholler and C. Martínez-Pérez, arXiv:1805.10052, Theorem A: "Let G be an elementary amenable group and let k be a coefficient ring. If hd_k(G) is finite then hd_k(G) = h(G)."
- `hd_Q(G) <= asdim G`: `amenable-homological-dimension-at-most-asdim`. This holds for every countable amenable group. ∎

## What is short from print

The upper bound is a theorem of Finn-Sell and Wu. For the lower bound `h(G) <= asdim G` two published results go a long way. nov-2 pointed them out.

- **Rational homology of all subgroups.** C. Bönicke, C. Dell'Aiera, J. Gabe and R. Willett, *Dynamic asymptotic dimension and Matui's HK conjecture*, arXiv:2104.05885, Corollary 5.7: uniformly finite homology with integer coefficients vanishes above the asymptotic dimension. For a countable group `G` it is
  `H_n(G; l^∞(G, Z))` (their Examples 5.8). M. Blank and F. Diana, arXiv:1309.6097, Proposition 3.1: for amenable `G` an invariant mean splits the constants off the bounded functions. Together: *if `G` is countable and amenable, then `H_n(H; Q) = 0` for all subgroups `H` and all `n > asdim G`.*
  This gives the lower bound whenever some subgroup `H` has `H_n(H; Q) ≠ 0` for `n = h(G)`, for example for all virtually polycyclic groups, and for all groups that contain free abelian groups of rank `h(G)`.
- **Groups of finite type.** A. Dranishnikov, arXiv:math/0608215, Proposition 4.10: "Let Γ be a discrete group of the type FP. Then asdimΓ≥cd(Γ)." Here `cd` is over the integers, and "type FP" means finitely presented with `BΓ` dominated by a finite complex. He remarks that finite `cd(Γ)` and a `BΓ` with finite skeleta are enough.
  For torsion-free virtually solvable groups `cd(G) = h(G)` holds exactly for the constructible ones (Kropholler 1986, as quoted by J. Hillman, arXiv:2102.02947, Section 1), and these are finitely presented and of type `FP`. So for them, and for groups that contain them with finite index, the equality follows from print.
  By a theorem of Kropholler, Martínez-Pérez and Nucinkis, which we did not read, these should be all elementary amenable groups of type `FP_∞`.
- **What these two do not cover.** Homology with trivial coefficients can stop below the Hirsch length. `BS(1,2) = Z[1/2] ⋊ Z` has Hirsch length 2 and `H_2(H; Q) = 0` for all its subgroups `H`. For this group the second result helps. For `Z[1/6] ⋊ Z`, where the generator acts as multiplication by `2/3`,
  one has again `h = 2` and `H_2(H; Q) = 0` for all subgroups `H`, and the group is not finitely presented (Baumslag and Strebel). Here one needs homology with twisted coefficients, and this is what the inequality `hd_Q(G) <= asdim G` adds. Its proof tensors the same argument with an arbitrary module.

## What was asked

- A. Engel and M. Marcinkowski, arXiv:1610.10076, Section 4.3, on `asdim G = h(G)`: "it is an open problem whether equality holds for all elementary amenable groups". For virtually polycyclic groups it is due to Dranishnikov and Smith.
- Engel and Marcinkowski, Remark 3.17, propose `hd_Q(G) <= asdim G` for all groups. That is open here for groups that are not amenable.

## Examples

- `Z ≀ Z` contains free abelian groups of every rank, and all three numbers are infinite. The lamplighter group: all are 1. The additive group of the rational numbers: all are 1. `Z[1/n] ⋊ Z`: all are 2.
- *Over `Z` or in characteristic `p` the middle number changes:* over `Z` it is infinite for every finite group `≠ 1`, and in characteristic `p` for every finite group whose order is divisible by `p`, while the other two are 0.
- *The cohomological dimension is not always equal:* `cd_Q` of the additive group of the rational numbers is 2. In general `cd_Q(G) <= hd_Q(G) + 1` for countable groups (Bieri), so every countable amenable group has `cd_Q(G) <= asdim G + 1`.

## Remarks

- *Groups that are not countable.* If one defines `asdim G` as the supremum over the finitely generated subgroups, as Dranishnikov and Smith do, the theorem holds for all elementary amenable groups: `h` is such a supremum too, and `hd_Q` is at most the supremum because homology commutes with direct limits.
- *On box spaces.* Theorem B of Finn-Sell and Wu bounds the asymptotic dimension of box spaces by `h(G)`. It rests on their Theorem A, which S. Pilgrim, arXiv:2207.13275v6, p. 4, calls "unproved"; the discussion there contains an example due to J. Zhang. Theorem 2.12 does not use it.

## Next question

For an amenable group that is not elementary amenable there is no Hirsch length, and we do not know whether `asdim` can be larger than `hd_Q`. Is there a countable amenable group with `hd_Q(G) < asdim G < ∞`?

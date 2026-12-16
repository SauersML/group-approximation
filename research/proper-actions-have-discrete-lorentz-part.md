---
rg: 2
id: proper-actions-have-discrete-lorentz-part
kind: claim
title: In a proper action on R^3 times Lorentz space with linear parts dense in SL_3 x SO(2,1) the Lorentz part is discrete and faithful
---
**Setting.** `R^{2,1}` is `R^3` with the form `⟨v, v'⟩ = v_1v'_1 + v_2v'_2 - v_3v'_3`, and `SO°(2,1)` is the identity component of its isometry group. A group `Γ` acts on the six-dimensional space `X` with coordinates `y in R^3`, `v in R^{2,1}` in one of the two forms

* (I) `γ(y, v) = (A_γy + a_γ, B_γv + f_γ(y))`,
* (II) `γ(v, y) = (B_γv + b_γ, A_γy + f_γ(v))`,

with `B_γ in SO°(2,1)`, `A_γ = χ(γ)A'_γ`, `χ(γ) > 0`, `A'_γ in SL_3(R)`, and polynomial maps `f_γ` of any degree. Affine actions on `R^6` with such linear parts are the case of degree at most `1`.

**Statement.** Suppose that `Γ` is torsion-free and acts properly discontinuously, that the pairs `(A'_γ, B_γ)` are Zariski dense in `SL_3(R) × SO(2,1)`, and that `γ ↦ (A'_γ, B_γ)` is injective. Then `γ ↦ B_γ` is injective, and its image is a discrete subgroup of `SO°(2,1)`.

**Consequence.** If `Γ` is also finitely generated, it is a free group or the fundamental group of a closed surface. So its cohomological dimension is at most `2`, and the quotient `Γ\X` is not compact.

**Relation to the literature.** For affine actions with compact quotient the consequence is Proposition 6.10 of Abels, Margulis and Soifer, https://arxiv.org/abs/2011.12788, the last step of their theorem in dimension `6`. They use the compact quotient to find two elements with opposite signs. Here the opposite signs come from an element `w` whose Lorentz part is a rotation or trivial: for hyperbolic `g`, the elements `gw^k` and `g^{-1}w^k` have opposite signs for suitable large `k`. Compactness is not used. By Remark 4 of the same paper there are proper affine actions of this kind without compact quotient.

That the pairs `(A'_γ, B_γ)` form a discrete subgroup of the product follows from Auslander's theorem (Raghunathan, *Discrete subgroups of Lie groups*, Theorem 8.24) if `Γ` meets the radical of its Zariski closure trivially. The new part concerns the second factor alone.

The analogous fact for `R^{2,1}` alone is known from Fried and Goldman, Adv. Math. 47 (1983), 1–49. We did not find the statement above, or this way of producing opposite signs, in print (searches on 2026-12-16).

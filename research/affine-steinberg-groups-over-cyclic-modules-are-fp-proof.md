---
rg: 2
id: affine-steinberg-groups-over-cyclic-modules-are-fp-proof
kind: route
title: Recover all translations as commutators of root elements with n module generators, using a spare index for each relation
target: affine-steinberg-groups-over-cyclic-modules-are-fp
requires:
  - steinberg-groups-of-fp-rings-are-fp-in-rank-five
---

`[u,v] = uvu^(-1)v^(-1)`. Let `Q` be the group given by the displayed presentation. The relations hold in
`P_0 = (R/J)^n ⋊ St_n(R)` when `p_a` is the translation by `1 + J` in row `a`. There `[x_ab(r), p_b]` is the
translation by `r + J` in row `a`, and `x_ab(r)` fixes `p_c` for `c ≠ b`. So there is a homomorphism `f : Q -> P_0`.
We build its inverse. All computations below are in `Q`.

**1. `[x_ab(r), p_c] = 1` for all `r ∈ R` and `c ≠ b`.** Let `C ⊆ R` be the set of `r` for which this holds for all
`a ≠ b` and `c ≠ b`. It is an additive subgroup containing `F`. If `r, s ∈ C`, choose `h ∉ {a,b,c}`, which is
possible since `n >= 4`. Then `x_ab(rs) = [x_ah(r), x_hb(s)]`, and both factors commute with `p_c`. So `C` is a
subring containing `F`, and `C = R`.

**2. Independence of the column.** For `a ≠ b` put `w_ab(r) = [x_ab(r), p_b]`. If `h ∉ {a,b}`, then `w_ab(r)`
commutes with `p_h`, by step 1 and commutation of the `p`'s. Put `X = x_ah(r)`, `Y = x_hb(1)`, `Z = x_ab(r)`. Then
`XY = ZYX`. Here `X` fixes `p_b`, `Y p_b Y^(-1) = p_h p_b`, `Z` fixes `p_h`, `X p_h X^(-1) = w_ah(r) p_h` and
`Z p_b Z^(-1) = w_ab(r) p_b`. Conjugating `p_b` by both sides gives `w_ah(r) p_h p_b = p_h w_ab(r) p_b`. As
`w_ab(r)` commutes with `p_h`, `w_ah(r) = w_ab(r)`. Write `w_a(r)` for the common value.

**3. Commutations.**
- `w_a(r)` commutes with `p_c` for every `c`: compute it with a column `b ∉ {a,c}` and use step 1.
- `w_a(r)` commutes with `x_cd(s)` whenever `d ≠ a`: use a column `b ∉ {a,c,d}`. Then `x_ab(r)` commutes with
  `x_cd(s)` because `b ≠ c` and `a ≠ d`, and `p_b` commutes with `x_cd(s)` because `b ≠ d`.
- `w_a(r)` commutes with `w_c(s)` for all `a, c`, equal or not: write `w_c(s) = [x_cb(s), p_b]` with `b ∉ {a,c}` and
  use the two previous items.

**4. Additivity.** `[uv,p] = u[v,p]u^(-1)[u,p]` and step 3 give `w_a(r+s) = w_a(r) w_a(s)`. Also `w_a(1) = p_a`.

**5. Remaining conjugations.** Let `c ≠ a` and choose `b ∉ {a,c}`. Put `X = x_ca(s)`, `Y = x_ab(r)`,
`Z = x_cb(sr)`. Then `X` fixes `p_b` and `XYX^(-1) = ZY`. So
`X w_a(r) X^(-1) = [ZY, p_b] = Z w_a(r) Z^(-1) w_c(sr) = w_a(r) w_c(sr)`. The last step uses step 3, since the
column `b` of `Z` is not `a`.

**6. Module relations.** For `d ∈ D` the last relation says `w_a(d) = 1` for all `a`. Given `c` and `s ∈ R`, choose
`a ≠ c` and conjugate `w_a(d) = 1` by `x_ca(s)`. Step 5 gives `w_c(sd) = 1`. By step 4, `w_c` vanishes on `J`.

**7. Inverse.** By steps 3, 4 and 6, `(r_a + J)_a ↦ ∏_a w_a(r_a)` is a homomorphism `(R/J)^n -> Q`. By steps 3 and
5 it is equivariant for `St_n(R)`. With `St_n(R) -> Q` it defines `g : P_0 -> Q`. Then `gf = id` on the generators
`St_n(R)` and `p_a = w_a(1)`, and `fg = id` on `St_n(R)` and on every translation. So `f` is an isomorphism, and
`P_0` is finitely presented. ∎

**Corollary.** Let `Y` be a finite generating set of the algebra `B`.
- *`R` is a finitely presented ring.* Take a finite presentation of `B`, a second copy with reversed products, the
  commutators of generators of the two copies, and `p·1 = 0`. By the universal property of the tensor product this
  presents `B ⊗_k B^op`. (Over the prime field `k`, a unital `k`-algebra presentation is a ring presentation plus
  `p·1 = 0`.)
- *`B ≅ R/J` with `J` finitely generated.* Put `d_b = b ⊗ 1 - 1 ⊗ b^op` and `J = Σ_(y∈Y) R d_y`. Each `d_y`
  annihilates `1_B`. The identity `d_(bc) = (b ⊗ 1) d_c + (1 ⊗ c^op) d_b`, additivity, and `d_1 = 0` give
  `d_b ∈ J` for all `b ∈ B`. Multiplying `d_b` on the left by `a ⊗ 1` gives `a ⊗ b^op ≡ ab ⊗ 1` modulo `J`. So every
  `r ∈ R` is congruent to `(r·1_B) ⊗ 1` modulo `J`. Hence the kernel of the surjection `R -> B`, `r ↦ r·1_B`, is
  exactly `J`.
- `St_n(R)` is finitely presented for `n >= 5` by `steinberg-groups-of-fp-rings-are-fp-in-rank-five`. Apply the
  statement. ∎

*Check of the identity.* `(b⊗1)(c⊗1 - 1⊗c^op) + (1⊗c^op)(b⊗1 - 1⊗b^op) = bc⊗1 - 1⊗c^op b^op = bc⊗1 - 1⊗(bc)^op`,
because `c^op b^op = (bc)^op`.

**Credit.** The argument is that of the source cited in the claim, rewritten with every step checked.

---
rg: 2
id: boone-higman-compiler-never-runs-the-decider-proof
kind: route
title: Every step of the finite algebraic envelope is a computation on program texts, and the coding map has a formula that does not evaluate the normal form function
target: boone-higman-compiler-never-runs-the-decider
requires:
  - bounded-compiler-for-fp-monoids
  - mutually-encoding-monoid-pairs-exist
  - fp-algebra-mapping-into-its-simple-subalgebra
  - affine-steinberg-groups-over-cyclic-modules-are-fp
  - steinberg-groups-of-fp-rings-are-fp-in-rank-five
  - decidable-groups-lie-in-fp-two-transitive-groups
  - twisted-bt-presentation-for-two-transitive-actions
---

The construction is the one in the proofs of the required claims. We refer to those proofs, not only to their statements:
`mutually-encoding-monoid-pairs-exist-proof` (called **[MP]**), `fp-algebra-mapping-into-its-simple-subalgebra-proof`
(**[AL]**) and `decidable-groups-lie-in-fp-two-transitive-groups-proof` (**[2T]**). At each step we give (a) what is
computed, for every input `(k,e)`, and (b) what it is if `(k,e)` is valid. Nothing in (a) runs `e`. "Word in" means a word
written down explicitly.

**Step 1. The auxiliary group.** [2T], step 1, uses `Ĝ = ⟨G × G, s | s(g,g)s^(-1) = (1,g)⟩`. Let `Z` be the alphabet of the
`4k+2` letters `(g_i,1)^(±1)`, `(1,g_i)^(±1)`, `s^(±1)`.
- (a) From `(k,e)` compute an index `ê` of the following program: on a `Z`-word perform Britton reduction, using `e` to
  decide the equality `a = b` and the equality `a = 1` in `G`. Writing down this program does not run it.
- (b) If `(k,e)` is valid, `ê` decides the word problem of `Ĝ` for the generators `Z`.

**Step 2. The monoid presentation.** [MP] defines a partial function `F(η,w)`, in which the class of a `Z`-word is found with
`ê`.
- (a) An index of `F` as a function of two variables is computable from `ê`. By the uniform recursion theorem an index `η`
  with `f_η(w) = F(η,w)` for all `w` is computable from it. From `η` the compiler `bounded-compiler-for-fp-monoids` computes
  the finite monoid presentation `K = K_η` without running `f_η`. The number `D` and the codes `C(v)` of `Y`-words and
  `Z`-words depend only on the sizes of the alphabets, so they are computed too.
- (b) If `(k,e)` is valid, these are the objects of [MP] for the group `Ĝ`.

**Step 3. The coding map without evaluation.** For a valid pair, [MP], step 7, uses the map `c : H -> K`,
`c([w]) = raw(f(w))`. This formula runs `f`. But part (d) of `bounded-compiler-for-fp-monoids` with `v = ε` (formula (33) of
the preprint) gives, in `K`,

    raw(w) raw(ε) = raw(f(w))      for all w ∈ Σ*.                                                    (1)

Indeed `N_η(raw(w)raw(ε)) = raw(f(w)) = N_η(raw(f(w)))`, by (d) and (a) of that claim. So `c([w])` is given by the word
`raw(w)raw(ε)`, which is written down from `w`. For `ζ` and `ε`, which are normal, it is also given by `raw(ζ)` and `raw(ε)`.

**Step 4. The algebra.** Let `B` be the unital `F_2`-algebra with generators `X_η`, the relations of `K_η` and `Ω = 0`, as in
[AL], step 1. Let `u, v, u^(-1), v^(-1), e_0, e_1` be the letters for the generators of the monoid `P`.
- (a) For a letter `x ∈ X_η` and for the empty word put

      φ(x) = raw(C(x e_0)) raw(ε) + raw(C(x e_1)) raw(ε),      p = raw(C(e_0)) raw(ε) + raw(C(e_1)) raw(ε),             (2)

two noncommutative polynomials in the letters of `X_η`. Extend `φ` to words by `φ(x_1⋯x_l) = φ(x_1)⋯φ(x_l)` for `l >= 1`. For
a `Z`-word `h` put

      ν(h) = 1 + raw(ε) + raw(C(h)) raw(ε).                                                          (3)

- (b) For a valid pair these are the elements `φ(x)`, `p = φ(1)` and `ν(h) = 1 - e + ι(h)` of [AL] and [2T] (there `e` is the
  identity of `A`). By [AL], step 6, `φ(b) = i(ρ(b ⊗ (e_0 - e_1)))`. For `b = x ≠ Ω` in `K` this is
  `i([C(xe_0)]) - i([C(xe_1)])`, and `i([w]) = c([w]) - c(ζ)`, so (1) gives (2) in characteristic 2. For `x = Ω` in `K`,
  `φ(x) = 0`, and (2) gives `0` as well, because `[C(xe_0)] = [C(xe_1)] = ζ` in `H`. The identity of `A` is `c(1) - c(ζ)`,
  and `ι(h) = i([C(h)]) = c([C(h)]) - c(ζ)`. So `ν(h) = 1 - c(1) + c([C(h)])`, which is (3).

**Step 5. The ring and the affine Steinberg group.** Let `R = B ⊗ B^op`, a ring with generators `x ⊗ 1`, `1 ⊗ x^op`,
`x ∈ X_η`.
- (a) A finite ring presentation of `R` is written down from that of `B` (corollary in
  `affine-steinberg-groups-over-cyclic-modules-are-fp`). `steinberg-groups-of-fp-rings-are-fp-in-rank-five` gives an explicit
  finite presentation of `St_6(R)` with generators `y_ij(u)`, `u ∈ {1} ∪ {x ⊗ 1, 1 ⊗ x^op}`. For a noncommutative polynomial
  `r` in the ring generators let `X_ij(r)` be a word in the `y_ij(u)` obtained by writing monomials as iterated commutators;
  it represents `x_ij(r)`. The finite set `D_0 = {x ⊗ 1 - 1 ⊗ x^op}` generates the left ideal `J` with `R/J = B`. The
  explicit presentation in `affine-steinberg-groups-over-cyclic-modules-are-fp` then gives a finite presentation of
  `Γ_0 = B^6 ⋊ St_6(R)` with generators `y_ij(u), p_1, …, p_6`. This step is correct for every finitely presented algebra
  `B`, so it needs no validity.
- (b) For a valid pair `Γ_0` is the group of [2T], step 3.

**Step 6. The two-transitive group.** Let `ψ(1) = p ⊗ p^op`, `ψ(x ⊗ 1) = φ(x) ⊗ p^op`, `ψ(1 ⊗ x^op) = p ⊗ φ(x)^op`, written
as polynomials in the ring generators.
- (a) Let `Γ` be given by the presentation of `Γ_0`, a new generator `t` and the relations

      t^(-1) y_ij(u) t = X_ij(ψ(u)),        t^(-1) p_a t = [X_ab(p ⊗ 1), p_b]    (one b ≠ a for each a).                    (4)

This is a finite presentation. Let `Y_0` be the set of all `y_ij(u)` and `t`.
- (b) For a valid pair `Γ` is the group of [2T], step 5. The right sides of (4) are `Θ(y_ij(u))` and `Θ(p_a)`: `Θ(p_a)` is
  the translation by `φ(1) = p` in the coordinate `a`, and `[x_ab(r), p_b]` is the translation by `r·1_B` in the coordinate
  `a`. By [2T], step 6, `Γ` acts faithfully and two-transitively on `M^6`. The stabilizer of `0` is `E ⋊ ⟨t⟩`, where `E` is
  the union of the groups `t^j E_6(R) t^(-j)`, so `Y_0` generates it. The element `p_1` acts as the translation by a vector
  `v ≠ 0`, the image of `(1,0,0,0,0,0)` at the first stage. As `2v = 0`, `p_1² = 1`, and `p_1` swaps `0` and `v`.

**Step 7. The embedding of `G` in `Γ`.** For `Z`-words `h` put `u_h = ν(h) ⊗ 1`, and
`D_ij(h) = X_ij(u_h) X_ji(-u_(h^(-1))) X_ij(u_h) X_ij(-1) X_ji(1) X_ij(-1)`.
- (a) Let `w'_i = [D_12((g_i,1)(1,g_i)), D_13(s)]`, a word in the generators of `Γ`.
- (b) For a valid pair, `u_h` is a unit with inverse `u_(h^(-1))`. By [2T], step 7, `g_i ↦ w'_i` defines an injective
  homomorphism `G -> Γ`. (The words are read in `Γ`, where `St_6(R)` acts through `E_6(R)`.)

**Step 8. The simple group.**
- (a) Apply the algorithm in `twisted-bt-presentation-for-two-transitive-actions` to the presentation of `Γ`, the set `Y_0`
  and the word `p_1`. Its output is a finite presentation `𝒫(k,e)`, for every input. Let `w_i` be `w'_i` written in the copy
  `G(1) = Γ`.
- (b) For a valid pair the hypotheses of that claim hold by step 6. So `𝒫(k,e)` presents the twisted Brin--Thompson group
  `SV_Γ` with `S = M^6`, and `g_i ↦ w_i` is an injective homomorphism. As `Γ` acts faithfully, `SV_Γ` is simple
  (Belk--Zaremsky, arXiv:2001.04579v2, Theorem 3.4; see `twisted-brin-thompson-finite-presentation-criterion`). It is
  infinite, since it contains `T ⊇ 2V`.

The addendum in the claim is steps 6, 7 and 8(b).

**Totality.** The parts (a) are manipulations of finite texts: composing programs, the recursion theorem, the compiler, and
writing down words and relations. Each is defined for all inputs, and none evaluates `e`, `ê` or `f_η`. So `Φ` is total
computable. ∎

**Credit.** The construction up to `Γ` is that of the OpenAI preprint cited in the required claims, and `SV_Γ` and its finite
presentation are due to Belk, Zaremsky and Zaremsky. New here are the use of (1), which is a special case of formula (33)
there, the explicit presentation in step 8, and the remark that the result is a total computable function.

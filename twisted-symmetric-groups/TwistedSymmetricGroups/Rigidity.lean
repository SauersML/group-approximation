/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TwistedSymmetricGroups.DoubleTranspositions
public import TwistedSymmetricGroups.KleinPair

/-!
# A twisted symmetric group cannot move a point of a finite set

An action of the twisted group on a finite set `X` is the same as a representation `V` of the
ordinary group `G` on the space of functions on `X` with `V g 1 = 1` and

`V g (f k) = ∑ p q, c p c q (V (a p g a q) f) (V (b p g b q) k)`,

that is, `V g ∘ m = m ∘ F (V g ⊗ V g) F` for the pointwise product `m`. This is `TwistedAction`.

**Theorem** (`TwistedAction.eq_one`). Let `G` be the symmetric group of a finite set with at least
seven points and let `x, y` generate the four-group that is regular on four of them. Then every
even permutation acts trivially.

**The proof.** An element of `G` that commutes with `x` and `y` acts by automorphisms of the
functions, so by a map of the points. In particular `x` and `y` give commuting involutions `ξ, η`
of `X`. Twist the product back: `u ∘ v = m F (u ⊗ v)`. For this product (`circ`) every `g` in `G`
is an automorphism.

1. A character of `(ℂ^X, ∘)` is fixed by one of `x, y, xy` (`exists_fixed`), because functions with
   different signs under `x, y` anticommute. This holds for the character composed with any `g` too.
   So its stabiliser in `G` meets every conjugate of the four-group and contains the alternating
   group.
2. If the orbit of a point `i` under `ξ, η` has two points, there is a character of `(ℂ^X, ∘)` that
   lives on this orbit and is not fixed by both `x` and `y`. This contradicts 1.
3. If the orbit has four points, then the functions on it form an algebra of 2 × 2 matrices for
   `∘`. Its trace `τ` is the sum over the orbit. Every trace of `(ℂ^X, ∘)` is fixed by `x` and `y`,
   so the alternating group fixes `τ`. The 3-cycle `(4 5 6)` commutes with `x` and `y` and fixes
   `τ`, so it permutes the four points and commutes there with a regular four-group. An element of
   order three cannot do this unless it fixes the four points. The even permutations that act
   trivially on the functions on the orbit form a normal subgroup of the alternating group. It
   contains a 3-cycle, so it contains `x`, a contradiction.
4. So `x` and `y` act trivially, and so does their normal closure.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open KleinPair

/-- An action of the twisted group on the finite set `X`, written as a representation of the
ordinary group on the functions. -/
structure TwistedAction {G : Type} [Group G] (K : KleinPair G) (X : Type) where
  /-- the representation -/
  V : G →* Module.End ℂ (X → ℂ)
  /-- the twisted Leibniz rule -/
  map_mul' (t : G) (f k : X → ℂ) (i : X) :
    V t (f * k) i = ∑ p, ∑ q, c p * c q * (V (K.a p * t * K.a q) f i * V (K.b p * t * K.b q) k i)
  /-- constants are fixed -/
  map_one' (t : G) : V t 1 = 1

/-! ### Automorphisms of the functions are maps of points -/

section Points

variable {X : Type} [DecidableEq X]

lemma point_ext {i j : X} (h : ∀ f : X → ℂ, f i = f j) : i = j := by
  by_contra hij
  have e := h (Pi.single i 1)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at e
  exact one_ne_zero e

lemma exists_pointMap [Fintype X] (T : Module.End ℂ (X → ℂ)) (h1 : T 1 = 1)
    (hT : ∀ f k, T (f * k) = T f * T k) : ∃ π : X → X, ∀ f i, T f i = f (π i) := by
  have expand (f : X → ℂ) : f = ∑ j, f j • (Pi.single j 1 : X → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have key (i : X) : ∃ j, ∀ f, T f i = f j := by
    have hs : ∑ j, T (Pi.single j 1) i = 1 := by
      have e := congrFun (congrArg T (expand 1)) i
      rw [h1, map_sum, Finset.sum_apply] at e
      simpa using e.symm
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    have hjj : T (Pi.single j 1) i = 1 := by
      have e := congrFun (hT (Pi.single j 1) (Pi.single j 1)) i
      rw [← Pi.single_mul, one_mul, Pi.mul_apply] at e
      exact mul_right_cancel₀ hj (e.symm.trans (one_mul _).symm)
    have hjk (k : X) (hk : k ≠ j) : T (Pi.single k 1) i = 0 := by
      have e := congrFun (hT (Pi.single k 1) (Pi.single j 1)) i
      have e0 : (Pi.single k 1 : X → ℂ) * Pi.single j 1 = 0 := by
        funext l
        rw [Pi.mul_apply, Pi.zero_apply, Pi.single_apply, Pi.single_apply]
        by_cases hl : l = k
        · rw [if_neg (fun h => hk (hl.symm.trans h)), mul_zero]
        · rw [if_neg hl, zero_mul]
      rw [e0, map_zero, Pi.zero_apply, Pi.mul_apply, hjj, mul_one] at e
      exact e.symm
    refine ⟨j, fun f => ?_⟩
    conv_lhs => rw [expand f]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, Pi.smul_apply, hjj, smul_eq_mul, mul_one]
    · intro k _ hk
      rw [map_smul, Pi.smul_apply, hjk k hk, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  choose π hπ using key
  exact ⟨π, fun f i => hπ i f⟩

end Points

namespace TwistedAction

variable {G : Type} [Group G] {K : KleinPair G} {X : Type} (W : TwistedAction K X)

lemma V_mul (g h : G) (f : X → ℂ) : W.V (g * h) f = W.V g (W.V h f) := by
  rw [map_mul, Module.End.mul_apply]

lemma V_one (f : X → ℂ) : W.V 1 f = f := by rw [map_one, Module.End.one_apply]

lemma V_mul_inv (g : G) (f : X → ℂ) : W.V g (W.V g⁻¹ f) = f := by
  rw [← V_mul, mul_inv_cancel, V_one]

/-- The product twisted back: `u ∘ v = m F (u ⊗ v)`. -/
noncomputable def circ (u v : X → ℂ) : X → ℂ :=
  fun i => ∑ p, c p * (W.V (K.a p) u i * W.V (K.b p) v i)

/-- `G` acts by automorphisms of `∘`. -/
lemma V_circ (g : G) (u v : X → ℂ) : W.V g (W.circ u v) = W.circ (W.V g u) (W.V g v) := by
  have e : W.circ u v = ∑ r, c r • (W.V (K.a r) u * W.V (K.b r) v) := by
    funext i
    simp only [circ, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  funext i
  rw [e, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, W.map_mul', ← V_mul, circ]
  have h (p : Fin 4) := K.sum_F fun s t => W.V (K.a p * g * s) u i * W.V (K.b p * g * t) v i
  simp only [mul_one] at h
  simp only [← h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [mul_assoc]
  ring

/-- An element that commutes with `x` and `y` respects the pointwise product. -/
lemma V_mul_of_comm {g : G} (hx : g * K.x = K.x * g) (hy : g * K.y = K.y * g) (f k : X → ℂ) :
    W.V g (f * k) = W.V g f * W.V g k := by
  funext i
  rw [W.map_mul', Pi.mul_apply]
  have h := K.sum_F fun s t => W.V (g * s) f i * W.V (g * t) k i
  simp only [mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [K.a_comm hx, K.b_comm hy, mul_assoc g, mul_assoc g]

variable [Fintype X] [DecidableEq X]

lemma exists_map {g : G} (hx : g * K.x = K.x * g) (hy : g * K.y = K.y * g) :
    ∃ π : X → X, ∀ f i, W.V g f i = f (π i) :=
  exists_pointMap (W.V g) (W.map_one' g) (W.V_mul_of_comm hx hy)

/-- The permutation of the points given by `x`. -/
noncomputable def ξ : X → X := (W.exists_map (g := K.x) rfl K.hxy).choose

/-- The permutation of the points given by `y`. -/
noncomputable def η : X → X := (W.exists_map (g := K.y) K.yx rfl).choose

lemma V_x (f : X → ℂ) (i : X) : W.V K.x f i = f (W.ξ i) :=
  (W.exists_map (g := K.x) rfl K.hxy).choose_spec f i

lemma V_y (f : X → ℂ) (i : X) : W.V K.y f i = f (W.η i) :=
  (W.exists_map (g := K.y) K.yx rfl).choose_spec f i

lemma ξξ (i : X) : W.ξ (W.ξ i) = i := by
  refine point_ext fun f => ?_
  have e : W.V (K.x * K.x) f i = f (W.ξ (W.ξ i)) := by rw [V_mul, V_x, V_x]
  rw [← e, K.hx, V_one]

lemma ηη (i : X) : W.η (W.η i) = i := by
  refine point_ext fun f => ?_
  have e : W.V (K.y * K.y) f i = f (W.η (W.η i)) := by rw [V_mul, V_y, V_y]
  rw [← e, K.hy, V_one]

lemma ηξ (i : X) : W.η (W.ξ i) = W.ξ (W.η i) := by
  refine point_ext fun f => ?_
  have e1 : W.V (K.x * K.y) f i = f (W.η (W.ξ i)) := by rw [V_mul, V_x, V_y]
  have e2 : W.V (K.y * K.x) f i = f (W.ξ (W.η i)) := by rw [V_mul, V_y, V_x]
  rw [← e1, ← e2, K.hxy]

lemma circ_apply (u v : X → ℂ) (i : X) :
    W.circ u v i = (u i * v i + u (W.ξ i) * v i + u i * v (W.η i) - u (W.ξ i) * v (W.η i)) / 2 := by
  simp only [circ, Fin.sum_univ_four, a_zero, a_one, a_two, a_three, b_zero, b_one, b_two, b_three,
    c_zero, c_one, c_two, c_three, V_one, V_x, V_y]
  ring

/-! ### Stabilisers of functionals -/

/-- The elements of `G` that fix a functional on the functions. -/
def stab (L : (X → ℂ) →ₗ[ℂ] ℂ) : Subgroup G where
  carrier := {g | ∀ u, L (W.V g u) = L u}
  mul_mem' {g h} hg hh u := by rw [V_mul, hg, hh]
  one_mem' u := by rw [V_one]
  inv_mem' {g} hg u := by
    have e := hg (W.V g⁻¹ u)
    rw [V_mul_inv] at e
    exact e.symm

omit [Fintype X] [DecidableEq X] in
lemma mem_stab {L : (X → ℂ) →ₗ[ℂ] ℂ} {g : G} : g ∈ W.stab L ↔ ∀ u, L (W.V g u) = L u := Iff.rfl

omit [Fintype X] [DecidableEq X] in
lemma conj_mem_stab {L : (X → ℂ) →ₗ[ℂ] ℂ} {g s : G}
    (h : ∀ u, L (W.V g (W.V s u)) = L (W.V g u)) : g * s * g⁻¹ ∈ W.stab L := by
  intro u
  rw [V_mul, V_mul, h, V_mul_inv]

/-! ### Characters of the product `∘` -/

/-- A functional that is multiplicative for `∘`. -/
def IsChar (L : (X → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ u v, L (W.circ u v) = L u * L v

omit [Fintype X] [DecidableEq X] in
lemma IsChar.comp {W : TwistedAction K X} {L : (X → ℂ) →ₗ[ℂ] ℂ} (h : W.IsChar L) (g : G) :
    W.IsChar (L ∘ₗ W.V g) := by
  intro u v
  rw [LinearMap.comp_apply, V_circ, h, LinearMap.comp_apply, LinearMap.comp_apply]

omit [Fintype X] [DecidableEq X] in
/-- Functions with two different nontrivial signs under `x, y` anticommute, so a character vanishes
on one of the two. -/
lemma IsChar.mul_eq_zero {W : TwistedAction K X} {L : (X → ℂ) →ₗ[ℂ] ℂ} (h : W.IsChar L)
    {u v : X → ℂ} (huv : ∀ i, W.circ u v i + W.circ v u i = 0) : L u * L v = 0 := by
  have e : W.circ u v + W.circ v u = 0 := funext huv
  have e2 := congrArg L e
  rw [map_add, h, h, map_zero] at e2
  linear_combination e2 / 2

/-- A character is fixed by one of `x`, `y`, `xy`. -/
lemma IsChar.exists_fixed {W : TwistedAction K X} {L : (X → ℂ) →ₗ[ℂ] ℂ} (h : W.IsChar L) :
    (∀ u, L (W.V K.x u) = L u) ∨ (∀ u, L (W.V K.y u) = L u) ∨
      ∀ u, L (W.V (K.x * K.y) u) = L u := by
  have h1 (u v : X → ℂ) :
      (L u - L (W.V K.x u) + L (W.V K.y u) - L (W.V (K.x * K.y) u)) *
        (L v + L (W.V K.x v) - L (W.V K.y v) - L (W.V (K.x * K.y) v)) = 0 := by
    have e := h.mul_eq_zero (u := u - W.V K.x u + W.V K.y u - W.V (K.x * K.y) u)
      (v := v + W.V K.x v - W.V K.y v - W.V (K.x * K.y) v) fun i => by
        simp only [circ_apply, Pi.add_apply, Pi.sub_apply, V_mul, V_x, V_y, ξξ, ηη, ηξ]
        ring
    simpa only [map_add, map_sub] using e
  have h2 (u v : X → ℂ) :
      (L u - L (W.V K.x u) + L (W.V K.y u) - L (W.V (K.x * K.y) u)) *
        (L v - L (W.V K.x v) - L (W.V K.y v) + L (W.V (K.x * K.y) v)) = 0 := by
    have e := h.mul_eq_zero (u := u - W.V K.x u + W.V K.y u - W.V (K.x * K.y) u)
      (v := v - W.V K.x v - W.V K.y v + W.V (K.x * K.y) v) fun i => by
        simp only [circ_apply, Pi.add_apply, Pi.sub_apply, V_mul, V_x, V_y, ξξ, ηη, ηξ]
        ring
    simpa only [map_add, map_sub] using e
  have h3 (u v : X → ℂ) :
      (L u + L (W.V K.x u) - L (W.V K.y u) - L (W.V (K.x * K.y) u)) *
        (L v - L (W.V K.x v) - L (W.V K.y v) + L (W.V (K.x * K.y) v)) = 0 := by
    have e := h.mul_eq_zero (u := u + W.V K.x u - W.V K.y u - W.V (K.x * K.y) u)
      (v := v - W.V K.x v - W.V K.y v + W.V (K.x * K.y) v) fun i => by
        simp only [circ_apply, Pi.add_apply, Pi.sub_apply, V_mul, V_x, V_y, ξξ, ηη, ηξ]
        ring
    simpa only [map_add, map_sub] using e
  by_cases hs : ∀ u, L u - L (W.V K.x u) + L (W.V K.y u) - L (W.V (K.x * K.y) u) = 0
  · by_cases ht : ∀ u, L u + L (W.V K.x u) - L (W.V K.y u) - L (W.V (K.x * K.y) u) = 0
    · right; right
      intro u
      linear_combination -(hs u + ht u) / 2
    · obtain ⟨v, hv⟩ := not_forall.mp ht
      left
      intro u
      have hr := (_root_.mul_eq_zero.mp (h3 v u)).resolve_left hv
      linear_combination -(hs u + hr) / 2
  · obtain ⟨v, hv⟩ := not_forall.mp hs
    right; left
    intro u
    have ht := (_root_.mul_eq_zero.mp (h1 v u)).resolve_left hv
    have hr := (_root_.mul_eq_zero.mp (h2 v u)).resolve_left hv
    linear_combination -(ht + hr) / 2

/-- Evaluation at a point that is fixed by `ξ` is a character. -/
lemma isChar_proj {i : X} (h : W.ξ i = i ∨ W.η i = i) :
    W.IsChar (LinearMap.proj i) := by
  intro u v
  rw [LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply, circ_apply]
  rcases h with h | h <;> rw [h] <;> ring

/-- The character on a two-point orbit on which `ξ` and `η` agree. -/
noncomputable def pairChar (i j : X) : (X → ℂ) →ₗ[ℂ] ℂ :=
  ((1 + Complex.I) / 2) • LinearMap.proj i + ((1 - Complex.I) / 2) • LinearMap.proj j

omit [Fintype X] [DecidableEq X] in
lemma pairChar_apply (i j : X) (f : X → ℂ) :
    pairChar i j f = (1 + Complex.I) / 2 * f i + (1 - Complex.I) / 2 * f j := by
  simp [pairChar]

lemma isChar_pairChar {i j : X} (hξ : W.ξ i = j) (hη : W.η i = j) :
    W.IsChar (pairChar i j) := by
  intro u v
  have hξ' : W.ξ j = i := by rw [← hξ, ξξ]
  have hη' : W.η j = i := by rw [← hη, ηη]
  rw [pairChar_apply, pairChar_apply, pairChar_apply, circ_apply, circ_apply, hξ, hη, hξ', hη']
  linear_combination ((u i - u j) * (v j - v i) / 4) * Complex.I_mul_I

/-! ### Traces of the product `∘` -/

/-- A functional with `L (u ∘ v) = L (v ∘ u)`. -/
def IsTrace (L : (X → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ u v, L (W.circ u v) = L (W.circ v u)

omit [Fintype X] [DecidableEq X] in
lemma IsTrace.comp {W : TwistedAction K X} {L : (X → ℂ) →ₗ[ℂ] ℂ} (h : W.IsTrace L) (g : G) :
    W.IsTrace (L ∘ₗ W.V g) := by
  intro u v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, V_circ, V_circ, h]

/-- The point `i` is free if its orbit under `ξ, η` has four points. -/
structure Free (i : X) : Prop where
  /-- `ξ` moves `i` -/
  hξ : W.ξ i ≠ i
  /-- `η` moves `i` -/
  hη : W.η i ≠ i
  /-- `ξ η` moves `i` -/
  hξη : W.ξ (W.η i) ≠ i

/-- The point `i` is fixed by `ξ` and `η`. -/
def Fixed (i : X) : Prop := W.ξ i = i ∧ W.η i = i

lemma ξ_eq_iff {i j : X} : W.ξ i = j ↔ i = W.ξ j :=
  ⟨fun h => by rw [← h, ξξ], fun h => by rw [h, ξξ]⟩

lemma η_eq_iff {i j : X} : W.η i = j ↔ i = W.η j :=
  ⟨fun h => by rw [← h, ηη], fun h => by rw [h, ηη]⟩

lemma V_x_single (j : X) (z : ℂ) : W.V K.x (Pi.single j z) = Pi.single (W.ξ j) z := by
  funext i
  rw [V_x, Pi.single_apply, Pi.single_apply]
  exact if_congr W.ξ_eq_iff rfl rfl

lemma V_y_single (j : X) (z : ℂ) : W.V K.y (Pi.single j z) = Pi.single (W.η j) z := by
  funext i
  rw [V_y, Pi.single_apply, Pi.single_apply]
  exact if_congr W.η_eq_iff rfl rfl

lemma Free.ne₁ {W : TwistedAction K X} {i : X} (h : W.Free i) : W.η i ≠ W.ξ i :=
  fun e => h.hξη (by rw [e, ξξ])

lemma circ_single₁ {j : X} (h : W.Free j) (z : ℂ) :
    W.circ (Pi.single (W.ξ j) (2 * z)) (Pi.single j 1) = Pi.single j z := by
  funext i
  rw [circ_apply]
  simp only [Pi.single_apply]
  by_cases hi : i = j
  · subst hi
    rw [if_neg (Ne.symm h.hξ), if_pos rfl, if_pos rfl, if_neg h.hη, if_pos rfl]
    ring
  · have h1 : ¬ W.ξ i = W.ξ j := fun e => hi (by rw [← W.ξξ i, e, ξξ])
    rw [if_neg hi, if_neg h1, if_neg hi]
    by_cases h2 : i = W.ξ j
    · have h3 : ¬ W.η i = j := fun e => h.hξη (by rw [← ηξ, ← h2, e])
      rw [if_neg h3]
      ring
    · rw [if_neg h2]
      ring

lemma circ_single₂ {j : X} (h : W.Free j) (z : ℂ) :
    W.circ (Pi.single j 1) (Pi.single (W.ξ j) (2 * z)) = Pi.single (W.ξ j) z := by
  funext i
  rw [circ_apply]
  simp only [Pi.single_apply, W.ξ_eq_iff (j := j)]
  by_cases hi : i = W.ξ j
  · have h1 : ¬ i = j := fun e => h.hξ (hi.symm.trans e)
    have h2 : ¬ W.η i = W.ξ j := fun e => h.hη (by
      have e2 := congrArg W.ξ e
      rwa [hi, ηξ, ξξ, ξξ] at e2)
    rw [if_neg h1, if_pos hi, if_pos hi, if_neg h2, if_pos hi]
    ring
  · rw [if_neg hi, if_neg hi, if_neg hi]
    by_cases h1 : i = j
    · have h2 : ¬ W.η i = W.ξ j := by
        rw [h1]
        exact h.ne₁
      rw [if_neg h2]
      ring
    · rw [if_neg h1]
      ring

lemma circ_single₃ {j : X} (h : W.Free j) (z : ℂ) :
    W.circ (Pi.single j (2 * z)) (Pi.single (W.η j) 1) = Pi.single j z := by
  funext i
  rw [circ_apply]
  simp only [Pi.single_apply]
  by_cases hi : i = j
  · subst hi
    rw [if_pos rfl, if_neg (Ne.symm h.hη), if_neg h.hξ, if_pos rfl, if_pos rfl]
    ring
  · have h1 : ¬ W.η i = W.η j := fun e => hi (by rw [← W.ηη i, e, ηη])
    rw [if_neg hi, if_neg h1, if_neg hi]
    by_cases h2 : i = W.η j
    · have h3 : ¬ W.ξ i = j := fun e => h.hξη (by rw [← h2, e])
      rw [if_neg h3]
      ring
    · rw [if_neg h2]
      ring

lemma circ_single₄ {j : X} (h : W.Free j) (z : ℂ) :
    W.circ (Pi.single (W.η j) 1) (Pi.single j (2 * z)) = Pi.single (W.η j) z := by
  funext i
  rw [circ_apply]
  simp only [Pi.single_apply, W.η_eq_iff (j := j)]
  by_cases hi : i = W.η j
  · have h1 : ¬ i = j := fun e => h.hη (hi.symm.trans e)
    have h2 : ¬ W.ξ i = W.η j := fun e => h.hξ (by
      have e2 := congrArg W.η e
      rwa [hi, ηξ, ηη] at e2)
    rw [if_neg h1, if_pos hi, if_pos hi, if_neg h2, if_pos hi]
    ring
  · rw [if_neg hi, if_neg hi, if_neg hi]
    by_cases h1 : i = j
    · have h2 : ¬ W.ξ i = W.η j := by
        rw [h1]
        exact h.ne₁.symm
      rw [if_neg h2]
      ring
    · rw [if_neg h1]
      ring

/-- If every point is free or fixed, then `x` and `y` fix every trace. -/
lemma IsTrace.fixed {W : TwistedAction K X} (hW : ∀ i, W.Free i ∨ W.Fixed i)
    {L : (X → ℂ) →ₗ[ℂ] ℂ} (h : W.IsTrace L) :
    (∀ u, L (W.V K.x u) = L u) ∧ ∀ u, L (W.V K.y u) = L u := by
  constructor
  · refine fun u => LinearMap.congr_fun (f := L ∘ₗ W.V K.x) (g := L)
      (LinearMap.pi_ext fun j z => ?_) u
    rw [LinearMap.comp_apply, V_x_single]
    rcases hW j with hj | hj
    · rw [← W.circ_single₂ hj z, h, W.circ_single₁ hj z]
    · rw [hj.1]
  · refine fun u => LinearMap.congr_fun (f := L ∘ₗ W.V K.y) (g := L)
      (LinearMap.pi_ext fun j z => ?_) u
    rw [LinearMap.comp_apply, V_y_single]
    rcases hW j with hj | hj
    · rw [← W.circ_single₄ hj z, h, W.circ_single₃ hj z]
    · rw [hj.2]

/-- The sum over the orbit of `i`. -/
noncomputable def orbitSum (i : X) : (X → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (X → ℂ) →ₗ[ℂ] ℂ) + (LinearMap.proj (W.ξ i) : (X → ℂ) →ₗ[ℂ] ℂ) +
    (LinearMap.proj (W.η i) : (X → ℂ) →ₗ[ℂ] ℂ) +
    (LinearMap.proj (W.ξ (W.η i)) : (X → ℂ) →ₗ[ℂ] ℂ)

lemma orbitSum_apply (i : X) (f : X → ℂ) :
    W.orbitSum i f = f i + f (W.ξ i) + f (W.η i) + f (W.ξ (W.η i)) := by
  simp [orbitSum]

lemma orbitSum_circ (i : X) (u v : X → ℂ) : W.orbitSum i (W.circ u v) =
    (v i * (u i + u (W.ξ i) + u (W.η i) - u (W.ξ (W.η i))) +
      v (W.ξ i) * (u i + u (W.ξ i) - u (W.η i) + u (W.ξ (W.η i))) +
      v (W.η i) * (u i - u (W.ξ i) + u (W.η i) + u (W.ξ (W.η i))) +
      v (W.ξ (W.η i)) * (-u i + u (W.ξ i) + u (W.η i) + u (W.ξ (W.η i)))) / 2 := by
  simp only [orbitSum_apply, circ_apply, ξξ, ηη, ηξ]
  ring

lemma isTrace_orbitSum (i : X) : W.IsTrace (W.orbitSum i) := by
  intro u v
  rw [orbitSum_circ, orbitSum_circ]
  ring

/-- The trace form is nondegenerate on the orbit of a free point. -/
lemma eq_zero_of_orbitSum {i : X} (hi : W.Free i) {u : X → ℂ}
    (h : ∀ v, W.orbitSum i (W.circ u v) = 0) :
    u i = 0 ∧ u (W.ξ i) = 0 ∧ u (W.η i) = 0 ∧ u (W.ξ (W.η i)) = 0 := by
  have n1 := hi.hξ
  have n2 := hi.hη
  have n3 := hi.hξη
  have n4 := hi.ne₁
  have n5 : W.ξ (W.η i) ≠ W.ξ i := fun e => n2 (by
    have e2 := congrArg W.ξ e
    rwa [ξξ, ξξ] at e2)
  have n6 : W.ξ (W.η i) ≠ W.η i := fun e => n1 (by
    have e2 := congrArg W.η e
    rwa [ηξ, ηη] at e2)
  have e1 := h (Pi.single i 1)
  have e2 := h (Pi.single (W.ξ i) 1)
  have e3 := h (Pi.single (W.η i) 1)
  rw [orbitSum_circ, Pi.single_eq_same, Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n2,
    Pi.single_eq_of_ne n3] at e1
  rw [orbitSum_circ, Pi.single_eq_same, Pi.single_eq_of_ne n1.symm, Pi.single_eq_of_ne n4,
    Pi.single_eq_of_ne n5] at e2
  rw [orbitSum_circ, Pi.single_eq_same, Pi.single_eq_of_ne n2.symm, Pi.single_eq_of_ne n4.symm,
    Pi.single_eq_of_ne n6] at e3
  have e4 := h (Pi.single (W.ξ (W.η i)) 1)
  rw [orbitSum_circ, Pi.single_eq_same, Pi.single_eq_of_ne n3.symm, Pi.single_eq_of_ne n5.symm,
    Pi.single_eq_of_ne n6.symm] at e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (e1 + e2 + e3 - e4) / 2
  · linear_combination (e1 + e2 - e3 + e4) / 2
  · linear_combination (e1 - e2 + e3 + e4) / 2
  · linear_combination (-e1 + e2 + e3 + e4) / 2

end TwistedAction

/-! ### The symmetric group -/

section Symmetric

variable {α : Type} [DecidableEq α]

/-- The pair `x = (0 1)(2 3)`, `y = (0 2)(1 3)` in the symmetric group. -/
def kleinPair (p : Fin 7 ↪ α) : KleinPair (Equiv.Perm α) where
  x := kleinX p
  y := kleinY p
  hx := kleinX_mul_self p
  hy := kleinY_mul_self p
  hxy := kleinX_mul_kleinY p

namespace TwistedAction

variable [Fintype α] {p : Fin 7 ↪ α} {X : Type} (W : TwistedAction (kleinPair p) X)

omit [Fintype α] in
/-- If for every `g` one of `x, y, xy` fixes `L ∘ V g`, then the stabiliser of `L` meets every
conjugate of the four-group. -/
lemma meetsConjugates_stab {L : (X → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ g, (∀ u, L (W.V g (W.V (kleinPair p).x u)) = L (W.V g u)) ∨
      (∀ u, L (W.V g (W.V (kleinPair p).y u)) = L (W.V g u)) ∨
      ∀ u, L (W.V g (W.V ((kleinPair p).x * (kleinPair p).y) u)) = L (W.V g u)) :
    MeetsConjugates p (W.stab L) := by
  intro g
  rcases h g with h | h | h
  · exact Or.inl (W.conj_mem_stab h)
  · exact Or.inr (Or.inl (W.conj_mem_stab h))
  · exact Or.inr (Or.inr (W.conj_mem_stab h))

variable [Fintype X] [DecidableEq X]

/-- Step 1: even permutations fix every character of `∘`. -/
lemma IsChar.alternatingGroup_le {W : TwistedAction (kleinPair p) X} {L : (X → ℂ) →ₗ[ℂ] ℂ}
    (h : W.IsChar L) : alternatingGroup α ≤ W.stab L :=
  (W.meetsConjugates_stab fun g => (h.comp g).exists_fixed).alternatingGroup_le

/-- Step 2: a point is free or fixed. -/
lemma free_or_fixed (i : X) : W.Free i ∨ W.Fixed i := by
  have hx (L : (X → ℂ) →ₗ[ℂ] ℂ) (hL : W.IsChar L) (u : X → ℂ) :
      L (W.V (kleinPair p).x u) = L u := hL.alternatingGroup_le (kleinX_mem p) u
  have hy (L : (X → ℂ) →ₗ[ℂ] ℂ) (hL : W.IsChar L) (u : X → ℂ) :
      L (W.V (kleinPair p).y u) = L u := hL.alternatingGroup_le (kleinY_mem p) u
  have key (h : W.ξ i = i ∨ W.η i = i) : W.Fixed i := by
    have hc := W.isChar_proj h
    constructor
    · refine point_ext fun f => ?_
      have e := hx _ hc f
      rwa [LinearMap.proj_apply, LinearMap.proj_apply, V_x] at e
    · refine point_ext fun f => ?_
      have e := hy _ hc f
      rwa [LinearMap.proj_apply, LinearMap.proj_apply, V_y] at e
  by_cases h1 : W.ξ i = i
  · exact Or.inr (key (Or.inl h1))
  by_cases h2 : W.η i = i
  · exact Or.inr (key (Or.inr h2))
  by_cases h3 : W.ξ (W.η i) = i
  · exfalso
    have h4 : W.η i = W.ξ i := by rw [← W.ξξ (W.η i), h3]
    have e := hx _ (W.isChar_pairChar rfl h4) (Pi.single i 1)
    rw [pairChar_apply, pairChar_apply, V_x, V_x, ξξ, Pi.single_eq_same, Pi.single_eq_of_ne h1]
      at e
    have e2 : Complex.I = 0 := by linear_combination -e
    exact Complex.I_ne_zero e2
  · exact Or.inl ⟨h1, h2, h3⟩

/-- Even permutations fix every trace of `∘`. -/
lemma IsTrace.alternatingGroup_le {W : TwistedAction (kleinPair p) X} {L : (X → ℂ) →ₗ[ℂ] ℂ}
    (h : W.IsTrace L) : alternatingGroup α ≤ W.stab L :=
  (W.meetsConjugates_stab fun g =>
    Or.inl ((h.comp g).fixed W.free_or_fixed).1).alternatingGroup_le

omit [Fintype α] in
/-- The 3-cycle `(4 5 6)` acts by a map of the points. -/
lemma exists_far : ∃ γ : X → X, (∀ f i, W.V (farCycle p) f i = f (γ i)) ∧
    (∀ i, γ (γ (γ i)) = i) ∧ (∀ i, γ (W.ξ i) = W.ξ (γ i)) ∧ ∀ i, γ (W.η i) = W.η (γ i) := by
  obtain ⟨γ, hγ⟩ := W.exists_map (g := farCycle p) (farCycle_kleinX p) (farCycle_kleinY p)
  refine ⟨γ, hγ, fun i => point_ext fun f => ?_, fun i => point_ext fun f => ?_,
    fun i => point_ext fun f => ?_⟩
  · have e : W.V (farCycle p * (farCycle p * farCycle p)) f i = f (γ (γ (γ i))) := by
      rw [V_mul, V_mul, hγ, hγ, hγ]
    rw [← e, farCycle_cube, V_one]
  · have e : W.V ((kleinPair p).x * farCycle p) f i = W.V (farCycle p * (kleinPair p).x) f i := by
      rw [show (kleinPair p).x * farCycle p = farCycle p * (kleinPair p).x from
        (farCycle_kleinX p).symm]
    rw [V_mul, V_mul, V_x, hγ, hγ, V_x] at e
    exact e
  · have e : W.V ((kleinPair p).y * farCycle p) f i = W.V (farCycle p * (kleinPair p).y) f i := by
      rw [show (kleinPair p).y * farCycle p = farCycle p * (kleinPair p).y from
        (farCycle_kleinY p).symm]
    rw [V_mul, V_mul, V_y, hγ, hγ, V_y] at e
    exact e

/-- The four points of the orbit of `i`. -/
def InOrbit (i j : X) : Prop := j = i ∨ j = W.ξ i ∨ j = W.η i ∨ j = W.ξ (W.η i)

/-- The 3-cycle fixes the four points of a free orbit. -/
lemma far_fixes {i : X} (hi : W.Free i) {j : X} (hj : W.InOrbit i j) (f : X → ℂ) :
    W.V (farCycle p) f j = f j := by
  obtain ⟨γ, hγ, h3, hξ, hη⟩ := W.exists_far
  have inj {k l : X} (h : γ k = γ l) : k = l := by rw [← h3 k, h, h3]
  have hmem : farCycle p ∈ alternatingGroup α := (isThreeCycle_farCycle p).mem_alternatingGroup
  have hO : W.InOrbit i (γ i) := by
    by_contra hno
    have n1 : i ≠ γ i := fun e => hno (Or.inl e.symm)
    have n2 : W.ξ i ≠ γ i := fun e => hno (Or.inr (Or.inl e.symm))
    have n3 : W.η i ≠ γ i := fun e => hno (Or.inr (Or.inr (Or.inl e.symm)))
    have n4 : W.ξ (W.η i) ≠ γ i := fun e => hno (Or.inr (Or.inr (Or.inr e.symm)))
    have e : W.orbitSum i (W.V (farCycle p) (Pi.single (γ i) 1)) =
        W.orbitSum i (Pi.single (γ i) 1) :=
      (W.isTrace_orbitSum i).alternatingGroup_le hmem (Pi.single (γ i) 1)
    rw [orbitSum_apply, orbitSum_apply, hγ, hγ, hγ, hγ, Pi.single_eq_same,
      Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n2, Pi.single_eq_of_ne n3,
      Pi.single_eq_of_ne n4, Pi.single_eq_of_ne (fun h => hi.hξ (inj h)),
      Pi.single_eq_of_ne (fun h => hi.hη (inj h)),
      Pi.single_eq_of_ne (fun h => hi.hξη (inj h))] at e
    norm_num at e
  have hfix : γ i = i := by
    rcases hO with h | h | h | h
    · exact h
    · exfalso
      have e := h3 i
      rw [h, hξ, h, ξξ, h] at e
      exact hi.hξ e
    · exfalso
      have e := h3 i
      rw [h, hη, h, ηη, h] at e
      exact hi.hη e
    · exfalso
      have e := h3 i
      rw [h, hξ, hη, h, ηξ, ηη, ξξ, h] at e
      exact hi.hξη e
  rw [hγ]
  rcases hj with h | h | h | h
  · rw [h, hfix]
  · rw [h, hξ, hfix]
  · rw [h, hη, hfix]
  · rw [h, hξ, hη, hfix]

/-- The permutations that act trivially on the functions on the orbit of `i`. -/
def orbitKernel (i : X) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ f j, W.InOrbit i j → W.V g f j = f j}
  mul_mem' {g h} hg hh f j hj := by rw [V_mul, hg _ j hj, hh _ j hj]
  one_mem' f j _ := by rw [V_one]
  inv_mem' {g} hg f j hj := by
    have e := hg (W.V g⁻¹ f) j hj
    rw [V_mul_inv] at e
    exact e.symm

/-- An even permutation maps functions that vanish on a free orbit to such functions. -/
lemma vanish {i : X} (hi : W.Free i) {h : Equiv.Perm α} (hh : h ∈ alternatingGroup α)
    {f : X → ℂ} (hf : ∀ j, W.InOrbit i j → f j = 0) (j : X) (hj : W.InOrbit i j) :
    W.V h f j = 0 := by
  have key (v : X → ℂ) : W.orbitSum i (W.circ (W.V h f) v) = 0 := by
    have e : W.orbitSum i (W.V h (W.circ f (W.V h⁻¹ v))) =
        W.orbitSum i (W.circ f (W.V h⁻¹ v)) :=
      (W.isTrace_orbitSum i).alternatingGroup_le hh (W.circ f (W.V h⁻¹ v))
    rw [V_circ, V_mul_inv] at e
    rw [e, orbitSum_circ, hf i (Or.inl rfl), hf (W.ξ i) (Or.inr (Or.inl rfl)),
      hf (W.η i) (Or.inr (Or.inr (Or.inl rfl))),
      hf (W.ξ (W.η i)) (Or.inr (Or.inr (Or.inr rfl)))]
    ring
  obtain ⟨e1, e2, e3, e4⟩ := W.eq_zero_of_orbitSum hi key
  rcases hj with h | h | h | h
  · rw [h, e1]
  · rw [h, e2]
  · rw [h, e3]
  · rw [h, e4]

/-- Step 3: there are no free points. -/
lemma not_free (i : X) : ¬ W.Free i := by
  intro hi
  have hle : alternatingGroup α ≤ W.orbitKernel i := by
    refine alternatingGroup_le_of_farCycle (p := p) (fun f j hj => W.far_fixes hi hj f) ?_
    intro g hg h hh f j hj
    have e := W.vanish hi hh (f := W.V g (W.V h⁻¹ f) - W.V h⁻¹ f)
      (fun k hk => by rw [Pi.sub_apply, hg _ k hk, sub_self]) j hj
    rw [map_sub, Pi.sub_apply, V_mul_inv, sub_eq_zero] at e
    rw [V_mul, V_mul, e]
  have hx := hle (kleinX_mem p)
  refine hi.hξ (point_ext fun f => ?_)
  have e := hx f i (Or.inl rfl)
  rw [← e]
  exact (W.V_x f i).symm

/-- **The rigidity theorem.** Let the symmetric group of a finite set with at least seven points be
twisted by a four-group that is regular on four points. In every action of the twisted group on a
finite set the even permutations act trivially. -/
theorem eq_one {g : Equiv.Perm α} (hg : g ∈ alternatingGroup α) : W.V g = 1 := by
  have fixed (i : X) : W.Fixed i := (W.free_or_fixed i).resolve_left (W.not_free i)
  have hx : W.V (kleinPair p).x = 1 := by
    refine LinearMap.ext fun f => funext fun i => ?_
    rw [V_x, (fixed i).1, Module.End.one_apply]
  have hm : MeetsConjugates p W.V.ker := by
    intro g
    refine Or.inl (MonoidHom.mem_ker.mpr ?_)
    change W.V (g * (kleinPair p).x * g⁻¹) = 1
    rw [map_mul, map_mul, hx, mul_one, ← map_mul, mul_inv_cancel, map_one]
  exact MonoidHom.mem_ker.mp (hm.alternatingGroup_le hg)

end TwistedAction

end Symmetric

end TwistedSymmetricGroups

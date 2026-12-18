/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.GGT.GuessingGeodesicsFourPoint
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Groups that act on a hyperbolic space

Let `X` be a space with Gromov's four-point condition in which any two points lie on a geodesic
line `ℝ → X`, as in the hyperbolic spaces. (Geodesic segments would be enough; this isn't stated
here.) Let a group act on it by isometries such that the orbit of a point `o` is within distance
`R` of every point of `X`, and only finitely many elements move `o` by at most `r`, for every `r`.
Then the group is hyperbolic (`isHyperbolicGroup_of_action`). This is a case of a theorem of V. A.
Efremovich, A. S. Schwarz and J. Milnor together with M. Gromov's theorem that hyperbolicity does
not change under quasi-isometries.

The proof goes through B. Bowditch's criterion: for two elements `x` and `y` of the group take
elements whose orbit points are close to the geodesic from `x o` to `y o`. These paths form thin
triangles, because the geodesics do.
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut

open WordMetric Hyperbolic

universe u v

section Space

variable {X : Type v} [PseudoMetricSpace X]

/-- `c` is a geodesic line `ℝ → X` with unit speed that is at `x` at time 0 and at `y` at time
`dist x y`. -/
structure IsGeod (c : ℝ → X) (x y : X) : Prop where
  start : c 0 = x
  finish : c (dist x y) = y
  dist_eq : ∀ a b, dist (c a) (c b) = |a - b|

/-- Gromov's four-point condition. -/
def FourPoint (X : Type v) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X, dist w x + dist y z ≤
    max (dist w y + dist x z) (dist w z + dist x y) + 2 * δ

/-- A point that is nearly between `a` and `b` is close to every geodesic from `a` to `b`. -/
theorem exists_near_of_between {δ : ℝ} (hδ : 0 ≤ δ) (h4 : FourPoint X δ) {e : ℝ → X} {a b m : X}
    (he : IsGeod e a b) (hm : dist a m + dist m b ≤ dist a b + 2 * δ) :
    ∃ s, 0 ≤ s ∧ s ≤ dist a b ∧ dist m (e s) ≤ 4 * δ := by
  rcases le_total (dist a m) (dist a b) with h | h
  · refine ⟨dist a m, dist_nonneg, h, ?_⟩
    have h1 : dist (e (dist a m)) a = dist a m := by
      conv_lhs => rw [← he.start]
      rw [he.dist_eq, he.start, sub_zero, abs_of_nonneg dist_nonneg]
    have h2 : dist (e (dist a m)) b = dist a b - dist a m := by
      conv_lhs => rw [← he.finish]
      rw [he.dist_eq, abs_of_nonpos (by linarith)]
      ring
    have h3 := h4 m (e (dist a m)) a b
    rw [h1, h2, dist_comm m a] at h3
    rcases max_choice (dist a m + (dist a b - dist a m)) (dist m b + dist a m) with h5 | h5
    · rw [h5] at h3
      linarith
    · rw [h5] at h3
      linarith
  · refine ⟨dist a b, dist_nonneg, le_rfl, ?_⟩
    rw [he.finish]
    linarith

/-- Triangles are thin: a point of the side `x y` is close to one of the two other sides. -/
theorem exists_near_of_triangle {δ : ℝ} (hδ : 0 ≤ δ) (h4 : FourPoint X δ) {e e' : ℝ → X}
    {x y z m : X} (he : IsGeod e x z) (he' : IsGeod e' z y)
    (hm : dist x m + dist m y = dist x y) :
    (∃ s, 0 ≤ s ∧ s ≤ dist x z ∧ dist m (e s) ≤ 4 * δ) ∨
      ∃ s, 0 ≤ s ∧ s ≤ dist z y ∧ dist m (e' s) ≤ 4 * δ := by
  have h := h4 m z x y
  rw [dist_comm m x, dist_comm m z, dist_comm z x] at h
  rcases max_choice (dist x m + dist z y) (dist m y + dist x z) with h5 | h5
  · rw [h5] at h
    exact Or.inr (exists_near_of_between hδ h4 he' (by linarith))
  · rw [h5] at h
    refine Or.inl (exists_near_of_between hδ h4 he ?_)
    rw [dist_comm m z]
    linarith

end Space

/-- A number between 0 and `T` is within distance 1 of `T j / L` for some `j ≤ L`, if `T ≤ L`. -/
theorem exists_fraction {T s : ℝ} {L : ℕ} (hL : 0 < L) (hT : T ≤ L) (h0 : 0 ≤ s) (h1 : s ≤ T) :
    ∃ j ≤ L, |s - T * j / L| ≤ 1 := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hT0 : 0 ≤ T := h0.trans h1
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ T * u = s := by
    rcases hT0.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨s / T, div_nonneg h0 hT0, (div_le_one h).2 h1, mul_div_cancel₀ s h.ne'⟩
  refine ⟨⌊u * L⌋₊, ?_, ?_⟩
  · exact Nat.floor_le_of_le (by nlinarith)
  · have h2 : (⌊u * L⌋₊ : ℝ) ≤ u * L := Nat.floor_le (by positivity)
    have h3 : u * L < ⌊u * L⌋₊ + 1 := Nat.lt_floor_add_one _
    have h4 : T * u - T * ⌊u * L⌋₊ / L = T / L * (u * L - ⌊u * L⌋₊) := by
      have h : T * u = T / L * (u * L) := by
        rw [mul_comm u, ← mul_assoc, div_mul_cancel₀ _ hL'.ne']
      rw [h]
      ring
    have h5 : T / L ≤ 1 := (div_le_one hL').2 hT
    have h6 : 0 ≤ T / L := by positivity
    rw [h4, abs_of_nonneg (mul_nonneg h6 (by linarith))]
    calc T / L * (u * L - ⌊u * L⌋₊) ≤ 1 * 1 :=
          mul_le_mul h5 (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1

section Action

variable {Γ : Type u} [Group Γ] {X : Type v} [PseudoMetricSpace X] [MulAction Γ X]

/-- The number of steps of the path from `x` to `y`. -/
noncomputable def steps (o : X) (x y : Γ) : ℕ := ⌈dist (x • o) (y • o)⌉₊ + 1

theorem steps_pos (o : X) (x y : Γ) : 0 < steps o x y := Nat.succ_pos _

theorem dist_le_steps (o : X) (x y : Γ) : dist (x • o) (y • o) ≤ steps o x y := by
  rw [steps, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil (dist (x • o) (y • o))]

/-- The elements of the group along the geodesic from `x o` to `y o`. -/
theorem exists_group_path {o : X} {R : ℝ} (hR : ∀ y : X, ∃ g : Γ, dist (g • o) y ≤ R)
    (hgeo : ∀ x y : X, ∃ c, IsGeod c x y) (x y : Γ) :
    ∃ (c : ℝ → X) (p : ℕ → Γ), IsGeod c (x • o) (y • o) ∧ p 0 = x ∧ p (steps o x y) = y ∧
      ∀ i ≤ steps o x y,
        dist (p i • o) (c (dist (x • o) (y • o) * i / steps o x y)) ≤ R := by
  classical
  obtain ⟨c, hc⟩ := hgeo (x • o) (y • o)
  have hR0 : 0 ≤ R := by
    obtain ⟨g, hg⟩ := hR o
    exact dist_nonneg.trans hg
  have hL : (steps o x y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (steps_pos o x y).ne'
  choose q hq using fun i : ℕ => hR (c (dist (x • o) (y • o) * i / steps o x y))
  refine ⟨c, fun i => if i = 0 then x else if i = steps o x y then y else q i, hc, ?_, ?_, ?_⟩
  · exact ite_eq_left rfl
  · dsimp only
    rw [ite_eq_right (steps_pos o x y).ne', ite_eq_left rfl]
  · intro i _
    dsimp only
    split_ifs with h0 h1
    · rw [h0, Nat.cast_zero, mul_zero, zero_div, hc.start, dist_self]
      exact hR0
    · rw [h1, mul_div_assoc, div_self hL, mul_one, hc.finish, dist_self]
      exact hR0
    · exact hq i

/-- **A group is hyperbolic if it acts by isometries on a space with the four-point condition in
which any two points lie on a geodesic line, such that one orbit comes within a fixed distance of
every point and only finitely many elements move its base point by a bounded distance.** -/
theorem isHyperbolicGroup_of_action (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y)
    {o : X} (hfin : ∀ r : ℝ, {g : Γ | dist (g • o) o ≤ r}.Finite) {R : ℝ}
    (hR : ∀ y : X, ∃ g : Γ, dist (g • o) y ≤ R) (hgeo : ∀ x y : X, ∃ c, IsGeod c x y) {δ : ℝ}
    (hδ : 0 ≤ δ) (h4 : FourPoint X δ) : IsHyperbolicGroup Γ := by
  have hR0 : 0 ≤ R := by
    obtain ⟨g, hg⟩ := hR o
    exact dist_nonneg.trans hg
  have hd : ∀ x y : Γ, dist ((x⁻¹ * y) • o) o = dist (x • o) (y • o) := by
    intro x y
    rw [← hiso x ((x⁻¹ * y) • o) o, smul_smul, mul_inv_cancel_left, dist_comm]
  choose c p hc hp0 hpL hp using exists_group_path (Γ := Γ) hR hgeo
  -- two points of one path
  have hpp : ∀ (x y : Γ) (i j : ℕ), i ≤ steps o x y → j ≤ steps o x y →
      dist (p x y i • o) (p x y j • o) ≤ 2 * R + |dist (x • o) (y • o) * i / steps o x y -
        dist (x • o) (y • o) * j / steps o x y| := by
    intro x y i j hi hj
    have h1 := hp x y i hi
    have h2 := (dist_comm _ _).trans_le (hp x y j hj)
    have h3 := (hc x y).dist_eq (dist (x • o) (y • o) * i / steps o x y)
      (dist (x • o) (y • o) * j / steps o x y)
    have h6 := dist_triangle4 (p x y i • o) (c x y (dist (x • o) (y • o) * i / steps o x y))
      (c x y (dist (x • o) (y • o) * j / steps o x y)) (p x y j • o)
    rw [h3] at h6
    linarith
  -- the generators
  obtain ⟨S, hS⟩ : ∃ S : Finset Γ, ∀ g, g ∈ S ↔ dist (g • o) o ≤ 2 * R + 1 :=
    ⟨(hfin (2 * R + 1)).toFinset, fun g => Set.Finite.mem_toFinset _⟩
  have hstep : ∀ (x y : Γ) (i : ℕ), i < steps o x y →
      (p x y i)⁻¹ * p x y (i + 1) ∈ (S : Set Γ) := by
    intro x y i hi
    rw [Finset.mem_coe, hS, hd]
    refine (hpp x y i (i + 1) hi.le hi).trans ?_
    have hL' : (0 : ℝ) < steps o x y := Nat.cast_pos.2 (steps_pos o x y)
    have h1 : dist (x • o) (y • o) * i / steps o x y -
        dist (x • o) (y • o) * (i + 1 : ℕ) / steps o x y =
        -(dist (x • o) (y • o) / steps o x y) := by
      push_cast
      ring
    have h2 : dist (x • o) (y • o) / steps o x y ≤ 1 := (div_le_one hL').2 (dist_le_steps o x y)
    have h3 : 0 ≤ dist (x • o) (y • o) / steps o x y := by positivity
    rw [h1, abs_neg, abs_of_nonneg h3]
    linarith
  have hsymm : IsSymmetricGeneratingSet (S : Set Γ) := by
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [Finset.mem_coe, hS] at hg ⊢
      have h := hd g 1
      rw [mul_one, one_smul] at h
      rwa [h]
    · refine (Subgroup.eq_top_iff' _).2 fun g => ?_
      have h : ∀ i ≤ steps o 1 g, p 1 g i ∈ Subgroup.closure (S : Set Γ) := by
        intro i
        induction i with
        | zero =>
          intro _
          rw [hp0]
          exact one_mem _
        | succ i ih =>
          intro hi
          have h1 := mul_mem (ih (Nat.le_of_succ_le hi))
            (Subgroup.subset_closure (hstep 1 g i hi))
          rwa [mul_inv_cancel_left] at h1
      have h2 := h _ le_rfl
      rwa [hpL] at h2
  -- elements that move `o` by a bounded distance are short
  have hbound : ∀ r : ℝ, ∃ K : ℕ, ∀ x y : Γ, dist (x • o) (y • o) ≤ r →
      wordDist (S : Set Γ) x y ≤ K := by
    intro r
    obtain ⟨K, hK⟩ := ((hfin r).image (wordNorm (S : Set Γ))).bddAbove
    refine ⟨K, fun x y h => hK ⟨x⁻¹ * y, ?_, rfl⟩⟩
    rw [Set.mem_ofPred_eq, hd]
    exact h
  obtain ⟨K, hK⟩ := hbound (4 * R + 4 * δ + 1)
  refine ⟨S, hsymm, GGT.OsinEnlargement.exists_isFourPointHyperbolic_of_guessingData (K := K) hsymm
    ⟨steps o, p, hp0, hpL, fun x y i hi => wordNorm_le_one_of_mem (hstep x y i hi), ?_, ?_⟩⟩
  · intro x y hxy i hi j hj
    have hL' : (0 : ℝ) < steps o x y := Nat.cast_pos.2 (steps_pos o x y)
    have h1 : dist (x • o) (y • o) ≤ 2 * R + 1 := by
      obtain ⟨l, hl, hlen⟩ := exists_isWord_length_eq hsymm (x⁻¹ * y)
      have hlen' : l.length ≤ 1 := by
        rw [hlen]
        exact hxy
      rw [← hd]
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · have h := hl.prod_eq
        rw [List.prod_nil] at h
        rw [← h, one_smul, dist_self]
        linarith
      · have h := hl.prod_eq
        rw [List.prod_singleton] at h
        rw [← h, ← hS]
        exact Finset.mem_coe.1 (hl.letters a List.mem_cons_self)
      · simp only [List.length_cons] at hlen'
        omega
    have h2 : ∀ k ≤ steps o x y, 0 ≤ dist (x • o) (y • o) * k / steps o x y ∧
        dist (x • o) (y • o) * k / steps o x y ≤ dist (x • o) (y • o) := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right dist_nonneg ((div_le_one hL').2 (Nat.cast_le.2 hk))
    refine hK _ _ ((hpp x y i j hi hj).trans ?_)
    have h3 := h2 i hi
    have h5 := h2 j hj
    have h6 : |dist (x • o) (y • o) * i / steps o x y - dist (x • o) (y • o) * j / steps o x y| ≤
        dist (x • o) (y • o) := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · intro x y z i hi
    have hL' : (0 : ℝ) < steps o x y := Nat.cast_pos.2 (steps_pos o x y)
    obtain ⟨t, ht⟩ : ∃ t, t = dist (x • o) (y • o) * i / steps o x y := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      positivity
    have ht1 : t ≤ dist (x • o) (y • o) := by
      rw [ht, mul_div_assoc]
      exact mul_le_of_le_one_right dist_nonneg ((div_le_one hL').2 (Nat.cast_le.2 hi))
    have hpt := hp x y i hi
    rw [← ht] at hpt
    have hm : dist (x • o) (c x y t) + dist (c x y t) (y • o) = dist (x • o) (y • o) := by
      have h1 := (hc x y).dist_eq 0 t
      have h2 := (hc x y).dist_eq t (dist (x • o) (y • o))
      rw [(hc x y).start, zero_sub, abs_neg, abs_of_nonneg ht0] at h1
      rw [(hc x y).finish, abs_of_nonpos (by linarith)] at h2
      rw [h1, h2]
      ring
    -- from a point of a geodesic to an element of the path along it
    have key : ∀ (a b : Γ) (s : ℝ), 0 ≤ s → s ≤ dist (a • o) (b • o) →
        dist (c x y t) (c a b s) ≤ 4 * δ →
        ∃ j ≤ steps o a b, wordDist (S : Set Γ) (p x y i) (p a b j) ≤ K := by
      intro a b s hs0 hs1 hs
      obtain ⟨j, hj, hjs⟩ := exists_fraction (steps_pos o a b) (dist_le_steps o a b) hs0 hs1
      refine ⟨j, hj, hK _ _ ?_⟩
      have h1 := (dist_comm _ _).trans_le (hp a b j hj)
      have h2 := (hc a b).dist_eq s (dist (a • o) (b • o) * j / steps o a b)
      have h3 := dist_triangle4 (p x y i • o) (c x y t) (c a b s) (p a b j • o)
      have h5 := dist_triangle (c a b s) (c a b (dist (a • o) (b • o) * j / steps o a b))
        (p a b j • o)
      rw [h2] at h5
      linarith
    rcases exists_near_of_triangle hδ h4 (hc x z) (hc z y) hm with ⟨s, h0, h1, hs⟩ | ⟨s, h0, h1, hs⟩
    · obtain ⟨j, hj, h⟩ := key x z s h0 h1 hs
      exact ⟨j, Or.inl ⟨hj, h⟩⟩
    · obtain ⟨j, hj, h⟩ := key z y s h0 h1 hs
      exact ⟨j, Or.inr ⟨hj, h⟩⟩

end Action

end HyperbolicLatticeCouplings.Lib.Taut

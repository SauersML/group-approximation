/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Walls.Interfaces

/-!
# Walls of a stepped ground state: there is exactly one infinite wall

The base is `ℤ^2`. The ground state is the *staircase*: columns of height `0` on the union of the
two quadrants `[a₀, ∞) × [M, ∞)` and `[M, ∞) × [c₀, ∞)`, and of height `1` elsewhere. So its level
lines form a step with two infinite rays.

* `tame`: a configuration with this ground state has only finitely many finite walls.
* `existsUnique_infinite_wall`: it has exactly one infinite wall (section 4 of the paper "Interfaces
  and families of standard walls", proved there by hand).
* `decomposition`: so it is its base, which has exactly one wall, together with finitely many
  standard walls of the flat ground state.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Stepped

open Walls Walls.Compose

/-! ## The ground state -/

/-- The staircase. -/
def stair (a₀ c₀ M : ℤ) (x : Cell 2) : ℤ :=
  if a₀ ≤ x 0 ∧ M ≤ x 1 ∨ M ≤ x 0 ∧ c₀ ≤ x 1 then 0 else 1

/-- The face of the upper ray at the height `t` of the second coordinate. -/
def upFace (a₀ t : ℤ) : Piece 2 := .face ![a₀ - 1, t] 0

/-- The face of the right ray. -/
def rightFace (c₀ t : ℤ) : Piece 2 := .face ![t, c₀ - 1] 1

theorem add_dir_zero (a c : ℤ) : (![a, c] : Cell 2) + dir 0 = ![a + 1, c] := by
  funext j
  fin_cases j <;> simp [dir]

theorem add_dir_one (a c : ℤ) : (![a, c] : Cell 2) + dir 1 = ![a, c + 1] := by
  funext j
  fin_cases j <;> simp [dir]

theorem cell_eta (x : Cell 2) : x = ![x 0, x 1] := by
  funext j
  fin_cases j <;> rfl

theorem mem_upFace {a₀ t : ℤ} {v : Cell 2} :
    v ∈ (upFace a₀ t).verts ↔ v 0 = a₀ ∧ t ≤ v 1 ∧ v 1 ≤ t + 1 := by
  simp only [upFace, Piece.verts, Set.mem_setOf_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  omega

theorem mem_rightFace {c₀ t : ℤ} {v : Cell 2} :
    v ∈ (rightFace c₀ t).verts ↔ v 1 = c₀ ∧ t ≤ v 0 ∧ v 0 ≤ t + 1 := by
  simp only [rightFace, Piece.verts, Set.mem_setOf_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  omega

/-! ## Far from the step -/

/-- Beyond `N` in one of the two coordinates. -/
def Far (N : ℤ) (x : Cell 2) : Prop :=
  N < x 0 ∨ x 0 < -N ∨ N < x 1 ∨ x 1 < -N

/-- `N` is large: the configuration is the ground state far away. -/
structure Large (a₀ c₀ M N : ℤ) (a : Cell 2 → Col) : Prop where
  ha : a₀ ≤ M
  hc : c₀ ≤ M
  big : -N < a₀ - 1 ∧ -N < c₀ - 1 ∧ M < N ∧ -N < M
  ground : ∀ x, Far N x → a x = flat (stair a₀ c₀ M x)

theorem exists_large {a₀ c₀ M : ℤ} (ha : a₀ ≤ M) (hc : c₀ ≤ M) {a : Cell 2 → Col}
    (h : IsConfig (stair a₀ c₀ M) a) : ∃ N, Large a₀ c₀ M N a := by
  obtain ⟨B, hB⟩ := (h.finite.image fun x ↦ |x 0| + |x 1|).bddAbove
  refine ⟨max B 0 + |a₀| + |c₀| + |M| + 2, ha, hc, ?_, fun x hx ↦ ?_⟩
  · have h1 := neg_abs_le a₀
    have h2 := neg_abs_le c₀
    have h3 := le_abs_self M
    have h4 := neg_abs_le M
    have h5 := le_max_right B 0
    have h6 := abs_nonneg a₀
    have h7 := abs_nonneg c₀
    omega
  by_contra hne
  have h1 : |x 0| + |x 1| ≤ B := hB ⟨x, hne, rfl⟩
  have h2 := le_max_left B 0
  have h3 := abs_nonneg a₀
  have h4 := abs_nonneg c₀
  have h5 := abs_nonneg M
  unfold Far at hx
  rcases abs_cases (x 0) with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
    rcases abs_cases (x 1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> omega

variable {a₀ c₀ M N : ℤ} {a : Cell 2 → Col}

theorem facts : Facts 2 :=
  facts_of_two_le le_rfl

theorem face_bad {x : Cell 2} {i : Fin 2} (h₁ : Far N x) (h₂ : Far N (x + dir i))
    (hN : Large a₀ c₀ M N a) :
    Piece.face x i ∈ bad a ↔ stair a₀ c₀ M x ≠ stair a₀ c₀ M (x + dir i) := by
  change a x ≠ a (x + dir i) ↔ _
  rw [hN.ground _ h₁, hN.ground _ h₂]
  exact not_congr ⟨fun h ↦ facts.flat_inj h, fun h ↦ congrArg flat h⟩

theorem up_far {t : ℤ} (ht : N < t) (s : ℤ) : Far N ![s, t] :=
  Or.inr (Or.inr (Or.inl ht))

theorem right_far {t : ℤ} (ht : N < t) (s : ℤ) : Far N ![t, s] :=
  Or.inl ht

theorem stair_up (hN : Large a₀ c₀ M N a) {t : ℤ} (ht : N < t) :
    stair a₀ c₀ M ![a₀ - 1, t] = 1 ∧ stair a₀ c₀ M ![a₀, t] = 0 := by
  have h1 := hN.ha
  have h2 := hN.big
  unfold stair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem stair_right (hN : Large a₀ c₀ M N a) {t : ℤ} (ht : N < t) :
    stair a₀ c₀ M ![t, c₀ - 1] = 1 ∧ stair a₀ c₀ M ![t, c₀] = 0 := by
  have h1 := hN.hc
  have h2 := hN.big
  unfold stair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem upFace_bad (hN : Large a₀ c₀ M N a) {t : ℤ} (ht : N < t) : upFace a₀ t ∈ bad a := by
  have h := stair_up hN ht
  refine (face_bad (up_far ht _) (by rw [add_dir_zero]; exact up_far ht _) hN).2 ?_
  rw [add_dir_zero, sub_add_cancel, h.1, h.2]
  exact one_ne_zero

theorem rightFace_bad (hN : Large a₀ c₀ M N a) {t : ℤ} (ht : N < t) :
    rightFace c₀ t ∈ bad a := by
  have h := stair_right hN ht
  refine (face_bad (right_far ht _) (by rw [add_dir_one]; exact right_far ht _) hN).2 ?_
  rw [add_dir_one, sub_add_cancel, h.1, h.2]
  exact one_ne_zero

/-- A far face in the first direction is bad only on the upper ray. -/
theorem bad_far_zero (hN : Large a₀ c₀ M N a) {x : Cell 2} (h₁ : Far N x)
    (h₂ : Far N (x + dir 0)) (h : Piece.face x 0 ∈ bad a) : x 0 = a₀ - 1 ∧ N < x 1 := by
  have h3 := (face_bad h₁ h₂ hN).1 h
  have h4 := hN.big
  have h5 := hN.ha
  have h6 := hN.hc
  rw [cell_eta x, add_dir_zero] at h3
  rw [cell_eta x, add_dir_zero] at h₂
  unfold Far at h₁ h₂
  unfold stair at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₂ h3
  split_ifs at h3 <;> first | exact absurd rfl h3 | omega

theorem bad_far_one (hN : Large a₀ c₀ M N a) {x : Cell 2} (h₁ : Far N x)
    (h₂ : Far N (x + dir 1)) (h : Piece.face x 1 ∈ bad a) : x 1 = c₀ - 1 ∧ N < x 0 := by
  have h3 := (face_bad h₁ h₂ hN).1 h
  have h4 := hN.big
  have h5 := hN.ha
  have h6 := hN.hc
  rw [cell_eta x, add_dir_one] at h3
  rw [cell_eta x, add_dir_one] at h₂
  unfold Far at h₁ h₂
  unfold stair at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₂ h3
  split_ifs at h3 <;> first | exact absurd rfl h3 | omega

/-! ## The rays lie in walls -/

/-- A family of bad pieces along a ray, each touching the next, lies in one wall. -/
theorem ray_mem (p : ℤ → Piece 2) (v : ℤ → Cell 2) (hbad : ∀ t, N < t → p t ∈ bad a)
    (h₁ : ∀ t, v t ∈ (p t).verts) (h₂ : ∀ t, v (t + 1) ∈ (p t).verts)
    {w : Set (Piece 2)} (hw : IsWall (bad a) w) {t : ℤ} (ht : N < t) (hp : p t ∈ w) :
    ∀ s, N < s → p s ∈ w := by
  have up : ∀ s, N < s → p s ∈ w → p (s + 1) ∈ w := fun s hs h ↦
    facts.mem_wall hw (hbad _ (by omega)) (h₁ (s + 1)) ⟨_, h, h₂ s⟩
  have down : ∀ s, N < s → p (s + 1) ∈ w → p s ∈ w := fun s hs h ↦
    facts.mem_wall hw (hbad _ hs) (h₂ s) ⟨_, h, h₁ (s + 1)⟩
  have hall : ∀ n : ℕ, p (N + 1 + n) ∈ w ↔ p (N + 1) ∈ w := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [← ih, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact ⟨down _ (by omega), up _ (by omega)⟩
  intro s hs
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t = N + 1 + m := ⟨(t - N - 1).toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s = N + 1 + n := ⟨(s - N - 1).toNat, by omega⟩
  rw [hn, hall n, ← hall m, ← hm]
  exact hp

theorem up_mem (hN : Large a₀ c₀ M N a) {w : Set (Piece 2)} (hw : IsWall (bad a) w) {t : ℤ}
    (ht : N < t) (hp : upFace a₀ t ∈ w) : ∀ s, N < s → upFace a₀ s ∈ w :=
  ray_mem (upFace a₀) (fun t ↦ ![a₀, t]) (fun _ h ↦ upFace_bad hN h)
    (fun t ↦ mem_upFace.2 (by simp)) (fun t ↦ mem_upFace.2 (by simp)) hw ht hp

theorem right_mem (hN : Large a₀ c₀ M N a) {w : Set (Piece 2)} (hw : IsWall (bad a) w) {t : ℤ}
    (ht : N < t) (hp : rightFace c₀ t ∈ w) : ∀ s, N < s → rightFace c₀ s ∈ w :=
  ray_mem (rightFace c₀) (fun t ↦ ![t, c₀]) (fun _ h ↦ rightFace_bad hN h)
    (fun t ↦ mem_rightFace.2 (by simp)) (fun t ↦ mem_rightFace.2 (by simp)) hw ht hp

/-! ## The sum around a rectangle -/

/-- A closed function on the faces has the same sum along the two ways around a rectangle. -/
theorem closed_rectangle {δ : Cell 2 → Fin 2 → ℤ} (hδ : Closed δ) (x y : ℤ) (n m : ℕ) :
    ∑ t ∈ Finset.range n, δ ![x + t, y] 0 + ∑ s ∈ Finset.range m, δ ![x + n, y + s] 1 =
      ∑ s ∈ Finset.range m, δ ![x, y + s] 1 +
        ∑ t ∈ Finset.range n, δ ![x + t, y + m] 0 := by
  have strip : ∀ (y : ℤ) (n : ℕ), ∑ t ∈ Finset.range n, δ ![x + t, y] 0 + δ ![x + n, y] 1 =
      δ ![x, y] 1 + ∑ t ∈ Finset.range n, δ ![x + t, y + 1] 0 := by
    intro y n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hδ ![x + n, y] 0 1
      rw [add_dir_zero, add_dir_one] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc x]
      omega
  induction m with
  | zero => simp
  | succ m ih =>
    have h := strip (y + m) n
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc y]
    omega

/-- The sum over a row in which only one term can be nonzero. -/
theorem sum_one (f : ℤ → ℤ) (x z : ℤ) (n : ℕ) (h₁ : x ≤ z) (h₂ : z < x + n)
    (h : ∀ u, u ≠ z → x ≤ u → u < x + n → f u = 0) :
    ∑ t ∈ Finset.range n, f (x + t) = f z := by
  have e : x + ((z - x).toNat : ℤ) = z := by omega
  rw [Finset.sum_eq_single (z - x).toNat, e]
  · intro t ht hne
    have h3 := Finset.mem_range.1 ht
    exact h _ (by omega) (by omega) (by omega)
  · intro ht
    exact absurd (Finset.mem_range.2 (by omega)) ht

/-- **A wall holds the upper ray if and only if it holds the right ray.** -/
theorem up_iff_right (hN : Large a₀ c₀ M N a) {w : Set (Piece 2)} (hw : IsWall (bad a) w) :
    upFace a₀ (N + 2) ∈ w ↔ rightFace c₀ (N + 2) ∈ w := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Cell 2 → ℤ, ∀ x, f x = height (a x) := ⟨_, fun _ ↦ rfl⟩
  have hstep : ∀ x i, Piece.face x i ∉ bad a → diff f x i = 0 := by
    intro x i h
    have h' : a x = a (x + dir i) := not_not.1 h
    unfold diff
    rw [hf, hf, h', sub_self]
  have hclosed : Closed (cut w (diff f)) := facts.closed_cut hw (facts.closed_diff f) hstep
  have hsub := facts.subset hw
  have h1 := hN.big
  have h2 := hN.ha
  have h3 := hN.hc
  -- a face of the boundary of the large square is in `w` only if it is on a ray
  have h0 : ∀ (x : Cell 2) (i : Fin 2), (Piece.face x i ∈ bad a → False) →
      cut w (diff f) x i = 0 := fun x i h ↦
    Decompose.cut_of_notMem fun hw' ↦ h (hsub hw')
  have far : ∀ u v : ℤ, u = -(N + 2) ∨ u = N + 2 ∨ v = -(N + 2) ∨ v = N + 2 →
      Far N ![u, v] := by
    intro u v h
    unfold Far
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 2 * (N + 2) := ⟨(2 * (N + 2)).toNat, by omega⟩
  have hR : -(N + 2) + (n : ℤ) = N + 2 := by omega
  have hrect := closed_rectangle hclosed (-(N + 2)) (-(N + 2)) n n
  rw [hR] at hrect
  have hbottom : ∑ t ∈ Finset.range n, cut w (diff f) ![-(N + 2) + t, -(N + 2)] 0 = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ h0 _ _ fun h ↦ ?_
    have h4 := bad_far_zero hN (far _ _ (Or.inr (Or.inr (Or.inl rfl))))
      (by rw [add_dir_zero]; exact far _ _ (Or.inr (Or.inr (Or.inl rfl)))) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    omega
  have hleft : ∑ s ∈ Finset.range n, cut w (diff f) ![-(N + 2), -(N + 2) + s] 1 = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ h0 _ _ fun h ↦ ?_
    have h4 := bad_far_one hN (far _ _ (Or.inl rfl))
      (by rw [add_dir_one]; exact far _ _ (Or.inl rfl)) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    omega
  have htop : ∑ t ∈ Finset.range n, cut w (diff f) ![-(N + 2) + t, N + 2] 0 =
      cut w (diff f) ![a₀ - 1, N + 2] 0 := by
    refine sum_one (fun u ↦ cut w (diff f) ![u, N + 2] 0) (-(N + 2)) (a₀ - 1) n (by omega)
      (by omega) fun u hu _ _ ↦ h0 _ _ fun h ↦ ?_
    have h4 := bad_far_zero hN (far _ _ (Or.inr (Or.inr (Or.inr rfl))))
      (by rw [add_dir_zero]; exact far _ _ (Or.inr (Or.inr (Or.inr rfl)))) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    omega
  have hright : ∑ s ∈ Finset.range n, cut w (diff f) ![N + 2, -(N + 2) + s] 1 =
      cut w (diff f) ![N + 2, c₀ - 1] 1 := by
    refine sum_one (fun u ↦ cut w (diff f) ![N + 2, u] 1) (-(N + 2)) (c₀ - 1) n (by omega)
      (by omega) fun u hu _ _ ↦ h0 _ _ fun h ↦ ?_
    have h4 := bad_far_one hN (far _ _ (Or.inr (Or.inl rfl)))
      (by rw [add_dir_one]; exact far _ _ (Or.inr (Or.inl rfl))) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    omega
  rw [hbottom, hleft, htop, hright, zero_add, zero_add] at hrect
  have ht : N < N + 2 := by omega
  have dup : diff f ![a₀ - 1, N + 2] 0 = -1 := by
    unfold diff
    rw [add_dir_zero, sub_add_cancel, hf, hf, hN.ground _ (up_far ht _),
      hN.ground _ (up_far ht _), height_flat, height_flat, (stair_up hN ht).1,
      (stair_up hN ht).2, zero_sub]
  have dright : diff f ![N + 2, c₀ - 1] 1 = -1 := by
    unfold diff
    rw [add_dir_one, sub_add_cancel, hf, hf, hN.ground _ (right_far ht _),
      hN.ground _ (right_far ht _), height_flat, height_flat, (stair_right hN ht).1,
      (stair_right hN ht).2, zero_sub]
  have cup : cut w (diff f) ![a₀ - 1, N + 2] 0 = if upFace a₀ (N + 2) ∈ w then -1 else 0 := by
    split_ifs with h
    · rw [Decompose.cut_of_mem h, dup]
    · exact Decompose.cut_of_notMem h
  have cright : cut w (diff f) ![N + 2, c₀ - 1] 1 =
      if rightFace c₀ (N + 2) ∈ w then -1 else 0 := by
    split_ifs with h
    · rw [Decompose.cut_of_mem h, dright]
    · exact Decompose.cut_of_notMem h
  rw [cup, cright] at hrect
  by_cases hu : upFace a₀ (N + 2) ∈ w <;> by_cases hr : rightFace c₀ (N + 2) ∈ w
  · exact iff_of_true hu hr
  · rw [if_pos hu, if_neg hr] at hrect
    omega
  · rw [if_neg hu, if_pos hr] at hrect
    omega
  · exact iff_of_false hu hr

/-! ## Exactly one infinite wall -/

/-- The pieces at a cell of the square of side `2 N + 2`. -/
def core (N : ℤ) : Set (Piece 2) :=
  {p | match p with
    | .cell x => ¬ Far (N + 1) x
    | .face x _ => ¬ Far (N + 1) x}

theorem finite_core (N : ℤ) : (core N).Finite := by
  have hbox : {x : Cell 2 | ¬ Far (N + 1) x}.Finite := by
    refine (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(N + 1)) (N + 1)).finite_toSet.subset
      fun x hx ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have h : ¬(N + 1 < x 0 ∨ x 0 < -(N + 1) ∨ N + 1 < x 1 ∨ x 1 < -(N + 1)) := hx
    fin_cases j <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  refine ((hbox.image Piece.cell).union
    ((hbox.prod (Set.finite_univ (α := Fin 2))).image fun y ↦ Piece.face y.1 y.2)).subset
    fun p hp ↦ ?_
  cases p with
  | cell x => exact Or.inl ⟨x, hp, rfl⟩
  | face x i => exact Or.inr ⟨(x, i), ⟨hp, Set.mem_univ _⟩, rfl⟩

/-- A wall with a piece far away holds the upper ray. -/
theorem up_of_far (hN : Large a₀ c₀ M N a) {w : Set (Piece 2)} (hw : IsWall (bad a) w)
    {p : Piece 2} (hp : p ∈ w) (hfar : p ∉ core N) : upFace a₀ (N + 2) ∈ w := by
  have hb := facts.subset hw hp
  have ht : N < N + 2 := by omega
  have mono : ∀ x : Cell 2, Far (N + 1) x → Far N x ∧ ∀ i, Far N (x + dir i) := by
    intro x hx
    unfold Far at hx
    refine ⟨by unfold Far; omega, fun i ↦ ?_⟩
    have h : ∀ j, x j ≤ (x + dir i : Cell 2) j ∧ (x + dir i : Cell 2) j ≤ x j + 1 := by
      intro j
      by_cases hj : j = i
      · rw [hj, Decompose.dir_same]
        omega
      · rw [Decompose.dir_ne x hj]
        omega
    -- the neighbour is at most one step further
    have h0 := h 0
    have h1 := h 1
    unfold Far
    omega
  cases p with
  | cell x =>
    have hx : Far (N + 1) x := not_not.1 hfar
    refine absurd ?_ (show ¬ Regular (a x) from hb)
    exact ⟨_, hN.ground x (mono x hx).1⟩
  | face x i =>
    have hx : Far (N + 1) x := not_not.1 hfar
    obtain ⟨h1, h2⟩ := mono x hx
    have hi : i = 0 ∨ i = 1 := by
      have := i.isLt
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi with rfl | rfl
    · have h := bad_far_zero hN h1 (h2 0) hb
      have e : Piece.face x 0 = upFace a₀ (x 1) := by
        unfold upFace
        rw [← h.1, ← cell_eta x]
      rw [e] at hp
      exact up_mem hN hw h.2 hp _ ht
    · have h := bad_far_one hN h1 (h2 1) hb
      have e : Piece.face x 1 = rightFace c₀ (x 0) := by
        unfold rightFace
        rw [← h.1, ← cell_eta x]
      rw [e] at hp
      exact (up_iff_right hN hw).2 (right_mem hN hw h.2 hp _ ht)

theorem infinite_of_up (hN : Large a₀ c₀ M N a) {w : Set (Piece 2)} (hw : IsWall (bad a) w)
    (h : upFace a₀ (N + 2) ∈ w) : w.Infinite := by
  have hinj : Function.Injective fun n : ℕ ↦ upFace a₀ (N + 1 + n) := by
    intro m n h
    injection h with h1 _
    have h2 := congrFun h1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact up_mem hN hw (by omega) h _ (by omega)

/-- **There are only finitely many finite walls.** -/
theorem tame {a₀ c₀ M : ℤ} (ha : a₀ ≤ M) (hc : c₀ ≤ M) : Tame (stair a₀ c₀ M) := by
  intro a h
  obtain ⟨N, hN⟩ := exists_large ha hc h
  refine (finite_core N).finite_subsets.subset fun w hw p hp ↦ ?_
  by_contra hfar
  exact infinite_of_up hN hw.1 (up_of_far hN hw.1 hp hfar) hw.2

/-- **A stepped ground state gives exactly one infinite wall.** -/
theorem existsUnique_infinite_wall {a₀ c₀ M : ℤ} (ha : a₀ ≤ M) (hc : c₀ ≤ M)
    {a : Cell 2 → Col} (h : IsConfig (stair a₀ c₀ M) a) :
    ∃! w, IsWall (bad a) w ∧ w.Infinite := by
  obtain ⟨N, hN⟩ := exists_large ha hc h
  obtain ⟨w, hw, hmem⟩ := facts.exists_wall (upFace_bad hN (show N < N + 2 by omega))
  refine ⟨w, ⟨hw, infinite_of_up hN hw hmem⟩, fun w' hw' ↦ ?_⟩
  obtain ⟨p, hp, hfar⟩ := hw'.2.exists_notMem_finite (finite_core N)
  have h' := up_of_far hN hw'.1 hp hfar
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (upFace a₀ (N + 2)).verts :=
    ⟨![a₀, N + 2], mem_upFace.2 (by simp)⟩
  exact Set.disjoint_left.1 (facts.disjoint hw'.1 hw hne) ⟨_, h', hv⟩ ⟨_, hmem, hv⟩

/-- **The description of a stepped configuration**: a base with exactly one wall, and finitely many
standard walls of the flat ground state. -/
theorem decomposition {a₀ c₀ M : ℤ} (ha : a₀ ≤ M) (hc : c₀ ≤ M) {a : Cell 2 → Col}
    (h : IsConfig (stair a₀ c₀ M) a) :
    IsFamily (stair a₀ c₀ M) (rest a) (family a) ∧ compose (rest a) (family a) = a ∧
      ∃! w, IsWall (bad (rest a)) w := by
  have hf : FewWalls a := tame ha hc a h
  refine ⟨isFamily_family facts h hf, compose_family facts h hf, ?_⟩
  obtain ⟨w, hw, huniq⟩ := existsUnique_infinite_wall ha hc h
  exact ⟨w, (facts.wall_rest h hf).2 hw, fun w' hw' ↦ huniq w' ((facts.wall_rest h hf).1 hw')⟩

end ColdIsing.Stepped

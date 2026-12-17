/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Places.Tube
public import LightRoadNetworks.Report
/-!
# Trees of hops

One travels from `a` to `b` over a point `p` between them, and then in the same way from `a` to `p` and from `p` to `b`,
until all hops are at places where roads are built. This gives a binary tree. Each inner node has a place `y = (j, q)`, and
the detour over its point `p` costs at most `K * w y`. The tree is used only if the sum of all `w y` is at most `ε * dist a b`.
Otherwise the pair *fails*, and roads are built around its place.

The main result is `HopSystem.exists_failed`: the scales `2 ^ j` of the failed places add up to at most `840 / ε` times the sum
of `w y` over a finite set of places. For this one has to know that a place occurs at most `840` times in one tree
(`HopTree.count_le`), and that it does not occur in the trees of two failed pairs (`HopTree.notMem_of_near`).

The plan to build where bends have added up is due to J. Azzam and R. Schul. The trees are there because the detour here is
`1 + ε`, not a constant.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks.Places

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairs of points with their places `(j, q)`, and the numbers `w` that measure how much the set bends at a place. -/
structure HopSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  pair : E → E → Prop
  pts : Set E
  place : E → E → ℤ × E
  w : ℤ × E → ℝ
  K : ℝ
  ε : ℝ
  left_mem : ∀ {a b}, pair a b → a ∈ pts
  right_mem : ∀ {a b}, pair a b → b ∈ pts
  scale_le : ∀ {a b}, pair a b → (2 : ℝ) ^ (place a b).1 ≤ dist a b
  lt_scale : ∀ {a b}, pair a b → dist a b < 2 * 2 ^ (place a b).1
  dist_place : ∀ {a b}, pair a b → dist a (place a b).2 ≤ 2 * 2 ^ (place a b).1
  w_nonneg : ∀ y, 0 ≤ w y
  K_nonneg : 0 ≤ K
  ε_pos : 0 < ε
  small : K * (3 * ε) ≤ 1 / 120000

namespace HopSystem

variable (H : HopSystem E)

/-- The point `p` is between `a` and `b`, and the turns at `a`, `p` and `b` are close to `0` or to `π`. -/
structure IsSplit (a p b : E) : Prop where
  left_ge : 19 / 100 * dist a b ≤ dist a p
  left_le : dist a p ≤ 81 / 100 * dist a b
  right_ge : 19 / 100 * dist a b ≤ dist p b
  right_le : dist p b ≤ 81 / 100 * dist a b
  add_le : dist a p + dist p b ≤ dist a b + H.K * H.w (H.place a b)
  w_le : H.w (H.place a b) ≤ H.ε * dist a b
  opp : (inner ℝ (a - p) (b - p) : ℝ) ≤ 0
  at_left : ∀ y ∈ H.pts, 19 / 100 * dist a b ≤ dist a y → dist a y ≤ dist a b →
    (inner ℝ (b - a) (y - a) : ℝ) ≤ 0 → (inner ℝ (p - a) (y - a) : ℝ) ≤ 0
  at_right : ∀ y ∈ H.pts, 19 / 100 * dist a b ≤ dist b y → dist b y ≤ dist a b →
    (inner ℝ (a - b) (y - b) : ℝ) ≤ 0 → (inner ℝ (p - b) (y - b) : ℝ) ≤ 0

/-- The sum of `w` over a multiset of places. -/
noncomputable def wt (σ : Multiset (ℤ × E)) : ℝ := (σ.map H.w).sum

#report in theorem wt_zero : H.wt 0 = 0 := by
  unfold wt
  rw [Multiset.map_zero, Multiset.sum_zero]

#report in theorem wt_cons (y : ℤ × E) (σ : Multiset (ℤ × E)) : H.wt (y ::ₘ σ) = H.w y + H.wt σ := by
  unfold wt
  rw [Multiset.map_cons, Multiset.sum_cons]

#report in theorem wt_add (σ τ : Multiset (ℤ × E)) : H.wt (σ + τ) = H.wt σ + H.wt τ := by
  unfold wt
  rw [Multiset.map_add, Multiset.sum_add]

#report in theorem wt_nonneg (σ : Multiset (ℤ × E)) : 0 ≤ H.wt σ := by
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
  exact H.w_nonneg y

#report in theorem wt_mono {σ τ : Multiset (ℤ × E)} (h : σ ≤ τ) : H.wt σ ≤ H.wt τ := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [H.wt_add]
  linarith [H.wt_nonneg u]

#report in theorem K_mul_wt_node (y : ℤ × E) (σ τ : Multiset (ℤ × E)) :
    H.K * H.wt (y ::ₘ (σ + τ)) = H.K * H.w y + H.K * H.wt σ + H.K * H.wt τ := by
  rw [H.wt_cons, H.wt_add]
  ring

#report in theorem K_mul_le {s L : ℝ} (h : s ≤ 3 * H.ε * L) (hL : 0 ≤ L) : H.K * s ≤ 1 / 120000 * L := by
  have h1 := mul_le_mul_of_nonneg_left h H.K_nonneg
  have h2 := mul_le_mul_of_nonneg_right H.small hL
  linarith

#report in /-- The class of a pair is at least `n` if its distance is at least `2 ^ n`. -/
theorem le_fst {a b : E} (hG : H.pair a b) {n : ℤ} (h : (2 : ℝ) ^ n ≤ dist a b) : n ≤ (H.place a b).1 := by
  have h1 := h.trans_lt (H.lt_scale hG)
  rw [← zpow_one_add₀ (two_ne_zero' ℝ)] at h1
  have h2 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h1
  linarith

/-- `HopTree H I a b σ`: there is a tree of hops from `a` to `b` whose leaves have places in `I`, and `σ` is the multiset of
the places of its inner nodes. At each inner node the sums of `w` over the two parts are small. -/
inductive HopTree (I : Set (ℤ × E)) : E → E → Multiset (ℤ × E) → Prop
  | leaf {a b : E} (hG : H.pair a b) (h : H.place a b ∈ I) : HopTree I a b 0
  | node {a p b : E} {σ τ : Multiset (ℤ × E)} (hG : H.pair a b) (h : H.place a b ∉ I) (hs : H.IsSplit a p b)
      (h₁ : HopTree I a p σ) (h₂ : HopTree I p b τ) (hσ : H.wt σ ≤ H.ε * dist a p)
      (hτ : H.wt τ ≤ H.ε * dist p b) : HopTree I a b (H.place a b ::ₘ (σ + τ))

variable {H} {I : Set (ℤ × E)} {a b : E} {σ : Multiset (ℤ × E)}

namespace HopTree

#report in theorem pair (h : H.HopTree I a b σ) : H.pair a b := by
  cases h with
  | leaf hG _ => exact hG
  | node hG _ _ _ _ _ _ => exact hG

#report in theorem wt_le (h : H.HopTree I a b σ) : H.wt σ ≤ 3 * H.ε * dist a b := by
  have h0 : 0 ≤ H.ε * dist a b := mul_nonneg H.ε_pos.le dist_nonneg
  cases h with
  | leaf _ _ =>
    rw [H.wt_zero]
    linarith
  | node _ _ hs _ _ hσ hτ =>
    rw [H.wt_cons, H.wt_add]
    have h3 := mul_le_mul_of_nonneg_left hs.left_le H.ε_pos.le
    have h4 := mul_le_mul_of_nonneg_left hs.right_le H.ε_pos.le
    linarith [hs.w_le]

#report in /-- Each place of the tree is the place of a pair, is not larger than the pair at the root, and is near a point with a small
detour. -/
theorem of_mem (h : H.HopTree I a b σ) {y : ℤ × E} (hy : y ∈ σ) :
    (2 : ℝ) ^ y.1 ≤ dist a b ∧ (∃ u v, H.pair u v ∧ H.place u v = y) ∧
      ∃ c, dist c y.2 ≤ 2 * 2 ^ y.1 ∧ dist a c + dist c b ≤ dist a b + H.K * H.wt σ := by
  induction h with
  | leaf _ _ => exact absurd hy (Multiset.notMem_zero y)
  | @node a p b σ τ hG _ hs _ _ _ _ ih₁ ih₂ =>
    have k0 := mul_nonneg H.K_nonneg (H.w_nonneg (H.place a b))
    have k1 := mul_nonneg H.K_nonneg (H.wt_nonneg σ)
    have k2 := mul_nonneg H.K_nonneg (H.wt_nonneg τ)
    have hadd := hs.add_le
    have hab : 0 ≤ dist a b := dist_nonneg
    rw [H.K_mul_wt_node]
    rcases Multiset.mem_cons.1 hy with h3 | hy
    · rw [h3]
      refine ⟨H.scale_le hG, ⟨a, b, hG, rfl⟩, a, H.dist_place hG, ?_⟩
      rw [dist_self]
      linarith
    rcases Multiset.mem_add.1 hy with hy | hy
    · obtain ⟨h3, h4, c, h5, h6⟩ := ih₁ hy
      refine ⟨by linarith [hs.left_le], h4, c, h5, ?_⟩
      linarith [dist_triangle c p b]
    · obtain ⟨h3, h4, c, h5, h6⟩ := ih₂ hy
      refine ⟨by linarith [hs.right_le], h4, c, h5, ?_⟩
      linarith [dist_triangle a p c]

#report in theorem exists_near (h : H.HopTree I a b σ) {y : ℤ × E} (hy : y ∈ σ) :
    ∃ c, dist c y.2 ≤ 2 * 2 ^ y.1 ∧ dist a c + dist c b ≤ (1 + 1 / 120000) * dist a b := by
  obtain ⟨-, -, c, h1, h2⟩ := h.of_mem hy
  have h3 := H.K_mul_le h.wt_le dist_nonneg
  exact ⟨c, h1, by linarith⟩

#report in /-- With more roads the tree gets smaller. -/
theorem mono {I' : Set (ℤ × E)} (hI : I ⊆ I') (h : H.HopTree I a b σ) :
    ∃ σ' ≤ σ, H.HopTree I' a b σ' := by
  induction h with
  | leaf hG h => exact ⟨0, le_rfl, .leaf hG (hI h)⟩
  | @node a p b σ τ hG _ hs _ _ hσ hτ ih₁ ih₂ =>
    by_cases h' : H.place a b ∈ I'
    · exact ⟨0, Multiset.zero_le _, .leaf hG h'⟩
    obtain ⟨σ', h3, h4⟩ := ih₁
    obtain ⟨τ', h5, h6⟩ := ih₂
    exact ⟨_, Multiset.cons_le_cons _ (add_le_add h3 h5),
      .node hG h' hs h4 h6 ((H.wt_mono h3).trans hσ) ((H.wt_mono h5).trans hτ)⟩

end HopTree

section Count

variable [DecidableEq E]

#report in theorem count_node (hG : H.pair a b) {y : ℤ × E} (hab : 2 * 2 ^ y.1 ≤ dist a b) (σ τ : Multiset (ℤ × E)) :
    (H.place a b ::ₘ (σ + τ)).count y = σ.count y + τ.count y := by
  have hne : y ≠ H.place a b := by
    intro h
    rw [h] at hab
    linarith [H.lt_scale hG]
  rw [Multiset.count_cons_of_ne hne, Multiset.count_add]

#report in /-- A place occurs in a tree at most as often as there is room for it. -/
theorem HopTree.count_add_one_mul_le (h : H.HopTree I a b σ) (y : ℤ × E)
    (hy : 19 / 100 * (2 : ℝ) ^ y.1 ≤ dist a b) :
    ((σ.count y : ℝ) + 1) * 2 ^ y.1 ≤ 6 * (dist a b + H.K * H.wt σ) := by
  have hD : (0 : ℝ) < 2 ^ y.1 := zpow_pos two_pos _
  induction h with
  | leaf _ _ =>
    rw [Multiset.count_zero, H.wt_zero, Nat.cast_zero]
    linarith
  | @node a p b σ τ hG h hs h₁ h₂ hσ hτ ih₁ ih₂ =>
    by_cases hab : (2 : ℝ) ^ y.1 ≤ dist a b
    · have h3 := ih₁ (by linarith [hs.left_ge])
      have h4 := ih₂ (by linarith [hs.right_ge])
      have h5 : (H.place a b ::ₘ (σ + τ)).count y ≤ σ.count y + τ.count y + 1 := by
        rw [Multiset.count_cons, Multiset.count_add]
        split_ifs
        · exact le_rfl
        · exact Nat.add_le_add_left (Nat.zero_le 1) _
      have h6 : ((H.place a b ::ₘ (σ + τ)).count y : ℝ) ≤ σ.count y + τ.count y + 1 := by exact_mod_cast h5
      have h7 : (((H.place a b ::ₘ (σ + τ)).count y : ℝ) + 1) * 2 ^ y.1 ≤
          ((σ.count y + 1) + (τ.count y + 1)) * 2 ^ y.1 :=
        mul_le_mul_of_nonneg_right (by linarith) hD.le
      rw [H.K_mul_wt_node]
      linarith [hs.add_le]
    · have h3 : y ∉ H.place a b ::ₘ (σ + τ) := fun h3 ↦
        hab ((HopTree.node hG h hs h₁ h₂ hσ hτ).of_mem h3).1
      have h4 := mul_nonneg H.K_nonneg (H.wt_nonneg (H.place a b ::ₘ (σ + τ)))
      rw [Multiset.count_eq_zero_of_notMem h3, Nat.cast_zero]
      linarith

#report in theorem HopTree.count_le_of_dist_le (h : H.HopTree I a b σ) (y : ℤ × E) (hy : dist a b ≤ 60 * 2 ^ y.1) :
    σ.count y ≤ 420 := by
  have hD : (0 : ℝ) < 2 ^ y.1 := zpow_pos two_pos _
  by_cases h1 : y ∈ σ
  · have h2 := (h.of_mem h1).1
    have h3 := h.count_add_one_mul_le y (by linarith)
    have h4 := H.K_mul_le h.wt_le dist_nonneg
    have h5 : ((σ.count y : ℝ) + 1) * 2 ^ y.1 ≤ 421 * 2 ^ y.1 := by linarith
    have h6 := le_of_mul_le_mul_right h5 hD
    have h7 : (σ.count y : ℝ) ≤ 420 := by linarith
    exact_mod_cast h7
  · rw [Multiset.count_eq_zero_of_notMem h1]
    exact Nat.zero_le _

#report in /-- A place near one end of the tree occurs only in the part near this end. -/
theorem HopTree.count_near (h : H.HopTree I a b σ) (y : ℤ × E) :
    (dist y.2 a ≤ 7 * 2 ^ y.1 → σ.count y ≤ 420) ∧ (dist y.2 b ≤ 7 * 2 ^ y.1 → σ.count y ≤ 420) := by
  have hD : (0 : ℝ) < 2 ^ y.1 := zpow_pos two_pos _
  induction h with
  | leaf _ _ =>
    rw [Multiset.count_zero]
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
  | @node a p b σ τ hG h hs h₁ h₂ hσ hτ ih₁ ih₂ =>
    rcases le_or_gt (dist a b) (60 * 2 ^ y.1) with hab | hab
    · have h3 := (HopTree.node hG h hs h₁ h₂ hσ hτ).count_le_of_dist_le y hab
      exact ⟨fun _ ↦ h3, fun _ ↦ h3⟩
    rw [count_node (y := y) hG (by linarith) σ τ]
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
    · have h4 : y ∉ τ := by
        intro h4
        obtain ⟨c, h5, h6⟩ := h₂.exists_near h4
        have h7 := dist_triangle4 a y.2 c b
        rw [dist_comm a y.2, dist_comm y.2 c] at h7
        have h8 : 0 ≤ dist p c := dist_nonneg
        linarith [hs.right_le]
      rw [Multiset.count_eq_zero_of_notMem h4, add_zero]
      exact ih₁.1 h3
    · have h4 : y ∉ σ := by
        intro h4
        obtain ⟨c, h5, h6⟩ := h₁.exists_near h4
        have h7 := dist_triangle4 a c y.2 b
        have h8 : 0 ≤ dist c p := dist_nonneg
        linarith [hs.left_le]
      rw [Multiset.count_eq_zero_of_notMem h4, zero_add]
      exact ih₂.2 h3

end Count

#report in /-- Points near two segments that leave `c` in opposite directions are far from each other. -/
theorem dist_le_of_opposite {c x x' p u u' : E}
    (h1 : dist c p + dist p x ≤ (1 + 1 / 120000) * dist c x) (hp : dist p x ≤ 81 / 100 * dist c x)
    (hu : dist p u + dist u x ≤ (1 + 1 / 120000) * dist p x)
    (hu' : dist c u' + dist u' x' ≤ (1 + 1 / 120000) * dist c x') (hx : dist c x' ≤ dist c x)
    (hi : (inner ℝ (x - c) (x' - c) : ℝ) ≤ 0) : dist c u ≤ 5 / 4 * dist u u' := by
  have hL : 0 ≤ dist c x := dist_nonneg
  have hL' : 0 ≤ dist c x' := dist_nonneg
  have h2 : dist c u + dist u x ≤ (1 + 1 / 40000) * dist c x := by linarith [dist_triangle c p u]
  have h2' : dist c u' + dist u' x' ≤ (1 + 1 / 40000) * dist c x' := by linarith
  obtain ⟨z, hz, h3⟩ := exists_mem_segment_of_add_le (by norm_num) (by norm_num) h2
  obtain ⟨z', hz', h3'⟩ := exists_mem_segment_of_add_le (by norm_num) (by norm_num) h2'
  have h4 : dist u z ≤ 1 / 100 * dist c x := by
    refine (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) hL)).1 (h3.trans_eq ?_)
    ring
  have h4' : dist u' z' ≤ 1 / 100 * dist c x' := by
    refine (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) hL')).1 (h3'.trans_eq ?_)
    ring
  have h7 : (inner ℝ (z - c) (z' - c) : ℝ) ≤ 0 := by
    rw [segment_eq_image'] at hz hz'
    obtain ⟨s, hs, hs'⟩ := hz
    obtain ⟨t, ht, ht'⟩ := hz'
    have hs'' : c + s • (x - c) = z := hs'
    have ht'' : c + t • (x' - c) = z' := ht'
    have e : z - c = s • (x - c) := by rw [← hs'', add_sub_cancel_left]
    have e' : z' - c = t • (x' - c) := by rw [← ht'', add_sub_cancel_left]
    rw [e, e', real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1 (mul_nonpos_of_nonneg_of_nonpos ht.1 hi)
  have h8 : dist z c ≤ dist z z' := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    have h9 := norm_sub_sq_real (z - c) (z' - c)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at h9
    linarith [sq_nonneg (dist z' c)]
  have h10 := dist_triangle4 z u u' z'
  have h11 := dist_triangle c z u
  have h12 := dist_triangle c u x
  have h13 : 0 ≤ dist p u := dist_nonneg
  have h14 : 0 ≤ dist u u' := dist_nonneg
  linarith [dist_comm z u, dist_comm c z]

variable (H) in
/-- A tree with one end at `c`. -/
def Arm (I : Set (ℤ × E)) (c x : E) (σ : Multiset (ℤ × E)) : Prop :=
  H.HopTree I c x σ ∨ H.HopTree I x c σ

namespace Arm

variable {c x : E} {y : ℤ × E}

#report in theorem left_mem (h : H.Arm I c x σ) : c ∈ H.pts :=
  h.elim (fun h ↦ H.left_mem h.pair) fun h ↦ H.right_mem h.pair

#report in theorem right_mem (h : H.Arm I c x σ) : x ∈ H.pts :=
  h.elim (fun h ↦ H.right_mem h.pair) fun h ↦ H.left_mem h.pair

#report in theorem exists_near (h : H.Arm I c x σ) (hy : y ∈ σ) :
    ∃ u, dist u y.2 ≤ 2 * 2 ^ y.1 ∧ dist c u + dist u x ≤ (1 + 1 / 120000) * dist c x := by
  rcases h with h | h
  · exact h.exists_near hy
  · obtain ⟨u, h1, h2⟩ := h.exists_near hy
    exact ⟨u, h1, by linarith [dist_comm c u, dist_comm u x, dist_comm c x]⟩

#report in /-- A place of a tree with an end at `c` is near `c`, or in the near part, or in the far part. -/
theorem cases_mem (h : H.Arm I c x σ) (hy : y ∈ σ) :
    dist y.2 c ≤ 7 * 2 ^ y.1 ∨ ∃ p, dist c p + dist p x ≤ (1 + 1 / 120000) * dist c x ∧
      19 / 100 * dist c x ≤ dist c p ∧ dist c p ≤ 81 / 100 * dist c x ∧ dist p x ≤ 81 / 100 * dist c x ∧
      (∀ z ∈ H.pts, 19 / 100 * dist c x ≤ dist c z → dist c z ≤ dist c x →
        (inner ℝ (x - c) (z - c) : ℝ) ≤ 0 → (inner ℝ (p - c) (z - c) : ℝ) ≤ 0) ∧
      ((∃ σ₁ : Multiset (ℤ × E), σ₁.card < σ.card ∧ H.Arm I c p σ₁ ∧ y ∈ σ₁) ∨
        ∃ σ₂ : Multiset (ℤ × E), H.Arm I p x σ₂ ∧ y ∈ σ₂) := by
  have hD : (0 : ℝ) < 2 ^ y.1 := zpow_pos two_pos _
  rcases h with h | h
  · cases h with
    | leaf _ _ => exact absurd hy (Multiset.notMem_zero y)
    | @node _ p _ σ₁ σ₂ hG _ hs h₁ h₂ _ _ =>
      rcases Multiset.mem_cons.1 hy with h3 | hy
      · left
        have h4 := H.dist_place hG
        rw [← h3, dist_comm] at h4
        linarith
      right
      have h0 : 0 ≤ H.ε * dist c x := mul_nonneg H.ε_pos.le dist_nonneg
      have h3 := H.K_mul_le (s := H.w (H.place c x)) (L := dist c x) (by linarith [hs.w_le]) dist_nonneg
      refine ⟨p, by linarith [hs.add_le], hs.left_ge, hs.left_le, hs.right_le, hs.at_left, ?_⟩
      rcases Multiset.mem_add.1 hy with hy | hy
      · refine Or.inl ⟨σ₁, ?_, Or.inl h₁, hy⟩
        rw [Multiset.card_cons, Multiset.card_add]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      · exact Or.inr ⟨σ₂, Or.inl h₂, hy⟩
  · cases h with
    | leaf _ _ => exact absurd hy (Multiset.notMem_zero y)
    | @node _ p _ σ₁ σ₂ hG _ hs h₁ h₂ _ _ =>
      rcases Multiset.mem_cons.1 hy with h3 | hy
      · left
        have h4 := H.dist_place hG
        have h5 := H.lt_scale hG
        rw [← h3] at h4 h5
        linarith [dist_triangle y.2 x c, dist_comm y.2 x]
      right
      have h0 : 0 ≤ H.ε * dist x c := mul_nonneg H.ε_pos.le dist_nonneg
      have h3 := H.K_mul_le (s := H.w (H.place x c)) (L := dist x c) (by linarith [hs.w_le]) dist_nonneg
      refine ⟨p, ?_⟩
      rw [dist_comm c p, dist_comm p x, dist_comm c x]
      refine ⟨by linarith [hs.add_le], hs.right_ge, hs.right_le, hs.left_le, hs.at_right, ?_⟩
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact Or.inr ⟨σ₁, Or.inr h₁, hy⟩
      · refine Or.inl ⟨σ₂, ?_, Or.inr h₂, hy⟩
        rw [Multiset.card_cons, Multiset.card_add]
        exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

#report in theorem opposite_step {n : ℕ} {x' : E} {σ' : Multiset (ℤ × E)}
    (ih : ∀ (c x x' : E) (σ σ' : Multiset (ℤ × E)), σ.card + σ'.card < n → H.Arm I c x σ → H.Arm I c x' σ' →
      y ∈ σ → y ∈ σ' → (inner ℝ (x - c) (x' - c) : ℝ) ≤ 0 → 19 / 100 * dist c x ≤ dist c x' →
      19 / 100 * dist c x' ≤ dist c x → dist y.2 c ≤ 7 * 2 ^ y.1)
    (hn : σ.card + σ'.card = n) (h : H.Arm I c x σ) (h' : H.Arm I c x' σ') (hy : y ∈ σ) (hy' : y ∈ σ')
    (hi : (inner ℝ (x - c) (x' - c) : ℝ) ≤ 0) (hr : 19 / 100 * dist c x ≤ dist c x')
    (hx : dist c x' ≤ dist c x) : dist y.2 c ≤ 7 * 2 ^ y.1 := by
  have h0 : 0 ≤ dist c x := dist_nonneg
  rcases h.cases_mem hy with h1 | ⟨p, h1, h2, h3, h4, h5, ⟨σ₁, h6, h7, h8⟩ | ⟨σ₂, h6, h7⟩⟩
  · exact h1
  · exact ih c p x' σ₁ σ' (by rw [← hn]; exact Nat.add_lt_add_right h6 _) h7 h' h8 hy'
      (h5 x' h'.right_mem hr hx hi) (by linarith) (by linarith)
  · obtain ⟨u, h8, h9⟩ := h6.exists_near h7
    obtain ⟨u', h10, h11⟩ := h'.exists_near hy'
    have h12 := dist_le_of_opposite h1 h4 h9 h11 hx hi
    have h13 := dist_triangle_right u u' y.2
    have h14 := dist_triangle y.2 u c
    linarith [dist_comm y.2 u, dist_comm u c]

#report in /-- If a place occurs in two trees that leave `c` in opposite directions and have similar lengths, then it is near `c`. -/
theorem opposite (n : ℕ) : ∀ (c x x' : E) (σ σ' : Multiset (ℤ × E)), σ.card + σ'.card < n → H.Arm I c x σ →
    H.Arm I c x' σ' → y ∈ σ → y ∈ σ' → (inner ℝ (x - c) (x' - c) : ℝ) ≤ 0 → 19 / 100 * dist c x ≤ dist c x' →
    19 / 100 * dist c x' ≤ dist c x → dist y.2 c ≤ 7 * 2 ^ y.1 := by
  induction n with
  | zero => exact fun _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro c x x' σ σ' hn h h' hy hy' hi h1 h2
    rcases le_total (dist c x') (dist c x) with h3 | h3
    · exact opposite_step (fun c x x' σ σ' h4 ↦ ih c x x' σ σ' (h4.trans_le (Nat.le_of_lt_succ hn))) rfl h h' hy hy'
        hi h1 h3
    · rw [Nat.add_comm] at hn
      rw [real_inner_comm] at hi
      exact opposite_step (fun c x x' σ σ' h4 ↦ ih c x x' σ σ' (h4.trans_le (Nat.le_of_lt_succ hn))) rfl h' h hy' hy
        hi h2 h3

end Arm

namespace HopTree

#report in /-- A place occurs at most `840` times in a tree. -/
theorem count_le [DecidableEq E] (h : H.HopTree I a b σ) (y : ℤ × E) : σ.count y ≤ 840 := by
  have hD : (0 : ℝ) < 2 ^ y.1 := zpow_pos two_pos _
  induction h with
  | leaf _ _ =>
    rw [Multiset.count_zero]
    exact Nat.zero_le _
  | @node a p b σ τ hG h hs h₁ h₂ hσ hτ ih₁ ih₂ =>
    rcases le_or_gt (dist a b) (60 * 2 ^ y.1) with hab | hab
    · exact ((HopTree.node hG h hs h₁ h₂ hσ hτ).count_le_of_dist_le y hab).trans (by norm_num)
    rw [count_node (y := y) hG (by linarith) σ τ]
    by_cases h3 : y ∈ σ
    · by_cases h4 : y ∈ τ
      · have h0 : 0 ≤ dist a b := dist_nonneg
        have h5 : dist y.2 p ≤ 7 * 2 ^ y.1 := by
          refine Arm.opposite (σ.card + τ.card + 1) p a b σ τ (Nat.lt_succ_self _) (Or.inr h₁) (Or.inl h₂) h3 h4 hs.opp
            ?_ ?_
          · rw [dist_comm p a]
            linarith [hs.left_le, hs.right_ge]
          · rw [dist_comm p a]
            linarith [hs.left_ge, hs.right_le]
        exact (add_le_add ((h₁.count_near y).2 h5) ((h₂.count_near y).1 h5)).trans (by norm_num)
      · rw [Multiset.count_eq_zero_of_notMem h4, add_zero]
        exact ih₁
    · rw [Multiset.count_eq_zero_of_notMem h3, zero_add]
      exact ih₂

#report in theorem wt_le_sum [DecidableEq E] (h : H.HopTree I a b σ) : H.wt σ ≤ 840 * ∑ y ∈ σ.toFinset, H.w y := by
  have e : H.wt σ = ∑ y ∈ σ.toFinset, σ.count y • H.w y := Finset.sum_multiset_map_count σ H.w
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.count_le y) (H.w_nonneg y)

#report in /-- The places of a tree are not far from the place of its root. -/
theorem dist_place_le (h : H.HopTree I a b σ) {y : ℤ × E} (hy : y ∈ σ) :
    dist y.2 (H.place a b).2 ≤ 7 * 2 ^ (H.place a b).1 := by
  obtain ⟨c, h1, h2⟩ := h.exists_near hy
  have h3 := H.lt_scale h.pair
  have h4 := H.dist_place h.pair
  have h5 : (2 : ℝ) ^ y.1 ≤ 2 ^ (H.place a b).1 :=
    zpow_le_zpow_right₀ one_le_two (H.le_fst h.pair (h.of_mem hy).1)
  have h6 := dist_triangle4 y.2 c a (H.place a b).2
  have h7 : 0 ≤ dist c b := dist_nonneg
  have h8 : (0 : ℝ) < 2 ^ (H.place a b).1 := zpow_pos two_pos _
  linarith [dist_comm y.2 c, dist_comm c a]

#report in /-- Let `I` contain all places of the classes `x.1, ..., x.1 + 7` around the place `x`. Then no larger tree has an inner node
at a place near `x` whose class is at most that of `x`. -/
theorem notMem_of_near (h : H.HopTree I a b σ) {x y : ℤ × E}
    (hI : ∀ u v, H.pair u v → x.1 ≤ (H.place u v).1 → (H.place u v).1 ≤ x.1 + 7 →
      dist (H.place u v).2 x.2 ≤ 1024 * 2 ^ x.1 → H.place u v ∈ I)
    (hab : (2 : ℝ) ^ x.1 ≤ dist a b) (h1 : y.1 ≤ x.1) (h2 : dist y.2 x.2 ≤ 7 * 2 ^ x.1) : y ∉ σ := by
  have hD : (0 : ℝ) < 2 ^ x.1 := zpow_pos two_pos _
  have h7 : (2 : ℝ) ^ (x.1 + 7) = 128 * 2 ^ x.1 := by
    rw [zpow_add₀ (two_ne_zero' ℝ), mul_comm]
    norm_num
  induction h with
  | leaf _ _ => exact Multiset.notMem_zero y
  | @node a p b σ τ hG h hs h₁ h₂ hσ hτ ih₁ ih₂ =>
    intro hy
    have h3 := H.le_fst hG hab
    rcases le_or_gt (H.place a b).1 (x.1 + 7) with h4 | h4
    · refine h (hI a b hG h3 h4 ?_)
      have h5 := (HopTree.node hG h hs h₁ h₂ hσ hτ).dist_place_le hy
      have h6 : (2 : ℝ) ^ (H.place a b).1 ≤ 2 ^ (x.1 + 7) := zpow_le_zpow_right₀ one_le_two h4
      have h8 := dist_triangle_left (H.place a b).2 x.2 y.2
      linarith
    · have h6 : (2 : ℝ) ^ (x.1 + 7) ≤ 2 ^ (H.place a b).1 := zpow_le_zpow_right₀ one_le_two h4.le
      have h8 := H.scale_le hG
      rcases Multiset.mem_cons.1 hy with h9 | hy
      · rw [h9] at h1
        linarith
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact ih₁ (by linarith [hs.left_ge]) hy
      · exact ih₂ (by linarith [hs.right_ge]) hy

end HopTree

#report in variable (H) in
/-- **The rule.** Go through the pairs in the order of their distances. Each pair gets a tree of hops. If the sum of `w` over
its places is more than `ε * dist a b`, then roads are built at all places of `U (place a b)`, a neighbourhood of the place
of the pair. The scales of these failed places add up to at most `840 / ε` times the sum of `w` over a finite set `S` of
places. -/
theorem exists_failed (T : Finset (E × E)) (hT : ∀ u v, H.pair u v ↔ (u, v) ∈ T) (I₀ : Set (ℤ × E))
    (U : ℤ × E → Set (ℤ × E))
    (hsplit : ∀ a b, H.pair a b → H.place a b ∉ I₀ → ∃ p, H.IsSplit a p b ∧ H.pair a p ∧ H.pair p b)
    (hU : ∀ a b, H.pair a b → ∀ u v, H.pair u v → (H.place a b).1 ≤ (H.place u v).1 →
      (H.place u v).1 ≤ (H.place a b).1 + 7 → dist (H.place u v).2 (H.place a b).2 ≤ 1024 * 2 ^ (H.place a b).1 →
      H.place u v ∈ U (H.place a b)) :
    ∃ Fl S : Finset (ℤ × E), (∀ y ∈ Fl, ∃ u v, H.pair u v ∧ H.place u v = y) ∧
      (∀ y ∈ S, ∃ u v, H.pair u v ∧ H.place u v = y) ∧
      H.ε * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * ∑ y ∈ S, H.w y ∧
      ∀ a b, H.pair a b → ∃ σ, H.HopTree (I₀ ∪ ⋃ x ∈ Fl, U x) a b σ ∧ H.wt σ ≤ H.ε * dist a b := by
  classical
  have key : ∀ s : Finset (E × E), s ⊆ T →
      (∀ e ∈ s, ∀ t ∈ T, dist t.1 t.2 < dist e.1 e.2 → t ∈ s) →
      ∃ Fl S : Finset (ℤ × E), (∀ y ∈ Fl, ∃ e ∈ s, H.pair e.1 e.2 ∧ H.place e.1 e.2 = y) ∧
        (∀ y ∈ S, (∃ u v, H.pair u v ∧ H.place u v = y) ∧
          ∃ x ∈ Fl, y.1 ≤ x.1 ∧ dist y.2 x.2 ≤ 7 * 2 ^ x.1) ∧
        H.ε * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * ∑ y ∈ S, H.w y ∧
        ∀ e ∈ s, ∃ σ, H.HopTree (I₀ ∪ ⋃ x ∈ Fl, U x) e.1 e.2 σ ∧ H.wt σ ≤ H.ε * dist e.1 e.2 := by
    intro s
    refine Finset.induction_on_max_value (fun e : E × E ↦ dist e.1 e.2) s ?_ ?_
    · intro _ _
      refine ⟨∅, ∅, fun y hy ↦ absurd hy (Finset.notMem_empty y), fun y hy ↦ absurd hy (Finset.notMem_empty y), ?_,
        fun y hy ↦ absurd hy (Finset.notMem_empty y)⟩
      rw [Finset.sum_empty, Finset.sum_empty, mul_zero, mul_zero]
    · rintro ⟨a, b⟩ s - hle ih hsT hcl
      have hle' : ∀ e ∈ s, dist e.1 e.2 ≤ dist a b := hle
      obtain ⟨Fl, S, h1, h2, h3, h4⟩ := ih (fun x hx ↦ hsT (Finset.mem_insert_of_mem hx))
        (fun x hx t ht hlt ↦ (Finset.mem_insert.1 (hcl x (Finset.mem_insert_of_mem hx) t ht hlt)).resolve_left
          fun h ↦ by
            rw [h] at hlt
            exact absurd (hle' x hx) (not_le.2 hlt))
      have hG : H.pair a b := (hT a b).2 (hsT (Finset.mem_insert_self _ _))
      have hmem : ∀ t ∈ T, dist t.1 t.2 < dist a b → t ∈ s := fun t ht hlt ↦
        (Finset.mem_insert.1 (hcl _ (Finset.mem_insert_self _ _) t ht hlt)).resolve_left fun h ↦ by
          rw [h] at hlt
          exact lt_irrefl _ hlt
      have h0 : 0 < dist a b := lt_of_lt_of_le (zpow_pos two_pos _) (H.scale_le hG)
      -- the pair gets a tree with a small sum, and nothing is built
      have hgood : (∃ σ, H.HopTree (I₀ ∪ ⋃ x ∈ Fl, U x) a b σ ∧ H.wt σ ≤ H.ε * dist a b) →
          ∃ Fl S : Finset (ℤ × E), (∀ y ∈ Fl, ∃ e ∈ insert (a, b) s, H.pair e.1 e.2 ∧ H.place e.1 e.2 = y) ∧
            (∀ y ∈ S, (∃ u v, H.pair u v ∧ H.place u v = y) ∧
              ∃ x ∈ Fl, y.1 ≤ x.1 ∧ dist y.2 x.2 ≤ 7 * 2 ^ x.1) ∧
            H.ε * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * ∑ y ∈ S, H.w y ∧
            ∀ e ∈ insert (a, b) s, ∃ σ, H.HopTree (I₀ ∪ ⋃ x ∈ Fl, U x) e.1 e.2 σ ∧
              H.wt σ ≤ H.ε * dist e.1 e.2 := by
        intro h5
        refine ⟨Fl, S, fun y hy ↦ ?_, h2, h3, fun e he ↦ ?_⟩
        · obtain ⟨e, h6, h7⟩ := h1 y hy
          exact ⟨e, Finset.mem_insert_of_mem h6, h7⟩
        · rcases Finset.mem_insert.1 he with h6 | h6
          · rw [h6]
            exact h5
          · exact h4 e h6
      by_cases hJ : H.place a b ∈ I₀ ∪ ⋃ x ∈ Fl, U x
      · refine hgood ⟨0, .leaf hG hJ, ?_⟩
        rw [H.wt_zero]
        exact mul_nonneg H.ε_pos.le h0.le
      obtain ⟨p, hs, hp1, hp2⟩ := hsplit a b hG fun h ↦ hJ (mem_union_left _ h)
      obtain ⟨σ, hσ, hσ'⟩ := h4 (a, p) (hmem (a, p) ((hT a p).1 hp1)
        (lt_of_le_of_lt hs.left_le (by linarith)))
      obtain ⟨τ, hτ, hτ'⟩ := h4 (p, b) (hmem (p, b) ((hT p b).1 hp2)
        (lt_of_le_of_lt hs.right_le (by linarith)))
      have htree : H.HopTree (I₀ ∪ ⋃ x ∈ Fl, U x) a b (H.place a b ::ₘ (σ + τ)) := .node hG hJ hs hσ hτ hσ' hτ'
      rcases le_or_gt (H.wt (H.place a b ::ₘ (σ + τ))) (H.ε * dist a b) with hw | hw
      · exact hgood ⟨_, htree, hw⟩
      -- the pair fails
      have hself : H.place a b ∈ U (H.place a b) := by
        refine hU a b hG a b hG le_rfl (by linarith) ?_
        rw [dist_self]
        exact mul_nonneg (by norm_num) (zpow_pos two_pos _).le
      have hx : H.place a b ∉ Fl := fun h ↦ hJ (mem_union_right _ (mem_iUnion₂.2 ⟨_, h, hself⟩))
      have hdisj : Disjoint S (H.place a b ::ₘ (σ + τ)).toFinset := by
        refine Finset.disjoint_left.2 fun y hy hy' ↦ ?_
        obtain ⟨-, x, hx, h5, h6⟩ := h2 y hy
        obtain ⟨e, he, hG', h7⟩ := h1 x hx
        refine htree.notMem_of_near (x := x)
          (fun u v huv h8 h9 h10 ↦ mem_union_right _ (mem_iUnion₂.2 ⟨x, hx, ?_⟩)) ?_ h5 h6
          (Multiset.mem_toFinset.1 hy')
        · rw [← h7] at h8 h9 h10 ⊢
          exact hU _ _ hG' u v huv h8 h9 h10
        · rw [← h7]
          exact (H.scale_le hG').trans (hle' e he)
      have hsub : I₀ ∪ ⋃ x ∈ Fl, U x ⊆ I₀ ∪ ⋃ x ∈ insert (H.place a b) Fl, U x := by
        intro y hy
        rcases (mem_union _ _ _).1 hy with hy | hy
        · exact mem_union_left _ hy
        · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
          exact mem_union_right _ (mem_iUnion₂.2 ⟨x, Finset.mem_insert_of_mem hx, hy⟩)
      refine ⟨insert (H.place a b) Fl, S ∪ (H.place a b ::ₘ (σ + τ)).toFinset, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_,
        fun e he ↦ ?_⟩
      · rcases Finset.mem_insert.1 hy with h5 | h5
        · exact ⟨(a, b), Finset.mem_insert_self _ _, hG, h5.symm⟩
        · obtain ⟨e, h6, h7⟩ := h1 y h5
          exact ⟨e, Finset.mem_insert_of_mem h6, h7⟩
      · rcases Finset.mem_union.1 hy with h5 | h5
        · obtain ⟨h6, x, h7, h8⟩ := h2 y h5
          exact ⟨h6, x, Finset.mem_insert_of_mem h7, h8⟩
        · have h6 := Multiset.mem_toFinset.1 h5
          obtain ⟨h7, h8, -⟩ := htree.of_mem h6
          exact ⟨h8, H.place a b, Finset.mem_insert_self _ _, H.le_fst hG h7, htree.dist_place_le h6⟩
      · rw [Finset.sum_insert hx, Finset.sum_union hdisj]
        have h5 := htree.wt_le_sum
        have h6 := mul_le_mul_of_nonneg_left (H.scale_le hG) H.ε_pos.le
        linarith
      · rcases Finset.mem_insert.1 he with h6 | h6
        · rw [h6]
          refine ⟨0, .leaf hG (mem_union_right _ (mem_iUnion₂.2 ⟨_, Finset.mem_insert_self _ _, hself⟩)), ?_⟩
          rw [H.wt_zero]
          exact mul_nonneg H.ε_pos.le h0.le
        · obtain ⟨ρ, h7, h8⟩ := h4 e h6
          obtain ⟨ρ', h9, h10⟩ := h7.mono hsub
          exact ⟨ρ', h10, (H.wt_mono h9).trans h8⟩
  obtain ⟨Fl, S, h1, h2, h3, h4⟩ := key T (Finset.Subset.refl T) fun _ _ t ht _ ↦ ht
  refine ⟨Fl, S, fun y hy ↦ ?_, fun y hy ↦ (h2 y hy).1, h3, fun a b hG ↦ h4 (a, b) ((hT a b).1 hG)⟩
  obtain ⟨e, -, h5, h6⟩ := h1 y hy
  exact ⟨e.1, e.2, h5, h6⟩

end HopSystem

end LightRoadNetworks.Places

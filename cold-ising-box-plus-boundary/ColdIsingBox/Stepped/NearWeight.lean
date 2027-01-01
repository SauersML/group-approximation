/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Stepped.Relevance

/-!
# The relevance weight of a glued field

The relevance weight `n_R` of the base and the walls of a field is a function of the field, and
near the set `R` only.  So for a set well inside one side of a junction, it is the relevance
weight of that side.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c d : Cell 2 → Col} {r rm N₀ : ℕ} {R : Finset (Cell 2)}

/-- The cell of a piece is near `R`. -/
def NearR (rm : ℕ) (R : Finset (Cell 2)) (p : Piece 2) : Prop :=
  ∃ u ∈ Walls.near {p}, ∃ w ∈ R, Groups.gap u w ≤ rm

/-- The pieces near `R`. -/
noncomputable def piecesNear (rm : ℕ) (R : Finset (Cell 2)) : Finset (Piece 2) :=
  R.biUnion fun w ↦ (Groups.cube w rm).biUnion around

theorem mem_piecesNear {p : Piece 2} (h : NearR rm R p) : p ∈ piecesNear rm R := by
  obtain ⟨u, hu, w, hw, g⟩ := h
  refine mem_biUnion.2 ⟨w, hw, mem_biUnion.2 ⟨u, ?_, mem_around hu⟩⟩
  rw [Groups.mem_cube, Groups.gap_comm]
  exact g

/-- The bad pieces near `R`. -/
noncomputable def badNear (rm : ℕ) (R : Finset (Cell 2)) (c : Cell 2 → Col) : Finset (Piece 2) :=
  (piecesNear rm R).filter fun p ↦ p ∈ bad c ∧ NearR rm R p

theorem mem_badNear {p : Piece 2} : p ∈ badNear rm R c ↔ p ∈ bad c ∧ NearR rm R p := by
  unfold badNear
  rw [mem_filter]
  exact and_iff_right_of_imp fun h ↦ mem_piecesNear h.2

theorem ncard_relPlaq_eq (hc : ∀ x, IsColumn (c x)) :
    (relPlaq rm R c).ncard = ∑ p ∈ badNear rm R c, platesOver c p := by
  rw [← ncard_eq_sum_over hc]
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface c ∧ q.under ∈ bad c ∧ NearR rm R q.under ↔
    q ∈ surface c ∧ q.under ∈ badNear rm R c
  rw [mem_badNear]

/-- The relevant plaquettes of the base and the walls are those of the field. -/
theorem sum_relPlaq_family {g : Cell 2 → ℤ} {b₀ : Cell 2 → Col} {F : Finset (Cell 2 → Col)}
    (hb : IsFamily g b₀ F) :
    ∑ b ∈ insert b₀ F, (relPlaq rm R b).ncard = (relPlaq rm R (compose b₀ F)).ncard := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have col : ∀ b ∈ insert b₀ F, ∀ x, IsColumn (b x) := fun b m ↦ column_of_mem hb m
  have set : badNear rm R (compose b₀ F) = (insert b₀ F).biUnion fun b ↦ badNear rm R b := by
    ext p
    rw [mem_biUnion, mem_badNear, mem_bad_compose P hb]
    constructor
    · rintro ⟨⟨b, m, hp⟩, hu⟩
      exact ⟨b, m, mem_badNear.2 ⟨hp, hu⟩⟩
    · rintro ⟨b, m, hp⟩
      rw [mem_badNear] at hp
      exact ⟨⟨b, m, hp.1⟩, hp.2⟩
  rw [ncard_relPlaq_eq (isConfig_compose P hb).column, set, sum_biUnion]
  · refine sum_congr rfl fun b m ↦ ?_
    rw [ncard_relPlaq_eq (col b m)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_badNear] at hp
    have e := over_compose P hb p
    rw [sum_eq_single b (fun b' m' ne ↦ by
      rw [over_of_notMem (notMem_bad_other P hb m m' ne hp.1), sub_self])
      (fun n ↦ absurd m n)] at e
    omega
  · intro b m b' m' ne
    change Disjoint (badNear rm R b) (badNear rm R b')
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_badNear] at hp hp'
    exact notMem_bad_other P hb m m' (Ne.symm ne) hp.1 hp'.1

/-- **The relevance weight of a field.** -/
noncomputable def nR (rm N₀ : ℕ) (c : Cell 2 → Col) (R : Finset (Cell 2)) : ℕ :=
  (relPlaq rm R c).ncard + (relBig N₀ R (Groups.plaqs c)).ncard

theorem relevance_eq_nR {g : Cell 2 → ℤ} (ha : IsConfig g a) (fw : FewWalls a) :
    relevance rm N₀ (rest a) (family a) R = nR rm N₀ a R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have load : sload (rest a) (family a) = Groups.plaqs a :=
    funext fun u ↦ load_config ha fw u
  unfold relevance nR
  rw [sum_relPlaq_family (isFamily_family P ha fw), compose_family P ha fw, load]

/-- The relevant plaquettes only see the field near `R`. -/
theorem relPlaq_congr (h : ∀ p : Piece 2, NearR rm R p → ∀ x ∈ cellsOf p, c x = a x) :
    relPlaq rm R c = relPlaq rm R a := by
  ext q
  change q ∈ surface c ∧ q.under ∈ bad c ∧ NearR rm R q.under ↔
    q ∈ surface a ∧ q.under ∈ bad a ∧ NearR rm R q.under
  constructor
  · rintro ⟨hs, hb, hu⟩
    exact ⟨(mem_surface_congr (h _ hu)).1 hs, (bad_congr (h _ hu)).1 hb, hu⟩
  · rintro ⟨hs, hb, hu⟩
    exact ⟨(mem_surface_congr (h _ hu)).2 hs, (bad_congr (h _ hu)).2 hb, hu⟩

theorem near_time {p : Piece 2} (h : NearR rm R p) :
    ∃ w ∈ R, tm s w - 2 * rm - 3 ≤ ptime s p ∧ ptime s p ≤ tm s w + 2 * rm + 2 := by
  obtain ⟨u, hu, w, hw, g⟩ := h
  refine ⟨w, hw, ?_⟩
  have := ptime_near (s := s) hu
  have := abs_tm_sub_le (s := s) u w
  have := abs_cases (tm s w - tm s u)
  omega

namespace Junction

variable (h : Junction r N₀ s j σ τ a b)
include h

/-- A large load before the junction cannot reach a set after it, and conversely. -/
theorem relBig_left (big : 2 * rm + 8 ≤ r) (left : ∀ w ∈ R, tm s w < j - r) :
    relBig N₀ R (Groups.plaqs (glue s j a b)) = relBig N₀ R (Groups.plaqs a) := by
  ext ⟨u, w⟩
  change w ∈ R ∧ N₀ < Groups.plaqs (glue s j a b) u ∧ _ ↔ w ∈ R ∧ N₀ < Groups.plaqs a u ∧ _
  refine and_congr_right fun hw ↦ ?_
  have lw := left w hw
  rcases le_or_gt (tm s u) (j - 4) with c | c
  · rw [h.plaqs_lt c]
  -- neither load can be large
  have far : ∀ e : Cell 2 → Col, Clear r N₀ s e ∅ j → N₀ < Groups.plaqs e u →
      ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
    intro e cl hu g
    obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j - r) (Or.inr (by omega))
    refine cl.quiet u v hu (abs_le.2 (by omega)) (le_trans ?_ g)
    exact_mod_cast gv
  exact iff_of_false (fun x ↦ far _ h.clear_junction x.1 x.2)
    (fun x ↦ far a h.clear_left x.1 x.2)

theorem relBig_right (big : 2 * rm + 8 ≤ r) (right : ∀ w ∈ R, j + r < tm s w) :
    relBig N₀ R (Groups.plaqs (glue s j a b)) = relBig N₀ R (Groups.plaqs b) := by
  ext ⟨u, w⟩
  change w ∈ R ∧ N₀ < Groups.plaqs (glue s j a b) u ∧ _ ↔ w ∈ R ∧ N₀ < Groups.plaqs b u ∧ _
  refine and_congr_right fun hw ↦ ?_
  have lw := right w hw
  rcases le_or_gt (j + 4) (tm s u) with c | c
  · rw [h.plaqs_gt c]
  have far : ∀ e : Cell 2 → Col, Clear r N₀ s e ∅ j → N₀ < Groups.plaqs e u →
      ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
    intro e cl hu g
    obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j + r) (Or.inl (by omega))
    refine cl.quiet u v hu (abs_le.2 (by omega)) (le_trans ?_ g)
    exact_mod_cast gv
  exact iff_of_false (fun x ↦ far _ h.clear_junction x.1 x.2)
    (fun x ↦ far b h.clear_right x.1 x.2)

/-- **The relevance weight before a junction.** -/
theorem nR_left (big : 2 * rm + 8 ≤ r) (left : ∀ w ∈ R, tm s w < j - r) :
    nR rm N₀ (glue s j a b) R = nR rm N₀ a R := by
  unfold nR
  rw [h.relBig_left big left]
  congr 2
  refine relPlaq_congr fun p hp x hx ↦ h.glue_left ?_
  obtain ⟨w, hw, -, t⟩ := near_time (s := s) hp
  have := left w hw
  have := tm_cellsOf (s := s) hx
  omega

theorem nR_right (big : 2 * rm + 8 ≤ r) (right : ∀ w ∈ R, j + r < tm s w) :
    nR rm N₀ (glue s j a b) R = nR rm N₀ b R := by
  unfold nR
  rw [h.relBig_right big right]
  congr 2
  refine relPlaq_congr fun p hp x hx ↦ h.glue_right ?_
  obtain ⟨w, hw, t, -⟩ := near_time (s := s) hp
  have := right w hw
  have := tm_cellsOf (s := s) hx
  omega

end Junction

end ColdIsing.Stepped

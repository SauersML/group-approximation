/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.GlueWalls
public import ColdIsingBox.Stepped.Relevance

/-!
# The group of a glued field

No link between walls crosses a clear time.  So if all finite walls of two fields are in the group
of the base, then the same holds for the glued field.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c : Cell 2 → Col} {r N₀ : ℕ}
  {D : Finset (Finset (Cell 2))} {F : Finset (Cell 2 → Col)} {b₀ : Cell 2 → Col}

/-! ## The load of the walls is the load of the field -/

theorem mem_surface_congr {p : Plaq 2} (h : ∀ x ∈ cellsOf p.under, c x = a x) :
    p ∈ surface c ↔ p ∈ surface a := by
  cases p with
  | hor x z =>
    have ex := h x (mem_singleton_self x)
    change c x (z - 1) ≠ c x z ↔ a x (z - 1) ≠ a x z
    rw [ex]
  | ver x i z =>
    have ex := h x (mem_insert_self _ _)
    have ey := h _ (mem_insert_of_mem (mem_singleton_self (x + dir i)))
    change c x z ≠ c (x + dir i) z ↔ a x z ≠ a (x + dir i) z
    rw [ex, ey]

theorem plaqs_congr {u : Cell 2}
    (h : ∀ p : Piece 2, u ∈ Walls.near {p} → ∀ x ∈ cellsOf p, c x = a x) :
    Groups.plaqs c u = Groups.plaqs a u := by
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface c ∧ q.under ∈ bad c ∧ u ∈ Walls.near {q.under} ↔
    q ∈ surface a ∧ q.under ∈ bad a ∧ u ∈ Walls.near {q.under}
  constructor
  · rintro ⟨hs, hb, hu⟩
    exact ⟨(mem_surface_congr (h _ hu)).1 hs, (bad_congr (h _ hu)).1 hb, hu⟩
  · rintro ⟨hs, hb, hu⟩
    exact ⟨(mem_surface_congr (h _ hu)).2 hs, (bad_congr (h _ hu)).2 hb, hu⟩

theorem plaqs_eq_sum' (hc : ∀ x, IsColumn (c x)) (u : Cell 2) :
    Groups.plaqs c u = ∑ p ∈ badAround c u, platesOver c p := by
  rw [← ncard_eq_sum_over hc, Groups.plaqs]
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface c ∧ q.under ∈ bad c ∧ u ∈ Walls.near {q.under} ↔
    q ∈ surface c ∧ q.under ∈ badAround c u
  rw [mem_badAround]

theorem sum_plaqs_family {g : Cell 2 → ℤ} (hb : IsFamily g b₀ F) (u : Cell 2) :
    ∑ b ∈ insert b₀ F, Groups.plaqs b u = Groups.plaqs (compose b₀ F) u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have col : ∀ b ∈ insert b₀ F, ∀ x, IsColumn (b x) := fun b m ↦ column_of_mem hb m
  have set : badAround (compose b₀ F) u = (insert b₀ F).biUnion fun b ↦ badAround b u := by
    ext p
    rw [mem_biUnion, mem_badAround, mem_bad_compose P hb]
    constructor
    · rintro ⟨⟨b, m, hp⟩, hu⟩
      exact ⟨b, m, mem_badAround.2 ⟨hp, hu⟩⟩
    · rintro ⟨b, m, hp⟩
      rw [mem_badAround] at hp
      exact ⟨⟨b, m, hp.1⟩, hp.2⟩
  rw [plaqs_eq_sum' (isConfig_compose P hb).column, set, sum_biUnion]
  · refine sum_congr rfl fun b m ↦ ?_
    rw [plaqs_eq_sum' (col b m)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_badAround] at hp
    have e := over_compose P hb p
    rw [sum_eq_single b (fun b' m' ne ↦ by
      rw [over_of_notMem (notMem_bad_other P hb m m' ne hp.1), sub_self])
      (fun n ↦ absurd m n)] at e
    omega
  · intro b m b' m' ne
    change Disjoint (badAround b u) (badAround b' u)
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_badAround] at hp hp'
    exact notMem_bad_other P hb m m' (Ne.symm ne) hp.1 hp'.1

/-- The load of the base and the standard walls of a configuration. -/
theorem load_config {g : Cell 2 → ℤ} (ha : IsConfig g a) (fw : FewWalls a) (u : Cell 2) :
    Groups.load Groups.plaqs (insert (rest a) (family a)) u = Groups.plaqs a u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  unfold Groups.load
  rw [sum_plaqs_family (isFamily_family P ha fw), compose_family P ha fw]

/-! ## No link crosses a clear time -/

theorem no_cross_left (hc : Clear r N₀ s a D j) (room : 7 ≤ r) (big : 4 * Real.sqrt N₀ + 10 < r)
    {u u' : Cell 2} (left : tm s u + r - 2 ≤ j) (right : j - 5 ≤ tm s u')
    (close : dist u u' ≤ Groups.root 2 (Groups.plaqs a u) + Groups.root 2 (Groups.plaqs a u')) :
    False := by
  rw [Groups.dist_eq_gap, root_two, root_two] at close
  have time := abs_tm_sub_le (s := s) u u'
  have far : (r : ℝ) - 7 ≤ 2 * (Groups.gap u u' : ℝ) := by
    have : (r : ℤ) - 7 ≤ 2 * (Groups.gap u u' : ℤ) := by
      have := le_trans (le_abs_self _) time
      omega
    exact_mod_cast this
  have large : ∀ n : ℕ, (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt n → N₀ < n := by
    intro n hn
    by_contra c
    have : Real.sqrt n ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (Nat.cast_le.2 (not_lt.1 c))
    linarith
  rcases le_total (Real.sqrt (Groups.plaqs a u')) (Real.sqrt (Groups.plaqs a u)) with m | m
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) := by linarith
    have := hc.disc_left (large _ g) (by omega) g
    omega
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by linarith
    have g' : (Groups.gap u' u : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by
      rwa [Groups.gap_comm]
    rcases lt_or_ge (tm s u') j with t | t
    · exact hc.quiet u' u' (large _ g) (abs_le.2 (by omega)) (show (Groups.gap u' u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') by
        rw [show Groups.gap u' u' = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
          Nat.cast_zero]
        positivity)
    · have := hc.disc_right (large _ g) t g'
      omega

theorem no_cross_right (hc : Clear r N₀ s a D j) (room : 7 ≤ r)
    (big : 4 * Real.sqrt N₀ + 10 < r) {u u' : Cell 2} (right : j + r - 2 ≤ tm s u)
    (left : tm s u' ≤ j + 5)
    (close : dist u u' ≤ Groups.root 2 (Groups.plaqs a u) + Groups.root 2 (Groups.plaqs a u')) :
    False := by
  rw [Groups.dist_eq_gap, root_two, root_two] at close
  have time := abs_tm_sub_le (s := s) u u'
  have far : (r : ℝ) - 7 ≤ 2 * (Groups.gap u u' : ℝ) := by
    have : (r : ℤ) - 7 ≤ 2 * (Groups.gap u u' : ℤ) := by
      have := le_trans (neg_le_abs _) time
      omega
    exact_mod_cast this
  have large : ∀ n : ℕ, (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt n → N₀ < n := by
    intro n hn
    by_contra c
    have : Real.sqrt n ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (Nat.cast_le.2 (not_lt.1 c))
    linarith
  rcases le_total (Real.sqrt (Groups.plaqs a u')) (Real.sqrt (Groups.plaqs a u)) with m | m
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) := by linarith
    have := hc.disc_right (large _ g) (by omega) g
    omega
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by linarith
    have g' : (Groups.gap u' u : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by
      rwa [Groups.gap_comm]
    rcases lt_or_ge (tm s u') j with t | t
    · have := hc.disc_left (large _ g) t g'
      omega
    · exact hc.quiet u' u' (large _ g) (abs_le.2 (by omega)) (show (Groups.gap u' u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') by
        rw [show Groups.gap u' u' = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
          Nat.cast_zero]
        positivity)

/-! ## Linking in the glued field -/

/-- All standard walls are in the group of the base. -/
def OneGroup (a : Cell 2 → Col) : Prop :=
  Groups.IsStd Groups.plaqs (Groups.root 2) (insert (rest a) (family a))

theorem oneGroup_iff : OneGroup a ↔ ∀ b ∈ family a,
    Relation.ReflTransGen (Groups.Link Groups.plaqs (Groups.root 2) (insert (rest a) (family a)))
      (rest a) b := by
  obtain ⟨A, hA⟩ : ∃ A, A = insert (rest a) (family a) := ⟨_, rfl⟩
  unfold OneGroup Groups.IsStd Groups.IsGroup
  rw [← hA]
  have sym : ∀ x y, Relation.ReflTransGen (Groups.Link Groups.plaqs (Groups.root 2) A) x y →
      Relation.ReflTransGen (Groups.Link Groups.plaqs (Groups.root 2) A) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ l ih => exact .head ⟨l.2.1, l.1, l.2.2.symm⟩ ih
  have closed : ∀ x y, x ∈ A →
      Relation.ReflTransGen (Groups.Link Groups.plaqs (Groups.root 2) A) x y → y ∈ A := by
    intro x y hx hxy
    induction hxy with
    | refl => exact hx
    | tail _ l _ => exact l.2.1
  constructor
  · rintro ⟨b₁, hb₁, h⟩ b hb
    have m : rest a ∈ A := hA ▸ mem_insert_self _ _
    exact (sym _ _ ((h _).1 m)).trans ((h b).1 (hA ▸ mem_insert_of_mem hb))
  · intro h
    have m : rest a ∈ A := hA ▸ mem_insert_self _ _
    refine ⟨rest a, m, fun b' ↦ ⟨fun hb ↦ ?_, closed _ _ m⟩⟩
    rw [hA, mem_insert] at hb
    rcases hb with e | e
    · rw [e]
    · exact h b' e

namespace Joint

variable (h : Joint r N₀ s j σ τ a b)
include h

/-- The cells of a wall before `j`. -/
theorem cell_left {w : Set (Piece 2)} (hw : w ∈ lwalls s j a) {u : Cell 2}
    (hu : Groups.plaqs (single a w) u ≠ 0) : tm s u + r - 2 ≤ j := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.few_left h.left h.clear_left hw
  have st := P.standard_single h.config_left w1 fin
  have := (Groups.plaqs_ne_zero st.config).1 hu
  rw [P.bad_single h.config_left w1 fin] at this
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
  have := side p hp
  omega

theorem cell_right {w : Set (Piece 2)} (hw : w ∈ rwalls s j b) {u : Cell 2}
    (hu : Groups.plaqs (single b w) u ≠ 0) : j + r - 2 ≤ tm s u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.few_right h.right h.clear_right hw
  have st := P.standard_single h.config_right w1 fin
  have := (Groups.plaqs_ne_zero st.config).1 hu
  rw [P.bad_single h.config_right w1 fin] at this
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
  have := side p hp
  omega

theorem rest_lt {x : Cell 2} (hx : tm s x < j) : rest (glue s j a b) x = rest a x := by
  rw [h.rest_glue]
  exact if_pos hx

theorem rest_ge {x : Cell 2} (hx : j ≤ tm s x) : rest (glue s j a b) x = rest b x := by
  rw [h.rest_glue]
  exact if_neg (by omega)

/-- **The glued field has one group.** -/
theorem oneGroup (big : 4 * Real.sqrt N₀ + 10 < r) (ga : OneGroup a) (gb : OneGroup b) :
    OneGroup (glue s j a b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  rw [oneGroup_iff] at ga gb ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = insert (rest (glue s j a b)) (family (glue s j a b)) := ⟨_, rfl⟩
  rw [← hC]
  have loadC : ∀ u, Groups.load Groups.plaqs C u = Groups.plaqs (glue s j a b) u := fun u ↦ by
    rw [hC]
    exact load_config h.config h.few u
  have loada := load_config h.config_left h.few_left
  have loadb := load_config h.config_right h.few_right
  have famL : ∀ w ∈ lwalls s j a, single a w ∈ C := fun w hw ↦ by
    rw [hC, h.family_glue]
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hw))
  have famR : ∀ w ∈ rwalls s j b, single b w ∈ C := fun w hw ↦ by
    rw [hC, h.family_glue]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hw))
  have base : rest (glue s j a b) ∈ C := hC ▸ mem_insert_self _ _
  have members : ∀ d : Cell 2 → Col, ∀ x ∈ family d,
      (∃ w ∈ lwalls s j d, single d w = x) ∨ ∃ w ∈ rwalls s j d, single d w = x := by
    intro d x hx
    obtain ⟨w, hw, e⟩ := mem_image.1 hx
    by_cases c : ∀ p ∈ w, ptime s p < j
    · exact Or.inl ⟨w, mem_filter.2 ⟨hw, c⟩, e⟩
    · exact Or.inr ⟨w, mem_filter.2 ⟨hw, c⟩, e⟩
  intro x hx
  rw [h.family_glue, mem_union, mem_image, mem_image] at hx
  rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · -- a wall of the first field
    have mem : single a w ∈ family a :=
      mem_image_of_mem _ (mem_filter.1 hw).1
    have key : ∀ y, Relation.ReflTransGen
        (Groups.Link Groups.plaqs (Groups.root 2) (insert (rest a) (family a))) (rest a) y →
        ∀ w ∈ lwalls s j a, single a w = y → Relation.ReflTransGen
          (Groups.Link Groups.plaqs (Groups.root 2) C) (rest (glue s j a b)) y := by
      intro y hy
      induction hy with
      | refl =>
        intro w hw e
        obtain ⟨w1, fin, -⟩ := h.mem_lwalls_data h.few_left h.left h.clear_left hw
        have st := P.standard_single h.config_left w1 fin
        have inf : ∀ v, IsWall (bad (rest a)) v → v.Infinite := fun v hv ↦
          ((P.wall_rest h.config_left h.few_left).1 hv).2
        exact absurd (inf _ (e ▸ st.wall)) (by
          rw [← e, P.bad_single h.config_left w1 fin]
          exact not_not.2 fin)
      | @tail x y reach l ih =>
        intro w hw e
        obtain ⟨hx, -, u, u', hu, hu', close⟩ := l
        rw [← e] at hu' ⊢
        rw [loada, loada] at close
        have cu' := h.cell_left hw hu'
        have yC := famL w hw
        have Nu' : Groups.load Groups.plaqs C u' = Groups.plaqs a u' := by
          rw [loadC, h.toJunction.plaqs_lt (by omega)]
        rw [mem_insert] at hx
        rcases hx with ex | ex
        · -- the link to the base
          rw [ex] at hu
          have lt : tm s u < j - 5 := by
            by_contra c
            have close' : dist u' u ≤ Groups.root 2 (Groups.plaqs a u') +
                Groups.root 2 (Groups.plaqs a u) := by
              rw [dist_comm, add_comm]
              exact close
            exact no_cross_left h.clear_left room big cu' (by omega) close'
          have same : Groups.plaqs (rest (glue s j a b)) u = Groups.plaqs (rest a) u := by
            refine plaqs_congr fun p hp x hx ↦ h.rest_lt ?_
            have := ptime_near (s := s) hp
            have := tm_cellsOf (s := s) hx
            omega
          refine .single ⟨base, yC, u, u', same.symm ▸ hu, hu', ?_⟩
          rw [Nu', loadC, h.toJunction.plaqs_lt (by omega)]
          exact close
        · rcases members a x ex with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
          · have cu := h.cell_left hv (u := u) (ev.symm ▸ hu)
            refine (ih v hv ev).tail ⟨ev ▸ famL v hv, yC, u, u', hu, hu', ?_⟩
            rw [Nu', loadC, h.toJunction.plaqs_lt (by omega)]
            exact close
          · -- no link from a wall on the other side
            exfalso
            have cu : j + r - 2 ≤ tm s u := by
              obtain ⟨v1, fin, side⟩ := h.mem_rwalls_data h.few_left h.left h.clear_left hv
              have st := P.standard_single h.config_left v1 fin
              have := (Groups.plaqs_ne_zero st.config).1 (ev.symm ▸ hu :
                Groups.plaqs (single a v) u ≠ 0)
              rw [P.bad_single h.config_left v1 fin] at this
              obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
              have := side p hp
              omega
            have close' : dist u' u ≤ Groups.root 2 (Groups.plaqs a u') +
                Groups.root 2 (Groups.plaqs a u) := by
              rw [dist_comm, add_comm]
              exact close
            exact no_cross_left h.clear_left room big cu' (by omega) close'
    exact key _ (ga _ mem) w hw rfl
  · -- a wall of the second field
    have mem : single b w ∈ family b :=
      mem_image_of_mem _ (mem_filter.1 hw).1
    have key : ∀ y, Relation.ReflTransGen
        (Groups.Link Groups.plaqs (Groups.root 2) (insert (rest b) (family b))) (rest b) y →
        ∀ w ∈ rwalls s j b, single b w = y → Relation.ReflTransGen
          (Groups.Link Groups.plaqs (Groups.root 2) C) (rest (glue s j a b)) y := by
      intro y hy
      induction hy with
      | refl =>
        intro w hw e
        obtain ⟨w1, fin, -⟩ := h.mem_rwalls_data h.few_right h.right h.clear_right hw
        have st := P.standard_single h.config_right w1 fin
        have inf : ∀ v, IsWall (bad (rest b)) v → v.Infinite := fun v hv ↦
          ((P.wall_rest h.config_right h.few_right).1 hv).2
        exact absurd (inf _ (e ▸ st.wall)) (by
          rw [← e, P.bad_single h.config_right w1 fin]
          exact not_not.2 fin)
      | @tail x y reach l ih =>
        intro w hw e
        obtain ⟨hx, -, u, u', hu, hu', close⟩ := l
        rw [← e] at hu' ⊢
        rw [loadb, loadb] at close
        have cu' := h.cell_right hw hu'
        have yC := famR w hw
        have Nu' : Groups.load Groups.plaqs C u' = Groups.plaqs b u' := by
          rw [loadC, h.toJunction.plaqs_gt (by omega)]
        rw [mem_insert] at hx
        rcases hx with ex | ex
        · rw [ex] at hu
          have le : j + 5 < tm s u := by
            by_contra c
            have close' : dist u' u ≤ Groups.root 2 (Groups.plaqs b u') +
                Groups.root 2 (Groups.plaqs b u) := by
              rw [dist_comm, add_comm]
              exact close
            exact no_cross_right h.clear_right room big cu' (by omega) close'
          have same : Groups.plaqs (rest (glue s j a b)) u = Groups.plaqs (rest b) u := by
            refine plaqs_congr fun p hp x hx ↦ h.rest_ge ?_
            have := ptime_near (s := s) hp
            have := tm_cellsOf (s := s) hx
            omega
          refine .single ⟨base, yC, u, u', same.symm ▸ hu, hu', ?_⟩
          rw [Nu', loadC, h.toJunction.plaqs_gt (by omega)]
          exact close
        · rcases members b x ex with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
          · exfalso
            have cu : tm s u + r - 2 ≤ j := by
              obtain ⟨v1, fin, side⟩ := h.mem_lwalls_data h.few_right h.right h.clear_right hv
              have st := P.standard_single h.config_right v1 fin
              have := (Groups.plaqs_ne_zero st.config).1 (ev.symm ▸ hu :
                Groups.plaqs (single b v) u ≠ 0)
              rw [P.bad_single h.config_right v1 fin] at this
              obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
              have := side p hp
              omega
            have close' : dist u' u ≤ Groups.root 2 (Groups.plaqs b u') +
                Groups.root 2 (Groups.plaqs b u) := by
              rw [dist_comm, add_comm]
              exact close
            exact no_cross_right h.clear_right room big cu' (by omega) close'
          · have cu := h.cell_right hv (u := u) (ev.symm ▸ hu)
            refine (ih v hv ev).tail ⟨ev ▸ famR v hv, yC, u, u', hu, hu', ?_⟩
            rw [Nu', loadC, h.toJunction.plaqs_gt (by omega)]
            exact close
    exact key _ (gb _ mem) w hw rfl

end Joint

end ColdIsing.Stepped

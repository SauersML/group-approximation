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

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c : Cell 2 → Col} {r N₀ : ℕ} {g : Cell 2 → ℤ}
  {D : Finset (Finset (Cell 2))} {F : Finset (Cell 2 → Col)} {b₀ : Cell 2 → Col}

/-! ## The load of the walls is the load of the field -/

theorem plaqs_congr {u : Cell 2}
    (h : ∀ p : Piece 2, u ∈ Walls.near {p} → ∀ x ∈ cellsOf p, c x = a x) :
    Groups.plaqs c u = Groups.plaqs a u := by
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface c ∧ q.under ∈ bad c ∧ u ∈ Walls.near {q.under} ↔
    q ∈ surface a ∧ q.under ∈ bad a ∧ u ∈ Walls.near {q.under}
  refine ⟨fun ⟨hs, hb, hu⟩ ↦ ⟨?_, (bad_congr (h _ hu)).1 hb, hu⟩,
    fun ⟨hs, hb, hu⟩ ↦ ⟨?_, (bad_congr (h _ hu)).2 hb, hu⟩⟩
  all_goals
    have e := h _ hu
    cases q with
    | hor x z =>
      have ex := e x (mem_singleton_self x)
      change _ x (z - 1) ≠ _ x z at hs ⊢
      simpa only [ex] using hs
    | ver x i z =>
      have ex := e x (mem_insert_self _ _)
      have ey := e _ (mem_insert_of_mem (mem_singleton_self (x + dir i)))
      change _ x z ≠ _ (x + dir i) z at hs ⊢
      simpa only [ex, ey] using hs

theorem plaqs_eq_sum' (hc : ∀ x, IsColumn (c x)) (u : Cell 2) :
    Groups.plaqs c u = ∑ p ∈ badAround c u, platesOver c p := by
  rw [← ncard_eq_sum_over hc, Groups.plaqs]
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface c ∧ q.under ∈ bad c ∧ u ∈ Walls.near {q.under} ↔
    q ∈ surface c ∧ q.under ∈ badAround c u
  rw [mem_badAround]

theorem sum_plaqs_family (hb : IsFamily g b₀ F) (u : Cell 2) :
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
theorem load_config (hg : Tame g) (ha : IsConfig g a) (u : Cell 2) :
    Groups.load Groups.plaqs (insert (rest a) (family a)) u = Groups.plaqs a u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have f := family_of_config P hg ha
  unfold Groups.load
  rw [sum_plaqs_family f.1, f.2]

/-! ## No link crosses a clear time -/

theorem no_cross (hc : Clear r N₀ s a D j) (room : 3 ≤ r) (big : 4 * Real.sqrt N₀ + 2 < r)
    {u u' : Cell 2} (left : tm s u < j) (right : j ≤ tm s u')
    (apart : tm s u + r - 2 ≤ tm s u')
    (close : dist u u' ≤ Groups.root 2 (Groups.plaqs a u) + Groups.root 2 (Groups.plaqs a u')) :
    False := by
  rw [Groups.dist_eq_gap, root_two, root_two] at close
  have time := abs_tm_sub_le (s := s) u u'
  have time' : ((tm s u' - tm s u : ℤ) : ℝ) ≤ 2 * (Groups.gap u u' : ℝ) := by
    have := le_trans (le_abs_self _) time
    exact_mod_cast this
  have far : (r : ℝ) - 2 ≤ 2 * (Groups.gap u u' : ℝ) := by
    refine le_trans ?_ time'
    have : (r : ℤ) - 2 ≤ tm s u' - tm s u := by omega
    exact_mod_cast this
  have large : ∀ n : ℕ, (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt n → N₀ < n := by
    intro n hn
    by_contra c
    have : Real.sqrt n ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (Nat.cast_le.2 (not_lt.1 c))
    linarith
  rcases le_total (Real.sqrt (Groups.plaqs a u')) (Real.sqrt (Groups.plaqs a u)) with m | m
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) := by linarith
    have := hc.disc_left (large _ g) left g
    omega
  · have g : (Groups.gap u u' : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by linarith
    have g' : (Groups.gap u' u : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u') := by
      rwa [Groups.gap_comm]
    have := hc.disc_right (large _ g') right g'
    omega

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

variable (h : Joint g r N₀ s j σ τ a b)
include h

/-- The cells of a wall before `j`. -/
theorem cell_left {w : Set (Piece 2)} (hw : w ∈ lwalls s j a) {u : Cell 2}
    (hu : Groups.plaqs (single a w) u ≠ 0) : tm s u + r - 2 ≤ j := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_left h.left h.clear_left hw
  have st := P.standard_single h.config_left w1 fin
  have := (Groups.plaqs_ne_zero st.config).1 hu
  rw [P.bad_single h.config_left w1 fin] at this
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
  have := side p hp
  omega

theorem cell_right {w : Set (Piece 2)} (hw : w ∈ rwalls s j b) {u : Cell 2}
    (hu : Groups.plaqs (single b w) u ≠ 0) : j + r - 2 ≤ tm s u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_right h.right h.clear_right hw
  have st := P.standard_single h.config_right w1 fin
  have := (Groups.plaqs_ne_zero st.config).1 hu
  rw [P.bad_single h.config_right w1 fin] at this
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
  have := side p hp
  omega

theorem rest_agree_left {x : Cell 2} (hx : tm s x ≤ j + r - 1) :
    rest (glue s j a b) x = rest a x := by
  rw [h.rest_glue]
  unfold glue
  split_ifs with c
  · rfl
  have room := h.room
  have P : Facts 2 := facts_of_two_le le_rfl
  have eq : ∀ d : Cell 2 → Col, ∑ w ∈ finWalls d, part w d x = 0 → rest d x = d x := by
    intro d z
    change d x - ∑ w ∈ finWalls d, part w d x = d x
    rw [z, sub_zero]
  have split : ∀ d : Cell 2 → Col, ∑ w ∈ finWalls d, part w d x =
      ∑ w ∈ lwalls s j d, part w d x + ∑ w ∈ rwalls s j d, part w d x := fun d ↦
    (sum_filter_add_sum_filter_not _ _ _).symm
  have za : ∑ w ∈ finWalls a, part w a x = 0 := by
    rw [split, sum_eq_zero fun w hw ↦ (h.left_data hw).2.2 x (by omega), zero_add]
    refine sum_eq_zero fun w hw ↦ ?_
    obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_left h.left h.clear_left hw
    exact part_zero_right h.config_left w1 fin side hx
  have zb : ∑ w ∈ finWalls b, part w b x = 0 := by
    rw [split, sum_eq_zero fun w hw ↦ (h.right_data hw).2.2 x hx, add_zero]
    refine sum_eq_zero fun w hw ↦ ?_
    obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_right h.right h.clear_right hw
    exact part_zero_left h.config_right w1 fin side (by omega)
  rw [eq a za, eq b zb]
  exact (h.agree x (by omega) (by omega)).symm

theorem rest_agree_right {x : Cell 2} (hx : j - r + 1 ≤ tm s x) :
    rest (glue s j a b) x = rest b x := by
  rw [h.rest_glue]
  unfold glue
  split_ifs with c
  swap
  · rfl
  have room := h.room
  have eq : ∀ d : Cell 2 → Col, ∑ w ∈ finWalls d, part w d x = 0 → rest d x = d x := by
    intro d z
    change d x - ∑ w ∈ finWalls d, part w d x = d x
    rw [z, sub_zero]
  have split : ∀ d : Cell 2 → Col, ∑ w ∈ finWalls d, part w d x =
      ∑ w ∈ lwalls s j d, part w d x + ∑ w ∈ rwalls s j d, part w d x := fun d ↦
    (sum_filter_add_sum_filter_not _ _ _).symm
  have za : ∑ w ∈ finWalls a, part w a x = 0 := by
    rw [split, sum_eq_zero fun w hw ↦ (h.left_data hw).2.2 x hx, zero_add]
    refine sum_eq_zero fun w hw ↦ ?_
    obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_left h.left h.clear_left hw
    exact part_zero_right h.config_left w1 fin side (by omega)
  have zb : ∑ w ∈ finWalls b, part w b x = 0 := by
    rw [split, sum_eq_zero fun w hw ↦ (h.right_data hw).2.2 x (by omega), add_zero]
    refine sum_eq_zero fun w hw ↦ ?_
    obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_right h.right h.clear_right hw
    exact part_zero_left h.config_right w1 fin side hx
  rw [eq a za, eq b zb]
  exact h.agree x (by omega) (by omega)

/-- **The glued field has one group.** -/
theorem oneGroup (big : 4 * Real.sqrt N₀ + 2 < r) (ga : OneGroup a) (gb : OneGroup b) :
    OneGroup (glue s j a b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  rw [oneGroup_iff] at ga gb ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = insert (rest (glue s j a b)) (family (glue s j a b)) := ⟨_, rfl⟩
  rw [← hC]
  have loadC : ∀ u, Groups.load Groups.plaqs C u = Groups.plaqs (glue s j a b) u := fun u ↦ by
    rw [hC]
    exact load_config h.tame h.config u
  have loada := load_config h.tame h.config_left
  have loadb := load_config h.tame h.config_right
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
        obtain ⟨w1, fin, -⟩ := h.mem_lwalls_data h.config_left h.left h.clear_left hw
        have st := P.standard_single h.config_left w1 fin
        have inf : ∀ v, IsWall (bad (rest a)) v → v.Infinite := fun v hv ↦
          ((P.wall_rest h.config_left (h.tame a h.config_left)).1 hv).2
        exact absurd (inf _ (e ▸ st.wall)) (by
          rw [P.bad_single h.config_left w1 fin]
          exact not_not.2 fin)
      | @tail x y reach l ih =>
        intro w hw e
        obtain ⟨hx, -, u, u', hu, hu', close⟩ := l
        rw [← e] at hu' ⊢
        rw [loada, loada] at close
        have cu' := h.cell_left hw hu'
        have yC := famL w hw
        have Nu' : Groups.load Groups.plaqs C u' = Groups.plaqs a u' := by
          rw [loadC, h.toJunction.plaqs_left (by omega)]
        rw [mem_insert] at hx
        rcases hx with ex | ex
        · -- the link to the base
          rw [ex] at hu
          have lt : tm s u < j := by
            by_contra c
            have close' : dist u' u ≤ Groups.root 2 (Groups.plaqs a u') +
                Groups.root 2 (Groups.plaqs a u) := by
              rw [dist_comm, add_comm]
              exact close
            exact no_cross h.clear_left room big (by omega) (not_lt.1 c) (by omega) close'
          have same : Groups.plaqs (rest (glue s j a b)) u = Groups.plaqs (rest a) u := by
            refine plaqs_congr fun p hp x hx ↦ h.rest_agree_left ?_
            have := ptime_near (s := s) hp
            have := tm_cellsOf (s := s) hx
            omega
          refine .single ⟨base, yC, u, u', same.symm ▸ hu, hu', ?_⟩
          rw [Nu', loadC, h.toJunction.plaqs_left lt]
          exact close
        · rcases members a x ex with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
          · have cu := h.cell_left hv (u := u) (ev.symm ▸ hu)
            refine (ih v hv ev).tail ⟨ev ▸ famL v hv, yC, u, u', hu, hu', ?_⟩
            rw [Nu', loadC, h.toJunction.plaqs_left (by omega)]
            exact close
          · -- no link from a wall on the other side
            exfalso
            have cu : j + r - 2 ≤ tm s u := by
              obtain ⟨v1, fin, side⟩ := h.mem_rwalls_data h.config_left h.left h.clear_left hv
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
            exact no_cross h.clear_left room big (by omega) (by omega) (by omega) close'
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
        obtain ⟨w1, fin, -⟩ := h.mem_rwalls_data h.config_right h.right h.clear_right hw
        have st := P.standard_single h.config_right w1 fin
        have inf : ∀ v, IsWall (bad (rest b)) v → v.Infinite := fun v hv ↦
          ((P.wall_rest h.config_right (h.tame b h.config_right)).1 hv).2
        exact absurd (inf _ (e ▸ st.wall)) (by
          rw [P.bad_single h.config_right w1 fin]
          exact not_not.2 fin)
      | @tail x y reach l ih =>
        intro w hw e
        obtain ⟨hx, -, u, u', hu, hu', close⟩ := l
        rw [← e] at hu' ⊢
        rw [loadb, loadb] at close
        have cu' := h.cell_right hw hu'
        have yC := famR w hw
        have Nu' : Groups.load Groups.plaqs C u' = Groups.plaqs b u' := by
          rw [loadC, h.toJunction.plaqs_right (by omega)]
        rw [mem_insert] at hx
        rcases hx with ex | ex
        · rw [ex] at hu
          have le : j ≤ tm s u := by
            by_contra c
            exact no_cross h.clear_right room big (not_le.1 c) (by omega) (by omega) close
          have same : Groups.plaqs (rest (glue s j a b)) u = Groups.plaqs (rest b) u := by
            refine plaqs_congr fun p hp x hx ↦ h.rest_agree_right ?_
            have := ptime_near (s := s) hp
            have := tm_cellsOf (s := s) hx
            omega
          refine .single ⟨base, yC, u, u', same.symm ▸ hu, hu', ?_⟩
          rw [Nu', loadC, h.toJunction.plaqs_right le]
          exact close
        · rcases members b x ex with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
          · exfalso
            have cu : tm s u + r - 2 ≤ j := by
              obtain ⟨v1, fin, side⟩ := h.mem_lwalls_data h.config_right h.right h.clear_right hv
              have st := P.standard_single h.config_right v1 fin
              have := (Groups.plaqs_ne_zero st.config).1 (ev.symm ▸ hu :
                Groups.plaqs (single b v) u ≠ 0)
              rw [P.bad_single h.config_right v1 fin] at this
              obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) this
              have := side p hp
              omega
            exact no_cross h.clear_right room big (by omega) (by omega) (by omega) close
          · have cu := h.cell_right hv (u := u) (ev.symm ▸ hu)
            refine (ih v hv ev).tail ⟨ev ▸ famR v hv, yC, u, u', hu, hu', ?_⟩
            rw [Nu', loadC, h.toJunction.plaqs_right (by omega)]
            exact close
    exact key _ (gb _ mem) w hw rfl

end Joint

end ColdIsing.Stepped

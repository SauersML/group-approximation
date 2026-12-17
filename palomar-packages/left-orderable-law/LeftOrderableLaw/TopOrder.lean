/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.NearTop
public import LeftOrderableLaw.Translation
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Tactic.Group

/-!
# The order of a group near the top of a chain

A group `K` with short relations acts on a complete totally ordered set `X` and preserves the order.
Call an element *quiet* if it has fixed points below `⊤` that are arbitrarily close to `⊤`.  Write
`Up X g` if `g` moves all points up that are close to `⊤`.

* An element is quiet, or it moves all points near `⊤` up, or its inverse does
  (`up_or_up_inv`).
* Products of quiet elements are quiet, by the theorem on common fixed points (`Quiet.mul`).
* So "`b⁻¹ a` does not move the points near `⊤` up" is a preorder `a ≤ b` on `K` (`topPreorder`).
  It is total and invariant under multiplication on both sides; this is shown in the proof of
  `exists_surjective_int_of_action`.

If `K` is finitely generated and has no common fixed point near `⊤`, then not all elements are
quiet, again by the theorem on common fixed points.  So some element is larger than `1`, and `K`
maps onto the integers (`exists_surjective_int_of_action`).
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

variable {K X : Type*} [Group K] [MulAction K X] [CompleteLinearOrder X]

/-! ## Quiet elements -/

variable (X) in
/-- The element has fixed points below `⊤` that are arbitrarily close to `⊤`. -/
def Quiet (g : K) : Prop := NearTop X (Subgroup.zpowers g)

variable (X) in
/-- The element moves all points up that are close to `⊤`. -/
def Up (g : K) : Prop := ∃ T : X, T < ⊤ ∧ ∀ x, T ≤ x → x < ⊤ → x < g • x

theorem Monotonic.smul_top (hm : Monotonic K X) (g : K) : g • (⊤ : X) = ⊤ := by
  refine le_antisymm le_top ?_
  have h := hm g _ _ (le_top : g⁻¹ • (⊤ : X) ≤ ⊤)
  rwa [smul_inv_smul] at h

theorem Monotonic.smul_lt_top (hm : Monotonic K X) (g : K) {x : X} (hx : x < ⊤) : g • x < ⊤ := by
  have h := (hm.lt_iff g).mpr hx
  rwa [hm.smul_top] at h

omit [CompleteLinearOrder X] in
theorem fixed_zpowers {g : K} {x : X} : Fixed (Subgroup.zpowers g) x ↔ g • x = x := by
  refine ⟨fun h ↦ h g (Subgroup.mem_zpowers g), fun h k hk ↦ ?_⟩
  have h1 : Subgroup.zpowers g ≤ MulAction.stabilizer K x :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
  exact MulAction.mem_stabilizer_iff.mp (h1 hk)

theorem NearTop.mono {J J' : Subgroup K} (hJ : J ≤ J') (h : NearTop X J') : NearTop X J := by
  intro x hx
  obtain ⟨z, h1, h2, h3⟩ := h x hx
  exact ⟨z, h1, h2, h3.mono hJ⟩

theorem Quiet.mul (hm : Monotonic K X) (hrel : HasShortRelations K) {g h : K} (hg : Quiet X g)
    (hh : Quiet X h) : Quiet X (g * h) :=
  (nearTop_sup hm hrel hg hh).mono <| Subgroup.zpowers_le.mpr <|
    mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers g))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers h))

theorem Quiet.inv {g : K} (hg : Quiet X g) : Quiet X g⁻¹ := by
  rw [Quiet, Subgroup.zpowers_inv]
  exact hg

theorem Quiet.conj (hm : Monotonic K X) {g : K} (hg : Quiet X g) (k : K) :
    Quiet X (k * g * k⁻¹) := by
  intro x hx
  obtain ⟨z, h1, h2, h3⟩ := hg (k⁻¹ • x) (hm.smul_lt_top k⁻¹ hx)
  refine ⟨k • z, ?_, hm.smul_lt_top k h2, fixed_zpowers.mpr ?_⟩
  · have h := hm k _ _ h1
    rwa [smul_inv_smul] at h
  · rw [mul_smul, mul_smul, inv_smul_smul, fixed_zpowers.mp h3]

/-- A finitely generated subgroup with quiet generators has common fixed points near `⊤`. -/
theorem nearTop_closure (hm : Monotonic K X) (hrel : HasShortRelations K) (S : Finset K) :
    (∀ g ∈ S, Quiet X g) → NearTop X (Subgroup.closure (S : Set K)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ x hx
    refine ⟨x, le_rfl, hx, fun g hg ↦ ?_⟩
    rw [Finset.coe_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hg
    rw [hg, one_smul]
  | insert a S _ ih =>
    intro h
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
    exact nearTop_sup hm hrel (h a (Finset.mem_insert_self a S))
      (ih fun g hg ↦ h g (Finset.mem_insert_of_mem hg))

/-! ## Elements that move everything up -/

/-- An element that moves `x` up and `y` down, with `x ≤ y`, has a fixed point between them. -/
theorem exists_fixed_between (hm : Monotonic K X) {g : K} {x y : X} (hxy : x ≤ y)
    (hx : x ≤ g • x) (hy : g • y ≤ y) : ∃ z, x ≤ z ∧ z ≤ y ∧ g • z = z := by
  obtain ⟨z, hz⟩ : ∃ z, z = sSup {p | p ≤ y ∧ p ≤ g • p} := ⟨_, rfl⟩
  have hle : ∀ p, p ≤ y → p ≤ g • p → p ≤ z := by
    intro p h1 h2
    rw [hz]
    exact le_sSup ⟨h1, h2⟩
  have hge : ∀ q, (∀ p, p ≤ y → p ≤ g • p → p ≤ q) → z ≤ q := by
    intro q h
    rw [hz]
    exact sSup_le fun p hp ↦ h p hp.1 hp.2
  have hzy : z ≤ y := hge y fun p h1 _ ↦ h1
  have hzg : z ≤ g • z := hge _ fun p h1 h2 ↦ h2.trans (hm g _ _ (hle p h1 h2))
  exact ⟨z, hle x hxy hx, hzy, le_antisymm (hle _ ((hm g _ _ hzy).trans hy) (hm g _ _ hzg)) hzg⟩

theorem Up.not_quiet {g : K} (h : Up X g) : ¬ Quiet X g := by
  intro hq
  obtain ⟨T, hT, h1⟩ := h
  obtain ⟨z, h2, h3, h4⟩ := hq T hT
  have h5 := h1 z h2 h3
  rw [fixed_zpowers.mp h4] at h5
  exact lt_irrefl z h5

theorem not_up_one : ¬ Up X (1 : K) := by
  rintro ⟨T, hT, h⟩
  have h1 := h T le_rfl hT
  rw [one_smul] at h1
  exact lt_irrefl T h1

theorem Up.mul (hm : Monotonic K X) {g h : K} (hg : Up X g) (hh : Up X h) : Up X (g * h) := by
  obtain ⟨T, hT, h1⟩ := hg
  obtain ⟨T', hT', h2⟩ := hh
  refine ⟨max T T', max_lt hT hT', fun x hx hxt ↦ ?_⟩
  have h3 := h2 x ((le_max_right T T').trans hx) hxt
  rw [mul_smul]
  exact h3.trans (h1 _ (((le_max_left T T').trans hx).trans h3.le) (hm.smul_lt_top h hxt))

theorem Up.not_inv (hm : Monotonic K X) {g : K} (hg : Up X g) : ¬ Up X g⁻¹ := by
  intro h
  have h1 := hg.mul hm h
  rw [mul_inv_cancel] at h1
  exact not_up_one h1

theorem Up.conj (hm : Monotonic K X) {g : K} (hg : Up X g) (k : K) : Up X (k * g * k⁻¹) := by
  obtain ⟨T, hT, h⟩ := hg
  refine ⟨k • T, hm.smul_lt_top k hT, fun x hx hxt ↦ ?_⟩
  have h1 : T ≤ k⁻¹ • x := by
    have h2 := hm k⁻¹ _ _ hx
    rwa [inv_smul_smul] at h2
  have h3 := h _ h1 (hm.smul_lt_top k⁻¹ hxt)
  rw [mul_smul, mul_smul]
  exact (hm.inv_smul_lt k).mp h3

/-- **Three kinds of elements.** -/
theorem up_or_up_inv (hm : Monotonic K X) {g : K} (hg : ¬ Quiet X g) : Up X g ∨ Up X g⁻¹ := by
  obtain ⟨T, hT, h⟩ : ∃ T : X, T < ⊤ ∧ ∀ z, T ≤ z → z < ⊤ → g • z ≠ z := by
    by_contra hne
    refine hg fun x hx ↦ ?_
    by_contra hne'
    exact hne ⟨x, hx, fun z h1 h2 h3 ↦ hne' ⟨z, h1, h2, fixed_zpowers.mpr h3⟩⟩
  by_contra hne
  obtain ⟨x, h1, h2, h3⟩ : ∃ x, T ≤ x ∧ x < ⊤ ∧ g • x ≤ x := by
    by_contra h4
    exact hne (Or.inl ⟨T, hT, fun x h1 h2 ↦ not_le.mp fun h3 ↦ h4 ⟨x, h1, h2, h3⟩⟩)
  obtain ⟨y, h1', h2', h3'⟩ : ∃ x, T ≤ x ∧ x < ⊤ ∧ g⁻¹ • x ≤ x := by
    by_contra h4
    exact hne (Or.inr ⟨T, hT, fun x h1 h2 ↦ not_le.mp fun h3 ↦ h4 ⟨x, h1, h2, h3⟩⟩)
  have h4 : x ≤ g⁻¹ • x := by
    have h5 := hm g⁻¹ _ _ h3
    rwa [inv_smul_smul] at h5
  have h4' : y ≤ g • y := by
    have h5 := hm g _ _ h3'
    rwa [smul_inv_smul] at h5
  rcases le_total x y with hxy | hxy
  · obtain ⟨z, h5, h6, h7⟩ := exists_fixed_between hm hxy h4 h3'
    exact h z (h1.trans h5) (h6.trans_lt h2') (inv_smul_eq_iff.mp h7).symm
  · obtain ⟨z, h5, h6, h7⟩ := exists_fixed_between hm hxy h4' h3
    exact h z (h1'.trans h5) (h6.trans_lt h2) h7

theorem Up.mul_quiet (hm : Monotonic K X) (hrel : HasShortRelations K) {g n : K} (hg : Up X g)
    (hn : Quiet X n) : Up X (g * n) := by
  have h : ¬ Quiet X (g * n) := by
    intro h1
    have h2 := h1.mul hm hrel hn.inv
    rw [mul_inv_cancel_right] at h2
    exact hg.not_quiet h2
  rcases up_or_up_inv hm h with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨T, hT, h2⟩ := hg
    obtain ⟨T', hT', h3⟩ := h1
    obtain ⟨z, h4, h5, h6⟩ := hn (max T T') (max_lt hT hT')
    have h7 := h2 z ((le_max_left T T').trans h4) h5
    have h8 := (hm.lt_inv_smul (g * n)).mp (h3 z ((le_max_right T T').trans h4) h5)
    rw [mul_smul, fixed_zpowers.mp h6] at h8
    exact lt_asymm h7 h8

theorem not_up_mul (hm : Monotonic K X) (hrel : HasShortRelations K) {g h : K} (hg : ¬ Up X g)
    (hh : ¬ Up X h) : ¬ Up X (g * h) := by
  have hg' : Quiet X g ∨ Up X g⁻¹ := by
    by_cases h1 : Quiet X g
    · exact Or.inl h1
    · exact Or.inr ((up_or_up_inv hm h1).resolve_left hg)
  have hh' : Quiet X h ∨ Up X h⁻¹ := by
    by_cases h1 : Quiet X h
    · exact Or.inl h1
    · exact Or.inr ((up_or_up_inv hm h1).resolve_left hh)
  intro hgh
  have hinv : ¬ Up X (h⁻¹ * g⁻¹) := by
    have h1 := hgh.not_inv hm
    rwa [mul_inv_rev] at h1
  rcases hg' with h1 | h1
  · rcases hh' with h2 | h2
    · exact hgh.not_quiet (h1.mul hm hrel h2)
    · exact hinv (h2.mul_quiet hm hrel h1.inv)
  · rcases hh' with h2 | h2
    · have h3 := h1.mul_quiet hm hrel (h2.inv.conj hm g)
      have h4 : g⁻¹ * (g * h⁻¹ * g⁻¹) = h⁻¹ * g⁻¹ := by group
      rw [h4] at h3
      exact hinv h3
    · exact hinv (h2.mul hm h1)

/-! ## The preorder -/

/-- The preorder near `⊤`: `a ≤ b` if `b⁻¹ a` does not move the points near `⊤` up. -/
abbrev topPreorder (hm : Monotonic K X) (hrel : HasShortRelations K) : Preorder K where
  le a b := ¬ Up X (b⁻¹ * a)
  le_refl a := by
    rw [inv_mul_cancel]
    exact not_up_one
  le_trans a b c hab hbc := by
    have h : ¬ Up X (c⁻¹ * b * (b⁻¹ * a)) := not_up_mul hm hrel hbc hab
    have h1 : c⁻¹ * b * (b⁻¹ * a) = c⁻¹ * a := by group
    rwa [h1] at h

/-- **Actions on a complete chain.**  A finitely generated group with short relations acts on a
complete chain and preserves the order.  If it has no common fixed point from some `T < ⊤` on, other
than `⊤`, then it maps onto the integers. -/
theorem exists_surjective_int_of_action [Group.FG K] (hm : Monotonic K X)
    (hrel : HasShortRelations K) {T : X} (hT : T < ⊤)
    (hfix : ∀ z, T ≤ z → z < ⊤ → ¬ Fixed (⊤ : Subgroup K) z) :
    ∃ φ : K →* Multiplicative ℤ, Function.Surjective φ := by
  obtain ⟨g, hg⟩ : ∃ g : K, ¬ Quiet X g := by
    by_contra hne
    obtain ⟨S, hS⟩ := Group.exists_of_isMulFG K
    have h := nearTop_closure (X := X) hm hrel S fun g _ ↦ not_not.mp fun h ↦ hne ⟨g, h⟩
    rw [hS] at h
    obtain ⟨z, h1, h2, h3⟩ := h T hT
    exact hfix z h1 h2 h3
  obtain ⟨f, hf⟩ : ∃ f : K, Up X f := (up_or_up_inv hm hg).elim (⟨g, ·⟩) (⟨g⁻¹, ·⟩)
  letI : Preorder K := topPreorder hm hrel
  haveI : MulLeftMono K := ⟨fun c a b h ↦ by
    change ¬ Up X ((c * b)⁻¹ * (c * a))
    have h1 : (c * b)⁻¹ * (c * a) = b⁻¹ * a := by group
    rw [h1]
    exact h⟩
  haveI : MulRightMono K := ⟨fun c a b h ↦ by
    change ¬ Up X ((b * c)⁻¹ * (a * c))
    intro h1
    have h2 := h1.conj hm c
    have h3 : c * ((b * c)⁻¹ * (a * c)) * c⁻¹ = b⁻¹ * a := by group
    rw [h3] at h2
    exact h h2⟩
  refine exists_surjective_int (fun a b ↦ ?_) ⟨f, lt_iff_le_not_ge.mpr ⟨?_, ?_⟩⟩
  · by_cases h : Up X (b⁻¹ * a)
    · right
      change ¬ Up X (a⁻¹ * b)
      have h1 := h.not_inv hm
      rwa [mul_inv_rev, inv_inv] at h1
    · exact Or.inl h
  · change ¬ Up X (f⁻¹ * 1)
    rw [mul_one]
    exact hf.not_inv hm
  · change ¬ ¬ Up X (1⁻¹ * f)
    rw [inv_one, one_mul]
    exact not_not.mpr hf

end LeftOrderableLaw

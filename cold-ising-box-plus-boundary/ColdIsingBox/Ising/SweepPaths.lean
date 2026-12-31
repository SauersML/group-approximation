/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.PathGlue
public import ColdIsingBox.Ising.Pieces
public import ColdIsingBox.Ising.Slide

/-!
# Lowering a group of walls as a family of paths with labels

`Ising/Slide` lowers the columns of a surface from the heights `g` to `0`, one site at a time.  Here
this is done for many surfaces at once, and the conditions of `Bubbles.Labelled` are checked.

* `Setting`: what has to be known about the surfaces.  Each index `i` has a *key* `κ i`, the finite
  information that becomes a part of the labels: the group of walls and the height of the floor on
  which it stands.  The heights `g`, the set `S` of the cells that are lowered, and the set `C` of
  the cells with a known column depend on the key only.
* `Setting.cost_le`: on the way the number of plaquettes grows by at most `2 * (m + 1) * N`.
* `Setting.exists_labelled`: **the paths that lower the groups are a family of paths with labels.**
  The only condition that remains as a hypothesis is the one on the loss of probability.

The hypothesis `Setting.load` says that few plaquettes lie near `C` and near one slice of the set
that is lowered.  Over a base of dimension two such a slice is a part of a row.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.SweepPaths

open LinkedSets Contours Stack Pieces Slide
open Bubbles (Labelled Carries massOf massOf_pos mem_steps)

/-! ## 1. From lists to sequences -/

section Sequence

variable {ι S : Type*} {st : ι → Bool → S}

/-- The points that a path with labels passes. -/
theorem exists_seq (d : ι) {L : List ι} {s t : S} (h : IsPath st s L t) :
    ∃ x : ℕ → S, x 0 = s ∧ x L.length = t ∧
      ∀ j < L.length, x j = st (L.getD j d) false ∧ x (j + 1) = st (L.getD j d) true := by
  induction L generalizing s with
  | nil =>
    have e : s = t := h
    exact ⟨fun _ ↦ s, rfl, e, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | cons l L ih =>
    have h₀ : st l false = s ∧ IsPath st (st l true) L t := h
    obtain ⟨x, hx₀, hx₁, hx⟩ := ih h₀.2
    refine ⟨fun
      | 0 => s
      | j + 1 => x j, rfl, hx₁, fun j hj ↦ ?_⟩
    cases j with
    | zero => exact ⟨h₀.1.symm, hx₀⟩
    | succ j =>
      have hj' : j < L.length := Nat.lt_of_succ_lt_succ hj
      exact hx j hj'

theorem getD_mem (d : ι) {L : List ι} {j : ℕ} (hj : j < L.length) : L.getD j d ∈ L := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

end Sequence

/-! ## 2. Surfaces as finite sets of sites -/

section Sites

variable {D : ℕ} {η : Site (D + 1) → ZMod 2} {Λ : Finset (Site (D + 1))}

theorem add_one_eq : ∀ p q : ZMod 2, p ≠ q → q + 1 = p := by decide

/-- The sites in `Λ` at which the surface with the columns `t` differs from `η`. -/
def sites (η : Site (D + 1) → ZMod 2) (Λ : Finset (Site (D + 1))) (t : Site D → ℤ → ZMod 2) :
    Finset (Site (D + 1)) :=
  Λ.filter fun x ↦ stack t x ≠ η x

theorem sites_subset {t : Site D → ℤ → ZMod 2} : sites η Λ t ⊆ Λ :=
  Finset.filter_subset _ _

theorem spins_sites {t : Site D → ℤ → ZMod 2} (h : ∀ x ∉ Λ, stack t x = η x) :
    spins η (sites η Λ t) = stack t := by
  funext x
  unfold spins
  by_cases hx : x ∈ sites η Λ t
  · rw [ind_of_mem hx]
    exact add_one_eq _ _ (Finset.mem_filter.1 hx).2
  · have h' : stack t x = η x := by
      by_contra hne
      by_cases hΛ : x ∈ Λ
      · exact hx (Finset.mem_filter.2 ⟨hΛ, hne⟩)
      · exact hne (h x hΛ)
    rw [ind_of_notMem hx, add_zero, h']

theorem stack_injective {t t' : Site D → ℤ → ZMod 2} (h : stack t = stack t') : t = t' := by
  funext v z
  exact congrFun h (up v z)

/-- If two configurations differ at most at the site `x`, one arises from the other by at most one
change. -/
theorem eq_or_eq_symmDiff {U V : Finset (Site (D + 1))} {x : Site (D + 1)}
    (h : ∀ y, y ≠ x → spins η V y = spins η U y) : V = U ∨ V = symmDiff U {x} := by
  have hne : ∀ y, y ≠ x → ind V y = ind U y := by
    intro y hy
    have h₁ : η y + ind V y = η y + ind U y := h y hy
    exact add_left_cancel h₁
  by_cases hx : ind V x = ind U x
  · refine Or.inl (ext_ind fun y ↦ ?_)
    by_cases e : y = x
    · rw [e]
      exact hx
    · exact hne y e
  · refine Or.inr (ext_ind fun y ↦ ?_)
    rw [ind_symmDiff]
    by_cases e : y = x
    · rw [e, ind_of_mem (Finset.mem_singleton_self x)]
      exact (add_one_eq _ _ hx).symm
    · have h' : y ∉ ({x} : Finset (Site (D + 1))) := fun h' ↦ e (Finset.mem_singleton.1 h')
      rw [ind_of_notMem h', add_zero]
      exact hne y e

/-- The cells at distance at most `r` from `J`. -/
noncomputable def nearby (J : Finset (Site D)) (r : ℤ) : Finset (Site D) :=
  J.biUnion fun w ↦ Fintype.piFinset fun j ↦ Finset.Icc (w j - r) (w j + r)

theorem mem_nearby {J : Finset (Site D)} {r : ℤ} {v : Site D} :
    v ∈ nearby J r ↔ ∃ w ∈ J, ∀ j, |v j - w j| ≤ r := by
  unfold nearby
  rw [Finset.mem_biUnion]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> omega
  · rintro ⟨h₁, h₂⟩
    constructor <;> omega

/-- Over finitely many cells a configuration has only finitely many plaquettes. -/
theorem exists_plaquettes (Y : Finset (Site D)) {σ : Site (D + 1) → ZMod 2} {B : ℤ}
    (hσ : ∀ x : Site (D + 1), (x 0 < -B → σ x = 1) ∧ (B ≤ x 0 → σ x = 0)) :
    ∃ P : Finset (Bond (D + 1)), ∀ b, b ∈ P ↔ Over (Y : Set (Site D)) b ∧ bd σ b ≠ 0 := by
  classical
  refine ⟨(touching ((Y ×ˢ Finset.Icc (-B - 1) (B + 1)).image fun p ↦ up p.1 p.2)).filter
    fun b ↦ Over (Y : Set (Site D)) b ∧ bd σ b ≠ 0, fun b ↦ ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨⟨y, hy, hyY⟩, hb⟩ := h
  obtain ⟨b', hb'⟩ : ∃ b', b' = b.1 + (Pi.single b.2 1 : Site (D + 1)) := ⟨_, rfl⟩
  have h₀ := step_le b.2 (0 : Fin (D + 1))
  have h₁ : b' 0 = b.1 0 + (Pi.single b.2 1 : Site (D + 1)) 0 := by
    rw [hb']
    rfl
  have hy' : y = b.1 ∨ y = b' := by
    rw [hb']
    exact hy
  have h₂ : y 0 = b.1 0 ∨ y 0 = b' 0 :=
    hy'.imp (fun e ↦ congrFun e 0) fun e ↦ congrFun e 0
  have hz : -B - 1 ≤ y 0 ∧ y 0 ≤ B + 1 := by
    by_contra hcon
    refine hb ?_
    change σ b.1 + σ (b.1 + (Pi.single b.2 1 : Site (D + 1))) = 0
    rw [← hb']
    have h₃ : y 0 < -B - 1 ∨ B + 1 < y 0 := by omega
    rcases h₃ with h₃ | h₃
    · rw [(hσ b.1).1 (by omega), (hσ b').1 (by omega)]
      exact twice 1
    · rw [(hσ b.1).2 (by omega), (hσ b').2 (by omega)]
      exact twice 0
  have hmem : y ∈ (Y ×ˢ Finset.Icc (-B - 1) (B + 1)).image fun p ↦ up p.1 p.2 :=
    Finset.mem_image.2 ⟨(Fin.tail y, y 0),
      Finset.mem_product.2 ⟨Finset.mem_coe.1 hyY, Finset.mem_Icc.2 hz⟩, up_tail y⟩
  refine mem_touching.2 ?_
  rw [← hb']
  rcases hy' with e | e
  · rw [e] at hmem
    exact Or.inl hmem
  · rw [e] at hmem
    exact Or.inr hmem

/-- The number of plaquettes over given cells is at most the area over the cells near them. -/
theorem exists_card_le_area {t : Site D → ℤ → ZMod 2} {Y : Finset (Site D)}
    {A : Finset (Bond (D + 1))} (hA : ∀ b ∈ A, Over (Y : Set (Site D)) b ∧ bd (stack t) b ≠ 0) :
    ∃ Q ⊆ nearby Y 2, ((A.card : ℕ) : ℕ∞) ≤ area Q t := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site (D + 1)), F = A.image fun b ↦ b.1 := ⟨_, rfl⟩
  refine ⟨(touching F).image fun b ↦ Fin.tail b.1, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hu
    obtain ⟨b₀, hb₀, h₀⟩ : ∃ b₀ ∈ A,
        b₀.1 = b.1 ∨ b₀.1 = b.1 + (Pi.single b.2 1 : Site (D + 1)) := by
      rcases mem_touching.1 hb with h | h
      · rw [hF] at h
        obtain ⟨b₀, hb₀, h₀⟩ := Finset.mem_image.1 h
        exact ⟨b₀, hb₀, Or.inl h₀⟩
      · rw [hF] at h
        obtain ⟨b₀, hb₀, h₀⟩ := Finset.mem_image.1 h
        exact ⟨b₀, hb₀, Or.inr h₀⟩
    obtain ⟨⟨y, hy, hyY⟩, _⟩ := hA b₀ hb₀
    refine mem_nearby.2 ⟨Fin.tail y, Finset.mem_coe.1 hyY, fun j ↦ ?_⟩
    rw [← e]
    change |b.1 j.succ - y j.succ| ≤ 2
    have h₁ := step_le b.2 j.succ
    have h₂ := step_le b₀.2 j.succ
    have h₃ : b₀.1 j.succ = b.1 j.succ ∨
        b₀.1 j.succ = b.1 j.succ + (Pi.single b.2 1 : Site (D + 1)) j.succ :=
      h₀.imp (fun e ↦ congrFun e j.succ) fun e ↦ congrFun e j.succ
    have h₄ : y j.succ = b₀.1 j.succ ∨
        y j.succ = b₀.1 j.succ + (Pi.single b₀.2 1 : Site (D + 1)) j.succ :=
      hy.imp (fun e ↦ congrFun e j.succ) fun e ↦ congrFun e j.succ
    rw [abs_le]
    constructor <;> omega
  · have h₁ : A ⊆ (touching F).filter fun b ↦ bd (stack t) b ≠ 0 := by
      intro b hb
      have h₂ : b.1 ∈ F := by
        rw [hF]
        exact Finset.mem_image_of_mem (fun b : Bond (D + 1) ↦ b.1) hb
      exact Finset.mem_filter.2 ⟨mem_touching.2 (Or.inl h₂), (hA b hb).2⟩
    have h₂ := card_touching_eq (Λ := F) (Q := (touching F).image fun b ↦ Fin.tail b.1)
      (fun b hb ↦ Finset.mem_image_of_mem (fun b : Bond (D + 1) ↦ Fin.tail b.1) hb) t
    refine (ENat.coe_le_coe.2 (Finset.card_le_card h₁)).trans (h₂.le.trans ?_)
    rw [area_eq]
    exact Finset.sum_le_sum fun p _ ↦ Set.encard_le_encard Set.inter_subset_left

end Sites

/-! ## 3. The paths -/

section Paths

variable {m : ℕ}

/-- The column over a cell on the way depends only on the column of `a` there. -/
theorem conf_congr (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) (l : Label m) (b : Bool)
    {a a' : Site (m + 1) → ℤ → ZMod 2} {v : Site (m + 1)} (h : a v = a' v) :
    conf g S a l b v = conf g S a' l b v := by
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  rw [hz a, hz a']
  funext y
  unfold state
  rw [h]

open scoped Classical in
/-- **The setting.**  For each `i` in `s` there are two families of columns: `I i` is an interface,
and `a i` is what remains when a group of walls is taken away.  Outside the cells in `X` the columns
of `I i` are those of `a i` at the heights `g`.  Around each vertex either all cells belong to `C`,
or none belongs to `X` and the height is constant.  Over `C` the columns of `a i` are regular, with
the height `T`. -/
structure Setting {ι Key : Type*} (η : Site (m + 1 + 1) → ZMod 2)
    (Λ : Finset (Site (m + 1 + 1))) (s : Finset ι) (κ : ι → Key) (g : Key → Site (m + 1) → ℤ)
    (S C : Key → Finset (Site (m + 1))) (X : Key → Set (Site (m + 1))) (T : Key → ℤ)
    (a I : ι → Site (m + 1) → ℤ → ZMod 2) (H B R M N : ℕ) : Prop where
  support : ∀ i ∈ s, ∀ v, g (κ i) v ≠ 0 → v ∈ S (κ i)
  height : ∀ i ∈ s, ∀ v, |g (κ i) v| ≤ H
  size : ∀ i ∈ s, (S (κ i)).card ≤ R
  parts : ∀ i ∈ s, ∀ u, (∀ v, Around u v → v ∈ (C (κ i) : Set (Site (m + 1)))) ∨
    (∀ v, Around u v → v ∉ X (κ i)) ∧ ∀ v w, Around u v → Around u w → g (κ i) v = g (κ i) w
  floor : ∀ i ∈ s, ∀ v ∈ (C (κ i) : Set (Site (m + 1))), a i v = flat (T (κ i))
  moved : ∀ i ∈ s, ∀ v, v ∉ X (κ i) → ∀ z, I i v z = a i v (z - g (κ i) v)
  interface : ∀ i ∈ s, NoBubble (bd (stack (I i)))
  window : ∀ i ∈ s, Window B (a i)
  /-- Outside the region the surface is the ground state. -/
  ground : ∀ i ∈ s, ∀ x ∉ Λ, stack (a i) x = η x
  /-- The region contains everything that can change on the way. -/
  room : ∀ i ∈ s, ∀ x ∉ Λ, Fin.tail x ∈ S (κ i) →
    x 0 < -((B : ℤ) + H + 1) ∨ (B : ℤ) + H + 1 ≤ x 0
  distinct : ∀ i ∈ s, ∀ j ∈ s, κ i = κ j → a i = a j → i = j
  /-- Only few groups change the column over a given cell. -/
  few : ∀ u, ((s.image κ).filter fun k ↦ u ∈ S k).card ≤ M
  /-- Only few plaquettes lie near `C` and near a slice of the set that is lowered. -/
  load : ∀ i ∈ s, ∀ l : Label m, Good (g (κ i)) (S (κ i)) H B l →
    ∀ Q ⊆ nearby (C (κ i) ∪ slice (g (κ i)) (S (κ i)) l) 3,
      area Q (raised (a i) (g (κ i))) ≤ (N : ℕ∞)

variable {ι Key : Type*} {η : Site (m + 1 + 1) → ZMod 2} {Λ : Finset (Site (m + 1 + 1))}
  {s : Finset ι} {κ : ι → Key} {g : Key → Site (m + 1) → ℤ} {S C : Key → Finset (Site (m + 1))}
  {X : Key → Set (Site (m + 1))} {T : Key → ℤ} {a I : ι → Site (m + 1) → ℤ → ZMod 2}
  {H B R M N : ℕ}

/-- If the height of the group changes across a face, both cells belong to `C`. -/
theorem Setting.jump (h : Setting η Λ s κ g S C X T a I H B R M N) {i : ι} (hi : i ∈ s)
    (u : Site (m + 1)) (j : Fin (m + 1))
    (hne : g (κ i) u ≠ g (κ i) (u + (Pi.single j 1 : Site (m + 1)))) :
    u ∈ (C (κ i) : Set (Site (m + 1))) ∧
      u + (Pi.single j 1 : Site (m + 1)) ∈ (C (κ i) : Set (Site (m + 1))) := by
  have h₁ : Around u u := fun k ↦ ⟨le_rfl, by omega⟩
  have h₂ : Around u (u + (Pi.single j 1 : Site (m + 1))) := by
    intro k
    have h₃ := step_le j k
    rw [Pi.add_apply]
    constructor <;> omega
  rcases h.parts i hi u with h' | h'
  · exact ⟨h' _ h₁, h' _ h₂⟩
  · exact absurd (h'.2 _ _ h₁ h₂) hne

/-- Outside the region nothing changes on the way. -/
theorem Setting.outside (h : Setting η Λ s κ g S C X T a I H B R M N) {i : ι} (hi : i ∈ s)
    {l : Label m} (hl : Good (g (κ i)) (S (κ i)) H B l) (b : Bool) {y : Site (m + 1 + 1)}
    (hy : y ∉ Λ) : stack (conf (g (κ i)) (S (κ i)) (a i) l b) y = η y := by
  have h₁ := conf_outside (h.support i hi) (h.height i hi) (h.window i hi) hl.cell b
  rw [← h.ground i hi y hy]
  change conf (g (κ i)) (S (κ i)) (a i) l b (Fin.tail y) (y 0) = a i (Fin.tail y) (y 0)
  by_cases hS : Fin.tail y ∈ S (κ i)
  · have hcast : ((B + H + 1 : ℕ) : ℤ) = B + H + 1 := by omega
    have h₂ := h₁.2 (Fin.tail y) (y 0)
    rw [hcast] at h₂
    have h₃ := h.window i hi (Fin.tail y) (y 0)
    rcases h.room i hi y hy hS with h₄ | h₄
    · rw [h₂.1 h₄, h₃.1 (by omega)]
    · rw [h₂.2 h₄, h₃.2 (by omega)]
  · rw [h₁.1 _ hS]

/-- The columns over the slice that is being lowered have only few changes of sign. -/
theorem Setting.slice_le (h : Setting η Λ s κ g S C X T a I H B R M N) {i : ι} (hi : i ∈ s)
    {l : Label m} (hl : Good (g (κ i)) (S (κ i)) H B l) :
    ∑ v ∈ slice (g (κ i)) (S (κ i)) l, cross (a i v) ≤ (N : ℕ∞) := by
  have hslice : slice (g (κ i)) (S (κ i)) l ⊆
      nearby (C (κ i) ∪ slice (g (κ i)) (S (κ i)) l) 3 := fun u hu ↦
    mem_nearby.2 ⟨u, Finset.mem_union_right _ hu, fun j ↦ by
      rw [sub_self, abs_zero]
      norm_num⟩
  refine le_trans (Finset.sum_le_sum fun v _ ↦ ?_) (h.load i hi l hl _ hslice)
  exact (cross_shift (a i v) (g (κ i) v)).symm.le.trans le_self_add

/-- **The number of plaquettes grows only little on the way.** -/
theorem Setting.cost_le (h : Setting η Λ s κ g S C X T a I H B R M N) {i : ι} (hi : i ∈ s)
    {l : Label m} (hl : Good (g (κ i)) (S (κ i)) H B l) (b : Bool)
    {W₀ W : Finset (Site (m + 1 + 1))} (hW₀ : W₀ ⊆ Λ) (hW : W ⊆ Λ)
    (h₀ : spins η W₀ = stack (raised (a i) (g (κ i))))
    (h₁ : spins η W = stack (conf (g (κ i)) (S (κ i)) (a i) l b)) :
    cost η Λ W ≤ cost η Λ W₀ + 2 * (m + 1) * N := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Site (m + 1)), ∀ p ∈ touching Λ, Fin.tail p.1 ∈ Q :=
    ⟨(touching Λ).image fun p ↦ Fin.tail p.1, fun p hp ↦
      Finset.mem_image_of_mem (fun p : Bond (m + 1 + 1) ↦ Fin.tail p.1) hp⟩
  have hfin : area Q (raised (a i) (g (κ i))) ≠ ⊤ := by
    refine area_ne_top (B := (B : ℤ) + H) (fun v y ↦ ?_) Q
    have h₂ := abs_le.1 (h.height i hi v)
    have h₃ := h₂.1
    have h₄ := h₂.2
    have h₅ := h.window i hi v (y - g (κ i) v)
    exact ⟨fun hy ↦ h₅.1 (by omega), fun hy ↦ h₅.2 (by omega)⟩
  have h₂ : area Q (conf (g (κ i)) (S (κ i)) (a i) l b) ≤
      area Q (raised (a i) (g (κ i))) + ((2 * (m + 1) * N : ℕ) : ℕ∞) := by
    refine (area_conf_le (h.support i hi) (h.floor i hi) (h.jump hi) Q hl.cell b).trans
      (add_le_add le_rfl ?_)
    have h₃ := h.slice_le hi hl
    have h₄ : 2 * ((m + 1 : ℕ) : ℕ∞) * N = ((2 * (m + 1) * N : ℕ) : ℕ∞) := by
      push_cast
      ring
    rw [← h₄]
    gcongr
  have h₃ := cost_le_of_area hW hW₀ h₁ h₀ hQ hfin h₂
  exact_mod_cast h₃

/-- **Few plaquettes on the way** near `C` and near the slice that is being lowered. -/
theorem Setting.card_le (h : Setting η Λ s κ g S C X T a I H B R M N) {i : ι} (hi : i ∈ s)
    {l : Label m} (hl : Good (g (κ i)) (S (κ i)) H B l) (b : Bool) {A : Finset (Bond (m + 1 + 1))}
    (hA : ∀ p ∈ A, Over ((C (κ i) ∪ nearby (slice (g (κ i)) (S (κ i)) l) 1 :
      Finset (Site (m + 1))) : Set (Site (m + 1))) p ∧
        bd (stack (conf (g (κ i)) (S (κ i)) (a i) l b)) p ≠ 0) :
    A.card ≤ (2 * (m + 1) + 1) * N := by
  obtain ⟨Q, hQ, hcard⟩ := exists_card_le_area hA
  have hQ' : Q ⊆ nearby (C (κ i) ∪ slice (g (κ i)) (S (κ i)) l) 3 := by
    intro u hu
    obtain ⟨w, hw, huw⟩ := mem_nearby.1 (hQ hu)
    rcases Finset.mem_union.1 hw with hw' | hw'
    · exact mem_nearby.2 ⟨w, Finset.mem_union_left _ hw', fun j ↦ (huw j).trans (by norm_num)⟩
    · obtain ⟨w', hw₁, hw₂⟩ := mem_nearby.1 hw'
      refine mem_nearby.2 ⟨w', Finset.mem_union_right _ hw₁, fun j ↦ ?_⟩
      have h₁ := abs_le.1 (huw j)
      have h₂ := abs_le.1 (hw₂ j)
      have h₃ := h₁.1
      have h₄ := h₁.2
      have h₅ := h₂.1
      have h₆ := h₂.2
      rw [abs_le]
      constructor <;> omega
  have h₁ := area_conf_le (h.support i hi) (h.floor i hi) (h.jump hi) Q hl.cell b
  have h₂ := h.load i hi l hl Q hQ'
  have h₃ := h.slice_le hi hl
  have h₄ : (N : ℕ∞) + 2 * ((m + 1 : ℕ) : ℕ∞) * N = (((2 * (m + 1) + 1) * N : ℕ) : ℕ∞) := by
    push_cast
    ring
  refine ENat.coe_le_coe.1 (hcard.trans (h₁.trans (le_trans (add_le_add h₂ ?_) h₄.le)))
  gcongr

open scoped Classical in
/-- On the way the columns outside `S` do not change. -/
theorem conf_eq_of_notMem {g : Site (m + 1) → ℤ} {S : Finset (Site (m + 1))}
    (hS : ∀ v, g v ≠ 0 → v ∈ S) (a : Site (m + 1) → ℤ → ZMod 2) {H B : ℕ} {l : Label m}
    (hl : Good g S H B l) (b : Bool) {v : Site (m + 1)} (hv : v ∉ S) :
    conf g S a l b v = a v := by
  have hR : v ∉ swept g S l.back l.level := fun h ↦ hv (swept_subset _ _ h)
  have hne : v ≠ l.cell := fun e ↦ hR (by rw [e]; exact hl.cell)
  have hg : g v = 0 := by
    by_contra h
    exact hv (hS v h)
  have hbase : Slide.base g l.back l.level v = 0 := by
    cases l.back
    · change min (g v) ((l.level : ℤ) + 1) = 0
      omega
    · change max (min (g v) 0) (-(l.level : ℤ)) = 0
      omega
  have hh : heights (Slide.base g l.back l.level) (swept g S l.back l.level) l.cell v = 0 := by
    unfold heights
    rw [if_neg fun h ↦ hR h.1, hbase, sub_zero]
  have key : ∀ z : ℤ, state a (heights (Slide.base g l.back l.level)
      (swept g S l.back l.level) l.cell) l.cell z v = a v := by
    intro z
    funext y
    unfold state
    rw [if_neg fun h ↦ hne h.1, hh, sub_zero]
  unfold Slide.conf
  cases turn l.back b
  · exact key _
  · exact key _

/-- **The paths that lower the groups.**  They start at the surfaces `a i` at the heights `g` and
end at the surfaces `a i`.  The hypothesis `hmass` bounds the loss of probability on the way. -/
theorem Setting.exists_labelled (h : Setting η Λ s κ g S C X T a I H B R M N) {β : ℝ} {K : ℕ}
    (hmass : ∀ i ∈ s, ∀ l : Label m, Good (g (κ i)) (S (κ i)) H B l → ∀ b : Bool,
      ∀ W₀ ⊆ Λ, ∀ W ⊆ Λ, spins η W₀ = stack (raised (a i) (g (κ i))) →
        spins η W = stack (conf (g (κ i)) (S (κ i)) (a i) l b) →
          massOf β η Λ W₀ ≤ K * massOf β η Λ W)
    (hK₁ : 2 * H * (R * (2 * (B + H + 1))) ≤ K) (hK₂ : M * (2 * H) ≤ K)
    (hK₃ : (2 ^ (degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤ K) :
    ∃ (len : ι → ℕ) (U : ι → ℕ → Finset (Site (m + 1 + 1))) (v : ι → ℕ → Site (m + 1 + 1))
      (label : ι → ℕ → Key × Label m), Labelled β η Λ s K len U v label ∧ (∀ i ∈ s,
        spins η (U i 0) = stack (raised (a i) (g (κ i))) ∧ spins η (U i (len i)) = stack (a i) ∧
          ∀ j ≤ len i, ∀ y : Site (m + 1 + 1), Fin.tail y ∉ S (κ i) →
            spins η (U i j) y = stack (a i) y) ∧
        ∀ i ∈ s, ∀ j < len i, ∃ l : Label m, label i j = (κ i, l) ∧
          Good (g (κ i)) (S (κ i)) H B l ∧
          spins η (U i j) = stack (conf (g (κ i)) (S (κ i)) (a i) l false) ∧
          spins η (U i (j + 1)) = stack (conf (g (κ i)) (S (κ i)) (a i) l true) := by
  classical
  have hK₀ : 1 ≤ K :=
    (by positivity : 0 < (2 ^ (degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N)).trans_le hK₃
  have hκ : ∀ i ∈ s, κ i ∈ s.image κ := fun i hi ↦ Finset.mem_image_of_mem κ hi
  -- one list of labels for each key
  have hlist : ∀ k, ∃ L : List (Label m), k ∈ s.image κ →
      (∀ l ∈ L, Good (g k) (S k) H B l) ∧
        L.length ≤ 2 * H * ((S k).card * (2 * (B + H + 1))) ∧
          ∀ a' : Site (m + 1) → ℤ → ZMod 2, Window B a' →
            IsPath (conf (g k) (S k) a') (raised a' (g k)) L a' := by
    intro k
    by_cases hk : k ∈ s.image κ
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hk
      have h₁ := h.support i hi
      have h₂ := h.height i hi
      rw [e] at h₁ h₂
      obtain ⟨L, hL⟩ := exists_lowering h₁ h₂ B
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨[], fun h' ↦ absurd h' hk⟩
  choose L hL using hlist
  obtain ⟨d⟩ : Nonempty (Label m) := ⟨⟨false, 0, 0, 0⟩⟩
  have hseq : ∀ i, ∃ x : ℕ → Site (m + 1) → ℤ → ZMod 2, i ∈ s →
      x 0 = raised (a i) (g (κ i)) ∧ x (L (κ i)).length = a i ∧ ∀ j < (L (κ i)).length,
        x j = conf (g (κ i)) (S (κ i)) (a i) ((L (κ i)).getD j d) false ∧
          x (j + 1) = conf (g (κ i)) (S (κ i)) (a i) ((L (κ i)).getD j d) true := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨x, hx⟩ := exists_seq d ((hL (κ i) (hκ i hi)).2.2 (a i) (h.window i hi))
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨fun _ ↦ a i, fun h' ↦ absurd h' hi⟩
  choose x hx using hseq
  obtain ⟨n, hn⟩ : ∃ n : ι → ℕ, ∀ i, n i = (L (κ i)).length :=
    ⟨fun i ↦ (L (κ i)).length, fun _ ↦ rfl⟩
  obtain ⟨lab, hlab⟩ : ∃ lab : ι → ℕ → Label m, ∀ i j, lab i j = (L (κ i)).getD j d :=
    ⟨fun i j ↦ (L (κ i)).getD j d, fun _ _ ↦ rfl⟩
  obtain ⟨e, he₀, he₁⟩ : ∃ e : ℕ → Bool, e 0 = false ∧ e 1 = true := ⟨fun r ↦ r == 1, rfl, rfl⟩
  have hgood : ∀ i ∈ s, ∀ j < n i, Good (g (κ i)) (S (κ i)) H B (lab i j) := by
    intro i hi j hj
    rw [hn] at hj
    rw [hlab]
    exact (hL (κ i) (hκ i hi)).1 _ (getD_mem d hj)
  have hstate : ∀ i ∈ s, ∀ j < n i, ∀ r ≤ 1,
      x i (j + r) = conf (g (κ i)) (S (κ i)) (a i) (lab i j) (e r) := by
    intro i hi j hj r hr
    rw [hn] at hj
    rw [hlab]
    have h₁ := (hx i hi).2.2 j hj
    have h₂ : r = 0 ∨ r = 1 := by omega
    rcases h₂ with h₂ | h₂
    · rw [h₂, he₀]
      exact h₁.1
    · rw [h₂, he₁]
      exact h₁.2
  have hfirst : ∀ i ∈ s, x i 0 = raised (a i) (g (κ i)) := fun i hi ↦ (hx i hi).1
  have hlast : ∀ i ∈ s, x i (n i) = a i := by
    intro i hi
    rw [hn]
    exact (hx i hi).2.1
  have hout : ∀ i ∈ s, ∀ j ≤ n i, ∀ y ∉ Λ, stack (x i j) y = η y := by
    intro i hi j hj y hy
    rcases Nat.lt_or_ge j (n i) with h' | h'
    · have h₁ : x i j = conf (g (κ i)) (S (κ i)) (a i) (lab i j) (e 0) :=
        hstate i hi j h' 0 (Nat.zero_le 1)
      rw [h₁]
      exact h.outside hi (hgood i hi j h') _ hy
    · have h₁ : j = n i := by omega
      rw [h₁, hlast i hi]
      exact h.ground i hi y hy
  -- the sets of sites
  obtain ⟨U, hU⟩ : ∃ U : ι → ℕ → Finset (Site (m + 1 + 1)), ∀ i j, U i j = sites η Λ (x i j) :=
    ⟨fun i j ↦ sites η Λ (x i j), fun _ _ ↦ rfl⟩
  have hsub : ∀ i j, U i j ⊆ Λ := by
    intro i j
    rw [hU]
    exact sites_subset
  have hspins : ∀ i ∈ s, ∀ j ≤ n i, spins η (U i j) = stack (x i j) := by
    intro i hi j hj
    rw [hU]
    exact spins_sites (hout i hi j hj)
  have hspins' : ∀ i ∈ s, ∀ j < n i, ∀ r ≤ 1,
      spins η (U i (j + r)) = stack (conf (g (κ i)) (S (κ i)) (a i) (lab i j) (e r)) := by
    intro i hi j hj r hr
    rw [hspins i hi (j + r) (by omega), hstate i hi j hj r hr]
  have hlen : ∀ i ∈ s, n i ≤ K := by
    intro i hi
    rw [hn]
    refine ((hL (κ i) (hκ i hi)).2.1.trans ?_).trans hK₁
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h.size i hi))
  -- the three counts
  have hstarts : ∀ r ≤ 1, ∀ (l : Key × Label m) (V : Finset (Site (m + 1 + 1)))
      (F : Finset ((_ : ι) × ℕ)), (∀ q ∈ F, q.1 ∈ s ∧ q.2 < n q.1 ∧ κ q.1 = l.1 ∧
        lab q.1 q.2 = l.2 ∧ U q.1 (q.2 + r) = V) → F.card ≤ K := by
    intro r hr l V F hF
    rcases F.eq_empty_or_nonempty with h₀ | ⟨q₀, hq₀⟩
    · rw [h₀, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨hs₀, _, hk₀, _, _⟩ := hF q₀ hq₀
    have h₁ : F.card ≤ (Finset.range (n q₀.1)).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ q.2) (fun q hq ↦ ?_) fun q hq q' hq' hqq' ↦ ?_
      · obtain ⟨_, h₂, h₃, _, _⟩ := hF q (Finset.mem_coe.1 hq)
        refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
        rw [hn, h₃] at h₂
        rw [hn, hk₀]
        exact h₂
      · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hF q (Finset.mem_coe.1 hq)
        obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := hF q' (Finset.mem_coe.1 hq')
        have h₆ := hspins' q.1 h₁ q.2 h₂ r hr
        have h₇ := hspins' q'.1 h₁' q'.2 h₂' r hr
        rw [h₅, h₃, h₄] at h₆
        rw [h₅', h₃', h₄'] at h₇
        have h₈ : a q.1 = a q'.1 :=
          conf_injective l.2 (e r) (stack_injective (h₆.symm.trans h₇))
        have h₉ : q.1 = q'.1 := h.distinct q.1 h₁ q'.1 h₁' (h₃.trans h₃'.symm) h₈
        exact Sigma.ext h₉ (heq_of_eq hqq')
    rw [Finset.card_range] at h₁
    exact h₁.trans (hlen q₀.1 hs₀)
  have hlabels : ∀ (y : Site (m + 1 + 1)) (F : Finset (Key × Label m)), (∀ l ∈ F, ∃ i ∈ s,
      ∃ j < n i, (κ i, lab i j) = l ∧ up (lab i j).cell (lab i j).height = y) → F.card ≤ K := by
    intro y F hF
    have h₁ : F ⊆ (((s.image κ).filter fun k ↦ Fin.tail y ∈ S k) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ Finset.range H)).image
          fun p ↦ (p.1, (⟨p.2.1, p.2.2, Fin.tail y, y 0⟩ : Label m)) := by
      intro l hl
      obtain ⟨i, hi, j, hj, h₂, h₃⟩ := hF l hl
      have h₄ := hgood i hi j hj
      have h₅ : (lab i j).cell = Fin.tail y := congrArg Fin.tail h₃
      have h₆ : (lab i j).height = y 0 := congrFun h₃ 0
      refine Finset.mem_image.2 ⟨(κ i, (lab i j).back, (lab i j).level), ?_, ?_⟩
      · refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hκ i hi, ?_⟩, Finset.mem_product.2
          ⟨Finset.mem_univ _, Finset.mem_range.2 h₄.level⟩⟩
        rw [← h₅]
        exact swept_subset _ _ h₄.cell
      · exact (congrArg₂ (fun c z ↦ (κ i, (⟨(lab i j).back, (lab i j).level, c, z⟩ : Label m)))
          h₅.symm h₆.symm).trans h₂
    refine (Finset.card_le_card h₁).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_range]
    exact (Nat.mul_le_mul_right _ (h.few (Fin.tail y))).trans hK₂
  have hsets : ∀ r ≤ 1, ∀ W ⊆ Λ, ∀ (l : Key × Label m)
      (F : Finset (Finset (Site (m + 1 + 1)))), (∀ U' ∈ F, ∃ i ∈ s, ∃ j < n i, κ i = l.1 ∧
        lab i j = l.2 ∧ Carries η W (U i (j + r)) ∧ U i (j + r) = U') → F.card ≤ K := by
    intro r hr W hW l F hF
    rcases F.eq_empty_or_nonempty with h₀ | ⟨U₀, hU₀⟩
    · rw [h₀, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨i₀, hi₀, _⟩ := hF U₀ hU₀
    obtain ⟨J, hJ⟩ : ∃ J, J = slice (g l.1) (S l.1) l.2 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = C l.1 ∪ nearby J 1 := ⟨_, rfl⟩
    have hdata : ∀ U' ∈ F, ∃ i ∈ s, κ i = l.1 ∧ Good (g l.1) (S l.1) H B l.2 ∧ Carries η W U' ∧
        spins η U' = stack (conf (g l.1) (S l.1) (a i) l.2 (e r)) := by
      intro U' hU'
      obtain ⟨i, hi, j, hj, hk, hl, hc, h₁⟩ := hF U' hU'
      have h₂ := hspins' i hi j hj r hr
      have h₃ := hgood i hi j hj
      rw [h₁, hk, hl] at h₂
      rw [hk, hl] at h₃
      rw [h₁] at hc
      exact ⟨i, hi, hk, h₃, hc, h₂⟩
    have hback : ∀ U', spins (spins η W) (symmDiff U' W) = spins η U' := by
      intro U'
      rw [spins_spins, symmDiff_comm U' W, symmDiff_symmDiff_cancel_left]
    -- far away the configuration `W` is constant
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ∀ y : Site (m + 1 + 1),
        (y 0 < -ρ → spins η W y = 1) ∧ (ρ ≤ y 0 → spins η W y = 0) := by
      obtain ⟨ρ, hρ₀, hρ⟩ := exists_bound Λ
      refine ⟨ρ + B + 1, fun y ↦ ?_⟩
      have h₁ : ρ < |y 0| → spins η W y = a i₀ (Fin.tail y) (y 0) := by
        intro h'
        have hy : y ∉ Λ := fun hy ↦ absurd (hρ y hy 0) (not_le.2 h')
        have h₂ : a i₀ (Fin.tail y) (y 0) = η y := h.ground i₀ hi₀ y hy
        unfold spins
        rw [ind_of_notMem fun h'' ↦ hy (hW h''), add_zero, h₂]
      have h₂ := h.window i₀ hi₀ (Fin.tail y) (y 0)
      constructor
      · intro hy
        rw [h₁ (lt_abs.2 (Or.inr (by omega)))]
        exact h₂.1 (by omega)
      · intro hy
        rw [h₁ (lt_abs.2 (Or.inl (by omega)))]
        exact h₂.2 (by omega)
    obtain ⟨P, hP⟩ := exists_plaquettes Y hρ
    have hYset : (Y : Set (Site (m + 1))) = (C l.1 : Set (Site (m + 1))) ∪
        {v | ∃ w ∈ slice (g l.1) (S l.1) l.2, ∀ j, |v j - w j| ≤ 1} := by
      refine Set.ext fun v ↦ ?_
      rw [hY, hJ, Finset.mem_coe, Finset.mem_union, mem_nearby]
      exact Iff.rfl
    have hcount : (((F.image fun U' ↦ symmDiff U' W).card : ℕ) : ℝ) ≤
        (2 ^ (degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) := by
      refine card_states_le (C := (C l.1 : Set (Site (m + 1))))
        (K := {v | ∃ w ∈ slice (g l.1) (S l.1) l.2, ∀ j, |v j - w j| ≤ 1}) (Nat.le_add_left 1 m)
        (spins η W) _ P (fun b ↦ ?_) (fun V hV ↦ ?_) (fun V hV ↦ ?_) (fun V hV V' hV' b hb hbV ↦ ?_)
        fun V hV ↦ ?_
      · rw [← hYset]
        exact hP b
      · -- the other plaquettes of `W` are components
        obtain ⟨U', hU', e₁⟩ : ∃ U' ∈ F, symmDiff U' W = V := Finset.mem_image.1 hV
        obtain ⟨_, _, _, _, hc, _⟩ := hdata U' hU'
        have h₁ := (far_iff (by omega)).1 hc
        rw [spins_spins, symmDiff_symmDiff_cancel_left] at h₁
        rw [← e₁]
        exact h₁
      · -- the surface arises from the interface
        obtain ⟨U', hU', e₁⟩ : ∃ U' ∈ F, symmDiff U' W = V := Finset.mem_image.1 hV
        obtain ⟨i, hi, hk, hl, _, hs⟩ := hdata U' hU'
        have h₁ := h.support i hi
        have h₂ := h.height i hi
        have h₃ := h.parts i hi
        have h₄ := h.moved i hi
        rw [hk] at h₁ h₂ h₃ h₄
        obtain ⟨θ, hθ⟩ := moved_conf h₁ h₂ h₃ h₄ hl.cell (e r)
        refine ⟨I i, _, θ, hθ, h.interface i hi, ?_⟩
        rw [← e₁, hback U']
        exact hs
      · -- over `C` the surfaces agree
        obtain ⟨U₁, hU₁, e₁⟩ : ∃ U₁ ∈ F, symmDiff U₁ W = V := Finset.mem_image.1 hV
        obtain ⟨U₂, hU₂, e₂⟩ : ∃ U₂ ∈ F, symmDiff U₂ W = V' := Finset.mem_image.1 hV'
        obtain ⟨i, hi, hk, _, _, hs⟩ := hdata U₁ hU₁
        obtain ⟨i', hi', hk', _, _, hs'⟩ := hdata U₂ hU₂
        have h₁ := h.floor i hi
        have h₂ := h.floor i' hi'
        rw [hk] at h₁
        rw [hk'] at h₂
        have h₃ : bd (spins η U₁) b = bd (spins η U₂) b := by
          refine bd_congr fun y hy ↦ ?_
          have h₄ : a i (Fin.tail y) = a i' (Fin.tail y) :=
            (h₁ _ (hb y hy)).trans (h₂ _ (hb y hy)).symm
          rw [hs, hs']
          exact congrFun (conf_congr (g l.1) (S l.1) l.2 (e r) h₄) (y 0)
        rw [← hback U₁, ← hback U₂, e₁, e₂, bd_spins (spins η W) V,
          bd_spins (spins η W) V'] at h₃
        have h₄ : ind (bdry V) b = ind (bdry V') b := add_left_cancel h₃
        rw [ind_of_mem hbV] at h₄
        exact ind_ne_zero.1 (by rw [← h₄]; exact one_ne_zero)
      · -- the number of plaquettes
        obtain ⟨U', hU', e₁⟩ : ∃ U' ∈ F, symmDiff U' W = V := Finset.mem_image.1 hV
        obtain ⟨i, hi, hk, hl, _, hs⟩ := hdata U' hU'
        have hl' : Good (g (κ i)) (S (κ i)) H B l.2 := by
          rw [hk]
          exact hl
        refine h.card_le hi hl' (e r) fun b hb ↦ ?_
        obtain ⟨hb₁, hb₂⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨h₁, h₂⟩ := (hP b).1 hb₁
        rw [hk, ← hJ, ← hY, ← hs, ← hback U', e₁, bd_spins, ind_of_notMem hb₂, add_zero]
        exact ⟨h₁, h₂⟩
    rw [Finset.card_image_of_injective _ (symmDiff_left_injective W)] at hcount
    have h₁ : (((2 ^ (degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) : ℕ) : ℝ) ≤ K :=
      Nat.cast_le.2 hK₃
    push_cast at h₁
    exact Nat.cast_le.1 (hcount.trans h₁)
  -- all together
  refine ⟨n, U, fun i j ↦ up (lab i j).cell (lab i j).height, fun i j ↦ (κ i, lab i j),
    ⟨hlen, fun i _ j _ ↦ hsub i j, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_, fun r hr l V ↦ ?_,
      fun y _ ↦ ?_, fun r hr W hW l ↦ ?_⟩, fun i hi ↦ ⟨?_, ?_, ?_⟩, fun i hi j hj ↦
    ⟨lab i j, rfl, hgood i hi j hj, ?_, ?_⟩⟩
  · -- one site at a time
    have h₁ : spins η (U i j) = stack (conf (g (κ i)) (S (κ i)) (a i) (lab i j) false) := by
      rw [← he₀]
      exact hspins' i hi j hj 0 (Nat.zero_le 1)
    have h₂ : spins η (U i (j + 1)) = stack (conf (g (κ i)) (S (κ i)) (a i) (lab i j) true) := by
      rw [← he₁]
      exact hspins' i hi j hj 1 le_rfl
    refine (eq_or_eq_symmDiff (η := η) (U := U i j) (V := U i (j + 1))
      (x := up (lab i j).cell (lab i j).height)
      fun y hy ↦ ?_).imp_right fun h₃ ↦ ⟨?_, h₃⟩
    · rw [h₁, h₂]
      obtain ⟨v, z, e₁⟩ := exists_up y
      rw [e₁] at hy ⊢
      exact conf_site (a i) (lab i j) fun h' ↦
        hy ((up_tail _).symm.trans (congrArg₂ up h'.1 h'.2))
    · by_contra hcon
      have h₄ := hgood i hi j hj
      have h₅ := h₄.low
      have h₆ := h₄.high
      have h₇ : (lab i j).height < -((B : ℤ) + H + 1) ∨ (B : ℤ) + H + 1 ≤ (lab i j).height :=
        h.room i hi _ hcon (swept_subset _ _ h₄.cell)
      omega
  · -- the loss of probability
    have h₁ : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK₀
    rcases Nat.eq_zero_or_pos j with h₂ | h₂
    · rw [h₂]
      exact le_mul_of_one_le_left (massOf_pos _).le h₁
    · obtain ⟨j', h₃⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : j' < n i := by omega
      rw [h₃]
      refine hmass i hi (lab i j') (hgood i hi j' hj') (e 1) (U i 0) (hsub i 0) (U i (j' + 1))
        (hsub i (j' + 1)) ?_ (hspins' i hi j' hj' 1 le_rfl)
      rw [hspins i hi 0 (Nat.zero_le _), hfirst i hi]
  · refine hstarts r hr l V _ fun q hq ↦ ?_
    obtain ⟨h₁, h₂, h₃⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
    obtain ⟨h₄, h₅⟩ := mem_steps.1 h₁
    exact ⟨h₄, h₅, congrArg Prod.fst h₂, congrArg Prod.snd h₂, h₃⟩
  · refine hlabels y _ fun l hl ↦ ?_
    obtain ⟨q, hq, h₂⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 hl
    obtain ⟨h₁, _, h₃⟩ := Finset.mem_filter.1 hq
    obtain ⟨h₄, h₅⟩ := mem_steps.1 h₁
    exact ⟨q.1, h₄, q.2, h₅, h₂, h₃⟩
  · refine hsets r hr W hW l _ fun U' hU' ↦ ?_
    obtain ⟨q, hq, h₂⟩ := Finset.mem_image.1 hU'
    obtain ⟨h₁, h₃, h₆⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
    obtain ⟨h₄, h₅⟩ := mem_steps.1 h₁
    exact ⟨q.1, h₄, q.2, h₅, congrArg Prod.fst h₃, congrArg Prod.snd h₃, h₆, h₂⟩
  · rw [hspins i hi 0 (Nat.zero_le _), hfirst i hi]
  · rw [hspins i hi (n i) le_rfl, hlast i hi]
  · intro j hj y hy
    rw [hspins i hi j hj]
    rcases Nat.lt_or_ge j (n i) with h' | h'
    · have h₁ : x i j = conf (g (κ i)) (S (κ i)) (a i) (lab i j) (e 0) :=
        hstate i hi j h' 0 (Nat.zero_le 1)
      rw [h₁]
      exact congrFun (conf_eq_of_notMem (h.support i hi) (a i) (hgood i hi j h') (e 0) hy) (y 0)
    · have h₁ : j = n i := by omega
      rw [h₁, hlast i hi]
  · have h₁ := hspins' i hi j hj 0 (Nat.zero_le 1)
    rwa [he₀, Nat.add_zero] at h₁
  · have h₁ := hspins' i hi j hj 1 le_rfl
    rwa [he₁] at h₁

end Paths

end ColdIsing.SweepPaths

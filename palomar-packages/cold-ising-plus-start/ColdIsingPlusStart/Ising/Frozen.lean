/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.InterfaceLaw

/-!
# Freezing spins, and paths from outside

Fix a spin `c`.  An event is increasing in the spins `c` if it survives when more sites get the spin
`c`.

* `cost_withSpins_le`: the number of unequal pairs of neighbours is submodular in the set of the
  sites with the spin `c`.
* `prob_frozen_le`: freezing spins that are not `c` makes an event less likely that is increasing in
  the spins `c`.  This is the inequality of Fortuin, Kasteleyn and Ginibre; the proof uses the four
  functions theorem of Ahlswede and Daykin.
* `Reaches k η c T`: a path of spins `c` leads from outside to a height in `T`.
* `lawOf_le_prob_reaches`: such a path exists if the interface reaches these heights.
* `prob_up_le`, `prob_down_le`: otherwise it is rare.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ}

/-! ## 1. Configurations given by the set of the spins `c` -/

section WithSpins

/-- The configuration in `Λ` in which the sites of `s` have the spin `c` and the others do not. -/
def withSpins (η : Site d → ZMod 2) (Λ : Finset (Site d)) (c : ZMod 2) (s : Finset (Site d)) :
    Finset (Site d) :=
  symmDiff (s ∩ Λ) (Λ.filter fun x ↦ η x = c)

variable {η : Site d → ZMod 2} {C Λ P s t : Finset (Site d)} {c : ZMod 2} {β : ℝ}

theorem add_two_eq : ∀ a : ZMod 2, a + (1 + 1) = a := by decide

theorem add_one_ne : ∀ a : ZMod 2, a + (0 + 1) ≠ a := by decide

theorem add_ne_zero_iff : ∀ a b c : ZMod 2, a + b ≠ 0 ↔ ¬ (a = c ↔ b = c) := by decide

theorem mem_level {x : Site d} : x ∈ Λ.filter (fun x ↦ η x = c) ↔ x ∈ Λ ∧ η x = c :=
  Finset.mem_filter

theorem spins_withSpins_iff {x : Site d} (hx : x ∈ Λ) :
    spins η (withSpins η Λ c s) x = c ↔ x ∈ s := by
  change η x + ind (symmDiff (s ∩ Λ) (Λ.filter fun x ↦ η x = c)) x = c ↔ x ∈ s
  rw [ind_symmDiff]
  by_cases hs : x ∈ s
  · rw [ind_of_mem (Finset.mem_inter.2 ⟨hs, hx⟩)]
    by_cases hη : η x = c
    · rw [ind_of_mem (mem_level.2 ⟨hx, hη⟩), add_two_eq]
      exact iff_of_true hη hs
    · rw [ind_of_notMem fun h ↦ hη (mem_level.1 h).2, add_zero]
      exact iff_of_true (add_one_of_ne _ _ hη) hs
  · rw [ind_of_notMem fun h ↦ hs (Finset.mem_inter.1 h).1]
    by_cases hη : η x = c
    · rw [ind_of_mem (mem_level.2 ⟨hx, hη⟩), hη]
      exact iff_of_false (add_one_ne c) hs
    · rw [ind_of_notMem fun h ↦ hη (mem_level.1 h).2, zero_add, add_zero]
      exact iff_of_false hη hs

theorem spins_withSpins_outside {x : Site d} (hx : x ∉ Λ) :
    spins η (withSpins η Λ c s) x = η x := by
  change η x + ind (symmDiff (s ∩ Λ) (Λ.filter fun x ↦ η x = c)) x = η x
  rw [ind_symmDiff, ind_of_notMem fun h ↦ hx (Finset.mem_inter.1 h).2,
    ind_of_notMem fun h ↦ hx (mem_level.1 h).1, zero_add, add_zero]

theorem withSpins_subset : withSpins η Λ c s ⊆ Λ := by
  intro x hx
  rcases Finset.mem_symmDiff.1 hx with h | h
  · exact (Finset.mem_inter.1 h.1).2
  · exact (Finset.mem_filter.1 h.1).1

/-- If the boundary condition is not `c` on `P`, then `P` is frozen exactly if `s` avoids it. -/
theorem withSpins_subset_sdiff (hP : ∀ x ∈ P, η x ≠ c) :
    withSpins η Λ c s ⊆ Λ \ P ↔ ∀ x ∈ P, x ∈ Λ → x ∉ s := by
  constructor
  · intro h x hxP hxΛ hxs
    refine (Finset.mem_sdiff.1 (h (Finset.mem_symmDiff.2 (Or.inl ⟨?_, fun h' ↦ ?_⟩)))).2 hxP
    · exact Finset.mem_inter.2 ⟨hxs, hxΛ⟩
    · exact hP x hxP (Finset.mem_filter.1 h').2
  · intro h x hx
    refine Finset.mem_sdiff.2 ⟨withSpins_subset hx, fun hxP ↦ ?_⟩
    rcases Finset.mem_symmDiff.1 hx with h' | h'
    · have h₁ := Finset.mem_inter.1 h'.1
      exact h x hxP h₁.2 h₁.1
    · exact hP x hxP (Finset.mem_filter.1 h'.1).2

/-- The set of the sites in `Λ` with the spin `c`. -/
def spinSet (η : Site d → ZMod 2) (Λ : Finset (Site d)) (c : ZMod 2) (W : Finset (Site d)) :
    Finset (Site d) :=
  symmDiff W (Λ.filter fun x ↦ η x = c)

theorem spinSet_subset {W : Finset (Site d)} (hW : W ⊆ Λ) : spinSet η Λ c W ⊆ Λ := by
  intro x hx
  rcases Finset.mem_symmDiff.1 hx with h | h
  · exact hW h.1
  · exact (Finset.mem_filter.1 h.1).1

theorem withSpins_spinSet {W : Finset (Site d)} (hW : W ⊆ Λ) :
    withSpins η Λ c (spinSet η Λ c W) = W := by
  unfold withSpins
  rw [Finset.inter_eq_left.2 (spinSet_subset hW)]
  exact symmDiff_twice _ _

theorem spinSet_withSpins (hs : s ⊆ Λ) : spinSet η Λ c (withSpins η Λ c s) = s := by
  unfold withSpins
  rw [Finset.inter_eq_left.2 hs]
  exact symmDiff_twice _ _

/-- A sum over the configurations as a sum over the sets of the spins `c`. -/
theorem sum_withSpins (η : Site d → ZMod 2) (Λ : Finset (Site d)) (c : ZMod 2)
    (F : Finset (Site d) → Prop) [DecidablePred F]
    [DecidablePred fun s ↦ F (withSpins η Λ c s)] (f : Finset (Site d) → ℝ) :
    ∑ s ∈ Λ.powerset.filter (fun s ↦ F (withSpins η Λ c s)), f (withSpins η Λ c s) =
      ∑ W ∈ Λ.powerset.filter F, f W := by
  refine Finset.sum_nbij' (withSpins η Λ c) (spinSet η Λ c) (fun s hs ↦ ?_) (fun W hW ↦ ?_)
    (fun s hs ↦ ?_) (fun W hW ↦ ?_) fun s _ ↦ rfl
  · exact Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 withSpins_subset, (Finset.mem_filter.1 hs).2⟩
  · have hW' := Finset.mem_filter.1 hW
    have hWΛ := Finset.mem_powerset.1 hW'.1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (spinSet_subset hWΛ), ?_⟩
    rw [withSpins_spinSet hWΛ]
    exact hW'.2
  · exact spinSet_withSpins (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1)
  · exact withSpins_spinSet (Finset.mem_powerset.1 (Finset.mem_filter.1 hW).1)

/-- Two pairs of statements, and the pairs of their conjunctions and disjunctions. -/
theorem unequal_le {A A' B B' D D' E E' : Prop} [Decidable A] [Decidable A'] [Decidable B]
    [Decidable B'] [Decidable D] [Decidable D'] [Decidable E] [Decidable E']
    (h₁ : D ↔ A ∧ B) (h₁' : D' ↔ A' ∧ B') (h₂ : E ↔ A ∨ B) (h₂' : E' ↔ A' ∨ B') :
    (if ¬ (D ↔ D') then 1 else 0 : ℕ) + (if ¬ (E ↔ E') then 1 else 0) ≤
      (if ¬ (A ↔ A') then 1 else 0) + if ¬ (B ↔ B') then 1 else 0 := by
  by_cases hA : A <;> by_cases hA' : A' <;> by_cases hB : B <;> by_cases hB' : B' <;>
    simp [h₁, h₁', h₂, h₂', hA, hA', hB, hB']

/-- **The number of unequal pairs of neighbours is submodular** in the set of the spins `c`. -/
theorem cost_withSpins_le (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (c : ZMod 2)
    (s t : Finset (Site d)) :
    cost η C (withSpins η Λ c (s ∩ t)) + cost η C (withSpins η Λ c (s ∪ t)) ≤
      cost η C (withSpins η Λ c s) + cost η C (withSpins η Λ c t) := by
  have hinter : ∀ x, spins η (withSpins η Λ c (s ∩ t)) x = c ↔
      spins η (withSpins η Λ c s) x = c ∧ spins η (withSpins η Λ c t) x = c := by
    intro x
    by_cases hx : x ∈ Λ
    · rw [spins_withSpins_iff hx, spins_withSpins_iff hx, spins_withSpins_iff hx, Finset.mem_inter]
    · rw [spins_withSpins_outside hx, spins_withSpins_outside hx, spins_withSpins_outside hx,
        and_self_iff]
  have hunion : ∀ x, spins η (withSpins η Λ c (s ∪ t)) x = c ↔
      spins η (withSpins η Λ c s) x = c ∨ spins η (withSpins η Λ c t) x = c := by
    intro x
    by_cases hx : x ∈ Λ
    · rw [spins_withSpins_iff hx, spins_withSpins_iff hx, spins_withSpins_iff hx, Finset.mem_union]
    · rw [spins_withSpins_outside hx, spins_withSpins_outside hx, spins_withSpins_outside hx,
        or_self_iff]
  have e : ∀ (W : Finset (Site d)), cost η C W = ∑ b ∈ touching C,
      if ¬ (spins η W b.1 = c ↔ spins η W (b.1 + (Pi.single b.2 1 : Site d)) = c)
        then 1 else 0 := by
    intro W
    unfold cost
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun b _ ↦ if_congr (add_ne_zero_iff _ _ c) rfl rfl
  rw [e, e, e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦
    unequal_le (hinter _) (hinter _) (hunion _) (hunion _)

theorem weight_withSpins_le (hβ₀ : 0 ≤ β) (η : Site d → ZMod 2) (C Λ : Finset (Site d))
    (c : ZMod 2) (s t : Finset (Site d)) :
    weight η C β (withSpins η Λ c s) * weight η C β (withSpins η Λ c t) ≤
      weight η C β (withSpins η Λ c (s ∩ t)) * weight η C β (withSpins η Λ c (s ∪ t)) := by
  have h : (cost η C (withSpins η Λ c (s ∩ t)) : ℝ) + cost η C (withSpins η Λ c (s ∪ t)) ≤
      cost η C (withSpins η Λ c s) + cost η C (withSpins η Λ c t) := by
    exact_mod_cast cost_withSpins_le η C Λ c s t
  have h' := mul_le_mul_of_nonneg_left h hβ₀
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

open scoped Classical in
/-- **Freezing spins that are not `c` makes an event less likely that is increasing in the spins
`c`.** -/
theorem prob_frozen_le (hβ₀ : 0 ≤ β) (hP : ∀ x ∈ P, η x ≠ c) {E : Finset (Site d) → Prop}
    (hE : ∀ W ⊆ Λ, ∀ W' ⊆ Λ, (∀ x, spins η W x = c → spins η W' x = c) → E W → E W') :
    prob η C (Λ \ P) β E ≤ prob η C Λ β E := by
  obtain ⟨f, hf⟩ : ∃ f : Finset (Site d) → ℝ, ∀ s, f s = weight η C β (withSpins η Λ c s) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf₀ : 0 ≤ f := fun s ↦ by
    rw [hf]
    exact (weight_pos η C β _).le
  -- the four sums
  have e₁ : ∑ W ∈ (Λ \ P).powerset.filter E, weight η C β W = ∑ s ∈ Λ.powerset.filter
      (fun s ↦ E (withSpins η Λ c s) ∧ withSpins η Λ c s ⊆ Λ \ P), f s := by
    rw [Finset.sum_congr rfl fun s _ ↦ hf s,
      sum_withSpins η Λ c (fun W ↦ E W ∧ W ⊆ Λ \ P) (weight η C β)]
    refine Finset.sum_congr (Finset.ext fun W ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨h.1.trans Finset.sdiff_subset, h.2, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1⟩⟩
  have e₂ : total η C (Λ \ P) β = ∑ s ∈ Λ.powerset.filter
      (fun s ↦ withSpins η Λ c s ⊆ Λ \ P), f s := by
    rw [Finset.sum_congr rfl fun s _ ↦ hf s,
      sum_withSpins η Λ c (fun W ↦ W ⊆ Λ \ P) (weight η C β)]
    refine Finset.sum_congr (Finset.ext fun W ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨h.trans Finset.sdiff_subset, h⟩, fun h ↦ h.2⟩
  have e₃ : ∑ W ∈ Λ.powerset.filter E, weight η C β W = ∑ s ∈ Λ.powerset.filter
      (fun s ↦ E (withSpins η Λ c s)), f s := by
    rw [Finset.sum_congr rfl fun s _ ↦ hf s, sum_withSpins η Λ c E (weight η C β)]
  have e₄ : total η C Λ β = ∑ s ∈ Λ.powerset, f s := by
    unfold total
    refine Finset.sum_nbij' (spinSet η Λ c) (withSpins η Λ c) (fun W hW ↦ ?_) (fun s _ ↦ ?_)
      (fun W hW ↦ ?_) (fun s hs ↦ ?_) fun W hW ↦ ?_
    · exact Finset.mem_powerset.2 (spinSet_subset (Finset.mem_powerset.1 hW))
    · exact Finset.mem_powerset.2 withSpins_subset
    · exact withSpins_spinSet (Finset.mem_powerset.1 hW)
    · exact spinSet_withSpins (Finset.mem_powerset.1 hs)
    · rw [hf, withSpins_spinSet (Finset.mem_powerset.1 hW)]
  have hlat : ∀ a b : Finset (Site d), f a * f b ≤ f (a ⊓ b) * f (a ⊔ b) := by
    intro a b
    rw [hf, hf, hf, hf]
    exact weight_withSpins_le hβ₀ η C Λ c a b
  have key := four_functions_theorem f f f f hf₀ hf₀ hf₀ hf₀ hlat
    (Λ.powerset.filter (fun s ↦ E (withSpins η Λ c s) ∧ withSpins η Λ c s ⊆ Λ \ P)) Λ.powerset
  unfold prob
  rw [div_le_div_iff₀ (total_pos η C (Λ \ P) β) (total_pos η C Λ β), e₁, e₂, e₃, e₄]
  refine key.trans ((mul_comm _ _).le.trans ?_)
  refine mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun r _ _ ↦ hf₀ r)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun r _ _ ↦ hf₀ r)
    (Finset.sum_nonneg fun r _ ↦ hf₀ r) (Finset.sum_nonneg fun r _ ↦ hf₀ r)
  · obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_sups.1 hr
    have ha' := Finset.mem_filter.1 ha
    have e' : a ∪ b = r := e
    rw [← e']
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.union_subset
      (Finset.mem_powerset.1 ha'.1) (Finset.mem_powerset.1 hb)), ?_⟩
    refine hE _ withSpins_subset _ withSpins_subset (fun x hx ↦ ?_) ha'.2.1
    by_cases hxΛ : x ∈ Λ
    · rw [spins_withSpins_iff hxΛ] at hx ⊢
      exact Finset.mem_union_left _ hx
    · rw [spins_withSpins_outside hxΛ] at hx ⊢
      exact hx
  · obtain ⟨a, ha, b, _, e⟩ := Finset.mem_infs.1 hr
    have ha' := Finset.mem_filter.1 ha
    have e' : a ∩ b = r := e
    rw [← e']
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.inter_subset_left.trans (Finset.mem_powerset.1 ha'.1)), ?_⟩
    rw [withSpins_subset_sdiff hP]
    intro x hxP hxΛ hx
    exact (withSpins_subset_sdiff hP).1 ha'.2.2 x hxP hxΛ (Finset.mem_inter.1 hx).1

end WithSpins

/-! ## 2. Paths from outside -/

section Reaches

/-- In the configuration `W`, a path of spins `c` leads from outside to a height in `T`. -/
def Reaches (k : Fin d) (η : Site d → ZMod 2) (c : ZMod 2) (T : ℤ → Prop) (W : Finset (Site d)) :
    Prop :=
  ∃ x : Site d, T (x k) ∧ Joined η (spins η W) c x

variable {k : Fin d} {η : Site d → ZMod 2} {C Λ P : Finset (Site d)} {c : ZMod 2} {β : ℝ}

theorem Reaches.mono {T : ℤ → Prop} {W W' : Finset (Site d)}
    (h : ∀ x, spins η W x = c → spins η W' x = c) (hW : Reaches k η c T W) :
    Reaches k η c T W' := by
  obtain ⟨x, hx, y, hy, hyW, hp⟩ := hW
  refine ⟨x, hx, y, hy, h y hyW, ?_⟩
  clear hx
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, h _ hab.2.1, h _ hab.2.2⟩

/-- Freezing spins that are not `c` makes paths of spins `c` rarer. -/
theorem prob_reaches_frozen_le (hβ₀ : 0 ≤ β) (hP : ∀ x ∈ P, η x ≠ c) (T : ℤ → Prop) :
    prob η C (Λ \ P) β (Reaches k η c T) ≤ prob η C Λ β (Reaches k η c T) :=
  prob_frozen_le hβ₀ hP fun _ _ _ _ h hW ↦ hW.mono h

/-- An interface that reaches the heights in `T` is at most as likely as a path. -/
theorem lawOf_le_prob_reaches (hd : 2 ≤ d) (hΛ : Escapes η Λ) (C : Finset (Site d)) (β : ℝ)
    {T : ℤ → Prop} (hη : ∀ x : Site d, T (x k) → η x ≠ c) :
    lawOf η C Λ β (fun U ↦ ∃ x ∈ U, T (x k)) ≤ prob η C Λ β (Reaches k η c T) := by
  refine sum_law_le_prob hd hΛ C β fun U hU hB V hV ↦ ?_
  by_contra hcon
  obtain ⟨x, hx, hxT⟩ := hB
  exact notMem_of_not_joined hd k (mem_interfaces.1 hU).2 (mem_bubbles.1 hV).2 hη
    (fun y hy hj ↦ hcon ⟨y, hy, hj⟩) x hx hxT

/-- **Paths upwards are rare**: a path to a height above `t` needs an interface that goes above `s`
or a contour with at least `n` plaquettes, if `n ≤ t - s`. -/
theorem prob_up_le (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛC : Λ ⊆ C) (hβ : 8 * (d : ℝ) ≤ β)
    {s t : ℤ} {n : ℕ} (hn : s + n ≤ t)
    (hη : ∀ x : Site d, s < x k → η x ≠ c) :
    prob η C Λ β (Reaches k η c fun a ↦ t < a) ≤
      lawOf η C Λ β (fun U ↦ ∃ x ∈ U, s < x k) +
        (layer k C (s + 1)).card * Real.exp (-(β - 8 * d) * n) := by
  refine prob_le_sum_law hd hΛ hΛC hβ k (s + 1) n fun U _ hB V _ hE ↦ ?_
  obtain ⟨x, hx, hj⟩ := hE
  obtain ⟨A, hA, hb, hcard⟩ := exists_contour_up hd k (s := s) (t := t) (by omega) hη
    (fun y hy ↦ not_lt.1 fun h ↦ hB ⟨y, hy, h⟩) hx hj
  exact ⟨A, hA, hb, by omega⟩

/-- **Paths downwards are rare.** -/
theorem prob_down_le (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛC : Λ ⊆ C) (hβ : 8 * (d : ℝ) ≤ β)
    {s t : ℤ} {n : ℕ} (hn : t + n ≤ s)
    (hη : ∀ x : Site d, x k ≤ s → η x ≠ c) :
    prob η C Λ β (Reaches k η c fun a ↦ a ≤ t) ≤
      lawOf η C Λ β (fun U ↦ ∃ x ∈ U, x k ≤ s) +
        (layer k C s).card * Real.exp (-(β - 8 * d) * n) := by
  refine prob_le_sum_law hd hΛ hΛC hβ k s n fun U _ hB V _ hE ↦ ?_
  obtain ⟨x, hx, hj⟩ := hE
  obtain ⟨A, hA, hb, hcard⟩ := exists_contour_down hd k (s := s) (t := t) (by omega) hη
    (fun y hy ↦ not_le.1 fun h ↦ hB ⟨y, hy, h⟩) hx hj
  exact ⟨A, hA, hb, by omega⟩

end Reaches

end ColdIsing.TrueLaw

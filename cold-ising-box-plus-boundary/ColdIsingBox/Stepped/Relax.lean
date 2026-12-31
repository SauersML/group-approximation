/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Slab
public import ColdIsingBox.Ising.InterfacesRelax

/-!
# The standard groups relax given the special group, and they are rare

For the interfaces of `stepClass`, with the weight `stepWeight`:

* `stepRemove`: removing a standard group stays in the class, and the weight changes by nearly
  `exp (β * m)`.
* `stepGroups_relax`: a function of the interface has a variance of at most twice the mean of the
  sum over the standard groups `G` of the square of its change when `G` is removed.
* `stepGroups_rare`: the probability that given standard groups are all present is at most the
  product of `exp (-(β - 1) * m)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site)
open ColdIsing.Frame (cylinder InSlab IsAllowed Sizes groupExcess nearness nearness_eq avg vari
  chance)

variable {k L H M R : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)}

/-- **A standard group can be removed**, and this costs nearly `β` times its excess. -/
theorem stepRemove (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ) (Q : Finset (Site k))
    (L H M R : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col)), StepData g Q H →
      Sizes k L H M Q → Room H R → Low g R (compose b₀ S) →
      ∀ U ∈ stepClass g Q H M b₀ S, ∀ G ∈ stdGroups g U,
        removeW g U G ∈ stepClass g Q H M b₀ S ∧
          stdGroups g (removeW g U G) = (stdGroups g U).erase G ∧
          InSlab ((H : ℝ) / 2 + 1) (removeW g U G) ∧
          stepWeight g β Q H U ≤
            Real.exp (-((β - 1) * groupExcess G)) * stepWeight g β Q H (removeW g U G) := by
  obtain ⟨β₀, hrem⟩ := stepRemoval hk
  refine ⟨β₀, fun β hβ g Q L H M R b₀ S hD hQ hR hlow U hU G hG ↦ ?_⟩
  have hg := hD.tame
  have hSp := special_of_mem hk hD hU
  have hAd := admissible_of_mem hk hD hU
  have hAd' : Admissible Q M b₀ S ((stdGroups g U).erase G) :=
    ⟨fun A hA ↦ hAd.allowed A (Finset.mem_of_mem_erase hA),
      fun A hA B hB ↦ hAd.apart A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB),
      fun A hA ↦ hAd.special A (Finset.mem_of_mem_erase hA)⟩
  obtain ⟨V, hV, e, hs⟩ := exists_config hk hD hQ hR hSp hlow hAd'
  obtain ⟨hUi, hb, hsp, -⟩ := mem_stepClass.1 hU
  obtain ⟨-, hb', hsp', -⟩ := mem_stepClass.1 hV
  have eV : removeW g U G = V := by
    refine eq_of_cols_eq (g := g) ?_
    rw [cols_remove hk hg, ← cols_eq_compose hk hg V, hb, hb']
    congr 1
    have hGw := stdGroups_subset hG
    have hdis : ∀ A ∈ (stdGroups g U).erase G, Disjoint A G := by
      intro A hA
      obtain ⟨hne, hA'⟩ := Finset.mem_erase.1 hA
      exact Finset.disjoint_left.2 fun c hc hcG ↦
        hne ((isGroup_of_std hA').eq_of_mem (isGroup_of_std hG) hc hcG)
    have hspG : Disjoint (walls g U \ (stdGroups g U).biUnion id) G :=
      Finset.disjoint_left.2 fun c hc hcG ↦
        (Finset.mem_sdiff.1 hc).2 (Finset.mem_biUnion.2 ⟨G, hG, hcG⟩)
    have hV' : walls g V = S ∪ ((stdGroups g U).erase G).biUnion id := by
      rw [← hsp', ← e]
      exact (Finset.sdiff_union_of_subset biUnion_std_subset).symm
    rw [hV']
    ext c
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨hc, hcG⟩
      by_cases h : c ∈ (stdGroups g U).biUnion id
      · obtain ⟨A, hA, hcA⟩ := Finset.mem_biUnion.1 h
        exact Or.inr ⟨A, Finset.mem_erase.2 ⟨fun e' ↦ hcG (by rw [← e']; exact hcA), hA⟩, hcA⟩
      · exact Or.inl (by rw [← hsp]; exact Finset.mem_sdiff.2 ⟨hc, h⟩)
    · rintro (h | ⟨A, hA, hcA⟩)
      · rw [← hsp] at h
        exact ⟨(Finset.mem_sdiff.1 h).1, Finset.disjoint_left.1 hspG h⟩
      · exact ⟨stdGroups_subset (Finset.mem_of_mem_erase hA) hcA,
          Finset.disjoint_left.1 (hdis A hA) hcA⟩
  rw [eV]
  refine ⟨hV, e, hs, ?_⟩
  have h := (hrem β hβ g Q H hD U hUi G hG (stepClass_inSlab hk hD hQ hR hlow hU)
    (by rw [eV]; exact hs)).2
  rw [eV] at h
  exact h

/-- **The law of the interface as a law on families of standard groups.** -/
theorem exists_step_family (hk : 2 ≤ k) (hg : Tame g)
    (W f : Finset (Site (k + 1)) → ℝ) :
    ∃ (F : Finset (Finset (Finset (Cell k → Col))))
      (w f' : Finset (Finset (Cell k → Col)) → ℝ),
      (∀ 𝒮, 𝒮 ∈ F ↔ ∃ U ∈ stepClass g Q H M b₀ S, stdGroups g U = 𝒮) ∧
        (∀ U ∈ stepClass g Q H M b₀ S, w (stdGroups g U) = W U) ∧
        (∀ U ∈ stepClass g Q H M b₀ S, f' (stdGroups g U) = f U) ∧
          ∀ φ : Finset (Finset (Cell k → Col)) → ℝ,
            ∑ 𝒮 ∈ F, φ 𝒮 = ∑ U ∈ stepClass g Q H M b₀ S, φ (stdGroups g U) := by
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = stepClass g Q H M b₀ S := ⟨_, rfl⟩
  rw [← hF₀]
  have hinj : Set.InjOn (stdGroups g) (F₀ : Set (Finset (Site (k + 1)))) := by
    intro U hU V hV h
    rw [hF₀] at hU hV
    exact eq_of_stdGroups_eq hk hg hU hV h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Finset (Finset (Cell k → Col)) → Finset (Site (k + 1)),
      ∀ U ∈ F₀, ψ (stdGroups g U) = U :=
    ⟨Function.invFunOn (stdGroups g) (F₀ : Set (Finset (Site (k + 1)))),
      fun U hU ↦ hinj.leftInvOn_invFunOn hU⟩
  exact ⟨F₀.image (stdGroups g), fun 𝒮 ↦ W (ψ 𝒮), fun 𝒮 ↦ f (ψ 𝒮), fun 𝒮 ↦ Finset.mem_image,
    fun U hU ↦ congrArg W (hψ U hU), fun U hU ↦ congrArg f (hψ U hU),
    fun φ ↦ Finset.sum_image fun U hU V hV h ↦ hinj hU hV h⟩

set_option maxHeartbeats 1000000 in
/-- **The standard groups relax given the special group.** -/
theorem stepGroups_relax (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ)
    (Q : Finset (Site k)) (L H M R : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col)),
      StepData g Q H → Sizes k L H M Q → Room H R → Low g R (compose b₀ S) →
      ∀ f : Finset (Site (k + 1)) → ℝ,
        vari (stepClass g Q H M b₀ S) (stepWeight g β Q H) f ≤
          2 * avg (stepClass g Q H M b₀ S) (stepWeight g β Q H)
            fun U ↦ ∑ G ∈ stdGroups g U, (f U - f (removeW g U G)) ^ 2 := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData hk
  obtain ⟨β₁, hremove⟩ := stepRemove hk
  obtain ⟨β₂, hinfl⟩ := stepInfluence hk
  obtain ⟨T, hT⟩ : ∃ T, T = GroupRelax.threshold k c₀ (5 ^ k) (3 ^ k) := ⟨_, rfl⟩
  refine ⟨max (max β₁ β₂) (max (max 1 (64 * k)) (3 / 2 * T + 1)),
    fun β hβ g Q L H M R b₀ S hD hQ hR hlow f ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₃ : 1 ≤ β :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβ₄ : 64 * (k : ℝ) ≤ β :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβ₅ : 3 / 2 * T + 1 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hg := hD.tame
  have hr := Groups.one_le_root hk
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = stepClass g Q H M b₀ S := ⟨_, rfl⟩
  have hrem : ∀ U ∈ F₀, ∀ G ∈ stdGroups g U, removeW g U G ∈ F₀ ∧
      stdGroups g (removeW g U G) = (stdGroups g U).erase G ∧
      InSlab ((H : ℝ) / 2 + 1) (removeW g U G) ∧
      stepWeight g β Q H U ≤
        Real.exp (-((β - 1) * groupExcess G)) * stepWeight g β Q H (removeW g U G) := by
    intro U hU G hG
    rw [hF₀] at hU ⊢
    exact hremove β hβ₁ g Q L H M R b₀ S hD hQ hR hlow U hU G hG
  have hslab : ∀ U ∈ F₀, InSlab ((H : ℝ) / 2 + 1) U := by
    intro U hU
    rw [hF₀] at hU
    exact stepClass_inSlab hk hD hQ hR hlow hU
  have hmemi : ∀ U ∈ F₀, U ∈ stepInterfaces g (cylinder Q H H) := by
    intro U hU
    rw [hF₀] at hU
    exact (mem_stepClass.1 hU).1
  have hstd : ∀ U ∈ F₀, ∀ G ∈ stdGroups g U, IsAllowed Q M G := by
    intro U hU G hG
    rw [hF₀] at hU
    exact (admissible_of_mem hk hD hU).allowed G hG
  -- adding two groups that are not close
  have hjoin : ∀ U ∈ F₀, ∀ U' ∈ F₀, ∀ (𝒮 : Finset (Finset (Cell k → Col)))
      (G G' : Finset (Cell k → Col)), stdGroups g U = insert G 𝒮 → stdGroups g U' = insert G' 𝒮 →
        G ≠ G' → Groups.FarApart Groups.plaqs (Groups.root k) G G' →
          ∃ V ∈ F₀, stdGroups g V = insert G (insert G' 𝒮) := by
    intro U hU U' hU' 𝒮 G G' e e' _ hfar
    rw [hF₀] at hU hU' ⊢
    have h := admissible_of_mem hk hD hU
    have h' := admissible_of_mem hk hD hU'
    rw [e] at h
    rw [e'] at h'
    have hmem : ∀ A ∈ insert G (insert G' 𝒮), A ∈ insert G 𝒮 ∨ A ∈ insert G' 𝒮 := by
      intro A hA
      rcases Finset.mem_insert.1 hA with a | a
      · exact Or.inl (Finset.mem_insert.2 (Or.inl a))
      rcases Finset.mem_insert.1 a with a | a
      · exact Or.inr (Finset.mem_insert.2 (Or.inl a))
      · exact Or.inl (Finset.mem_insert_of_mem a)
    have hAd : Admissible Q M b₀ S (insert G (insert G' 𝒮)) := by
      refine ⟨fun A hA ↦ (hmem A hA).elim (h.allowed A) (h'.allowed A), fun A hA B hB hne ↦ ?_,
        fun A hA ↦ (hmem A hA).elim (h.special A) (h'.special A)⟩
      have key : (A ∈ insert G 𝒮 ∧ B ∈ insert G 𝒮) ∨ (A ∈ insert G' 𝒮 ∧ B ∈ insert G' 𝒮) ∨
          (A = G ∧ B = G') ∨ (A = G' ∧ B = G) := by
        have split : ∀ C ∈ insert G (insert G' 𝒮), C = G ∨ C = G' ∨ C ∈ 𝒮 := fun C hC ↦
          (Finset.mem_insert.1 hC).imp_right Finset.mem_insert.1
        have old₁ : ∀ C ∈ 𝒮, C ∈ insert G 𝒮 := fun C hC ↦ Finset.mem_insert_of_mem hC
        have old₂ : ∀ C ∈ 𝒮, C ∈ insert G' 𝒮 := fun C hC ↦ Finset.mem_insert_of_mem hC
        have g₁ : ∀ C, C = G → C ∈ insert G 𝒮 := fun C hC ↦ Finset.mem_insert.2 (Or.inl hC)
        have g₂ : ∀ C, C = G' → C ∈ insert G' 𝒮 := fun C hC ↦ Finset.mem_insert.2 (Or.inl hC)
        rcases split A hA with a | a | a <;> rcases split B hB with b | b | b
        · exact Or.inl ⟨g₁ A a, g₁ B b⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
        · exact Or.inl ⟨g₁ A a, old₁ B b⟩
        · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
        · exact Or.inr (Or.inl ⟨g₂ A a, g₂ B b⟩)
        · exact Or.inr (Or.inl ⟨g₂ A a, old₂ B b⟩)
        · exact Or.inl ⟨old₁ A a, g₁ B b⟩
        · exact Or.inr (Or.inl ⟨old₂ A a, g₂ B b⟩)
        · exact Or.inl ⟨old₁ A a, old₁ B b⟩
      rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact h.apart A a B b hne
      · exact h'.apart A a B b hne
      · rw [a, b]
        exact hfar
      · rw [a, b]
        exact Frame.farApart_symm hfar
    obtain ⟨V, hV, e'', -⟩ := exists_config hk hD hQ hR (special_of_mem hk hD hU) hlow hAd
    exact ⟨V, hV, e''⟩
  rw [← hF₀]
  obtain ⟨W, hW⟩ : ∃ W, W = stepWeight g β Q H := ⟨_, rfl⟩
  have hW₀ : ∀ U, 0 < W U := fun U ↦ by
    rw [hW]
    exact Real.exp_pos _
  have hlog : ∀ U V, Real.log (W U / W V) = stepEnergy g β (cylinder Q H H) (H / 4) V -
      stepEnergy g β (cylinder Q H H) (H / 4) U := by
    intro U V
    rw [hW]
    unfold stepWeight
    rw [← Real.exp_sub, Real.log_exp]
    ring
  rw [← hW]
  have hW' : ∀ U, stepWeight g β Q H U = W U := fun U ↦ by rw [hW]
  obtain ⟨F, w, f', hmem, hw, hf', hsum⟩ :=
    exists_step_family (Q := Q) (H := H) (M := M) (b₀ := b₀) (S := S) hk hg W f
  rw [← hF₀] at hmem hw hf' hsum
  have hdown : ∀ 𝒮 G, G ∉ 𝒮 → insert G 𝒮 ∈ F → ∃ U ∈ F₀, stdGroups g U = insert G 𝒮 ∧
      G ∈ stdGroups g U ∧ removeW g U G ∈ F₀ ∧ stdGroups g (removeW g U G) = 𝒮 := by
    intro 𝒮 G hG h
    obtain ⟨U, hU, e⟩ := (hmem _).1 h
    have hGU : G ∈ stdGroups g U := by
      rw [e]
      exact Finset.mem_insert_self G 𝒮
    obtain ⟨h₁, h₂, -⟩ := hrem U hU G hGU
    exact ⟨U, hU, e, hGU, h₁, by rw [h₂, e, Finset.erase_insert hG]⟩
  have hwall : ∀ U ∈ F₀, ∀ G ∈ stdGroups g U, ∀ b ∈ G,
      Walls.IsStandard b ∧ Walls.IsInterface b :=
    fun U hU G hG b hb ↦ ⟨(hstd U hU G hG).separate.1 b hb, (hstd U hU G hG).connected b hb⟩
  have key := GroupRelax.groups_relax hd (𝒞 := F.biUnion id) (F := F) (w := w)
    (rate := 2 / 3 * (β - 1)) (a := β / 64)
    (by
      intro G hG
      obtain ⟨𝒮, h𝒮, hG𝒮⟩ := Finset.mem_biUnion.1 hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      have hGU : G ∈ stdGroups g U := by
        rw [e]
        exact hG𝒮
      exact ⟨(hstd U hU G hGU).std, hwall U hU G hGU⟩)
    (fun 𝒮 h𝒮 G hG ↦ Finset.mem_biUnion.2 ⟨𝒮, h𝒮, hG⟩)
    (by
      intro 𝒮 h𝒮 G hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      obtain ⟨h₁, h₂, -⟩ := hrem U hU G (by rw [e]; exact hG)
      exact (hmem _).2 ⟨removeW g U G, h₁, by rw [h₂, e]⟩)
    (by
      intro 𝒮 G G' h h' hne hfar
      obtain ⟨U, hU, e⟩ := (hmem _).1 h
      obtain ⟨U', hU', e'⟩ := (hmem _).1 h'
      obtain ⟨V, hV, e''⟩ := hjoin U hU U' hU' 𝒮 G G' e e' hne hfar
      exact (hmem _).2 ⟨V, hV, e''⟩)
    (by
      intro 𝒮 h𝒮
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      rw [← e, hw U hU]
      exact hW₀ U)
    (by
      -- the price of one group
      intro 𝒮 G hG h
      obtain ⟨U, hU, e, hGU, h₁, h₂⟩ := hdown 𝒮 G hG h
      have h₃ : W U ≤ Real.exp (-((β - 1) * groupExcess G)) * W (removeW g U G) := by
        rw [← hW', ← hW']
        exact (hrem U hU G hGU).2.2.2
      have e₁ : w (insert G 𝒮) = W U := by
        rw [← e]
        exact hw U hU
      have e₂ : w 𝒮 = W (removeW g U G) := by
        have h₄ := hw _ h₁
        rwa [h₂] at h₄
      rw [e₁, e₂]
      refine h₃.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (hW₀ _).le)
      have h₄ : 2 * ((∑ b ∈ G, Walls.size b : ℕ) : ℤ) ≤ 3 * groupExcess G :=
        Groups.two_mul_sum_size_le fun b hb ↦ (hwall U hU G hGU b hb).1.config
      have h₅ : (2 : ℝ) * ((∑ b ∈ G, Walls.size b : ℕ) : ℝ) ≤ 3 * (groupExcess G : ℝ) := by
        have h₆ : ((2 * ((∑ b ∈ G, Walls.size b : ℕ) : ℤ) : ℤ) : ℝ) ≤
            ((3 * groupExcess G : ℤ) : ℝ) := Int.cast_le.2 h₄
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h₆
      have h₆ := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 hβ₃)
      linarith)
    (by
      -- the influence of one group on another
      intro 𝒮 G G' hG hG' hne h
      have hGn : G ∉ insert G' 𝒮 := fun h' ↦ (Finset.mem_insert.1 h').elim hne hG
      have hGn' : G' ∉ insert G 𝒮 := fun h' ↦ (Finset.mem_insert.1 h').elim (Ne.symm hne) hG'
      obtain ⟨U, hU, e, hGU, h₁, h₂⟩ := hdown (insert G' 𝒮) G hGn h
      have hGU' : G' ∈ stdGroups g U := by
        rw [e]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self G' 𝒮)
      obtain ⟨h₃, h₄, hs₂, -⟩ := hrem U hU G' hGU'
      rw [e, Finset.insert_comm, Finset.erase_insert hGn'] at h₄
      obtain ⟨h₅, h₆, hs₁₂, -⟩ := hrem (removeW g U G) h₁ G' (by
        rw [h₂]
        exact Finset.mem_insert_self G' 𝒮)
      rw [h₂, Finset.erase_insert hG'] at h₆
      have h₇ : removeW g (removeW g U G) G' = removeW g U (G ∪ G') :=
        removeW_removeW hk hg G G'
      have e₁ : w (insert G (insert G' 𝒮)) = W U := by
        rw [← e]
        exact hw U hU
      have e₂ : w (insert G' 𝒮) = W (removeW g U G) := by
        rw [← h₂]
        exact hw _ h₁
      have e₃ : w (insert G 𝒮) = W (removeW g U G') := by
        rw [← h₄]
        exact hw _ h₃
      have e₄ : w 𝒮 = W (removeW g U (G ∪ G')) := by
        have h₈ := hw _ h₅
        rwa [h₆, h₇] at h₈
      rw [h₇] at hs₁₂
      have h₈ := hinfl β hβ₂ g Q H hD U (hmemi U hU) G hGU G' hGU' hne (hslab U hU)
        (hslab _ h₁) hs₂ hs₁₂
      rw [nearness_eq (fun b hb ↦ (hwall U hU G hGU b hb).1)
        fun b hb ↦ (hwall U hU G' hGU' b hb).1] at h₈
      rw [e₁, e₂, e₃, e₄, hlog, hlog]
      refine le_trans (le_of_eq ?_) h₈
      rw [← abs_neg]
      congr 1
      ring)
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).2 (by linarith))
    (by
      rw [← hT]
      linarith)
    f'
  -- back to interfaces
  have hZ : ∑ 𝒮 ∈ F, w 𝒮 = ∑ U ∈ F₀, W U :=
    (hsum fun 𝒮 ↦ w 𝒮).trans (Finset.sum_congr rfl fun U hU ↦ hw U hU)
  have hm : ∑ 𝒮 ∈ F, w 𝒮 * f' 𝒮 = ∑ U ∈ F₀, W U * f U := by
    have h : ∑ 𝒮 ∈ F, w 𝒮 * f' 𝒮 = ∑ U ∈ F₀, w (stdGroups g U) * f' (stdGroups g U) :=
      hsum fun 𝒮 ↦ w 𝒮 * f' 𝒮
    rw [h]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [hw U hU, hf' U hU]
  have hl : ∀ m : ℝ, ∑ 𝒮 ∈ F, w 𝒮 * (f' 𝒮 - m) ^ 2 = ∑ U ∈ F₀, W U * (f U - m) ^ 2 := by
    intro m
    have h : ∑ 𝒮 ∈ F, w 𝒮 * (f' 𝒮 - m) ^ 2 =
        ∑ U ∈ F₀, w (stdGroups g U) * (f' (stdGroups g U) - m) ^ 2 :=
      hsum fun 𝒮 ↦ w 𝒮 * (f' 𝒮 - m) ^ 2
    rw [h]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [hw U hU, hf' U hU]
  have hrr : ∑ 𝒮 ∈ F, ∑ G ∈ 𝒮, w 𝒮 * (f' 𝒮 - f' (𝒮.erase G)) ^ 2 =
      ∑ U ∈ F₀, W U * ∑ G ∈ stdGroups g U, (f U - f (removeW g U G)) ^ 2 := by
    have h : ∑ 𝒮 ∈ F, ∑ G ∈ 𝒮, w 𝒮 * (f' 𝒮 - f' (𝒮.erase G)) ^ 2 =
        ∑ U ∈ F₀, ∑ G ∈ stdGroups g U,
          w (stdGroups g U) * (f' (stdGroups g U) - f' ((stdGroups g U).erase G)) ^ 2 :=
      hsum fun 𝒮 ↦ ∑ G ∈ 𝒮, w 𝒮 * (f' 𝒮 - f' (𝒮.erase G)) ^ 2
    rw [h]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    obtain ⟨h₁, h₂, -⟩ := hrem U hU G hG
    rw [hw U hU, hf' U hU, ← h₂, hf' _ h₁]
  rw [hZ, hm, hl, hrr] at key
  have h₀ : 0 ≤ ∑ U ∈ F₀, W U := Finset.sum_nonneg fun U _ ↦ (hW₀ U).le
  exact (div_le_div_of_nonneg_right key h₀).trans (le_of_eq (mul_div_assoc _ _ _))

/-- **Standard groups are rare.** -/
theorem stepGroups_rare (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ)
    (Q : Finset (Site k)) (L H M R : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col)),
      StepData g Q H → Sizes k L H M Q → Room H R → Low g R (compose b₀ S) →
      ∀ T : Finset (Finset (Cell k → Col)),
        chance (stepClass g Q H M b₀ S) (stepWeight g β Q H) (fun U ↦ T ⊆ stdGroups g U) ≤
          ∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G)) := by
  obtain ⟨β₁, hremove⟩ := stepRemove hk
  refine ⟨β₁, fun β hβ g Q L H M R b₀ S hD hQ hR hlow T ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = stepClass g Q H M b₀ S := ⟨_, rfl⟩
  have hrem : ∀ U ∈ F₀, ∀ G ∈ stdGroups g U, removeW g U G ∈ F₀ ∧
      stdGroups g (removeW g U G) = (stdGroups g U).erase G ∧
      InSlab ((H : ℝ) / 2 + 1) (removeW g U G) ∧
      stepWeight g β Q H U ≤
        Real.exp (-((β - 1) * groupExcess G)) * stepWeight g β Q H (removeW g U G) := by
    intro U hU G hG
    rw [hF₀] at hU ⊢
    exact hremove β hβ g Q L H M R b₀ S hD hQ hR hlow U hU G hG
  rw [← hF₀]
  obtain ⟨W, hW⟩ : ∃ W, W = stepWeight g β Q H := ⟨_, rfl⟩
  have hW₀ : ∀ U, 0 < W U := fun U ↦ by
    rw [hW]
    exact Real.exp_pos _
  rw [← hW] at hrem ⊢
  obtain ⟨F, w, _, hmem, hw, -, hsum⟩ :=
    exists_step_family (Q := Q) (H := H) (M := M) (b₀ := b₀) (S := S) hk hD.tame W W
  rw [← hF₀] at hmem hw hsum
  have key : ∑ 𝒮 ∈ F with T ⊆ 𝒮, w 𝒮 ≤
      (∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G))) * ∑ 𝒮 ∈ F, w 𝒮 := by
    refine GroupRelax.sum_containing_le ?_ ?_ (fun _ ↦ (Real.exp_pos _).le) ?_ T
    · intro 𝒮 h𝒮 G hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      obtain ⟨h₁, h₂, -⟩ := hrem U hU G (by rw [e]; exact hG)
      exact (hmem _).2 ⟨removeW g U G, h₁, by rw [h₂, e]⟩
    · intro 𝒮 h𝒮
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      rw [← e, hw U hU]
      exact (hW₀ U).le
    · intro 𝒮 G hG h
      obtain ⟨U, hU, e⟩ := (hmem _).1 h
      have hGU : G ∈ stdGroups g U := by
        rw [e]
        exact Finset.mem_insert_self G 𝒮
      obtain ⟨h₁, h₂, -, h₃⟩ := hrem U hU G hGU
      rw [e, Finset.erase_insert hG] at h₂
      rw [← hw U hU, ← hw _ h₁, h₂, e] at h₃
      exact h₃
  have hZ : ∑ 𝒮 ∈ F, w 𝒮 = ∑ U ∈ F₀, W U :=
    (hsum fun 𝒮 ↦ w 𝒮).trans (Finset.sum_congr rfl fun U hU ↦ hw U hU)
  have hA : chance F₀ W (fun U ↦ T ⊆ stdGroups g U) =
      (∑ 𝒮 ∈ F with T ⊆ 𝒮, w 𝒮) / ∑ U ∈ F₀, W U := by
    have h : ∑ 𝒮 ∈ F, (if T ⊆ 𝒮 then w 𝒮 else 0) =
        ∑ U ∈ F₀, (if T ⊆ stdGroups g U then w (stdGroups g U) else 0) :=
      hsum fun 𝒮 ↦ if T ⊆ 𝒮 then w 𝒮 else 0
    rw [Finset.sum_filter, h]
    unfold chance avg
    refine congrArg (fun t : ℝ ↦ t / ∑ U ∈ F₀, W U) (Finset.sum_congr rfl fun U hU ↦ ?_)
    by_cases hT : T ⊆ stdGroups g U
    · exact ((congrArg (fun t : ℝ ↦ W U * t) (ite_eq_left hT)).trans (mul_one _)).trans
        ((hw U hU).symm.trans (ite_eq_left hT).symm)
    · exact ((congrArg (fun t : ℝ ↦ W U * t) (ite_eq_right hT)).trans (mul_zero _)).trans
        (ite_eq_right hT).symm
  rw [hZ] at key
  rw [hA]
  exact div_le_of_le_mul₀ (Finset.sum_nonneg fun U _ ↦ (hW₀ U).le)
    (Finset.prod_nonneg fun G _ ↦ (Real.exp_pos _).le) key

end ColdIsing.Stepped

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoSum

/-!
# Exchanges of one cluster

If two cladograms differ in one cluster, then this cluster is `a ∪ b` in the first one and `a ∪ c` in
the second one, where `a`, `b`, `c` and `a ∪ b ∪ c` are clusters of both (`exists_switch`). From this
follows how the branches at the path to a leaf change, a bound for the squared changes of `len`
(`sum_exchange_le`), and that exchanges connect all cladograms (`eq_of_exchange_invariant`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [DecidableEq α]

/-- `T'` arises from `T` when the cluster `a ∪ b` is replaced by `a ∪ c`. -/
structure Switch (T T' : Finset (Finset α)) (a b c : Finset α) : Prop where
  na : a.Nonempty
  nb : b.Nonempty
  nc : c.Nonempty
  dab : Disjoint a b
  dac : Disjoint a c
  dbc : Disjoint b c
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hP : a ∪ b ∪ c ∈ T
  hD : a ∪ b ∈ T
  hD' : a ∪ b ∉ T'
  hN : a ∪ c ∈ T'
  hN' : a ∪ c ∉ T
  same : ∀ C, C ≠ a ∪ b → C ≠ a ∪ c → (C ∈ T ↔ C ∈ T')
  ne : ∀ C ∈ T, C.Nonempty
  cov : ∀ C ∈ T, C ⊆ a ∨ C ⊆ b ∨ C ⊆ c ∨ C = a ∪ b ∨ a ∪ b ∪ c ⊆ C ∨ Disjoint C (a ∪ b ∪ c)

omit [DecidableEq α] in
/-- A nonempty set is not contained in a set that is disjoint from it. -/
theorem not_sub {a b : Finset α} (ha : a.Nonempty) (h : Disjoint a b) : ¬a ⊆ b := fun h' => by
  obtain ⟨y, hy⟩ := ha
  exact disjoint_left.1 h hy (h' hy)

namespace Switch

variable {T T' : Finset (Finset α)} {a b c : Finset α} {x : α}

theorem symm (h : Switch T T' a b c) : Switch T' T a c b where
  na := h.na
  nb := h.nc
  nc := h.nb
  dab := h.dac
  dac := h.dab
  dbc := h.dbc.symm
  ha := (h.same a (fun e => not_sub h.nb h.dab.symm (subset_union_right.trans e.symm.subset))
    (fun e => not_sub h.nc h.dac.symm (subset_union_right.trans e.symm.subset))).1 h.ha
  hb := (h.same c (fun e => not_sub h.na h.dac (subset_union_left.trans e.symm.subset))
    (fun e => not_sub h.na h.dac (subset_union_left.trans e.symm.subset))).1 h.hc
  hc := (h.same b (fun e => not_sub h.na h.dab (subset_union_left.trans e.symm.subset))
    (fun e => not_sub h.na h.dab (subset_union_left.trans e.symm.subset))).1 h.hb
  hP := by
    rw [union_right_comm]
    refine (h.same _ (fun e => ?_) (fun e => ?_)).1 h.hP
    · exact not_sub h.nc (disjoint_union_right.2 ⟨h.dac.symm, h.dbc.symm⟩)
        (subset_union_right.trans e.subset)
    · exact not_sub h.nb (disjoint_union_right.2 ⟨h.dab.symm, h.dbc⟩)
        ((subset_union_right.trans subset_union_left).trans e.subset)
  hD := h.hN
  hD' := h.hN'
  hN := h.hD
  hN' := h.hD'
  same C h1 h2 := (h.same C h2 h1).symm
  ne C hC := by
    by_cases e : C = a ∪ c
    · rw [e]
      exact h.na.mono subset_union_left
    · exact h.ne C ((h.same C (fun e' => h.hD' (e' ▸ hC)) e).2 hC)
  cov C hC := by
    rw [union_right_comm]
    by_cases e : C = a ∪ c
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · have e' : C ≠ a ∪ b := fun e' => h.hD' (e' ▸ hC)
      rcases h.cov C ((h.same C e' e).2 hC) with h1 | h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl h1)
      · exact absurd h1 e'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))

/-- If `x` lies in `a`, or outside of the place of the exchange, no branch at the path is lost. -/
theorem side_subset (h : Switch T T' a b c) (hx : x ∈ a ∨ x ∉ a ∪ b ∪ c) :
    side x T ⊆ side x T' := by
  intro A hA
  obtain ⟨hAT, hxA, hmax⟩ := mem_side.1 hA
  have hAD : A ≠ a ∪ b := by
    intro e
    rcases hx with hx | hx
    · exact hxA (e ▸ mem_union_left b hx)
    · refine hx (hmax _ h.hP ?_)
      rw [e]
      refine subset_union_left.ssubset_of_ne fun e' => ?_
      exact not_sub h.nc (disjoint_union_right.2 ⟨h.dac.symm, h.dbc.symm⟩)
        (subset_union_right.trans e'.symm.subset)
  have hAN : A ≠ a ∪ c := fun e => h.hN' (e ▸ hAT)
  refine mem_side.2 ⟨(h.same A hAD hAN).1 hAT, hxA, fun C hC hAC => ?_⟩
  by_cases e : C = a ∪ c
  · rcases hx with hx | hx
    · rw [e]
      exact mem_union_left c hx
    · refine absurd (hmax _ h.hP ?_) hx
      rw [e] at hAC
      exact hAC.trans_subset (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right)
  · exact hmax C ((h.same C (fun e' => h.hD' (e' ▸ hC)) e).2 hC) hAC

theorem side_eq (h : Switch T T' a b c) (hx : x ∈ a ∨ x ∉ a ∪ b ∪ c) : side x T = side x T' := by
  refine Subset.antisymm (h.side_subset hx) (h.symm.side_subset ?_)
  rwa [union_right_comm]

theorem mem_side_new (h : Switch T T' a b c) (hx : x ∈ b) : a ∪ c ∈ side x T' := by
  have hxa : x ∉ a := disjoint_right.1 h.dab hx
  have hxc : x ∉ c := disjoint_left.1 h.dbc hx
  refine mem_side.2 ⟨h.hN, fun hx' => (mem_union.1 hx').elim hxa hxc, fun C hC hAC => ?_⟩
  have hs := hAC.subset
  rcases h.symm.cov C hC with h1 | h1 | h1 | h1 | h1 | h1
  · exact absurd ((subset_union_right.trans hs).trans h1) (not_sub h.nc h.dac.symm)
  · exact absurd ((subset_union_left.trans hs).trans h1) (not_sub h.na h.dac)
  · exact absurd ((subset_union_left.trans hs).trans h1) (not_sub h.na h.dab)
  · exact absurd h1.symm hAC.ne
  · exact h1 (mem_union_right _ hx)
  · exact absurd (subset_union_left.trans subset_union_left)
      (not_sub h.na (h1.mono_left (subset_union_left.trans hs)))

/-- If `x` lies in `b`, the branches `a` and `c` become one branch. -/
theorem side_b (h : Switch T T' a b c) (hx : x ∈ b) :
    side x T = insert a (insert c ((side x T').erase (a ∪ c))) := by
  have hxa : x ∉ a := disjoint_right.1 h.dab hx
  have hxc : x ∉ c := disjoint_left.1 h.dbc hx
  have haP : a ⊆ a ∪ b ∪ c := subset_union_left.trans subset_union_left
  ext A
  rw [mem_insert, mem_insert, mem_erase, mem_side, mem_side]
  constructor
  · rintro ⟨hAT, hxA, hmax⟩
    by_cases ea : A = a
    · exact Or.inl ea
    by_cases ec : A = c
    · exact Or.inr (Or.inl ec)
    have hAN : A ≠ a ∪ c := fun e => h.hN' (e ▸ hAT)
    have hAD : A ≠ a ∪ b := fun e => hxA (e ▸ mem_union_right a hx)
    refine Or.inr (Or.inr ⟨hAN, (h.same A hAD hAN).1 hAT, hxA, fun C hC hAC => ?_⟩)
    by_cases e : C = a ∪ c
    · exfalso
      rw [e] at hAC
      have nA := h.ne A hAT
      rcases h.cov A hAT with h1 | h1 | h1 | h1 | h1 | h1
      · exact hxa (hmax a h.ha (h1.ssubset_of_ne ea))
      · obtain ⟨y, hy⟩ := nA
        rcases mem_union.1 (hAC.subset hy) with h2 | h2
        · exact disjoint_left.1 h.dab h2 (h1 hy)
        · exact disjoint_left.1 h.dbc (h1 hy) h2
      · exact hxc (hmax c h.hc (h1.ssubset_of_ne ec))
      · exact hAD h1
      · exact not_sub h.nb (disjoint_union_right.2 ⟨h.dab.symm, h.dbc⟩)
          (((subset_union_right.trans subset_union_left).trans h1).trans hAC.subset)
      · exact not_sub nA h1 (hAC.subset.trans (union_subset haP subset_union_right))
    · exact hmax C ((h.same C (fun e' => h.hD' (e' ▸ hC)) e).2 hC) hAC
  · rintro (e | e | ⟨hAN, hAT, hxA, hmax⟩)
    · rw [e]
      refine ⟨h.ha, hxa, fun C hC hAC => ?_⟩
      have hs := hAC.subset
      rcases h.cov C hC with h1 | h1 | h1 | h1 | h1 | h1
      · exact absurd (Subset.antisymm hs h1) hAC.ne
      · exact absurd (hs.trans h1) (not_sub h.na h.dab)
      · exact absurd (hs.trans h1) (not_sub h.na h.dac)
      · rw [h1]
        exact mem_union_right a hx
      · exact h1 (mem_union_left c (mem_union_right a hx))
      · exact absurd haP (not_sub h.na (h1.mono_left hs))
    · rw [e]
      refine ⟨h.hc, hxc, fun C hC hAC => ?_⟩
      have hs := hAC.subset
      rcases h.cov C hC with h1 | h1 | h1 | h1 | h1 | h1
      · exact absurd (hs.trans h1) (not_sub h.nc h.dac.symm)
      · exact absurd (hs.trans h1) (not_sub h.nc h.dbc.symm)
      · exact absurd (Subset.antisymm hs h1) hAC.ne
      · rw [h1]
        exact mem_union_right a hx
      · exact h1 (mem_union_left c (mem_union_right a hx))
      · exact absurd subset_union_right (not_sub h.nc (h1.mono_left hs))
    · have hAD : A ≠ a ∪ b := fun e => h.hD' (e ▸ hAT)
      refine ⟨(h.same A hAD hAN).2 hAT, hxA, fun C hC hAC => ?_⟩
      by_cases e : C = a ∪ b
      · rw [e]
        exact mem_union_right a hx
      · exact hmax C ((h.same C e fun e' => h.hN' (e' ▸ hC)).1 hC) hAC

/-- A sum over the branches, when `a` and `c` become one branch. -/
theorem sum_side_b {M : Type*} [AddCommMonoid M] (h : Switch T T' a b c) (hx : x ∈ b)
    (F : Finset α → M) :
    ∑ A ∈ side x T, F A + F (a ∪ c) = F a + (F c + ∑ A ∈ side x T', F A) := by
  have hxa : x ∉ a := disjoint_right.1 h.dab hx
  have hxc : x ∉ c := disjoint_left.1 h.dbc hx
  have hxN : x ∉ a ∪ c := fun hx' => (mem_union.1 hx').elim hxa hxc
  have h1 : c ∉ (side x T').erase (a ∪ c) := by
    intro h2
    refine hxN ((mem_side.1 (mem_erase.1 h2).2).2.2 _ h.hN ?_)
    refine subset_union_right.ssubset_of_ne fun e => ?_
    exact not_sub h.na h.dac (subset_union_left.trans e.symm.subset)
  have h2 : a ∉ insert c ((side x T').erase (a ∪ c)) := by
    intro h3
    rcases mem_insert.1 h3 with e | h3
    · exact not_sub h.na h.dac e.subset
    · refine hxN ((mem_side.1 (mem_erase.1 h3).2).2.2 _ h.hN ?_)
      refine subset_union_left.ssubset_of_ne fun e => ?_
      exact not_sub h.nc h.dac.symm (subset_union_right.trans e.symm.subset)
  rw [h.side_b hx, sum_insert h2, sum_insert h1, add_assoc, add_assoc,
    sum_erase_add _ _ (h.mem_side_new hx)]

theorem card_side_b (h : Switch T T' a b c) (hx : x ∈ b) :
    (side x T).card = (side x T').card + 1 := by
  have h1 : ∑ _A ∈ side x T, 1 + 1 = 1 + (1 + ∑ _A ∈ side x T', 1) :=
    h.sum_side_b hx fun _ => (1 : ℕ)
  rw [← card_eq_sum_ones, ← card_eq_sum_ones] at h1
  omega

theorem len_side_b (h : Switch T T' a b c) (hx : x ∈ b) :
    len x T - len x T' = √(a.card : ℝ) + √(c.card : ℝ) - √((a ∪ c).card : ℝ) := by
  have h1 : ∑ A ∈ side x T, √(A.card : ℝ) + √((a ∪ c).card : ℝ) =
      √(a.card : ℝ) + (√(c.card : ℝ) + ∑ A ∈ side x T', √(A.card : ℝ)) :=
    h.sum_side_b hx fun A => √(A.card : ℝ)
  rw [len, len]
  linarith

/-- The exchange is determined by `T`, by the cluster that goes, and by the half that stays. -/
theorem inj {T₁ T₂ : Finset (Finset α)} {b₁ b₂ c₁ c₂ : Finset α} (h₁ : Switch T T₁ a b₁ c₁)
    (h₂ : Switch T T₂ a b₂ c₂) (e : a ∪ b₁ = a ∪ b₂) : T₁ = T₂ := by
  have key : ∀ {T₁ T₂ : Finset (Finset α)} {b₁ b₂ c₁ c₂ : Finset α}, Switch T T₁ a b₁ c₁ →
      Switch T T₂ a b₂ c₂ → a ∪ b₁ = a ∪ b₂ → c₂ ⊆ c₁ := by
    intro T₁ T₂ b₁ b₂ c₁ c₂ h₁ h₂ e
    have haP : a ⊆ a ∪ b₁ ∪ c₁ := subset_union_left.trans subset_union_left
    have hsub : a ∪ b₂ ∪ c₂ ⊆ a ∪ b₁ ∪ c₁ := by
      rcases h₂.cov _ h₁.hP with h3 | h3 | h3 | h3 | h3 | h3
      · exact absurd ((subset_union_right.trans subset_union_left).trans h3)
          (not_sub h₁.nb h₁.dab.symm)
      · exact absurd (haP.trans h3) (not_sub h₂.na h₂.dab)
      · exact absurd (haP.trans h3) (not_sub h₂.na h₂.dac)
      · rw [← e] at h3
        exact absurd (subset_union_right.trans h3.subset)
          (not_sub h₁.nc (disjoint_union_right.2 ⟨h₁.dac.symm, h₁.dbc.symm⟩))
      · exact h3
      · exact absurd (subset_union_left.trans subset_union_left)
          (not_sub h₂.na (h3.mono_left haP))
    intro y hy
    rcases mem_union.1 (hsub (mem_union_right _ hy)) with h3 | h3
    · rw [e] at h3
      rcases mem_union.1 h3 with h4 | h4
      · exact absurd hy (disjoint_left.1 h₂.dac h4)
      · exact absurd hy (disjoint_left.1 h₂.dbc h4)
    · exact h3
  have hc : c₁ = c₂ := Subset.antisymm (key h₂ h₁ e.symm) (key h₁ h₂ e)
  ext C
  by_cases e1 : C = a ∪ b₁
  · rw [e1]
    refine ⟨fun h => absurd h h₁.hD', fun h => ?_⟩
    rw [e] at h
    exact absurd h h₂.hD'
  · by_cases e2 : C = a ∪ c₁
    · rw [e2]
      refine ⟨fun _ => ?_, fun _ => h₁.hN⟩
      rw [hc]
      exact h₂.hN
    · exact (h₁.same C e1 e2).symm.trans (h₂.same C (e ▸ e1) (hc ▸ e2))

theorem mem_halves_left (h : Switch T T' a b c) : a ∈ halves (a ∪ b) T := by
  refine mem_halves.2 ⟨h.ha, subset_union_left.ssubset_of_ne fun e => ?_, fun C hC haC hCD => ?_⟩
  · exact not_sub h.nb h.dab.symm (subset_union_right.trans e.symm.subset)
  · have hs := haC.subset
    rcases h.cov C hC with h1 | h1 | h1 | h1 | h1 | h1
    · exact haC.ne (Subset.antisymm hs h1)
    · exact not_sub h.na h.dab (hs.trans h1)
    · exact not_sub h.na h.dac (hs.trans h1)
    · exact hCD.ne h1
    · exact not_sub h.nc (disjoint_union_right.2 ⟨h.dac.symm, h.dbc.symm⟩)
        ((subset_union_right.trans h1).trans hCD.subset)
    · exact not_sub h.na (h1.mono_left hs) (subset_union_left.trans subset_union_left)

theorem cut_left (h : Switch T T' a b c) :
    cut (a ∪ b) a = (√(a.card : ℝ) + √(b.card : ℝ) - √((a ∪ b).card : ℝ)) ^ 2 := by
  rw [cut, union_sdiff_cancel_left h.dab]

end Switch

section Exists

/-- Two families differ in one member on each side. -/
def Exch (T T' : Finset (Finset α)) : Prop := (T \ T').card = 1 ∧ (T' \ T).card = 1

theorem Exch.symm {T T' : Finset (Finset α)} (h : Exch T T') : Exch T' T := ⟨h.2, h.1⟩

/-- **Every exchange replaces some `a ∪ b` by `a ∪ c`.** -/
theorem exists_switch {S : Finset α} {T T' : Finset (Finset α)} (hT : IsCladogram S T)
    (hT' : IsCladogram S T') (h : Exch T T') : ∃ a b c, Switch T T' a b c := by
  obtain ⟨D, hDe⟩ := card_eq_one.1 h.1
  obtain ⟨N, hNe⟩ := card_eq_one.1 h.2
  have hD0 : D ∈ T \ T' := by
    rw [hDe]
    exact mem_singleton_self D
  have hN0 : N ∈ T' \ T := by
    rw [hNe]
    exact mem_singleton_self N
  obtain ⟨hD, hD'⟩ := mem_sdiff.1 hD0
  obtain ⟨hN, hN'⟩ := mem_sdiff.1 hN0
  have toT' : ∀ C ∈ T, C ≠ D → C ∈ T' := by
    intro C hC hne
    by_contra hcon
    have h1 := mem_sdiff.2 ⟨hC, hcon⟩
    rw [hDe] at h1
    exact hne (mem_singleton.1 h1)
  have toT : ∀ C ∈ T', C ≠ N → C ∈ T := by
    intro C hC hne
    by_contra hcon
    have h1 := mem_sdiff.2 ⟨hC, hcon⟩
    rw [hNe] at h1
    exact hne (mem_singleton.1 h1)
  have nD := hT.nonempty D hD
  have nN := hT'.nonempty N hN
  have hDS := hT.subset D hD
  obtain ⟨y, hy⟩ := nD
  have nS : S.Nonempty := ⟨y, hDS hy⟩
  have hSD : S ≠ D := fun e => hD' (e ▸ hT'.self_mem nS)
  have hDy : D ≠ {y} := fun e => hD' (e ▸ hT'.singleton_mem (hDS hy))
  -- the two halves of `D`
  have cD := hT.isCladogram_low hD
  obtain ⟨E, hyE, hE, hE'⟩ := cD.exists_split hy hDy
  have hET := (mem_low.1 hE).1
  have hED := (mem_low.1 hE).2
  have hFT := (mem_low.1 hE').1
  have nE := hT.nonempty E hET
  have nF := hT.nonempty _ hFT
  have dEF : Disjoint E (D \ E) := disjoint_sdiff
  have hEF : E ∪ D \ E = D := union_sdiff_of_subset hED
  have hED' : E ≠ D := fun e => hyE (e.symm ▸ hy)
  have hFD' : D \ E ≠ D := fun e =>
    not_subset_both nE Subset.rfl (hED.trans e.symm.subset)
  have hsplit : ∀ C ∈ T, C ⊆ D → C = D ∨ C ⊆ E ∨ C ⊆ D \ E := fun C hC hCD =>
    cD.cases_of_split hE hE' (mem_low.2 ⟨hC, hCD⟩)
  -- the cluster `P` above `D`
  obtain ⟨P, hPm, hmin⟩ := exists_min_image (T.filter fun C => D ⊂ C) card
    ⟨S, mem_filter.2 ⟨hT.self_mem nS, hDS.ssubset_of_ne hSD.symm⟩⟩
  obtain ⟨hPT, hDP⟩ := mem_filter.1 hPm
  have cP := hT.isCladogram_low hPT
  have hyP : y ∈ P := hDP.subset hy
  have hPy : P ≠ {y} := by
    intro e
    refine hDP.ne (Subset.antisymm hDP.subset ?_)
    rw [e]
    exact singleton_subset_iff.2 hy
  obtain ⟨s, hys, hs, hs'⟩ := cP.exists_split hyP hPy
  have hsT := (mem_low.1 hs).1
  have hsP := (mem_low.1 hs).2
  have ns := hT.nonempty s hsT
  have hDs : D = P \ s := by
    have h1 : D ⊆ P \ s := by
      rcases cP.cases_of_split hs hs' (mem_low.2 ⟨hD, hDP.subset⟩) with h1 | h1 | h1
      · exact absurd h1 hDP.ne
      · exact absurd (h1 hy) hys
      · exact h1
    by_contra hne
    have h2 := hmin _ (mem_filter.2 ⟨(mem_low.1 hs').1, h1.ssubset_of_ne hne⟩)
    have h3 : (P \ s).card < P.card := card_lt_card (sdiff_subset.ssubset_of_ne fun e =>
      not_subset_both ns Subset.rfl (hsP.trans e.symm.subset))
    omega
  have dDs : Disjoint D s := by
    rw [hDs]
    exact sdiff_disjoint
  have hDsP : D ∪ s = P := by
    rw [hDs]
    exact sdiff_union_of_subset hsP
  have hcov : ∀ C ∈ T, C ⊆ E ∨ C ⊆ D \ E ∨ C ⊆ s ∨ C = D ∨ P ⊆ C ∨ Disjoint C P := by
    intro C hC
    rcases hT.nested C hC D hD with h1 | h1 | h1
    · rcases hsplit C hC h1 with h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · by_cases e : C = D
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · have h2 := hmin C (mem_filter.2 ⟨hC, h1.ssubset_of_ne (Ne.symm e)⟩)
        rcases hT.nested C hC P hPT with h3 | h3 | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_subset_of_card_le h3 h2).symm.subset))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        · exact absurd hyP (disjoint_left.1 h3 (h1 hy))
    · rcases hT.nested C hC P hPT with h3 | h3 | h3
      · refine Or.inr (Or.inr (Or.inl fun z hz => ?_))
        have h4 := h3 hz
        rw [← hDsP] at h4
        exact (mem_union.1 h4).resolve_left (disjoint_left.1 h1 hz)
      · exact absurd hy (disjoint_left.1 h1 (h3 hyP))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
  -- the new cluster
  have hND : ¬Nested N D := by
    intro hn
    refine hN' (hT.maximal N (hT'.subset N hN) nN fun B hB => ?_)
    by_cases e : B = D
    · rw [e]
      exact hn
    · exact hT'.nested N hN B (toT' B hB e)
  have hNP : N ⊆ P := by
    rcases hT'.nested N hN P (toT' P hPT hDP.ne.symm) with h1 | h1 | h1
    · exact h1
    · exact (hND (Or.inr (Or.inl (hDP.subset.trans h1)))).elim
    · exact (hND (Or.inr (Or.inr (h1.mono_right hDP.subset)))).elim
  have hsN : s ⊆ N := by
    rcases hT'.nested N hN s (toT' s hsT fun e => hys (e.symm ▸ hy)) with h1 | h1 | h1
    · exact (hND (Or.inr (Or.inr (dDs.symm.mono_left h1)))).elim
    · exact h1
    · refine (hND (Or.inl fun z hz => ?_)).elim
      rw [hDs]
      exact mem_sdiff.2 ⟨hNP hz, disjoint_left.1 h1 hz⟩
  have build : ∀ a b : Finset α, a ∪ b = D → Disjoint a b → a ∈ T → b ∈ T → a.Nonempty →
      b.Nonempty → (∀ C ∈ T, C ⊆ a ∨ C ⊆ b ∨ C ⊆ s ∨ C = D ∨ P ⊆ C ∨ Disjoint C P) →
      a ⊆ N → Disjoint N b → Switch T T' a b s := by
    intro a b hab dab ha hb na nb hc h1 h2
    have haD : a ⊆ D := subset_union_left.trans hab.subset
    have hbD : b ⊆ D := subset_union_right.trans hab.subset
    have hNe' : a ∪ s = N := by
      refine Subset.antisymm (union_subset h1 hsN) fun z hz => ?_
      have h3 := hNP hz
      rw [← hDsP, ← hab] at h3
      rcases mem_union.1 h3 with h4 | h4
      · exact mem_union_left _ ((mem_union.1 h4).resolve_right (disjoint_left.1 h2 hz))
      · exact mem_union_right _ h4
    exact
      { na := na
        nb := nb
        nc := ns
        dab := dab
        dac := dDs.mono_left haD
        dbc := dDs.mono_left hbD
        ha := ha
        hb := hb
        hc := hsT
        hP := by rwa [hab, hDsP]
        hD := by rwa [hab]
        hD' := by rwa [hab]
        hN := by rwa [hNe']
        hN' := by rwa [hNe']
        same := fun C e1 e2 => by
          rw [hab] at e1
          rw [hNe'] at e2
          exact ⟨fun hC => toT' C hC e1, fun hC => toT C hC e2⟩
        ne := hT.nonempty
        cov := by rwa [hab, hDsP] }
  have hEN : E ⊆ N ∨ Disjoint N E := by
    rcases hT'.nested N hN E (toT' E hET hED') with h1 | h1 | h1
    · exact (hND (Or.inl (h1.trans hED))).elim
    · exact Or.inl h1
    · exact Or.inr h1
  have hFN : D \ E ⊆ N ∨ Disjoint N (D \ E) := by
    rcases hT'.nested N hN _ (toT' _ hFT hFD') with h1 | h1 | h1
    · exact (hND (Or.inl (h1.trans sdiff_subset))).elim
    · exact Or.inl h1
    · exact Or.inr h1
  rcases hEN with h1 | h1
  · rcases hFN with h2 | h2
    · refine (hND (Or.inr (Or.inl ?_))).elim
      rw [← hEF]
      exact union_subset h1 h2
    · exact ⟨E, D \ E, s, build E (D \ E) hEF dEF hET hFT nE nF hcov h1 h2⟩
  · rcases hFN with h2 | h2
    · refine ⟨D \ E, E, s, build (D \ E) E (by rw [union_comm, hEF]) dEF.symm hFT hET nF nE
        (fun C hC => ?_) h2 h1⟩
      rcases hcov C hC with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3
      · exact Or.inr (Or.inr h3)
    · refine (hND (Or.inr (Or.inr ?_))).elim
      rw [← hEF]
      exact disjoint_union_right.2 ⟨h1, h2⟩

end Exists

section Energy

open Classical in
/-- The cladograms that arise from `T` by one exchange. -/
noncomputable def exchanges (S : Finset α) (T : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (clads S).filter fun T' => Exch T T'

theorem mem_exchanges {S : Finset α} {T T' : Finset (Finset α)} :
    T' ∈ exchanges S T ↔ IsCladogram S T' ∧ Exch T T' := by
  classical
  rw [exchanges, mem_filter, mem_clads]

/-- The exchanges that give one more branch at the path to `x`. -/
theorem sum_longer_le {S : Finset α} (x : α) {T : Finset (Finset α)} (hT : IsCladogram S T) :
    ∑ T' ∈ exchanges S T,
        (if (side x T).card < (side x T').card then (len x T - len x T') ^ 2 else 0) ≤
      ∑ D ∈ side x T, cuts D T := by
  classical
  rw [← sum_filter]
  have h1 : ∀ T' ∈ (exchanges S T).filter fun T' => (side x T).card < (side x T').card,
      ∃ a b c, Switch T T' a b c ∧ x ∈ c := by
    intro T' hT'
    obtain ⟨h2, h3⟩ := mem_filter.1 hT'
    obtain ⟨h4, h5⟩ := mem_exchanges.1 h2
    obtain ⟨a, b, c, h6⟩ := exists_switch hT h4 h5
    refine ⟨a, b, c, h6, ?_⟩
    by_contra hxc
    by_cases hxb : x ∈ b
    · have h7 := h6.card_side_b hxb
      omega
    · have h7 : side x T = side x T' := by
        refine h6.side_eq ?_
        by_cases hxa : x ∈ a
        · exact Or.inl hxa
        · refine Or.inr fun hx => ?_
          rcases mem_union.1 hx with hx | hx
          · exact (mem_union.1 hx).elim hxa hxb
          · exact hxc hx
      rw [h7] at h3
      exact lt_irrefl _ h3
  choose! a b c h using h1
  have e1 : ∀ T' ∈ (exchanges S T).filter fun T' => (side x T).card < (side x T').card,
      (len x T - len x T') ^ 2 = cut (a T' ∪ b T') (a T') := by
    intro T' hT'
    obtain ⟨h2, h3⟩ := h T' hT'
    have h4 := h2.symm.len_side_b h3
    rw [h2.cut_left, ← h4]
    ring
  have inj : Set.InjOn (fun T' => (⟨a T' ∪ b T', a T'⟩ : (_ : Finset α) × Finset α))
      ((exchanges S T).filter fun T' => (side x T).card < (side x T').card) := by
    intro T₁ h₁ T₂ h₂ he
    have e2 := congrArg Sigma.fst he
    have e3 := congrArg (fun p : (_ : Finset α) × Finset α => p.2) he
    dsimp only at e2 e3
    have s₁ := (h T₁ (mem_coe.1 h₁)).1
    have s₂ := (h T₂ (mem_coe.1 h₂)).1
    rw [e3] at s₁ e2
    exact s₁.inj s₂ e2
  have e4 : ∑ D ∈ side x T, cuts D T =
      ∑ p ∈ (side x T).sigma fun D => halves D T, cut p.1 p.2 := by
    rw [sum_sigma]
    rfl
  have e5 : ∑ p ∈ ((exchanges S T).filter fun T' => (side x T).card < (side x T').card).image
        (fun T' => (⟨a T' ∪ b T', a T'⟩ : (_ : Finset α) × Finset α)), cut p.1 p.2 =
      ∑ T' ∈ (exchanges S T).filter fun T' => (side x T).card < (side x T').card,
        cut (a T' ∪ b T') (a T') := sum_image inj
  rw [sum_congr rfl e1, e4, ← e5]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => cut_nonneg _ _
  intro p hp
  obtain ⟨T', hT', rfl⟩ := mem_image.1 hp
  obtain ⟨h2, h3⟩ := h T' hT'
  exact mem_sigma.2 ⟨h2.symm.mem_side_new h3, h2.mem_halves_left⟩

/-- **The energy of `len x`.** -/
theorem sum_exchange_le (S : Finset α) (x : α) :
    ∑ T ∈ clads S, ∑ T' ∈ exchanges S T, (len x T - len x T') ^ 2 ≤
      2 * ∑ T ∈ clads S, ∑ D ∈ side x T, cuts D T := by
  have h1 : ∀ T ∈ clads S, ∀ T' ∈ exchanges S T, (len x T - len x T') ^ 2 =
      (if (side x T).card < (side x T').card then (len x T - len x T') ^ 2 else 0) +
        (if (side x T').card < (side x T).card then (len x T' - len x T) ^ 2 else 0) := by
    intro T hT T' hT'
    rcases lt_trichotomy (side x T).card (side x T').card with h2 | h2 | h2
    · rw [if_pos h2, if_neg (by omega), add_zero]
    · obtain ⟨h4, h5⟩ := mem_exchanges.1 hT'
      obtain ⟨a, b, c, h6⟩ := exists_switch (mem_clads.1 hT) h4 h5
      have h7 : side x T = side x T' := by
        refine h6.side_eq ?_
        by_cases hxa : x ∈ a
        · exact Or.inl hxa
        · refine Or.inr fun hx => ?_
          rcases mem_union.1 hx with hx | hx
          · rcases mem_union.1 hx with hx | hx
            · exact hxa hx
            · have := h6.card_side_b hx
              omega
          · have := h6.symm.card_side_b hx
            omega
      rw [if_neg (by omega), if_neg (by omega), len, len, h7, sub_self, add_zero, sq, mul_zero]
    · rw [if_neg (by omega), if_pos h2, zero_add]
      ring
  have h2 : ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
        (if (side x T').card < (side x T).card then (len x T' - len x T) ^ 2 else 0) =
      ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
        (if (side x T).card < (side x T').card then (len x T - len x T') ^ 2 else 0) := by
    refine sum_comm' fun T T' => ?_
    rw [mem_exchanges, mem_exchanges, mem_clads, mem_clads]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩
  have h3 : ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
        (if (side x T).card < (side x T').card then (len x T - len x T') ^ 2 else 0) ≤
      ∑ T ∈ clads S, ∑ D ∈ side x T, cuts D T :=
    sum_le_sum fun T hT => sum_longer_le x (mem_clads.1 hT)
  rw [sum_congr rfl fun T hT => sum_congr rfl fun T' hT' => h1 T hT T' hT']
  simp only [sum_add_distrib]
  rw [h2]
  linarith

end Energy

section Connected

variable {S A : Finset α}

theorem clads_nonempty (hA : A.Nonempty) : (clads A).Nonempty := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hA).ne'
  have h1 := card_clads (i := i) hi
  have h2 : 0 < cnt i := by
    have hf : (0 : ℝ) < ((i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (i + 1)
    rw [cnt]
    exact div_pos (mul_pos hf (catalan_pos i)) (by positivity)
  rw [← h1] at h2
  exact card_pos.1 (by exact_mod_cast h2)

theorem sdiff_erase_eq {x : α} (hx : x ∈ S) : S \ S.erase x = {x} := by
  ext z
  rw [mem_sdiff, mem_erase, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h3, h1⟩
  · intro h
    rw [h]
    exact ⟨hx, fun h' => h'.1 rfl⟩

/-- An exchange in the first half is an exchange. -/
theorem exch_left {T₁ T₁' T₂ : Finset (Finset α)} (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₁' : IsCladogram A T₁') (h₂ : IsCladogram (S \ A) T₂)
    (h : Exch T₁ T₁') : Exch (insert S (T₁ ∪ T₂)) (insert S (T₁' ∪ T₂)) := by
  have key : ∀ {U U' : Finset (Finset α)}, IsCladogram A U →
      insert S (U ∪ T₂) \ insert S (U' ∪ T₂) = U \ U' := by
    intro U U' hU
    ext C
    rw [mem_sdiff, mem_sdiff, mem_insert, mem_insert, mem_union, mem_union]
    constructor
    · rintro ⟨h3 | h3 | h3, h4⟩
      · exact absurd (Or.inl h3) h4
      · exact ⟨h3, fun h5 => h4 (Or.inr (Or.inl h5))⟩
      · exact absurd (Or.inr (Or.inr h3)) h4
    · rintro ⟨h3, h4⟩
      refine ⟨Or.inr (Or.inl h3), ?_⟩
      rintro (h5 | h5 | h5)
      · obtain ⟨y, hy⟩ := n₂
        have h6 := hU.subset C h3
        rw [h5] at h6
        exact (mem_sdiff.1 hy).2 (h6 (mem_sdiff.1 hy).1)
      · exact h4 h5
      · exact not_subset_both (hU.nonempty C h3) (hU.subset C h3) (h₂.subset C h5)
  exact ⟨by rw [key h₁]; exact h.1, by rw [key h₁']; exact h.2⟩

/-- An exchange in the second half is an exchange. -/
theorem exch_right {T₁ T₂ T₂' : Finset (Finset α)} (hA : A ⊆ S) (n₁ : A.Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) (h₂' : IsCladogram (S \ A) T₂')
    (h : Exch T₂ T₂') : Exch (insert S (T₁ ∪ T₂)) (insert S (T₁ ∪ T₂')) := by
  have h3 := exch_left (S := S) (A := S \ A) (T₂ := T₁)
    (by rwa [Finset.sdiff_sdiff_eq_self hA]) h₂ h₂' (by rwa [Finset.sdiff_sdiff_eq_self hA]) h
  rwa [union_comm T₂, union_comm T₂'] at h3

/-- Two families that differ only in one member, `a` against `b`, are an exchange. -/
theorem exch_regraft {S a b d : Finset α} {L U : Finset (Finset α)} (g1 : a ≠ S) (g2 : b ≠ S)
    (g3 : a ≠ b) (g4 : a ∉ L) (g5 : a ∉ U) (g6 : a ≠ d) (g7 : b ∉ L) (g8 : b ∉ U) (g9 : b ≠ d) :
    Exch (insert S (L ∪ insert a (U ∪ {d}))) (insert S (insert b (L ∪ U) ∪ {d})) := by
  have hA (C : Finset α) : C ∈ insert S (L ∪ insert a (U ∪ {d})) ↔
      C = S ∨ C ∈ L ∨ C = a ∨ C ∈ U ∨ C = d := by
    simp only [mem_insert, mem_union, mem_singleton]
  have hB (C : Finset α) : C ∈ insert S (insert b (L ∪ U) ∪ {d}) ↔
      C = S ∨ (C = b ∨ C ∈ L ∨ C ∈ U) ∨ C = d := by
    simp only [mem_insert, mem_union, mem_singleton]
  constructor
  · refine card_eq_one.2 ⟨a, ext fun C => ?_⟩
    rw [mem_sdiff, hA, hB, mem_singleton]
    constructor
    · rintro ⟨h | h | h | h | h, h2⟩
      · exact (h2 (Or.inl h)).elim
      · exact (h2 (Or.inr (Or.inl (Or.inr (Or.inl h))))).elim
      · exact h
      · exact (h2 (Or.inr (Or.inl (Or.inr (Or.inr h))))).elim
      · exact (h2 (Or.inr (Or.inr h))).elim
    · intro h
      rw [h]
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => h.elim g1 fun h => h.elim
        (fun h => h.elim g3 fun h => h.elim g4 g5) g6⟩
  · refine card_eq_one.2 ⟨b, ext fun C => ?_⟩
    rw [mem_sdiff, hB, hA, mem_singleton]
    constructor
    · rintro ⟨h | (h | h | h) | h, h2⟩
      · exact (h2 (Or.inl h)).elim
      · exact h
      · exact (h2 (Or.inr (Or.inl h))).elim
      · exact (h2 (Or.inr (Or.inr (Or.inr (Or.inl h))))).elim
      · exact (h2 (Or.inr (Or.inr (Or.inr (Or.inr h))))).elim
    · intro h
      rw [h]
      exact ⟨Or.inr (Or.inl (Or.inl rfl)), fun h => h.elim g2 fun h => h.elim g7
        fun h => h.elim g3.symm fun h => h.elim g8 g9⟩

/-- **Exchanges connect all cladograms:** a function that does not change under exchanges is
constant. -/
theorem eq_of_exchange_invariant (m : ℕ) : ∀ (S : Finset α), S.card = m + 1 →
    ∀ G : Finset (Finset α) → ℝ,
      (∀ T T', IsCladogram S T → IsCladogram S T' → Exch T T' → G T = G T') →
      ∀ T T', IsCladogram S T → IsCladogram S T' → G T = G T' := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS G hG
  rcases m with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hS
    intro T T' hT hT'
    have h1 := mem_clads.2 hT
    have h2 := mem_clads.2 hT'
    rw [clads_singleton] at h1 h2
    rw [mem_singleton.1 h1, mem_singleton.1 h2]
  · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < S.card by omega)
    have hne : S ≠ {x} := by
      intro e
      rw [e, card_singleton] at hS
      omega
    -- the halves can be changed freely
    have free : ∀ (A : Finset α), A ∈ (S.erase x).powerset.erase ∅ →
        ∀ T₁ T₁' T₂ T₂', IsCladogram A T₁ → IsCladogram A T₁' → IsCladogram (S \ A) T₂ →
          IsCladogram (S \ A) T₂' → G (insert S (T₁ ∪ T₂)) = G (insert S (T₁' ∪ T₂')) := by
      intro A hA T₁ T₁' T₂ T₂' h₁ h₁' h₂ h₂'
      obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
      obtain ⟨c0, c1, c2⟩ := card_halves hx hS hA
      have n₂ : (S \ A).Nonempty := ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩
      have e1 := ih (A.card - 1) (by omega) A (by omega) (fun U => G (insert S (U ∪ T₂)))
        (fun U U' hU hU' hE => hG _ _ (isCladogram_join hAS hU h₂ n₁ n₂)
          (isCladogram_join hAS hU' h₂ n₁ n₂) (exch_left n₂ hU hU' h₂ hE)) T₁ T₁' h₁ h₁'
      have e2 := ih (m + 1 - A.card) (by omega) (S \ A) c2 (fun U => G (insert S (T₁' ∪ U)))
        (fun U U' hU hU' hE => hG _ _ (isCladogram_join hAS h₁' hU n₁ n₂)
          (isCladogram_join hAS h₁' hU' n₁ n₂) (exch_right hAS n₁ h₁' hU hU' hE)) T₂ T₂' h₂ h₂'
      exact e1.trans e2
    -- the tree in which `x` hangs directly at the root
    have hR : S.erase x ∈ (S.erase x).powerset.erase ∅ := by
      refine mem_parts.2 ⟨?_, erase_subset x S, fun h => (mem_erase.1 h).1 rfl⟩
      rw [← card_pos, card_erase_of_mem hx]
      omega
    have nR := (mem_parts.1 hR).1
    have hxR : S \ S.erase x = {x} := sdiff_erase_eq hx
    obtain ⟨W, hW⟩ := clads_nonempty nR
    have cx : IsCladogram ({x} : Finset α) {{x}} := by
      rw [← mem_clads, clads_singleton]
      exact mem_singleton_self _
    have base : ∀ T, IsCladogram S T → G T = G (insert S (W ∪ {{x}})) := by
      intro T hT
      obtain ⟨A, hxA, hA, hB⟩ := hT.exists_split hx hne
      have n₁ := hT.nonempty A hA
      have hAS := hT.subset A hA
      have hAP : A ∈ (S.erase x).powerset.erase ∅ := mem_parts.2 ⟨n₁, hAS, hxA⟩
      have cA := hT.isCladogram_low hA
      have cB := hT.isCladogram_low hB
      have hxB : x ∈ S \ A := mem_sdiff.2 ⟨hx, hxA⟩
      rw [← hT.join_low hA hB]
      by_cases hAR : A = S.erase x
      · subst hAR
        rw [hxR] at cB ⊢
        exact free _ hR _ _ _ _ cA (mem_clads.1 hW) (by rwa [hxR]) (by rwa [hxR])
      · -- `x` is not alone in its half; `A'` is the rest of this half
        have hsub : A ⊆ S.erase x := fun z hz =>
          mem_erase.2 ⟨fun e => hxA (e ▸ hz), hAS hz⟩
        have hA' : S.erase x \ A = (S \ A).erase x := by
          ext z
          simp only [mem_sdiff, mem_erase]
          tauto
        have nA' : (S.erase x \ A).Nonempty :=
          sdiff_nonempty.2 fun h => hAR (Subset.antisymm hsub h)
        obtain ⟨U, hU⟩ := clads_nonempty nA'
        have cU := mem_clads.1 hU
        have hBx : (S \ A) \ (S.erase x \ A) = {x} := by
          rw [hA']
          exact sdiff_erase_eq hxB
        have hA'B : S.erase x \ A ⊆ S \ A := sdiff_subset_sdiff (erase_subset x S) Subset.rfl
        have hxA' : x ∉ S.erase x \ A := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
        have cV : IsCladogram (S \ A) (insert (S \ A) (U ∪ {{x}})) :=
          isCladogram_join hA'B cU (by rwa [hBx]) nA' (by rw [hBx]; exact singleton_nonempty x)
        have cR : IsCladogram (S.erase x) (insert (S.erase x) (low A T ∪ U)) :=
          isCladogram_join hsub cA cU n₁ nA'
        have n₂ : (S \ A).Nonempty := ⟨x, hxB⟩
        have c1 := isCladogram_join hAS cA cV n₁ n₂
        have c2 : IsCladogram S (insert S (insert (S.erase x) (low A T ∪ U) ∪ {{x}})) :=
          isCladogram_join (erase_subset x S) cR (by rwa [hxR]) nR
            (by rw [hxR]; exact singleton_nonempty x)
        rw [free A hAP _ (low A T) _ (insert (S \ A) (U ∪ {{x}})) cA cA cB cV]
        have hE : Exch (insert S (low A T ∪ insert (S \ A) (U ∪ {{x}})))
            (insert S (insert (S.erase x) (low A T ∪ U) ∪ {{x}})) := by
          have g1 : S \ A ≠ S := fun e => not_subset_both n₁ Subset.rfl (hAS.trans e.symm.subset)
          have g2 : S.erase x ≠ S := fun e => (mem_erase.1 (e.symm ▸ hx : x ∈ S.erase x)).1 rfl
          have g3 : S \ A ≠ S.erase x := fun e => (mem_erase.1 (e ▸ hxB : x ∈ S.erase x)).1 rfl
          have g4 : S \ A ∉ low A T := fun h => hxA (cA.subset _ h hxB)
          have g5 : S \ A ∉ U := fun h => hxA' (cU.subset _ h hxB)
          have g6 : S \ A ≠ {x} := by
            intro e
            obtain ⟨z, hz⟩ := nA'
            have h1 := hA'B hz
            rw [e] at h1
            rw [mem_singleton.1 h1] at hz
            exact hxA' hz
          have g7 : S.erase x ∉ low A T := by
            intro h
            obtain ⟨z, hz⟩ := nA'
            exact (mem_sdiff.1 hz).2 (cA.subset _ h (mem_sdiff.1 hz).1)
          have g8 : S.erase x ∉ U := by
            intro h
            obtain ⟨z, hz⟩ := n₁
            exact (mem_sdiff.1 (cU.subset _ h (hsub hz))).2 hz
          have g9 : S.erase x ≠ {x} := fun e =>
            (mem_erase.1 (e.symm ▸ mem_singleton_self x : x ∈ S.erase x)).1 rfl
          exact exch_regraft g1 g2 g3 g4 g5 g6 g7 g8 g9
        rw [hG _ _ c1 c2 hE]
        exact free _ hR _ _ _ _ cR (mem_clads.1 hW) (by rwa [hxR]) (by rwa [hxR])
    intro T T' hT hT'
    rw [base T hT, base T' hT']

end Connected

end SlowWalksOnTriangulations

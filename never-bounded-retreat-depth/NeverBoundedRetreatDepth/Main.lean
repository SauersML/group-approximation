/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Lamps

/-!
# No generating set has bounded retreat depth

Let `S` be a finite generating set of `lampGroup`, and let `N` be the word length on the free group
for the image of `S`. For a large number `R` take the level

`Y₀ = {(A, w) : A ⊆ D, N w = R}`,  `D = {h : N h ≤ R + ν}`,

and let `x` be the common value of all `{pt Y₀ i} + A`, `i = (A, w)` in `Y₀`, at the position `1`.

* By `exists_far_bound` each lamp set that represents `x` has a lamp as far away as the far points,
  so `|x|` is at least `2 N (pt Y₀ i)` up to a constant (`lower_bound`).
* Someone who starts at `x`, stays in the region `N pos < R` and leaves it at `w` has changed some
  lamps in `D`. There is an index `i = (A, w)` in `Y₀` for exactly this change. So the element
  reached is one lamp at `pt Y₀ i` and the lamps switched on a shortest way to `w`. Its length is at
  most `R + 2 N (w⁻¹ pt Y₀ i)`, which is `2 N (pt Y₀ i) - R` up to a constant (`exit_bound`).

So `x` is separated from the far part of the group by elements of length at most `|x| - R` plus a
constant.
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

variable {S : Set lampGroup}

lemma two_mul_le_of_track {T : Set F} (hT : Subgroup.closure T = ⊤) {g v h : F} {n ν : ℕ}
    (h1 : wordLength T v + wordLength T (v⁻¹ * g) ≤ n) (h2 : wordLength T (v⁻¹ * h) ≤ ν) :
    wordLength T h ≤ n + ν ∧ 2 * wordLength T h ≤ n + wordLength T g + 2 * ν := by
  have h3 := wordLength_mul_le hT v (v⁻¹ * h)
  rw [mul_inv_cancel_left] at h3
  have h4 := wordLength_mul_le hT g (v⁻¹ * g)⁻¹
  have h5 := wordLength_inv_le hT (v⁻¹ * g)
  have e : g * (v⁻¹ * g)⁻¹ = v := by group
  rw [e] at h4
  constructor <;> omega

/-- The element with one lamp at `p`. -/
def oneLamp (p : F) : lampGroup := ⟨lampAt {p}, {p}, fun _ => rfl⟩

/-- All `i` in the level give the same element. -/
lemma relation {Y : Level} {i k : Idx} (hi : i ∈ Y) (hk : k ∈ Y) (c : Conf) :
    ev {pt Y i} c + ev i.1 c = ev {pt Y k} c + ev k.1 c := by
  have h := c.2 Y 1 i hi k hk
  simpa only [val, one_mul, ev, Finset.sum_singleton] using h

/-- The element `x` is long. -/
lemma lower_bound (hS : Subgroup.closure S = ⊤) {C μ : ℕ} {K ν B : ℕ}
    (hT : IsGauge (posHom '' S) C μ)
    (hK : ∀ (Y₀ : Level) (c : F → ZMod 2) (B : ℕ),
      (∀ P : F → Prop, (∀ i ∈ Y₀, P (pt Y₀ i)) → (∀ h' h, Step h' h → P h' → P h) →
        ∀ h, c h ≠ 0 → P h) →
      (∀ i ∈ Y₀, B ≤ wordLength (posHom '' S) (pt Y₀ i)) →
        ∀ h, c h ≠ 0 → B ≤ wordLength (posHom '' S) h + K)
    (hν : ∀ s, IsLetter S s → ∃ A : Finset F, (∀ c, s.1.lamp c = ev A c) ∧
      ∀ h ∈ A, wordLength (posHom '' S) h ≤ ν)
    {Y₀ : Level} {w₀ : F} (h₀ : ((∅, w₀) : Idx) ∈ Y₀)
    (hB : ∀ i ∈ Y₀, B ≤ wordLength (posHom '' S) (pt Y₀ i)) :
    2 * B ≤ wordLength S (oneLamp (pt Y₀ (∅, w₀))) + 2 * ν + 2 * K := by
  obtain ⟨c, hgood, hone, hsupp⟩ := exists_conf Y₀
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hS (oneLamp (pt Y₀ (∅, w₀)))
  obtain ⟨A, h4, h5⟩ := exists_track hS hν l h1
  have h6 : ev A ⟨c, hgood⟩ = 1 := by
    rw [← h4, h2]
    have h7 := hone _ h₀
    have h8 : val c 1 (∅ : Finset F) = 0 := Finset.sum_empty
    change c (pt Y₀ (∅, w₀)) + val c 1 (∅ : Finset F) = 1 at h7
    rw [h8, add_zero] at h7
    exact (ev_singleton (pt Y₀ (∅, w₀)) ⟨c, hgood⟩).trans h7
  have h9 : ev A ⟨c, hgood⟩ ≠ 0 := by
    rw [h6]
    exact one_ne_zero
  obtain ⟨h, hh, hch⟩ := Finset.exists_ne_zero_of_sum_ne_zero h9
  have h10 := hK Y₀ c B hsupp hB h hch
  obtain ⟨v, h11, h12⟩ := h5 h hh
  have h13 := (two_mul_le_of_track hT.gen h11 h12).2
  have e : posHom l.prod = 1 := by
    rw [h2]
    rfl
  rw [e, wordLength_one, h3] at h13
  omega

/-- An element with one lamp at `p` and otherwise only the lamps of a shortest way to `w`. -/
lemma exit_bound (hS : Subgroup.closure S = ⊤) {l : List lampGroup}
    (hl : ∀ s ∈ l, IsLetter S s) {J : Finset F} (hJ : ∀ c, l.prod.1.lamp c = ev J c) {p : F}
    {z : lampGroup} (hz : ∀ c, z.1.lamp c = ev J c + ev {p} c) (hpos : posHom z = posHom l.prod) :
    wordLength S z ≤ l.length + 2 * wordLength (posHom '' S) ((posHom z)⁻¹ * p) +
      wordLength S (oneLamp 1) := by
  obtain ⟨m, h1, h2, h3⟩ := exists_geodesic (closure_image hS) ((posHom z)⁻¹ * p)
  obtain ⟨m', h4, h5, h6⟩ := exists_lift_word m h1
  have e : z = l.prod * (m'.prod * oneLamp 1 * m'.prod⁻¹) := by
    refine Subtype.ext ?_
    have e1 : (m'.prod * oneLamp 1 * m'.prod⁻¹ : lampGroup).1 = lampAt {posHom m'.prod} :=
      conj_lampAt m'.prod.1
    have e2 : (l.prod * (m'.prod * oneLamp 1 * m'.prod⁻¹) : lampGroup).1 =
        l.prod.1 * lampAt {posHom m'.prod} := congrArg (fun y => l.prod.1 * y) e1
    rw [e2]
    refine Big.ext (funext fun c => ?_) ?_
    · rw [hz, Big.lamp_mul, hJ]
      change _ = ev J c + ev {posHom m'.prod} (shift (posHom l.prod) c)
      have e3 : ev {posHom m'.prod} (shift (posHom l.prod) c) =
          c.1 (posHom l.prod * posHom m'.prod) := ev_singleton _ _
      rw [e3, h5, h2, hpos, mul_inv_cancel_left, ev_singleton]
    · change posHom z = posHom l.prod * 1
      rw [mul_one, hpos]
  have h7 := wordLength_mul_le hS l.prod (m'.prod * oneLamp 1 * m'.prod⁻¹)
  have h8 := wordLength_mul_le hS (m'.prod * oneLamp 1) m'.prod⁻¹
  have h9 := wordLength_mul_le hS m'.prod (oneLamp 1)
  have h10 := wordLength_inv_le hS m'.prod
  have h11 := wordLength_prod_le h4
  have h12 := wordLength_prod_le hl
  rw [← e] at h7
  omega

/-- For each `d` there is an element that is enclosed by elements of length `|x| - d - 1`. -/
theorem exists_trapped (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) (d : ℕ) :
    ∃ x : lampGroup, ∀ r : ℕ, r ≤ d →
      ¬ InInfiniteComponent S (ball S ((wordLength S x : ℤ) - r - 1))ᶜ x := by
  obtain ⟨C, μ, hT⟩ := exists_isGauge (hfin.image posHom) (closure_image hS)
  obtain ⟨ν, hν⟩ := exists_small hfin (wordLength (posHom '' S))
  obtain ⟨K, hK⟩ := exists_far_bound hT
  obtain ⟨R, hR⟩ : ∃ R, R = d + 1 + 2 * ν + 2 * K + 36 * (C * μ) + 6 * C +
      wordLength S (oneLamp 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ := (hT.finite_le (R + ν)).exists_finset
  obtain ⟨W, hW⟩ := (hT.finite_le R).exists_finset
  obtain ⟨w₀, hw₀⟩ := hT.exists_eq R
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Level, ∀ i : Idx,
      i ∈ Y₀ ↔ i.1 ⊆ D ∧ wordLength (posHom '' S) i.2 = R := by
    refine ⟨(D.powerset ×ˢ W).filter fun i => wordLength (posHom '' S) i.2 = R, fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, hW]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have h₀ : ((∅, w₀) : Idx) ∈ Y₀ := (hY₀ _).2 ⟨Finset.empty_subset D, hw₀⟩
  obtain ⟨n, hn⟩ : ∃ n, n = wordLength (posHom '' S) (FreeGroup.mk (bs (len Y₀))) := ⟨_, rfl⟩
  have hbal : ∀ i ∈ Y₀, R + n ≤ wordLength (posHom '' S) (pt Y₀ i) + 12 * (C * μ) ∧
      wordLength (posHom '' S) (pt Y₀ i) ≤ R + n + 4 * (C * μ) + 3 * C := by
    intro i hi
    have h1 := hT.balance hi
    rwa [((hY₀ i).1 hi).2, ← hn] at h1
  have hlow := lower_bound hS hT hK hν (B := R + n - 12 * (C * μ)) h₀ fun i hi => by
    have h1 := (hbal i hi).1
    omega
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = pt Y₀ (∅, w₀) := ⟨_, rfl⟩
  rw [← hp₀] at hlow
  refine ⟨oneLamp p₀, fun r hr => ?_⟩
  -- the region
  let f : Idx → lampGroup := fun q =>
    ⟨⟨fun c => ev {p₀} c + ev q.1 c, q.2⟩, symmDiff {p₀} q.1, fun c => (ev_symmDiff _ _ c).symm⟩
  have hXfin : (f '' (↑(D.powerset ×ˢ W) : Set Idx)).Finite :=
    (Finset.finite_toSet _).image f
  let X : Set lampGroup := {e | wordLength (posHom '' S) (posHom e) < R ∧
    ∃ A : Finset F, A ⊆ D ∧ ∀ c, e.1.lamp c = ev {p₀} c + ev A c}
  have hX : X.Finite := by
    refine hXfin.subset ?_
    rintro e ⟨h1, A, h2, h3⟩
    refine ⟨(A, posHom e), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, hW]
      exact ⟨h2, h1.le⟩
    · exact Subtype.ext (Big.ext (funext fun c => (h3 c).symm) rfl)
  refine not_inInfiniteComponent hX (x := oneLamp p₀) ?_ ?_
  · refine ⟨?_, ∅, Finset.empty_subset D, fun c => ?_⟩
    · have e : posHom (oneLamp p₀) = 1 := rfl
      rw [e, wordLength_one]
      omega
    · change ev {p₀} c = ev {p₀} c + ev ∅ c
      rw [ev_empty, add_zero]
  · rintro e ⟨h1, A, h2, h3⟩ s hs hout hA
    refine (Set.mem_compl_iff _ _).1 hA ?_
    obtain ⟨As, h4, h5⟩ := hν s hs
    -- the lamps after the step
    obtain ⟨A', hA'⟩ : ∃ A', A' = symmDiff A (translate (posHom e) As) := ⟨_, rfl⟩
    have h6 : ∀ c, (e * s).1.lamp c = ev {p₀} c + ev A' c := by
      intro c
      have e1 : (e * s).1.lamp c = e.1.lamp c + s.1.lamp (shift (posHom e) c) := rfl
      rw [e1, h3, h4, ev_shift, hA', ev_symmDiff, add_assoc]
    have h7 : A' ⊆ D := by
      intro h hh
      rw [hA'] at hh
      rcases Finset.mem_symmDiff.1 hh with ⟨hh, -⟩ | ⟨hh, -⟩
      · exact h2 hh
      · obtain ⟨k, hk, rfl⟩ := mem_translate.1 hh
        have h8 := wordLength_mul_le hT.gen (posHom e) k
        have h9 := h5 k hk
        refine (hD _).2 ?_
        change wordLength (posHom '' S) (posHom e * k) ≤ R + ν
        omega
    -- the position after the step
    have h8 : wordLength (posHom '' S) (posHom (e * s)) = R := by
      have h9 : ¬ wordLength (posHom '' S) (posHom (e * s)) < R :=
        fun h => hout ⟨h, A', h7, h6⟩
      have h10 := wordLength_mul_le hT.gen (posHom e) (posHom s)
      have h11 := wordLength_letter_le hs.image
      rw [← map_mul] at h10
      omega
    -- a shortest way to this position
    obtain ⟨m, h9, h10, h11⟩ := exists_geodesic hT.gen (posHom (e * s))
    obtain ⟨l, h12, h13, h14⟩ := exists_lift_word m h9
    obtain ⟨J, h15, h16⟩ := exists_track hS hν l h12
    have hlen : l.length = R := by rw [h14, h11, h8]
    have h17 : J ⊆ D := by
      intro h hh
      obtain ⟨v, h18, h19⟩ := h16 h hh
      refine (hD _).2 ?_
      have h20 := (two_mul_le_of_track hT.gen h18 h19).1
      rw [hlen] at h20
      exact h20
    obtain ⟨i, hi⟩ : ∃ i : Idx, i = (symmDiff A' J, posHom (e * s)) := ⟨_, rfl⟩
    have hiY : i ∈ Y₀ := by
      rw [hY₀, hi]
      refine ⟨fun h hh => ?_, h8⟩
      rcases Finset.mem_symmDiff.1 hh with ⟨hh, -⟩ | ⟨hh, -⟩
      · exact h7 hh
      · exact h17 hh
    have h21 : ∀ c, (e * s).1.lamp c = ev J c + ev {pt Y₀ i} c := by
      intro c
      have h22 : ev {pt Y₀ i} c + ev i.1 c = ev {pt Y₀ (∅, w₀)} c + ev ∅ c := relation hiY h₀ c
      have h23 : ev i.1 c = ev A' c + ev J c := by
        rw [hi]
        exact ev_symmDiff _ _ c
      rw [h23, ev_empty, ← hp₀] at h22
      have h25 := CharTwo.add_self_eq_zero (ev A' c)
      rw [h6]
      linear_combination h25 - h22
    have h26 := exit_bound hS h12 h15 h21 (by rw [h13, h10])
    have h27 := hT.split (gp_pt Y₀ i)
    have h28 : i.2 = posHom (e * s) := by rw [hi]
    rw [h28, h8] at h27
    have h29 := (hbal i hiY).2
    change (wordLength S (e * s) : ℤ) ≤ (wordLength S (oneLamp p₀) : ℤ) - r - 1
    omega

/-- **Theorem.** There is an infinite finitely generated group that has bounded retreat depth for no
finite generating set. This answers the second half of Question 9.2 of Brieussel and Gournay. -/
theorem never_bounded : SomeGroupNeverHasBoundedRetreatDepth := by
  refine ⟨lampGroup, inferInstance, inferInstance, fg_lampGroup, ?_⟩
  rintro S hS ⟨K, hK⟩
  obtain ⟨x, hx⟩ := exists_trapped S.finite_toSet hS K
  exact hx _ (hK x) (inInfiniteComponent_retreatDepth hS x)

end NeverBoundedRetreatDepth

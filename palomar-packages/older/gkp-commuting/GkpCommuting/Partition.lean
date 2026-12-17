/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Improve
public import Mathlib.Tactic

/-!
# The partition into expanding classes

`exists_partition`: the finite set `A` of a system of permutations can be cut into classes that are
almost invariant, and such that every subset of at most three quarters of a class has a large
boundary. The classes are the fibres of a function `Q : A → A`.

`Expanding.exists_label` and `Expanding.card_le_of_small` use such a partition: a second labelling
that is almost invariant is almost a function of `Q`, and an almost invariant set that fills at most
three quarters of every class is small.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open scoped Finset

variable {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}

/-- As many points enter `U` as leave it. -/
theorem card_enter_eq (σ : Equiv.Perm A) (U : Finset A) :
    #({a | a ∉ U ∧ σ a ∈ U} : Finset A) = #{a ∈ U | σ a ∉ U} := by
  have e1 : #({a | σ a ∈ U} : Finset A) = #U := by
    refine Finset.card_equiv σ fun a => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  have e2 := Finset.card_filter_add_card_filter_not (s := ({a | σ a ∈ U} : Finset A))
    fun a => a ∈ U
  have e3 := Finset.card_filter_add_card_filter_not (s := U) fun a => σ a ∈ U
  have e4 : (({a | σ a ∈ U} : Finset A).filter fun a => a ∈ U) = U.filter fun a => σ a ∈ U := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have e5 : (({a | σ a ∈ U} : Finset A).filter fun a => ¬ a ∈ U) =
      ({a | a ∉ U ∧ σ a ∈ U} : Finset A) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [e4, e5] at e2
  omega

/-- The fibres of `Q` expand: the boundary of a nonempty subset of at most three quarters of a fibre
is more than `ε` times its size. -/
def Expanding (ε : ℝ) (σ : Fin m → Equiv.Perm A) (Q : A → A) : Prop :=
  ∀ (W : Finset A) (l : A), W.Nonempty → (∀ a ∈ W, Q a = l) →
    (#W : ℝ) ≤ 3 / 4 * (#({a | Q a = l} : Finset A) : ℝ) → ε * #W < (boundary σ W : ℝ)

/-- The number of times that the label `Q` changes under the permutations `σ i`. -/
def crossings (σ : Fin m → Equiv.Perm A) (Q : A → A) : ℕ :=
  ∑ i, #({a | Q (σ i a) ≠ Q a} : Finset A)

/-- The greedy construction, inside a set `R`. Every thin set can be exchanged for a set `U'` whose
boundary is controlled by the measure `μ` of the common part. -/
theorem exists_partition_aux (σ : Fin m → Equiv.Perm A) {ε : ℝ} (hε : 0 < ε) (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (himp : ∀ U : Finset A, U.Nonempty → (boundary σ U : ℝ) ≤ ε * #U →
      ∃ U' : Finset A, (#(U \ U') : ℝ) ≤ #U / 4 ∧ (#U' : ℝ) ≤ 5 / 4 * #U ∧
        (boundary σ U' : ℝ) ≤ ∑ a ∈ U ∩ U', μ a) :
    ∀ R : Finset A, ∃ Q : A → A, (∀ a ∈ R, Q a ∈ R) ∧
      (∀ W ⊆ R, W.Nonempty → ∀ l, (∀ a ∈ W, Q a = l) →
        (#W : ℝ) ≤ 3 / 4 * (#{a ∈ R | Q a = l} : ℝ) → ε * #W < (boundary σ W : ℝ)) ∧
      ((∑ i, #{a ∈ R | σ i a ∈ R ∧ Q (σ i a) ≠ Q a} : ℕ) : ℝ) ≤
        m / ε * (boundary σ R : ℝ) + (2 + m / ε) * ∑ a ∈ R, μ a := by
  classical
  have hme : 0 ≤ (m : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  intro R
  refine Finset.strongInduction (p := fun R => ∃ Q : A → A, (∀ a ∈ R, Q a ∈ R) ∧
      (∀ W ⊆ R, W.Nonempty → ∀ l, (∀ a ∈ W, Q a = l) →
        (#W : ℝ) ≤ 3 / 4 * (#{a ∈ R | Q a = l} : ℝ) → ε * #W < (boundary σ W : ℝ)) ∧
      ((∑ i, #{a ∈ R | σ i a ∈ R ∧ Q (σ i a) ≠ Q a} : ℕ) : ℝ) ≤
        m / ε * (boundary σ R : ℝ) + (2 + m / ε) * ∑ a ∈ R, μ a) (fun R ih => ?_) R
  by_cases hth : ∃ U : Finset A, U ⊆ R ∧ U.Nonempty ∧ (boundary σ U : ℝ) ≤ ε * #U
  swap
  · -- no thin subset is left: all remaining classes are points
    refine ⟨id, fun a ha => ha, ?_, ?_⟩
    · intro W hW hne l _ _
      by_contra hcon
      exact hth ⟨W, hW, hne, not_lt.mp hcon⟩
    · have h1 : ε * #R ≤ (boundary σ R : ℝ) := by
        rcases R.eq_empty_or_nonempty with h | h
        · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
          exact Nat.cast_nonneg _
        · by_contra hcon
          exact hth ⟨R, Finset.Subset.refl R, h, (not_le.mp hcon).le⟩
      have h2 : (∑ i, #{a ∈ R | σ i a ∈ R ∧ id (σ i a) ≠ id a} : ℕ) ≤ m * #R := by
        calc ∑ i, #{a ∈ R | σ i a ∈ R ∧ id (σ i a) ≠ id a} ≤ ∑ _i : Fin m, #R :=
              Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.filter_subset _ _)
          _ = m * #R := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h3 : ((∑ i, #{a ∈ R | σ i a ∈ R ∧ id (σ i a) ≠ id a} : ℕ) : ℝ) ≤ m * #R := by
        exact_mod_cast h2
      have h4 : (m : ℝ) * #R = m / ε * (ε * #R) := by field_simp
      have h5 : (m : ℝ) / ε * (ε * #R) ≤ m / ε * (boundary σ R : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hme
      have h6 : 0 ≤ (2 + m / ε) * ∑ a ∈ R, μ a :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => hμ a)
      linarith
  -- a thin subset of least size
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image
    (R.powerset.filter fun U => U.Nonempty ∧ (boundary σ U : ℝ) ≤ ε * #U) (fun U => #U) (by
      obtain ⟨U, h1, h2, h3⟩ := hth
      exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3⟩⟩)
  rw [Finset.mem_filter, Finset.mem_powerset] at hU
  obtain ⟨hUR, hUne, hUthin⟩ := hU
  have hmin' : ∀ W : Finset A, W ⊆ R → W.Nonempty → (#W : ℝ) < #U →
      ε * #W < (boundary σ W : ℝ) := by
    intro W h1 h2 h3
    by_contra hcon
    have h4 := hmin W (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr h1, h2, not_lt.mp hcon⟩)
    have h5 : #W < #U := by exact_mod_cast h3
    omega
  have hU0 : (0 : ℝ) < #U := Nat.cast_pos.mpr (Finset.card_pos.mpr hUne)
  obtain ⟨U', h1, h2, h3⟩ := himp U hUne hUthin
  obtain ⟨V, hV⟩ : ∃ V : Finset A, V = U' ∩ R := ⟨_, rfl⟩
  have hVR : V ⊆ R := by
    rw [hV]
    exact Finset.inter_subset_right
  have hVU' : V ⊆ U' := by
    rw [hV]
    exact Finset.inter_subset_left
  have hUV : U ∩ U' ⊆ V := by
    intro a ha
    rw [Finset.mem_inter] at ha
    rw [hV, Finset.mem_inter]
    exact ⟨ha.2, hUR ha.1⟩
  obtain ⟨v, hv⟩ : V.Nonempty := by
    refine Finset.Nonempty.mono hUV ?_
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h4 : U \ U' = U := by
      refine Finset.sdiff_eq_self_of_disjoint ?_
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact h
    rw [h4] at h1
    linarith
  have hnotV : ∀ a ∈ R, a ∉ V → a ∉ U' := by
    intro a ha hav hau
    refine hav ?_
    rw [hV, Finset.mem_inter]
    exact ⟨hau, ha⟩
  have hss : R \ V ⊂ R := by
    refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨v, hVR hv, ?_⟩
    rw [Finset.mem_sdiff]
    exact fun h => h.2 hv
  obtain ⟨Q', q1, q2, q3⟩ := ih (R \ V) hss
  obtain ⟨Q, hQ⟩ : ∃ Q : A → A, ∀ a, Q a = if a ∈ V then v else Q' a := ⟨_, fun _ => rfl⟩
  have hQV : ∀ a, a ∈ V → Q a = v := fun a ha => by rw [hQ, if_pos ha]
  have hQn : ∀ a, a ∉ V → Q a = Q' a := fun a ha => by rw [hQ, if_neg ha]
  have hQn' : ∀ a ∈ R, a ∉ V → Q a ∉ V := by
    intro a ha hav
    rw [hQn a hav]
    exact (Finset.mem_sdiff.mp (q1 a (Finset.mem_sdiff.mpr ⟨ha, hav⟩))).2
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hav : a ∈ V
    · rw [hQV a hav]
      exact hVR hv
    · rw [hQn a hav]
      exact Finset.sdiff_subset (q1 a (Finset.mem_sdiff.mpr ⟨ha, hav⟩))
  · intro W hW hne l hl hsize
    by_cases hlV : l ∈ V
    · have h4 : (#{a ∈ R | Q a = l} : ℝ) ≤ #V := by
        have h5 : {a ∈ R | Q a = l} ⊆ V := by
          intro a ha
          rw [Finset.mem_filter] at ha
          by_contra hav
          have h6 := hQn' a ha.1 hav
          rw [ha.2] at h6
          exact h6 hlV
        exact_mod_cast Finset.card_le_card h5
      have h7 : (#V : ℝ) ≤ #U' := by exact_mod_cast Finset.card_le_card hVU'
      exact hmin' W hW hne (by linarith)
    · have h4 : ∀ a ∈ W, a ∉ V := by
        intro a ha hav
        have h5 := hl a ha
        rw [hQV a hav] at h5
        rw [← h5] at hlV
        exact hlV hv
      have h5 : W ⊆ R \ V := fun a ha => Finset.mem_sdiff.mpr ⟨hW ha, h4 a ha⟩
      refine q2 W h5 hne l (fun a ha => by rw [← hQn a (h4 a ha)]; exact hl a ha) (hsize.trans ?_)
      have h6 : {a ∈ R | Q a = l} ⊆ {a ∈ R \ V | Q' a = l} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have h7 : a ∉ V := by
          intro hav
          have h8 := ha.2
          rw [hQV a hav] at h8
          rw [← h8] at hlV
          exact hlV hv
        rw [Finset.mem_filter, Finset.mem_sdiff, ← hQn a h7]
        exact ⟨⟨ha.1, h7⟩, ha.2⟩
      have h9 : (#{a ∈ R | Q a = l} : ℝ) ≤ #{a ∈ R \ V | Q' a = l} := by
        exact_mod_cast Finset.card_le_card h6
      linarith
  · have hc : (∑ i, #{a ∈ R | σ i a ∈ R ∧ Q (σ i a) ≠ Q a} : ℕ) ≤
        (∑ i, #{a ∈ R \ V | σ i a ∈ R \ V ∧ Q' (σ i a) ≠ Q' a} : ℕ) + 2 * boundary σ U' := by
      rw [boundary, two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 : {a ∈ R | σ i a ∈ R ∧ Q (σ i a) ≠ Q a} ⊆
          ({a ∈ R \ V | σ i a ∈ R \ V ∧ Q' (σ i a) ≠ Q' a} ∪
            ({a | a ∉ U' ∧ σ i a ∈ U'} : Finset A)) ∪ {a ∈ U' | σ i a ∉ U'} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨ha1, ha2, ha3⟩ := ha
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_filter]
        by_cases hav : a ∈ V
        · by_cases hsv : σ i a ∈ V
          · exact absurd ((hQV _ hsv).trans (hQV _ hav).symm) ha3
          · exact Or.inr ⟨hVU' hav, hnotV _ ha2 hsv⟩
        · by_cases hsv : σ i a ∈ V
          · exact Or.inl (Or.inr ⟨Finset.mem_univ a, hnotV _ ha1 hav, hVU' hsv⟩)
          · rw [hQn _ hsv, hQn _ hav] at ha3
            exact Or.inl (Or.inl ⟨Finset.mem_sdiff.mpr ⟨ha1, hav⟩,
              Finset.mem_sdiff.mpr ⟨ha2, hsv⟩, ha3⟩)
      have h5 := (Finset.card_le_card h4).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h6 := card_enter_eq (σ i) U'
      omega
    have hb : boundary σ (R \ V) ≤ boundary σ R + boundary σ U' := by
      rw [boundary, boundary, boundary, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← card_enter_eq (σ i) U']
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro a ha
      rw [Finset.mem_filter, Finset.mem_sdiff] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hs : σ i a ∈ R
      · have h4 : σ i a ∈ V := by
          by_contra hsv
          exact ha.2 (Finset.mem_sdiff.mpr ⟨hs, hsv⟩)
        exact Or.inr ⟨Finset.mem_univ a, hnotV _ ha.1.1 ha.1.2, hVU' h4⟩
      · exact Or.inl ⟨ha.1.1, hs⟩
    have hc' : ((∑ i, #{a ∈ R | σ i a ∈ R ∧ Q (σ i a) ≠ Q a} : ℕ) : ℝ) ≤
        ((∑ i, #{a ∈ R \ V | σ i a ∈ R \ V ∧ Q' (σ i a) ≠ Q' a} : ℕ) : ℝ) +
          2 * (boundary σ U' : ℝ) := by exact_mod_cast hc
    have hb' : (boundary σ (R \ V) : ℝ) ≤ boundary σ R + boundary σ U' := by exact_mod_cast hb
    have hμV : (boundary σ U' : ℝ) ≤ ∑ a ∈ V, μ a :=
      h3.trans (Finset.sum_le_sum_of_subset_of_nonneg hUV fun a _ _ => hμ a)
    have hμR : ∑ a ∈ R \ V, μ a + ∑ a ∈ V, μ a = ∑ a ∈ R, μ a := Finset.sum_sdiff hVR
    have hfin : (m : ℝ) / ε * (boundary σ (R \ V) : ℝ) ≤
        m / ε * (boundary σ R + ∑ a ∈ V, μ a) :=
      mul_le_mul_of_nonneg_left (hb'.trans (by linarith)) hme
    rw [← hμR, mul_add]
    rw [mul_add] at hfin
    linarith

/-- **The partition.** -/
theorem exists_partition {p : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : ((m : ℝ) - 1) ^ 2 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (D : System p m A),
        ∃ Q : A → A, Expanding ε D.σ Q ∧
          (crossings D.σ Q : ℝ) ≤ δ * Fintype.card A + C * #D.bad := by
  obtain ⟨ε, hε, himp⟩ := exists_improvement hp hm hmp
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 + m / ε := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    have : 0 ≤ (m : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε.le
    linarith
  obtain ⟨K, η, hη, hU⟩ := himp (3 / 4 * (δ / c)) (mul_pos (by norm_num) (div_pos hδ hc0))
  refine ⟨c * (ε / η * (K + 1)), ?_, ?_⟩
  · exact mul_nonneg hc0.le (mul_nonneg (div_pos hε hη).le
      (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  intro A _ _ D
  have hw := D.weight_nonneg hp hm K
  have hμ : ∀ a, 0 ≤ δ / c + ε / η * D.weight K a := fun a =>
    add_nonneg (div_pos hδ hc0).le (mul_nonneg (div_pos hε hη).le (hw a))
  obtain ⟨Q, -, h2, h3⟩ := exists_partition_aux D.σ hε (fun a => δ / c + ε / η * D.weight K a) hμ
    (by
      intro U hne hthin
      by_cases hgood : ∑ a ∈ U, D.weight K a ≤ η * #U
      · obtain ⟨U', h1, h2, h3⟩ := hU A D U hthin hgood
        refine ⟨U', h1, h2, h3.trans ?_⟩
        have h4 : (#U : ℝ) = #(U ∩ U') + #(U \ U') := by
          exact_mod_cast (Finset.card_inter_add_card_sdiff U U').symm
        calc 3 / 4 * (δ / c) * (#U : ℝ) = δ / c * (3 / 4 * #U) := by ring
          _ ≤ δ / c * #(U ∩ U') := mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ hc0).le
          _ = ∑ _a ∈ U ∩ U', δ / c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ U ∩ U', (δ / c + ε / η * D.weight K a) :=
              Finset.sum_le_sum fun a _ =>
                le_add_of_nonneg_right (mul_nonneg (div_pos hε hη).le (hw a))
      · rw [not_le] at hgood
        refine ⟨U, ?_, ?_, ?_⟩
        · rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
          exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
        · have : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
          linarith
        · rw [Finset.inter_self]
          have h4 : ε * #U ≤ ε / η * ∑ a ∈ U, D.weight K a := by
            calc ε * #U = ε / η * (η * #U) := by field_simp
              _ ≤ ε / η * ∑ a ∈ U, D.weight K a :=
                  mul_le_mul_of_nonneg_left hgood.le (div_pos hε hη).le
          refine hthin.trans (h4.trans ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun a _ => le_add_of_nonneg_left (div_pos hδ hc0).le)
    Finset.univ
  refine ⟨Q, ?_, ?_⟩
  · intro W l hne hl hsize
    exact h2 W (Finset.subset_univ W) hne l hl hsize
  · have h4 : boundary D.σ (Finset.univ : Finset A) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ h
      exact h (Finset.mem_univ _)
    have h5 : (∑ i, #{a ∈ (Finset.univ : Finset A) | D.σ i a ∈ (Finset.univ : Finset A) ∧
        Q (D.σ i a) ≠ Q a} : ℕ) = crossings D.σ Q := by
      refine Finset.sum_congr rfl fun i _ => congrArg Finset.card (Finset.ext fun a => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_univ _, h.2⟩⟩
    rw [h5, h4, Nat.cast_zero, mul_zero, zero_add, ← hc] at h3
    refine h3.trans ?_
    have h6 := D.sum_weight_le hp hm K
    have h7 : ∑ a, (δ / c + ε / η * D.weight K a) =
        Fintype.card A * (δ / c) + ε / η * ∑ a, D.weight K a := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h8 : ε / η * ∑ a, D.weight K a ≤ ε / η * ((K + 1) * #D.bad) :=
      mul_le_mul_of_nonneg_left h6 (div_pos hε hη).le
    calc c * ∑ a, (δ / c + ε / η * D.weight K a)
        ≤ c * (Fintype.card A * (δ / c) + ε / η * ((K + 1) * #D.bad)) := by
          rw [h7]
          exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
      _ = δ * Fintype.card A + c * (ε / η * (K + 1)) * #D.bad := by
          field_simp

/-! ### Using the partition -/

section Use

variable {ε : ℝ} {σ : Fin m → Equiv.Perm A} {Q : A → A}

omit [DecidableEq A] in
/-- A finite set is the disjoint union of the fibres of a function. -/
theorem card_eq_sum_fibers {Λ : Type} [DecidableEq Λ] (g : A → Λ) (S : Finset A) :
    #S = ∑ l ∈ Finset.univ.image g, #{a ∈ S | g a = l} :=
  Finset.card_eq_sum_card_fiberwise fun a _ =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ a))

/-- An almost invariant set that fills at most three quarters of every class is small. -/
theorem Expanding.card_le_of_small (hQ : Expanding ε σ Q) (S : Finset A)
    (hS : ∀ l, (#{a ∈ S | Q a = l} : ℝ) ≤ 3 / 4 * (#({a | Q a = l} : Finset A) : ℝ)) :
    ε * #S ≤ ((∑ i, #{a ∈ S | σ i a ∉ S ∨ Q (σ i a) ≠ Q a} : ℕ) : ℝ) := by
  have h1 : ∀ l, ε * (#{a ∈ S | Q a = l} : ℝ) ≤
      ((∑ i, #{a ∈ {a ∈ S | σ i a ∉ S ∨ Q (σ i a) ≠ Q a} | Q a = l} : ℕ) : ℝ) := by
    intro l
    rcases ({a ∈ S | Q a = l} : Finset A).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · refine (hQ _ l h (fun a ha => (Finset.mem_filter.mp ha).2) (hS l)).le.trans ?_
      refine Nat.cast_le.mpr (Finset.sum_le_sum fun i _ => Finset.card_le_card fun a ha => ?_)
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at ha
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨ha.1.1, ?_⟩, ha.1.2⟩
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact ha.2 ⟨hcon.1, hcon.2.trans ha.1.2⟩
  have h2 : ∀ i, #{a ∈ S | σ i a ∉ S ∨ Q (σ i a) ≠ Q a} = ∑ l ∈ Finset.univ.image Q,
      #{a ∈ {a ∈ S | σ i a ∉ S ∨ Q (σ i a) ≠ Q a} | Q a = l} := fun i => card_eq_sum_fibers Q _
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm, card_eq_sum_fibers Q S, Nat.cast_sum,
    Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => h1 l

/-- An almost invariant labelling is, on every class of `Q`, almost constant. -/
theorem Expanding.exists_label_class (hQ : Expanding ε σ Q) (hε : 0 < ε) {Λ : Type} [DecidableEq Λ]
    [Nonempty Λ] (L : A → Λ) (c : A) :
    ∃ l : Λ, ε * (#({a | Q a = c ∧ L a ≠ l} : Finset A) : ℝ) ≤
      ((∑ i, #({a | Q a = c ∧ (Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a)} : Finset A) : ℕ) : ℝ) := by
  by_cases hbig : ∃ l : Λ, 1 / 4 * (#({a | Q a = c} : Finset A) : ℝ) ≤
      #({a | Q a = c ∧ L a = l} : Finset A)
  · obtain ⟨l, hl⟩ := hbig
    refine ⟨l, ?_⟩
    have h1 : (#({a | Q a = c} : Finset A) : ℝ) =
        #({a | Q a = c ∧ L a = l} : Finset A) + #({a | Q a = c ∧ L a ≠ l} : Finset A) := by
      have h2 := Finset.card_filter_add_card_filter_not (s := ({a | Q a = c} : Finset A))
        fun a => L a = l
      rw [Finset.filter_filter, Finset.filter_filter] at h2
      exact_mod_cast h2.symm
    rcases ({a | Q a = c ∧ L a ≠ l} : Finset A).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · refine (hQ _ c h (fun a ha => (Finset.mem_filter.mp ha).2.1) (by linarith)).le.trans ?_
      refine Nat.cast_le.mpr (Finset.sum_le_sum fun i _ => Finset.card_le_card fun a ha => ?_)
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at ha
      obtain ⟨⟨-, ha1, ha2⟩, ha3⟩ := ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ha1, ?_⟩
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact ha3 ⟨Finset.mem_univ _, hcon.1.trans ha1, by rw [hcon.2]; exact ha2⟩
  · refine ⟨Classical.arbitrary Λ, ?_⟩
    have h1 : ∀ l : Λ, ε * (#{a ∈ ({a | Q a = c} : Finset A) | L a = l} : ℝ) ≤
        ((∑ i, #{a ∈ ({a | Q a = c ∧ (Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a)} : Finset A) |
          L a = l} : ℕ) : ℝ) := by
      intro l
      have h2 : (#{a ∈ ({a | Q a = c} : Finset A) | L a = l} : ℝ) <
          1 / 4 * (#({a | Q a = c} : Finset A) : ℝ) := by
        rw [Finset.filter_filter]
        by_contra hcon
        exact hbig ⟨l, not_lt.mp hcon⟩
      have h3 : (0 : ℝ) ≤ #({a | Q a = c} : Finset A) := Nat.cast_nonneg _
      rcases ({a ∈ ({a | Q a = c} : Finset A) | L a = l} : Finset A).eq_empty_or_nonempty
        with h | h
      · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      · refine (hQ _ c h (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
          (by linarith)).le.trans ?_
        refine Nat.cast_le.mpr (Finset.sum_le_sum fun i _ => Finset.card_le_card fun a ha => ?_)
        rw [Finset.mem_filter] at ha
        obtain ⟨ha1, ha2⟩ := ha
        rw [Finset.mem_filter, Finset.mem_filter] at ha1
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ a, ha1.1.2, ?_⟩, ha1.2⟩
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        refine ha2 ?_
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hcon.1.trans ha1.1.2⟩, hcon.2.trans ha1.2⟩
    have h4 : (#({a | Q a = c ∧ L a ≠ Classical.arbitrary Λ} : Finset A) : ℝ) ≤
        #({a | Q a = c} : Finset A) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_)
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    have h5 : ∀ i, #({a | Q a = c ∧ (Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a)} : Finset A) =
        ∑ l ∈ Finset.univ.image L,
          #{a ∈ ({a | Q a = c ∧ (Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a)} : Finset A) | L a = l} :=
      fun i => card_eq_sum_fibers L _
    refine (mul_le_mul_of_nonneg_left h4 hε.le).trans ?_
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_comm,
      card_eq_sum_fibers L ({a | Q a = c} : Finset A), Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => h1 l

/-- **Domination.** An almost invariant labelling is almost a function of `Q`. -/
theorem Expanding.exists_label (hQ : Expanding ε σ Q) (hε : 0 < ε) {Λ : Type} [DecidableEq Λ]
    [Nonempty Λ] (L : A → Λ) :
    ∃ r : A → Λ, ε * (#({a | L a ≠ r (Q a)} : Finset A) : ℝ) ≤
      ((∑ i, #({a | Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a} : Finset A) : ℕ) : ℝ) := by
  choose r hr using hQ.exists_label_class hε L
  refine ⟨r, ?_⟩
  have h1 : #({a | L a ≠ r (Q a)} : Finset A) =
      ∑ c ∈ Finset.univ.image Q, #({a | Q a = c ∧ L a ≠ r c} : Finset A) := by
    rw [card_eq_sum_fibers Q]
    refine Finset.sum_congr rfl fun c _ => congrArg Finset.card (Finset.ext fun a => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rw [h4] at h3
      exact ⟨h2, h4, h3⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, ?_⟩, h3⟩
      rw [h3]
      exact h4
  have h5 : ∀ i, #({a | Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a} : Finset A) =
      ∑ c ∈ Finset.univ.image Q,
        #({a | Q a = c ∧ (Q (σ i a) ≠ Q a ∨ L (σ i a) ≠ L a)} : Finset A) := by
    intro i
    rw [card_eq_sum_fibers Q]
    refine Finset.sum_congr rfl fun c _ => congrArg Finset.card (Finset.ext fun a => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [h1, Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_comm, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => hr c

end Use

end GkpCommuting

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.FixedPrice.Expansion
public import TreeableNotStronglyTreeable.FixedPrice.FixedPoints
public import TreeableNotStronglyTreeable.FixedPrice.RankBound

/-!
# Finite models with many generators

Proposition 5.2 of *A group without fixed price* (OpenAI, 5 October 2026), `RandomModels` in `Statement.lean`
(`randomModels`), and its combination with Theorem 7.1: `ModelsOfLargeRank` for each family of rows by itself
(`modelsOfLargeRank`), and the bound for the group of all families together (`models_union_rank`).

By `eventually_few_fixed` and `eventually_expands` each single condition fails for a small share of the
families only, so for large `n` one family has the first `j` conditions at the same time.  A bad row is a fixed
point of a word from a finite list that does not contain `1` (`exists_words`), so there are few bad rows.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable.FixedPrice

open Equiv Filter Topology

/-! ### Bad rows are fixed points -/

section Bad

variable {β : Type}

/-- The words `1, u 0, ..., u 98` that give the columns of a row. -/
def colWord (u : Fin 99 ↪ β) : Fin 100 → FreeGroup β :=
  Fin.cons 1 fun i => FreeGroup.of (u i)

theorem modelRows_eq (u : Fin 99 ↪ β) {V : Type} (σ : β → Perm V) (v : V) (i : Fin 100) :
    modelRows (fun i => σ (u i)) v i = FreeGroup.lift σ (colWord u i) v := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change v = FreeGroup.lift σ 1 v
    rw [map_one, Perm.one_apply]
  · change σ (u i) v = FreeGroup.lift σ (FreeGroup.of (u i)) v
    rw [FreeGroup.lift_apply_of]

open Classical in
/-- The sum of the exponents of the letter `b`. -/
noncomputable def expo (b : β) : FreeGroup β →* Multiplicative ℤ :=
  FreeGroup.lift fun b' => Multiplicative.ofAdd (if b' = b then 1 else 0)

theorem expo_colWord (u : Fin 99 ↪ β) (m : Fin 99) (i : Fin 100) :
    (expo (u m) (colWord u i)).toAdd = if i = m.succ then 1 else 0 := by
  classical
  refine Fin.cases ?_ (fun i => ?_) i
  · have h : (expo (u m) (colWord u 0)).toAdd = 0 := by
      change (expo (u m) 1).toAdd = 0
      rw [map_one, toAdd_one]
    exact h.trans (ite_eq_right (Fin.succ_ne_zero m).symm).symm
  · have h : (expo (u m) (colWord u i.succ)).toAdd = if u i = u m then 1 else 0 := by
      change (expo (u m) (FreeGroup.of (u i))).toAdd = _
      rw [expo, FreeGroup.lift_apply_of, toAdd_ofAdd]
    refine h.trans ?_
    by_cases him : i = m
    · exact (ite_eq_left (congrArg u him)).trans (ite_eq_left (congrArg Fin.succ him)).symm
    · exact (ite_eq_right fun h1 => him (u.injective h1)).trans
        (ite_eq_right fun h1 => him (Fin.succ_injective _ h1)).symm

/-- The words whose fixed points are the bad rows. -/
def badWord (u : Fin 99 ↪ β) (i k l j : Fin 100) : FreeGroup β :=
  (colWord u i)⁻¹ * colWord u k * (colWord u l)⁻¹ * colWord u j

theorem expo_badWord (u : Fin 99 ↪ β) (m : Fin 99) (i k l j : Fin 100) :
    (expo (u m) (badWord u i k l j)).toAdd =
      -(if i = m.succ then 1 else 0) + (if k = m.succ then 1 else 0) -
        (if l = m.succ then 1 else 0) + if j = m.succ then 1 else 0 := by
  have h : expo (u m) (badWord u i k l j) = (expo (u m) (colWord u i))⁻¹ *
      expo (u m) (colWord u k) * (expo (u m) (colWord u l))⁻¹ * expo (u m) (colWord u j) := by
    simp only [badWord, map_mul, map_inv]
  rw [h, toAdd_mul, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv, expo_colWord, expo_colWord,
    expo_colWord, expo_colWord, sub_eq_add_neg]

/-- A word with a letter whose exponents do not add up to zero is not trivial. -/
theorem badWord_ne_one (u : Fin 99 ↪ β) {i k l j : Fin 100} (hij : i ≠ j) (hik : i ≠ k)
    (hkl : k ≠ l) : badWord u i k l j ≠ 1 := by
  intro h
  have key : ∀ m : Fin 99, -(if i = m.succ then (1 : ℤ) else 0) + (if k = m.succ then 1 else 0) -
      (if l = m.succ then 1 else 0) + (if j = m.succ then 1 else 0) = 0 := by
    intro m
    rw [← expo_badWord u, h, map_one, toAdd_one]
  by_cases hk : k = 0
  · have hi0 : i ≠ 0 := fun h0 => hik (h0.trans hk.symm)
    obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 hi0
    have h1 := key m
    have hkm : ¬ k = m.succ := by
      rw [hm]
      exact hik.symm
    have hjm : ¬ j = m.succ := by
      rw [hm]
      exact hij.symm
    rw [ite_eq_left hm.symm, ite_eq_right hkm, ite_eq_right hjm] at h1
    split_ifs at h1 <;> omega
  · obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 hk
    have h1 := key m
    have him : ¬ i = m.succ := by
      rw [hm]
      exact hik
    have hlm : ¬ l = m.succ := by
      rw [hm]
      exact hkl.symm
    rw [ite_eq_right him, ite_eq_left hm.symm, ite_eq_right hlm] at h1
    split_ifs at h1 <;> omega

theorem badWord_self_ne_one (u : Fin 99 ↪ β) {i j : Fin 100} (hij : i ≠ j) :
    badWord u i 0 0 j ≠ 1 := by
  intro h
  have key : ∀ m : Fin 99, -(if i = m.succ then (1 : ℤ) else 0) + (if j = m.succ then 1 else 0) =
      0 := by
    intro m
    have h1 := expo_badWord u m i 0 0 j
    rw [h, map_one, toAdd_one, add_sub_cancel_right] at h1
    exact h1.symm
  by_cases hi : i = 0
  · have hj0 : j ≠ 0 := fun h0 => hij (hi.trans h0.symm)
    obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 hj0
    have h1 := key m
    have him : ¬ i = m.succ := by
      rw [hm]
      exact hij
    rw [ite_eq_right him, ite_eq_left hm.symm] at h1
    omega
  · obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 hi
    have h1 := key m
    have hjm : ¬ j = m.succ := by
      rw [hm]
      exact hij.symm
    rw [ite_eq_left hm.symm, ite_eq_right hjm] at h1
    omega

/-- There is a finite list of words, all different from `1`, such that a bad row is a fixed point of one of
them. -/
theorem exists_words (u : Fin 99 ↪ β) : ∃ W : Finset (FreeGroup β), (∀ g ∈ W, g ≠ 1) ∧
    ∀ (V : Type) (σ : β → Perm V) (v : V), IsBad (modelRows fun i => σ (u i)) v →
      ∃ g ∈ W, FreeGroup.lift σ g v = v := by
  have hfin : {g : FreeGroup β | g ≠ 1 ∧ ∃ i k l j, badWord u i k l j = g}.Finite := by
    refine (Set.finite_range fun q : (Fin 100 × Fin 100) × Fin 100 × Fin 100 =>
      badWord u q.1.1 q.1.2 q.2.1 q.2.2).subset ?_
    rintro g ⟨-, i, k, l, j, h⟩
    exact ⟨((i, k), l, j), h⟩
  refine ⟨hfin.toFinset, fun g hg => (hfin.mem_toFinset.1 hg).1, fun V σ v hv => ?_⟩
  have hact : ∀ i k l j, FreeGroup.lift σ (badWord u i k l j) v =
      (FreeGroup.lift σ (colWord u i))⁻¹ (FreeGroup.lift σ (colWord u k)
        ((FreeGroup.lift σ (colWord u l))⁻¹ (FreeGroup.lift σ (colWord u j) v))) := by
    intro i k l j
    rw [badWord, map_mul, map_mul, map_mul, map_inv, map_inv, Perm.mul_apply, Perm.mul_apply,
      Perm.mul_apply]
  rcases hv with h | ⟨y, hyv, a, b, hab, ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
  · rw [Function.Injective] at h
    push Not at h
    obtain ⟨i, j, hij, hne⟩ := h
    rw [modelRows_eq u σ v, modelRows_eq u σ v] at hij
    refine ⟨badWord u i 0 0 j, hfin.mem_toFinset.2 ⟨badWord_self_ne_one u hne, i, 0, 0, j, rfl⟩, ?_⟩
    rw [hact, perm_apply_inv_self, ← hij, perm_inv_apply_self]
  · rw [modelRows_eq u σ] at hi hj hk hl
    have hij : i ≠ j := fun h => hab (by rw [← hi, ← hj, h])
    have hkl : k ≠ l := fun h => hab (by rw [← hk, ← hl, h])
    have hik : i ≠ k := fun h => hyv (by
      rw [← h, ← hi] at hk
      exact (FreeGroup.lift σ (colWord u i)).injective hk)
    refine ⟨badWord u i k l j, hfin.mem_toFinset.2 ⟨badWord_ne_one u hij hik hkl, i, k, l, j, rfl⟩, ?_⟩
    rw [hact, hj, ← hl, perm_inv_apply_self, hk, ← hi, perm_inv_apply_self]

end Bad

/-! ### The choice of the permutations -/

section Choice

theorem ncard_setOf_eq {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    {v | p v}.ncard = (Finset.univ.filter p).card := by
  have h : {v | p v} = ((Finset.univ.filter p : Finset V) : Set V) := by
    ext v
    rw [Finset.mem_coe, Finset.mem_filter]
    exact (and_iff_right (Finset.mem_univ v)).symm
  rw [h, Set.ncard_coe_finset]

/-- If there are at most `m` bad events, and each has a share of less than `1 / m`, then something is good. -/
theorem exists_good {ι Ω : Type} [Fintype ι] [Fintype Ω] [Nonempty Ω] (B : ι → Finset Ω)
    (h : ∀ i, (Fintype.card ι + 1) * (B i).card ≤ Fintype.card Ω) : ∃ ω, ∀ i, ω ∉ B i := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : Fintype.card Ω ≤ ∑ i, (B i).card := by
    rw [← Finset.card_univ]
    refine (Finset.card_le_card fun ω _ => ?_).trans Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hcon ω
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩
  have h2 : (Fintype.card ι + 1) * ∑ i, (B i).card ≤ Fintype.card ι * Fintype.card Ω := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (Fintype.card Ω) fun i _ => h i).trans
      (le_of_eq ?_)
    rw [smul_eq_mul, Finset.card_univ]
  have h3 : 0 < Fintype.card Ω := Fintype.card_pos
  have h4 := (Nat.mul_le_mul_left (Fintype.card ι + 1) h1).trans h2
  rw [Nat.add_mul, one_mul] at h4
  omega

variable {β κ : Type} [Finite β] [Finite κ]

theorem exists_stage (u : κ → Fin 99 ↪ β) {α : ℝ} (h1 : α < 1 / 200)
    (h2 : modelConst * α ^ 3 < 1 / 2) (g : ℕ → FreeGroup β) (j : ℕ) :
    ∃ n, j ≤ n ∧ 0 < n ∧ ∃ σ : β → Perm (Fin n),
      (∀ i < j, g i ≠ 1 → j * {v | FreeGroup.lift σ (g i) v = v}.ncard ≤ n) ∧
        ∀ k, Expands α (modelRows fun i => σ (u k i)) := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨M, hM⟩ : ∃ M, M = Fintype.card (Fin j ⊕ κ) + 1 := ⟨_, rfl⟩
  have e1 : ∀ᶠ n : ℕ in atTop, ∀ i : Fin j, g i ≠ 1 →
      M * (Finset.univ.filter fun σ : β → Perm (Fin n) =>
        n < j * (Finset.univ.filter fun v => FreeGroup.lift σ (g i) v = v).card).card ≤
          Fintype.card (β → Perm (Fin n)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : g i = 1
    · exact Eventually.of_forall fun n h => absurd hi h
    · exact (eventually_few_fixed hi j M).mono fun n h _ => h
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ k, M * (Finset.univ.filter fun σ : β → Perm (Fin n) =>
      ¬ Expands α (modelRows fun i => σ (u k i))).card ≤ Fintype.card (β → Perm (Fin n)) := by
    refine eventually_all.2 fun k => (eventually_expands (u k) h1 h2 M).mono fun n h => ?_
    convert h
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((e1.and e2).and (eventually_ge_atTop (j + 1))).exists
  obtain ⟨σ, hσ⟩ := exists_good (ι := Fin j ⊕ κ) (Ω := β → Perm (Fin n))
    (Sum.elim
      (fun i => if g i = 1 then ∅ else Finset.univ.filter fun σ : β → Perm (Fin n) =>
        n < j * (Finset.univ.filter fun v => FreeGroup.lift σ (g i) v = v).card)
      fun k => Finset.univ.filter fun σ : β → Perm (Fin n) =>
        ¬ Expands α (modelRows fun i => σ (u k i))) (by
    rw [← hM]
    rintro (i | k)
    · rw [Sum.elim_inl]
      by_cases hi : g i = 1
      · rw [ite_eq_left hi, Finset.card_empty, mul_zero]
        exact Nat.zero_le _
      · rw [ite_eq_right hi]
        exact h3 i hi
    · rw [Sum.elim_inr]
      exact h4 k)
  refine ⟨n, by omega, by omega, σ, fun i hi hgi => ?_, fun k => ?_⟩
  · have h6 := hσ (Sum.inl ⟨i, hi⟩)
    rw [Sum.elim_inl, ite_eq_right hgi, Finset.mem_filter] at h6
    rw [ncard_setOf_eq]
    exact not_lt.1 fun h7 => h6 ⟨Finset.mem_univ σ, h7⟩
  · have h6 := hσ (Sum.inr k)
    rw [Sum.elim_inr, Finset.mem_filter] at h6
    by_contra h7
    exact h6 ⟨Finset.mem_univ σ, h7⟩

end Choice

/-- **Proposition 5.2** of the source. -/
theorem randomModels : RandomModels := by
  intro β κ _ _ u α _ h1 h2
  haveI : Countable (FreeGroup β) :=
    Function.Surjective.countable (f := fun w : List (β × Bool) => FreeGroup.mk w)
      fun g => exists_mk_eq g
  obtain ⟨g, hg⟩ := exists_surjective_nat (FreeGroup β)
  choose n hn hn0 σ hσ hexp using exists_stage u h1 h2 g
  have hfix : ∀ g' : FreeGroup β, g' ≠ 1 →
      Tendsto (fun j => ({v | FreeGroup.lift (σ j) g' v = v}.ncard : ℝ) / n j) atTop (𝓝 0) := by
    intro g' hg'
    obtain ⟨i, rfl⟩ := hg g'
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop i] with j hj
    have h3 : (0 : ℝ) < n j := Nat.cast_pos.2 (hn0 j)
    have h4 : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
    rw [div_le_div_iff₀ h3 h4, one_mul, mul_comm]
    exact_mod_cast hσ j i hj hg'
  refine ⟨n, σ, tendsto_atTop_mono hn tendsto_id, hfix, hexp, fun k => ?_⟩
  obtain ⟨W, hW, hbad⟩ := exists_words (u k)
  have hsum : Tendsto (fun j => ∑ g' ∈ W, ({v | FreeGroup.lift (σ j) g' v = v}.ncard : ℝ) / n j)
      atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum W fun g' hg' => hfix g' (hW g' hg')
    rwa [Finset.sum_const_zero] at h3
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) hsum
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  classical
  have h3 : badCount (modelRows fun i => σ j (u k i)) ≤
      ∑ g' ∈ W, {v | FreeGroup.lift (σ j) g' v = v}.ncard := by
    have h4 : {v | IsBad (modelRows fun i => σ j (u k i)) v} ⊆
        ((W.biUnion fun g' => Finset.univ.filter fun v => FreeGroup.lift (σ j) g' v = v :
          Finset (Fin (n j))) : Set (Fin (n j))) := by
      intro v hv
      obtain ⟨g', hg', h5⟩ := hbad _ (σ j) v hv
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨g', hg', Finset.mem_filter.2 ⟨Finset.mem_univ v, h5⟩⟩)
    have h5 := Set.ncard_le_ncard h4 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h5
    refine h5.trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun g' _ => (ncard_setOf_eq _).symm
  exact_mod_cast h3

/-- One number `α` and models that satisfy the assumptions of the rank bound from the start. -/
theorem exists_models : ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧
    ∀ (β κ : Type) [Finite β] [Finite κ] (u : κ → Fin 99 ↪ β),
      ∃ (n : ℕ → ℕ) (σ : ∀ j, β → Perm (Fin (n j))), Tendsto n atTop atTop ∧
        (∀ g : FreeGroup β, g ≠ 1 →
          Tendsto (fun j => ({v | FreeGroup.lift (σ j) g v = v}.ncard : ℝ) / n j) atTop (𝓝 0)) ∧
        ∀ j, 1 ≤ α * n j ∧ ∀ k, Expands α (modelRows fun i => σ j (u k i)) ∧
          100 * (badCount (modelRows fun i => σ j (u k i)) : ℝ) ≤ α * n j := by
  have hK := modelConst_pos
  obtain ⟨α, h0, h1, h2⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧ modelConst * α ^ 3 < 1 / 2 := by
    have h3 : 0 < 400 * (modelConst + 1) := by linarith
    have h4 : (1 : ℝ) / (400 * (modelConst + 1)) ≤ 1 / 400 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h5 : (0 : ℝ) < 1 / (400 * (modelConst + 1)) := one_div_pos.2 h3
    refine ⟨1 / (400 * (modelConst + 1)), h5, by linarith, ?_⟩
    have h6 : (1 / (400 * (modelConst + 1))) ^ 3 ≤ 1 / (400 * (modelConst + 1)) :=
      pow_le_of_le_one h5.le (by linarith) (by norm_num)
    refine (mul_le_mul_of_nonneg_left h6 hK.le).trans_lt ?_
    rw [mul_one_div, div_lt_iff₀ h3]
    linarith
  refine ⟨α, h0, h1, fun β κ _ _ u => ?_⟩
  obtain ⟨n, σ, hn, hfix, hexp, hbad⟩ := randomModels β κ u α h0 h1 h2
  have hn' : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have e1 : ∀ᶠ j in atTop, 1 / α ≤ (n j : ℝ) := hn'.eventually_ge_atTop _
  have e2 : ∀ᶠ j in atTop, ∀ k,
      (badCount (modelRows fun i => σ j (u k i)) : ℝ) / n j < α / 100 :=
    eventually_all.2 fun k => (hbad k).eventually_lt_const (by linarith)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (e1.and e2)
  have hshift : Tendsto (fun j => j + j₀) atTop atTop := tendsto_add_atTop_nat j₀
  refine ⟨fun j => n (j + j₀), fun j => σ (j + j₀), hn.comp hshift,
    fun g hg => (hfix g hg).comp hshift, fun j => ?_⟩
  obtain ⟨h3, h4⟩ := hj₀ (j + j₀) (Nat.le_add_left _ _)
  have h5 : (0 : ℝ) < n (j + j₀) := (one_div_pos.2 h0).trans_le h3
  have h7 : 1 ≤ α * (n (j + j₀) : ℝ) := by
    rw [div_le_iff₀ h0] at h3
    linarith
  refine ⟨h7, fun k => ⟨hexp _ k, ?_⟩⟩
  have h6 := h4 k
  rw [div_lt_iff₀ h5] at h6
  have h8 : 100 * (badCount (modelRows fun i => σ (j + j₀) (u k i)) : ℝ) ≤
      α * (n (j + j₀) : ℝ) := by linarith
  exact h8

theorem natCard_fin_cast (n : ℕ) : (Nat.card (Fin n) : ℝ) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Finite models in which each family of rows by itself gives a group that needs many generators. -/
theorem modelsOfLargeRank : ModelsOfLargeRank := by
  obtain ⟨α, h0, h1, H⟩ := exists_models
  refine ⟨α / 100, by linarith, fun β κ _ _ u => ?_⟩
  obtain ⟨n, σ, hn, hfix, hall⟩ := H β κ u
  refine ⟨n, σ, hn, hfix, fun j k S hS => ?_⟩
  obtain ⟨h2, h3⟩ := hall j
  obtain ⟨h4, h5⟩ := h3 k
  have h6 := rankBound (Fin (n j)) (Fin (n j)) (modelRows fun i => σ j (u k i)) α rfl h0 h1
    (by rw [natCard_fin_cast]; exact h2) (by rw [natCard_fin_cast]; exact h5) h4 S hS
  rw [natCard_fin_cast] at h6
  have h7 : α / 100 * (n j : ℝ) = α * n j / 100 := by ring
  exact h7.trans_lt h6

/-- **What the theorem on treeable groups needs.**  The group with the generators `x (k, v)` and the rows of all
families `u k` needs at least `η |κ| n` generators.  It is the free product of the groups of the single families.
The theorem of Grushko and Neumann is not used. -/
theorem models_union_rank : ∃ η : ℝ, 0 < η ∧
    ∀ (β κ : Type) [Finite β] [Finite κ] [Nonempty κ] (u : κ → Fin 99 ↪ β),
      ∃ (n : ℕ → ℕ) (σ : ∀ j, β → Perm (Fin (n j))), Tendsto n atTop atTop ∧
        (∀ g : FreeGroup β, g ≠ 1 →
          Tendsto (fun j => ({v | FreeGroup.lift (σ j) g v = v}.ncard : ℝ) / n j) atTop (𝓝 0)) ∧
        ∀ j, ∀ S : Finset (RowGroup (unionRows fun k => modelRows fun i => σ j (u k i))),
          Subgroup.closure
            (S : Set (RowGroup (unionRows fun k => modelRows fun i => σ j (u k i)))) = ⊤ →
          η * (Nat.card κ * n j) < S.card := by
  obtain ⟨α, h0, h1, H⟩ := exists_models
  refine ⟨α / 100, by linarith, fun β κ _ _ _ u => ?_⟩
  obtain ⟨n, σ, hn, hfix, hall⟩ := H β κ u
  refine ⟨n, σ, hn, hfix, fun j S hS => ?_⟩
  obtain ⟨h2, h3⟩ := hall j
  have h6 := rankBound_union (fun k => modelRows fun i => σ j (u k i)) h0 h1
    (by rw [natCard_fin_cast]; exact h2) (fun k => by rw [natCard_fin_cast]; exact (h3 k).2)
    (fun k => (h3 k).1) S hS
  rw [natCard_fin_cast] at h6
  have h7 : α / 100 * ((Nat.card κ : ℝ) * n j) = α * (Nat.card κ * n j) / 100 := by ring
  exact h7.trans_lt h6

end TreeableNotStronglyTreeable.FixedPrice

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CyclicMeasureFreeFactors.Exchange
public import CyclicMeasureFreeFactors.Odometer

/-!
# Intervals with levels from an odometer

An odometer cuts every orbit of `⟨g⟩` into blocks of length `2 ^ (K l)`, for every `l`; the blocks of the
number `l + 1` consist of blocks of the number `l`. Given are finitely many elements `q j` of the group.

* The block of `x` with the number `l` is *marked* (`mark`) if the residue of `x` modulo `2 ^ (K l + l)` is
  smaller than `2 ^ (K l)`.
* A point `x` is a *candidate* for `l` (`cand`) if all points `q j • x` lie in marked blocks with the number
  `l + 1`, at least `r` steps away from both ends.
* A block with the number `l` is *bad* (`bad`) if it has no candidate that is at least `r` steps away from
  both ends.
* `act l x`: the block of `x` with the number `l + 1` is marked or contains a bad block with the number `l`.

If only finitely many `l` have `act l x`, the level of `x` is the least number `l` above all of them, and the
interval of `x` is its block with the number `l`. Then the interval is not bad, so it has a candidate, and
the points `q j • v` of the first candidate `v` have a higher level. This gives `LevelData`
(`Odometer.levelData`).
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

namespace Odometer

variable {Γ : Type*} [Group Γ] {g : Γ} {X : Type*} [MulAction Γ X] (O : Odometer g X)

/-! ## Blocks -/

theorem res_smul_of_mem {m : ℕ} {x : X} {i : ℤ} (h0 : 0 ≤ (O.res m x : ℤ) + i)
    (h1 : (O.res m x : ℤ) + i < 2 ^ m) : (O.res m (g ^ i • x) : ℤ) = O.res m x + i := by
  rw [O.res_smul, Int.emod_eq_of_lt h0 h1]

theorem bounds_mono {m m' : ℕ} (hm : m ≤ m') {x : X} {i : ℤ} (h0 : 0 ≤ (O.res m x : ℤ) + i)
    (h1 : (O.res m x : ℤ) + i < 2 ^ m) :
    0 ≤ (O.res m' x : ℤ) + i ∧ (O.res m' x : ℤ) + i < 2 ^ m' := by
  have h4 : 2 ^ m' = 2 ^ m * 2 ^ (m' - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 2 ^ m * q + O.res m x = O.res m' x ∧ q < 2 ^ (m' - m) := by
    refine ⟨O.res m' x / 2 ^ m, ?_, ?_⟩
    · rw [← O.res_mod hm x]
      exact Nat.div_add_mod _ _
    · refine Nat.div_lt_of_lt_mul ?_
      rw [← h4]
      exact O.res_lt m' x
  have h5 : 2 ^ m * q + 2 ^ m ≤ 2 ^ m' := by
    rw [h4, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hq2
  have h6 : (2 : ℤ) ^ m * q + O.res m x = O.res m' x := by exact_mod_cast hq1
  have h7 : (2 : ℤ) ^ m * q + 2 ^ m ≤ 2 ^ m' := by exact_mod_cast h5
  have h8 : (0 : ℤ) ≤ 2 ^ m * q := by positivity
  constructor <;> linarith

/-- Two points lie in the same block of length `2 ^ m`. -/
def Same (m : ℕ) (x y : X) : Prop :=
  ∃ i : ℤ, y = g ^ i • x ∧ 0 ≤ (O.res m x : ℤ) + i ∧ (O.res m x : ℤ) + i < 2 ^ m

variable {O}

theorem Same.symm {m : ℕ} {x y : X} (h : O.Same m x y) : O.Same m y x := by
  obtain ⟨i, rfl, h0, h1⟩ := h
  have h3 : (O.res m x : ℤ) < 2 ^ m := by exact_mod_cast O.res_lt m x
  refine ⟨-i, by rw [smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul], ?_, ?_⟩
  · rw [O.res_smul_of_mem h0 h1, add_neg_cancel_right]
    exact Int.natCast_nonneg _
  · rw [O.res_smul_of_mem h0 h1, add_neg_cancel_right]
    exact h3

theorem Same.mono {m m' : ℕ} (hm : m ≤ m') {x y : X} (h : O.Same m x y) : O.Same m' x y := by
  obtain ⟨i, rfl, h0, h1⟩ := h
  exact ⟨i, rfl, O.bounds_mono hm h0 h1⟩

/-- The point number `j` of a block does not depend on the point that is used to name the block. -/
theorem Same.smul_eq {m : ℕ} {x y : X} (h : O.Same m x y) (j : ℤ) :
    g ^ (j - (O.res m y : ℤ)) • y = g ^ (j - (O.res m x : ℤ)) • x := by
  obtain ⟨i, rfl, h0, h1⟩ := h
  have h2 : j - ((O.res m x : ℤ) + i) + i = j - (O.res m x : ℤ) := by ring
  rw [O.res_smul_of_mem h0 h1, smul_smul, ← zpow_add, h2]

variable (O)

/-! ## Marked blocks, candidates, bad blocks -/

/-- The block of `x` with the number `l` is marked. -/
def mark (K l : ℕ) (x : X) : Prop := O.res (K * l + l) x < 2 ^ (K * l)

theorem mark_of_same {K l : ℕ} {x y : X} (h : O.Same (K * l) x y) (hx : O.mark K l x) : O.mark K l y := by
  obtain ⟨i, rfl, h0, h1⟩ := h
  have h2 := O.res_mod (Nat.le_add_right (K * l) l) x
  rw [Nat.mod_eq_of_lt hx] at h2
  have h3 := O.bounds_mono (Nat.le_add_right (K * l) l) h0 h1
  have h4 : (O.res (K * l + l) (g ^ i • x) : ℤ) < 2 ^ (K * l) := by
    rw [O.res_smul_of_mem h3.1 h3.2, h2]
    exact h1
  have h5 : O.res (K * l + l) (g ^ i • x) < 2 ^ (K * l) := by exact_mod_cast h4
  exact h5

variable (K r : ℕ) {d : ℕ} (q : Fin d → Γ)

/-- The residues of the points of a marked block that are at least `r` steps away from both ends. -/
def middle (l : ℕ) : Finset ℕ := Finset.Ico r (2 ^ (K * (l + 1)) - r)

/-- All points `q j • x` lie in marked blocks with the number `l + 1`, away from the ends. -/
def cand (l : ℕ) (x : X) : Prop := ∀ j : Fin d, O.res (K * (l + 1) + (l + 1)) (q j • x) ∈ middle K r l

/-- The block of `x` with the number `l` has no candidate away from the ends. -/
def bad (l : ℕ) (x : X) : Prop :=
  ∀ i : ℕ, r ≤ i → i + r < 2 ^ (K * l) → ¬ O.cand K r q l (g ^ ((i : ℤ) - (O.res (K * l) x : ℤ)) • x)

/-- The block of `x` with the number `l + 1` is marked or contains a bad block with the number `l`. -/
def act (l : ℕ) (x : X) : Prop :=
  O.mark K (l + 1) x ∨ ∃ i : ℕ, i < 2 ^ (K * (l + 1)) ∧
    O.bad K r q l (g ^ ((i : ℤ) - (O.res (K * (l + 1)) x : ℤ)) • x)

theorem act_of_same {l : ℕ} {x y : X} (h : O.Same (K * (l + 1)) x y) (hx : O.act K r q l x) :
    O.act K r q l y := by
  rcases hx with h1 | ⟨i, hi, h1⟩
  · exact Or.inl (O.mark_of_same h h1)
  · exact Or.inr ⟨i, hi, by rw [h.smul_eq]; exact h1⟩

/-- Only finitely many `l` have `act l x`. -/
def good (x : X) : Prop := ∃ l, ∀ l' ≥ l, ¬ O.act K r q l' x

/-- The least number above all `l` with `act l x`. -/
noncomputable def lev (x : X) : ℕ := sInf {l | ∀ l' ≥ l, ¬ O.act K r q l' x}

variable {O K r q}

theorem not_act_of_lev_le {x : X} (h : O.good K r q x) {l : ℕ} (hl : O.lev K r q x ≤ l) :
    ¬ O.act K r q l x := by
  have h1 : ∀ l' ≥ O.lev K r q x, ¬ O.act K r q l' x :=
    Nat.sInf_mem (s := {l | ∀ l' ≥ l, ¬ O.act K r q l' x}) h
  exact h1 l hl

theorem act_of_lev_eq_succ {x : X} (h : O.good K r q x) {l : ℕ} (hl : O.lev K r q x = l + 1) :
    O.act K r q l x := by
  by_contra hcon
  have h1 : l ∈ {l | ∀ l' ≥ l, ¬ O.act K r q l' x} := by
    intro l' hl'
    rcases Nat.eq_or_lt_of_le hl' with h2 | h2
    · rw [← h2]
      exact hcon
    · exact not_act_of_lev_le h (by omega)
  have h2 : O.lev K r q x ≤ l := Nat.sInf_le h1
  omega

/-- All points of the interval of `x` have the level of `x`. -/
theorem lev_eq_of_same {x y : X} (hx : O.good K r q x) (hy : O.good K r q y)
    (h : O.Same (K * O.lev K r q x) x y) : O.lev K r q y = O.lev K r q x := by
  have h1 : O.lev K r q y ≤ O.lev K r q x := by
    refine Nat.sInf_le fun l' hl' hact => ?_
    have h2 : O.Same (K * (l' + 1)) x y := h.mono (Nat.mul_le_mul_left K (by omega))
    exact not_act_of_lev_le hx hl' (O.act_of_same K r q h2.symm hact)
  by_contra hne
  obtain ⟨l, hl⟩ : ∃ l, O.lev K r q x = l + 1 := ⟨O.lev K r q x - 1, by omega⟩
  have h3 := act_of_lev_eq_succ hx hl
  rw [hl] at h
  exact not_act_of_lev_le hy (by omega) (O.act_of_same K r q h h3)

variable (O K r q)

/-- The place of `x` in its interval. -/
noncomputable def idx (x : X) : ℕ := O.res (K * O.lev K r q x) x

/-- The place `i` in the interval of `x` can be chosen. -/
def choosable (i : ℕ) (x : X) : Prop :=
  r ≤ i ∧ i + r < 2 ^ (K * O.lev K r q x) ∧ O.cand K r q (O.lev K r q x) (g ^ i • x)

/-- The first place in the interval of `x` that can be chosen. -/
noncomputable def pick (x : X) : ℕ := sInf {i | O.choosable K r q i x}

variable {O K r q}

theorem choosable_pick {y : X} (hy : O.good K r q y) (h0 : O.idx K r q y = 0) :
    O.choosable K r q (O.pick K r q y) y := by
  refine Nat.sInf_mem (s := {i | O.choosable K r q i y}) ?_
  have h1 := not_act_of_lev_le hy le_rfl
  have h2 : ¬ O.bad K r q (O.lev K r q y) y := by
    intro hb
    refine h1 (Or.inr ⟨O.res (K * (O.lev K r q y + 1)) y, O.res_lt _ _, ?_⟩)
    rw [sub_self, zpow_zero, one_smul]
    exact hb
  simp only [bad, not_forall, not_not] at h2
  obtain ⟨i, hi, hi', hc⟩ := h2
  have h3 : O.res (K * O.lev K r q y) y = 0 := h0
  rw [h3, Nat.cast_zero, sub_zero, zpow_natCast] at hc
  exact ⟨i, hi, hi', hc⟩

theorem idx_next (hgood : ∀ x : X, O.good K r q x) {x : X} (hx : O.idx K r q x = 0) :
    O.idx K r q (g ^ 2 ^ (K * O.lev K r q x) • x) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, l = O.lev K r q x := ⟨_, rfl⟩
  have hx' : O.res (K * l) x = 0 := by rw [hl]; exact hx
  rw [← hl]
  obtain ⟨z, hz⟩ : ∃ z, z = g ^ 2 ^ (K * l) • x := ⟨_, rfl⟩
  have hz' : z = g ^ ((2 : ℤ) ^ (K * l)) • x := by
    rw [hz, ← zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hz]
  have h1 : O.res (K * l) z = 0 := by
    have h2 := O.res_smul (K * l) ((2 : ℤ) ^ (K * l)) x
    rw [← hz', hx', Nat.cast_zero, zero_add, Int.emod_self] at h2
    exact_mod_cast h2
  show O.res (K * O.lev K r q z) z = 0
  rcases le_or_gt (O.lev K r q z) l with h | h
  · rw [← O.res_mod (Nat.mul_le_mul_left K h) z, h1, Nat.zero_mod]
  · by_contra hne
    have h2 := O.res_mod (Nat.mul_le_mul_left K h.le) z
    rw [h1] at h2
    have h3 : 2 ^ (K * l) ≤ O.res (K * O.lev K r q z) z :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero h2)
    have h4 : (2 : ℤ) ^ (K * l) ≤ O.res (K * O.lev K r q z) z := by exact_mod_cast h3
    have h5 : (O.res (K * O.lev K r q z) z : ℤ) < 2 ^ (K * O.lev K r q z) := by
      exact_mod_cast O.res_lt (K * O.lev K r q z) z
    have h6 : (0 : ℤ) < 2 ^ (K * l) := by positivity
    have h7 : O.Same (K * O.lev K r q z) z x := by
      refine ⟨-(2 : ℤ) ^ (K * l), ?_, by linarith, by linarith⟩
      rw [hz', smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
    have h8 := lev_eq_of_same (hgood z) (hgood x) h7
    rw [← hl] at h8
    omega

theorem lev_lt_of_cand {y v : X} (hgood : ∀ x : X, O.good K r q x) {l : ℕ} (hl : O.lev K r q y ≤ l)
    (hv : O.cand K r q l v) (j : Fin d) {n : ℤ} (hn : |n| ≤ r) :
    O.lev K r q y < O.lev K r q ((g ^ n * q j) • v) := by
  have hj := Finset.mem_Ico.1 (hv j)
  have hn' := abs_le.1 hn
  have a1 : (r : ℤ) ≤ O.res (K * (l + 1) + (l + 1)) (q j • v) := by exact_mod_cast hj.1
  have a2 : (O.res (K * (l + 1) + (l + 1)) (q j • v) : ℤ) + r < 2 ^ (K * (l + 1)) := by
    have : O.res (K * (l + 1) + (l + 1)) (q j • v) + r < 2 ^ (K * (l + 1)) := by
      have := hj.2
      omega
    exact_mod_cast this
  have a3 : (2 : ℤ) ^ (K * (l + 1)) ≤ 2 ^ (K * (l + 1) + (l + 1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h1 := O.res_smul_of_mem (m := K * (l + 1) + (l + 1)) (x := q j • v) (i := n)
    (by linarith [hn'.1]) (by linarith [hn'.2])
  have h2 : O.mark K (l + 1) ((g ^ n * q j) • v) := by
    have h3 : (O.res (K * (l + 1) + (l + 1)) ((g ^ n * q j) • v) : ℤ) < 2 ^ (K * (l + 1)) := by
      rw [mul_smul, h1]
      linarith [hn'.2]
    have h4 : O.res (K * (l + 1) + (l + 1)) ((g ^ n * q j) • v) < 2 ^ (K * (l + 1)) := by
      exact_mod_cast h3
    exact h4
  by_contra hcon
  exact not_act_of_lev_le (hgood _) (l := l) (by omega) (Or.inl h2)

end Odometer

/-- **The intervals of an odometer as `LevelData`.** Every element of `Q` outside `⟨g⟩` is of the form
`g ^ n * q j` with `|n| ≤ r`. -/
noncomputable def Odometer.levelData {β : Type*} {g : FreeGroup β} {X : Type*} [MulAction (FreeGroup β) X]
    (O : Odometer g X) {K r d : ℕ} {q : Fin d → FreeGroup β} {Q : Set (FreeGroup β)}
    (hQ : ∀ p ∈ Q, p ∉ Subgroup.zpowers g → ∃ (j : Fin d) (n : ℤ), |n| ≤ r ∧ p = g ^ n * q j)
    (hgood : ∀ x : X, O.good K r q x) : LevelData g Q r X where
  lev := O.lev K r q
  len l := 2 ^ (K * l)
  idx := O.idx K r q
  pick := O.pick K r q
  idx_lt _ := O.res_lt _ _
  inside x i h0 h1 := by
    have h1' : (O.res (K * O.lev K r q x) x : ℤ) + i < 2 ^ (K * O.lev K r q x) := by
      have h3 : (O.res (K * O.lev K r q x) x : ℤ) + i < ((2 ^ (K * O.lev K r q x) : ℕ) : ℤ) := h1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h3
    have h2 : O.lev K r q (g ^ i • x) = O.lev K r q x :=
      Odometer.lev_eq_of_same (hgood _) (hgood _) ⟨i, rfl, h0, h1'⟩
    refine ⟨?_, h2⟩
    show (O.res (K * O.lev K r q (g ^ i • x)) (g ^ i • x) : ℤ) = _
    rw [h2]
    exact O.res_smul_of_mem h0 h1'
  next _ hx := Odometer.idx_next hgood hx
  le_pick y hy := (Odometer.choosable_pick (hgood y) hy).1
  pick_lt y hy := (Odometer.choosable_pick (hgood y) hy).2.1
  pick_good y hy p hp hpg := by
    obtain ⟨j, n, hn, rfl⟩ := hQ p hp hpg
    exact Odometer.lev_lt_of_cand hgood le_rfl (Odometer.choosable_pick (hgood y) hy).2.2 j hn

/-! ## Measurability -/

section Measurable

variable {X : Type*} [MeasurableSpace X]

theorem measurable_dep {P : ℕ → X → Prop} {n : X → ℕ} (hP : ∀ i, Measurable (P i)) (hn : Measurable n) :
    Measurable fun x => P (n x) x := by
  have h : (fun x => P (n x) x) = fun x => ∃ i : ℕ, n x = i ∧ P i x := by
    funext x
    exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, h1, h2⟩ => by rw [h1]; exact h2⟩
  rw [h]
  exact Measurable.exists fun i => (measurableSet_setOfPred.1 (hn (measurableSet_singleton i))).and (hP i)

theorem measurable_dep_nat {f : ℕ → X → ℕ} {n : X → ℕ} (hf : ∀ i, Measurable (f i)) (hn : Measurable n) :
    Measurable fun x => f (n x) x := by
  refine measurable_to_countable' fun c => measurableSet_setOfPred.2 ?_
  exact measurable_dep (P := fun i x => f i x = c)
    (fun i => measurableSet_setOfPred.1 (hf i (measurableSet_singleton c))) hn

theorem measurable_sInf_nat {P : ℕ → X → Prop} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x => sInf {i | P i x} := by
  refine measurable_to_countable' fun c => ?_
  have h : (fun x => sInf {i | P i x}) ⁻¹' {c} =
      {x | (P c x ∧ ∀ i : ℕ, i < c → ¬ P i x) ∨ (c = 0 ∧ ∀ i, ¬ P i x)} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hc'
      have hc : sInf {i | P i x} = c := hc'
      by_cases hne : {i | P i x}.Nonempty
      · refine Or.inl ⟨?_, fun i hi hP' => ?_⟩
        · have := Nat.sInf_mem hne
          rw [hc] at this
          exact this
        · have := Nat.sInf_le (s := {i | P i x}) hP'
          omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine Or.inr ⟨?_, fun i hi => ?_⟩
        · rw [← hc, hne, Nat.sInf_empty]
        · have : i ∈ {i | P i x} := hi
          rw [hne] at this
          exact this
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra hlt
        exact h2 _ (not_le.1 hlt) (Nat.sInf_mem (s := {i | P i x}) ⟨c, h1⟩)
      · have : {i | P i x} = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [this, Nat.sInf_empty]
  rw [h]
  have h1 : Measurable fun x => ∀ i : ℕ, i < c → ¬ P i x :=
    Measurable.forall fun i => measurable_const.imp (hP i).not
  have h2 : Measurable fun x => ∀ i : ℕ, ¬ P i x := Measurable.forall fun i => (hP i).not
  exact measurableSet_setOfPred.2 (((hP c).and h1).or (measurable_const.and h2))

namespace Odometer

variable {Γ : Type*} [Group Γ] {g : Γ} [MulAction Γ X] {O : Odometer g X}
  (hres : ∀ m, Measurable (O.res m)) (hact : ∀ γ : Γ, Measurable fun x : X => γ • x)

include hres

theorem measurable_mark (K l : ℕ) : Measurable (O.mark K l) :=
  measurableSet_setOfPred.1 (hres (K * l + l) (MeasurableSet.of_discrete (s := {u : ℕ | u < 2 ^ (K * l)})))

include hact

theorem measurable_shift {P : X → Prop} (hP : Measurable P) (m : ℕ) (i : ℤ) :
    Measurable fun x => P (g ^ (i - (O.res m x : ℤ)) • x) :=
  measurable_dep (P := fun ρ x => P (g ^ (i - (ρ : ℤ)) • x)) (fun _ => hP.comp (hact _)) (hres m)

variable (K r : ℕ) {d : ℕ} (q : Fin d → Γ)

theorem measurable_cand (l : ℕ) : Measurable (O.cand K r q l) := by
  show Measurable fun x => ∀ j : Fin d, O.res (K * (l + 1) + (l + 1)) (q j • x) ∈ middle K r l
  exact Measurable.forall fun j => measurableSet_setOfPred.1
    (((hres (K * (l + 1) + (l + 1))).comp (hact (q j)))
      (MeasurableSet.of_discrete (s := {u : ℕ | u ∈ middle K r l})))

theorem measurable_bad (l : ℕ) : Measurable (O.bad K r q l) := by
  show Measurable fun x => ∀ i : ℕ, r ≤ i → i + r < 2 ^ (K * l) →
    ¬ O.cand K r q l (g ^ ((i : ℤ) - (O.res (K * l) x : ℤ)) • x)
  exact Measurable.forall fun i => measurable_const.imp (measurable_const.imp
    (measurable_shift hres hact (measurable_cand hres hact K r q l) (K * l) i).not)

theorem measurable_act (l : ℕ) : Measurable (O.act K r q l) := by
  show Measurable fun x => O.mark K (l + 1) x ∨ ∃ i : ℕ, i < 2 ^ (K * (l + 1)) ∧
    O.bad K r q l (g ^ ((i : ℤ) - (O.res (K * (l + 1)) x : ℤ)) • x)
  exact (measurable_mark hres K (l + 1)).or (Measurable.exists fun i => measurable_const.and
    (measurable_shift hres hact (measurable_bad hres hact K r q l) (K * (l + 1)) i))

theorem measurable_good : Measurable (O.good K r q) := by
  show Measurable fun x => ∃ l, ∀ l' ≥ l, ¬ O.act K r q l' x
  exact Measurable.exists fun _ => Measurable.forall fun l' => measurable_const.imp
    (measurable_act hres hact K r q l').not

theorem measurable_lev : Measurable (O.lev K r q) :=
  measurable_sInf_nat (P := fun l x => ∀ l' ≥ l, ¬ O.act K r q l' x) fun _ => Measurable.forall fun l' => measurable_const.imp
    (measurable_act hres hact K r q l').not

theorem measurable_idx : Measurable (O.idx K r q) :=
  measurable_dep_nat (f := fun l => O.res (K * l)) (fun l => hres (K * l))
    (measurable_lev hres hact K r q)

theorem measurable_pick : Measurable (O.pick K r q) :=
  measurable_sInf_nat (P := fun i x => O.choosable K r q i x) fun i => measurable_dep
    (n := O.lev K r q) (P := fun l x => r ≤ i ∧ i + r < 2 ^ (K * l) ∧ O.cand K r q l (g ^ i • x))
    (fun l => measurable_const.and (measurable_const.and
      ((measurable_cand hres hact K r q l).comp (hact _)))) (measurable_lev hres hact K r q)

end Odometer

end Measurable

end CyclicMeasureFreeFactors

import GroupApproximation.Taut.Cusp.Frame
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Set.Finite.Lemmas

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Elements with an axis

Let `Γ` be a discrete subgroup of a group of rank one, and let `P` be the stabiliser of a point at
infinity.

* If `Γ ∩ P` contains an element whose level is not 0, it contains no wild element of level 0
  (`not_wild_of_lev_pos`). For the conjugates of the second by the powers of the first stay bounded.
* The powers of an element with a level different from 0 bring the points of its rays back to a
  compact set (`exists_pow_mem`).

Both facts are well known.
-/

open Filter Set Topology

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- `Γ` has only finitely many elements in each compact set. -/
def Sparse (Γ : Subgroup G) : Prop := ∀ C : Set G, IsCompact C → {γ | γ ∈ Γ ∧ γ ∈ C}.Finite

namespace CuspFrame

variable (F : CuspFrame G)

theorem gauge_conj_pow_le {q : G} (hq : q ∈ F.P) (ht : 0 < F.lev q) {v : G} (hv : v ∈ F.flat)
    (j : ℕ) : q ^ j * v * (q ^ j)⁻¹ ∈ F.flat ∧ F.gauge (q ^ j * v * (q ^ j)⁻¹) ≤
      2 * (F.gauge (q * F.a (-F.lev q)) / (1 - Real.exp (-F.lev q))) +
        Real.exp (-(j * F.lev q)) * F.gauge v := by
  obtain ⟨hu, hB⟩ := F.gauge_pow_le hq ht j
  obtain ⟨u, hu'⟩ : ∃ u, u = q ^ j * F.a (-(j * F.lev q)) := ⟨_, rfl⟩
  rw [← hu'] at hu hB
  have hw := F.conj_a_mem_flat hv (j * F.lev q)
  have e : q ^ j * v * (q ^ j)⁻¹ =
      u * (F.a (j * F.lev q) * v * F.a (-(j * F.lev q))) * u⁻¹ := by
    rw [hu', F.a_neg]
    group
  rw [e]
  have hui := F.flat.inv_mem hu
  refine ⟨F.flat.mul_mem (F.flat.mul_mem hu hw) hui, ?_⟩
  have h1 := F.gauge_mul_le (F.flat.mul_mem hu hw) hui
  have h2 := F.gauge_mul_le hu hw
  rw [F.gauge_conj v hv.1 hv.2] at h2
  rw [F.gauge_inv u hu.1 hu.2] at h1
  linarith

/-- **No parabolic element beside an element with an axis.** -/
theorem not_wild_of_lev_pos {Γ : Subgroup G} (hΓ : Sparse Γ) {q u : G} (hqΓ : q ∈ Γ)
    (hq : q ∈ F.P) (ht : 0 < F.lev q) (huΓ : u ∈ Γ) (hu : u ∈ F.flat) : ¬ Wild u := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (F.gauge (q * F.a (-F.lev q)) / (1 - Real.exp (-F.lev q))) :=
    ⟨_, rfl⟩
  have key : ∀ v ∈ F.flat, ∀ j : ℕ, q ^ j * v * (q ^ j)⁻¹ ∈ F.flat ∧
      F.gauge (q ^ j * v * (q ^ j)⁻¹) ≤ B + Real.exp (-(j * F.lev q)) * F.gauge v :=
    fun v hv j => hB ▸ F.gauge_conj_pow_le hq ht hv j
  have hmem : ∀ j : ℕ, q ^ j * u * (q ^ j)⁻¹ ∈
      {γ | γ ∈ Γ ∧ γ ∈ {x | x ∈ F.flat ∧ F.gauge x ≤ B + F.gauge u}} := fun j => by
    have h1 := key u hu j
    refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.pow_mem hqΓ j) huΓ) (Γ.inv_mem (Γ.pow_mem hqΓ j)), h1.1,
      h1.2.trans (add_le_add le_rfl (mul_le_of_le_one_left (F.gauge_nonneg u) ?_))⟩
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg j.cast_nonneg ht.le
  obtain ⟨i, j, hij, h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem
    (hΓ _ (F.isCompact_ball (B + F.gauge u)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hcomm : Commute (q ^ (m + 1)) u := by
    have h1 : q ^ (i + m + 1) = q ^ i * q ^ (m + 1) := by rw [← pow_add, add_assoc]
    have h2 : q ^ i * u * (q ^ i)⁻¹ = q ^ i * (q ^ (m + 1) * u * (q ^ (m + 1))⁻¹) * (q ^ i)⁻¹ := by
      rw [h, h1]
      group
    have h3 : u = q ^ (m + 1) * u * (q ^ (m + 1))⁻¹ := mul_left_cancel (mul_right_cancel h2)
    exact (eq_mul_inv_iff_mul_eq.1 h3).symm
  have hbound : ∀ k : ℤ, F.gauge (u ^ k) ≤ B := fun k => by
    have hk : u ^ k ∈ F.flat := F.flat.zpow_mem hu k
    have h1 : ∀ l : ℕ, F.gauge (u ^ k) ≤
        B + Real.exp (-(((m + 1) * l : ℕ) * F.lev q)) * F.gauge (u ^ k) := fun l => by
      have h2 := (key _ hk ((m + 1) * l)).2
      have h3 : q ^ ((m + 1) * l) * u ^ k * (q ^ ((m + 1) * l))⁻¹ = u ^ k := by
        rw [pow_mul]
        exact mul_inv_eq_of_eq_mul ((hcomm.pow_left l).zpow_right k).eq
      rwa [h3] at h2
    have h4 : Tendsto (fun l : ℕ => B + Real.exp (-(((m + 1) * l : ℕ) * F.lev q)) *
        F.gauge (u ^ k)) atTop (𝓝 (B + 0 * F.gauge (u ^ k))) := by
      have h5 : Tendsto (fun l : ℕ => (m + 1) * l) atTop atTop :=
        tendsto_id.const_mul_atTop' (Nat.succ_pos m)
      have h6 : Tendsto (fun l : ℕ => (((m + 1) * l : ℕ) : ℝ) * F.lev q) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp h5).atTop_mul_const ht
      exact tendsto_const_nhds.add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h6).mul_const _)
    have h5 := ge_of_tendsto' h4 h1
    linarith
  intro hw
  obtain ⟨k, hk⟩ := hw _ (F.isCompact_ball B)
  exact hk ⟨F.flat.zpow_mem hu k, hbound k⟩

/-- **The powers of an element with an axis bring its rays back.** -/
theorem exists_pow_mem {t₀ T R : ℝ} (ht₀ : 0 < t₀) {q : G} (hq : q ∈ F.P) (h1 : t₀ ≤ F.lev q)
    (h2 : F.lev q ≤ T) (h3 : F.gauge (q * F.a (-F.lev q)) ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j : ℕ, ∃ u ∈ {u | u ∈ F.flat ∧ F.gauge u ≤ R / (1 - Real.exp (-t₀))}, ∃ b ∈ Icc 0 T,
      q ^ j * F.a (-s) = u * F.a b := by
  have ht : 0 < F.lev q := ht₀.trans_le h1
  obtain ⟨hu, hB⟩ := F.gauge_pow_le hq ht ⌈s / F.lev q⌉₊
  refine ⟨⌈s / F.lev q⌉₊, _, ⟨hu, hB.trans ?_⟩, ⌈s / F.lev q⌉₊ * F.lev q - s, ⟨?_, ?_⟩, ?_⟩
  · have h4 : Real.exp (-F.lev q) ≤ Real.exp (-t₀) := Real.exp_le_exp.2 (neg_le_neg h1)
    have h5 : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht₀)
    exact div_le_div₀ ((F.gauge_nonneg _).trans h3) h3 (by linarith) (by linarith)
  · rw [sub_nonneg, ← div_le_iff₀ ht]
    exact Nat.le_ceil _
  · have h4 := (Nat.ceil_lt_add_one (div_nonneg hs ht.le)).le
    have h5 := mul_le_mul_of_nonneg_right h4 ht.le
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h5
    linarith
  · rw [mul_assoc, ← F.a_add]
    congr 2
    ring

end CuspFrame

end GroupApproximation.Taut.Cusp

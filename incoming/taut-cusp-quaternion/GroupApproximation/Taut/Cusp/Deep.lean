import GroupApproximation.Taut.Cusp.Cover
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.QuotientGroup

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Deep points of a cusp

Let `Γ` be a discrete subgroup without torsion of a group of rank one with a `CuspFrame`.

* Deep in a cusp there are elements as short as we like (`exists_deep`). A single parabolic element
  need not get short, since it may rotate; but among its first powers two are close to each other.
* So points of a cusp that lie over a compact set are not deep (`exists_depth_le`).
* If at some point elements are short that belong to two cusps, the cusps are the same
  (`IsTight.mem_P_of_short`).
-/

open Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem Wild.pow_ne_one {γ : G} (h : Wild γ) {k : ℕ} (hk : 0 < k) : γ ^ k ≠ 1 := fun h1 => by
  have h2 : IsOfFinOrder γ := isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, h1⟩
  obtain ⟨j, hj⟩ := h _ (finite_zpowers.2 h2).isCompact
  exact hj (Subgroup.zpow_mem_zpowers γ j)

namespace CuspFrame

variable (F : CuspFrame G)

theorem gauge_pow_le_mul {w : G} (hw : w ∈ F.flat) (k : ℕ) :
    F.gauge (w ^ k) ≤ k * F.gauge w := by
  induction k with
  | zero => rw [pow_zero, F.gauge_one, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [pow_succ]
    refine (F.gauge_mul_le (F.flat.pow_mem hw k) hw).trans ?_
    push_cast
    linarith

/-- Among many elements of a compact set two are close to each other. -/
theorem exists_close [IsTopologicalGroup G] {B : Set G} (hB : IsCompact B) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ f : ℕ → G, (∀ i, i ≤ N → f i ∈ B) →
      ∃ i j, i < j ∧ j ≤ N ∧ F.size ((f i)⁻¹ * f j) < c := by
  have hU : {g | F.size g < c} ∈ 𝓝 (1 : G) :=
    (isOpen_lt F.continuous_size continuous_const).mem_nhds (by
      change F.size 1 < c
      rwa [F.size_one])
  obtain ⟨V, hV, hVU⟩ := exists_nhds_split_inv hU
  have hV' : V⁻¹ ∈ 𝓝 (1 : G) := inv_mem_nhds_one G hV
  obtain ⟨t, -, ht⟩ := hB.elim_nhds_subcover (fun b => b • V⁻¹) fun b _ => by
    have h1 := (smul_mem_nhds_smul_iff b).2 hV'
    rwa [smul_eq_mul, mul_one] at h1
  refine ⟨t.card, fun f hf => ?_⟩
  have h1 : ∀ i ∈ Finset.range (t.card + 1), ∃ b ∈ t, f i ∈ b • V⁻¹ := fun i hi => by
    obtain ⟨b, hb, h2⟩ := mem_iUnion₂.1 (ht (hf i (Finset.mem_range_succ_iff.1 hi)))
    exact ⟨b, hb, h2⟩
  choose! φ hφ hφ' using h1
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; exact Nat.lt_succ_self _) hφ
  have key : ∀ i ∈ Finset.range (t.card + 1), ∀ j ∈ Finset.range (t.card + 1), φ i = φ j →
      F.size ((f i)⁻¹ * f j) < c := fun i hi j hj e => by
    obtain ⟨v, hv, hv'⟩ := hφ' i hi
    obtain ⟨w, hw, hw'⟩ := hφ' j hj
    have hv1 : φ i * v = f i := hv'
    have hw1 : φ j * w = f j := hw'
    have h2 := hVU v⁻¹ hv w⁻¹ hw
    have h3 : (f i)⁻¹ * f j = v⁻¹ / w⁻¹ := by
      rw [← hv1, ← hw1, ← e, div_eq_mul_inv]
      group
    rw [h3]
    exact h2
  rcases lt_or_gt_of_ne hij with h2 | h2
  · exact ⟨i, j, h2, Finset.mem_range_succ_iff.1 hj, key i hi j hj e⟩
  · exact ⟨j, i, h2, Finset.mem_range_succ_iff.1 hi, key j hj i hi e.symm⟩

/-- **Deep in a cusp there are elements as short as we like.** -/
theorem exists_deep [IsTopologicalGroup G] (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ s₀, 0 ≤ s₀ ∧ ∀ w ∈ F.flat, F.gauge w ≤ R → ∀ s, s₀ ≤ s →
      ∃ j : ℕ, 0 < j ∧ ∀ k ∈ F.K, F.size (k⁻¹ * (F.a s * w ^ j * F.a (-s)) * k) < c := by
  obtain ⟨c₁, hc₁, hK⟩ := F.exists_size_conj_le F.isCompact_K (half_pos hc)
  obtain ⟨N, hN⟩ := F.exists_close (F.isCompact_ball 1) hc₁
  have hs₀ : 0 ≤ N * max R 0 := mul_nonneg N.cast_nonneg (le_max_right _ _)
  refine ⟨N * max R 0, hs₀, fun w hw hwR s hs => ?_⟩
  obtain ⟨i, j, hij, -, h⟩ := hN (fun i => F.a s * w ^ i * F.a (-s)) fun i hi => by
    refine ⟨F.conj_a_mem_flat (F.flat.pow_mem hw i) s, ?_⟩
    have h1 := F.flat.pow_mem hw i
    rw [F.gauge_conj _ h1.1 h1.2]
    have h2 : F.gauge (w ^ i) ≤ N * max R 0 := (F.gauge_pow_le_mul hw i).trans
      (mul_le_mul (Nat.cast_le.2 hi) (hwR.trans (le_max_left _ _)) (F.gauge_nonneg w)
        N.cast_nonneg)
    have h3 : F.gauge (w ^ i) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    calc Real.exp (-s) * F.gauge (w ^ i) ≤ Real.exp (-s) * Real.exp s :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨m + 1, Nat.succ_pos m, fun k hk => (hK _ ?_ k hk).trans_lt (half_lt_self hc)⟩
  have e : (F.a s * w ^ i * F.a (-s))⁻¹ * (F.a s * w ^ (i + m + 1) * F.a (-s)) =
      F.a s * w ^ (m + 1) * F.a (-s) := by
    rw [add_assoc, pow_add w i, F.a_neg]
    group
  rw [← e]
  exact h.le

/-- Over a compact set the elements of `Γ` other than `1` are not short. -/
theorem exists_isThick [IsTopologicalGroup G] {Γ : Subgroup G} (hΓ : Sparse Γ) {C : Set G}
    (hC : IsCompact C) : ∃ c, 0 < c ∧ ∀ x ∈ C, IsThick Γ {g | F.size g < c} x := by
  obtain ⟨R, hR, h⟩ := exists_forall_le (hΓ.finite_near hC (F.isCompact_size 1))
    (φ := fun γ R => γ ≠ 1 → ∀ x ∈ C, 1 ≤ R * F.size (x⁻¹ * γ * x))
    (fun γ R R' hRR h1 hγ x hx => (h1 hγ x hx).trans (mul_le_mul_of_nonneg_right hRR (by
      refine (F.isSize.size_pos _ fun h2 => hγ ?_).le
      rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h2))) (by
    intro γ _
    rcases C.eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, fun _ x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · by_cases hγ : γ = 1
      · exact ⟨0, fun h1 => absurd hγ h1⟩
      · obtain ⟨x₀, -, hmin⟩ := hC.exists_isMinOn hne (F.continuous_size.comp
          ((continuous_inv.mul continuous_const).mul continuous_id) :
            Continuous fun x : G => F.size (x⁻¹ * γ * x)).continuousOn
        have hpos : 0 < F.size (x₀⁻¹ * γ * x₀) := F.isSize.size_pos _ fun h2 => hγ (by
          rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h2)
        refine ⟨(F.size (x₀⁻¹ * γ * x₀))⁻¹, fun _ x hx => ?_⟩
        have h3 : F.size (x₀⁻¹ * γ * x₀) ≤ F.size (x⁻¹ * γ * x) := hmin hx
        have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)
        rwa [inv_mul_cancel₀ hpos.ne'] at h4)
  have hR1 : 0 < R + 1 := by linarith
  refine ⟨min 1 (1 / (R + 1)), lt_min one_pos (one_div_pos.2 hR1), fun x hx γ hγ hlt => ?_⟩
  by_contra hγ1
  have h1 : F.size (x⁻¹ * γ * x) < min 1 (1 / (R + 1)) := hlt
  have h2 := h γ ⟨hγ, x, hx, (h1.trans_le (min_le_left _ _)).le⟩ hγ1 x hx
  have h3 := (lt_div_iff₀ hR1).1 (h1.trans_le (min_le_right _ _))
  have h4 : 0 < F.size (x⁻¹ * γ * x) := by
    by_contra h5
    linarith [mul_nonpos_of_nonneg_of_nonpos hR (not_lt.1 h5)]
  linarith

variable {F} {Γ : Subgroup G}

/-- At a point of depth `s` some power of the element of the gate is short. -/
theorem IsGate.exists_short [IsTopologicalGroup G] (hw : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ) {c c' R s₀ : ℝ}
    (hR : ∀ u, F.size u ≤ c → u ∈ F.flat → F.gauge u ≤ R)
    (hs₀ : ∀ w ∈ F.flat, F.gauge w ≤ R → ∀ s, s₀ ≤ s →
      ∃ j : ℕ, 0 < j ∧ ∀ k ∈ F.K, F.size (k⁻¹ * (F.a s * w ^ j * F.a (-s)) * k) < c')
    {b : G} (hb : F.IsGate Γ c b) {s : ℝ} (hs : s₀ ≤ s) {k : G} (hk : k ∈ F.K) :
    ∃ γ ∈ Γ, γ ≠ 1 ∧ b⁻¹ * γ * b ∈ F.flat ∧
      F.size ((b * F.a (-s) * k)⁻¹ * γ * (b * F.a (-s) * k)) < c' := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hb
  obtain ⟨j, hj, h5⟩ := hs₀ _ h3 (hR _ h4 h3) s hs
  have h6 := conj_zpow' b γ (j : ℤ)
  rw [zpow_natCast, zpow_natCast] at h6
  refine ⟨γ ^ j, Γ.pow_mem h1 j, (hw γ h1 h2).pow_ne_one hj, ?_, ?_⟩
  · rw [← h6]
    exact F.flat.pow_mem h3 j
  · have e : (b * F.a (-s) * k)⁻¹ * γ ^ j * (b * F.a (-s) * k) =
        k⁻¹ * (F.a s * (b⁻¹ * γ * b) ^ j * F.a (-s)) * k := by
      rw [h6, F.a_neg]
      group
    rw [e]
    exact h5 k hk

theorem exists_gauge_gate_le (c : ℝ) :
    ∃ R, ∀ u, F.size u ≤ c → u ∈ F.flat → F.gauge u ≤ R := by
  obtain ⟨R, hR⟩ := F.exists_gauge_le _ (F.isCompact_size c)
  exact ⟨R, fun u hu hf => hR u hu hf.1 hf.2⟩

/-- **Points of a cusp over a compact set are not deep.** -/
theorem exists_depth_le [IsTopologicalGroup G] (hΓ : Sparse Γ) (hw : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ)
    {E : Set G} (hE : IsCompact E) (c : ℝ) :
    ∃ s₀, 0 ≤ s₀ ∧ ∀ b, F.IsGate Γ c b → ∀ s, ∀ k ∈ F.K, ∀ η ∈ Γ,
      η * (b * F.a (-s) * k) ∈ E → s ≤ s₀ := by
  obtain ⟨c', hc', hthick⟩ := F.exists_isThick hΓ hE
  obtain ⟨R, hR⟩ := exists_gauge_gate_le (F := F) c
  obtain ⟨s₀, h0, hs₀⟩ := F.exists_deep R hc'
  refine ⟨s₀, h0, fun b hb s k hk η hη hx => ?_⟩
  by_contra hs
  obtain ⟨γ, h1, h2, -, h3⟩ := hb.exists_short hw hR hs₀ (not_le.1 hs).le hk
  have e : (η * (b * F.a (-s) * k))⁻¹ * (η * γ * η⁻¹) * (η * (b * F.a (-s) * k)) =
      (b * F.a (-s) * k)⁻¹ * γ * (b * F.a (-s) * k) := by group
  have h4 := hthick _ hx (η * γ * η⁻¹) (Γ.mul_mem (Γ.mul_mem hη h1) (Γ.inv_mem hη)) (by
    change F.size _ < c'
    rwa [e])
  rw [mul_inv_eq_one, mul_eq_left] at h4
  exact h2 h4

/-- **Two cusps with short elements at the same point are the same.** -/
theorem IsTight.mem_P_of_short [IsTopologicalGroup G] (h : F.IsTight Γ) {x y y' γ γ' : G}
    (hγ : γ ∈ Γ) (hγ1 : γ ≠ 1) (hf : y⁻¹ * γ * y ∈ F.flat) (hs : F.size (x⁻¹ * γ * x) ≤ F.ε)
    (hγ' : γ' ∈ Γ) (hγ1' : γ' ≠ 1) (hf' : y'⁻¹ * γ' * y' ∈ F.flat)
    (hs' : F.size (x⁻¹ * γ' * x) ≤ F.ε) : y⁻¹ * y' ∈ F.P := by
  obtain ⟨α, hα, hα1, -, hcomm⟩ := F.isSize.exists_shortest
    (h.sparse.finite_conj (F.isCompact_size F.ε) x) hγ hγ1 hs
  have key : ∀ y γ : G, γ ∈ Γ → γ ≠ 1 → y⁻¹ * γ * y ∈ F.flat → F.size (x⁻¹ * γ * x) ≤ F.ε →
      y⁻¹ * α * y ∈ F.P := fun y γ hγ hγ1 hf hs => by
    refine F.centre _ hf.1 ((h.wild γ hγ hγ1).conj y) _ ?_
    have e : ∀ u v : G, y⁻¹ * u * y * (y⁻¹ * v * y) = y⁻¹ * (u * v) * y := fun u v => by group
    rw [e, e, hcomm γ hγ hs]
  have h1 := F.flat_of_flat h.sparse hγ (h.wild γ hγ hγ1) hf hα (key y γ hγ hγ1 hf hs)
  exact F.mem_P_of_flat (h.wild α hα hα1) h1 (key y' γ' hγ' hγ1' hf' hs')

end CuspFrame

end GroupApproximation.Taut.Cusp

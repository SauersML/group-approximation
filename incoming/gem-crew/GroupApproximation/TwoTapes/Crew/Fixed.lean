import GroupApproximation.TwoTapes.CovSet
import GroupApproximation.TwoTapes.Hotel.Brouwer
import GroupApproximation.TwoTapes.Hotel.Weighing
import GroupApproximation.TwoTapes.Labels.Sift

/-!
# Some form stays where it is

Let `F` make a full symmetric list out of every full symmetric list, continuously, and let the form of `F X` depend only on
the form of `X`.  Then there is a full symmetric list `X` such that `F X` has the same form as `X` (`exists_same_form`).

The forms of the full symmetric lists make up a compact convex set in a space of finite dimension, so this is Brouwer's
theorem.  The map of the forms is continuous because the lists themselves make up a compact set.

`continuousOn_root`: the filling of a bounded list depends continuously on the list.
-/

open Matrix Filter Topology
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The full symmetric lists with a given number of members. -/
def fullLists (ι : Type*) [Fintype ι] (d : ℕ) : Set (ι → Mat d) := {X | LSym X ∧ Full X}

theorem norm_entry_le (x : Mat d) (a b : Fin d) : ‖x a b‖ ^ 2 ≤ d * msq x := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by
    rintro rfl
    exact a.elim0)
  have e : (d : ℝ) * msq x = ∑ a, ∑ b, ‖x a b‖ ^ 2 := by
    rw [msq]
    field_simp
  rw [e]
  exact (Finset.single_le_sum (f := fun b => ‖x a b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))

theorem continuous_entry (i : ι) (a b : Fin d) : Continuous fun X : ι → Mat d => X i a b :=
  (continuous_apply i).matrix_elem a b

theorem continuous_cov : Continuous fun X : ι → Mat d => cov X := by
  refine continuous_matrix fun p q => ?_
  show Continuous fun X : ι → Mat d => ∑ i, X i p.1 p.2 * star (X i q.1 q.2)
  exact continuous_finsetSum _ fun i _ => (continuous_entry i p.1 p.2).mul (continuous_entry i q.1 q.2).star

theorem continuous_gramR : Continuous fun X : ι → Mat d => gramR X := by
  refine continuous_matrix fun a b => ?_
  have e : (fun X : ι → Mat d => gramR X a b) = fun X => ∑ c, cov X (c, b) (c, a) := funext fun X => gramR_eq_cov X a b
  rw [e]
  exact continuous_finsetSum _ fun c _ => continuous_cov.matrix_elem (c, b) (c, a)

theorem fullLists_eq : fullLists ι d = (fun X : ι → Mat d => cov X) ⁻¹' fullSet d := by
  ext X
  exact mem_fullSet.symm

theorem fullLists_compact (ι : Type*) [Fintype ι] (d : ℕ) : IsCompact (fullLists ι d) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : Fin d => Set.pi Set.univ fun _ : Fin d =>
      Metric.closedBall (0 : ℂ) (d + 1 : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (ι → Mat d) _ (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) (d + 1 : ℝ)) := h1
  refine hbox.of_isClosed_subset ?_ fun X hX i _ a _ b _ => mem_closedBall_zero_iff.2 ?_
  · rw [fullLists_eq]
    exact (fullSet_closed d).preimage continuous_cov
  · have h1 : msq (X i) ≤ 1 :=
      (Finset.single_le_sum (f := fun i => msq (X i)) (fun _ _ => msq_nonneg _) (Finset.mem_univ i)).trans hX.2.lsq_le
    have h2 := norm_entry_le (X i) a b
    have h3 : (d : ℝ) * msq (X i) ≤ d * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [norm_nonneg (X i a b)]

/-- What depends on a list in a Lipschitz way depends on it continuously. -/
theorem continuousOn_of_msq_le {T : Type*} [TopologicalSpace T] {L : Set T} {F : T → Mat d} {G : T → κ → Mat d} {c : ℝ}
    (hG : ∀ k, ContinuousOn (fun X => G X k) L) (h : ∀ X ∈ L, ∀ Y ∈ L, msq (F X - F Y) ≤ c * lsq (G X - G Y)) :
    ContinuousOn F L := by
  intro Y hY
  show Tendsto (fun X => (F X : Fin d → Fin d → ℂ)) (𝓝[L] Y) (@nhds (Fin d → Fin d → ℂ) _ (F Y))
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  -- the length of `G X - G Y` tends to zero
  have h1 : Tendsto (fun X => d * (c * lsq (G X - G Y))) (𝓝[L] Y) (𝓝 0) := by
    have h2 : ∀ k, Tendsto (fun X => msq (G X k - G Y k)) (𝓝[L] Y) (𝓝 0) := fun k => by
      have h3 : Continuous fun x : Mat d => msq (x - G Y k) := by
        unfold msq
        refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_).div_const _
        exact (((continuous_id.matrix_elem a b).sub continuous_const).norm).pow 2
      have h4 := (h3.tendsto (G Y k)).comp (hG k Y hY)
      have h5 : msq (G Y k - G Y k) = 0 := by rw [sub_self, Labels.msq_zero]
      rwa [h5] at h4
    have h6 : Tendsto (fun X => lsq (G X - G Y)) (𝓝[L] Y) (𝓝 0) := by
      have h7 := tendsto_finsetSum Finset.univ fun k _ => h2 k
      rwa [Finset.sum_const_zero] at h7
    have h8 := (h6.const_mul c).const_mul (d : ℝ)
    rwa [mul_zero, mul_zero] at h8
  have h9 : Tendsto (fun X => F X a b - F Y a b) (𝓝[L] Y) (𝓝 0) := by
    have h10 : Tendsto (fun X => ‖F X a b - F Y a b‖ ^ 2) (𝓝[L] Y) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h1
      filter_upwards [self_mem_nhdsWithin] with X hX
      exact (norm_entry_le (F X - F Y) a b).trans (mul_le_mul_of_nonneg_left (h X hX Y hY) (Nat.cast_nonneg d))
    have h11 := (Real.continuous_sqrt.tendsto 0).comp h10
    rw [Real.sqrt_zero] at h11
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h11.congr fun X => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have h12 := h9.add_const (F Y a b)
  rw [zero_add] at h12
  exact h12.congr fun X => sub_add_cancel _ _

/-- The new member of the filling depends continuously on the list. -/
theorem continuousOn_root {T : Type*} [TopologicalSpace T] {L : Set T} {V : T → κ → Mat d} {η : ℝ} (h0 : 0 < η)
    (h1 : η ≤ 1) (hV : ∀ k, ContinuousOn (fun X => V X k) L) (hB : ∀ X ∈ L, Bdd (V X)) :
    ContinuousOn (fun X => root η (gramR (V X))) L := by
  refine continuousOn_of_msq_le (c := 1 / η) hV fun X hX Y hY => ?_
  obtain ⟨a1, a2, a3⟩ := root_spec (hB X hX) h0.le h1
  obtain ⟨b1, b2, b3⟩ := root_spec (hB Y hY) h0.le h1
  have h2 := msq_sqrt_sub_le a1 b1 a3 b3 (Real.sqrt_nonneg η)
  have e1 : (2 * √η) ^ 2 = 4 * η := by
    rw [mul_pow, Real.sq_sqrt h0.le]
    norm_num
  have e2 : 1 - (1 - η) • gramR (V X) - (1 - (1 - η) • gramR (V Y)) = (-(1 - η)) • (gramR (V X) - gramR (V Y)) := by module
  rw [a2, b2, e1, e2, Labels.msq_real_smul] at h2
  have h3 := mnorm_gramR_sub_le (hB X hX) (hB Y hY)
  have h4 : (-(1 - η)) ^ 2 ≤ 1 := by nlinarith
  have h5 : (-(1 - η)) ^ 2 * msq (gramR (V X) - gramR (V Y)) ≤ 1 * msq (gramR (V X) - gramR (V Y)) :=
    mul_le_mul_of_nonneg_right h4 (msq_nonneg _)
  have h6 : η * msq (root η (gramR (V X)) - root η (gramR (V Y))) ≤ lsq (V X - V Y) := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h0]
  linarith

/-- **Some form stays where it is.** -/
theorem exists_same_form (F : (Vx d → Mat d) → κ → Mat d) (hc : ∀ k, ContinuousOn (fun X => F X k) (fullLists (Vx d) d))
    (hF : ∀ X ∈ fullLists (Vx d) d, LSym (F X) ∧ Full (F X))
    (hf : ∀ X Y : Vx d → Mat d, cov X = cov Y → cov (F X) = cov (F Y)) :
    ∃ X : Vx d → Mat d, LSym X ∧ Full X ∧ cov (F X) = cov X := by
  classical
  -- a list for each form
  have hrep : ∀ C : Matrix (Vx d) (Vx d) ℂ, ∃ X : Vx d → Mat d, C ∈ fullSet d → cov X = C := fun C => by
    by_cases hC : C ∈ fullSet d
    · obtain ⟨X, hX⟩ := exists_cov hC.1
      exact ⟨X, fun _ => hX⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose rep hr using hrep
  have hL : ∀ C ∈ fullSet d, rep C ∈ fullLists (Vx d) d := fun C hC => by
    rw [fullLists_eq]
    show cov (rep C) ∈ fullSet d
    rw [hr C hC]
    exact hC
  have hcov : ContinuousOn (fun X => cov (F X)) (fullLists (Vx d) d) :=
    continuous_cov.comp_continuousOn (continuousOn_pi.2 hc)
  -- the map of the forms is continuous
  have hcont : ContinuousOn (fun C => cov (F (rep C))) (fullSet d) := by
    intro C hC
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    have hK : ∀ᶠ D in (U : Filter (Matrix (Vx d) (Vx d) ℂ)), D ∈ fullSet d := hU self_mem_nhdsWithin
    have hmem : ((U.map rep : Ultrafilter (Vx d → Mat d)) : Filter (Vx d → Mat d)) ≤ 𝓟 (fullLists (Vx d) d) := by
      rw [le_principal_iff]
      show ∀ᶠ D in (U : Filter (Matrix (Vx d) (Vx d) ℂ)), rep D ∈ fullLists (Vx d) d
      exact hK.mono fun D hD => hL D hD
    obtain ⟨X, hX, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 (fullLists_compact (Vx d) d) (U.map rep) hmem
    have t1 : Tendsto rep U (𝓝 X) := hlim
    have t2 : Tendsto rep U (𝓝[fullLists (Vx d) d] X) :=
      tendsto_nhdsWithin_iff.2 ⟨t1, hK.mono fun D hD => hL D hD⟩
    have t3 : Tendsto (fun D => cov (rep D)) U (𝓝 (cov X)) := (continuous_cov.tendsto X).comp t1
    have t4 : Tendsto (fun D => cov (rep D)) U (𝓝 C) := by
      have h1 : Tendsto (fun D : Matrix (Vx d) (Vx d) ℂ => D) U (𝓝 C) :=
        tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)
      exact h1.congr' (hK.mono fun D hD => (hr D hD).symm)
    have e : cov X = cov (rep C) := (tendsto_nhds_unique t3 t4).trans (hr C hC).symm
    have t5 : Tendsto (fun D => cov (F (rep D))) U (𝓝 (cov (F X))) := Tendsto.comp (hcov X hX) t2
    rwa [hf X (rep C) e] at t5
  have hmaps : Set.MapsTo (fun C => cov (F (rep C))) (fullSet d) (fullSet d) := fun C hC =>
    mem_fullSet.2 (hF _ (hL C hC))
  have hcomp : IsCompact (fullSet d) := by
    have e : fullSet d = (fun X : Vx d → Mat d => cov X) '' fullLists (Vx d) d := by
      ext C
      constructor
      · exact fun hC => ⟨rep C, hL C hC, hr C hC⟩
      · rintro ⟨X, hX, rfl⟩
        exact mem_fullSet.2 hX
    rw [e]
    exact (fullLists_compact (Vx d) d).image continuous_cov
  have hne : (fullSet d).Nonempty := ⟨_, mem_fullSet.2 ⟨LSym.herm conjTranspose_one, by
    have h := Full.unit (1 : UMat d)
    exact h⟩⟩
  obtain ⟨C, hC, h⟩ := exists_fixedPoint (fullSet_convex d) hcomp hne hcont hmaps
  obtain ⟨h1, h2⟩ := (hL C hC : LSym (rep C) ∧ Full (rep C))
  exact ⟨rep C, h1, h2, h.trans (hr C hC).symm⟩

end

end GroupApproximation.TwoTapes.Crew

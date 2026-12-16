import GroupApproximation.KerrLi.Loeb
import GroupApproximation.KerrLi.Sequence
import GroupApproximation.Sofic.HyperlinearExtensions
import GroupApproximation.Sofic.SoficSequential
import GroupApproximation.Sofic.LEFSofic

/-!
# The ascending extension, and soficity by sequences

An injective endomorphism `φ` of a finitely generated group `B` that is locally embeddable into
finite groups gives the finitely generated sofic group `⟨B, t | t b t⁻¹ = φ b⟩`. A countable
group that is sofic in the local sense has maps to finite symmetric groups as in the definition
of Kerr and Li.
-/

open Filter GroupApproximation
open scoped Topology

namespace KerrLi

/-- The ascending extension of `B` along an injective endomorphism. -/
theorem exists_ascending {B : Type} [Group B] (hfg : Group.FG B) (hB : IsLEF B) (φ : B →* B)
    (hφ : Function.Injective φ) :
    ∃ (G : Type) (_ : Group G) (ι : B →* G) (t : G), Function.Injective ι ∧
      (∀ b, t * ι b * t⁻¹ = ι (φ b)) ∧ Group.FG G ∧ GroupApproximation.IsSofic G := by
  let ψ := VerticalAscendingHNN.ascendingIso φ hφ
  have hrel : ∀ b : B, (HNNExtension.t : HNNExtension B ⊤ φ.range ψ) * HNNExtension.of b *
      HNNExtension.t⁻¹ = HNNExtension.of (φ b) := fun b ↦
    (HNNExtension.equiv_eq_conj (φ := ψ) ⟨b, Subgroup.mem_top b⟩).symm
  refine ⟨HNNExtension B ⊤ φ.range ψ, inferInstance, HNNExtension.of, HNNExtension.t,
    HNNExtension.of_injective ψ, hrel, ?_,
    (isSofic_ascendingHNN_iff φ hφ).2 (isSofic_of_isLEF hB)⟩
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 hfg
  refine Group.fg_iff.2 ⟨insert HNNExtension.t (HNNExtension.of '' S), ?_,
    (hfin.image _).insert _⟩
  rw [Subgroup.eq_top_iff']
  intro x
  induction x using HNNExtension.induction_on with
  | of g =>
    have hle : Subgroup.closure S ≤ (Subgroup.closure
        (insert HNNExtension.t (HNNExtension.of '' S))).comap
          (HNNExtension.of : B →* HNNExtension B ⊤ φ.range ψ) :=
      (Subgroup.closure_le _).2 fun s hs ↦
        Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hg : g ∈ Subgroup.closure S := by
      rw [hS]
      exact Subgroup.mem_top g
    exact hle hg
  | t => exact Subgroup.subset_closure (Set.mem_insert _ _)
  | mul x y hx hy => exact mul_mem hx hy
  | inv x hx => exact inv_mem hx

/-! ## Soficity by sequences -/

theorem proportion_permCongr {n : ℕ} (Y : FiniteModel) (e : Y ≃ Fin n) (p q : Equiv.Perm Y) :
    (proportion fun k ↦ e.permCongr p k ≠ e.permCongr q k) = hammingDistance Y p q := by
  have hn : Fintype.card Y = n := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hc : Nat.card {k // e.permCongr p k ≠ e.permCongr q k} =
      (hammingDisagreement p q).card := by
    have h1 : Nat.card {k // e.permCongr p k ≠ e.permCongr q k} =
        Nat.card {y : Y // p y ≠ q y} :=
      Nat.card_congr (Equiv.subtypeEquiv e.symm fun k ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply, e.injective.ne_iff])
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [proportion, hc, hammingDistance, hn]

theorem tendsto_zero_of_eps {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, a n < ε) : Tendsto a atTop (𝓝 0) :=
  Metric.tendsto_atTop.2 fun ε hε ↦ (h ε hε).imp fun N hN n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
    exact hN n hn

/-- Local soficity gives sequences as in the definition of Kerr and Li. -/
theorem isSofic_of_library {G : Type} [Group G] [Countable G]
    (h : GroupApproximation.IsSofic G) : KerrLi.IsSofic G := by
  obtain ⟨A₀⟩ := (isSofic_iff_nonempty_soficApproximation G).1 h
  obtain ⟨N₀, hN₀⟩ := A₀.card_tendsToInfinity 1
  let A := A₀.reindex (fun n ↦ n + N₀) fun n ↦ Nat.le_add_right n N₀
  have hpos : ∀ n, 0 < Fintype.card (A.model n) := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let d : ℕ → ℕ+ := fun n ↦ ⟨Fintype.card (A.model n), hpos n⟩
  let e : ∀ n, A.model n ≃ Fin (d n) := fun n ↦ Fintype.equivFin (A.model n)
  refine ⟨d, fun n g ↦ (e n).permCongr (A.map n g), fun s t ↦ ?_, fun s t hst ↦ ?_⟩
  · have h0 : Tendsto (fun n ↦ hammingDistance (A.model n) (A.map n (s * t))
        (A.map n s * A.map n t)) atTop (𝓝 0) :=
      tendsto_zero_of_eps (fun n ↦ hammingDistance_nonnegative _ _ _)
        fun ε hε ↦ A.asymptoticallyMultiplicative s t ε hε
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [← proportion_permCongr (A.model n) (e n), ← proportion_not (d n).pos]
    congr 1
    funext k
    rw [Equiv.permCongr_mul, Equiv.Perm.mul_apply]
    exact propext not_not
  · have h0 : Tendsto (fun n ↦ 1 - hammingDistance (A.model n) (A.map n s) (A.map n t))
        atTop (𝓝 0) := by
      refine tendsto_zero_of_eps
        (fun n ↦ sub_nonneg.2 (hammingDistance_le_one _ _ _)) fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := A.pair_separated_eventually hst (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2 := hN n hn
      linarith
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [proportion_permCongr (A.model n) (e n)]
    ring

end KerrLi

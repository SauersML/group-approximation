import GroupApproximation.TwoTapes.Null
import GroupApproximation.Sofic.Hyperlinear

/-!
# No imitation, hence not hyperlinear, not sofic, not MF

`NoImitation G` is applied to the two ideals of null families.  The notions of soficity and
hyperlinearity are the ones of `Sofic/Sofic.lean` and `Sofic/Hyperlinear.lean`.  Two forms of the MF
property are used here: `IsCoronaMF`, an embedding into the unitary group of
`∏ M_{d(k)}(ℂ) / ⊕ M_{d(k)}(ℂ)`, and `IsSequentialMF`, asymptotically multiplicative unitary matrices
in operator norm which keep every nontrivial element away from the identity.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u v

section Existence

variable {G : Type u} [Group G] {I : Type v} (l : Filter I) (n : I → Type)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ)

/-- An asymptotically multiplicative family in normalised Hilbert--Schmidt norm gives a homomorphism
to the unitary group of the quotient by the null families. -/
theorem exists_hom_hsNull (hφ : AsympMul l φ) :
    ∃ ρ : G →* unitary (hsNull n l).Quot, ∀ g, ρ g = 1 → AsympTrivial l φ g := by
  obtain ⟨ρ, hρ⟩ := (hsNull n l).exists_hom (fun g ↦ unitaryFamily fun i ↦ φ i g)
    (fun g ↦ star_unitaryFamily_mul _) (fun g ↦ unitaryFamily_mul_star _)
    fun g h ↦ mem_hsNull.mpr (hφ g h)
  refine ⟨ρ, fun g hg ↦ ?_⟩
  have h1 := (mem_hsNull (x := unitaryFamily (fun i ↦ φ i g) - 1)).mp (hρ g hg)
  simp only [unitaryFamily_sub_one_apply] at h1
  exact h1

/-- The same in operator norm. -/
theorem exists_hom_opNull
    (hφ : ∀ a b : G, Tendsto (fun i ↦ ‖(φ i (a * b) : Matrix (n i) (n i) ℂ) -
      (φ i a).1 * (φ i b).1‖) l (𝓝 0)) :
    ∃ ρ : G →* unitary (opNull n l).Quot, ∀ g, ρ g = 1 →
      Tendsto (fun i ↦ ‖(φ i g : Matrix (n i) (n i) ℂ) - 1‖) l (𝓝 0) := by
  obtain ⟨ρ, hρ⟩ := (opNull n l).exists_hom (fun g ↦ unitaryFamily fun i ↦ φ i g)
    (fun g ↦ star_unitaryFamily_mul _) (fun g ↦ unitaryFamily_mul_star _)
    fun g h ↦ mem_opNull.mpr (hφ g h)
  refine ⟨ρ, fun g hg ↦ ?_⟩
  have h1 := (mem_opNull (x := unitaryFamily (fun i ↦ φ i g) - 1)).mp (hρ g hg)
  simp only [unitaryFamily_sub_one_apply] at h1
  exact h1

end Existence

/-! ### Hyperlinear and sofic groups -/

theorem hsDistSq_eq_hsSq (Y : FiniteModel) (A B : Matrix Y Y ℂ) :
    hsDistSq Y A B = hsSq (A - B) := by
  unfold hsDistSq hsSq frobSq
  simp only [Complex.normSq_eq_norm_sq, Matrix.sub_apply]

theorem not_isHyperlinear_of_noImitation {G : Type u} [Group G] [Nontrivial G]
    (h : NoImitation.{u, u} G) : ¬ IsHyperlinear G := by
  classical
  intro hH
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ Nat.one_div_pos_of_nat
  have hM : ∀ p : Finset G × ℕ, Nonempty (HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1))) :=
    fun p ↦ hH p.1 _ (hpos p.2)
  let M : ∀ p : Finset G × ℕ, HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1)) :=
    fun p ↦ Classical.choice (hM p)
  let φ : ∀ p : Finset G × ℕ, G → Matrix.unitaryGroup (M p).carrier.carrier ℂ :=
    fun p a ↦ ⟨(M p).map a, (M p).isUnitary a⟩
  have hφ : AsympMul (atTop : Filter (Finset G × ℕ)) φ := by
    intro a b
    have hsnd : Tendsto (fun p : Finset G × ℕ ↦ p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsnd)
      (Eventually.of_forall fun p ↦ hsSq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((({a, b} : Finset G), 0) : Finset G × ℕ)] with p hp
    have hsub : ({a, b} : Finset G) ⊆ p.1 := hp.1
    have h1 := (M p).multiplicative a (hsub (by simp)) b (hsub (by simp))
    rw [hsDistSq_eq_hsSq] at h1
    exact h1
  obtain ⟨ρ, hρ⟩ := exists_hom_hsNull (atTop : Filter (Finset G × ℕ))
    (fun p ↦ (M p).carrier.carrier) φ hφ
  have htriv : ∀ a : G, AsympTrivial (atTop : Filter (Finset G × ℕ)) φ a := fun a ↦
    hρ a (by rw [h _ _ _ ρ]; rfl)
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := (((htriv g).eventually (gt_mem_nhds h4)).and
    ((htriv 1).eventually (gt_mem_nhds h4))).and
    (eventually_ge_atTop ((({g, 1} : Finset G), 0) : Finset G × ℕ)) |>.exists
  have hsub : ({g, 1} : Finset G) ⊆ p.1 := hp3.1
  have hsep := (M p).separated g (hsub (by simp)) 1 (hsub (by simp)) hg
  rw [hsDistSq_eq_hsSq] at hsep
  have hle : (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have hsplit : (M p).map g - (M p).map 1 =
      ((M p).map g - 1) + -((M p).map 1 - 1) := by abel
  have hadd := hsSq_add_le ((M p).map g - 1) (-((M p).map 1 - 1))
  rw [← hsplit, hsSq_neg] at hadd
  have hp1' : hsSq ((M p).map g - 1) < 1 / 4 := hp1
  have hp2' : hsSq ((M p).map 1 - 1) < 1 / 4 := hp2
  linarith

theorem not_isSofic_of_noImitation {G : Type u} [Group G] [Nontrivial G]
    (h : NoImitation.{u, u} G) : ¬ IsSofic G :=
  fun hs ↦ not_isHyperlinear_of_noImitation h (isHyperlinear_of_isSofic hs)

/-! ### MF groups -/

/-- MF in the sense of an embedding into the unitary group of the norm matrix corona
`∏ M_{d(k)}(ℂ) / ⊕ M_{d(k)}(ℂ)`, with positive sizes `d(k)`. -/
def IsCoronaMF (G : Type u) [Group G] : Prop :=
  ∃ Y : ℕ → FiniteModel, (∀ k, 0 < Fintype.card (Y k)) ∧
    ∃ ρ : G →* unitary (opNull (fun k ↦ (Y k).carrier) atTop).Quot, Function.Injective ρ

/-- MF in sequential form: unitary matrices, asymptotically multiplicative in operator norm, with
every nontrivial element eventually bounded away from the identity. -/
def IsSequentialMF (G : Type u) [Group G] : Prop :=
  ∃ (Y : ℕ → FiniteModel) (U : ∀ k, G → Matrix (Y k) (Y k) ℂ),
    (∀ k, 0 < Fintype.card (Y k)) ∧
    (∀ k g, U k g ∈ Matrix.unitaryGroup (Y k) ℂ) ∧
    (∀ g h : G, Tendsto (fun k ↦ ‖U k (g * h) - U k g * U k h‖) atTop (𝓝 0)) ∧
    (∀ g : G, g ≠ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ ‖U k g - 1‖)

/-- The sequential form implies the corona form. -/
theorem IsSequentialMF.isCoronaMF {G : Type u} [Group G] (h : IsSequentialMF G) :
    IsCoronaMF G := by
  obtain ⟨Y, U, hY, hU, hmul, hsep⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_hom_opNull (G := G) (atTop : Filter ℕ) (fun k ↦ (Y k).carrier)
    (fun k g ↦ ⟨U k g, hU k g⟩) hmul
  refine ⟨Y, hY, ρ, (injective_iff_map_eq_one ρ).mpr fun g hg ↦ ?_⟩
  by_contra hne
  obtain ⟨δ, hδ, hev⟩ := hsep g hne
  obtain ⟨k, hk1, hk2⟩ := (((hρ g hg).eventually (gt_mem_nhds hδ)).and hev).exists
  exact absurd hk2 (not_le.mpr hk1)

theorem not_isCoronaMF_of_noImitation {G : Type u} [Group G] [Nontrivial G]
    (h : NoImitation.{u, 0} G) : ¬ IsCoronaMF G := by
  rintro ⟨Y, _, ρ, hρ⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (hρ (by rw [h _ _ _ ρ]; rfl))

theorem not_isSequentialMF_of_noImitation {G : Type u} [Group G] [Nontrivial G]
    (h : NoImitation.{u, 0} G) : ¬ IsSequentialMF G :=
  fun hs ↦ not_isCoronaMF_of_noImitation h hs.isCoronaMF

/-! ### Controls: the notions are not empty -/

/-- The trivial group is MF in both senses, so the exclusions are not vacuous. -/
theorem isSequentialMF_of_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    IsSequentialMF G := by
  refine ⟨fun _ ↦ ⟨Unit, inferInstance, inferInstance⟩, fun _ _ ↦ 1, fun _ ↦ ?_,
    fun _ _ ↦ Submonoid.one_mem _, fun _ _ ↦ ?_, fun g hg ↦ absurd (Subsingleton.elim g 1) hg⟩
  · exact Fintype.card_pos_iff.mpr ⟨()⟩
  · simp only [mul_one, sub_self, norm_zero]
    exact tendsto_const_nhds

/-- For a proper ideal the group of order two has a nontrivial homomorphism to the unitary group of
the quotient, namely by `-1`.  So `NoImitation` fails for some groups at every proper ideal. -/
theorem neg_one_ne_one_of_proper {I : Type v} {n : I → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] (J : StarIdeal (BoundedFamilies n)) (hJ : J.toIdeal ≠ ⊤) :
    (-1 : J.Quot) ≠ 1 := by
  intro h
  have h2 : J.proj (algebraMap ℂ (BoundedFamilies n) 2) = 0 := by
    have e : algebraMap ℂ (BoundedFamilies n) 2 = 1 + 1 := by
      rw [← one_add_one_eq_two, map_add, map_one]
    rw [e, map_add, map_one]
    calc (1 : J.Quot) + 1 = 1 + -1 := by rw [h]
      _ = 0 := add_neg_cancel 1
  apply hJ
  rw [Ideal.eq_top_iff_one]
  have h3 := J.toIdeal.mul_mem_left (algebraMap ℂ (BoundedFamilies n) (1 / 2))
    (J.proj_eq_zero_iff.mp h2)
  rw [← map_mul] at h3
  norm_num at h3
  exact h3

end

end TwoTapes
end GroupApproximation

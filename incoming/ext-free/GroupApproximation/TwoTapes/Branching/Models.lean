import GroupApproximation.TwoTapes.Bridge
import GroupApproximation.TwoTapes.Corollaries
import GroupApproximation.TwoTapes.Null

/-!
# Asymptotically multiplicative families of unitary matrices

Let `φ i : G → U(n i)` be a family of maps that is asymptotically multiplicative along a filter,
in the normalised Hilbert--Schmidt norm (`AsympMul`).

* `exists_hom_quot`: it gives a homomorphism `ρ` to the unitary group of the bounded families
  modulo the null families, and `ρ` decides whether two matrices asymptotically commute and
  whether one is asymptotically trivial;
* `exists_fin_model`: the matrices can be indexed by `Fin d` without changing any distance;
* `AsympMul.tendsto_late`: late members of the family are good models in the sense of `late G`;
* `exists_separatedModel`: a hyperlinear group has a model that keeps nontrivial elements away
  from `1`.
-/

open Filter Topology

namespace GroupApproximation.TwoTapes

/-- A bijection of the indices does not change the distance of two matrices. -/
theorem hsSq_submatrix_sub {m k : Type*} [Fintype m] [Fintype k] (A B : Matrix m m ℂ) (e : k ≃ m) :
    hsSq (A.submatrix e e - B.submatrix e e) = hsSq (A - B) := by
  have h1 : A.submatrix e e - B.submatrix e e = (A - B).submatrix e e := by
    ext i j; rfl
  rw [h1, hsSq_submatrix_equiv]

section Kernel

variable {G : Type*} [Group G] {ι : Type*} {l : Filter ι} {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- An asymptotically multiplicative family stays one along a finer filter. -/
theorem AsympMul.mono {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ) {l' : Filter ι}
    (h : l' ≤ l) : AsympMul l' φ := fun a b => (hφ a b).mono_left h

/-- The homomorphism to the unitary group of the bounded families modulo the null families. -/
theorem exists_hom_quot {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ) :
    ∃ ρ : G →* unitary (hsNull n l).Quot,
      (∀ a b, ρ a * ρ b = ρ b * ρ a ↔
        Tendsto (fun i => hsSq ((φ i a).1 * (φ i b).1 - (φ i b).1 * (φ i a).1)) l (𝓝 0)) ∧
      ∀ g, ρ g = 1 ↔ AsympTrivial l φ g := by
  let Φ : G → BoundedFamilies n := fun g => unitaryFamily fun i => φ i g
  let ρ : G →* unitary (hsNull n l).Quot := (hsNull n l).homOfMulMod Φ (fun g => star_unitaryFamily_mul _)
    (fun g => unitaryFamily_mul_star _) fun g h => mem_hsNull.mpr (hφ g h)
  refine ⟨ρ, fun a b => ?_, fun g => ?_⟩
  · have h1 : ρ a * ρ b = ρ b * ρ a
        ↔ (hsNull n l).proj (Φ a * Φ b) = (hsNull n l).proj (Φ b * Φ a) := by
      rw [map_mul, map_mul]
      exact Subtype.ext_iff
    exact h1.trans ((hsNull n l).proj_eq_iff.trans mem_hsNull)
  · have h1 : ρ g = 1 ↔ (hsNull n l).proj (Φ g) = (hsNull n l).proj 1 := by
      rw [map_one]
      exact Subtype.ext_iff
    refine h1.trans ((hsNull n l).proj_eq_iff.trans (mem_hsNull.trans ?_))
    have h2 : (fun i => hsSq ((Φ g - 1 : BoundedFamilies n).1 i)) = fun i => hsSq ((φ i g).1 - 1) :=
      funext fun i => congrArg hsSq (unitaryFamily_sub_one_apply (fun i => φ i g) i)
    rw [h2]
    exact Iff.rfl

/-- If a nonnegative function does not tend to zero, it is often above some positive number. -/
theorem exists_frequently_le {f : ι → ℝ} (h : ¬ Tendsto f l (𝓝 0)) (h0 : ∀ i, 0 ≤ f i) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ i in l, c ≤ f i := by
  by_contra hno
  refine h (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (h0 i),
    fun a ha => ?_⟩)
  have h1 : ¬ ∃ᶠ i in l, a ≤ f i := fun h2 => hno ⟨a, ha, h2⟩
  exact (not_frequently.1 h1).mono fun i hi => not_le.1 hi

/-- The same distances with matrices indexed by `Fin d`. -/
theorem exists_fin_model {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ) :
    ∃ (d : ι → ℕ) (ψ : ∀ i, G → Matrix.unitaryGroup (Fin (d i)) ℂ),
      AsympMul (n := fun i => Fin (d i)) l ψ ∧ ∀ i a b,
        hsSq ((ψ i a).1 * (ψ i b).1 - (ψ i b).1 * (ψ i a).1)
          = hsSq ((φ i a).1 * (φ i b).1 - (φ i b).1 * (φ i a).1) := by
  let e : ∀ i, Fin (Fintype.card (n i)) ≃ n i := fun i => (Fintype.equivFin (n i)).symm
  have hu : ∀ i a, (φ i a).1.submatrix (e i) (e i)
      ∈ Matrix.unitaryGroup (Fin (Fintype.card (n i))) ℂ := by
    intro i a
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (φ i a).2, Matrix.submatrix_one_equiv]
  refine ⟨fun i => Fintype.card (n i), fun i a => ⟨(φ i a).1.submatrix (e i) (e i), hu i a⟩, ?_, ?_⟩
  · intro a b
    refine (hφ a b).congr fun i => ?_
    show _ = hsSq ((φ i (a * b)).1.submatrix (e i) (e i)
      - (φ i a).1.submatrix (e i) (e i) * (φ i b).1.submatrix (e i) (e i))
    rw [Matrix.submatrix_mul_equiv]
    exact (hsSq_submatrix_sub _ _ (e i)).symm
  · intro i a b
    show hsSq ((φ i a).1.submatrix (e i) (e i) * (φ i b).1.submatrix (e i) (e i)
      - (φ i b).1.submatrix (e i) (e i) * (φ i a).1.submatrix (e i) (e i)) = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact hsSq_submatrix_sub _ _ (e i)

end Kernel

/-- Late members of an asymptotically multiplicative family respect finitely many products as well
as we like. -/
theorem AsympMul.tendsto_late {G : Type} [Group G] {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {φ : ∀ i, G → Matrix.unitaryGroup (Fin (d i)) ℂ} (hφ : AsympMul (n := fun i => Fin (d i)) l φ) :
    Tendsto (fun i => (⟨d i, φ i⟩ : Model G)) l (late G) := by
  intro s hs
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 (show ∀ᶠ N in late G, N ∈ s from hs)
  have hF : ∀ᶠ i in l, ∀ a ∈ F, ∀ b ∈ F,
      hsSq ((φ i (a * b)).1 - (φ i a).1 * (φ i b).1) < δ ^ 2 :=
    (eventually_all_finset F).2 fun a _ => (eventually_all_finset F).2 fun b _ =>
      (hφ a b).eventually (gt_mem_nhds (by positivity))
  show ∀ᶠ i in l, (⟨d i, φ i⟩ : Model G) ∈ s
  filter_upwards [hF] with i hi
  refine h ⟨d i, φ i⟩ fun a ha b hb => ?_
  refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
  rw [msq_eq_hsSq]
  exact (hi a ha b hb).le

/-- A hyperlinear group has a separated model, with matrices indexed by `Fin d`. -/
theorem exists_separatedModel {G : Type*} [Group G] (hG : IsHyperlinear G) :
    Nonempty (SeparatedModel G) := by
  classical
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hM : ∀ p : Finset G × ℕ, Nonempty (HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1))) :=
    fun p => hG p.1 _ (hpos p.2)
  let M : ∀ p : Finset G × ℕ, HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1)) :=
    fun p => Classical.choice (hM p)
  let e : ∀ p, Fin (Fintype.card (M p).carrier) ≃ (M p).carrier := fun p => (Fintype.equivFin _).symm
  have hu : ∀ p a, ((M p).map a).submatrix (e p) (e p)
      ∈ Matrix.unitaryGroup (Fin (Fintype.card (M p).carrier)) ℂ := by
    intro p a
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp ((M p).isUnitary a), Matrix.submatrix_one_equiv]
  let φ : ∀ p, G → Matrix.unitaryGroup (Fin (Fintype.card (M p).carrier)) ℂ := fun p a => ⟨_, hu p a⟩
  have hdist : ∀ p (A B : Matrix (M p).carrier (M p).carrier ℂ),
      hsSq (A.submatrix (e p) (e p) - B.submatrix (e p) (e p)) = hsDistSq (M p).carrier A B := by
    intro p A B
    rw [hsSq_submatrix_sub, hsDistSq_eq_hsSq]
  have hφ : AsympMul (n := fun p => Fin (Fintype.card (M p).carrier))
      (atTop : Filter (Finset G × ℕ)) φ := by
    intro a b
    have hsnd : Tendsto (fun p : Finset G × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsnd)
      (Eventually.of_forall fun p => hsSq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((({a, b} : Finset G), 0) : Finset G × ℕ)] with p hp
    have hsub : ({a, b} : Finset G) ⊆ p.1 := hp.1
    have h1 := (M p).multiplicative a (hsub (by simp)) b (hsub (by simp))
    show hsSq (((M p).map (a * b)).submatrix (e p) (e p)
      - ((M p).map a).submatrix (e p) (e p) * ((M p).map b).submatrix (e p) (e p))
        ≤ 1 / ((p.2 : ℝ) + 1)
    rw [Matrix.submatrix_mul_equiv, hdist]
    exact h1
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨{ ι := Finset G × ℕ, l := atTop, neBot := inferInstance,
            d := fun p => Fintype.card (M p).carrier, φ := φ, mul := hφ,
            sep := fun g hg => ⟨1 / 4, h4, ?_⟩ }⟩
  filter_upwards [(asympTrivial_one hφ).eventually (gt_mem_nhds h4),
    eventually_ge_atTop ((({g, 1} : Finset G), 0) : Finset G × ℕ)] with p hp1 hp2
  have hsub : ({g, 1} : Finset G) ⊆ p.1 := hp2.1
  have hsep := (M p).separated g (hsub (by simp)) 1 (hsub (by simp)) hg
  have hle : (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have h5 : hsSq (((φ p g).1 - 1) + -((φ p 1).1 - 1))
      = hsDistSq (M p).carrier ((M p).map g) ((M p).map 1) := by
    rw [← hdist p]
    congr 1
    show ((φ p g).1 - 1) + -((φ p 1).1 - 1) = (φ p g).1 - (φ p 1).1
    abel
  have hadd := hsSq_add_le ((φ p g).1 - 1) (-((φ p 1).1 - 1))
  rw [hsSq_neg, h5] at hadd
  linarith

end GroupApproximation.TwoTapes

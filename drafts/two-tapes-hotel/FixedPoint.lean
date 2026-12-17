import GroupApproximation.TwoTapes.CovSet
import GroupApproximation.TwoTapes.Hotel.Brouwer
import GroupApproximation.TwoTapes.Hotel.Painting

/-!
# The painting

This is Lemma "The painting" of the text: some list `X` is equal to its average view `V(X)`, up to a rotation
(`exists_eq_view`), and such a list is quiet (`exists_painting`).  This is the only place where the finite size of
the matrices is used.

Lists up to rotations are covariances, and these form the compact convex set `fullSet d`.  A covariance has a
list with labels in `Vx d`, but we do not choose it continuously.  Instead: the full symmetric lists with these
labels form a compact space `FullList d`, and `cov` maps it onto `fullSet d`.  A continuous map of `FullList d`
that depends on the covariance alone gives a continuous map of `fullSet d` (`exists_factor_map`).
-/

open Matrix Topology
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Continuous operations on lists -/

section continuity

variable {T : Type*} [TopologicalSpace T] {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem continuous_cov {F : T → ι → Mat d} (hF : Continuous F) : Continuous fun t => cov (F t) := by
  refine continuous_matrix fun p q => ?_
  have h : ∀ i (r : Vx d), Continuous fun t => F t i r.1 r.2 := fun i r =>
    ((continuous_apply i).comp hF).matrix_elem r.1 r.2
  exact continuous_finsetSum _ fun i _ => (h i p).mul (h i q).star

theorem continuous_lcat {F : T → κ → ι → Mat d} (hF : ∀ k, Continuous fun t => F t k) :
    Continuous fun t => lcat (F t) :=
  continuous_pi fun p => (continuous_apply p.2).comp (hF p.1)

theorem continuous_rsmul {F : T → ι → Mat d} (hF : Continuous F) (c : ℝ) : Continuous fun t => c • F t :=
  continuous_pi fun i => ((continuous_apply i).comp hF).const_smul c

theorem continuous_lavg {F : T → κ → ι → Mat d} (hF : ∀ k, Continuous fun t => F t k) :
    Continuous fun t => lavg (F t) := continuous_rsmul (continuous_lcat hF) _

theorem continuous_wcat (c : κ → ℝ) {F : T → κ → ι → Mat d} (hF : ∀ k, Continuous fun t => F t k) :
    Continuous fun t => wcat c (F t) :=
  continuous_lcat (F := fun t k => c k • F t k) fun k => continuous_rsmul (hF k) (c k)

theorem continuous_lconj (u : UMat d) {F : T → ι → Mat d} (hF : Continuous F) :
    Continuous fun t => lconj u (F t) :=
  continuous_pi fun i => (continuous_const.matrix_mul ((continuous_apply i).comp hF)).matrix_mul continuous_const

theorem continuous_lmul {F : T → ι → Mat d} {F' : T → κ → Mat d} (hF : Continuous F) (hF' : Continuous F') :
    Continuous fun t => lmul (F t) (F' t) :=
  continuous_pi fun p => ((continuous_apply p.1).comp hF).matrix_mul ((continuous_apply p.2).comp hF')

theorem continuous_hidden (x : κ → UMat d) {F : T → ι → Mat d} (hF : Continuous F) :
    Continuous fun t => hidden x (F t) := by
  have h1 : Continuous fun t => cube (F t) := continuous_lmul (continuous_lmul hF hF) hF
  have h2 : Continuous fun t => front x (F t) := continuous_lavg (F := fun t e p => (x e : Mat d) * cube (F t) p)
    fun e => continuous_pi fun p => continuous_const.matrix_mul ((continuous_apply p).comp h1)
  have h3 : Continuous fun t => back x (F t) := continuous_lavg (F := fun t e p => cube (F t) p * (x e : Mat d))
    fun e => continuous_pi fun p => ((continuous_apply p).comp h1).matrix_mul continuous_const
  refine continuous_rsmul (F := fun t => Sum.elim (front x (F t)) (back x (F t))) (continuous_pi fun p => ?_) _
  rcases p with p | p
  · exact (continuous_apply p).comp h2
  · exact (continuous_apply p).comp h3

end continuity

/-! ### Lists and covariances -/

/-- Full symmetric lists with one label for every position in a matrix.  This is enough for all covariances. -/
abbrev FullList (d : ℕ) : Type := ↥{X : Vx d → Mat d | cov X ∈ fullSet d}

theorem isCompact_fullLists (d : ℕ) : IsCompact {X : Vx d → Mat d | cov X ∈ fullSet d} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) (√(d : ℝ))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Vx d → Mat d) _ (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) (√(d : ℝ))) := h1
  refine hbox.of_isClosed_subset ((fullSet_closed d).preimage (continuous_cov continuous_id)) ?_
  intro X hX i _ a _ b _
  refine mem_closedBall_zero_iff.2 ?_
  have h2 : ‖X i a b‖ ^ 2 ≤ d :=
    calc ‖X i a b‖ ^ 2 ≤ fsq (X i) :=
          (Finset.single_le_sum (f := fun b => ‖X i a b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
            (Finset.single_le_sum (f := fun a => ∑ b, ‖X i a b‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      _ ≤ ∑ j, fsq (X j) := Finset.single_le_sum (f := fun j => fsq (X j)) (fun j _ => fsq_nonneg (X j))
          (Finset.mem_univ i)
      _ = d := (mem_fullSet.1 hX).2.sum_fsq
  calc ‖X i a b‖ = √(‖X i a b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √d := Real.sqrt_le_sqrt h2

instance (d : ℕ) : CompactSpace (FullList d) := isCompact_iff_compactSpace.1 (isCompact_fullLists d)

/-- A continuous map of lists that depends on the covariance alone is a continuous map of covariances. -/
theorem exists_factor_map {d : ℕ} (f : FullList d → fullSet d) (hf : Continuous f)
    (h : ∀ X X' : FullList d, cov X.1 = cov X'.1 → f X = f X') :
    ∃ F : fullSet d → fullSet d, Continuous F ∧ ∀ X : FullList d, F ⟨cov X.1, X.2⟩ = f X := by
  let q : FullList d → fullSet d := fun X => ⟨cov X.1, X.2⟩
  have hqc : Continuous q := (continuous_cov continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨Δ, hΔ⟩
    obtain ⟨X, rfl⟩ := exists_cov hΔ.1
    exact ⟨⟨X, hΔ⟩, rfl⟩
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  have hF : ∀ X, f (Function.surjInv hqs (q X)) = f X := fun X =>
    h _ _ (congrArg Subtype.val (Function.surjInv_eq hqs (q X)))
  refine ⟨fun Δ => f (Function.surjInv hqs Δ), hq.continuous_iff.2 ?_, hF⟩
  exact hf.congr fun X => (hF X).symm

theorem isCompact_fullSet (d : ℕ) : IsCompact (fullSet d) := by
  have h := isCompact_fullLists d
  have e : fullSet d = cov '' {X : Vx d → Mat d | cov X ∈ fullSet d} := by
    ext Δ
    constructor
    · intro hΔ
      obtain ⟨X, rfl⟩ := exists_cov hΔ.1
      exact ⟨X, hΔ, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact hX
  rw [e]
  exact h.image (continuous_cov continuous_id)

/-- **Brouwer's theorem for lists**: a continuous map of full symmetric lists that respects rotations leaves
some list where it is, up to a rotation. -/
theorem exists_fixed_list {d : ℕ} (f : FullList d → fullSet d) (hf : Continuous f)
    (h : ∀ X X' : FullList d, cov X.1 = cov X'.1 → f X = f X') :
    ∃ X : FullList d, (f X : Matrix (Vx d) (Vx d) ℂ) = cov X.1 := by
  classical
  obtain ⟨F, hF, hFf⟩ := exists_factor_map f hf h
  obtain ⟨F', hF'⟩ : ∃ F' : Matrix (Vx d) (Vx d) ℂ → Matrix (Vx d) (Vx d) ℂ,
      ∀ Δ : fullSet d, F' Δ = F Δ := ⟨fun Δ => if hΔ : Δ ∈ fullSet d then F ⟨Δ, hΔ⟩ else 0, fun Δ => dif_pos Δ.2⟩
  have hc : ContinuousOn F' (fullSet d) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp hF).congr fun Δ => (hF' Δ).symm
  have hne : (fullSet d).Nonempty := ⟨_, mem_fullSet.2 ⟨LSym.herm conjTranspose_one, Full.unit (1 : UMat d)⟩⟩
  obtain ⟨Δ, hΔ, hfix⟩ := exists_fixedPoint (fullSet_convex d) (isCompact_fullSet d) hne hc
    fun Δ hΔ => by
      have h3 : F' Δ = F ⟨Δ, hΔ⟩ := hF' ⟨Δ, hΔ⟩
      rw [h3]; exact (F ⟨Δ, hΔ⟩).2
  obtain ⟨X, rfl⟩ := exists_cov hΔ.1
  refine ⟨⟨X, hΔ⟩, ?_⟩
  rw [← hFf, ← hF']
  exact hfix

/-! ### The painting -/

namespace HotelRooms

variable {S : Type} [Fintype S] {d n N : ℕ} {K C ε : ℝ} (R : HotelRooms S d n N K C ε) {η : ℝ}
  (h0 : 0 < η) (h1 : η ≤ 1) (hn : 2 ≤ n) (hN : 0 < N)

include h0 h1

theorem continuous_view : Continuous fun X : FullList d => R.view η X.1 := by
  have h2 : ∀ i, Continuous fun X : FullList d => R.quiet η X.1 i := fun i =>
    continuous_fill h0 h1 (F := fun X : FullList d => fun j => R.L i (X.1 j))
      (continuous_pi fun j => (LinearMap.continuous_of_finiteDimensional (R.L i)).comp
        ((continuous_apply j).comp continuous_subtype_val))
      fun X => R.L_bdd i _ X.1 (mem_fullSet.1 X.2).2.bdd
  exact continuous_lavg fun i => continuous_lconj _ <| continuous_hidden R.x <| continuous_wcat _ fun j =>
    continuous_lconj _ (h2 i)

include hn hN

/-- Some list is equal to its average view, up to a rotation. -/
theorem exists_eq_view : ∃ X : FullList d, cov (R.view η X.1) = cov X.1 :=
  exists_fixed_list (fun X => ⟨cov (R.view η X.1), mem_fullSet.2 ⟨R.lsym_view h0 h1 (mem_fullSet.1 X.2).2
    (mem_fullSet.1 X.2).1, R.full_view h0 h1 hn hN (mem_fullSet.1 X.2).2 (mem_fullSet.1 X.2).1⟩⟩)
    ((continuous_cov (R.continuous_view h0 h1)).subtype_mk _)
    fun _ _ h => Subtype.ext (R.cov_view_congr h)

/-- **The painting.**  Some list `x` is equal to its average view, up to a rotation, and it is quiet.  It scores
`1/2` against `σ V(x)`, because `σ` has square `1`. -/
theorem exists_painting {α : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α) (hK : 72 * K ≤ n * η)
    (hnum : 72 * ε / (n * η) + 2 * (36 + 2 * Fintype.card S) * ε ^ 2 ≤ α ^ 2) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ cov (R.view η x) = cov x ∧
      energy R.g x ≤ α ∧ sc x a (cov (lconj R.u (R.view η x))) ≤ d / 2 := by
  obtain ⟨X, hX⟩ := R.exists_eq_view h0 h1 hn hN
  obtain ⟨hs, hf⟩ := mem_fullSet.1 X.2
  obtain ⟨ι, _, x, a, hx, hxX⟩ := exists_orth hs hf
  have hview : cov (R.view η x) = cov x := (R.cov_view_congr hxX).trans (hX.trans hxX.symm)
  refine ⟨ι, inferInstance, x, a, hx, hview, ?_, ?_⟩
  · -- the energy of the view is at most half of the energy, up to a small error
    have h2 := R.esq_view_le h0 h1 hn hx.full hx.symm hε
    rw [esq_congr R.g hview] at h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3 : 0 < n * η := mul_pos hn0 h0
    have h4 : 36 * (K * esq R.g x + ε) / (n * η) = 72 * K / (n * η) * (esq R.g x / 2) + 72 * ε / (n * η) / 2 := by
      ring
    rw [h4] at h2
    have h5 : 72 * K / (n * η) * (esq R.g x / 2) ≤ 1 * (esq R.g x / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_one h3).2 hK) (div_nonneg (esq_nonneg _ _) zero_le_two)
    exact Real.sqrt_le_iff.2 ⟨hα, by linarith⟩
  · rw [cov_lconj_congr R.u hview]
    have h2 := sc_lconj hx (hx.lconj R.u) R.u
    rw [← lconj_mul, R.u_sq, lconj_one] at h2
    have h3 := sc_recip hx (hx.lconj R.u)
    linarith

end HotelRooms

end

end GroupApproximation.TwoTapes.Hotel

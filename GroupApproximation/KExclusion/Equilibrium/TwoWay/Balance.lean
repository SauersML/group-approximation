import GroupApproximation.KExclusion.Equilibrium.Order
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Line
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Order

/-!
# A law that the motion keeps is balanced

Two rows of K-exclusion are moved by the same clocks, with jumps in both directions at the rates `p`
and `q`.  If the motion keeps the law `π` of the pair, then the mean rate of change under `π` is
zero for every bounded function of finitely many places (`balanced_of_kept`).

*Idea.*  For a function `f` of finitely many places the mean of `f` after a short time `t` is
`f + t * pairChange f`, up to `C * t ^ 2`, with one `C` for all starts (`exists_short_time`).  This
holds with the clocks of a large box, by the power series of finitely many clocks, and the means in
large boxes converge to the mean on the line.  If the law is kept, then the mean of `f` does not
change, so `t * |mean of pairChange f| ≤ C * t ^ 2` for every `t`.

*Credit.*  That a kept law gives the generator the mean zero is standard, see T. M. Liggett,
*Interacting Particle Systems* (1985), Chapter I.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)

variable {K : ℕ} {p q : ℝ} {F : Finset ℤ} {f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ}

/-! ### The rate of change of a function of finitely many places -/

/-- A jump far away changes nothing. -/
theorem local_hop_eq (hf : Local F f) {i : ℤ} (h0 : i ∉ F) (h1 : i + 1 ∉ F) (d : Bool)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) : f (hopPair K (i, d) z) = f z := by
  refine hf _ _ fun j hj ↦ ?_
  have h2 : j ≠ i := fun e ↦ h0 (e ▸ hj)
  have h3 : j ≠ i + 1 := fun e ↦ h1 (e ▸ hj)
  have h4 : hop K (i, d) z.1 j = z.1 j := hop_of_ne h2 h3
  have h5 : hop K (i, d) z.2 j = z.2 j := hop_of_ne h2 h3
  exact ⟨h4, h5⟩

/-- Bonds that touch no place in `F` don't count. -/
theorem pairChange_eq (hf : Local F f) {S S' : Finset ℤ} (hS : S ⊆ S')
    (h : ∀ i, i ∉ S → i ∉ F ∧ i + 1 ∉ F) : pairChange K p q S' f = pairChange K p q S f := by
  funext z
  refine (Finset.sum_subset hS fun i _ hi ↦ ?_).symm
  have e1 := local_hop_eq (K := K) hf (h i hi).1 (h i hi).2 true z
  have e2 := local_hop_eq (K := K) hf (h i hi).1 (h i hi).2 false z
  rw [e1, e2, sub_self, mul_zero, mul_zero, add_zero]

/-- The rate of change depends on finitely many places, too. -/
theorem pairChange_local (hf : Local F f) (S : Finset ℤ) :
    Local (around S F) (pairChange K p q S f) := by
  intro z z' h
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : F ⊆ around S F := Finset.subset_union_left
  have h2 : insert i (insert (i + 1) F) ⊆ around S F := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hi)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i ↦ i + 1) hi))
      · exact h1 hj
  have e1 : ∀ d : Bool, f (hopPair K (i, d) z) = f (hopPair K (i, d) z') :=
    fun d ↦ (local_hop (K := K) hf (i, d)).mono h2 z z' h
  have e2 : f z = f z' := hf.mono h1 z z' h
  rw [e1 true, e1 false, e2]

/-- With the clocks of a box, the generator is the rate of change over the bonds of the box. -/
theorem gen_eq_pairChange (n : ℕ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) :
    (pairRings K p q (box n)).gen f = pairChange K p q (bonds n) f := by
  funext z
  rw [Rings.gen_apply]
  refine (Finset.sum_coe_sort (box n)
    fun c ↦ rate p q c * (f (hopPair K c z) - f z)).trans ?_
  unfold box pairChange
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have r1 : rate p q (i, true) = p := by simp [rate]
  have r2 : rate p q (i, false) = q := by simp [rate]
  rw [Fintype.sum_bool, r1, r2]

/-! ### The mean after a short time -/

/-- On the line the mean of `f` after a short time `t` is `f + t * pairChange f`, up to
`C * t ^ 2`, with one `C` for all starts. -/
theorem exists_short_time (K : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) :
    ∃ (m : ℕ) (C : ℝ), (∀ i, i ∉ bonds m → i ∉ F ∧ i + 1 ∉ F) ∧
      (∀ z, |pairChange K p q (bonds m) f z| ≤ C) ∧ ∀ (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)),
        |∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q) - f z -
          t * pairChange K p q (bonds m) f z| ≤ C * (t : ℝ) ^ 2 := by
  obtain ⟨m, -, hm⟩ := exists_bonds F ∅
  have hg := pairChange_local (K := K) (p := p) (q := q) hf (bonds m)
  obtain ⟨m', -, hm'⟩ := exists_bonds (around (bonds m) F) ∅
  have hR : ∀ n, (pairRings K p q (box n)).Nonneg := fun n c ↦ rate_nonneg hp hq c
  let T : ℕ → ℝ := fun n ↦ (pairRings K p q (box n)).total + (pairRings K p q (box n)).total
  have b1 : ∀ z, |pairChange K p q (bonds m) f z| ≤ T m * M := by
    intro z
    rw [← gen_eq_pairChange]
    exact Growth.Line.abs_gen_le_total (hR m) hM z
  have b2 : ∀ z, |pairChange K p q (bonds m') (pairChange K p q (bonds m) f) z| ≤
      T m' * (T m * M) := by
    intro z
    rw [← gen_eq_pairChange]
    exact Growth.Line.abs_gen_le_total (hR m') b1 z
  refine ⟨m, max (T m * M) (T m' * (T m * M)), hm, fun z ↦ (b1 z).trans (le_max_left _ _),
    fun t z ↦ ?_⟩
  -- the same in all large boxes
  have h1 : ∀ᶠ n : ℕ in atTop, |∫ ω, f (pairBox K p q n t (z, ω)) ∂(law p q) - f z -
      t * pairChange K p q (bonds m) f z| ≤
        max (T m * M) (T m' * (T m * M)) * (t : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max m m')] with n hn
    have e1 : (pairRings K p q (box n)).gen f = pairChange K p q (bonds m) f :=
      (gen_eq_pairChange n f).trans
        (pairChange_eq hf (subset_bonds ((le_max_left _ _).trans hn)) hm)
    have e2 : (pairRings K p q (box n)).gen (pairChange K p q (bonds m) f) =
        pairChange K p q (bonds m') (pairChange K p q (bonds m) f) :=
      (gen_eq_pairChange n _).trans
        (pairChange_eq hg (subset_bonds ((le_max_right _ _).trans hn)) hm')
    have h2 := abs_semi_sub_gen_le (hR n) hM (M' := T m * M)
      (C := T m' * (T m * M)) (fun x ↦ by rw [e1]; exact b1 x)
      (fun x ↦ by rw [e1, e2]; exact b2 x) t.coe_nonneg z
    rw [e1, ← mean_pairBox hp hq n t z hM] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let g : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous M hM
  have h3 : Tendsto (fun n : ℕ ↦ ∫ ω, f (pairBox K p q n t (z, ω)) ∂(law p q)) atTop
      (𝓝 (∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q))) :=
    tendsto_mean K p q t g tendsto_const_nhds
  exact le_of_tendsto ((h3.sub_const _).sub_const _).abs h1

/-! ### Kept laws -/

/-- **If the motion keeps the law `π` of the two rows, then `π` is balanced**: the mean rate of
change is zero for every bounded function of finitely many places. -/
theorem balanced_of_kept (hp : 0 ≤ p) (hq : 0 ≤ q) {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))}
    [IsProbabilityMeasure π]
    (hπ : ∀ t, (π.prod (law p q)).map (pairAfter K p q t) = π) : Balanced K p q π := by
  intro F S f M hf hM hS
  obtain ⟨m, C, hm, hb, h⟩ := exists_short_time K hp hq hf hM
  have e : pairChange K p q S f = pairChange K p q (bonds m) f := by
    have h1 : pairChange K p q (S ∪ bonds m) f = pairChange K p q S f :=
      pairChange_eq hf Finset.subset_union_left hS
    have h2 : pairChange K p q (S ∪ bonds m) f = pairChange K p q (bonds m) f :=
      pairChange_eq hf Finset.subset_union_right hm
    exact h1.symm.trans h2
  rw [e]
  have hsm := hf.continuous.stronglyMeasurable
  have i1 : Integrable f π := hf.integrable hM π
  have i2 : Integrable (pairChange K p q (bonds m) f) π :=
    (pairChange_local hf (bonds m)).integrable hb π
  have key : ∀ t : ℝ≥0,
      (t : ℝ) * |∫ z, pairChange K p q (bonds m) f z ∂π| ≤ C * (t : ℝ) ^ 2 := by
    intro t
    have hG := measurable_pairAfter K p q t
    have i0 : Integrable (fun w ↦ f (pairAfter K p q t w)) (π.prod (law p q)) :=
      integrable_of_abs_le (hsm.comp_measurable hG).aestronglyMeasurable
        (ae_of_all _ fun w ↦ hM _)
    have h1 : ∫ z, ∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q) ∂π = ∫ z, f z ∂π := by
      have h2 := integral_prod _ i0
      have h3 := integral_map (μ := π.prod (law p q)) (f := f) hG.aemeasurable
        hsm.aestronglyMeasurable
      rw [hπ t] at h3
      exact h2.symm.trans h3.symm
    have i3 : Integrable (fun z ↦ ∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q)) π :=
      i0.integral_prod_left
    have i4 : Integrable (fun z ↦ ∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q) - f z) π :=
      i3.sub i1
    have i5 : Integrable (fun z ↦ (t : ℝ) * pairChange K p q (bonds m) f z) π := i2.const_mul _
    have h3 : ∫ z, (∫ ω, f (pairAfter K p q t (z, ω)) ∂(law p q) - f z -
        t * pairChange K p q (bonds m) f z) ∂π =
          -((t : ℝ) * ∫ z, pairChange K p q (bonds m) f z ∂π) := by
      rw [integral_sub i4 i5, integral_sub i3 i1, h1, sub_self, zero_sub, integral_const_mul]
    have h4 := abs_integral_le_of_abs_le (m := π) (h t)
    rw [h3, abs_neg, abs_mul, abs_of_nonneg t.coe_nonneg] at h4
    exact h4
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb (fun _ ↦ 0, fun _ ↦ 0))
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have ht : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have h1 := key ⟨ε / (C + 1), ht.le⟩
  have h2 : |∫ z, pairChange K p q (bonds m) f z ∂π| ≤ C * (ε / (C + 1)) := by
    refine le_of_mul_le_mul_left ?_ ht
    calc ε / (C + 1) * |∫ z, pairChange K p q (bonds m) f z ∂π|
        ≤ C * (ε / (C + 1)) ^ 2 := h1
      _ = ε / (C + 1) * (C * (ε / (C + 1))) := by ring
  have h3 : C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h4 : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

end GroupApproximation.KExclusion.Equilibrium.TwoWay

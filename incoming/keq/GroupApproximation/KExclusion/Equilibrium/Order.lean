import GroupApproximation.KExclusion.Equilibrium.Line

/-!
# Two rows with the same clocks, in a law that stays, are ordered

Let `π` be a law of pairs of rows with at most `K` particles at every place.  If the motion with the
same clocks keeps `π`, and the shift of both rows does, too, then almost surely one of the two rows
is at most the other at every place (`ae_ordered`).

*Proof.*  If the motion keeps `π`, then for every function `f` of finitely many places the mean
under `π` of the sum over all bonds `i` of `f (after a ring of i) - f` is zero (`integral_gen`):
this is the derivative of the mean of `f` in the time.

* Take for `f` the gap at one place.  Only two bonds count, and since all places are alike, the mean
  of `loss K i` is zero.  A loss is never negative, so almost surely it is zero (`ae_loss`).
* Let `f ≥ 0` have mean zero.  Then the sum over `i` of the means of `f (after a ring of i)` is
  zero, so each of them is zero, and so on for every finite list of rings (`integral_rings`).
* So almost surely no ring in any finite list of rings takes anything away from the gaps, and
  `Quiet.ordered` applies.

The statement is well known for attractive processes: for the exclusion process see T. M. Liggett,
*Interacting Particle Systems* (1985), Chapter VIII; for the class of processes to which K-exclusion
belongs, C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada, arXiv:1701.07994, Lemma 3.2.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

open Growth (Rings)

variable {K : ℕ}

/-! ### A mean for a short time -/

section Short

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {f : Ω → ℝ}

theorem abs_semi_sub_le (hR : R.Nonneg) {M C : ℝ} (hf : ∀ x, |f x| ≤ M) (hC : ∀ x, |R.gen f x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : Ω) : |R.semi t f x - f x| ≤ C * t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ R.semi s f x)
    (f' := fun s ↦ R.semi s (R.gen f) x) (a := 0) (b := t) (C := C)
    (fun s _ ↦ (Rings.hasDerivAt_semi (Rings.tame_of_bounded hf) s x).hasDerivWithinAt)
    (fun s hs ↦ Rings.abs_semi_le hR hs.1 hC x) t ⟨ht, le_rfl⟩
  have h0 : R.semi 0 f x = f x := congrFun (Rings.semi_zero (Rings.tame_of_bounded hf)) x
  simpa only [h0, sub_zero, Real.norm_eq_abs] using h

/-- **For a short time `t` the mean of `f` is `f + t * gen f`, up to `C * t ^ 2`.** -/
theorem abs_semi_sub_gen_le (hR : R.Nonneg) {M M' C : ℝ} (hf : ∀ x, |f x| ≤ M)
    (hg : ∀ x, |R.gen f x| ≤ M') (hC : ∀ x, |R.gen (R.gen f) x| ≤ C) {t : ℝ} (ht : 0 ≤ t) (x : Ω) :
    |R.semi t f x - f x - t * R.gen f x| ≤ C * t ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s ↦ R.semi s f x - s * R.gen f x)
    (f' := fun s ↦ R.semi s (R.gen f) x - 1 * R.gen f x) (a := 0) (b := t) (C := C * t)
    (fun s _ ↦ ((Rings.hasDerivAt_semi (Rings.tame_of_bounded hf) s x).sub
      ((hasDerivAt_id s).mul_const (R.gen f x))).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (abs_semi_sub_le hR hg hC hs.1 x).trans (mul_le_mul_of_nonneg_left hs.2.le hC0))
    t ⟨ht, le_rfl⟩
  have h0 : R.semi 0 f x = f x := congrFun (Rings.semi_zero (Rings.tame_of_bounded hf)) x
  have h1 : R.semi t f x - f x - t * R.gen f x =
      R.semi t f x - t * R.gen f x - (R.semi 0 f x - 0 * R.gen f x) := by
    rw [h0]
    ring
  rw [h1]
  refine h.trans (le_of_eq ?_)
  ring

end Short

/-! ### Functions of finitely many places -/

/-- `f` depends on the numbers of particles of both rows at the places in `F` only. -/
def Local (F : Finset ℤ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) : Prop :=
  ∀ z z' : (ℤ → ℕ) × (ℤ → ℕ), (∀ j ∈ F, z.1 j = z'.1 j ∧ z.2 j = z'.2 j) → f z = f z'

variable {F F' : Finset ℤ} {f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ}

theorem Local.mono (hf : Local F f) (h : F ⊆ F') : Local F' f :=
  fun z z' h' ↦ hf z z' fun j hj ↦ h' j (h hj)

/-- After a ring of the bond `i` the function depends on the places `i` and `i + 1`, too. -/
theorem Local.ring (hf : Local F f) (i : ℤ) :
    Local (insert i (insert (i + 1) F)) fun z ↦ f (ringPair K i z) := by
  intro z z' h
  refine hf _ _ fun j hj ↦ ?_
  have h0 := h i (Finset.mem_insert_self _ _)
  have h1 := h (i + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h2 := h j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
  exact ⟨ringRow_congr h0.1 h1.1 h2.1, ringRow_congr h0.2 h1.2 h2.2⟩

/-- A ring far away changes nothing. -/
theorem Local.ring_eq (hf : Local F f) {i : ℤ} (h0 : i ∉ F) (h1 : i + 1 ∉ F)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) : f (ringPair K i z) = f z := by
  refine hf _ _ fun j hj ↦ ?_
  have h2 : j ≠ i := fun e ↦ h0 (e ▸ hj)
  have h3 : j ≠ i + 1 := fun e ↦ h1 (e ▸ hj)
  exact ⟨ringRow_of_ne h2 h3, ringRow_of_ne h2 h3⟩

theorem Local.continuous (hf : Local F f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have h1 : ∀ j ∈ F, ∀ᶠ z' in 𝓝 z, z.1 j = z'.1 j ∧ z.2 j = z'.2 j := by
    intro j _
    have c1 : Continuous fun z' : (ℤ → ℕ) × (ℤ → ℕ) ↦ z'.1 j :=
      (continuous_apply j).comp continuous_fst
    have c2 : Continuous fun z' : (ℤ → ℕ) × (ℤ → ℕ) ↦ z'.2 j :=
      (continuous_apply j).comp continuous_snd
    have e1 : ∀ᶠ n in 𝓝 (z.1 j), z.1 j = n := by
      rw [nhds_discrete]
      exact eventually_pure.2 rfl
    have e2 : ∀ᶠ n in 𝓝 (z.2 j), z.2 j = n := by
      rw [nhds_discrete]
      exact eventually_pure.2 rfl
    exact ((c1.tendsto z).eventually e1).and ((c2.tendsto z).eventually e2)
  have h2 : ∀ᶠ z' in 𝓝 z, f z = f z' :=
    ((eventually_all_finset F).2 h1).mono fun z' h ↦ hf z z' h
  exact tendsto_const_nhds.congr' h2

theorem Local.integrable (hf : Local F f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (π : Measure ((ℤ → ℕ) × (ℤ → ℕ))) [IsProbabilityMeasure π] : Integrable f π :=
  integrable_of_abs_le hf.continuous.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hM)

/-- What one ring of each of the bonds in `S` changes, added up. -/
def drift (K : ℕ) (S : Finset ℤ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : ℝ :=
  ∑ i ∈ S, (f (ringPair K i z) - f z)

theorem gen_eq_drift (n : ℕ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) :
    (pairRings K (bonds n)).gen f = drift K (bonds n) f := by
  funext z
  rw [Rings.gen_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_coe_sort (bonds n) fun i ↦ f (ringPair K i z) - f z)
  exact one_mul _

/-- Bonds that touch no place in `F` don't count. -/
theorem Local.drift_eq (hf : Local F f) {S S' : Finset ℤ} (hS : S ⊆ S')
    (h : ∀ i, i ∉ S → i ∉ F ∧ i + 1 ∉ F) : drift K S' f = drift K S f := by
  funext z
  refine (Finset.sum_subset hS fun i _ hi ↦ ?_).symm
  rw [hf.ring_eq (h i hi).1 (h i hi).2, sub_self]

/-- The places on which `drift K S f` depends. -/
def around (S F : Finset ℤ) : Finset ℤ :=
  F ∪ (S ∪ S.image fun i ↦ i + 1)

theorem Local.drift_local (hf : Local F f) (S : Finset ℤ) : Local (around S F) (drift K S f) := by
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
  have e1 : f (ringPair K i z) = f (ringPair K i z') := (hf.ring (K := K) i).mono h2 z z' h
  have e2 : f z = f z' := hf.mono h1 z z' h
  rw [e1, e2]

/-- Bonds enough for the places in `F`. -/
theorem exists_bonds (F S : Finset ℤ) :
    ∃ m : ℕ, S ⊆ bonds m ∧ ∀ i, i ∉ bonds m → i ∉ F ∧ i + 1 ∉ F := by
  refine ⟨F.sup Int.natAbs + S.sup Int.natAbs + 1, fun j hj ↦ ?_, fun i hi ↦ ⟨fun h ↦ hi ?_,
    fun h ↦ hi ?_⟩⟩
  · have h1 : j.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hj
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · have h1 : i.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) h
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · have h1 : (i + 1).natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) h
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem subset_bonds {m n : ℕ} (h : m ≤ n) : bonds m ⊆ bonds n :=
  Finset.Icc_subset_Icc (by omega) (by omega)

/-! ### The mean of the drift is zero -/

/-- On the line, too, the mean of `f` for a short time `t` is `f + t * drift`, up to `C * t ^ 2`,
with one `C` for all starts. -/
theorem exists_short_time (K : ℕ) (hf : Local F f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ∃ (m : ℕ) (C : ℝ), (∀ i, i ∉ bonds m → i ∉ F ∧ i + 1 ∉ F) ∧
      (∀ z, |drift K (bonds m) f z| ≤ C) ∧ ∀ (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)),
        |∫ ω, f (pairAfter K t (z, ω)) ∂law - f z - t * drift K (bonds m) f z| ≤
          C * (t : ℝ) ^ 2 := by
  obtain ⟨m, -, hm⟩ := exists_bonds F ∅
  have hg : Local (around (bonds m) F) (drift K (bonds m) f) := hf.drift_local (bonds m)
  obtain ⟨m', -, hm'⟩ := exists_bonds (around (bonds m) F) ∅
  let T : ℕ → ℝ := fun n ↦ (pairRings K (bonds n)).total + (pairRings K (bonds n)).total
  have b1 : ∀ z, |drift K (bonds m) f z| ≤ T m * M := by
    intro z
    rw [← gen_eq_drift]
    exact Growth.Line.abs_gen_le_total (nonneg_pairRings K (bonds m)) hM z
  have b2 : ∀ z, |drift K (bonds m') (drift K (bonds m) f) z| ≤ T m' * (T m * M) := by
    intro z
    rw [← gen_eq_drift]
    exact Growth.Line.abs_gen_le_total (nonneg_pairRings K (bonds m')) b1 z
  refine ⟨m, max (T m * M) (T m' * (T m * M)), hm, fun z ↦ (b1 z).trans (le_max_left _ _),
    fun t z ↦ ?_⟩
  -- the same in all large boxes
  have h1 : ∀ᶠ n : ℕ in atTop, |∫ ω, f (pairBox K n t (z, ω)) ∂law - f z -
      t * drift K (bonds m) f z| ≤ max (T m * M) (T m' * (T m * M)) * (t : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max m m')] with n hn
    have e1 : (pairRings K (bonds n)).gen f = drift K (bonds m) f :=
      (gen_eq_drift n f).trans
        (hf.drift_eq (subset_bonds ((le_max_left _ _).trans hn)) hm)
    have e2 : (pairRings K (bonds n)).gen (drift K (bonds m) f) =
        drift K (bonds m') (drift K (bonds m) f) :=
      (gen_eq_drift n _).trans
        (hg.drift_eq (subset_bonds ((le_max_right _ _).trans hn)) hm')
    have h2 := abs_semi_sub_gen_le (nonneg_pairRings K (bonds n)) hM (M' := T m * M)
      (C := T m' * (T m * M)) (fun x ↦ by rw [e1]; exact b1 x)
      (fun x ↦ by rw [e1, e2]; exact b2 x) t.coe_nonneg z
    rw [e1, ← mean_pairBox n t z hM] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let g : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous M hM
  have h3 : Tendsto (fun n : ℕ ↦ ∫ ω, f (pairBox K n t (z, ω)) ∂law) atTop
      (𝓝 (∫ ω, f (pairAfter K t (z, ω)) ∂law)) := tendsto_mean K t g tendsto_const_nhds
  exact le_of_tendsto ((h3.sub_const _).sub_const _).abs h1

section Still

variable {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))} [IsProbabilityMeasure π]

/-- **If the motion keeps the law `π`, then the mean of the drift is zero**, for every function of
finitely many places. -/
theorem integral_gen (hπ : ∀ t, (π.prod law).map (pairAfter K t) = π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) {S : Finset ℤ} (hS : ∀ i, i ∉ S → i ∉ F ∧ i + 1 ∉ F) :
    ∫ z, drift K S f z ∂π = 0 := by
  obtain ⟨m, C, hm, hb, h⟩ := exists_short_time K hf hM
  have e : drift K S f = drift K (bonds m) f := by
    have h1 : drift K (S ∪ bonds m) f = drift K S f :=
      hf.drift_eq Finset.subset_union_left hS
    have h2 : drift K (S ∪ bonds m) f = drift K (bonds m) f :=
      hf.drift_eq Finset.subset_union_right hm
    exact h1.symm.trans h2
  rw [e]
  have hsm := hf.continuous.stronglyMeasurable
  have i1 : Integrable f π := hf.integrable hM π
  have i2 : Integrable (drift K (bonds m) f) π := (hf.drift_local (bonds m)).integrable hb π
  have key : ∀ t : ℝ≥0, (t : ℝ) * |∫ z, drift K (bonds m) f z ∂π| ≤ C * (t : ℝ) ^ 2 := by
    intro t
    have h1 : ∫ z, ∫ ω, f (pairAfter K t (z, ω)) ∂law ∂π = ∫ z, f z ∂π := by
      have h2 := (motion_pair K).integral_lawAt π t hsm hM
      unfold lawAt at h2
      rw [hπ t] at h2
      exact h2.symm
    have i3 : Integrable (fun z ↦ ∫ ω, f (pairAfter K t (z, ω)) ∂law) π :=
      integrable_of_abs_le ((motion_pair K).stronglyMeasurable_mean t hsm).aestronglyMeasurable
        (ae_of_all _ fun z ↦ abs_integral_le_of_abs_le fun ω ↦ hM _)
    have i4 : Integrable (fun z ↦ ∫ ω, f (pairAfter K t (z, ω)) ∂law - f z) π := i3.sub i1
    have i5 : Integrable (fun z ↦ (t : ℝ) * drift K (bonds m) f z) π := i2.const_mul _
    have h3 : ∫ z, (∫ ω, f (pairAfter K t (z, ω)) ∂law - f z - t * drift K (bonds m) f z) ∂π =
        -((t : ℝ) * ∫ z, drift K (bonds m) f z ∂π) := by
      rw [integral_sub i4 i5, integral_sub i3 i1, h1, sub_self, zero_sub, integral_const_mul]
    have h4 := abs_integral_le_of_abs_le (m := π) (h t)
    rw [h3, abs_neg, abs_mul, abs_of_nonneg t.coe_nonneg] at h4
    exact h4
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb (fun _ ↦ 0, fun _ ↦ 0))
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have ht : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have h1 := key ⟨ε / (C + 1), ht.le⟩
  have h2 : |∫ z, drift K (bonds m) f z ∂π| ≤ C * (ε / (C + 1)) := by
    refine le_of_mul_le_mul_left ?_ ht
    calc ε / (C + 1) * |∫ z, drift K (bonds m) f z ∂π| ≤ C * (ε / (C + 1)) ^ 2 := h1
      _ = ε / (C + 1) * (C * (ε / (C + 1))) := by ring
  have h3 : C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h4 : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

/-- **If a function `f ≥ 0` of finitely many places has mean zero, then also after a ring.** -/
theorem integral_ring (hπ : ∀ t, (π.prod law).map (pairAfter K t) = π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z, 0 ≤ f z) (hf0 : ∫ z, f z ∂π = 0) (i : ℤ) :
    ∫ z, f (ringPair K i z) ∂π = 0 := by
  let S : Finset ℤ := insert i (F ∪ F.image fun j ↦ j - 1)
  have hS : ∀ j, j ∉ S → j ∉ F ∧ j + 1 ∉ F := by
    intro j hj
    refine ⟨fun h ↦ hj (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)), fun h ↦ hj ?_⟩
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j + 1, h, ?_⟩))
    omega
  have h1 := integral_gen hπ hf hM hS
  have hi : ∀ j, Integrable (fun z ↦ f (ringPair K j z)) π := fun j ↦
    (hf.ring j).integrable (fun z ↦ hM _) π
  have h2 : ∫ z, drift K S f z ∂π = ∑ j ∈ S, ∫ z, f (ringPair K j z) ∂π := by
    have h3 : ∫ z, drift K S f z ∂π = ∑ j ∈ S, ∫ z, (f (ringPair K j z) - f z) ∂π :=
      integral_finsetSum S fun j _ ↦ (hi j).sub (hf.integrable hM π)
    rw [h3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub (hi j) (hf.integrable hM π), hf0, sub_zero]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (s := S)
    (f := fun j ↦ ∫ z, f (ringPair K j z) ∂π) fun j _ ↦ integral_nonneg fun z ↦ h0 _).1
      (h2.symm.trans h1)
  exact h3 i (Finset.mem_insert_self _ _)

/-- The same for every finite list of rings. -/
theorem integral_rings (hπ : ∀ t, (π.prod law).map (pairAfter K t) = π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z, 0 ≤ f z) (hf0 : ∫ z, f z ∂π = 0) (l : List ℤ) :
    ∃ F' : Finset ℤ, Local F' (fun z ↦ f (ringsPair K l z)) ∧ ∫ z, f (ringsPair K l z) ∂π = 0 := by
  induction l with
  | nil => exact ⟨F, hf, hf0⟩
  | cons i l ih =>
    obtain ⟨F', h1, h2⟩ := ih
    exact ⟨insert i (insert (i + 1) F'), h1.ring i,
      integral_ring hπ h1 (fun z ↦ hM _) (fun z ↦ h0 _) h2 i⟩

/-! ### Nothing is lost -/

/-- **Almost surely a ring takes nothing away from the gaps.** -/
theorem ae_loss (hQ : π (atMost K ×ˢ atMost K)ᶜ = 0) (hS : π.map (Prod.map shift shift) = π)
    (hπ : ∀ t, (π.prod law).map (pairAfter K t) = π) (i : ℤ) : ∀ᵐ z ∂π, loss K i z = 0 := by
  -- the gap at `j`, cut off where it is too large
  let f : ℤ → (ℤ → ℕ) × (ℤ → ℕ) → ℝ := fun j z ↦ ((min (gap z j) (2 * K) : ℕ) : ℝ)
  have hL : ∀ j, Local {j} (f j) := by
    intro j z z' h
    have h1 := h j (Finset.mem_singleton_self j)
    have h2 : gap z j = gap z' j := by
      unfold gap
      rw [h1.1, h1.2]
    change ((min (gap z j) (2 * K) : ℕ) : ℝ) = ((min (gap z' j) (2 * K) : ℕ) : ℝ)
    rw [h2]
  have hM : ∀ j z, |f j z| ≤ ((2 * K : ℕ) : ℝ) := by
    intro j z
    have h1 : 0 ≤ f j z := Nat.cast_nonneg _
    rw [abs_of_nonneg h1]
    exact Nat.cast_le.2 (min_le_right _ _)
  have hf : ∀ z ∈ atMost K ×ˢ atMost K, ∀ j, f j z = gap z j := by
    intro z hz j
    have h1 : z.1 j ≤ K := hz.1 j
    have h2 : z.2 j ≤ K := hz.2 j
    have h3 : gap z j ≤ 2 * K := by
      unfold gap
      omega
    change ((min (gap z j) (2 * K) : ℕ) : ℝ) = gap z j
    rw [min_eq_left h3]
  have i0 : ∀ j, Integrable (f j) π := fun j ↦ (hL j).integrable (hM j) π
  have i1 : ∀ j k, Integrable (fun z ↦ f j (ringPair K k z)) π := fun j k ↦
    ((hL j).ring k).integrable (fun z ↦ hM j _) π
  have i2 : ∀ j k, Integrable (fun z ↦ f j (ringPair K k z) - f j z) π := fun j k ↦
    (i1 j k).sub (i0 j)
  -- the mean change of the gap at `i`
  have h1 : ∫ z, (f i (ringPair K (i - 1) z) - f i z) ∂π +
      ∫ z, (f i (ringPair K i z) - f i z) ∂π = 0 := by
    have hne : i - 1 ≠ i := by omega
    have h2 := integral_gen hπ (hL i) (hM i) (S := {i - 1, i}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk ⊢
      constructor <;> omega
    rw [← integral_add (i2 i (i - 1)) (i2 i i), ← h2]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact (Finset.sum_pair (f := fun k ↦ f i (ringPair K k z) - f i z) hne).symm
  -- all places are alike
  have hm : Measurable (Prod.map shift shift : (ℤ → ℕ) × (ℤ → ℕ) → (ℤ → ℕ) × (ℤ → ℕ)) :=
    measurable_shift.prodMap measurable_shift
  have h3 : ∫ z, (f i (ringPair K (i - 1) z) - f i z) ∂π =
      ∫ z, (f (i + 1) (ringPair K i z) - f (i + 1) z) ∂π := by
    have h4 := integral_map (μ := π) hm.aemeasurable
      (f := fun z ↦ f i (ringPair K (i - 1) z) - f i z)
      (by rw [hS]; exact (i2 i (i - 1)).aestronglyMeasurable)
    rw [hS] at h4
    rw [h4]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have e : i - 1 + 1 = i := by omega
    have e1 : ringPair K (i - 1) (Prod.map shift shift z) =
        Prod.map shift shift (ringPair K i z) := by
      have e2 := ringRow_shift K (i - 1) z.1
      have e3 := ringRow_shift K (i - 1) z.2
      rw [e] at e2 e3
      exact Prod.ext e2 e3
    change f i (ringPair K (i - 1) (Prod.map shift shift z)) - f i (Prod.map shift shift z) =
      f (i + 1) (ringPair K i z) - f (i + 1) z
    rw [e1]
    rfl
  have i3 : Integrable (fun z ↦ f i z + f (i + 1) z) π := (i0 i).add (i0 (i + 1))
  have i4 : Integrable (fun z ↦ f i (ringPair K i z) + f (i + 1) (ringPair K i z)) π :=
    (i1 i i).add (i1 (i + 1) i)
  have i5 : Integrable (fun z ↦
      f i z + f (i + 1) z - (f i (ringPair K i z) + f (i + 1) (ringPair K i z))) π := i3.sub i4
  -- so the mean loss is zero
  have h5 : ∫ z, (f i z + f (i + 1) z - (f i (ringPair K i z) + f (i + 1) (ringPair K i z))) ∂π =
      0 := by
    rw [h3, integral_sub (i1 (i + 1) i) (i0 (i + 1)), integral_sub (i1 i i) (i0 i)] at h1
    rw [integral_sub i3 i4, integral_add (i0 i) (i0 (i + 1)),
      integral_add (i1 i i) (i1 (i + 1) i)]
    linarith
  have h6 : ∀ᵐ z ∂π, f i z + f (i + 1) z -
      (f i (ringPair K i z) + f (i + 1) (ringPair K i z)) = loss K i z := by
    filter_upwards [ae_mem_of_compl_null hQ] with z hz
    have hz' : ringPair K i z ∈ atMost K ×ˢ atMost K := ⟨ringRow_le hz.1 i, ringRow_le hz.2 i⟩
    have h7 := gap_ring_le K i z
    have h8 : loss K i z + (gap (ringPair K i z) i + gap (ringPair K i z) (i + 1)) =
        gap z i + gap z (i + 1) := by
      unfold loss
      omega
    have h9 : (loss K i z : ℝ) + ((gap (ringPair K i z) i : ℝ) + gap (ringPair K i z) (i + 1)) =
        gap z i + gap z (i + 1) := by exact_mod_cast h8
    rw [hf z hz, hf z hz, hf _ hz', hf _ hz']
    linarith
  have h7 : ∫ z, (loss K i z : ℝ) ∂π = 0 := by rw [← integral_congr_ae h6, h5]
  have i6 : Integrable (fun z ↦ (loss K i z : ℝ)) π := i5.congr h6
  have h8 := (integral_eq_zero_iff_of_nonneg (μ := π) (f := fun z ↦ (loss K i z : ℝ))
    (fun z ↦ Nat.cast_nonneg _) i6).1 h7
  filter_upwards [h8] with z hz
  have hz' : (loss K i z : ℝ) = 0 := hz
  exact Nat.cast_eq_zero.1 hz'

/-- **Two rows with the same clocks, in a law that stays, are ordered.** -/
theorem ae_ordered (hQ : π (atMost K ×ˢ atMost K)ᶜ = 0) (hS : π.map (Prod.map shift shift) = π)
    (hπ : ∀ t, (π.prod law).map (pairAfter K t) = π) : ∀ᵐ z ∂π, z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  have h1 : ∀ (l : List ℤ) (i : ℤ), ∀ᵐ z ∂π, loss K i (ringsPair K l z) = 0 := by
    intro l i
    let f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ := fun z ↦ ((min (loss K i z) 1 : ℕ) : ℝ)
    have hL : Local {i, i + 1} f := by
      intro z z' h
      have a := h i (Finset.mem_insert_self _ _)
      have b := h (i + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h2 : loss K i z = loss K i z' := by
        simp only [loss, gap, ringPair, ringRow_left, ringRow_right, a.1, a.2, b.1, b.2]
      change ((min (loss K i z) 1 : ℕ) : ℝ) = ((min (loss K i z') 1 : ℕ) : ℝ)
      rw [h2]
    have h0 : ∀ z, 0 ≤ f z := fun z ↦ Nat.cast_nonneg _
    have hM : ∀ z, |f z| ≤ ((1 : ℕ) : ℝ) := fun z ↦ by
      rw [abs_of_nonneg (h0 z)]
      exact Nat.cast_le.2 (min_le_right _ _)
    have hf0 : ∫ z, f z ∂π = 0 := by
      refine integral_eq_zero_of_ae ((ae_loss hQ hS hπ i).mono fun z hz ↦ ?_)
      change ((min (loss K i z) 1 : ℕ) : ℝ) = 0
      rw [hz, Nat.zero_min, Nat.cast_zero]
    obtain ⟨F', h2, h3⟩ := integral_rings hπ hL hM h0 hf0 l
    have h4 := (integral_eq_zero_iff_of_nonneg (μ := π) (f := fun z ↦ f (ringsPair K l z))
      (fun z ↦ h0 _) (h2.integrable (fun z ↦ hM _) π)).1 h3
    filter_upwards [h4] with z hz
    have hz' : ((min (loss K i (ringsPair K l z)) 1 : ℕ) : ℝ) = 0 := hz
    have h5 : min (loss K i (ringsPair K l z)) 1 = 0 := Nat.cast_eq_zero.1 hz'
    omega
  have h2 : ∀ᵐ z ∂π, Quiet K z := ae_all_iff.2 fun l ↦ ae_all_iff.2 fun i ↦ h1 l i
  filter_upwards [h2, ae_mem_of_compl_null hQ] with z h3 h4
  exact h3.ordered h4.1 h4.2

end Still

end GroupApproximation.KExclusion.Equilibrium

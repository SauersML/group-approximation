import GroupApproximation.SmoothCAT.ThickeningCone

/-!
# A linear map that is bijective from a union of faces to a vector space

Let `C` be a union of faces of the cone of all nonnegative vectors in `ℝ^R`, and let `T` be a
linear map to a normed space `E` that is bijective from `C` to `E`. Then the faces of `C` are the
cones of a complete simplicial fan in `E`, and the inverse map `g` gives the coordinates.

* `exists_inverse`: the inverse is Lipschitz. The differences `x - x'` of vectors in `C` form a
  finite union of closed cones (`diffs`), and `T` has no zero there except `0`. So `c ‖d‖ ≤ ‖T d‖`
  for all differences `d`, since the unit sphere is compact.
* `apply_add_unit`: along a ray only one coordinate changes, as long as it is positive.
-/

namespace SmoothCAT

namespace Fan

/-- A union of faces of the cone of all nonnegative vectors. -/
structure IsConeOfFaces {R : Type*} (C : Set (R → ℝ)) : Prop where
  nonneg : ∀ x ∈ C, ∀ u, 0 ≤ x u
  mono : ∀ x ∈ C, ∀ y : R → ℝ, (∀ u, 0 ≤ y u) → (∀ u, y u ≠ 0 → x u ≠ 0) → y ∈ C

/-- The sets of coordinates whose faces belong to `C`. -/
def faceSets {R : Type*} (C : Set (R → ℝ)) : Set (Finset R) :=
  {s | ∀ y : R → ℝ, (∀ u, 0 ≤ y u) → (∀ u, y u ≠ 0 → u ∈ s) → y ∈ C}

/-- The differences of a nonnegative vector with support in `s` and one with support in `s'`. -/
def diffs {R : Type*} (s s' : Finset R) : Set (R → ℝ) :=
  {d | ∀ u, (u ∉ s → d u ≤ 0) ∧ (u ∉ s' → 0 ≤ d u)}

theorem isClosed_diffs {R : Type*} (s s' : Finset R) : IsClosed (diffs s s') := by
  show IsClosed {d : R → ℝ | ∀ u, (u ∉ s → d u ≤ 0) ∧ (u ∉ s' → 0 ≤ d u)}
  simp only [Set.setOf_forall, Set.setOf_and]
  exact isClosed_iInter fun u => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le (continuous_apply u) continuous_const)
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply u))

section Bound

variable {R E : Type*} [Fintype R] [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set (R → ℝ)}
  {T : (R → ℝ) →ₗ[ℝ] E}

theorem exists_bound_pair (hi : Set.InjOn T C) {s s' : Finset R} (hs : s ∈ faceSets C)
    (hs' : s' ∈ faceSets C) : ∃ c : ℝ, 0 < c ∧ ∀ d ∈ diffs s s', c * ‖d‖ ≤ ‖T d‖ := by
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have h0 : ∀ d ∈ diffs s s', T d = 0 → d = 0 := by
    intro d hd h
    have e : d = (fun u => max (d u) 0) - fun u => max (-d u) 0 := by
      funext u
      show d u = max (d u) 0 - max (-d u) 0
      rcases le_total (d u) 0 with h' | h'
      · rw [max_eq_right h', max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h', max_eq_right (by linarith)]
        ring
    have h1 : (fun u => max (d u) 0) ∈ C := by
      refine hs _ (fun u => le_max_right _ _) fun u hu => ?_
      by_contra h'
      exact hu (max_eq_right ((hd u).1 h'))
    have h2 : (fun u => max (-d u) 0) ∈ C := by
      refine hs' _ (fun u => le_max_right _ _) fun u hu => ?_
      by_contra h'
      exact hu (max_eq_right (neg_nonpos.2 ((hd u).2 h')))
    have h3 : (fun u => max (d u) 0) = fun u => max (-d u) 0 := by
      refine hi h1 h2 ?_
      rw [← sub_eq_zero, ← map_sub, ← e]
      exact h
    rw [e, h3, sub_self]
  have hpos : ∀ d ∈ Metric.sphere (0 : R → ℝ) 1 ∩ diffs s s', 0 < ‖T d‖ := by
    rintro d ⟨h1, h2⟩
    refine norm_pos_iff.2 fun h3 => ?_
    rw [h0 d h2 h3, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc, h⟩ := ((isCompact_sphere (0 : R → ℝ) 1).inter_right
    (isClosed_diffs s s')).exists_forall_le' hT.norm.continuousOn hpos
  refine ⟨c, hc, fun d hd => ?_⟩
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero, mul_zero]
    exact norm_nonneg _
  have hn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have h1 : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : R → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 : ‖d‖⁻¹ • d ∈ diffs s s' := fun u =>
    ⟨fun hu => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) ((hd u).1 hu),
      fun hu => mul_nonneg (inv_nonneg.2 hn.le) ((hd u).2 hu)⟩
  have h3 : c ≤ ‖T (‖d‖⁻¹ • d)‖ := h _ ⟨h1, h2⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at h3
  exact h3

theorem exists_bound (hi : Set.InjOn T C) : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ faceSets C, ∀ s' ∈ faceSets C,
    ∀ d ∈ diffs s s', c * ‖d‖ ≤ ‖T d‖ := by
  classical
  have h : ∀ a : Finset R × Finset R, ∃ c : ℝ, 0 < c ∧ (a.1 ∈ faceSets C → a.2 ∈ faceSets C →
      ∀ d ∈ diffs a.1 a.2, c * ‖d‖ ≤ ‖T d‖) := by
    intro a
    by_cases h : a.1 ∈ faceSets C ∧ a.2 ∈ faceSets C
    · obtain ⟨c, hc, h'⟩ := exists_bound_pair hi h.1 h.2
      exact ⟨c, hc, fun _ _ => h'⟩
    · exact ⟨1, one_pos, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose c hc h using h
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ c ⟨(∅, ∅), Finset.mem_univ _⟩
  exact ⟨c a, hc a, fun s hs s' hs' d hd => (mul_le_mul_of_nonneg_right
    (ha (s, s') (Finset.mem_univ _)) (norm_nonneg d)).trans (h (s, s') hs hs' d hd)⟩

/-- **The inverse of a linear map that is bijective from a union of faces to a normed space is
Lipschitz.** -/
theorem exists_inverse (hC : IsConeOfFaces C) (hi : Set.InjOn T C) (hs : ∀ p, ∃ x ∈ C, T x = p) :
    ∃ g : E → R → ℝ, (∀ p, g p ∈ C) ∧ (∀ p, T (g p) = p) ∧ (∀ x ∈ C, g (T x) = x) ∧
      ∃ c, LipschitzWith c g := by
  classical
  choose g hg hT using hs
  obtain ⟨c, hc, h⟩ := exists_bound hi
  refine ⟨g, hg, hT, fun x hx => hi (hg _) hx (hT _), ⟨c⁻¹, (inv_pos.2 hc).le⟩,
    lipschitzWith_iff_dist_le_mul.2 fun p q => ?_⟩
  have hF : ∀ p, (Finset.univ.filter fun u => g p u ≠ 0) ∈ faceSets C := fun p y hy hy' =>
    hC.mono _ (hg p) y hy fun u hu => (Finset.mem_filter.1 (hy' u hu)).2
  have hz : ∀ p u, u ∉ (Finset.univ.filter fun u => g p u ≠ 0) → g p u = 0 := by
    intro p u hu
    by_contra h'
    exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, h'⟩)
  have hd : g p - g q ∈ diffs (Finset.univ.filter fun u => g p u ≠ 0)
      (Finset.univ.filter fun u => g q u ≠ 0) := by
    intro u
    have h1 := hC.nonneg _ (hg p) u
    have h2 := hC.nonneg _ (hg q) u
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · show g p u - g q u ≤ 0
      rw [hz p u hu]
      linarith
    · show 0 ≤ g p u - g q u
      rw [hz q u hu]
      linarith
  have h1 := h _ (hF p) _ (hF q) _ hd
  rw [map_sub, hT p, hT q] at h1
  show dist (g p) (g q) ≤ c⁻¹ * dist p q
  rw [dist_eq_norm, dist_eq_norm, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h1

end Bound

/-- The basis vector at `u`. -/
noncomputable def unitVec {R : Type*} [DecidableEq R] (u : R) : R → ℝ :=
  fun k => if u = k then 1 else 0

/-- Along the ray `u` only the coordinate at `u` changes, as long as it is positive. -/
theorem apply_add_unit {R E : Type*} [DecidableEq R] [AddCommGroup E] [Module ℝ E]
    {C : Set (R → ℝ)} (hC : IsConeOfFaces C) {T : (R → ℝ) →ₗ[ℝ] E} {g : E → R → ℝ}
    (h1 : ∀ p, g p ∈ C) (h2 : ∀ p, T (g p) = p) (h3 : ∀ x ∈ C, g (T x) = x) {p : E} {u : R} {r : ℝ}
    (hp : 0 < g p u) (hr : 0 < g p u + r) :
    g (p + r • T (unitVec u)) = g p + r • unitVec u := by
  have hu : ∀ k, (g p + r • unitVec u : R → ℝ) k = g p k + r * (if u = k then 1 else 0) :=
    fun _ => rfl
  have h : (g p + r • unitVec u : R → ℝ) ∈ C := by
    refine hC.mono _ (h1 p) _ (fun k => ?_) fun k hk => ?_
    · rw [hu]
      by_cases e : u = k
      · rw [if_pos e, mul_one, ← e]
        exact hr.le
      · rw [if_neg e, mul_zero, add_zero]
        exact hC.nonneg _ (h1 p) k
    · rw [hu] at hk
      by_cases e : u = k
      · rw [← e]
        exact hp.ne'
      · rw [if_neg e, mul_zero, add_zero] at hk
        exact hk
  have e : p + r • T (unitVec u) = T (g p + r • unitVec u) := by
    rw [map_add, map_smul, h2]
  rw [e, h3 _ h]

end Fan

end SmoothCAT

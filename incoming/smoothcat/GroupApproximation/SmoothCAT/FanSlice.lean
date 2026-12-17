import GroupApproximation.SmoothCAT.FanCone

/-!
# The subdivision of a hyperplane section

Let `C` be a union of faces of the cone of all nonnegative vectors in `ℝ^U`, and `L` a linear form.
The set `zeros C L` of the zeros of `L` in `C` is a union of convex cones, one for each possible
support. `isSlice` is the barycentric subdivision of these cones, relative to a complex `P` whose
vertices are rays of `C` with `L = 0`: the new vertices are the supports that do not come from `P`
(`cells`), each with an arbitrary vector of this support (`cvec`).
-/

namespace SmoothCAT

namespace Fan

open Thicken

theorem isConeOfFaces_chainCone {V U J : Type*} (io : V → U) (P : Set (Finset V)) (Q : Set J)
    (b : J → Finset U) : IsConeOfFaces (chainCone io P Q b) :=
  ⟨fun _ hx => hx.1, fun _ hx _ hy h => chainCone_mono hx hy h⟩

section Vectors

variable {V U : Type*}

/-- The zeros of the linear form `L` in `C`. -/
def zeros (C : Set (U → ℝ)) (L : (U → ℝ) →ₗ[ℝ] ℝ) : Set (U → ℝ) := {z | z ∈ C ∧ L z = 0}

/-- The supports of the vectors in `Z`, without the sets that come from `P`. -/
def cells [DecidableEq U] (io : V → U) (P : Set (Finset V)) (Z : Set (U → ℝ)) : Set (Finset U) :=
  {σ | (∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ) ∧ ∀ s ∈ P, s.image io ≠ σ}

open Classical in
/-- A vector in `Z` with the support `σ`, if there is one. -/
noncomputable def cvec (Z : Set (U → ℝ)) (σ : Finset U) : U → ℝ :=
  if h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ then h.choose else 0

theorem cvec_spec {Z : Set (U → ℝ)} {σ : Finset U} (h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ) :
    cvec Z σ ∈ Z ∧ ∀ u, cvec Z σ u ≠ 0 ↔ u ∈ σ := by
  have e : cvec Z σ = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec

theorem cvec_nonneg {Z : Set (U → ℝ)} (hZ : ∀ z ∈ Z, ∀ u, 0 ≤ z u) (σ : Finset U) (u : U) :
    0 ≤ cvec Z σ u := by
  by_cases h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ
  · exact hZ _ (cvec_spec h).1 u
  · have e : cvec Z σ = 0 := dif_neg h
    rw [e]
    exact le_rfl

theorem form_unitVec {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i : ι) :
    form w (unitVec i) = w i := by
  rw [form_apply]
  refine (Fintype.sum_eq_single i fun k hk => ?_).trans ?_
  · have e : unitVec i k = 0 := if_neg fun h => hk h.symm
    rw [e, zero_mul]
  · have e : unitVec i i = 1 := if_pos rfl
    rw [e, one_mul]

/-- A linear map of the image of `chainMap`. -/
theorem map_chainMap {J F : Type*} [Fintype V] [Fintype J] [DecidableEq U] [AddCommGroup F]
    [Module ℝ F] (L : (U → ℝ) →ₗ[ℝ] F) (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) :
    L (chainMap io m x) = ∑ k, x k • L (col io m k) := by
  have e : chainMap io m x = ∑ k, x k • col io m k := by
    funext u
    exact (chainMap_apply io m x u).trans
      (Finset.sum_apply u Finset.univ fun k => x k • col io m k).symm
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul L (x k) (col io m k)

end Vectors

section Slice

variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U] {io : V → U} {P : Set (Finset V)}
  {C : Set (U → ℝ)} {L : (U → ℝ) →ₗ[ℝ] ℝ}

theorem maps_zeros (hC : IsConeOfFaces C) (hPC : ∀ s ∈ P, ∃ z ∈ C, ∀ v ∈ s, z (io v) ≠ 0)
    (hL : ∀ v, L (unitVec (io v)) = 0) {x : V ⊕ Finset U → ℝ}
    (hx : x ∈ chainCone io P (cells io P (zeros C L)) fun σ => σ) :
    chainMap io (cvec (zeros C L)) x ∈ zeros C L := by
  have hm := cvec_nonneg (Z := zeros C L) fun z hz => hC.nonneg z hz.1
  have hb : ∀ σ ∈ cells io P (zeros C L), ∀ u, cvec (zeros C L) σ u ≠ 0 ↔ u ∈ σ :=
    fun σ hσ => (cvec_spec hσ.1).2
  have hn := chainMap_nonneg (io := io) hm hx.1
  refine ⟨?_, ?_⟩
  · by_cases h : ∃ σ₀, x (Sum.inr σ₀) ≠ 0
    · obtain ⟨σ₀, h⟩ := h
      obtain ⟨σ, hσ, -, hu⟩ := exists_top hm hb hx h
      obtain ⟨z, hz, hz'⟩ := hσ.1
      exact hC.mono z hz.1 _ hn fun u h1 => (hz' u).2 ((hu u).1 h1)
    · obtain ⟨s, hs, hsx⟩ := hx.2.1
      obtain ⟨z, hz, hz'⟩ := hPC s hs
      refine hC.mono z hz _ hn fun u h1 => ?_
      obtain ⟨v | σ, h2, h3⟩ := (chainMap_ne_zero hm hx.1).1 h1
      · rw [← col_inl_ne_zero.1 h3]
        exact hz' v (hsx v h2)
      · exact (h ⟨σ, h2⟩).elim
  · rw [map_chainMap]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases k with v | σ
    · have e : L (col io (cvec (zeros C L)) (Sum.inl v)) = 0 := hL v
      rw [e, smul_zero]
    · by_cases h : x (Sum.inr σ) = 0
      · rw [h, zero_smul]
      · have e : L (col io (cvec (zeros C L)) (Sum.inr σ)) = 0 :=
          (cvec_spec (hx.2.2.1 σ h).1.1).1.2
        rw [e, smul_zero]

/-- **The barycentric subdivision of the zeros of `L` in `C`, relative to `P`.** -/
theorem isSlice (hio : Function.Injective io) (h0 : ∅ ∈ P) (hP : ∀ s ∈ P, ∀ s' ⊆ s, s' ∈ P)
    (hC : IsConeOfFaces C) (hPC : ∀ s ∈ P, ∃ z ∈ C, ∀ v ∈ s, z (io v) ≠ 0)
    (hL : ∀ v, L (unitVec (io v)) = 0) :
    IsSlice io P (cells io P (zeros C L)) (fun σ => σ) (cvec (zeros C L)) (zeros C L) where
  io_inj := hio
  empty := h0
  m_nonneg := cvec_nonneg fun z hz => hC.nonneg z hz.1
  m_ne_zero _ hσ := (cvec_spec hσ.1).2
  b_inj _ _ _ _ e := e
  nonneg z hz := hC.nonneg z hz.1
  maps _ hx := maps_zeros hC hPC hL hx
  split z hz := by
    classical
    obtain ⟨σ, hσ⟩ : ∃ σ : Finset U, ∀ u, u ∈ σ ↔ z u ≠ 0 :=
      ⟨Finset.univ.filter fun u => z u ≠ 0, fun u => by simp⟩
    by_cases h : ∃ s ∈ P, s.image io = σ
    · obtain ⟨s, hs, e⟩ := h
      refine Or.inl ⟨s, hs, fun u hu => ?_⟩
      have h1 : u ∈ s.image io := by
        rw [e]
        exact (hσ u).2 hu
      exact Finset.mem_image.1 h1
    · exact Or.inr ⟨σ, ⟨⟨z, hz, fun u => (hσ u).symm⟩, fun s hs e => h ⟨s, hs, e⟩⟩,
        fun u => (hσ u).symm⟩
  disj σ hσ s hs := by
    by_contra h
    refine hσ.2 (s.filter fun v => io v ∈ σ) (hP s hs _ (Finset.filter_subset _ _)) ?_
    ext u
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    · intro hu
      by_contra h'
      exact h ⟨u, hu, fun v hv e =>
        h' ⟨v, Finset.mem_filter.2 ⟨hv, by rw [e]; exact hu⟩, e⟩⟩
  sub z hz σ hσ c hc hle := by
    have h1 := (cvec_spec hσ.1).1
    refine ⟨hC.mono z hz.1 _ (fun u => sub_nonneg.2 (hle u)) fun u hu h => hu ?_, ?_⟩
    · have h2 := hle u
      have h3 := mul_nonneg hc (hC.nonneg _ h1.1 u)
      show z u - c * cvec (zeros C L) σ u = 0
      linarith
    · have e : (fun u => z u - c * cvec (zeros C L) σ u) = z - c • cvec (zeros C L) σ := rfl
      rw [e, map_sub, map_smul, hz.2, h1.2, smul_zero, sub_zero]

end Slice

end Fan

end SmoothCAT

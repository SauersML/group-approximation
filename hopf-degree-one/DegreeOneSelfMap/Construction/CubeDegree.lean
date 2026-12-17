/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.BoxHomology
public import DegreeOneSelfMap.Construction.Degree

/-!
# The top homology of the double of a product with a cube

Let `D` be a compact domain in `ℝ^ι` with at least two coordinates, and let `Q` be its product with
a cube, a connected domain in `ℝ^(k+1)`.  The three results of `Degree` for the double of `Q` hold
if the dimension of `ℝ^ι` is at most `k`, for every number of boxes.

* `Domain.IsCube.homology_double`: the top homology of the double of `Q` is `ℤ`.
* `Domain.IsCube.isIso_of_coversTopOnce`: a map that covers the open top once is an isomorphism on
  the top homology.
* `Domain.IsCube.hasDegreeOne_comp_self`: the square of such a map has degree one.

The reason.  Close to `D` there are finite unions `V` of open boxes in `ℝ^ι`, from inside and from
outside, and such a union has no homology from degree `card ι` on
(`isZero_homology_iUnion_openBox`).  The products of these `V` with an open cube are close to `Q`,
and they shrink to `V` (`Domain.IsCube.acyclicFrom`).
-/

@[expose] public section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace DegreeOneSelfMap.Construction

namespace Domain

/-! ## The product of a set with an open cube -/

section CubeOver

variable {ι κ : Type}

/-- The product of `V` with the open cube `(-ρ, ρ)^κ`. -/
def cubeOver (κ : Type) (V : Set (ι → ℝ)) (ρ : ℝ) : Set (ι ⊕ κ → ℝ) :=
  {z | (fun a ↦ z (.inl a)) ∈ V ∧ ∀ j, |z (.inr j)| < ρ}

/-- The product with an open cube has no more homology than the set itself. -/
theorem isZero_homology_cubeOver {V : Set (ι → ℝ)} {ρ : ℝ} (hρ : 0 < ρ) {i : ℕ}
    (hV : IsZero (Homology i V)) : IsZero (Homology i (cubeOver κ V ρ)) := by
  let r : C(cubeOver κ V ρ, V) :=
    { toFun := fun z ↦ ⟨fun a ↦ z.1 (.inl a), z.2.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _
        exact (continuous_apply (Sum.inl a)).comp continuous_subtypeVal }
  let s : C(V, cubeOver κ V ρ) :=
    { toFun := fun x ↦ ⟨Sum.elim x.1 fun _ ↦ 0, x.2, fun _ ↦ by
        change |(0 : ℝ)| < ρ
        rwa [abs_zero]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi ?_) _
        rintro (a | j)
        · exact (continuous_apply a).comp continuous_subtypeVal
        · exact (continuous_const : Continuous fun _ : V ↦ (0 : ℝ)) }
  have h : (s.comp r).Homotopic (.id (cubeOver κ V ρ)) := by
    refine ⟨⟨⟨fun p ↦ ⟨Sum.elim (fun a ↦ p.2.1 (.inl a)) fun j ↦ (p.1 : ℝ) * p.2.1 (.inr j), ?_⟩,
      ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · refine ⟨p.2.2.1, fun j ↦ ?_⟩
      change |(p.1 : ℝ) * p.2.1 (.inr j)| < ρ
      rw [abs_mul, abs_of_nonneg p.1.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans_lt (p.2.2.2 j)
    · refine Continuous.subtype_mk (continuous_pi ?_) _
      rintro (a | j)
      · exact (continuous_apply (Sum.inl a)).comp (continuous_subtypeVal.comp continuous_snd)
      · exact (continuous_subtypeVal.comp continuous_fst).mul
          ((continuous_apply (Sum.inr j)).comp (continuous_subtypeVal.comp continuous_snd))
    · refine Subtype.ext (funext ?_)
      rintro (a | j)
      · rfl
      · change (0 : ℝ) * z.1 (Sum.inr j) = 0
        exact zero_mul _
    · refine Subtype.ext (funext ?_)
      rintro (a | j)
      · rfl
      · change (1 : ℝ) * z.1 (Sum.inr j) = z.1 (Sum.inr j)
        exact one_mul _
  exact isZero_of_factor r s h hV

end CubeOver

/-! ## Open boxes around closed boxes -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A closed box inside an open set lies in an open box inside this open set. -/
theorem exists_openBox [Nonempty ι] {U : Set (ι → ℝ)} (hU : IsOpen U) {l u : ι → ℝ}
    (h : Set.Icc l u ⊆ U) :
    ∃ l' u' : ι → ℝ, Set.Icc l u ⊆ Set.pi Set.univ (fun b ↦ Set.Ioo (l' b) (u' b)) ∧
      Set.pi Set.univ (fun b ↦ Set.Ioo (l' b) (u' b)) ⊆ U := by
  by_cases hlu : l ≤ u
  · obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU h
    refine ⟨fun b ↦ l b - δ, fun b ↦ u b + δ, fun x hx ↦ Set.mem_univ_pi.2 fun b ↦ ?_,
      fun x hx ↦ hsub ?_⟩
    · have h₁ : l b ≤ x b := hx.1 b
      have h₂ : x b ≤ u b := hx.2 b
      have h₃ : l b - δ < x b ∧ x b < u b + δ := ⟨by linarith, by linarith⟩
      exact h₃
    · refine Metric.mem_thickening_iff.2 ⟨fun b ↦ max (l b) (min (x b) (u b)),
        ⟨fun b ↦ le_max_left _ _, fun b ↦ max_le (hlu b) (min_le_right _ _)⟩, ?_⟩
      refine (dist_pi_lt_iff hδ).2 fun b ↦ ?_
      have h₁ : l b - δ < x b ∧ x b < u b + δ := Set.mem_univ_pi.1 hx b
      obtain ⟨h₂, h₃⟩ := h₁
      change dist (x b) (max (l b) (min (x b) (u b))) < δ
      rw [Real.dist_eq, abs_lt]
      rcases le_total (x b) (u b) with h₄ | h₄
      · rw [min_eq_left h₄]
        rcases le_total (l b) (x b) with h₅ | h₅
        · rw [max_eq_right h₅]
          constructor <;> linarith
        · rw [max_eq_left h₅]
          constructor <;> linarith
      · rw [min_eq_right h₄, max_eq_right (hlu b)]
        constructor <;> linarith
  · refine ⟨0, 0, fun x hx ↦ absurd (hx.1.trans hx.2) hlu, fun x hx ↦ ?_⟩
    obtain ⟨b⟩ := ‹Nonempty ι›
    have h₁ : (0 : ℝ) < x b ∧ x b < 0 := Set.mem_univ_pi.1 hx b
    exact absurd h₁.2 (lt_asymm h₁.1)

/-- For `a < a'` there is a set between `{H ≤ a}` and `{H < a'}` without homology from degree
`card ι` on: a finite union of open boxes. -/
theorem exists_iUnion_openBox (D : Domain ι) (h2 : 2 ≤ Fintype.card ι) {a a' : ℝ}
    (ha : |a| ≤ D.c) (haa : a < a') :
    ∃ V : Set (ι → ℝ), (∀ x, D.H x ≤ a → x ∈ V) ∧ (∀ x ∈ V, D.H x < a') ∧
      ∀ i, Fintype.card ι ≤ i → IsZero (Homology i V) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨l, u, hlu⟩ := D.boxes a ha
  have hopen : IsOpen {x | D.H x < a'} := isOpen_lt D.H.continuous continuous_const
  have h₁ : ∀ j, Set.Icc (l j) (u j) ⊆ {x | D.H x < a'} := fun j x hx ↦ by
    have h₂ : x ∈ {x | D.H x ≤ a} := by
      rw [hlu]
      exact Set.mem_iUnion.2 ⟨j, hx⟩
    exact lt_of_le_of_lt h₂ haa
  choose l' u' h₃ h₄ using fun j : Fin D.num ↦ exists_openBox hopen (h₁ j)
  refine ⟨⋃ j, Set.pi Set.univ fun b ↦ Set.Ioo (l' j b) (u' j b), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun i hi ↦ isZero_homology_iUnion_openBox l' u' hi h2⟩
  · have h₂ : x ∈ {x | D.H x ≤ a} := hx
    rw [hlu] at h₂
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₂
    exact Set.mem_iUnion.2 ⟨j, h₃ j hj⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact h₄ j hj

/-! ## The product of a domain with a cube -/

variable {D : Domain ι} {Q : Domain (ι ⊕ κ)}

/-- Deep inside the product `D.H` is bounded by a negative number. -/
theorem IsCube.exists_le_neg (hQ : D.IsCube Q) :
    ∃ b : ℝ, 0 < b ∧ b ≤ D.c ∧
      ∀ z : ι ⊕ κ → ℝ, Q.H z ≤ -Q.c → D.H (fun a ↦ z (.inl a)) ≤ -b := by
  have hc := Q.c_pos
  have hcont : Continuous fun z : ι ⊕ κ → ℝ ↦ D.H fun a ↦ z (.inl a) :=
    D.H.continuous.comp (continuous_pi fun a ↦ continuous_apply (Sum.inl a))
  have hcomp : IsCompact {z | Q.H z ≤ -Q.c} := by
    refine Q.isCompact_le.of_isClosed_subset
      (isClosed_le Q.H.continuous continuous_const) fun z hz ↦ ?_
    have h₁ : Q.H z ≤ -Q.c := hz
    have h₂ : Q.H z ≤ Q.c := by linarith
    exact h₂
  rcases Set.eq_empty_or_nonempty {z | Q.H z ≤ -Q.c} with h | h
  · refine ⟨D.c, D.c_pos, le_rfl, fun z hz ↦ ?_⟩
    have h₁ : z ∈ {z | Q.H z ≤ -Q.c} := hz
    rw [h] at h₁
    exact False.elim h₁
  · obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn h hcont.continuousOn
    have h₀ : Q.H z₀ ≤ -Q.c := hz₀
    have h₁ : D.H (fun a ↦ z₀ (.inl a)) < 0 := ((hQ.lt_iff z₀).1 (by linarith)).1
    refine ⟨min (-D.H fun a ↦ z₀ (.inl a)) D.c, lt_min (by linarith) D.c_pos, min_le_right _ _,
      fun z hz ↦ ?_⟩
    have h₂ : D.H (fun a ↦ z (.inl a)) ≤ D.H fun a ↦ z₀ (.inl a) := isMaxOn_iff.1 hmax z hz
    linarith [min_le_left (-D.H fun a ↦ z₀ (.inl a)) D.c]

/-- The product of a domain in `ℝ^ι` with a cube is close to sets without homology from degree
`card ι` on, however many boxes it has. -/
theorem IsCube.acyclicFrom (hQ : D.IsCube Q) (h2 : 2 ≤ Fintype.card ι) :
    Q.AcyclicFrom (Fintype.card ι) := by
  have hc := Q.c_pos
  constructor
  · obtain ⟨b, hb, hbD, hbQ⟩ := hQ.exists_le_neg
    obtain ⟨V, hV₁, hV₂, hV⟩ := D.exists_iUnion_openBox h2 (a := -b) (a' := 0)
      (by rw [abs_neg, abs_of_pos hb]; exact hbD) (by linarith)
    refine ⟨cubeOver κ V 1, fun z hz ↦ ⟨hV₁ _ (hbQ z hz), fun j ↦ ?_⟩,
      fun z hz ↦ (hQ.lt_iff z).2 ⟨hV₂ _ hz.1, fun j ↦ ?_⟩,
      fun i hi _ ↦ isZero_homology_cubeOver one_pos (hV i hi)⟩
    · have h₁ := ((hQ.lt_iff z).1 (by linarith)).2 j
      linarith
    · have h₁ := hz.2 j
      linarith
  · obtain ⟨V, hV₁, hV₂, hV⟩ := D.exists_iUnion_openBox h2 (a := 0) (a' := Q.c / 2)
      (by rw [abs_zero]; exact D.c_pos.le) (by linarith)
    refine ⟨cubeOver κ V (1 + Q.c / 2), fun z hz ↦ ?_, fun z hz ↦ ?_,
      fun i hi _ ↦ isZero_homology_cubeOver (by linarith) (hV i hi)⟩
    · obtain ⟨h₁, h₂⟩ := (hQ.le_iff z 0 le_rfl).1 hz
      refine ⟨hV₁ _ h₁, fun j ↦ ?_⟩
      have h₃ := h₂ j
      linarith
    · have h₁ : Q.H z ≤ Q.c / 2 := by
        refine (hQ.le_iff z (Q.c / 2) (by linarith)).2 ⟨(hV₂ _ hz.1).le, fun j ↦ ?_⟩
        have h₂ := hz.2 j
        linarith
      linarith

/-! ## The main results -/

variable {k : ℕ}

/-- **The double of a product with a cube is orientable**: `H_(k+1)(M; ℤ) ≅ ℤ`, for every number of
boxes. -/
theorem IsCube.homology_double (hQ : D.IsCube Q) (hι : Fintype.card (ι ⊕ κ) = k + 1)
    (h2 : 2 ≤ Fintype.card ι) (hk : Fintype.card ι ≤ k) (hD : _root_.IsConnected Q.carrier) :
    Nonempty (Homology (k + 1) Q.double ≅ ModuleCat.of ℤ ℤ) :=
  (hQ.acyclicFrom h2).homology_double hι (by omega) hk hD

/-- A map of this double that covers the open top once has degree `±1`: it is an isomorphism on
`H_(k+1)(M; ℤ)`. -/
theorem IsCube.isIso_of_coversTopOnce (hQ : D.IsCube Q) (hι : Fintype.card (ι ⊕ κ) = k + 1)
    (h2 : 2 ≤ Fintype.card ι) (hk : Fintype.card ι ≤ k) (hD : _root_.IsConnected Q.carrier)
    {f : C(Q.double, Q.double)} (hf : Q.CoversTopOnce f) : IsIso (homologyMap (k + 1) f) :=
  (hQ.acyclicFrom h2).isIso_of_coversTopOnce hι (by omega) hk hD hf

/-- The square of such a map has degree one. -/
theorem IsCube.hasDegreeOne_comp_self (hQ : D.IsCube Q) (hι : Fintype.card (ι ⊕ κ) = k + 1)
    (h2 : 2 ≤ Fintype.card ι) (hk : Fintype.card ι ≤ k) (hD : _root_.IsConnected Q.carrier)
    {f : C(Q.double, Q.double)} (hf : Q.CoversTopOnce f) : HasDegreeOne (k + 1) (f.comp f) :=
  (hQ.acyclicFrom h2).hasDegreeOne_comp_self hι (by omega) hk hD hf

end Domain

end DegreeOneSelfMap.Construction

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # Finite-stage detection of a null-homotopy -/

@[expose] public section

namespace K1Injectivity

namespace LIX

open scoped Pointwise

noncomputable section

variable {B : Type*} [CStarAlgebra B]

/-! ### Unitaries lying in a ⋆-subalgebra -/

/-- The unitaries of `B` whose underlying element lies in the ⋆-subalgebra `S`.  When `S` is
closed this is the unitary group of `S`, viewed inside that of `B`; `subUnitary` and
`ofSubUnitary` are the translation. -/
def unitaryIn (S : StarSubalgebra ℂ B) : Set (unitary B) := {u | (u : B) ∈ S}

@[simp]
theorem mem_unitaryIn {S : StarSubalgebra ℂ B} {u : unitary B} :
    u ∈ unitaryIn S ↔ (u : B) ∈ S :=
  Iff.rfl

theorem one_mem_unitaryIn (S : StarSubalgebra ℂ B) : (1 : unitary B) ∈ unitaryIn S :=
  one_mem S

theorem unitaryIn_mul_subset (S : StarSubalgebra ℂ B) :
    unitaryIn S * unitaryIn S ⊆ unitaryIn S := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact mem_unitaryIn.mpr (mul_mem (mem_unitaryIn.mp hu) (mem_unitaryIn.mp hv))

theorem unitaryIn_mono {S T : StarSubalgebra ℂ B} (h : S ≤ T) : unitaryIn S ⊆ unitaryIn T :=
  fun _ hu => h hu

/-- A unitary of `B` lying in `S` is a unitary of `S`. -/
def subUnitary {S : StarSubalgebra ℂ B} (u : unitary B) (hu : (u : B) ∈ S) : unitary S :=
  ⟨⟨(u : B), hu⟩, Subtype.ext (Unitary.star_mul_self_of_mem u.2),
    Subtype.ext (Unitary.mul_star_self_of_mem u.2)⟩

@[simp]
theorem coe_subUnitary {S : StarSubalgebra ℂ B} (u : unitary B) (hu : (u : B) ∈ S) :
    ((subUnitary u hu : S) : B) = (u : B) :=
  rfl

/-- A unitary of the ⋆-subalgebra `S` is a unitary of `B`. -/
def ofSubUnitary {S : StarSubalgebra ℂ B} (w : unitary S) : unitary B :=
  ⟨((w : S) : B),
    congrArg (fun z : S => (z : B)) (Unitary.star_mul_self_of_mem w.2),
    congrArg (fun z : S => (z : B)) (Unitary.mul_star_self_of_mem w.2)⟩

@[simp]
theorem coe_ofSubUnitary {S : StarSubalgebra ℂ B} (w : unitary S) :
    ((ofSubUnitary w : unitary B) : B) = ((w : S) : B) :=
  rfl

theorem ofSubUnitary_subUnitary {S : StarSubalgebra ℂ B} (u : unitary B) (hu : (u : B) ∈ S) :
    ofSubUnitary (subUnitary u hu) = u :=
  Subtype.ext rfl

theorem continuous_ofSubUnitary {S : StarSubalgebra ℂ B} :
    Continuous (ofSubUnitary : unitary S → unitary B) :=
  Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _

/-! ### Closed ⋆-subalgebras absorb real scalars and exponentials -/

theorem real_smul_mem {S : StarSubalgebra ℂ B} {y : B} (hy : y ∈ S) (r : ℝ) : r • y ∈ S := by
  simpa using S.smul_mem hy (r : ℂ)

/-- A closed ⋆-subalgebra contains the exponential of each of its elements: it contains every
partial sum of the exponential series, and that series converges. -/
theorem exp_mem_of_isClosed {S : StarSubalgebra ℂ B} (hS : IsClosed (S : Set B))
    {x : B} (hx : x ∈ S) : NormedSpace.exp x ∈ S := by
  refine hS.mem_of_tendsto
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => ?_)
  exact SetLike.mem_coe.mpr (sum_mem fun i _ => S.smul_mem (pow_mem hx i) _)

/-! ### Null-homotopy inside a stage -/

/-- Inside a *closed* ⋆-subalgebra containing a selfadjoint element `x`, the exponential unitary
`exp (i x)` is joined to `1` by the path `t ↦ exp (i t x)`, which never leaves the subalgebra. -/
theorem joinedIn_unitaryIn_one_expUnitary {S : StarSubalgebra ℂ B} (hS : IsClosed (S : Set B))
    {x : selfAdjoint B} (hx : (x : B) ∈ S) :
    JoinedIn (unitaryIn S) 1 (selfAdjoint.expUnitary x) := by
  refine ⟨selfAdjoint.expUnitaryPathToOne x, fun t => ?_⟩
  show ((selfAdjoint.expUnitary ((t : ℝ) • x) : unitary B) : B) ∈ S
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
  exact exp_mem_of_isClosed hS (S.smul_mem (real_smul_mem hx _) Complex.I)

/-- **The local step.**  Two unitaries of `B` that lie in a closed ⋆-subalgebra `S` and are at
distance less than `2` are joined by a path *inside* `S`.  This is the textbook proof's "the
spectrum of `q_{ν-1}^* q_ν` avoids `-1`, so the principal logarithm supplies a path": Mathlib's
`Unitary.joined`, applied in the C⋆-algebra `S`. -/
theorem joinedIn_unitaryIn_of_norm_sub_lt_two {S : StarSubalgebra ℂ B}
    (hS : IsClosed (S : Set B)) {u v : unitary B} (hu : (u : B) ∈ S) (hv : (v : B) ∈ S)
    (h : ‖(u : B) - (v : B)‖ < 2) :
    JoinedIn (unitaryIn S) v u := by
  have : IsClosed (S : Set B) := hS
  obtain ⟨γ⟩ := Unitary.joined (subUnitary v hv) (subUnitary u hu) (by simpa using h)
  refine ⟨(γ.map continuous_ofSubUnitary).cast
      (ofSubUnitary_subUnitary v hv).symm (ofSubUnitary_subUnitary u hu).symm, fun t => ?_⟩
  exact (γ t).1.2

/-! ### Approximation by unitaries of a stage -/

variable {ι : Type*} [SemilatticeSup ι] {S : ι → StarSubalgebra ℂ B}

/-- A selfadjoint element of `B` is approximated, to any accuracy, by a selfadjoint element of an
arbitrarily late stage: approximate it by any element of the dense union, then take the real part,
which moves nothing further away. -/
theorem exists_ge_selfAdjoint_mem (hmono : Monotone S) (hdense : Dense (⋃ i, (S i : Set B)))
    (k : ι) (x : selfAdjoint B) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, k ≤ j ∧ ∃ y : selfAdjoint B, (y : B) ∈ S j ∧ ‖(y : B) - (x : B)‖ < ε := by
  obtain ⟨z, hz₁, hz₂⟩ := Metric.dense_iff.mp hdense (x : B) ε hε
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz₂
  have hzj : z ∈ S (k ⊔ i) := hmono le_sup_right hzi
  refine ⟨k ⊔ i, le_sup_left, realPart z, ?_, ?_⟩
  · rw [realPart_apply_coe]
    exact real_smul_mem (add_mem hzj (star_mem hzj)) _
  · have hsub : ((realPart (z - (x : B)) : selfAdjoint B) : B) = (realPart z : B) - (x : B) := by
      rw [map_sub]
      simp
    rw [← hsub, ← AddSubgroupClass.coe_norm]
    refine lt_of_le_of_lt (realPart.norm_le _) ?_
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hz₁

/-- A finite product of exponential unitaries of `B` is approximated, to any accuracy, by a
unitary of an arbitrarily late stage which is null-homotopic *inside* that stage. -/
theorem exists_ge_joinedIn_prod (hclosed : ∀ i, IsClosed (S i : Set B)) (hmono : Monotone S)
    (hdense : Dense (⋃ i, (S i : Set B))) (l : List (selfAdjoint B)) :
    ∀ (k : ι) (ε : ℝ), 0 < ε → ∃ j, k ≤ j ∧ ∃ w : unitary B,
      JoinedIn (unitaryIn (S j)) 1 w ∧
        ‖(w : B) - (((l.map selfAdjoint.expUnitary).prod : unitary B) : B)‖ < ε := by
  induction l with
  | nil =>
    intro k ε hε
    refine ⟨k, le_rfl, 1, JoinedIn.refl (one_mem_unitaryIn _), ?_⟩
    simpa using hε
  | cons x xs ih =>
    intro k ε hε
    obtain ⟨j₀, hkj₀, w₀, hw₀, hw₀ε⟩ := ih k (ε / 2) (by linarith)
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.continuous_iff.mp (selfAdjoint.continuous_expUnitary (A := B)) x (ε / 2) (by linarith)
    obtain ⟨j, hj₀j, y, hyS, hy⟩ := exists_ge_selfAdjoint_mem hmono hdense j₀ x hδ
    have hdist : dist y x < δ := by
      simpa [dist_eq_norm] using hy
    have hyx : ‖((selfAdjoint.expUnitary y : unitary B) : B)
        - ((selfAdjoint.expUnitary x : unitary B) : B)‖ < ε / 2 := by
      have hd := hδ' y hdist
      rwa [Subtype.dist_eq, dist_eq_norm] at hd
    refine ⟨j, hkj₀.trans hj₀j, selfAdjoint.expUnitary y * w₀, ?_, ?_⟩
    · have h1 : JoinedIn (unitaryIn (S j)) 1 (selfAdjoint.expUnitary y) :=
        joinedIn_unitaryIn_one_expUnitary (hclosed j) hyS
      have h2 : JoinedIn (unitaryIn (S j)) 1 w₀ := hw₀.mono (unitaryIn_mono (hmono hj₀j))
      simpa using (h1.mul h2).mono (unitaryIn_mul_subset (S j))
    · rw [List.map_cons, List.prod_cons]
      have hkey : ((selfAdjoint.expUnitary y * w₀ : unitary B) : B)
            - ((selfAdjoint.expUnitary x * (xs.map selfAdjoint.expUnitary).prod :
                unitary B) : B)
          = ((selfAdjoint.expUnitary y : unitary B) : B)
              * (((w₀ : unitary B) : B)
                - (((xs.map selfAdjoint.expUnitary).prod : unitary B) : B))
            + (((selfAdjoint.expUnitary y : unitary B) : B)
                - ((selfAdjoint.expUnitary x : unitary B) : B))
              * (((xs.map selfAdjoint.expUnitary).prod : unitary B) : B) := by
        have hcoe : ∀ u v : unitary B, ((u * v : unitary B) : B) = (u : B) * (v : B) :=
          fun _ _ => rfl
        rw [hcoe, hcoe, mul_sub, sub_mul]
        abel
      rw [hkey]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
      linarith

/-! ### Finite-stage detection of a null-homotopy -/

/-- **Finite-stage detection of a null-homotopy.**

Let `B` be a unital C⋆-algebra which is the closure of the increasing union of a family of closed
unital ⋆-subalgebras `S i`.  If a unitary `a` of `B` that lies in the stage `S k` is
null-homotopic in the unitary group of `B`, then it is already null-homotopic in the unitary
group of a later stage `S j`, `j ≥ k`.

The converse inclusion is `joined_of_joinedIn_unitaryIn`, so the two together say
`U₀(B) ∩ U(S k) = ⋃_{j ≥ k} (U₀(S j) ∩ U(S k))`. -/
theorem exists_ge_joinedIn_one_of_joined (hclosed : ∀ i, IsClosed (S i : Set B))
    (hmono : Monotone S) (hdense : Dense (⋃ i, (S i : Set B)))
    {k : ι} {a : unitary B} (hak : (a : B) ∈ S k) (ha : Joined 1 a) :
    ∃ j, k ≤ j ∧ JoinedIn (unitaryIn (S j)) 1 a := by
  obtain ⟨l, hl⟩ := Unitary.mem_pathComponentOne_iff.mp (mem_pathComponent_iff.mpr ha)
  obtain ⟨j, hkj, w, hw, hwε⟩ :=
    exists_ge_joinedIn_prod hclosed hmono hdense l k 2 (by norm_num)
  rw [hl] at hwε
  refine ⟨j, hkj, hw.trans ?_⟩
  refine joinedIn_unitaryIn_of_norm_sub_lt_two (hclosed j) (hmono hkj hak) hw.target_mem ?_
  rwa [norm_sub_rev]

end

end LIX

end K1Injectivity

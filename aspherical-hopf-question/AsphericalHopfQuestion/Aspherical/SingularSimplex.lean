/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Singular simplices: faces, horns, homotopies

The first of five files that prove: a simply connected space whose singular homology vanishes in
positive degrees has trivial homotopy groups (`ZeroHomology.lean`).

A singular simplex is a continuous map from `Simp k`, the standard simplex in barycentric
coordinates.  This file has

* the inclusion `δ p` of the face opposite to the vertex `p`, and a map `del p` back;
* `exists_horn`: maps on all faces but one that agree where they meet extend to the simplex;
* `exists_extend`: a homotopy on the boundary of the simplex extends to the simplex.

Both extensions come from explicit retractions.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.ZeroHomology

variable {X : Type*} [TopologicalSpace X] {k n : ℕ}

/-- The standard simplex with vertices `0, …, k`. -/
abbrev Simp (k : ℕ) : Type := stdSimplex ℝ (Fin (k + 1))

theorem continuous_coord (i : Fin (k + 1)) : Continuous fun z : Simp k ↦ z i :=
  (continuous_apply i).comp continuous_subtypeVal

theorem ext_coord {z z' : Simp k} (h : ∀ i, z i = z' i) : z = z' :=
  stdSimplex.ext (funext h)

/-! ## Faces -/

/-- The inclusion of the face opposite to the vertex `p`. -/
noncomputable def δ (p : Fin (k + 2)) : C(Simp k, Simp (k + 1)) :=
  ⟨stdSimplex.map p.succAbove, stdSimplex.continuous_map _⟩

theorem δ_apply (p : Fin (k + 2)) (u : Simp k) (i : Fin (k + 2)) :
    δ p u i = ∑ a with p.succAbove a = i, u a := by
  change FunOnFinite.linearMap ℝ ℝ p.succAbove u i = _
  rw [FunOnFinite.linearMap_apply_apply]

theorem δ_self (p : Fin (k + 2)) (u : Simp k) : δ p u p = 0 := by
  rw [δ_apply]
  exact Finset.sum_eq_zero fun a ha ↦
    absurd (Finset.mem_filter.1 ha).2 (Fin.succAbove_ne p a)

theorem δ_succAbove (p : Fin (k + 2)) (u : Simp k) (a : Fin (k + 1)) :
    δ p u (p.succAbove a) = u a := by
  rw [δ_apply]
  refine Finset.sum_eq_single a (fun b hb hba ↦ ?_) fun ha ↦ ?_
  · exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hba
  · exact (ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)).elim

/-- Forget the coordinate `p` and share it out among the others. -/
noncomputable def del (p : Fin (k + 2)) : C(Simp (k + 1), Simp k) where
  toFun z := ⟨fun i ↦ z (p.succAbove i) + z p / (k + 1),
    fun i ↦ add_nonneg (stdSimplex.zero_le _ _)
      (div_nonneg (stdSimplex.zero_le _ _) (by positivity)), by
    have h := stdSimplex.sum_eq_one z
    rw [Fin.sum_univ_succAbove _ p] at h
    have h1 : ((k + 1 : ℕ) : ℝ) * (z p / (k + 1)) = z p := by
      push_cast
      field_simp
    change ∑ i, (z (p.succAbove i) + z p / (k + 1)) = 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h1]
    linarith⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun _ ↦ (continuous_coord _).add ((continuous_coord _).div_const _)) _

theorem del_apply (p : Fin (k + 2)) (z : Simp (k + 1)) (i : Fin (k + 1)) :
    del p z i = z (p.succAbove i) + z p / (k + 1) := rfl

theorem del_of_zero {p : Fin (k + 2)} {z : Simp (k + 1)} (h : z p = 0) (i : Fin (k + 1)) :
    del p z i = z (p.succAbove i) := by
  rw [del_apply, h, zero_div, add_zero]

theorem δ_del {p : Fin (k + 2)} {z : Simp (k + 1)} (h : z p = 0) : δ p (del p z) = z := by
  refine ext_coord fun i ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨a, hi⟩
  · rw [hi, δ_self, h]
  · rw [hi, δ_succAbove, del_of_zero h]

theorem del_δ (p : Fin (k + 2)) (u : Simp k) : del p (δ p u) = u :=
  ext_coord fun i ↦ by rw [del_of_zero (δ_self p u), δ_succAbove]

theorem δ_δ (i : Fin (k + 3)) (a : Fin (k + 2)) (u : Simp k) :
    δ i (δ a u) = δ (i.succAbove a) (δ (a.predAbove i) u) := by
  change stdSimplex.map _ (stdSimplex.map _ u) = stdSimplex.map _ (stdSimplex.map _ u)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f ↦ stdSimplex.map (S := ℝ) f u)
    (funext fun j ↦ (Fin.succAbove_succAbove_succAbove_predAbove i a j).symm)

/-- Two faces meet in a common face. -/
theorem exists_common {i j : Fin (k + 3)} (hij : i ≠ j) {z : Simp (k + 2)} (hi : z i = 0)
    (hj : z j = 0) : ∃ (a : Fin (k + 2)) (u : Simp k), i.succAbove a = j ∧
      del i z = δ a u ∧ del j z = δ (a.predAbove i) u := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij.symm
  have h1 : del i z a = 0 := by rw [del_of_zero hi, ha, hj]
  refine ⟨a, del a (del i z), ha, (δ_del h1).symm, ?_⟩
  have h2 : δ j (δ (a.predAbove i) (del a (del i z))) = z := by
    rw [← ha, ← δ_δ, δ_del h1, δ_del hi]
  calc del j z = del j (δ j (δ (a.predAbove i) (del a (del i z)))) := by rw [h2]
    _ = δ (a.predAbove i) (del a (del i z)) := del_δ _ _

/-- The face of a singular simplex opposite to the vertex `p`. -/
noncomputable def face (p : Fin (k + 2)) (σ : C(Simp (k + 1), X)) : C(Simp k, X) := σ.comp (δ p)

theorem face_apply (p : Fin (k + 2)) (σ : C(Simp (k + 1), X)) (u : Simp k) :
    face p σ u = σ (δ p u) := rfl

theorem face_face (i : Fin (k + 3)) (a : Fin (k + 2)) (σ : C(Simp (k + 2), X)) :
    face a (face i σ) = face (a.predAbove i) (face (i.succAbove a) σ) :=
  ContinuousMap.ext fun u ↦ congrArg σ (δ_δ i a u)

/-! ## The number of vertices that a point uses -/

/-- The number of nonzero coordinates. -/
noncomputable def used (z : Simp k) : ℕ := ∑ i, if z i = 0 then 0 else 1

theorem used_δ (p : Fin (k + 2)) (u : Simp k) : used (δ p u) = used u := by
  unfold used
  rw [Fin.sum_univ_succAbove _ p, if_pos (δ_self p u), zero_add]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [δ_succAbove]

theorem used_del {p : Fin (k + 2)} {z : Simp (k + 1)} (h : z p = 0) : used (del p z) = used z := by
  rw [← used_δ p (del p z), δ_del h]

theorem used_le {z : Simp k} {p : Fin (k + 1)} (h : z p = 0) : used z ≤ k := by
  unfold used
  rw [Fin.sum_univ_succAbove _ p, if_pos h, zero_add]
  calc ∑ i : Fin k, (if z (p.succAbove i) = 0 then 0 else 1) ≤ ∑ _i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
    _ = k := by simp

theorem used_le_of_two {z : Simp (k + 1)} {i j : Fin (k + 2)} (hij : i ≠ j) (hi : z i = 0)
    (hj : z j = 0) : used z ≤ k := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij.symm
  rw [← used_del hi]
  exact used_le (p := a) (by rw [del_of_zero hi, ha, hj])

theorem exists_zero {z : Simp k} (h : used z ≤ k) : ∃ j, z j = 0 := by
  by_contra! hc
  have h1 : used z = k + 1 := by
    calc used z = ∑ _i : Fin (k + 1), 1 := Finset.sum_congr rfl fun a _ ↦ if_neg (hc a)
      _ = k + 1 := by simp
  omega

theorem exists_zero_ne {z : Simp (k + 1)} (h : used z ≤ k) (q : Fin (k + 2)) :
    ∃ j, j ≠ q ∧ z j = 0 := by
  by_contra! hc
  have h1 : ∑ a : Fin (k + 1), (if z (q.succAbove a) = 0 then 0 else 1) = k + 1 := by
    calc ∑ a : Fin (k + 1), (if z (q.succAbove a) = 0 then 0 else 1)
        = ∑ _a : Fin (k + 1), 1 :=
          Finset.sum_congr rfl fun a _ ↦ if_neg (hc _ (Fin.succAbove_ne q a))
      _ = k + 1 := by simp
  unfold used at h
  rw [Fin.sum_univ_succAbove _ q, h1] at h
  omega

/-- The singular simplex `σ` takes every point that uses at most `n` vertices to `x₀`. -/
def Good (n : ℕ) (x₀ : X) (σ : C(Simp k, X)) : Prop := ∀ z, used z ≤ n → σ z = x₀

theorem Good.face {x₀ : X} {σ : C(Simp (k + 1), X)} (h : Good n x₀ σ) (p : Fin (k + 2)) :
    Good n x₀ (face p σ) := fun u hu ↦ h _ ((used_δ p u).trans_le hu)

/-! ## Gluing -/

/-- Maps on finitely many closed sets that agree where they meet fit together. -/
theorem exists_glue {ι P : Type*} [Finite ι] [TopologicalSpace P] (C : ι → Set P)
    (hC : ∀ i, IsClosed (C i)) (cov : ∀ p, ∃ i, p ∈ C i) (g : ι → P → X)
    (hg : ∀ i, Continuous (g i)) (agree : ∀ i j p, p ∈ C i → p ∈ C j → g i p = g j p) :
    ∃ G : C(P, X), ∀ i, ∀ p ∈ C i, G p = g i p := by
  choose c hc using cov
  have h : ∀ i, ∀ p ∈ C i, g (c p) p = g i p := fun i p hp ↦ agree _ _ p (hc p) hp
  have hcont : Continuous fun p ↦ g (c p) p :=
    (locallyFinite_of_finite C).continuous (Set.iUnion_eq_univ_iff.2 fun p ↦ ⟨c p, hc p⟩) hC
      fun i ↦ (hg i).continuousOn.congr fun p hp ↦ h i p hp
  exact ⟨⟨_, hcont⟩, h⟩

theorem exists_glue_two {P : Type*} [TopologicalSpace P] {A B : Set P} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : ∀ p, p ∈ A ∨ p ∈ B) {f g : P → X} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ p, p ∈ A → p ∈ B → f p = g p) :
    ∃ G : C(P, X), (∀ p ∈ A, G p = f p) ∧ ∀ p ∈ B, G p = g p := by
  obtain ⟨G, hG⟩ := exists_glue (fun b : Bool ↦ cond b A B)
    (fun b ↦ by cases b; exacts [hB, hA])
    (fun p ↦ (hAB p).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
    (fun b : Bool ↦ cond b f g) (fun b ↦ by cases b; exacts [hg, hf])
    (fun b c p hb hc ↦ by
      cases b <;> cases c
      exacts [rfl, (hfg p hc hb).symm, hfg p hb hc, rfl])
  exact ⟨G, hG true, hG false⟩

/-! ## The smallest coordinate -/

/-- The smallest value of a function on `Fin (m + 1)`. -/
noncomputable def lowest {m : ℕ} (f : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

theorem lowest_le {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : lowest f ≤ f i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_lowest {m : ℕ} (f : Fin (m + 1) → ℝ) : ∃ i, f i = lowest f := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨i, hi.symm⟩

theorem lowest_nonneg {m : ℕ} {f : Fin (m + 1) → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ lowest f := by
  obtain ⟨i, hi⟩ := exists_lowest f
  exact hi ▸ h i

theorem lowest_eq_zero {m : ℕ} {f : Fin (m + 1) → ℝ} (h : ∀ i, 0 ≤ f i) {i : Fin (m + 1)}
    (hi : f i = 0) : lowest f = 0 :=
  le_antisymm ((lowest_le f i).trans_eq hi) (lowest_nonneg h)

theorem continuous_lowest {m : ℕ} : Continuous (lowest : (Fin (m + 1) → ℝ) → ℝ) :=
  Continuous.finset_inf'_apply (f := fun (i : Fin (m + 1)) (a : Fin (m + 1) → ℝ) ↦ a i)
    Finset.univ_nonempty fun i _ ↦ continuous_apply i

/-! ## Horns -/

/-- The smallest of the coordinates other than `q`. -/
noncomputable def low (q : Fin (k + 2)) (z : Simp (k + 1)) : ℝ :=
  lowest fun a ↦ z (q.succAbove a)

theorem continuous_low (q : Fin (k + 2)) : Continuous (low q) :=
  continuous_lowest.comp (continuous_pi fun _ ↦ continuous_coord _)

theorem low_nonneg (q : Fin (k + 2)) (z : Simp (k + 1)) : 0 ≤ low q z :=
  lowest_nonneg fun _ ↦ stdSimplex.zero_le _ _

/-- The retraction onto the horn: lower all coordinates but `q` by the smallest of them. -/
noncomputable def push (q : Fin (k + 2)) : C(Simp (k + 1), Simp (k + 1)) where
  toFun z := ⟨fun i ↦ z i - low q z + if i = q then (k + 2) * low q z else 0, fun i ↦ by
    have h0 := low_nonneg q z
    change 0 ≤ z i - low q z + if i = q then (k + 2) * low q z else 0
    rcases Fin.eq_self_or_eq_succAbove q i with hi | ⟨a, hi⟩
    · have h1 := stdSimplex.zero_le z i
      have h2 : 0 ≤ (k : ℝ) * low q z := mul_nonneg (Nat.cast_nonneg k) h0
      rw [if_pos hi]
      linarith
    · have h1 : low q z ≤ z i := by
        rw [hi]
        exact lowest_le (fun a ↦ z (q.succAbove a)) a
      have h2 : i ≠ q := by
        rw [hi]
        exact Fin.succAbove_ne q a
      rw [if_neg h2, add_zero]
      exact sub_nonneg.2 h1, by
    have h := stdSimplex.sum_eq_one z
    change ∑ i, (z i - low q z + if i = q then (k + 2) * low q z else 0) = 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ q, if_pos (Finset.mem_univ q)]
    push_cast
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    refine ((continuous_coord i).sub (continuous_low q)).add ?_
    by_cases hi : i = q
    · simp only [if_pos hi]
      exact continuous_const.mul (continuous_low q)
    · simp only [if_neg hi]
      exact continuous_const

theorem push_apply (q : Fin (k + 2)) (z : Simp (k + 1)) (i : Fin (k + 2)) :
    push q z i = z i - low q z + if i = q then (k + 2) * low q z else 0 := rfl

theorem push_zero {q : Fin (k + 2)} {z : Simp (k + 1)} {a : Fin (k + 1)}
    (h : z (q.succAbove a) = low q z) : push q z (q.succAbove a) = 0 := by
  rw [push_apply, if_neg (Fin.succAbove_ne q a), h, sub_self, add_zero]

theorem push_of_low {q : Fin (k + 2)} {z : Simp (k + 1)} (h : low q z = 0) : push q z = z := by
  refine ext_coord fun i ↦ ?_
  rw [push_apply, h, mul_zero, sub_zero, ite_self, add_zero]

/-- **Horns can be filled.**  Maps on all faces but the one opposite to `q` that agree where the
faces meet extend to the whole simplex. -/
theorem exists_horn (q : Fin (k + 2)) (w : Fin (k + 2) → C(Simp k, X))
    (hw : ∀ i j, i ≠ q → j ≠ q → ∀ z : Simp (k + 1), z i = 0 → z j = 0 →
      w i (del i z) = w j (del j z)) :
    ∃ W : C(Simp (k + 1), X), ∀ j, j ≠ q → face j W = w j := by
  obtain ⟨G, hG⟩ := exists_glue (fun a : Fin (k + 1) ↦ {z : Simp (k + 1) |
      z (q.succAbove a) = low q z})
    (fun a ↦ isClosed_eq (continuous_coord _) (continuous_low q))
    (fun z ↦ exists_lowest fun a ↦ z (q.succAbove a))
    (fun a z ↦ w (q.succAbove a) (del (q.succAbove a) (push q z)))
    (fun a ↦ (w _).continuous.comp ((del _).continuous.comp (push q).continuous))
    (fun a b z ha hb ↦ hw _ _ (Fin.succAbove_ne q a) (Fin.succAbove_ne q b) _
      (push_zero ha) (push_zero hb))
  refine ⟨G, fun j hj ↦ ContinuousMap.ext fun u ↦ ?_⟩
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
  have hz : δ j u (q.succAbove a) = 0 := by rw [ha, δ_self]
  have h0 : low q (δ j u) = 0 :=
    lowest_eq_zero (f := fun a ↦ δ j u (q.succAbove a)) (fun _ ↦ stdSimplex.zero_le _ _) hz
  refine (hG a (δ j u) (hz.trans h0.symm)).trans ?_
  change w (q.succAbove a) (del (q.succAbove a) (push q (δ j u))) = w j u
  rw [push_of_low h0, ha, del_δ]

/-- The faces that a horn needs, when the faces of the faces are known to agree. -/
theorem agree_of_face_eq {w w' : C(Simp (k + 1), X)} {i j : Fin (k + 3)} (hij : i ≠ j)
    (h : ∀ a, i.succAbove a = j → face a w = face (a.predAbove i) w') {z : Simp (k + 2)}
    (hi : z i = 0) (hj : z j = 0) : w (del i z) = w' (del j z) := by
  obtain ⟨a, u, ha, h1, h2⟩ := exists_common hij hi hj
  rw [h1, h2]
  exact DFunLike.congr_fun (h a ha) u

/-! ## Homotopies on the boundary -/

/-- The smallest coordinate. -/
noncomputable def least (z : Simp k) : ℝ := lowest fun i ↦ z i

theorem continuous_least : Continuous (least : Simp k → ℝ) :=
  continuous_lowest.comp (continuous_pi fun _ ↦ continuous_coord _)

theorem least_nonneg (z : Simp k) : 0 ≤ least z := lowest_nonneg fun _ ↦ stdSimplex.zero_le _ _

theorem least_le (z : Simp k) (i : Fin (k + 1)) : least z ≤ z i := lowest_le (fun i ↦ z i) i

/-- The distance from the barycenter: `1` on the boundary and `0` at the barycenter. -/
noncomputable def size (z : Simp k) : ℝ := 1 - (k + 1) * least z

theorem continuous_size : Continuous (size : Simp k → ℝ) :=
  continuous_const.sub (continuous_const.mul continuous_least)

/-- The height, with negative times moved to zero. -/
noncomputable def height (p : Simp k × ℝ) : ℝ := max p.2 0

theorem continuous_height : Continuous (height : Simp k × ℝ → ℝ) :=
  continuous_snd.max continuous_const

theorem height_nonneg (p : Simp k × ℝ) : 0 ≤ height p := le_max_right _ _

/-- The quotient of the two scales in the retraction. -/
noncomputable def scale (p : Simp k × ℝ) : ℝ := max 1 (size p.1 * (1 + height p))

theorem continuous_scale : Continuous (scale : Simp k × ℝ → ℝ) :=
  continuous_const.max ((continuous_size.comp continuous_fst).mul
    (continuous_const.add continuous_height))

theorem one_le_scale (p : Simp k × ℝ) : 1 ≤ scale p := le_max_left _ _

theorem scale_pos (p : Simp k × ℝ) : 0 < scale p := one_pos.trans_le (one_le_scale p)

/-- The factor by which the simplex is stretched from its barycenter. -/
noncomputable def factor (p : Simp k × ℝ) : ℝ := (1 + height p) / scale p

theorem continuous_factor : Continuous (factor : Simp k × ℝ → ℝ) :=
  (continuous_const.add continuous_height).div continuous_scale fun p ↦ (scale_pos p).ne'

theorem factor_nonneg (p : Simp k × ℝ) : 0 ≤ factor p :=
  div_nonneg (add_nonneg zero_le_one (height_nonneg p)) (scale_pos p).le

theorem factor_mul_size_le (p : Simp k × ℝ) : factor p * size p.1 ≤ 1 := by
  rw [factor, div_mul_eq_mul_div, div_le_one (scale_pos p), mul_comm]
  exact le_max_right _ _

theorem sum_spread (z : Simp k) (c l m : ℝ) :
    ∑ i, (c / (k + 1) + l * (z i - m)) = c + l * (1 - (k + 1) * m) := by
  have h1 : ((k + 1 : ℕ) : ℝ) * (c / (k + 1)) = c := by
    push_cast
    field_simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, stdSimplex.sum_eq_one,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, h1, Nat.cast_add, Nat.cast_one]

/-- Stretch the simplex from its barycenter, more at later times, but not beyond the boundary. -/
noncomputable def spread : C(Simp k × ℝ, Simp k) where
  toFun p := ⟨fun i ↦ (1 - factor p * size p.1) / (k + 1) + factor p * (p.1 i - least p.1),
    fun i ↦ add_nonneg (div_nonneg (sub_nonneg.2 (factor_mul_size_le p)) (by positivity))
      (mul_nonneg (factor_nonneg p) (sub_nonneg.2 (least_le _ _))), by
    change ∑ i, ((1 - factor p * size p.1) / (k + 1) + factor p * (p.1 i - least p.1)) = 1
    rw [sum_spread, size]
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact ((continuous_const.sub (continuous_factor.mul
      (continuous_size.comp continuous_fst))).div_const _).add (continuous_factor.mul
        (((continuous_coord i).comp continuous_fst).sub (continuous_least.comp continuous_fst)))

theorem spread_apply (p : Simp k × ℝ) (i : Fin (k + 1)) :
    spread p i = (1 - factor p * size p.1) / (k + 1) + factor p * (p.1 i - least p.1) := rfl

theorem spread_of_factor {p : Simp k × ℝ} (h : factor p = 1) : spread p = p.1 := by
  refine ext_coord fun i ↦ ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [spread_apply, h, size, one_mul, one_mul, sub_sub_cancel, mul_div_cancel_left₀ _ hk]
  ring

/-- **Homotopy extension.**  A homotopy of the boundary of a simplex extends to the simplex. -/
theorem exists_extend (σ : C(Simp (k + 1), X)) (G : Fin (k + 2) → C(Simp k × ℝ, X))
    (h0 : ∀ j u, G j (u, 0) = σ (δ j u))
    (hG : ∀ i j z t, z i = 0 → z j = 0 → G i (del i z, t) = G j (del j z, t)) :
    ∃ H : C(Simp (k + 1) × ℝ, X), (∀ z t, t ≤ 0 → H (z, t) = σ z) ∧
      ∀ j z t, z j = 0 → 0 ≤ t → H (z, t) = G j (del j z, t) := by
  have key : ∀ (p : Simp (k + 1) × ℝ) (j : Fin (k + 2)), 1 ≤ size p.1 * (1 + height p) →
      p.1 j = least p.1 → spread p j = 0 := by
    intro p j h1 h2
    have h3 : scale p = size p.1 * (1 + height p) := max_eq_right h1
    have h4 : factor p * size p.1 = 1 := by
      rw [factor, div_mul_eq_mul_div, mul_comm, ← h3, div_self (scale_pos p).ne']
    rw [spread_apply, h4, h2, sub_self, sub_self, mul_zero, zero_div, add_zero]
  have hc : Continuous fun p : Simp (k + 1) × ℝ ↦ size p.1 * (1 + height p) :=
    (continuous_size.comp continuous_fst).mul (continuous_const.add continuous_height)
  have mixed : ∀ (p : Simp (k + 1) × ℝ) (j : Fin (k + 2)), size p.1 * (1 + height p) ≤ 1 →
      1 ≤ size p.1 * (1 + height p) → p.1 j = least p.1 →
      σ (spread p) = G j (del j (spread p), scale p - 1) := by
    intro p j h1 h2 h3
    have h4 : scale p = 1 := max_eq_left h1
    rw [h4, sub_self, h0, δ_del (key p j h2 h3)]
  let A : Set (Simp (k + 1) × ℝ) := {p | size p.1 * (1 + height p) ≤ 1}
  let B : Fin (k + 2) → Set (Simp (k + 1) × ℝ) := fun j ↦
    {p | 1 ≤ size p.1 * (1 + height p) ∧ p.1 j = least p.1}
  have hA : IsClosed A := isClosed_le hc continuous_const
  have hB : ∀ j, IsClosed (B j) := fun j ↦ (isClosed_le continuous_const hc).inter
    (isClosed_eq ((continuous_coord j).comp continuous_fst) (continuous_least.comp continuous_fst))
  have gA : Continuous fun p : Simp (k + 1) × ℝ ↦ σ (spread p) :=
    σ.continuous.comp spread.continuous
  have gB : ∀ j, Continuous fun p : Simp (k + 1) × ℝ ↦ G j (del j (spread p), scale p - 1) :=
    fun j ↦ (G j).continuous.comp (((del j).continuous.comp spread.continuous).prodMk
      (continuous_scale.sub continuous_const))
  -- The pieces are `A`, once for every `j`, and the `B j`.
  obtain ⟨H, hH⟩ := exists_glue (fun o : Bool × Fin (k + 2) ↦ cond o.1 A (B o.2))
    (by
      rintro ⟨_ | _, j⟩
      exacts [hB j, hA])
    (fun p ↦ by
      rcases le_total (size p.1 * (1 + height p)) 1 with h | h
      · exact ⟨(true, 0), h⟩
      · obtain ⟨j, hj⟩ := exists_lowest fun i ↦ p.1 i
        exact ⟨(false, j), h, hj⟩)
    (fun o p ↦ cond o.1 (σ (spread p)) (G o.2 (del o.2 (spread p), scale p - 1)))
    (by
      rintro ⟨_ | _, j⟩
      exacts [gB j, gA])
    (by
      rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ p hi hj
      · exact hG i j _ _ (key p i hi.1 hi.2) (key p j hj.1 hj.2)
      · exact (mixed p i hj hi.1 hi.2).symm
      · exact mixed p j hi hj.1 hj.2
      · rfl)
  refine ⟨H, fun z t ht ↦ ?_, fun j z t hz ht ↦ ?_⟩
  · have h1 : height (z, t) = 0 := max_eq_right ht
    have h2 : size z * (1 + height (z, t)) ≤ 1 := by
      have h3 : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1) * least z :=
        mul_nonneg (by positivity) (least_nonneg z)
      rw [h1, add_zero, mul_one, size]
      linarith
    have h4 : factor (z, t) = 1 := by
      rw [factor, scale, max_eq_left h2, h1, add_zero, div_one]
    refine (hH (true, 0) (z, t) h2).trans ?_
    exact congrArg σ (spread_of_factor h4)
  · have h1 : height (z, t) = t := max_eq_left ht
    have h2 : least z = 0 := lowest_eq_zero (fun _ ↦ stdSimplex.zero_le _ _) hz
    have h3 : size z = 1 := by rw [size, h2, mul_zero, sub_zero]
    have h4 : 1 ≤ size z * (1 + height (z, t)) := by
      rw [h1, h3]
      linarith
    have h5 : scale (z, t) = 1 + t := by
      rw [scale, max_eq_right h4, h1, h3, one_mul]
    have h6 : factor (z, t) = 1 := by
      rw [factor, h5, h1, div_self (by linarith : (0 : ℝ) < 1 + t).ne']
    refine (hH (false, j) (z, t) ⟨h4, hz.trans h2.symm⟩).trans ?_
    change G j (del j (spread (z, t)), scale (z, t) - 1) = _
    rw [spread_of_factor h6, h5, add_sub_cancel_left]

end AsphericalHopfQuestion.ZeroHomology

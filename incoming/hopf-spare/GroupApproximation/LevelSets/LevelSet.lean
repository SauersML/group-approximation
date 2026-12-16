/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# Level sets of a simplicial complex

Let `K` be a simplicial complex on a finite set `ι` that does not contain the full simplex. The
vectors `x : ι → [0, 1]` with largest entry `1` and smallest entry `0` form a sphere. For a number
`t` between `0` and `1` we look at those `x` for which the places with `x i > t` are a face of `K`
and the places with `x i ≥ t` are not. This is `K.level t`.

* `K.tau`: the threshold of a vector, a continuous function on `ι → ℝ`; `K.level t` is the part of
  the sphere where it is equal to `t` (`mem_level_iff`);
* `isCompact_level`: the level sets are compact;
* `nonempty_level_iff`: which of them are nonempty;
* `levelHomeo`: any two levels strictly between `0` and `1` are homeomorphic;
* `relabel`: a bijection of the index sets that carries one complex to the other carries level sets
  to level sets.

That the level sets are manifolds is in the file `LevelChart`.
-/

set_option autoImplicit false

namespace LevelSets

/-- A simplicial complex on the finite set `ι`, given by its faces. The empty set is a face, the
set of all indices is not. An index is allowed not to be a vertex. -/
structure ProperComplex (ι : Type*) [Fintype ι] where
  /-- the faces -/
  Face : Finset ι → Prop
  /-- a subset of a face is a face -/
  down : ∀ {s u : Finset ι}, s ⊆ u → Face u → Face s
  /-- the empty set is a face -/
  empty : Face ∅
  /-- the full simplex is not a face -/
  not_univ : ¬ Face Finset.univ

variable {ι : Type*} [Fintype ι]

/-- The places where `v` is larger than `u`. -/
noncomputable def above (v : ι → ℝ) (u : ℝ) : Finset ι :=
  Finset.univ.filter fun i => u < v i

/-- The places where `v` is at least `u`. -/
noncomputable def atLeast (v : ι → ℝ) (u : ℝ) : Finset ι :=
  Finset.univ.filter fun i => u ≤ v i

lemma mem_above {v : ι → ℝ} {u : ℝ} {i : ι} : i ∈ above v u ↔ u < v i := by
  simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_atLeast {v : ι → ℝ} {u : ℝ} {i : ι} : i ∈ atLeast v u ↔ u ≤ v i := by
  simp only [atLeast, Finset.mem_filter, Finset.mem_univ, true_and]

namespace ProperComplex

variable (K : ProperComplex ι)

variable {K} in
/-- A subset of a face is a face. -/
lemma Face.sub {s u : Finset ι} (hu : K.Face u) (h : ∀ i, i ∈ s → i ∈ u) : K.Face s :=
  K.down (fun i hi => h i hi) hu

/-! ### The threshold of a vector -/

lemma exists_threshold (v : ι → ℝ) :
    ∃ m : ℝ, ∀ u : ℝ, (m ≤ u ↔ K.Face (above v u)) ∧ (u ≤ m ↔ ¬ K.Face (atLeast v u)) := by
  classical
  -- a set that is no face contains a place `j` for which `{v ≥ v j}` is no face
  have key : ∀ s : Finset ι, ¬ K.Face s → ∃ j ∈ s, ¬ K.Face (atLeast v (v j)) := by
    intro s hs
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hs K.empty
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s v hne
    exact ⟨j, hj, fun h => hs (h.sub fun i hi => mem_atLeast.2 (hmin i hi))⟩
  obtain ⟨j0, -, hj0⟩ := key Finset.univ K.not_univ
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => ¬ K.Face (atLeast v (v i))) v
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩⟩
  have hi0' : ¬ K.Face (atLeast v (v i0)) := (Finset.mem_filter.1 hi0).2
  have hmax' : ∀ i, ¬ K.Face (atLeast v (v i)) → v i ≤ v i0 := fun i hi =>
    hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  refine ⟨v i0, fun u => ⟨⟨fun hu => ?_, fun hu => ?_⟩, ⟨fun hu h => ?_, fun hu => ?_⟩⟩⟩
  · by_contra h
    obtain ⟨j, hj, hj'⟩ := key _ h
    exact absurd (mem_above.1 hj) (not_lt.2 ((hmax' j hj').trans hu))
  · by_contra h
    exact hi0' (hu.sub fun i hi => mem_above.2 ((not_le.1 h).trans_le (mem_atLeast.1 hi)))
  · exact hi0' (h.sub fun i hi => mem_atLeast.2 (hu.trans (mem_atLeast.1 hi)))
  · obtain ⟨j, hj, hj'⟩ := key _ hu
    exact (mem_atLeast.1 hj).trans (hmax' j hj')

/-- The threshold of `v`: the smallest number `u` for which the places with `v i > u` are a face.
It is the maximum, over all sets `s` that are no faces, of the minimum of `v` on `s`. -/
noncomputable def tau (v : ι → ℝ) : ℝ := (K.exists_threshold v).choose

variable {K}

lemma tau_le_iff {v : ι → ℝ} {u : ℝ} : K.tau v ≤ u ↔ K.Face (above v u) :=
  ((K.exists_threshold v).choose_spec u).1

lemma le_tau_iff {v : ι → ℝ} {u : ℝ} : u ≤ K.tau v ↔ ¬ K.Face (atLeast v u) :=
  ((K.exists_threshold v).choose_spec u).2

lemma tau_eq_iff {v : ι → ℝ} {u : ℝ} :
    K.tau v = u ↔ K.Face (above v u) ∧ ¬ K.Face (atLeast v u) := by
  rw [← tau_le_iff, ← le_tau_iff]
  exact le_antisymm_iff

variable (K)

lemma tau_le_add_dist (v w : ι → ℝ) : K.tau v ≤ K.tau w + dist v w := by
  have h0 : K.Face (above w (K.tau w)) := tau_le_iff.1 (le_refl (K.tau w))
  refine tau_le_iff.2 (h0.sub fun i hi => ?_)
  have h1 : K.tau w + dist v w < v i := mem_above.1 hi
  have h2 : dist (v i) (w i) ≤ dist v w := dist_le_pi_dist v w i
  rw [Real.dist_eq] at h2
  have h3 : v i - w i ≤ |v i - w i| := le_abs_self _
  exact mem_above.2 (by linarith)

/-- The threshold is a continuous function of the vector. -/
lemma continuous_tau : Continuous K.tau :=
  (LipschitzWith.of_le_add K.tau_le_add_dist).continuous

/-- The faces of `K` are determined by what they are on the set `S`. -/
def OnlyOn (S : ι → Prop) : Prop :=
  ∀ s u : Finset ι, (∀ i, S i → (i ∈ s ↔ i ∈ u)) → K.Face s → K.Face u

variable {K}

/-- If `K` depends on `S` only and `w = v + c` on `S`, then the threshold of `w` is the threshold
of `v` plus `c`. -/
lemma OnlyOn.tau_add {S : ι → Prop} (h : K.OnlyOn S) {v w : ι → ℝ} {c : ℝ}
    (hvw : ∀ i, S i → w i = v i + c) : K.tau w = K.tau v + c := by
  obtain ⟨h1, h2⟩ := tau_eq_iff.1 (rfl : K.tau v = K.tau v)
  refine tau_eq_iff.2 ⟨h _ _ (fun i hi => ?_) h1, fun h3 => h2 (h _ _ (fun i hi => ?_) h3)⟩
  · rw [mem_above, mem_above, hvw i hi]
    constructor <;> intro h4 <;> linarith
  · rw [mem_atLeast, mem_atLeast, hvw i hi]
    constructor <;> intro h4 <;> linarith

variable (K)

/-! ### The level sets -/

/-- The level set of `K` at `t`: vectors with entries in `[0, 1]`, largest entry `1` and smallest
entry `0`, for which `{x > t}` is a face and `{x ≥ t}` is not. -/
def level (t : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∃ i, x i = 1) ∧ (∃ i, x i = 0) ∧
    K.Face (above x t) ∧ ¬ K.Face (atLeast x t)}

variable {K}

/-- The level set at `t` is the part of the sphere where the threshold is `t`. -/
lemma mem_level_iff {x : ι → ℝ} {t : ℝ} : x ∈ K.level t ↔
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∃ i, x i = 1) ∧ (∃ i, x i = 0) ∧ K.tau x = t :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, tau_eq_iff.2 h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, tau_eq_iff.1 h4⟩⟩

variable (K)

/-- The level sets are compact. -/
theorem isCompact_level (t : ℝ) : IsCompact (K.level t) := by
  have h : K.level t = Set.Icc (0 : ι → ℝ) 1 ∩
      ({x | ∃ i, x i = 1} ∩ ({x | ∃ i, x i = 0} ∩ {x | K.tau x = t})) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1, h2, h3, h4⟩ := mem_level_iff.1 hx
      exact ⟨⟨fun i => (h1 i).1, fun i => (h1 i).2⟩, h2, h3, h4⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3, h4⟩
      exact mem_level_iff.2 ⟨fun i => ⟨h0 i, h1 i⟩, h2, h3, h4⟩
  have h1 : ∀ c : ℝ, IsClosed {x : ι → ℝ | ∃ i, x i = c} := by
    intro c
    rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  rw [h]
  exact isCompact_Icc.inter_right
    ((h1 1).inter ((h1 0).inter (isClosed_eq K.continuous_tau continuous_const)))

instance (t : ℝ) : CompactSpace (K.level t) := isCompact_iff_compactSpace.1 (K.isCompact_level t)

/-- For `0 < t < 1` the level set is nonempty exactly if some nonempty face lies in a set that is
no face and is not everything. -/
theorem nonempty_level_iff {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : (K.level t).Nonempty ↔
    ∃ s u : Finset ι, s.Nonempty ∧ s ⊆ u ∧ u ≠ Finset.univ ∧ K.Face s ∧ ¬ K.Face u := by
  classical
  constructor
  · rintro ⟨x, -, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩
    refine ⟨above x t, atLeast x t, ⟨i, mem_above.2 (by rw [hi]; exact ht1)⟩,
      fun k hk => mem_atLeast.2 (mem_above.1 hk).le, fun h => ?_, h1, h2⟩
    have h3 : t ≤ x j := mem_atLeast.1 (by rw [h]; exact Finset.mem_univ j)
    rw [hj] at h3
    exact absurd h3 (not_le.2 ht0)
  · rintro ⟨s, u, ⟨i, hi⟩, hsu, hu, hs, hu'⟩
    obtain ⟨j, hj⟩ : ∃ j, j ∉ u := by
      by_contra h
      exact hu (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => h ⟨k, hk⟩)
    obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ι → ℝ, (∀ k ∈ s, x k = 1) ∧
        (∀ k ∈ u, k ∉ s → x k = t) ∧ ∀ k, k ∉ u → x k = 0 :=
      ⟨fun k => if k ∈ s then 1 else if k ∈ u then t else 0, fun k hk => if_pos hk,
        fun k hk hk' => (if_neg hk').trans (if_pos hk),
        fun k hk => (if_neg fun h => hk (hsu h)).trans (if_neg hk)⟩
    have hc : ∀ k, k ∈ s ∨ (k ∈ u ∧ k ∉ s) ∨ k ∉ u := by
      intro k
      by_cases h1 : k ∈ s
      · exact Or.inl h1
      · by_cases h2 : k ∈ u
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr h2)
    refine ⟨x, fun k => ?_, ⟨i, hx1 i hi⟩, ⟨j, hx3 j hj⟩, hs.sub fun k hk => ?_,
      fun h => hu' (h.sub fun k hk => mem_atLeast.2 ?_)⟩
    · rcases hc k with h | ⟨h, h'⟩ | h
      · rw [hx1 k h]
        exact ⟨zero_le_one, le_refl _⟩
      · rw [hx2 k h h']
        exact ⟨ht0.le, ht1.le⟩
      · rw [hx3 k h]
        exact ⟨le_refl _, zero_le_one⟩
    · have hk' := mem_above.1 hk
      rcases hc k with h | ⟨h, h'⟩ | h
      · exact h
      · rw [hx2 k h h'] at hk'
        exact absurd hk' (lt_irrefl _)
      · rw [hx3 k h] at hk'
        exact absurd hk' (not_lt.2 ht0.le)
    · by_cases h1 : k ∈ s
      · exact ht1.le.trans (hx1 k h1).ge
      · exact (hx2 k hk h1).ge

/-! ### Two levels -/

/-- The piecewise linear bijection of the line that fixes `0` and `1` and carries `t` to `t'`. -/
noncomputable def bend (t t' u : ℝ) : ℝ :=
  t' + t' / t * min (u - t) 0 + (1 - t') / (1 - t) * max (u - t) 0

lemma bend_of_le {t u : ℝ} (t' : ℝ) (h : u ≤ t) : bend t t' u = t' + t' / t * (u - t) := by
  rw [bend, min_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]

lemma bend_of_ge {t u : ℝ} (t' : ℝ) (h : t ≤ u) :
    bend t t' u = t' + (1 - t') / (1 - t) * (u - t) := by
  rw [bend, min_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h), mul_zero, add_zero]

lemma continuous_bend (t t' : ℝ) : Continuous (bend t t') := by
  have h0 : Continuous fun u : ℝ => u - t := continuous_id.sub continuous_const
  have h1 : Continuous fun u : ℝ => min (u - t) 0 := h0.min continuous_const
  have h2 : Continuous fun u : ℝ => max (u - t) 0 := h0.max continuous_const
  have h3 : Continuous fun u : ℝ =>
      t' + t' / t * min (u - t) 0 + (1 - t') / (1 - t) * max (u - t) 0 :=
    (continuous_const.add (continuous_const.mul h1)).add (continuous_const.mul h2)
  exact h3

lemma mul_div_swap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) : a / b * (b / a * c) = c := by
  rw [← mul_assoc, div_mul_div_comm, mul_comm b a, div_self (mul_ne_zero ha hb), one_mul]

section

variable {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)

include ht0 ht1 ht0' ht1'

lemma bend_bend (u : ℝ) : bend t' t (bend t t' u) = u := by
  rcases le_total u t with h | h
  · have h1 : t' / t * (u - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos ht0' ht0).le (sub_nonpos.2 h)
    have h2 : t / t' * (t' / t * (u - t)) = u - t := mul_div_swap ht0.ne' ht0'.ne' _
    have h3 : t' + t' / t * (u - t) - t' = t' / t * (u - t) := by ring
    rw [bend_of_le t' h, bend_of_le t (by linarith), h3, h2]
    ring
  · have h1 : 0 ≤ (1 - t') / (1 - t) * (u - t) :=
      mul_nonneg (div_pos (sub_pos.2 ht1') (sub_pos.2 ht1)).le (sub_nonneg.2 h)
    have h2 : (1 - t) / (1 - t') * ((1 - t') / (1 - t) * (u - t)) = u - t :=
      mul_div_swap (sub_pos.2 ht1).ne' (sub_pos.2 ht1').ne' _
    have h3 : t' + (1 - t') / (1 - t) * (u - t) - t' = (1 - t') / (1 - t) * (u - t) := by ring
    rw [bend_of_ge t' h, bend_of_ge t (by linarith), h3, h2]
    ring

lemma strictMono_bend : StrictMono (bend t t') := by
  refine Monotone.strictMono_of_injective (fun u w h => ?_) (fun u w h => ?_)
  · have h1 : u - t ≤ w - t := by linarith
    have h2 : t' / t * min (u - t) 0 ≤ t' / t * min (w - t) 0 :=
      mul_le_mul_of_nonneg_left (min_le_min h1 (le_refl 0)) (div_pos ht0' ht0).le
    have h3 : (1 - t') / (1 - t) * max (u - t) 0 ≤ (1 - t') / (1 - t) * max (w - t) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max h1 (le_refl 0))
        (div_pos (sub_pos.2 ht1') (sub_pos.2 ht1)).le
    unfold bend
    linarith
  · rw [← bend_bend ht0 ht1 ht0' ht1' u, h, bend_bend ht0 ht1 ht0' ht1' w]

end

lemma bend_zero {t : ℝ} (t' : ℝ) (ht0 : 0 < t) : bend t t' 0 = 0 := by
  have h : t' / t * t = t' := div_mul_cancel₀ t' ht0.ne'
  rw [bend_of_le t' ht0.le, zero_sub, mul_neg, h, add_neg_cancel]

lemma bend_one {t : ℝ} (t' : ℝ) (ht1 : t < 1) : bend t t' 1 = 1 := by
  have h : (1 - t') / (1 - t) * (1 - t) = 1 - t' := div_mul_cancel₀ (1 - t') (sub_pos.2 ht1).ne'
  rw [bend_of_ge t' ht1.le, h]
  ring

lemma bend_self (t t' : ℝ) : bend t t' t = t' := by
  rw [bend_of_le t' (le_refl t), sub_self, mul_zero, add_zero]

variable {K}

/-- A strictly increasing change of the values that fixes `0` and `1` carries level sets to level
sets. -/
lemma comp_mem_level {t t' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (ht : φ t = t') {x : ι → ℝ} (hx : x ∈ K.level t) : (fun i => φ (x i)) ∈ K.level t' := by
  subst ht
  obtain ⟨hb, ⟨i, hi⟩, ⟨j, hj⟩, hf, hn⟩ := hx
  have ha : above (fun i => φ (x i)) (φ t) = above x t := by
    ext k
    simp only [mem_above, hφ.lt_iff_lt]
  have hl : atLeast (fun i => φ (x i)) (φ t) = atLeast x t := by
    ext k
    simp only [mem_atLeast, hφ.le_iff_le]
  refine ⟨fun k => ⟨?_, ?_⟩, ⟨i, ?_⟩, ⟨j, ?_⟩, ?_, ?_⟩
  · have h := hφ.monotone (hb k).1
    rwa [h0] at h
  · have h := hφ.monotone (hb k).2
    rwa [h1] at h
  · change φ (x i) = 1
    rw [hi, h1]
  · change φ (x j) = 0
    rw [hj, h0]
  · rw [ha]
    exact hf
  · rw [hl]
    exact hn

variable (K)

/-- Any two levels strictly between `0` and `1` are homeomorphic. -/
noncomputable def levelHomeo {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t')
    (ht1' : t' < 1) : K.level t ≃ₜ K.level t' where
  toFun x := ⟨fun i => bend t t' (x.1 i), comp_mem_level (strictMono_bend ht0 ht1 ht0' ht1')
    (bend_zero t' ht0) (bend_one t' ht1) (bend_self t t') x.2⟩
  invFun x := ⟨fun i => bend t' t (x.1 i), comp_mem_level (strictMono_bend ht0' ht1' ht0 ht1)
    (bend_zero t ht0') (bend_one t ht1') (bend_self t' t) x.2⟩
  left_inv x := Subtype.ext (funext fun i => bend_bend ht0 ht1 ht0' ht1' (x.1 i))
  right_inv x := Subtype.ext (funext fun i => bend_bend ht0' ht1' ht0 ht1 (x.1 i))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_bend t t').comp ((continuous_apply i).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_bend t' t).comp ((continuous_apply i).comp continuous_subtype_val)) _

/-! ### Renaming the indices -/

section Relabel

variable {κ : Type*} [Fintype κ] {K} {K' : ProperComplex κ}

lemma relabel_mem_level (e : ι ≃ κ) (h : ∀ s, K'.Face (s.map e.toEmbedding) ↔ K.Face s) {t : ℝ}
    {x : ι → ℝ} (hx : x ∈ K.level t) : (fun k => x (e.symm k)) ∈ K'.level t := by
  obtain ⟨hb, ⟨i, hi⟩, ⟨j, hj⟩, hf, hn⟩ := hx
  have ha : above (fun k => x (e.symm k)) t = (above x t).map e.toEmbedding := by
    ext k
    simp only [mem_above, Finset.mem_map_equiv]
  have hl : atLeast (fun k => x (e.symm k)) t = (atLeast x t).map e.toEmbedding := by
    ext k
    simp only [mem_atLeast, Finset.mem_map_equiv]
  refine ⟨fun k => hb (e.symm k), ⟨e i, ?_⟩, ⟨e j, ?_⟩, ?_, ?_⟩
  · change x (e.symm (e i)) = 1
    rw [e.symm_apply_apply, hi]
  · change x (e.symm (e j)) = 0
    rw [e.symm_apply_apply, hj]
  · rw [ha, h]
    exact hf
  · rw [hl, h]
    exact hn

lemma relabel_symm {e : ι ≃ κ} (h : ∀ s, K'.Face (s.map e.toEmbedding) ↔ K.Face s)
    (s : Finset κ) : K.Face (s.map e.symm.toEmbedding) ↔ K'.Face s := by
  have h1 : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
    ext k
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [← h, h1]

/-- A bijection of the index sets that carries the faces of `K` to the faces of `K'` carries the
level sets of `K` to those of `K'`. -/
def relabel (e : ι ≃ κ) (h : ∀ s, K'.Face (s.map e.toEmbedding) ↔ K.Face s) (t : ℝ) :
    K.level t ≃ₜ K'.level t where
  toFun x := ⟨fun k => x.1 (e.symm k), relabel_mem_level e h x.2⟩
  invFun y := ⟨fun i => y.1 (e i), relabel_mem_level e.symm (relabel_symm h) y.2⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (e.symm_apply_apply i))
  right_inv y := Subtype.ext (funext fun k => congrArg y.1 (e.apply_symm_apply k))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
    (continuous_apply (e.symm k)).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_apply (e i)).comp continuous_subtype_val) _

end Relabel

end ProperComplex

end LevelSets

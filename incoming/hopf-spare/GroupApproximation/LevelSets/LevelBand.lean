/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Topology.Homotopy.Equiv
import GroupApproximation.LevelSets.LevelSet

/-!
# Between the level sets of a simplicial complex

The vectors `x : ι → [0, 1]` with largest entry `1` and smallest entry `0` form a sphere
(`sphere ι`). For a simplicial complex `K` on `ι` the threshold `K.tau` is a function on it with
values in `[0, 1]`. The set where it is `0` is the realization of `K` in the sphere: the places with
nonzero entry are a face (`mem_nbhd_zero`).

* `bandHomeo`: the part with `0 < K.tau x < 1` is the product of one level set and an open interval,
  and the threshold is the second coordinate;
* `nbhdEquiv`: for `0 ≤ s < 1` the part with `K.tau x ≤ s` is homotopy equivalent to the realization
  of `K`; the homotopy moves no point of the realization (`squeeze_zero_left`);
* `dualHomeo`: the level set of `K` at `t` is the level set of the Alexander dual at `1 - t`.
-/

set_option autoImplicit false

namespace LevelSets

/-- The sphere: entries in `[0, 1]`, largest entry `1`, smallest entry `0`. -/
def sphere (ι : Type*) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∃ i, x i = 1) ∧ ∃ i, x i = 0}

lemma mem_sphere {ι : Type*} {x : ι → ℝ} : x ∈ sphere ι ↔
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∃ i, x i = 1) ∧ ∃ i, x i = 0 := Iff.rfl

/-- An increasing change of the values that fixes `0` and `1` maps the sphere to itself. -/
lemma comp_mem_sphere {ι : Type*} {φ : ℝ → ℝ} (hφ : Monotone φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    {x : ι → ℝ} (hx : x ∈ sphere ι) : (fun i => φ (x i)) ∈ sphere ι := by
  obtain ⟨hb, ⟨i, hi⟩, ⟨j, hj⟩⟩ := mem_sphere.1 hx
  refine mem_sphere.2 ⟨fun k => ⟨?_, ?_⟩, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · have h := hφ (hb k).1
    rwa [h0] at h
  · have h := hφ (hb k).2
    rwa [h1] at h
  · change φ (x i) = 1
    rw [hi, h1]
  · change φ (x j) = 0
    rw [hj, h0]

namespace ProperComplex

variable {ι : Type*} [Fintype ι] (K : ProperComplex ι)

variable {K} in
lemma mem_level_iff_sphere {x : ι → ℝ} {t : ℝ} :
    x ∈ K.level t ↔ x ∈ sphere ι ∧ K.tau x = t :=
  ⟨fun h => ⟨⟨(mem_level_iff.1 h).1, (mem_level_iff.1 h).2.1, (mem_level_iff.1 h).2.2.1⟩,
      (mem_level_iff.1 h).2.2.2⟩,
    fun h => mem_level_iff.2 ⟨(mem_sphere.1 h.1).1, (mem_sphere.1 h.1).2.1,
      (mem_sphere.1 h.1).2.2, h.2⟩⟩

lemma tau_nonneg {x : ι → ℝ} (hx : x ∈ sphere ι) : 0 ≤ K.tau x :=
  le_tau_iff.2 fun h => K.not_univ (h.sub fun i _ => mem_atLeast.2 ((mem_sphere.1 hx).1 i).1)

lemma tau_le_one {x : ι → ℝ} (hx : x ∈ sphere ι) : K.tau x ≤ 1 :=
  tau_le_iff.2 (K.empty.sub fun i hi =>
    absurd (mem_above.1 hi) (not_lt.2 ((mem_sphere.1 hx).1 i).2))

/-- The threshold commutes with increasing changes of the values. -/
lemma tau_comp {φ : ℝ → ℝ} (hφ : Monotone φ) (x : ι → ℝ) :
    K.tau (fun i => φ (x i)) = φ (K.tau x) := by
  obtain ⟨h1, h2⟩ := tau_eq_iff.1 (rfl : K.tau x = K.tau x)
  refine tau_eq_iff.2 ⟨h1.sub fun i hi => ?_, fun h => h2 (h.sub fun i hi => ?_)⟩
  · have h3 : φ (K.tau x) < φ (x i) := mem_above.1 hi
    exact mem_above.2 (not_le.1 fun h => absurd h3 (not_lt.2 (hφ h)))
  · have h3 : φ (K.tau x) ≤ φ (x i) := hφ (mem_atLeast.1 hi)
    exact mem_atLeast.2 h3

/-! ### The product structure between the levels -/

/-- The part of the sphere where the threshold is strictly between `0` and `1`. -/
def band : Set (ι → ℝ) := {x | x ∈ sphere ι ∧ 0 < K.tau x ∧ K.tau x < 1}

variable {K} in
lemma mem_band {x : ι → ℝ} : x ∈ K.band ↔ x ∈ sphere ι ∧ 0 < K.tau x ∧ K.tau x < 1 := Iff.rfl

variable {K} in
lemma band_pos (x : K.band) : 0 < K.tau x.1 := (mem_band.1 x.2).2.1

variable {K} in
lemma band_lt (x : K.band) : K.tau x.1 < 1 := (mem_band.1 x.2).2.2

variable {K} in
lemma band_level (x : K.band) : x.1 ∈ K.level (K.tau x.1) :=
  mem_level_iff_sphere.2 ⟨(mem_band.1 x.2).1, rfl⟩

lemma continuous_bend₃ {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (h0 : ∀ x, f x ≠ 0) (h1 : ∀ x, 1 - f x ≠ 0) :
    Continuous fun x => bend (f x) (g x) (h x) := by
  have e1 : Continuous fun x => g x / f x := hg.div hf h0
  have e2 : Continuous fun x => (1 - g x) / (1 - f x) :=
    (continuous_const.sub hg).div (continuous_const.sub hf) h1
  have e3 : Continuous fun x => min (h x - f x) 0 := (hh.sub hf).min continuous_const
  have e4 : Continuous fun x => max (h x - f x) 0 := (hh.sub hf).max continuous_const
  have e5 : Continuous fun x => g x + g x / f x * min (h x - f x) 0 +
      (1 - g x) / (1 - f x) * max (h x - f x) 0 := (hg.add (e1.mul e3)).add (e2.mul e4)
  exact e5

section Band

variable {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)

include ht0 ht1

variable {K} in
lemma bend_mem_level {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x : ι → ℝ} (hx : x ∈ K.level t) :
    (fun i => bend t s (x i)) ∈ K.level s :=
  comp_mem_level (strictMono_bend ht0 ht1 hs0 hs1) (bend_zero s ht0) (bend_one s ht1)
    (bend_self t s) hx

/-- The part between the levels is the product of a level set and an interval. -/
noncomputable def bandHomeo : K.band ≃ₜ K.level t × Set.Ioo (0 : ℝ) 1 where
  toFun x := (⟨fun i => bend (K.tau x.1) t (x.1 i),
      bend_mem_level (band_pos x) (band_lt x) ht0 ht1 (band_level x)⟩,
    ⟨K.tau x.1, band_pos x, band_lt x⟩)
  invFun y := ⟨fun i => bend t y.2.1 (y.1.1 i), by
    have h := mem_level_iff_sphere.1 (bend_mem_level ht0 ht1 y.2.2.1 y.2.2.2 y.1.2)
    refine mem_band.2 ⟨h.1, ?_⟩
    rw [h.2]
    exact y.2.2⟩
  left_inv x := Subtype.ext (funext fun i =>
    bend_bend (band_pos x) (band_lt x) ht0 ht1 (x.1 i))
  right_inv y := by
    have h : K.tau (fun i => bend t y.2.1 (y.1.1 i)) = y.2.1 :=
      (mem_level_iff_sphere.1 (bend_mem_level ht0 ht1 y.2.2.1 y.2.2.2 y.1.2)).2
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext h)
    change bend (K.tau (fun i => bend t y.2.1 (y.1.1 i))) t (bend t y.2.1 (y.1.1 i)) = y.1.1 i
    rw [h]
    exact bend_bend ht0 ht1 y.2.2.1 y.2.2.2 (y.1.1 i)
  continuous_toFun := by
    have h1 : Continuous fun x : K.band => K.tau x.1 :=
      K.continuous_tau.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      (Continuous.subtype_mk h1 _)
    have h2 : Continuous fun x : K.band => x.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact continuous_bend₃ h1 continuous_const h2 (fun x => (band_pos x).ne')
      fun x => (sub_pos.2 (band_lt x)).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun y : K.level t × Set.Ioo (0 : ℝ) 1 => y.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun y : K.level t × Set.Ioo (0 : ℝ) 1 => y.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_bend₃ continuous_const h1 h2 (fun _ => ht0.ne') fun _ => (sub_pos.2 ht1).ne'

lemma bandHomeo_snd (x : K.band) : (K.bandHomeo ht0 ht1 x).2.1 = K.tau x.1 := rfl

end Band

/-! ### The neighbourhoods of the realization -/

/-- The part of the sphere where the threshold is at most `s`. For `s = 0` this is the realization
of `K`. -/
def nbhd (s : ℝ) : Set (ι → ℝ) := {x | x ∈ sphere ι ∧ K.tau x ≤ s}

variable {K} in
lemma mem_nbhd {x : ι → ℝ} {s : ℝ} : x ∈ K.nbhd s ↔ x ∈ sphere ι ∧ K.tau x ≤ s := Iff.rfl

variable {K} in
/-- The realization of `K`: the places with positive entry are a face. -/
lemma mem_nbhd_zero {x : ι → ℝ} : x ∈ K.nbhd 0 ↔ x ∈ sphere ι ∧ K.Face (above x 0) :=
  mem_nbhd.trans (and_congr_right fun _ => tau_le_iff)

/-- Subtract `c`, cut off at `0` and scale so that `1` stays fixed. -/
noncomputable def squeeze (c v : ℝ) : ℝ := max (v - c) 0 / (1 - c)

lemma squeeze_zero_left {v : ℝ} (hv : 0 ≤ v) : squeeze 0 v = v := by
  rw [squeeze, sub_zero, sub_zero, div_one, max_eq_left hv]

lemma squeeze_zero {c : ℝ} (hc : 0 ≤ c) : squeeze c 0 = 0 := by
  rw [squeeze, zero_sub, max_eq_right (neg_nonpos.2 hc), zero_div]

lemma squeeze_one {c : ℝ} (hc : c < 1) : squeeze c 1 = 1 := by
  rw [squeeze, max_eq_left (sub_pos.2 hc).le, div_self (sub_pos.2 hc).ne']

lemma squeeze_self (c : ℝ) : squeeze c c = 0 := by
  rw [squeeze, sub_self, max_self, zero_div]

lemma monotone_squeeze {c : ℝ} (hc : c < 1) : Monotone (squeeze c) := by
  intro u v h
  have h1 : max (u - c) 0 ≤ max (v - c) 0 := max_le_max (by linarith) (le_refl 0)
  exact div_le_div_of_nonneg_right h1 (sub_pos.2 hc).le

lemma squeeze_le {c v : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    squeeze c v ≤ v := by
  have h1 : 0 ≤ c * (1 - v) := mul_nonneg hc0 (sub_nonneg.2 hv1)
  have h2 : 0 ≤ v * (1 - c) := mul_nonneg hv0 (sub_pos.2 hc1).le
  have h3 : v - c ≤ v * (1 - c) := by
    have h4 : v * (1 - c) - (v - c) = c * (1 - v) := by ring
    linarith
  rw [squeeze, div_le_iff₀ (sub_pos.2 hc1)]
  exact max_le h3 h2

lemma continuous_squeeze {X : Type*} [TopologicalSpace X] {f h : X → ℝ} (hf : Continuous f)
    (hh : Continuous h) (h1 : ∀ x, 1 - f x ≠ 0) : Continuous fun x => squeeze (f x) (h x) := by
  have e1 : Continuous fun x => max (h x - f x) 0 := (hh.sub hf).max continuous_const
  have e2 : Continuous fun x => max (h x - f x) 0 / (1 - f x) :=
    e1.div (continuous_const.sub hf) h1
  exact e2

section Nbhd

variable {K} {s : ℝ}

lemma squeeze_mem_nbhd {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {x : ι → ℝ} (hx : x ∈ K.nbhd s) :
    (fun i => squeeze c (x i)) ∈ K.nbhd s := by
  obtain ⟨h1, h2⟩ := mem_nbhd.1 hx
  refine mem_nbhd.2 ⟨comp_mem_sphere (monotone_squeeze hc1) (squeeze_zero hc0) (squeeze_one hc1) h1,
    ?_⟩
  rw [K.tau_comp (monotone_squeeze hc1)]
  exact (squeeze_le hc0 hc1 (K.tau_nonneg h1) (K.tau_le_one h1)).trans h2

lemma squeeze_mem_nbhd_zero (hs : s < 1) {x : ι → ℝ} (hx : x ∈ K.nbhd s) :
    (fun i => squeeze (K.tau x) (x i)) ∈ K.nbhd 0 := by
  obtain ⟨h1, h2⟩ := mem_nbhd.1 hx
  have h3 : K.tau x < 1 := h2.trans_lt hs
  have h4 : K.tau (fun i => squeeze (K.tau x) (x i)) = 0 := by
    rw [K.tau_comp (monotone_squeeze h3), squeeze_self]
  exact mem_nbhd.2 ⟨comp_mem_sphere (monotone_squeeze h3) (squeeze_zero (K.tau_nonneg h1))
    (squeeze_one h3) h1, h4.le⟩

lemma time_nonneg (u : unitInterval) (x : K.nbhd s) : 0 ≤ (u : ℝ) * K.tau x.1 :=
  mul_nonneg u.2.1 (K.tau_nonneg (mem_nbhd.1 x.2).1)

lemma time_lt_one (hs : s < 1) (u : unitInterval) (x : K.nbhd s) : (u : ℝ) * K.tau x.1 < 1 := by
  obtain ⟨h1, h2⟩ := mem_nbhd.1 x.2
  have h3 : (u : ℝ) * K.tau x.1 ≤ K.tau x.1 := mul_le_of_le_one_left (K.tau_nonneg h1) u.2.2
  linarith

variable (K)

/-- The realization of `K` lies in each neighbourhood. -/
def incl (hs0 : 0 ≤ s) : C(K.nbhd 0, K.nbhd s) where
  toFun x := ⟨x.1, mem_nbhd.2 ⟨(mem_nbhd.1 x.2).1, (mem_nbhd.1 x.2).2.trans hs0⟩⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The retraction of a neighbourhood to the realization of `K`. -/
noncomputable def retr (hs1 : s < 1) : C(K.nbhd s, K.nbhd 0) where
  toFun x := ⟨fun i => squeeze (K.tau x.1) (x.1 i), squeeze_mem_nbhd_zero hs1 x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun x : K.nbhd s => K.tau x.1 :=
      K.continuous_tau.comp continuous_subtype_val
    have h2 : Continuous fun x : K.nbhd s => x.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact continuous_squeeze h1 h2 fun x =>
      (sub_pos.2 ((mem_nbhd.1 x.2).2.trans_lt hs1)).ne'

lemma retr_incl (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (K.retr hs1).comp (K.incl hs0) = ContinuousMap.id (K.nbhd 0) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  change squeeze (K.tau x.1) (x.1 i) = x.1 i
  obtain ⟨h1, h2⟩ := mem_nbhd.1 x.2
  have h3 : K.tau x.1 = 0 := le_antisymm h2 (K.tau_nonneg h1)
  rw [h3]
  exact squeeze_zero_left ((mem_sphere.1 h1).1 i).1

/-- The homotopy from the identity of a neighbourhood to the retraction. -/
noncomputable def nbhdHomotopy (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (K.nbhd s)) ((K.incl hs0).comp (K.retr hs1)) where
  toFun p := ⟨fun i => squeeze ((p.1 : ℝ) * K.tau p.2.1) (p.2.1 i),
    squeeze_mem_nbhd (time_nonneg p.1 p.2) (time_lt_one hs1 p.1 p.2) p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun p : unitInterval × K.nbhd s => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × K.nbhd s => K.tau p.2.1 :=
      K.continuous_tau.comp (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun p : unitInterval × K.nbhd s => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact continuous_squeeze (h1.mul h2) h3 fun p => (sub_pos.2 (time_lt_one hs1 p.1 p.2)).ne'
  map_zero_left x := by
    refine Subtype.ext (funext fun i => ?_)
    change squeeze (((0 : unitInterval) : ℝ) * K.tau x.1) (x.1 i) = x.1 i
    have h : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h, zero_mul]
    exact squeeze_zero_left ((mem_sphere.1 (mem_nbhd.1 x.2).1).1 i).1
  map_one_left x := by
    refine Subtype.ext (funext fun i => ?_)
    change squeeze (((1 : unitInterval) : ℝ) * K.tau x.1) (x.1 i) = squeeze (K.tau x.1) (x.1 i)
    have h : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h, one_mul]

lemma homotopic_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : ContinuousMap.Homotopic f g := by
  subst h
  exact ContinuousMap.Homotopic.refl f

/-- For `0 ≤ s < 1` the part of the sphere with threshold at most `s` is homotopy equivalent to the
realization of `K`. -/
noncomputable def nbhdEquiv (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ContinuousMap.HomotopyEquiv (K.nbhd 0) (K.nbhd s) where
  toFun := K.incl hs0
  invFun := K.retr hs1
  left_inv := homotopic_of_eq (K.retr_incl hs0 hs1)
  right_inv := ContinuousMap.Homotopic.symm ⟨K.nbhdHomotopy hs0 hs1⟩

end Nbhd

/-! ### The Alexander dual -/

open Classical in
/-- The Alexander dual of `K`: a set is a face if its complement is not a face of `K`. -/
def dual : ProperComplex ι where
  Face s := ¬ K.Face sᶜ
  down := fun h hu hs => hu (hs.sub fun _ hi =>
    Finset.mem_compl.2 fun h1 => Finset.mem_compl.1 hi (h h1))
  empty := fun h => K.not_univ (h.sub fun i _ => Finset.mem_compl.2 (Finset.notMem_empty i))
  not_univ := fun h => h (K.empty.sub fun i hi =>
    absurd (Finset.mem_univ i) (Finset.mem_compl.1 hi))

open Classical in
variable {K} in
lemma dual_face {s : Finset ι} : K.dual.Face s ↔ ¬ K.Face sᶜ := Iff.rfl

variable {K} in
lemma dual_face_iff {s u : Finset ι} (h : ∀ i, i ∈ u ↔ i ∉ s) :
    K.dual.Face s ↔ ¬ K.Face u :=
  ⟨fun h1 h2 => dual_face.1 h1 (h2.sub fun i hi => (h i).2 (Finset.mem_compl.1 hi)),
    fun h1 => dual_face.2 fun h2 =>
      h1 (h2.sub fun i hi => Finset.mem_compl.2 ((h i).1 hi))⟩

/-- The point `x` lies in the level set of `K` at `t` exactly if `1 - x` lies in the level set of
the dual at `1 - t`. -/
lemma one_sub_mem_dual {x : ι → ℝ} {t : ℝ} :
    (fun i => 1 - x i) ∈ K.dual.level (1 - t) ↔ x ∈ K.level t := by
  have h1 : K.dual.Face (above (fun i => 1 - x i) (1 - t)) ↔ ¬ K.Face (atLeast x t) :=
    dual_face_iff fun i => by
      simp only [mem_above, mem_atLeast, not_lt]
      constructor <;> intro h <;> linarith
  have h2 : K.dual.Face (atLeast (fun i => 1 - x i) (1 - t)) ↔ ¬ K.Face (above x t) :=
    dual_face_iff fun i => by
      simp only [mem_above, mem_atLeast, not_le]
      constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hb, ⟨i, hi⟩, ⟨j, hj⟩, hf, hn⟩
    refine ⟨fun k => ?_, ⟨j, ?_⟩, ⟨i, ?_⟩, not_not.1 fun h => hn (h2.2 h), h1.1 hf⟩
    · have h3 : 0 ≤ 1 - x k ∧ 1 - x k ≤ 1 := hb k
      constructor <;> linarith [h3.1, h3.2]
    · have h3 : 1 - x j = 0 := hj
      linarith
    · have h3 : 1 - x i = 1 := hi
      linarith
  · rintro ⟨hb, ⟨i, hi⟩, ⟨j, hj⟩, hf, hn⟩
    refine ⟨fun k => ?_, ⟨j, ?_⟩, ⟨i, ?_⟩, h1.2 hn, fun h => h2.1 h hf⟩
    · change 0 ≤ 1 - x k ∧ 1 - x k ≤ 1
      constructor <;> linarith [(hb k).1, (hb k).2]
    · change 1 - x j = 1
      linarith
    · change 1 - x i = 0
      linarith

/-- The level set of `K` at `t` and the level set of the Alexander dual at `1 - t`. -/
noncomputable def dualHomeo (t : ℝ) : K.level t ≃ₜ K.dual.level (1 - t) where
  toFun x := ⟨fun i => 1 - x.1 i, K.one_sub_mem_dual.2 x.2⟩
  invFun y := ⟨fun i => 1 - y.1 i, by
    refine K.one_sub_mem_dual.1 ?_
    have h : (fun i => 1 - (1 - y.1 i)) = y.1 := funext fun i => sub_sub_cancel 1 (y.1 i)
    rw [h]
    exact y.2⟩
  left_inv x := Subtype.ext (funext fun i => sub_sub_cancel 1 (x.1 i))
  right_inv y := Subtype.ext (funext fun i => sub_sub_cancel 1 (y.1 i))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)) _

end ProperComplex

end LevelSets

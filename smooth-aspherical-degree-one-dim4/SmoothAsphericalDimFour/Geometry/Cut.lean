/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Faces

/-!
# Cutting off all faces of a polytope

`lem:cut` of the written proof.  The polytope is the convex hull of the finite set `V`.  A proper face
is given by its set of vertices `r k` and an affine function `m k` that is at most `1` on `V`, with
equality exactly on `r k`.  Put `g k = 1 - t ^ (dim k + 1) - m k`.  For all small `t > 0`:

* the faces with `g k = 0` at a point where all `g` are nonnegative form a chain
  (`eventually_chain`);
* for every chain there is a point where exactly the `g` of the chain vanish and all others are
  positive (`eventually_exists_point`);
* the differentials of the `g` of a chain are independent (`linearIndependent_chain`).

So the part of the polytope where all `g` are nonnegative is a manifold with corners whose boundary
pieces meet like the chains of faces.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentre of a finite set of points. -/
def bary (A : Finset E) : E := ∑ v ∈ A, (A.card : ℝ)⁻¹ • v

theorem affine_sum {ι : Type*} (f : E →ᵃ[ℝ] ℝ) (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hw : ∑ i ∈ s, w i = 1) : f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * f (p i) := by
  have h : ∀ x, f x = f.linear x + f 0 := fun x => by
    have := f.map_vadd 0 x
    simpa using this
  rw [h, map_sum]
  have : ∀ i, w i * f (p i) = f.linear (w i • p i) + w i * f 0 := fun i => by
    rw [h (p i), map_smul, smul_eq_mul]
    ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

theorem bary_mem {V A : Finset E} (hA : A ⊆ V) (hne : A.Nonempty) :
    bary A ∈ convexHull ℝ (V : Set E) := by
  refine (convex_convexHull ℝ (V : Set E)).sum_mem (fun _ _ => by positivity) ?_
    fun v hv => subset_convexHull ℝ _ (hA hv)
  have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  simp [this]

theorem affine_bary (f : E →ᵃ[ℝ] ℝ) {A : Finset E} (hne : A.Nonempty) :
    1 - f (bary A) = (A.card : ℝ)⁻¹ * ∑ v ∈ A, (1 - f v) := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have h := affine_sum f A (fun _ => (A.card : ℝ)⁻¹) (fun v => v) (by simp [hc])
  rw [bary, h, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  simp [hc]

/-- A family of proper faces of the convex hull of `V`, closed under intersections. -/
structure Faces (V : Finset E) (ι : Type*) where
  /-- The vertices of a face. -/
  r : ι → Finset E
  /-- A function that is `1` on the face and smaller elsewhere. -/
  m : ι → E →ᵃ[ℝ] ℝ
  sub : ∀ k, r k ⊆ V
  le : ∀ k, ∀ v ∈ V, m k v ≤ 1
  eq_iff : ∀ k, ∀ v ∈ V, m k v = 1 ↔ v ∈ r k
  nonempty : ∀ k, (r k).Nonempty
  proper : ∀ k, ¬ V ⊆ r k
  inj : Function.Injective r
  inter : ∀ k l, ∀ [DecidableEq E], (r k ∩ r l).Nonempty → ∃ q, r q = r k ∩ r l

namespace Faces

variable {V : Finset E} {ι : Type*} (F : Faces V ι)

/-- The dimension of a face. -/
def dim (k : ι) : ℕ := Module.finrank ℝ (vectorSpan ℝ (F.r k : Set E))

theorem dim_lt {k l : ι} (h : F.r k ⊂ F.r l) : F.dim k < F.dim l := by
  obtain ⟨p, hpl, hpk⟩ := Finset.exists_of_ssubset h
  obtain ⟨p₀, hp₀⟩ := F.nonempty k
  have hfin : ∀ j, FiniteDimensional ℝ (vectorSpan ℝ (F.r j : Set E)) := fun j =>
    finiteDimensional_vectorSpan_of_finite ℝ (F.r j).finite_toSet
  haveI := hfin l
  have hle : vectorSpan ℝ (F.r k : Set E) ≤ vectorSpan ℝ (F.r l : Set E) :=
    vectorSpan_mono ℝ (Finset.coe_subset.2 h.subset)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => hpk ?_)
  have hker : vectorSpan ℝ (F.r k : Set E) ≤ LinearMap.ker (F.m k).linear := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 : F.m k a = 1 := (F.eq_iff k a (F.sub k ha)).2 ha
    have h2 : F.m k b = 1 := (F.eq_iff k b (F.sub k hb)).2 hb
    change (F.m k).linear (a -ᵥ b) = 0
    rw [AffineMap.linearMap_vsub, h1, h2, vsub_self]
  have hp : p -ᵥ p₀ ∈ vectorSpan ℝ (F.r k : Set E) := by
    rw [e]
    exact vsub_mem_vectorSpan ℝ hpl (h.subset hp₀)
  have h3 : (F.m k).linear (p -ᵥ p₀) = 0 := hker hp
  rw [AffineMap.linearMap_vsub, vsub_eq_zero_iff_eq,
    (F.eq_iff k p₀ (F.sub k hp₀)).2 hp₀] at h3
  exact (F.eq_iff k p (F.sub l hpl)).1 h3

/-- `1 - m k`, which is nonnegative on the polytope. -/
def d (k : ι) : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - F.m k

@[simp] theorem d_apply (k : ι) (x : E) : F.d k x = 1 - F.m k x := rfl

theorem d_nonneg (k : ι) : ∀ v ∈ V, 0 ≤ F.d k v := fun v hv => sub_nonneg.2 (F.le k v hv)

theorem d_eq_zero {k : ι} {v : E} (hv : v ∈ V) : F.d k v = 0 ↔ v ∈ F.r k := by
  rw [d_apply, sub_eq_zero, eq_comm, F.eq_iff k v hv]

theorem d_bary_nonneg (k : ι) {A : Finset E} (hA : A ⊆ V) (hne : A.Nonempty) :
    0 ≤ F.d k (bary A) := by
  rw [d_apply, affine_bary _ hne]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => F.d_nonneg k v (hA hv))

theorem d_bary_eq_zero (k : ι) {A : Finset E} (hne : A.Nonempty) (h : A ⊆ F.r k) :
    F.d k (bary A) = 0 := by
  rw [d_apply, affine_bary _ hne, Finset.sum_eq_zero fun v hv => ?_, mul_zero]
  exact (F.d_eq_zero (F.sub k (h hv))).2 (h hv)

theorem d_bary_pos (k : ι) {A : Finset E} (hA : A ⊆ V) (h : ¬ A ⊆ F.r k) :
    0 < F.d k (bary A) := by
  obtain ⟨v, hvA, hv⟩ := Finset.not_subset.1 h
  have hne : A.Nonempty := ⟨v, hvA⟩
  rw [d_apply, affine_bary _ hne]
  refine mul_pos (inv_pos.2 (by exact_mod_cast hne.card_pos)) ?_
  refine Finset.sum_pos' (fun w hw => F.d_nonneg k w (hA hw)) ⟨v, hvA, ?_⟩
  exact lt_of_le_of_ne (F.d_nonneg k v (hA hvA)) fun e => hv ((F.d_eq_zero (hA hvA)).1 e.symm)

end Faces

/-- A higher power of a small number is much smaller. -/
theorem tendsto_pow_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℝ => t ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ n) (𝓝 0) (𝓝 (0 ^ n)) := (continuous_pow n).tendsto 0
  rw [zero_pow hn.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem eventually_mul_pow_lt (C : ℝ) {a b : ℕ} (h : a < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ b < t ^ a := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ (b - a)) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (tendsto_pow_zero (by omega)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const one_pos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have e : C * t ^ b = (C * t ^ (b - a)) * t ^ a := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]
  rw [e]
  exact (mul_lt_mul_of_pos_right ht (pow_pos ht0 a)).trans_eq (one_mul _)

namespace Faces

variable {V : Finset E} {ι : Type*} [Finite ι] (F : Faces V ι)

/-- **The faces that are met at a point form a chain** (`lem:cut` (a)). -/
theorem eventually_chain :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ convexHull ℝ (V : Set E),
      (∀ k, F.m k x ≤ 1 - t ^ (F.dim k + 1)) → ∀ k l,
        F.m k x = 1 - t ^ (F.dim k + 1) → F.m l x = 1 - t ^ (F.dim l + 1) →
          F.r k ⊆ F.r l ∨ F.r l ⊆ F.r k := by
  classical
  have key : ∀ p : ι × ι, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ convexHull ℝ (V : Set E),
      (∀ k, F.m k x ≤ 1 - t ^ (F.dim k + 1)) →
        F.m p.1 x = 1 - t ^ (F.dim p.1 + 1) → F.m p.2 x = 1 - t ^ (F.dim p.2 + 1) →
          F.r p.1 ⊆ F.r p.2 ∨ F.r p.2 ⊆ F.r p.1 := by
    rintro ⟨k, l⟩
    by_cases hc : F.r k ⊆ F.r l ∨ F.r l ⊆ F.r k
    · exact Eventually.of_forall fun _ _ _ _ _ _ => hc
    have hv : ∀ v ∈ V, 0 ≤ (F.d k + F.d l) v := fun v hv =>
      add_nonneg (F.d_nonneg k v hv) (F.d_nonneg l v hv)
    have hsum : ∀ v ∈ V, (F.d k + F.d l) v = 0 → v ∈ F.r k ∩ F.r l := fun v hv h => by
      have h' : F.d k v + F.d l v = 0 := h
      have h1 := F.d_nonneg k v hv
      have h2 := F.d_nonneg l v hv
      exact Finset.mem_inter.2 ⟨(F.d_eq_zero hv).1 (by linarith),
        (F.d_eq_zero hv).1 (by linarith)⟩
    by_cases hne : (F.r k ∩ F.r l).Nonempty
    · obtain ⟨q, hq⟩ := F.inter k l hne
      have hqk : F.r q ⊂ F.r k := by
        refine (Finset.ssubset_iff_subset_ne).2 ⟨hq ▸ Finset.inter_subset_left, fun e => hc ?_⟩
        exact Or.inl (e ▸ hq ▸ Finset.inter_subset_right)
      have hql : F.r q ⊂ F.r l := by
        refine (Finset.ssubset_iff_subset_ne).2 ⟨hq ▸ Finset.inter_subset_right, fun e => hc ?_⟩
        exact Or.inr (e ▸ hq ▸ Finset.inter_subset_left)
      obtain ⟨C, hC, h⟩ := exists_le_mul_of_zero (V := V) (F.d q) (F.d k + F.d l) (F.d_nonneg q)
        hv fun v hv' h0 => (F.d_eq_zero hv').2 (hq ▸ hsum v hv' h0)
      filter_upwards [eventually_mul_pow_lt (2 * C) (a := F.dim q + 1) (b := F.dim k + 1)
          (by have := F.dim_lt hqk; omega),
        eventually_mul_pow_lt (2 * C) (a := F.dim q + 1) (b := F.dim l + 1)
          (by have := F.dim_lt hql; omega)] with t h1 h2 x hx hall ek el
      have h3 := h x hx
      change 1 - F.m q x ≤ C * ((1 - F.m k x) + (1 - F.m l x)) at h3
      rw [ek, el] at h3
      have h4 := hall q
      exfalso
      nlinarith
    · obtain ⟨C, hC, h⟩ := exists_le_mul_of_zero (V := V) (AffineMap.const ℝ E (1 : ℝ))
        (F.d k + F.d l) (fun _ _ => zero_le_one) hv
        fun v hv' h0 => absurd ⟨v, hsum v hv' h0⟩ hne
      filter_upwards [eventually_mul_pow_lt (2 * C) (a := 0) (b := F.dim k + 1) (by omega),
        eventually_mul_pow_lt (2 * C) (a := 0) (b := F.dim l + 1) (by omega)]
        with t h1 h2 x hx _ ek el
      have h3 := h x hx
      change (1 : ℝ) ≤ C * ((1 - F.m k x) + (1 - F.m l x)) at h3
      rw [ek, el] at h3
      rw [pow_zero] at h1 h2
      exfalso
      nlinarith
  filter_upwards [eventually_all.2 key] with t ht x hx hall k l ek el
  exact ht (k, l) x hx hall ek el

end Faces

/-- The weights of a triangular system, solved from the top. -/
def weight (j : ℕ) (c : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (c k - ∑ i ∈ (Finset.Ioc k j).attach, weight j c δ i.1 * δ k (i.1 + 1)) / δ k (k + 1)
termination_by j - k
decreasing_by
  have := Finset.mem_Ioc.1 i.2
  omega

theorem weight_eq (j : ℕ) (c : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (k : ℕ) :
    weight j c δ k = (c k - ∑ i ∈ Finset.Ioc k j, weight j c δ i * δ k (i + 1)) / δ k (k + 1) := by
  rw [weight, Finset.sum_attach (Finset.Ioc k j) fun i => weight j c δ i * δ k (i + 1)]

theorem weight_solves {j k : ℕ} (hk : k ≤ j) (c : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (h : δ k (k + 1) ≠ 0) :
    ∑ i ∈ Finset.Icc k j, weight j c δ i * δ k (i + 1) = c k := by
  rw [← Finset.insert_left_Ioc hk, Finset.sum_insert Finset.left_notMem_Ioc, weight_eq,
    div_mul_cancel₀ _ h]
  ring

/-- For exponents that increase, each weight is of the size of its own power. -/
theorem tendsto_weight (j : ℕ) (e : ℕ → ℕ) (he : ∀ a b, a < b → b ≤ j → e a < e b)
    (δ : ℕ → ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
    Tendsto (fun t : ℝ => weight j (fun i => t ^ e i) δ k / t ^ e k) (𝓝[>] 0)
      (𝓝 (1 / δ k (k + 1))) := by
  induction h : j - k using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have hsum : Tendsto (fun t : ℝ => ∑ i ∈ Finset.Ioc k j,
        (weight j (fun i => t ^ e i) δ i / t ^ e i) * t ^ (e i - e k) * δ k (i + 1))
        (𝓝[>] 0) (𝓝 (∑ i ∈ Finset.Ioc k j, (1 / δ i (i + 1)) * 0 * δ k (i + 1))) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hi
      refine ((ih (j - i) (by omega) i h2 rfl).mul (tendsto_pow_zero ?_)).mul_const _
      have := he k i h1 h2
      omega
    have h0 : ∑ i ∈ Finset.Ioc k j, (1 / δ i (i + 1)) * 0 * δ k (i + 1) = 0 :=
      Finset.sum_eq_zero fun _ _ => by ring
    rw [h0] at hsum
    have h2 := (hsum.const_sub 1).div_const (δ k (k + 1))
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htk : t ^ e k ≠ 0 := (pow_pos ht _).ne'
    rw [weight_eq j (fun i => t ^ e i) δ k, div_right_comm, sub_div (t ^ e k), div_self htk]
    congr 2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2'⟩ := Finset.mem_Ioc.1 hi
    have hik : e k ≤ e i := (he k i h1 h2').le
    have hti : t ^ e i ≠ 0 := (pow_pos ht _).ne'
    rw [pow_sub₀ t ht.ne' hik]
    field_simp

namespace Faces

variable {V : Finset E} {ι : Type*} [Finite ι] (F : Faces V ι)

/-- A chain of faces. -/
def IsChain {j : ℕ} (s : Fin (j + 1) → ι) : Prop := ∀ a b, a < b → F.r (s a) ⊂ F.r (s b)

/-- **For every chain there is a point where exactly its faces are met** (`lem:cut` (b)). -/
theorem eventually_exists_point_of_chain {j : ℕ} (s : Fin (j + 1) → ι) (hs : F.IsChain s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x ∈ convexHull ℝ (V : Set E),
      (∀ a, F.m (s a) x = 1 - t ^ (F.dim (s a) + 1)) ∧
        ∀ q, (∀ a, q ≠ s a) → F.m q x < 1 - t ^ (F.dim q + 1) := by
  classical
  set S : ℕ → ι := fun n => s ⟨min n j, by omega⟩ with hS
  have hSa : ∀ a : Fin (j + 1), S a.1 = s a := fun a => by
    simp only [hS]
    exact congrArg s (Fin.ext (min_eq_left (by omega)))
  have hSlt : ∀ a b, a < b → b ≤ j → F.r (S a) ⊂ F.r (S b) := fun a b hab hb =>
    hs _ _ (Fin.mk_lt_mk.2 (by omega))
  set A : ℕ → Finset E := fun n => if n ≤ j then F.r (S n) else V with hA
  have hVne : V.Nonempty := (F.nonempty (S 0)).mono (F.sub _)
  have hAne : ∀ n, (A n).Nonempty := fun n => by
    simp only [hA]
    split
    · exact F.nonempty _
    · exact hVne
  have hAV : ∀ n, A n ⊆ V := fun n => by
    simp only [hA]
    split
    · exact F.sub _
    · exact subset_rfl
  set b : ℕ → E := fun n => bary (A n) with hb
  set δ : ℕ → ℕ → ℝ := fun k n => F.d (S k) (b n) with hδ
  have hδ0 : ∀ k n, n ≤ k → k ≤ j → δ k n = 0 := fun k n hnk hk => by
    refine F.d_bary_eq_zero _ (hAne n) ?_
    simp only [hA, if_pos (hnk.trans hk)]
    rcases hnk.lt_or_eq with h | h
    · exact (hSlt n k h hk).subset
    · rw [h]
  have hδpos : ∀ k n, k < n → k ≤ j → 0 < δ k n := fun k n hkn hk => by
    refine F.d_bary_pos _ (hAV n) ?_
    by_cases hn : n ≤ j
    · simp only [hA, if_pos hn]
      exact (hSlt k n hkn hn).not_subset
    · simp only [hA, if_neg hn]
      exact F.proper _
  set e : ℕ → ℕ := fun k => F.dim (S k) + 1 with he
  have hemono : ∀ a b, a < b → b ≤ j → e a < e b := fun a c h h' =>
    Nat.succ_lt_succ (F.dim_lt (hSlt a c h h'))
  set w : ℝ → ℕ → ℝ := fun t k => weight j (fun i => t ^ e i) δ k with hw
  have hlim : ∀ k ≤ j, Tendsto (fun t => w t k / t ^ e k) (𝓝[>] 0) (𝓝 (1 / δ k (k + 1))) :=
    fun k hk => tendsto_weight j e hemono δ k hk
  have hw0 : ∀ k ≤ j, Tendsto (fun t => w t k) (𝓝[>] 0) (𝓝 0) := fun k hk => by
    have h := (hlim k hk).mul (tendsto_pow_zero (n := e k) (Nat.succ_pos _))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_mul_cancel₀ _ (pow_pos ht _).ne'
  have hwpos : ∀ᶠ t in 𝓝[>] 0, ∀ k ∈ Finset.range (j + 1), 0 < w t k := by
    rw [eventually_all_finset]
    intro k hk
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpos : (0 : ℝ) < 1 / δ k (k + 1) := one_div_pos.2 (hδpos k (k + 1) (by omega) hk')
    filter_upwards [(hlim k hk').eventually_const_lt hpos, self_mem_nhdsWithin] with t h (ht : 0 < t)
    exact (div_pos_iff_of_pos_right (pow_pos ht _)).1 h
  set w₀ : ℝ → ℝ := fun t => 1 - ∑ i ∈ Finset.range (j + 1), w t i with hw₀
  have hw₀lim : Tendsto w₀ (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t => ∑ i ∈ Finset.range (j + 1), w t i) (𝓝[>] 0)
        (𝓝 (∑ _i ∈ Finset.range (j + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun i hi => hw0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [Finset.sum_const_zero] at h
    have h2 := h.const_sub 1
    rwa [sub_zero] at h2
  -- the weights of the points `b 0`, ..., `b (j + 1)`
  set lam : ℝ → ℕ → ℝ := fun t n => if n = 0 then w₀ t else w t (n - 1) with hlam
  have hlam1 : ∀ t, ∑ n ∈ Finset.range (j + 2), lam t n = 1 := fun t => by
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range (j + 1), lam t (i + 1) = ∑ i ∈ Finset.range (j + 1), w t i :=
      Finset.sum_congr rfl fun i _ => by simp [hlam]
    rw [this]
    simp [hlam, hw₀]
  set x : ℝ → E := fun t => ∑ n ∈ Finset.range (j + 2), lam t n • b n with hx
  have hdx : ∀ (q : ι) t, F.d q (x t) = ∑ n ∈ Finset.range (j + 2), lam t n * F.d q (b n) := by
    intro q t
    have h := affine_sum (F.m q) (Finset.range (j + 2)) (lam t) b (hlam1 t)
    change 1 - F.m q (x t) = ∑ n ∈ Finset.range (j + 2), lam t n * (1 - F.m q (b n))
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hlam1 t, ← h]
  have hnonneg : ∀ᶠ t in 𝓝[>] 0, ∀ n ∈ Finset.range (j + 2), 0 ≤ lam t n := by
    filter_upwards [hwpos, hw₀lim.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
      with t h1 h2 n hn
    simp only [hlam]
    split
    · linarith
    · refine (h1 _ (Finset.mem_range.2 ?_)).le
      have := Finset.mem_range.1 hn
      omega
  -- the faces outside of the chain
  have hq : ∀ q, (∀ a, q ≠ s a) → ∀ᶠ t in 𝓝[>] 0, t ^ (F.dim q + 1) < F.d q (x t) := by
    intro q hq
    have hqS : ∀ i ≤ j, q ≠ S i := fun i _ => hq _
    have term : ∀ᶠ t in 𝓝[>] 0, ∀ n ∈ Finset.range (j + 2), lam t n * F.d q (b n) ≤ F.d q (x t) := by
      filter_upwards [hnonneg] with t ht n hn
      rw [hdx]
      exact Finset.single_le_sum (f := fun n => lam t n * F.d q (b n))
        (fun m hm => mul_nonneg (ht m hm) (F.d_bary_nonneg q (hAV m) (hAne m))) hn
    by_cases h0 : F.r (S 0) ⊆ F.r q
    · set P : ℕ → Prop := fun i => F.r (S i) ⊆ F.r q with hP
      set i := Nat.findGreatest P j with hi
      have hij : i ≤ j := Nat.findGreatest_le j
      have hiP : P i := Nat.findGreatest_spec (P := P) (Nat.zero_le j) h0
      have hiq : F.r (S i) ⊂ F.r q :=
        Finset.ssubset_iff_subset_ne.2 ⟨hiP, fun h => hqS i hij (F.inj h).symm⟩
      have hb' : ¬ A (i + 1) ⊆ F.r q := by
        by_cases hn : i + 1 ≤ j
        · simp only [hA, if_pos hn]
          exact Nat.findGreatest_is_greatest (P := P) (by omega : i < i + 1) hn
        · simp only [hA, if_neg hn]
          exact F.proper _
      have hδq : 0 < F.d q (b (i + 1)) := F.d_bary_pos _ (hAV _) hb'
      have hc : (0 : ℝ) < F.d q (b (i + 1)) / δ i (i + 1) :=
        div_pos hδq (hδpos i (i + 1) (by omega) hij)
      have h1 : Tendsto (fun t => w t i / t ^ e i * F.d q (b (i + 1))) (𝓝[>] 0)
          (𝓝 (F.d q (b (i + 1)) / δ i (i + 1))) := by
        have h := (hlim i hij).mul_const (F.d q (b (i + 1)))
        rwa [one_div_mul_eq_div] at h
      have h2 : Tendsto (fun t : ℝ => t ^ (F.dim q + 1 - e i)) (𝓝[>] 0) (𝓝 0) := by
        have := F.dim_lt hiq
        exact tendsto_pow_zero (by simp only [he]; omega)
      have h3 : ∀ᶠ t in 𝓝[>] 0, t ^ (F.dim q + 1 - e i) < w t i / t ^ e i * F.d q (b (i + 1)) := by
        filter_upwards [h2.eventually_lt_const (half_pos hc),
          h1.eventually_const_lt (half_lt_self hc)] with t ha hb
        exact ha.trans hb
      filter_upwards [h3, term, self_mem_nhdsWithin] with t h3 ht (ht0 : 0 < t)
      have hle : e i ≤ F.dim q + 1 := by
        have := F.dim_lt hiq
        simp only [he]
        omega
      have htei := pow_pos ht0 (e i)
      have h4 := mul_lt_mul_of_pos_right h3 htei
      rw [← pow_add, Nat.sub_add_cancel hle, mul_right_comm, div_mul_cancel₀ _ htei.ne'] at h4
      have h5 := ht (i + 1) (Finset.mem_range.2 (by omega))
      have h6 : lam t (i + 1) = w t i := by simp [hlam]
      rw [h6] at h5
      exact h4.trans_le h5
    · have hb0 : 0 < F.d q (b 0) := by
        refine F.d_bary_pos _ (hAV _) ?_
        simp only [hA, if_pos (Nat.zero_le j)]
        exact h0
      have h1 : Tendsto (fun t => w₀ t * F.d q (b 0) - t ^ (F.dim q + 1)) (𝓝[>] 0)
          (𝓝 (1 * F.d q (b 0) - 0)) :=
        (hw₀lim.mul_const _).sub (tendsto_pow_zero (Nat.succ_pos _))
      rw [one_mul, sub_zero] at h1
      filter_upwards [h1.eventually_const_lt hb0, term] with t h ht
      have h5 := ht 0 (Finset.mem_range.2 (by omega))
      have h6 : lam t 0 = w₀ t := by simp [hlam]
      rw [h6] at h5
      linarith
  have hqall : ∀ᶠ t in 𝓝[>] 0, ∀ q, (∀ a, q ≠ s a) → t ^ (F.dim q + 1) < F.d q (x t) := by
    refine eventually_all.2 fun q => ?_
    by_cases h : ∀ a, q ≠ s a
    · filter_upwards [hq q h] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hnonneg, hqall] with t h1 h2
  refine ⟨x t, ?_, fun a => ?_, fun q hq' => ?_⟩
  · exact (convex_convexHull ℝ (V : Set E)).sum_mem h1 (hlam1 t) fun n _ =>
      bary_mem (hAV n) (hAne n)
  · have hk : a.1 ≤ j := by omega
    have key : F.d (S a.1) (x t) = t ^ e a.1 := by
      rw [hdx]
      change ∑ n ∈ Finset.range (j + 2), lam t n * δ a.1 n = _
      rw [Finset.sum_range_succ']
      have h0 : lam t 0 * δ a.1 0 = 0 := by rw [hδ0 a.1 0 (Nat.zero_le _) hk, mul_zero]
      have h3 : ∑ i ∈ Finset.range (j + 1), lam t (i + 1) * δ a.1 (i + 1)
          = ∑ i ∈ Finset.Icc a.1 j, w t i * δ a.1 (i + 1) := by
        have h4 : ∀ i, lam t (i + 1) = w t i := fun i => by simp [hlam]
        simp_rw [h4]
        symm
        refine Finset.sum_subset (fun i hi => ?_) fun i hi hni => ?_
        · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hi).2)
        · have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hik : i < a.1 := by
            by_contra hc
            exact hni (Finset.mem_Icc.2 ⟨by omega, hij⟩)
          rw [hδ0 a.1 (i + 1) hik hk, mul_zero]
      rw [h0, add_zero, h3]
      exact weight_solves hk _ δ (hδpos a.1 (a.1 + 1) (by omega) hk).ne'
    simp only [he, hSa, d_apply] at key
    linarith
  · have := h2 q hq'
    rw [d_apply] at this
    linarith

/-- The same, for all chains at once. -/
theorem eventually_exists_point :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (j : ℕ) (s : Fin (j + 1) → ι), F.IsChain s →
      ∃ x ∈ convexHull ℝ (V : Set E), (∀ a, F.m (s a) x = 1 - t ^ (F.dim (s a) + 1)) ∧
        ∀ q, (∀ a, q ≠ s a) → F.m q x < 1 - t ^ (F.dim q + 1) := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin (Fintype.card ι), ∀ s : Fin (j.1 + 1) → ι, F.IsChain s →
      ∃ x ∈ convexHull ℝ (V : Set E), (∀ a, F.m (s a) x = 1 - t ^ (F.dim (s a) + 1)) ∧
        ∀ q, (∀ a, q ≠ s a) → F.m q x < 1 - t ^ (F.dim q + 1) := by
    refine eventually_all.2 fun j => eventually_all.2 fun s => ?_
    by_cases hs : F.IsChain s
    · filter_upwards [F.eventually_exists_point_of_chain s hs] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h => absurd h hs
  filter_upwards [h] with t ht j s hs
  have hinj : Function.Injective s := fun a b h => by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd (hs a b h') (by rw [h]; exact ssubset_irrfl _)
    · exact h'
    · exact absurd (hs b a h') (by rw [h]; exact ssubset_irrfl _)
  have hj : j < Fintype.card ι := by
    have := Fintype.card_le_of_injective s hinj
    rw [Fintype.card_fin] at this
    omega
  exact ht ⟨j, hj⟩ s hs

omit [Finite ι] in
/-- The functions of a chain are independent already on the differences of points of the polytope. -/
theorem eq_zero_of_sum_chain {j : ℕ} (s : Fin (j + 1) → ι) (hs : F.IsChain s)
    (g : Fin (j + 1) → ℝ)
    (hg : ∀ y ∈ convexHull ℝ (V : Set E), ∀ z ∈ convexHull ℝ (V : Set E),
      ∑ a, g a * (F.m (s a)).linear (y - z) = 0) : ∀ a, g a = 0 := by
  classical
  have hVne : V.Nonempty := (F.nonempty (s 0)).mono (F.sub _)
  set B : Fin (j + 2) → E := fun n =>
    if h : n.1 < j + 1 then bary (F.r (s ⟨n.1, h⟩)) else bary V with hB
  have hz : ∀ (a : Fin (j + 1)) (n : Fin (j + 2)), n.1 ≤ a.1 → F.d (s a) (B n) = 0 := by
    intro a n h
    have hn : n.1 < j + 1 := by omega
    simp only [hB, dif_pos hn]
    refine F.d_bary_eq_zero _ (F.nonempty _) ?_
    rcases h.lt_or_eq with h' | h'
    · exact (hs ⟨n.1, hn⟩ a h').subset
    · rw [show (⟨n.1, hn⟩ : Fin (j + 1)) = a from Fin.ext h']
  have hp : ∀ (a : Fin (j + 1)) (n : Fin (j + 2)), a.1 < n.1 → 0 < F.d (s a) (B n) := by
    intro a n h
    by_cases hn : n.1 < j + 1
    · simp only [hB, dif_pos hn]
      exact F.d_bary_pos _ (F.sub _) (hs a ⟨n.1, hn⟩ h).not_subset
    · simp only [hB, dif_neg hn]
      exact F.d_bary_pos _ subset_rfl (F.proper _)
  have hrel : ∀ n : Fin (j + 2), ∑ a, g a * F.d (s a) (B n) = 0 := by
    intro n
    have hB' : ∀ n : Fin (j + 2), B n ∈ convexHull ℝ (V : Set E) := by
      intro n
      simp only [hB]
      split
      · exact bary_mem (F.sub _) (F.nonempty _)
      · exact bary_mem subset_rfl hVne
    have h1 := hg _ (hB' n) _ (hB' 0)
    have h2 : ∀ a, (F.m (s a)).linear (B n - B 0) = - F.d (s a) (B n) := fun a => by
      have h3 := (F.m (s a)).linearMap_vsub (B n) (B 0)
      rw [vsub_eq_sub, vsub_eq_sub] at h3
      have h4 : F.m (s a) (B 0) = 1 := by
        have := hz a 0 (Nat.zero_le _)
        rw [d_apply] at this
        linarith
      rw [h3, h4, d_apply, neg_sub]
    simp_rw [h2, mul_neg] at h1
    rwa [Finset.sum_neg_distrib, neg_eq_zero] at h1
  intro a
  induction h : a.1 using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    have h1 := hrel ⟨a.1 + 1, by omega⟩
    rw [Finset.sum_eq_single a] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hp a _ (Nat.lt_succ_self _)).ne'
    · intro c _ hca
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hca) with h2 | h2
      · rw [ih c.1 (h ▸ h2) c rfl, zero_mul]
      · rw [hz c _ (Nat.succ_le_of_lt h2), mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h

omit [Finite ι] in
/-- **The functions of a chain are independent.** -/
theorem linearIndependent_chain {j : ℕ} (s : Fin (j + 1) → ι) (hs : F.IsChain s) :
    LinearIndependent ℝ fun a => (F.m (s a)).linear := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine F.eq_zero_of_sum_chain s hs g fun y _ z _ => ?_
  have h1 := congrArg (fun φ : E →ₗ[ℝ] ℝ => φ (y - z)) hg
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] using h1

end Faces

end SmoothAsphericalDimFour.Geometry

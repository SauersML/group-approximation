/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The cluster expansion of a gas with a hard core, by Möbius inversion

A *gas* is given by a type `P` of polymers, a symmetric relation `inc` (incompatible) and real
weights `w`, which may be negative.  For a finite set `S` of polymers `Z S` is the sum of the
products `∏ p ∈ X, w p` over the subsets `X` of `S` whose elements are pairwise compatible.

Clusters are finite *sets* of polymers.  The weight `cluster K` is the Möbius inverse of
`S ↦ log (Z S)`, so `log (Z S)` is the sum of `cluster K` over the subsets `K` of `S`.

* `expansion`: if the weights are small, then `Z S > 0`, and the sum of `|cluster K| * θ K` over the
  `K ⊆ S` that contain `p` is at most twice the weight of `p`, with the factor `exp (a p) * θ {p}`.
* `cluster_eq_zero`: `cluster K = 0` if `K` splits into two parts that are compatible, and `Z` is
  positive for all subsets of `K`.
* `sum_wt_le`, `Z_le`: two simple bounds for weights that are not negative.

The proof uses neither trees nor multisets.  For a function `F` of finite sets let `nrm θ S F` be
the sum of `|mob F K| * θ K` over `K ⊆ S`, where `mob F` is the Möbius inverse.  This is a norm
that is submultiplicative for the *pointwise* product.  So the norm of `exp F` and of
`-log (1 - F)` can be estimated by the power series, and the theorem follows by induction on `S`.

The condition on the weights in `expansion` has the form of the one of R. Kotecký and D. Preiss,
*Cluster expansion for abstract polymer models*, Comm. Math. Phys. 103 (1986), 491-498.
-/

@[expose] public section

set_option autoImplicit false

namespace PolymerGas

open Filter Topology

variable {P : Type*} [DecidableEq P]

/-! ## 1. Möbius inversion for functions of finite sets -/

section Moebius

/-- The Möbius inverse of a function of finite sets. -/
noncomputable def mob (F : Finset P → ℝ) (K : Finset P) : ℝ :=
  ∑ X ∈ K.powerset, (-1) ^ (K \ X).card * F X

theorem mob_congr {F G : Finset P → ℝ} {K : Finset P} (h : ∀ X ⊆ K, F X = G X) :
    mob F K = mob G K :=
  Finset.sum_congr rfl fun X hX ↦ by rw [h X (Finset.mem_powerset.1 hX)]

theorem sum_neg_one_pow (T : Finset P) :
    ∑ J ∈ T.powerset, (-1 : ℝ) ^ J.card = if T = ∅ then 1 else 0 := by
  have h := congrArg (fun n : ℤ ↦ (n : ℝ)) (Finset.sum_powerset_neg_one_pow_card (x := T))
  push_cast at h
  exact h

/-- A function is the sum of its Möbius inverse over all subsets. -/
theorem sum_mob (F : Finset P → ℝ) (S : Finset P) : ∑ K ∈ S.powerset, mob F K = F S := by
  have h₁ : ∑ K ∈ S.powerset, mob F K =
      ∑ X ∈ S.powerset, ∑ J ∈ (S \ X).powerset, (-1 : ℝ) ^ J.card * F X := by
    unfold mob
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 \ p.2⟩) (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨K, X⟩ h
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at h ⊢
      exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _)⟩
    · rintro ⟨X, J⟩ h
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at h ⊢
      exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨K, X⟩ h
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at h
      have e : X ∪ K \ X = K := Finset.union_sdiff_of_subset h.2
      change (⟨X ∪ K \ X, X⟩ : (_ : Finset P) × Finset P) = ⟨K, X⟩
      rw [e]
    · rintro ⟨X, J⟩ h
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at h
      have hd : Disjoint X J := Finset.disjoint_of_subset_right h.2 Finset.disjoint_sdiff
      have e : (X ∪ J) \ X = J := Finset.union_sdiff_cancel_left hd
      change (⟨X, (X ∪ J) \ X⟩ : (_ : Finset P) × Finset P) = ⟨X, J⟩
      rw [e]
    · rintro ⟨K, X⟩ _
      rfl
  rw [h₁, Finset.sum_eq_single S]
  · rw [← Finset.sum_mul, sum_neg_one_pow, ite_eq_left (Finset.sdiff_self S), one_mul]
  · intro X hX hne
    rw [← Finset.sum_mul, sum_neg_one_pow, ite_eq_right, zero_mul]
    intro h
    exact hne ((Finset.mem_powerset.1 hX).antisymm (Finset.sdiff_eq_empty_iff_subset.1 h))
  · exact fun h ↦ absurd (Finset.mem_powerset_self S) h

/-- The Möbius inverse is determined by its sums. -/
theorem eq_mob {F G : Finset P → ℝ} (h : ∀ S, ∑ K ∈ S.powerset, G K = F S) (K : Finset P) :
    mob F K = G K := by
  induction K using Finset.strongInduction with
  | H K ih =>
    have h₁ : ∑ X ∈ K.powerset.erase K, mob F X = ∑ X ∈ K.powerset.erase K, G X :=
      Finset.sum_congr rfl fun X hX ↦ ih X (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.mem_powerset.1 (Finset.mem_erase.1 hX).2, (Finset.mem_erase.1 hX).1⟩)
    have h₂ := Finset.sum_erase_add K.powerset (mob F) (Finset.mem_powerset_self K)
    have h₃ := Finset.sum_erase_add K.powerset G (Finset.mem_powerset_self K)
    have h₄ := sum_mob F K
    have h₅ := h K
    linarith

theorem mob_add (F G : Finset P → ℝ) (K : Finset P) :
    mob (fun X ↦ F X + G X) K = mob F K + mob G K := by
  unfold mob
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ ↦ mul_add _ _ _

theorem mob_const_mul (c : ℝ) (F : Finset P → ℝ) (K : Finset P) :
    mob (fun X ↦ c * F X) K = c * mob F K := by
  unfold mob
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ mul_left_comm _ _ _

theorem mob_neg (F : Finset P → ℝ) (K : Finset P) : mob (fun X ↦ -F X) K = -mob F K := by
  unfold mob
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun X _ ↦ mul_neg _ _

theorem mob_sub (F G : Finset P → ℝ) (K : Finset P) :
    mob (fun X ↦ F X - G X) K = mob F K - mob G K := by
  unfold mob
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun X _ ↦ mul_sub _ _ _

theorem mob_const (c : ℝ) (K : Finset P) : mob (fun _ ↦ c) K = if K = ∅ then c else 0 := by
  refine eq_mob (G := fun K ↦ if K = ∅ then c else 0) (fun S ↦ ?_) K
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.empty_mem_powerset S)]

/-- The function that is `c` on the sets that contain `p`. -/
theorem mob_single (p : P) (c : ℝ) (K : Finset P) :
    mob (fun X ↦ if p ∈ X then c else 0) K = if K = {p} then c else 0 := by
  refine eq_mob (G := fun K ↦ if K = {p} then c else 0) (fun S ↦ ?_) K
  rw [Finset.sum_ite_eq']
  exact if_congr (Finset.mem_powerset.trans Finset.singleton_subset_iff) rfl rfl

omit [DecidableEq P] in
/-- Sums over the subsets with elements that satisfy `s`. -/
theorem sum_powerset_filter (s : P → Prop) [DecidablePred s] (f : Finset P → ℝ) (S : Finset P) :
    ∑ K ∈ S.powerset, (if ∀ q ∈ K, s q then f K else 0) = ∑ K ∈ (S.filter s).powerset, f K := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  exact ⟨fun h q hq ↦ Finset.mem_filter.2 ⟨h.1 hq, h.2 q hq⟩, fun h ↦
    ⟨fun q hq ↦ (Finset.mem_filter.1 (h hq)).1, fun q hq ↦ (Finset.mem_filter.1 (h hq)).2⟩⟩

/-- A function that sees only the elements that satisfy `s`. -/
theorem mob_filter (s : P → Prop) [DecidablePred s] (F : Finset P → ℝ) (K : Finset P) :
    mob (fun X ↦ F (X.filter s)) K = if ∀ q ∈ K, s q then mob F K else 0 := by
  refine eq_mob (G := fun K ↦ if ∀ q ∈ K, s q then mob F K else 0) (fun S ↦ ?_) K
  rw [sum_powerset_filter, sum_mob]

/-- The product that belongs to the pointwise product of the sums. -/
noncomputable def conv (f g : Finset P → ℝ) (K : Finset P) : ℝ :=
  ∑ p ∈ (K.powerset ×ˢ K.powerset).filter (fun p ↦ p.1 ∪ p.2 = K), f p.1 * g p.2

theorem sum_conv (f g : Finset P → ℝ) (S : Finset P) :
    ∑ K ∈ S.powerset, conv f g K = (∑ A ∈ S.powerset, f A) * ∑ B ∈ S.powerset, g B := by
  have h₁ : ∀ K ∈ S.powerset, conv f g K =
      ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = K), f p.1 * g p.2 := by
    intro K hK
    have hK' := Finset.mem_powerset.1 hK
    refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_powerset, Finset.mem_powerset, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨h, h'⟩, e⟩
      exact ⟨⟨h.trans hK', h'.trans hK'⟩, e⟩
    · rintro ⟨_, e⟩
      refine ⟨⟨?_, ?_⟩, e⟩
      · rw [← e]
        exact Finset.subset_union_left
      · rw [← e]
        exact Finset.subset_union_right
  rw [Finset.sum_congr rfl h₁, Finset.sum_fiberwise_of_maps_to, Finset.sum_product]
  · exact (Finset.sum_mul_sum _ _ _ _).symm
  · intro p hp
    have h := Finset.mem_product.1 hp
    exact Finset.mem_powerset.2
      (Finset.union_subset (Finset.mem_powerset.1 h.1) (Finset.mem_powerset.1 h.2))

theorem mob_mul (F G : Finset P → ℝ) (K : Finset P) :
    mob (fun X ↦ F X * G X) K = conv (mob F) (mob G) K := by
  refine eq_mob (G := conv (mob F) (mob G)) (fun S ↦ ?_) K
  rw [sum_conv, sum_mob, sum_mob]

end Moebius

/-! ## 2. The norm -/

section Norm

/-- The weights for which the norm is submultiplicative, for example `exp` of the total size. -/
structure IsWeight (θ : Finset P → ℝ) : Prop where
  /-- The weights are positive. -/
  pos : ∀ K, 0 < θ K
  /-- The weight of the empty set. -/
  empty : θ ∅ = 1
  /-- The weight of a union. -/
  union : ∀ A B, θ (A ∪ B) ≤ θ A * θ B

theorem IsWeight.one_le {θ : Finset P → ℝ} (hθ : IsWeight θ) (K : Finset P) : 1 ≤ θ K := by
  have h := hθ.union K K
  rw [Finset.union_self] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (hθ.pos K)

/-- The norm of a function on the subsets of `S`. -/
noncomputable def nrm (θ : Finset P → ℝ) (S : Finset P) (F : Finset P → ℝ) : ℝ :=
  ∑ K ∈ S.powerset, |mob F K| * θ K

variable {θ : Finset P → ℝ} {S : Finset P} {F G : Finset P → ℝ}

theorem nrm_congr (h : ∀ X ⊆ S, F X = G X) : nrm θ S F = nrm θ S G :=
  Finset.sum_congr rfl fun K hK ↦ by
    rw [mob_congr fun X hX ↦ h X (hX.trans (Finset.mem_powerset.1 hK))]

theorem nrm_nonneg (hθ : IsWeight θ) : 0 ≤ nrm θ S F :=
  Finset.sum_nonneg fun K _ ↦ mul_nonneg (abs_nonneg _) (hθ.pos K).le

/-- The norm bounds the values. -/
theorem abs_le_nrm (hθ : IsWeight θ) {X : Finset P} (hX : X ⊆ S) : |F X| ≤ nrm θ S F := by
  rw [← sum_mob F X]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun K _ ↦
    le_mul_of_one_le_right (abs_nonneg (mob F K)) (hθ.one_le K)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 hX)
    fun K _ _ ↦ mul_nonneg (abs_nonneg _) (hθ.pos K).le

theorem nrm_add (hθ : IsWeight θ) : nrm θ S (fun X ↦ F X + G X) ≤ nrm θ S F + nrm θ S G := by
  unfold nrm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  rw [mob_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hθ.pos K).le

theorem nrm_neg : nrm θ S (fun X ↦ -F X) = nrm θ S F :=
  Finset.sum_congr rfl fun K _ ↦ by rw [mob_neg, abs_neg]

theorem nrm_const_mul (c : ℝ) : nrm θ S (fun X ↦ c * F X) = |c| * nrm θ S F := by
  unfold nrm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [mob_const_mul, abs_mul, mul_assoc]

theorem nrm_const (hθ : IsWeight θ) (c : ℝ) : nrm θ S (fun _ ↦ c) = |c| := by
  unfold nrm
  rw [Finset.sum_eq_single ∅]
  · rw [mob_const, ite_eq_left rfl, hθ.empty, mul_one]
  · intro K _ hK
    rw [mob_const, ite_eq_right hK, abs_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset S) h

theorem nrm_single (hθ : IsWeight θ) (p : P) (c : ℝ) :
    nrm θ S (fun X ↦ if p ∈ X then c else 0) ≤ |c| * θ {p} := by
  have h : nrm θ S (fun X ↦ if p ∈ X then c else 0) =
      ∑ K ∈ S.powerset, if K = {p} then |c| * θ {p} else 0 := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [mob_single]
    by_cases hK : K = {p}
    · rw [ite_eq_left hK, ite_eq_left hK, hK]
    · rw [ite_eq_right hK, ite_eq_right hK, abs_zero, zero_mul]
  rw [h, Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (hθ.pos _).le

/-- **The norm is submultiplicative** for the pointwise product. -/
theorem nrm_mul (hθ : IsWeight θ) : nrm θ S (fun X ↦ F X * G X) ≤ nrm θ S F * nrm θ S G := by
  unfold nrm
  rw [← sum_conv (fun K ↦ |mob F K| * θ K) fun K ↦ |mob G K| * θ K]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  rw [mob_mul]
  unfold conv
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hθ.pos K).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have e : p.1 ∪ p.2 = K := (Finset.mem_filter.1 hp).2
  have h₁ : θ K ≤ θ p.1 * θ p.2 := by
    rw [← e]
    exact hθ.union p.1 p.2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (mob F p.1 * mob G p.2))
  refine h₂.trans (le_of_eq ?_)
  rw [abs_mul]
  ring

theorem nrm_pow (hθ : IsWeight θ) (n : ℕ) : nrm θ S (fun X ↦ F X ^ n) ≤ nrm θ S F ^ n := by
  induction n with
  | zero =>
    have h : nrm θ S (fun X ↦ F X ^ 0) = nrm θ S fun _ ↦ 1 := nrm_congr fun X _ ↦ pow_zero _
    rw [h, nrm_const hθ, abs_one, pow_zero]
  | succ n ih =>
    have h : nrm θ S (fun X ↦ F X ^ (n + 1)) = nrm θ S fun X ↦ F X ^ n * F X :=
      nrm_congr fun X _ ↦ pow_succ _ _
    rw [h, pow_succ]
    exact (nrm_mul hθ).trans (mul_le_mul_of_nonneg_right ih (nrm_nonneg hθ))

theorem nrm_series (hθ : IsWeight θ) (c : ℕ → ℝ) (n : ℕ) :
    nrm θ S (fun X ↦ ∑ i ∈ Finset.range n, c i * F X ^ i) ≤
      ∑ i ∈ Finset.range n, |c i| * nrm θ S F ^ i := by
  induction n with
  | zero =>
    have h : nrm θ S (fun X ↦ ∑ i ∈ Finset.range 0, c i * F X ^ i) = nrm θ S fun _ ↦ 0 :=
      nrm_congr fun X _ ↦ Finset.sum_range_zero _
    rw [h, nrm_const hθ, abs_zero, Finset.sum_range_zero]
  | succ n ih =>
    have h : nrm θ S (fun X ↦ ∑ i ∈ Finset.range (n + 1), c i * F X ^ i) =
        nrm θ S fun X ↦ ∑ i ∈ Finset.range n, c i * F X ^ i + c n * F X ^ n :=
      nrm_congr fun X _ ↦ Finset.sum_range_succ _ _
    rw [h, Finset.sum_range_succ]
    refine (nrm_add hθ).trans (add_le_add ih ?_)
    rw [nrm_const_mul]
    exact mul_le_mul_of_nonneg_left (nrm_pow hθ n) (abs_nonneg _)

theorem nrm_le_of_tendsto {H : ℕ → Finset P → ℝ} {B : ℝ}
    (h : ∀ X ⊆ S, Tendsto (fun n ↦ H n X) atTop (𝓝 (G X))) (hB : ∀ n, nrm θ S (H n) ≤ B) :
    nrm θ S G ≤ B := by
  have h₁ : ∀ K ∈ S.powerset, Tendsto (fun n ↦ |mob (H n) K| * θ K) atTop
      (𝓝 (|mob G K| * θ K)) := by
    intro K hK
    have h₂ : Tendsto (fun n ↦ mob (H n) K) atTop (𝓝 (mob G K)) :=
      tendsto_finsetSum _ fun X hX ↦
        (h X ((Finset.mem_powerset.1 hX).trans (Finset.mem_powerset.1 hK))).const_mul _
    exact h₂.abs.mul_const _
  have h₃ : Tendsto (fun n ↦ nrm θ S (H n)) atTop (𝓝 (nrm θ S G)) := tendsto_finsetSum _ h₁
  exact le_of_tendsto' h₃ hB

/-- The norm of a power series. -/
theorem nrm_le_of_hasSum (hθ : IsWeight θ) {c : ℕ → ℝ} {B : ℝ}
    (h : ∀ X ⊆ S, HasSum (fun i ↦ c i * F X ^ i) (G X))
    (hB : HasSum (fun i ↦ |c i| * nrm θ S F ^ i) B) : nrm θ S G ≤ B :=
  nrm_le_of_tendsto (fun X hX ↦ (h X hX).tendsto_sum_nat) fun n ↦
    (nrm_series hθ c n).trans (sum_le_hasSum _
      (fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (nrm_nonneg hθ) i)) hB)

theorem hasSum_exp (x : ℝ) : HasSum (fun i : ℕ ↦ ((i.factorial : ℝ))⁻¹ * x ^ i) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : (fun i : ℕ ↦ ((i.factorial : ℝ))⁻¹ * x ^ i) = fun i : ℕ ↦ x ^ i / (i.factorial : ℝ) :=
    funext fun i ↦ (div_eq_inv_mul _ _).symm
  rw [e]
  exact h

theorem hasSum_log {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ (i : ℝ)⁻¹ * x ^ i) (-Real.log (1 - x)) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [Finset.sum_range_one, Nat.cast_zero, inv_zero, zero_mul, sub_zero]
  have e : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹ * x ^ (i + 1)) =
      fun i : ℕ ↦ x ^ (i + 1) / ((i : ℝ) + 1) :=
    funext fun i ↦ by rw [div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
  rw [e]
  exact Real.hasSum_pow_div_log_of_abs_lt_one hx

theorem nrm_exp (hθ : IsWeight θ) :
    nrm θ S (fun X ↦ Real.exp (F X)) ≤ Real.exp (nrm θ S F) := by
  refine nrm_le_of_hasSum hθ (c := fun i ↦ ((i.factorial : ℝ))⁻¹) (fun X _ ↦ hasSum_exp (F X)) ?_
  have e : (fun i : ℕ ↦ |((i.factorial : ℝ))⁻¹| * nrm θ S F ^ i) =
      fun i : ℕ ↦ ((i.factorial : ℝ))⁻¹ * nrm θ S F ^ i :=
    funext fun i ↦ by rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [e]
  exact hasSum_exp _

theorem nrm_log (hθ : IsWeight θ) (h : nrm θ S F < 1) :
    nrm θ S (fun X ↦ -Real.log (1 - F X)) ≤ -Real.log (1 - nrm θ S F) := by
  refine nrm_le_of_hasSum hθ (c := fun i ↦ (i : ℝ)⁻¹)
    (fun X hX ↦ hasSum_log ((abs_le_nrm hθ hX).trans_lt h)) ?_
  have e : (fun i : ℕ ↦ |(i : ℝ)⁻¹| * nrm θ S F ^ i) = fun i : ℕ ↦ (i : ℝ)⁻¹ * nrm θ S F ^ i :=
    funext fun i ↦ by rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [e]
  refine hasSum_log ?_
  rwa [abs_of_nonneg (nrm_nonneg hθ)]

theorem neg_log_le {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1 / 2) : -Real.log (1 - r) ≤ 2 * r := by
  have hpos : 0 < 1 - r := by linarith
  have h₁ := Real.one_sub_inv_le_log_of_pos hpos
  have h₂ : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  linarith

end Norm

/-! ## 3. The gas -/

section Gas

variable (inc : P → P → Prop) [DecidableRel inc] (w : P → ℝ)

/-- The polymers of `X` are pairwise compatible. -/
def Compat (X : Finset P) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, p ≠ q → ¬ inc p q

instance (X : Finset P) : Decidable (Compat inc X) :=
  inferInstanceAs (Decidable (∀ p ∈ X, ∀ q ∈ X, p ≠ q → ¬ inc p q))

/-- The weight of a set of polymers. -/
noncomputable def wt (X : Finset P) : ℝ :=
  if Compat inc X then ∏ p ∈ X, w p else 0

/-- The partition function of the gas with the polymers in `S`. -/
noncomputable def Z (S : Finset P) : ℝ :=
  ∑ X ∈ S.powerset, wt inc w X

/-- The cluster weights: the Möbius inverse of the logarithm of the partition function. -/
noncomputable def cluster (K : Finset P) : ℝ :=
  mob (fun S ↦ Real.log (Z inc w S)) K

/-- The logarithm of the partition function is the sum of the cluster weights. -/
theorem sum_cluster (S : Finset P) : ∑ K ∈ S.powerset, cluster inc w K = Real.log (Z inc w S) :=
  sum_mob _ S

/-- If only the polymers that satisfy `s` are left, the clusters with another polymer are missing.
-/
theorem log_Z_sub (s : P → Prop) [DecidablePred s] (S : Finset P) :
    Real.log (Z inc w S) - Real.log (Z inc w (S.filter s)) =
      ∑ K ∈ S.powerset, if ∀ q ∈ K, s q then 0 else cluster inc w K := by
  rw [← sum_cluster, ← sum_cluster, ← sum_powerset_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  split_ifs
  · exact sub_self _
  · exact sub_zero _

variable {inc w}

theorem wt_empty : wt inc w ∅ = 1 := by
  have h : Compat inc (∅ : Finset P) := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  rw [wt, ite_eq_left h, Finset.prod_empty]

theorem Z_empty : Z inc w ∅ = 1 := by
  rw [Z, Finset.powerset_empty, Finset.sum_singleton, wt_empty]

omit [DecidableRel inc] in
theorem compat_insert (hs : ∀ p q, inc p q → inc q p) {p : P} {X : Finset P} (hp : p ∉ X) :
    Compat inc (insert p X) ↔ (∀ q ∈ X, q ≠ p ∧ ¬ inc p q) ∧ Compat inc X := by
  constructor
  · intro h
    have hne : ∀ q ∈ X, q ≠ p := by
      intro q hq e
      rw [e] at hq
      exact hp hq
    exact ⟨fun q hq ↦ ⟨hne q hq, h p (Finset.mem_insert_self p X) q (Finset.mem_insert_of_mem hq)
      (hne q hq).symm⟩, fun a ha b hb ↦ h a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨h₁, h₂⟩ a ha b hb hab
    rcases Finset.mem_insert.1 ha with e | ha'
    · rcases Finset.mem_insert.1 hb with e' | hb'
      · exact absurd (e.trans e'.symm) hab
      · rw [e]
        exact (h₁ b hb').2
    · rcases Finset.mem_insert.1 hb with e' | hb'
      · rw [e']
        exact fun h ↦ (h₁ a ha').2 (hs _ _ h)
      · exact h₂ a ha' b hb' hab

theorem wt_insert (hs : ∀ p q, inc p q → inc q p) {p : P} {X : Finset P} (hp : p ∉ X) :
    wt inc w (insert p X) = if ∀ q ∈ X, q ≠ p ∧ ¬ inc p q then w p * wt inc w X else 0 := by
  have key := compat_insert (inc := inc) hs hp
  by_cases h₁ : ∀ q ∈ X, q ≠ p ∧ ¬ inc p q
  · rw [ite_eq_left h₁]
    by_cases h₂ : Compat inc X
    · have a₁ : wt inc w (insert p X) = ∏ q ∈ insert p X, w q := ite_eq_left (key.2 ⟨h₁, h₂⟩)
      have a₂ : wt inc w X = ∏ q ∈ X, w q := ite_eq_left h₂
      rw [a₁, a₂, Finset.prod_insert hp]
    · have a₁ : wt inc w (insert p X) = 0 := ite_eq_right fun h ↦ h₂ (key.1 h).2
      have a₂ : wt inc w X = 0 := ite_eq_right h₂
      rw [a₁, a₂, mul_zero]
  · rw [ite_eq_right h₁]
    exact ite_eq_right fun h ↦ h₁ (key.1 h).1

/-- Either the polymer `p` is absent, or it is present and its neighbours are absent. -/
theorem Z_eq (hs : ∀ p q, inc p q → inc q p) {p : P} {S : Finset P} (hp : p ∈ S) :
    Z inc w S = Z inc w (S.filter fun q ↦ q ≠ p) +
      w p * Z inc w (S.filter fun q ↦ q ≠ p ∧ ¬ inc p q) := by
  have hp' : p ∉ S.filter fun q ↦ q ≠ p := fun h ↦ (Finset.mem_filter.1 h).2 rfl
  have e : insert p (S.filter fun q ↦ q ≠ p) = S := by
    rw [Finset.filter_ne', Finset.insert_erase hp]
  have e' : (S.filter fun q ↦ q ≠ p).filter (fun q ↦ q ≠ p ∧ ¬ inc p q) =
      S.filter fun q ↦ q ≠ p ∧ ¬ inc p q := by
    refine Finset.ext fun q ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  have h₁ : Z inc w S = Z inc w (insert p (S.filter fun q ↦ q ≠ p)) := by rw [e]
  have h₂ : ∑ X ∈ (S.filter fun q ↦ q ≠ p).powerset, wt inc w (insert p X) =
      w p * Z inc w (S.filter fun q ↦ q ≠ p ∧ ¬ inc p q) := by
    rw [← e', Z, ← sum_powerset_filter (fun q ↦ q ≠ p ∧ ¬ inc p q) (wt inc w)
      (S.filter fun q ↦ q ≠ p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [wt_insert hs fun h ↦ hp' (Finset.mem_powerset.1 hX h), mul_ite, mul_zero]
  rw [h₁, Z, Finset.sum_powerset_insert hp', h₂]
  rfl

end Gas

/-! ## 4. The expansion -/

section Expansion

variable {inc : P → P → Prop} [DecidableRel inc] {w : P → ℝ} {θ : Finset P → ℝ}

/-- The sum over the clusters in `S` that contain `p`. -/
noncomputable def through (inc : P → P → Prop) [DecidableRel inc] (w : P → ℝ) (θ : Finset P → ℝ)
    (S : Finset P) (p : P) : ℝ :=
  ∑ K ∈ S.powerset, if p ∈ K then |cluster inc w K| * θ K else 0

/-- The clusters that avoid `p` and touch a neighbour of `p`. -/
theorem nrm_neighbours (hθ : IsWeight θ) (p : P) (S : Finset P) :
    nrm θ S (fun X ↦ Real.log (Z inc w (X.filter fun q ↦ q ≠ p)) -
        Real.log (Z inc w (X.filter fun q ↦ q ≠ p ∧ ¬ inc p q))) ≤
      ∑ q ∈ S.filter (fun q ↦ q ≠ p ∧ inc p q), through inc w θ (S.filter fun q ↦ q ≠ p) q := by
  have h₁ : ∀ q, through inc w θ (S.filter fun q ↦ q ≠ p) q = ∑ K ∈ S.powerset,
      if ∀ r ∈ K, r ≠ p then (if q ∈ K then |cluster inc w K| * θ K else 0) else 0 :=
    fun q ↦ (sum_powerset_filter (fun r ↦ r ≠ p) _ S).symm
  rw [Finset.sum_congr rfl fun q _ ↦ h₁ q, Finset.sum_comm]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hK' := Finset.mem_powerset.1 hK
  have hnn : 0 ≤ |cluster inc w K| * θ K := mul_nonneg (abs_nonneg _) (hθ.pos K).le
  have h₂ : mob (fun X ↦ Real.log (Z inc w (X.filter fun q ↦ q ≠ p)) -
      Real.log (Z inc w (X.filter fun q ↦ q ≠ p ∧ ¬ inc p q))) K =
      (if ∀ q ∈ K, q ≠ p then cluster inc w K else 0) -
        if ∀ q ∈ K, q ≠ p ∧ ¬ inc p q then cluster inc w K else 0 := by
    rw [mob_sub, mob_filter (fun q ↦ q ≠ p) fun X ↦ Real.log (Z inc w X),
      mob_filter (fun q ↦ q ≠ p ∧ ¬ inc p q) fun X ↦ Real.log (Z inc w X)]
    rfl
  have hsum : 0 ≤ ∑ q ∈ S.filter (fun q ↦ q ≠ p ∧ inc p q),
      if ∀ r ∈ K, r ≠ p then (if q ∈ K then |cluster inc w K| * θ K else 0) else 0 := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs
    · exact hnn
    · exact le_rfl
    · exact le_rfl
  rw [h₂]
  by_cases a₁ : ∀ q ∈ K, q ≠ p
  · by_cases a₂ : ∀ q ∈ K, q ≠ p ∧ ¬ inc p q
    · rw [ite_eq_left a₁, ite_eq_left a₂, sub_self, abs_zero, zero_mul]
      exact hsum
    · obtain ⟨q, hq, hq'⟩ : ∃ q ∈ K, inc p q := by
        by_contra hcon
        exact a₂ fun q hq ↦ ⟨a₁ q hq, fun h ↦ hcon ⟨q, hq, h⟩⟩
      rw [ite_eq_left a₁, ite_eq_right a₂, sub_zero]
      have hmem : q ∈ S.filter fun q ↦ q ≠ p ∧ inc p q :=
        Finset.mem_filter.2 ⟨hK' hq, a₁ q hq, hq'⟩
      have h₃ := Finset.single_le_sum (s := S.filter fun q ↦ q ≠ p ∧ inc p q)
        (f := fun q ↦ if ∀ r ∈ K, r ≠ p then (if q ∈ K then |cluster inc w K| * θ K else 0) else 0)
        (fun q _ ↦ by
          change 0 ≤ if ∀ r ∈ K, r ≠ p then (if q ∈ K then |cluster inc w K| * θ K else 0) else 0
          rw [ite_eq_left a₁]
          split_ifs
          · exact hnn
          · exact le_rfl) hmem
      change (if ∀ r ∈ K, r ≠ p then (if q ∈ K then |cluster inc w K| * θ K else 0) else 0) ≤ _
        at h₃
      rw [ite_eq_left a₁, ite_eq_left hq] at h₃
      exact h₃
  · have a₂ : ¬ ∀ q ∈ K, q ≠ p ∧ ¬ inc p q := fun h ↦ a₁ fun q hq ↦ (h q hq).1
    rw [ite_eq_right a₁, ite_eq_right a₂, sub_self, abs_zero, zero_mul]
    exact hsum

/-- One step of the induction. -/
theorem expansion_step (hs : ∀ p q, inc p q → inc q p) (hθ : IsWeight θ) {a : ℝ} {S : Finset P}
    {p : P}
    (hp : p ∈ S) (hr : |w p| * Real.exp a * θ {p} ≤ 1 / 2) (hZ : ∀ X ⊂ S, 0 < Z inc w X)
    (ha : ∑ q ∈ S.filter (fun q ↦ q ≠ p ∧ inc p q),
      through inc w θ (S.filter fun q ↦ q ≠ p) q ≤ a) :
    0 < Z inc w S ∧ through inc w θ S p ≤ 2 * (|w p| * Real.exp a * θ {p}) := by
  obtain ⟨D, hD⟩ : ∃ D : Finset P → ℝ, D = fun X ↦ Real.log (Z inc w (X.filter fun q ↦ q ≠ p)) -
    Real.log (Z inc w (X.filter fun q ↦ q ≠ p ∧ ¬ inc p q)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset P → ℝ, U = fun X ↦ (if p ∈ X then -w p else 0) * Real.exp (-D X) :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ |w p| * Real.exp a * θ {p} :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hθ.pos _).le
  -- the norm of `U`
  have n₁ : nrm θ S D ≤ a := by
    rw [hD]
    exact (nrm_neighbours hθ p S).trans ha
  have n₂ : nrm θ S (fun X ↦ Real.exp (-D X)) ≤ Real.exp a := by
    refine (nrm_exp hθ (F := fun X ↦ -D X)).trans (Real.exp_le_exp.2 ?_)
    rw [nrm_neg]
    exact n₁
  have n₃ : nrm θ S U ≤ |w p| * Real.exp a * θ {p} := by
    rw [hU]
    refine (nrm_mul hθ (F := fun X ↦ if p ∈ X then -w p else 0)
      (G := fun X ↦ Real.exp (-D X))).trans ?_
    have h₁ := nrm_single (S := S) hθ p (-w p)
    rw [abs_neg] at h₁
    refine (mul_le_mul h₁ n₂ (nrm_nonneg hθ)
      (mul_nonneg (abs_nonneg _) (hθ.pos _).le)).trans (le_of_eq ?_)
    ring
  have hU1 : ∀ X ⊆ S, 0 < 1 - U X := by
    intro X hX
    have h₁ := (le_abs_self (U X)).trans (abs_le_nrm hθ hX)
    linarith
  -- the partition function with and without `p`
  have hss : ∀ X ⊆ S, ∀ s : P → Prop, ∀ [DecidablePred s], ¬ s p → X.filter s ⊂ S := by
    intro X hX s _ hsp
    refine Finset.ssubset_iff_subset_ne.2 ⟨(Finset.filter_subset _ _).trans hX, fun e ↦ ?_⟩
    rw [← e] at hp
    exact hsp (Finset.mem_filter.1 hp).2
  have hone : ∀ X ⊆ S, 0 < Z inc w (X.filter fun q ↦ q ≠ p) := fun X hX ↦
    hZ _ (hss X hX (fun q ↦ q ≠ p) fun h ↦ h rfl)
  have htwo : ∀ X ⊆ S, 0 < Z inc w (X.filter fun q ↦ q ≠ p ∧ ¬ inc p q) := fun X hX ↦
    hZ _ (hss X hX (fun q ↦ q ≠ p ∧ ¬ inc p q) fun h ↦ h.1 rfl)
  have hfac : ∀ X ⊆ S, Z inc w X = Z inc w (X.filter fun q ↦ q ≠ p) * (1 - U X) := by
    intro X hX
    by_cases hpX : p ∈ X
    · have e₁ : Real.exp (-D X) = Z inc w (X.filter fun q ↦ q ≠ p ∧ ¬ inc p q) /
          Z inc w (X.filter fun q ↦ q ≠ p) := by
        rw [hD]
        change Real.exp (-(Real.log _ - Real.log _)) = _
        rw [neg_sub, Real.exp_sub, Real.exp_log (htwo X hX), Real.exp_log (hone X hX)]
      have e₂ : U X = -w p * Real.exp (-D X) := by
        rw [hU]
        change (if p ∈ X then -w p else 0) * Real.exp (-D X) = _
        rw [ite_eq_left hpX]
      have h₁ : ∀ x y z : ℝ, x ≠ 0 → x + z * y = x * (1 - -z * (y / x)) := by
        intro x y z hx
        have h₂ : y / x * x = y := div_mul_cancel₀ y hx
        linear_combination (-z) * h₂
      rw [Z_eq hs hpX, e₂, e₁]
      exact h₁ _ _ _ (hone X hX).ne'
    · have e₁ : X.filter (fun q ↦ q ≠ p) = X := by
        refine Finset.filter_true_of_mem fun q hq e ↦ hpX ?_
        rw [← e]
        exact hq
      have e₂ : U X = 0 := by
        rw [hU]
        change (if p ∈ X then -w p else 0) * Real.exp (-D X) = _
        rw [ite_eq_right hpX, zero_mul]
      rw [e₁, e₂, sub_zero, mul_one]
  have hpos : ∀ X ⊆ S, 0 < Z inc w X := by
    intro X hX
    rw [hfac X hX]
    exact mul_pos (hone X hX) (hU1 X hX)
  refine ⟨hpos S (Finset.Subset.refl S), ?_⟩
  -- the clusters that contain `p` are the Möbius inverse of `log (1 - U)`
  have hlog : ∀ X ⊆ S, -Real.log (1 - U X) =
      Real.log (Z inc w (X.filter fun q ↦ q ≠ p)) - Real.log (Z inc w X) := by
    intro X hX
    have h₁ := congrArg Real.log (hfac X hX)
    rw [Real.log_mul (hone X hX).ne' (hU1 X hX).ne'] at h₁
    linarith
  have hthrough : through inc w θ S p = nrm θ S fun X ↦ -Real.log (1 - U X) := by
    rw [nrm_congr hlog]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [mob_sub, mob_filter (fun q ↦ q ≠ p) fun X ↦ Real.log (Z inc w X)]
    change _ = |(if ∀ q ∈ K, q ≠ p then cluster inc w K else 0) - cluster inc w K| * θ K
    by_cases hpK : p ∈ K
    · have h₁ : ¬ ∀ q ∈ K, q ≠ p := fun h ↦ h p hpK rfl
      rw [ite_eq_left hpK, ite_eq_right h₁, zero_sub, abs_neg]
    · have h₁ : ∀ q ∈ K, q ≠ p := by
        intro q hq e
        rw [e] at hq
        exact hpK hq
      rw [ite_eq_right hpK, ite_eq_left h₁, sub_self, abs_zero, zero_mul]
  rw [hthrough]
  have hlt : nrm θ S U < 1 := by linarith
  refine (nrm_log hθ hlt).trans ?_
  refine le_trans ?_ (neg_log_le hr0 hr)
  exact neg_le_neg (Real.log_le_log (by linarith) (by linarith))

/-- **The cluster expansion.**  Let `a` be a function on the polymers, and call
`|w p| * exp (a p) * θ {p}` the enlarged weight of `p`.  If all enlarged weights are at most `1/2`,
and if twice the sum of the enlarged weights of the neighbours of `p` is at most `a p`, then the
partition function is positive, and the sum of `|cluster K| * θ K` over the clusters `K` that
contain `p` is at most twice the enlarged weight of `p`. -/
theorem expansion (hs : ∀ p q, inc p q → inc q p) (hθ : IsWeight θ) (a : P → ℝ) (S : Finset P)
    (h₁ : ∀ p ∈ S, |w p| * Real.exp (a p) * θ {p} ≤ 1 / 2)
    (h₂ : ∀ p ∈ S, ∑ q ∈ S.filter (fun q ↦ q ≠ p ∧ inc p q),
      2 * (|w q| * Real.exp (a q) * θ {q}) ≤ a p) :
    0 < Z inc w S ∧ ∀ p ∈ S, ∑ K ∈ S.powerset.filter (fun K ↦ p ∈ K), |cluster inc w K| * θ K ≤
      2 * (|w p| * Real.exp (a p) * θ {p}) := by
  have key : 0 < Z inc w S ∧ ∀ p ∈ S, through inc w θ S p ≤
      2 * (|w p| * Real.exp (a p) * θ {p}) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      have hnn : ∀ q, 0 ≤ 2 * (|w q| * Real.exp (a q) * θ {q}) := fun q ↦ mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hθ.pos _).le)
      have ih' : ∀ T ⊂ S, 0 < Z inc w T ∧ ∀ p ∈ T, through inc w θ T p ≤
          2 * (|w p| * Real.exp (a p) * θ {p}) := by
        intro T hT
        refine ih T hT (fun p hp ↦ h₁ p (hT.1 hp)) fun p hp ↦ ?_
        refine le_trans ?_ (h₂ p (hT.1 hp))
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_filter.2
          ⟨hT.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩) fun q _ _ ↦ hnn q
      have hstep : ∀ p ∈ S, 0 < Z inc w S ∧ through inc w θ S p ≤
          2 * (|w p| * Real.exp (a p) * θ {p}) := by
        intro p hp
        refine expansion_step hs hθ hp (h₁ p hp) (fun X hX ↦ (ih' X hX).1) ?_
        refine le_trans (Finset.sum_le_sum fun q hq ↦ ?_) (h₂ p hp)
        have hq' := Finset.mem_filter.1 hq
        have hT : S.filter (fun q ↦ q ≠ p) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e ↦ ?_⟩
          rw [← e] at hp
          exact (Finset.mem_filter.1 hp).2 rfl
        exact (ih' _ hT).2 q (Finset.mem_filter.2 ⟨hq'.1, hq'.2.1⟩)
      refine ⟨?_, fun p hp ↦ (hstep p hp).2⟩
      rcases S.eq_empty_or_nonempty with e | ⟨p, hp⟩
      · rw [e, Z_empty]
        exact zero_lt_one
      · exact (hstep p hp).1
  refine ⟨key.1, fun p hp ↦ ?_⟩
  rw [Finset.sum_filter]
  exact key.2 p hp

end Expansion

/-! ## 5. Clusters are connected -/

section Connected

variable {inc : P → P → Prop} [DecidableRel inc] {w : P → ℝ}

/-- The partition function of two sets of polymers that are compatible with each other. -/
theorem Z_union (hs : ∀ p q, inc p q → inc q p) (A B : Finset P) (hd : Disjoint A B)
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ inc p q) : Z inc w (A ∪ B) = Z inc w A * Z inc w B := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with e | ⟨p, hp⟩
    · rw [e, Finset.empty_union, Z_empty, one_mul]
    · have hB : ∀ q ∈ B, q ≠ p := by
        intro q hq e
        rw [e] at hq
        exact Finset.disjoint_left.1 hd hp hq
      have hss : ∀ s : P → Prop, ∀ [DecidablePred s], ¬ s p → A.filter s ⊂ A := by
        intro s _ hsp
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e ↦ ?_⟩
        rw [← e] at hp
        exact hsp (Finset.mem_filter.1 hp).2
      have hih : ∀ s : P → Prop, ∀ [DecidablePred s], ¬ s p →
          Z inc w (A.filter s ∪ B) = Z inc w (A.filter s) * Z inc w B := by
        intro s _ hsp
        exact ih _ (hss s hsp) (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hd)
          fun a ha ↦ h a (Finset.mem_filter.1 ha).1
      have e₁ : (A ∪ B).filter (fun q ↦ q ≠ p) = A.filter (fun q ↦ q ≠ p) ∪ B := by
        rw [Finset.filter_union, Finset.filter_true_of_mem hB]
      have e₂ : (A ∪ B).filter (fun q ↦ q ≠ p ∧ ¬ inc p q) =
          A.filter (fun q ↦ q ≠ p ∧ ¬ inc p q) ∪ B := by
        have hB' : ∀ q ∈ B, q ≠ p ∧ ¬ inc p q := fun q hq ↦ ⟨hB q hq, h p hp q hq⟩
        rw [Finset.filter_union, Finset.filter_true_of_mem hB']
      rw [Z_eq hs (Finset.mem_union_left B hp), e₁, e₂, hih (fun q ↦ q ≠ p) fun h ↦ h rfl,
        hih (fun q ↦ q ≠ p ∧ ¬ inc p q) fun h ↦ h.1 rfl, Z_eq hs hp]
      ring

/-- **Clusters are connected**: the weight is zero if the set splits into two parts that are not
empty and compatible with each other, and `Z` is positive for all its subsets. -/
theorem cluster_eq_zero (hs : ∀ p q, inc p q → inc q p) {A B : Finset P} (hA : A.Nonempty)
    (hB : B.Nonempty) (hd : Disjoint A B) (h : ∀ p ∈ A, ∀ q ∈ B, ¬ inc p q)
    (hZ : ∀ X ⊆ A ∪ B, 0 < Z inc w X) : cluster inc w (A ∪ B) = 0 := by
  have h₁ : ∀ X ⊆ A ∪ B, Real.log (Z inc w X) =
      Real.log (Z inc w (X.filter fun q ↦ q ∈ A)) +
        Real.log (Z inc w (X.filter fun q ↦ q ∈ B)) := by
    intro X hX
    have e : X.filter (fun q ↦ q ∈ A) ∪ X.filter (fun q ↦ q ∈ B) = X := by
      rw [← Finset.filter_or]
      exact Finset.filter_true_of_mem fun q hq ↦ Finset.mem_union.1 (hX hq)
    have h₂ := Z_union (w := w) hs (X.filter fun q ↦ q ∈ A) (X.filter fun q ↦ q ∈ B)
      (Finset.disjoint_left.2 fun q hq hq' ↦ Finset.disjoint_left.1 hd (Finset.mem_filter.1 hq).2
        (Finset.mem_filter.1 hq').2)
      fun p hp q hq ↦ h p (Finset.mem_filter.1 hp).2 q (Finset.mem_filter.1 hq).2
    rw [e] at h₂
    rw [h₂, Real.log_mul (hZ _ ((Finset.filter_subset _ _).trans hX)).ne'
      (hZ _ ((Finset.filter_subset _ _).trans hX)).ne']
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := hB
  have a₁ : ¬ ∀ r ∈ A ∪ B, r ∈ A := fun h' ↦
    Finset.disjoint_left.1 hd (h' q (Finset.mem_union_right A hq)) hq
  have a₂ : ¬ ∀ r ∈ A ∪ B, r ∈ B := fun h' ↦
    Finset.disjoint_left.1 hd hp (h' p (Finset.mem_union_left B hp))
  unfold cluster
  rw [mob_congr h₁, mob_add, mob_filter (fun q ↦ q ∈ A) fun X ↦ Real.log (Z inc w X),
    mob_filter (fun q ↦ q ∈ B) fun X ↦ Real.log (Z inc w X),
    ite_eq_right a₁, ite_eq_right a₂, add_zero]

end Connected

/-! ## 6. Weights that are not negative -/

section Positive

variable {inc : P → P → Prop} [DecidableRel inc] {w : P → ℝ}

theorem wt_nonneg (hw : ∀ p, 0 ≤ w p) (X : Finset P) : 0 ≤ wt inc w X := by
  unfold wt
  split_ifs
  · exact Finset.prod_nonneg fun p _ ↦ hw p
  · exact le_rfl

theorem Z_mono (hw : ∀ p, 0 ≤ w p) {S T : Finset P} (h : S ⊆ T) : Z inc w S ≤ Z inc w T :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 h) fun X _ _ ↦ wt_nonneg hw X

theorem one_le_Z (hw : ∀ p, 0 ≤ w p) (S : Finset P) : 1 ≤ Z inc w S := by
  rw [← Z_empty (inc := inc) (w := w)]
  exact Z_mono hw (Finset.empty_subset S)

/-- **The probability that all polymers of `C` are present** is at most the product of their
weights. -/
theorem sum_wt_le (hw : ∀ p, 0 ≤ w p) (C S : Finset P) :
    ∑ X ∈ S.powerset.filter (fun X ↦ C ⊆ X), wt inc w X ≤ (∏ p ∈ C, w p) * Z inc w S := by
  have hC : 0 ≤ ∏ p ∈ C, w p := Finset.prod_nonneg fun p _ ↦ hw p
  have h₁ : ∀ X ∈ S.powerset.filter (fun X ↦ C ⊆ X),
      wt inc w X ≤ (∏ p ∈ C, w p) * wt inc w (X \ C) := by
    intro X hX
    have hCX := (Finset.mem_filter.1 hX).2
    by_cases h : Compat inc X
    · have h' : Compat inc (X \ C) := fun p hp q hq ↦
        h p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1
      have a₁ : wt inc w X = ∏ p ∈ X, w p := ite_eq_left h
      have a₂ : wt inc w (X \ C) = ∏ p ∈ X \ C, w p := ite_eq_left h'
      rw [a₁, a₂, mul_comm, Finset.prod_sdiff hCX]
    · have a₁ : wt inc w X = 0 := ite_eq_right h
      rw [a₁]
      exact mul_nonneg hC (wt_nonneg hw _)
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hinj : Set.InjOn (fun X : Finset P ↦ X \ C) (S.powerset.filter (fun X ↦ C ⊆ X)) := by
    intro X hX Y hY e
    have hX' := (Finset.mem_filter.1 (Finset.mem_coe.1 hX)).2
    have hY' := (Finset.mem_filter.1 (Finset.mem_coe.1 hY)).2
    have e' : X \ C = Y \ C := e
    rw [← Finset.sdiff_union_of_subset hX', e', Finset.sdiff_union_of_subset hY']
  rw [← Finset.sum_image (f := wt inc w) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun X _ _ ↦ wt_nonneg hw X
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
  exact Finset.mem_powerset.2
    (Finset.sdiff_subset.trans (Finset.mem_powerset.1 (Finset.mem_filter.1 hX).1))

/-- Leaving out the polymers of `R` divides the partition function by at most `∏ p ∈ R, (1 + w p)`.
-/
theorem Z_le (hs : ∀ p q, inc p q → inc q p) (hw : ∀ p, 0 ≤ w p) (S R : Finset P) :
    Z inc w S ≤ Z inc w (S \ R) * ∏ p ∈ R, (1 + w p) := by
  induction R using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty, Finset.prod_empty, mul_one]
  | insert p R hp ih =>
    have h₁ : Z inc w (S \ R) ≤ Z inc w (S \ insert p R) * (1 + w p) := by
      have hw' := hw p
      have hZ := (zero_le_one.trans (one_le_Z hw (S \ insert p R)) : 0 ≤ Z inc w (S \ insert p R))
      by_cases hpS : p ∈ S \ R
      · have e : (S \ R).filter (fun q ↦ q ≠ p) = S \ insert p R := by
          refine Finset.ext fun q ↦ ?_
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
        have hle : Z inc w ((S \ R).filter fun q ↦ q ≠ p ∧ ¬ inc p q) ≤
            Z inc w (S \ insert p R) := by
          rw [← e]
          exact Z_mono hw fun q hq ↦ Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1⟩
        rw [Z_eq hs hpS, e]
        have := mul_le_mul_of_nonneg_left hle hw'
        linarith
      · have e : S \ insert p R = S \ R := by
          refine Finset.ext fun q ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, not_or]
          refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun e ↦ hpS ?_, h.2⟩⟩
          rw [← e]
          exact Finset.mem_sdiff.2 h
        rw [e] at hZ ⊢
        have := mul_nonneg hZ hw'
        linarith
    have h₂ : 0 ≤ ∏ q ∈ R, (1 + w q) := Finset.prod_nonneg fun q _ ↦ by linarith [hw q]
    rw [Finset.prod_insert hp, ← mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_right h₁ h₂)

end Positive

/-! ## 7. Symmetries -/

section Symmetry

variable {P' : Type*} [DecidableEq P'] {inc : P → P → Prop} [DecidableRel inc] {w : P → ℝ}
  {inc' : P' → P' → Prop} [DecidableRel inc'] {w' : P' → ℝ}

omit [DecidableEq P] [DecidableEq P'] in
theorem sum_powerset_map (e : P ↪ P') (f : Finset P' → ℝ) (S : Finset P) :
    ∑ K ∈ (S.map e).powerset, f K = ∑ K ∈ S.powerset, f (K.map e) := by
  symm
  refine Finset.sum_bij (fun K _ ↦ K.map e) (fun K hK ↦ ?_) (fun K _ K' _ h ↦ ?_)
    (fun K hK ↦ ?_) fun _ _ ↦ rfl
  · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hK))
  · exact Finset.map_injective e h
  · obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hK)
    exact ⟨T, Finset.mem_powerset.2 hT, rfl⟩

/-- An injection that keeps the weights and the relation keeps the partition function. -/
theorem Z_map (e : P ↪ P') (hi : ∀ p q, inc' (e p) (e q) ↔ inc p q) (hw : ∀ p, w' (e p) = w p)
    (S : Finset P) : Z inc' w' (S.map e) = Z inc w S := by
  unfold Z
  rw [sum_powerset_map]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have h : Compat inc' (X.map e) ↔ Compat inc X := by
    constructor
    · intro h p hp q hq hne h'
      exact h (e p) (Finset.mem_map_of_mem e hp) (e q) (Finset.mem_map_of_mem e hq)
        (fun h'' ↦ hne (e.injective h'')) ((hi p q).2 h')
    · intro h a ha b hb hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hb
      exact fun h' ↦ h p hp q hq (fun h'' ↦ hne (congrArg e h'')) ((hi p q).1 h')
  unfold wt
  rw [Finset.prod_map, Finset.prod_congr rfl fun p _ ↦ hw p]
  exact if_congr h rfl rfl

/-- **Symmetries keep the cluster weights.** -/
theorem cluster_map (e : P ↪ P') (hi : ∀ p q, inc' (e p) (e q) ↔ inc p q) (hw : ∀ p, w' (e p) = w p)
    (K : Finset P) : cluster inc' w' (K.map e) = cluster inc w K := by
  refine (eq_mob (G := fun K ↦ cluster inc' w' (K.map e)) (fun S ↦ ?_) K).symm
  rw [← sum_powerset_map e (cluster inc' w'), sum_cluster, Z_map e hi hw]

end Symmetry

end PolymerGas

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Counting.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import Mathlib

/-!
# Counting with squares of coefficients

Let `c` be a function with finite support on a set `K`, and let `mass D c` be the sum of the squares
`c k ^ 2` over `k ∈ D`.

* `counting`: suppose that `D₁` and `D₂` play ping-pong: two permutations `a`, `a'` map `D₁` to
  disjoint parts of `D₂`, and two permutations `b`, `b'` map `D₂` to disjoint parts of `D₁`. If the
  four permutations hardly change `c`, then the mass of `c` on `D₁ ∪ D₂` is small.
* `pairs_le`: a sum over pairs `(q, r)` in two subgroups that meet a third one only in `0`.
* `fixed_of_large`: if a permutation hardly changes `c`, then it fixes each point where `c` has more
  than half of its mass.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

section Mass

variable {K : Type*}

/-- The sum of the squares of the coefficients `c k` with `k ∈ D`. -/
noncomputable def mass (D : Set K) (c : K →₀ ℝ) : ℝ := ∑' k, D.indicator (fun k => c k ^ 2) k

theorem sq_eq_zero_of_notMem (c : K →₀ ℝ) {k : K} (hk : k ∉ c.support) : c k ^ 2 = 0 := by
  rw [Finsupp.notMem_support_iff.mp hk]
  exact zero_pow two_ne_zero

theorem summable_sq (c : K →₀ ℝ) : Summable fun k => c k ^ 2 :=
  summable_of_ne_finset_zero (s := c.support) fun _ hk => sq_eq_zero_of_notMem c hk

theorem summable_sq_comp (c : K →₀ ℝ) (s : Equiv.Perm K) : Summable fun k => c (s k) ^ 2 :=
  (Equiv.summable_iff s (f := fun k => c k ^ 2)).mpr (summable_sq c)

theorem summable_sq_sub (c d : K →₀ ℝ) (s : Equiv.Perm K) :
    Summable fun k => (c (s k) - d k) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (((summable_sq_comp c s).mul_left 2).add ((summable_sq d).mul_left 2))
  nlinarith [sq_nonneg (c (s k) + d k)]

theorem mass_nonneg (D : Set K) (c : K →₀ ℝ) : 0 ≤ mass D c :=
  tsum_nonneg fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k

theorem sum_le_mass {D : Set K} (c : K →₀ ℝ) (T : Finset K) (hT : ∀ k ∈ T, k ∈ D) :
    ∑ k ∈ T, c k ^ 2 ≤ mass D c := by
  calc ∑ k ∈ T, c k ^ 2 = ∑ k ∈ T, D.indicator (fun k => c k ^ 2) k :=
        Finset.sum_congr rfl fun k hk => (Set.indicator_of_mem (hT k hk) (fun k => c k ^ 2)).symm
    _ ≤ mass D c := Summable.sum_le_tsum T
        (fun k _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k) ((summable_sq c).indicator D)

theorem mass_univ (c : K →₀ ℝ) : mass Set.univ c = ∑ k ∈ c.support, c k ^ 2 := by
  have h : ∀ k, Set.univ.indicator (fun k => c k ^ 2) k = c k ^ 2 := fun k =>
    Set.indicator_of_mem (Set.mem_univ k) _
  unfold mass
  rw [tsum_congr h]
  exact tsum_eq_sum fun _ hk => sq_eq_zero_of_notMem c hk

theorem mass_le_univ (D : Set K) (c : K →₀ ℝ) : mass D c ≤ mass Set.univ c := by
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_sq c).indicator D)
    ((summable_sq c).indicator Set.univ)
  exact Set.indicator_le_indicator_of_subset (f := fun k => c k ^ 2) (Set.subset_univ D)
    (fun k => sq_nonneg (c k)) k

theorem mass_filter_not (D : Set K) [DecidablePred (· ∈ D)] (c : K →₀ ℝ) :
    mass Set.univ (c.filter fun k => ¬k ∈ D) = mass Dᶜ c := by
  unfold mass
  refine tsum_congr fun k => ?_
  have h : Set.univ.indicator (fun k => (c.filter fun k => ¬k ∈ D) k ^ 2) k
      = (c.filter fun k => ¬k ∈ D) k ^ 2 := Set.indicator_of_mem (Set.mem_univ k) _
  rw [h]
  by_cases hk : k ∈ D
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk),
      Finsupp.filter_apply_neg (fun k => ¬k ∈ D) c (not_not.mpr hk)]
    exact zero_pow two_ne_zero
  · rw [Set.indicator_of_mem (Set.mem_compl hk), Finsupp.filter_apply_pos (fun k => ¬k ∈ D) c hk]

theorem sum_filter_sq_le (D : Set K) [DecidablePred (· ∈ D)] (c : K →₀ ℝ) :
    ∑ k ∈ (c.filter fun k => k ∈ D).support, (c.filter fun k => k ∈ D) k ^ 2
      ≤ mass Set.univ c := by
  refine le_trans (le_of_eq ?_) (sum_le_mass (D := Set.univ) c
    (c.filter fun k => k ∈ D).support fun _ _ => Set.mem_univ _)
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : k ∈ D := by
    by_contra h2
    exact Finsupp.mem_support_iff.mp hk (Finsupp.filter_apply_neg (fun k => k ∈ D) c h2)
  rw [Finsupp.filter_apply_pos (fun k => k ∈ D) c h1]

/-- If `s` maps the complement of `D` out of `E`, then the mass of `d` outside `D` is controlled by
the mass of `c` outside `E` and the distance of `d` and `c ∘ s`. -/
theorem mass_compl_le {D E : Set K} (c d : K →₀ ℝ) (s : Equiv.Perm K)
    (hs : ∀ k, k ∉ D → s k ∉ E) {η : ℝ} (h : ∑' k, (c (s k) - d k) ^ 2 ≤ η) :
    mass Dᶜ d ≤ 2 * mass Eᶜ c + 2 * η := by
  have h1 : Summable fun k => (Eᶜ).indicator (fun k => c k ^ 2) (s k) :=
    (Equiv.summable_iff s (f := (Eᶜ).indicator fun k => c k ^ 2)).mpr
      ((summable_sq c).indicator Eᶜ)
  have h2 := summable_sq_sub c d s
  have h3 : ∑' k, (Eᶜ).indicator (fun k => c k ^ 2) (s k) = mass Eᶜ c :=
    Equiv.tsum_eq s ((Eᶜ).indicator fun k => c k ^ 2)
  calc mass Dᶜ d ≤ ∑' k, (2 * (Eᶜ).indicator (fun k => c k ^ 2) (s k)
          + 2 * (c (s k) - d k) ^ 2) := by
        refine Summable.tsum_le_tsum (fun k => ?_) ((summable_sq d).indicator Dᶜ)
          ((h1.mul_left 2).add (h2.mul_left 2))
        by_cases hk : k ∈ D
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk)]
          have h4 : 0 ≤ (Eᶜ).indicator (fun k => c k ^ 2) (s k) :=
            Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
          nlinarith [sq_nonneg (c (s k) - d k)]
        · rw [Set.indicator_of_mem (Set.mem_compl hk),
            Set.indicator_of_mem (Set.mem_compl (hs k hk))]
          nlinarith [sq_nonneg (2 * c (s k) - d k)]
    _ = 2 * mass Eᶜ c + 2 * ∑' k, (c (s k) - d k) ^ 2 := by
        rw [Summable.tsum_add (h1.mul_left 2) (h2.mul_left 2), tsum_mul_left, tsum_mul_left, h3]
    _ ≤ 2 * mass Eᶜ c + 2 * η := by linarith

/-! ### Ping-pong -/

/-- One half of the ping-pong argument. -/
theorem half_counting {D E : Set K} {s s' : Equiv.Perm K} (c : K →₀ ℝ) {η : ℝ}
    (hs : ∀ k ∈ D, s k ∈ E) (hs' : ∀ k ∈ D, s' k ∈ E) (hne : ∀ k ∈ D, ∀ l ∈ D, s k ≠ s' l)
    (h : ∑' k, (c (s k) - c k) ^ 2 ≤ η) (h' : ∑' k, (c (s' k) - c k) ^ 2 ≤ η) :
    2 * mass D c ≤ 5 / 4 * mass E c + 10 * η := by
  have hc := summable_sq c
  have key : ∀ t : Equiv.Perm K, ∑' k, (c (t k) - c k) ^ 2 ≤ η →
      mass D c ≤ 5 / 4 * ∑' k, D.indicator (fun k => c (t k) ^ 2) k + 5 * η := by
    intro t ht
    have h1 := (summable_sq_comp c t).indicator D
    have h2 := summable_sq_sub c c t
    calc mass D c ≤ ∑' k, (5 / 4 * D.indicator (fun k => c (t k) ^ 2) k
            + 5 * (c (t k) - c k) ^ 2) := by
          refine Summable.tsum_le_tsum (fun k => ?_) (hc.indicator D)
            ((h1.mul_left (5 / 4)).add (h2.mul_left 5))
          by_cases hk : k ∈ D
          · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
            nlinarith [sq_nonneg (5 / 2 * c (t k) - 2 * c k)]
          · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
            nlinarith [sq_nonneg (c (t k) - c k)]
      _ = 5 / 4 * ∑' k, D.indicator (fun k => c (t k) ^ 2) k
            + 5 * ∑' k, (c (t k) - c k) ^ 2 := by
          rw [Summable.tsum_add (h1.mul_left (5 / 4)) (h2.mul_left 5), tsum_mul_left,
            tsum_mul_left]
      _ ≤ 5 / 4 * ∑' k, D.indicator (fun k => c (t k) ^ 2) k + 5 * η := by linarith
  have move : ∀ t : Equiv.Perm K, ∑' k, D.indicator (fun k => c (t k) ^ 2) k
      = ∑' k, {k | t.symm k ∈ D}.indicator (fun k => c k ^ 2) k := by
    intro t
    refine (tsum_congr fun k => ?_).trans
      (Equiv.tsum_eq t ({k | t.symm k ∈ D}.indicator fun k => c k ^ 2))
    by_cases hk : k ∈ D
    · have hk' : t k ∈ {k | t.symm k ∈ D} := by
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
        exact hk
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk']
    · have hk' : t k ∉ {k | t.symm k ∈ D} := by
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
        exact hk
      rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk']
  have hsum : ∑' k, D.indicator (fun k => c (s k) ^ 2) k
      + ∑' k, D.indicator (fun k => c (s' k) ^ 2) k ≤ mass E c := by
    rw [move s, move s', ← Summable.tsum_add (hc.indicator _) (hc.indicator _)]
    refine Summable.tsum_le_tsum (fun k => ?_) ((hc.indicator _).add (hc.indicator _))
      (hc.indicator E)
    by_cases h1 : s.symm k ∈ D
    · have hE : k ∈ E := by
        have h3 := hs _ h1
        rw [Equiv.apply_symm_apply] at h3
        exact h3
      have h2 : s'.symm k ∉ D := fun h2 => hne _ h1 _ h2 (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      rw [Set.indicator_of_mem (show k ∈ {k | s.symm k ∈ D} from h1),
        Set.indicator_of_notMem (show k ∉ {k | s'.symm k ∈ D} from h2), Set.indicator_of_mem hE,
        add_zero]
    · rw [Set.indicator_of_notMem (show k ∉ {k | s.symm k ∈ D} from h1), zero_add]
      by_cases h2 : s'.symm k ∈ D
      · have hE : k ∈ E := by
          have h3 := hs' _ h2
          rw [Equiv.apply_symm_apply] at h3
          exact h3
        rw [Set.indicator_of_mem (show k ∈ {k | s'.symm k ∈ D} from h2), Set.indicator_of_mem hE]
      · rw [Set.indicator_of_notMem (show k ∉ {k | s'.symm k ∈ D} from h2)]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
  have h1 := key s h
  have h2 := key s' h'
  linarith

/-- The mass of an almost invariant function is small on two sets that play ping-pong. -/
theorem counting {N D₁ D₂ : Set K} {a a' b b' : Equiv.Perm K} (c : K →₀ ℝ) {η : ℝ}
    (hN : ∀ k ∈ N, k ∈ D₁ ∨ k ∈ D₂)
    (ha : ∀ k ∈ D₁, a k ∈ D₂) (ha' : ∀ k ∈ D₁, a' k ∈ D₂) (haa : ∀ k ∈ D₁, ∀ l ∈ D₁, a k ≠ a' l)
    (hb : ∀ k ∈ D₂, b k ∈ D₁) (hb' : ∀ k ∈ D₂, b' k ∈ D₁) (hbb : ∀ k ∈ D₂, ∀ l ∈ D₂, b k ≠ b' l)
    (h1 : ∑' k, (c (a k) - c k) ^ 2 ≤ η) (h2 : ∑' k, (c (a' k) - c k) ^ 2 ≤ η)
    (h3 : ∑' k, (c (b k) - c k) ^ 2 ≤ η) (h4 : ∑' k, (c (b' k) - c k) ^ 2 ≤ η) :
    mass N c ≤ 27 * η := by
  have hc := summable_sq c
  have hη : 0 ≤ η := le_trans (tsum_nonneg fun k => sq_nonneg (c (a k) - c k)) h1
  have e1 := half_counting c ha ha' haa h1 h2
  have e2 := half_counting c hb hb' hbb h3 h4
  have e3 : mass N c ≤ mass D₁ c + mass D₂ c := by
    unfold mass
    rw [← Summable.tsum_add (hc.indicator _) (hc.indicator _)]
    refine Summable.tsum_le_tsum (fun k => ?_) (hc.indicator N)
      ((hc.indicator _).add (hc.indicator _))
    have p1 : 0 ≤ D₁.indicator (fun k => c k ^ 2) k :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
    have p2 : 0 ≤ D₂.indicator (fun k => c k ^ 2) k :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
    by_cases hk : k ∈ N
    · rw [Set.indicator_of_mem hk]
      rcases hN k hk with h | h
      · rw [Set.indicator_of_mem h]
        linarith
      · rw [Set.indicator_of_mem h]
        linarith
    · rw [Set.indicator_of_notMem hk]
      exact add_nonneg p1 p2
  linarith

/-! ### A large coefficient is fixed -/

/-- If the permutation `s` hardly changes `c`, then it fixes each point with a large coefficient. -/
theorem fixed_of_large (c : K →₀ ℝ) {s : Equiv.Perm K} {p : K} (h1 : mass Set.univ c = 1)
    (hs : ∑' k, (c (s k) - c k) ^ 2 ≤ 1 / 100) (hp : 9 / 10 < |c p|) : s p = p := by
  classical
  by_contra hne
  have h2 : (c (s p) - c p) ^ 2 ≤ 1 / 100 :=
    (Summable.le_tsum (summable_sq_sub c c s) p fun _ _ => sq_nonneg _).trans hs
  have h3 : c p ^ 2 + c (s p) ^ 2 ≤ 1 := by
    have h := sum_le_mass (D := Set.univ) c {p, s p} fun _ _ => Set.mem_univ _
    rw [Finset.sum_pair (Ne.symm hne), h1] at h
    exact h
  have h4 : |c (s p) - c p| ≤ 1 / 10 :=
    abs_le_of_sq_le_sq (h2.trans_eq (by norm_num)) (by norm_num)
  have h5 := abs_sub_abs_le_abs_sub (c p) (c (s p))
  rw [abs_sub_comm (c p) (c (s p))] at h5
  have h6 : 8 / 10 < |c (s p)| := by linarith
  rw [← sq_abs (c p), ← sq_abs (c (s p))] at h3
  nlinarith

end Mass

/-! ### Sums over pairs -/

/-- Let `K₁, K₂, K₃` be subgroups that meet pairwise only in `0`. Let `c₁` have small mass outside
`K₁`. Then the sum of `c₂ q * c₃ r * c₁ (q + r)` over pairs in `K₂` and `K₃` is not much larger than
the largest coefficient of `c₁`. -/
theorem pairs_le {K : Type*} [AddCommGroup K] {K₁ K₂ K₃ : AddSubgroup K}
    (h12 : ∀ k ∈ K₁, k ∈ K₂ → k = 0) (h13 : ∀ k ∈ K₁, k ∈ K₃ → k = 0)
    (h23 : ∀ k ∈ K₂, k ∈ K₃ → k = 0) (c₁ c₂ c₃ : K →₀ ℝ) (G₂ G₃ : Finset K)
    (hG₂ : ∀ k ∈ G₂, k ∈ K₂) (hG₃ : ∀ k ∈ G₃, k ∈ K₃) {M : ℝ} (hM : ∀ k, |c₁ k| ≤ M)
    (h2 : ∑ k ∈ G₂, c₂ k ^ 2 ≤ 1) (h3 : ∑ k ∈ G₃, c₃ k ^ 2 ≤ 1)
    (hout : mass (K₁ : Set K)ᶜ c₁ ≤ 1 / 10000) :
    ∑ q ∈ G₂, ∑ r ∈ G₃, c₂ q * c₃ r * c₁ (q + r) ≤ M + 1 / 100 := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hP2 : ∀ p ∈ G₂ ×ˢ G₃, p.1 ∈ K₂ := fun p hp => hG₂ _ (Finset.mem_product.mp hp).1
  have hP3 : ∀ p ∈ G₂ ×ˢ G₃, p.2 ∈ K₃ := fun p hp => hG₃ _ (Finset.mem_product.mp hp).2
  -- the pairs whose sum lies in `K₁`
  have hA : ∑ p ∈ G₂ ×ˢ G₃ with p.1 + p.2 ∈ K₁, c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2) ≤ M := by
    have e1 : ∑ p ∈ G₂ ×ˢ G₃ with p.1 + p.2 ∈ K₁, c₂ p.1 ^ 2 ≤ 1 := by
      have hinj : Set.InjOn (Prod.fst : K × K → K)
          ((({p ∈ G₂ ×ˢ G₃ | p.1 + p.2 ∈ K₁} : Finset (K × K))) : Set (K × K)) := by
        intro p hp q hq hpq
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have h4 : p.1 + p.2 - (q.1 + q.2) = p.2 - q.2 := by
          rw [show p.1 = q.1 from hpq]
          abel
        have h6 : p.2 - q.2 ∈ K₁ := by
          rw [← h4]
          exact K₁.sub_mem hp2 hq2
        have h5 := h13 (p.2 - q.2) h6 (K₃.sub_mem (hP3 p hp1) (hP3 q hq1))
        exact Prod.ext hpq (sub_eq_zero.mp h5)
      rw [← Finset.sum_image (f := fun k => c₂ k ^ 2) hinj]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => sq_nonneg (c₂ k)) h2
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have e2 : ∑ p ∈ G₂ ×ˢ G₃ with p.1 + p.2 ∈ K₁, c₃ p.2 ^ 2 ≤ 1 := by
      have hinj : Set.InjOn (Prod.snd : K × K → K)
          ((({p ∈ G₂ ×ˢ G₃ | p.1 + p.2 ∈ K₁} : Finset (K × K))) : Set (K × K)) := by
        intro p hp q hq hpq
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have h4 : p.1 + p.2 - (q.1 + q.2) = p.1 - q.1 := by
          rw [show p.2 = q.2 from hpq]
          abel
        have h6 : p.1 - q.1 ∈ K₁ := by
          rw [← h4]
          exact K₁.sub_mem hp2 hq2
        have h5 := h12 (p.1 - q.1) h6 (K₂.sub_mem (hP2 p hp1) (hP2 q hq1))
        exact Prod.ext (sub_eq_zero.mp h5) hpq
      rw [← Finset.sum_image (f := fun k => c₃ k ^ 2) hinj]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => sq_nonneg (c₃ k)) h3
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have e3 : ∀ p ∈ ({p ∈ G₂ ×ˢ G₃ | p.1 + p.2 ∈ K₁} : Finset (K × K)),
        c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2) ≤ M / 2 * c₂ p.1 ^ 2 + M / 2 * c₃ p.2 ^ 2 := by
      intro p _
      have h4 : c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2) ≤ |c₂ p.1 * c₃ p.2| * M := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
      have h5 : |c₂ p.1 * c₃ p.2| ≤ (c₂ p.1 ^ 2 + c₃ p.2 ^ 2) / 2 := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (c₂ p.1 + c₃ p.2)]
        · nlinarith [sq_nonneg (c₂ p.1 - c₃ p.2)]
      have h6 := mul_le_mul_of_nonneg_right h5 hM0
      linarith
    refine (Finset.sum_le_sum e3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e5 := mul_le_mul_of_nonneg_left e1 (div_nonneg hM0 zero_le_two)
    have e6 := mul_le_mul_of_nonneg_left e2 (div_nonneg hM0 zero_le_two)
    linarith
  -- the pairs whose sum does not lie in `K₁`
  have hB : ∑ p ∈ G₂ ×ˢ G₃ with ¬p.1 + p.2 ∈ K₁, c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2) ≤ 1 / 100 := by
    have e1 : ∑ p ∈ G₂ ×ˢ G₃ with ¬p.1 + p.2 ∈ K₁, (c₂ p.1 * c₃ p.2) ^ 2 ≤ 1 := by
      have h4 : ∑ p ∈ G₂ ×ˢ G₃ with ¬p.1 + p.2 ∈ K₁, (c₂ p.1 * c₃ p.2) ^ 2
          ≤ ∑ p ∈ G₂ ×ˢ G₃, (c₂ p.1 * c₃ p.2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have h5 : ∑ p ∈ G₂ ×ˢ G₃, (c₂ p.1 * c₃ p.2) ^ 2
          = (∑ k ∈ G₂, c₂ k ^ 2) * ∑ k ∈ G₃, c₃ k ^ 2 := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => mul_pow _ _ _
      rw [h5] at h4
      exact h4.trans ((mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
    have e2 : ∑ p ∈ G₂ ×ˢ G₃ with ¬p.1 + p.2 ∈ K₁, c₁ (p.1 + p.2) ^ 2 ≤ 1 / 10000 := by
      have hinj : Set.InjOn (fun p : K × K => p.1 + p.2)
          ((({p ∈ G₂ ×ˢ G₃ | ¬p.1 + p.2 ∈ K₁} : Finset (K × K))) : Set (K × K)) := by
        intro p hp q hq hpq
        have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
        have h4 : p.1 - q.1 = q.2 - p.2 :=
          sub_eq_sub_iff_add_eq_add.mpr ((show p.1 + p.2 = q.1 + q.2 from hpq).trans
            (add_comm q.1 q.2))
        have h7 : p.1 - q.1 ∈ K₃ := by
          rw [h4]
          exact K₃.sub_mem (hP3 q hq1) (hP3 p hp1)
        have h5 := h23 (p.1 - q.1) (K₂.sub_mem (hP2 p hp1) (hP2 q hq1)) h7
        have h6 : q.2 - p.2 = 0 := h4.symm.trans h5
        exact Prod.ext (sub_eq_zero.mp h5) (sub_eq_zero.mp h6).symm
      rw [← Finset.sum_image (f := fun k => c₁ k ^ 2) hinj]
      refine (sum_le_mass c₁ _ ?_).trans hout
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact Set.mem_compl (Finset.mem_filter.mp hp).2
    have e3 : ∀ p ∈ ({p ∈ G₂ ×ˢ G₃ | ¬p.1 + p.2 ∈ K₁} : Finset (K × K)),
        c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2)
          ≤ 1 / 200 * (c₂ p.1 * c₃ p.2) ^ 2 + 50 * c₁ (p.1 + p.2) ^ 2 := by
      intro p _
      nlinarith [sq_nonneg (c₂ p.1 * c₃ p.2 - 100 * c₁ (p.1 + p.2))]
    refine (Finset.sum_le_sum e3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have h4 := Finset.sum_filter_add_sum_filter_not (G₂ ×ˢ G₃) (fun p => p.1 + p.2 ∈ K₁)
    fun p => c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2)
  have h5 : ∑ q ∈ G₂, ∑ r ∈ G₃, c₂ q * c₃ r * c₁ (q + r)
      = ∑ p ∈ G₂ ×ˢ G₃, c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2) :=
    (Finset.sum_product G₂ G₃ fun p => c₂ p.1 * c₃ p.2 * c₁ (p.1 + p.2)).symm
  rw [h5, ← h4]
  exact add_le_add hA hB

end BurtonKechris324

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Route
public import LightRoadNetworks.Roads.Tree
public import LightRoadNetworks.Report
/-!
# A way from a point to a long road, in stages

`HasWay S a b l`: one can go from `a` to `b` along segments of `S` on a way of length at most `l`.

`hasWay_chain`: let `u` be a unit vector and let `Z I, ..., Z 1, Z 0` be points whose distances from `a` in the direction `u`
double from one to the next, up to a factor, while their distances from the line through `a` in the direction `u` grow more
slowly. Then the way `a, Z I, ..., Z 1, Z 0` is hardly longer than its part in the direction `u`. In stage `i` the length is
`H / 2 ^ i` and the angle `θ * (5 / 4) ^ i`. So the excess in stage `i` is about `θ ^ 2 * H * (25 / 32) ^ i`, and the first
stages count most.
-/

@[expose] public section

open SimpleGraph

namespace LightRoadNetworks

variable {d : ℕ}

/-- One can go from `a` to `b` along segments of `S` on a way of length at most `l`. -/
def HasWay (S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) (a b : EuclideanSpace ℝ (Fin d)) (l : ℝ) : Prop :=
  ∃ w : (fromEdgeSet (S : Set (Sym2 (EuclideanSpace ℝ (Fin d))))).Walk a b, (w.edges.map edgeLength).sum ≤ l

section HasWay

variable {S S' : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))} {a b c : EuclideanSpace ℝ (Fin d)} {l l' : ℝ}

#report in theorem HasWay.le (h : HasWay S a b l) (hl : l ≤ l') : HasWay S a b l' := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hl⟩

#report in theorem HasWay.refl (S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) (a : EuclideanSpace ℝ (Fin d)) : HasWay S a a 0 :=
  ⟨Walk.nil, by simp⟩

#report in theorem HasWay.edge (h : s(a, b) ∈ S) : HasWay S a b (dist a b) := by
  by_cases hab : a = b
  · subst hab
    rw [_root_.dist_self]
    exact HasWay.refl S _
  · refine ⟨Walk.cons ((fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 h, hab⟩) Walk.nil, ?_⟩
    rw [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, edgeLength_mk]

#report in theorem HasWay.trans (h : HasWay S a b l) (h' : HasWay S b c l') : HasWay S a c (l + l') := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', ?_⟩
  rw [Walk.edges_append, List.map_append, List.sum_append]
  exact add_le_add hw hw'

#report in theorem HasWay.symm (h : HasWay S a b l) : HasWay S b a l := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.reverse, ?_⟩
  rw [Walk.edges_reverse, List.map_reverse, List.sum_reverse]
  exact hw

#report in theorem HasWay.mono (h : HasWay S a b l) (hS : S ⊆ S') : HasWay S' a b l := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.mapLe (fromEdgeSet_mono (Finset.coe_subset.2 hS)), ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  exact hw

end HasWay

#report in /-- **The way in stages.** -/
theorem hasWay_chain (S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) {a u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {θ H K : ℝ} (hθ : 0 < θ) (hH : 0 < H) (hK : 0 ≤ K) (I : ℕ) (hI : θ * (5 / 4) ^ I ≤ 1)
    (Z : ℕ → EuclideanSpace ℝ (Fin d))
    (hZ : ∀ i ≤ I, ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), Z i = a + t • u + g ∧ 3 * (H * (1 / 2) ^ i) ≤ t ∧
      t ≤ 4 * (H * (1 / 2) ^ i) ∧ ‖g‖ ≤ K * (θ * (5 / 4) ^ i * (H * (1 / 2) ^ i)))
    (hS : ∀ i < I, s(Z (i + 1), Z i) ∈ S) (hend : s(a, Z I) ∈ S) :
    HasWay S a (Z 0) (inner ℝ u (Z 0 - a) + (10 * K ^ 2 * θ ^ 2 * H + 2 * (4 + K) * (H * (1 / 2) ^ I))) := by
  have key : ∀ i ≤ I, HasWay S a (Z i)
      (inner ℝ u (Z i - a) + (10 * K ^ 2 * θ ^ 2 * H * (25 / 32) ^ i + 2 * (4 + K) * (H * (1 / 2) ^ I))) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      obtain ⟨t, g, h1, h2, h3, h4⟩ := hZ I le_rfl
      have hη : 0 < H * (1 / 2 : ℝ) ^ I := by positivity
      have h5 : ‖Z I - a‖ ≤ (4 + K) * (H * (1 / 2) ^ I) := by
        have h6 : Z I - a = t • u + g := by
          rw [h1]
          abel
        have h7 : K * (θ * (5 / 4) ^ I * (H * (1 / 2) ^ I)) ≤ K * (1 * (H * (1 / 2) ^ I)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI hη.le) hK
        rw [h6]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have h8 : -‖Z I - a‖ ≤ inner ℝ u (Z I - a) := by
        have h9 := abs_real_inner_le_norm u (Z I - a)
        rw [hu, one_mul] at h9
        exact (abs_le.1 h9).1
      have h10 : 0 ≤ 10 * K ^ 2 * θ ^ 2 * H * (25 / 32) ^ I := by positivity
      refine (HasWay.edge hend).le ?_
      rw [_root_.dist_comm, dist_eq_norm]
      linarith
    | of_succ k hk ih =>
      obtain ⟨t, g, h1, h2, -, h4⟩ := hZ k hk.le
      obtain ⟨t', g', h1', -, h3', h4'⟩ := hZ (k + 1) hk
      obtain ⟨η, hη'⟩ : ∃ η : ℝ, η = H * (1 / 2) ^ k := ⟨_, rfl⟩
      obtain ⟨p, hp'⟩ : ∃ p : ℝ, p = (5 / 4) ^ k := ⟨_, rfl⟩
      have hη : 0 < η := by
        rw [hη']
        positivity
      have hp : 0 < p := by
        rw [hp']
        positivity
      have e1 : H * (1 / 2 : ℝ) ^ (k + 1) = η / 2 := by
        rw [hη', pow_succ]
        ring
      have e2 : (5 / 4 : ℝ) ^ (k + 1) = p * (5 / 4) := by rw [hp', pow_succ]
      have e3 : p ^ 2 * η = H * (25 / 32) ^ k := by
        have h5 : ((5 / 4 : ℝ) ^ k) ^ 2 * (1 / 2) ^ k = (25 / 32) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
          norm_num
        rw [← h5, hp', hη']
        ring
      rw [← hη'] at h2 h4
      rw [← hp'] at h4
      rw [e1] at h3' h4'
      rw [e2] at h4'
      have h6 : K * (θ * (p * (5 / 4)) * (η / 2)) ≤ K * (θ * p * η) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        have h7 : 0 < θ * p * η := by positivity
        have h8 : θ * (p * (5 / 4)) * (η / 2) = 5 / 8 * (θ * p * η) := by ring
        rw [h8]
        linarith
      have h9 := dist_le_inner_add hu (a := a) (s := t') (t := t) (by linarith) h1' h1 (h4'.trans h6) h4
      have h10 : 2 * (K * (θ * p * η)) ^ 2 / (t - t') ≤ 2 * K ^ 2 * θ ^ 2 * (H * (25 / 32) ^ k) := by
        rw [← e3, div_le_iff₀ (by linarith)]
        have h11 : 0 ≤ 2 * K ^ 2 * θ ^ 2 * (p ^ 2 * η) := by positivity
        have h12 : 2 * K ^ 2 * θ ^ 2 * (p ^ 2 * η) * η ≤ 2 * K ^ 2 * θ ^ 2 * (p ^ 2 * η) * (t - t') :=
          mul_le_mul_of_nonneg_left (by linarith) h11
        refine le_trans (le_of_eq ?_) h12
        ring
      have h13 : inner ℝ u (Z k - a) = inner ℝ u (Z (k + 1) - a) + inner ℝ u (Z k - Z (k + 1)) := by
        rw [← inner_add_right]
        congr 1
        abel
      have h14 : 0 ≤ K ^ 2 * θ ^ 2 * (H * (25 / 32) ^ k) := by positivity
      refine (ih.trans (HasWay.edge (hS k hk))).le ?_
      rw [h13, pow_succ (25 / 32 : ℝ) k]
      nlinarith
  have h := key 0 (Nat.zero_le I)
  rwa [pow_zero, mul_one] at h

end LightRoadNetworks

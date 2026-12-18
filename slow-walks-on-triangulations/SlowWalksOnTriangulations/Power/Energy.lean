/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Moves
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The changes of `psi` get smaller from scale to scale

For `n` scales there are two quantities. `loss2 n k` is the mean value of the squared loss of
`psi K θ k` at a node, and `en n k` is the squared change of `psi K θ k` between two trees. Both
carry the exponential functions of the masses of the later scales `k, …, n - 1` as weights. A step
to the next scale multiplies the losses by `1 - θ` and a factor that these weights absorb. So
`loss2 n k` is at most `4 (1 - θ) ^ (2 k)` (`loss2_le`).

The changes under rotations need more. The step adds the sums `cross`, which collect the changes
along a whole path. `cross_lift_le` compares them with `green`, the sum of the decaying
exponentials: after one more tree has been joined, the product of the squared `cross` and `green`
has become smaller by half the square, up to the change of `psi` itself. Telescoping gives
`run_cross_le`, and the step from scale to scale is `energy_step`. In the mixed term the two factors
get different growth rates `κ`; this makes it small. The result is `energy_le`: the energy at the
scale `k` is at most `4 (1 - θ) ^ k`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree ENNReal

/-- The conditions on the constants for the whole argument. -/
structure Small (K θ l : ℝ) : Prop where
  params : Params K θ l
  θ_pos : 0 < θ
  l_small : l ≤ 1 / 128
  θ_small : 64000000000000 * θ ≤ l
  K_big : 256000000000000 ≤ l * K

section Weights

variable {K θ l : ℝ} {n : ℕ}

theorem Small.θ_half (hs : Small K θ l) : θ ≤ 1 / 128 := by
  linarith [hs.θ_small, hs.l_small, hs.θ_pos]

theorem Small.θ_l (hs : Small K θ l) : 20 * θ ≤ l * (1 - θ) := by
  have h1 := mul_le_mul_of_nonneg_left hs.θ_half hs.params.l_pos.le
  linarith [hs.θ_small, hs.θ_pos, hs.params.l_pos]

theorem Small.double (hs : Small K θ l) : Params K θ (2 * l) where
  θ_nonneg := hs.params.θ_nonneg
  θ_le := hs.params.θ_le
  l_pos := by linarith [hs.params.l_pos]
  l_le := by linarith [hs.l_small]
  K_ge := (div_le_div_of_nonneg_left (by norm_num) hs.params.l_pos
    (by linarith [hs.params.l_pos])).trans hs.params.K_ge
  exp_le := by
    refine hs.params.exp_le.trans (exp_le_exp.2 ?_)
    have h1 := mul_nonneg hs.params.l_pos.le (show 0 ≤ K by linarith [hs.params.K_large])
    linarith

theorem up_two (k : ℕ) (t : BinaryTree Unit) :
    up (ex (2 * l) K θ) n k t = up (ex l K θ) n k t ^ 2 := by
  have h : ∑ i ∈ Ico k n, ex (2 * l) K θ i t =
      ∑ i ∈ Ico k n, ex l K θ i t + ∑ i ∈ Ico k n, ex l K θ i t := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ex, ex]
    ring
  rw [up, up, h, exp_add, sq]

theorem up_psi_node_le (hp : Params K θ l) (h : ℕ) (a b : BinaryTree Unit) :
    up (ex l K θ) n h (a △ b) ≤ up (ex l K θ) n h a * up (ex l K θ) n h b := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  exact up_node_le (d := fun i a b => drop (psi K θ i) a b / K ^ (i + 1)) (ex_nonneg hp.l_pos.le)
    (fun i a b => div_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le i a b) (pow_pos hK0 _).le)
    (ex_node l) h a b

theorem up_psi_put_le (hp : Params K θ l) (h : ℕ) (t : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) :
    up (ex l K θ) n h (put t p) ≤ up (ex l K θ) n h t * up (ex l K θ) n h p.2 := by
  obtain ⟨_ | _, u⟩ := p
  · exact up_psi_node_le hp h t u
  · exact (up_psi_node_le hp h u t).trans (mul_comm _ _).le

theorem one_le_up_psi (hp : Params K θ l) (h : ℕ) (t : BinaryTree Unit) :
    1 ≤ up (ex l K θ) n h t :=
  one_le_up (ex_nonneg hp.l_pos.le) h t

theorem cross_put (r : ℝ) (ψ : BinaryTree Unit → ℝ) {t x : BinaryTree Unit}
    (hn : t.numNodes = x.numNodes) (p : Bool × BinaryTree Unit) :
    cross r ψ (put t p) (put x p) =
      exp (-(putDrop ψ x p / r)) * (cross r ψ t x + |ψ x - ψ t| * gain r ψ p.2) := by
  obtain ⟨_ | _, u⟩ := p
  · exact cross_left r ψ hn u
  · exact cross_right r ψ t x u

/-- The exponential moments with the double constant. -/
theorem up_two_le (hs : Small K θ l) {h : ℕ} (hh : h ≤ n) :
    av (fun t => up (ex (2 * l) K θ) n h t - 1) ≤ ENNReal.ofReal (384 * l * K⁻¹ ^ (h + 1)) := by
  have hd := hs.double
  have h1 := moments (n := n) hd.θ_nonneg hd.θ_le (by linarith [hd.K_large]) (by norm_num) hd.l_pos
    hd.l_le hd.exp_le (fun i _ => (level hs.params i).lower) (fun i _ => (level hs.params i).decay)
    hh
  rwa [show 192 * (2 * l) * K⁻¹ ^ (h + 1) = 384 * l * K⁻¹ ^ (h + 1) by ring] at h1

theorem up_two_mass_le (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    av (fun t => up (ex (2 * l) K θ) n (k + 1) t * mass K θ k t) ≤
        ENNReal.ofReal (192 * K ^ (k + 1)) ∧
      av (fun t => up (ex (2 * l) K θ) n (k + 1) t * mass K θ k t ^ 2) ≤
        ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) := by
  have hd := hs.double
  have h1 := up_mass_le (n := n) hd.θ_nonneg hd.θ_le (by linarith [hd.K_large]) hd.l_pos
    hd.l_le hd.exp_le (fun i _ => (level hs.params i).lower) (fun i _ => (level hs.params i).decay)
    hk
  have e : 384 / (2 * l) = 192 / l := by
    have h2 : 384 / (2 * l) = 384 / 2 * (1 / l) := by ring
    rw [h2]
    ring
  rwa [e] at h1

/-- The weights absorb the factor of one step. -/
theorem factor_le (hs : Small K θ l) (k : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    1 - θ + θ / (nor K θ k * K ^ (k + 1)) * m ≤
      (1 - θ) * exp (l * m / (K ^ (k + 1)) ^ 2 / 2) := by
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have hlow := (level hs.params k).lower
  generalize K ^ (k + 1) = r at hr hlow ⊢
  have h0 := hs.params.θ_nonneg
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hs.params.θ_le
  have h2 : θ / (nor K θ k * r) ≤ θ / (1 / 10 * r * r) :=
    div_le_div_of_nonneg_left h0 (by positivity) (mul_le_mul_of_nonneg_right hlow hr.le)
  have h3 := mul_le_mul_of_nonneg_right h2 hm
  have h4 := mul_le_mul_of_nonneg_left (add_one_le_exp (l * m / r ^ 2 / 2)) h1
  have h5 := mul_le_mul_of_nonneg_right hs.θ_l (show 0 ≤ m / r ^ 2 / 2 by positivity)
  have e1 : θ / (1 / 10 * r * r) * m = 20 * θ * (m / r ^ 2 / 2) := by ring
  have e2 : l * (1 - θ) * (m / r ^ 2 / 2) = (1 - θ) * (l * m / r ^ 2 / 2) := by ring
  rw [e1] at h3
  rw [e2] at h5
  linarith

end Weights

section Losses

variable {K θ l : ℝ} {n : ℕ}

/-- The mean value of the squared loss at a node, with the weights of the later scales. -/
noncomputable def loss2 (K θ l : ℝ) (n k : ℕ) : ℝ≥0∞ :=
  mean fun a => mean fun b => ENNReal.ofReal
    (drop (psi K θ k) a b ^ 2 * (up (ex (2 * l) K θ) n k a * up (ex (2 * l) K θ) n k b))

theorem loss2_step (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    loss2 K θ l n (k + 1) ≤ ENNReal.ofReal ((1 - θ) ^ 2) * loss2 K θ l n k := by
  have hp := hs.params
  have hK0 : 0 < K := by linarith [hp.K_large]
  rw [loss2, loss2, ← mean_mul_left]
  refine mean_mono fun a => ?_
  rw [← mean_mul_left]
  refine mean_mono fun b => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd0 := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k a b
  have hd1 := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le (k + 1) a b
  have hma := mass_pos (K := K) (θ := θ) k a
  have hmb := mass_pos (K := K) (θ := θ) k b
  have h1 : drop (psi K θ (k + 1)) a b ≤ drop (psi K θ k) a b *
      ((1 - θ) * exp (l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2)) := by
    have h2 := drop_next_le hp.θ_nonneg (nor_nonneg (K := K) (θ := θ) k) (pow_pos hK0 (k + 1))
      (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k) a b
    exact h2.trans (mul_le_mul_of_nonneg_left (factor_le hs k (add_pos hma hmb).le) hd0)
  have h2 := pow_le_pow_left₀ hd1 h1 2
  have h3 : exp (l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2) ^ 2 ≤
      exp (ex (2 * l) K θ k a) * exp (ex (2 * l) K θ k b) := by
    rw [sq, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have h4 := ex_nonneg (K := K) (θ := θ) hp.l_pos.le k a
    have h5 := ex_nonneg (K := K) (θ := θ) hp.l_pos.le k b
    have e : ex (2 * l) K θ k a + ex (2 * l) K θ k b =
        l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2 +
          l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2 +
            (ex l K θ k a + ex l K θ k b) := by
      rw [ex, ex, ex, ex]
      ring
    rw [e]
    linarith
  have hua := up_pos (e := ex (2 * l) K θ) (n := n) (k + 1) a
  have hub := up_pos (e := ex (2 * l) K θ) (n := n) (k + 1) b
  rw [up_eq hk a, up_eq hk b]
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos hua hub).le
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (sq_nonneg (1 - θ))
    (sq_nonneg (drop (psi K θ k) a b))) (mul_pos hua hub).le)
  linarith

theorem av_le_one_add {v : BinaryTree Unit → ℝ} {y : ℝ} (hv : ∀ t, 1 ≤ v t) (hy : 0 ≤ y)
    (h : av (fun t => v t - 1) ≤ ENNReal.ofReal y) : av v ≤ ENNReal.ofReal (1 + y) := by
  calc av v = av (fun t => 1 + (v t - 1)) := av_congr fun t => by ring
    _ = 1 + av (fun t => v t - 1) := by
        rw [av_add (fun _ => zero_le_one) (fun t => sub_nonneg.2 (hv t)), av_const,
          ENNReal.ofReal_one]
    _ ≤ 1 + ENNReal.ofReal y := add_le_add le_rfl h
    _ = ENNReal.ofReal (1 + y) := by rw [ENNReal.ofReal_add zero_le_one hy, ENNReal.ofReal_one]

theorem loss2_zero (hs : Small K θ l) : loss2 K θ l n 0 ≤ ENNReal.ofReal 4 := by
  have hp := hs.params
  have hK := hp.K_large
  have hd := hs.double
  have h1 : av (up (ex (2 * l) K θ) n 0) ≤ ENNReal.ofReal 2 := by
    have h2 : 384 * l * K⁻¹ ^ (0 + 1) ≤ 1 := by
      rw [zero_add, pow_one]
      have h4 : K⁻¹ ≤ 1 / 384 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h5 := mul_le_mul (show 384 * l ≤ 384 by linarith [hs.l_small]) h4
        (inv_pos.2 (by linarith)).le (by norm_num)
      linarith
    have h3 := (up_two_le (n := n) hs (Nat.zero_le n)).trans (ENNReal.ofReal_le_ofReal h2)
    have h4 := av_le_one_add (one_le_up_psi hd 0) zero_le_one h3
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h4
  have h2 : loss2 K θ l n 0 = av (up (ex (2 * l) K θ) n 0) * av (up (ex (2 * l) K θ) n 0) := by
    rw [loss2, av, ← mean_prod]
    refine mean_congr fun a => mean_congr fun b => ?_
    rw [← ENNReal.ofReal_mul (up_pos _ _).le, drop, psi_zero, psi_zero, psi_zero]
    congr 1
    ring
  rw [h2]
  refine (mul_le_mul' h1 h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul two_pos.le]
  norm_num

/-- **The losses at all scales.** -/
theorem loss2_le (hs : Small K θ l) : ∀ k, k ≤ n →
    loss2 K θ l n k ≤ ENNReal.ofReal (4 * ((1 - θ) ^ k) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_pow, mul_one]
    exact loss2_zero hs
  | succ k ih =>
    intro hk
    refine (loss2_step hs (Nat.lt_of_succ_le hk)).trans
      ((mul_le_mul' le_rfl (ih (Nat.le_of_succ_le hk))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring

end Losses

section Cross

variable {K θ l : ℝ} {n : ℕ}

/-- The squared change of `psi` between two trees, with the weights of the later scales. -/
noncomputable def en (K θ l : ℝ) (n k : ℕ) : Pairs := fun t x => ENNReal.ofReal
  ((psi K θ k x - psi K θ k t) ^ 2 * (up (ex l K θ) n k t * up (ex l K θ) n k x))

/-- The squared sum `cross` at the scale `k`, with the weights of the scales after `k`. -/
noncomputable def cr (K θ l : ℝ) (n k : ℕ) : Pairs := fun t x => ENNReal.ofReal
  (cross (K ^ (k + 1)) (psi K θ k) t x ^ 2 *
    (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))

/-- The sum of the decaying exponentials that belongs to the scale `k`. -/
noncomputable abbrev gr (K θ l : ℝ) (n k : ℕ) (κ : ℝ) : BinaryTree Unit → ℝ≥0∞ :=
  green K θ (up (ex (2 * l) K θ) n (k + 1)) k κ

/-- **What one more joined tree does to `cross ^ 2 * green`.** -/
theorem cross_lift_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ Γ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal Γ) (t x : BinaryTree Unit)
    (htx : t.numNodes = x.numNodes) :
    2⁻¹ * cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
        gr K θ l n k κ x) t x ≤
      cr K θ l n k t x * gr K θ l n k κ x + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x := by
  have hp := hs.params
  have hd := hs.double
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have hl := hp.l_pos
  obtain ⟨hg1, hg2⟩ := up_two_mass_le hs hk
  have hv1 : ∀ s, 1 ≤ up (ex (2 * l) K θ) n (k + 1) s := one_le_up_psi hd (k + 1)
  have hv0 : ∀ s, 0 ≤ up (ex (2 * l) K θ) n (k + 1) s := fun s => zero_le_one.trans (hv1 s)
  have hm0 : ∀ s, 0 ≤ mass K θ k s := fun s => (mass_pos k s).le
  have hW : 0 < up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x :=
    mul_pos (up_pos _ _) (up_pos _ _)
  have hWk : up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x ≤
      up (ex l K θ) n k t * up (ex l K θ) n k x :=
    mul_le_mul (up_anti (ex_nonneg hl.le) (Nat.le_succ k) t)
      (up_anti (ex_nonneg hl.le) (Nat.le_succ k) x) (up_pos _ _).le (up_pos _ _).le
  have hX := cross_nonneg (K ^ (k + 1)) (psi K θ k) t x
  have hD := abs_nonneg (psi K θ k x - psi K θ k t)
  -- the value after joining the tree `p`
  have h1 : ∀ p : Bool × BinaryTree Unit, cr K θ l n k (put t p) (put x p) ≤
      ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
          up (ex (2 * l) K θ) n (k + 1) p.2) * cr K θ l n k t x +
        (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2) *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) +
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2 ^ 2) *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) := by
    intro p
    have hE0 := exp_pos (-(putDrop (psi K θ k) x p / K ^ (k + 1)))
    have hE1 : exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
        (putDrop_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k) x p) hr.le))
    have hwt := up_psi_put_le (n := n) hp (k + 1) t p
    have hwx := up_psi_put_le (n := n) hp (k + 1) x p
    have hw := mul_le_mul hwt hwx (up_pos _ _).le
      (mul_pos (up_pos (e := ex l K θ) (n := n) (k + 1) t)
        (up_pos (e := ex l K θ) (n := n) (k + 1) p.2)).le
    have hv := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) p.2
    have hvp := hv0 p.2
    have hmp := hm0 p.2
    have hcr := cross_put (K ^ (k + 1)) (psi K θ k) htx p
    change cross (K ^ (k + 1)) (psi K θ k) (put t p) (put x p) =
      exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
        (cross (K ^ (k + 1)) (psi K θ k) t x + |psi K θ k x - psi K θ k t| * mass K θ k p.2) at hcr
    rw [cr, cr, hcr]
    generalize exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) = E at hE0 hE1 ⊢
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at hX ⊢
    generalize |psi K θ k x - psi K θ k t| = D at hD ⊢
    generalize mass K θ k p.2 = M at hmp ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) p.2 = V at hv hvp ⊢
    have hw' : up (ex l K θ) n (k + 1) (put t p) * up (ex l K θ) n (k + 1) (put x p) ≤
        V * (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x) := by
      rw [hv]
      refine hw.trans (le_of_eq ?_)
      ring
    generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hW hw' ⊢
    have hVW : 0 ≤ V * W := mul_nonneg hvp hW.le
    rw [← ENNReal.ofReal_mul (mul_nonneg hE0.le hvp), ← ENNReal.ofReal_mul (mul_nonneg hvp hmp),
      ← ENNReal.ofReal_mul (mul_nonneg hvp (sq_nonneg M)),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hvp hmp) (by positivity)) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 : (E * (X + D * M)) ^ 2 ≤ E * X ^ 2 + (2 * X * D * M + D ^ 2 * M ^ 2) := by
      have g1 : 0 ≤ 2 * X * D * M + D ^ 2 * M ^ 2 := by positivity
      have g2 : E ^ 2 ≤ E := by
        have := mul_le_mul_of_nonneg_left hE1 hE0.le
        linarith [sq E]
      have g3 := mul_le_mul_of_nonneg_right g2 (sq_nonneg X)
      have g4 := mul_le_mul_of_nonneg_right (g2.trans hE1) g1
      have e : (E * (X + D * M)) ^ 2 = E ^ 2 * X ^ 2 +
          E ^ 2 * (2 * X * D * M + D ^ 2 * M ^ 2) := by ring
      rw [e]
      linarith
    have f2 := mul_le_mul_of_nonneg_left hw' (sq_nonneg (E * (X + D * M)))
    have f3 := mul_le_mul_of_nonneg_right f1 hVW
    refine f2.trans (f3.trans (le_of_eq ?_))
    ring
  -- the mean value over `p`
  have h2 : lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x ≤
      (mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
          up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) * cr K θ l n k t x +
        (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) := by
    generalize ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
      |psi K θ k x - psi K θ k t| *
        (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) = P at h1 ⊢
    generalize ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
      (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) = Q at h1 ⊢
    calc lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x
        ≤ mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
            up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p) * cr K θ l n k t x +
          (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2) *
              (ENNReal.ofReal Γ * P) +
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2 ^ 2) *
              (ENNReal.ofReal Γ * Q)) := by
          refine mix_mono fun p => ?_
          have h3 := mul_le_mul' (h1 p) (le_refl (gr K θ l n k κ (put x p)))
          refine h3.trans ?_
          rw [add_mul]
          refine add_le_add (le_of_eq (by ring)) ?_
          refine (mul_le_mul' le_rfl (hgr (put x p))).trans (le_of_eq (by ring))
      _ = (mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
            up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) * cr K θ l n k t x +
          (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s) * (ENNReal.ofReal Γ * P) +
            av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) *
              (ENNReal.ofReal Γ * Q)) := by
          rw [mix_add, mix_add, mix_mul_right, mix_mul_right, mix_mul_right,
            mix_snd fun s => ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s),
            mix_snd fun s => ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)]
          rfl
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' hg1 le_rfl) (mul_le_mul' hg2 le_rfl))
  -- the numbers
  have hgreen := green_eq (K := K) (θ := θ) hv0 k κ x
  have h3 : cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
        gr K θ l n k κ x) t x ≤
      cr K θ l n k t x * gr K θ l n k κ x + (2⁻¹ * cr K θ l n k t x + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x) := by
    have h4 : ENNReal.ofReal κ * (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) ≤
        2⁻¹ * cr K θ l n k t x + ENNReal.ofReal
          (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
            en K θ l n k t x := by
      rw [cr, en, ← sq_abs (psi K θ k x - psi K θ k t)]
      generalize up (ex l K θ) n k t * up (ex l K θ) n k x = W' at hWk ⊢
      generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hW hWk ⊢
      generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at hX ⊢
      generalize |psi K θ k x - psi K θ k t| = D at hD ⊢
      generalize K ^ (k + 1) = r at hr ⊢
      have hW0 := hW.le
      have hW0' := hW0.trans hWk
      rw [inv_two_eq, ← ENNReal.ofReal_mul hΓ, ← ENNReal.ofReal_mul hΓ,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hκ,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g1 := mul_nonneg (sq_nonneg (X - 2 * (κ * (192 * r) * Γ) * D)) hW0
      have g2 := mul_le_mul_of_nonneg_left hWk
        (show 0 ≤ (2 * (κ * (192 * r) * Γ) ^ 2 + κ * (192 / l * r ^ 3) * Γ) * D ^ 2 by positivity)
      linarith
    calc cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
          gr K θ l n k κ x) t x
        ≤ cr K θ l n k t x + ENNReal.ofReal κ * _ := add_le_add le_rfl (mul_le_mul' le_rfl h2)
      _ = cr K θ l n k t x * (1 + ENNReal.ofReal κ * mix fun p =>
            ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
              up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) +
          ENNReal.ofReal κ * (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) := by ring
      _ ≤ _ := add_le_add (le_of_eq (by rw [← hgreen])) h4
  -- half of the square is taken away on both sides
  have hfin : 2⁻¹ * cr K θ l n k t x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) ENNReal.ofReal_ne_top
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc 2⁻¹ * cr K θ l n k t x + (2⁻¹ * cr K θ l n k t x + ENNReal.ofReal κ *
        lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x)
      = (2⁻¹ + 2⁻¹) * cr K θ l n k t x + ENNReal.ofReal κ *
          lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x := by ring
    _ = cr K θ l n k t x + ENNReal.ofReal κ *
          lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x := by
        rw [ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ _ := h3
    _ = _ := by ring

/-- The squared sums `cross` for a rotation at the root. -/
theorem root_cross_le (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    root (cr K θ l n k) ≤
      ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) * loss2 K θ l n k := by
  have hp := hs.params
  have hd := hs.double
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have hdrop := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k
  obtain ⟨-, hg2⟩ := up_two_mass_le hs hk
  have hv0 : ∀ s, 0 ≤ up (ex (2 * l) K θ) n (k + 1) s := fun s => (up_pos _ s).le
  -- the losses with the weights of the later scales
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0∞, (mean fun a => mean fun b => ENNReal.ofReal
      (drop (psi K θ k) a b ^ 2 *
        (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b))) = Λ := ⟨_, rfl⟩
  have hΛ1 : Λ ≤ loss2 K θ l n k := by
    rw [← hΛ]
    refine mean_mono fun a => mean_mono fun b => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (up_anti (ex_nonneg hd.l_pos.le) (Nat.le_succ k) a)
      (up_anti (ex_nonneg hd.l_pos.le) (Nat.le_succ k) b) (hv0 b) (up_pos _ _).le) (sq_nonneg _)
  -- one direction
  have key : ∀ (a b c t x : BinaryTree Unit),
      cross (K ^ (k + 1)) (psi K θ k) t x ≤
        drop (psi K θ k) b c * mass K θ k a + drop (psi K θ k) a b * mass K θ k c →
      up (ex l K θ) n (k + 1) t ≤ up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b *
        up (ex l K θ) n (k + 1) c →
      up (ex l K θ) n (k + 1) x ≤ up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b *
        up (ex l K θ) n (k + 1) c →
      cr K θ l n k t x ≤
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2)) := by
    intro a b c t x h1 h2 h3
    have hX := cross_nonneg (K ^ (k + 1)) (psi K θ k) t x
    have hwt := up_pos (e := ex l K θ) (n := n) (k + 1) t
    have hwx := up_pos (e := ex l K θ) (n := n) (k + 1) x
    have ha := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) a
    have hb := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) b
    have hc := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) c
    have hva := hv0 a
    have hvb := hv0 b
    have hvc := hv0 c
    have hw := mul_le_mul h2 h3 hwx.le (hwt.le.trans h2)
    have hw' : up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x ≤
        up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b *
          up (ex (2 * l) K θ) n (k + 1) c := by
      rw [ha, hb, hc]
      refine hw.trans (le_of_eq ?_)
      ring
    have hmul := mul_pos hwt hwx
    rw [cr]
    generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hw' hmul ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) a = A at hva hw' ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) b = B at hvb hw' ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) c = C at hvc hw' ⊢
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at h1 hX ⊢
    generalize drop (psi K θ k) b c = d₁ at h1 ⊢
    generalize drop (psi K θ k) a b = d₂ at h1 ⊢
    generalize mass K θ k a = M₁ at h1 ⊢
    generalize mass K θ k c = M₂ at h1 ⊢
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 := pow_le_pow_left₀ hX h1 2
    have f2 : (d₁ * M₁ + d₂ * M₂) ^ 2 ≤ 2 * (d₁ * M₁) ^ 2 + 2 * (d₂ * M₂) ^ 2 := by
      linarith [sq_nonneg (d₁ * M₁ - d₂ * M₂)]
    have f3 := mul_le_mul (f1.trans f2) hw' hmul.le (by positivity)
    refine f3.trans (le_of_eq ?_)
    ring
  -- the mean value of the bound
  have hmean : (mean fun a => mean fun b => mean fun c =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) =
      4 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) := by
    have m1 : ∀ a b : BinaryTree Unit, (mean fun c =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) =
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          mean fun c => ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) := by
      intro a b
      rw [mean_add, mean_mul_left, mean_mul_left, mean_mul_left, mean_mul_left]
      rfl
    have m2 : ∀ a : BinaryTree Unit, (mean fun b =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          mean fun c => ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2))) =
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) * Λ) +
        2 * ((mean fun b => ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b))) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) := by
      intro a
      rw [mean_add, mean_mul_left, mean_mul_left, mean_mul_left, mean_mul_right, hΛ]
    rw [mean_congr fun a => (mean_congr fun b => m1 a b).trans (m2 a), mean_add, mean_mul_left,
      mean_mul_right, mean_mul_left, mean_mul_right, hΛ]
    change 2 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) +
      2 * (Λ * av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) = _
    ring
  -- the weights of the two trees
  have w1 : ∀ a b c : BinaryTree Unit, up (ex l K θ) n (k + 1) ((a △ b) △ c) ≤
      up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b * up (ex l K θ) n (k + 1) c :=
    fun a b c => (up_psi_node_le hp (k + 1) (a △ b) c).trans
      (mul_le_mul_of_nonneg_right (up_psi_node_le hp (k + 1) a b) (up_pos _ _).le)
  have w2 : ∀ a b c : BinaryTree Unit, up (ex l K θ) n (k + 1) (a △ (b △ c)) ≤
      up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b * up (ex l K θ) n (k + 1) c :=
    fun a b c => ((up_psi_node_le hp (k + 1) a (b △ c)).trans
      (mul_le_mul_of_nonneg_left (up_psi_node_le hp (k + 1) b c) (up_pos _ _).le)).trans
        (mul_assoc _ _ _).ge
  calc root (cr K θ l n k)
      ≤ (mean fun a => mean fun b => mean fun c =>
          2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
            ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
          2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) +
        mean fun a => mean fun b => mean fun c =>
          2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
            ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
          2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2)) := by
        rw [← mean_add]
        refine mean_mono fun a => ?_
        rw [← mean_add]
        refine mean_mono fun b => ?_
        rw [← mean_add]
        exact mean_mono fun c => add_le_add
          (key a b c _ _ (cross_rot hr hdrop a b c) (w1 a b c) (w2 a b c))
          (key a b c _ _ (cross_rot_symm hr hdrop a b c) (w2 a b c) (w1 a b c))
    _ = 8 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) := by
        rw [hmean]
        ring
    _ ≤ 8 * (ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * loss2 K θ l n k) :=
        mul_le_mul' le_rfl (mul_le_mul' hg2 hΛ1)
    _ = _ := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

/-- **The sum of all squared `cross`.** -/
theorem run_cross_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ Γ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal Γ) (L : ℕ) :
    run L (ENNReal.ofReal κ) (cr K θ l n k) ≤
      ENNReal.ofReal (16 * Γ * (192 / l * (K ^ (k + 1)) ^ 3)) * loss2 K θ l n k +
        ENNReal.ofReal (4 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
          2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ)) *
            run L (ENNReal.ofReal κ) (en K θ l n k) := by
  have hl := hs.params.l_pos
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have h1 := run_telescope (κ := ENNReal.ofReal κ) (A := fun t x => 2⁻¹ * cr K θ l n k t x)
    (H := fun t x => cr K θ l n k t x * gr K θ l n k κ x)
    (C := fun t x => ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x) (cross_lift_le hs hk hκ hΓ hgr) L
  rw [run_mul, run_mul] at h1
  have h2 : root (fun t x => cr K θ l n k t x * gr K θ l n k κ x) ≤
      ENNReal.ofReal Γ * (ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
        loss2 K θ l n k) := by
    calc root (fun t x => cr K θ l n k t x * gr K θ l n k κ x)
        ≤ root (fun t x => ENNReal.ofReal Γ * cr K θ l n k t x) := root_le fun t x _ =>
          (mul_comm _ _).le.trans (mul_le_mul' (hgr x) le_rfl)
      _ = ENNReal.ofReal Γ * root (cr K θ l n k) := root_mul _ _
      _ ≤ _ := mul_le_mul' le_rfl (root_cross_le hs hk)
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  calc run L (ENNReal.ofReal κ) (cr K θ l n k)
      = 2 * (2⁻¹ * run L (ENNReal.ofReal κ) (cr K θ l n k)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (ENNReal.ofReal Γ * (ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
          loss2 K θ l n k) + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          run L (ENNReal.ofReal κ) (en K θ l n k)) :=
        mul_le_mul' le_rfl (h1.trans (add_le_add h2 le_rfl))
    _ = ENNReal.ofReal 2 * ENNReal.ofReal Γ * ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
          loss2 K θ l n k + ENNReal.ofReal 2 * ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          run L (ENNReal.ofReal κ) (en K θ l n k) := by
        rw [e2]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul two_pos.le,
          show 2 * Γ * (8 * (192 / l * (K ^ (k + 1)) ^ 3)) =
            16 * Γ * (192 / l * (K ^ (k + 1)) ^ 3) by ring,
          show 2 * (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
              κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) =
            4 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
              2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) by ring]

end Cross

section Rates

variable {K θ l : ℝ} {n : ℕ}

/-- The growth rates that are allowed at the scale `k`. -/
noncomputable def kap (K : ℝ) (k : ℕ) : ℝ := 1 + K⁻¹ ^ k / 64

theorem inv_pow_bounds (hK : 38400 ≤ K) (k : ℕ) :
    0 < K⁻¹ ^ k ∧ K⁻¹ ^ k ≤ 1 ∧ 38400 * K⁻¹ ^ (k + 1) ≤ K⁻¹ ^ k := by
  have hK0 : 0 < K := by linarith
  have h1 : 0 < K⁻¹ ^ k := pow_pos (inv_pos.2 hK0) k
  have h2 : K⁻¹ ≤ 1 / 38400 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hK
  refine ⟨h1, pow_le_one₀ (inv_pos.2 hK0).le (h2.trans (by norm_num)), ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h2 h1.le
  rw [pow_succ]
  linarith

theorem kap_first {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    (1 + q / 64) * exp (-(q / 16)) ≤ 1 - q / 64 := by
  have h2 := exp_neg_add_le (x := q / 16) (by positivity)
  rw [show (q / 16) ^ 2 / 2 = q ^ 2 / 512 by ring] at h2
  have h3 : exp (-(q / 16)) ≤ 1 - q / 16 + q ^ 2 / 512 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + q / 64 by positivity)
  have h5 : q ^ 2 ≤ q := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    linarith [sq q]
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h1) h0.le
  have e : (1 + q / 64) * (1 - q / 16 + q ^ 2 / 512) =
      1 - 3 / 64 * q + q ^ 2 / 1024 + q * q ^ 2 / 32768 := by ring
  rw [e] at h4
  linarith

theorem kap_third {p q : ℝ} (h0 : 0 < q) (h1 : p ≤ 1) (hpq : 38400 * q ≤ p) :
    (1 + q / 64) ^ 2 / (1 + p / 64) ≤ 1 - p / 256 := by
  have hp0 : 0 < p := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h5 : q ^ 2 ≤ q := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith) h0.le
    linarith [sq q]
  have h6 : p ^ 2 ≤ p := by
    have := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith [sq p]
  have e1 : (1 + q / 64) ^ 2 = 1 + q / 32 + q ^ 2 / 4096 := by ring
  have e2 : (1 - p / 256) * (1 + p / 64) = 1 + 3 / 256 * p - p ^ 2 / 16384 := by ring
  rw [e1, e2]
  linarith

theorem gr_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c)
    (hκc : κ * exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 - c) (s : BinaryTree Unit) :
    gr K θ l n k κ s ≤ ENNReal.ofReal (2 / c) := by
  have hK := hs.params.K_large
  have hq2 := (inv_pow_bounds hK (k + 1)).2.2
  refine green_le hs.params (one_le_up_psi hs.double (k + 1))
    ((up_two_le hs (h := k + 1) hk).trans (ENNReal.ofReal_le_ofReal ?_)) hκ hc hκc s
  have hq3 : 0 ≤ K⁻¹ ^ (k + 1 + 1) := (inv_pow_bounds hK (k + 1 + 1)).1.le
  have h1 := mul_le_mul_of_nonneg_right (show 384 * l ≤ 384 by linarith [hs.l_small]) hq3
  linarith

/-- The sum of all squared `cross` in the units of the scale. -/
theorem cross_scale (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ g C : ℝ} (hκ : 0 ≤ κ)
    (hκ2 : κ ≤ 2) (hκk : κ ≤ kap K k) (hg : 0 ≤ g)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal (g * K ^ (k + 1)))
    (hC : 3072 * (g / l) + 589824 * g ^ 2 ≤ C) (L : ℕ) :
    run L (ENNReal.ofReal κ) (cr K θ l n k) ≤ ENNReal.ofReal (C * (K ^ (k + 1)) ^ 4) *
      (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hl := hs.params.l_pos
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have h1 := run_cross_le hs hk hκ (mul_nonneg hg hr.le) hgr L
  have hgl : 0 ≤ g / l := div_nonneg hg hl.le
  have hA : 16 * (g * K ^ (k + 1)) * (192 / l * (K ^ (k + 1)) ^ 3) ≤ C * (K ^ (k + 1)) ^ 4 := by
    have e : 16 * (g * K ^ (k + 1)) * (192 / l * (K ^ (k + 1)) ^ 3) =
        3072 * (g / l) * (K ^ (k + 1)) ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg g]) (pow_pos hr 4).le
  have hB : 4 * (κ * (192 * K ^ (k + 1)) * (g * K ^ (k + 1))) ^ 2 +
      2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * (g * K ^ (k + 1))) ≤ C * (K ^ (k + 1)) ^ 4 := by
    have e : 4 * (κ * (192 * K ^ (k + 1)) * (g * K ^ (k + 1))) ^ 2 +
        2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * (g * K ^ (k + 1))) =
        (147456 * (κ ^ 2 * g ^ 2) + 384 * (κ * (g / l))) * (K ^ (k + 1)) ^ 4 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos hr 4).le
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hκ2 2) (sq_nonneg g)
    have h3 := mul_le_mul_of_nonneg_right hκ2 hgl
    linarith
  refine (h1.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hB)
      (run_le_run (ENNReal.ofReal_le_ofReal hκk) L _)))).trans (le_of_eq ?_)
  ring

theorem one_le_kap (hK : 38400 ≤ K) (k : ℕ) : 1 ≤ kap K k := by
  rw [kap]
  linarith [(inv_pow_bounds hK k).1]

theorem kap_le_two (hK : 38400 ≤ K) (k : ℕ) : kap K k ≤ 2 := by
  rw [kap]
  linarith [(inv_pow_bounds hK k).2.1]

theorem kap_succ_le (hK : 38400 ≤ K) (k : ℕ) : kap K (k + 1) ≤ kap K k := by
  rw [kap, kap]
  linarith [(inv_pow_bounds hK (k + 1)).1, (inv_pow_bounds hK k).2.2]

theorem cr_first (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1))) (cr K θ l n k) ≤
      ENNReal.ofReal (100000000 / l * (K ^ (k + 1)) ^ 4) *
        (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hK := hs.params.K_large
  have hl := hs.params.l_pos
  have hκ := one_le_kap hK (k + 1)
  obtain ⟨h0, h1, -⟩ := inv_pow_bounds hK (k + 1)
  refine cross_scale hs hk (zero_le_one.trans hκ) (kap_le_two hK (k + 1)) (kap_succ_le hK k)
    (g := 128) (by norm_num) (fun s => ?_) ?_ L
  · have h2 := gr_le hs hk (zero_le_one.trans hκ) (div_pos h0 (by norm_num)) (kap_first h0 h1) s
    have e : 2 / (K⁻¹ ^ (k + 1) / 64) = 128 * K ^ (k + 1) := by
      rw [inv_pow, show 2 / ((K ^ (k + 1))⁻¹ / 64) = 128 * ((K ^ (k + 1))⁻¹)⁻¹ by ring, inv_inv]
    rwa [e] at h2
  · have h2 : 128 ≤ 1 / l := by
      rw [le_div_iff₀ hl]
      linarith [hs.l_small]
    have e1 : 3072 * (128 / l) = 393216 * (1 / l) := by ring
    have e2 : 100000000 / l = 100000000 * (1 / l) := by ring
    rw [e1, e2]
    linarith

theorem cr_third (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1) ^ 2 / kap K k)) (cr K θ l n k) ≤
      ENNReal.ofReal (10000000 / (l * K) * (K ^ (k + 1)) ^ 4) *
        (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hK := hs.params.K_large
  have hK0 : 0 < K := by linarith
  have hl := hs.params.l_pos
  have hκ := one_le_kap hK k
  have hκ0 : 0 ≤ kap K (k + 1) ^ 2 / kap K k := div_nonneg (sq_nonneg _) (by linarith)
  have h0 := (inv_pow_bounds hK (k + 1)).1
  obtain ⟨h3, h1, h2⟩ := inv_pow_bounds hK k
  have h4 : kap K (k + 1) ^ 2 / kap K k ≤ 1 - K⁻¹ ^ k / 256 := kap_third h0 h1 h2
  refine cross_scale hs hk hκ0 (by linarith) (by linarith) (g := 512 / K) (by positivity)
    (fun s => ?_) ?_ L
  · have h5 : exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg h0.le (by norm_num)))
    have h6 := mul_le_mul_of_nonneg_left h5 hκ0
    have h7 := gr_le hs hk hκ0 (div_pos h3 (show (0 : ℝ) < 256 by norm_num)) (by linarith) s
    have e : 2 / (K⁻¹ ^ k / 256) = 512 / K * K ^ (k + 1) := by
      have e1 : 512 / K * K ^ (k + 1) = 512 * K ^ k * (K⁻¹ * K) := by
        rw [pow_succ]
        ring
      rw [e1, inv_mul_cancel₀ hK0.ne', inv_pow,
        show 2 / ((K ^ k)⁻¹ / 256) = 512 * ((K ^ k)⁻¹)⁻¹ by ring, inv_inv, mul_one]
    rwa [e] at h7
  · have h5 : 128 ≤ 1 / l := by
      rw [le_div_iff₀ hl]
      linarith [hs.l_small]
    have h6 : 1 / K ≤ 1 / 38400 := one_div_le_one_div_of_le (by norm_num) hK
    have h7 : 0 ≤ 1 / K := by positivity
    have h8 := mul_le_mul_of_nonneg_right h6 h7
    have h9 := mul_le_mul_of_nonneg_right h5 h7
    have e1 : 3072 * (512 / K / l) = 1572864 * (1 / l * (1 / K)) := by ring
    have e2 : 589824 * (512 / K) ^ 2 = 154618822656 * (1 / K * (1 / K)) := by ring
    have e3 : 10000000 / (l * K) = 10000000 * (1 / l * (1 / K)) := by ring
    rw [e1, e2, e3]
    linarith

end Rates

section Step

variable {K θ l : ℝ} {n : ℕ}

theorem run_two_cross_le {T : ℝ} (hT : 0 ≤ T) {k : ℕ} {F : Pairs}
    (hF : ∀ t x, F t x ≤
      ENNReal.ofReal T * cr K θ l n k t x + ENNReal.ofReal T * cr K θ l n k x t)
    (κ : ℝ≥0∞) (L : ℕ) : run L κ F ≤ ENNReal.ofReal (2 * T) * run L κ (cr K θ l n k) := by
  have h1 : run L κ (fun t x => ENNReal.ofReal T * cr K θ l n k x t) =
      ENNReal.ofReal T * run L κ (cr K θ l n k) := by
    rw [← run_swap (cr K θ l n k)]
    exact run_mul _ (fun t x => cr K θ l n k x t) L
  have h2 : run L κ (fun t x => ENNReal.ofReal T * cr K θ l n k t x) =
      ENNReal.ofReal T * run L κ (cr K θ l n k) := run_mul _ (cr K θ l n k) L
  calc run L κ F
      ≤ run L κ (fun t x =>
          ENNReal.ofReal T * cr K θ l n k t x + ENNReal.ofReal T * cr K θ l n k x t) :=
        run_le (fun t x _ => hF t x) L
    _ = ENNReal.ofReal T * run L κ (cr K θ l n k) + ENNReal.ofReal T * run L κ (cr K θ l n k) := by
        rw [run_add (fun t x => ENNReal.ofReal T * cr K θ l n k t x)
          (fun t x => ENNReal.ofReal T * cr K θ l n k x t), h1, h2]
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hT hT, two_mul]

/-- The numbers in the part of the step that comes from `cross`. -/
theorem numbers_cross {p : ℝ} (hs : Small K θ l) (hp : p ≤ 100 * θ ^ 2) :
    p * (400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K))) ≤ θ / 1000 := by
  have hl := hs.params.l_pos
  have hθ := hs.θ_pos
  have hK0 : 0 < K := by linarith [hs.params.K_large]
  have h1 : θ * (1 / l) ≤ 1 / 64000000000000 := by
    rw [mul_one_div, div_le_iff₀ hl]
    linarith [hs.θ_small]
  have h2 : 1 / (l * K) ≤ 1 / 256000000000000 :=
    one_div_le_one_div_of_le (by norm_num) hs.K_big
  have h3 := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ 400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K)) by positivity)
  have e : 100 * θ ^ 2 * (400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K))) =
      40000000000 * (θ * (θ * (1 / l))) + 32000000000 * (θ * (θ * θ⁻¹) * (1 / (l * K))) := by ring
  rw [e, mul_inv_cancel₀ hθ.ne', mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hθ.le
  have h5 := mul_le_mul_of_nonneg_left h2 hθ.le
  linarith

/-- **The step to the next scale.** -/
theorem energy_step (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n (k + 1)) ≤
      ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2) *
          run L (ENNReal.ofReal (kap K k)) (en K θ l n k) +
        ENNReal.ofReal (θ / 1000) *
          (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hp := hs.params
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have hθ := hs.θ_pos
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  have hκ1 := one_le_kap hK (k + 1)
  have hκ2 := one_le_kap hK k
  -- the factor in front of `cross`
  obtain ⟨T, hT⟩ : ∃ T, θ / (nor K θ k * K ^ (k + 1)) = T := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [← hT]
    exact div_nonneg hθ.le (mul_nonneg (nor_nonneg k) hr.le)
  have hT2 : T ^ 2 * (K ^ (k + 1)) ^ 4 ≤ 100 * θ ^ 2 := by
    have hN := mul_le_mul_of_nonneg_right (level hp k).lower hr.le
    have hN0 : 0 < nor K θ k * K ^ (k + 1) := lt_of_lt_of_le (by positivity) hN
    have h1 : T * (nor K θ k * K ^ (k + 1)) = θ := by
      rw [← hT, div_mul_cancel₀ _ hN0.ne']
    have h2 := mul_le_mul_of_nonneg_left hN hT0
    rw [h1] at h2
    have h3 : T * (K ^ (k + 1)) ^ 2 ≤ 10 * θ := by
      have e : T * (1 / 10 * K ^ (k + 1) * K ^ (k + 1)) = T * (K ^ (k + 1)) ^ 2 / 10 := by ring
      rw [e] at h2
      linarith
    have h4 := pow_le_pow_left₀ (mul_nonneg hT0 (sq_nonneg _)) h3 2
    have e1 : (T * (K ^ (k + 1)) ^ 2) ^ 2 = T ^ 2 * (K ^ (k + 1)) ^ 4 := by ring
    have e2 : (10 * θ) ^ 2 = 100 * θ ^ 2 := by ring
    rwa [e1, e2] at h4
  -- the two parts of the change
  obtain ⟨W, hW⟩ : ∃ W : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, W t x =
      up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x := ⟨_, fun _ _ => rfl⟩
  have hW0 : ∀ t x, 0 ≤ W t x := fun t x => by
    rw [hW]
    exact (mul_pos (up_pos _ _) (up_pos _ _)).le
  obtain ⟨E, hE⟩ : ∃ E : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, E t x =
      exp (l * (mass K θ k t + mass K θ k x) / (K ^ (k + 1)) ^ 2 / 2) := ⟨_, fun _ _ => rfl⟩
  have hE0 : ∀ t x, 0 ≤ E t x := fun t x => by
    rw [hE]
    exact (exp_pos _).le
  have hWE : ∀ t x, W t x * E t x ^ 2 = up (ex l K θ) n k t * up (ex l K θ) n k x := by
    intro t x
    have h1 : E t x ^ 2 = exp (ex l K θ k t) * exp (ex l K θ k x) := by
      rw [hE, sq, ← exp_add, ← exp_add, ex, ex]
      congr 1
      ring
    rw [hW, h1, up_eq hk t, up_eq hk x]
    ring
  obtain ⟨a, ha⟩ : ∃ a : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, a t x =
      (1 - θ) * |psi K θ k x - psi K θ k t| * (√(W t x) * E t x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, b t x =
      T * (cross (K ^ (k + 1)) (psi K θ k) t x + cross (K ^ (k + 1)) (psi K θ k) x t) *
        √(W t x) := ⟨_, fun _ _ => rfl⟩
  have hF : ∀ t x, t.numNodes = x.numNodes →
      en K θ l n (k + 1) t x ≤ ENNReal.ofReal ((a t x + b t x) ^ 2) := by
    intro t x htx
    have h1 := abs_next_sub_le (ψ := psi K θ k) hp.θ_nonneg hp.θ_le (nor_nonneg (K := K) (θ := θ) k)
      hr htx
    change |psi K θ (k + 1) x - psi K θ (k + 1) t| ≤ |psi K θ k x - psi K θ k t| *
      (1 - θ + θ / (nor K θ k * K ^ (k + 1)) * (mass K θ k t + mass K θ k x)) +
        θ / (nor K θ k * K ^ (k + 1)) *
          (cross (K ^ (k + 1)) (psi K θ k) t x + cross (K ^ (k + 1)) (psi K θ k) x t) at h1
    have h2 := mul_le_mul_of_nonneg_left
      (factor_le hs k (add_pos (mass_pos (K := K) (θ := θ) k t)
        (mass_pos (K := K) (θ := θ) k x)).le)
      (abs_nonneg (psi K θ k x - psi K θ k t))
    rw [← hE] at h2
    rw [hT] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add h2 le_rfl))
      (Real.sqrt_nonneg (W t x))
    have h4 : |psi K θ (k + 1) x - psi K θ (k + 1) t| * √(W t x) ≤ a t x + b t x := by
      refine h3.trans (le_of_eq ?_)
      rw [ha, hb]
      ring
    have h5 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h4 2
    rw [mul_pow, sq_abs, Real.sq_sqrt (hW0 t x), hW] at h5
    exact ENNReal.ofReal_le_ofReal h5
  have ha2 : ∀ t x, ENNReal.ofReal (a t x ^ 2) =
      ENNReal.ofReal ((1 - θ) ^ 2) * en K θ l n k t x := by
    intro t x
    rw [en, ← ENNReal.ofReal_mul (sq_nonneg _), ← hWE, ha]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hW0 t x)]
    ring
  have hb2 : ∀ t x, ENNReal.ofReal (b t x ^ 2) ≤
      ENNReal.ofReal (2 * T ^ 2) * cr K θ l n k t x +
        ENNReal.ofReal (2 * T ^ 2) * cr K θ l n k x t := by
    intro t x
    have hT3 : 0 ≤ 2 * T ^ 2 := by positivity
    rw [cr, cr, ← hW, ← hW, ← ENNReal.ofReal_mul hT3, ← ENNReal.ofReal_mul hT3,
      ← ENNReal.ofReal_add (mul_nonneg hT3 (mul_nonneg (sq_nonneg _) (hW0 t x)))
        (mul_nonneg hT3 (mul_nonneg (sq_nonneg _) (hW0 x t))), hb]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : W x t = W t x := by rw [hW, hW, mul_comm]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hW0 t x), e]
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X
    generalize cross (K ^ (k + 1)) (psi K θ k) x t = Y
    have h1 := mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg (X - Y))) (hW0 t x)
    linarith
  -- the sums
  have hκ0 : 0 < kap K k := by linarith
  have hκ3 : 0 < kap K (k + 1) ^ 2 / kap K k := div_pos (pow_pos (by linarith) 2) hκ0
  have h1 := run_sq_add (κ₁ := kap K (k + 1)) (κ₂ := kap K k)
    (κ₃ := kap K (k + 1) ^ 2 / kap K k) (η := θ / 8) (by linarith) hκ0 hκ3
    (by positivity) (mul_div_cancel₀ _ hκ0.ne').symm hF L
  have hA : ∀ κ : ℝ≥0∞, run L κ (fun t x => ENNReal.ofReal (a t x ^ 2)) =
      ENNReal.ofReal ((1 - θ) ^ 2) * run L κ (en K θ l n k) := by
    intro κ
    rw [← run_mul]
    exact congrArg (run L κ) (funext fun t => funext fun x => ha2 t x)
  have hB : ∀ κ : ℝ≥0∞, run L κ (fun t x => ENNReal.ofReal (b t x ^ 2)) ≤
      ENNReal.ofReal (2 * (2 * T ^ 2)) * run L κ (cr K θ l n k) := fun κ =>
    run_two_cross_le (by positivity) hb2 κ L
  rw [hA, hA] at h1
  have h2 : run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n k) ≤
      run L (ENNReal.ofReal (kap K k)) (en K θ l n k) :=
    run_le_run (ENNReal.ofReal_le_ofReal (kap_succ_le hK k)) L _
  have h3 := (hB _).trans (mul_le_mul' (le_refl (ENNReal.ofReal (2 * (2 * T ^ 2))))
    (cr_first hs hk L))
  have h4 := (hB _).trans (mul_le_mul' (le_refl (ENNReal.ofReal (2 * (2 * T ^ 2))))
    (cr_third hs hk L))
  refine h1.trans ?_
  generalize run L (ENNReal.ofReal (kap K k)) (en K θ l n k) = D at h2 h3 h4 ⊢
  generalize loss2 K θ l n k = M at h3 h4 ⊢
  refine add_le_add ?_ ?_
  · refine (add_le_add (mul_le_mul' le_rfl h2) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (show 0 ≤ 1 + θ / 8 by positivity),
      ENNReal.ofReal_add zero_le_one (show 0 ≤ θ / 8 by positivity), ENNReal.ofReal_one]
    ring
  · refine (add_le_add h3 (mul_le_mul' le_rfl h4)).trans ?_
    have hx : 0 ≤ 2 * (2 * T ^ 2) := by positivity
    have hη : 0 ≤ (θ / 8)⁻¹ := by positivity
    have hy : 0 ≤ 100000000 / l * (K ^ (k + 1)) ^ 4 := by positivity
    have hz : 0 ≤ 10000000 / (l * K) * (K ^ (k + 1)) ^ 4 := by positivity
    calc ENNReal.ofReal (2 * (2 * T ^ 2)) *
          (ENNReal.ofReal (100000000 / l * (K ^ (k + 1)) ^ 4) * (D + M)) +
        ENNReal.ofReal (θ / 8)⁻¹ * (ENNReal.ofReal (2 * (2 * T ^ 2)) *
          (ENNReal.ofReal (10000000 / (l * K) * (K ^ (k + 1)) ^ 4) * (D + M)))
        = ENNReal.ofReal (2 * (2 * T ^ 2) * (100000000 / l * (K ^ (k + 1)) ^ 4) +
            (θ / 8)⁻¹ * (2 * (2 * T ^ 2) * (10000000 / (l * K) * (K ^ (k + 1)) ^ 4))) *
              (D + M) := by
          rw [ENNReal.ofReal_add (mul_nonneg hx hy) (mul_nonneg hη (mul_nonneg hx hz)),
            ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hη, ENNReal.ofReal_mul hx]
          ring
      _ ≤ ENNReal.ofReal (θ / 1000) * (D + M) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          refine le_trans (le_of_eq ?_) (numbers_cross hs hT2)
          ring

/-- **The energy at all scales.** -/
theorem energy_le (hs : Small K θ l) (L : ℕ) : ∀ k, k ≤ n →
    run L (ENNReal.ofReal (kap K k)) (en K θ l n k) ≤ ENNReal.ofReal (4 * (1 - θ) ^ k) := by
  have hθ := hs.θ_pos
  have hθ1 := hs.θ_half
  have h1θ : 0 ≤ 1 - θ := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : ∀ t x, en K θ l n 0 t x = 0 := by
      intro t x
      rw [en, psi_zero, psi_zero, sub_self, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
    have h2 : run L (ENNReal.ofReal (kap K 0)) (en K θ l n 0) ≤
        run L (ENNReal.ofReal (kap K 0)) (fun t x => 0 * en K θ l n 0 t x) :=
      run_le (fun t x _ => (h1 t x).le.trans zero_le) L
    rw [run_mul 0 (en K θ l n 0) L, zero_mul] at h2
    exact h2.trans zero_le
  | succ k ih =>
    intro hk
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := loss2_le hs k (Nat.le_of_succ_le hk)
    have hx : 0 ≤ (1 - θ) ^ k := pow_nonneg h1θ k
    have hx1 : (1 - θ) ^ k ≤ 1 := pow_le_one₀ h1θ (by linarith)
    have h3 : (1 + θ / 8) * (1 - θ) ^ 2 + θ / 1000 * 2 ≤ 1 - θ := by
      have h4 : (1 + θ / 8) * (1 - θ) ≤ 1 - 7 / 8 * θ := by linarith [sq_nonneg θ]
      have h5 := mul_le_mul_of_nonneg_right h4 h1θ
      have h6 := mul_le_mul_of_nonneg_left hθ1 hθ.le
      have e : (1 + θ / 8) * (1 - θ) ^ 2 = (1 + θ / 8) * (1 - θ) * (1 - θ) := by ring
      rw [e]
      linarith
    rw [show (1 - θ) ^ (k + 1) = (1 - θ) ^ k * (1 - θ) from pow_succ _ _]
    generalize (1 - θ) ^ k = y at hx hx1 h1 h2 ⊢
    calc run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n (k + 1))
        ≤ ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2) * ENNReal.ofReal (4 * y) +
            ENNReal.ofReal (θ / 1000) * (ENNReal.ofReal (4 * y) + ENNReal.ofReal (4 * y ^ 2)) :=
          (energy_step hs (Nat.lt_of_succ_le hk) L).trans (add_le_add (mul_le_mul' le_rfl h1)
            (mul_le_mul' le_rfl (add_le_add h1 h2)))
      _ = ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2 * (4 * y) +
            θ / 1000 * (4 * y + 4 * y ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (4 * (y * (1 - θ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 := mul_le_mul_of_nonneg_left hx1 hx
          have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ θ / 1000 * 4 by positivity)
          have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * y by positivity)
          linarith

/-- **The energy of `psi` over all rotations of a random tree.** -/
theorem rotations_le (hs : Small K θ l) (n L : ℕ) :
    (meanTo L fun t => ∑ x ∈ nb t, ENNReal.ofReal ((psi K θ n x - psi K θ n t) ^ 2)) ≤
      ENNReal.ofReal ((1 - θ) ^ n) := by
  have hK := hs.params.K_large
  have h1 := energy_le (n := n) hs L n le_rfl
  have h2 : run L 1 (fun t x => ENNReal.ofReal ((psi K θ n x - psi K θ n t) ^ 2)) ≤
      run L (ENNReal.ofReal (kap K n)) (en K θ l n n) := by
    refine (run_le (fun t x _ => le_of_eq ?_) L).trans
      (run_le_run (ENNReal.one_le_ofReal.2 (one_le_kap hK n)) L _)
    rw [en, up_top, up_top, mul_one, mul_one]
  refine (meanTo_nb_le L _).trans ((mul_le_mul' le_rfl (h2.trans h1)).trans (le_of_eq ?_))
  rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **The squared losses of `psi`.** -/
theorem losses_le (hs : Small K θ l) (n : ℕ) :
    (mean fun a => mean fun b => ENNReal.ofReal (drop (psi K θ n) a b ^ 2)) ≤
      ENNReal.ofReal (4 * ((1 - θ) ^ n) ^ 2) := by
  refine le_trans (le_of_eq ?_) (loss2_le (n := n) hs n le_rfl)
  rw [loss2]
  exact mean_congr fun a => mean_congr fun b => by rw [up_top, up_top, mul_one, mul_one]

end Step

end SlowWalksOnTriangulations.Power

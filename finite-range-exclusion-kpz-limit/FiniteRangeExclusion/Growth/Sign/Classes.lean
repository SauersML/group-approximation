/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Statement
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Uniform resampling in finite classes: covariances, positivity, adjoint

For a partition of a distributive lattice into finite classes closed under minimum and maximum, the
covariance of two increasing functions in a class is not negative (`cov_nonneg`; Fortuin, Kasteleyn and
Ginibre 1971, here from the four functions theorem of Ahlswede and Daykin).  For weights that are
constant on the classes, the mean over the class does not change sums (`tsum_avg`), the move is its own
adjoint (`dual_move`), and `∑ F * move G` is minus the sum of the covariances (`hasSum_mul_move`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped FinsetFamily

namespace FiniteRangeExclusion.Growth.Sign

variable {X : Type*}

/-- Bounded times summable is summable. -/
theorem summable_bdd_mul {ν g f : X → ℝ} (hg : Bdd g) (hf : Summable fun h => ν h * f h) :
    Summable fun h => ν h * (g h * f h) := by
  obtain ⟨M, hM⟩ := hg
  refine Summable.of_norm_bounded (hf.abs.mul_left M) fun h => ?_
  rw [Real.norm_eq_abs, mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)

namespace Classes

section Basic

variable [Lattice X] (W : Classes X)

theorem card_pos (h : X) : (0 : ℝ) < (W.cls h).card :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨h, W.self_mem h⟩)

theorem mem_comm {h g : X} : g ∈ W.cls h ↔ h ∈ W.cls g :=
  ⟨fun hg => by rw [W.eq_of_mem h g hg]; exact W.self_mem h,
    fun hh => by rw [W.eq_of_mem g h hh]; exact W.self_mem g⟩

theorem avg_congr {h g : X} (hg : g ∈ W.cls h) (F : X → ℝ) : W.avg F g = W.avg F h := by
  unfold avg
  rw [W.eq_of_mem h g hg]

theorem avg_sub (F G : X → ℝ) (h : X) :
    W.avg (fun g => F g - G g) h = W.avg F h - W.avg G h := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul_avg (F G : X → ℝ) (h : X) :
    W.avg (fun g => F g * W.avg G g) h = W.avg F h * W.avg G h := by
  have e : ∑ g ∈ W.cls h, F g * W.avg G g = (∑ g ∈ W.cls h, F g) * W.avg G h := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [W.avg_congr hg]
  calc W.avg (fun g => F g * W.avg G g) h
      = (∑ g ∈ W.cls h, F g * W.avg G g) / (W.cls h).card := rfl
    _ = (∑ g ∈ W.cls h, F g) / (W.cls h).card * W.avg G h := by rw [e, div_mul_eq_mul_div]
    _ = W.avg F h * W.avg G h := rfl

theorem avg_weight {ν : X → ℝ} (hν : W.Fits ν) (F : X → ℝ) (h : X) :
    W.avg (fun g => ν g * F g) h = ν h * W.avg F h := by
  have e : ∑ g ∈ W.cls h, ν g * F g = ν h * ∑ g ∈ W.cls h, F g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hν h g hg]
  calc W.avg (fun g => ν g * F g) h = (∑ g ∈ W.cls h, ν g * F g) / (W.cls h).card := rfl
    _ = ν h * ((∑ g ∈ W.cls h, F g) / (W.cls h).card) := by rw [e, mul_div_assoc]
    _ = ν h * W.avg F h := rfl

theorem abs_avg_le (F : X → ℝ) (h : X) : |W.avg F h| ≤ W.avg (fun g => |F g|) h := by
  have hc := W.card_pos h
  calc |W.avg F h| = |∑ g ∈ W.cls h, F g| / (W.cls h).card := by
        unfold avg
        rw [abs_div, abs_of_pos hc]
    _ ≤ (∑ g ∈ W.cls h, |F g|) / (W.cls h).card :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le

theorem abs_avg_le_of_le {F : X → ℝ} {M : ℝ} (hF : ∀ h, |F h| ≤ M) (h : X) : |W.avg F h| ≤ M := by
  have hc := W.card_pos h
  have e : ∑ g ∈ W.cls h, |F g| ≤ M * (W.cls h).card :=
    calc ∑ g ∈ W.cls h, |F g| ≤ ∑ _g ∈ W.cls h, M := Finset.sum_le_sum fun g _ => hF g
      _ = M * (W.cls h).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact (W.abs_avg_le F h).trans ((div_le_iff₀ hc).2 e)

theorem bdd_avg {g : X → ℝ} (hg : Bdd g) : Bdd (W.avg g) := by
  obtain ⟨M, hM⟩ := hg
  exact ⟨M, W.abs_avg_le_of_le hM⟩

theorem move_apply (G : X → ℝ) (h : X) : W.move G h = W.avg G h - G h := rfl

/-- The mean over the class does not change sums. -/
theorem hasSum_avg {f : X → ℝ} (hf : Summable f) : HasSum (W.avg f) (∑' h, f h) := by
  classical
  let κ : X × X → ℝ := fun p => if p.2 ∈ W.cls p.1 then f p.1 / (W.cls p.1).card else 0
  have hin : ∀ g h, h ∈ W.cls g → κ (g, h) = f g / (W.cls g).card := fun g h hh => if_pos hh
  have hout : ∀ g h, h ∉ W.cls g → κ (g, h) = 0 := fun g h hh => if_neg hh
  have hrow : ∀ g, ∑ h ∈ W.cls g, κ (g, h) = f g := by
    intro g
    have hc := (W.card_pos g).ne'
    rw [Finset.sum_congr rfl (hin g), Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hrow' : ∀ g, ∑ h ∈ W.cls g, |κ (g, h)| = |f g| := by
    intro g
    have hc := (W.card_pos g).ne'
    have e : ∀ h ∈ W.cls g, |κ (g, h)| = |f g| / (W.cls g).card := by
      intro h hh
      rw [hin g h hh, abs_div, abs_of_pos (W.card_pos g)]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hsum : ∀ g, HasSum (fun h => κ (g, h)) (f g) := by
    intro g
    rw [← hrow g]
    exact hasSum_sum_of_ne_finset_zero fun h hh => hout g h hh
  have hsum' : ∀ g, HasSum (fun h => |κ (g, h)|) |f g| := by
    intro g
    rw [← hrow' g]
    exact hasSum_sum_of_ne_finset_zero fun h hh => by rw [hout g h hh, abs_zero]
  have hs : Summable κ := by
    have hn : ∀ p, 0 ≤ |κ p| := fun p => abs_nonneg _
    have h2 : Summable fun g => ∑' h, |κ (g, h)| := by
      have e : (fun g => ∑' h, |κ (g, h)|) = fun g => |f g| := funext fun g => (hsum' g).tsum_eq
      rw [e]
      exact hf.abs
    exact summable_abs_iff.1 ((summable_prod_of_nonneg (f := fun p => |κ p|) hn).2
      ⟨fun g => (hsum' g).summable, h2⟩)
  have h1 : HasSum f (∑' p, κ p) := hs.hasSum.prod_fiberwise hsum
  have hsw : HasSum (κ ∘ Equiv.prodComm X X) (∑' p, κ p) :=
    (Equiv.prodComm X X).hasSum_iff.2 hs.hasSum
  have h2 : HasSum (W.avg f) (∑' p, κ p) := by
    refine hsw.prod_fiberwise fun h => ?_
    have h4 : ∑ g ∈ W.cls h, κ (g, h) = W.avg f h := by
      unfold avg
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [hin g h (W.mem_comm.1 hg), W.eq_of_mem h g hg]
    have h3 : HasSum (fun g => κ (g, h)) (∑ g ∈ W.cls h, κ (g, h)) :=
      hasSum_sum_of_ne_finset_zero fun g hg => hout g h fun hc => hg (W.mem_comm.1 hc)
    rw [h4] at h3
    exact h3
  rw [h1.tsum_eq]
  exact h2

theorem summable_avg {f : X → ℝ} (hf : Summable f) : Summable (W.avg f) :=
  (W.hasSum_avg hf).summable

theorem tsum_avg {f : X → ℝ} (hf : Summable f) : ∑' h, W.avg f h = ∑' h, f h :=
  (W.hasSum_avg hf).tsum_eq

variable {ν : X → ℝ}

theorem summable_weight_avg (hν : W.Fits ν) {f : X → ℝ} (hf : Summable fun h => ν h * f h) :
    Summable fun h => ν h * W.avg f h := by
  have e : (fun h => ν h * W.avg f h) = W.avg fun g => ν g * f g :=
    funext fun h => (W.avg_weight hν f h).symm
  rw [e]
  exact W.summable_avg hf

/-- `∑ F * move G` is minus the sum of the covariances. -/
theorem hasSum_mul_move (hν : W.Fits ν) {F G : X → ℝ} (hF : Bdd F)
    (hG : Summable fun h => ν h * W.move G h) :
    HasSum (fun h => ν h * W.cov F G h) (-∑' h, ν h * (F h * W.move G h)) := by
  have h1 := (W.hasSum_avg (summable_bdd_mul hF hG)).neg
  have e : (fun h => ν h * W.cov F G h) =
      fun h => -W.avg (fun g => ν g * (F g * W.move G g)) h := by
    funext h
    have e1 : (fun g => F g * W.move G g) = fun g => F g * W.avg G g - F g * G g :=
      funext fun g => by rw [W.move_apply, mul_sub]
    rw [W.avg_weight hν (fun g => F g * W.move G g) h, e1, W.avg_sub, W.avg_mul_avg]
    unfold cov
    ring
  rw [e]
  exact h1

/-- The move is its own adjoint. -/
theorem dual_move (hν : W.Fits ν) : Dual ν W.move W.move where
  sum := by
    refine ⟨2, fun f hf => ?_⟩
    have ha := W.summable_weight_avg hν hf
    have hs : Summable fun h => ν h * W.move f h := by
      have e : (fun h => ν h * W.move f h) = fun h => ν h * W.avg f h - ν h * f h :=
        funext fun h => by rw [W.move_apply, mul_sub]
      rw [e]
      exact ha.sub hf
    refine ⟨hs, ?_⟩
    have hav := W.hasSum_avg hf.abs
    calc ∑' h, |ν h * W.move f h|
        ≤ ∑' h, (W.avg (fun g => |ν g * f g|) h + |ν h * f h|) := by
          refine hs.abs.tsum_le_tsum (fun h => ?_) (hav.summable.add hf.abs)
          rw [W.move_apply, mul_sub, ← W.avg_weight hν f h, sub_eq_add_neg]
          refine (abs_add_le _ _).trans (add_le_add (W.abs_avg_le _ h) ?_)
          rw [abs_neg]
      _ = 2 * ∑' h, |ν h * f h| := by
          rw [hav.summable.tsum_add hf.abs, hav.tsum_eq]
          ring
  bdd := by
    refine ⟨2, fun g M hM h => ?_⟩
    have h1 := abs_le.1 (W.abs_avg_le_of_le hM h)
    have h2 := abs_le.1 (hM h)
    rw [W.move_apply]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  pairing := by
    intro f g hf hg
    have ha := W.summable_weight_avg hν hf
    have h1 : ∑' h, ν h * (g h * W.avg f h) = ∑' h, ν h * (W.avg g h * W.avg f h) := by
      rw [← W.tsum_avg (summable_bdd_mul hg ha)]
      refine tsum_congr fun h => ?_
      rw [W.avg_weight hν (fun x => g x * W.avg f x) h, W.avg_mul_avg]
    have h2 : ∑' h, ν h * (W.avg g h * f h) = ∑' h, ν h * (W.avg g h * W.avg f h) := by
      rw [← W.tsum_avg (summable_bdd_mul (W.bdd_avg hg) hf)]
      refine tsum_congr fun h => ?_
      have e : (fun x => W.avg g x * f x) = fun x => f x * W.avg g x :=
        funext fun x => mul_comm _ _
      rw [W.avg_weight hν (fun x => W.avg g x * f x) h, e, W.avg_mul_avg, mul_comm (W.avg f h)]
    calc ∑' h, ν h * (g h * W.move f h)
        = ∑' h, (ν h * (g h * W.avg f h) - ν h * (g h * f h)) :=
          tsum_congr fun h => by rw [W.move_apply]; ring
      _ = ∑' h, ν h * (g h * W.avg f h) - ∑' h, ν h * (g h * f h) :=
          (summable_bdd_mul hg ha).tsum_sub (summable_bdd_mul hg hf)
      _ = ∑' h, ν h * (W.avg g h * f h) - ∑' h, ν h * (g h * f h) := by rw [h1, h2]
      _ = ∑' h, (ν h * (W.avg g h * f h) - ν h * (g h * f h)) :=
          ((summable_bdd_mul (W.bdd_avg hg) hf).tsum_sub (summable_bdd_mul hg hf)).symm
      _ = ∑' h, ν h * (W.move g h * f h) :=
          tsum_congr fun h => by rw [W.move_apply]; ring

end Basic

/-- **The inequality of Fortuin, Kasteleyn and Ginibre** in a class. -/
theorem cov_nonneg [DistribLattice X] (W : Classes X) {F G : X → ℝ} (hF : Monotone F)
    (hG : Monotone G) (h : X) : 0 ≤ W.cov F G h := by
  classical
  have hne : (W.cls h).Nonempty := ⟨h, W.self_mem h⟩
  obtain ⟨x, -, hx⟩ := (W.cls h).exists_min_image F hne
  obtain ⟨y, -, hy⟩ := (W.cls h).exists_min_image G hne
  let F₁ : X → ℝ := fun g => max (F g - F x) 0
  let G₁ : X → ℝ := fun g => max (G g - G y) 0
  have hF0 : ∀ g, 0 ≤ F₁ g := fun g => le_max_right _ _
  have hG0 : ∀ g, 0 ≤ G₁ g := fun g => le_max_right _ _
  have hFm : Monotone F₁ := fun u v huv => max_le_max (sub_le_sub_right (hF huv) _) le_rfl
  have hGm : Monotone G₁ := fun u v huv => max_le_max (sub_le_sub_right (hG huv) _) le_rfl
  have hF1 : ∀ g ∈ W.cls h, F₁ g = F g - F x := fun g hg => max_eq_left (sub_nonneg.2 (hx g hg))
  have hG1 : ∀ g ∈ W.cls h, G₁ g = G g - G y := fun g hg => max_eq_left (sub_nonneg.2 (hy g hg))
  have hmul : ∀ u v, F₁ u * G₁ v ≤ 1 * (F₁ (u ⊔ v) * G₁ (u ⊔ v)) := by
    intro u v
    rw [one_mul]
    exact mul_le_mul (hFm le_sup_left) (hGm le_sup_right) (hG0 v) (hF0 (u ⊔ v))
  have key := four_functions_theorem F₁ G₁ (fun _ => 1) (fun g => F₁ g * G₁ g) hF0 hG0
    (fun _ => zero_le_one) (fun g => mul_nonneg (hF0 g) (hG0 g)) hmul (W.cls h) (W.cls h)
  have hinf : W.cls h ⊼ W.cls h ⊆ W.cls h :=
    Finset.infs_subset_iff.2 fun u hu v hv => W.inf_mem h u v hu hv
  have hsup : W.cls h ⊻ W.cls h ⊆ W.cls h :=
    Finset.sups_subset_iff.2 fun u hu v hv => W.sup_mem h u v hu hv
  have k1 : ∑ _g ∈ W.cls h ⊼ W.cls h, (1 : ℝ) ≤ (W.cls h).card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.2 (Finset.card_le_card hinf)
  have k2 : ∑ g ∈ W.cls h ⊻ W.cls h, F₁ g * G₁ g ≤ ∑ g ∈ W.cls h, F₁ g * G₁ g :=
    Finset.sum_le_sum_of_subset_of_nonneg hsup fun g _ _ => mul_nonneg (hF0 g) (hG0 g)
  have k3 : 0 ≤ ∑ g ∈ W.cls h ⊻ W.cls h, F₁ g * G₁ g :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hF0 g) (hG0 g)
  have hle : (∑ g ∈ W.cls h, F₁ g) * ∑ g ∈ W.cls h, G₁ g ≤
      (W.cls h).card * ∑ g ∈ W.cls h, F₁ g * G₁ g :=
    key.trans (mul_le_mul k1 k2 k3 (Nat.cast_nonneg _))
  have eF : ∑ g ∈ W.cls h, F₁ g = ∑ g ∈ W.cls h, F g - (W.cls h).card * F x := by
    rw [Finset.sum_congr rfl hF1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have eG : ∑ g ∈ W.cls h, G₁ g = ∑ g ∈ W.cls h, G g - (W.cls h).card * G y := by
    rw [Finset.sum_congr rfl hG1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have eFG : ∑ g ∈ W.cls h, F₁ g * G₁ g = ∑ g ∈ W.cls h, F g * G g -
      G y * ∑ g ∈ W.cls h, F g - F x * ∑ g ∈ W.cls h, G g + (W.cls h).card * (F x * G y) := by
    have e : ∀ g ∈ W.cls h, F₁ g * G₁ g = F g * G g - G y * F g - F x * G g + F x * G y := by
      intro g hg
      rw [hF1 g hg, hG1 g hg]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [eF, eG, eFG] at hle
  have hc := W.card_pos h
  have hle' : (∑ g ∈ W.cls h, F g) * ∑ g ∈ W.cls h, G g ≤
      (W.cls h).card * ∑ g ∈ W.cls h, F g * G g := by
    linarith [hle]
  have hdiv : W.avg F h * W.avg G h ≤ W.avg (fun g => F g * G g) h := by
    calc W.avg F h * W.avg G h
        = ((∑ g ∈ W.cls h, F g) * ∑ g ∈ W.cls h, G g) / ((W.cls h).card * (W.cls h).card) :=
          div_mul_div_comm _ _ _ _
      _ ≤ ((W.cls h).card * ∑ g ∈ W.cls h, F g * G g) / ((W.cls h).card * (W.cls h).card) :=
          div_le_div_of_nonneg_right hle' (mul_pos hc hc).le
      _ = W.avg (fun g => F g * G g) h := mul_div_mul_left _ _ hc.ne'
  exact sub_nonneg.2 hdiv

end Classes

end FiniteRangeExclusion.Growth.Sign

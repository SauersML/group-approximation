/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Defs
public import EverySpectralRadius.Second
public import Mathlib

/-!
# From walks with rational weights to sets of generators

`uni s` is the walk whose steps are the members of the list `s`, all with the same probability. The
upper limit in the definition of `spectralRadius s` is the radius of this walk
(`isRad_spectralRadius`).

A symmetric walk `K` with rational weights on `H` is the image of a walk on `H × V`, where `V` is a
finite product of groups of order three, whose steps form a symmetric set without repetition and
without `1`. Since `V` is finite, both walks have the same radius. The steps generate a subgroup,
and this gives `exists_finset_card`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace EverySpectralRadius

/-! ### Changing the names of the steps -/

section Names

variable {G H : Type*} [Group G] [Group H]

theorem prob_eq_of_T {L K : Law G} (h : ∀ f x, L.T f x = K.T f x) (n : ℕ) : L.prob n = K.prob n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [L.prob_succ, K.prob_succ, ih]
    exact funext fun x => h _ x

theorem prob_eq_of_equiv {L K : Law G} (e : L.ι ≃ K.ι) (hw : ∀ i, K.w (e i) = L.w i)
    (hg : ∀ i, K.g (e i) = L.g i) (n : ℕ) : L.prob n = K.prob n := by
  refine prob_eq_of_T (fun f x => ?_) n
  have h1 : K.T f x = ∑ i, K.w (e i) * f ((K.g (e i))⁻¹ * x) :=
    (Equiv.sum_comp e fun j => K.w j * f ((K.g j)⁻¹ * x)).symm
  rw [h1]
  exact sum_congr rfl fun i _ => by rw [hw, hg]

theorem prob_map_injective (L : Law G) {φ : G →* H} (hφ : Function.Injective φ) (n : ℕ) :
    (L.map φ).prob n 1 = L.prob n 1 := by
  have h1 : (L.map (MonoidHom.id G)).prob n = L.prob n := prob_eq_of_T (fun _ _ => rfl) n
  rw [← h1, Law.prob_map, Law.prob_map]
  congr 1
  funext y
  exact dirac_congr (map_eq_one_iff φ hφ)

/-- The first coordinate of a walk on a product with a finite group. -/
theorem prob_fst [Fintype H] (W : Law (G × H)) (n : ℕ) (x : G) :
    (W.map (MonoidHom.fst G H)).prob n x = ∑ v, W.prob n (x, v) := by
  induction n generalizing x with
  | zero =>
    rw [Law.prob_zero, Law.prob_zero, Finset.sum_eq_single 1]
    · exact dirac_congr ⟨fun h => by rw [h]; rfl, fun h => congrArg Prod.fst h⟩
    · intro v _ hv
      exact dirac_of_ne fun h => hv (congrArg Prod.snd h)
    · intro h; exact absurd (mem_univ _) h
  | succ n ih =>
    rw [Law.prob_succ, Law.prob_succ]
    calc (W.map (MonoidHom.fst G H)).T ((W.map (MonoidHom.fst G H)).prob n) x
        = ∑ s, W.w s * ∑ v, W.prob n ((W.g s).1⁻¹ * x, v) := sum_congr rfl fun s _ => by
          rw [← ih]; rfl
      _ = ∑ s, W.w s * ∑ v, W.prob n ((W.g s).1⁻¹ * x, (W.g s).2⁻¹ * v) :=
          sum_congr rfl fun s _ => by
            rw [← Equiv.sum_comp (Equiv.mulLeft (W.g s).2⁻¹)
              fun v => W.prob n ((W.g s).1⁻¹ * x, v)]
            rfl
      _ = ∑ v, ∑ s, W.w s * W.prob n ((W.g s).1⁻¹ * x, (W.g s).2⁻¹ * v) := by
          rw [sum_comm]
          exact sum_congr rfl fun s _ => mul_sum _ _ _

/-- A symmetric walk on `G × H`, where `H` is finite, has the same radius as its first
coordinate. -/
theorem isRad_of_fst [Fintype H] {W : Law (G × H)} {K : Law G} (hK : K.Symm) (hW : W.Symm)
    (h : ∀ n, (W.map (MonoidHom.fst G H)).prob n 1 = K.prob n 1) {r : ℝ} (hr : IsRad K r) :
    IsRad W r := by
  have h1 : ∀ n, K.prob n 1 = ∑ v, W.prob n (1, v) := fun n => by rw [← h, prob_fst]
  refine ⟨hr.nonneg, fun n => ?_, fun q hq hb => hr.le q hq ?_⟩
  · have h2 : W.prob n (1, 1) ≤ ∑ v, W.prob n (1, v) :=
      single_le_sum (f := fun v => W.prob n (1, v)) (fun v _ => W.prob_nonneg n _) (mem_univ 1)
    rw [← h1] at h2
    exact h2.trans (hr.bdd n)
  · refine bdd_of_le_mul hK (C := Fintype.card H) hq fun n => ?_
    rw [h1]
    calc ∑ v, W.prob (2 * n) (1, v) ≤ ∑ _v : H, q ^ (2 * n) :=
          sum_le_sum fun v _ => (prob_even_le hW n _).trans (hb (2 * n))
      _ = Fintype.card H * q ^ (2 * n) := by rw [sum_const, card_univ, nsmul_eq_mul]

end Names

/-! ### The spectral radius as the radius of a walk -/

section Limsup

variable {G : Type*} [Group G]

/-- The radius is the upper limit of the roots. -/
theorem IsRad.limsup_eq {L : Law G} (hL : L.Symm) {r : ℝ} (hr : IsRad L r) :
    limsup (fun n : ℕ => L.prob n 1 ^ (1 / (n : ℝ))) atTop = r := by
  have hn0 : ∀ n : ℕ, 0 ≤ L.prob n 1 ^ (1 / (n : ℝ)) := fun n =>
    Real.rpow_nonneg (L.prob_nonneg n 1) _
  have hle : ∀ᶠ n : ℕ in atTop, L.prob n 1 ^ (1 / (n : ℝ)) ≤ r := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    calc L.prob n 1 ^ (1 / (n : ℝ)) ≤ (r ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (L.prob_nonneg n 1) (hr.bdd n) (by positivity)
      _ = r := by rw [one_div]; exact Real.pow_rpow_inv_natCast hr.nonneg hn.ne'
  have hco : IsCoboundedUnder (· ≤ ·) atTop fun n : ℕ => L.prob n 1 ^ (1 / (n : ℝ)) :=
    isCoboundedUnder_le_of_le atTop hn0
  have hbo : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => L.prob n 1 ^ (1 / (n : ℝ)) :=
    isBoundedUnder_of_eventually_le hle
  refine le_antisymm (limsup_le_of_le hco hle) ?_
  by_contra! h1
  obtain ⟨l, hl⟩ : ∃ l, l = Filter.limsup (fun n : ℕ => L.prob n 1 ^ (1 / (n : ℝ))) atTop :=
    ⟨_, rfl⟩
  rw [← hl] at h1
  have hl0 : 0 ≤ l := by
    rw [hl]
    exact le_limsup_of_frequently_le (Eventually.of_forall hn0).frequently hbo
  obtain ⟨q, hq⟩ : ∃ q, q = (l + r) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  have hr1 : r ≤ 1 := hr.le 1 zero_le_one (bdd_one L)
  have hq1 : q ≤ 1 := by linarith
  have hlq : Filter.limsup (fun n : ℕ => L.prob n 1 ^ (1 / (n : ℝ))) atTop < q := by
    rw [← hl]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlq hbo)
  have h2 : ∀ n, L.prob n 1 ≤ q⁻¹ ^ (N + 1) * q ^ n := by
    intro n
    have hinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).2 hq1
    rcases le_or_gt (N + 1) n with h3 | h3
    · have hn : n ≠ 0 := by omega
      have h4 : L.prob n 1 ≤ q ^ n := by
        have h5 := pow_le_pow_left₀ (hn0 n) (hN n (by omega)).le n
        rwa [one_div, Real.rpow_inv_natCast_pow (L.prob_nonneg n 1) hn] at h5
      exact h4.trans (le_mul_of_one_le_left (pow_nonneg hq0.le n) (one_le_pow₀ hinv))
    · refine (L.prob_le_one n 1).trans ?_
      calc (1 : ℝ) = q⁻¹ ^ (N + 1) * q ^ (N + 1) := by
            rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
        _ ≤ q⁻¹ ^ (N + 1) * q ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 h3.le)
              (pow_nonneg (zero_le_one.trans hinv) _)
  have h3 := hr.le q hq0.le (bdd_of_le_mul hL hq0.le fun n => h2 (2 * n))
  linarith

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- All members of the list with the same probability. -/
noncomputable def uni (s : ι → G) : Law G where
  ι := ι
  w _ := 1 / Fintype.card ι
  g := s
  w_pos _ := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  w_sum := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem uni_symm {s : ι → G} (h : ∃ τ : Equiv.Perm ι, ∀ i, s (τ i) = (s i)⁻¹) : (uni s).Symm := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ, fun i => ⟨rfl, hτ i⟩⟩

theorem sum_words (s : ι → G) (n : ℕ) (x : G) :
    ∑ w : Fin n → ι, dirac ((List.ofFn fun j => s (w j)).prod⁻¹ * x) =
      (Fintype.card ι : ℝ) ^ n * (uni s).prob n x := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul, Law.prob_zero, Fintype.sum_unique]
    rw [List.ofFn_zero, List.prod_nil, inv_one, one_mul]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => ι), Fintype.sum_prod_type, Law.prob_succ]
    have h1 : (uni s).T ((uni s).prob n) x =
        ∑ i : ι, 1 / (Fintype.card ι : ℝ) * (uni s).prob n ((s i)⁻¹ * x) := rfl
    rw [h1, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∀ w : Fin n → ι, (List.ofFn fun j => s (Fin.consEquiv (fun _ => ι) (i, w) j)).prod =
        s i * (List.ofFn fun j => s (w j)).prod := by
      intro w
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    calc ∑ w : Fin n → ι,
          dirac ((List.ofFn fun j => s (Fin.consEquiv (fun _ => ι) (i, w) j)).prod⁻¹ * x)
        = ∑ w : Fin n → ι, dirac ((List.ofFn fun j => s (w j)).prod⁻¹ * ((s i)⁻¹ * x)) :=
          sum_congr rfl fun w _ => by rw [h2, mul_inv_rev, mul_assoc]
      _ = (Fintype.card ι : ℝ) ^ n * (uni s).prob n ((s i)⁻¹ * x) := ih _
      _ = (Fintype.card ι : ℝ) ^ (n + 1) *
            (1 / (Fintype.card ι : ℝ) * (uni s).prob n ((s i)⁻¹ * x)) := by
          rw [pow_succ, mul_assoc, ← mul_assoc (Fintype.card ι : ℝ) (1 / _), mul_one_div_cancel hc,
            one_mul]

theorem cogrowth_eq (s : ι → G) (n : ℕ) :
    (cogrowth s n : ℝ) = (Fintype.card ι : ℝ) ^ n * (uni s).prob n 1 := by
  classical
  rw [← sum_words, cogrowth, natCast_card_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_one]
  by_cases h : (List.ofFn fun j => s (w j)).prod = 1
  · rw [ite_eq_left h, h, inv_one, dirac_one]
  · rw [ite_eq_right h, dirac_of_ne fun h1 => h (inv_eq_one.1 h1)]

theorem spectralRadius_eq_limsup (s : ι → G) : spectralRadius s =
    limsup (fun n : ℕ => (uni s).prob n 1 ^ (1 / (n : ℝ))) atTop := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [cogrowth_eq, Real.mul_rpow (pow_nonneg hc.le n) ((uni s).prob_nonneg n 1), one_div (n : ℝ),
    Real.pow_rpow_inv_natCast hc.le hn.ne', ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]

/-- **The spectral radius is the radius of the walk.** The walk may live on another group. -/
theorem spectralRadius_eq {P : Type*} [Group P] {s : ι → G} {L : Law P} (hL : L.Symm)
    (h : ∀ n, (uni s).prob n 1 = L.prob n 1) {r : ℝ} (hr : IsRad L r) : spectralRadius s = r := by
  rw [spectralRadius_eq_limsup, ← hr.limsup_eq hL]
  exact limsup_congr (Eventually.of_forall fun n => by rw [h])

theorem spectralRadius_mem {s : ι → G} (h : ∃ τ : Equiv.Perm ι, ∀ i, s (τ i) = (s i)⁻¹) :
    spectralRadius s ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨r, hr1, hr⟩ := exists_isRad (uni s)
  rw [spectralRadius_eq (uni_symm h) (fun _ => rfl) hr]
  refine ⟨hr.nonneg.lt_of_ne fun h0 => ?_, hr1⟩
  have hc : (0 : ℝ) < 1 / Fintype.card ι := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have h1 : ∀ i : ι, 1 / (Fintype.card ι : ℝ) ≤ (uni s).prob 1 (s i) := by
    intro i
    have h2 : (uni s).prob 1 (s i) = ∑ j : ι, 1 / (Fintype.card ι : ℝ) * dirac ((s j)⁻¹ * s i) := rfl
    rw [h2]
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun j : ι => 1 / (Fintype.card ι : ℝ) * dirac ((s j)⁻¹ * s i))
      (fun j _ => mul_nonneg hc.le (dirac_nonneg _)) (mem_univ i))
    show _ = 1 / (Fintype.card ι : ℝ) * dirac ((s i)⁻¹ * s i)
    rw [inv_mul_cancel, dirac_one, mul_one]
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h3 : 1 / (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) ≤ (uni s).prob 2 1 := by
    have h4 : (uni s).prob 2 1 =
        ∑ j : ι, 1 / (Fintype.card ι : ℝ) * (uni s).prob 1 ((s j)⁻¹ * 1) := rfl
    rw [h4]
    refine le_trans ?_ (single_le_sum
      (f := fun j : ι => 1 / (Fintype.card ι : ℝ) * (uni s).prob 1 ((s j)⁻¹ * 1))
      (fun j _ => mul_nonneg hc.le ((uni s).prob_nonneg 1 _)) (mem_univ i))
    show _ ≤ 1 / (Fintype.card ι : ℝ) * (uni s).prob 1 ((s i)⁻¹ * 1)
    rw [mul_one, ← hτ]
    exact mul_le_mul_of_nonneg_left (h1 (τ i)) hc.le
  have h5 := hr.bdd 2
  rw [← h0, zero_pow two_ne_zero] at h5
  linarith [mul_pos hc hc]

end Limsup

/-! ### The set of generators -/

/-- Rational weights have a common denominator. -/
theorem exists_denominator {H : Type*} [Group H] {K : Law H} (hq : Ratl K) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : K.ι → ℕ, ∀ s, K.w s = m s / N := by
  choose q hq using hq
  refine ⟨∏ s, (q s).den, prod_pos fun s _ => (q s).den_pos, ?_⟩
  have h1 : ∀ s, ∃ m : ℕ, K.w s = m / ((∏ s, (q s).den : ℕ) : ℝ) := by
    intro s
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun s => (q s).den) (mem_univ s)
    have hpos : (0 : ℝ) < q s := by rw [← hq]; exact K.w_pos s
    have hnum : 0 ≤ (q s).num := (Rat.num_pos.2 (Rat.cast_pos.1 hpos)).le
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum
    have hc0 : (c : ℝ) ≠ 0 := by
      intro h2
      have h3 : 0 < ∏ s, (q s).den := prod_pos fun s _ => (q s).den_pos
      rw [hc, Nat.cast_eq_zero.1 h2, mul_zero] at h3
      exact lt_irrefl 0 h3
    refine ⟨a * c, ?_⟩
    rw [hc, hq, Rat.cast_def, ha]
    push_cast
    rw [mul_div_mul_right _ _ hc0]
  choose m hm using h1
  exact ⟨m, hm⟩

section Construction

variable {H : Type} [Group H] (K : Law H) (m : K.ι → ℕ)

/-- The names of the steps of `K`, repeated according to their weights. -/
abbrev Rep := Σ s : K.ι, Fin (m s)

/-- The finite group that makes the steps different. -/
abbrev Tag := Rep K m → Multiplicative (ZMod 3)

open Classical in
/-- The step of `K` with a mark. -/
noncomputable def mark (c : Rep K m) : H × Tag K m :=
  (K.g c.1, Pi.mulSingle c (Multiplicative.ofAdd 1))

/-- The marked steps and their inverses. -/
noncomputable def marks (p : Rep K m × Bool) : H × Tag K m :=
  cond p.2 (mark K m p.1) (mark K m p.1)⁻¹

variable {K m}

theorem mark_same (c : Rep K m) : (mark K m c).2 c = Multiplicative.ofAdd 1 := by
  classical
  exact Pi.mulSingle_eq_same _ _

theorem mark_ne {c d : Rep K m} (h : d ≠ c) : (mark K m c).2 d = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne h _

theorem marks_apply (c d : Rep K m) (b : Bool) : (marks K m (c, b)).2 d =
    cond b ((mark K m c).2 d) ((mark K m c).2 d)⁻¹ := by
  cases b <;> rfl

theorem marks_same_ne (c : Rep K m) (b : Bool) : (marks K m (c, b)).2 c ≠ 1 := by
  rw [marks_apply, mark_same]
  cases b <;> decide

theorem marks_injective : Function.Injective (marks K m) := by
  rintro ⟨c, b⟩ ⟨d, b'⟩ h
  have h1 : (marks K m (c, b)).2 c = (marks K m (d, b')).2 c := by rw [h]
  have h2 : c = d := by
    by_contra h3
    have h4 : (marks K m (d, b')).2 c = 1 := by
      rw [marks_apply, mark_ne h3]
      cases b' <;> simp
    exact marks_same_ne c b (h1.trans h4)
  subst h2
  rw [marks_apply, marks_apply, mark_same] at h1
  have h3 : b = b' := by
    revert h1
    cases b <;> cases b' <;> decide
  rw [h3]

theorem marks_ne_one (p : Rep K m × Bool) : marks K m p ≠ 1 := by
  obtain ⟨c, b⟩ := p
  intro h
  refine marks_same_ne c b ?_
  rw [h]; rfl

theorem marks_not (c : Rep K m) (b : Bool) : marks K m (c, !b) = (marks K m (c, b))⁻¹ := by
  cases b
  · exact (inv_inv _).symm
  · rfl

/-- The number of marked steps. -/
theorem card_marks {N : ℕ} (hN : 0 < N) (hm : ∀ s, K.w s = m s / N) :
    Fintype.card (Rep K m × Bool) = 2 * N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : ∑ s, m s = N := by
    have h2 := K.w_sum
    simp only [hm] at h2
    rw [← sum_div, div_eq_one_iff_eq hN0.ne'] at h2
    exact_mod_cast h2
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
  simp only [Fintype.card_fin]
  rw [h1, mul_comm]

/-- Without the marks we get back the walk `K`. -/
theorem marks_fst (hK : K.Symm) {N : ℕ} (hN : 0 < N) (hm : ∀ s, K.w s = m s / N)
    [Nonempty (Rep K m × Bool)] (n : ℕ) :
    ((uni (marks K m)).map (MonoidHom.fst H (Tag K m))).prob n = K.prob n := by
  have hcard : (Fintype.card (Rep K m × Bool) : ℝ) = 2 * N := by
    rw [card_marks hN hm, Nat.cast_mul, Nat.cast_ofNat]
  refine prob_eq_of_T (fun f x => ?_) n
  have h3 : ((uni (marks K m)).map (MonoidHom.fst H (Tag K m))).T f x =
      ∑ p : Rep K m × Bool, 1 / (Fintype.card (Rep K m × Bool) : ℝ) *
        f ((marks K m p).1⁻¹ * x) := rfl
  have h4 : ∀ F : K.ι → ℝ, ∑ c : Rep K m, 1 / (2 * N : ℝ) * F c.1 = 1 / 2 * ∑ s, K.w s * F s := by
    intro F
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h9 : ∑ y : Fin (m s), 1 / (2 * N : ℝ) * F (⟨s, y⟩ : Rep K m).1 =
        ∑ _y : Fin (m s), 1 / (2 * N : ℝ) * F s := rfl
    rw [h9, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    ring
  have h5 : ∑ s, K.w s * f (K.g s * x) = K.T f x := by
    obtain ⟨e, he⟩ := hK
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun s _ => ?_
    rw [(he s).1, (he s).2]
  rw [h3, hcard, Fintype.sum_prod_type_right, Fintype.sum_bool]
  have h6 : ∑ c : Rep K m, 1 / (2 * N : ℝ) * f ((marks K m (c, true)).1⁻¹ * x) =
      1 / 2 * K.T f x := h4 fun s => f ((K.g s)⁻¹ * x)
  have h7 : ∑ c : Rep K m, 1 / (2 * N : ℝ) * f ((marks K m (c, false)).1⁻¹ * x) =
      1 / 2 * K.T f x := by
    rw [← h5, ← h4 fun s => f (K.g s * x)]
    refine sum_congr rfl fun c _ => ?_
    have h8 : (marks K m (c, false)).1⁻¹ = K.g c.1 := inv_inv _
    rw [h8]
  rw [h6, h7]
  ring

end Construction

section Closure

variable {P : Type} [Group P] {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → P}

/-- A finite set in a group `G` and a list in a larger group `P` with the same members have the same
radius. -/
theorem spectralRadius_finset {G : Type} [Group G] {φ : G →* P} (hφ : Function.Injective φ)
    {S : Finset G} (e : ι ≃ S) (he : ∀ i, φ (e i) = x i) (hs : (uni x).Symm) {r : ℝ}
    (hr : IsRad (uni x) r) : spectralRadius (fun y : S => (y : G)) = r := by
  have hne : Nonempty S := Nonempty.map e inferInstance
  refine spectralRadius_eq hs (fun n => ?_) hr
  have h1 := prob_eq_of_equiv (L := uni x) (K := (uni fun y : S => (y : G)).map φ) e
    (fun _ => by
      show 1 / (Fintype.card S : ℝ) = 1 / (Fintype.card ι : ℝ)
      rw [Fintype.card_congr e]) he n
  rw [h1, prob_map_injective _ hφ]

/-- A symmetric list without repetition and without `1` is a set of generators of a group. -/
theorem exists_finset_of_injective (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hτ : ∃ τ : Equiv.Perm ι, ∀ i, x (τ i) = (x i)⁻¹) {r : ℝ} (hr : IsRad (uni x) r) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ y ∈ S, y⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        S.card = Fintype.card ι ∧ spectralRadius (fun y : S => (y : G)) = r := by
  classical
  have hmem : ∀ i, x i ∈ Subgroup.closure (Set.range x) := fun i =>
    Subgroup.subset_closure ⟨i, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ι → Subgroup.closure (Set.range x), ∀ i, (g i : P) = x i :=
    ⟨fun i => ⟨x i, hmem i⟩, fun _ => rfl⟩
  have hginj : Function.Injective g := fun i j h => hx (by rw [← hg, ← hg, h])
  have hS : ∀ y, y ∈ univ.image g ↔ ∃ i, g i = y := fun y => by
    rw [mem_image]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ i, h⟩⟩
  refine ⟨Subgroup.closure (Set.range x), inferInstance, univ.image g, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := (hS _).1 h
    exact h1 i (by rw [← hg, hi]; rfl)
  · intro y hy
    obtain ⟨i, rfl⟩ := (hS _).1 hy
    obtain ⟨τ, hτ⟩ := hτ
    refine (hS _).2 ⟨τ i, Subtype.ext ?_⟩
    rw [hg, hτ, ← hg]
    rfl
  · have h2 : ((univ.image g : Finset (Subgroup.closure (Set.range x))) :
        Set (Subgroup.closure (Set.range x))) =
        ((↑) : Subgroup.closure (Set.range x) → P) ⁻¹' Set.range x := by
      ext y
      rw [mem_coe, hS, Set.mem_preimage]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hg, hi]⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext (by rw [hg, hi])⟩⟩
    rw [h2]
    exact Subgroup.closure_closure_coe_preimage
  · rw [card_image_of_injective _ hginj, card_univ]
  · obtain ⟨e, he⟩ : ∃ e : ι ≃ (univ.image g : Finset (Subgroup.closure (Set.range x))),
        ∀ i, ((e i : (univ.image g : Finset (Subgroup.closure (Set.range x)))) :
          Subgroup.closure (Set.range x)) = g i :=
      ⟨Equiv.ofBijective (fun i => ⟨g i, (hS _).2 ⟨i, rfl⟩⟩)
        ⟨fun i j h => hginj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨i, hi⟩ := (hS _).1 hy
          exact ⟨i, Subtype.ext hi⟩⟩, fun _ => rfl⟩
    exact spectralRadius_finset (Subgroup.subtype_injective (Subgroup.closure (Set.range x))) e
      (fun i => by rw [he]; exact hg i) (uni_symm hτ) hr

end Closure

/-- **From a symmetric walk with rational weights to a finite set of generators.** If `N` is a common
denominator of the weights, then the set has `2 * N` elements. -/
theorem exists_finset_card {H : Type} [Group H] {K : Law H} (hK : K.Symm) {N : ℕ} (hN : 0 < N)
    {m : K.ι → ℕ} (hm : ∀ s, K.w s = m s / N) {r : ℝ} (hr : IsRad K r) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        S.card = 2 * N ∧ spectralRadius (fun x : S => (x : G)) = r := by
  classical
  have hne : Nonempty (Rep K m × Bool) := by
    rw [← Fintype.card_pos_iff, card_marks hN hm]
    exact Nat.mul_pos two_pos hN
  have hτ : ∃ τ : Equiv.Perm (Rep K m × Bool), ∀ p, marks K m (τ p) = (marks K m p)⁻¹ :=
    ⟨Equiv.prodCongr (Equiv.refl _) ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩,
      fun p => marks_not p.1 p.2⟩
  obtain ⟨G, hG, S, h1, h2, h3, h4, h5⟩ := exists_finset_of_injective marks_injective marks_ne_one hτ
    (isRad_of_fst hK (uni_symm hτ) (fun n => by rw [marks_fst hK hN hm]) hr)
  exact ⟨G, hG, S, h1, h2, h3, h4.trans (card_marks hN hm), h5⟩

end EverySpectralRadius

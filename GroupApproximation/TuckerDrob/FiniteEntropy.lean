import Mathlib

/-!
# Entropy of labels that depend on finitely many independent seeds

Independent seeds `t i`, `i : ι`, take values in a finite set `Q` with law `w`. A label is a
function `X` of all seeds. The seeds are revealed one after the other, and `α g v` is the drop of
the entropy of the label `X v` at the moment when the seed `g` is revealed. The result is
`exists_alpha`:

* the drops of `X v` add up to its entropy;
* the drop is `0` if `X v` does not depend on the seed `g`;
* the sum over `g` of the larger one of the drops of `X v` and `X v'` is at most the entropy of the
  pair `(X v, X v')`.

Everything is a finite sum. The only analytic input is `log x ≤ x - 1`.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open Finset

/-! ### Entropy of a finite distribution -/

/-- The entropy of a function on a finite set. -/
noncomputable def ent {C : Type*} [Fintype C] (p : C → ℝ) : ℝ := ∑ c, Real.negMulLog (p c)

/-- A distribution that is supported on the set `S` has entropy at most `log S.card`. -/
theorem ent_le_log_card {C : Type*} [Fintype C] (p : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (h1 : ∑ c, p c = 1) (S : Finset C) (hS : ∀ c, c ∉ S → p c = 0) :
    ent p ≤ Real.log S.card := by
  have hs : ∑ c ∈ S, p c = 1 := by
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ S) fun c _ hc => hS c hc
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hs
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have he : ent p = ∑ c ∈ S, Real.negMulLog (p c) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => ?_).symm
    rw [hS c hc, Real.negMulLog_zero]
  have hc : ∀ c ∈ S, (S.card : ℝ) * Real.negMulLog (p c)
      ≤ 1 - S.card * p c + S.card * Real.log S.card * p c := by
    intro c _
    have h2 := Real.negMulLog_le_one_sub_self (mul_nonneg (hp c) hn.le)
    rw [Real.negMulLog_mul] at h2
    have h3 : Real.negMulLog (S.card : ℝ) = -(S.card * Real.log S.card) := by
      rw [Real.negMulLog, neg_mul]
    rw [h3] at h2
    linarith
  have h4 := Finset.sum_le_sum hc
  rw [← Finset.mul_sum, ← he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hs, Finset.sum_const, nsmul_eq_mul] at h4
  refine le_of_mul_le_mul_left ?_ hn
  linarith

/-- The entropy of the image of a distribution, written as a sum over the source. -/
theorem ent_fiber {Y C : Type*} [Fintype Y] [Fintype C] [DecidableEq C] (p : Y → C) (μ : Y → ℝ) :
    ent (fun c => ∑ y with p y = c, μ y)
      = -∑ y, μ y * Real.log (∑ y' with p y' = p y, μ y') := by
  unfold ent
  rw [← Finset.sum_neg_distrib,
    ← Finset.sum_fiberwise univ p (fun y => -(μ y * Real.log (∑ y' with p y' = p y, μ y')))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.negMulLog, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- A distribution on a finite set. -/
structure IsProb {Q : Type*} [Fintype Q] (w : Q → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ w q
  sum_one : ∑ q, w q = 1

section Seeds

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] {w : Q → ℝ}

/-- The log-sum inequality. -/
theorem logsum (hw : IsProb w) (u m : Q → ℝ) (hu : ∀ q, 0 ≤ u q) (hum : ∀ q, u q ≤ m q) :
    ∑ q, w q * (u q * Real.log (m q) + Real.negMulLog (u q))
      ≤ (∑ q, w q * u q) * Real.log (∑ q, w q * m q) + Real.negMulLog (∑ q, w q * u q) := by
  have h0 : ∀ q ∈ (univ : Finset Q), 0 ≤ w q * u q := fun q _ => mul_nonneg (hw.nonneg q) (hu q)
  have hNM : ∑ q, w q * u q ≤ ∑ q, w q * m q :=
    Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hum q) (hw.nonneg q)
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ q, w q * u q := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ q, w q * m q := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg h0
  rw [← hN, ← hM] at hNM
  rw [← hN, ← hM]
  rcases hN0.eq_or_lt with hz | hpos
  · have hall : ∀ q, w q * u q = 0 := fun q =>
      (Finset.sum_eq_zero_iff_of_nonneg h0).mp (hN.symm.trans hz.symm) q (Finset.mem_univ q)
    have hterm : ∀ q, w q * (u q * Real.log (m q) + Real.negMulLog (u q)) = 0 := by
      intro q
      have h1 : w q * (u q * Real.log (m q) + Real.negMulLog (u q))
          = w q * u q * (Real.log (m q) - Real.log (u q)) := by
        rw [Real.negMulLog]
        ring
      rw [h1, hall q, zero_mul]
    have hl : ∑ q, w q * (u q * Real.log (m q) + Real.negMulLog (u q)) = 0 :=
      Finset.sum_eq_zero fun q _ => hterm q
    have hr : N * Real.log M + Real.negMulLog N = 0 := by
      rw [← hz, Real.negMulLog_zero, zero_mul, add_zero]
    exact (hl.trans hr.symm).le
  · have hMpos : 0 < M := lt_of_lt_of_le hpos hNM
    have hT : 0 < M / N := div_pos hMpos hpos
    have hterm : ∀ q, w q * (u q * Real.log (m q) + Real.negMulLog (u q))
        ≤ w q * u q * Real.log (M / N) + w q * m q / (M / N) - w q * u q := by
      intro q
      have h1 : u q * Real.log (m q) + Real.negMulLog (u q)
          ≤ u q * Real.log (M / N) + m q / (M / N) - u q := by
        rcases (hu q).eq_or_lt with hq | hq
        · have h2 : 0 ≤ m q / (M / N) := div_nonneg ((hu q).trans (hum q)) hT.le
          rw [← hq]
          linarith [Real.negMulLog_zero]
        · have hm : 0 < m q := lt_of_lt_of_le hq (hum q)
          have h2 := Real.log_le_sub_one_of_pos (div_pos hm (mul_pos hq hT))
          rw [Real.log_div hm.ne' (mul_pos hq hT).ne', Real.log_mul hq.ne' hT.ne'] at h2
          have h3 : u q * (m q / (u q * (M / N)) - 1) = m q / (M / N) - u q := by
            rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ hq.ne']
          have h4 := mul_le_mul_of_nonneg_left h2 hq.le
          rw [h3] at h4
          rw [Real.negMulLog]
          linarith
      have h5 := mul_le_mul_of_nonneg_left h1 (hw.nonneg q)
      have h6 : w q * (u q * Real.log (M / N) + m q / (M / N) - u q)
          = w q * u q * Real.log (M / N) + w q * m q / (M / N) - w q * u q := by ring
      rwa [h6] at h5
    refine (Finset.sum_le_sum fun q _ => hterm q).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← hN, ← hM, Real.log_div hMpos.ne' hpos.ne', div_div_cancel₀ hMpos.ne', Real.negMulLog]
    ring

/-- One more seed tells less about the coarser label `p y` than about the finer label `y`. -/
theorem gain_mono {Y C : Type*} [Fintype Y] [Fintype C] [DecidableEq C] (hw : IsProb w)
    (ν : Y → Q → ℝ) (hν : ∀ y q, 0 ≤ ν y q) (p : Y → C) :
    ent (fun c => ∑ q, w q * ∑ y with p y = c, ν y q)
        - ∑ q, w q * ent (fun c => ∑ y with p y = c, ν y q)
      ≤ ent (fun y => ∑ q, w q * ν y q) - ∑ q, w q * ent (fun y => ν y q) := by
  have hswap : ∀ c, ∑ q, w q * ∑ y with p y = c, ν y q
      = ∑ y with p y = c, ∑ q, w q * ν y q := by
    intro c
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have h1 : ent (fun c => ∑ q, w q * ∑ y with p y = c, ν y q)
      = -∑ y, (∑ q, w q * ν y q) * Real.log (∑ q, w q * ∑ y' with p y' = p y, ν y' q) := by
    have h2 := ent_fiber p (fun y => ∑ q, w q * ν y q)
    simp only [← hswap] at h2
    exact h2
  have h3 : ∑ q, w q * ent (fun c => ∑ y with p y = c, ν y q)
      = -∑ y, ∑ q, w q * (ν y q * Real.log (∑ y' with p y' = p y, ν y' q)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ent_fiber p (fun y => ν y q), mul_neg, Finset.mul_sum]
  have h4 : ∑ q, w q * ent (fun y => ν y q) = ∑ y, ∑ q, w q * Real.negMulLog (ν y q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold ent
    rw [Finset.mul_sum]
  have h5 : ∀ y, ∑ q, w q * (ν y q * Real.log (∑ y' with p y' = p y, ν y' q))
      + ∑ q, w q * Real.negMulLog (ν y q)
      ≤ (∑ q, w q * ν y q) * Real.log (∑ q, w q * ∑ y' with p y' = p y, ν y' q)
        + Real.negMulLog (∑ q, w q * ν y q) := by
    intro y
    have h6 := logsum hw (ν y) (fun q => ∑ y' with p y' = p y, ν y' q) (hν y) fun q =>
      Finset.single_le_sum (f := fun y' => ν y' q) (fun y' _ => hν y' q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)
    simp only [mul_add, Finset.sum_add_distrib] at h6
    exact h6
  have h7 := Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset Y)) => h5 y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h7
  have h8 : ent (fun y => ∑ q, w q * ν y q) = ∑ y, Real.negMulLog (∑ q, w q * ν y q) := rfl
  rw [h1, h3, h4, h8]
  linarith

/-! ### Weights and expectations -/

/-- The probability of the seeds `t`. -/
noncomputable def wt (w : Q → ℝ) (t : ι → Q) : ℝ := ∏ i, w (t i)

/-- The expectation of a function of the seeds. -/
noncomputable def ex (w : Q → ℝ) (F : (ι → Q) → ℝ) : ℝ := ∑ t, wt w t * F t

omit [DecidableEq ι] in
theorem wt_nonneg (hw : IsProb w) (t : ι → Q) : 0 ≤ wt w t :=
  Finset.prod_nonneg fun i _ => hw.nonneg (t i)

theorem sum_wt (hw : IsProb w) : ∑ t : ι → Q, wt w t = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (q : Q) => w q)
  simp only [hw.sum_one, Finset.prod_const_one] at h
  exact h.symm

theorem ex_const (hw : IsProb w) (a : ℝ) : ex w (fun _ : ι → Q => a) = a := by
  unfold ex
  rw [← Finset.sum_mul, sum_wt hw, one_mul]

/-- Exchange the seed `g` with a new seed. -/
def swapAt (g : ι) : Equiv.Perm ((ι → Q) × Q) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 g p.2, p.1 g)) (by
    rintro ⟨t, q⟩
    simp)

/-- The seed `g` may be drawn again without changing an expectation. -/
theorem sum_resample (hw : IsProb w) (g : ι) (F : (ι → Q) → ℝ) :
    ∑ t, wt w t * ∑ q, w q * F (Function.update t g q) = ∑ t, wt w t * F t := by
  have key : ∀ (t : ι → Q) (q : Q),
      wt w t * w q = wt w (Function.update t g q) * w (t g) := by
    intro t q
    have h1 : w (t g) * ∏ i ∈ univ.erase g, w (t i) = wt w t :=
      Finset.mul_prod_erase univ (fun i => w (t i)) (Finset.mem_univ g)
    have h2 : w (Function.update t g q g) * ∏ i ∈ univ.erase g, w (Function.update t g q i)
        = wt w (Function.update t g q) :=
      Finset.mul_prod_erase univ (fun i => w (Function.update t g q i)) (Finset.mem_univ g)
    have h3 : ∏ i ∈ univ.erase g, w (Function.update t g q i) = ∏ i ∈ univ.erase g, w (t i) :=
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h3, Function.update_self] at h2
    rw [← h1, ← h2]
    ring
  calc ∑ t, wt w t * ∑ q, w q * F (Function.update t g q)
      = ∑ p : (ι → Q) × Q, wt w p.1 * w p.2 * F (Function.update p.1 g p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
    _ = ∑ p : (ι → Q) × Q, (fun p' : (ι → Q) × Q => wt w p'.1 * w p'.2 * F p'.1) (swapAt g p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        change _ = wt w (Function.update p.1 g p.2) * w (p.1 g) * F (Function.update p.1 g p.2)
        rw [key p.1 p.2]
    _ = ∑ p : (ι → Q) × Q, wt w p.1 * w p.2 * F p.1 :=
        Equiv.sum_comp (swapAt g) (fun p' : (ι → Q) × Q => wt w p'.1 * w p'.2 * F p'.1)
    _ = ∑ t, wt w t * F t := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h4 : ∀ q, wt w t * w q * F t = wt w t * F t * w q := fun q => by ring
        simp only [h4]
        rw [← Finset.mul_sum, hw.sum_one, mul_one]

/-! ### Conditional expectations -/

/-- The conditional expectation of `F` when the seeds in `K` are known. -/
noncomputable def condE (w : Q → ℝ) (K : Finset ι) (F : (ι → Q) → ℝ) (z : ι → Q) : ℝ :=
  ∑ t, wt w t * F (K.piecewise z t)

theorem condE_nonneg (hw : IsProb w) (K : Finset ι) (F : (ι → Q) → ℝ) (hF : ∀ t, 0 ≤ F t)
    (z : ι → Q) : 0 ≤ condE w K F z :=
  Finset.sum_nonneg fun t _ => mul_nonneg (wt_nonneg hw t) (hF _)

theorem condE_empty (F : (ι → Q) → ℝ) (z : ι → Q) : condE w ∅ F z = ex w F := by
  unfold condE ex
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.piecewise_empty]

theorem condE_univ (hw : IsProb w) (F : (ι → Q) → ℝ) (z : ι → Q) : condE w univ F z = F z := by
  unfold condE
  simp only [Finset.piecewise_univ]
  rw [← Finset.sum_mul, sum_wt hw, one_mul]

theorem condE_step (hw : IsProb w) {K : Finset ι} {g : ι} (hg : g ∉ K) (F : (ι → Q) → ℝ)
    (z : ι → Q) :
    ∑ q, w q * condE w (insert g K) F (Function.update z g q) = condE w K F z := by
  have h : ∀ (q : Q) (t : ι → Q), (insert g K).piecewise (Function.update z g q) t
      = K.piecewise z (Function.update t g q) := by
    intro q t
    ext i
    by_cases hi : i = g
    · subst hi
      rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self _ _),
        Finset.piecewise_eq_of_notMem _ _ _ hg, Function.update_self, Function.update_self]
    · by_cases hK : i ∈ K
      · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_of_mem hK),
          Finset.piecewise_eq_of_mem _ _ _ hK, Function.update_of_ne hi]
      · have hK' : i ∉ insert g K := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hi, hK⟩
        rw [Finset.piecewise_eq_of_notMem _ _ _ hK',
          Finset.piecewise_eq_of_notMem _ _ _ hK, Function.update_of_ne hi]
  have h2 := sum_resample hw g (fun t => F (K.piecewise z t))
  unfold condE
  rw [← h2]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem condE_indep {K : Finset ι} {g : ι} (F : (ι → Q) → ℝ)
    (hF : ∀ t q, F (Function.update t g q) = F t) (z : ι → Q) :
    condE w (insert g K) F z = condE w K F z := by
  unfold condE
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.piecewise_insert, hF]

theorem condE_sum {Y : Type*} (K : Finset ι) (s : Finset Y) (F : Y → (ι → Q) → ℝ) (z : ι → Q) :
    condE w K (fun t => ∑ y ∈ s, F y t) z = ∑ y ∈ s, condE w K (F y) z := by
  unfold condE
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Labels -/

/-- The function that is `1` where the label `X` is `c`, and `0` elsewhere. -/
noncomputable def ind {C : Type*} [DecidableEq C] (X : (ι → Q) → C) (c : C) (t : ι → Q) : ℝ :=
  if X t = c then 1 else 0

/-- The distribution of the label `X`. -/
noncomputable def law {C : Type*} [DecidableEq C] (w : Q → ℝ) (X : (ι → Q) → C) (c : C) : ℝ :=
  ex w (ind X c)

/-- The entropy of the label `X` when the seeds in `K` are known. -/
noncomputable def condEnt {C : Type*} [Fintype C] [DecidableEq C] (w : Q → ℝ) (K : Finset ι)
    (X : (ι → Q) → C) : ℝ :=
  ex w (fun z => ent (fun c => condE w K (ind X c) z))

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
theorem ind_nonneg {C : Type*} [DecidableEq C] (X : (ι → Q) → C) (c : C) (t : ι → Q) :
    0 ≤ ind X c t := by
  unfold ind
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem condEnt_empty {C : Type*} [Fintype C] [DecidableEq C] (hw : IsProb w)
    (X : (ι → Q) → C) : condEnt w ∅ X = ent (law w X) := by
  unfold condEnt
  simp only [condE_empty]
  exact ex_const hw _

theorem condEnt_univ {C : Type*} [Fintype C] [DecidableEq C] (hw : IsProb w)
    (X : (ι → Q) → C) : condEnt w univ X = 0 := by
  have h : ∀ z, ent (fun c => condE w univ (ind X c) z) = 0 := by
    intro z
    have h2 : ∀ c, Real.negMulLog (condE w univ (ind X c) z) = 0 := by
      intro c
      rw [condE_univ hw]
      unfold ind
      split_ifs
      · exact Real.negMulLog_one
      · exact Real.negMulLog_zero
    exact Finset.sum_eq_zero fun c _ => h2 c
  unfold condEnt
  simp only [h]
  exact ex_const hw 0

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
theorem ind_comp {Y C : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq C] (X : (ι → Q) → Y)
    (p : Y → C) (c : C) :
    ind (fun t => p (X t)) c = fun t => ∑ y with p y = c, ind X y t := by
  funext t
  change (if p (X t) = c then (1 : ℝ) else 0) = ∑ y with p y = c, if X t = y then (1 : ℝ) else 0
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The drop of the entropy when the seed `g` is revealed, as an average over the known seeds. -/
theorem gain_eq {C : Type*} [Fintype C] [DecidableEq C] (hw : IsProb w) {K : Finset ι} {g : ι}
    (hg : g ∉ K) (X : (ι → Q) → C) :
    condEnt w K X - condEnt w (insert g K) X
      = ∑ z, wt w z * (ent (fun c => ∑ q, w q *
            condE w (insert g K) (ind X c) (Function.update z g q))
          - ∑ q, w q * ent (fun c => condE w (insert g K) (ind X c) (Function.update z g q))) := by
  have h := sum_resample hw g (fun z => ent (fun c => condE w (insert g K) (ind X c) z))
  unfold condEnt ex
  rw [← h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [condE_step hw hg]
  rw [mul_sub]

theorem gain_comp {Y C : Type*} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
    (hw : IsProb w) {K : Finset ι} {g : ι} (hg : g ∉ K) (X : (ι → Q) → Y) (p : Y → C) :
    condEnt w K (fun t => p (X t)) - condEnt w (insert g K) (fun t => p (X t))
      ≤ condEnt w K X - condEnt w (insert g K) X := by
  rw [gain_eq hw hg (fun t => p (X t)), gain_eq hw hg X]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hw z)
  have h1 : ∀ c, ind (fun t => p (X t)) c = fun t => ∑ y with p y = c, ind X y t :=
    fun c => ind_comp X p c
  simp only [h1, condE_sum]
  exact gain_mono hw (fun y q => condE w (insert g K) (ind X y) (Function.update z g q))
    (fun y q => condE_nonneg hw _ _ (ind_nonneg X y) _) p

/-- An order in which the seeds are revealed: `K g` is the set of seeds before `g`. -/
theorem exists_chain : ∃ K : ι → Finset ι, (∀ g, g ∉ K g) ∧
    ∀ Φ : Finset ι → ℝ, ∑ g, (Φ (K g) - Φ (insert g (K g))) = Φ ∅ - Φ univ := by
  have h : ∀ S : Finset ι, ∃ K : ι → Finset ι, (∀ g ∈ S, g ∉ K g) ∧
      ∀ Φ : Finset ι → ℝ, ∑ g ∈ S, (Φ (K g) - Φ (insert g (K g))) = Φ ∅ - Φ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨K, hK, hs⟩ := ih
      have hne : ∀ g ∈ S, g ≠ a := fun g hg h => ha (h ▸ hg)
      refine ⟨Function.update K a S, ?_, fun Φ => ?_⟩
      · intro g hg
        by_cases hga : g = a
        · rw [hga, Function.update_self]
          exact ha
        · rw [Function.update_of_ne hga]
          exact hK g ((Finset.mem_insert.mp hg).resolve_left hga)
      · have h2 : ∑ g ∈ S, (Φ (Function.update K a S g) - Φ (insert g (Function.update K a S g)))
            = ∑ g ∈ S, (Φ (K g) - Φ (insert g (K g))) :=
          Finset.sum_congr rfl fun g hg => by rw [Function.update_of_ne (hne g hg)]
        rw [Finset.sum_insert ha, Function.update_self, h2, hs Φ]
        ring
  obtain ⟨K, hK, hs⟩ := h univ
  exact ⟨K, fun g => hK g (Finset.mem_univ g), hs⟩

/-- The drops `α g v` of the entropies of the labels `X v` when the seeds are revealed one after
the other. -/
theorem exists_alpha {V C : Type*} [Fintype C] [DecidableEq C] (hw : IsProb w)
    (X : V → (ι → Q) → C) :
    ∃ α : ι → V → ℝ,
      (∀ v, ∑ g, α g v = ent (law w (X v))) ∧
      (∀ g v, (∀ t q, X v (Function.update t g q) = X v t) → α g v = 0) ∧
      (∀ v v', ∑ g, max (α g v) (α g v') ≤ ent (law w (fun t => (X v t, X v' t)))) := by
  obtain ⟨K, hK, hs⟩ := exists_chain (ι := ι)
  refine ⟨fun g v => condEnt w (K g) (X v) - condEnt w (insert g (K g)) (X v), ?_, ?_, ?_⟩
  · intro v
    have h : ∑ g, (condEnt w (K g) (X v) - condEnt w (insert g (K g)) (X v))
        = condEnt w ∅ (X v) - condEnt w univ (X v) := hs fun S => condEnt w S (X v)
    rw [condEnt_empty hw, condEnt_univ hw, sub_zero] at h
    exact h
  · intro g v h
    have h2 : ∀ c, condE w (insert g (K g)) (ind (X v) c) = condE w (K g) (ind (X v) c) := by
      intro c
      funext z
      refine condE_indep _ (fun t q => ?_) z
      unfold ind
      rw [h t q]
    have h3 : condEnt w (insert g (K g)) (X v) = condEnt w (K g) (X v) := by
      unfold condEnt
      simp only [h2]
    exact sub_eq_zero.mpr h3.symm
  · intro v v'
    have h : ∑ g, (condEnt w (K g) (fun t => (X v t, X v' t))
          - condEnt w (insert g (K g)) (fun t => (X v t, X v' t)))
        = condEnt w ∅ (fun t => (X v t, X v' t)) - condEnt w univ (fun t => (X v t, X v' t)) :=
      hs fun S => condEnt w S (fun t => (X v t, X v' t))
    rw [condEnt_empty hw, condEnt_univ hw, sub_zero] at h
    rw [← h]
    refine Finset.sum_le_sum fun g _ => max_le ?_ ?_
    · exact gain_comp hw (hK g) (fun t => (X v t, X v' t)) Prod.fst
    · exact gain_comp hw (hK g) (fun t => (X v t, X v' t)) Prod.snd

end Seeds

end GroupApproximation.TuckerDrob

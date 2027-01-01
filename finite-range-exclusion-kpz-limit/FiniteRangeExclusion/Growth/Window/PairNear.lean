/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.BoxStart
public import FiniteRangeExclusion.Growth.Window.Pairs
public import FiniteRangeExclusion.Growth.Window.RingTail

/-!
# What window moves change for a pair of functions, on a large ring and in a large box

Let `F` and `G` be increasing functions of the heights at finitely many sites with values in `[0, 1]`, the
first read at time `0` and the second at time `t`.  Sum the mean of `F * G` over all starts, once for growth
without and once for growth with window moves at rate `k`, and take the difference.  On a ring it is
`lossAt`, to be divided by the number of shapes; in a box it is `boxLoss`.

`exists_pair_near`: up to a fixed time both are nearly the same on every large ring of even length and
in every large box, for all such functions `F` and `G` with the same sites and the same range at once.

Starts with a large height at `0` count little (`exists_ring_tail`, `exists_box_tail`), and starts with a low
one do not count.  For the others the means at time `t` are close to one function of finitely many heights
(`exists_ring_box_close`, `exists_box_box_close`), and the start is close to independent fair steps
(`near_mean`, `box_start`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)
open Sign (flow)

variable {N m : ℕ}

/-- The sum over all starts in the box of `F` at the start times what window moves at rate `k` change in the
mean of `G` at time `t`. -/
noncomputable def boxLoss (N m : ℕ) (k t : ℝ) (F G : Front → ℝ) : ℝ :=
  ∑' f : Front, boxWeight N 0 0 f *
    (F f * ((boxRule N m 0 0 1 0 0).semi t G f - (boxRule N m 0 0 1 0 k).semi t G f))

/-! ### Two sums that are close -/

theorem shapes_pos [NeZero N] (he : Even N) : 0 < shapes N := by
  obtain ⟨M, hM⟩ := he
  have hM' : N = 2 * M := by omega
  rw [shapes_eq hM']
  exact Nat.cast_pos.2 (Nat.choose_pos (by omega))

theorem near_sum {X : Type*} {w f g ψ : X → ℝ} {κ Γ : ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, |f x - g x| ≤ ψ x) (hψ : HasSum (fun x ↦ w x * ψ x) κ)
    (hg : HasSum (fun x ↦ w x * g x) Γ) :
    (Summable fun x ↦ w x * f x) ∧ |∑' x, w x * f x - Γ| ≤ κ := by
  have h1 : ∀ x, ‖w x * (f x - g x)‖ ≤ w x * ψ x := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
    exact mul_le_mul_of_nonneg_left (h x) (hw x)
  have h2 : Summable fun x ↦ w x * (f x - g x) := Summable.of_norm_bounded hψ.summable h1
  have h3 : HasSum (fun x ↦ w x * f x) (∑' x, w x * (f x - g x) + Γ) :=
    (h2.hasSum.add hg).congr_fun fun x ↦ by
      change w x * f x = w x * (f x - g x) + w x * g x
      ring
  refine ⟨h3.summable, ?_⟩
  rw [h3.tsum_eq, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hψ h1

/-- A bound for functions of the height at `0`: a constant for heights up to `M`, and something small for high
starts. -/
noncomputable def farBound (M : ℕ) (δ C : ℝ) (v : ℤ) : ℝ :=
  (if |v| ≤ (M : ℤ) then δ else 0) + C * if 0 < v then Real.exp (-(v : ℝ) / 2) else 0

theorem farBound_nonneg (M : ℕ) {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (v : ℤ) : 0 ≤ farBound M δ C v := by
  unfold farBound
  refine add_nonneg ?_ (mul_nonneg hC ?_)
  · split_ifs
    · exact hδ
    · exact le_rfl
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl

theorem exists_sum_farBound (M : ℕ) {δ C s : ℝ} (hδ : 0 ≤ δ)
    (hs : HasSum (fun v : ℤ ↦ if Even v then (if 0 < v then Real.exp (-(v : ℝ) / 2) else 0) else 0) s) :
    ∃ κ : ℝ, κ ≤ (2 * M + 1) * δ + C * s ∧
      HasSum (fun v : ℤ ↦ if Even v then farBound M δ C v else 0) κ := by
  have h1 : HasSum (fun v : ℤ ↦ if Even v then (if |v| ≤ (M : ℤ) then δ else 0) else 0)
      (∑ v ∈ Icc (-(M : ℤ)) M, if Even v then (if |v| ≤ (M : ℤ) then δ else 0) else 0) :=
    hasSum_sum_of_ne_finset_zero fun v hv ↦ by
      rw [if_neg fun a ↦ hv (mem_Icc.2 (abs_le.1 a)), ite_self]
  have h2 : ∑ v ∈ Icc (-(M : ℤ)) M, (if Even v then (if |v| ≤ (M : ℤ) then δ else 0) else 0) ≤
      (2 * M + 1) * δ := by
    have h3 : ∀ v ∈ Icc (-(M : ℤ)) M,
        (if Even v then (if |v| ≤ (M : ℤ) then δ else 0) else 0) ≤ δ := by
      intro v _
      split_ifs
      · exact le_rfl
      · exact hδ
      · exact hδ
    refine (sum_le_card_nsmul _ _ δ h3).trans (le_of_eq ?_)
    have h4 : #(Icc (-(M : ℤ)) M) = 2 * M + 1 := by
      rw [Int.card_Icc]
      omega
    rw [h4, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨_, add_le_add h2 le_rfl, (h1.add (hs.mul_left C)).congr_fun fun v ↦ ?_⟩
  by_cases hv : Even v
  · rw [if_pos hv, if_pos hv, if_pos hv, farBound]
  · rw [if_neg hv, if_neg hv, if_neg hv, mul_zero, add_zero]

/-! ### One start -/

/-- The part of `E` that belongs to heights at `0` of at most `M`, up or down. -/
noncomputable def nearPart (M : ℕ) (E : Front → ℝ) (f : Front) : ℝ :=
  if |f 0| ≤ (M : ℤ) then E f else 0

theorem nearPart_high {M : ℕ} (E : Front → ℝ) (f : Front) (hf : (M : ℤ) < |f 0|) : nearPart M E f = 0 :=
  if_neg (not_le.2 hf)

theorem nearPart_mem {M : ℕ} {E : Front → ℝ} (hE : ∀ f, 0 ≤ E f ∧ E f ≤ 1) (f : Front) :
    0 ≤ nearPart M E f ∧ nearPart M E f ≤ 1 := by
  unfold nearPart
  split_ifs
  · exact hE f
  · exact ⟨le_rfl, zero_le_one⟩

theorem nearPart_sees {L M : ℕ} {S : Finset ℤ} {E : Front → ℝ} (hE : Sees S E)
    (hS : ∀ x ∈ S, -(L : ℤ) ≤ x ∧ x ≤ L) : Sees (Icc (-(L : ℤ)) L) (nearPart M E) := by
  intro f g e
  have h0 : f 0 = g 0 := e 0 (mem_Icc.2 ⟨by omega, by omega⟩)
  unfold nearPart
  rw [h0, hE f g fun x hx ↦ e x (mem_Icc.2 (hS x hx))]

/-- **One start.**  `a` and `b` are the two means at time `t`; `a'` and `b'` are close to them. -/
theorem pair_diff_le {S : Finset ℤ} {D M : ℕ} (hDM : D ≤ M) {F : Front → ℝ} (hF : LocalClimb S D F)
    {f : Front} {a b a' b' δ C : ℝ} (hC : 0 ≤ C) (ha : a ≤ 1) (hb : b ≤ 1)
    (ta : 1 - a ≤ C * Real.exp (-((f 0 : ℤ) : ℝ))) (tb : 1 - b ≤ C * Real.exp (-((f 0 : ℤ) : ℝ)))
    (da : |a - a'| ≤ δ) (db : |b - b'| ≤ δ) :
    |F f * (a - b) - (nearPart M (fun f ↦ F f * a') f - nearPart M (fun f ↦ F f * b') f)| ≤
      farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (f 0) := by
  have hF0 := hF.nonneg f
  have hF1 := hF.le_one f
  have hE := Real.exp_pos (-(M : ℝ) / 2)
  by_cases h : |f 0| ≤ (M : ℤ)
  · have h1 : 0 ≤ C * Real.exp (-(M : ℝ) / 2) *
        if 0 < f 0 then Real.exp (-((f 0 : ℤ) : ℝ) / 2) else 0 := by
      refine mul_nonneg (mul_nonneg hC hE.le) ?_
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have e1 : nearPart M (fun f ↦ F f * a') f = F f * a' := if_pos h
    have e2 : nearPart M (fun f ↦ F f * b') f = F f * b' := if_pos h
    have e : F f * (a - b) - (F f * a' - F f * b') = F f * ((a - a') - (b - b')) := by ring
    have h2 : |(a - a') - (b - b')| ≤ 2 * δ := (Rings.abs_sub_le_add _ _).trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hF1 (abs_nonneg ((a - a') - (b - b')))
    rw [farBound, if_pos h, e1, e2, e, abs_mul, abs_of_nonneg hF0]
    linarith
  · have e1 : nearPart M (fun f ↦ F f * a') f = 0 := if_neg h
    have e2 : nearPart M (fun f ↦ F f * b') f = 0 := if_neg h
    rw [farBound, if_neg h, e1, e2, sub_zero, sub_zero, zero_add]
    rcases lt_abs.1 (not_le.1 h) with hi | lo
    · have hv : ((M : ℕ) : ℝ) ≤ ((f 0 : ℤ) : ℝ) := by exact_mod_cast hi.le
      have h4 : Real.exp (-((f 0 : ℤ) : ℝ)) ≤
          Real.exp (-(M : ℝ) / 2) * Real.exp (-((f 0 : ℤ) : ℝ) / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h5 : |a - b| ≤ C * Real.exp (-((f 0 : ℤ) : ℝ)) := abs_le.2 ⟨by linarith, by linarith⟩
      have h6 := mul_le_mul_of_nonneg_right hF1 (abs_nonneg (a - b))
      have h7 := mul_le_mul_of_nonneg_left h4 hC
      rw [if_pos (by omega : 0 < f 0), abs_mul, abs_of_nonneg hF0]
      linarith
    · rw [hF.low f (by omega), if_neg (by omega : ¬ 0 < f 0), zero_mul, abs_zero, mul_zero]

theorem flow_mem [NeZero N] (hN : m + 1 < N) (hN' : 2 < N) {k : ℝ} (hk : 0 ≤ k) {G : Front → ℝ}
    (hG : ∀ f, 0 ≤ G f ∧ G f ≤ 1) {t : ℝ} (ht : 0 ≤ t) (h : RingHeight N) :
    0 ≤ flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h ∧
      flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h ≤ 1 := by
  have tame : (meanRings N m k).Tame fun h ↦ G (unroll h) :=
    Rings.tame_of_bounded fun h ↦ abs_le.2 ⟨by linarith [(hG (unroll h)).1], (hG (unroll h)).2⟩
  rw [← gen_meanRings hN hN', Sign.flow_gen tame]
  exact Rings.semi_mem (meanRings_nonneg hk) ht (fun y ↦ hG (unroll y)) h

theorem exists_far {C s η : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hη : 0 < η) (D : ℕ) :
    ∃ M : ℕ, D ≤ M ∧ C * Real.exp (-(M : ℝ) / 2) * s ≤ η := by
  have hq : 0 < C * s + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη hq)
    (Real.exp_lt_one_iff.2 (by norm_num : (-1 / 2 : ℝ) < 0))
  refine ⟨max D n, le_max_left _ _, ?_⟩
  have h1 : Real.exp (-((max D n : ℕ) : ℝ) / 2) ≤ η / (C * s + 1) := by
    refine le_trans ?_ hn.le
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 : (n : ℝ) ≤ ((max D n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    linarith
  have h3 : C * Real.exp (-((max D n : ℕ) : ℝ) / 2) * s ≤ C * s * (η / (C * s + 1)) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hs)
    linarith
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ hq]
  linarith

/-! ### All starts -/

/-- **The loss of a pair is nearly the same on every large ring and in every large box.** -/
theorem exists_pair_near (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (D : ℕ) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → ∀ N' ≥ N₀, ∀ F G : Front → ℝ,
      LocalClimb S D F → LocalClimb S D G → ∀ t, 0 ≤ t → t ≤ T →
        |(shapes N)⁻¹ * lossAt (fun _ : RingHeight N ↦ 1) (grow N)
            (grow N + k • total N (meanMat m - 1)) t (fun h ↦ F (unroll h)) (fun h ↦ G (unroll h)) -
          boxLoss N' m k t F G| ≤ ε := by
  have k0 : (0 : ℝ) ≤ 0 := le_rfl
  obtain ⟨A₀, hA₀, ringTail₀⟩ := exists_ring_tail m k0 T (Real.exp_pos (D : ℝ)).le
  obtain ⟨A₁, hA₁, ringTail₁⟩ := exists_ring_tail m hk T (Real.exp_pos (D : ℝ)).le
  obtain ⟨B₀, hB₀, boxTail₀⟩ := exists_box_tail m k0 T D
  obtain ⟨B₁, hB₁, boxTail₁⟩ := exists_box_tail m hk T D
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = A₀ + A₁ + B₀ + B₁ := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    rw [hCdef]
    positivity
  obtain ⟨s, hs0, hs⟩ := exists_high_sum
  obtain ⟨M, hDM, hM⟩ := exists_far hC hs0 (by positivity : 0 < ε / 8) D
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / 16 / (2 * M + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  have hδ' : (2 * M + 1) * (2 * δ) = ε / 8 := by
    have h0 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    have h1 : δ * (2 * M + 1) = ε / 16 := by rw [hδdef, div_mul_cancel₀ _ h0]
    linarith
  have hCM : 0 ≤ C * Real.exp (-(M : ℝ) / 2) := mul_nonneg hC (Real.exp_pos _).le
  obtain ⟨κ, hκ, sumκ⟩ := exists_sum_farBound M (C := C * Real.exp (-(M : ℝ) / 2))
    (by positivity : 0 ≤ 2 * δ) hs
  have hκ' : κ ≤ ε / 4 := by linarith
  have far0 := farBound_nonneg M (by positivity : 0 ≤ 2 * δ) hCM
  -- one box with which everything is compared
  obtain ⟨N₁, ring₀⟩ := exists_ring_box_close m k0 S T hδ
  obtain ⟨N₂, ring₁⟩ := exists_ring_box_close m hk S T hδ
  obtain ⟨N₃, box₀⟩ := exists_box_box_close m k0 S T hδ
  obtain ⟨N₄, box₁⟩ := exists_box_box_close m hk S T hδ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, N₁ ≤ Q ∧ N₂ ≤ Q ∧ N₃ ≤ Q ∧ N₄ ≤ Q :=
    ⟨N₁ + N₂ + N₃ + N₄, by omega, by omega, by omega, by omega⟩
  obtain ⟨S₀, sees₀⟩ := exists_sees_semi (Line.boxRule_short Q m 0 0 zero_le_one le_rfl k0) S
  obtain ⟨S₁, sees₁⟩ := exists_sees_semi (Line.boxRule_short Q m 0 0 zero_le_one le_rfl hk) S
  obtain ⟨L, hL⟩ := Line.exists_bound (S ∪ S₀ ∪ (S ∪ S₁))
  obtain ⟨N₅, start⟩ := near_mean L M zero_le_one (by positivity : 0 < ε / 8)
  refine ⟨Q + N₅ + L + m + 3, fun N _ hN he N' hN' F G hF hG t ht htT ↦ ?_⟩
  have hG' : ∀ f, 0 ≤ G f ∧ G f ≤ 1 := fun f ↦ ⟨hG.nonneg f, hG.le_one f⟩
  have hGt : ∀ f, 1 - G f ≤ Real.exp (D : ℝ) * Real.exp (-((f 0 : ℤ) : ℝ)) := hG.rising.high
  -- the two functions of finitely many heights
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ Φ : Front → ℝ, Φ = (boxRule Q m 0 0 1 0 0).semi t G := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ : Front → ℝ, Φ = (boxRule Q m 0 0 1 0 k).semi t G := ⟨_, rfl⟩
  have mem₀ : ∀ f, 0 ≤ Φ₀ f ∧ Φ₀ f ≤ 1 := by
    rw [hΦ₀]
    exact Rings.semi_mem (boxRule_nonneg zero_le_one le_rfl k0) ht hG'
  have mem₁ : ∀ f, 0 ≤ Φ₁ f ∧ Φ₁ f ≤ 1 := by
    rw [hΦ₁]
    exact Rings.semi_mem (boxRule_nonneg zero_le_one le_rfl hk) ht hG'
  have see₀ : Sees S₀ Φ₀ := by
    rw [hΦ₀]
    exact sees₀ G hG.sees t
  have see₁ : Sees S₁ Φ₁ := by
    rw [hΦ₁]
    exact sees₁ G hG.sees t
  obtain ⟨E₀, hE₀⟩ : ∃ E : Front → ℝ, E = nearPart M fun f ↦ F f * Φ₀ f := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E : Front → ℝ, E = nearPart M fun f ↦ F f * Φ₁ f := ⟨_, rfl⟩
  have prod_mem : ∀ {Φ : Front → ℝ}, (∀ f, 0 ≤ Φ f ∧ Φ f ≤ 1) → ∀ f, 0 ≤ F f * Φ f ∧ F f * Φ f ≤ 1 :=
    fun h f ↦ ⟨mul_nonneg (hF.nonneg f) (h f).1, mul_le_one₀ (hF.le_one f) (h f).1 (h f).2⟩
  have memE₀ : ∀ f, 0 ≤ E₀ f ∧ E₀ f ≤ 1 := by
    rw [hE₀]
    exact nearPart_mem (prod_mem mem₀)
  have memE₁ : ∀ f, 0 ≤ E₁ f ∧ E₁ f ≤ 1 := by
    rw [hE₁]
    exact nearPart_mem (prod_mem mem₁)
  have highE₀ : ∀ f : Front, (M : ℤ) < |f 0| → E₀ f = 0 := by
    rw [hE₀]
    exact nearPart_high _
  have highE₁ : ∀ f : Front, (M : ℤ) < |f 0| → E₁ f = 0 := by
    rw [hE₁]
    exact nearPart_high _
  have seesE₀ : Sees (Icc (-(L : ℤ)) L) E₀ := by
    rw [hE₀]
    exact nearPart_sees (hF.sees.mul see₀) fun x hx ↦ hL x (mem_union_left _ hx)
  have seesE₁ : Sees (Icc (-(L : ℤ)) L) E₁ := by
    rw [hE₁]
    exact nearPart_sees (hF.sees.mul see₁) fun x hx ↦ hL x (mem_union_right _ hx)
  have abs₀ : ∀ f, |E₀ f| ≤ 1 := fun f ↦ abs_le.2 ⟨by linarith [(memE₀ f).1], (memE₀ f).2⟩
  have abs₁ : ∀ f, |E₁ f| ≤ 1 := fun f ↦ abs_le.2 ⟨by linarith [(memE₁ f).1], (memE₁ f).2⟩
  have start₀ := start N (by omega) he E₀ seesE₀ abs₀ highE₀
  have start₁ := start N (by omega) he E₁ seesE₁ abs₁ highE₁
  -- the ring
  have hsh := shapes_pos he
  have grow_eq' : grow N = grow N + (0 : ℝ) • total N (meanMat m - 1) := by rw [zero_smul, add_zero]
  have ring := near_sum (w := fun _ : RingHeight N ↦ (shapes N)⁻¹)
    (f := fun h ↦ F (unroll h) * (flow (grow N) t (fun h ↦ G (unroll h)) h -
      flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h))
    (g := fun h ↦ E₀ (unroll h) - E₁ (unroll h))
    (ψ := fun h ↦ farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (h.1 0)) (κ := κ)
    (Γ := (shapes N)⁻¹ * ∑' h : RingHeight N, E₀ (unroll h) -
      (shapes N)⁻¹ * ∑' h : RingHeight N, E₁ (unroll h))
    (fun _ ↦ (inv_pos.2 hsh).le) (fun h ↦ by
      have w0 : flow (grow N) t (fun h ↦ G (unroll h)) h =
          flow (grow N + (0 : ℝ) • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h := by
        rw [← grow_eq']
      change |F (unroll h) * (flow (grow N) t (fun h ↦ G (unroll h)) h -
        flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h) -
          (E₀ (unroll h) - E₁ (unroll h))| ≤
            farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (h.1 0)
      have x0 := (Real.exp_pos (-((h.1 0 : ℤ) : ℝ))).le
      have t0 := ringTail₀ N (by omega) (by omega) G hG.abs_le_one hGt t ht htT h
      have t1 := ringTail₁ N (by omega) (by omega) G hG.abs_le_one hGt t ht htT h
      have c0 : A₀ * Real.exp (-((h.1 0 : ℤ) : ℝ)) ≤ C * Real.exp (-((h.1 0 : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) x0
      have c1 : A₁ * Real.exp (-((h.1 0 : ℤ) : ℝ)) ≤ C * Real.exp (-((h.1 0 : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) x0
      have d0 := ring₀ N (by omega) Q hQ.1 G hG.sees hG.abs_le_one h t ht htT
      have d1 := ring₁ N (by omega) Q hQ.2.1 G hG.sees hG.abs_le_one h t ht htT
      rw [← hΦ₀] at d0
      rw [← hΦ₁] at d1
      have key := pair_diff_le (M := M) hDM hF (f := unroll h) hC
        (flow_mem (N := N) (m := m) (by omega) (by omega) k0 hG' ht h).2
        (flow_mem (N := N) (m := m) (by omega) (by omega) hk hG' ht h).2
        (by rw [unroll_zero]; exact t0.trans c0) (by rw [unroll_zero]; exact t1.trans c1) d0 d1
      have e : farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (unroll h 0) =
          farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (h.1 0) := by rw [unroll_zero]
      rw [e] at key
      rw [w0, hE₀, hE₁]
      exact key)
    (by
      have h1 := (ring_heights he far0 sumκ).mul_left (shapes N)⁻¹
      rwa [inv_mul_cancel_left₀ hsh.ne'] at h1)
    (by
      have h0 := (LocalClimb.summable_of_high (N := N) (D := M) (E := fun h ↦ E₀ (unroll h))
        fun h hh ↦ highE₀ _ (by rwa [unroll_zero])).hasSum.mul_left (shapes N)⁻¹
      have h1 := (LocalClimb.summable_of_high (N := N) (D := M) (E := fun h ↦ E₁ (unroll h))
        fun h hh ↦ highE₁ _ (by rwa [unroll_zero])).hasSum.mul_left (shapes N)⁻¹
      exact (h0.sub h1).congr_fun fun h ↦ mul_sub _ _ _)
  -- the box
  obtain ⟨L', rfl⟩ : ∃ L', N' = L' + 1 := ⟨N' - 1, by omega⟩
  have box := near_sum (w := fun f : Front ↦ boxWeight (L' + 1) 0 0 f)
    (f := fun f ↦ F f * ((boxRule (L' + 1) m 0 0 1 0 0).semi t G f -
      (boxRule (L' + 1) m 0 0 1 0 k).semi t G f))
    (g := fun f ↦ E₀ f - E₁ f)
    (ψ := fun f ↦ farBound M (2 * δ) (C * Real.exp (-(M : ℝ) / 2)) (f 0)) (κ := κ)
    (Γ := limitMean L M E₀ - limitMean L M E₁) (Corner.boxWeight_nonneg _ _ _) (fun f ↦ by
      have x0 := (Real.exp_pos (-((f 0 : ℤ) : ℝ))).le
      have c0 : B₀ * Real.exp (-((f 0 : ℤ) : ℝ)) ≤ C * Real.exp (-((f 0 : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) x0
      have c1 : B₁ * Real.exp (-((f 0 : ℤ) : ℝ)) ≤ C * Real.exp (-((f 0 : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) x0
      have d0 := box₀ (L' + 1) (by omega) Q hQ.2.2.1 G hG.sees hG.abs_le_one f t ht htT
      have d1 := box₁ (L' + 1) (by omega) Q hQ.2.2.2 G hG.sees hG.abs_le_one f t ht htT
      rw [← hΦ₀] at d0
      rw [← hΦ₁] at d1
      have key := pair_diff_le (M := M) hDM hF (f := f) hC
        (Rings.semi_mem (boxRule_nonneg zero_le_one le_rfl k0) ht hG' f).2
        (Rings.semi_mem (boxRule_nonneg zero_le_one le_rfl hk) ht hG' f).2
        ((boxTail₀ (L' + 1) S G hG t ht htT f).trans c0)
        ((boxTail₁ (L' + 1) S G hG t ht htT f).trans c1) d0 d1
      rw [hE₀, hE₁]
      exact key) (box_heights L' far0 sumκ)
    (((box_start (by omega) seesE₀ (fun f ↦ (memE₀ f).1) highE₀).sub
      (box_start (by omega) seesE₁ (fun f ↦ (memE₁ f).1) highE₁)).congr_fun fun f ↦ mul_sub _ _ _)
  -- together
  have e1 : (shapes N)⁻¹ * lossAt (fun _ : RingHeight N ↦ 1) (grow N)
      (grow N + k • total N (meanMat m - 1)) t (fun h ↦ F (unroll h)) (fun h ↦ G (unroll h)) =
        ∑' h : RingHeight N, (shapes N)⁻¹ * (F (unroll h) * (flow (grow N) t (fun h ↦ G (unroll h)) h -
          flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h)) := by
    rw [lossAt, ← tsum_mul_left]
    exact tsum_congr fun h ↦ by rw [one_mul]
  rw [e1, boxLoss]
  have r := abs_le.1 ring.2
  have b := abs_le.1 box.2
  have s0 := abs_le.1 start₀
  have s1 := abs_le.1 start₁
  exact abs_le.2 ⟨by linarith [r.1, b.2, s0.1, s1.2], by linarith [r.2, b.1, s0.2, s1.1]⟩

end FiniteRangeExclusion.Growth.Window

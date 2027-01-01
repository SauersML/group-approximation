/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Statement
public import FiniteRangeExclusion.Growth.Quiet.Runs
public import FiniteRangeExclusion.Growth.Quiet.TailSum
public import Mathlib.Data.Int.Interval

/-!
# The tails of the block around a window, on a line

The block around a window consists of the sites that are reached from the window through sites touched
by a ring.  On a line it reaches `a` sites to the left of the window and `b` sites to its right, and
all these `a + b` sites are touched; long runs of touched sites are rare (`longRuns`).  And the clocks
that act inside a set of `n` sites ring on average at most `n` times.

`smallTail_line`: both together give `Compare.SmallTail`, with a bound that depends only on the size of
the windows, on the constant `A` for the number of ways to fill a block, and on the number `K`, and tends
to zero as `K` grows.  It does not depend on the length of the line, the clocks, their rates or the
admissible blocks.

That in a short time the sites fall into finite blocks which do not influence each other is an idea of
T. E. Harris, *Nearest-neighbor Markov interaction processes on multidimensional lattices*, Adv. Math. 9
(1972), 66-89.  The independence of disjoint sets of clocks is the usual thinning of Poisson processes.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Quiet

open Compare

/-! ## The sites that a block reaches -/

/-- A ring of `l` touches the point `z` of the line, where the site `v` lies at `e v`. -/
def HitAt {V I : Type*} (supp : I → Finset V) (e : V → ℤ) (l : List I) (z : ℤ) : Prop :=
  ∃ i ∈ l, ∃ u ∈ supp i, e u = z

/-- All points between a site of the block and the window are touched. -/
theorem hitAt_of_mem_block {V I : Type*} [Fintype V] {adj : V → V → Prop} {supp : I → Finset V}
    {W : Finset V} {l : List I} {e : V → ℤ} {z₀ z₁ : ℤ}
    (hadj : ∀ u v, adj u v → e v = e u + 1 ∨ e v = e u - 1)
    (hW : ∀ v ∈ W, z₀ < e v ∧ e v ≤ z₁) {v : V} (hv : v ∈ block adj supp W l) :
    (∀ z, e v ≤ z → z ≤ z₀ → HitAt supp e l z) ∧ ∀ z, z₁ < z → z ≤ e v → HitAt supp e l z := by
  classical
  obtain ⟨-, x, hx, h⟩ := Finset.mem_filter.1 hv
  clear hv
  induction h with
  | refl =>
    have h0 := hW x hx
    exact ⟨fun z h1 h2 ↦ absurd h2 (by omega), fun z h1 h2 ↦ absurd h2 (by omega)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hab, i, hi, hc⟩ := hbc
    have he := hadj _ _ hab
    constructor
    · intro z h1 h2
      by_cases hz : e b ≤ z
      · exact ih.1 z hz h2
      · exact ⟨i, hi, c, hc, by omega⟩
    · intro z h1 h2
      by_cases hz : z ≤ e b
      · exact ih.2 z h1 hz
      · exact ⟨i, hi, c, hc, by omega⟩

/-- The sites at the points `z - a + 1, ..., z + m + b`. -/
def reach {V : Type*} [Fintype V] (e : V → ℤ) (m : ℕ) (z : ℤ) (p : ℕ × ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ z - p.1 < e v ∧ e v ≤ z + m + p.2

theorem mem_reach {V : Type*} [Fintype V] {e : V → ℤ} {m : ℕ} {z : ℤ} {p : ℕ × ℕ} {v : V} :
    v ∈ reach e m z p ↔ z - p.1 < e v ∧ e v ≤ z + m + p.2 := by
  simp [reach]

theorem card_reach_le {V : Type*} [Fintype V] {e : V → ℤ} (he : Function.Injective e) (m : ℕ)
    (z : ℤ) (p : ℕ × ℕ) : (reach e m z p).card ≤ p.1 + m + p.2 := by
  have h : (reach e m z p).card ≤ (Finset.Ioc (z - p.1) (z + m + p.2)).card :=
    Finset.card_le_card_of_injOn e
      (fun v hv ↦ Finset.mem_coe.2 (Finset.mem_Ioc.2 (mem_reach.1 (Finset.mem_coe.1 hv))))
      he.injOn
  rw [Int.card_Ioc] at h
  omega

/-- The rings `l` touch `p.1` points on the left of the window and `p.2` points on its right, and
there is too much between them: more than `K` sites, or more than `K` rings. -/
def Reaches {V I : Type*} [Fintype V] [DecidableEq V] (supp : I → Finset V) (e : V → ℤ) (m K : ℕ)
    (z : ℤ) (p : ℕ × ℕ) (l : List I) : Prop :=
  (∀ s : ℕ, s < p.1 → HitAt supp e l (z - s)) ∧
    (∀ s : ℕ, s < p.2 → HitAt supp e l (z + m + 1 + s)) ∧
      (K < p.1 + m + p.2 ∨ K < (l.filter fun i ↦ supp i ⊆ reach e m z p).length)

/-- A block reaches some number of sites to the left and to the right. -/
theorem exists_reach {V I : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop}
    {supp : I → Finset V} {W : Finset V} {l : List I} {e : V → ℤ} {z : ℤ} {m : ℕ}
    (he : Function.Injective e) (hadj : ∀ u v, adj u v → e v = e u + 1 ∨ e v = e u - 1)
    (hW : ∀ v ∈ W, z < e v ∧ e v ≤ z + m) :
    ∃ p : ℕ × ℕ, block adj supp W l ⊆ reach e m z p ∧
      ∀ K, ¬ Good adj supp K W l → Reaches supp e m K z p l := by
  obtain ⟨a, ha⟩ : ∃ a, a = (block adj supp W l).sup fun v ↦ (z + 1 - e v).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (block adj supp W l).sup fun v ↦ (e v - (z + m)).toNat := ⟨_, rfl⟩
  have hsub : block adj supp W l ⊆ reach e m z (a, b) := by
    intro v hv
    have h1 : (z + 1 - e v).toNat ≤ a := by
      rw [ha]
      exact Finset.le_sup (f := fun v ↦ (z + 1 - e v).toNat) hv
    have h2 : (e v - (z + m)).toNat ≤ b := by
      rw [hb]
      exact Finset.le_sup (f := fun v ↦ (e v - (z + m)).toNat) hv
    rw [mem_reach]
    constructor
    · change z - (a : ℤ) < e v
      omega
    · change e v ≤ z + m + (b : ℤ)
      omega
  refine ⟨(a, b), hsub, fun K hK ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩⟩
  · have hs' : s < (block adj supp W l).sup fun v ↦ (z + 1 - e v).toNat := by
      rw [← ha]
      exact hs
    obtain ⟨v, hv, h1⟩ := Finset.lt_sup_iff.1 hs'
    have h2 : s < (z + 1 - e v).toNat := h1
    exact (hitAt_of_mem_block hadj hW hv).1 _ (by omega) (by omega)
  · have hs' : s < (block adj supp W l).sup fun v ↦ (e v - (z + m)).toNat := by
      rw [← hb]
      exact hs
    obtain ⟨v, hv, h1⟩ := Finset.lt_sup_iff.1 hs'
    have h2 : s < (e v - (z + m)).toNat := h1
    exact (hitAt_of_mem_block hadj hW hv).2 _ (by omega) (by omega)
  · by_contra hn
    rw [not_or, Nat.not_lt, Nat.not_lt] at hn
    refine hK ⟨?_, ?_⟩
    · exact (Finset.card_le_card hsub).trans ((card_reach_le he m z (a, b)).trans hn.1)
    · refine le_trans (List.Sublist.length_le (List.monotone_filter_right l fun i hi ↦ ?_)) hn.2
      exact decide_eq_true ((of_decide_eq_true hi).trans hsub)

/-! ## The probability that a block reaches far -/

section Probability

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {supp : I → Finset V} {e : V → ℤ}
  {ρ : I → ℝ≥0} {m : ℕ}

/-- Neighbouring points on the line are all touched with small probability. -/
theorem ringProb_hitAt_le (he : Function.Injective e) (hm : 0 < m)
    (hdiam : ∀ i, ∀ u ∈ supp i, ∀ v ∈ supp i, e v < e u + m)
    (hρ : ∀ v, ∑ i, (if v ∈ supp i then ρ i else 0) ≤ (1 / 16) ^ m) (z : ℤ) (n : ℕ) :
    ringProb ρ (fun l ↦ ∀ s : ℕ, s < n → HitAt supp e l (z + s)) ≤
      (((1 / 16) ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine longRuns ρ (fun i z ↦ ∃ u ∈ supp i, e u = z) m hm ?_ (fun z ↦ ?_) z n
  · rintro i _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact hdiam i u hu v hv
  · by_cases hz : ∃ v, e v = z
    · obtain ⟨v, rfl⟩ := hz
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hρ v)
      by_cases h : ∃ u ∈ supp i, e u = e v
      · have hv : v ∈ supp i := by
          obtain ⟨u, hu, huv⟩ := h
          exact he huv ▸ hu
        exact le_trans (le_of_eq (if_pos h)) (le_of_eq (if_pos hv).symm)
      · exact le_trans (le_of_eq (if_neg h)) zero_le
    · refine le_trans (Finset.sum_eq_zero fun i _ ↦ ?_).le zero_le
      have hn : ¬ ∃ u ∈ supp i, e u = z := by
        rintro ⟨u, -, hu⟩
        exact hz ⟨u, hu⟩
      exact if_neg hn

omit [Fintype V] in
/-- The clocks that act inside a set of `n` sites ring on average at most `n` times. -/
theorem sum_inside_le (hne : ∀ i, (supp i).Nonempty)
    (hρ : ∀ v, ∑ i, (if v ∈ supp i then ρ i else 0) ≤ (1 / 16) ^ m) (S : Finset V) :
    ∑ i, onlyRate (fun i ↦ supp i ⊆ S) ρ i ≤ (S.card : ℝ≥0) := by
  have h1 : ∀ i, onlyRate (fun i ↦ supp i ⊆ S) ρ i ≤ ∑ v ∈ S, if v ∈ supp i then ρ i else 0 := by
    intro i
    by_cases h : supp i ⊆ S
    · obtain ⟨v, hv⟩ := hne i
      have h2 := Finset.single_le_sum (f := fun v ↦ if v ∈ supp i then ρ i else 0)
        (fun _ _ ↦ zero_le) (h hv)
      have h3 : (if v ∈ supp i then ρ i else 0) = ρ i := if_pos hv
      have h4 : onlyRate (fun i ↦ supp i ⊆ S) ρ i = ρ i := if_pos h
      exact h4.le.trans (h3.ge.trans h2)
    · have h4 : onlyRate (fun i ↦ supp i ⊆ S) ρ i = 0 := if_neg h
      exact h4.le.trans zero_le
  calc ∑ i, onlyRate (fun i ↦ supp i ⊆ S) ρ i
      ≤ ∑ i, ∑ v ∈ S, (if v ∈ supp i then ρ i else 0) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ∑ v ∈ S, ∑ i, (if v ∈ supp i then ρ i else 0) := Finset.sum_comm
    _ ≤ ∑ _v ∈ S, (1 : ℝ≥0) := Finset.sum_le_sum fun v _ ↦
        (hρ v).trans (pow_le_one₀ zero_le one_div_sixteen_le_one)
    _ = (S.card : ℝ≥0) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem sixteenth_pow_le {a b : ℕ} (h : b ≤ a) : (1 / 16 : ℝ≥0) ^ a ≤ (1 / 4) ^ (a + b) := by
  have h1 : (1 / 16 : ℝ≥0) = (1 / 4) ^ 2 := NNReal.coe_injective (by norm_num)
  have h2 : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by norm_num)
  rw [h1, ← pow_mul]
  exact pow_le_pow_of_le_one zero_le h2 (by omega)

/-- The bound for one pair of numbers of sites. -/
theorem ringProb_reaches_le (he : Function.Injective e) (hm : 0 < m)
    (hne : ∀ i, (supp i).Nonempty) (hdiam : ∀ i, ∀ u ∈ supp i, ∀ v ∈ supp i, e v < e u + m)
    (hρ : ∀ v, ∑ i, (if v ∈ supp i then ρ i else 0) ≤ (1 / 16) ^ m) (K : ℕ) (z : ℤ) (p : ℕ × ℕ) :
    ringProb ρ (Reaches supp e m K z p) ≤ (tailProb m K p : ℝ≥0∞) := by
  obtain ⟨a, b⟩ := p
  rw [tailProb, ENNReal.coe_min]
  refine le_min ?_ ?_
  · rcases le_total b a with h | h
    · have h1 : ringProb ρ (Reaches supp e m K z (a, b)) ≤
          ringProb ρ fun l ↦ ∀ s : ℕ, s < a → HitAt supp e l (z - a + 1 + s) := by
        refine ringProb_mono fun l hl s hs ↦ ?_
        have h2 := hl.1 (a - 1 - s) (show a - 1 - s < a by omega)
        have h3 : z - ((a - 1 - s : ℕ) : ℤ) = z - a + 1 + s := by omega
        rwa [h3] at h2
      exact h1.trans ((ringProb_hitAt_le he hm hdiam hρ _ a).trans
        (ENNReal.coe_le_coe.2 (sixteenth_pow_le h)))
    · have h1 : ringProb ρ (Reaches supp e m K z (a, b)) ≤
          ringProb ρ fun l ↦ ∀ s : ℕ, s < b → HitAt supp e l (z + m + 1 + s) :=
        ringProb_mono fun l hl ↦ hl.2.1
      have h2 := sixteenth_pow_le h
      rw [add_comm b a] at h2
      exact h1.trans ((ringProb_hitAt_le he hm hdiam hρ _ b).trans (ENNReal.coe_le_coe.2 h2))
  · have hK : (0 : ℝ≥0) < ((K + 1 : ℕ) : ℝ≥0) := Nat.cast_pos.2 (Nat.succ_pos K)
    by_cases h : K < a + m + b
    · refine (ringProb_le_one _ _).trans ?_
      rw [← ENNReal.coe_one]
      exact ENNReal.coe_le_coe.2 ((one_le_div₀ hK).2 (Nat.cast_le.2 h))
    · have h1 : ringProb ρ (Reaches supp e m K z (a, b)) ≤ ringProb ρ fun l ↦
          K < (l.filter fun i ↦ supp i ⊆ reach e m z (a, b)).length :=
        ringProb_mono fun l hl ↦ hl.2.2.resolve_left h
      refine h1.trans ?_
      rw [ringProb_filter ρ (fun i ↦ supp i ⊆ reach e m z (a, b)) fun u ↦ K < u.length]
      refine (ringProb_length_le _ K).trans (ENNReal.coe_le_coe.2 ?_)
      refine div_le_div_of_nonneg_right ?_ hK.le
      exact (sum_inside_le hne hρ _).trans (Nat.cast_le.2 (card_reach_le he m z (a, b)))

end Probability

/-! ## The sum over all windows -/

/-- The number of windows whose block can contain a given site. -/
theorem sum_ind_le {ι : Type*} [Fintype ι] {left : ι → ℤ} (hleft : Function.Injective left) (m : ℕ)
    (y : ℤ) (p : ℕ × ℕ) :
    ∑ x, ind (left x - p.1 < y ∧ y ≤ left x + m + p.2) ≤ ((p.1 + m + p.2 : ℕ) : ℝ≥0∞) := by
  classical
  have h : (Finset.univ.filter fun x ↦ left x - p.1 < y ∧ y ≤ left x + m + p.2).card ≤
      (Finset.Ico (y - m - p.2) (y + p.1)).card := by
    refine Finset.card_le_card_of_injOn left (fun x hx ↦ ?_) hleft.injOn
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  rw [Int.card_Ico] at h
  have h2 : ∑ x, ind (left x - p.1 < y ∧ y ≤ left x + m + p.2) =
      ((Finset.univ.filter fun x ↦ left x - p.1 < y ∧ y ≤ left x + m + p.2).card : ℝ≥0∞) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : left x - p.1 < y ∧ y ≤ left x + m + p.2
    · rw [ind_pos hx, if_pos hx]
    · rw [ind_neg hx, if_neg hx]
  rw [h2]
  exact Nat.cast_le.2 (by omega)

/-- **The tails of the block on a line.**  The sites `V` are points of a line, `e v` is the place of
`v`, and neighbours differ by one.  The clock `i` acts on the nonempty set `supp i`, whose sites differ
by less than `m`, and each site is touched on average at most `16 ^ (-m)` times in the time `δ`.  The
window `W x` lies in `{left x + 1, ..., left x + m}`, for different points `left x`.  And a block of `n`
sites can be filled in at most `A * 2 ^ n` ways.  Then `SmallTail` holds with a bound that depends only
on `m`, `A` and `K`, and tends to zero as `K` grows. -/
theorem smallTail_line (m : ℕ) (hm : 0 < m) (A : ℝ≥0) :
    ∃ η : ℕ → ℝ≥0, Tendsto η atTop (𝓝 0) ∧
      ∀ {V Ω I ι : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype ι] (e : V → ℤ)
        (adj : V → V → Prop) (R : Rings Ω I) (supp : I → Finset V) (adm : Finset V → Prop)
        (W : ι → Finset V) (left : ι → ℤ) (δ : ℝ) (N : ℕ → ℝ≥0∞), Function.Injective e →
        (∀ u v, adj u v → e v = e u + 1 ∨ e v = e u - 1) → (∀ i, (supp i).Nonempty) →
        (∀ i, ∀ u ∈ supp i, ∀ v ∈ supp i, e v < e u + m) → Function.Injective left →
        (∀ x, ∀ v ∈ W x, left x < e v ∧ e v ≤ left x + m) → (∀ n, N n ≤ A * 2 ^ n) →
        (∀ v, ∑ i, (if v ∈ supp i then hits R δ i else 0) ≤ (1 / 16) ^ m) →
        ∀ K, SmallTail adj R supp adm W δ N K (η K) := by
  refine ⟨tailBound m A, tendsto_tailBound m A, ?_⟩
  intro V Ω I ι _ _ _ _ e adj R supp adm W left δ N he hadj hne hdiam hleft hW hN hρ K y
  classical
  -- the size of the block, the windows that reach `y`, and the probability
  obtain ⟨c, hc⟩ : ∃ c : ℕ × ℕ → ℝ≥0∞, ∀ p, c p =
      (((p.1 + m + p.2 : ℕ) : ℝ≥0) * (A * 2 ^ (p.1 + m + p.2)) : ℝ≥0) := ⟨_, fun _ ↦ rfl⟩
  refine le_trans (Finset.sum_le_sum (g := fun x ↦ ∑' p : ℕ × ℕ,
    c p * ind (left x - p.1 < e y ∧ e y ≤ left x + m + p.2) * (tailProb m K p : ℝ≥0∞))
      fun x _ ↦ ?_) ?_
  · calc _ ≤ ringMean (hits R δ) (fun l ↦ ∑' p : ℕ × ℕ,
            c p * ind (left x - p.1 < e y ∧ e y ≤ left x + m + p.2) *
              ind (Reaches supp e m K (left x) p l)) := by
          refine ringMean_mono fun l ↦ ?_
          split_ifs with h
          · obtain ⟨p, hsub, hbad⟩ := exists_reach (l := l) he hadj (hW x)
            refine le_trans ?_ (ENNReal.le_tsum p)
            rw [ind_pos (mem_reach.1 (hsub h.2)), ind_pos (hbad K h.1.2), mul_one, mul_one, hc]
            have h1 : (block adj supp (W x) l).card ≤ p.1 + m + p.2 :=
              (Finset.card_le_card hsub).trans (card_reach_le he m _ p)
            have h2 : N (block adj supp (W x) l).card ≤ ((A * 2 ^ (p.1 + m + p.2) : ℝ≥0) : ℝ≥0∞) := by
              refine (hN _).trans ?_
              have h3 : (A * 2 ^ (block adj supp (W x) l).card : ℝ≥0) ≤ A * 2 ^ (p.1 + m + p.2) :=
                mul_le_mul_right (pow_le_pow_right₀ one_le_two h1) _
              exact_mod_cast h3
            rw [ENNReal.coe_mul, ENNReal.coe_natCast]
            exact mul_le_mul' (Nat.cast_le.2 h1) h2
          · exact zero_le
      _ = ∑' p : ℕ × ℕ, c p * ind (left x - p.1 < e y ∧ e y ≤ left x + m + p.2) *
            ringProb (hits R δ) (Reaches supp e m K (left x) p) := by
          rw [ringMean_tsum]
          exact tsum_congr fun p ↦ ringMean_mul_left _ _ _
      _ ≤ _ := ENNReal.tsum_le_tsum fun p ↦
          mul_le_mul_right (ringProb_reaches_le he hm hne hdiam hρ K (left x) p) _
  calc _ = ∑' p : ℕ × ℕ, ∑ x, c p * ind (left x - p.1 < e y ∧ e y ≤ left x + m + p.2) *
          (tailProb m K p : ℝ≥0∞) :=
        (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' p : ℕ × ℕ, ((sizeFactor m A p * tailProb m K p : ℝ≥0) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, ENNReal.coe_mul]
        refine mul_le_mul_left ?_ _
        rw [sizeFactor, ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm, hc]
        exact mul_le_mul_left (sum_ind_le hleft m (e y) p) _
    _ = (tailBound m A K : ℝ≥0∞) := (ENNReal.coe_tsum (summable_term m A K)).symm

end FiniteRangeExclusion.Growth.Quiet

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LateTests
public import FiniteRangeExclusion.Growth.Window.Looks

/-!
# Exclusion of finite range has the late heights of growth, on rings

Let `p` be a jump law of finite range with positive drift whose symmetrised law is irreducible.
`ring_means_agree`: look at the height finitely many times, at times of the order `R ^ 3` and at sites at a
distance of the order `R ^ 2`, each time through a Lipschitz function with bounded support of the height minus its
mean, divided by `R`.  Then the mean of the product is nearly the same for the exclusion process with
jump law `p`, divided by its drift, and for the totally asymmetric process, for all large `R` and all rings of even length
that are large enough for `R`.  The start is uniform among the closed paths with the height `0` at the site `0`.

Such a function is a multiple of the difference of two increasing functions (`exists_split`), so
`late_tests` compares the sums over all starts.  A first look at time `0`, through a narrow tent, leaves the starts
with small heights at `0` only, and `ringMean_sub_le` goes from sums over these starts to means.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

/-! ### A Lipschitz function as a difference of two increasing ones -/

/-- The number in `[-A, A]` that is nearest to `u`. -/
noncomputable def clip (A u : ℝ) : ℝ :=
  max (-A) (min u A)

section Clip

variable {A Λ : ℝ} {φ : ℝ → ℝ}

theorem clip_low (hA : 0 ≤ A) {u : ℝ} (hu : u ≤ -A) : clip A u = -A := by
  rw [clip, min_eq_left (by linarith), max_eq_left hu]

theorem clip_high (hA : 0 ≤ A) {u : ℝ} (hu : A ≤ u) : clip A u = A := by
  rw [clip, min_eq_right hu, max_eq_right (by linarith)]

theorem clip_step {u v : ℝ} (huv : u ≤ v) :
    0 ≤ clip A v - clip A u ∧ clip A v - clip A u ≤ v - u := by
  unfold clip
  rcases le_total u A with h1 | h1 <;> rcases le_total v A with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    rcases le_total (-A) u with h3 | h3 <;> rcases le_total (-A) v with h4 | h4
    · rw [max_eq_right h3, max_eq_right h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right h3, max_eq_left h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h3, max_eq_right h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h3, max_eq_left h4]
      exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left h1, min_eq_right h2]
    rcases le_total (-A) u with h3 | h3 <;> rcases le_total (-A) A with h4 | h4
    · rw [max_eq_right h3, max_eq_right h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right h3, max_eq_left h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h3, max_eq_right h4]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h3, max_eq_left h4]
      exact ⟨by linarith, by linarith⟩
  · have h3 : u = v := le_antisymm huv (h2.trans h1)
    rw [h3, sub_self, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [min_eq_right h1, min_eq_right h2, sub_self]
    exact ⟨le_rfl, sub_nonneg.2 huv⟩

/-- A function with support in `[-A, A]` depends on the clipped argument only. -/
theorem test_clip (hA : 0 ≤ A) (h0 : ∀ u, A ≤ |u| → φ u = 0) (u : ℝ) : φ (clip A u) = φ u := by
  rcases le_total u (-A) with h1 | h1
  · rw [clip_low hA h1, h0 (-A) (by rw [abs_neg]; exact le_abs_self A),
      h0 u (by linarith [neg_abs_le u])]
  · rcases le_total A u with h2 | h2
    · rw [clip_high hA h2, h0 A (le_abs_self A), h0 u (h2.trans (le_abs_self u))]
    · rw [clip, min_eq_left h2, max_eq_right h1]

/-- An increasing function from `0` to `1`; the difference for `φ` and for `0` is `φ / (2 Λ A)`. -/
noncomputable def climbing (A Λ : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Λ * (clip A u + A) + φ u) / (2 * Λ * A)

theorem climbing_step (hA : 0 < A) (hΛ : 0 < Λ) (h0 : ∀ u, A ≤ |u| → φ u = 0)
    (hφ : ∀ u v, |φ u - φ v| ≤ Λ * |u - v|) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ climbing A Λ φ v - climbing A Λ φ u ∧
      climbing A Λ φ v - climbing A Λ φ u ≤ (v - u) / A := by
  obtain ⟨h1, h2⟩ := clip_step (A := A) huv
  have h3 := hφ (clip A v) (clip A u)
  rw [test_clip hA.le h0, test_clip hA.le h0, abs_of_nonneg h1] at h3
  have h4 := abs_le.1 h3
  have h5 := mul_le_mul_of_nonneg_left h2 hΛ.le
  have hc : 0 < 2 * Λ * A := by positivity
  have e : climbing A Λ φ v - climbing A Λ φ u =
      (Λ * (clip A v - clip A u) + (φ v - φ u)) / (2 * Λ * A) := by
    rw [climbing, climbing, ← sub_div]
    congr 1
    ring
  rw [e]
  refine ⟨div_nonneg (by linarith [h4.1]) hc.le, (div_le_div_iff₀ hc hA).2 ?_⟩
  have h6 : Λ * (clip A v - clip A u) + (φ v - φ u) ≤ 2 * Λ * (v - u) := by linarith [h4.2]
  calc (Λ * (clip A v - clip A u) + (φ v - φ u)) * A ≤ 2 * Λ * (v - u) * A :=
        mul_le_mul_of_nonneg_right h6 hA.le
    _ = (v - u) * (2 * Λ * A) := by ring

theorem climbing_slope (hA : 1 ≤ A) (hΛ : 0 < Λ) (h0 : ∀ u, A ≤ |u| → φ u = 0)
    (hφ : ∀ u v, |φ u - φ v| ≤ Λ * |u - v|) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    Slope a (A * R) (A / R) fun y : ℤ ↦ climbing A Λ φ (((y : ℝ) - a) / R) := by
  have A0 : 0 < A := one_pos.trans_le hA
  constructor
  · intro y y' e
    have h1 : ((y : ℝ) - a) / R ≤ ((y' : ℝ) - a) / R := by
      have h2 : (y : ℝ) ≤ y' := Int.cast_le.2 e
      exact (div_le_div_iff_of_pos_right hR).2 (by linarith)
    exact sub_nonneg.1 (climbing_step A0 hΛ h0 hφ h1).1
  · intro y hy
    have h1 : ((y : ℝ) - a) / R ≤ -A := (div_le_iff₀ hR).2 (by linarith)
    change (Λ * (clip A (((y : ℝ) - a) / R) + A) + φ (((y : ℝ) - a) / R)) / (2 * Λ * A) = 0
    rw [clip_low A0.le h1, h0 _ (by linarith [neg_abs_le (((y : ℝ) - a) / R)]), neg_add_cancel,
      mul_zero, add_zero, zero_div]
  · intro y hy
    have h1 : A ≤ ((y : ℝ) - a) / R := (le_div_iff₀ hR).2 (by linarith)
    change (Λ * (clip A (((y : ℝ) - a) / R) + A) + φ (((y : ℝ) - a) / R)) / (2 * Λ * A) = 1
    rw [clip_high A0.le h1, h0 _ (h1.trans (le_abs_self _)), add_zero]
    have hc : 2 * Λ * A ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hc]
    ring
  · intro y
    have h1 : ((y : ℝ) - a) / R ≤ (((y + 1 : ℤ) : ℝ) - a) / R := by
      rw [Int.cast_add, Int.cast_one]
      exact (div_le_div_iff_of_pos_right hR).2 (by linarith)
    refine (climbing_step A0 hΛ h0 hφ h1).2.trans ?_
    have h2 : (((y + 1 : ℤ) : ℝ) - a) / R - ((y : ℝ) - a) / R = 1 / R := by
      rw [← sub_div, Int.cast_add, Int.cast_one]
      congr 1
      ring
    rw [h2]
    refine (div_le_self (by positivity) hA).trans ?_
    exact (div_le_div_iff_of_pos_right hR).2 hA

end Clip

/-- A look through a Lipschitz function with support in `[-A, A]`, at a site at a distance of at most
`A * R ^ 2`. -/
structure Look.Fits (A Λ : ℝ) (r : Look) : Prop where
  wait_nonneg : 0 ≤ r.wait
  near : ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2
  lipschitz : ∀ u v, |r.test u - r.test v| ≤ Λ * |u - v|
  zero : ∀ u, A ≤ |u| → r.test u = 0

namespace Look.Fits

variable {A Λ : ℝ} {r : Look}

theorem mono (h : r.Fits A Λ) {Λ' : ℝ} (e : Λ ≤ Λ') : r.Fits A Λ' where
  wait_nonneg := h.wait_nonneg
  near := h.near
  lipschitz u v := (h.lipschitz u v).trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  zero := h.zero

theorem tame (h : r.Fits A Λ) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) : r.Tame (2 * Λ * A + 1) Λ where
  wait_nonneg := h.wait_nonneg
  bound u := by
    have h0 : 0 ≤ Λ * A := mul_nonneg hΛ hA
    rcases le_total A |u| with h1 | h1
    · rw [h.zero u h1, abs_zero]
      linarith
    · have h2 := h.lipschitz u A
      have h3 : |u - A| ≤ 2 * A := by
        have h4 := abs_le.1 h1
        exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
      have h5 := mul_le_mul_of_nonneg_left h3 hΛ
      rw [h.zero A (le_abs_self A), sub_zero] at h2
      linarith
  lipschitz := h.lipschitz

/-- **One look is a multiple of the difference of two increasing functions.** -/
theorem exists_split (h : r.Fits A Λ) (hA : 1 ≤ A) (hΛ : 0 < Λ) {R : ℝ} (hR : 1 ≤ R) (s : ℝ) :
    ∃ F F' : Front → ℝ, ReadsBoth A R s F F' ∧
      ∀ f, 2 * Λ * A * (F f - F' f) = r.value R s f := by
  have R0 : 0 < R := one_pos.trans_le hR
  have hc : 2 * Λ * A ≠ 0 := by positivity
  refine ⟨_, _, ⟨r.site R, fun y ↦ climbing A Λ r.test (((y : ℝ) - s * R ^ 3 / 2) / R),
    fun y ↦ climbing A Λ (fun _ ↦ 0) (((y : ℝ) - s * R ^ 3 / 2) / R), h.near R hR,
    climbing_slope hA hΛ h.zero h.lipschitz R0 _,
    climbing_slope hA hΛ (fun _ _ ↦ rfl) (fun u v ↦ by
      rw [sub_self, abs_zero]
      exact mul_nonneg hΛ.le (abs_nonneg _)) R0 _, rfl, rfl⟩, fun f ↦ ?_⟩
  change 2 * Λ * A * (climbing A Λ r.test ((((f (r.site R) : ℤ) : ℝ) - s * R ^ 3 / 2) / R) -
    climbing A Λ (fun _ ↦ 0) ((((f (r.site R) : ℤ) : ℝ) - s * R ^ 3 / 2) / R)) =
      r.test ((((f (r.site R) : ℤ) : ℝ) - s * R ^ 3 / 2) / R)
  rw [climbing, climbing, ← sub_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hc]
  ring

end Look.Fits

theorem ReadsBoth.abs_sub_le {A R s : ℝ} {F F' : Front → ℝ} (h : ReadsBoth A R s F F') (f : Front) :
    |F f - F' f| ≤ 1 := by
  obtain ⟨x, g, g', -, hg, hg', rfl, rfl⟩ := h
  exact hg.abs_sub_le_one hg' _

/-- **A product of looks is a multiple of a chain of differences** of increasing functions. -/
theorem exists_pairs {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 0 < Λ) {R : ℝ} (hR : 1 ≤ R) :
    ∀ (P : List Look) (r : Look) (s : ℝ), r.Fits A Λ → (∀ r' ∈ P, r'.Fits A Λ) →
      ∃ (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) (G G' : Front → ℝ),
        ReadsPairs A R s (P.map Look.wait) L G G' ∧
          ∀ (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ), (∀ v, 0 ≤ q v) → ∀ h : RingHeight N,
            (2 * Λ * A) ^ (P.length + 1) * Sign.chain (exclusionRings N q).gen
              (pull N (differences L)) (fun h ↦ G (unroll h) - G' (unroll h)) h =
                r.value R s (unroll h) * (exclusionRings N q).later (plan N R s P) 1 h := by
  intro P
  induction P with
  | nil =>
    intro r s hr _
    obtain ⟨F, F', h1, h2⟩ := hr.exists_split hA hΛ hR s
    refine ⟨[], F, F', ⟨rfl, h1⟩, fun N _ q _ h ↦ ?_⟩
    change (2 * Λ * A) ^ (0 + 1) * (F (unroll h) - F' (unroll h)) = r.value R s (unroll h) * 1
    rw [zero_add, pow_one, mul_one, h2]
  | cons r' P ih =>
    intro r s hr hP
    obtain ⟨F, F', h1, h2⟩ := hr.exists_split hA hΛ hR s
    obtain ⟨L, G, G', h3, h4⟩ := ih r' (s + r'.wait) (hP r' List.mem_cons_self)
      fun r'' h ↦ hP r'' (List.mem_cons_of_mem r' h)
    refine ⟨(F, F', r'.wait * R ^ 3) :: L, G, G', ⟨F, F', L, rfl, h1, h3⟩, fun N _ q hq h ↦ ?_⟩
    have waits : ∀ γ ∈ P.map Look.wait, 0 ≤ γ := by
      intro γ hγ
      obtain ⟨r'', h5, rfl⟩ := List.mem_map.1 hγ
      exact (hP r'' (List.mem_cons_of_mem r' h5)).wait_nonneg
    have bG : (exclusionRings N q).Tame fun h : RingHeight N ↦ G (unroll h) - G' (unroll h) := by
      obtain ⟨s', h5⟩ := h3.last
      exact Rings.tame_of_bounded fun h ↦ h5.abs_sub_le (unroll h)
    have bL : ∀ e ∈ pull N (differences ((F, F', r'.wait * R ^ 3) :: L)), Sign.Bdd e.1 := by
      intro e he
      obtain ⟨e1, h5, rfl⟩ := List.mem_map.1 he
      obtain ⟨e2, h6, rfl⟩ := List.mem_map.1 h5
      rcases List.mem_cons.1 h6 with rfl | h6
      · exact ⟨1, fun h ↦ h1.abs_sub_le (unroll h)⟩
      · obtain ⟨⟨s', h7⟩, -⟩ := h3.mem (zero_le_one.trans hR) waits e2 h6
        exact ⟨1, fun h ↦ h7.abs_sub_le (unroll h)⟩
    have h5 := Rings.chain_cons bG (fun h : RingHeight N ↦ F (unroll h) - F' (unroll h), r'.wait * R ^ 3)
      (pull N (differences L)) (fun e he ↦ bL e (List.mem_cons_of_mem _ he)) h
    have h6 : (fun g : RingHeight N ↦ (2 * Λ * A) ^ (P.length + 1) *
        Sign.chain (exclusionRings N q).gen (pull N (differences L))
          (fun h ↦ G (unroll h) - G' (unroll h)) g) =
        fun g ↦ r'.value R (s + r'.wait) (unroll g) *
          (exclusionRings N q).later (plan N R (s + r'.wait) P) 1 g := funext (h4 N q hq)
    have h7 := Rings.semi_mul_left (exclusionRings N q) (r'.wait * R ^ 3) ((2 * Λ * A) ^ (P.length + 1))
      (Sign.chain (exclusionRings N q).gen (pull N (differences L))
        fun h ↦ G (unroll h) - G' (unroll h)) h
    rw [h6] at h7
    have h8 : (exclusionRings N q).later (plan N R s (r' :: P)) 1 h =
        (exclusionRings N q).semi (r'.wait * R ^ 3) (fun g ↦ r'.value R (s + r'.wait) (unroll g) *
          (exclusionRings N q).later (plan N R (s + r'.wait) P) 1 g) h := rfl
    rw [h8, h7, ← h2 (unroll h), List.length_cons, pow_succ]
    refine (congrArg ((2 * Λ * A) ^ (P.length + 1) * (2 * Λ * A) * ·) h5).trans ?_
    ring

/-! ### A tent -/

/-- The tent of height one over `[-δ, δ]`. -/
noncomputable def tent (δ u : ℝ) : ℝ :=
  max (1 - |u| / δ) 0

theorem tent_nonneg (δ u : ℝ) : 0 ≤ tent δ u :=
  le_max_right _ _

theorem tent_zero {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) : tent δ u = 0 :=
  max_eq_right (sub_nonpos.2 ((one_le_div hδ).2 hu))

theorem half_le_tent {δ u : ℝ} (hδ : 0 < δ) (hu : |u| ≤ δ / 2) : 1 / 2 ≤ tent δ u := by
  refine le_trans ?_ (le_max_left _ _)
  have h1 : |u| / δ ≤ 1 / 2 := (div_le_iff₀ hδ).2 (by linarith)
  linarith

theorem tent_lipschitz {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) : |tent δ u - tent δ v| ≤ 1 / δ * |u - v| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - |u| / δ - (1 - |v| / δ) = 1 / δ * (|v| - |u|) := by ring
  rw [e, abs_mul, abs_of_pos (one_div_pos.2 hδ), abs_sub_comm u v]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le v u) (one_div_pos.2 hδ).le

/-- A lower bound for the sum of the values of a wide tent at the even numbers. -/
theorem le_sum_tent {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {D : ℕ} (hD : δ * R ≤ D) :
    δ * R / 8 ≤ ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then tent δ ((v : ℝ) / R) else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊δ * R / 4⌋₊ := ⟨_, rfl⟩
  have hδR : 0 < δ * R := mul_pos hδ hR
  have n1 : (n : ℝ) ≤ δ * R / 4 := by
    rw [hn]
    exact Nat.floor_le (by linarith)
  have n2 : δ * R / 4 < n + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one _
  have inj : Set.InjOn (fun k : ℕ ↦ 2 * (k : ℤ)) (range (n + 1)) := fun a _ b _ e ↦ by
    change 2 * (a : ℤ) = 2 * (b : ℤ) at e
    omega
  have sub : (range (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ)) ⊆ Icc (-(D : ℤ)) D := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have h1 : (k : ℝ) ≤ n := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h2 : (2 * k : ℝ) ≤ D := by linarith
    have h3 : 2 * k ≤ D := by exact_mod_cast h2
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h1 : ∑ v ∈ (range (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ)),
      (if Even v then tent δ ((v : ℝ) / R) else 0) ≤
        ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then tent δ ((v : ℝ) / R) else 0 :=
    sum_le_sum_of_subset_of_nonneg sub fun v _ _ ↦ by
      split_ifs
      · exact tent_nonneg _ _
      · exact le_rfl
  refine le_trans ?_ h1
  rw [sum_image inj]
  have h2 : ∀ k ∈ range (n + 1),
      (1 / 2 : ℝ) ≤ if Even (2 * (k : ℤ)) then tent δ (((2 * (k : ℤ) : ℤ) : ℝ) / R) else 0 := by
    intro k hk
    rw [if_pos (even_two_mul _)]
    refine half_le_tent hδ ?_
    have h3 : (k : ℝ) ≤ n := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hR).2 (by linarith)
  refine le_trans ?_ (sum_le_sum h2)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith

/-! ### The comparison -/

/-- `late_tests` with the first pair as a member of the list. -/
theorem late_list {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A : ℝ} (hA : 0 < A) {γ₀ : ℝ} {Γ : List ℝ} (h0 : 0 ≤ γ₀)
    (hΓ : ∀ γ ∈ Γ, 0 ≤ γ) {G G' : ℝ → Front → ℝ} {L : ℝ → List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (h : ∀ R, 1 ≤ R → ReadsPairs A R 0 (γ₀ :: Γ) (L R) (G R) (G' R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * (∑' h, Sign.chain (exclusionRings N ((Loops.drift p)⁻¹ • p)).gen
            (pull N (differences (L R))) (fun h ↦ G R (unroll h) - G' R (unroll h)) h -
          ∑' h, Sign.chain (grow N) (pull N (differences (L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h)| ≤ ε * R := by
  have h1 : ∀ R : ℝ, ∃ (F F' : Front → ℝ) (L' : List ((Front → ℝ) × (Front → ℝ) × ℝ)),
      1 ≤ R → L R = (F, F', γ₀ * R ^ 3) :: L' := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨F, F', L', e, -⟩ := h R hR
      exact ⟨F, F', L', fun _ ↦ e⟩
    · exact ⟨0, 0, [], fun a ↦ absurd a hR⟩
  choose F F' L' e using h1
  obtain ⟨R₀, h2, h3⟩ := late_tests hp hd hirr hA h0 hΓ (F := F) (F' := F') (L := L') (G := G) (G' := G')
    (fun R hR ↦ by
      rw [← e R hR]
      exact h R hR) hε
  refine ⟨R₀, h2, fun R hR ↦ ?_⟩
  rw [e R (h2.trans hR)]
  exact h3 R hR

/-- **Exclusion of finite range has the late heights of growth**, on rings. -/
theorem ring_means_agree {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 0 < Λ) {P : List Look}
    (hP : ∀ r ∈ P, r.Fits A Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |ringMean N ((Loops.drift p)⁻¹ • p) R P - ringMean N (Finsupp.single 1 1) R P| ≤ ε := by
  rcases P with _ | ⟨r₁, P⟩
  · refine ⟨1, le_rfl, fun R _ ↦ ⟨0, fun N _ _ _ ↦ ?_⟩⟩
    have e : ringMean N ((Loops.drift p)⁻¹ • p) R [] = ringMean N (Finsupp.single 1 1) R [] := rfl
    rw [e, sub_self, abs_zero]
    exact hε.le
  have A0 : 0 < A := one_pos.trans_le hA
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * Λ * A + 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by
    rw [hB]
    linarith [mul_pos (mul_pos two_pos hΛ) A0]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (r₁ :: P).length * B ^ (r₁ :: P).length := ⟨_, rfl⟩
  have C0 : 0 ≤ C * Λ := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans B1) _)) hΛ.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (4 * (C * Λ + 1))) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (by positivity)
  have δ1 : δ ≤ 1 := by
    rw [hδ]
    exact min_le_left _ _
  have δ2 : C * Λ * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (C * Λ + 1)) := by
      rw [hδ]
      exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  -- the first look goes through a narrow tent
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = max Λ (1 / δ) := ⟨_, rfl⟩
  have Λ1 : Λ ≤ Λ' := by
    rw [hΛ']
    exact le_max_left _ _
  have Λ2 : 1 / δ ≤ Λ' := by
    rw [hΛ']
    exact le_max_right _ _
  have Λ0 : 0 < Λ' := hΛ.trans_le Λ1
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Look, r₀ = ⟨0, fun _ ↦ 0, tent δ⟩ := ⟨_, rfl⟩
  have fit₀ : r₀.Fits A Λ' := by
    rw [hr₀]
    refine ⟨le_rfl, fun R _ ↦ ?_, fun u v ↦ (tent_lipschitz δ0 u v).trans
      (mul_le_mul_of_nonneg_right Λ2 (abs_nonneg _)), fun u hu ↦ tent_zero δ0 (δ1.trans (hA.trans hu))⟩
    change |((0 : ℤ) : ℝ)| ≤ A * R ^ 2
    rw [Int.cast_zero, abs_zero]
    positivity
  have val₀ : ∀ (R : ℝ) (f : Front), r₀.value R 0 f = tent δ (((f 0 : ℤ) : ℝ) / R) := by
    intro R f
    rw [hr₀]
    change tent δ ((((f 0 : ℤ) : ℝ) - 0 * R ^ 3 / 2) / R) = _
    rw [zero_mul, zero_div, sub_zero]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * Λ' * A) ^ ((r₁ :: P).length + 1) := ⟨_, rfl⟩
  have M0 : 0 < M := by
    rw [hM]
    positivity
  have pairs : ∀ R : ℝ, ∃ (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) (G G' : Front → ℝ), 1 ≤ R →
      ReadsPairs A R 0 ((r₁ :: P).map Look.wait) L G G' ∧
        ∀ (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ), (∀ v, 0 ≤ q v) → ∀ h : RingHeight N,
          M * Sign.chain (exclusionRings N q).gen
            (pull N (differences L)) (fun h ↦ G (unroll h) - G' (unroll h)) h =
              r₀.value R 0 (unroll h) *
                (exclusionRings N q).later (plan N R 0 (r₁ :: P)) 1 h := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨L, G, G', h1⟩ := exists_pairs hA Λ0 hR (r₁ :: P) r₀ 0 fit₀ fun r hr ↦ (hP r hr).mono Λ1
      rw [← hM] at h1
      exact ⟨L, G, G', fun _ ↦ h1⟩
    · exact ⟨[], 0, 0, fun a ↦ absurd a hR⟩
  choose L G G' hL using pairs
  have ε' : 0 < ε / 2 * (δ / 8) / M := by positivity
  obtain ⟨R₀, h1, h2⟩ := late_list hp hd hirr A0 (hP r₁ List.mem_cons_self).wait_nonneg
    (Γ := P.map Look.wait) (fun γ hγ ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hγ
      exact (hP r (List.mem_cons_of_mem r₁ hr)).wait_nonneg)
    (fun R hR ↦ (hL R hR).1) ε'
  refine ⟨R₀, h1, fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := h1.trans hR
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨N₀, h3⟩ := h2 R hR
  refine ⟨max N₀ 3, fun N _ hN he ↦ ?_⟩
  have N2 : 2 < N := (le_max_right N₀ 3).trans hN
  have h4 := h3 N ((le_max_left _ _).trans hN) he
  rw [← gen_exclusion_single N2] at h4
  have s0 := shapes_pos he
  have hq : ∀ v, 0 ≤ ((Loops.drift p)⁻¹ • p) v := fun v ↦ by
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  have key : ∀ q : ℤ →₀ ℝ, (∀ v, 0 ≤ q v) → ∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) *
      (exclusionRings N q).later (plan N R 0 (r₁ :: P)) 1 h =
        M * ∑' h : RingHeight N, Sign.chain (exclusionRings N q).gen (pull N (differences (L R)))
          (fun h ↦ G R (unroll h) - G' R (unroll h)) h := by
    intro q hq
    rw [← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    rw [(hL R R1).2 N q hq h, val₀, unroll_zero]
  have hY : |∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) *
      (exclusionRings N ((Loops.drift p)⁻¹ • p)).later (plan N R 0 (r₁ :: P)) 1 h -
        ∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) *
          (exclusionRings N (Finsupp.single 1 1)).later (plan N R 0 (r₁ :: P)) 1 h| ≤
            ε / 2 * (δ * R / 8) * shapes N := by
    rw [key _ hq, key _ single_nonneg, ← mul_sub, abs_mul, abs_of_pos M0]
    rw [abs_mul, abs_of_pos (inv_pos.2 s0), inv_mul_le_iff₀ s0] at h4
    refine (mul_le_mul_of_nonneg_left h4 M0.le).trans (le_of_eq ?_)
    have e : M * (ε / 2 * (δ / 8) / M) = ε / 2 * (δ / 8) := mul_div_cancel₀ _ M0.ne'
    linear_combination shapes N * R * e
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈δ * R⌉₊ := ⟨_, rfl⟩
  have hD' : δ * R ≤ D := by
    rw [hD]
    exact Nat.le_ceil _
  have h5 := ringMean_sub_le he hq single_nonneg B1 hΛ.le (P := r₁ :: P) (fun r hr ↦ by
    rw [hB]
    exact (hP r hr).tame A0.le hΛ.le) R0 hD' (a := fun v : ℤ ↦ tent δ ((v : ℝ) / R))
    (fun v ↦ tent_nonneg _ _) (fun v hv ↦ tent_zero δ0 (by
      rw [abs_div, abs_of_pos R0]
      exact ((le_div_iff₀ R0).2 hv.le))) rfl hY
  have h6 := le_sum_tent δ0 R0 hD'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then tent δ ((v : ℝ) / R) else 0 :=
    ⟨_, rfl⟩
  rw [← hμ] at h5 h6
  have μ0 : 0 < μ := (by positivity : 0 < δ * R / 8).trans_le h6
  rw [← hC] at h5
  refine le_of_mul_le_mul_left (h5.trans ?_) μ0
  have h7 := mul_le_mul_of_nonneg_left h6 (half_pos hε).le
  have h8 := mul_le_mul_of_nonneg_left δ2 μ0.le
  linarith

end FiniteRangeExclusion.Growth.Window

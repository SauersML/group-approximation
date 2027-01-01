/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Ring
public import FiniteRangeExclusion.Growth.Window.LatePairs
public import FiniteRangeExclusion.Growth.Window.LineTests
public import FiniteRangeExclusion.Growth.Window.MovesLose
public import FiniteRangeExclusion.Growth.Window.RingCount

/-!
# Exclusion of finite range follows growth at late times

Let `p` be a jump law of finite range with positive drift whose symmetrised law is irreducible.  The
theorem `late_tests` compares two processes on a ring: the exclusion process with jump law `p`, divided
by its drift, and growth at local minima, the totally asymmetric process.  Both start from all closed
paths with weight `1`, so the shape of the start has the uniform law and the height at `0` is counted.
At finitely many times of the order `R ^ 3` one reads heights at sites at a distance of the order `R ^ 2`,
each by the difference of two functions that increase from `0` to `1` within the distance `A * R` of the
mean height, in steps of at most `A / R`.  The two correlations, divided by the number of shapes, differ by
at most `ε * R` for every `ε > 0`, for all large `R` and all rings of even length that are large enough for
`R`.

Nothing is assumed about the limit of either process.  This is `exclusion_follows_growth` together with
its one hypothesis, that window moves do not matter: that is proved here by `J_sub_mean_le`, which
bounds what they change by the sum over all pairs of heights, and by `exists_pairLoss`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Matrix Topology

namespace FiniteRangeExclusion.Growth.Window

open Rings (diff pick words)
open Sign (Bdd Factor J)

/-- Two functions that read the same height at the time `s * R ^ 3`, on the scale `R`. -/
def ReadsBoth (A R s : ℝ) (F F' : Front → ℝ) : Prop :=
  ∃ (x : ℤ) (f f' : ℤ → ℝ), |(x : ℝ)| ≤ A * R ^ 2 ∧ Slope (s * R ^ 3 / 2) (A * R) (A / R) f ∧
    Slope (s * R ^ 3 / 2) (A * R) (A / R) f' ∧ (F = fun h ↦ f (h x)) ∧ F' = fun h ↦ f' (h x)

/-- The functions of a chain of differences, each at its time, on the scale `R`. -/
def ReadsPairs (A R : ℝ) : ℝ → List ℝ → List ((Front → ℝ) × (Front → ℝ) × ℝ) → (Front → ℝ) →
    (Front → ℝ) → Prop
  | s, [], L, G, G' => L = [] ∧ ReadsBoth A R s G G'
  | s, γ :: Γ, L, G, G' => ∃ (F F' : Front → ℝ) (L' : List ((Front → ℝ) × (Front → ℝ) × ℝ)),
      L = (F, F', γ * R ^ 3) :: L' ∧ ReadsBoth A R s F F' ∧ ReadsPairs A R (s + γ) Γ L' G G'

section Reading

variable {A R s : ℝ} {F F' G G' : Front → ℝ}

theorem ReadsBoth.left (h : ReadsBoth A R s F F') : Reads A R s F := by
  obtain ⟨x, f, f', hx, hf, -, e, -⟩ := h
  exact ⟨x, f, hx, hf, e⟩

theorem ReadsBoth.right (h : ReadsBoth A R s F F') : Reads A R s F' := by
  obtain ⟨x, f, f', hx, -, hf', -, e⟩ := h
  exact ⟨x, f', hx, hf', e⟩

theorem Reads.climb (h : Reads A R s F) : ∃ (S : Finset ℤ) (D : ℕ), LocalClimb S D F := by
  obtain ⟨x, f, -, hf, rfl⟩ := h
  obtain ⟨D, hD⟩ := exists_nat_ge (|s * R ^ 3 / 2| + A * R + |(x : ℝ)|)
  exact ⟨{x}, D, hf.climb (mem_singleton_self x) hD⟩

theorem ReadsPairs.length : ∀ {Γ : List ℝ} {s : ℝ} {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)},
    ReadsPairs A R s Γ L G G' → L.length = Γ.length := by
  intro Γ
  induction Γ with
  | nil =>
    intro s L h
    obtain ⟨rfl, -⟩ := h
    rfl
  | cons γ Γ ih =>
    intro s L h
    obtain ⟨F, F', L', rfl, -, h⟩ := h
    rw [List.length_cons, List.length_cons, ih h]

/-- The last two functions. -/
theorem ReadsPairs.last : ∀ {Γ : List ℝ} {s : ℝ} {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)},
    ReadsPairs A R s Γ L G G' → ∃ s', ReadsBoth A R s' G G' := by
  intro Γ
  induction Γ with
  | nil =>
    intro s L h
    obtain ⟨-, h1⟩ := h
    exact ⟨s, h1⟩
  | cons γ Γ ih =>
    intro s L h
    obtain ⟨F, F', L', rfl, -, h⟩ := h
    exact ih h

theorem ReadsPairs.mem (hR : 0 ≤ R) : ∀ {Γ : List ℝ}, (∀ γ ∈ Γ, 0 ≤ γ) →
    ∀ {s : ℝ} {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)}, ReadsPairs A R s Γ L G G' →
      ∀ e ∈ L, (∃ s', ReadsBoth A R s' e.1 e.2.1) ∧ 0 ≤ e.2.2 := by
  intro Γ
  induction Γ with
  | nil =>
    intro _ s L h e he
    obtain ⟨rfl, -⟩ := h
    exact absurd he List.not_mem_nil
  | cons γ Γ ih =>
    intro hΓ s L h e he
    obtain ⟨F, F', L', rfl, h1, h⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨⟨s, h1⟩, mul_nonneg (hΓ γ List.mem_cons_self) (pow_nonneg hR 3)⟩
    · exact ih (fun γ' h' ↦ hΓ γ' (List.mem_cons_of_mem γ h')) h e he

theorem length_words : ∀ {n : ℕ}, ∀ w ∈ words n, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [List.mem_singleton.1 hw]
    rfl
  | succ n ih =>
    intro w hw
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      rw [List.length_cons, ih v hv]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      rw [List.length_cons, ih v hv]

/-- Each choice of one function from every pair is a chain of increasing functions. -/
theorem ReadsPairs.pick : ∀ {Γ : List ℝ} {s : ℝ} {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)},
    ReadsPairs A R s Γ L G G' → ∀ w : List Bool, w.length = Γ.length →
      ReadsAll A R s Γ (Rings.pick w L) G ∧ ReadsAll A R s Γ (Rings.pick w L) G' := by
  intro Γ
  induction Γ with
  | nil =>
    intro s L h w hw
    obtain ⟨rfl, h⟩ := h
    obtain rfl := List.eq_nil_of_length_eq_zero hw
    exact ⟨⟨rfl, h.left⟩, ⟨rfl, h.right⟩⟩
  | cons γ Γ ih =>
    intro s L h w hw
    obtain ⟨F, F', L', rfl, h1, h⟩ := h
    cases w with
    | nil => exact absurd hw (Nat.succ_ne_zero Γ.length).symm
    | cons b w =>
      have hw1 : w.length = Γ.length := by
        rw [List.length_cons, List.length_cons] at hw
        omega
      obtain ⟨h2, h3⟩ := ih h w hw1
      have h4 : Reads A R s (cond b F' F) := by
        cases b
        · exact h1.left
        · exact h1.right
      exact ⟨⟨cond b F' F, _, rfl, h4, h2⟩, ⟨cond b F' F, _, rfl, h4, h3⟩⟩

end Reading

/-! ### On a ring -/

section Ring

variable {N : ℕ}

/-- Pairs of functions of fronts, read as functions of closed paths. -/
def pullPairs (N : ℕ) (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) :
    List ((RingHeight N → ℝ) × (RingHeight N → ℝ) × ℝ) :=
  L.map fun e ↦ (fun h ↦ e.1 (unroll h), fun h ↦ e.2.1 (unroll h), e.2.2)

theorem pick_pullPairs : ∀ (w : List Bool) (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)),
    pick w (pullPairs N L) = pull N (pick w L) := by
  intro w
  induction w with
  | nil => exact fun L ↦ rfl
  | cons b w ih =>
    intro L
    cases L with
    | nil => rfl
    | cons e L =>
      have h : pick w (pullPairs N L) = pull N (pick w L) := ih L
      cases b
      · exact congrArg (List.cons ((fun h : RingHeight N ↦ e.1 (unroll h)), e.2.2)) h
      · exact congrArg (List.cons ((fun h : RingHeight N ↦ e.2.1 (unroll h)), e.2.2)) h

theorem diff_pullPairs (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) :
    diff (pullPairs N L) = pull N (differences L) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    exact congrArg (List.cons ((fun h : RingHeight N ↦ e.1 (unroll h) - e.2.1 (unroll h)), e.2.2)) ih

variable [NeZero N]

theorem LocalClimb.climbs {S : Finset ℤ} {D : ℕ} {F : Front → ℝ} (hF : LocalClimb S D F) :
    Climbs fun h : RingHeight N ↦ F (unroll h) :=
  ⟨hF.comp_mono, fun h ↦ hF.nonneg (unroll h), fun h ↦ hF.le_one (unroll h), hF.summable_factor⟩

theorem LocalClimb.level {S : Finset ℤ} {D : ℕ} {F : Front → ℝ} (hF : LocalClimb S D F) :
    Level (fun _ ↦ 1) front fun h : RingHeight N ↦ F (unroll h) :=
  ⟨⟨hF.climbs.bdd, hF.comp_mono, fun h ↦ hF.nonneg (unroll h)⟩, fun h ↦ hF.le_one (unroll h), by
    simpa only [one_mul] using hF.summable_last (N := N)⟩

/-- The sum of the squares of the difference of two functions that read the same height. -/
theorem ReadsBoth.sum_sq_le (he : Even N) {A R s : ℝ} {F F' : Front → ℝ} (h : ReadsBoth A R s F F')
    {D : ℕ} (hD : A * R + 2 ≤ D) :
    (Summable fun h : RingHeight N ↦ (F (unroll h) - F' (unroll h)) ^ 2) ∧
      ∑' h : RingHeight N, (F (unroll h) - F' (unroll h)) ^ 2 ≤ (2 * D + 1) * shapes N := by
  obtain ⟨x, f, f', -, hf, hf', rfl, rfl⟩ := h
  exact site_sum_le he (E := fun h : RingHeight N ↦ f (unroll h x) - f' (unroll h x)) (x := x)
    (b := s * R ^ 3 / 2) (K := A * R) (fun h ↦ hf.abs_sub_le_one hf' _)
    (fun h hh ↦ hf.sub_eq_zero hf' hh) hD

/-- **Window moves change `J` by at most the losses of all pairs, and only in one direction.** -/
theorem J_window {m : ℕ} (hN : m + 1 < N) (hN' : 2 < N) {M : ℝ} (hM : 0 ≤ M)
    {l : List ((Front → ℝ) × ℝ)} (hl : l ≠ []) {G : Front → ℝ}
    (hG : ∃ (S : Finset ℤ) (D : ℕ), LocalClimb S D G)
    (h : ∀ g ∈ l, (∃ (S : Finset ℤ) (D : ℕ), LocalClimb S D g.1) ∧ 0 ≤ g.2) :
    0 ≤ J (fun _ : RingHeight N ↦ 1) front (grow N) (pull N l) (fun h ↦ G (unroll h)) -
        J (fun _ ↦ 1) front (grow N + M • total N (meanMat m - 1)) (pull N l)
          (fun h ↦ G (unroll h)) ∧
      J (fun _ : RingHeight N ↦ 1) front (grow N) (pull N l) (fun h ↦ G (unroll h)) -
        J (fun _ ↦ 1) front (grow N + M • total N (meanMat m - 1)) (pull N l)
          (fun h ↦ G (unroll h)) ≤
        pairLoss (fun _ ↦ 1) (grow N) (grow N + M • total N (meanMat m - 1))
          (fun h ↦ G (unroll h)) (pull N l) := by
  obtain ⟨S, D, hG⟩ := hG
  have h1 : ∀ p ∈ pull N l, Climbs p.1 ∧ Level (fun _ ↦ 1) front p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨S', D', h2⟩, h3⟩ := h g hg
    exact ⟨h2.climbs, h2.level, h3⟩
  have ne : pull N l ≠ [] := fun e ↦ hl (List.map_eq_nil_iff.1 e)
  have t : Tests (pull N l) fun h : RingHeight N ↦ G (unroll h) :=
    ⟨fun p hp ↦ (h1 p hp).1.factor, fun p hp ↦ (h1 p hp).1.mono, fun p hp ↦ (h1 p hp).1.nonneg,
      fun p hp ↦ (h1 p hp).2.2, hG.climbs.bdd, hG.climbs.mono, hG.climbs.nonneg, hG.summable_last⟩
  have h2 := strong_between hN hN' hM t
  exact ⟨sub_nonneg.2 (h2.1.trans h2.2), J_sub_mean_le hN hN' hM ne hG.level fun p hp ↦
    ⟨(h1 p hp).2.1, (h1 p hp).1.factor, (h1 p hp).2.2⟩⟩

end Ring

/-! ### The comparison at late times -/

theorem neBot_curry {α β : Type*} (l : Filter α) (l' : Filter β) [l.NeBot] [l'.NeBot] :
    (l.curry l').NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : ∀ᶠ _ in l.curry l', False := by
    rw [h]
    exact eventually_bot
  obtain ⟨x, hx⟩ := (eventually_curry_iff.1 h1).exists
  exact hx.exists.choose_spec

/-- **Exclusion of finite range follows growth at late times**, for heights that are summed over all
starts. -/
theorem late_tests {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A : ℝ} (hA : 0 < A) {γ₀ : ℝ} {Γ : List ℝ} (h0 : 0 ≤ γ₀)
    (hΓ : ∀ γ ∈ Γ, 0 ≤ γ) {F F' G G' : ℝ → Front → ℝ}
    {L : ℝ → List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (h : ∀ R, 1 ≤ R → ReadsPairs A R 0 (γ₀ :: Γ) ((F R, F' R, γ₀ * R ^ 3) :: L R) (G R) (G' R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * (∑' h, Sign.chain (exclusionRings N ((Loops.drift p)⁻¹ • p)).gen
            (pull N (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h -
          ∑' h, Sign.chain (grow N) (pull N (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h)| ≤ ε * R := by
  obtain ⟨m, N₁, key⟩ := exclusion_follows_growth.{0} hp hd hirr
  -- the index is the scale `R` together with the length of the ring
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = N₁ + m + 3 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ × ℕ → ℝ, ∀ i, ρ i = max i.1 1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨size, hsize⟩ : ∃ size : ℝ × ℕ → ℕ, ∀ i, size i = 2 * (i.2 + n₀) := ⟨_, fun _ ↦ rfl⟩
  haveI hz : ∀ i, NeZero (size i) := fun i ↦ ⟨by
    rw [hsize]
    omega⟩
  haveI := neBot_curry (atTop : Filter ℝ) (atTop : Filter ℕ)
  have ρ1 : ∀ i, 1 ≤ ρ i := fun i ↦ by
    rw [hρ]
    exact le_max_right _ _
  have ρ0 : ∀ i, 0 < ρ i := fun i ↦ one_pos.trans_le (ρ1 i)
  have he : ∀ i, Even (size i) := fun i ↦ by
    rw [hsize]
    exact even_two_mul _
  have hs : ∀ i, 0 < shapes (size i) := fun i ↦ shapes_pos (he i)
  have reads := fun i ↦ h (ρ i) (ρ1 i)
  have Γ0 : ∀ γ ∈ γ₀ :: Γ, 0 ≤ γ := by
    intro γ hγ
    rcases List.mem_cons.1 hγ with rfl | hγ
    · exact h0
    · exact hΓ γ hγ
  have entries := fun i ↦ (reads i).mem (ρ0 i).le Γ0
  have last := fun i ↦ (reads i).last
  have climbs : ∀ (N : ℕ) [NeZero N] {s R : ℝ} {E E' : Front → ℝ}, ReadsBoth A R s E E' →
      (Climbs fun h : RingHeight N ↦ E (unroll h)) ∧ Climbs fun h : RingHeight N ↦ E' (unroll h) := by
    intro N _ s R E E' hE
    obtain ⟨S, D, h1⟩ := hE.left.climb
    obtain ⟨S', D', h2⟩ := hE.right.climb
    exact ⟨h1.climbs, h2.climbs⟩
  have near : ∀ (N : ℕ) [NeZero N] {s R : ℝ} {E E' : Front → ℝ}, ReadsBoth A R s E E' →
      (Summable fun h : RingHeight N ↦ E (unroll h) - front h) ∧
        Summable fun h : RingHeight N ↦ E' (unroll h) - front h := by
    intro N _ s R E E' hE
    obtain ⟨S, D, h1⟩ := hE.left.climb
    obtain ⟨S', D', h2⟩ := hE.right.climb
    exact ⟨h1.summable_last, h2.summable_last⟩
  -- the sums of the squares
  have squares : ∀ i {s : ℝ} {E E' : Front → ℝ}, ReadsBoth A (ρ i) s E E' →
      (Summable fun h : RingHeight (size i) ↦ (E (unroll h) - E' (unroll h)) ^ 2) ∧
        ∑' h : RingHeight (size i), (E (unroll h) - E' (unroll h)) ^ 2 ≤
          (2 * A + 7) * ρ i * shapes (size i) := by
    intro i s E E' hE
    obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈A * ρ i + 2⌉₊ := ⟨_, rfl⟩
    have d1 : A * ρ i + 2 ≤ D := by
      rw [hD]
      exact Nat.le_ceil _
    have d2 : (D : ℝ) < A * ρ i + 2 + 1 := by
      rw [hD]
      exact Nat.ceil_lt_add_one (by linarith [mul_pos hA (ρ0 i)])
    obtain ⟨h1, h2⟩ := hE.sum_sq_le (N := size i) (he i) d1
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (hs i).le)⟩
    linarith [ρ1 i]
  have first : ∀ i, ReadsBoth A (ρ i) 0 (F (ρ i)) (F' (ρ i)) := by
    intro i
    obtain ⟨E, E', L', e, h1, -⟩ := reads i
    have e1 := (List.cons.inj e).1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj (Prod.mk.inj e1).2).1]
    exact h1
  have len : ∀ i, (pullPairs (size i) (L (ρ i))).length = Γ.length := by
    intro i
    have h1 := (reads i).length
    rw [List.length_cons, List.length_cons] at h1
    rw [pullPairs, List.length_map]
    exact Nat.succ.inj h1
  have main := key (l := (atTop : Filter ℝ).curry (atTop : Filter ℕ)) (size := size)
    (n := Γ.length) (c := fun i ↦ (ρ i)⁻¹ * (shapes (size i))⁻¹) (M := 2 * A + 7)
    (H := fun i h ↦ F (ρ i) (unroll h)) (H' := fun i h ↦ F' (ρ i) (unroll h))
    (t := fun i ↦ γ₀ * ρ i ^ 3) (L := fun i ↦ pullPairs (size i) (L (ρ i)))
    (G := fun i h ↦ G (ρ i) (unroll h)) (G' := fun i h ↦ G' (ρ i) (unroll h))
    (fun i ↦ by
      rw [hsize]
      omega)
    (fun i ↦ mul_nonneg (inv_nonneg.2 (ρ0 i).le) (inv_nonneg.2 (hs i).le)) len
    (fun i e he' ↦ by
      have h1 : e ∈ pullPairs (size i) ((F (ρ i), F' (ρ i), γ₀ * ρ i ^ 3) :: L (ρ i)) := he'
      obtain ⟨e', h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨⟨s, h3⟩, h4⟩ := entries i e' h2
      exact ⟨climbs (size i) h3, h4⟩)
    (fun i ↦ (last i).elim fun s h1 ↦ climbs (size i) h1)
    (fun i ↦ (last i).elim fun s h1 ↦ near (size i) h1)
    (fun i ↦ ⟨(squares i (first i)).1, (last i).elim fun s h1 ↦ (squares i h1).1⟩)
    (Eventually.of_forall fun i ↦ by
      obtain ⟨s, h1⟩ := last i
      have h2 := (squares i (first i)).2
      have h3 := (squares i h1).2
      have q0 : 0 ≤ (2 * A + 7) * ρ i * shapes (size i) :=
        mul_nonneg (mul_nonneg (by linarith) (ρ0 i).le) (hs i).le
      have h4 := mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt q0] at h4
      refine (mul_le_mul_of_nonneg_left h4
        (mul_nonneg (inv_nonneg.2 (ρ0 i).le) (inv_nonneg.2 (hs i).le))).trans (le_of_eq ?_)
      have i1 := inv_mul_cancel₀ (ρ0 i).ne'
      have i2 := inv_mul_cancel₀ (hs i).ne'
      linear_combination (2 * A + 7) * ((ρ i)⁻¹ * ρ i) * i2 + (2 * A + 7) * i1)
    (fun M' hM' w hw ↦ by
      -- window moves do not matter
      have hw' := length_words w hw
      have small : ∀ E : ℝ → Front → ℝ,
          (∀ R, 1 ≤ R → ReadsAll A R 0 (γ₀ :: Γ)
            (Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R)) (E R)) →
          (∀ R, 1 ≤ R → ∃ s, Reads A R s (E R)) →
          Tendsto (fun i ↦ (ρ i)⁻¹ * (shapes (size i))⁻¹ *
            (J (fun _ ↦ 1) front (grow (size i))
                (pick w ((fun h ↦ F (ρ i) (unroll h), fun h ↦ F' (ρ i) (unroll h), γ₀ * ρ i ^ 3) ::
                  pullPairs (size i) (L (ρ i)))) (fun h ↦ E (ρ i) (unroll h)) -
              J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
                (pick w ((fun h ↦ F (ρ i) (unroll h), fun h ↦ F' (ρ i) (unroll h), γ₀ * ρ i ^ 3) ::
                  pullPairs (size i) (L (ρ i)))) (fun h ↦ E (ρ i) (unroll h))))
            ((atTop : Filter ℝ).curry (atTop : Filter ℕ)) (𝓝 0) := by
        intro E hE hE'
        refine Metric.tendsto_nhds.2 fun η hη ↦ eventually_curry_iff.2 ?_
        obtain ⟨R₀, h1, h2⟩ := exists_pairLoss m hM' hA (γ₀ :: Γ) Γ0 (half_pos hη)
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have R1 : 1 ≤ R := h1.trans hR
        obtain ⟨N₀, h3⟩ := h2 R hR 0 _ (E R) (hE R R1)
        filter_upwards [eventually_ge_atTop N₀] with j hj
        have eR' : ρ (R, j) = R := (hρ (R, j)).trans (max_eq_left R1)
        have hsz : size (R, j) = 2 * (j + n₀) := hsize (R, j)
        have R0 : 0 < R := one_pos.trans_le R1
        have h4 := h3 (size (R, j)) (by omega) (he (R, j))
        have e1 : pick w ((fun h : RingHeight (size (R, j)) ↦ F R (unroll h),
            fun h : RingHeight (size (R, j)) ↦ F' R (unroll h), γ₀ * R ^ 3) ::
              pullPairs (size (R, j)) (L R)) =
            pull (size (R, j)) (Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R)) :=
          pick_pullPairs w ((F R, F' R, γ₀ * R ^ 3) :: L R)
        have ne : Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R) ≠ [] := by
          cases w with
          | nil => exact absurd hw' (Nat.succ_ne_zero Γ.length).symm
          | cons b w => exact List.cons_ne_nil _ _
        have good := Rings.forall_pick
          (P := fun f t ↦ (∃ (S : Finset ℤ) (D : ℕ), LocalClimb S D f) ∧ 0 ≤ t) w
          ((F R, F' R, γ₀ * R ^ 3) :: L R) fun e he' ↦ by
            obtain ⟨⟨s, h5⟩, h6⟩ := (h R R1).mem R0.le Γ0 e he'
            exact ⟨⟨h5.left.climb, h6⟩, ⟨h5.right.climb, h6⟩⟩
        obtain ⟨s, h5⟩ := hE' R R1
        obtain ⟨h6, h7⟩ := J_window (N := size (R, j)) (m := m) (by omega) (by omega) hM' ne
          h5.climb good
        rw [eR', e1, dist_zero_right, Real.norm_eq_abs]
        have c0 : 0 ≤ (shapes (size (R, j)))⁻¹ := inv_nonneg.2 (hs (R, j)).le
        have h8 := (mul_le_mul_of_nonneg_left h7 c0).trans h4
        have h9 := mul_nonneg c0 h6
        have h10 := mul_le_mul_of_nonneg_left h8 (inv_nonneg.2 R0.le)
        have h11 := mul_nonneg (inv_nonneg.2 R0.le) h9
        have e2 : R⁻¹ * (η / 2 * R) = η / 2 := by
          linear_combination η / 2 * inv_mul_cancel₀ R0.ne'
        rw [e2, ← mul_assoc] at h10
        rw [← mul_assoc] at h11
        rw [abs_of_nonneg h11]
        linarith
      exact ⟨small G (fun R hR ↦ ((h R hR).pick w hw').1) fun R hR ↦
          (h R hR).last.elim fun s h1 ↦ ⟨s, h1.left⟩,
        small G' (fun R hR ↦ ((h R hR).pick w hw').2) fun R hR ↦
          (h R hR).last.elim fun s h1 ↦ ⟨s, h1.right⟩⟩)
  -- read off the result
  have h1 := eventually_curry_iff.1 (Metric.tendsto_nhds.1 main ε hε)
  obtain ⟨R₀, h2⟩ := eventually_atTop.1 h1
  refine ⟨max R₀ 1, le_max_right _ _, fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := (le_max_right _ _).trans hR
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨j₀, h3⟩ := eventually_atTop.1 (h2 R ((le_max_left _ _).trans hR))
  refine ⟨2 * (j₀ + n₀), fun N _ hN heN ↦ ?_⟩
  obtain ⟨M, hM⟩ := heN
  obtain ⟨j, hj⟩ : ∃ j, N = size (R, j) := ⟨M - n₀, by
    have h4 : size (R, M - n₀) = 2 * (M - n₀ + n₀) := hsize (R, M - n₀)
    omega⟩
  have hsz : size (R, j) = 2 * (j + n₀) := hsize (R, j)
  subst hj
  have eR : ρ (R, j) = R := (hρ (R, j)).trans (max_eq_left R1)
  have h4 : dist ((ρ (R, j))⁻¹ * (shapes (size (R, j)))⁻¹ *
      ∑' h, Sign.chain (exclusionRings (size (R, j)) ((Loops.drift p)⁻¹ • p)).gen
        (diff ((fun h : RingHeight (size (R, j)) ↦ F (ρ (R, j)) (unroll h),
          fun h : RingHeight (size (R, j)) ↦ F' (ρ (R, j)) (unroll h), γ₀ * ρ (R, j) ^ 3) ::
            pullPairs (size (R, j)) (L (ρ (R, j)))))
          (fun h ↦ G (ρ (R, j)) (unroll h) - G' (ρ (R, j)) (unroll h)) h -
      (ρ (R, j))⁻¹ * (shapes (size (R, j)))⁻¹ * ∑' h, Sign.chain (grow (size (R, j)))
        (diff ((fun h : RingHeight (size (R, j)) ↦ F (ρ (R, j)) (unroll h),
          fun h : RingHeight (size (R, j)) ↦ F' (ρ (R, j)) (unroll h), γ₀ * ρ (R, j) ^ 3) ::
            pullPairs (size (R, j)) (L (ρ (R, j)))))
          (fun h ↦ G (ρ (R, j)) (unroll h) - G' (ρ (R, j)) (unroll h)) h) 0 < ε :=
    h3 j (by omega)
  have e3 : diff ((fun h : RingHeight (size (R, j)) ↦ F R (unroll h),
      fun h : RingHeight (size (R, j)) ↦ F' R (unroll h), γ₀ * R ^ 3) ::
        pullPairs (size (R, j)) (L R)) =
      pull (size (R, j)) (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)) :=
    diff_pullPairs ((F R, F' R, γ₀ * R ^ 3) :: L R)
  rw [eR, e3, dist_zero_right, Real.norm_eq_abs, ← mul_sub, mul_assoc, abs_mul,
    abs_of_pos (inv_pos.2 R0)] at h4
  have h5 := mul_lt_mul_of_pos_left h4 R0
  rw [← mul_assoc, mul_inv_cancel₀ R0.ne', one_mul, mul_comm R ε] at h5
  exact h5.le

end FiniteRangeExclusion.Growth.Window

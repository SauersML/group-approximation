import GroupApproximation.Growth.Window.RingsConverge

/-!
# Test functions on the line, used on every ring

`LocalClimb S D F`: the function `F` of fronts is increasing with values in `[0, 1]`, depends on the
heights at the sites in `S`, is `0` if the height at `0` is below `-D`, and `1` if it is above `D`.

Read as a function of closed paths (`unroll`) it is increasing, and equal to the reference function `front`
up to something summable, on every ring.  The sum of the squares of the difference of two such functions
is at most `(2 D + 1) * shapes N` (`LocalClimb.tsum_sq_le`).

`climbs_converge`: the correlations of differences of such functions for the exclusion process converge
as the ring grows.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Window

/-- An increasing function of the heights at the sites in `S` with values in `[0, 1]`, which is `0` if the
height at `0` is below `-D` and `1` if it is above `D`. -/
structure LocalClimb (S : Finset ℤ) (D : ℕ) (F : Front → ℝ) : Prop where
  sees : Line.Sees S F
  mono : Monotone F
  nonneg : ∀ f, 0 ≤ F f
  le_one : ∀ f, F f ≤ 1
  low : ∀ f : Front, f 0 < -(D : ℤ) → F f = 0
  high : ∀ f : Front, (D : ℤ) < f 0 → F f = 1

variable {N : ℕ}

theorem unroll_mono : Monotone (unroll (N := N)) := by
  intro h g e
  change ∀ x : ℤ, h.1 (x : ZMod N) ≤ g.1 (x : ZMod N)
  exact fun x ↦ e (x : ZMod N)

namespace LocalClimb

variable {S : Finset ℤ} {D : ℕ} {F F' : Front → ℝ}

theorem abs_le_one (hF : LocalClimb S D F) (f : Front) : |F f| ≤ 1 :=
  abs_le.2 ⟨by linarith [hF.nonneg f], hF.le_one f⟩

theorem abs_sub_le_one (hF : LocalClimb S D F) (hF' : LocalClimb S D F') (f : Front) :
    |F f - F' f| ≤ 1 :=
  abs_le.2 ⟨by linarith [hF.nonneg f, hF'.le_one f], by linarith [hF.le_one f, hF'.nonneg f]⟩

theorem sees_sub (hF : LocalClimb S D F) (hF' : LocalClimb S D F') :
    Line.Sees S fun f ↦ F f - F' f := by
  intro f g e
  change F f - F' f = F g - F' g
  rw [hF.sees f g e, hF'.sees f g e]

/-- The difference of two such functions vanishes for large heights at `0`. -/
theorem sub_eq_zero (hF : LocalClimb S D F) (hF' : LocalClimb S D F') {f : Front}
    (hf : (D : ℤ) < |f 0|) : F f - F' f = 0 := by
  rcases lt_abs.1 hf with h | h
  · rw [hF.high f h, hF'.high f h, sub_self]
  · rw [hF.low f (by omega), hF'.low f (by omega), sub_self]

theorem comp_mono (hF : LocalClimb S D F) : Monotone fun h : RingHeight N ↦ F (unroll h) :=
  hF.mono.comp unroll_mono

variable [NeZero N]

/-- A function that vanishes for large heights at `0` is summable. -/
theorem summable_of_high {E : RingHeight N → ℝ} (hE : ∀ h, (D : ℤ) < |h.1 0| → E h = 0) :
    Summable E := by
  refine summable_of_hasFiniteSupport ((finite_heights (N := N) D).subset fun h hh ↦ ?_)
  by_contra a
  exact hh (hE h (not_le.1 a))

/-- As one of the first functions of a chain. -/
theorem summable_factor (hF : LocalClimb S D F) :
    Summable fun h : RingHeight N ↦ (F (unroll h) - 1) * front h := by
  refine summable_of_high (D := D) fun h hh ↦ ?_
  rcases lt_abs.1 hh with a | a
  · rw [hF.high (unroll h) (by rwa [unroll_zero]), sub_self, zero_mul]
  · have h1 : front h = 0 := if_neg (by omega)
    rw [h1, mul_zero]

/-- As the last function of a chain. -/
theorem summable_last (hF : LocalClimb S D F) :
    Summable fun h : RingHeight N ↦ F (unroll h) - front h := by
  refine summable_of_high (D := D) fun h hh ↦ ?_
  rcases lt_abs.1 hh with a | a
  · have h1 : front h = 1 := if_pos (by omega)
    rw [hF.high (unroll h) (by rwa [unroll_zero]), h1, sub_self]
  · have h1 : front h = 0 := if_neg (by omega)
    rw [hF.low (unroll h) (by rw [unroll_zero]; omega), h1, sub_self]

theorem summable_sq (hF : LocalClimb S D F) (hF' : LocalClimb S D F') :
    Summable fun h : RingHeight N ↦ (F (unroll h) - F' (unroll h)) ^ 2 := by
  refine summable_of_high (D := D) fun h hh ↦ ?_
  rw [hF.sub_eq_zero hF' (by rwa [unroll_zero]), zero_pow two_ne_zero]

/-- **The sum of the squares is at most `(2 D + 1)` times the number of shapes.** -/
theorem tsum_sq_le (he : Even N) (hF : LocalClimb S D F) (hF' : LocalClimb S D F') :
    ∑' h : RingHeight N, (F (unroll h) - F' (unroll h)) ^ 2 ≤ (2 * D + 1) * shapes N := by
  have h1 : ∀ h ∉ (finite_heights (N := N) D).toFinset, (F (unroll h) - F' (unroll h)) ^ 2 = 0 :=
    fun h hh ↦ by rw [hF.sub_eq_zero hF' (not_mem_heights hh), zero_pow two_ne_zero]
  rw [tsum_eq_sum h1]
  refine le_trans ?_ (card_heights_le he D)
  have h2 : ∀ h ∈ (finite_heights (N := N) D).toFinset, (F (unroll h) - F' (unroll h)) ^ 2 ≤ 1 :=
    fun h _ ↦ (sq_le_one_iff_abs_le_one _).2 (hF.abs_sub_le_one hF' _)
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]

end LocalClimb

/-- What `ringsConverge` asks of the functions, for differences of such functions. -/
theorem tests_differences {S : Finset ℤ} {D : ℕ}
    {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (hL : ∀ e ∈ L, (LocalClimb S D e.1 ∧ LocalClimb S D e.2.1) ∧ 0 ≤ e.2.2) :
    ∀ g ∈ L.map fun e ↦ (fun f ↦ e.1 f - e.2.1 f, e.2.2),
      ((∀ f, |g.1 f| ≤ 1) ∧ Line.Sees S g.1) ∧ 0 ≤ g.2 := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hL e he
  exact ⟨⟨h1.abs_sub_le_one h2, h1.sees_sub h2⟩, h3⟩

/-- **The correlations of differences of such functions converge as the ring grows.** -/
theorem climbs_converge {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {S : Finset ℤ} {D : ℕ}
    {H H' G G' : Front → ℝ} {t : ℝ} {L : List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (hH : LocalClimb S D H) (hH' : LocalClimb S D H') (ht : 0 ≤ t)
    (hL : ∀ e ∈ L, (LocalClimb S D e.1 ∧ LocalClimb S D e.2.1) ∧ 0 ≤ e.2.2)
    (hG : LocalClimb S D G) (hG' : LocalClimb S D G') :
    ∃ y : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * ∑' h : RingHeight N, Sign.chain (exclusionRings N q).gen
        (pull N ((fun f ↦ H f - H' f, t) :: L.map fun e ↦ (fun f ↦ e.1 f - e.2.1 f, e.2.2)))
          (fun h ↦ G (unroll h) - G' (unroll h)) h - y| ≤ ε := by
  have h1 := tests_differences hL
  have h2 : ∀ E ∈ (fun f ↦ H f - H' f) :: (fun f ↦ G f - G' f) ::
      (L.map fun e ↦ (fun f ↦ e.1 f - e.2.1 f, e.2.2)).map Prod.fst,
      (∀ f, |E f| ≤ 1) ∧ Line.Sees S E := by
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · exact ⟨hH.abs_sub_le_one hH', hH.sees_sub hH'⟩
    rcases List.mem_cons.1 hE with rfl | hE
    · exact ⟨hG.abs_sub_le_one hG', hG.sees_sub hG'⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hE
      exact (h1 g hg).1
  have h3 : ∀ f : Front, (D : ℝ) < |(f 0 : ℝ)| → H f - H' f = 0 := by
    intro f hf
    refine hH.sub_eq_zero hH' ?_
    have h4 : ((D : ℤ) : ℝ) < ((|f 0| : ℤ) : ℝ) := by
      rw [Int.cast_natCast, Int.cast_abs]
      exact hf
    exact Int.cast_lt.1 h4
  exact ringsConverge_holds q hq S D 1 (fun f ↦ H f - H' f) (fun f ↦ G f - G' f) t
    (L.map fun e ↦ (fun f ↦ e.1 f - e.2.1 f, e.2.2)) h2 h3 ht fun g hg ↦ (h1 g hg).2

end GroupApproximation.Growth.Window

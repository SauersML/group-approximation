import GroupApproximation.Growth.Analytic.Tests
import GroupApproximation.Growth.Window.RuleFront

/-!
# From growth with strong moves to exclusion processes of finite range, on rings

`exclusion_limit` is a comparison and has two hypotheses that are not proved here: the limit for
growth with strong moves, and that for each time the correlations of the mixtures of the two rules
converge as the ring grows.  Let `p` be a jump
law of finite range with positive drift whose symmetrised law is irreducible.  There is a window for
which the following holds.  *If* the correlations of growth with strong moves in this window have a
limit that does not depend on the rate of the strong moves, *then* the correlations of the exclusion
process with jump law `p`, divided by its drift, have the same limit.

The limits are taken in two steps, first in the size of the ring and then in the time, along any two
filters.  The hypothesis is stated for the quantity `J` with increasing test functions, the
conclusion for the differences of such functions.

The proof puts together three things.  For a small part `k` of the exclusion process the quantity
`J` lies between its values for growth with strong moves at two rates (`Statement.comparable`).  The
correlation of differences is a finite sum of values of `J` with signs (`Rings.hasSum_diff`).  The
correlations are bounded analytic functions of `k` in a complex neighbourhood of `[0, 1]` that does
not depend on the size of the ring, so a limit for small `k` is the limit for `k = 1`
(`Rings.tendsto_of_small_tests`).

The Kardar-Parisi-Zhang limit for these processes was stated by J. Quastel and S. Sarkar,
*Convergence of exclusion processes and the KPZ equation to the KPZ fixed point* (this part was
withdrawn in May 2025).

According to Lingfu Zhang's account in a public project history (`HISTORY.md` in
`nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui Yang sent a draft on 4
November that aimed to repair the comparison, a 61-page note is dated 16 November, and Zhang had the
fixed-time theorem formalized in Lean by 13 December, assuming the convergence of TASEP.  We found
none of these texts in public, so we could not compare.  That theorem is neither stated nor proved
here.
-/

set_option autoImplicit false

open Filter Topology

namespace GroupApproximation.Growth.Window

open Rings (diff pick sign words)
open Sign (Bdd Factor J)

/-! ### Test functions with values between zero and one -/

/-- An increasing function with values in `[0, 1]` that is equal to `1` where the height at `0` is
not negative, up to something summable. -/
structure Climbs {N : ℕ} (F : RingHeight N → ℝ) : Prop where
  mono : Monotone F
  nonneg : ∀ h, 0 ≤ F h
  le_one : ∀ h, F h ≤ 1
  near : Summable fun h ↦ (F h - 1) * front h

theorem Climbs.bdd {N : ℕ} {F : RingHeight N → ℝ} (hF : Climbs F) : Bdd F :=
  ⟨1, fun h ↦ abs_le.2 ⟨by linarith [hF.nonneg h], hF.le_one h⟩⟩

theorem Climbs.factor {N : ℕ} {F : RingHeight N → ℝ} (hF : Climbs F) :
    Factor (fun _ ↦ 1) front F :=
  ⟨hF.bdd, by simpa only [one_mul] using hF.near⟩

theorem Climbs.abs_sub_le {N : ℕ} {F F' : RingHeight N → ℝ} (hF : Climbs F) (hF' : Climbs F')
    (h : RingHeight N) : |F h - F' h| ≤ 1 :=
  abs_le.2 ⟨by linarith [hF.nonneg h, hF'.le_one h], by linarith [hF.le_one h, hF'.nonneg h]⟩

/-- Each choice from pairs of such functions can be used in the comparison. -/
theorem tests_pick {N : ℕ} {L : List ((RingHeight N → ℝ) × (RingHeight N → ℝ) × ℝ)}
    (hL : ∀ e ∈ L, (Climbs e.1 ∧ Climbs e.2.1) ∧ 0 ≤ e.2.2) {G : RingHeight N → ℝ} (hG : Climbs G)
    (hGa : Summable fun h ↦ G h - front h) (w : List Bool) : Tests (pick w L) G := by
  have h := Rings.forall_pick (P := fun F t ↦ Climbs F ∧ 0 ≤ t) w L fun e he ↦
    ⟨⟨(hL e he).1.1, (hL e he).2⟩, ⟨(hL e he).1.2, (hL e he).2⟩⟩
  exact ⟨fun e he ↦ (h e he).1.factor, fun e he ↦ (h e he).1.mono, fun e he ↦ (h e he).1.nonneg,
    fun e he ↦ (h e he).2, hG.bdd, hG.mono, hG.nonneg, hGa⟩

/-- One function that gives the limits wherever they exist. -/
theorem exists_limits {τ κ ν : Type*} {lN : Filter ν} (F : τ → κ → ν → ℝ) :
    ∃ Φ : τ → κ → ℝ, ∀ T k, (∃ y, Tendsto (F T k) lN (𝓝 y)) → Tendsto (F T k) lN (𝓝 (Φ T k)) := by
  have h : ∀ T k, ∃ z, (∃ y, Tendsto (F T k) lN (𝓝 y)) → Tendsto (F T k) lN (𝓝 z) := by
    intro T k
    by_cases h1 : ∃ y, Tendsto (F T k) lN (𝓝 y)
    · obtain ⟨y, hy⟩ := h1
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h2 ↦ absurd h2 h1⟩
  choose Φ hΦ using h
  exact ⟨Φ, hΦ⟩

/-! ### The comparison -/

/-- **If growth with strong moves has a limit, the exclusion process has the same one.**

For `p` there are a window with `m` inner sites and a least size `N₀`.  The rings have the sizes
`size i > N₀`, and `T` stands for the time.  For each `T` and `i` there are test functions: the
first difference is `H - H'`, the list `L` has the other ones with their times, the last one is `G -
G'`. All of them are differences of increasing functions between `0` and `1`.  The number `c T` is
the scale.  In this order the hypotheses are:

* the sizes, the signs and the conditions on the test functions,
* `c T` times the norms of the first and of the last difference in `ℓ²` is bounded,
* for each mixture of the two rules the correlation has a limit in `i`,
* **the limit for growth with strong moves**: for every rate `M' ≥ 0` and every choice `w` of the
  test functions, `c T * J` is close to `j w`, or to `j' w` with `G'` in the place of `G`, for late
  `T` and then late `i`.  These numbers do not depend on `M'`.

Then the correlations of the exclusion process have limits `Ψ T` in `i`, and `Ψ T` converges in `T`
to the sum of the numbers `j w - j' w` with signs. -/
theorem exclusion_limit {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) :
    ∃ m N₀ : ℕ, ∀ {τ ν : Type*} {lT : Filter τ} {lN : Filter ν} [lT.NeBot] [lN.NeBot]
      {size : ν → ℕ} [∀ i, NeZero (size i)] {n : ℕ} {c : τ → ℝ} {M : ℝ}
      {H H' : τ → ∀ i, RingHeight (size i) → ℝ} {t : τ → ν → ℝ}
      {L : τ → ∀ i, List ((RingHeight (size i) → ℝ) × (RingHeight (size i) → ℝ) × ℝ)}
      {G G' : τ → ∀ i, RingHeight (size i) → ℝ} {j j' : List Bool → ℝ},
      (∀ i, N₀ < size i) → (∀ T, 0 ≤ c T) → (∀ T i, (L T i).length = n) →
      (∀ T i, ∀ e ∈ (H T i, H' T i, t T i) :: L T i, (Climbs e.1 ∧ Climbs e.2.1) ∧ 0 ≤ e.2.2) →
      (∀ T i, Climbs (G T i) ∧ Climbs (G' T i)) →
      (∀ T i, (Summable fun h ↦ G T i h - front h) ∧ Summable fun h ↦ G' T i h - front h) →
      (∀ T i, (Summable fun h ↦ (H T i - H' T i) h ^ 2) ∧
        Summable fun h ↦ (G T i - G' T i) h ^ 2) →
      (∀ᶠ T in lT, ∀ᶠ i in lN, c T *
        (√(∑' h, (H T i - H' T i) h ^ 2) * √(∑' h, (G T i - G' T i) h ^ 2)) ≤ M) →
      (∀ᶠ T in lT, ∀ k ∈ Set.Icc (0 : ℝ) 1, ∃ y, Tendsto (fun i ↦ c T *
        ∑' h, Sign.chain
          ((strongRule (size i) m).blend (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)) k).gen
          (diff ((H T i, H' T i, t T i) :: L T i)) (G T i - G' T i) h) lN (𝓝 y)) →
      (∀ M' : ℝ, 0 ≤ M' → ∀ w ∈ words (n + 1),
        Tendsto (fun e : τ × ν ↦ c e.1 * J (fun _ ↦ 1) front
          (grow (size e.2) + M' • total (size e.2) (strong m - 1))
          (pick w ((H e.1 e.2, H' e.1 e.2, t e.1 e.2) :: L e.1 e.2)) (G e.1 e.2))
          (lT.curry lN) (𝓝 (j w)) ∧
        Tendsto (fun e : τ × ν ↦ c e.1 * J (fun _ ↦ 1) front
          (grow (size e.2) + M' • total (size e.2) (strong m - 1))
          (pick w ((H e.1 e.2, H' e.1 e.2, t e.1 e.2) :: L e.1 e.2)) (G' e.1 e.2))
          (lT.curry lN) (𝓝 (j' w))) →
      ∃ Ψ : τ → ℝ,
        (∀ᶠ T in lT, Tendsto (fun i ↦ c T *
          ∑' h, Sign.chain (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)).gen
            (diff ((H T i, H' T i, t T i) :: L T i)) (G T i - G' T i) h) lN (𝓝 (Ψ T))) ∧
        Tendsto Ψ lT (𝓝 ((words (n + 1)).map fun w ↦ sign w * (j w - j' w)).sum) := by
  obtain ⟨m, N₀, ε, C, C', k₁, hε, hC, hC', hk₁, hcomp⟩ := comparable_holds p hp hd hirr
  refine ⟨m, N₀, ?_⟩
  intro τ ν lT lN _ _ size _ n c M H H' t L G G' j j' hsize hc hn hL hG hGa hsq hM hex hstrong
  have hq : ∀ v, 0 ≤ ((Loops.drift p)⁻¹ • p) v := by
    intro v
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  have h := fun i ↦ hcomp (size i) (hsize i) ((Loops.drift p)⁻¹ • p) rfl
  -- the limits in the size of the ring, as one function
  obtain ⟨Φ, hΦ⟩ := exists_limits (lN := lN) fun (T : τ) (k : ℝ) (i : ν) ↦ c T *
    ∑' h, Sign.chain
      ((strongRule (size i) m).blend (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)) k).gen
      (diff ((H T i, H' T i, t T i) :: L T i)) (G T i - G' T i) h
  have hlim := hex.mono fun T hT k hk ↦ hΦ T k (hT k hk)
  -- the squeeze for small `k`
  have hk₂ : 0 < min k₁ (1 / (1 + C')) := lt_min hk₁ (one_div_pos.2 (by linarith))
  have hrates : ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))),
      k ≤ k₁ ∧ 0 ≤ 1 - k - C' * k ∧ 0 ≤ 1 - k + C' * k := by
    intro k hk
    have h1 : k * (1 + C') ≤ 1 :=
      (le_div_iff₀ (by linarith)).1 (hk.2.trans (min_le_right _ _))
    have h2 : 0 ≤ C' * k := mul_nonneg hC'.le hk.1
    exact ⟨hk.2.trans (min_le_left _ _), by linarith, by linarith⟩
  have key : ∀ (F : τ → ∀ i, RingHeight (size i) → ℝ) (z : ℝ) (w : List Bool),
      (∀ T i, Tests (pick w ((H T i, H' T i, t T i) :: L T i)) (F T i)) →
      (∀ M' : ℝ, 0 ≤ M' → Tendsto (fun e : τ × ν ↦ c e.1 * J (fun _ ↦ 1) front
        (grow (size e.2) + M' • total (size e.2) (strong m - 1))
        (pick w ((H e.1 e.2, H' e.1 e.2, t e.1 e.2) :: L e.1 e.2)) (F e.1 e.2))
        (lT.curry lN) (𝓝 z)) →
      ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))),
        Tendsto (fun e : τ × ν ↦ c e.1 * J (fun _ ↦ 1) front
          ((strongRule (size e.2) m).blend
            (exclusionRings (size e.2) ((Loops.drift p)⁻¹ • p)) k).gen
          (pick w ((H e.1 e.2, H' e.1 e.2, t e.1 e.2) :: L e.1 e.2)) (F e.1 e.2))
          (lT.curry lN) (𝓝 z) := by
    intro F z w hF hz k hk
    obtain ⟨h1, h2, h3⟩ := hrates k hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hz _ h3) (hz _ h2) (fun e ↦ ?_) fun e ↦ ?_
    · exact mul_le_mul_of_nonneg_left
        ((h e.2).2.2.2 k hk.1 h1 _ _ (hF e.1 e.2)).1 (hc e.1)
    · exact mul_le_mul_of_nonneg_left
        ((h e.2).2.2.2 k hk.1 h1 _ _ (hF e.1 e.2)).2 (hc e.1)
  have hmain := Rings.tendsto_of_small_tests (lT := lT) (lN := lN)
    (A := fun i ↦ strongRule (size i) m) (A' := fun i ↦ strongBack (size i) m)
    (B := fun i ↦ exclusionRings (size i) ((Loops.drift p)⁻¹ • p))
    (B' := fun i ↦ exclusionBack (size i) ((Loops.drift p)⁻¹ • p))
    (D := fun i ↦ raiseEnergy (size i)) (M := M)
    (a := fun i ↦ (front : RingHeight (size i) → ℝ)) (n := n) (H := H) (H' := H') (t := t)
    (L := L) (G := G) (G' := G') (c := c) (Φ := Φ) (j := j) (j' := j')
    (fun i ↦ (h i).1) (fun i ↦ (h i).2.1) (fun i ↦ strongRule_nonneg)
    (fun i ↦ exclusionRings_nonneg hq) hε hC
    (fun i F hF ↦ ((h i).2.2.1 F hF).1) (fun i F hF ↦ ((h i).2.2.1 F hF).2.1)
    (fun i F hF ↦ ((h i).2.2.1 F hF).2.2) (fun i k ↦ summable_blend_front _ m k) hn
    (fun T i ↦ (hL T i _ List.mem_cons_self).2)
    (fun T i e he ↦ ⟨(hL T i e (List.mem_cons_of_mem _ he)).2,
      (hL T i e (List.mem_cons_of_mem _ he)).1.1.abs_sub_le
        (hL T i e (List.mem_cons_of_mem _ he)).1.2⟩)
    (fun T i e he ↦ ⟨(hL T i e he).1.1.factor, (hL T i e he).1.2.factor⟩)
    (fun T i ↦ (hG T i).1.bdd) (fun T i ↦ (hG T i).2.bdd)
    (fun T i ↦ by simpa only [one_mul] using (hGa T i).1)
    (fun T i ↦ by simpa only [one_mul] using (hGa T i).2)
    (fun T i ↦ (hsq T i).1) (fun T i ↦ (hsq T i).2)
    (hM.mono fun T h1 ↦ h1.mono fun i h2 ↦ by rwa [abs_of_nonneg (hc T)]) hlim hk₂
    (fun k hk w hw ↦ key G (j w) w (fun T i ↦ tests_pick (hL T i) (hG T i).1 (hGa T i).1 w)
      (fun M' hM' ↦ (hstrong M' hM' w hw).1) k hk)
    (fun k hk w hw ↦ key G' (j' w) w (fun T i ↦ tests_pick (hL T i) (hG T i).2 (hGa T i).2 w)
      (fun M' hM' ↦ (hstrong M' hM' w hw).2) k hk)
    1 ⟨zero_le_one, le_rfl⟩
  refine ⟨fun T ↦ Φ T 1, ?_, hmain⟩
  -- for `k = 1` the mixture is the exclusion process
  have e : ∀ i, ((strongRule (size i) m).blend
      (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)) 1).gen =
        (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)).gen := fun i ↦ by
    rw [Rings.blend_gen, sub_self, zero_smul, zero_add, one_smul]
  filter_upwards [hlim] with T hT
  have h1 := hT 1 ⟨zero_le_one, le_rfl⟩
  simpa only [e] using h1

end GroupApproximation.Growth.Window

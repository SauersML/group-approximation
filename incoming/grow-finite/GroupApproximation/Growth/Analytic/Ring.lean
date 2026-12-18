import GroupApproximation.Growth.Analytic.Follow
import GroupApproximation.Growth.Analytic.Mean
import GroupApproximation.Growth.Window.RuleFront

/-!
# Exclusion processes of finite range follow growth at local minima, on rings

`exclusion_follows_growth` is a comparison and has one hypothesis, that window moves do not matter
in the limit.  It is not proved in this file.  For heights read at late times, on rings that are
large enough for the time, `late_tests` in `Growth/Window/LateTests` proves it and has the
comparison without it.  Let `p` be a jump law of finite range with positive drift
whose symmetrised law is irreducible.  There is a window for which the following holds.  *If* growth
at local minima, with and without window moves, has the same values of `J` in the limit at each
fixed rate of the window moves, *then* the exclusion process with jump law `p`, divided by its
drift, has in the limit the same correlations as growth at local minima.  A window move takes a
uniform path with the same ends in one window.

There is one index for the size of the ring, the time and the test functions, and one filter.  No
limit has to exist: the hypothesis and the conclusion say that a difference goes to zero.  The
hypothesis is stated for the quantity `J` with increasing test functions, the conclusion for the
differences of such functions.

The proof puts together four things.  For growth with strong moves `J` lies between its values for
growth with window moves at the same rate and for growth alone (`strong_between`).  For a small part
`k` of the exclusion process `J` lies between its values for growth with strong moves at two rates
(`Statement.comparable`).  The correlation of differences is a finite sum of values of `J` with
signs (`Rings.hasSum_diff`).  The correlations are bounded analytic functions of `k` in a complex
neighbourhood of `[0, 1]` that does not depend on the size of the ring, so what holds for small `k`
holds for `k = 1` (`Rings.tendsto_sub_of_small_tests`).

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

open Rings (diff pick words)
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

/-! ### The comparison -/

/-- Growth at local minima is the exclusion process in which particles jump one step at rate one. -/
theorem gen_exclusion_single {N : ℕ} [NeZero N] (hN : 2 < N) :
    (exclusionRings N (Finsupp.single 1 1)).gen = grow N := by
  rw [gen_exclusion (r := 1) (q := Finsupp.single 1 1) hN fun v h ↦ natAbs_le_of_single h le_rfl]
  exact LinearMap.ext fun G ↦ funext fun h ↦ (grow_eq hN G h).symm

/-- **If window moves do not matter in the limit, the exclusion process follows growth.**

For `p` there are a window with `m` inner sites and a least size `N₀`.  For each index `i` there are
a ring of size `size i > N₀` and test functions: the first difference is `H - H'`, the list `L` has
the other ones with their times, the last one is `G - G'`.  All of them are differences of
increasing functions between `0` and `1`.  The number `c i` is the scale.  The sums are over all
heights with weight `1`; `c i` contains the factor that makes them means.  For heights read at one
place at time `T` it is `T ^ (-1 / 3)` divided by the number of closed paths that start at height
`0`.  In this order the hypotheses are:

* the sizes, the signs and the conditions on the test functions,
* `c i` times the norms of the first and of the last difference in `ℓ²` is bounded for late `i`,
* **window moves do not matter**: for every rate `M' ≥ 0` and every choice `w` of the test functions
  `c i` times the difference of `J` for growth without and with window moves at rate `M'` goes to
  zero, with `G` and with `G'` in the last place.  `late_tests` proves this at late times.

Then `c i` times the difference of the correlations of the exclusion process and of growth goes to
zero. -/
theorem exclusion_follows_growth {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) :
    ∃ m N₀ : ℕ, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {size : ι → ℕ} [∀ i, NeZero (size i)]
      {n : ℕ} {c : ι → ℝ} {M : ℝ} {H H' : ∀ i, RingHeight (size i) → ℝ} {t : ι → ℝ}
      {L : ∀ i, List ((RingHeight (size i) → ℝ) × (RingHeight (size i) → ℝ) × ℝ)}
      {G G' : ∀ i, RingHeight (size i) → ℝ},
      (∀ i, N₀ < size i) → (∀ i, 0 ≤ c i) → (∀ i, (L i).length = n) →
      (∀ i, ∀ e ∈ (H i, H' i, t i) :: L i, (Climbs e.1 ∧ Climbs e.2.1) ∧ 0 ≤ e.2.2) →
      (∀ i, Climbs (G i) ∧ Climbs (G' i)) →
      (∀ i, (Summable fun h ↦ G i h - front h) ∧ Summable fun h ↦ G' i h - front h) →
      (∀ i, (Summable fun h ↦ (H i - H' i) h ^ 2) ∧ Summable fun h ↦ (G i - G' i) h ^ 2) →
      (∀ᶠ i in l, c i * (√(∑' h, (H i - H' i) h ^ 2) * √(∑' h, (G i - G' i) h ^ 2)) ≤ M) →
      (∀ M' : ℝ, 0 ≤ M' → ∀ w ∈ words (n + 1),
        Tendsto (fun i ↦ c i *
          (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (G i) -
            J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
              (pick w ((H i, H' i, t i) :: L i)) (G i))) l (𝓝 0) ∧
        Tendsto (fun i ↦ c i *
          (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (G' i) -
            J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
              (pick w ((H i, H' i, t i) :: L i)) (G' i))) l (𝓝 0)) →
      Tendsto (fun i ↦
        c i * ∑' h, Sign.chain (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)).gen
            (diff ((H i, H' i, t i) :: L i)) (G i - G' i) h -
          c i * ∑' h, Sign.chain (grow (size i)) (diff ((H i, H' i, t i) :: L i)) (G i - G' i) h)
        l (𝓝 0) := by
  obtain ⟨m, N₀, ε, C, C', k₁, hε, hC, hC', hk₁, hcomp⟩ := comparable_holds p hp hd hirr
  refine ⟨m, max N₀ (m + 2), ?_⟩
  intro ι l _ size _ n c M H H' t L G G' hsize' hc hn hL hG hGa hsq hM hwindow
  have hsize : ∀ i, m + 2 < size i := fun i ↦ (le_max_right _ _).trans_lt (hsize' i)
  have hN : ∀ i, m + 1 < size i := fun i ↦ Nat.lt_of_succ_lt (hsize i)
  have hN' : ∀ i, 2 < size i := fun i ↦ (Nat.le_add_left 2 m).trans_lt (hsize i)
  have hq : ∀ v, 0 ≤ ((Loops.drift p)⁻¹ • p) v := by
    intro v
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  have h := fun i ↦ hcomp (size i) ((le_max_left _ _).trans_lt (hsize' i))
    ((Loops.drift p)⁻¹ • p) rfl
  have hgen : ∀ i, (exclusionRings (size i) (Finsupp.single 1 1)).gen = grow (size i) := fun i ↦
    gen_exclusion_single (hN' i)
  -- the squeeze for small `k`
  have hk₂ : 0 < min k₁ (1 / (1 + C')) := lt_min hk₁ (one_div_pos.2 (by linarith))
  have hrates : ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))),
      k ≤ k₁ ∧ 0 ≤ 1 - k - C' * k ∧ 0 ≤ 1 - k + C' * k := by
    intro k hk
    have h1 : k * (1 + C') ≤ 1 :=
      (le_div_iff₀ (by linarith)).1 (hk.2.trans (min_le_right _ _))
    have h2 : 0 ≤ C' * k := mul_nonneg hC'.le hk.1
    exact ⟨hk.2.trans (min_le_left _ _), by linarith, by linarith⟩
  have key : ∀ (F : ∀ i, RingHeight (size i) → ℝ) (w : List Bool),
      (∀ i, Tests (pick w ((H i, H' i, t i) :: L i)) (F i)) →
      (∀ M' : ℝ, 0 ≤ M' → Tendsto (fun i ↦ c i *
        (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (F i) -
          J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
            (pick w ((H i, H' i, t i) :: L i)) (F i))) l (𝓝 0)) →
      ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))), Tendsto (fun i ↦ c i *
        (J (fun _ ↦ 1) front (exclusionRings (size i) (Finsupp.single 1 1)).gen
            (pick w ((H i, H' i, t i) :: L i)) (F i) -
          J (fun _ ↦ 1) front ((strongRule (size i) m).blend
            (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)) k).gen
            (pick w ((H i, H' i, t i) :: L i)) (F i))) l (𝓝 0) := by
    intro F w hF hz k hk
    obtain ⟨h1, h2, h3⟩ := hrates k hk
    have hb := fun i ↦ (h i).2.2.2 k hk.1 h1 _ _ (hF i)
    simp only [hgen]
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) (hz _ h3)
    · exact mul_nonneg (hc i)
        (sub_nonneg.2 ((hb i).2.trans (strong_between (hN i) (hN' i) h2 (hF i)).2))
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        ((strong_between (hN i) (hN' i) h3 (hF i)).1.trans (hb i).1) _) (hc i)
  have hmain := Rings.tendsto_sub_of_small_tests (l := l)
    (A := fun i ↦ strongRule (size i) m) (A' := fun i ↦ strongBack (size i) m)
    (B := fun i ↦ exclusionRings (size i) ((Loops.drift p)⁻¹ • p))
    (B' := fun i ↦ exclusionBack (size i) ((Loops.drift p)⁻¹ • p))
    (R := fun i ↦ exclusionRings (size i) (Finsupp.single 1 1))
    (R' := fun i ↦ exclusionBack (size i) (Finsupp.single 1 1))
    (D := fun i ↦ raiseEnergy (size i)) (M := M)
    (a := fun i ↦ (front : RingHeight (size i) → ℝ)) (n := n) (H := H) (H' := H') (t := t)
    (L := L) (G := G) (G' := G') (c := c)
    (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)
    (fun i ↦ isAdjoint_exclusion (r := 1) (q := Finsupp.single 1 1) (hN' i)
      fun _ h1 ↦ natAbs_le_of_single h1 le_rfl)
    (fun i ↦ strongRule_nonneg) (fun i ↦ exclusionRings_nonneg hq)
    (fun i ↦ exclusionRings_nonneg single_nonneg) hε hC
    (fun i F hF ↦ ((h i).2.2.1 F hF).1) (fun i F hF ↦ ((h i).2.2.1 F hF).2.1)
    (fun i F hF ↦ ((h i).2.2.1 F hF).2.2) (fun i k ↦ summable_blend_front _ m k)
    (fun i ↦ summable_gen_front _ (c := 2) fun e g ↦ abs_jumpPath_sub_le e.1 e.2.1 g 0) hn
    (fun i ↦ (hL i _ List.mem_cons_self).2)
    (fun i e he ↦ ⟨(hL i e (List.mem_cons_of_mem _ he)).2,
      (hL i e (List.mem_cons_of_mem _ he)).1.1.abs_sub_le
        (hL i e (List.mem_cons_of_mem _ he)).1.2⟩)
    (fun i e he ↦ ⟨(hL i e he).1.1.factor, (hL i e he).1.2.factor⟩)
    (fun i ↦ (hG i).1.bdd) (fun i ↦ (hG i).2.bdd)
    (fun i ↦ by simpa only [one_mul] using (hGa i).1)
    (fun i ↦ by simpa only [one_mul] using (hGa i).2)
    (fun i ↦ (hsq i).1) (fun i ↦ (hsq i).2)
    (hM.mono fun i h1 ↦ by rwa [abs_of_nonneg (hc i)]) hk₂
    (fun k hk w hw ↦ key G w (fun i ↦ tests_pick (hL i) (hG i).1 (hGa i).1 w)
      (fun M' hM' ↦ (hwindow M' hM' w hw).1) k hk)
    (fun k hk w hw ↦ key G' w (fun i ↦ tests_pick (hL i) (hG i).2 (hGa i).2 w)
      (fun M' hM' ↦ (hwindow M' hM' w hw).2) k hk)
    1 ⟨zero_le_one, le_rfl⟩
  -- for `k = 1` the mixture is the exclusion process
  have e : ∀ i, ((strongRule (size i) m).blend
      (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)) 1).gen =
        (exclusionRings (size i) ((Loops.drift p)⁻¹ • p)).gen := fun i ↦ by
    rw [Rings.blend_gen, sub_self, zero_smul, zero_add, one_smul]
  simpa only [e, hgen] using hmain

end GroupApproximation.Growth.Window

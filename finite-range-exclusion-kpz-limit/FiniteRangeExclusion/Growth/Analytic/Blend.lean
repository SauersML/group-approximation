/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Clocks
public import FiniteRangeExclusion.Growth.Analytic.Strip

/-!
# A limit for a small part of a rule is the limit for the whole rule

Let `A` and `B` be two rules with Poisson clocks that both leave the counting measure invariant.
The rule `A.blend B k` has the clocks of `A` with their rates times `1 - k` and the clocks of `B`
with their rates times `k`.  Suppose that both rules have an energy of at least `ε * D` and that the
quadratic form of the difference of the generators is at most `C * D`, with the same constants for
systems of all sizes.  If the correlations of `A.blend B k` have a limit for small `k`, and this
limit does not depend on `k`, then it is also the limit for `k = 1`, that is for `B`
(`tendsto_of_small_blend`).

All hypotheses and the conclusion are about real sums over the states and about the semigroups that
are defined with the clocks.  The complex values of `k` occur in the proof only.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Rings

open Analytic

section OneSystem

variable {Ω I J : Type*}

/-- Both rules at once: the clocks of `A` with their rates times `1 - k`, and the clocks of `B` with
their rates times `k`. -/
def blend (A : Rings Ω I) (B : Rings Ω J) (k : ℝ) : Rings Ω (I ⊕ J) where
  rate := Sum.elim (fun i ↦ (1 - k) * A.rate i) fun j ↦ k * B.rate j
  move := Sum.elim A.move B.move

/-- What comes later: for the list `(t₁, F₁), (t₂, F₂), …` this is the mean of
`F₁ (state at t₁) * F₂ (state at t₁ + t₂) * ⋯ * g (state at the end)`, as a function of the start.
For one time take the list `[(t, 1)]`. -/
noncomputable def later [Fintype I] (R : Rings Ω I) :
    List (ℝ × (Ω → ℝ)) → (Ω → ℝ) → Ω → ℝ
  | [], g => g
  | p :: l, g => R.semi p.1 fun x ↦ p.2 x * later R l g x

variable [Fintype I] [Fintype J]

/-- The operator on the straight path between the generators is the generator of the blend. -/
theorem mix_apply {A : Rings Ω I} {B : Rings Ω J}
    {P Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2}
    (hP : ∀ G x, P G x = ∑ i, (A.rate i : ℂ) * (G (A.move i x) - G x))
    (hQ : ∀ G x, Q G x = ∑ j, (B.rate j : ℂ) * (G (B.move j x) - G x)) (k : ℝ)
    (G : lp (fun _ : Ω ↦ ℂ) 2) (x : Ω) :
    mix P Q (k : ℂ) G x =
      ∑ i, ((A.blend B k).rate i : ℂ) * (G ((A.blend B k).move i x) - G x) := by
  rw [Fintype.sum_sum_type]
  change (1 - (k : ℂ)) * P G x + (k : ℂ) * Q G x =
    ∑ i, (((1 - k) * A.rate i : ℝ) : ℂ) * (G (A.move i x) - G x) +
      ∑ j, ((k * B.rate j : ℝ) : ℂ) * (G (B.move j x) - G x)
  rw [hP, hQ, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ ?_) (sum_congr rfl fun j _ ↦ ?_)
  · push_cast
    ring
  · push_cast
    ring

/-- Bounded functions at several times, as operators.  The operators are the same for all rules. -/
theorem exists_operators (l : List (ℝ × (Ω → ℝ))) (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ ∀ x, |p.2 x| ≤ 1) :
    ∃ s : List (ℝ × (lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2)),
      (∀ p ∈ s, 0 ≤ p.1) ∧ (s.map fun p ↦ ‖p.2‖).prod ≤ 1 ∧
      ∀ (R : Rings Ω I) (Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2),
        (∀ G x, Q G x = ∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x)) →
        ∀ (G : lp (fun _ : Ω ↦ ℂ) 2) (g : Ω → ℝ), (∀ x, G x = (g x : ℂ)) →
          ∀ x, evolve Q s G x = (R.later l g x : ℂ) := by
  induction l with
  | nil =>
    refine ⟨[], fun p hp ↦ absurd hp List.not_mem_nil, le_of_eq rfl, fun R Q _ G g hg x ↦ ?_⟩
    exact hg x
  | cons p l ih =>
    obtain ⟨s, hs, hprod, h⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hF⟩ := hl p List.mem_cons_self
    obtain ⟨M, hM, hMF⟩ := exists_multiply p.2 zero_le_one hF
    refine ⟨(p.1, M) :: s, fun q hq ↦ ?_, ?_, fun R Q hQ G g hg x ↦ ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact hp
      · exact hs q hq'
    · rw [List.map_cons, List.prod_cons]
      have h0 : 0 ≤ (s.map fun p ↦ ‖p.2‖).prod := by
        refine List.prod_nonneg fun a ha ↦ ?_
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
      calc ‖M‖ * (s.map fun p ↦ ‖p.2‖).prod ≤ 1 * 1 :=
            mul_le_mul hM hprod h0 zero_le_one
        _ = 1 := one_mul 1
    · have h1 : ∀ y, M (evolve Q s G) y = ((p.2 y * R.later l g y : ℝ) : ℂ) := by
        intro y
        rw [hMF, h R Q hQ G g hg y, Complex.ofReal_mul]
      exact exp_apply_eq_semi hQ p.1 h1 x

/-- A real function whose squares are summable, as an element of `ℓ²`. -/
theorem exists_l2 {f : Ω → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    ∃ G : lp (fun _ : Ω ↦ ℂ) 2, (∀ x, G x = (f x : ℂ)) ∧ ‖G‖ = √(∑' x, f x ^ 2) := by
  have e : ∀ x, ‖(f x : ℂ)‖ ^ 2 = f x ^ 2 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : Memℓp (fun x ↦ (f x : ℂ)) 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, e] using hf
  refine ⟨⟨fun x ↦ (f x : ℂ), h1⟩, fun x ↦ rfl, ?_⟩
  have h2 : ‖(⟨fun x ↦ (f x : ℂ), h1⟩ : lp (fun _ : Ω ↦ ℂ) 2)‖ ^ 2 = ∑' x, f x ^ 2 :=
    (norm_sq_eq_tsum _).trans (tsum_congr e)
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

end OneSystem

/-- **A limit for a small part of a rule is the limit for the whole rule.**  For each `N` there are
two rules `A N` and `B N` on the states `Ω N`, both with an adjoint for the counting measure, and a
quadratic form `D N`.

* `hA`, `hB`: the energies of both are at least `ε * D N`.
* `hAB`: the quadratic form of the difference of the generators is at most `C * D N`.
* `hK`: the correlations are bounded: the constant `c T N` times the norms of `f` and `g` in `ℓ²` is
  at most `K`, and the functions `F` at the times in between are at most `1`.
* `hφ`: for each `T` and each `k` in `[0, 1]` the correlation of the blend has the limit `φ T k` in
  `N`.
* `ha`: for all `k` in some interval `[0, k₁]` the numbers `φ T k` tend to `a` in `T`.

Then `φ T k` tends to `a` for all `k` in `[0, 1]`.  For `k = 1` this is the rule `B N`. -/
theorem tendsto_of_small_blend {τ ν : Type*} {lT : Filter τ} {lN : Filter ν} [lT.NeBot] [lN.NeBot]
    {Ω I I' J J' : ν → Type*} [∀ N, Fintype (I N)] [∀ N, Fintype (I' N)] [∀ N, Fintype (J N)]
    [∀ N, Fintype (J' N)] {A : ∀ N, Rings (Ω N) (I N)} {A' : ∀ N, Rings (Ω N) (I' N)}
    {B : ∀ N, Rings (Ω N) (J N)} {B' : ∀ N, Rings (Ω N) (J' N)}
    (adjA : ∀ N, IsAdjoint (fun _ ↦ 1) (A N) (A' N) 0)
    (adjB : ∀ N, IsAdjoint (fun _ ↦ 1) (B N) (B' N) 0) {D : ∀ N, (Ω N → ℂ) → ℝ} {ε C K k₁ : ℝ}
    (hε : 0 < ε) (hC : 0 < C)
    (hA : ∀ N (G : Ω N → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D N G ≤ 1 / 2 * ∑' p : Ω N × Ω N, (A N).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hB : ∀ N (G : Ω N → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D N G ≤ 1 / 2 * ∑' p : Ω N × Ω N, (B N).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hAB : ∀ N (G : Ω N → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ‖∑' x, inner ℂ (G x) (∑ j, ((B N).rate j : ℂ) * (G ((B N).move j x) - G x) -
        ∑ i, ((A N).rate i : ℂ) * (G ((A N).move i x) - G x))‖ ≤ C * D N G)
    {c : τ → ν → ℝ} {f g : τ → ∀ N, Ω N → ℝ} {l : τ → ∀ N, List (ℝ × (Ω N → ℝ))}
    (hl : ∀ T N, ∀ p ∈ l T N, 0 ≤ p.1 ∧ ∀ x, |p.2 x| ≤ 1)
    (hf : ∀ T N, Summable fun x ↦ f T N x ^ 2) (hg : ∀ T N, Summable fun x ↦ g T N x ^ 2)
    (hK : ∀ᶠ T in lT, ∀ᶠ N in lN, |c T N| * (√(∑' x, f T N x ^ 2) * √(∑' x, g T N x ^ 2)) ≤ K)
    {φ : τ → ℝ → ℝ}
    (hφ : ∀ᶠ T in lT, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun N ↦ c T N * ∑' x, f T N x * ((A N).blend (B N) k).later (l T N) (g T N) x) lN
        (𝓝 (φ T k)))
    {a : ℝ} (hk₁ : 0 < k₁) (ha : ∀ k ∈ Set.Icc (0 : ℝ) k₁, Tendsto (fun T ↦ φ T k) lT (𝓝 a)) :
    ∀ k ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun T ↦ φ T k) lT (𝓝 a) := by
  choose P hP hPE _ using fun N ↦ exists_generator (adjA N)
  choose Q hQ hQE _ using fun N ↦ exists_generator (adjB N)
  choose F hF hFn using fun T N ↦ exists_l2 (hf T N)
  choose G hG hGn using fun T N ↦ exists_l2 (hg T N)
  choose s hs hprod hev using fun T N ↦ exists_operators (I := I N ⊕ J N) (l T N) (hl T N)
  have hbounds : ∀ N, EnergyBounds (P N) (Q N) (fun u ↦ D N fun x ↦ u x) ε C := by
    intro N
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [(hPE N u).2]
      exact neg_le_neg (hA N (fun x ↦ u x) (summable_norm_sq u))
    · rw [(hQE N u).2]
      exact neg_le_neg (hB N (fun x ↦ u x) (summable_norm_sq u))
    · refine le_of_eq_of_le (congrArg norm ?_) (hAB N (fun x ↦ u x) (summable_norm_sq u))
      refine (lp.inner_eq_tsum u (Q N u - P N u)).trans (tsum_congr fun x ↦ ?_)
      change inner ℂ (u x) (Q N u x - P N u x) =
        inner ℂ (u x) (∑ j, ((B N).rate j : ℂ) * (u ((B N).move j x) - u x) -
          ∑ i, ((A N).rate i : ℂ) * (u ((A N).move i x) - u x))
      rw [hQ, hP]
  -- the correlations, written with the operators
  have hcorr : ∀ T N (k : ℝ),
      (c T N : ℂ) * inner ℂ (F T N) (evolve (mix (P N) (Q N) k) (s T N) (G T N)) =
        ((c T N * ∑' x, f T N x * ((A N).blend (B N) k).later (l T N) (g T N) x : ℝ) : ℂ) := by
    intro T N k
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    refine congrArg ((c T N : ℂ) * ·) ((lp.inner_eq_tsum _ _).trans (tsum_congr fun x ↦ ?_))
    have h1 := hev T N ((A N).blend (B N) k) (mix (P N) (Q N) k) (mix_apply (hP N) (hQ N) k)
      (G T N) (g T N) (hG T N) x
    rw [h1, hF T N x, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  have hK' : ∀ᶠ T in lT, ∀ᶠ N in lN,
      |c T N| * (‖F T N‖ * (((s T N).map fun p ↦ ‖p.2‖).prod * ‖G T N‖)) ≤ K := by
    filter_upwards [hK] with T hT
    filter_upwards [hT] with N hN
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hN
    rw [hFn, hGn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hprod T N)
  have hφ' : ∀ᶠ T in lT, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun N ↦ (c T N : ℂ) *
        inner ℂ (F T N) (evolve (mix (P N) (Q N) k) (s T N) (G T N))) lN (𝓝 (φ T k : ℂ)) := by
    filter_upwards [hφ] with T hT k hk
    simp only [hcorr]
    exact (hT k hk).ofReal
  have hmain := tendsto_of_energyBounds (A := P) (B := Q) (c := c) (f := F) (g := G) (s := s)
    (φ := fun T k ↦ (φ T k : ℂ)) (a := (a : ℂ)) hε hC hbounds hs hK' hφ' hk₁
    fun k hk ↦ (ha k hk).ofReal
  exact fun k hk ↦ tendsto_ofReal_iff.1 (hmain k hk)

end FiniteRangeExclusion.Growth.Rings

import GroupApproximation.KExclusion.Whole.PaperFlux

/-!
# The flux of K-exclusion, in the words of Seppäläinen's paper

This file states the main theorems on the flux of K-exclusion once more, with all definitions in one
place and in the words of the paper: T. Seppäläinen, "Second class particles as microscopic
characteristics in totally asymmetric nearest-neighbor K-exclusion processes", Trans. Amer. Math.
Soc. 353 (2001), 4801-4829, arXiv:math/0009040.  Below, [S] is this paper.  The definitions use
nothing but Mathlib.

`flux_no_corners_no_segments`: for every whole number `K ≥ 1` the flux `f` of [S] is strictly
concave on `[0, K]` and has a continuous derivative there.  `flux_eq_mean_crossings`: this `f` is
the mean number of particles that cross a bond in a unit of time, in the limit of long times.

*Proof.*  The definitions say the same as those of `KExclusion/Whole/Statement` and
`KExclusion/Whole/Conjugate`, and the theorems are `Whole.paperStatement` and
`Whole.IsPaperFlux.tendsto_rateUpTo`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KExclusionFlux

/-! ## 1. The attempts to jump -/

/-- What a clock shows in a stretch of time: how often it rings, and the times, in no particular
order. -/
abbrev Reading : Type :=
  Σ k : ℕ, (Fin k → ℝ)

/-- The law of a Poisson process whose mean number of points in a set `A` is `ν A`: there are `k`
points, and they lie in `A₁, …, A_k`, with probability `exp (-ν ℝ) * ν A₁ * ⋯ * ν A_k / k!`. -/
noncomputable def poisson (ν : Measure ℝ) : Measure Reading :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (Real.exp (-ν.real univ)) / (k.factorial : ℝ≥0∞)) •
      (Measure.pi fun _ : Fin k ↦ ν).map (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k)

/-- All attempts. The entry `(i, n)` lists the points of `D_i` in the time from `n` to `n + 1`. -/
abbrev Clocks : Type :=
  ℤ × ℕ → Reading

/-- The law of the family `{D_i : i ∈ ℤ}`, [S], Section 2.1 and again Section 4.1: "a collection of
mutually independent rate 1 Poisson jump time processes on the time line (0,∞)". Each process is put
together from independent ones on the stretches from `n` to `n + 1`. -/
noncomputable def law : Measure Clocks :=
  Measure.infinitePi fun e : ℤ × ℕ ↦ poisson (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))

/-- `t` is an epoch of `D_i`, [S], Section 2.1: "At each epoch of D_i a jump from site i to site i+1
is attempted". -/
def Epoch (ω : Clocks) (i : ℤ) (t : ℝ≥0) : Prop :=
  ∃ (n : ℕ) (k : Fin (ω (i, n)).1), (ω (i, n)).2 k = t

/-! ## 2. The flux `f` as it is defined in the paper -/

/-- The start `ξ^k(i, 0)`, [S], Section 4.1, the formula after (4.6): `0` for `i ≥ 0` and `-K i` for
`i < 0`. It does not depend on `k`. -/
def wedge (K : ℕ) (i : ℤ) : ℤ :=
  if 0 ≤ i then 0 else -(K * i)

/-- `ξ` is the process `ξ^k`, [S], Section 4.1, the formulas before (4.7): "at epochs t of D_{i+k},
ξ^k(i,t) = min{ξ^k(i,t-)+1, ξ^k(i-1,t-), ξ^k(i+1,t-)+K}". Between the epochs of `D_{i+k}` the number
`ξ^k(i, t)` stays (`still`), and at an epoch `t-` stands for all times shortly before `t`
(`jump`). -/
structure WedgeRuns (K : ℕ) (k : ℤ) (ω : Clocks) (ξ : ℝ≥0 → ℤ → ℤ) : Prop where
  start : ∀ i, ξ 0 i = wedge K i
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ Epoch ω (i + k) r) → ξ t i = ξ s i
  jump : ∀ i t, Epoch ω (i + k) t →
    ∀ᶠ s in 𝓝[<] t, ξ t i = min (ξ s i + 1) (min (ξ s (i - 1)) (ξ s (i + 1) + K))

/-- `g` is the function defined by [S], (5.2): almost surely "lim_{n→∞} (1/n) ξ^{[nr]}([nx], nt) =
t g(x/t) for all x, r ∈ ℝ and t > 0". Here `[x]` is read as the largest whole number that is at
most `x`. -/
def IsShape (K : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂law, ∀ ξ : ℤ → ℝ≥0 → ℤ → ℤ, (∀ k, WedgeRuns K k ω (ξ k)) →
    ∀ (x r : ℝ) (t : ℝ≥0), 0 < t →
      Tendsto (fun n : ℕ ↦ (ξ ⌊n * r⌋ (n * t) ⌊n * x⌋ : ℝ) / n) atTop (𝓝 (t * g (x / t)))

/-- `f` is the conjugate of `g` on `[0, K]`. By [S], (2.8), `g(x)` is the supremum of `f(ρ) - x ρ`
over `0 ≤ ρ ≤ K`; so `f(ρ)` is the infimum of `g(x) + x ρ` over all real `x`. -/
def IsConjugate (K : ℕ) (g f : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) K, IsGLB (range fun x : ℝ ↦ g x + x * ρ) (f ρ)

/-- **`f` is the flux**, [S], Section 5, after (5.3): "f is defined as the conjugate of g". Only the
values on `[0, K]` matter. -/
def IsFlux (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IsShape K g ∧ IsConjugate K g f

/-! ## 3. The particles that cross a bond -/

/-- The number of particles at the place `i`, if there were `η i` at the start and `c j` particles
have jumped from `j` to `j + 1`, for every `j`. -/
def load (η : ℤ → ℕ) (c : ℤ → ℕ) (i : ℤ) : ℤ :=
  η i + c (i - 1) - c i

/-- The condition for a jump from `i` to `i + 1`, [S], Section 2.1 and (2.1): "there is at least one
particle at i and at most K-1 particles at i+1". -/
def CanJump (K : ℕ) (η : ℤ → ℕ) (c : ℤ → ℕ) (i : ℤ) : Prop :=
  1 ≤ load η c i ∧ load η c (i + 1) ≤ K - 1

open Classical in
/-- The process of [S], Section 2.1, from the start `η`: `c t i` particles have jumped from `i` to
`i + 1` up to the time `t`. At an epoch of `D_i` a jump is "successfully executed if the rules
permit", and otherwise nothing happens. -/
structure Runs (K : ℕ) (η : ℤ → ℕ) (ω : Clocks) (c : ℝ≥0 → ℤ → ℕ) : Prop where
  start : ∀ i, c 0 i = 0
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ Epoch ω i r) → c t i = c s i
  jump : ∀ i t, Epoch ω i t →
    ∀ᶠ s in 𝓝[<] t, c t i = if CanJump K η (c s) i then c s i + 1 else c s i

open Classical in
/-- The number of particles that have jumped from `0` to `1` up to the time `T`; zero in the
exceptional cases of probability zero in which the attempts do not determine the process. -/
noncomputable def crossed (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) (ω : Clocks) : ℕ :=
  if h : ∃! c, Runs K η ω c then h.choose T 0 else 0

/-- Evenly spread particles of the density `ρ`: the number of particles in `k` neighbouring places
differs from `ρ * k` by at most a constant. -/
def Evenly (ρ : ℝ) (η : ℤ → ℕ) : Prop :=
  ∃ D : ℝ, ∀ (i : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (η (i + j) : ℝ) - ρ * k| ≤ D

/-- The mean number of particles that jump from `0` to `1` in a unit of time, up to the time `T`. -/
noncomputable def meanCrossings (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) : ℝ :=
  (∫ ω, (crossed K η T ω : ℝ) ∂law) / T

/-! ## The definitions of this file and those of the library -/

open GroupApproximation.KExclusion

theorem wedgeRuns_iff {K : ℕ} {k : ℤ} {ω : Clocks} {ξ : ℝ≥0 → ℤ → ℤ} :
    WedgeRuns K k ω ξ ↔ Whole.WedgeRuns K k ω ξ :=
  ⟨fun h ↦ ⟨h.start, h.still, h.jump⟩, fun h ↦ ⟨h.start, h.still, h.ring⟩⟩

theorem isShape_iff {K : ℕ} {g : ℝ → ℝ} : IsShape K g ↔ Whole.IsShape K g := by
  unfold IsShape Whole.IsShape
  exact eventually_congr (Eventually.of_forall fun ω ↦ forall_congr' fun ξ ↦
    imp_congr (forall_congr' fun k ↦ wedgeRuns_iff) Iff.rfl)

theorem isFlux_iff {K : ℕ} {f : ℝ → ℝ} : IsFlux K f ↔ Whole.IsPaperFlux K f :=
  ⟨fun ⟨g, h1, h2⟩ ↦ ⟨g, isShape_iff.1 h1, h2⟩, fun ⟨g, h1, h2⟩ ↦ ⟨g, isShape_iff.2 h1, h2⟩⟩

theorem canJump_iff {K : ℕ} {η c : ℤ → ℕ} {i : ℤ} :
    CanJump K η c i ↔ Whole.CanMove K η c i := by
  change 1 ≤ load η c i ∧ load η c (i + 1) ≤ K - 1 ↔ 0 < load η c i ∧ load η c (i + 1) < K
  omega

theorem runs_iff {K : ℕ} {η : ℤ → ℕ} {ω : Clocks} {c : ℝ≥0 → ℤ → ℕ} :
    Runs K η ω c ↔ Whole.Runs K η ω c := by
  constructor
  · intro a
    exact ⟨a.start, a.still, fun i t hr ↦ (a.jump i t hr).mono fun s hs ↦
      hs.trans (if_congr canJump_iff rfl rfl)⟩
  · intro a
    exact ⟨a.start, a.still, fun i t hr ↦ (a.ring i t hr).mono fun s hs ↦
      hs.trans (if_congr canJump_iff.symm rfl rfl)⟩

theorem existsUnique_runs_iff {K : ℕ} {η : ℤ → ℕ} {ω : Clocks} :
    (∃! c, Runs K η ω c) ↔ ∃! c, Whole.Runs K η ω c :=
  existsUnique_congr fun _ ↦ runs_iff

theorem crossed_eq (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) (ω : Clocks) :
    crossed K η T ω = Whole.crossed K η T ω := by
  unfold crossed Whole.crossed
  by_cases h : ∃! c, Runs K η ω c
  · have h' := existsUnique_runs_iff.1 h
    have e : h.choose = h'.choose := h'.unique (runs_iff.1 h.choose_spec.1) h'.choose_spec.1
    rw [dif_pos h, dif_pos h', e]
  · rw [dif_neg h, dif_neg fun h' ↦ h (existsUnique_runs_iff.2 h')]

theorem crossed_real_eq (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) :
    (fun ω ↦ (crossed K η T ω : ℝ)) = fun ω ↦ (Whole.crossed K η T ω : ℝ) :=
  funext fun ω ↦ congrArg Nat.cast (crossed_eq K η T ω)

theorem meanCrossings_eq (K : ℕ) (η : ℤ → ℕ) : meanCrossings K η = Whole.rateUpTo K η :=
  funext fun T ↦ congrArg (fun F : Clocks → ℝ ↦ (∫ ω, F ω ∂law) / T) (crossed_real_eq K η T)

/-! ## 4. The theorems -/

/-- **The flux of K-exclusion has no corners and no line segments**, for every whole number
`K ≥ 1`. Almost surely there is exactly one process `ξ^k` for every `k`; there is a function `f` as
in [S]; and every such `f` is strictly concave on `[0, K]` and has a continuous derivative there. -/
theorem flux_no_corners_no_segments (K : ℕ) (hK : 1 ≤ K) :
    (∀ᵐ ω ∂law, ∀ k, ∃! ξ, WedgeRuns K k ω ξ) ∧ (∃ f, IsFlux K f) ∧
      ∀ f, IsFlux K f →
        StrictConcaveOn ℝ (Icc (0 : ℝ) K) f ∧ ContDiffOn ℝ 1 f (Icc (0 : ℝ) K) := by
  obtain ⟨h1, ⟨f, hf⟩, h3⟩ := Whole.paperStatement K hK
  have h2 : ∀ᵐ ω ∂law, ∀ k, ∃! ξ, Whole.WedgeRuns K k ω ξ := h1
  exact ⟨h2.mono fun ω h k ↦ (existsUnique_congr fun _ ↦ wedgeRuns_iff).2 (h k),
    ⟨f, isFlux_iff.2 hf⟩, fun f hf ↦ h3 f (isFlux_iff.1 hf)⟩

/-- **The flux is the mean number of particles that cross a bond in a unit of time.** For every
density `ρ` in `[0, K]` there are evenly spread starts. For each of them the attempts almost surely
determine the process, the mean number of crossings is finite, and its quotient by the time tends to
`f ρ`. -/
theorem flux_eq_mean_crossings (K : ℕ) (hK : 1 ≤ K) (f : ℝ → ℝ) (hf : IsFlux K f) (ρ : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) K) :
    (∃ η : ℤ → ℕ, (∀ i, η i ≤ K) ∧ Evenly ρ η) ∧
      ∀ η : ℤ → ℕ, (∀ i, η i ≤ K) → Evenly ρ η →
        (∀ᵐ ω ∂law, ∃! c, Runs K η ω c) ∧
          (∀ T, Integrable (fun ω ↦ (crossed K η T ω : ℝ)) law) ∧
            Tendsto (meanCrossings K η) atTop (𝓝 (f ρ)) := by
  refine ⟨⟨Whole.evenStart ρ, evenStart_le hρ.1 hρ.2, evenly_evenStart hρ.1⟩,
    fun η hη he ↦ ⟨?_, fun T ↦ ?_, ?_⟩⟩
  · have h : ∀ᵐ ω ∂law, ∃! c, Whole.Runs K η ω c := Whole.pathsExist K η hη
    exact h.mono fun _ ↦ existsUnique_runs_iff.2
  · rw [crossed_real_eq K η T]
    exact (Whole.fluxIsLimit K ρ η hη he).1 T
  · rw [meanCrossings_eq K η]
    exact (isFlux_iff.1 hf).tendsto_rateUpTo hK hη he

end KExclusionFlux

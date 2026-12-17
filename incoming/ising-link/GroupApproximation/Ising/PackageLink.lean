import Mathlib
import GroupApproximation.Ising.Flat.T2
import GroupApproximation.Ising.PlusStartPower
import GroupApproximation.Ising.Spins
import GroupApproximation.Ising.Torus.Theorem

/-!
# Trial build: the theorems of the package on the cold Ising model, from the theorems of this library
-/

set_option autoImplicit false

namespace ColdIsingPlusStart

/-! ### Spins on a finite set of sites

`V` is a finite set of sites, a configuration `σ : V → Bool` gives each site a spin, `true` for plus
and `false` for minus, and `w` gives each configuration a positive weight. -/

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The equilibrium: the probability of a configuration is proportional to its weight. -/
noncomputable def gibbs (w : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  w σ / ∑ τ, w τ

/-- The probability that the spin at `v` is plus in equilibrium, given all other spins of `σ`. -/
noncomputable def plusChance (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) : ℝ :=
  w (Function.update σ v true) / (w (Function.update σ v true) + w (Function.update σ v false))

/-- The generator of the Glauber dynamics. Each site is updated at rate one, and an update at `v`
gives it plus with probability `plusChance w σ v`. So a plus at `v` becomes a minus at the rate
`1 - plusChance w σ v`, and a minus becomes a plus at the rate `plusChance w σ v`. A jump from `σ`
to another configuration adds its rate to that entry and takes it away from the diagonal. -/
noncomputable def glauber (w : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun σ τ ↦ ∑ v, (if σ v then 1 - plusChance w σ v else plusChance w σ v) *
    ((if Function.update σ v (!σ v) = τ then 1 else 0) - if σ = τ then 1 else 0)

/-- The law of the Glauber dynamics at time `t`, if it starts from the configuration `σ`. -/
noncomputable def lawAt (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) (τ : V → Bool) : ℝ :=
  NormedSpace.exp (t • glauber w) σ τ

end Spins

/-- Plus everywhere. -/
def plus {V : Type*} (_ : V) : Bool := true

/-- Minus everywhere. -/
def minus {V : Type*} (_ : V) : Bool := false

/-! ### Laws on a finite set -/

/-- The total variation distance of two laws. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

/-- The variance of `f` under the law `μ`. -/
noncomputable def variance {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * (f x - ∑ y, μ y * f y) ^ 2

/-- The energy (Dirichlet form) of `f` for the law `μ` and the generator `Q`. -/
noncomputable def energy {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (f : Ω → ℝ) : ℝ :=
  (∑ x, ∑ y, μ x * Q x y * (f x - f y) ^ 2) / 2

/-! ### The Ising model on the torus -/

/-- The sites of the torus `(ℤ/n)^d`. -/
abbrev TorusSite (d n : ℕ) : Type := Fin d → ZMod n

/-- The number of pairs of neighbours `x`, `x + eᵢ` on the torus with unequal spins. For `n ≥ 3`
each pair is counted once. -/
def torusUnequalPairs {d n : ℕ} [NeZero n] (σ : TorusSite d n → Bool) : ℕ :=
  (Finset.univ.filter fun e : TorusSite d n × Fin d ↦
    σ e.1 ≠ σ (e.1 + (Pi.single e.2 1 : TorusSite d n))).card

/-- The weight of a configuration on the torus at inverse temperature `b`. -/
noncomputable def torusWeight {d n : ℕ} [NeZero n] (b : ℝ) (σ : TorusSite d n → Bool) : ℝ :=
  Real.exp (-(b * (torusUnequalPairs σ : ℝ)))

/-! ### The Ising model in a finite part of `ℤ^d` -/

/-- The sites of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The spin at the site `x`: it is given by `σ` in `Λ` and by `η` outside. -/
def spin {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (x : Site d) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else η x

/-- The number of pairs of neighbours `x`, `x + eᵢ` in `ℤ^d` with at least one of the two in `Λ`
and with unequal spins. -/
noncomputable def unequalPairs {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    ℕ :=
  Set.ncard {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
    spin η Λ σ p.1 ≠ spin η Λ σ (p.1 + (Pi.single p.2 1 : Site d))}

/-- The weight of a configuration in `Λ`, with the spins `η` outside, at inverse temperature `b`. -/
noncomputable def weight {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d))
    (σ : Λ → Bool) : ℝ :=
  Real.exp (-(b * (unequalPairs η Λ σ : ℝ)))

/-- The box `{1, …, L}^d`. -/
noncomputable def cube (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 (L : ℤ)

/-- The box in `ℤ^3` of the sites `x` with `-p ≤ x 0 < q` and with `x 1` and `x 2` in
`{1, …, L}`. The coordinate `x 0` is the height. -/
noncomputable def tower (L p q : ℕ) : Finset (Site 3) :=
  Fintype.piFinset fun i ↦ if i = 0 then Finset.Ico (-(p : ℤ)) (q : ℤ) else Finset.Icc 1 (L : ℤ)

/-- The flat boundary condition: minus at the heights below `0`, plus from `0` on. -/
def flat (x : Site 3) : Bool :=
  if 0 ≤ x 0 then true else false

end ColdIsingPlusStart

namespace ColdIsingPlusStart

/-! ### The definitions here and in the other files

Most of them are the same by definition. -/

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gibbs_eq (w : (V → Bool) → ℝ) : gibbs w = FiniteMarkov.normalized w :=
  rfl

theorem glauber_eq (w : (V → Bool) → ℝ) :
    glauber w = FiniteMarkov.heatBath (FiniteMarkov.rule w) :=
  rfl

theorem lawAt_eq (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) :
    lawAt w σ t = fun τ ↦
      FiniteMarkov.semigroup (FiniteMarkov.heatBath (FiniteMarkov.rule w)) t σ τ :=
  rfl

end Spins

theorem tvDist_eq {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : tvDist μ ν = FiniteMarkov.tv μ ν :=
  rfl

/-! ### The torus -/

theorem torusWeight_eq {d n : ℕ} [NeZero n] (b : ℝ) :
    (torusWeight b : (TorusSite d n → Bool) → ℝ) = ColdIsing.Torus.weight b :=
  rfl

theorem torusGibbs_eq {d n : ℕ} [NeZero n] (b : ℝ) :
    gibbs (torusWeight b : (TorusSite d n → Bool) → ℝ) = ColdIsing.Torus.gibbs b := by
  rw [gibbs_eq, torusWeight_eq]
  rfl

theorem torusLaw_eq {d n : ℕ} [NeZero n] (b t : ℝ) :
    (fun τ : TorusSite d n → Bool ↦
      (lawAt (torusWeight b) plus t τ + lawAt (torusWeight b) minus t τ) / 2) =
        ColdIsing.Torus.lawFromBoth b t := by
  rw [torusWeight_eq, lawAt_eq, lawAt_eq]
  rfl

/-! ### The box -/

theorem spin_eq {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    spin η Λ σ = ColdIsing.Spins.glue η Λ σ :=
  rfl

/-- The number of the pairs of neighbours with unequal spins, as a sum over the pairs that touch
`Λ`. -/
theorem unequalPairs_eq {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    (unequalPairs η Λ σ : ℝ) =
      ColdIsing.Spins.unequal Λ (ColdIsing.Spins.glue η Λ σ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ColdIsing.Spins.glue η Λ σ := ⟨_, rfl⟩
  have h1 : {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
      s p.1 ≠ s (p.1 + (Pi.single p.2 1 : Site d))} =
        (((Contours.touching Λ).filter fun e ↦ s e.1 ≠ s (ColdIsing.Spins.tip e) :
          Finset (Contours.Bond d)) : Set (Contours.Bond d)) := by
    refine Set.ext fun p ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter, Contours.mem_touching]
    exact Iff.rfl
  have h2 : ∀ e : Contours.Bond d, ColdIsing.Spins.bad s e =
      if s e.1 ≠ s (ColdIsing.Spins.tip e) then 1 else 0 := by
    intro e
    unfold ColdIsing.Spins.bad
    by_cases h : s e.1 = s (ColdIsing.Spins.tip e)
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
  unfold unequalPairs ColdIsing.Spins.unequal
  rw [spin_eq, ← hs, h1, Set.ncard_coe_finset, Finset.sum_congr rfl fun e _ ↦ h2 e]
  exact (Finset.sum_boole _ _).symm

theorem weight_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    weight b η Λ = ColdIsing.Spins.coldWeight b η Λ := by
  funext σ
  unfold weight ColdIsing.Spins.coldWeight
  rw [unequalPairs_eq, neg_mul]

theorem boxGibbs_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    ColdIsing.Frame.gibbs b η Λ = gibbs (weight b η Λ) := by
  rw [ColdIsing.Spins.gibbs_eq, ← weight_eq, gibbs_eq]

theorem boxGlauber_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    ColdIsing.Frame.glauber b η Λ = glauber (weight b η Λ) := by
  rw [ColdIsing.Spins.glauber_eq, ← weight_eq, glauber_eq]

theorem cube_eq (d L : ℕ) : ColdIsing.Frame.cube d L = cube d L :=
  rfl

/-! ### The flat interface -/

theorem tower_eq (L p q : ℕ) : ColdIsing.Frame.tower 3 L p q = tower L p q := by
  unfold ColdIsing.Frame.tower tower
  refine congrArg Fintype.piFinset (funext fun i ↦ ?_)
  exact if_congr (Fin.ext_iff (a := i) (b := 0)).symm rfl rfl

theorem flat_eq : (ColdIsing.Frame.flatSpins : Site 3 → Bool) = flat := by
  funext x
  unfold ColdIsing.Frame.flatSpins flat
  by_cases h : 0 ≤ x 0
  · rw [if_pos h]
    refine decide_eq_true fun i hi ↦ ?_
    rw [show i = 0 from Fin.ext hi]
    exact h
  · rw [if_neg h]
    exact decide_eq_false fun h' ↦ h (h' 0 rfl)

end ColdIsingPlusStart

namespace ColdIsingPlusStart

/-- **The torus, started from all plus or all minus.** Let `d ≥ 2`. There are `b₁` and an exponent
`c` such that the following holds for each `b ≥ b₁`, for all large `n` and for each `ε` between
`exp (-a * n)` and `1`, where `a > 0` may depend on `b`. Start the Glauber dynamics on the torus
`(ℤ/n)^d` from all plus or from all minus, with probability `1/2` each. Then at all times
`t ≥ (n / ε) ^ c` its law is within `ε` of the equilibrium in total variation. -/
theorem torus_random_start (d : ℕ) (hd : 2 ≤ d) :
    ∃ b₁ c : ℝ, ∀ b : ℝ, b₁ ≤ b → ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ ε : ℝ, Real.exp (-(a * n)) ≤ ε → ε ≤ 1 → ∀ t : ℝ, ((n : ℝ) / ε) ^ c ≤ t →
        tvDist (fun τ : TorusSite d n → Bool ↦
            (lawAt (torusWeight b) plus t τ + lawAt (torusWeight b) minus t τ) / 2)
          (gibbs (torusWeight b)) ≤ ε := by
  obtain ⟨b₁, c, h⟩ := ColdIsing.Torus.randomStart hd
  refine ⟨b₁, c, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, n₀, h'⟩ := h b hb
  refine ⟨a, ha, n₀, ?_⟩
  intro n hne hn ε hε hε1 t ht
  rw [torusLaw_eq, torusGibbs_eq, tvDist_eq]
  exact h' n hn ε hε hε1 t ht

/-- **The box with plus outside, started from all plus.** Let `d ≥ 2`, and let the temperature be
low: `b` is at least `2 * log (128 * d ^ 2)`. Then for each `K ≥ 0` and all large `L` the Glauber
dynamics in the box of side `L` with plus outside, started from all plus, is within `L ^ (-K)` of
its equilibrium in total variation, at all times from `L ^ (33 * d + 12 * K + 14)` on. The exponent
does not depend on `b`. -/
theorem plus_start (d : ℕ) (hd : 2 ≤ d) (b K : ℝ) (hb : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b)
    (hK : 0 ≤ K) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, (L : ℝ) ^ (33 * (d : ℝ) + 12 * K + 14) ≤ t →
      tvDist (lawAt (weight b plus (cube d L)) plus t) (gibbs (weight b plus (cube d L))) ≤
        (L : ℝ) ^ (-K) := by
  obtain ⟨L₀, h⟩ := ColdIsing.PlusStart.tv_plus_start_pow hd hb hK
  refine ⟨L₀, fun L hL t ht ↦ ?_⟩
  have h1 := h L hL t ht
  rw [boxGlauber_eq, boxGibbs_eq, cube_eq] at h1
  exact h1

/-- **A flat interface in dimension three.** There are numbers `C`, `b₀` and `c` such that for each
`b ≥ b₀` and all large `L` the following holds in the box with a square base of side `L` that ends
at two heights with distances `p` and `q` from the level, both between `C * log L` and `2 * L`. With
the flat boundary condition, the variance of a function with values in `[m, M]` is at most
`L ^ (c * b)` times its energy for the Glauber dynamics, plus `L ^ (-60) * (M - m) ^ 2`. -/
theorem flat_interface :
    ∃ C b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p q : ℕ,
      C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
        ∀ (f : (tower L p q → Bool) → ℝ) (m M : ℝ), (∀ σ, m ≤ f σ ∧ f σ ≤ M) →
          variance (gibbs (weight b flat (tower L p q))) f ≤
            (L : ℝ) ^ (c * b) * energy (gibbs (weight b flat (tower L p q)))
                (glauber (weight b flat (tower L p q))) f +
              (L : ℝ) ^ (-60 : ℝ) * (M - m) ^ 2 := by
  obtain ⟨C, b₀, c, h⟩ := ColdIsing.Flat.t2
  refine ⟨C, b₀, c, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h'⟩ := h b hb
  refine ⟨L₀, fun L hL p q hp hq hp' hq' f m M hf ↦ ?_⟩
  have h1 := h' L hL p q hp hq hp' hq'
  rw [boxGlauber_eq, boxGibbs_eq, flat_eq] at h1
  revert f
  rw [← tower_eq]
  intro f hf
  exact h1 f m M hf

end ColdIsingPlusStart

import Mathlib

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, so that a
definition that is accidentally always true, always zero or off by a factor is caught. Nothing here
is part of the compared statements, and nothing here is used in their proofs.

* `gibbs` is a probability, proportional to the weight. `plusChance` is the conditional probability
  of a plus, and it lies strictly between `0` and `1`.
* `glauber`: the rows sum to zero, the entry for the flip of one spin is the rate from the
  docstring, the entry for two or more flips is zero, and the equilibrium is stationary.
* `lawAt`: at time zero it is the start, it solves the forward equation, and its total mass is one.
  With a single site, started from minus, the chance of a plus at time `t` is
  `p * (1 - exp (-t))`: the spin is drawn anew at rate one.
* `tvDist` is `0` for equal laws and `1` for two different point masses.
* `torusUnequalPairs` and `unequalPairs` are `0` for all plus and `2 * d` for a single minus. The
  set that `unequalPairs` counts is finite.
* With one site and plus outside, `plusChance` is `1 / (1 + exp (-(2 * d * b)))`.
* `cube d L` has `L ^ d` sites.
* The last part tests `variance`, `energy`, `tower` and `flat`. The flat configuration in the tower
  has `L ^ 2` unequal pairs, one for each site of the base.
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

namespace ColdIsingPlusStart.ModelTests

/-! ## Helpers -/

theorem ite_yes {α : Type*} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_no {α : Type*} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

theorem mem_set {α : Type*} {p : α → Prop} {x : α} : x ∈ {y | p y} ↔ p x :=
  Iff.rfl

/-! ## 1. The conditional law of one spin -/

section Chance

variable {V : Type*} [DecidableEq V]

theorem flip_ne (σ : V → Bool) (v : V) : σ ≠ Function.update σ v (!σ v) := by
  intro h
  have h' : σ v = !σ v := (congrFun h v).trans (Function.update_self v _ σ)
  cases hb : σ v <;> simp [hb] at h'

theorem flip_flip (σ : V → Bool) (v : V) :
    Function.update (Function.update σ v (!σ v)) v (!Function.update σ v (!σ v) v) = σ := by
  rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]

theorem flip_ne_flip {σ : V → Bool} {u v : V} (huv : u ≠ v) :
    Function.update σ u (!σ u) ≠ Function.update σ v (!σ v) := by
  intro h
  have h' := congrFun h u
  rw [Function.update_self, Function.update_of_ne huv] at h'
  cases hb : σ u <;> simp [hb] at h'

theorem plusChance_update (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) (s : Bool) :
    plusChance w (Function.update σ v s) v = plusChance w σ v := by
  unfold plusChance
  rw [Function.update_idem, Function.update_idem]

/-- The conditional probability of a plus lies strictly between `0` and `1`. -/
example (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (σ : V → Bool) (v : V) :
    0 < plusChance w σ v ∧ plusChance w σ v < 1 := by
  have h₁ := hw (Function.update σ v true)
  have h₂ := hw (Function.update σ v false)
  unfold plusChance
  exact ⟨div_pos h₁ (add_pos h₁ h₂),
    (div_lt_one (add_pos h₁ h₂)).2 (lt_add_of_pos_right _ h₂)⟩

/-- It does not depend on the present spin at `v`. -/
example (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) :
    plusChance w (Function.update σ v true) v = plusChance w (Function.update σ v false) v := by
  rw [plusChance_update, plusChance_update]

/-- If all weights are equal, it is `1 / 2`. -/
example (σ : V → Bool) (v : V) : plusChance (fun _ ↦ 1) σ v = 1 / 2 := by
  simp only [plusChance]
  norm_num

/-- With a single site there is nothing but the new spin after an update. -/
theorem update_one [Subsingleton V] (σ : V → Bool) (v : V) (s : Bool) :
    Function.update σ v s = fun _ ↦ s := by
  funext u
  rw [Subsingleton.elim u v, Function.update_self]

theorem chance_one [Subsingleton V] (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) :
    plusChance w σ v = w plus / (w plus + w minus) := by
  unfold plusChance
  rw [update_one σ v true, update_one σ v false]
  rfl

end Chance

/-! ## 2. The equilibrium and the dynamics -/

section Dynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The equilibrium is a probability. -/
theorem sum_gibbs (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) : ∑ σ, gibbs w σ = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun σ _ ↦ hw σ) Finset.univ_nonempty).ne'

/-- It is proportional to the weight. -/
example (w : (V → Bool) → ℝ) (σ τ : V → Bool) : gibbs w σ * w τ = gibbs w τ * w σ := by
  unfold gibbs
  ring

/-- If all weights are equal, each configuration has the probability `1 / 2 ^ #V`. -/
example (σ : V → Bool) : gibbs (fun _ ↦ 1) σ = 1 / 2 ^ Fintype.card V := by
  simp only [gibbs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- `plusChance` is the probability of a plus at `v` in equilibrium, given all other spins. -/
example (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (σ : V → Bool) (v : V) :
    plusChance w σ v = gibbs w (Function.update σ v true) /
      (gibbs w (Function.update σ v true) + gibbs w (Function.update σ v false)) := by
  have h : ∑ τ, w τ ≠ 0 := (Finset.sum_pos (fun τ _ ↦ hw τ) Finset.univ_nonempty).ne'
  unfold gibbs plusChance
  rw [← add_div, div_div_div_cancel_right₀ h]

theorem glauber_apply (w : (V → Bool) → ℝ) (σ τ : V → Bool) :
    glauber w σ τ = ∑ v, (if σ v then 1 - plusChance w σ v else plusChance w σ v) *
      ((if Function.update σ v (!σ v) = τ then 1 else 0) - if σ = τ then 1 else 0) := by
  unfold glauber
  exact Matrix.of_apply _ σ τ

/-- The rows of the generator sum to zero. -/
theorem sum_glauber (w : (V → Bool) → ℝ) (σ : V → Bool) : ∑ τ, glauber w σ τ = 0 := by
  rw [Finset.sum_congr rfl fun τ _ ↦ glauber_apply w σ τ, Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
    ite_yes (Finset.mem_univ _), ite_yes (Finset.mem_univ _), sub_self, mul_zero]

/-- The rate of a jump that flips the spin at `v`: a plus vanishes at the rate
`1 - plusChance w σ v`, and a minus vanishes at the rate `plusChance w σ v`. -/
theorem glauber_flip (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) :
    glauber w σ (Function.update σ v (!σ v)) =
      if σ v then 1 - plusChance w σ v else plusChance w σ v := by
  rw [glauber_apply, Finset.sum_eq_single v]
  · rw [ite_yes (c := Function.update σ v (!σ v) = Function.update σ v (!σ v)) rfl,
      ite_no (flip_ne σ v), sub_zero, mul_one]
  · intro u _ hu
    rw [ite_no (flip_ne_flip hu), ite_no (flip_ne σ v), sub_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- There is no jump that changes two spins at once. -/
example (w : (V → Bool) → ℝ) {σ τ : V → Bool} {u v : V} (huv : u ≠ v) (hu : σ u ≠ τ u)
    (hv : σ v ≠ τ v) : glauber w σ τ = 0 := by
  rw [glauber_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have h₁ : Function.update σ x (!σ x) ≠ τ := by
    intro h
    by_cases hx : x = u
    · refine hv ?_
      rw [← h]
      exact (Function.update_of_ne (fun e ↦ huv (hx.symm.trans e.symm)) _ σ).symm
    · refine hu ?_
      rw [← h]
      exact (Function.update_of_ne (fun e ↦ hx e.symm) _ σ).symm
  have h₂ : σ ≠ τ := fun h ↦ hu (congrFun h u)
  rw [ite_no h₁, ite_no h₂, sub_zero, mul_zero]

/-- The diagonal is minus the total rate of the jumps away. -/
theorem glauber_self (w : (V → Bool) → ℝ) (σ : V → Bool) :
    glauber w σ σ = -∑ v, if σ v then 1 - plusChance w σ v else plusChance w σ v := by
  rw [glauber_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ite_no (c := Function.update σ v (!σ v) = σ) fun h ↦ flip_ne σ v h.symm,
    ite_yes (c := σ = σ) rfl, zero_sub, mul_neg, mul_one]

theorem balance (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (σ : V → Bool) (v : V) :
    gibbs w (Function.update σ v true) * (1 - plusChance w σ v) =
      gibbs w (Function.update σ v false) * plusChance w σ v := by
  have h := (add_pos (hw (Function.update σ v true)) (hw (Function.update σ v false))).ne'
  unfold gibbs plusChance
  have h₁ : 1 - w (Function.update σ v true) /
      (w (Function.update σ v true) + w (Function.update σ v false)) =
        w (Function.update σ v false) /
          (w (Function.update σ v true) + w (Function.update σ v false)) := by
    rw [eq_div_iff h, sub_mul, one_mul, div_mul_cancel₀ _ h]
    ring
  rw [h₁]
  ring

theorem balance_flip (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (σ : V → Bool) (v : V) :
    gibbs w σ * glauber w σ (Function.update σ v (!σ v)) =
      gibbs w (Function.update σ v (!σ v)) * glauber w (Function.update σ v (!σ v)) σ := by
  have h₁ : glauber w (Function.update σ v (!σ v)) σ =
      if (!σ v) then 1 - plusChance w σ v else plusChance w σ v := by
    have h := glauber_flip w (Function.update σ v (!σ v)) v
    rw [flip_flip, Function.update_self, plusChance_update] at h
    exact h
  rw [glauber_flip, h₁]
  have h₂ := balance w hw σ v
  cases hb : σ v
  · have h₃ : Function.update σ v false = σ := by
      rw [← hb, Function.update_eq_self]
    rw [h₃] at h₂
    simpa using h₂.symm
  · have h₃ : Function.update σ v true = σ := by
      rw [← hb, Function.update_eq_self]
    rw [h₃] at h₂
    simpa using h₂

/-- In equilibrium each jump is as frequent as the jump back. -/
theorem gibbs_reversible (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (σ τ : V → Bool) :
    gibbs w σ * glauber w σ τ = gibbs w τ * glauber w τ σ := by
  by_cases h : ∃ v, Function.update σ v (!σ v) = τ
  · obtain ⟨v, rfl⟩ := h
    exact balance_flip w hw σ v
  · have h₁ : ∀ v, Function.update σ v (!σ v) ≠ τ := fun v hv ↦ h ⟨v, hv⟩
    have h₂ : ∀ v, Function.update τ v (!τ v) ≠ σ := fun v hv ↦ h ⟨v, by
      rw [← hv]
      exact flip_flip τ v⟩
    by_cases e : σ = τ
    · rw [e]
    · have h₃ : glauber w σ τ = 0 := by
        rw [glauber_apply]
        exact Finset.sum_eq_zero fun v _ ↦ by
          rw [ite_no (h₁ v), ite_no e, sub_zero, mul_zero]
      have h₄ : glauber w τ σ = 0 := by
        rw [glauber_apply]
        exact Finset.sum_eq_zero fun v _ ↦ by
          rw [ite_no (h₂ v), ite_no (Ne.symm e), sub_zero, mul_zero]
      rw [h₃, h₄, mul_zero, mul_zero]

/-- The equilibrium is stationary. -/
example (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (τ : V → Bool) :
    ∑ σ, gibbs w σ * glauber w σ τ = 0 := by
  rw [Finset.sum_congr rfl fun σ _ ↦ gibbs_reversible w hw σ τ, ← Finset.mul_sum, sum_glauber,
    mul_zero]

/-- At time zero the law is the point mass at the start. -/
theorem lawAt_zero (w : (V → Bool) → ℝ) (σ τ : V → Bool) :
    lawAt w σ 0 τ = if σ = τ then 1 else 0 := by
  unfold lawAt
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]

theorem hasDerivAt_entry (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) (τ : V → Bool) :
    HasDerivAt (fun s ↦ lawAt w σ s τ) ((NormedSpace.exp (t • glauber w) * glauber w) σ τ) t := by
  letI : NormedRing (Matrix (V → Bool) (V → Bool) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (V → Bool) (V → Bool) ℝ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (V → Bool) (V → Bool) ℝ) := FiniteDimensional.complete ℝ _
  let entry : Matrix (V → Bool) (V → Bool) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M σ τ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.toContinuousLinearMap entry).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (glauber w) t)

/-- The law solves the forward equation of the generator. -/
theorem hasDerivAt_lawAt (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) (τ : V → Bool) :
    HasDerivAt (fun s ↦ lawAt w σ s τ) (∑ ρ, lawAt w σ t ρ * glauber w ρ τ) t := by
  have h := hasDerivAt_entry w σ t τ
  rw [Matrix.mul_apply] at h
  exact h

/-- At time zero the law moves with the rates of the generator. -/
example (w : (V → Bool) → ℝ) (σ τ : V → Bool) :
    HasDerivAt (fun s ↦ lawAt w σ s τ) (glauber w σ τ) 0 := by
  have h := hasDerivAt_lawAt w σ 0 τ
  have e : ∑ ρ, lawAt w σ 0 ρ * glauber w ρ τ = glauber w σ τ := by
    rw [Finset.sum_eq_single σ]
    · rw [lawAt_zero, ite_yes (c := σ = σ) rfl, one_mul]
    · intro ρ _ hρ
      rw [lawAt_zero, ite_no (Ne.symm hρ), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ σ) h'
  rw [e] at h
  exact h

/-- The total mass of the law is one at each time. -/
theorem sum_lawAt (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) : ∑ τ, lawAt w σ t τ = 1 := by
  have h : ∀ s, HasDerivAt (fun r ↦ ∑ τ, lawAt w σ r τ) 0 s := by
    intro s
    have h₁ : HasDerivAt (fun r ↦ ∑ τ, lawAt w σ r τ)
        (∑ τ, ∑ ρ, lawAt w σ s ρ * glauber w ρ τ) s :=
      HasDerivAt.fun_sum fun τ _ ↦ hasDerivAt_lawAt w σ s τ
    have h₂ : ∑ τ, ∑ ρ, lawAt w σ s ρ * glauber w ρ τ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun ρ _ ↦ by rw [← Finset.mul_sum, sum_glauber, mul_zero]
    rw [h₂] at h₁
    exact h₁
  have h₁ : ∑ τ, lawAt w σ t τ = ∑ τ, lawAt w σ 0 τ :=
    is_const_of_deriv_eq_zero (f := fun r ↦ ∑ τ, lawAt w σ r τ)
      (fun s ↦ (h s).differentiableAt) (fun s ↦ (h s).deriv) t 0
  rw [h₁, Finset.sum_congr rfl fun τ _ ↦ lawAt_zero w σ τ, Finset.sum_ite_eq,
    ite_yes (Finset.mem_univ _)]

/-! ### A single site -/

theorem univ_one [Subsingleton V] (v : V) : (Finset.univ : Finset (V → Bool)) = {plus, minus} := by
  refine Finset.ext fun σ ↦ ?_
  have h : σ = plus ∨ σ = minus := by
    cases hb : σ v
    · exact Or.inr (funext fun u ↦ (congrArg σ (Subsingleton.elim u v)).trans hb)
    · exact Or.inl (funext fun u ↦ (congrArg σ (Subsingleton.elim u v)).trans hb)
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact h

theorem sum_one [Subsingleton V] (v : V) (f : (V → Bool) → ℝ) :
    ∑ σ, f σ = f plus + f minus := by
  rw [univ_one v]
  exact Finset.sum_pair fun h ↦ Bool.false_ne_true (congrFun h v).symm

/-- With a single site the equilibrium is the conditional law of its spin. -/
example [Subsingleton V] (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) :
    gibbs w plus = plusChance w σ v := by
  unfold gibbs
  rw [sum_one v, chance_one]

/-- **The clock rings at rate one.** With a single site, started from minus, the chance of a plus at
time `t` is `p * (1 - exp (-t))`, where `p` is its chance in equilibrium. -/
example [Subsingleton V] (w : (V → Bool) → ℝ) (v : V) (t : ℝ) :
    lawAt w minus t plus = plusChance w plus v * (1 - Real.exp (-t)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = plusChance w plus v := ⟨_, rfl⟩
  have q₁ : glauber w plus plus = -(1 - p) := by
    rw [glauber_self, Fintype.sum_subsingleton _ v, ite_yes (show plus v = true from rfl), ← hp]
  have q₂ : glauber w minus plus = p := by
    have e : Function.update (minus : V → Bool) v (!minus v) = plus := update_one _ v _
    have h := glauber_flip w minus v
    rw [e, ite_no (show ¬ minus v = true from Bool.false_ne_true), chance_one,
      ← chance_one w plus v, ← hp] at h
    exact h
  have hf : ∀ s, HasDerivAt (fun r ↦ lawAt w minus r plus) (p - lawAt w minus s plus) s := by
    intro s
    have h := hasDerivAt_lawAt w minus s plus
    have e : ∑ ρ, lawAt w minus s ρ * glauber w ρ plus = p - lawAt w minus s plus := by
      have m := sum_lawAt w minus s
      rw [sum_one v] at m ⊢
      rw [q₁, q₂]
      linear_combination p * m
    rw [e] at h
    exact h
  have hg : ∀ s, HasDerivAt
      (fun r ↦ lawAt w minus r plus * Real.exp r - p * Real.exp r) 0 s := by
    intro s
    have h := ((hf s).mul (Real.hasDerivAt_exp s)).sub ((Real.hasDerivAt_exp s).const_mul p)
    exact h.congr_deriv (by ring)
  have hc : lawAt w minus t plus * Real.exp t - p * Real.exp t =
      lawAt w minus 0 plus * Real.exp 0 - p * Real.exp 0 :=
    is_const_of_deriv_eq_zero (f := fun r ↦ lawAt w minus r plus * Real.exp r - p * Real.exp r)
      (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hne : (minus : V → Bool) ≠ plus := fun h ↦ Bool.false_ne_true (congrFun h v)
  rw [lawAt_zero, ite_no hne, Real.exp_zero] at hc
  have hE : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← hp]
  linear_combination Real.exp (-t) * hc - (lawAt w minus t plus - p) * hE

end Dynamics

/-! ## 3. The distance of two laws -/

section Distance

variable {Ω : Type*} [Fintype Ω]

/-- The distance of a law from itself is zero. -/
example (μ : Ω → ℝ) : tvDist μ μ = 0 := by
  simp [tvDist]

/-- The distance of two different point masses is one. -/
example [DecidableEq Ω] {x y : Ω} (hxy : x ≠ y) :
    tvDist (fun z ↦ if z = x then 1 else 0) (fun z ↦ if z = y then 1 else 0) = 1 := by
  have h : ∀ z : Ω, |(if z = x then (1 : ℝ) else 0) - if z = y then 1 else 0| =
      (if z = x then 1 else 0) + if z = y then 1 else 0 := by
    intro z
    by_cases hx : z = x
    · have hy : z ≠ y := fun hy ↦ hxy (hx.symm.trans hy)
      rw [ite_yes hx, ite_no hy, sub_zero, add_zero, abs_one]
    · by_cases hy : z = y
      · rw [ite_no hx, ite_yes hy, zero_sub, abs_neg, abs_one, zero_add]
      · rw [ite_no hx, ite_no hy, sub_zero, abs_zero, add_zero]
  have s : ∀ a : Ω, ∑ z, (if z = a then (1 : ℝ) else 0) = 1 := fun a ↦ by
    rw [Finset.sum_ite_eq', ite_yes (Finset.mem_univ _)]
  simp only [tvDist]
  rw [Finset.sum_congr rfl fun z _ ↦ h z, Finset.sum_add_distrib, s, s]
  norm_num

/-- The distance of a coin with chances `3 / 4` and `1 / 4` from a fair coin is `1 / 4`. -/
example : tvDist (fun x ↦ cond x (3 / 4) (1 / 4)) (fun _ : Bool ↦ 1 / 2) = 1 / 4 := by
  have h₁ : |(3 : ℝ) / 4 - 1 / 2| = 1 / 4 := by
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h₂ : |(1 : ℝ) / 4 - 1 / 2| = 1 / 4 := by
    rw [abs_of_nonpos (by norm_num)]
    norm_num
  simp only [tvDist, Fintype.sum_bool, cond_true, cond_false]
  rw [h₁, h₂]
  norm_num

end Distance

/-! ## 4. The pairs of neighbours with unequal spins -/

/-- The pairs `x`, `x + e i` that contain a given `v`: there are `2 * d` of them. -/
theorem exists_star {A : Type*} [AddCommGroup A] [DecidableEq A] {d : ℕ} (e : Fin d → A)
    (he : ∀ i, e i ≠ 0) (v : A) :
    ∃ F : Finset (A × Fin d), F.card = 2 * d ∧ ∀ p, p ∈ F ↔ p.1 = v ∨ p.1 + e p.2 = v := by
  have g₁ : Function.Injective fun i : Fin d ↦ (v, i) := fun _ _ h ↦ (Prod.ext_iff.1 h).2
  have g₂ : Function.Injective fun i : Fin d ↦ (v - e i, i) := fun _ _ h ↦ (Prod.ext_iff.1 h).2
  have h₁ : (Finset.univ.image fun i : Fin d ↦ (v, i)).card = d := by
    rw [Finset.card_image_of_injective _ g₁, Finset.card_univ, Fintype.card_fin]
  have h₂ : (Finset.univ.image fun i : Fin d ↦ (v - e i, i)).card = d := by
    rw [Finset.card_image_of_injective _ g₂, Finset.card_univ, Fintype.card_fin]
  have h₃ : Disjoint (Finset.univ.image fun i : Fin d ↦ (v, i))
      (Finset.univ.image fun i : Fin d ↦ (v - e i, i)) := by
    refine Finset.disjoint_left.2 fun p hp hq ↦ ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hq
    have h : v = v - e j := (Prod.ext_iff.1 (hi.trans hj.symm)).1
    exact he j (sub_eq_self.1 h.symm)
  refine ⟨(Finset.univ.image fun i : Fin d ↦ (v, i)) ∪
    Finset.univ.image fun i : Fin d ↦ (v - e i, i), ?_, fun p ↦ ?_⟩
  · rw [Finset.card_union_eq_card_add_card.2 h₃, h₁, h₂, two_mul]
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩)
      · subst h
        exact Or.inl rfl
      · subst h
        exact Or.inr (sub_add_cancel v (e i))
    · rintro (h | h)
      · exact Or.inl ⟨p.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
      · exact Or.inr ⟨p.2, Finset.mem_univ _, Prod.ext (sub_eq_of_eq_add h.symm) rfl⟩

/-- Minus at `v` only: two sites have unequal spins if one of them is `v`. -/
theorem one_minus {α : Type*} [DecidableEq α] {v x y : α} (hxy : x ≠ y) :
    decide (x ≠ v) ≠ decide (y ≠ v) ↔ x = v ∨ y = v := by
  by_cases hx : x = v
  · have hy : y ≠ v := fun hy ↦ hxy (hx.trans hy.symm)
    simp [hx, hy]
  · by_cases hy : y = v
    · simp [hx, hy]
    · simp [hx, hy]

/-! ### On the torus -/

section Torus

variable {d n : ℕ} [NeZero n]

/-- All plus: no unequal pair. -/
theorem torus_plus : torusUnequalPairs (plus : TorusSite d n → Bool) = 0 := by
  unfold torusUnequalPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ h ↦ h (Eq.refl true)

/-- All minus: no unequal pair. -/
theorem torus_minus : torusUnequalPairs (minus : TorusSite d n → Bool) = 0 := by
  unfold torusUnequalPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ h ↦ h (Eq.refl false)

/-- A single minus: `2 * d` unequal pairs. -/
theorem torus_one_minus (hn : 1 < n) (v : TorusSite d n) :
    torusUnequalPairs (fun x ↦ decide (x ≠ v)) = 2 * d := by
  haveI : Fact (1 < n) := ⟨hn⟩
  have he : ∀ i : Fin d, (Pi.single i 1 : TorusSite d n) ≠ 0 := by
    intro i h
    have h' := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact one_ne_zero h'
  obtain ⟨F, hF, hF'⟩ := exists_star (fun i ↦ (Pi.single i 1 : TorusSite d n)) he v
  have hmem : ∀ p : TorusSite d n × Fin d,
      p ∈ F ↔ p.1 = v ∨ p.1 + (Pi.single p.2 1 : TorusSite d n) = v := hF'
  rw [← hF]
  unfold torusUnequalPairs
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  have hne : p.1 ≠ p.1 + (Pi.single p.2 1 : TorusSite d n) := fun h ↦ he p.2 (left_eq_add.1 h)
  rw [Finset.mem_filter, hmem, ← one_minus hne]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- For instance on the torus with side three. -/
example (v : TorusSite d 3) : torusUnequalPairs (fun x ↦ decide (x ≠ v)) = 2 * d :=
  torus_one_minus (by norm_num) v

/-- All plus and all minus have the largest weight, which is one. -/
example (b : ℝ) : torusWeight b (plus : TorusSite d n → Bool) = 1 ∧
    torusWeight b (minus : TorusSite d n → Bool) = 1 := by
  unfold torusWeight
  rw [torus_plus, torus_minus, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]
  exact ⟨rfl, rfl⟩

/-- A single minus has the weight `exp (-(2 * d * b))`. -/
example (hn : 1 < n) (b : ℝ) (v : TorusSite d n) :
    torusWeight b (fun x ↦ decide (x ≠ v)) = Real.exp (-(2 * d * b)) := by
  unfold torusWeight
  rw [torus_one_minus hn, Nat.cast_mul, Nat.cast_ofNat]
  exact congrArg Real.exp (by ring)

end Torus

/-! ### In a finite part of the lattice -/

section Lattice

variable {d : ℕ}

/-- Inside `Λ` the spin is the one of the configuration. -/
example (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (x : Λ) :
    spin η Λ σ x.1 = σ x := by
  simp [spin]

/-- Outside `Λ` it is the one of the boundary condition. -/
example (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) {x : Site d} (hx : x ∉ Λ) :
    spin η Λ σ x = η x := by
  simp [spin, hx]

/-- The set of pairs that `unequalPairs` counts is finite, so its number is a true number. -/
example (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
      spin η Λ σ p.1 ≠ spin η Λ σ (p.1 + (Pi.single p.2 1 : Site d))}.Finite := by
  refine Set.Finite.subset (Finset.finite_toSet ((Λ ×ˢ (Finset.univ : Finset (Fin d))) ∪
    (Λ ×ˢ (Finset.univ : Finset (Fin d))).image fun q : Site d × Fin d ↦
      (q.1 - (Pi.single q.2 1 : Site d), q.2))) fun p hp ↦ ?_
  obtain ⟨h, _⟩ := mem_set.1 hp
  refine Finset.mem_coe.2 (Finset.mem_union.2 ?_)
  rcases h with h | h
  · exact Or.inl (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
  · exact Or.inr (Finset.mem_image.2 ⟨(p.1 + (Pi.single p.2 1 : Site d), p.2),
      Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, Prod.ext (add_sub_cancel_right p.1 _) rfl⟩)

theorem unequalPairs_eq_card (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool)
    (F : Finset (Site d × Fin d))
    (hF : ∀ p : Site d × Fin d, p ∈ F ↔ (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
      spin η Λ σ p.1 ≠ spin η Λ σ (p.1 + (Pi.single p.2 1 : Site d))) :
    unequalPairs η Λ σ = F.card := by
  unfold unequalPairs
  rw [← Set.ncard_coe_finset F]
  exact congrArg Set.ncard
    (Set.ext fun p ↦ mem_set.trans ((hF p).symm.trans Finset.mem_coe.symm))

theorem spin_plus (Λ : Finset (Site d)) (x : Site d) : spin plus Λ plus x = true := by
  unfold spin
  split <;> rfl

/-- All plus with plus outside: no unequal pair. -/
theorem unequalPairs_plus (Λ : Finset (Site d)) : unequalPairs plus Λ plus = 0 :=
  (unequalPairs_eq_card plus Λ plus ∅ fun p ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty p),
    fun h ↦ absurd ((spin_plus Λ p.1).trans (spin_plus Λ _).symm) h.2⟩).trans Finset.card_empty

/-- Pairs outside `Λ` are not counted: if `Λ` is empty, there is nothing to count, whatever the
boundary condition is. -/
example (η : Site d → Bool) (σ : (∅ : Finset (Site d)) → Bool) : unequalPairs η ∅ σ = 0 :=
  (unequalPairs_eq_card η ∅ σ ∅ fun p ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty p),
    fun h ↦ h.1.elim (fun h' ↦ absurd h' (Finset.notMem_empty _))
      fun h' ↦ absurd h' (Finset.notMem_empty _)⟩).trans Finset.card_empty

theorem spin_one_minus (v x : Site d) : spin plus {v} minus x = decide (x ≠ v) := by
  by_cases h : x = v
  · simp [spin, minus, h]
  · simp [spin, plus, h]

/-- One site with minus and plus all around it: `2 * d` unequal pairs. -/
theorem unequalPairs_one_minus (v : Site d) : unequalPairs plus {v} minus = 2 * d := by
  have he : ∀ i : Fin d, (Pi.single i 1 : Site d) ≠ 0 := by
    intro i h
    have h' := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact one_ne_zero h'
  obtain ⟨F, hF, hF'⟩ := exists_star (fun i ↦ (Pi.single i 1 : Site d)) he v
  have hmem : ∀ p : Site d × Fin d,
      p ∈ F ↔ p.1 = v ∨ p.1 + (Pi.single p.2 1 : Site d) = v := hF'
  refine (unequalPairs_eq_card plus {v} minus F fun p ↦ ?_).trans hF
  have hne : p.1 ≠ p.1 + (Pi.single p.2 1 : Site d) := fun h ↦ he p.2 (left_eq_add.1 h)
  rw [spin_one_minus, spin_one_minus, one_minus hne, hmem, Finset.mem_singleton,
    Finset.mem_singleton]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

theorem weight_plus (b : ℝ) (Λ : Finset (Site d)) : weight b plus Λ plus = 1 := by
  unfold weight
  rw [unequalPairs_plus, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]

theorem weight_one_minus (b : ℝ) (v : Site d) :
    weight b plus {v} minus = Real.exp (-(2 * d * b)) := by
  unfold weight
  rw [unequalPairs_one_minus, Nat.cast_mul, Nat.cast_ofNat]
  exact congrArg Real.exp (by ring)

/-- **One site with plus outside** is plus with probability `1 / (1 + exp (-(2 * d * b)))`. -/
example (b : ℝ) (v : Site d) (σ : ({v} : Finset (Site d)) → Bool) :
    plusChance (weight b plus {v}) σ ⟨v, Finset.mem_singleton_self v⟩ =
      1 / (1 + Real.exp (-(2 * d * b))) := by
  haveI : Subsingleton ({v} : Finset (Site d)) :=
    ⟨fun x y ↦ Subtype.ext ((Finset.mem_singleton.1 x.2).trans (Finset.mem_singleton.1 y.2).symm)⟩
  rw [chance_one, weight_plus, weight_one_minus]

/-! ### The box -/

/-- The box `{1, …, L}^d` has `L ^ d` sites. -/
example (L : ℕ) : (cube d L).card = L ^ d := by
  have e : ((L : ℤ) + 1 - 1).toNat = L := by omega
  unfold cube
  rw [Fintype.card_piFinset_const, Int.card_Icc, e]

theorem mem_cube {L : ℕ} {x : Site d} : x ∈ cube d L ↔ ∀ i, 1 ≤ x i ∧ x i ≤ L := by
  unfold cube
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

/-- The site with all coordinates `1` lies in it. -/
example {L : ℕ} (hL : 1 ≤ L) : (fun _ ↦ 1 : Site d) ∈ cube d L :=
  mem_cube.2 fun _ ↦ ⟨le_rfl, by exact_mod_cast hL⟩

/-- The origin does not. -/
example (hd : 0 < d) (L : ℕ) : (0 : Site d) ∉ cube d L := by
  intro h
  have h' : (1 : ℤ) ≤ 0 := (mem_cube.1 h ⟨0, hd⟩).1
  omega

end Lattice

/-! ## 5. Only for `flat_interface`: `variance`, `energy`, `tower` and `flat` -/

section Interface

/-- The variance of a constant is zero. -/
example {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∑ x, μ x = 1) (c : ℝ) :
    variance μ (fun _ ↦ c) = 0 := by
  have e : ∑ y, μ y * c = c := by
    rw [← Finset.sum_mul, hμ, one_mul]
  simp only [variance]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [e, sub_self]
  ring

/-- The variance of one toss of a fair coin is `1 / 4`. -/
example : variance (fun _ : Bool ↦ 1 / 2) (fun x ↦ cond x 1 0) = 1 / 4 := by
  simp only [variance, Fintype.sum_bool, cond_true, cond_false]
  norm_num

/-- The energy of a constant is zero. -/
example {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (c : ℝ) :
    energy μ Q (fun _ ↦ c) = 0 := by
  simp [energy]

/-- A fair coin that is turned over at rate one: the energy is `1 / 2`, twice the variance, as it
has to be for a chain with spectral gap two. -/
example : energy (fun _ : Bool ↦ 1 / 2) (Matrix.of fun x y ↦ if x = y then -1 else 1)
    (fun x ↦ cond x 1 0) = 1 / 2 := by
  simp only [energy, Fintype.sum_bool, Matrix.of_apply]
  norm_num

/-- The boundary condition `flat` is plus from height `0` on. -/
theorem flat_true {x : Site 3} (h : 0 ≤ x 0) : flat x = true := by
  unfold flat
  exact ite_yes h

/-- Below height `0` it is minus. -/
theorem flat_false {x : Site 3} (h : x 0 < 0) : flat x = false := by
  unfold flat
  exact ite_no (not_le.2 h)

theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

theorem mem_tower {L p q : ℕ} {x : Site 3} : x ∈ tower L p q ↔
    (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ (1 ≤ x 1 ∧ x 1 ≤ L) ∧ 1 ≤ x 2 ∧ x 2 ≤ L := by
  unfold tower
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    rw [ite_yes (c := (0 : Fin 3) = 0) rfl, Finset.mem_Ico] at h₀
    rw [ite_no (show ¬ (1 : Fin 3) = 0 by decide), Finset.mem_Icc] at h₁
    rw [ite_no (show ¬ (2 : Fin 3) = 0 by decide), Finset.mem_Icc] at h₂
    exact ⟨h₀, h₁, h₂⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    rcases fin_three i with rfl | rfl | rfl
    · rw [ite_yes (c := (0 : Fin 3) = 0) rfl, Finset.mem_Ico]
      exact h₀
    · rw [ite_no (show ¬ (1 : Fin 3) = 0 by decide), Finset.mem_Icc]
      exact h₁
    · rw [ite_no (show ¬ (2 : Fin 3) = 0 by decide), Finset.mem_Icc]
      exact h₂

/-- The tower has `p + q` floors with `L ^ 2` sites each. -/
example (L p q : ℕ) : (tower L p q).card = (p + q) * L ^ 2 := by
  have e₀ : ((q : ℤ) - -(p : ℤ)).toNat = p + q := by omega
  have e₁ : ((L : ℤ) + 1 - 1).toNat = L := by omega
  unfold tower
  rw [Fintype.card_piFinset, Fin.prod_univ_three, ite_yes (c := (0 : Fin 3) = 0) rfl,
    ite_no (show ¬ (1 : Fin 3) = 0 by decide), ite_no (show ¬ (2 : Fin 3) = 0 by decide),
    Int.card_Ico, Int.card_Icc, e₀, e₁]
  ring

theorem spin_flat (L p q : ℕ) (x : Site 3) :
    spin flat (tower L p q) (fun y ↦ flat y.1) x = flat x := by
  unfold spin
  split <;> rfl

/-- **The flat configuration in the tower** has `L ^ 2` unequal pairs, one for each site of the
base: each joins the heights `-1` and `0`. -/
example (L p q : ℕ) (hp : 1 ≤ p) :
    unequalPairs flat (tower L p q) (fun y ↦ flat y.1) = L ^ 2 := by
  have hc : ((L : ℤ) + 1 - 1).toNat = L := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℤ × ℤ → Site 3 × Fin 3, ∀ a b, g (a, b) = (![-1, a, b], 0) :=
    ⟨fun c ↦ (![-1, c.1, c.2], 0), fun _ _ ↦ rfl⟩
  have hinj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [hg, hg] at h
    have h₀ := (Prod.ext_iff.1 h).1
    have h₁ : a = a' := congrFun h₀ 1
    have h₂ : b = b' := congrFun h₀ 2
    rw [h₁, h₂]
  have hF : ∀ r : Site 3 × Fin 3,
      r ∈ (Finset.Icc 1 (L : ℤ) ×ˢ Finset.Icc 1 (L : ℤ)).image g ↔
        (r.1 ∈ tower L p q ∨ r.1 + (Pi.single r.2 1 : Site 3) ∈ tower L p q) ∧
          spin flat (tower L p q) (fun y ↦ flat y.1) r.1 ≠
            spin flat (tower L p q) (fun y ↦ flat y.1) (r.1 + (Pi.single r.2 1 : Site 3)) := by
    rintro ⟨x, i⟩
    rw [spin_flat, spin_flat, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, h⟩
      have hab' := Finset.mem_product.1 hab
      rw [hg] at h
      have hx : ![-1, a, b] = x := (Prod.ext_iff.1 h).1
      have hi : (0 : Fin 3) = i := (Prod.ext_iff.1 h).2
      subst hx
      subst hi
      have h₁ : -(p : ℤ) ≤ -1 := by omega
      have h₂ : (-1 : ℤ) < q := by omega
      have h₃ : (-1 : ℤ) < 0 := by omega
      have h₄ : (0 : ℤ) ≤ -1 + 1 := by omega
      have f₁ : flat (![-1, a, b] : Site 3) = false := flat_false h₃
      have f₂ : flat ((![-1, a, b] : Site 3) + (Pi.single 0 1 : Site 3)) = true := by
        refine flat_true ?_
        rw [Pi.add_apply, Pi.single_eq_same]
        exact h₄
      exact ⟨Or.inl (mem_tower.2 ⟨⟨h₁, h₂⟩, Finset.mem_Icc.1 hab'.1, Finset.mem_Icc.1 hab'.2⟩),
        fun h' ↦ Bool.false_ne_true (f₁.symm.trans (h'.trans f₂))⟩
    · rintro ⟨hmem, hne⟩
      have hi : i = 0 := by
        by_contra hi
        have h₀ : (x + (Pi.single i 1 : Site 3)) 0 = x 0 := by
          rw [Pi.add_apply, Pi.single_apply, ite_no (Ne.symm hi), add_zero]
        have e : flat x = flat (x + (Pi.single i 1 : Site 3)) := by
          unfold flat
          rw [h₀]
        exact hne e
      subst hi
      have h₀ : (x + (Pi.single 0 1 : Site 3)) 0 = x 0 + 1 := by
        rw [Pi.add_apply, Pi.single_eq_same]
      have h₁ : ∀ j : Fin 3, j ≠ 0 → (x + (Pi.single 0 1 : Site 3)) j = x j := by
        intro j hj
        rw [Pi.add_apply, Pi.single_apply, ite_no hj, add_zero]
      have hx₀ : x 0 = -1 := by
        by_contra hcon
        have e : flat x = flat (x + (Pi.single 0 1 : Site 3)) := by
          rcases lt_or_ge (x 0) 0 with h | h
          · have h' : (x + (Pi.single 0 1 : Site 3)) 0 < 0 := by
              rw [h₀]
              omega
            rw [flat_false h, flat_false h']
          · have h' : 0 ≤ (x + (Pi.single 0 1 : Site 3)) 0 := by
              rw [h₀]
              omega
            rw [flat_true h, flat_true h']
        exact hne e
      have hbase : (1 ≤ x 1 ∧ x 1 ≤ L) ∧ 1 ≤ x 2 ∧ x 2 ≤ L := by
        obtain h | h : x ∈ tower L p q ∨ x + (Pi.single 0 1 : Site 3) ∈ tower L p q := hmem
        · exact (mem_tower.1 h).2
        · have h' := (mem_tower.1 h).2
          rw [h₁ 1 (by decide), h₁ 2 (by decide)] at h'
          exact h'
      refine ⟨(x 1, x 2), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 hbase.1, Finset.mem_Icc.2 hbase.2⟩, ?_⟩
      rw [hg]
      refine Prod.ext (funext fun j ↦ ?_) rfl
      rcases fin_three j with rfl | rfl | rfl
      · exact hx₀.symm
      · rfl
      · rfl
  rw [unequalPairs_eq_card flat (tower L p q) _ _ hF, Finset.card_image_of_injective _ hinj,
    Finset.card_product, Int.card_Icc, hc, sq]

end Interface

end ColdIsingPlusStart.ModelTests

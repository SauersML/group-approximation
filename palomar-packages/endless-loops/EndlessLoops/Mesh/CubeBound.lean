import Mathlib
import EndlessLoops.Mesh.Statements
import EndlessLoops.Heisenberg.MeshPin

/-!
# Returns in the cube under the induction hypothesis

`mesh_return_step` (from OpenAI's Lean proof for the Heisenberg ferromagnet) speaks about a general
time mesh. Here it is applied to the mesh of the cube, whose ticks run through all directed edges
once per round, with the coin probability `ringProb β k`.

`cube_return_step`: if all problems with the points of `U` pinned as well satisfy the bound with `p`,
then the mean share of points of `U` whose line returns to `U` before it reaches `E` is at most `p/2`.

This file does not prove `MeshBound`, which is a hypothesis of the main theorem of this package.
-/

namespace EndlessLoops

open Filter Topology OAI.Heisenberg

noncomputable section

open scoped Classical

attribute [-instance] instDecidableEqFin
@[reducible] local instance cubeDecEq (α : Type*) : DecidableEq α := Classical.decEq α

/-! ## The cube and its edges -/

private lemma startAt_fin (d n : ℕ) (j : Fin (edgeCount d n)) :
    startAt d n j.val = (edgeAt d n j).val.1 := by
  have h : Fin.ofNat (edgeCount d n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [startAt, h]

private lemma endAt_fin (d n : ℕ) (j : Fin (edgeCount d n)) :
    endAt d n j.val = (edgeAt d n j).val.2 := by
  have h : Fin.ofNat (edgeCount d n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [endAt, h]

private lemma startAt_mod (d n j : ℕ) : startAt d n (j % edgeCount d n) = startAt d n j := by
  have h : Fin.ofNat (edgeCount d n) (j % edgeCount d n) = Fin.ofNat (edgeCount d n) j :=
    Fin.ext (Nat.mod_mod _ _)
  rw [startAt, startAt, h]

private lemma endAt_mod (d n j : ℕ) : endAt d n (j % edgeCount d n) = endAt d n j := by
  have h : Fin.ofNat (edgeCount d n) (j % edgeCount d n) = Fin.ofNat (edgeCount d n) j :=
    Fin.ext (Nat.mod_mod _ _)
  rw [endAt, endAt, h]

private lemma inner_subset_cube (d n : ℕ) : inner d n ⊆ cube d n := by
  intro x hx
  rw [Geometry.mem_boxFinset] at hx ⊢
  have hx' : ∀ j, |x j| ≤ (n : ℤ) := hx
  intro j
  have h := hx' j
  push_cast
  linarith

private lemma step_mem_cube {d n : ℕ} {z w : Fin (d+1) → ℤ} (hz : z ∈ inner d n)
    (h : Geometry.Step z w) : w ∈ cube d n := by
  rw [Geometry.mem_boxFinset] at hz ⊢
  have hz' : ∀ j, |z j| ≤ (n : ℤ) := hz
  obtain ⟨j, hj, hk⟩ := h
  intro i
  have h0 := hz' i
  push_cast
  by_cases hi : i = j
  · subst hi
    rw [abs_le] at h0 ⊢
    rcases hj with hj | hj <;> constructor <;> omega
  · rw [hk i hi]
    linarith

/-! ## The probability of a coin -/

private lemma ringProb_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 < ringProb β k := by
  have h : 0 < β / (2 * ((k : ℝ) + 1)) := by positivity
  have h' : Real.exp (-(β / (2 * ((k : ℝ) + 1)))) < 1 := Real.exp_lt_one (neg_lt_zero.2 h)
  unfold ringProb
  linarith

private lemma ringProb_le_one (β : ℝ) (k : ℕ) : ringProb β k ≤ 1 := by
  have h := Real.exp_pos (-(β / (2 * ((k : ℝ) + 1))))
  unfold ringProb
  linarith

private lemma tendsto_ringProb (β : ℝ) : Tendsto (fun k : ℕ => 2 * ringProb β k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun k : ℕ => β / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds h0
  have h2 : Tendsto (fun k : ℕ => Real.exp (-(β / (2 * ((k : ℝ) + 1))))) atTop
      (𝓝 (Real.exp (-0))) := (Real.continuous_exp.tendsto _).comp h1.neg
  have h3 : Tendsto (fun k : ℕ => 2 * (1 - Real.exp (-(β / (2 * ((k : ℝ) + 1)))))) atTop
      (𝓝 (2 * (1 - Real.exp (-0)))) := (h2.const_sub 1).const_mul 2
  have h4 : (2 : ℝ) * (1 - Real.exp (-0)) = 0 := by simp
  rw [h4] at h3
  exact h3

/-- A period of length `β ≥ 8 s` has room for two stretches of length `s` on a fine mesh. -/
private lemma eventually_room {s β : ℝ} (hs : 0 < s) (hβ : 8 * s ≤ β) :
    ∀ᶠ k : ℕ in atTop, 2 * (⌊s / (2 * ringProb β k)⌋₊ + 1) ≤ k + 1 := by
  have hβ0 : 0 < β := by linarith
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ⌈β⌉₊] with k hk3 hkβ
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkβ' : β ≤ k := (Nat.le_ceil β).trans (by exact_mod_cast hkβ)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β / (2 * ((k : ℝ) + 1)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hxβ : x * (2 * ((k : ℝ) + 1)) = β := by
    rw [hx]
    exact div_mul_cancel₀ _ (by positivity)
  have he : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have he' : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hx1)]
  have hδ : x ≤ 2 * ringProb β k := by
    unfold ringProb
    rw [← hx]
    linarith
  have hδ0 : 0 < 2 * ringProb β k := hx0.trans_le hδ
  have hq : s / (2 * ringProb β k) ≤ ((k : ℝ) + 1) / 4 := by
    rw [div_le_iff₀ hδ0]
    calc s ≤ ((k : ℝ) + 1) / 4 * x := by nlinarith
      _ ≤ ((k : ℝ) + 1) / 4 * (2 * ringProb β k) := mul_le_mul_of_nonneg_left hδ (by positivity)
  have hfl : (⌊s / (2 * ringProb β k)⌋₊ : ℝ) ≤ ((k : ℝ) + 1) / 4 :=
    (Nat.floor_le (div_nonneg hs.le hδ0.le)).trans hq
  have h : (2 : ℝ) * ((⌊s / (2 * ringProb β k)⌋₊ : ℝ) + 1) ≤ (k : ℝ) + 1 := by linarith
  exact_mod_cast h

/-! ## Tests, and lines that meet no pin -/

/-- The sets of points that are tested: all at one tick, and sparse. -/
def Admissible (d n k : ℕ) (U : Finset (Tick d n k × Slot d n)) : Prop :=
  Exposure.cutAdmissible (fun v : Slot d n => v.1.val) ((1 : ℝ) / 100) ((2 * (d + 1) : ℕ) : ℝ) U

/-- The probability that no line through a point of `U` meets `E`. -/
def missProb (d n : ℕ) (β : ℝ) (k : ℕ) (E : Set (Tick d n k × Slot d n))
    (U : Finset (Tick d n k × Slot d n)) : ℝ :=
  ∑ c : Tick d n k → Bool,
    if ∀ j ∈ U, ¬ Return.HasHit (meshPerm d n k c) E j then coinWeight d n β k c else 0

/-- Sums over a finite type do not depend on the way in which it is seen to be finite. -/
private lemma sum_univ_eq {α : Type*} (i₁ i₂ : Fintype α) {f g : α → ℝ} (h : ∀ a, f a = g a) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) g :=
  Finset.sum_congr (by ext x; simp) fun a _ => h a

private lemma coinWeight_sum (d n : ℕ) (β : ℝ) (k : ℕ) : ∑ c, coinWeight d n β k c = 1 :=
  (sum_univ_eq _ _ fun _ => rfl).trans
    (LayeredExchange.layerWeight_sum (fun _ : Tick d n k => ringProb β k))

/-- With weight one for every cycle the law does not depend on the pins. -/
private lemma pinDensity_eq {V Ω : Type*} [Fintype V] [Fintype Ω] (μ : Ω → ℝ) (π : Ω → Equiv.Perm V)
    (P : Set V) (h : ∑ ω, μ ω = 1) (ω : Ω) : Pin.pinDensity μ π P ω = μ ω := by
  unfold Pin.pinDensity Pin.pinPartition
  simp only [one_pow, mul_one, h, div_one]

/-! ## One step -/

/-- **One step of the induction in the cube.** The constants `p` and `β₀` depend on the dimension
only. `E` contains the boundary at all ticks. -/
theorem cube_return_step (d : ℕ) (hd : 2 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ p < 1 / 4 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ n : ℕ,
      ∀ᶠ k : ℕ in atTop, ∀ E : Set (Tick d n k × Slot d n), outer d n k ⊆ E →
        ∀ U : Finset (Tick d n k × Slot d n), U.Nonempty → Admissible d n k U →
          Disjoint E (U : Set (Tick d n k × Slot d n)) →
          (∀ V : Finset (Tick d n k × Slot d n), Admissible d n k V →
            Disjoint (E ∪ (U : Set (Tick d n k × Slot d n))) (V : Set (Tick d n k × Slot d n)) →
            missProb d n β k (E ∪ (U : Set (Tick d n k × Slot d n))) V ≤ p ^ V.card) →
          Pin.returnFraction (coinWeight d n β k) (meshPerm d n k) E U ≤ p / 2 := by
  obtain ⟨p, s, hp, hp4, hs, -, hstep⟩ :=
    Bootstrap.mesh_return_step d hd Unit ((2 * (d + 1) : ℕ) : ℝ) le_rfl
  refine ⟨p, hp, hp4, 8 * s, by positivity, ?_⟩
  intro β hβ n
  have hβ0 : 0 < β := by linarith
  have hev := hstep (cube d n) (inner d n) (edgeCount d n) (edgeAt d n) (startAt d n) (endAt d n)
    (startAt_fin d n) (endAt_fin d n)
  filter_upwards [(tendsto_ringProb β).eventually hev, eventually_room hs hβ] with k hk hroom
  intro E hE U hU hadm hdis hIH
  have hq : 0 < edgeCount d n := NeZero.pos _
  have hδ : 0 < 2 * ringProb β k := mul_pos two_pos (ringProb_pos hβ0 k)
  have hdvd : edgeCount d n ∣ lastTick d n k + 1 := by
    rw [lastTick_succ]
    exact Dvd.intro_left _ rfl
  have hroom' : 2 * (⌊s / (2 * ringProb β k)⌋₊ + 1) * edgeCount d n ≤ lastTick d n k + 1 := by
    rw [lastTick_succ]
    exact Nat.mul_le_mul_right _ hroom
  have hIH' : ∀ V : Finset (Tick d n k × Slot d n), Admissible d n k V →
      Disjoint (E ∪ (U : Set (Tick d n k × Slot d n))) (V : Set (Tick d n k × Slot d n)) →
      (∑ c : Tick d n k → Bool,
        if ∀ j ∈ V, ¬ Return.HasHit (meshPerm d n k c)
            (E ∪ (U : Set (Tick d n k × Slot d n))) j then
          Pin.pinDensity (coinWeight d n β k) (meshPerm d n k)
            (E ∪ (U : Set (Tick d n k × Slot d n))) c else 0) ≤ p ^ V.card := by
    intro V hV hdisV
    refine le_trans (le_of_eq ?_) (hIH V hV hdisV)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pinDensity_eq _ _ _ (coinWeight_sum d n β k)]
  exact
    hk hδ (lastTick d n k) (edgeCount d n) hq le_rfl hdvd
      (fun t => startAt d n t.val) (fun t => endAt d n t.val)
      (fun j _ => ⟨(startAt_mod d n j.val).symm, (endAt_mod d n j.val).symm⟩)
      (fun j hj => absurd (Nat.mod_lt _ hq) (not_lt.2 hj))
      (fun _ => ringProb β k) (fun _ => ⟨(ringProb_pos hβ0 k).le, ringProb_le_one β k⟩)
      (fun _ _ => (mul_div_cancel_left₀ _ two_ne_zero).symm)
      (inner_subset_cube d n) (fun z hz w hw => step_mem_cube hz hw) hroom'
      E (fun z hz => hE hz) U hU hadm hdis hIH'

end

end EndlessLoops

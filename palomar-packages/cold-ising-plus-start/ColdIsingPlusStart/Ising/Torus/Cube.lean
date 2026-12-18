/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.PlusStart
public import ColdIsingPlusStart.Ising.Torus.Roll
public import ColdIsingPlusStart.Ising.Torus.Weight
public import ColdIsingPlusStart.MarkovChain.Flux

/-!
# A small cube in the torus, with plus outside

The spins in a cube of the torus, with plus frozen at all other sites, are the spins in a box of
`ℤ^d` with plus outside.  This is used twice.

* `mean_conditioned_plusOutside`: for the equilibrium.  If the equilibrium of the torus is
  conditioned on plus outside the cube, it is the equilibrium in the box.
* `evolve_spinAt_le`: for the dynamics.  Started from all plus, the chance of a plus at the site `v`
  of the torus is at most the chance of a plus in the middle of the box.
* `evolve_spinAt_le_add`: so it is at most the chance in the equilibrium of the box, up to the error
  of `PlusStart.tv_plus_start_le`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ}

/-! ## 1. The spins in the cube -/

/-- The configuration with the spins `τ` in the cube around `v`, and with plus outside. -/
def spread (v : Site d n) (r : ℕ) (τ : box d r → Bool) : Config d n :=
  fun u ↦ decide (∀ x : box d r, roll v x = u → τ x = true)

theorem spread_of_notMem {v u : Site d n} {r : ℕ} (τ : box d r → Bool) (hu : u ∉ cube v r) :
    spread v r τ u = true := by
  have h : ∀ x : box d r, roll v x = u → τ x = true := fun x hx ↦
    absurd (mem_cube.2 ⟨x, x.2, hx⟩) hu
  exact decide_eq_true h

theorem spread_roll {v : Site d n} {r : ℕ} (hr : 2 * r + 1 ≤ n) (τ : box d r → Bool)
    (x : box d r) : spread v r τ (roll v x) = τ x := by
  cases hx : τ x
  · have h : ¬∀ y : box d r, roll v y = roll v x → τ y = true := fun h ↦
      Bool.false_ne_true (hx.symm.trans (h x rfl))
    exact decide_eq_false h
  · have h : ∀ y : box d r, roll v y = roll v x → τ y = true := fun y hy ↦
      (congrArg τ (Subtype.ext (roll_inj_box hr y.2 x.2 hy))).trans hx
    exact decide_eq_true h

theorem spread_true (v : Site d n) (r : ℕ) : spread v r (fun _ ↦ true) = fun _ ↦ true := by
  funext u
  have h : ∀ x : box d r, roll v x = u → (fun _ : box d r ↦ true) x = true := fun _ _ ↦ rfl
  exact decide_eq_true h

/-- In a box that is larger by one, `spread` agrees with the spins in `ℤ^d`. -/
theorem spread_roll_near {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n) (τ : box d r → Bool)
    {x : Contours.Site d} (hx : x ∈ box d (r + 1)) :
    spread v r τ (roll v x) = Spins.glue (fun _ ↦ true) (box d r) τ x := by
  by_cases h : x ∈ box d r
  · rw [Spins.glue_of_mem τ h]
    exact spread_roll (by omega) τ ⟨x, h⟩
  · rw [Spins.glue_of_notMem τ h]
    refine spread_of_notMem τ fun h' ↦ h ?_
    obtain ⟨y, hy, e⟩ := mem_cube.1 h'
    have hyx : y = x := roll_inj_box (r := r + 1) (by omega) (box_mono (Nat.le_succ r) hy) hx e
    rw [← hyx]
    exact hy

theorem spread_update {v : Site d n} {r : ℕ} (hr : 2 * r + 1 ≤ n) (τ : box d r → Bool)
    (x : box d r) (c : Bool) :
    spread v r (Function.update τ x c) = Function.update (spread v r τ) (roll v x) c := by
  funext u
  by_cases hu : u = roll v x
  · rw [hu, spread_roll hr, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hu]
    refine decide_eq_decide.2 (forall_congr' fun y ↦ ?_)
    by_cases hy : roll v y = u
    · have h : y ≠ x := fun e ↦ hu (by rw [← hy, e])
      rw [Function.update_of_ne h]
    · exact ⟨fun _ h ↦ absurd h hy, fun _ h ↦ absurd h hy⟩

/-! ## 2. The weight -/

theorem tip_cases (e : Contours.Bond d) (i : Fin d) :
    Spins.tip e i = e.1 i ∨ Spins.tip e i = e.1 i + 1 := by
  have h : Spins.tip e i = e.1 i + (Pi.single e.2 1 : Contours.Site d) i := rfl
  rw [h, Pi.single_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl (add_zero _)

/-- The ends of a bond that touches a box lie in the box that is larger by one. -/
theorem ends_mem_box {r : ℕ} {e : Contours.Bond d} (he : e ∈ Contours.touching (box d r)) :
    e.1 ∈ box d (r + 1) ∧ Spins.tip e ∈ box d (r + 1) := by
  rcases Spins.mem_touching_iff.1 he with h | h
  · refine ⟨box_mono (Nat.le_succ r) h, mem_box.2 fun i ↦ ?_⟩
    have h1 := mem_box.1 h i
    have h2 := tip_cases e i
    omega
  · refine ⟨mem_box.2 fun i ↦ ?_, box_mono (Nat.le_succ r) h⟩
    have h1 := mem_box.1 h i
    have h2 := tip_cases e i
    omega

/-- A bond of the torus with an end in the cube comes from a bond that touches the box. -/
theorem exists_bond {v : Site d n} {r : ℕ} {f : Bond d n} (h : f.1 ∈ cube v r ∨ tip f ∈ cube v r) :
    ∃ e ∈ Contours.touching (box d r), ((roll v e.1, e.2) : Bond d n) = f := by
  rcases h with h | h
  · obtain ⟨x, hx, e⟩ := mem_cube.1 h
    exact ⟨(x, f.2), Spins.mem_touching_iff.2 (Or.inl hx), Prod.ext e rfl⟩
  · obtain ⟨y, hy, e⟩ := mem_cube.1 h
    obtain ⟨x, hx⟩ : ∃ x : Contours.Site d, x + (Pi.single f.2 1 : Contours.Site d) = y :=
      ⟨y - (Pi.single f.2 1 : Contours.Site d), sub_add_cancel _ _⟩
    have h1 : roll v x + (Pi.single f.2 1 : Site d n) = f.1 + (Pi.single f.2 1 : Site d n) := by
      have h2 := roll_single v x f.2
      rw [hx, e] at h2
      exact h2.symm
    have h3 : Spins.tip ((x, f.2) : Contours.Bond d) ∈ box d r := by
      have h4 : Spins.tip ((x, f.2) : Contours.Bond d) = y := hx
      rw [h4]
      exact hy
    exact ⟨(x, f.2), Spins.mem_touching_iff.2 (Or.inr h3), Prod.ext (add_right_cancel h1) rfl⟩

/-- The number of unequal pairs is the same in the torus and in `ℤ^d`. -/
theorem card_unequal_spread [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n)
    (τ : box d r → Bool) : ((unequal (spread v r τ)).card : ℝ) =
      Spins.unequal (box d r) (Spins.glue (fun _ ↦ true) (box d r) τ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Spins.glue (fun _ ↦ true) (box d r) τ := ⟨_, rfl⟩
  have h1 : ∀ e ∈ Contours.touching (box d r), spread v r τ (roll v e.1) = s e.1 ∧
      spread v r τ (tip (roll v e.1, e.2)) = s (Spins.tip e) := by
    intro e he
    obtain ⟨h1, h2⟩ := ends_mem_box he
    rw [hs, ← roll_single]
    exact ⟨spread_roll_near hr τ h1, spread_roll_near hr τ h2⟩
  have h2 : Spins.unequal (box d r) s =
      (((Contours.touching (box d r)).filter fun e ↦ s e.1 ≠ s (Spins.tip e)).card : ℝ) := by
    unfold Spins.unequal
    rw [← sum_boole]
    refine sum_congr rfl fun e _ ↦ ?_
    unfold Spins.bad
    by_cases h : s e.1 = s (Spins.tip e)
    · rw [ite_eq_left h, ite_eq_right fun h' : s e.1 ≠ s (Spins.tip e) ↦ h' h]
    · rw [ite_eq_right h, ite_eq_left (show s e.1 ≠ s (Spins.tip e) from h)]
  rw [← hs, h2, Nat.cast_inj]
  symm
  refine card_bij (fun e _ ↦ (roll v e.1, e.2)) ?_ ?_ ?_
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    obtain ⟨h3, h4⟩ := h1 e he1
    have h5 : spread v r τ (roll v e.1) ≠ spread v r τ (tip (roll v e.1, e.2)) := by
      rw [h3, h4]
      exact he2
    exact mem_filter.2 ⟨mem_univ _, h5⟩
  · intro e he e' he' h
    have h3 := (ends_mem_box (mem_filter.1 he).1).1
    have h4 := (ends_mem_box (mem_filter.1 he').1).1
    have h5 : ((roll v e.1, e.2) : Bond d n) = (roll v e'.1, e'.2) := h
    obtain ⟨h6, h7⟩ := Prod.mk.inj h5
    exact Prod.ext (roll_inj_box (r := r + 1) (by omega) h3 h4 h6) h7
  · intro f hf
    have hf1 : spread v r τ f.1 ≠ spread v r τ (tip f) := (mem_filter.1 hf).2
    have h3 : f.1 ∈ cube v r ∨ tip f ∈ cube v r := by
      by_contra h
      obtain ⟨h4, h5⟩ := not_or.1 h
      exact hf1 ((spread_of_notMem τ h4).trans (spread_of_notMem τ h5).symm)
    obtain ⟨e, he, hef⟩ := exists_bond h3
    obtain ⟨h4, h5⟩ := h1 e he
    have h6 : s e.1 ≠ s (Spins.tip e) := by
      rw [← h4, ← h5, hef]
      have h7 : roll v e.1 = f.1 := congrArg Prod.fst hef
      rw [h7]
      exact hf1
    exact ⟨e, mem_filter.2 ⟨he, h6⟩, hef⟩

/-- The weight is the same in the torus and in `ℤ^d`. -/
theorem weight_spread [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n) (b : ℝ)
    (τ : box d r → Bool) :
    weight b (spread v r τ) = Spins.coldWeight b (fun _ ↦ true) (box d r) τ := by
  unfold weight Spins.coldWeight
  rw [card_unequal_spread hr, neg_mul]

/-! ## 3. The equilibrium in the cube -/

/-- The configurations that are plus outside the cube. -/
def plusOutside [NeZero n] (v : Site d n) (r : ℕ) : Finset (Config d n) :=
  univ.filter fun σ ↦ ∀ u, u ∉ cube v r → σ u = true

theorem mem_plusOutside [NeZero n] {v : Site d n} {r : ℕ} {σ : Config d n} :
    σ ∈ plusOutside v r ↔ ∀ u, u ∉ cube v r → σ u = true := by
  unfold plusOutside
  rw [mem_filter]
  exact and_iff_right (mem_univ σ)

theorem sum_plusOutside [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 1 ≤ n)
    (G : Config d n → ℝ) :
    ∑ σ ∈ plusOutside v r, G σ = ∑ τ : box d r → Bool, G (spread v r τ) := by
  symm
  refine sum_bij (fun τ _ ↦ spread v r τ) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro τ _
    exact mem_plusOutside.2 fun u hu ↦ spread_of_notMem τ hu
  · intro τ _ τ' _ h
    have h' : spread v r τ = spread v r τ' := h
    funext x
    exact (spread_roll hr τ x).symm.trans ((congrFun h' _).trans (spread_roll hr τ' x))
  · intro σ hσ
    refine ⟨fun x ↦ σ (roll v x), mem_univ _, ?_⟩
    funext u
    by_cases hu : u ∈ cube v r
    · obtain ⟨x, hx, rfl⟩ := mem_cube.1 hu
      exact spread_roll hr (fun x ↦ σ (roll v x)) ⟨x, hx⟩
    · exact (spread_of_notMem _ hu).trans (mem_plusOutside.1 hσ u hu).symm

/-- A factor does not change the conditioned law. -/
theorem conditioned_const_mul {Ω : Type*} [DecidableEq Ω] {w w' : Ω → ℝ} {k : ℝ} (hk : k ≠ 0)
    (h : ∀ x, w' x = k * w x) (A : Finset Ω) : conditioned w' A = conditioned w A := by
  funext x
  unfold conditioned
  rw [h x, sum_congr rfl fun z _ ↦ h z, ← mul_sum, mul_div_mul_left _ _ hk]

/-- **The equilibrium in the cube.**  Conditioned on plus outside the cube, the spins in the cube
have the law of the spins in the box with plus outside. -/
theorem mean_conditioned_plusOutside [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n)
    (b : ℝ) (f : Config d n → ℝ) :
    mean (conditioned (weight b) (plusOutside v r)) f =
      mean (Frame.gibbs b (fun _ ↦ true) (box d r)) fun τ ↦ f (spread v r τ) := by
  have h1 : 2 * r + 1 ≤ n := by omega
  have h2 : ∀ τ : box d r → Bool,
      weight b (spread v r τ) = Spins.coldWeight b (fun _ ↦ true) (box d r) τ := weight_spread hr b
  rw [mean_conditioned, sum_plusOutside h1, sum_plusOutside h1, Spins.gibbs_eq, sum_div]
  unfold mean normalized
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_congr rfl fun τ _ ↦ h2 τ, h2 τ, div_mul_eq_mul_div]

theorem spinAt_spread {v : Site d n} {r : ℕ} (hr : 2 * r + 1 ≤ n) (τ : box d r → Bool) :
    spinAt v (spread v r τ) = spinAt (centre d r) τ := by
  have h : spread v r τ v = τ (centre d r) := by
    have h1 := spread_roll (v := v) hr τ (centre d r)
    have h2 : roll v (centre d r : Contours.Site d) = v := roll_zero v
    rwa [h2] at h1
  unfold spinAt
  rw [h]

/-- The chance of a plus in the middle of the cube, in the form that is used for comparisons. -/
theorem mean_pairs_plusOutside [NeZero n] {r : ℕ} (hr : 2 * r + 3 ≤ n) (b : ℝ) (v : Site d n) :
    mean (conditioned (pairs b) (plusOutside v r)) (spinAt v) = plusInBox d r b := by
  have h1 : (fun τ ↦ spinAt v (spread v r τ)) = spinAt (centre d r) :=
    funext fun τ ↦ spinAt_spread (by omega) τ
  rw [conditioned_const_mul (Real.exp_pos _).ne' (pairs_eq (d := d) (n := n) b),
    mean_conditioned_plusOutside hr, h1]
  rfl

/-! ## 4. The dynamics in the cube -/

/-- The rule by which all spins outside the cube become plus. -/
def cubeRule [NeZero n] (b : ℝ) (v : Site d n) (r : ℕ) (σ : Config d n) (u : Site d n) : ℝ :=
  if u ∈ cube v r then rule (weight b) σ u else 1

theorem cubeRule_le_one [NeZero n] (b : ℝ) (v : Site d n) (r : ℕ) (σ : Config d n)
    (u : Site d n) : cubeRule b v r σ u ≤ 1 := by
  unfold cubeRule
  split_ifs
  · exact (rule_mem (weight_pos b) σ u).2
  · exact le_rfl

theorem rule_spread [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n) (b : ℝ)
    (τ : box d r → Bool) (x : box d r) : rule (weight b) (spread v r τ) (roll v x) =
      rule (Spins.coldWeight b (fun _ ↦ true) (box d r)) τ x := by
  have h1 : 2 * r + 1 ≤ n := by omega
  have h2 : ∀ c, weight b (Function.update (spread v r τ) (roll v x) c) =
      Spins.coldWeight b (fun _ ↦ true) (box d r) (Function.update τ x c) := by
    intro c
    rw [← spread_update h1, weight_spread hr]
  unfold rule
  rw [h2, h2]

/-- One step of the dynamics in the cube is one step of the dynamics in the box. -/
theorem sum_cubeRule [NeZero n] {v : Site d n} {r : ℕ} (hr : 2 * r + 3 ≤ n) (b : ℝ)
    (g : Config d n → ℝ) (τ : box d r → Bool) :
    ∑ σ, heatBath (cubeRule b v r) (spread v r τ) σ * g σ =
      ∑ τ', heatBath (rule (Spins.coldWeight b (fun _ ↦ true) (box d r))) τ τ' *
        g (spread v r τ') := by
  have hr1 : 2 * r + 1 ≤ n := by omega
  obtain ⟨F, hF⟩ : ∃ F : Site d n → ℝ, ∀ u, F u =
      cubeRule b v r (spread v r τ) u * g (Function.update (spread v r τ) u true) +
        (1 - cubeRule b v r (spread v r τ) u) * g (Function.update (spread v r τ) u false) -
          g (spread v r τ) := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ u, u ∉ cube v r → F u = 0 := by
    intro u hu
    have h2 := Function.update_eq_self u (spread v r τ)
    rw [spread_of_notMem τ hu] at h2
    have h3 : cubeRule b v r (spread v r τ) u = 1 := ite_eq_right hu
    rw [hF, h2, h3]
    ring
  have h2 : ∀ x : box d r, F (roll v x) =
      rule (Spins.coldWeight b (fun _ ↦ true) (box d r)) τ x *
          g (spread v r (Function.update τ x true)) +
        (1 - rule (Spins.coldWeight b (fun _ ↦ true) (box d r)) τ x) *
          g (spread v r (Function.update τ x false)) - g (spread v r τ) := by
    intro x
    have h3 : cubeRule b v r (spread v r τ) (roll v x) =
        rule (Spins.coldWeight b (fun _ ↦ true) (box d r)) τ x :=
      (ite_eq_left (roll_mem_cube v x.2)).trans (rule_spread hr b τ x)
    rw [hF, h3, spread_update hr1, spread_update hr1]
  refine (sum_heatBath_mul (cubeRule b v r) (spread v r τ) g).trans ?_
  refine Eq.trans ?_ (sum_heatBath_mul (rule (Spins.coldWeight b (fun _ ↦ true) (box d r))) τ
    fun τ' ↦ g (spread v r τ')).symm
  calc _ = ∑ u, F u := sum_congr rfl fun u _ ↦ (hF u).symm
    _ = ∑ u ∈ cube v r, F u := (sum_subset (subset_univ _) fun u _ hu ↦ h1 u hu).symm
    _ = ∑ x : box d r, F (roll v x) := sum_cube v hr1 F
    _ = _ := sum_congr rfl fun x _ ↦ h2 x

/-- **From above.**  Started from all plus, a plus at the site `v` of the torus is at most as likely
as a plus in the middle of the box with plus outside. -/
theorem evolve_spinAt_le [NeZero n] {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : 2 * r + 3 ≤ n)
    (v : Site d n) {t : ℝ} (ht : 0 ≤ t) :
    evolve (glauber b) t (spinAt v) (fun _ ↦ true) ≤
      evolve (Frame.glauber b (fun _ ↦ true) (box d r)) t (spinAt (centre d r))
        fun _ ↦ true := by
  have h1 : evolve (glauber b) t (spinAt v) (fun _ ↦ true) ≤
      evolve (heatBath (cubeRule b v r)) t (spinAt v) fun _ ↦ true := by
    refine evolve_heatBath_le (fun σ u ↦ (rule_mem (weight_pos b) σ u).1)
      (cubeRule_le_one b v r) (fun σ τ h u ↦ ?_) ht (fun σ τ h ↦ spinAt_mono v h) le_rfl
    unfold cubeRule
    split_ifs
    · exact rule_weight_le hb h u
    · exact (rule_mem (weight_pos b) σ u).2
  have h2 := evolve_comp (Q := heatBath (rule (Spins.coldWeight b (fun _ ↦ true) (box d r))))
    (Q' := heatBath (cubeRule b v r)) (spread v r) (fun g τ ↦ sum_cubeRule hr b g τ) t (spinAt v)
    fun _ ↦ true
  have h3 : (fun τ ↦ spinAt v (spread v r τ)) = spinAt (centre d r) :=
    funext fun τ ↦ spinAt_spread (by omega) τ
  rw [spread_true, h3, ← Spins.glauber_eq] at h2
  exact h1.trans h2.le

/-! ## 5. The time -/

/-- The error in the box with `V` sites at the time `t`, if the contours with up to `k` plaquettes
are treated one by one. -/
def boxError (d : ℕ) (b V t : ℝ) (k : ℕ) : ℝ :=
  4 * V * (V * ((1 + Real.exp (2 * d * b)) *
    (Real.exp (-(t / V / (V ^ 2 * Real.exp (3 * b * k)))) +
      √(V * Real.exp (-(b - Bubbles.coldFrom d) * k)))))

/-- **Started from all plus**, a plus at a site of the torus is at most as likely as in the
equilibrium of the box with plus outside, up to the error in the box. -/
theorem evolve_spinAt_le_add [NeZero n] (hd : 2 ≤ d) {b : ℝ} (hb : Bubbles.coldFrom d ≤ b) {r : ℕ}
    (hr : 2 * r + 3 ≤ n) (v : Site d n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    evolve (glauber b) t (spinAt v) (fun _ ↦ true) ≤
      plusInBox d r b + 2 * boxError d b (box d r).card t k := by
  have hb0 : 0 ≤ b := (Bubbles.coldFrom_nonneg (one_le_two.trans hd)).trans hb
  have h1 := evolve_spinAt_le hb0 hr v ht
  have h2 := PlusStart.tv_plus_start_le hd hb (box_nonempty d r)
    (Contours.escapes_box (0 : ZMod 2) (-(r : ℤ)) (r : ℤ)) k ht
  have h3 := Stages.mean_sub_le_tv
    (fun τ ↦ semigroup (Frame.glauber b (fun _ ↦ true) (box d r)) t (fun _ ↦ true) τ)
    (Frame.gibbs b (fun _ ↦ true) (box d r)) fun τ ↦ Stages.spinAt_mem (centre d r) τ
  have h4 : mean (fun τ ↦ semigroup (Frame.glauber b (fun _ ↦ true) (box d r)) t (fun _ ↦ true) τ)
      (spinAt (centre d r)) =
        evolve (Frame.glauber b (fun _ ↦ true) (box d r)) t (spinAt (centre d r)) fun _ ↦ true :=
    rfl
  have h5 : mean (Frame.gibbs b (fun _ ↦ true) (box d r)) (spinAt (centre d r)) =
      plusInBox d r b := rfl
  have h6 : tv (fun τ ↦ semigroup (Frame.glauber b (fun _ ↦ true) (box d r)) t (fun _ ↦ true) τ)
      (Frame.gibbs b (fun _ ↦ true) (box d r)) ≤ boxError d b (box d r).card t k := h2
  rw [h4, h5] at h3
  linarith

end

end ColdIsing.Torus

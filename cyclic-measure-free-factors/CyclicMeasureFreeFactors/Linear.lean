/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Free products of equivalence relations are linear algebra

Let `k` be a field and `X` a set. For an equivalence relation `R` on `X` let `diffSpan k R` be the
subspace of `X →₀ k` spanned by the differences `[x] - [y]` with `R x y`.

*Two equivalence relations `R₁` and `R₂` have no reduced alternating cycle exactly if `diffSpan k R₁`
and `diffSpan k R₂` meet in `0`.*

One direction (`exists_eq_succ_of_disjoint`): in a shortest reduced closed path all points are different,
and the sum over its steps in `R₁` lies in both subspaces. The other direction
(`eq_zero_of_no_cycle`): in the support of a common element every class of `R₁` and of `R₂` has no
point or at least two, so one can walk in it alternately without end; it is finite, so the walk closes.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open Finsupp

variable {k : Type*} [Field k] {X : Type*}

variable (k) in
/-- The span of the differences `[x] - [y]` of equivalent points. -/
noncomputable def diffSpan (R : Setoid X) : Submodule k (X →₀ k) :=
  Submodule.span k {v | ∃ x y, R x y ∧ v = single x 1 - single y 1}

theorem sub_mem_diffSpan {R : Setoid X} {x y : X} (h : R x y) :
    (single x 1 - single y 1 : X →₀ k) ∈ diffSpan k R :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

theorem diffSpan_mono {R R' : Setoid X} (h : R ≤ R') : diffSpan k R ≤ diffSpan k R' := by
  refine Submodule.span_mono ?_
  rintro v ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, h hxy, rfl⟩

/-- A function that is constant on the classes of `R` vanishes on `diffSpan k R`. -/
theorem linearCombination_eq_zero {R : Setoid X} (φ : X → k) (hφ : ∀ x y, R x y → φ x = φ y)
    {ξ : X →₀ k} (hξ : ξ ∈ diffSpan k R) : linearCombination k φ ξ = 0 := by
  have h : diffSpan k R ≤ LinearMap.ker (linearCombination k φ) := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨x, y, hxy, rfl⟩
    simp [hφ x y hxy]
  exact h hξ

open Classical in
/-- `[x] - [y]` lies in `diffSpan k R` only if `x` and `y` are equivalent. -/
theorem rel_of_sub_mem_diffSpan {R : Setoid X} {x y : X}
    (h : (single x 1 - single y 1 : X →₀ k) ∈ diffSpan k R) : R x y := by
  have h0 := linearCombination_eq_zero (fun z => if R z y then (1 : k) else 0) (fun a b hab => by
    have : R a y ↔ R b y := ⟨fun h => R.trans' (R.symm' hab) h, fun h => R.trans' hab h⟩
    simp [this]) h
  by_contra hxy
  simp [hxy] at h0

/-- The differences along a generating relation are enough. -/
theorem diffSpan_eqvGen_le (r : X → X → Prop) (W : Submodule k (X →₀ k))
    (h : ∀ x y, r x y → (single x 1 - single y 1 : X →₀ k) ∈ W) :
    diffSpan k (Relation.EqvGen.setoid r) ≤ W := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨x, y, hxy, rfl⟩
  replace hxy : Relation.EqvGen r x y := hxy
  show (single x 1 - single y 1 : X →₀ k) ∈ W
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl x => simp
  | symm x y _ ih =>
    have := W.neg_mem ih
    rwa [neg_sub] at this
  | trans x y z _ _ ih1 ih2 =>
    have := W.add_mem ih1 ih2
    rwa [sub_add_sub_cancel] at this

/-! ## Cycles -/

/-- The relation of the step number `i` of an alternating path. -/
def step (R₁ R₂ : Setoid X) (i : ℕ) : Setoid X := if Even i then R₁ else R₂

theorem step_of_even (R₁ R₂ : Setoid X) {i : ℕ} (hi : Even i) : step R₁ R₂ i = R₁ := ite_eq_left hi

theorem step_of_odd (R₁ R₂ : Setoid X) {i : ℕ} (hi : Odd i) : step R₁ R₂ i = R₂ :=
  ite_eq_right (Nat.not_even_iff_odd.2 hi)

theorem step_add_of_even (R₁ R₂ : Setoid X) {i j : ℕ} (hj : Even j) :
    step R₁ R₂ (j + i) = step R₁ R₂ i := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [step_of_even _ _ hi, step_of_even _ _ (hj.add hi)]
  · rw [step_of_odd _ _ hi, step_of_odd _ _ (hj.add_odd hi)]

theorem step_disjoint {R₁ R₂ : Setoid X} (h : Disjoint (diffSpan k R₁) (diffSpan k R₂)) (i : ℕ) :
    Disjoint (diffSpan k (step R₁ R₂ i)) (diffSpan k (step R₁ R₂ (i + 1))) := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [step_of_even _ _ hi, step_of_odd _ _ hi.add_one]
    exact h
  · rw [step_of_odd _ _ hi, step_of_even _ _ hi.add_one]
    exact h.symm

/-- The alternating sum over a closed path of even length `2 p`: if the first `2 p` points are
different, the two subspaces have a common element that is not `0`. -/
theorem not_closed_of_injOn {A B : Setoid X} (h : Disjoint (diffSpan k A) (diffSpan k B))
    {p : ℕ} (hp : 1 ≤ p) (c : ℕ → X) (hA : ∀ i < p, A (c (2 * i)) (c (2 * i + 1)))
    (hB : ∀ i < p, B (c (2 * i + 1)) (c (2 * i + 2)))
    (hinj : ∀ i j, i < 2 * p → j < 2 * p → c i = c j → i = j) : c (2 * p) ≠ c 0 := by
  classical
  intro hclosed
  set ξ : X →₀ k := ∑ i ∈ Finset.range p, (single (c (2 * i)) 1 - single (c (2 * i + 1)) 1) with hξ
  set η : X →₀ k := ∑ i ∈ Finset.range p, (single (c (2 * i + 1)) 1 - single (c (2 * i + 2)) 1) with hη
  have hξA : ξ ∈ diffSpan k A :=
    Submodule.sum_mem _ fun i hi => sub_mem_diffSpan (hA i (Finset.mem_range.1 hi))
  have hηB : η ∈ diffSpan k B :=
    Submodule.sum_mem _ fun i hi => sub_mem_diffSpan (hB i (Finset.mem_range.1 hi))
  have hsum : ξ + η = 0 := by
    rw [hξ, hη, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ Finset.range p,
        (single (c (2 * i)) (1 : k) - single (c (2 * i + 1)) 1) +
          (single (c (2 * i + 1)) 1 - single (c (2 * i + 2)) 1) =
        (fun n => (single (c (2 * n)) (1 : k))) i - (fun n => (single (c (2 * n)) (1 : k))) (i + 1) := by
      intro i _
      simp only [sub_add_sub_cancel, Nat.mul_add, Nat.mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub']
    simp [hclosed]
  have hξB : ξ ∈ diffSpan k B := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ hηB
  have hξ0 : ξ = 0 := Submodule.disjoint_def.1 h ξ hξA hξB
  have hval : ξ (c 0) = 1 := by
    rw [hξ, _root_.sum_apply, Finset.sum_eq_single 0]
    · have h01 : c 1 ≠ c 0 := fun e => absurd (hinj 1 0 (by omega) (by omega) e) one_ne_zero
      simp [h01]
    · intro i hi hi0
      have hi' := Finset.mem_range.1 hi
      have h1 : c (2 * i) ≠ c 0 := fun e => hi0 (by have := hinj _ _ (by omega) (by omega) e; omega)
      have h2 : c (2 * i + 1) ≠ c 0 := fun e => absurd (hinj _ _ (by omega) (by omega) e) (by omega)
      simp [h1, h2]
    · intro h0
      exact absurd (Finset.mem_range.2 (by omega)) h0
  rw [hξ0] at hval
  simp at hval

/-- A path that changes the relation at each step and never stands still is not closed. -/
theorem ne_of_reduced {R₁ R₂ : Setoid X} (h : Disjoint (diffSpan k R₁) (diffSpan k R₂)) :
    ∀ m : ℕ, 1 ≤ m → ∀ (t : ℕ) (c : ℕ → X), (∀ i < m, step R₁ R₂ (i + t) (c i) (c (i + 1))) →
      (∀ i < m, c i ≠ c (i + 1)) → c m ≠ c 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm t c hc hne hclosed
    -- by minimality the first `m` points are different
    have hinj : ∀ i j, i < j → j ≤ m → (i, j) ≠ (0, m) → c i ≠ c j := by
      intro i j hij hj hne' e
      have hlt : j - i < m := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have : j ≠ m := fun h => hne' (by rw [h])
          omega
        · omega
      refine ih (j - i) hlt (by omega) (i + t) (fun n => c (i + n)) (fun n hn => ?_) (fun n hn => ?_) ?_
      · have := hc (i + n) (by omega)
        have e1 : n + (i + t) = i + n + t := by omega
        rw [e1]
        exact this
      · exact hne (i + n) (by omega)
      · show c (i + (j - i)) = c (i + 0)
        rw [Nat.add_sub_cancel' hij.le, Nat.add_zero]
        exact e.symm
    have hinj' : ∀ i j, i < m → j < m → c i = c j → i = j := by
      intro i j hi hj e
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd e (hinj i j hij hj.le fun h => absurd (Prod.mk.inj h).2 (by omega))
      · exact hij
      · exact absurd e.symm (hinj j i hij hi.le fun h => absurd (Prod.mk.inj h).2 (by omega))
    rcases Nat.even_or_odd m with ⟨p, hp⟩ | ⟨p, hp⟩
    · -- even length
      have hm2 : m = 2 * p := by omega
      subst hm2
      refine not_closed_of_injOn (step_disjoint h t) (by omega) c (fun i hi => ?_) (fun i hi => ?_)
        hinj' hclosed
      · have := hc (2 * i) (by omega)
        rwa [step_add_of_even _ _ (even_two_mul i)] at this
      · have := hc (2 * i + 1) (by omega)
        have e1 : 2 * i + 1 + t = 2 * i + (t + 1) := by omega
        rwa [e1, step_add_of_even _ _ (even_two_mul i)] at this
    · -- odd length: join the last step and the first step
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · subst hp
        exact hne 0 (by omega) hclosed.symm
      · have hstep : step R₁ R₂ (2 * p + t) (c (2 * p)) (c 1) := by
          have h1 := hc (2 * p) (by omega)
          have h2 := hc 0 (by omega)
          have e2 : step R₁ R₂ (0 + t) = step R₁ R₂ (2 * p + t) := by
            rw [step_add_of_even _ _ (even_two_mul p), Nat.zero_add]
          rw [e2] at h2
          have e3 : c (2 * p + 1) = c 0 := by rw [← hp]; exact hclosed
          rw [e3] at h1
          exact Setoid.trans' _ h1 h2
        refine ih (2 * p) (by omega) (by omega) (t + 1) (fun n => if n = 2 * p then c 1 else c (n + 1))
          (fun n hn => ?_) (fun n hn => ?_) ?_
        · have hn' : n ≠ 2 * p := by omega
          have e1 : n + (t + 1) = n + 1 + t := by omega
          show step R₁ R₂ (n + (t + 1)) (if n = 2 * p then c 1 else c (n + 1))
            (if n + 1 = 2 * p then c 1 else c (n + 1 + 1))
          rw [e1, ite_eq_right hn']
          by_cases hn2 : n + 1 = 2 * p
          · rw [ite_eq_left hn2, hn2]
            exact hstep
          · rw [ite_eq_right hn2]
            exact hc (n + 1) (by omega)
        · have hn' : n ≠ 2 * p := by omega
          show (if n = 2 * p then c 1 else c (n + 1)) ≠ if n + 1 = 2 * p then c 1 else c (n + 1 + 1)
          rw [ite_eq_right hn']
          by_cases hn2 : n + 1 = 2 * p
          · rw [ite_eq_left hn2, hn2]
            exact (hinj 1 (2 * p) (by omega) (by omega) fun h =>
              absurd (Prod.mk.inj h).1 one_ne_zero).symm
          · rw [ite_eq_right hn2]
            exact hne (n + 1) (by omega)
        · have h0 : (0 : ℕ) ≠ 2 * p := by omega
          simp [h0]

/-- If the two subspaces meet in `0`, every alternating cycle has two equal neighbours. -/
theorem exists_eq_succ_of_disjoint {R₁ R₂ : Setoid X}
    (h : Disjoint (diffSpan k R₁) (diffSpan k R₂)) {p : ℕ} (hp : 1 ≤ p) (c : ℕ → X)
    (hc : c (2 * p) = c 0)
    (hR : ∀ i < p, R₁ (c (2 * i)) (c (2 * i + 1)) ∧ R₂ (c (2 * i + 1)) (c (2 * i + 2))) :
    ∃ j < 2 * p, c j = c (j + 1) := by
  by_contra hcon
  push Not at hcon
  refine ne_of_reduced h (2 * p) (by omega) 0 c (fun i hi => ?_) hcon hc
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    have := (hR j (by omega)).1
    rw [← two_mul, Nat.add_zero, step_of_even _ _ (even_two_mul j)]
    exact this
  · obtain ⟨j, rfl⟩ := ho
    have := (hR j (by omega)).2
    rw [Nat.add_zero, step_of_odd _ _ ⟨j, rfl⟩]
    exact this

/-- In the support of an element of `diffSpan k R` no point is alone in its class. -/
theorem exists_other {R : Setoid X} {ξ : X →₀ k} (hξ : ξ ∈ diffSpan k R) {x : X}
    (hx : x ∈ ξ.support) : ∃ y ∈ ξ.support, y ≠ x ∧ R x y := by
  classical
  by_contra hcon
  push Not at hcon
  have h0 := linearCombination_eq_zero (fun z => if R x z then (1 : k) else 0) (fun a b hab => by
    have : R x a ↔ R x b := ⟨fun h => R.trans' h hab, fun h => R.trans' h (R.symm' hab)⟩
    simp [this]) hξ
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_single x] at h0
  · simp at h0
    exact (mem_support_iff.1 hx) h0
  · intro y hy hyx
    simp [hcon y hy hyx]
  · intro hx'
    exact absurd hx hx'

/-- If no alternating cycle through a point of the support is reduced, an element of both subspaces
is `0`. -/
theorem eq_zero_of_no_cycle {R₁ R₂ : Setoid X} {ξ : X →₀ k} (h₁ : ξ ∈ diffSpan k R₁)
    (h₂ : ξ ∈ diffSpan k R₂)
    (hcyc : ∀ x ∈ ξ.support, ∀ p : ℕ, 1 ≤ p → ∀ c : ℕ → X, c 0 = x → c (2 * p) = x →
      (∀ i < p, R₁ (c (2 * i)) (c (2 * i + 1)) ∧ R₂ (c (2 * i + 1)) (c (2 * i + 2))) →
        ∃ j < 2 * p, c j = c (j + 1)) : ξ = 0 := by
  classical
  by_contra hξ
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.2 hξ
  haveI : Nonempty X := ⟨x₀⟩
  choose! n₁ hn₁ hn₁' hn₁'' using fun x (hx : x ∈ ξ.support) => exists_other h₁ hx
  choose! n₂ hn₂ hn₂' hn₂'' using fun x (hx : x ∈ ξ.support) => exists_other h₂ hx
  -- the walk
  let w : ℕ → X := fun i => Nat.rec (motive := fun _ => X) x₀ (fun i x => if Even i then n₁ x else n₂ x) i
  have w_succ : ∀ i, w (i + 1) = if Even i then n₁ (w i) else n₂ (w i) := fun i => rfl
  have hw : ∀ i, w i ∈ ξ.support := by
    intro i
    induction i with
    | zero => exact hx₀
    | succ i ih =>
      rw [w_succ]
      split_ifs
      · exact hn₁ _ ih
      · exact hn₂ _ ih
  have hne : ∀ i, w i ≠ w (i + 1) := by
    intro i
    rw [w_succ]
    split_ifs
    · exact (hn₁' _ (hw i)).symm
    · exact (hn₂' _ (hw i)).symm
  have hR₁ : ∀ i, R₁ (w (2 * i)) (w (2 * i + 1)) := by
    intro i
    rw [w_succ, ite_eq_left (even_two_mul i)]
    exact hn₁'' (w (2 * i)) (hw (2 * i))
  have hR₂ : ∀ i, R₂ (w (2 * i + 1)) (w (2 * i + 2)) := by
    intro i
    rw [w_succ (2 * i + 1), ite_eq_right (Nat.not_even_iff_odd.2 ⟨i, rfl⟩)]
    exact hn₂'' (w (2 * i + 1)) (hw (2 * i + 1))
  -- two even times at the same point
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨w (2 * i), hw _⟩ : ξ.support))
  have e' : w (2 * a) = w (2 * b) := congrArg Subtype.val e
  have key : ∀ a b : ℕ, a < b → w (2 * a) = w (2 * b) → False := by
    intro a b hab e
    obtain ⟨j, _, hj⟩ := hcyc (w (2 * a)) (hw _) (b - a) (by omega) (fun i => w (2 * a + i)) rfl
      (by
        show w (2 * a + 2 * (b - a)) = _
        rw [show 2 * a + 2 * (b - a) = 2 * b by omega]
        exact e.symm)
      (fun i _ => by
        have h1 := hR₁ (a + i)
        have h2 := hR₂ (a + i)
        rw [show 2 * (a + i) = 2 * a + 2 * i by omega] at h1 h2
        exact ⟨h1, h2⟩)
    exact hne (2 * a + j) hj
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h e'
  · exact key b a h e'.symm

end CyclicMeasureFreeFactors

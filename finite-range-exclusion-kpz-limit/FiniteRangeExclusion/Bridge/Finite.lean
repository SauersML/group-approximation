/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Limit
public import FiniteRangeExclusion.Tasep.Process

/-!
# The rightmost particles of TASEP on the line

If to the right of `y m` the particles of `η` are exactly at `y 0 > ⋯ > y m`, then the rightmost
`m + 1` particles of `state (exclusion tasep)` move as the finite system `Tasep.tasepRings`
(`tasep_law`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Tasep
open scoped ENNReal NNReal Topology Nat

namespace FiniteRangeExclusion.Bridge

/-! ## The semigroup and its generator -/

theorem hasSum_semi_gen {Ω I : Type*} [Fintype I] (R : Rings Ω I) {f : Ω → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (t : ℝ) (x : Ω) :
    HasSum (fun n : ℕ => t ^ n / (n ! : ℝ) * (R.gen ^ n) f x) (R.semi t f x) := by
  have tame : R.Tame f := Rings.tame_of_bounded hf
  have hA : R.gen = (-R.total) • (1 : Module.End ℝ (Ω → ℝ)) + R.once := by
    refine LinearMap.ext fun g => funext fun y => ?_
    change ∑ i, R.rate i * (g (R.move i y) - g y) = -R.total * g y + R.once g y
    rw [R.once_apply]
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    unfold Rings.total
    ring
  have hs := Rings.hasSum_semi_once tame t x
  have hs' : HasSum (fun n : ℕ => t ^ n / (n ! : ℝ) * (R.once ^ n) f x)
      (Real.exp (t * R.total) * R.semi t f x) := by
    have := hs.mul_left (Real.exp (t * R.total))
    refine this.congr_fun fun n => ?_
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨C, B, _, _, hb⟩ := tame x
  have h2 := Rings.hasSum_exp_add (Rings.abs_once_pow_le hb) hs' (-R.total)
  rw [← hA] at h2
  have e : Real.exp (-R.total * t) * (Real.exp (t * R.total) * R.semi t f x) = R.semi t f x := by
    rw [← mul_assoc, ← Real.exp_add, show -R.total * t + t * R.total = 0 by ring, Real.exp_zero,
      one_mul]
  rwa [e] at h2

theorem semi_const_one {Ω I : Type*} [Fintype I] (R : Rings Ω I) (t : ℝ) (x : Ω) :
    R.semi t (fun _ => 1) x = 1 := by
  have h := hasSum_semi_gen R (f := fun _ => (1 : ℝ)) (M := 1) (fun _ => by simp) t x
  have g0 : R.gen (fun _ => (1 : ℝ)) = 0 := by
    funext y
    change ∑ i, R.rate i * ((1 : ℝ) - 1) = 0
    simp
  have z : ∀ n : ℕ, n ≠ 0 → t ^ n / (n ! : ℝ) * (R.gen ^ n) (fun _ => (1 : ℝ)) x = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ]
    change t ^ (k + 1) / ((k + 1) ! : ℝ) * (R.gen ^ k) (R.gen fun _ => 1) x = 0
    rw [g0, map_zero, Pi.zero_apply, mul_zero]
  have h1 := hasSum_single (f := fun n : ℕ => t ^ n / (n ! : ℝ) * (R.gen ^ n) (fun _ => (1 : ℝ)) x)
    0 z
  have e := h.unique h1
  simpa using e

/-! ## The tagged particles -/

variable {m n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

open Classical in
/-- The clock at the site of a tagged particle makes it jump, if it can. -/
noncomputable def tagMove (k : Fin (n + 1)) (x : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  if h : ∃ i, x i = (c k).1 then (tasepRings (m + 1)).move h.choose x else x

/-- The same for the clocks with `|x| ≤ N` only. -/
noncomputable def tagInner (N : ℕ) (k : Fin (n + 1)) (x : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  if (c k).1.natAbs ≤ N then tagMove c k x else x

theorem tagMove_at {k : Fin (n + 1)} {x : Fin (m + 1) → ℤ} (hx : StrictAnti x) {i : Fin (m + 1)}
    (hi : x i = (c k).1) : tagMove c k x = (tasepRings (m + 1)).move i x := by
  have h : ∃ i, x i = (c k).1 := ⟨i, hi⟩
  unfold tagMove
  rw [dif_pos h, hx.injective (h.choose_spec.trans hi.symm)]

theorem tagMove_away {k : Fin (n + 1)} {x : Fin (m + 1) → ℤ} (h : ∀ i, x i ≠ (c k).1) :
    tagMove c k x = x := by
  unfold tagMove
  rw [dif_neg fun ⟨i, hi⟩ => h i hi]

theorem tagMove_good (k : Fin (n + 1)) {x : Fin (m + 1) → ℤ} (hx : StrictAnti x) :
    StrictAnti (tagMove c k x) ∧ x ≤ tagMove c k x := by
  by_cases h : ∃ i, x i = (c k).1
  · obtain ⟨i, hi⟩ := h
    rw [tagMove_at c hx hi]
    exact ⟨tasep_move_strictAnti i hx, tasep_move_le i x⟩
  · rw [tagMove_away c fun i hi => h ⟨i, hi⟩]
    exact ⟨hx, le_rfl⟩

theorem tagInner_good (N : ℕ) (k : Fin (n + 1)) {x : Fin (m + 1) → ℤ} (hx : StrictAnti x) :
    StrictAnti (tagInner c N k x) ∧ x ≤ tagInner c N k x := by
  unfold tagInner
  split
  · exact tagMove_good c k hx
  · exact ⟨hx, le_rfl⟩

/-- The particles of `η` to the right of `x m` are at `x 0, …, x m`. -/
def Tagged (x : Fin (m + 1) → ℤ) (η : Config) : Prop :=
  StrictAnti x ∧ ∀ z, x (Fin.last m) ≤ z → (η z = true ↔ ∃ i, x i = z)

theorem tagged_unique {x x' : Fin (m + 1) → ℤ} {η : Config} (h : Tagged x η) (h' : Tagged x' η) :
    x = x' := by
  have key : ∀ {x x' : Fin (m + 1) → ℤ}, Tagged x η → Tagged x' η →
      x (Fin.last m) ≤ x' (Fin.last m) → x = x' := by
    intro x x' h h' le
    have sub : Finset.univ.image x' ⊆ Finset.univ.image x := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      have zlast : x' (Fin.last m) ≤ x' i := h'.1.antitone (Fin.le_last i)
      have t : η (x' i) = true := (h'.2 _ zlast).2 ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (h.2 _ (le.trans zlast)).1 t
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    have eq : Finset.univ.image x' = Finset.univ.image x := by
      refine Finset.eq_of_subset_of_card_le sub ?_
      rw [Finset.card_image_of_injective _ h.1.injective,
        Finset.card_image_of_injective _ h'.1.injective]
    have r : Set.range x = Set.range x' := by
      have := congrArg (fun s : Finset ℤ => (s : Set ℤ)) eq
      simpa using this.symm
    have n1 : StrictMono (fun i => -x i) := fun i j hij => neg_lt_neg (h.1 hij)
    have n2 : StrictMono (fun i => -x' i) := fun i j hij => neg_lt_neg (h'.1 hij)
    have rn : Set.range (fun i => -x i) = Set.range (fun i => -x' i) := by
      have e1 : Set.range (fun i => -x i) = Neg.neg '' Set.range x := Set.range_comp Neg.neg x
      have e2 : Set.range (fun i => -x' i) = Neg.neg '' Set.range x' := Set.range_comp Neg.neg x'
      rw [e1, e2, r]
    have := (n1.range_inj n2).1 rn
    funext i
    exact neg_injective (congrFun this i)
  rcases le_total (x (Fin.last m)) (x' (Fin.last m)) with c | c
  · exact key h h' c
  · exact (key h' h c).symm

/-- One ring keeps the particles tagged. -/
theorem tagged_jump (hc : ∀ k, (c k).2 = 1) (k : Fin (n + 1)) {x : Fin (m + 1) → ℤ}
    {S : Config × ℤ} (h : Tagged x S.1) : Tagged (tagMove c k x) (jumpMove c k S).1 := by
  set s := (c k).1 with hs
  have hv := hc k
  have hx := h.1
  refine ⟨(tagMove_good c k hx).1, ?_⟩
  have le := (tagMove_good c k hx).2
  intro z hz
  have hz' : x (Fin.last m) ≤ z := (le _).trans hz
  have cfg : ∀ w, (jumpMove c k S).1 w =
      if S.1 s = true ∧ S.1 (s + 1) = false then (if w = s ∨ w = s + 1 then !S.1 w else S.1 w)
      else S.1 w := by
    intro w
    unfold jumpMove
    rw [hv, ← hs]
    split
    · change flipSites S.1 {s, s + 1} w = _
      unfold flipSites
      simp only [Finset.mem_insert, Finset.mem_singleton]
    · rfl
  rw [cfg]
  by_cases hi : ∃ i, x i = s
  swap
  · have away : ∀ i, x i ≠ (c k).1 := fun i e => hi ⟨i, e⟩
    rw [tagMove_away c away] at hz ⊢
    by_cases hj : S.1 s = true ∧ S.1 (s + 1) = false
    swap
    · rw [if_neg hj]; exact h.2 z hz
    -- the jump is to the left of the tagged particles
    have low : s + 1 < x (Fin.last m) := by
      have h1 : s < x (Fin.last m) := by
        by_contra c'
        exact hi ((h.2 s (not_lt.1 c')).1 hj.1)
      rcases eq_or_lt_of_le (show s + 1 ≤ x (Fin.last m) by omega) with e | e
      · have := (h.2 (s + 1) (by omega)).2 ⟨_, e.symm⟩
        rw [hj.2] at this
        exact absurd this Bool.false_ne_true
      · exact e
    rw [if_pos hj, if_neg (by omega)]
    exact h.2 z hz
  obtain ⟨i, hi⟩ := hi
  have hlast : x (Fin.last m) ≤ s := hi ▸ hx.antitone (Fin.le_last i)
  have site : S.1 s = true := (h.2 s hlast).2 ⟨i, hi⟩
  have next : S.1 (s + 1) = true ↔ ∃ j, x j = s + 1 := h.2 (s + 1) (by omega)
  rw [tagMove_at c hx hi]
  have free : StrictAnti (Function.update x i (x i + 1)) ↔ ¬ ∃ j, x j = s + 1 := by
    constructor
    · rintro hu ⟨j, hj⟩
      have ne : j ≠ i := by
        rintro rfl
        omega
      have := hu.injective (a₁ := j) (a₂ := i) (by
        rw [Function.update_of_ne ne, Function.update_self, hj, hi])
      exact ne this
    · intro no a b hab
      have hxab := hx hab
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self, Function.update_of_ne (ne_of_gt hab)]
        omega
      by_cases hb : b = i
      · subst hb
        rw [Function.update_self, Function.update_of_ne ha]
        have : x a ≠ s + 1 := fun e => no ⟨a, e⟩
        omega
      rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hxab
  by_cases hf : ∃ j, x j = s + 1
  · have stay : (tasepRings (m + 1)).move i x = x := by
      change (if StrictAnti (Function.update x i (x i + 1)) then _ else x) = x
      rw [if_neg fun u => free.1 u hf]
    rw [stay, if_neg (fun c' => by rw [next.2 hf] at c'; exact Bool.noConfusion c'.2)]
    exact h.2 z hz'
  · have go : (tasepRings (m + 1)).move i x = Function.update x i (x i + 1) := by
      change (if StrictAnti (Function.update x i (x i + 1)) then _ else x) = _
      rw [if_pos (free.2 hf)]
    have empty : S.1 (s + 1) = false := by
      rw [← Bool.not_eq_true, next]; exact hf
    rw [go, if_pos ⟨site, empty⟩]
    have range' : (∃ j, Function.update x i (x i + 1) j = z) ↔
        (z = s + 1 ∨ (z ≠ s ∧ ∃ j, x j = z)) := by
      constructor
      · rintro ⟨j, hj⟩
        by_cases e : j = i
        · rw [e, Function.update_self] at hj
          exact Or.inl (by omega)
        · rw [Function.update_of_ne e] at hj
          refine Or.inr ⟨fun zs => e (hx.injective (by omega)), j, hj⟩
      · rintro (rfl | ⟨zs, j, hj⟩)
        · exact ⟨i, by rw [Function.update_self]; omega⟩
        · refine ⟨j, ?_⟩
          rw [Function.update_of_ne fun e => zs (by rw [← hj, e, hi])]
          exact hj
    rw [range']
    by_cases z1 : z = s + 1
    · rw [if_pos (Or.inr z1), z1, empty]
      simp
    by_cases z0 : z = s
    · rw [if_pos (Or.inl z0), z0, site]
      simp [z1]
    rw [if_neg (not_or.2 ⟨z0, z1⟩)]
    rw [h.2 z hz']
    exact ⟨fun e => Or.inr ⟨z0, e⟩, fun e => (e.resolve_left z1).2⟩

/-- The run of rings keeps the particles tagged. -/
theorem tagged_run (hc : ∀ k, (c k).2 = 1) (N : ℕ) (a : Fin (n + 1) → ℝ)
    (l : List (Fin (n + 1))) (v : List unitInterval) {x : Fin (m + 1) → ℤ} {S : Config × ℤ}
    (h : Tagged x S.1) :
    Tagged (runW a (tagInner c N) l v x) (runW a (innerMove c N) l v S).1 := by
  induction l generalizing v x S with
  | nil => exact h
  | cons k l ih =>
    cases v with
    | nil => exact h
    | cons u v =>
      simp only [runW]
      refine ih v ?_
      unfold step tagInner innerMove
      split
      · split
        · exact tagged_jump c hc k h
        · exact h
      · exact h

theorem tag_mono (N : ℕ) (a : Fin (n + 1) → ℝ) (l : List (Fin (n + 1))) (v : List unitInterval)
    {x : Fin (m + 1) → ℤ} (hx : StrictAnti x) : x ≤ runW a (tagInner c N) l v x := by
  induction l generalizing v x with
  | nil => exact le_rfl
  | cons k l ih =>
    cases v with
    | nil => exact le_rfl
    | cons u v =>
      simp only [runW]
      have h : StrictAnti (step a (tagInner c N) k u x) ∧ x ≤ step a (tagInner c N) k u x := by
        unfold step
        split
        · exact tagInner_good c N k hx
        · exact ⟨hx, le_rfl⟩
      exact h.2.trans (ih v h.1)

/-- The clocks far from the tagged particles do not matter. -/
theorem tag_stable {N M K : ℕ} (hNM : N ≤ M) (hKN : K ≤ N) (a : Fin (n + 1) → ℝ)
    (l : List (Fin (n + 1))) (v : List unitInterval) {x : Fin (m + 1) → ℤ} (hx : StrictAnti x)
    (low : -(N : ℤ) ≤ x (Fin.last m)) (high : runW a (tagInner c N) l v x 0 ≤ K) :
    runW a (tagInner c M) l v x = runW a (tagInner c N) l v x := by
  induction l generalizing v x with
  | nil => rfl
  | cons k l ih =>
    cases v with
    | nil => rfl
    | cons u v =>
      have good : StrictAnti (step a (tagInner c N) k u x) ∧ x ≤ step a (tagInner c N) k u x := by
        unfold step
        split
        · exact tagInner_good c N k hx
        · exact ⟨hx, le_rfl⟩
      have top : x 0 ≤ K := by
        have := tag_mono c N a (k :: l) (u :: v) hx 0
        exact this.trans high
      have same : step a (tagInner c M) k u x = step a (tagInner c N) k u x := by
        unfold step
        split
        case isFalse => rfl
        case isTrue =>
          unfold tagInner
          by_cases h1 : (c k).1.natAbs ≤ N
          · rw [if_pos h1, if_pos (h1.trans hNM)]
          · rw [if_neg h1]
            split
            case isFalse => rfl
            case isTrue =>
              refine tagMove_away c fun i e => h1 ?_
              have h2 : x (Fin.last m) ≤ x i := hx.antitone (Fin.le_last i)
              have h3 : x i ≤ x 0 := hx.antitone (Fin.zero_le i)
              omega
      simp only [runW]
      rw [same]
      exact ih v good.1 (low.trans (good.2 _)) high

/-! ## The counts -/

/-- The number of particles at the sites `≥ 0` follows the flux. -/
def Counted (c0 : ℤ) (S : Config × ℤ) : Prop :=
  {z : ℤ | 0 ≤ z ∧ S.1 z = true}.Finite ∧
    ({z : ℤ | 0 ≤ z ∧ S.1 z = true}.ncard : ℤ) = c0 + S.2

theorem counted_flip {c0 : ℤ} {S : Config × ℤ} (h : Counted c0 S) (s : Finset ℤ) :
    Counted c0 (flipSites S.1 s, S.2 + gain S.1 s) := by
  classical
  set A := h.1.toFinset with hA
  set s' := s.filter (fun y => 0 ≤ y) with hs'
  set on := s'.filter (fun y => S.1 y = true) with hon
  set off := s'.filter (fun y => ¬ S.1 y = true) with hoff
  have e : {z : ℤ | 0 ≤ z ∧ flipSites S.1 s z = true} = ((A \ on) ∪ off : Finset ℤ) := by
    ext z
    simp only [mem_setOf_eq, Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
      hA, Set.Finite.coe_toFinset, hon, hoff, hs', Finset.coe_filter, Finset.mem_filter]
    unfold flipSites
    by_cases hz : z ∈ s <;> by_cases h0 : 0 ≤ z <;> cases hb : S.1 z <;> simp [hz, h0]
  have onA : on ⊆ A := by
    intro z hz
    rw [hon, Finset.mem_filter, hs', Finset.mem_filter] at hz
    rw [hA, Set.Finite.mem_toFinset]
    exact ⟨hz.1.2, hz.2⟩
  have disj : Disjoint (A \ on) off := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_sdiff, hA, Set.Finite.mem_toFinset] at hz
    rw [hoff, Finset.mem_filter] at hz'
    exact hz'.2 hz.1.2
  refine ⟨?_, ?_⟩
  · change {z : ℤ | 0 ≤ z ∧ flipSites S.1 s z = true}.Finite
    rw [e]; exact Finset.finite_toSet _
  · change ({z : ℤ | 0 ≤ z ∧ flipSites S.1 s z = true}.ncard : ℤ) = c0 + (S.2 + gain S.1 s)
    rw [e, Set.ncard_coe_finset, Finset.card_union_of_disjoint disj,
      Finset.card_sdiff_of_subset onA]
    have g : gain S.1 s = (off.card : ℤ) - on.card := by
      unfold gain
      rw [← hs', Finset.sum_ite, Finset.sum_const, Finset.sum_const, ← hon, ← hoff]
      simp
      ring
    have cA : (A.card : ℤ) = c0 + S.2 := by
      rw [← h.2, Set.ncard_eq_toFinset_card _ h.1]
    have := Finset.card_le_card onA
    rw [g]
    push_cast [this]
    omega

theorem counted_run {c0 : ℤ} (N : ℕ) (a : Fin (n + 1) → ℝ) (l : List (Fin (n + 1)))
    (v : List unitInterval) {S : Config × ℤ} (h : Counted c0 S) :
    Counted c0 (runW a (innerMove c N) l v S) := by
  induction l generalizing v S with
  | nil => exact h
  | cons k l ih =>
    cases v with
    | nil => exact h
    | cons u v =>
      simp only [runW]
      refine ih v ?_
      unfold step innerMove
      split
      · split
        · unfold jumpMove
          split
          · exact counted_flip h _
          · exact h
        · exact h
      · exact h

/-! ## The law of the tagged particles -/

theorem tasep_bound : (exclusion tasep).bound = 1 := by
  change ∑ v ∈ tasep.support, (tasep v : ℝ) = 1
  rw [tasep_support, sum_singleton]
  simp [tasep]

theorem tasep_nonempty : tasep.support.Nonempty := by
  rw [tasep_support]; exact singleton_nonempty _

theorem box_type {N : ℕ} (k : Fin ((boxSet tasep N).card - 1 + 1)) :
    (boxClock tasep_nonempty N k).2 = 1 ∧ (boxClock tasep_nonempty N k).1.natAbs ≤ N := by
  have h := ((isBox tasep_nonempty N).mem (boxClock tasep_nonempty N k)).1 ⟨k, rfl⟩
  rw [tasep_support, Finset.mem_singleton] at h
  exact ⟨h.2, h.1⟩

theorem accept_tasep {N : ℕ} (k : Fin ((boxSet tasep N).card - 1 + 1)) :
    accept (boxClock tasep_nonempty N) tasep k = 1 := by
  unfold accept
  rw [(box_type k).1, tasep_bound, div_one]
  simp [tasep]

/-- The tagged particles of the box `N`. -/
noncomputable def tagged (N : ℕ) (y : Fin (m + 1) → ℤ) (t : ℝ) (ω : Marks ℤ) :
    Fin (m + 1) → ℤ :=
  stateAt (accept (boxClock tasep_nonempty N) tasep) (tagMove (boxClock tasep_nonempty N))
    ((exclusion tasep).bound * t) y (pick (boxClock tasep_nonempty N) ω)

theorem measurable_tagged (N : ℕ) (y : Fin (m + 1) → ℤ) (t : ℝ) :
    Measurable fun ω => tagged N y t ω :=
  (measurable_stateAt _ _ _ _).comp (measurable_pick _)

/-- The events about the tagged particles of a box, for particles that stay to the left of `K`. -/
theorem measure_tagged {N K : ℕ} (hKN : K ≤ N) {y : Fin (m + 1) → ℤ} (hy : StrictAnti y)
    (low : -(N : ℤ) ≤ y (Fin.last m)) {t : ℝ} (ht : 0 ≤ t) (A : Set (Fin (m + 1) → ℤ))
    (hA : ∀ x ∈ A, x 0 ≤ K) :
    clockLaw ℤ {ω | tagged N y t ω ∈ A} =
      ENNReal.ofReal ((tasepRings (m + 1)).semi t (A.indicator 1) y) := by
  classical
  set c := boxClock tasep_nonempty N with hc
  set a := accept c tasep with ha
  set R := rulesOf a (tagMove (m := m) c) (exclusion tasep).bound with hR
  have a1 : ∀ k, a k = 1 := fun k => accept_tasep k
  have rate : ∀ k, R.rate k = 1 := fun k => by
    change (exclusion tasep).bound * a k = 1
    rw [tasep_bound, a1, one_mul]
  have f1 : ∀ x, 0 ≤ A.indicator (1 : (Fin (m + 1) → ℤ) → ℝ) x ∧ A.indicator (1 : (Fin (m + 1) → ℤ) → ℝ) x ≤ 1 := by
    intro x
    by_cases h : x ∈ A <;> simp [h]
  have bf : ∀ x, |A.indicator (1 : (Fin (m + 1) → ℤ) → ℝ) x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (f1 x).1]; exact (f1 x).2
  -- the two semigroups agree
  have agree : R.semi t (A.indicator 1) y = (tasepRings (m + 1)).semi t (A.indicator 1) y := by
    have powers : ∀ (j : ℕ) (z : Fin (m + 1) → ℤ), StrictAnti z → y ≤ z →
        (R.gen ^ j) (A.indicator 1) z = ((tasepRings (m + 1)).gen ^ j) (A.indicator 1) z ∧
          ((K : ℤ) < z 0 → (R.gen ^ j) (A.indicator 1) z = 0) := by
      intro j
      induction j with
      | zero =>
        intro z _ _
        refine ⟨rfl, fun h => ?_⟩
        rw [pow_zero, Module.End.one_apply]
        exact indicator_of_notMem (fun c' => not_lt.2 (hA z c') h) _
      | succ j ih =>
        intro z hz hyz
        have eR : (R.gen ^ (j + 1)) (A.indicator 1) z =
            ∑ k, R.rate k * ((R.gen ^ j) (A.indicator 1) (tagMove c k z) -
              (R.gen ^ j) (A.indicator 1) z) := by
          rw [pow_succ', Module.End.mul_apply]
          rfl
        have eT : ((tasepRings (m + 1)).gen ^ (j + 1)) (A.indicator 1) z =
            ∑ i, (1 : ℝ) * (((tasepRings (m + 1)).gen ^ j) (A.indicator 1)
              ((tasepRings (m + 1)).move i z) -
              ((tasepRings (m + 1)).gen ^ j) (A.indicator 1) z) := by
          rw [pow_succ', Module.End.mul_apply]
          rfl
        have moved : ∀ k, (K : ℤ) < z 0 →
            (R.gen ^ j) (A.indicator 1) (tagMove c k z) = 0 := by
          intro k h
          have g := tagMove_good c k hz
          exact (ih _ g.1 (hyz.trans g.2)).2 (h.trans_le (g.2 0))
        have vanish : (K : ℤ) < z 0 → (R.gen ^ (j + 1)) (A.indicator 1) z = 0 := by
          intro h
          rw [eR]
          refine sum_eq_zero fun k _ => ?_
          rw [moved k h, (ih z hz hyz).2 h, sub_self, mul_zero]
        refine ⟨?_, vanish⟩
        by_cases h : (K : ℤ) < z 0
        · rw [vanish h, eT]
          refine (sum_eq_zero fun i _ => ?_).symm
          have g1 := tasep_move_strictAnti i hz
          have g2 := tasep_move_le i z
          have m1 := ih _ g1 (hyz.trans g2)
          have m0 := ih z hz hyz
          rw [← m1.1, ← m0.1, m1.2 (h.trans_le (g2 0)), m0.2 h, sub_self, mul_zero]
        -- every tagged particle has its clock in the box
        have inbox : ∀ i, ∃ k, (c k).1 = z i := by
          intro i
          have h1 : z (Fin.last m) ≤ z i := hz.antitone (Fin.le_last i)
          have h2 : z i ≤ z 0 := hz.antitone (Fin.zero_le i)
          have h3 : y (Fin.last m) ≤ z (Fin.last m) := hyz (Fin.last m)
          have h4 : (z i).natAbs ≤ N := by omega
          obtain ⟨k, hk⟩ := ((isBox tasep_nonempty N).mem (z i, 1)).2
            ⟨h4, by rw [tasep_support]; exact Finset.mem_singleton_self _⟩
          exact ⟨k, by rw [hc, hk]⟩
        choose κ hκ using inbox
        have κinj : Function.Injective κ := fun i i' e =>
          hz.injective (by rw [← hκ i, ← hκ i', e])
        rw [eR, eT]
        rw [← sum_subset (subset_univ (univ.image κ)), sum_image κinj.injOn]
        · refine sum_congr rfl fun i _ => ?_
          have g1 := tasep_move_strictAnti i hz
          have g2 := tasep_move_le i z
          rw [rate, tagMove_at c hz (hκ i).symm, (ih _ g1 (hyz.trans g2)).1, (ih z hz hyz).1]
        · intro k _ hk
          have away : ∀ i, z i ≠ (c k).1 := by
            intro i e
            refine hk (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
            refine (isBox tasep_nonempty N).injective (Prod.ext ?_ ?_)
            · change (c (κ i)).1 = (c k).1
              rw [hκ, e]
            · change (c (κ i)).2 = (c k).2
              rw [(box_type _).1, (box_type _).1]
          rw [tagMove_away c away, sub_self, mul_zero]
    have h1 := hasSum_semi_gen R bf t y
    have h2 := hasSum_semi_gen (tasepRings (m + 1)) bf t y
    refine h1.unique (h2.congr_fun fun j => ?_)
    rw [(powers j y hy le_rfl).1]
  -- the probability is the semigroup
  have bpos := bound_pos tasep_nonempty
  have ha01 : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := fun k => by
    rw [a1]; exact ⟨zero_le_one, le_rfl⟩
  have hl : ∀ x ∈ [(t, A.indicator (1 : (Fin (m + 1) → ℤ) → ℝ))], 0 ≤ x.1 ∧
      ∀ z, 0 ≤ x.2 z ∧ x.2 z ≤ 1 := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨ht, f1⟩
  have i := lintegral_walk a (tagMove (m := m) c) ha01 bpos.le le_rfl (g := 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) _ hl y
  have e : R.later [(t, A.indicator 1)] 1 = R.semi t (A.indicator 1) := by
    change R.semi t (fun x => A.indicator 1 x * 1) = _
    simp only [mul_one]
  rw [← hR, e, agree] at i
  have mS : MeasurableSet {w : Waits ((boxSet tasep N).card - 1) |
      stateAt a (tagMove c) ((exclusion tasep).bound * t) y w ∈ A} :=
    measurable_stateAt a (tagMove c) _ y (Set.to_countable A).measurableSet
  have mp := measurePreserving_pick c (isBox tasep_nonempty N).injective
  change clockLaw ℤ (pick c ⁻¹' {w | stateAt a (tagMove c) ((exclusion tasep).bound * t) y w ∈ A})
    = _
  rw [mp.measure_preimage mS.nullMeasurableSet, ← i, ← lintegral_indicator_one mS]
  refine lintegral_congr fun w => ?_
  by_cases h : stateAt a (tagMove c) ((exclusion tasep).bound * t) y w ∈ A
  · simp [walk, Set.indicator_apply, h]
  · simp [walk, Set.indicator_apply, h]

/-- The finite system rarely goes far. -/
theorem tendsto_semi_cut {y : Fin (m + 1) → ℤ} {t : ℝ} (ht : 0 ≤ t) (A : Set (Fin (m + 1) → ℤ)) :
    Tendsto (fun K : ℕ => (tasepRings (m + 1)).semi t
        ((A ∩ {x | x 0 ≤ (K : ℤ)}).indicator 1) y) atTop
      (𝓝 ((tasepRings (m + 1)).semi t (A.indicator 1) y)) := by
  set R := tasepRings (m + 1) with hR
  have total : ∑' l, R.weight t l = 1 := by
    have := semi_const_one R t y
    unfold Rings.semi at this
    simpa only [mul_one] using this
  have summ : Summable fun l => R.weight t l := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at total
    exact zero_ne_one total
  unfold Rings.semi
  refine tendsto_tsum_of_dominated_convergence summ (fun l => ?_) (Eventually.of_forall
    fun K l => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (R.run y l 0).toNat] with K hK
    have h : R.run y l 0 ≤ (K : ℤ) := by omega
    congr 1
    by_cases c : R.run y l ∈ A
    · rw [indicator_of_mem c, indicator_of_mem (show R.run y l ∈ A ∩ {x | x 0 ≤ (K : ℤ)}
        from ⟨c, h⟩)]
    · rw [indicator_of_notMem c,
        indicator_of_notMem (show R.run y l ∉ A ∩ {x | x 0 ≤ (K : ℤ)} from fun d => c d.1)]
  · have w0 := weight_nonneg_tasep ht l
    rw [norm_mul, Real.norm_of_nonneg w0]
    refine mul_le_of_le_one_right w0 ?_
    by_cases c : R.run y l ∈ A ∩ {x | x 0 ≤ (K : ℤ)} <;> simp [c]

/-- **The rightmost particles of TASEP on the line** are the finite system. -/
theorem tasep_law {y : Fin (m + 1) → ℤ} (hy : StrictAnti y) {η : Config} (hη : Tagged y η)
    {t : ℝ} (ht : 0 ≤ t) (A : Set (Fin (m + 1) → ℤ)) :
    ∃ X : Marks ℤ → Fin (m + 1) → ℤ, Measurable X ∧
      clockLaw ℤ {ω | X ω ∈ A} =
        ENNReal.ofReal ((tasepRings (m + 1)).semi t (A.indicator 1) y) ∧
      ∀ᵐ ω ∂(clockLaw ℤ), Tagged (X ω) (state (exclusion tasep) ω t η).1 ∧
        Counted ({z : ℤ | 0 ≤ z ∧ η z = true}.ncard : ℤ) (state (exclusion tasep) ω t η) := by
  classical
  set c0 : ℤ := ({z : ℤ | 0 ≤ z ∧ η z = true}.ncard : ℤ) with hc0
  set B : ℕ := (y (Fin.last m)).natAbs with hB
  -- the particles of the box `K + B` are to the left of `K`
  set good : ℕ → Set (Marks ℤ) := fun K => {ω | tagged (K + B) y t ω 0 ≤ (K : ℤ)} with hgood
  have mgood : ∀ K, MeasurableSet (good K) := fun K =>
    (measurable_pi_apply 0).comp (measurable_tagged (K + B) y t) measurableSet_Iic
  have low : ∀ K : ℕ, -((K + B : ℕ) : ℤ) ≤ y (Fin.last m) := fun K => by omega
  have prob : ∀ (K : ℕ) (A : Set (Fin (m + 1) → ℤ)),
      clockLaw ℤ {ω | tagged (K + B) y t ω ∈ A ∩ {x | x 0 ≤ (K : ℤ)}} =
        ENNReal.ofReal ((tasepRings (m + 1)).semi t ((A ∩ {x | x 0 ≤ (K : ℤ)}).indicator 1) y) :=
    fun K A => measure_tagged (Nat.le_add_right K B) hy (low K) ht _ fun x hx => hx.2
  have some_good : ∀ᵐ ω ∂(clockLaw ℤ), ∃ K, ω ∈ good K := by
    have lim := tendsto_semi_cut (m := m) (y := y) ht univ
    have one : (tasepRings (m + 1)).semi t (univ.indicator 1) y = 1 := by
      rw [indicator_univ]
      exact semi_const_one _ _ _
    rw [one] at lim
    have le : ∀ K : ℕ, ENNReal.ofReal ((tasepRings (m + 1)).semi t
        ((univ ∩ {x : Fin (m + 1) → ℤ | x 0 ≤ (K : ℤ)}).indicator 1) y) ≤
        clockLaw ℤ (⋃ K, good K) := by
      intro K
      rw [← prob K univ]
      refine measure_mono fun ω hω => mem_iUnion.2 ⟨K, ?_⟩
      exact hω.2
    have h1 : 1 ≤ clockLaw ℤ (⋃ K, good K) := by
      have := ENNReal.tendsto_ofReal lim
      rw [ENNReal.ofReal_one] at this
      exact le_of_tendsto this (Eventually.of_forall le)
    have full : clockLaw ℤ (⋃ K, good K)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion mgood)]
      exact le_antisymm prob_le_one h1
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) full
    rw [mem_compl_iff, mem_iUnion]
    exact hω
  set X : Marks ℤ → Fin (m + 1) → ℤ := fun ω =>
    if h : ∃ K, ω ∈ good K then tagged (Nat.find h + B) y t ω else y with hX
  have mX : Measurable X := by
    have e : ∀ x : Fin (m + 1) → ℤ, X ⁻¹' {x} =
        (⋃ K, (good K ∩ (⋂ j < K, (good j)ᶜ)) ∩ {ω | tagged (K + B) y t ω = x}) ∪
          ((⋃ K, good K)ᶜ ∩ {_ω | y = x}) := by
      intro x
      ext ω
      by_cases h : ∃ K, ω ∈ good K
      · have v : X ω = tagged (Nat.find h + B) y t ω := dif_pos h
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq, v]
        constructor
        · intro e
          exact Or.inl ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩, e⟩
        · rintro (⟨K, ⟨hK, hmin⟩, e⟩ | ⟨hn, _⟩)
          · have : Nat.find h = K := (Nat.find_eq_iff h).2 ⟨hK, fun j hj => hmin j hj⟩
            rw [this]; exact e
          · exact absurd h hn
      · have v : X ω = y := dif_neg h
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_setOf_eq, v]
        constructor
        · exact fun e => Or.inr ⟨h, e⟩
        · rintro (⟨K, ⟨hK, _⟩, _⟩ | ⟨_, e⟩)
          · exact absurd ⟨K, hK⟩ h
          · exact e
    refine measurable_to_countable' fun x => ?_
    rw [e x]
    refine MeasurableSet.union (MeasurableSet.iUnion fun K => ((mgood K).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (mgood j).compl)).inter
      (measurable_tagged (K + B) y t (measurableSet_singleton x)))
      ((MeasurableSet.iUnion mgood).compl.inter (MeasurableSet.const _))
  -- the particles of all large boxes
  have main : ∀ᵐ ω ∂(clockLaw ℤ),
      (∀ K, ω ∈ good K → ∀ M, K + B ≤ M →
        Tagged (tagged (K + B) y t ω) (runFinite (exclusion tasep) ω M t η).1) ∧
      (∀ M, Counted c0 (runFinite (exclusion tasep) ω M t η)) := by
    have hd : 0 ≤ (exclusion tasep).bound * t := mul_nonneg (bound_pos tasep_nonempty).le ht
    have start : Counted c0 (η, 0) := by
      refine ⟨?_, by simp [hc0]⟩
      refine Set.Finite.subset ((Set.finite_Icc (0 : ℤ) (y (Fin.last m))).union
        (Set.finite_range y)) fun z hz => ?_
      by_cases c' : y (Fin.last m) ≤ z
      · exact Or.inr ((hη.2 z c').1 hz.2)
      · exact Or.inl ⟨hz.1, (not_le.1 c').le⟩
    have all : ∀ᵐ ω ∂(clockLaw ℤ), ∀ M : ℕ,
        Positive (pick (boxClock tasep_nonempty M) ω) ∧
        (∃ l, Hist ((exclusion tasep).bound * t) l (pick (boxClock tasep_nonempty M) ω)) := by
      rw [ae_all_iff]
      intro M
      have mp := measurePreserving_pick (boxClock tasep_nonempty M)
        (isBox tasep_nonempty M).injective
      filter_upwards [mp.quasiMeasurePreserving.ae ae_positive,
        mp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [all] with ω hω
    -- the box `N` computed with the clocks of the box `M`
    have inner : ∀ N M, N ≤ M → ∀ l, Hist ((exclusion tasep).bound * t) l
        (pick (boxClock tasep_nonempty M) ω) →
        runFinite (exclusion tasep) ω N t η =
          runW (accept (boxClock tasep_nonempty M) tasep) (innerMove (boxClock tasep_nonempty M) N)
            l (marks l (pick (boxClock tasep_nonempty M) ω)) (η, 0) := by
      intro N M hNM l hl
      refine runFinite_inner _ tasep_nonempty (N := N) (fun k => ?_) (fun z hz hs => ?_) ω
        (hω M).1 hl η
      · rw [(box_type k).1, tasep_support]; exact Finset.mem_singleton_self _
      · exact ((isBox tasep_nonempty M).mem z).2 ⟨hz.trans hNM, hs⟩
    refine ⟨fun K hK M hM => ?_, fun M => ?_⟩
    swap
    · obtain ⟨l, hl⟩ := (hω M).2
      rw [inner M M le_rfl l hl]
      exact counted_run _ _ _ _ _ start
    set N := K + B with hN
    obtain ⟨l, hl⟩ := (hω M).2
    set c := boxClock tasep_nonempty M with hc
    set v := marks l (pick c ω) with hv
    set a := accept c tasep with ha
    have typ : ∀ k, (c k).2 = 1 := fun k => (box_type k).1
    have tN := tagged_run c typ N a l v (x := y) (S := (η, 0)) hη
    have tM := tagged_run c typ M a l v (x := y) (S := (η, 0)) hη
    have cfgN := inner N M hM l hl
    have cfgM := inner M M le_rfl l hl
    rw [← ha, ← hv] at cfgN cfgM
    -- the tagged particles of the box `N`
    have tagN : tagged N y t ω = runW a (tagInner c N) l v y := by
      obtain ⟨l', hl'⟩ := (hω N).2
      set c' := boxClock tasep_nonempty N with hc'
      have t' := tagged_run c' (fun k => (box_type k).1) N (accept c' tasep) l'
        (marks l' (pick c' ω)) (x := y) (S := (η, 0)) hη
      have inside : ∀ k, tagInner (m := m) c' N k = tagMove c' k := by
        intro k
        funext x
        exact if_pos (box_type k).2
      have cfg' := inner N N le_rfl l' hl'
      rw [← hc'] at cfg'
      rw [← cfg', funext inside] at t'
      have e' : tagged N y t ω = runW (accept c' tasep) (tagMove c') l' (marks l' (pick c' ω)) y :=
        stateAt_eq _ _ hl' y
      rw [e']
      rw [cfgN] at t'
      exact tagged_unique t' tN
    have high : runW a (tagInner c N) l v y 0 ≤ K := by
      rw [← tagN]; exact hK
    have st := tag_stable c (N := N) (M := M) (K := K) hM (Nat.le_add_right K B) a l v hy
      (low K) high
    rw [cfgM, tagN, ← st]
    exact tM
  have limit : ∀ᵐ ω ∂(clockLaw ℤ), ∀ K, ω ∈ good K →
      Tagged (tagged (K + B) y t ω) (state (exclusion tasep) ω t η).1 ∧
        Counted c0 (state (exclusion tasep) ω t η) := by
    filter_upwards [main, ae_eventually_step tasep_nonempty η ht] with ω hω hs K hK
    have agree : ∀ L : ℕ, ∀ᶠ M in atTop,
        AgreeOn L (runFinite (exclusion tasep) ω M t η) (state (exclusion tasep) ω t η) := by
      intro L
      obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hs L)
      filter_upwards [eventually_ge_atTop N0] with M hM
      exact limUnder_agree (r := fun N => runFinite (exclusion tasep) ω N t η) hs L M
        fun j hj => hN0 j (hM.trans hj)
    set x := tagged (K + B) y t ω with hx
    have tag : Tagged x (state (exclusion tasep) ω t η).1 := by
      obtain ⟨M, hM⟩ := (eventually_ge_atTop (K + B)).exists
      refine ⟨(hω.1 K hK M hM).1, fun z hz => ?_⟩
      obtain ⟨M', h1, h2⟩ := ((agree z.natAbs).and (eventually_ge_atTop (K + B))).exists
      rw [← h1.1 z (by rw [Nat.cast_natAbs, Int.cast_abs])]
      exact (hω.1 K hK M' h2).2 z hz
    refine ⟨tag, ?_⟩
    -- to the right of `K` there are no particles, and to the left the boxes agree
    have x0 : x 0 ≤ (K : ℤ) := hK
    have none : ∀ η' : Config, Tagged x η' → ∀ z : ℤ, (K : ℤ) < z → η' z = false := by
      intro η' h z hz
      have hl : x (Fin.last m) ≤ x 0 := h.1.antitone (Fin.zero_le _)
      rw [← Bool.not_eq_true, h.2 z (by omega)]
      rintro ⟨i, e⟩
      have : x i ≤ x 0 := h.1.antitone (Fin.zero_le i)
      omega
    obtain ⟨M, h1, h2⟩ := ((agree K).and (eventually_ge_atTop (K + B))).exists
    have e : {z : ℤ | 0 ≤ z ∧ (state (exclusion tasep) ω t η).1 z = true} =
        {z : ℤ | 0 ≤ z ∧ (runFinite (exclusion tasep) ω M t η).1 z = true} := by
      ext z
      refine and_congr_right fun z0 => ?_
      by_cases hz : (K : ℤ) < z
      · rw [none _ tag z hz, none _ (hω.1 K hK M h2) z hz]
      · have : |(z : ℝ)| ≤ (K : ℕ) := by
          have : |z| ≤ (K : ℤ) := abs_le.2 ⟨by omega, not_lt.1 hz⟩
          exact_mod_cast this
        rw [h1.1 z this]
    have cnt := hω.2 M
    refine ⟨e ▸ cnt.1, ?_⟩
    rw [e, cnt.2, h1.2]
  have final : ∀ᵐ ω ∂(clockLaw ℤ), Tagged (X ω) (state (exclusion tasep) ω t η).1 ∧
      Counted c0 (state (exclusion tasep) ω t η) := by
    filter_upwards [some_good, limit] with ω h hl
    have v : X ω = tagged (Nat.find h + B) y t ω := dif_pos h
    rw [v]
    exact hl _ (Nat.find_spec h)
  refine ⟨X, mX, ?_, final⟩
  -- the law of the limit
  have stable : ∀ᵐ ω ∂(clockLaw ℤ), ∀ K, ω ∈ good K → tagged (K + B) y t ω = X ω := by
    filter_upwards [some_good, limit] with ω h hl K hK
    have v : X ω = tagged (Nat.find h + B) y t ω := dif_pos h
    rw [v]
    exact tagged_unique (hl K hK).1 (hl _ (Nat.find_spec h)).1
  have mAX : MeasurableSet {ω | X ω ∈ A} := mX (Set.to_countable A).measurableSet
  have lower : ∀ K : ℕ, ENNReal.ofReal ((tasepRings (m + 1)).semi t
      ((A ∩ {x | x 0 ≤ (K : ℤ)}).indicator 1) y) ≤ clockLaw ℤ {ω | X ω ∈ A} := by
    intro K
    rw [← prob K A]
    refine measure_mono_ae ?_
    filter_upwards [stable] with ω h hω
    change X ω ∈ A
    rw [← h K hω.2]
    exact hω.1
  have lowerc : ∀ K : ℕ, ENNReal.ofReal ((tasepRings (m + 1)).semi t
      ((Aᶜ ∩ {x | x 0 ≤ (K : ℤ)}).indicator 1) y) ≤ clockLaw ℤ {ω | X ω ∈ A}ᶜ := by
    intro K
    rw [← prob K Aᶜ]
    refine measure_mono_ae ?_
    filter_upwards [stable] with ω h hω
    change ¬ X ω ∈ A
    rw [← h K hω.2]
    exact hω.1
  have low1 : ∀ S : Set (Fin (m + 1) → ℤ), ∀ E : Set (Marks ℤ),
      (∀ K : ℕ, ENNReal.ofReal ((tasepRings (m + 1)).semi t
        ((S ∩ {x | x 0 ≤ (K : ℤ)}).indicator 1) y) ≤ clockLaw ℤ E) →
      ENNReal.ofReal ((tasepRings (m + 1)).semi t (S.indicator 1) y) ≤ clockLaw ℤ E :=
    fun S E h => le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_semi_cut ht S))
      (Eventually.of_forall h)
  have nn : ∀ S : Set (Fin (m + 1) → ℤ), 0 ≤ (tasepRings (m + 1)).semi t (S.indicator 1) y := by
    intro S
    unfold Rings.semi
    refine tsum_nonneg fun l => mul_nonneg (weight_nonneg_tasep ht l) ?_
    by_cases c' : (tasepRings (m + 1)).run y l ∈ S <;> simp [c']
  have sum1 : (tasepRings (m + 1)).semi t (A.indicator 1) y +
      (tasepRings (m + 1)).semi t (Aᶜ.indicator 1) y = 1 := by
    have bnd : ∀ (S : Set (Fin (m + 1) → ℤ)) x, |S.indicator (1 : (Fin (m + 1) → ℤ) → ℝ) x| ≤ 1 := by
      intro S x
      by_cases c' : x ∈ S <;> simp [c']
    have h1 := hasSum_semi_gen (tasepRings (m + 1)) (bnd A) t y
    have h2 := hasSum_semi_gen (tasepRings (m + 1)) (bnd Aᶜ) t y
    have h3 := hasSum_semi_gen (tasepRings (m + 1)) (f := fun _ => (1 : ℝ)) (M := 1)
      (fun _ => by simp) t y
    rw [semi_const_one] at h3
    refine (h1.add h2).unique (h3.congr_fun fun j => ?_)
    have e : A.indicator (1 : (Fin (m + 1) → ℤ) → ℝ) + Aᶜ.indicator 1 = fun _ => 1 :=
      indicator_self_add_compl A (1 : (Fin (m + 1) → ℤ) → ℝ)
    rw [← mul_add, ← Pi.add_apply, ← map_add, e]
  refine le_antisymm ?_ (low1 A _ lower)
  have c1 := low1 Aᶜ _ lowerc
  rw [prob_compl_eq_one_sub mAX] at c1
  have e : ENNReal.ofReal ((tasepRings (m + 1)).semi t (A.indicator 1) y) =
      1 - ENNReal.ofReal ((tasepRings (m + 1)).semi t (Aᶜ.indicator 1) y) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (nn _)]
    congr 1
    linarith
  rw [e]
  refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
  rw [add_comm]
  exact (add_le_add le_rfl c1).trans (le_of_eq (add_tsub_cancel_of_le prob_le_one))

end FiniteRangeExclusion.Bridge

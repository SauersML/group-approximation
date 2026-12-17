/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.FreeAction
public import LochNessFiniteQuotients.SurfaceGroup.Inner

/-!
# The group of the part inside a circle

`innerGroup n` consists of the products of an even number of small letters. It is the group of the
part of the surface inside the `n`-th circle, without the point `p`.

* `mem_innerGroup_iff`: `γ` is in it if and only if no translate of the axis separates `mid 0` from
  `γ • mid 0`.
* `fg_innerGroup`, `exists_retraction`: it is finitely generated and a retract of the surface group.
* `exists_le_innerGroup`: every finitely generated subgroup lies in one of these groups.
* `bridge_conj_not_mem`: no conjugate of the product of the letters `m`, `m + 1` is in it, for
  `n < m`.
* `zpow_eq_zero_of_conj`: a power of the `n`-th circle that is conjugate to a power of `u` is `1`.
  Here `u` is the loop around the point `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

/-- The class of a list of even length. -/
noncomputable def evenElt (l : List Letter) (h : Even l.length) : surfaceGroup :=
  ⟨wordProd letters l, wordProd_mem h⟩

theorem even_pair (i j : Letter) : Even [i, j].length := ⟨1, rfl⟩

theorem exists_evenElt (γ : surfaceGroup) : ∃ l h, evenElt l h = γ := by
  obtain ⟨l, h1, h2⟩ := (mem_evenGroup_iff (L := letters)).1 γ.2
  exact ⟨l, h1, Subtype.ext h2⟩

/-- Homomorphisms on the surface group. -/
theorem exists_surfaceHom {K : Type*} [Group K] (R : Letter → K) (hR : ∀ i, R i.inv = (R i)⁻¹) :
    ∃ η : surfaceGroup →* K, ∀ l h, η (evenElt l h) = (l.map R).prod := by
  have h1 : (1 : ℤ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℤ) ≠ 0 := two_ne_zero
  have : Nontrivial {i : Letter // i ≠ Letter.turn 1 h1} :=
    ⟨⟨⟨.par, par_ne_turn 1 h1⟩, ⟨.turn 2 h2, fun e => by
      have e' := Letter.turn.inj e
      omega⟩, fun e => par_ne_turn 2 h2 (congrArg Subtype.val e)⟩⟩
  exact exists_evenHom (L := letters) (o := .turn 1 h1) rfl outerPoint_not_mem R hR

/-- The products of an even number of small letters. -/
def innerGroup (n : ℕ) : Subgroup surfaceGroup where
  carrier := {γ | ∃ l h, (∀ i ∈ l, i.Small n) ∧ evenElt l h = γ}
  one_mem' := ⟨[], ⟨0, rfl⟩, fun i hi => absurd hi List.not_mem_nil, Subtype.ext rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, h, hl, rfl⟩ ⟨l', h', hl', rfl⟩
    refine ⟨l ++ l', by rw [List.length_append]; exact h.add h', fun i hi => ?_, ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · exact hl i hi
      · exact hl' i hi
    · exact Subtype.ext (wordProd_append letters l l')
  inv_mem' := by
    rintro _ ⟨l, h, hl, rfl⟩
    have key : ∀ l : List Letter, (∀ i ∈ l, i.Small n) → ∃ l' : List Letter,
        l'.length = l.length ∧ (∀ i ∈ l', i.Small n) ∧
          wordProd letters l' = (wordProd letters l)⁻¹ := by
      intro l
      induction l with
      | nil => exact fun h => ⟨[], rfl, h, by rw [wordProd_nil, inv_one]⟩
      | cons i l ih =>
        intro h
        obtain ⟨l', h1, h2, h3⟩ := ih fun j hj => h j (List.mem_cons_of_mem i hj)
        refine ⟨l' ++ [i.inv], ?_, fun j hj => ?_, ?_⟩
        · rw [List.length_append, h1, List.length_singleton, List.length_cons]
        · rcases List.mem_append.1 hj with hj | hj
          · exact h2 j hj
          · rw [List.mem_singleton.1 hj]
            exact small_inv (h i List.mem_cons_self)
        · rw [wordProd_append, h3, wordProd_cons, wordProd_nil, mul_one, wordProd_cons,
            mul_inv_rev]
          exact congrArg _ (letters.g_inv i)
    obtain ⟨l', h1, h2, h3⟩ := key l hl
    exact ⟨l', by rw [h1]; exact h, h2, Subtype.ext h3⟩

theorem evenElt_mem {n : ℕ} {l : List Letter} {h : Even l.length} (hl : ∀ i ∈ l, i.Small n) :
    evenElt l h ∈ innerGroup n := ⟨l, h, hl, rfl⟩

theorem small_mono {n m : ℕ} (h : n ≤ m) {i : Letter} (hi : i.Small n) : i.Small m := by
  cases i with
  | turn j hj =>
    obtain ⟨a, b⟩ := hi
    exact ⟨by omega, by omega⟩
  | par => exact True.intro
  | parInv => exact True.intro

theorem innerGroup_mono {n m : ℕ} (h : n ≤ m) : innerGroup n ≤ innerGroup m := by
  rintro _ ⟨l, hl, h1, rfl⟩
  exact evenElt_mem fun i hi => small_mono h (h1 i hi)

/-! ### The axis and the odd element `axisElt n` -/

/-- Every letter of the axis is small. -/
theorem small_along {n : ℕ} (k : ℤ) : (along n k).Small n := by
  have h0 := Int.emod_nonneg k (period_pos n).ne'
  have h1 := Int.emod_lt_of_pos k (period_pos n)
  unfold along lett
  split_ifs
  · exact True.intro
  · exact ⟨by linarith, by linarith⟩

theorem exists_list_axisElt (n : ℕ) : ∃ l : List Letter, l.length = 2 * n + 1 ∧
    (∀ i ∈ l, i.Small n) ∧ wordProd letters l = axisElt n := by
  have key : ∀ k : ℕ, ∃ l : List Letter, l.length = k ∧ (∀ i ∈ l, i.Small n) ∧
      wordProd letters l = prods n k := by
    intro k
    induction k with
    | zero =>
      refine ⟨[], rfl, fun i hi => absurd hi List.not_mem_nil, ?_⟩
      rw [Nat.cast_zero]
      exact (intProd_zero _).symm
    | succ k ih =>
      obtain ⟨l, h1, h2, h3⟩ := ih
      have h : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
      refine ⟨l ++ [along n k], ?_, fun j hj => ?_, ?_⟩
      · rw [List.length_append, h1, List.length_singleton]
      · rcases List.mem_append.1 hj with hj | hj
        · exact h2 j hj
        · rw [List.mem_singleton.1 hj]
          exact small_along _
      · rw [wordProd_append, h3, wordProd_cons, wordProd_nil, mul_one, Nat.cast_succ, h]
        rfl
  obtain ⟨l, h1, h2, h3⟩ := key (2 * n + 1)
  refine ⟨l, h1, h2, h3.trans ?_⟩
  have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by omega
  rw [e]
  rfl

theorem circleGen_mem_innerGroup (n : ℕ) : circleGen n ∈ innerGroup n := by
  obtain ⟨l, h1, h2, h3⟩ := exists_list_axisElt n
  refine ⟨l ++ l, ⟨l.length, by rw [List.length_append]⟩, fun i hi => ?_, ?_⟩
  · rcases List.mem_append.1 hi with hi | hi <;> exact h2 i hi
  · apply Subtype.ext
    change wordProd letters (l ++ l) = axisElt n * axisElt n
    rw [wordProd_append, h3]

/-- The element `axisElt n` keeps the sides of the axis. -/
theorem axisSide_axisElt {n : ℕ} (hn : 1 ≤ n) (z : Plane) :
    axisSide n (axisElt n z) < 0 ↔ axisSide n z < 0 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p0 : 0 < 4 * n + 4 - shift n := by linarith
  have h1 : (4 * n + 4 - shift n) / shift n * (shift n / (4 * n + 4 - shift n)) = 1 := by
    rw [div_mul_div_comm, mul_comm (shift n), div_self (mul_pos p0 q0).ne']
  have h2 := (axisElt_moves hn).mixed z
  rw [h1, mul_one] at h2
  have r : 0 < z.1.2 / (axisElt n z).1.2 := div_pos z.2 (axisElt n z).2
  unfold axisSide
  constructor
  · intro h
    rw [← h2]
    exact mul_neg_of_neg_of_pos h r
  · intro h
    rw [← h2] at h
    by_contra h3
    exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 h3) r.le))

/-- **The inner group, by sides.** -/
theorem mem_innerGroup_iff {n : ℕ} (hn : 1 ≤ n) {γ : surfaceGroup} : γ ∈ innerGroup n ↔
    ∀ g : surfaceGroup, axisSide n (g • mid 0) < 0 ↔ axisSide n (g • γ • mid 0) < 0 := by
  constructor
  · rintro ⟨l, h, hl, rfl⟩ g
    exact small_same hn l hl g.1 (evenGroup_le (L := letters) g.2)
  · intro h
    have h1 : SameSide n (mid 0) (γ.1 (mid 0)) := by
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_word_of_mem_closure hδ
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr] at hm
        exact h ⟨δ, r, hm⟩
      · -- an odd element: compose with `axisElt n`
        have h2 : Word letters (r + n + 1 + (r + n + 1)) (axisElt n * δ) := by
          have h3 := (axisElt_word n).mul hm
          rwa [hr, show 2 * n + 1 + (2 * r + 1) = r + n + 1 + (r + n + 1) by omega] at h3
        have h4 := h ⟨axisElt n * δ, _, h2⟩
        change axisSide n (axisElt n (δ (mid 0))) < 0 ↔
          axisSide n (axisElt n (δ (γ.1 (mid 0)))) < 0 at h4
        rwa [axisSide_axisElt hn, axisSide_axisElt hn] at h4
    obtain ⟨l, hl, e⟩ := small_of_same hn (evenGroup_le (L := letters) γ.2) h1
    have hl2 : Even l.length := by
      by_contra ho
      refine (word_wordProd (L := letters) l).not_mem_evenGroup outerPoint_not_mem ho ?_
      rw [e]
      exact γ.2
    exact ⟨l, hl2, hl, Subtype.ext e⟩

/-! ### Generators and the retraction -/

theorem finite_small (n : ℕ) : {i : Letter | i.Small n}.Finite := by
  have h : {i : Letter | i.Small n} ⊆
      ({Letter.par, Letter.parInv} : Set Letter) ∪ lett '' Icc (-(n : ℤ)) n := by
    intro i hi
    cases i with
    | turn j hj => exact Or.inr ⟨j, hi, lett_of_ne hj⟩
    | par => exact Or.inl (Or.inl rfl)
    | parInv => exact Or.inl (Or.inr rfl)
  exact ((toFinite _).union ((finite_Icc _ _).image _)).subset h

theorem fg_innerGroup (n : ℕ) : ∃ T : Set surfaceGroup, T.Finite ∧
    innerGroup n = Subgroup.closure T := by
  have he : ∀ i j : Letter, Even [i, j].length := fun _ _ => ⟨1, rfl⟩
  refine ⟨image2 (fun i j => evenElt [i, j] (he i j)) {i | i.Small n} {i | i.Small n},
    (finite_small n).image2 _ (finite_small n), le_antisymm ?_ ?_⟩
  · rintro _ ⟨l, h, hl, rfl⟩
    have key : ∀ l : List Letter, ∀ h : Even l.length, (∀ i ∈ l, i.Small n) → evenElt l h ∈
        Subgroup.closure (image2 (fun i j => evenElt [i, j] (he i j)) {i | i.Small n}
          {i | i.Small n}) := by
      intro l h
      refine even_list_induction (p := fun l => ∀ h : Even l.length, (∀ i ∈ l, i.Small n) →
        evenElt l h ∈ Subgroup.closure (image2 (fun i j => evenElt [i, j] (he i j))
          {i | i.Small n} {i | i.Small n})) ?_ ?_ l h h
      · intro h _
        have e : evenElt [] h = 1 := Subtype.ext rfl
        rw [e]
        exact Subgroup.one_mem _
      · intro i j l hl ih h hs
        have h1 : evenElt (i :: j :: l) h = evenElt [i, j] (he i j) * evenElt l hl :=
          Subtype.ext (wordProd_append letters [i, j] l)
        rw [h1]
        refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, hs i List.mem_cons_self, j,
          hs j (List.mem_cons_of_mem i List.mem_cons_self), rfl⟩) (ih hl fun m hm => ?_)
        exact hs m (List.mem_cons_of_mem i (List.mem_cons_of_mem j hm))
    exact key l h hl
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, j, hj, rfl⟩
    refine evenElt_mem fun m hm => ?_
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hi
    · rw [List.mem_singleton.1 hm]
      exact hj

open Classical in
/-- **The retraction**: the letters that are not small go to the letter `n`. -/
theorem exists_retraction {n : ℕ} (hn : 1 ≤ n) : ∃ ρ : surfaceGroup →* surfaceGroup,
    (∀ γ, ρ γ ∈ innerGroup n) ∧ ∀ γ ∈ innerGroup n, ρ γ = γ := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  let r : Letter → Letter := fun i => if i.Small n then i else .turn n hn0
  have r1 : ∀ i, i.Small n → r i = i := fun i h => ite_eq_left h
  have r2 : ∀ i, (r i).Small n := by
    intro i
    by_cases h : i.Small n
    · rw [r1 i h]
      exact h
    · have e : r i = .turn n hn0 := ite_eq_right h
      rw [e]
      exact ⟨by omega, le_rfl⟩
  have hR : ∀ i : Letter, letterMap (r i.inv) = (letterMap (r i))⁻¹ := by
    intro i
    by_cases h : i.Small n
    · rw [r1 i h, r1 _ (small_inv h)]
      exact letters.g_inv i
    · have h' : ¬ i.inv.Small n := fun h1 => h (by
        have h2 := small_inv h1
        have e : i.inv.inv = i := letters.inv_inv i
        rwa [e] at h2)
      have e1 : r i = .turn n hn0 := ite_eq_right h
      have e2 : r i.inv = .turn n hn0 := ite_eq_right h'
      rw [e1, e2]
      exact letters.g_inv (.turn n hn0)
  obtain ⟨η, hη⟩ := exists_surfaceHom (fun i => letterMap (r i)) hR
  have hη' : ∀ l h, η (evenElt l h) = wordProd letters (l.map r) := by
    intro l h
    rw [hη]
    unfold wordProd
    rw [List.map_map]
    rfl
  have hm : ∀ γ, η γ ∈ surfaceGroup := by
    intro γ
    obtain ⟨l, h, rfl⟩ := exists_evenElt γ
    rw [hη']
    exact wordProd_mem (by rw [List.length_map]; exact h)
  refine ⟨η.codRestrict surfaceGroup hm, fun γ => ?_, ?_⟩
  · obtain ⟨l, h, rfl⟩ := exists_evenElt γ
    refine ⟨l.map r, by rw [List.length_map]; exact h, fun i hi => ?_, Subtype.ext (hη' l h).symm⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact r2 j
  · rintro _ ⟨l, h, hl, rfl⟩
    apply Subtype.ext
    change η (evenElt l h) = wordProd letters l
    rw [hη', List.map_congr_left (fun i hi => r1 i (hl i hi)), List.map_id']

/-! ### Every element is inside some circle -/

theorem exists_mem_innerGroup (γ : surfaceGroup) : ∃ n, γ ∈ innerGroup n := by
  obtain ⟨l, h, rfl⟩ := exists_evenElt γ
  have key : ∀ l : List Letter, ∃ n, ∀ i ∈ l, i.Small n := by
    intro l
    induction l with
    | nil => exact ⟨0, fun i hi => absurd hi List.not_mem_nil⟩
    | cons i l ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ : ∃ m, i.Small m := by
        cases i with
        | turn j hj => exact ⟨j.natAbs, by omega, by omega⟩
        | par => exact ⟨0, trivial⟩
        | parInv => exact ⟨0, trivial⟩
      refine ⟨max n m, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact small_mono (le_max_right _ _) hm
      · exact small_mono (le_max_left _ _) (hn j hj)
  obtain ⟨n, hn⟩ := key l
  exact ⟨n, evenElt_mem hn⟩

theorem exists_le_innerGroup {T : Set surfaceGroup} (hT : T.Finite) :
    ∃ n, Subgroup.closure T ≤ innerGroup n := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, by rw [Subgroup.closure_empty]; exact bot_le⟩
  | @insert a T _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := exists_mem_innerGroup a
    refine ⟨max n m, (Subgroup.closure_le _).2 ?_⟩
    rintro x (rfl | hx)
    · exact innerGroup_mono (le_max_right _ _) hm
    · exact innerGroup_mono (le_max_left _ _) (hn (Subgroup.subset_closure hx))

/-! ### The bridges -/

/-- The product of the letters `m` and `m + 1`, for `1 ≤ m`. -/
noncomputable def bridge (m : ℕ) (hm : 1 ≤ m) : surfaceGroup :=
  evenElt [.turn m (by omega), .turn (m + 1) (by omega)] (even_pair _ _)

open Classical in
/-- A homomorphism that kills the inner group and keeps the bridge. -/
theorem exists_hom_bridge {n m : ℕ} (hm : 1 ≤ m) (h : n < m) :
    ∃ η : surfaceGroup →* (Plane ≃ₜ Plane), (∀ γ ∈ innerGroup n, η γ = 1) ∧
      η (bridge m hm) = (bridge m hm).1 := by
  let R : Letter → (Plane ≃ₜ Plane) := fun i => if i.Small n then 1 else letterMap i
  have r1 : ∀ i, i.Small n → R i = 1 := fun i h => ite_eq_left h
  have hR : ∀ i : Letter, R i.inv = (R i)⁻¹ := by
    intro i
    by_cases h : i.Small n
    · rw [r1 i h, r1 _ (small_inv h), inv_one]
    · have h' : ¬ i.inv.Small n := fun h1 => h (by
        have h2 := small_inv h1
        have e : i.inv.inv = i := letters.inv_inv i
        rwa [e] at h2)
      have e1 : R i = letterMap i := ite_eq_right h
      have e2 : R i.inv = letterMap i.inv := ite_eq_right h'
      rw [e1, e2]
      exact letters.g_inv i
  obtain ⟨η, hη⟩ := exists_surfaceHom R hR
  refine ⟨η, ?_, ?_⟩
  · rintro _ ⟨l, hl, hs, rfl⟩
    rw [hη]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact r1 i (hs i hi)
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hm1 : (m : ℤ) + 1 ≠ 0 := by omega
  have s1 : ¬ (Letter.turn m hm0).Small n := fun h3 => by
    have h4 : -(n : ℤ) ≤ m ∧ (m : ℤ) ≤ n := h3
    omega
  have s2 : ¬ (Letter.turn (m + 1) hm1).Small n := fun h3 => by
    have h4 : -(n : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ n := h3
    omega
  have e1 : R (.turn m hm0) = letterMap (.turn m hm0) := ite_eq_right s1
  have e2 : R (.turn (m + 1) hm1) = letterMap (.turn (m + 1) hm1) := ite_eq_right s2
  have e3 : (bridge m hm).1 = letterMap (.turn m hm0) * letterMap (.turn (m + 1) hm1) := by
    change letterMap (.turn m hm0) * (letterMap (.turn (m + 1) hm1) * 1) = _
    rw [mul_one]
  rw [e3]
  unfold bridge
  rw [hη, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, e1, e2]

/-- No conjugate of a bridge outside the circle is in the inner group. -/
theorem bridge_conj_not_mem {n m : ℕ} (hm : 1 ≤ m) (h : n < m) (g : surfaceGroup) :
    g * bridge m hm * g⁻¹ ∉ innerGroup n := by
  intro hg
  obtain ⟨η, h1, h2⟩ := exists_hom_bridge hm h
  have h3 := h1 _ hg
  rw [map_mul, map_mul, map_inv] at h3
  have h4 := conj_eq_one_iff.1 h3
  rw [h2] at h4
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hm1 : (m : ℤ) + 1 ≠ 0 := by omega
  have h5 : RedLen letters (.turn m hm0) 2
      (letterMap (.turn m hm0) * letterMap (.turn (m + 1) hm1)) :=
    RedLen.cons _ _ _ _ (RedLen.one _) fun e => by
      have e1 : Letter.turn ((m : ℤ) + 1) hm1 = .turn m hm0 := e
      have e' := Letter.turn.inj e1
      omega
  have e3 : (bridge m hm).1 = letterMap (.turn m hm0) * letterMap (.turn (m + 1) hm1) := by
    change letterMap (.turn m hm0) * (letterMap (.turn (m + 1) hm1) * 1) = _
    rw [mul_one]
  have h6 := h5.smul_mem outerPoint_not_mem
  rw [← e3, h4, one_smul] at h6
  exact outerPoint_not_mem _ h6

/-! ### The loop around the point -/

/-- The loop around the point `p`: the square of the parabolic letter. -/
noncomputable def loop : surfaceGroup := evenElt [.par, .par] (even_pair _ _)

theorem loop_mem_innerGroup (n : ℕ) : loop ∈ innerGroup n := by
  refine evenElt_mem fun i hi => ?_
  rcases List.mem_cons.1 hi with rfl | hi
  · exact True.intro
  · rw [List.mem_singleton.1 hi]
    exact True.intro

theorem isMob_loop : IsMob loop.1 1 0 (-8) 1 := by
  have h := isMob_mob (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num)
  have h1 : IsMob (parabolic * parabolic) 1 0 (-8) 1 :=
    (h.comp h).congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : loop.1 = parabolic * parabolic := by
    change letterMap .par * (letterMap .par * 1) = parabolic * parabolic
    rw [mul_one]
    rfl
  rw [e]
  exact h1

theorem isMob_loop_inv : IsMob loop.1⁻¹ 1 0 8 1 := by
  have h := isMob_inv (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num)
  have h1 : IsMob (parabolic⁻¹ * parabolic⁻¹) 1 0 8 1 :=
    (h.comp h).congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : loop.1⁻¹ = parabolic⁻¹ * parabolic⁻¹ := by
    change (letterMap .par * (letterMap .par * 1))⁻¹ = parabolic⁻¹ * parabolic⁻¹
    rw [mul_one, mul_inv_rev]
    rfl
  rw [e]
  exact h1

theorem isMob_loop_zpow (i : ℤ) : IsMob (loop.1 ^ i) 1 0 (-8 * i) 1 := by
  induction i using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact isMob_one.congr rfl rfl (by norm_num) rfl
  | succ i ih =>
    rw [zpow_add_one]
    exact (ih.comp isMob_loop).congr (by ring) (by ring) (by push_cast; ring) (by ring)
  | pred i ih =>
    rw [zpow_sub_one]
    exact (ih.comp isMob_loop_inv).congr (by ring) (by ring) (by push_cast; ring) (by ring)

/-- The loop has infinite order. -/
theorem loop_zpow_eq_one {i : ℤ} (h : loop ^ i = 1) : i = 0 := by
  have h1 := (isMob_loop_zpow i).im outerPoint
  have e : loop.1 ^ i = 1 := congrArg Subtype.val h
  rw [e] at h1
  change (1 : ℝ) * ((-8 * i * 0 + 1) ^ 2 + (-8 * i * 1) ^ 2) = 1 at h1
  have h2 : (i : ℝ) ^ 2 = 0 := by linear_combination (1 / 64 : ℝ) * h1
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 h2

/-- The reflection of the integers at `a / 2`. -/
def refl (a : ℤ) : Equiv.Perm ℤ where
  toFun x := a - x
  invFun x := a - x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x

/-- The images of the letters: `-1` and `1` are reflections, the others are trivial. -/
def reflLetter : Letter → Equiv.Perm ℤ
  | .turn j _ => if j = -1 then refl 0 else if j = 1 then refl 1 else 1
  | .par => 1
  | .parInv => 1

theorem reflLetter_inv (i : Letter) : reflLetter i.inv = (reflLetter i)⁻¹ := by
  cases i with
  | turn j h =>
    change (if j = -1 then refl 0 else if j = 1 then refl 1 else 1) =
      (if j = -1 then refl 0 else if j = 1 then refl 1 else 1 : Equiv.Perm ℤ)⁻¹
    split_ifs
    · rfl
    · rfl
    · exact inv_one.symm
  | par => exact inv_one.symm
  | parInv => exact inv_one.symm

/-- The product of the images of the letters along the axis. -/
theorem refl_prods {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : (k : ℤ) ≤ 2 * n + 1) :
    intProd (fun k => reflLetter (along n k)) k =
      if (k : ℤ) ≤ n - 1 then 1 else if (k : ℤ) ≤ n + 1 then refl 0 else refl 0 * refl 1 := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, ite_eq_left (by omega)]
    exact intProd_zero _
  | succ k ih =>
    have hk' : (k : ℤ) ≤ 2 * n := by omega
    have e : (k : ℤ) % (2 * n + 1) = k := Int.emod_eq_of_lt (by omega) (by omega)
    have e1 : along n k = lett (k - n) := by
      unfold along
      rw [e]
    rw [Nat.cast_succ, intProd_succ, ih (by omega), e1]
    by_cases h0 : (k : ℤ) - n = 0
    · rw [lett_of_eq h0, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      exact mul_one _
    · rw [lett_of_ne h0]
      change _ * (if (k : ℤ) - n = -1 then refl 0 else if (k : ℤ) - n = 1 then refl 1 else 1) = _
      by_cases h1 : (k : ℤ) - n = -1
      · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), one_mul]
      · rw [ite_eq_right h1]
        by_cases h2 : (k : ℤ) - n = 1
        · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega),
            ite_eq_right (by omega)]
        · rw [ite_eq_right h2, mul_one]
          rcases lt_or_gt_of_ne h0 with h3 | h3
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]

theorem zpow_translation (t x : ℤ) : ((refl 0 * refl 1) ^ t) x = x - t := by
  have h1 : ∀ x, (refl 0 * refl 1) x = x - 1 := by
    intro x
    change 0 - (1 - x) = x - 1
    ring
  have h2 : ∀ x, (refl 0 * refl 1)⁻¹ x = x + 1 := by
    intro x
    rw [Equiv.Perm.inv_eq_iff_eq, h1]
    ring
  induction t using Int.induction_on generalizing x with
  | zero =>
    rw [zpow_zero]
    exact (sub_zero x).symm
  | succ t ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, h1, ih]
    ring
  | pred t ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, h2, ih]
    ring

/-- A homomorphism that kills the loop and is faithful on the `n`-th circle. -/
theorem exists_hom_circle {n : ℕ} (hn : 1 ≤ n) : ∃ η : surfaceGroup →* Equiv.Perm ℤ,
    η loop = 1 ∧ ∀ t : ℤ, η (circleGen n) ^ t = 1 → t = 0 := by
  obtain ⟨η, hη⟩ := exists_surfaceHom reflLetter reflLetter_inv
  refine ⟨η, ?_, fun t ht => ?_⟩
  · exact (hη [.par, .par] ⟨1, rfl⟩).trans rfl
  · have key : ∀ k : ℕ, ∃ l : List Letter, l.length = k ∧ wordProd letters l = prods n k ∧
        (l.map reflLetter).prod = intProd (fun k => reflLetter (along n k)) k := by
      intro k
      induction k with
      | zero =>
        refine ⟨[], rfl, ?_, ?_⟩
        · rw [Nat.cast_zero]
          exact (intProd_zero _).symm
        · rw [Nat.cast_zero]
          exact (intProd_zero _).symm
      | succ k ih =>
        obtain ⟨l, h1, h2, h3⟩ := ih
        have h : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
        refine ⟨l ++ [along n k], ?_, ?_, ?_⟩
        · rw [List.length_append, h1, List.length_singleton]
        · rw [wordProd_append, h2, wordProd_cons, wordProd_nil, mul_one, Nat.cast_succ, h]
          rfl
        · rw [List.map_append, List.prod_append, h3, List.map_singleton, List.prod_singleton,
            Nat.cast_succ, intProd_succ]
    obtain ⟨l, h1, h2, h3⟩ := key (2 * n + 1)
    have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by omega
    rw [refl_prods hn _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h3
    have he : Even (l ++ l).length := ⟨l.length, by rw [List.length_append]⟩
    have h4 : circleGen n = evenElt (l ++ l) he := by
      apply Subtype.ext
      change axisElt n * axisElt n = wordProd letters (l ++ l)
      rw [wordProd_append, h2, e]
      rfl
    have h5 : η (circleGen n) = (refl 0 * refl 1) ^ (2 : ℤ) := by
      rw [h4, hη, List.map_append, List.prod_append, h3, zpow_two]
    rw [h5, ← zpow_mul] at ht
    have h6 := zpow_translation (2 * t) 0
    rw [ht] at h6
    change (0 : ℤ) = 0 - 2 * t at h6
    omega

/-- A power of the circle that is conjugate to a power of the loop is trivial. -/
theorem zpow_eq_zero_of_conj {n : ℕ} (hn : 1 ≤ n) {g : surfaceGroup} {s t : ℤ}
    (h : circleGen n ^ t = g * loop ^ s * g⁻¹) : t = 0 := by
  obtain ⟨η, h1, h2⟩ := exists_hom_circle hn
  apply h2 t
  rw [← map_zpow, h, map_mul, map_mul, map_zpow, h1, one_zpow, mul_one, map_inv, mul_inv_cancel]

end LochNessFiniteQuotients.PingPong

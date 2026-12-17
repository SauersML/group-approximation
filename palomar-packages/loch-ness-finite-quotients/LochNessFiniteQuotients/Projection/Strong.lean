/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Strong projection systems

This file is about abstract groups.

* `ProjSystem`: distance functions `d w` on a set `W` with an action of `G`, with the strong
  projection axioms of Bestvina, Bromberg, Fujiwara and Sisto (arXiv:1711.08722, section 4). Think
  of `W` as a set of curves on a surface, and of `d w x y` as the number of times that one has to
  twist about `w` on the way from `x` to `y`.
* `arrow_or_arrow`: the elements that are far out between `x` and `y` are linearly ordered.
* `chain_value`, `chain_other`: distances along a chain `c 0, c 1, ...` in which each element is far
  out between its neighbours.
* `bddFilter`: the filter for the limit. For finite sets `L n` of growing size it consists of the
  sets that miss a bounded number of elements of every `L n`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.Twist

/-- Distance functions with the strong projection axioms. `d w x y` has a meaning only for
`x ≠ w` and `y ≠ w`. -/
structure ProjSystem (G W : Type*) [Group G] [MulAction G W] where
  /-- the distance of the projections of two elements to a third one -/
  d : W → W → W → ℕ
  /-- the threshold -/
  t : ℕ
  symm : ∀ w x y, d w x y = d w y x
  tri : ∀ w x y z, x ≠ w → y ≠ w → z ≠ w → d w x z ≤ d w x y + d w y z
  self_le : ∀ w x, x ≠ w → d w x x ≤ t
  strong : ∀ w x z, w ≠ x → w ≠ z → x ≠ z → t < d w x z → ∀ y, y ≠ z → d z x y = d z w y
  fin : ∀ x z, {w | w ≠ x ∧ w ≠ z ∧ t < d w x z}.Finite
  equiv : ∀ (g : G) (w x z : W), d (g • w) (g • x) (g • z) = d w x z

namespace ProjSystem

variable {G W : Type*} [Group G] [MulAction G W] (P : ProjSystem G W)

/-- `x` and `y` have the same projection to `w`. -/
def Same (w x y : W) : Prop := ∀ v, v ≠ w → P.d w x v = P.d w y v

/-- On the way from `x` to `y` one meets `w` before `w'`. -/
def Arrow (x y w w' : W) : Prop :=
  (∀ v, v ≠ w' → P.d w' x v = P.d w' w v) ∧ (∀ v, v ≠ w → P.d w w' v = P.d w y v)

theorem Same.symm {P : ProjSystem G W} {w x y : W} (h : P.Same w x y) : P.Same w y x :=
  fun v hv => (h v hv).symm

theorem arrow_or_arrow {x y w w' : W} (hwx : w ≠ x) (hwy : w ≠ y) (hwx' : w' ≠ x) (hwy' : w' ≠ y)
    (hne : w ≠ w') (h : 2 * P.t < P.d w x y) (h' : 2 * P.t < P.d w' x y) :
    P.Arrow x y w w' ∨ P.Arrow x y w' w := by
  have key := P.tri w x w' y hwx.symm hne.symm hwy.symm
  by_cases hc : P.t < P.d w x w'
  · left
    have h1 : ∀ v, v ≠ w' → P.d w' x v = P.d w' w v := P.strong w x w' hwx hne hwx'.symm hc
    have h2 : P.t < P.d w' y w := by
      rw [P.symm w' y w, ← h1 y hwy'.symm]
      omega
    exact ⟨h1, fun v hv => (P.strong w' y w hwy' hne.symm hwy.symm h2 v hv).symm⟩
  · right
    have h0 : P.t < P.d w y w' := by
      rw [P.symm w y w']
      omega
    have h1 : ∀ v, v ≠ w' → P.d w' y v = P.d w' w v := P.strong w y w' hwy hne hwy'.symm h0
    have h2 : P.t < P.d w' x w := by
      rw [P.symm w' x w, ← h1 x hwx'.symm, P.symm w' y x]
      omega
    exact ⟨fun v hv => P.strong w' x w hwx' hne.symm hwx.symm h2 v hv,
      fun v hv => (h1 v hv).symm⟩

/-- The projections of `x`, `y`, `z` to `w` are pairwise different. -/
def Bad (x y z w : W) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ ¬ P.Same w x y ∧ ¬ P.Same w y z ∧ ¬ P.Same w x z

theorem no_out_or_no_in {x y z w : W} (hw : P.Bad x y z w) (hl : 2 * P.t < P.d w x y) :
    (∀ w', P.Bad x y z w' → w ≠ w' → ¬ P.Arrow x y w w') ∨
      (∀ w', P.Bad x y z w' → w ≠ w' → ¬ P.Arrow x y w' w) := by
  obtain ⟨wx, wy, wz, -, -, -⟩ := hw
  have key := P.tri w x z y wx.symm wz.symm wy.symm
  by_cases hc : P.t < P.d w z y
  · left
    intro w' hw' hne ha
    obtain ⟨-, -, wz', -, -, n3⟩ := hw'
    have e : P.t < P.d w z w' := by
      rw [P.symm w z w', ha.2 z wz.symm, P.symm w y z]
      exact hc
    apply n3
    intro v hv
    rw [ha.1 v hv]
    exact (P.strong w z w' wz hne wz'.symm e v hv).symm
  · right
    intro w' hw' hne ha
    obtain ⟨-, -, wz', -, n2, -⟩ := hw'
    have e : P.t < P.d w z w' := by
      rw [P.symm w z w', ← ha.1 z wz.symm]
      omega
    apply n2
    intro v hv
    rw [← ha.2 v hv]
    exact (P.strong w z w' wz hne wz'.symm e v hv).symm

/-- The bad elements that lie on the way from `x` to `y`. -/
def side (x y z : W) : Set W := {w | P.Bad x y z w ∧ 2 * P.t < P.d w x y}

theorem side_finite (x y z : W) : (P.side x y z).Finite := by
  refine (P.fin x y).subset ?_
  rintro w ⟨hb, hl⟩
  exact ⟨hb.1, hb.2.1, by omega⟩

theorem ncard_side_le (x y z : W) : (P.side x y z).ncard ≤ 2 := by
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (P.side_finite x y z)).1 (not_le.1 hc)
  obtain ⟨ba, la⟩ := ha
  obtain ⟨bb, lb⟩ := hb
  obtain ⟨bc, lc⟩ := hc'
  have o1 := P.no_out_or_no_in ba la
  have o2 := P.no_out_or_no_in bb lb
  have o3 := P.no_out_or_no_in bc lc
  have t1 : (¬ P.Arrow x y a b ∧ ¬ P.Arrow x y a c) ∨ (¬ P.Arrow x y b a ∧ ¬ P.Arrow x y c a) :=
    o1.imp (fun o => ⟨o b bb hab, o c bc hac⟩) (fun o => ⟨o b bb hab, o c bc hac⟩)
  have t2 : (¬ P.Arrow x y b a ∧ ¬ P.Arrow x y b c) ∨ (¬ P.Arrow x y a b ∧ ¬ P.Arrow x y c b) :=
    o2.imp (fun o => ⟨o a ba hab.symm, o c bc hbc⟩) (fun o => ⟨o a ba hab.symm, o c bc hbc⟩)
  have t3 : (¬ P.Arrow x y c a ∧ ¬ P.Arrow x y c b) ∨ (¬ P.Arrow x y a c ∧ ¬ P.Arrow x y b c) :=
    o3.imp (fun o => ⟨o a ba hac.symm, o b bb hbc.symm⟩)
      (fun o => ⟨o a ba hac.symm, o b bb hbc.symm⟩)
  have a12 := P.arrow_or_arrow ba.1 ba.2.1 bb.1 bb.2.1 hab la lb
  have a13 := P.arrow_or_arrow ba.1 ba.2.1 bc.1 bc.2.1 hac la lc
  have a23 := P.arrow_or_arrow bb.1 bb.2.1 bc.1 bc.2.1 hbc lb lc
  tauto

/-! ### Chains -/

section Chain

variable {P}
variable {X : ℕ → W} {k R : ℕ}

theorem chain_left (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) :
    ∀ m i, i + m ≤ k → X i ≠ X (i + m + 1) ∧ P.Same (X (i + m + 1)) (X i) (X (i + m)) := by
  intro m
  induction m with
  | zero => exact fun i hi => ⟨hadj i hi, fun _ _ => rfl⟩
  | succ m ih =>
    intro i hi
    obtain ⟨n1, s1⟩ := ih i (by omega)
    have a1 : X (i + m + 1) ≠ X (i + m + 2) := hadj (i + m + 1) (by omega)
    have b1 := hbig (i + m) (by omega)
    have e1 : P.d (X (i + m + 1)) (X i) (X (i + m + 2)) =
        P.d (X (i + m + 1)) (X (i + m)) (X (i + m + 2)) := s1 _ a1.symm
    have n2 : X i ≠ X (i + m + 2) := by
      intro he
      have := P.self_le (X (i + m + 1)) (X (i + m + 2)) a1.symm
      rw [he] at e1
      omega
    have b2 : P.t < P.d (X (i + m + 1)) (X i) (X (i + m + 2)) := by omega
    exact ⟨n2, P.strong _ _ _ n1.symm a1 n2 b2⟩

theorem chain_right (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) :
    ∀ m i j, j = i + m + 1 → j ≤ k + 1 → X i ≠ X j ∧ P.Same (X i) (X j) (X (i + 1)) := by
  intro m
  induction m with
  | zero =>
    rintro i j rfl hj
    exact ⟨hadj i (by omega), fun _ _ => rfl⟩
  | succ m ih =>
    intro i j hij hj
    obtain ⟨n1, s1⟩ := ih (i + 1) j (by omega) hj
    have a1 : X i ≠ X (i + 1) := hadj i (by omega)
    have b1 := hbig i (by omega)
    have e1 : P.d (X (i + 1)) (X j) (X i) = P.d (X (i + 1)) (X (i + 2)) (X i) := s1 _ a1
    rw [P.symm (X (i + 1)) (X (i + 2)) (X i)] at e1
    have n2 : X j ≠ X i := by
      intro he
      have := P.self_le (X (i + 1)) (X i) a1
      rw [he] at e1
      omega
    exact ⟨n2.symm, P.strong _ _ _ n1 a1.symm n2 (by omega)⟩

theorem chain_value (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) {j : ℕ} (hj : j < k) :
    X (j + 1) ≠ X 0 ∧ X (j + 1) ≠ X (k + 1) ∧
      P.d (X (j + 1)) (X 0) (X (k + 1)) = P.d (X (j + 1)) (X j) (X (j + 2)) := by
  obtain ⟨n1, s1⟩ := chain_left hR hadj hbig j 0 (by omega)
  obtain ⟨n2, s2⟩ := chain_right hR hadj hbig (k - j - 1) (j + 1) (k + 1) (by omega) le_rfl
  rw [zero_add] at n1 s1
  have a1 : X j ≠ X (j + 1) := hadj j (by omega)
  refine ⟨n1.symm, n2, ?_⟩
  rw [s1 _ n2.symm, P.symm, s2 _ a1, P.symm]

theorem chain_other (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2)))
    (hsmall : ∀ j, j ≤ k → ∀ w, w ≠ X j → w ≠ X (j + 1) → P.d w (X j) (X (j + 1)) ≤ R)
    {w : W} (hw : ∀ j, j ≤ k + 1 → w ≠ X j) : P.d w (X 0) (X (k + 1)) ≤ R := by
  by_contra hc
  have hc' : R < P.d w (X 0) (X (k + 1)) := not_le.1 hc
  have dich : ∀ j, j < k → P.Same w (X 0) (X (j + 1)) ∨ P.Same w (X (j + 1)) (X (k + 1)) := by
    intro j hj
    obtain ⟨n1, n2, e⟩ := chain_value hR hadj hbig hj
    have b := hbig j hj
    rcases P.arrow_or_arrow n1 n2 (hw 0 (by omega)) (hw (k + 1) le_rfl) (hw (j + 1) (by omega)).symm
      (by omega) (by omega) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have fin : ∀ j, j ≤ k → P.Same w (X 0) (X j) → ¬ P.Same w (X (j + 1)) (X (k + 1)) := by
    intro j hj h1 h2
    have w0 := (hw j (by omega)).symm
    have w1 := (hw (k + 1) le_rfl).symm
    have e : P.d w (X 0) (X (k + 1)) = P.d w (X j) (X (j + 1)) := by
      rw [h1 _ w1, P.symm w (X j) (X (k + 1)), ← h2 _ w0, P.symm]
    have := hsmall j hj w (hw j (by omega)) (hw (j + 1) (by omega))
    omega
  have all : ∀ j, j ≤ k → P.Same w (X 0) (X j) := by
    intro j
    induction j with
    | zero => exact fun _ _ _ => rfl
    | succ j ih =>
      intro hj
      exact (dich j (by omega)).resolve_right (fin j (by omega) (ih (by omega)))
  exact fin k le_rfl (all k le_rfl) fun _ _ => rfl

end Chain

end ProjSystem

/-! ### Infinitely many systems for one group -/

section Limit

variable {L : ℕ → Finset ℕ}

/-- The filter of all sets of pairs `(n, l)`, `l ∈ L n`, that miss a bounded number of pairs for
each `n`. -/
def bddFilter (L : ℕ → Finset ℕ) : Filter ((n : ℕ) × {l // l ∈ L n}) where
  sets := {S | ∃ C : ℕ, ∀ n,
    {i : {l // l ∈ L n} | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S}.ncard ≤ C}
  univ_sets := ⟨0, fun n => by simp⟩
  sets_of_superset := by
    rintro S S' ⟨C, hC⟩ hSS
    refine ⟨C, fun n => le_trans (Set.ncard_le_ncard
      (t := {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S}) ?_ (Set.toFinite _)) (hC n)⟩
    intro i hi h
    exact hi (hSS h)
  inter_sets := by
    rintro S S' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun n => ?_⟩
    refine le_trans (Set.ncard_le_ncard (t := {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S} ∪
      {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S'}) ?_ (Set.toFinite _)) ?_
    · intro i hi
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hi hc
    · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hC n) (hC' n))

theorem bddFilter_neBot (hL : ∀ n, n ≤ (L n).card) : (bddFilter L).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have : (∅ : Set ((n : ℕ) × {l // l ∈ L n})) ∈ bddFilter L := by rw [h]; exact Filter.mem_bot
  obtain ⟨C, hC⟩ := this
  have h1 := hC (C + 1)
  have h2 : {i : {l // l ∈ L (C + 1)} |
      (⟨C + 1, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ (∅ : Set ((n : ℕ) × {l // l ∈ L n}))} =
      Set.univ := by
    ext i
    simp
  rw [h2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have := hL (C + 1)
  omega

end Limit

end LochNessFiniteQuotients.Twist

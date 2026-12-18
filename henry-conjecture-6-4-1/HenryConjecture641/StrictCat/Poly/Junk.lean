/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Dim

/-!
# Every category lies in one where all spheres can be filled

`NUCat.exists_junk`: for each category `L` without identities there are a category `J` in which
every sphere has a filler, and an injective functor from `L` to `J`.

*Construction.* `J` is `L` with one junk arrow for each sphere, and every composite with junk in it
is junk. An arrow of `J` has a level `m`, its dimension, and for each dimension `j` and each side
`a` an entry: the end in dimension `j` on the side `a` if that is an arrow of `L`, and nothing if it
is junk. The entry is written as a set `ent j a` of arrows of `L` with at most one element. If an
entry is an arrow of `L`, then all entries in smaller dimensions are its ends. The composite in the
direction `k` has in the dimensions above `k` the composites of the entries, as sets. So it is empty
there as soon as one of the two is, and the rules follow from those of `L`.

It is used for the fact that the monomorphisms of polygraphs are the maps that are injective on
generators (M. Makkai, The word problem for computads). The definition of a category without
identities is that of S. Henry, arXiv:1711.00744, A.5.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

/-- An arrow of `L` or junk: its dimension and its ends, as far as they are arrows of `L`. -/
structure Junk (L : NUCat.{u}) where
  lev : Nat
  ent : Nat → Bool → L.carrier → Prop
  uniq : ∀ j a l l', ent j a l → ent j a l' → l = l'
  dim_ent : ∀ j a l, ent j a l → L.dim l = min j lev
  top : ∀ i j a b l, lev ≤ i → lev ≤ j → ent j a l → ent i b l
  down : ∀ i j a b l, i < j → ent j a l → ent i b (L.str.bd b i l)

namespace Junk

variable {L : NUCat.{u}}

theorem ext' {x y : Junk L} (h : x.lev = y.lev) (h' : ∀ j a l, x.ent j a l ↔ y.ent j a l) :
    x = y := by
  obtain ⟨m, E, _, _, _, _⟩ := x
  obtain ⟨m', E', _, _, _, _⟩ := y
  obtain rfl : m = m' := h
  obtain rfl : E = E' := funext fun j => funext fun a => funext fun l => propext (h' j a l)
  rfl

/-! ## Composites of sets of arrows -/

/-- `l` is a composite in the direction `k` of an arrow in `P` and an arrow in `Q`. -/
abbrev Mul (k : Nat) (P Q : L.carrier → Prop) (l : L.carrier) : Prop :=
  ∃ s t, ∃ h : L.str.tgt k s = L.str.src k t, P s ∧ Q t ∧ L.str.comp k s t h = l

theorem mul_assoc {k : Nat} (P Q R : L.carrier → Prop) (l : L.carrier) :
    Mul k P (Mul k Q R) l ↔ Mul k (Mul k P Q) R l := by
  constructor
  · rintro ⟨s, _, h₂, hs, ⟨t, r, h₁, ht, hr, rfl⟩, rfl⟩
    obtain ⟨h₃, h₄, e⟩ := L.str.assoc k s t r h₁ h₂
    exact ⟨_, r, h₄, ⟨s, t, h₃, hs, ht, rfl⟩, hr, e.symm⟩
  · rintro ⟨_, r, h₄, ⟨s, t, h₃, hs, ht, rfl⟩, hr, rfl⟩
    obtain ⟨h₁, h₂, e⟩ := L.str.assoc' k s t r h₃ h₄
    exact ⟨s, _, h₂, hs, ⟨t, r, h₁, ht, hr, rfl⟩, e.symm⟩

/-- The interchange rule for sets whose elements fit together in the direction `a`. -/
theorem mul_interchange {a b : Nat} (hb : b < a) {P Q R S : L.carrier → Prop}
    (hPQ : ∀ p q, P p → Q q → L.str.tgt a p = L.str.src a q)
    (hRS : ∀ r s, R r → S s → L.str.tgt a r = L.str.src a s) (l : L.carrier) :
    Mul b (Mul a P Q) (Mul a R S) l ↔ Mul a (Mul b P R) (Mul b Q S) l := by
  constructor
  · rintro ⟨_, _, h₃, ⟨p, q, h₁, hp, hq, rfl⟩, ⟨r, s, h₂, hr, hs, rfl⟩, rfl⟩
    obtain ⟨h₄, h₅, h₆, e⟩ := L.str.interchange p q r s h₁ h₂ h₃ hb
    exact ⟨_, _, h₆, ⟨p, r, h₄, hp, hr, rfl⟩, ⟨q, s, h₅, hq, hs, rfl⟩, e.symm⟩
  · rintro ⟨_, _, h₆, ⟨p, r, h₄, hp, hr, rfl⟩, ⟨q, s, h₅, hq, hs, rfl⟩, rfl⟩
    have h₁ := hPQ p q hp hq
    have h₂ := hRS r s hr hs
    have t₁ : L.str.tgt b q = L.str.tgt b p := (L.str.tgt_src_lt q hb).symm.trans
      ((congrArg (L.str.tgt b) h₁).symm.trans (L.str.tgt_tgt_lt p hb))
    have h₃ : L.str.tgt b (L.str.comp a p q h₁) = L.str.src b (L.str.comp a r s h₂) :=
      (InfCat.tgt_comp_le (Nat.le_of_lt hb) p q h₁).trans (t₁.trans (h₄.trans
        (InfCat.src_comp_le (Nat.le_of_lt hb) r s h₂).symm))
    obtain ⟨_, _, _, e⟩ := L.str.interchange p q r s h₁ h₂ h₃ hb
    exact ⟨_, _, h₃, ⟨p, q, h₁, hp, hq, rfl⟩, ⟨r, s, h₂, hr, hs, rfl⟩, e⟩

/-! ## Ends -/

section Ends

variable {x : Junk L} {e a : Bool} {j k : Nat} {l : L.carrier}

/-- The entries of an end: below `k` those of `x`, from `k` on the entry of `x` in dimension `k`. -/
def bdEnt (e : Bool) (k : Nat) (x : Junk L) (j : Nat) (a : Bool) (l : L.carrier) : Prop :=
  if j < k then x.ent j a l else x.ent k e l

theorem bdEnt_lt (h : j < k) : bdEnt e k x j a l ↔ x.ent j a l := Iff.of_eq (ite_eq_left h)

theorem bdEnt_ge (h : k ≤ j) : bdEnt e k x j a l ↔ x.ent k e l :=
  Iff.of_eq (ite_eq_right (Nat.not_lt.2 h))

/-- The end on the side `e` in dimension `k`. -/
def bd (e : Bool) (k : Nat) (x : Junk L) : Junk L where
  lev := min k x.lev
  ent := bdEnt e k x
  uniq j a l l' h h' := by
    rcases Nat.lt_or_ge j k with hj | hj
    · exact x.uniq j a l l' ((bdEnt_lt hj).1 h) ((bdEnt_lt hj).1 h')
    · exact x.uniq k e l l' ((bdEnt_ge hj).1 h) ((bdEnt_ge hj).1 h')
  dim_ent j a l h := by
    rcases Nat.lt_or_ge j k with hj | hj
    · have := x.dim_ent j a l ((bdEnt_lt hj).1 h)
      omega
    · have := x.dim_ent k e l ((bdEnt_ge hj).1 h)
      omega
  top i j a b l hi hj h := by
    -- the entry of `x` that `h` speaks of lies in a dimension from the level on, or in `k`
    rcases Nat.lt_or_ge j k with hj' | hj'
    · have h₁ := (bdEnt_lt hj').1 h
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact (bdEnt_lt hi').2 (x.top i j a b l (by omega) (by omega) h₁)
      · exact (bdEnt_ge hi').2 (x.top k j a e l (by omega) (by omega) h₁)
    · have h₁ := (bdEnt_ge hj').1 h
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact (bdEnt_lt hi').2 (x.top i k e b l (by omega) (by omega) h₁)
      · exact (bdEnt_ge hi').2 h₁
  down i j a b l hi h := by
    rcases Nat.lt_or_ge j k with hj | hj
    · exact (bdEnt_lt (Nat.lt_trans hi hj)).2 (x.down i j a b l hi ((bdEnt_lt hj).1 h))
    · have h₁ := (bdEnt_ge hj).1 h
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact (bdEnt_lt hi').2 (x.down i k e b l hi' h₁)
      · have h₂ := x.dim_ent k e l h₁
        rw [L.bd_of_le b (show L.dim l ≤ i by omega)]
        exact (bdEnt_ge hi').2 h₁

theorem bd_ent_lt (h : j < k) : (bd e k x).ent j a l ↔ x.ent j a l := bdEnt_lt h

theorem bd_ent_ge (h : k ≤ j) : (bd e k x).ent j a l ↔ x.ent k e l := bdEnt_ge h

theorem bd_set_lt (h : j < k) : (bd e k x).ent j a = x.ent j a :=
  funext fun _ => propext (bd_ent_lt h)

theorem bd_set_ge (h : k ≤ j) : (bd e k x).ent j a = x.ent k e :=
  funext fun _ => propext (bd_ent_ge h)

end Ends

theorem bd_bd_lt (e e' : Bool) {a b : Nat} (x : Junk L) (h : a < b) :
    bd e a (bd e' b x) = bd e a x := by
  refine ext' ?_ fun j c l => ?_
  · change min a (min b x.lev) = min a x.lev
    omega
  · rcases Nat.lt_or_ge j a with hj | hj
    · exact (bd_ent_lt hj).trans ((bd_ent_lt (Nat.lt_trans hj h)).trans (bd_ent_lt hj).symm)
    · exact (bd_ent_ge hj).trans ((bd_ent_lt h).trans (bd_ent_ge hj).symm)

theorem bd_bd_ge (e e' : Bool) {a b : Nat} (x : Junk L) (h : b ≤ a) :
    bd e a (bd e' b x) = bd e' b x := by
  refine ext' ?_ fun j c l => ?_
  · change min a (min b x.lev) = min b x.lev
    omega
  · rcases Nat.lt_or_ge j a with hj | hj
    · exact bd_ent_lt hj
    · exact (bd_ent_ge hj).trans ((bd_ent_ge h).trans (bd_ent_ge (Nat.le_trans h hj)).symm)

theorem bd_lev (e : Bool) (x : Junk L) : bd e x.lev x = x := by
  refine ext' (Nat.min_self x.lev) fun j c l => ?_
  rcases Nat.lt_or_ge j x.lev with hj | hj
  · exact bd_ent_lt hj
  · exact (bd_ent_ge hj).trans ⟨x.top j x.lev e c l hj (Nat.le_refl _),
      x.top x.lev j c e l (Nat.le_refl _) hj⟩

/-! ## Arrows that fit together -/

section Match

variable {x y : Junk L} {k : Nat} (h : bd true k x = bd false k y)

include h

theorem match_lev : min k x.lev = min k y.lev := congrArg lev h

theorem match_lt {j : Nat} (hj : j < k) (a : Bool) (l : L.carrier) :
    x.ent j a l ↔ y.ent j a l := by
  have e : (bd true k x).ent j a l ↔ (bd false k y).ent j a l := by rw [h]
  exact (bd_ent_lt hj).symm.trans (e.trans (bd_ent_lt hj))

theorem match_eq (l : L.carrier) : x.ent k true l ↔ y.ent k false l := by
  have e : (bd true k x).ent k true l ↔ (bd false k y).ent k true l := by rw [h]
  exact (bd_ent_ge (Nat.le_refl k)).symm.trans (e.trans (bd_ent_ge (Nat.le_refl k)))

/-- Below `k` it doesn't matter which of the two is asked. -/
theorem match_side {j : Nat} (hj : j < k) (a : Bool) (l : L.carrier) :
    (cond a y x).ent j a l ↔ x.ent j a l := by
  cases a
  · exact Iff.rfl
  · exact (match_lt h hj true l).symm

/-- Entries above `k` fit together in the direction `k`. -/
theorem ends_eq {j : Nat} {a : Bool} (hj : k < j) (s t : L.carrier) (hs : x.ent j a s)
    (ht : y.ent j a t) : L.str.tgt k s = L.str.src k t :=
  x.uniq k true _ _ (x.down k j a true s hj hs)
    ((match_eq h _).2 (y.down k j a false t hj ht))

end Match

/-! ## Composites -/

section Comp

variable {x y : Junk L} {k j : Nat} {a : Bool} {l : L.carrier}

/-- The entries of a composite: up to `k` the sources of `x` and the targets of `y`, above `k` the
composites of the entries. -/
def compEnt (k : Nat) (x y : Junk L) (j : Nat) (a : Bool) (l : L.carrier) : Prop :=
  if j ≤ k then (cond a y x).ent j a l else Mul k (x.ent j a) (y.ent j a) l

theorem compEnt_le (hj : j ≤ k) : compEnt k x y j a l ↔ (cond a y x).ent j a l :=
  Iff.of_eq (ite_eq_left hj)

theorem compEnt_gt (hj : k < j) : compEnt k x y j a l ↔ Mul k (x.ent j a) (y.ent j a) l :=
  Iff.of_eq (ite_eq_right (Nat.not_le.2 hj))

/-- The composite in the direction `k`. -/
def comp (k : Nat) (x y : Junk L) (h : bd true k x = bd false k y) : Junk L where
  lev := max x.lev y.lev
  ent := compEnt k x y
  uniq j a l l' h₁ h₂ := by
    rcases Nat.lt_or_ge k j with hj | hj
    · obtain ⟨s, t, _, hs, ht, rfl⟩ := (compEnt_gt hj).1 h₁
      obtain ⟨s', t', _, hs', ht', rfl⟩ := (compEnt_gt hj).1 h₂
      obtain rfl := x.uniq j a s s' hs hs'
      obtain rfl := y.uniq j a t t' ht ht'
      rfl
    · exact (cond a y x).uniq j a l l' ((compEnt_le hj).1 h₁) ((compEnt_le hj).1 h₂)
  dim_ent j a l h₁ := by
    have hm := match_lev h
    rcases Nat.lt_or_ge k j with hj | hj
    · obtain ⟨s, t, h₂, hs, ht, rfl⟩ := (compEnt_gt hj).1 h₁
      have e₁ := L.dim_comp k s t h₂
      have e₂ := x.dim_ent j a s hs
      have e₃ := y.dim_ent j a t ht
      omega
    · have h₂ := (compEnt_le hj).1 h₁
      cases a
      · have e₁ := x.dim_ent j false l h₂
        omega
      · have e₁ := y.dim_ent j true l h₂
        omega
  top i j a b l hi hj h₁ := by
    have hm := match_lev h
    rcases Nat.lt_or_ge k j with hj' | hj'
    · obtain ⟨s, t, h₂, hs, ht, rfl⟩ := (compEnt_gt hj').1 h₁
      rcases Nat.lt_or_ge k i with hi' | hi'
      · exact (compEnt_gt hi').2 ⟨s, t, h₂, x.top i j a b s (by omega) (by omega) hs,
          y.top i j a b t (by omega) (by omega) ht, rfl⟩
      · -- both have dimension at most `k`, so they are equal
        have hs' := x.top k j a true s (by omega) (by omega) hs
        have ht' := y.top k j a false t (by omega) (by omega) ht
        have hst : s = t := x.uniq k true s t hs' ((match_eq h t).2 ht')
        have d := x.dim_ent k true s hs'
        have e : L.str.comp k s t h₂ = s :=
          InfCat.comp_eq_left h₂ (hst.symm.trans (L.tgt_of_le (show L.dim s ≤ k by omega)).symm)
        rw [e]
        refine (compEnt_le hi').2 ?_
        cases b
        · exact x.top i j a false s (by omega) (by omega) hs
        · rw [hst]
          exact y.top i j a true t (by omega) (by omega) ht
    · -- the arrow `l` is the entry of both in dimension `k`
      have hl : x.ent k true l ∧ y.ent k false l := by
        have h₂ := (compEnt_le hj').1 h₁
        cases a
        · have h₃ := x.top k j false true l (by omega) (by omega) h₂
          exact ⟨h₃, (match_eq h l).1 h₃⟩
        · have h₃ := y.top k j true false l (by omega) (by omega) h₂
          exact ⟨(match_eq h l).2 h₃, h₃⟩
      rcases Nat.lt_or_ge k i with hi' | hi'
      · have d := x.dim_ent k true l hl.1
        have d' : L.dim l ≤ k := by omega
        have h₂ : L.str.tgt k l = L.str.src k l := (L.tgt_of_le d').trans (L.src_of_le d').symm
        exact (compEnt_gt hi').2 ⟨l, l, h₂, x.top i k true b l (by omega) (by omega) hl.1,
          y.top i k false b l (by omega) (by omega) hl.2,
          InfCat.comp_eq_left h₂ (L.tgt_of_le d').symm⟩
      · refine (compEnt_le hi').2 ?_
        cases b
        · exact x.top i k true false l (by omega) (by omega) hl.1
        · exact y.top i k false true l (by omega) (by omega) hl.2
  down i j a b l hi h₁ := by
    rcases Nat.lt_or_ge k j with hj | hj
    · obtain ⟨s, t, h₂, hs, ht, rfl⟩ := (compEnt_gt hj).1 h₁
      rcases Nat.lt_or_ge k i with hi' | hi'
      · obtain ⟨h₃, e⟩ := L.str.bd_comp_gt b s t h₂ hi'
        exact (compEnt_gt hi').2 ⟨_, _, h₃, x.down i j a b s hi hs, y.down i j a b t hi ht, e.symm⟩
      · refine (compEnt_le hi').2 ?_
        cases b
        · have e : L.str.bd false i (L.str.comp k s t h₂) = L.str.bd false i s :=
            InfCat.src_comp_le hi' s t h₂
          rw [e]
          exact x.down i j a false s hi hs
        · have e : L.str.bd true i (L.str.comp k s t h₂) = L.str.bd true i t :=
            InfCat.tgt_comp_le hi' s t h₂
          rw [e]
          exact y.down i j a true t hi ht
    · have hi' : i < k := Nat.lt_of_lt_of_le hi hj
      refine (compEnt_le (Nat.le_of_lt hi')).2 ((match_side h hi' b _).2 ?_)
      have h₂ := (compEnt_le hj).1 h₁
      cases a
      · exact x.down i j false b l hi h₂
      · exact (match_lt h hi' b _).2 (y.down i j true b l hi h₂)

theorem comp_ent_le (h : bd true k x = bd false k y) (hj : j ≤ k) :
    (comp k x y h).ent j a l ↔ (cond a y x).ent j a l := compEnt_le hj

theorem comp_ent_gt (h : bd true k x = bd false k y) (hj : k < j) :
    (comp k x y h).ent j a l ↔ Mul k (x.ent j a) (y.ent j a) l := compEnt_gt hj

theorem comp_set_le (h : bd true k x = bd false k y) (hj : j ≤ k) :
    (comp k x y h).ent j a = (cond a y x).ent j a :=
  funext fun _ => propext (comp_ent_le h hj)

theorem comp_set_gt (h : bd true k x = bd false k y) (hj : k < j) :
    (comp k x y h).ent j a = Mul k (x.ent j a) (y.ent j a) :=
  funext fun _ => propext (comp_ent_gt h hj)

/-- Equal arrows have equal composites. -/
theorem comp_congr {x' y' : Junk L} (hx : x = x') (hy : y = y') (h : bd true k x = bd false k y)
    (h' : bd true k x' = bd false k y') : comp k x y h = comp k x' y' h' := by
  subst hx
  subst hy
  rfl

end Comp

/-! ## The rules -/

section Rules

variable {x y z w : Junk L} {k : Nat}

theorem src_comp (h : bd true k x = bd false k y) :
    bd false k (comp k x y h) = bd false k x := by
  have hm := match_lev h
  refine ext' ?_ fun j c l => ?_
  · change min k (max x.lev y.lev) = min k x.lev
    omega
  · rcases Nat.lt_or_ge j k with hj | hj
    · exact (bd_ent_lt hj).trans ((comp_ent_le h (Nat.le_of_lt hj)).trans
        ((match_side h hj c l).trans (bd_ent_lt hj).symm))
    · exact (bd_ent_ge hj).trans ((comp_ent_le h (Nat.le_refl k)).trans
        (bd_ent_ge (x := x) (e := false) hj).symm)

theorem tgt_comp (h : bd true k x = bd false k y) :
    bd true k (comp k x y h) = bd true k y := by
  have hm := match_lev h
  refine ext' ?_ fun j c l => ?_
  · change min k (max x.lev y.lev) = min k y.lev
    omega
  · rcases Nat.lt_or_ge j k with hj | hj
    · exact (bd_ent_lt hj).trans ((comp_ent_le h (Nat.le_of_lt hj)).trans
        ((match_side h hj c l).trans ((match_lt h hj c l).trans (bd_ent_lt hj).symm)))
    · exact (bd_ent_ge hj).trans ((comp_ent_le h (Nat.le_refl k)).trans
        (bd_ent_ge (x := y) (e := true) hj).symm)

theorem src_comp_self (h : bd true k (bd false k x) = bd false k x) :
    comp k (bd false k x) x h = x := by
  refine ext' ?_ fun j c l => ?_
  · change max (min k x.lev) x.lev = x.lev
    omega
  · rcases Nat.lt_or_ge k j with hj | hj
    · refine (comp_ent_gt h hj).trans ⟨?_, fun hl => ?_⟩
      · rintro ⟨s, t, h', hs, ht, rfl⟩
        have e : s = L.str.src k t := x.uniq k false _ _ ((bd_ent_ge (Nat.le_of_lt hj)).1 hs)
          (x.down k j c false t hj ht)
        rw [InfCat.comp_eq_right h' e]
        exact ht
      · have h' : L.str.tgt k (L.str.src k l) = L.str.src k l :=
          L.str.tgt_src_ge l (Nat.le_refl k)
        exact ⟨L.str.src k l, l, h', (bd_ent_ge (Nat.le_of_lt hj)).2 (x.down k j c false l hj hl),
          hl, L.str.src_comp_self k l h'⟩
    · refine (comp_ent_le h hj).trans ?_
      cases c
      · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
        · exact bd_ent_lt (x := x) (e := false) hj'
        · exact bd_ent_ge (x := x) (e := false) (Nat.le_refl _)
      · exact Iff.rfl

theorem comp_tgt_self (h : bd true k x = bd false k (bd true k x)) :
    comp k x (bd true k x) h = x := by
  refine ext' ?_ fun j c l => ?_
  · change max x.lev (min k x.lev) = x.lev
    omega
  · rcases Nat.lt_or_ge k j with hj | hj
    · refine (comp_ent_gt h hj).trans ⟨?_, fun hl => ?_⟩
      · rintro ⟨s, t, h', hs, ht, rfl⟩
        have e : t = L.str.tgt k s := x.uniq k true _ _ ((bd_ent_ge (Nat.le_of_lt hj)).1 ht)
          (x.down k j c true s hj hs)
        rw [InfCat.comp_eq_left h' e]
        exact hs
      · have h' : L.str.tgt k l = L.str.src k (L.str.tgt k l) :=
          (L.str.src_tgt_ge l (Nat.le_refl k)).symm
        exact ⟨l, L.str.tgt k l, h', hl,
          (bd_ent_ge (Nat.le_of_lt hj)).2 (x.down k j c true l hj hl),
          L.str.comp_tgt_self k l h'⟩
    · refine (comp_ent_le h hj).trans ?_
      cases c
      · exact Iff.rfl
      · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
        · exact bd_ent_lt (x := x) (e := true) hj'
        · exact bd_ent_ge (x := x) (e := true) (Nat.le_refl _)

theorem bd_comp_gt (e : Bool) {n : Nat} (h : bd true k x = bd false k y) (hk : k < n) :
    ∃ h', bd e n (comp k x y h) = comp k (bd e n x) (bd e n y) h' := by
  have h' : bd true k (bd e n x) = bd false k (bd e n y) :=
    (bd_bd_lt true e x hk).trans (h.trans (bd_bd_lt false e y hk).symm)
  refine ⟨h', ext' ?_ fun j c l => ?_⟩
  · change min n (max x.lev y.lev) = max (min n x.lev) (min n y.lev)
    omega
  · rcases Nat.lt_or_ge j n with hj | hj
    · rcases Nat.lt_or_ge k j with hj' | hj'
      · rw [bd_set_lt (x := comp k x y h) hj, comp_set_gt h hj', comp_set_gt h' hj',
          bd_set_lt (x := x) hj, bd_set_lt (x := y) hj]
      · rw [bd_set_lt (x := comp k x y h) hj, comp_set_le h hj', comp_set_le h' hj']
        cases c
        · exact (bd_ent_lt (x := x) (e := e) hj).symm
        · exact (bd_ent_lt (x := y) (e := e) hj).symm
    · rw [bd_set_ge (x := comp k x y h) hj, comp_set_gt h hk,
        comp_set_gt h' (Nat.lt_of_lt_of_le hk hj), bd_set_ge (x := x) hj, bd_set_ge (x := y) hj]

theorem assoc (h₁ : bd true k y = bd false k z) (h₂ : bd true k x = bd false k (comp k y z h₁)) :
    ∃ h₃ h₄, comp k x (comp k y z h₁) h₂ = comp k (comp k x y h₃) z h₄ := by
  have h₃ : bd true k x = bd false k y := h₂.trans (src_comp h₁)
  have h₄ : bd true k (comp k x y h₃) = bd false k z := (tgt_comp h₃).trans h₁
  refine ⟨h₃, h₄, ext' ?_ fun j c l => ?_⟩
  · change max x.lev (max y.lev z.lev) = max (max x.lev y.lev) z.lev
    omega
  · rcases Nat.lt_or_ge k j with hj | hj
    · rw [comp_set_gt h₂ hj, comp_set_gt h₁ hj, comp_set_gt h₄ hj, comp_set_gt h₃ hj]
      exact mul_assoc _ _ _ l
    · rw [comp_set_le h₂ hj, comp_set_le h₄ hj]
      cases c
      · exact (comp_ent_le (a := false) h₃ hj).symm
      · exact comp_ent_le (a := true) h₁ hj

theorem interchange {b : Nat} (h₁ : bd true k x = bd false k y) (h₂ : bd true k z = bd false k w)
    (h₃ : bd true b (comp k x y h₁) = bd false b (comp k z w h₂)) (hb : b < k) :
    ∃ h₄ h₅ h₆, comp b (comp k x y h₁) (comp k z w h₂) h₃ =
      comp k (comp b x z h₄) (comp b y w h₅) h₆ := by
  -- all ends in dimension `b` agree
  have t₁ : bd true b x = bd true b y := (bd_bd_lt true true x hb).symm.trans
    ((congrArg (bd true b) h₁).trans (bd_bd_lt true false y hb))
  have t₂ : bd true b (comp k x y h₁) = bd true b y := (bd_bd_lt true true _ hb).symm.trans
    ((congrArg (bd true b) (tgt_comp h₁)).trans (bd_bd_lt true true y hb))
  have t₃ : bd false b (comp k z w h₂) = bd false b z := (bd_bd_lt false false _ hb).symm.trans
    ((congrArg (bd false b) (src_comp h₂)).trans (bd_bd_lt false false z hb))
  have t₄ : bd false b z = bd false b w := (bd_bd_lt false true z hb).symm.trans
    ((congrArg (bd false b) h₂).trans (bd_bd_lt false false w hb))
  have h₅ : bd true b y = bd false b w := t₂.symm.trans (h₃.trans (t₃.trans t₄))
  have h₄ : bd true b x = bd false b z := t₁.trans (h₅.trans t₄.symm)
  have h₆ : bd true k (comp b x z h₄) = bd false k (comp b y w h₅) := by
    obtain ⟨a₁, e₁⟩ := bd_comp_gt true h₄ hb
    obtain ⟨a₂, e₂⟩ := bd_comp_gt false h₅ hb
    exact e₁.trans ((comp_congr h₁ h₂ a₁ a₂).trans e₂.symm)
  refine ⟨h₄, h₅, h₆, ext' ?_ fun j c l => ?_⟩
  · change max (max x.lev y.lev) (max z.lev w.lev) = max (max x.lev z.lev) (max y.lev w.lev)
    omega
  · rcases Nat.lt_or_ge k j with hj | hj
    · -- above both directions
      have hj' : b < j := Nat.lt_trans hb hj
      rw [comp_set_gt h₃ hj', comp_set_gt h₁ hj, comp_set_gt h₂ hj, comp_set_gt h₆ hj,
        comp_set_gt h₄ hj', comp_set_gt h₅ hj']
      exact mul_interchange hb (ends_eq h₁ hj) (ends_eq h₂ hj) l
    · rcases Nat.lt_or_ge b j with hj' | hj'
      · rw [comp_set_gt h₃ hj', comp_set_le h₁ hj, comp_set_le h₂ hj, comp_set_le h₆ hj]
        cases c
        · exact (comp_ent_gt (a := false) h₄ hj').symm
        · exact (comp_ent_gt (a := true) h₅ hj').symm
      · rw [comp_set_le h₃ hj', comp_set_le h₆ hj]
        cases c
        · exact (comp_ent_le (a := false) h₁ hj).trans (comp_ent_le (a := false) h₄ hj').symm
        · exact (comp_ent_le (a := true) h₂ hj).trans (comp_ent_le (a := true) h₅ hj').symm

end Rules

/-! ## The category -/

variable (L) in
/-- The operations form a strict infinity-category. -/
def str : InfCat (Junk L) where
  src := bd false
  tgt := bd true
  comp := comp
  exists_dim x := ⟨x.lev, bd_lev false x, bd_lev true x⟩
  src_src_lt x h := bd_bd_lt false false x h
  src_tgt_lt x h := bd_bd_lt false true x h
  tgt_src_lt x h := bd_bd_lt true false x h
  tgt_tgt_lt x h := bd_bd_lt true true x h
  src_src_ge x h := bd_bd_ge false false x h
  src_tgt_ge x h := bd_bd_ge false true x h
  tgt_src_ge x h := bd_bd_ge true false x h
  tgt_tgt_ge x h := bd_bd_ge true true x h
  src_comp_self _ _ h := src_comp_self h
  comp_tgt_self _ _ h := comp_tgt_self h
  src_comp _ _ _ h := src_comp h
  tgt_comp _ _ _ h := tgt_comp h
  src_comp_gt _ _ h hk := bd_comp_gt false h hk
  tgt_comp_gt _ _ h hk := bd_comp_gt true h hk
  assoc _ _ _ _ h₁ h₂ := assoc h₁ h₂
  assoc' _ _ _ _ h₃ h₄ := by
    have h₁ := (tgt_comp h₃).symm.trans h₄
    have h₂ := h₃.trans (src_comp h₁).symm
    obtain ⟨_, _, e⟩ := assoc h₁ h₂
    exact ⟨h₁, h₂, e.symm⟩
  interchange _ _ _ _ h₁ h₂ h₃ hk := interchange h₁ h₂ h₃ hk

theorem str_isDim : (str L).IsDim lev where
  src _ _ := rfl
  tgt _ _ := rfl
  comp _ _ _ _ := rfl
  src_top x := bd_lev false x

variable (L) in
/-- `L` with one junk arrow for each sphere. -/
def cat : NUCat.{u} where
  carrier := Junk L
  str := str L
  nonUnital := str_isDim.nonUnital

theorem cat_hasDim {n : Nat} {x : Junk L} : (cat L).str.HasDim n x ↔ x.lev = n :=
  str_isDim.hasDim_iff

/-! ## The functor from `L` -/

/-- An arrow of `L`, with all its ends. -/
noncomputable def into (x : L.carrier) : Junk L where
  lev := L.dim x
  ent j a l := l = L.str.bd a j x
  uniq _ _ _ _ h h' := h.trans h'.symm
  dim_ent j a _ h := (congrArg L.dim h).trans (L.dim_bd a j x)
  top _ _ a b _ hi hj h := h.trans ((L.bd_of_le a hj).trans (L.bd_of_le b hi).symm)
  down i _ a b _ hi h := (congrArg (L.str.bd b i) h).trans (L.str.bd_bd_lt b a x hi)

theorem into_ent {x l : L.carrier} {j : Nat} {a : Bool} :
    (into x).ent j a l ↔ l = L.str.bd a j x := Iff.rfl

theorem into_bd (e : Bool) (k : Nat) (x : L.carrier) :
    into (L.str.bd e k x) = bd e k (into x) := by
  refine ext' (L.dim_bd e k x) fun j a l => ?_
  rcases Nat.lt_or_ge j k with hj | hj
  · rw [bd_set_lt (x := into x) hj, into_ent, into_ent, L.str.bd_bd_lt a e x hj]
  · rw [bd_set_ge (x := into x) hj, into_ent, into_ent, L.str.bd_bd_ge a e x hj]

theorem into_comp {k : Nat} {x y : L.carrier} (h : L.str.tgt k x = L.str.src k y)
    (h' : bd true k (into x) = bd false k (into y)) :
    into (L.str.comp k x y h) = comp k (into x) (into y) h' := by
  refine ext' (L.dim_comp k x y h) fun j a l => ?_
  rcases Nat.lt_or_ge k j with hj | hj
  · obtain ⟨h₁, e⟩ := L.str.bd_comp_gt a x y h hj
    rw [comp_set_gt h' hj, into_ent, e]
    constructor
    · intro hl
      exact ⟨_, _, h₁, into_ent.2 rfl, into_ent.2 rfl, hl.symm⟩
    · rintro ⟨s, t, h₂, hs, ht, hl⟩
      exact hl.symm.trans (InfCat.comp_congr (into_ent.1 hs) (into_ent.1 ht) h₂ h₁)
  · rw [comp_set_le h' hj, into_ent]
    cases a
    · exact Iff.of_eq (congrArg (l = ·) (InfCat.src_comp_le hj x y h))
    · exact Iff.of_eq (congrArg (l = ·) (InfCat.tgt_comp_le hj x y h))

theorem into_injective {x y : L.carrier} (h : into x = into y) : x = y := by
  have d : L.dim x = L.dim y := congrArg lev h
  have hx : (into x).ent (L.dim x) false x :=
    into_ent.2 (L.bd_of_le false (Nat.le_refl _)).symm
  rw [h] at hx
  exact (into_ent.1 hx).trans (L.bd_of_le false (Nat.le_of_eq d.symm))

variable (L) in
/-- The functor from `L`. -/
noncomputable def intoHom : Hom L (cat L) where
  toFun := into
  map_src k x := into_bd false k x
  map_tgt k x := into_bd true k x
  map_comp k x y h := by
    have h' : bd true k (into x) = bd false k (into y) :=
      (into_bd true k x).symm.trans ((congrArg into h).trans (into_bd false k y))
    exact ⟨h', into_comp h h'⟩
  map_dim _ _ h := cat_hasDim.2 (dim_eq_iff.2 h)

/-! ## Fillers -/

variable (L) in
/-- Junk of dimension 0. -/
def point : Junk L where
  lev := 0
  ent _ _ _ := False
  uniq _ _ _ _ h _ := h.elim
  dim_ent _ _ _ h := h.elim
  top _ _ _ _ _ _ _ h := h
  down _ _ _ _ _ _ h := h

/-- The junk arrow from `s` to `t`. -/
def fill {m : Nat} {s t : Junk L} (hs : s.lev = m) (ht : t.lev = m)
    (h : ∀ j, j < m → ∀ a l, s.ent j a l ↔ t.ent j a l) : Junk L where
  lev := m + 1
  ent j a l := j ≤ m ∧ (cond a t s).ent j a l
  uniq j a l l' h₁ h₂ := (cond a t s).uniq j a l l' h₁.2 h₂.2
  dim_ent j a l h₁ := by
    obtain ⟨hj, h₂⟩ := h₁
    cases a
    · have e := s.dim_ent j false l h₂
      omega
    · have e := t.dim_ent j true l h₂
      omega
  top _ _ _ _ _ _ hj h₁ := absurd h₁.1 (Nat.not_le.2 hj)
  down i j a b l hi h₁ := by
    obtain ⟨hj, h₂⟩ := h₁
    have hi' : i < m := Nat.lt_of_lt_of_le hi hj
    refine ⟨Nat.le_of_lt hi', ?_⟩
    have h₃ : s.ent i b (L.str.bd b i l) := by
      cases a
      · exact s.down i j false b l hi h₂
      · exact (h i hi' b _).2 (t.down i j true b l hi h₂)
    cases b
    · exact h₃
    · exact (h i hi' true _).1 h₃

theorem fill_ent {m j : Nat} {a : Bool} {l : L.carrier} {s t : Junk L} (hs : s.lev = m)
    (ht : t.lev = m) (h : ∀ j, j < m → ∀ a l, s.ent j a l ↔ t.ent j a l) :
    (fill hs ht h).ent j a l ↔ j ≤ m ∧ (cond a t s).ent j a l := Iff.rfl

theorem bd_fill {m : Nat} {s t : Junk L} (hs : s.lev = m) (ht : t.lev = m)
    (h : ∀ j, j < m → ∀ a l, s.ent j a l ↔ t.ent j a l) (e : Bool) :
    bd e m (fill hs ht h) = cond e t s := by
  have hc : (cond e t s).lev = m := by
    cases e
    · exact hs
    · exact ht
  refine ext' ?_ fun j a l => ?_
  · change min m (m + 1) = (cond e t s).lev
    omega
  · rcases Nat.lt_or_ge j m with hj | hj
    · have h₁ : (fill hs ht h).ent j a l ↔ (cond a t s).ent j a l :=
        (fill_ent hs ht h).trans (and_iff_right (Nat.le_of_lt hj))
      refine (bd_ent_lt hj).trans (h₁.trans ?_)
      cases a <;> cases e
      · exact Iff.rfl
      · exact h j hj false l
      · exact (h j hj true l).symm
      · exact Iff.rfl
    · have h₁ : (fill hs ht h).ent m e l ↔ (cond e t s).ent m e l :=
        (fill_ent hs ht h).trans (and_iff_right (Nat.le_refl m))
      refine (bd_ent_ge hj).trans (h₁.trans ⟨?_, ?_⟩)
      · exact (cond e t s).top j m e a l (by omega) (by omega)
      · exact (cond e t s).top m j a e l (by omega) (by omega)

/-- **Every sphere has a filler.** -/
theorem exists_fills (n : Nat) (σ : (cat L).Sphere n) : ∃ x, (cat L).Fills n σ x := by
  cases n with
  | zero => exact ⟨point L, cat_hasDim.2 rfl⟩
  | succ m =>
    obtain ⟨⟨s, t⟩, hs, ht, hst⟩ := σ
    have hs' : lev s = m := cat_hasDim.1 hs
    have ht' : lev t = m := cat_hasDim.1 ht
    have h (j : Nat) (hj : j < m) (a : Bool) (l : L.carrier) :
        Junk.ent s j a l ↔ Junk.ent t j a l := by
      have e : bd a j s = bd a j t := by
        cases a
        · exact (hst j hj).1
        · exact (hst j hj).2
      have e' : (bd a j s).ent j a l ↔ (bd a j t).ent j a l := by rw [e]
      exact (bd_ent_ge (Nat.le_refl j)).symm.trans (e'.trans (bd_ent_ge (Nat.le_refl j)))
    exact ⟨fill hs' ht' h, cat_hasDim.2 rfl, bd_fill hs' ht' h false, bd_fill hs' ht' h true⟩

end Junk

/-- **Every category without identities lies in one where all spheres can be filled.** -/
theorem exists_junk (L : NUCat.{u}) : ∃ (J : NUCat.{u}) (j : Hom L J),
    (∀ x y, j.toFun x = j.toFun y → x = y) ∧ ∀ n (σ : J.Sphere n), ∃ e, J.Fills n σ e :=
  ⟨Junk.cat L, Junk.intoHom L, fun _ _ h => Junk.into_injective h, Junk.exists_fills⟩

end NUCat

end HenryConjecture641.Lib

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Dim
public import Mathlib.Logic.Equiv.Defs

/-!
# The category that has every filler above a dimension

For a category `E` without identities and a number `n`, `NUCat.chaotic E n` has the arrows of `E` up
to dimension `n`, and above `n` exactly one arrow in each dimension for each parallel pair of arrows
of dimension `n`. An arrow is a triple `(m, s, t)`: its dimension and its two ends in dimension `n`,
with `s = t` for `m ≤ n`.

* `NUCat.chaoticEquiv`: a functor to `chaotic E n` is the same as a functor to `E` on the arrows of
  dimension at most `n`.
* `NUCat.exists_fills_chaotic`: every sphere of dimension at least `n` has exactly one filler.
* `NUCat.toChaotic_injective`: a category without arrows above dimension `n` is contained in it.

So `chaotic` is the right adjoint of the truncation. This is a standard construction (the
coskeleton), here for the categories of S. Henry, arXiv:1711.00744, A.5.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

/-! ## Pairs of arrows with the same ends below `n` -/

/-- Two arrows of dimension at most `n` with the same ends below `n`. -/
structure EndPair (E : NUCat.{u}) (n : Nat) where
  side : Bool → E.carrier
  dim_le : ∀ e, E.dim (side e) ≤ n
  bd_eq : ∀ j, j < n → ∀ a e e', E.str.bd a j (side e) = E.str.bd a j (side e')

namespace EndPair

variable {E : NUCat.{u}} {n k : Nat} {p q : EndPair E n}

theorem ext_side (h : ∀ e, p.side e = q.side e) : p = q := by
  obtain ⟨s, _, _⟩ := p
  obtain ⟨t, _, _⟩ := q
  obtain rfl : s = t := funext h
  rfl

/-- One arrow twice. -/
def diag (x : E.carrier) (h : E.dim x ≤ n) : EndPair E n :=
  ⟨fun _ => x, fun _ => h, fun _ _ _ _ _ => rfl⟩

/-- The end `e` in dimension `k`: up to `n` the end of the arrow on the side `e`, above `n` the pair
itself. -/
def bd (e : Bool) (k : Nat) (p : EndPair E n) : EndPair E n :=
  if k ≤ n then diag (E.str.bd e k (p.side e)) (Nat.le_trans (E.dim_bd_le e k _) (p.dim_le e))
  else p

theorem bd_side_le (hk : k ≤ n) (e : Bool) (p : EndPair E n) (a : Bool) :
    (bd e k p).side a = E.str.bd e k (p.side e) := by
  have h : bd e k p = _ := ite_eq_left hk
  exact congrArg (fun r : EndPair E n => r.side a) h

theorem bd_gt (hk : n < k) (e : Bool) (p : EndPair E n) : bd e k p = p :=
  ite_eq_right (Nat.not_le.2 hk)

theorem bd_side_self (e : Bool) (k : Nat) (p : EndPair E n) :
    (bd e k p).side e = E.str.bd e k (p.side e) := by
  rcases Nat.lt_or_ge n k with l | l
  · rw [bd_gt l e p]
    exact (E.bd_of_le e (Nat.le_trans (p.dim_le e) (Nat.le_of_lt l))).symm
  · exact bd_side_le l e p e

theorem bd_bd_lt (e e' : Bool) {a b : Nat} (p : EndPair E n) (h : a < b) :
    bd e a (bd e' b p) = bd e a p := by
  rcases Nat.lt_or_ge n b with l | l
  · rw [bd_gt l e' p]
  · have l' : a < n := Nat.lt_of_lt_of_le h l
    refine ext_side fun c => ?_
    refine (bd_side_le (Nat.le_of_lt l') e (bd e' b p) c).trans ?_
    refine (congrArg (E.str.bd e a) (bd_side_le l e' p e)).trans ?_
    exact (E.str.bd_bd_lt e e' (p.side e') h).trans ((p.bd_eq a l' e e' e).trans
      (bd_side_le (Nat.le_of_lt l') e p c).symm)

theorem bd_bd_ge (e e' : Bool) {a b : Nat} (p : EndPair E n) (h : b ≤ a) :
    bd e a (bd e' b p) = bd e' b p := by
  rcases Nat.lt_or_ge n a with l | l
  · exact bd_gt l e _
  · have l' : b ≤ n := Nat.le_trans h l
    refine ext_side fun c => ?_
    refine (bd_side_le l e (bd e' b p) c).trans ?_
    refine (congrArg (E.str.bd e a) (bd_side_le l' e' p e)).trans ?_
    exact (E.str.bd_bd_ge e e' (p.side e') h).trans (bd_side_le l' e' p c).symm

/-! ### What can be composed -/

theorem match_mid (hk : k ≤ n) (h : bd true k p = bd false k q) :
    E.str.tgt k (p.side true) = E.str.src k (q.side false) :=
  (bd_side_le hk true p false).symm.trans
    ((congrArg (fun r : EndPair E n => r.side false) h).trans (bd_side_le hk false q false))

theorem match_side (hk : k < n) (h : bd true k p = bd false k q) (e : Bool) :
    E.str.tgt k (p.side e) = E.str.src k (q.side e) :=
  (p.bd_eq k hk true e true).trans
    ((match_mid (Nat.le_of_lt hk) h).trans (q.bd_eq k hk false false e))

theorem match_gt (hk : n < k) (h : bd true k p = bd false k q) : p = q :=
  (bd_gt hk true p).symm.trans (h.trans (bd_gt hk false q))

theorem mid_eq (hk : k = n) (h : bd true k p = bd false k q) : p.side true = q.side false :=
  (E.tgt_of_le (Nat.le_trans (p.dim_le true) (Nat.le_of_eq hk.symm))).symm.trans
    ((match_mid (Nat.le_of_eq hk) h).trans
      (E.src_of_le (Nat.le_trans (q.dim_le false) (Nat.le_of_eq hk.symm))))

/-! ### Composites -/

/-- The first arrow of `p` and the second arrow of `q`. -/
def glue (p q : EndPair E n) : Bool → E.carrier
  | false => p.side false
  | true => q.side true

/-- The same as a pair, if the ends fit. -/
def glued (p q : EndPair E n)
    (h : ∀ j, j < n → ∀ a, E.str.bd a j (q.side true) = E.str.bd a j (p.side false)) :
    EndPair E n where
  side := glue p q
  dim_le e :=
    match e with
    | false => p.dim_le false
    | true => q.dim_le true
  bd_eq j hj a e e' := by
    have key (c : Bool) : E.str.bd a j (glue p q c) = E.str.bd a j (p.side false) :=
      match c with
      | false => rfl
      | true => h j hj a
    exact (key e).trans (key e').symm

theorem glue_bd (hk : n ≤ k) (h : bd true k p = bd false k q) (j : Nat) (hj : j < n) (a : Bool) :
    E.str.bd a j (q.side true) = E.str.bd a j (p.side false) := by
  rcases Nat.lt_or_eq_of_le hk with l | l
  · have e₁ : p.side false = q.side false :=
      congrArg (fun r : EndPair E n => r.side false) (match_gt l h)
    exact (q.bd_eq j hj a true false).trans (congrArg (E.str.bd a j) e₁.symm)
  · exact (q.bd_eq j hj a true false).trans
      ((congrArg (E.str.bd a j) (mid_eq l.symm h).symm).trans (p.bd_eq j hj a true false))

theorem comp_bd (hk : k < n) (h : bd true k p = bd false k q) {j : Nat} (hj : j < n)
    (a e e' : Bool) :
    E.str.bd a j (E.str.comp k (p.side e) (q.side e) (match_side hk h e)) =
      E.str.bd a j (E.str.comp k (p.side e') (q.side e') (match_side hk h e')) := by
  rcases Nat.lt_or_ge k j with l | l
  · obtain ⟨h₁, e₁⟩ := E.str.bd_comp_gt a (p.side e) (q.side e) (match_side hk h e) l
    obtain ⟨h₂, e₂⟩ := E.str.bd_comp_gt a (p.side e') (q.side e') (match_side hk h e') l
    exact e₁.trans ((InfCat.comp_congr (p.bd_eq j hj a e e') (q.bd_eq j hj a e e') h₁ h₂).trans
      e₂.symm)
  · cases a with
    | false =>
      exact (InfCat.src_comp_le l _ _ (match_side hk h e)).trans
        ((p.bd_eq j hj false e e').trans (InfCat.src_comp_le l _ _ (match_side hk h e')).symm)
    | true =>
      exact (InfCat.tgt_comp_le l _ _ (match_side hk h e)).trans
        ((q.bd_eq j hj true e e').trans (InfCat.tgt_comp_le l _ _ (match_side hk h e')).symm)

/-- The composite in the direction `k`: below `n` on both sides, from `n` on the outer ends. -/
def comp (k : Nat) (p q : EndPair E n) (h : bd true k p = bd false k q) : EndPair E n :=
  if hk : k < n then
    { side := fun e => E.str.comp k (p.side e) (q.side e) (match_side hk h e)
      dim_le := fun e => dim_comp_le (p.dim_le e) (q.dim_le e)
      bd_eq := fun _ hj a e e' => comp_bd hk h hj a e e' }
  else glued p q (glue_bd (Nat.not_lt.1 hk) h)

theorem comp_side_lt (hk : k < n) (h : bd true k p = bd false k q) {e : Bool} {x y : E.carrier}
    (hx : p.side e = x) (hy : q.side e = y) :
    ∃ h', (comp k p q h).side e = E.str.comp k x y h' := by
  subst hx
  subst hy
  have h₁ : comp k p q h = _ := dite_eq_left hk
  exact ⟨match_side hk h e, congrArg (fun r : EndPair E n => r.side e) h₁⟩

theorem comp_side_ge (hk : n ≤ k) (h : bd true k p = bd false k q) (e : Bool) :
    (comp k p q h).side e = glue p q e := by
  have h₁ : comp k p q h = _ := dite_eq_right (Nat.not_lt.2 hk)
  exact congrArg (fun r : EndPair E n => r.side e) h₁

theorem comp_gt (hk : n < k) (h : bd true k p = bd false k q) : comp k p q h = p := by
  refine ext_side fun c => (comp_side_ge (Nat.le_of_lt hk) h c).trans ?_
  cases c with
  | false => rfl
  | true => exact congrArg (fun r : EndPair E n => r.side true) (match_gt hk h).symm

theorem comp_congr {p' q' : EndPair E n} (hp : p = p') (hq : q = q')
    (h : bd true k p = bd false k q) (h' : bd true k p' = bd false k q') :
    comp k p q h = comp k p' q' h' := by
  subst hp
  subst hq
  rfl

/-! ### The rules -/

theorem src_comp (h : bd true k p = bd false k q) : bd false k (comp k p q h) = bd false k p := by
  rcases Nat.lt_or_ge n k with l | l
  · exact congrArg (bd false k) (comp_gt l h)
  · refine ext_side fun c => (bd_side_le l false _ c).trans
      (Eq.trans ?_ (bd_side_le l false p c).symm)
    rcases Nat.lt_or_ge k n with l' | l'
    · obtain ⟨h', e⟩ := comp_side_lt l' h (e := false) rfl rfl
      exact (congrArg (E.str.bd false k) e).trans (E.str.src_comp k _ _ h')
    · exact congrArg (E.str.bd false k) (comp_side_ge l' h false)

theorem tgt_comp (h : bd true k p = bd false k q) : bd true k (comp k p q h) = bd true k q := by
  rcases Nat.lt_or_ge n k with l | l
  · exact congrArg (bd true k) ((comp_gt l h).trans (match_gt l h))
  · refine ext_side fun c => (bd_side_le l true _ c).trans
      (Eq.trans ?_ (bd_side_le l true q c).symm)
    rcases Nat.lt_or_ge k n with l' | l'
    · obtain ⟨h', e⟩ := comp_side_lt l' h (e := true) rfl rfl
      exact (congrArg (E.str.bd true k) e).trans (E.str.tgt_comp k _ _ h')
    · exact congrArg (E.str.bd true k) (comp_side_ge l' h true)

theorem src_comp_self (h : bd true k (bd false k p) = bd false k p) :
    comp k (bd false k p) p h = p := by
  refine ext_side fun c => ?_
  rcases Nat.lt_or_ge k n with l | l
  · obtain ⟨h', e⟩ := comp_side_lt l h (bd_side_le (Nat.le_of_lt l) false p c) rfl
    exact e.trans (InfCat.comp_eq_right h' (p.bd_eq k l false false c))
  · refine (comp_side_ge l h c).trans ?_
    cases c with
    | false =>
      exact (bd_side_self false k p).trans (E.src_of_le (Nat.le_trans (p.dim_le false) l))
    | true => rfl

theorem comp_tgt_self (h : bd true k p = bd false k (bd true k p)) :
    comp k p (bd true k p) h = p := by
  refine ext_side fun c => ?_
  rcases Nat.lt_or_ge k n with l | l
  · obtain ⟨h', e⟩ := comp_side_lt l h rfl (bd_side_le (Nat.le_of_lt l) true p c)
    exact e.trans (InfCat.comp_eq_left h' (p.bd_eq k l true true c))
  · refine (comp_side_ge l h c).trans ?_
    cases c with
    | false => rfl
    | true =>
      exact (bd_side_self true k p).trans (E.tgt_of_le (Nat.le_trans (p.dim_le true) l))

theorem bd_comp_gt (e : Bool) {a : Nat} (h : bd true a p = bd false a q) (hk : a < k) :
    ∃ h', bd e k (comp a p q h) = comp a (bd e k p) (bd e k q) h' := by
  have h' : bd true a (bd e k p) = bd false a (bd e k q) :=
    (bd_bd_lt true e p hk).trans (h.trans (bd_bd_lt false e q hk).symm)
  refine ⟨h', ?_⟩
  rcases Nat.lt_or_ge n k with l | l
  · exact (bd_gt l e _).trans (comp_congr (bd_gt l e p).symm (bd_gt l e q).symm h h')
  · have l' : a < n := Nat.lt_of_lt_of_le hk l
    refine ext_side fun c => ?_
    obtain ⟨h₁, e₁⟩ := comp_side_lt l' h (e := e) rfl rfl
    obtain ⟨_, e₂⟩ := comp_side_lt l' h' (bd_side_le l e p c) (bd_side_le l e q c)
    obtain ⟨_, e₃⟩ := E.str.bd_comp_gt e (p.side e) (q.side e) h₁ hk
    exact (bd_side_le l e _ c).trans ((congrArg (E.str.bd e k) e₁).trans (e₃.trans e₂.symm))

theorem assoc {r : EndPair E n} (h₁ : bd true k q = bd false k r)
    (h₂ : bd true k p = bd false k (comp k q r h₁)) :
    ∃ h₃ h₄, comp k p (comp k q r h₁) h₂ = comp k (comp k p q h₃) r h₄ := by
  have h₃ : bd true k p = bd false k q := h₂.trans (src_comp h₁)
  have h₄ : bd true k (comp k p q h₃) = bd false k r := (tgt_comp h₃).trans h₁
  refine ⟨h₃, h₄, ext_side fun c => ?_⟩
  rcases Nat.lt_or_ge k n with l | l
  · obtain ⟨a₁, e₁⟩ := comp_side_lt l h₁ (e := c) rfl rfl
    obtain ⟨a₂, e₂⟩ := comp_side_lt l h₂ (e := c) rfl e₁
    obtain ⟨_, e₃⟩ := comp_side_lt l h₃ (e := c) rfl rfl
    obtain ⟨_, e₄⟩ := comp_side_lt l h₄ (e := c) e₃ rfl
    obtain ⟨_, _, e₅⟩ := E.str.assoc k _ _ _ a₁ a₂
    exact e₂.trans (e₅.trans e₄.symm)
  · refine (comp_side_ge l h₂ c).trans (Eq.trans ?_ (comp_side_ge l h₄ c).symm)
    cases c with
    | false => exact (comp_side_ge l h₃ false).symm
    | true => exact comp_side_ge l h₁ true

theorem interchange {a b : Nat} {x y z w : EndPair E n} (h₁ : bd true a x = bd false a y)
    (h₂ : bd true a z = bd false a w)
    (h₃ : bd true b (comp a x y h₁) = bd false b (comp a z w h₂)) (hb : b < a) :
    ∃ h₄ h₅ h₆, comp b (comp a x y h₁) (comp a z w h₂) h₃ =
      comp a (comp b x z h₄) (comp b y w h₅) h₆ := by
  -- all ends in dimension `b` agree
  have t₁ : bd true b x = bd true b y := (bd_bd_lt true true x hb).symm.trans
    ((congrArg (bd true b) h₁).trans (bd_bd_lt true false y hb))
  have t₂ : bd true b (comp a x y h₁) = bd true b y := (bd_bd_lt true true _ hb).symm.trans
    ((congrArg (bd true b) (tgt_comp h₁)).trans (bd_bd_lt true true y hb))
  have t₃ : bd false b (comp a z w h₂) = bd false b z := (bd_bd_lt false false _ hb).symm.trans
    ((congrArg (bd false b) (src_comp h₂)).trans (bd_bd_lt false false z hb))
  have t₄ : bd false b z = bd false b w := (bd_bd_lt false true z hb).symm.trans
    ((congrArg (bd false b) h₂).trans (bd_bd_lt false false w hb))
  have h₅' : bd true b y = bd false b z := t₂.symm.trans (h₃.trans t₃)
  have h₄ : bd true b x = bd false b z := t₁.trans h₅'
  have h₅ : bd true b y = bd false b w := h₅'.trans t₄
  have h₆ : bd true a (comp b x z h₄) = bd false a (comp b y w h₅) := by
    obtain ⟨a₁, e₁⟩ := bd_comp_gt true h₄ hb
    obtain ⟨a₂, e₂⟩ := bd_comp_gt false h₅ hb
    exact e₁.trans ((comp_congr h₁ h₂ a₁ a₂).trans e₂.symm)
  refine ⟨h₄, h₅, h₆, ext_side fun c => ?_⟩
  rcases Nat.lt_or_ge a n with l | l
  · have l' : b < n := Nat.lt_trans hb l
    obtain ⟨a₁, e₁⟩ := comp_side_lt l h₁ (e := c) rfl rfl
    obtain ⟨a₂, e₂⟩ := comp_side_lt l h₂ (e := c) rfl rfl
    obtain ⟨a₃, e₃⟩ := comp_side_lt l' h₃ (e := c) e₁ e₂
    obtain ⟨_, e₄⟩ := comp_side_lt l' h₄ (e := c) rfl rfl
    obtain ⟨_, e₅⟩ := comp_side_lt l' h₅ (e := c) rfl rfl
    obtain ⟨_, e₆⟩ := comp_side_lt l h₆ (e := c) e₄ e₅
    obtain ⟨_, _, _, e₇⟩ := E.str.interchange _ _ _ _ a₁ a₂ a₃ hb
    exact e₃.trans (e₇.trans e₆.symm)
  · refine Eq.trans ?_ (comp_side_ge l h₆ c).symm
    rcases Nat.lt_or_ge b n with l' | l'
    · cases c with
      | false =>
        obtain ⟨_, e₁⟩ := comp_side_lt l' h₃ (comp_side_ge l h₁ false) (comp_side_ge l h₂ false)
        obtain ⟨_, e₂⟩ := comp_side_lt l' h₄ (e := false) rfl rfl
        exact e₁.trans e₂.symm
      | true =>
        obtain ⟨_, e₁⟩ := comp_side_lt l' h₃ (comp_side_ge l h₁ true) (comp_side_ge l h₂ true)
        obtain ⟨_, e₂⟩ := comp_side_lt l' h₅ (e := true) rfl rfl
        exact e₁.trans e₂.symm
    · refine (comp_side_ge l' h₃ c).trans ?_
      cases c with
      | false => exact (comp_side_ge l h₁ false).trans (comp_side_ge l' h₄ false).symm
      | true => exact (comp_side_ge l h₂ true).trans (comp_side_ge l' h₅ true).symm

variable (E n) in
/-- The pairs form a strict infinity-category (with identities in general). -/
def str : InfCat (EndPair E n) where
  src := bd false
  tgt := bd true
  comp := comp
  exists_dim p := ⟨n + 1, bd_gt (Nat.lt_succ_self n) false p, bd_gt (Nat.lt_succ_self n) true p⟩
  src_src_lt p h := bd_bd_lt false false p h
  src_tgt_lt p h := bd_bd_lt false true p h
  tgt_src_lt p h := bd_bd_lt true false p h
  tgt_tgt_lt p h := bd_bd_lt true true p h
  src_src_ge p h := bd_bd_ge false false p h
  src_tgt_ge p h := bd_bd_ge false true p h
  tgt_src_ge p h := bd_bd_ge true false p h
  tgt_tgt_ge p h := bd_bd_ge true true p h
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

end EndPair

/-! ## The category -/

section Chaotic

variable {E : NUCat.{u}} {n : Nat}

/-- The number is the dimension: both arrows have the dimension `min n m`, and they are equal for
`m ≤ n`. -/
def Fits (x : Nat × EndPair E n) : Prop :=
  (∀ e, E.dim (x.2.side e) = min n x.1) ∧ (x.1 ≤ n → ∀ e e', x.2.side e = x.2.side e')

theorem fits_bd (a : Bool) (k : Nat) {x : Nat × EndPair E n} (h : Fits x) :
    Fits (min k x.1, EndPair.bd a k x.2) := by
  obtain ⟨m, p⟩ := x
  have p₁ : ∀ e, E.dim (p.side e) = min n m := h.1
  have p₂ : m ≤ n → ∀ e e', p.side e = p.side e' := h.2
  change Fits (min k m, EndPair.bd a k p)
  rcases Nat.lt_or_ge n k with l | l
  · rw [EndPair.bd_gt l a p]
    refine ⟨fun e => ?_, fun hm => ?_⟩
    · have h₁ := p₁ e
      change E.dim (p.side e) = min n (min k m)
      omega
    · have hm' : min k m ≤ n := hm
      exact p₂ (by omega)
  · refine ⟨fun e => ?_, ?_⟩
    · have h₁ := congrArg E.dim (EndPair.bd_side_le l a p e)
      have h₂ := E.dim_bd a k (p.side a)
      have h₃ := p₁ a
      change E.dim ((EndPair.bd a k p).side e) = min n (min k m)
      omega
    · exact fun _ e e' =>
        (EndPair.bd_side_le l a p e).trans (EndPair.bd_side_le l a p e').symm

theorem fits_comp (k : Nat) {x y : Nat × EndPair E n}
    (h : EndPair.bd true k x.2 = EndPair.bd false k y.2) (hm : min k x.1 = min k y.1)
    (hx : Fits x) (hy : Fits y) : Fits (max x.1 y.1, EndPair.comp k x.2 y.2 h) := by
  obtain ⟨m, p⟩ := x
  obtain ⟨m', q⟩ := y
  have p₁ : ∀ e, E.dim (p.side e) = min n m := hx.1
  have p₂ : m ≤ n → ∀ e e', p.side e = p.side e' := hx.2
  have q₁ : ∀ e, E.dim (q.side e) = min n m' := hy.1
  have q₂ : m' ≤ n → ∀ e e', q.side e = q.side e' := hy.2
  have h₀ : EndPair.bd true k p = EndPair.bd false k q := h
  have hm₀ : min k m = min k m' := hm
  change Fits (max m m', EndPair.comp k p q h₀)
  rcases Nat.lt_or_ge k n with l | l
  · refine ⟨fun e => ?_, fun hmm e e' => ?_⟩
    · obtain ⟨h', e₁⟩ := EndPair.comp_side_lt l h₀ (e := e) rfl rfl
      have h₁ := congrArg E.dim e₁
      have h₂ := E.dim_comp k _ _ h'
      have h₃ := p₁ e
      have h₄ := q₁ e
      change E.dim ((EndPair.comp k p q h₀).side e) = min n (max m m')
      omega
    · have hmm' : max m m' ≤ n := hmm
      obtain ⟨h₁, e₁⟩ := EndPair.comp_side_lt l h₀ (e := e) rfl rfl
      obtain ⟨h₂, e₂⟩ := EndPair.comp_side_lt l h₀ (e := e') rfl rfl
      exact e₁.trans ((InfCat.comp_congr (p₂ (by omega) e e') (q₂ (by omega) e e') h₁ h₂).trans
        e₂.symm)
  · have hg := EndPair.comp_side_ge l h₀
    refine ⟨fun e => ?_, fun hmm => ?_⟩
    · have h₁ := congrArg E.dim (hg e)
      change E.dim ((EndPair.comp k p q h₀).side e) = min n (max m m')
      cases e with
      | false =>
        have h₂ : E.dim (EndPair.glue p q false) = min n m := p₁ false
        omega
      | true =>
        have h₂ : E.dim (EndPair.glue p q true) = min n m' := q₁ true
        omega
    · have hmm' : max m m' ≤ n := hmm
      have key : q.side true = p.side false := by
        rcases Nat.lt_or_eq_of_le l with l' | l'
        · have e₁ : p.side false = q.side false :=
            congrArg (fun r : EndPair E n => r.side false) (EndPair.match_gt l' h₀)
          exact (q₂ (by omega) true false).trans e₁.symm
        · exact (q₂ (by omega) true false).trans
            ((EndPair.mid_eq l'.symm h₀).symm.trans (p₂ (by omega) true false))
      have all (e : Bool) : (EndPair.comp k p q h₀).side e = p.side false := by
        refine (hg e).trans ?_
        cases e with
        | false => rfl
        | true => exact key
      exact fun e e' => (all e).trans (all e').symm

theorem fits_bd_self (a : Bool) {x : Nat × EndPair E n} (h : Fits x) :
    EndPair.bd a x.1 x.2 = x.2 := by
  obtain ⟨m, p⟩ := x
  have p₁ : ∀ e, E.dim (p.side e) = min n m := h.1
  have p₂ : m ≤ n → ∀ e e', p.side e = p.side e' := h.2
  change EndPair.bd a m p = p
  rcases Nat.lt_or_ge n m with l | l
  · exact EndPair.bd_gt l a p
  · refine EndPair.ext_side fun c => (EndPair.bd_side_le l a p c).trans ?_
    have h₁ := p₁ a
    exact (E.bd_of_le a (by omega)).trans (p₂ l a c)

variable (E n)

/-- The operations: in the first place those of the terminal category. -/
def chaoticStr : InfCat {x : Nat × EndPair E n // Fits x} :=
  (one.str.prod (EndPair.str E n)).restrict Fits (fun k _ h => fits_bd false k h)
    (fun k _ h => fits_bd true k h)
    (fun k _ _ h hx hy => fits_comp k (congrArg Prod.snd h) (congrArg Prod.fst h) hx hy)

theorem chaoticStr_isDim : (chaoticStr E n).IsDim fun x => x.1.1 where
  src _ _ := rfl
  tgt _ _ := rfl
  comp _ _ _ _ := rfl
  src_top x := Subtype.ext (Prod.ext (Nat.min_self x.1.1) (fits_bd_self false x.2))

/-- The arrows of `E` up to dimension `n`, and above `n` one arrow in each dimension for each
parallel pair of arrows of dimension `n`. -/
def chaotic : NUCat.{u} where
  carrier := {x : Nat × EndPair E n // Fits x}
  str := chaoticStr E n
  nonUnital := (chaoticStr_isDim E n).nonUnital

variable {E n}

theorem chaotic_dim (x : (chaotic E n).carrier) : (chaotic E n).dim x = x.1.1 :=
  dim_eq_iff.2 ((chaoticStr_isDim E n).hasDim_iff.2 rfl)

theorem chaotic_ext {x y : (chaotic E n).carrier} (h : x.1.1 = y.1.1)
    (h' : ∀ e, x.1.2.side e = y.1.2.side e) : x = y :=
  Subtype.ext (Prod.ext h (EndPair.ext_side h'))

theorem chaotic_bd_fst (a : Bool) (k : Nat) (x : (chaotic E n).carrier) :
    ((chaotic E n).str.bd a k x).1.1 = min k x.1.1 :=
  match a with
  | false => rfl
  | true => rfl

theorem chaotic_bd_snd (a : Bool) (k : Nat) (x : (chaotic E n).carrier) :
    ((chaotic E n).str.bd a k x).1.2 = EndPair.bd a k x.1.2 :=
  match a with
  | false => rfl
  | true => rfl

theorem chaotic_bd_side (a : Bool) (k : Nat) (x : (chaotic E n).carrier) :
    ((chaotic E n).str.bd a k x).1.2.side a = E.str.bd a k (x.1.2.side a) :=
  (congrArg (fun r : EndPair E n => r.side a) (chaotic_bd_snd a k x)).trans
    (EndPair.bd_side_self a k x.1.2)

/-! ## Functors to it -/

section Functors

variable {C : NUCat.{u}}

/-- The values of `F` at the two ends in dimension `n`. -/
def lowPair (F : Hom (C.below (n + 1)) E) (x : C.carrier) : EndPair E n where
  side e := F.toFun (C.lowEnd n e x)
  dim_le e := by
    have h₁ := F.dim_map (C.lowEnd n e x)
    have h₂ := C.below_dim (C.lowEnd n e x)
    have h₃ : C.dim (C.lowEnd n e x).1 = min n (C.dim x) := C.dim_bd e n x
    change E.dim (F.toFun (C.lowEnd n e x)) ≤ n
    omega
  bd_eq j hj a e e' := by
    have h (c : Bool) : ((C.below (n + 1)).str.bd a j (C.lowEnd n c x)).1 = C.str.bd a j x :=
      (C.below_bd a j _).trans (C.str.bd_bd_lt a c x hj)
    exact (F.map_bd a j (C.lowEnd n e x)).symm.trans
      ((congrArg F.toFun (Subtype.ext ((h e).trans (h e').symm))).trans
        (F.map_bd a j (C.lowEnd n e' x)))

theorem lowPair_fits (F : Hom (C.below (n + 1)) E) (x : C.carrier) :
    Fits (C.dim x, lowPair F x) := by
  refine ⟨fun e => ?_, fun hx e e' => ?_⟩
  · exact (F.dim_map (C.lowEnd n e x)).trans
      ((C.below_dim (C.lowEnd n e x)).trans (C.dim_bd e n x))
  · have hx' : C.dim x ≤ n := hx
    exact congrArg F.toFun (Subtype.ext ((C.bd_of_le e hx').trans (C.bd_of_le e' hx').symm))

theorem lowPair_bd (F : Hom (C.below (n + 1)) E) (a : Bool) (k : Nat) (x : C.carrier) :
    lowPair F (C.str.bd a k x) = EndPair.bd a k (lowPair F x) := by
  refine EndPair.ext_side fun c => ?_
  rcases Nat.lt_or_ge n k with l | l
  · rw [EndPair.bd_gt l a (lowPair F x)]
    exact congrArg F.toFun (Subtype.ext (C.str.bd_bd_lt c a x l))
  · refine Eq.trans ?_ (EndPair.bd_side_le l a (lowPair F x) c).symm
    refine Eq.trans ?_ (F.map_bd a k (C.lowEnd n a x))
    refine congrArg F.toFun (Subtype.ext ?_)
    exact (C.str.bd_bd_ge c a x l).trans
      ((C.below_bd a k (C.lowEnd n a x)).trans (C.str.bd_bd_self a x l)).symm

theorem lowPair_comp (F : Hom (C.below (n + 1)) E) (k : Nat) (x y : C.carrier)
    (h : C.str.tgt k x = C.str.src k y)
    (h' : EndPair.bd true k (lowPair F x) = EndPair.bd false k (lowPair F y)) :
    lowPair F (C.str.comp k x y h) = EndPair.comp k (lowPair F x) (lowPair F y) h' := by
  refine EndPair.ext_side fun c => ?_
  rcases Nat.lt_or_ge k n with l | l
  · obtain ⟨_, e₁⟩ := EndPair.comp_side_lt l h' (e := c) rfl rfl
    obtain ⟨h₂, e₂⟩ := C.str.bd_comp_gt c x y h l
    have h₃ : (C.below (n + 1)).str.tgt k (C.lowEnd n c x) =
        (C.below (n + 1)).str.src k (C.lowEnd n c y) := Subtype.ext h₂
    have e₃ : C.lowEnd n c (C.str.comp k x y h) =
        (C.below (n + 1)).str.comp k (C.lowEnd n c x) (C.lowEnd n c y) h₃ := Subtype.ext e₂
    obtain ⟨_, e₄⟩ := F.map_comp k _ _ h₃
    exact (congrArg F.toFun e₃).trans (e₄.trans e₁.symm)
  · refine Eq.trans ?_ (EndPair.comp_side_ge l h' c).symm
    cases c with
    | false => exact congrArg F.toFun (Subtype.ext (InfCat.src_comp_le l x y h))
    | true => exact congrArg F.toFun (Subtype.ext (InfCat.tgt_comp_le l x y h))

/-- The arrow of `chaotic E n` that belongs to `x`. -/
noncomputable def lowValue (F : Hom (C.below (n + 1)) E) (x : C.carrier) : (chaotic E n).carrier :=
  ⟨(C.dim x, lowPair F x), lowPair_fits F x⟩

/-- A functor on the arrows up to dimension `n` extends to a functor to `chaotic E n`. -/
noncomputable def Hom.toChaotic (F : Hom (C.below (n + 1)) E) : Hom C (chaotic E n) :=
  Hom.ofBd (lowValue F)
    (fun a k x => Subtype.ext (Prod.ext
      ((C.dim_bd a k x).trans (chaotic_bd_fst a k (lowValue F x)).symm)
      ((lowPair_bd F a k x).trans (chaotic_bd_snd a k (lowValue F x)).symm)))
    (fun k x y h h' => Subtype.ext (Prod.ext (C.dim_comp k x y h)
      (lowPair_comp F k x y h (congrArg (fun z : (chaotic E n).carrier => z.1.2) h'))))
    (fun x => chaotic_dim (lowValue F x))

theorem toChaotic_side (F : Hom (C.below (n + 1)) E) (x : C.carrier) (e : Bool) :
    (F.toChaotic.toFun x).1.2.side e = F.toFun (C.lowEnd n e x) := rfl

theorem chaotic_low_bd {x : (chaotic E n).carrier} (hx : x.1.1 ≤ n) (a : Bool) (k : Nat) :
    ((chaotic E n).str.bd a k x).1.2.side false = E.str.bd a k (x.1.2.side false) := by
  have h₁ := chaotic_bd_fst a k x
  have h₂ : ((chaotic E n).str.bd a k x).1.1 ≤ n := by omega
  exact (((chaotic E n).str.bd a k x).2.2 h₂ false a).trans
    ((chaotic_bd_side a k x).trans (congrArg (E.str.bd a k) (x.2.2 hx a false)))

theorem chaotic_low_comp {x y : (chaotic E n).carrier} (k : Nat)
    (h : (chaotic E n).str.tgt k x = (chaotic E n).str.src k y)
    (h' : E.str.tgt k (x.1.2.side false) = E.str.src k (y.1.2.side false)) :
    ((chaotic E n).str.comp k x y h).1.2.side false =
      E.str.comp k (x.1.2.side false) (y.1.2.side false) h' := by
  have h₁ : EndPair.bd true k x.1.2 = EndPair.bd false k y.1.2 :=
    congrArg (fun z : (chaotic E n).carrier => z.1.2) h
  rcases Nat.lt_or_ge k n with l | l
  · obtain ⟨_, e⟩ := EndPair.comp_side_lt l h₁ (e := false) rfl rfl
    exact e
  · have e : y.1.2.side false = E.str.tgt k (x.1.2.side false) :=
      (E.src_of_le (Nat.le_trans (y.1.2.dim_le false) l)).symm.trans h'.symm
    exact (EndPair.comp_side_ge l h₁ false).trans (InfCat.comp_eq_left h' e).symm

theorem chaotic_fst (f : Hom C (chaotic E n)) (x : C.carrier) : (f.toFun x).1.1 = C.dim x :=
  (chaotic_dim (f.toFun x)).symm.trans (f.dim_map x)

theorem chaotic_fst_le (f : Hom C (chaotic E n)) (x : (C.below (n + 1)).carrier) :
    (f.toFun x.1).1.1 ≤ n :=
  Nat.le_trans (Nat.le_of_eq (chaotic_fst f x.1)) (Nat.le_of_lt_succ x.2)

/-- A functor to `chaotic E n`, on the arrows up to dimension `n`. -/
def Hom.ofChaotic (f : Hom C (chaotic E n)) : Hom (C.below (n + 1)) E :=
  Hom.ofBd (fun x => (f.toFun x.1).1.2.side false)
    (fun a k x =>
      (congrArg (fun z : C.carrier => (f.toFun z).1.2.side false) (C.below_bd a k x)).trans
        ((congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) (f.map_bd a k x.1)).trans
          (chaotic_low_bd (chaotic_fst_le f x) a k)))
    (fun k x y h h' => by
      obtain ⟨h₁, e₁⟩ := f.map_comp k x.1 y.1 (congrArg Subtype.val h)
      exact (congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) e₁).trans
        (chaotic_low_comp k h₁ h'))
    (fun x => by
      have h₁ : E.dim ((f.toFun x.1).1.2.side false) = min n (f.toFun x.1).1.1 :=
        (f.toFun x.1).2.1 false
      have h₂ := chaotic_fst f x.1
      have h₃ := chaotic_fst_le f x
      have h₄ := C.below_dim x
      change E.dim ((f.toFun x.1).1.2.side false) = (C.below (n + 1)).dim x
      omega)

theorem ofChaotic_toFun (f : Hom C (chaotic E n)) (x : (C.below (n + 1)).carrier) :
    f.ofChaotic.toFun x = (f.toFun x.1).1.2.side false := rfl

theorem ofChaotic_toChaotic (F : Hom (C.below (n + 1)) E) : F.toChaotic.ofChaotic = F :=
  Hom.ext (funext fun x => by
    have h : C.lowEnd n false x.1 = x :=
      Subtype.ext (C.bd_of_le false (Nat.le_of_lt_succ x.2))
    exact congrArg F.toFun h)

/-- The value on the side `e` is the value at the end in dimension `n`. -/
theorem side_eq_low (f : Hom C (chaotic E n)) (x : C.carrier) (e : Bool) :
    (f.toFun x).1.2.side e = (f.toFun (C.str.bd e n x)).1.2.side false := by
  have h₁ := congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) (f.map_bd e n x)
  have h₂ := congrArg (fun r : EndPair E n => r.side false) (chaotic_bd_snd e n (f.toFun x))
  have h₃ := EndPair.bd_side_le (Nat.le_refl n) e (f.toFun x).1.2 false
  exact (h₁.trans (h₂.trans (h₃.trans (E.bd_of_le e ((f.toFun x).1.2.dim_le e))))).symm

/-- Functors to `chaotic E n` are equal if they agree up to dimension `n`. -/
theorem chaotic_hom_ext {f g : Hom C (chaotic E n)}
    (h : ∀ x, C.dim x ≤ n → (f.toFun x).1.2.side false = (g.toFun x).1.2.side false) : f = g := by
  refine Hom.ext (funext fun x => chaotic_ext ?_ fun e => ?_)
  · exact (chaotic_fst f x).trans (chaotic_fst g x).symm
  · have hx : C.dim (C.str.bd e n x) ≤ n := by
      have h₁ := C.dim_bd e n x
      omega
    exact (side_eq_low f x e).trans ((h _ hx).trans (side_eq_low g x e).symm)

theorem toChaotic_ofChaotic (f : Hom C (chaotic E n)) : f.ofChaotic.toChaotic = f :=
  chaotic_hom_ext fun x hx =>
    congrArg (fun F : Hom (C.below (n + 1)) E => F.toFun ⟨x, Nat.lt_succ_of_le hx⟩)
      (ofChaotic_toChaotic f.ofChaotic)

/-- **A functor to `chaotic E n` is a functor to `E` on the arrows of dimension at most `n`.** -/
noncomputable def chaoticEquiv : Hom C (chaotic E n) ≃ Hom (C.below (n + 1)) E where
  toFun f := f.ofChaotic
  invFun F := F.toChaotic
  left_inv := toChaotic_ofChaotic
  right_inv := ofChaotic_toChaotic

variable (E n) in
/-- The functor from `E` that forgets the arrows above `n` up to their ends. -/
noncomputable def intoChaotic : Hom E (chaotic E n) := (E.belowι (n + 1)).toChaotic

/-- **A category without arrows above dimension `n` is contained in `chaotic E n`.** -/
theorem toChaotic_injective {x y : E.carrier} (hx : E.dim x ≤ n) (hy : E.dim y ≤ n)
    (h : (intoChaotic E n).toFun x = (intoChaotic E n).toFun y) : x = y := by
  have h₁ : E.str.src n x = E.str.src n y :=
    congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) h
  exact (E.src_of_le hx).symm.trans (h₁.trans (E.src_of_le hy))

end Functors

/-! ## Fillers -/

/-- **Every sphere of dimension at least `n` in `chaotic E n` has exactly one filler.** -/
theorem exists_fills_chaotic {m : Nat} (hm : n ≤ m) (σ : (chaotic E n).Sphere (m + 1)) :
    ∃ x, (chaotic E n).Fills (m + 1) σ x ∧ ∀ y, (chaotic E n).Fills (m + 1) σ y → y = x := by
  obtain ⟨⟨s, t⟩, hst⟩ := σ
  have ds : s.1.1 = m := (chaotic_dim s).symm.trans (dim_eq_iff.2 hst.1)
  have dt : t.1.1 = m := (chaotic_dim t).symm.trans (dim_eq_iff.2 hst.2.1)
  -- the ends of `s` and `t` below `m` agree
  have key (j : Nat) (hj : j < m) (a : Bool) :
      E.str.bd a j (s.1.2.side a) = E.str.bd a j (t.1.2.side a) := by
    have h₁ : (chaotic E n).str.bd a j s = (chaotic E n).str.bd a j t :=
      match a with
      | false => (hst.2.2 j hj).1
      | true => (hst.2.2 j hj).2
    exact (chaotic_bd_side a j s).symm.trans
      ((congrArg (fun z : (chaotic E n).carrier => z.1.2.side a) h₁).trans (chaotic_bd_side a j t))
  have side_eq (hn : n < m) (a : Bool) : s.1.2.side a = t.1.2.side a :=
    (E.bd_of_le a (s.1.2.dim_le a)).symm.trans ((key n hn a).trans (E.bd_of_le a (t.1.2.dim_le a)))
  let q : EndPair E n := EndPair.glued s.1.2 t.1.2 fun j hj a =>
    (t.1.2.bd_eq j hj a true a).trans
      ((key j (Nat.lt_of_lt_of_le hj hm) a).symm.trans (s.1.2.bd_eq j hj a a false))
  have hq : Fits (m + 1, q) := by
    refine ⟨fun e => ?_, fun h => ?_⟩
    · change E.dim (EndPair.glue s.1.2 t.1.2 e) = min n (m + 1)
      cases e with
      | false =>
        have h₁ : E.dim (EndPair.glue s.1.2 t.1.2 false) = min n s.1.1 := s.2.1 false
        omega
      | true =>
        have h₁ : E.dim (EndPair.glue s.1.2 t.1.2 true) = min n t.1.1 := t.2.1 true
        omega
    · have h' : m + 1 ≤ n := h
      exact absurd h' (by omega)
  -- the two ends of the filler
  have hs (c : Bool) : (EndPair.bd false m q).side c = s.1.2.side c := by
    rcases Nat.lt_or_eq_of_le hm with l | l
    · rw [EndPair.bd_gt l false q]
      cases c with
      | false => rfl
      | true => exact (side_eq l true).symm
    · refine (EndPair.bd_side_le (Nat.le_of_eq l.symm) false q c).trans ?_
      exact (E.src_of_le (Nat.le_trans (s.1.2.dim_le false) hm)).trans (s.2.2 (by omega) false c)
  have ht (c : Bool) : (EndPair.bd true m q).side c = t.1.2.side c := by
    rcases Nat.lt_or_eq_of_le hm with l | l
    · rw [EndPair.bd_gt l true q]
      cases c with
      | false => exact side_eq l false
      | true => rfl
    · refine (EndPair.bd_side_le (Nat.le_of_eq l.symm) true q c).trans ?_
      exact (E.tgt_of_le (Nat.le_trans (t.1.2.dim_le true) hm)).trans (t.2.2 (by omega) true c)
  let x : (chaotic E n).carrier := ⟨(m + 1, q), hq⟩
  have hx₁ : (chaotic E n).str.src m x = s :=
    chaotic_ext ((Nat.min_eq_left (Nat.le_succ m)).trans ds.symm) hs
  have hx₂ : (chaotic E n).str.tgt m x = t :=
    chaotic_ext ((Nat.min_eq_left (Nat.le_succ m)).trans dt.symm) ht
  refine ⟨x, ⟨dim_eq_iff.1 (chaotic_dim x), hx₁, hx₂⟩, fun y hy => ?_⟩
  have y₁ : (chaotic E n).str.src m y = s := hy.2.1
  have y₂ : (chaotic E n).str.tgt m y = t := hy.2.2
  refine chaotic_ext ((chaotic_dim y).symm.trans (dim_eq_iff.2 hy.1)) fun c => ?_
  cases c with
  | false =>
    have h₁ : E.str.src m (y.1.2.side false) = s.1.2.side false :=
      (chaotic_bd_side false m y).symm.trans
        (congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) y₁)
    exact (E.src_of_le (Nat.le_trans (y.1.2.dim_le false) hm)).symm.trans h₁
  | true =>
    have h₁ : E.str.tgt m (y.1.2.side true) = t.1.2.side true :=
      (chaotic_bd_side true m y).symm.trans
        (congrArg (fun z : (chaotic E n).carrier => z.1.2.side true) y₂)
    exact (E.tgt_of_le (Nat.le_trans (y.1.2.dim_le true) hm)).symm.trans h₁

end Chaotic

end NUCat

end HenryConjecture641.Lib

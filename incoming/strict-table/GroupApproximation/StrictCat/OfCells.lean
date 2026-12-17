import GroupApproximation.StrictCat.Pieces

set_option autoImplicit false

/-!
# Diagrams of shapes from a finite table

A `Diagram` asks for a chain map for every pair `p ≤ r` of the poset and for functoriality. Here
both are derived from data on the boundary pairs of a cycle of cells alone.

The device is a marking: every element `b` of a shape has a multiplicity `mark b v` in each `v` of
one common set `V`, and each `b` owns some `v` that occurs once in `b` and in no other element of
the same dimension in its shape. A chain map that respects the markings is then determined by them
(`Fits.unique`). So the maps along two different paths of boundary pairs agree.

* `CellTable`: the data.
* `CellTable.toDiagram`, `CellTable.cycle`: the diagram and the cycle that they give.
* `CellTable.push_eq`: the pushforward of chains, read off from the markings.
-/

open CategoryTheory

namespace Simpson

/-- Cells with a boundary modulo 2, a shape over `E` for every cell, and a marked chain map for every
boundary pair. -/
structure CellTable (E : NUCat.{0}) where
  Q : Type
  [fin : Fintype Q]
  deg : Q → ℕ
  bd : Q → Q → ZMod 2
  ζ : Q → ZMod 2
  bd_deg : ∀ e f, bd e f ≠ 0 → deg f + 1 = deg e
  ζ_deg : ∀ e, ζ e ≠ 0 → deg e = 6
  bd_bd : ∀ e g, ∑ f, bd e f * bd f g = 0
  ends : ∀ e, deg e = 1 → ∑ f, bd e f = 0
  closed : ∀ f, ∑ e, ζ e * bd e f = 0
  shape : Q → DirCx
  good : ∀ e, (shape e).Good
  acyclic : ∀ e, (shape e).Acyclic
  low : ∀ e b, (shape e).dim b ≤ 5
  map : ∀ e, (shape e).nu (good e) ⟶ E
  V : Type
  mark : ∀ e, (shape e).B → V → ℕ
  own : ∀ e, (shape e).B → V
  mark_own : ∀ e b, mark e b (own e b) = 1
  mark_ne : ∀ e b b', (shape e).dim b' = (shape e).dim b → b' ≠ b → mark e b' (own e b) = 0
  step : ∀ e f, bd e f ≠ 0 → ∃ c : DirCx.ChMap (shape f) (shape e),
    (∀ a v, mark f a v = ∑ b, c.c a b * mark e b v) ∧
      c.functor (good f) (good e) ≫ map e = map f

attribute [instance] CellTable.fin

namespace CellTable

variable {E : NUCat.{0}} {T : CellTable E}

/-! ## Marked chain maps -/

/-- The chain map respects the markings and the functors to `E`. -/
def Fits {p r : T.Q} (c : DirCx.ChMap (T.shape p) (T.shape r)) : Prop :=
  (∀ a v, T.mark p a v = ∑ b, c.c a b * T.mark r b v) ∧
    c.functor (T.good p) (T.good r) ≫ T.map r = T.map p

/-- The coefficients can be read off from the markings. -/
theorem Fits.eq_mark {p r : T.Q} {c : DirCx.ChMap (T.shape p) (T.shape r)} (h : Fits c)
    {a : (T.shape p).B} {b : (T.shape r).B} (hd : (T.shape r).dim b = (T.shape p).dim a) :
    c.c a b = T.mark p a (T.own r b) := by
  have h₁ : ∑ b', c.c a b' * T.mark r b' (T.own r b) = c.c a b * T.mark r b (T.own r b) := by
    refine Finset.sum_eq_single b (fun b' _ hb' => ?_) fun hb => absurd (Finset.mem_univ b) hb
    by_cases hz : c.c a b' = 0
    · rw [hz, zero_mul]
    · rw [T.mark_ne r b b' ((c.dim_eq a b' hz).trans hd.symm) hb', mul_zero]
  rw [T.mark_own, mul_one] at h₁
  exact h₁.symm.trans (h.1 a (T.own r b)).symm

theorem Fits.unique {p r : T.Q} {c c' : DirCx.ChMap (T.shape p) (T.shape r)} (h : Fits c)
    (h' : Fits c') : c = c' := by
  refine DirCx.ChMap.ext (funext fun a => funext fun b => ?_)
  by_cases hd : (T.shape r).dim b = (T.shape p).dim a
  · rw [h.eq_mark hd, h'.eq_mark hd]
  · rw [c.c_zero hd, c'.c_zero hd]

theorem fits_refl (p : T.Q) : Fits (DirCx.Incl.refl (T.shape p)).toCh := by
  constructor
  · intro a v
    have h₁ : ∑ b, (if a = b then 1 else 0) * T.mark p b v = T.mark p a v := by
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, one_mul]
      · intro b _ hb
        rw [if_neg fun h => hb h.symm, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    exact h₁.symm
  · have h₂ : (DirCx.Incl.refl (T.shape p)).toCh.functor (T.good p) (T.good p) =
        𝟙 ((T.shape p).nu (T.good p)) := DirCx.Incl.functor_refl (T.good p)
    rw [h₂, Category.id_comp]

theorem Fits.trans {p r s : T.Q} {c : DirCx.ChMap (T.shape p) (T.shape r)}
    {d : DirCx.ChMap (T.shape r) (T.shape s)} (hc : Fits c) (hd : Fits d) :
    Fits (c.trans d) := by
  constructor
  · intro a v
    have h₁ : ∑ b, c.c a b * ∑ b', d.c b b' * T.mark s b' v =
        ∑ b', (∑ b, c.c a b * d.c b b') * T.mark s b' v := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    refine (hc.1 a v).trans (Eq.trans ?_ h₁)
    exact Finset.sum_congr rfl fun b _ => congrArg (c.c a b * ·) (hd.1 b v)
  · rw [DirCx.ChMap.functor_trans c d (T.good p) (T.good r) (T.good s), Category.assoc, hd.2, hc.2]

/-! ## The poset -/

/-- `p` is in the boundary of `r`. -/
def Step (p r : T.Q) : Prop := T.bd r p ≠ 0

theorem deg_of_le {p r : T.Q} (h : Relation.ReflTransGen Step p r) : p = r ∨ T.deg p < T.deg r := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hs ih =>
    have h₁ : T.deg b + 1 = T.deg c := T.bd_deg c b hs
    rcases ih with h₂ | h₂
    · exact Or.inr (by rw [h₂]; omega)
    · exact Or.inr (by omega)

variable (T) in
/-- The order generated by the boundary pairs. -/
instance order : PartialOrder T.Q where
  le := Relation.ReflTransGen Step
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm p r h h' := by
    rcases deg_of_le h with e | e
    · exact e
    · rcases deg_of_le h' with e' | e'
      · exact e'.symm
      · exact absurd e (lt_asymm e')

theorem lt_of_step {p r : T.Q} (h : T.bd r p ≠ 0) : p < r := by
  refine lt_of_le_of_ne (Relation.ReflTransGen.single h) fun e => ?_
  have h₁ := T.bd_deg r p h
  rw [e] at h₁
  omega

theorem exists_fits {p r : T.Q} (h : p ≤ r) :
    ∃ c : DirCx.ChMap (T.shape p) (T.shape r), Fits c := by
  have h' : Relation.ReflTransGen Step p r := h
  clear h
  induction h' with
  | refl => exact ⟨_, fits_refl p⟩
  | @tail b c _ hs ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := T.step c b hs
    have hy' : Fits y := hy
    exact ⟨x.trans y, hx.trans hy'⟩

/-- The chain map of a pair in the order. -/
noncomputable def incl {p r : T.Q} (h : p ≤ r) : DirCx.ChMap (T.shape p) (T.shape r) :=
  Classical.choose (exists_fits h)

theorem fits_incl {p r : T.Q} (h : p ≤ r) : Fits (incl h) := Classical.choose_spec (exists_fits h)

/-! ## The diagram and the cycle -/

variable (T)

/-- The diagram of a table. -/
noncomputable def toDiagram : Diagram E where
  P := T.Q
  fin := T.fin
  ord := T.order
  shape := T.shape
  good := T.good
  acyclic := T.acyclic
  low := T.low
  incl h := incl h
  incl_comp h k := ((fits_incl h).trans (fits_incl k)).unique (fits_incl (h.trans k))
  map := T.map
  incl_map h := (fits_incl h).2

/-- The cycle of a table. -/
noncomputable def cycle : T.toDiagram.CellCycle where
  Q := T.Q
  fin := T.fin
  place e := e
  deg := T.deg
  bd := T.bd
  ζ := T.ζ
  bd_lt e f h := ⟨lt_of_step h, T.bd_deg e f h⟩
  ζ_deg := T.ζ_deg
  bd_bd := T.bd_bd
  ends := T.ends
  closed := T.closed

/-- Families of chains on the shapes of a table. -/
abbrev Chain : Type := ∀ e : T.Q, (T.shape e).B → ZMod 2

/-- The pushforward of a family of chains, read off from the markings. -/
theorem push_eq (m : T.Chain) (e : T.Q) (a : (T.shape e).B) :
    T.cycle.push m e a = ∑ f, T.bd e f * ∑ b, m f b *
      (if (T.shape e).dim a = (T.shape f).dim b then (T.mark f b (T.own e a) : ZMod 2) else 0) := by
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hb : T.bd e f = 0
  · have h₀ : T.cycle.bd e f = 0 := hb
    rw [hb, zero_mul]
    split
    · rw [h₀, zero_mul]
    · rfl
  · have hlt : T.cycle.place f < T.cycle.place e := lt_of_step hb
    rw [dif_pos hlt]
    refine congrArg (T.bd e f * ·) (Finset.sum_congr rfl fun b _ => congrArg (m f b * ·) ?_)
    have hle : (f : T.Q) ≤ e := (lt_of_step hb).le
    change ((incl hle).c b a : ZMod 2) = _
    split
    · rename_i hd
      rw [(fits_incl hle).eq_mark hd]
    · rename_i hd
      rw [(incl hle).c_zero hd, Nat.cast_zero]

/-- It is enough to give a table over every strict cup product. -/
theorem cellCertificate_of_table
    (h : ∀ S : StrictCup, ∃ (T : CellTable S.E) (m w : T.Chain),
      T.cycle.Fills (S.fst T.toDiagram) m w ∧ T.cycle.value (S.snd T.toDiagram) w = 1) :
    CellCertificate := fun S => by
  obtain ⟨T, m, w, h₁, h₂⟩ := h S
  exact ⟨T.toDiagram, T.cycle, m, w, h₁, h₂⟩

end CellTable

end Simpson

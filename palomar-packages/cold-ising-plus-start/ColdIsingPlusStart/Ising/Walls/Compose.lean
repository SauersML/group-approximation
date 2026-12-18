/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Walls.Defs

/-!
# Interfaces and walls, second part: every family comes from exactly one configuration

A family consists of a base `b₀`, which has only infinite walls, and finitely many standard walls,
all with disjoint sets of vertices.  `compose b₀ F` puts it together: at each cell at most one
member of the family is irregular, and it is shifted by the sum of the heights of the others.

* `config_of_family`: the result is a configuration, and taken apart again it gives back the base
  and the family.
* `bad_compose`, `isWall_compose`: its bad pieces and its walls are those of the members.
* `family_of_config`: a configuration taken apart gives a family, and this family
  put together gives back the configuration.
* `decomposition`: both together, as a bijection between configurations and families.
* `existsUnique_config`: with the flat ground state, every finite set of standard walls with
  disjoint sets of vertices is the set of the standard walls of exactly one configuration.
* `compose_eq_shift_erase`, `exists_shift_erase`: what changes if one standard wall is removed.

The proof of uniqueness compares heights.  The height of a column is defined for irregular columns
too, and a shift by `t` adds `t` to it.  If two configurations have the same ground state and the
same bad pieces, and near each wall one is a shift of the other, then the difference of their
heights does not change across any face, so it is zero (`config_ext`).  No order of the walls is
needed, and no planar topology.

This description of interfaces is due to R. Dobrushin (1972).  The first part is used only through
the hypothesis `P : Facts k`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls.Compose

open scoped Classical

variable {k : ℕ}

/-! ## Columns and their heights -/

theorem flat_of_lt {t z : ℤ} (h : z < t) : flat t z = 1 := ite_eq_left h

theorem flat_of_le {t z : ℤ} (h : t ≤ z) : flat t z = 0 := ite_eq_right (not_lt.2 h)

theorem isColumn_flat (t : ℤ) : IsColumn (flat t) :=
  ⟨fun z ↦ (lt_or_ge z t).elim (fun h ↦ Or.inr (flat_of_lt h)) fun h ↦ Or.inl (flat_of_le h),
    ⟨t, fun _ h ↦ flat_of_lt h⟩, ⟨t, fun _ h ↦ flat_of_le h⟩⟩

theorem isColumn_shift {a : Col} (ha : IsColumn a) (t : ℤ) : IsColumn (shift t a) := by
  obtain ⟨m, hm⟩ := ha.below
  obtain ⟨n, hn⟩ := ha.above
  exact ⟨fun z ↦ ha.zero_or_one (z - t), ⟨m + t, fun z hz ↦ hm (z - t) (by omega)⟩,
    ⟨n + t, fun z hz ↦ hn (z - t) (by omega)⟩⟩

theorem flat_sub (t z : ℤ) : flat 0 (z - t) = flat t z := by
  by_cases h : z < t
  · rw [flat_of_lt h, flat_of_lt (by omega)]
  · rw [flat_of_le (not_lt.1 h), flat_of_le (by omega)]

theorem shift_zero (a : Col) : shift 0 a = a := by
  funext z
  exact congrArg a (sub_zero z)

theorem shift_shift (s t : ℤ) (a : Col) : shift s (shift t a) = shift (t + s) a := by
  funext z
  have h : z - s - t = z - (t + s) := by ring
  exact congrArg a h

theorem shift_inj {t : ℤ} {a b : Col} (h : shift t a = shift t b) : a = b := by
  have h1 := congrArg (shift (-t)) h
  rwa [shift_shift, shift_shift, add_neg_cancel, shift_zero, shift_zero] at h1

/-- A column differs from `flat 0` at finitely many heights only. -/
theorem finite_support {a : Col} (ha : IsColumn a) : (Function.support (a - flat 0)).Finite := by
  obtain ⟨m, hm⟩ := ha.below
  obtain ⟨n, hn⟩ := ha.above
  refine (Set.finite_Icc (min m 0) (max n 0)).subset fun z hz ↦ ?_
  by_contra hcon
  refine Function.mem_support.1 hz ?_
  show a z - flat 0 z = 0
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcon
  rcases hcon with h | h
  · rw [hm z (lt_of_lt_of_le h (min_le_left m 0)),
      flat_of_lt (lt_of_lt_of_le h (min_le_right m 0)), sub_self]
  · rw [hn z (le_trans (le_max_left n 0) h.le), flat_of_le (le_trans (le_max_right n 0) h.le),
      sub_self]

theorem height_flat (h : ℤ) : height (flat h) = h := by
  have e1 : height (flat h) = ∑ᶠ z, (flat h z - flat 0 z) := rfl
  rcases le_total 0 h with hh | hh
  · have e : ∀ z, flat h z - flat 0 z = if z ∈ Finset.Ico 0 h then (1 : ℤ) else 0 := by
      intro z
      simp only [flat, Finset.mem_Ico]
      split_ifs <;> omega
    have s : (Function.support fun z : ℤ ↦ if z ∈ Finset.Ico 0 h then (1 : ℤ) else 0) ⊆
        ↑(Finset.Ico 0 h) := by
      intro z hz
      by_contra hcon
      exact Function.mem_support.1 hz (ite_eq_right fun h' ↦ hcon (Finset.mem_coe.2 h'))
    have t : ∑ z ∈ Finset.Ico 0 h, (if z ∈ Finset.Ico 0 h then (1 : ℤ) else 0) =
        ∑ _z ∈ Finset.Ico 0 h, (1 : ℤ) := Finset.sum_congr rfl fun _ hz ↦ ite_eq_left hz
    rw [e1, finsum_congr e, finsum_eq_sum_of_support_subset _ s, t, Finset.sum_const, Int.card_Ico,
      nsmul_eq_mul, mul_one]
    omega
  · have e : ∀ z, flat h z - flat 0 z = if z ∈ Finset.Ico h 0 then (-1 : ℤ) else 0 := by
      intro z
      simp only [flat, Finset.mem_Ico]
      split_ifs <;> omega
    have s : (Function.support fun z : ℤ ↦ if z ∈ Finset.Ico h 0 then (-1 : ℤ) else 0) ⊆
        ↑(Finset.Ico h 0) := by
      intro z hz
      by_contra hcon
      exact Function.mem_support.1 hz (ite_eq_right fun h' ↦ hcon (Finset.mem_coe.2 h'))
    have t : ∑ z ∈ Finset.Ico h 0, (if z ∈ Finset.Ico h 0 then (-1 : ℤ) else 0) =
        ∑ _z ∈ Finset.Ico h 0, (-1 : ℤ) := Finset.sum_congr rfl fun _ hz ↦ ite_eq_left hz
    rw [e1, finsum_congr e, finsum_eq_sum_of_support_subset _ s, t, Finset.sum_const, Int.card_Ico,
      nsmul_eq_mul, mul_neg_one]
    omega

/-- A shift by `t` adds `t` to the height, also if the column is irregular. -/
theorem height_shift {a : Col} (ha : IsColumn a) (t : ℤ) : height (shift t a) = height a + t := by
  have e1 : height (shift t a) = ∑ᶠ z, (a (z - t) - flat 0 z) := rfl
  have e : ∀ z, a (z - t) - flat 0 z =
      (a (z - t) - flat 0 (z - t)) + (flat t z - flat 0 z) := by
    intro z
    rw [flat_sub]
    ring
  have hinj : Function.Injective fun z : ℤ ↦ z - t := by
    intro x y h
    have h' : x - t = y - t := h
    omega
  have h1 : (Function.support fun z : ℤ ↦ a (z - t) - flat 0 (z - t)).Finite :=
    ((finite_support ha).preimage hinj.injOn).subset fun _ hz ↦ hz
  have h2 : (Function.support fun z : ℤ ↦ flat t z - flat 0 z).Finite :=
    (finite_support (isColumn_flat t)).subset fun _ hz ↦ hz
  have h3 : (∑ᶠ z, (a (z - t) - flat 0 (z - t))) = height a :=
    finsum_comp_equiv (f := fun z : ℤ ↦ a z - flat 0 z) (Equiv.subRight t)
  have h4 : (∑ᶠ z, (flat t z - flat 0 z)) = t := height_flat t
  have h5 : (∑ᶠ z, ((a (z - t) - flat 0 (z - t)) + (flat t z - flat 0 z))) =
      (∑ᶠ z, (a (z - t) - flat 0 (z - t))) + ∑ᶠ z, (flat t z - flat 0 z) :=
    finsum_add_distrib h1 h2
  rw [e1, finsum_congr e, h5, h3, h4]

theorem regular_shift (P : Facts k) {t : ℤ} {a : Col} : Regular (shift t a) ↔ Regular a := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h - t, shift_inj (t := t) ?_⟩
    rw [e, P.shift_flat, sub_add_cancel]
  · rintro ⟨h, rfl⟩
    exact ⟨h + t, P.shift_flat t h⟩

/-! ## Near a wall -/

theorem vset_mono {w w' : Set (Piece k)} (h : w ⊆ w') : vset w ⊆ vset w' := by
  rintro v ⟨p, hp, hv⟩
  exact ⟨p, h hp, hv⟩

theorem near_mono {w w' : Set (Piece k)} (h : w ⊆ w') : near w ⊆ near w' := by
  rintro x ⟨v, hv, hxv⟩
  exact ⟨v, vset_mono h hv, hxv⟩

theorem near_of_irregular (P : Facts k) {b : Cell k → Col} {x : Cell k} (h : ¬ Regular (b x)) :
    x ∈ near (bad b) :=
  P.near_cell (w := bad b) (x := x) h

/-- Near a piece there is a cell. -/
theorem exists_near (P : Facts k) {w : Set (Piece k)} {p : Piece k} (hp : p ∈ w) :
    ∃ x, x ∈ near w := by
  cases p with
  | cell x => exact ⟨x, P.near_cell hp⟩
  | face x i => exact ⟨x, (P.near_face hp).1⟩

/-- Near a set that has no vertex in common with the bad pieces of `b`, the columns of `b` are
regular. -/
theorem regular_of_near {b : Cell k → Col} {w : Set (Piece k)}
    (h : Disjoint (vset (bad b)) (vset w)) {x : Cell k} (hx : x ∈ near w) : Regular (b x) := by
  obtain ⟨v, hv, hxv⟩ := hx
  by_contra hcon
  exact Set.disjoint_left.1 h ⟨Piece.cell x, hcon, hxv⟩ hv

/-- Near a wall that has no vertex in common with the bad pieces of `b`, the columns of `b` are all
equal. -/
theorem eq_of_near (P : Facts k) {S w : Set (Piece k)} (hw : IsWall S w) {b : Cell k → Col}
    (h : Disjoint (vset (bad b)) (vset w)) {x y : Cell k} (hx : x ∈ near w) (hy : y ∈ near w) :
    b x = b y := by
  refine P.const_near (f := b) hw (fun z i _ hv hvw ↦ ?_) x hx y hy
  by_contra hcon
  exact Set.disjoint_left.1 h ⟨Piece.face z i, hcon, hv⟩ hvw

/-! ## Walls of a set and of a part of it -/

theorem wall_subset_of_closed {S w C : Set (Piece k)} (hw : IsWall S w)
    (hC : ∀ q r, Linked S q r → (q ∈ C ↔ r ∈ C)) {p : Piece k} (hp : p ∈ w) (hpC : p ∈ C) :
    w ⊆ C := by
  obtain ⟨p₀, -, rfl⟩ := hw
  have key : ∀ q, Relation.ReflTransGen (Linked S) p₀ q → (p₀ ∈ C ↔ q ∈ C) := by
    intro q hq
    induction hq with
    | refl => exact Iff.rfl
    | tail _ h ih => exact ih.trans (hC _ _ h)
  intro q hq
  exact (key q hq).1 ((key p hp).2 hpC)

/-- Let `S'` be a part of `S` such that no piece in `S` outside `S'` has a vertex in common with a
piece in `S'`.  Then a wall of `S` and a wall of `S'` with a common piece are equal. -/
theorem wall_eq (P : Facts k) {S S' w w' : Set (Piece k)} (hw : IsWall S w) (hw' : IsWall S' w')
    (hS : S' ⊆ S)
    (hsep : ∀ q ∈ S', ∀ r ∈ S, ∀ v, v ∈ q.verts → v ∈ r.verts → r ∈ S') {p : Piece k}
    (hp : p ∈ w) (hp' : p ∈ w') : w = w' := by
  refine Set.Subset.antisymm ?_ ?_
  · refine wall_subset_of_closed hw ?_ hp hp'
    rintro q r ⟨hq, hr, v, hqv, hrv⟩
    constructor
    · intro h
      exact P.mem_wall hw' (hsep q (P.subset hw' h) r hr v hqv hrv) hrv ⟨q, h, hqv⟩
    · intro h
      exact P.mem_wall hw' (hsep r (P.subset hw' h) q hq v hrv hqv) hqv ⟨r, h, hrv⟩
  · refine wall_subset_of_closed hw' ?_ hp' hp
    rintro q r ⟨hq, hr, v, hqv, hrv⟩
    constructor
    · intro h
      exact P.mem_wall hw (hS hr) hrv ⟨q, h, hqv⟩
    · intro h
      exact P.mem_wall hw (hS hq) hqv ⟨r, h, hrv⟩

theorem wall_unique (P : Facts k) {S w w' : Set (Piece k)} (hw : IsWall S w) (hw' : IsWall S w')
    {p : Piece k} (hp : p ∈ w) (hp' : p ∈ w') : w = w' :=
  wall_eq P hw hw' (fun _ h ↦ h) (fun _ _ _ hr _ _ _ ↦ hr) hp hp'

/-- A standard wall has only one wall. -/
theorem eq_bad (P : Facts k) {b : Cell k → Col} (hb : IsStandard b) {w : Set (Piece k)}
    (hw : IsWall (bad b) w) : w = bad b := by
  obtain ⟨p, hp⟩ := P.nonempty hw
  exact wall_unique P hw hb.wall hp (P.subset hw hp)

/-- A configuration with the flat ground state has only finitely many bad pieces. -/
theorem finite_bad {b : Cell k → Col} (hb : IsConfig 0 b) : (bad b).Finite := by
  have hA : {x | b x ≠ flat 0}.Finite := hb.finite
  have h1 : (Piece.cell '' {x | b x ≠ flat 0} ∪ ⋃ i : Fin k,
      ((fun x ↦ Piece.face x i) '' {x | b x ≠ flat 0} ∪
        (fun x ↦ Piece.face (x - dir i) i) '' {x | b x ≠ flat 0})).Finite :=
    (hA.image _).union (Set.finite_iUnion fun i ↦ (hA.image _).union (hA.image _))
  refine h1.subset fun p hp ↦ ?_
  cases p with
  | cell x =>
    have hp' : ¬ Regular (b x) := hp
    exact Or.inl ⟨x, fun h ↦ hp' ⟨0, h⟩, rfl⟩
  | face x i =>
    have hp' : b x ≠ b (x + dir i) := hp
    refine Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩)
    by_cases h : b x = flat 0
    · refine Or.inr ⟨x + dir i, fun h' ↦ hp' (h.trans h'.symm), ?_⟩
      show Piece.face (x + dir i - dir i) i = Piece.face x i
      rw [add_sub_cancel_right]
    · exact Or.inl ⟨x, h, rfl⟩

/-! ## Two configurations that agree near each wall up to a shift -/

/-- **Comparison.**  Two configurations with the same ground state and the same bad pieces are equal
if near each wall one of them is a vertical shift of the other. -/
theorem config_ext (P : Facts k) {g : Cell k → ℤ} {c c' : Cell k → Col} (hc : IsConfig g c)
    (hc' : IsConfig g c') (hbad : bad c = bad c')
    (h : ∀ w, IsWall (bad c) w → ∃ t, ∀ x ∈ near w, c' x = shift t (c x)) : c = c' := by
  have hH : (fun x ↦ height (c x) - height (c' x)) = fun _ ↦ (0 : ℤ) := by
    refine P.eq_of_diff ?_ ?_ ?_
    · refine (hc.finite.union hc'.finite).subset fun x hx ↦ ?_
      by_contra hcon
      have h1 : c x = flat (g x) := not_not.1 fun h2 ↦ hcon (Or.inl h2)
      have h3 : c' x = flat (g x) := not_not.1 fun h2 ↦ hcon (Or.inr h2)
      refine Function.mem_support.1 hx ?_
      show height (c x) - height (c' x) = 0
      rw [h1, h3, sub_self]
    · exact Set.finite_empty.subset fun _ hx ↦ (Function.mem_support.1 hx rfl).elim
    · funext x i
      show (height (c (x + dir i)) - height (c' (x + dir i))) - (height (c x) - height (c' x)) =
        (0 : ℤ) - 0
      by_cases hx : c x = c (x + dir i)
      · have hx' : c' x = c' (x + dir i) := by
          by_contra hcon
          have h1 : Piece.face x i ∈ bad c' := hcon
          rw [← hbad] at h1
          exact h1 hx
        rw [← hx, ← hx']
        ring
      · obtain ⟨w, hw, hxw⟩ := P.exists_wall (S := bad c) (p := Piece.face x i) hx
        obtain ⟨t, ht⟩ := h w hw
        have h1 := P.near_face hxw
        rw [ht _ h1.1, ht _ h1.2, height_shift (hc.column _), height_shift (hc.column _)]
        ring
  have hH' : ∀ x, height (c x) = height (c' x) := fun x ↦ sub_eq_zero.1 (congrFun hH x)
  funext x
  by_cases hx : Regular (c x)
  · have hx' : Regular (c' x) := by
      by_contra hcon
      have h1 : Piece.cell x ∈ bad c' := hcon
      rw [← hbad] at h1
      exact h1 hx
    have h1 := hH' x
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hx'
    rw [hm, hn, height_flat, height_flat] at h1
    rw [hm, hn, h1]
  · obtain ⟨w, hw, hxw⟩ := P.exists_wall (S := bad c) (p := Piece.cell x) hx
    obtain ⟨t, ht⟩ := h w hw
    have h1 := ht x (P.near_cell hxw)
    have h2 := hH' x
    rw [h1, height_shift (hc.column x)] at h2
    have h3 : t = 0 := by omega
    rw [h1, h3, shift_zero]

/-! ## The members of a family -/

section Family

variable {g : Cell k → ℤ} {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}

theorem apart_insert (hb : IsFamily g b₀ F) {b b' : Cell k → Col} (h : b ∈ insert b₀ F)
    (h' : b' ∈ insert b₀ F) (hne : b ≠ b') : Disjoint (vset (bad b)) (vset (bad b')) := by
  rcases Finset.mem_insert.1 h with e | h1
  · rcases Finset.mem_insert.1 h' with e' | h2
    · exact absurd (e.trans e'.symm) hne
    · rw [e]
      exact hb.apart_base b' h2
  · rcases Finset.mem_insert.1 h' with e' | h2
    · rw [e']
      exact (hb.apart_base b h1).symm
    · exact hb.apart b h1 b' h2 hne

theorem column_of_mem (hb : IsFamily g b₀ F) {b : Cell k → Col} (h : b ∈ insert b₀ F)
    (x : Cell k) : IsColumn (b x) := by
  rcases Finset.mem_insert.1 h with e | h1
  · rw [e]
    exact hb.config.column x
  · exact (hb.standard b h1).config.column x

/-- Near the bad pieces of one member, the others are regular. -/
theorem regular_other (hb : IsFamily g b₀ F) {b b' : Cell k → Col} (h : b ∈ insert b₀ F)
    (h' : b' ∈ insert b₀ F) (hne : b' ≠ b) {x : Cell k} (hx : x ∈ near (bad b)) :
    Regular (b' x) :=
  regular_of_near (apart_insert hb h' h hne) hx

theorem notMem_base (P : Facts k) (hb : IsFamily g b₀ F) : b₀ ∉ F := by
  intro h
  obtain ⟨p, hp⟩ := P.nonempty (hb.standard b₀ h).wall
  obtain ⟨_, _, hv, -⟩ := exists_near P hp
  exact Set.disjoint_left.1 (hb.apart_base b₀ h) hv hv

/-- Sets of pieces without a common vertex have no common piece. -/
theorem disjoint_of_vset (P : Facts k) {w w' : Set (Piece k)} (h : Disjoint (vset w) (vset w')) :
    Disjoint w w' := by
  refine Set.disjoint_left.2 fun p hp hp' ↦ ?_
  obtain ⟨_, _, ⟨q, hq, hv⟩, -⟩ := exists_near P (Set.mem_singleton p)
  have e : q = p := hq
  rw [e] at hv
  exact Set.disjoint_left.1 h ⟨p, hp, hv⟩ ⟨p, hp', hv⟩

/-! ## The formula for the composition -/

theorem compose_of_regular {x : Cell k} (h : ∀ b ∈ insert b₀ F, Regular (b x)) :
    compose b₀ F x = flat (∑ b ∈ insert b₀ F, height (b x)) := by
  have h1 : ¬ ∃ b ∈ insert b₀ F, ¬ Regular (b x) := by
    rintro ⟨b, hbF, hreg⟩
    exact hreg (h b hbF)
  exact dite_eq_right h1

theorem compose_of_exists {x : Cell k} (h : ∃ b ∈ insert b₀ F, ¬ Regular (b x)) :
    compose b₀ F x = shift (∑ b ∈ (insert b₀ F).erase h.choose, height (b x)) (h.choose x) :=
  dite_eq_left h

/-- If all members but `b` are regular at `x`, then the column at `x` is that of `b`, shifted by the
sum of the heights of the others.  Here `b` itself may be regular or not. -/
theorem compose_of_mem (P : Facts k) {b : Cell k → Col} {x : Cell k} (hbF : b ∈ insert b₀ F)
    (h : ∀ b' ∈ insert b₀ F, b' ≠ b → Regular (b' x)) :
    compose b₀ F x = shift (∑ b' ∈ (insert b₀ F).erase b, height (b' x)) (b x) := by
  by_cases hreg : Regular (b x)
  · have h1 : ∀ b' ∈ insert b₀ F, Regular (b' x) := by
      intro b' hb'
      by_cases e : b' = b
      · rw [e]
        exact hreg
      · exact h b' hb' e
    have h2 : ∑ b' ∈ insert b₀ F, height (b' x) =
        height (b x) + ∑ b' ∈ (insert b₀ F).erase b, height (b' x) :=
      (Finset.add_sum_erase _ (fun b' : Cell k → Col ↦ height (b' x)) hbF).symm
    obtain ⟨m, hm⟩ := hreg
    rw [compose_of_regular h1, h2, hm, height_flat, P.shift_flat]
  · have hex : ∃ b' ∈ insert b₀ F, ¬ Regular (b' x) := ⟨b, hbF, hreg⟩
    have e : hex.choose = b := by
      by_contra hne
      exact hex.choose_spec.2 (h _ hex.choose_spec.1 hne)
    rw [compose_of_exists hex, e]

theorem compose_near_bad (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col}
    (hbF : b ∈ insert b₀ F) {x : Cell k} (hx : x ∈ near (bad b)) :
    compose b₀ F x = shift (∑ b' ∈ (insert b₀ F).erase b, height (b' x)) (b x) :=
  compose_of_mem P hbF fun _ hb' hne ↦ regular_other hb hbF hb' hne hx

/-- **Near a wall of one member** the composition is this member, shifted by one number. -/
theorem exists_shift_compose (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col}
    (hbF : b ∈ insert b₀ F) {w : Set (Piece k)} (hw : IsWall (bad b) w) :
    ∃ t, ∀ x ∈ near w, compose b₀ F x = shift t (b x) := by
  obtain ⟨p, hp⟩ := P.nonempty hw
  obtain ⟨y, hy⟩ := exists_near P hp
  refine ⟨∑ b' ∈ (insert b₀ F).erase b, height (b' y), fun x hx ↦ ?_⟩
  have h1 : ∑ b' ∈ (insert b₀ F).erase b, height (b' x) =
      ∑ b' ∈ (insert b₀ F).erase b, height (b' y) := by
    refine Finset.sum_congr rfl fun b' hb' ↦ ?_
    have h2 := Finset.mem_erase.1 hb'
    have h3 : Disjoint (vset (bad b')) (vset w) :=
      (apart_insert hb h2.2 hbF h2.1).mono_right (vset_mono (P.subset hw))
    rw [eq_of_near P hw h3 hx hy]
  rw [compose_near_bad P hb hbF (near_mono (P.subset hw) hx), h1]

/-- Heights add up. -/
theorem height_compose (P : Facts k) (hb : IsFamily g b₀ F) (x : Cell k) :
    height (compose b₀ F x) = ∑ b ∈ insert b₀ F, height (b x) := by
  by_cases h : ∃ b ∈ insert b₀ F, ¬ Regular (b x)
  · obtain ⟨b, hbF, hreg⟩ := h
    rw [compose_near_bad P hb hbF (near_of_irregular P hreg),
      height_shift (column_of_mem hb hbF x)]
    exact Finset.add_sum_erase _ (fun b' : Cell k → Col ↦ height (b' x)) hbF
  · have h1 : ∀ b ∈ insert b₀ F, Regular (b x) :=
      fun b hbF ↦ not_not.1 fun h2 ↦ h ⟨b, hbF, h2⟩
    rw [compose_of_regular h1, height_flat]

/-- If no member changes between two cells, the composition does not change either. -/
theorem compose_congr (P : Facts k) (hb : IsFamily g b₀ F) {x y : Cell k}
    (h : ∀ b ∈ insert b₀ F, b x = b y) : compose b₀ F x = compose b₀ F y := by
  by_cases hreg : ∃ b ∈ insert b₀ F, ¬ Regular (b x)
  · obtain ⟨b, hbF, h1⟩ := hreg
    have h2 : ¬ Regular (b y) := by
      rw [← h b hbF]
      exact h1
    have h3 : ∑ b' ∈ (insert b₀ F).erase b, height (b' x) =
        ∑ b' ∈ (insert b₀ F).erase b, height (b' y) :=
      Finset.sum_congr rfl fun b' hb' ↦ by rw [h b' (Finset.mem_of_mem_erase hb')]
    rw [compose_near_bad P hb hbF (near_of_irregular P h1),
      compose_near_bad P hb hbF (near_of_irregular P h2), h b hbF, h3]
  · have h1 : ∀ b ∈ insert b₀ F, Regular (b x) :=
      fun b hbF ↦ not_not.1 fun h2 ↦ hreg ⟨b, hbF, h2⟩
    have h2 : ∀ b ∈ insert b₀ F, Regular (b y) := by
      intro b hbF
      rw [← h b hbF]
      exact h1 b hbF
    have h3 : ∑ b ∈ insert b₀ F, height (b x) = ∑ b ∈ insert b₀ F, height (b y) :=
      Finset.sum_congr rfl fun b hbF ↦ by rw [h b hbF]
    rw [compose_of_regular h1, compose_of_regular h2, h3]

/-! ## The bad pieces and the walls of the composition -/

/-- The bad pieces of the composition are those of the members. -/
theorem mem_bad_compose (P : Facts k) (hb : IsFamily g b₀ F) {p : Piece k} :
    p ∈ bad (compose b₀ F) ↔ ∃ b ∈ insert b₀ F, p ∈ bad b := by
  cases p with
  | cell x =>
    constructor
    · intro h
      have h' : ¬ Regular (compose b₀ F x) := h
      by_contra hcon
      exact h' ⟨_, compose_of_regular fun b hbF ↦ not_not.1 fun h1 ↦ hcon ⟨b, hbF, h1⟩⟩
    · rintro ⟨b, hbF, h⟩
      have h' : ¬ Regular (b x) := h
      show ¬ Regular (compose b₀ F x)
      rw [compose_near_bad P hb hbF (near_of_irregular P h'), regular_shift P]
      exact h'
  | face x i =>
    constructor
    · intro h
      have h' : compose b₀ F x ≠ compose b₀ F (x + dir i) := h
      by_contra hcon
      exact h' (compose_congr P hb fun b hbF ↦ not_not.1 fun h1 ↦ hcon ⟨b, hbF, h1⟩)
    · rintro ⟨b, hbF, h⟩
      have h' : b x ≠ b (x + dir i) := h
      show compose b₀ F x ≠ compose b₀ F (x + dir i)
      obtain ⟨w, hw, hxw⟩ := P.exists_wall h
      obtain ⟨t, ht⟩ := exists_shift_compose P hb hbF hw
      have h1 := P.near_face hxw
      rw [ht _ h1.1, ht _ h1.2]
      exact fun h2 ↦ h' (shift_inj h2)

theorem bad_subset_compose (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col}
    (hbF : b ∈ insert b₀ F) : bad b ⊆ bad (compose b₀ F) :=
  fun _ hp ↦ (mem_bad_compose P hb).2 ⟨b, hbF, hp⟩

theorem mem_bad_of_common (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col}
    (hbF : b ∈ insert b₀ F) :
    ∀ q ∈ bad b, ∀ r ∈ bad (compose b₀ F), ∀ v, v ∈ q.verts → v ∈ r.verts → r ∈ bad b := by
  intro q hq r hr v hqv hrv
  obtain ⟨b', hbF', hr'⟩ := (mem_bad_compose P hb).1 hr
  by_cases e : b' = b
  · rw [← e]
    exact hr'
  · exact (Set.disjoint_left.1 (apart_insert hb hbF' hbF e) ⟨r, hr', hrv⟩ ⟨q, hq, hqv⟩).elim

/-- **The walls of the composition** are the walls of the members. -/
theorem wall_compose (P : Facts k) (hb : IsFamily g b₀ F) {w : Set (Piece k)} :
    IsWall (bad (compose b₀ F)) w ↔ ∃ b ∈ insert b₀ F, IsWall (bad b) w := by
  constructor
  · intro hw
    obtain ⟨p, hp⟩ := P.nonempty hw
    obtain ⟨b, hbF, hpb⟩ := (mem_bad_compose P hb).1 (P.subset hw hp)
    obtain ⟨w', hw', hp'⟩ := P.exists_wall hpb
    refine ⟨b, hbF, ?_⟩
    rw [wall_eq P hw hw' (bad_subset_compose P hb hbF) (mem_bad_of_common P hb hbF) hp hp']
    exact hw'
  · rintro ⟨b, hbF, hw⟩
    obtain ⟨p, hp⟩ := P.nonempty hw
    obtain ⟨w', hw', hp'⟩ := P.exists_wall (bad_subset_compose P hb hbF (P.subset hw hp))
    rw [← wall_eq P hw' hw (bad_subset_compose P hb hbF) (mem_bad_of_common P hb hbF) hp' hp]
    exact hw'

/-- The finite walls of the composition are the standard walls of the family. -/
theorem finite_wall_compose (P : Facts k) (hb : IsFamily g b₀ F) {w : Set (Piece k)} :
    (IsWall (bad (compose b₀ F)) w ∧ w.Finite) ↔ ∃ b ∈ F, bad b = w := by
  constructor
  · rintro ⟨hw, hfin⟩
    obtain ⟨b, hbF, hwb⟩ := (wall_compose P hb).1 hw
    rcases Finset.mem_insert.1 hbF with e | h
    · rw [e] at hwb
      exact absurd hfin (hb.infinite w hwb)
    · exact ⟨b, h, (eq_bad P (hb.standard b h) hwb).symm⟩
  · rintro ⟨b, hbF, rfl⟩
    exact ⟨(wall_compose P hb).2 ⟨b, Finset.mem_insert_of_mem hbF, (hb.standard b hbF).wall⟩,
      finite_bad (hb.standard b hbF).config⟩

theorem fewWalls_compose (P : Facts k) (hb : IsFamily g b₀ F) : FewWalls (compose b₀ F) := by
  have h : {w | IsWall (bad (compose b₀ F)) w ∧ w.Finite} ⊆ ↑(F.image bad) := by
    intro w hw
    obtain ⟨b, hbF, e⟩ := (finite_wall_compose P hb).1 hw
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, hbF, e⟩)
  exact (F.image bad).finite_toSet.subset h

/-- **The composition is a configuration** with the ground state of the base. -/
theorem isConfig_compose (P : Facts k) (hb : IsFamily g b₀ F) : IsConfig g (compose b₀ F) where
  column x := by
    by_cases h : ∃ b ∈ insert b₀ F, ¬ Regular (b x)
    · obtain ⟨b, hbF, hreg⟩ := h
      rw [compose_near_bad P hb hbF (near_of_irregular P hreg)]
      exact isColumn_shift (column_of_mem hb hbF x) _
    · have h1 : ∀ b ∈ insert b₀ F, Regular (b x) :=
        fun b hbF ↦ not_not.1 fun h2 ↦ h ⟨b, hbF, h2⟩
      rw [compose_of_regular h1]
      exact isColumn_flat _
  finite := by
    have h1 : (⋃ b ∈ (F : Set (Cell k → Col)), {x | b x ≠ flat 0}).Finite :=
      F.finite_toSet.biUnion fun b hbF ↦ (hb.standard b (Finset.mem_coe.1 hbF)).config.finite
    refine (hb.config.finite.union h1).subset fun x hx ↦ ?_
    have hx' : compose b₀ F x ≠ flat (g x) := hx
    by_contra hcon
    have h2 : b₀ x = flat (g x) := not_not.1 fun h3 ↦ hcon (Or.inl h3)
    have h4 : ∀ b ∈ F, b x = flat 0 := fun b hbF ↦ not_not.1 fun h3 ↦
      hcon (Or.inr (Set.mem_iUnion₂.2 ⟨b, Finset.mem_coe.2 hbF, h3⟩))
    have h5 : ∀ b ∈ insert b₀ F, Regular (b x) := by
      intro b hbF
      rcases Finset.mem_insert.1 hbF with e | h
      · rw [e]
        exact ⟨_, h2⟩
      · exact ⟨_, h4 b h⟩
    have h6 : ∑ b ∈ F, height (b x) = 0 :=
      Finset.sum_eq_zero fun b hbF ↦ by rw [h4 b hbF, height_flat]
    refine hx' ?_
    rw [compose_of_regular h5, Finset.sum_insert (notMem_base P hb), h6, h2, height_flat, add_zero]

/-! ## First together, then apart -/

theorem single_compose (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col} (hbF : b ∈ F) :
    single (compose b₀ F) (bad b) = b := by
  have ha := isConfig_compose P hb
  obtain ⟨hw, hfin⟩ := (finite_wall_compose P hb).2 ⟨b, hbF, rfl⟩
  have hs := hb.standard b hbF
  obtain ⟨t, ht⟩ := exists_shift_compose P hb (Finset.mem_insert_of_mem hbF) hs.wall
  symm
  refine config_ext P hs.config (P.standard_single ha hw hfin).config
    (P.bad_single ha hw hfin).symm fun w hwb ↦ ?_
  have e : w = bad b := eq_bad P hs hwb
  rw [e]
  refine ⟨t - level (compose b₀ F) (bad b), fun x hx ↦ ?_⟩
  refine shift_inj (t := level (compose b₀ F) (bad b)) ?_
  rw [← P.eq_shift ha hw hfin x hx, ht x hx, shift_shift, sub_add_cancel]

/-- **The standard walls of the composition** are the given ones. -/
theorem family_compose (P : Facts k) (hb : IsFamily g b₀ F) : family (compose b₀ F) = F := by
  have hfw := fewWalls_compose P hb
  ext b
  rw [family, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨b, hbF, rfl⟩ := (finite_wall_compose P hb).1 ((P.mem_finWalls hfw).1 hw)
    rw [single_compose P hb hbF]
    exact hbF
  · intro hbF
    exact ⟨bad b, (P.mem_finWalls hfw).2 ((finite_wall_compose P hb).2 ⟨b, hbF, rfl⟩),
      single_compose P hb hbF⟩

theorem bad_rest_compose (P : Facts k) (hb : IsFamily g b₀ F) :
    bad (rest (compose b₀ F)) = bad b₀ := by
  have ha := isConfig_compose P hb
  have hfw := fewWalls_compose P hb
  refine Set.Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
    obtain ⟨hwa, hinf⟩ := (P.wall_rest ha hfw).1 hw
    obtain ⟨b, hbF, hwb⟩ := (wall_compose P hb).1 hwa
    rcases Finset.mem_insert.1 hbF with e | h
    · rw [← e]
      exact P.subset hwb hpw
    · exact absurd ((finite_bad (hb.standard b h).config).subset (P.subset hwb)) hinf
  · obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
    have hwa := (wall_compose P hb).2 ⟨b₀, Finset.mem_insert_self b₀ F, hw⟩
    exact P.subset ((P.wall_rest ha hfw).2 ⟨hwa, hb.infinite w hw⟩) hpw

/-- **The base of the composition** is the given one. -/
theorem rest_compose (P : Facts k) (hb : IsFamily g b₀ F) : rest (compose b₀ F) = b₀ := by
  have ha := isConfig_compose P hb
  have hfw := fewWalls_compose P hb
  have hmem := Finset.mem_insert_self b₀ F
  symm
  refine config_ext P hb.config (P.config_rest ha hfw) (bad_rest_compose P hb).symm fun w hw ↦ ?_
  obtain ⟨t, ht⟩ := exists_shift_compose P hb hmem hw
  have hwa := (wall_compose P hb).2 ⟨b₀, hmem, hw⟩
  refine ⟨t, fun x hx ↦ ?_⟩
  rw [← P.eq_rest ha hfw hwa (hb.infinite w hw) x hx, ht x hx]

end Family

/-! ## First apart, then together -/

section Apart

variable {g : Cell k → ℤ} {a : Cell k → Col}

theorem mem_family (P : Facts k) (hf : FewWalls a) {b : Cell k → Col} :
    b ∈ family a ↔ ∃ w, (IsWall (bad a) w ∧ w.Finite) ∧ single a w = b := by
  rw [family, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, e⟩
    exact ⟨w, (P.mem_finWalls hf).1 hw, e⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨w, (P.mem_finWalls hf).2 hw, e⟩

/-- **A configuration taken apart gives a family.** -/
theorem isFamily_family (P : Facts k) (ha : IsConfig g a) (hf : FewWalls a) :
    IsFamily g (rest a) (family a) where
  config := P.config_rest ha hf
  infinite _ hw := ((P.wall_rest ha hf).1 hw).2
  standard b hb := by
    obtain ⟨w, ⟨hw, hfin⟩, rfl⟩ := (mem_family P hf).1 hb
    exact P.standard_single ha hw hfin
  apart_base b hb := by
    obtain ⟨w, ⟨hw, hfin⟩, rfl⟩ := (mem_family P hf).1 hb
    rw [P.bad_single ha hw hfin]
    refine Set.disjoint_left.2 ?_
    rintro v ⟨p, hp, hpv⟩ hv
    obtain ⟨w', hw', hpw'⟩ := P.exists_wall hp
    obtain ⟨hwa, hinf⟩ := (P.wall_rest ha hf).1 hw'
    have hne : w' ≠ w := by
      intro e
      rw [e] at hinf
      exact absurd hfin hinf
    exact Set.disjoint_left.1 (P.disjoint hwa hw hne) ⟨p, hpw', hpv⟩ hv
  apart b hb b' hb' hne := by
    obtain ⟨w, ⟨hw, hfin⟩, rfl⟩ := (mem_family P hf).1 hb
    obtain ⟨w', ⟨hw', hfin'⟩, rfl⟩ := (mem_family P hf).1 hb'
    rw [P.bad_single ha hw hfin, P.bad_single ha hw' hfin']
    exact P.disjoint hw hw' fun e ↦ hne (by rw [e])

/-- **The family of a configuration, put together, gives back the configuration.** -/
theorem compose_family (P : Facts k) (ha : IsConfig g a) (hf : FewWalls a) :
    compose (rest a) (family a) = a := by
  have hb := isFamily_family P ha hf
  have hmem : ∀ {w}, IsWall (bad a) w → w.Finite → single a w ∈ insert (rest a) (family a) :=
    fun hw hfin ↦ Finset.mem_insert_of_mem ((mem_family P hf).2 ⟨_, ⟨hw, hfin⟩, rfl⟩)
  symm
  refine config_ext P ha (isConfig_compose P hb) ?_ fun w hw ↦ ?_
  · refine Set.Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
      rw [mem_bad_compose P hb]
      by_cases hfin : w.Finite
      · refine ⟨single a w, hmem hw hfin, ?_⟩
        rw [P.bad_single ha hw hfin]
        exact hpw
      · exact ⟨rest a, Finset.mem_insert_self _ _,
          P.subset ((P.wall_rest ha hf).2 ⟨hw, hfin⟩) hpw⟩
    · obtain ⟨b, hbF, hpb⟩ := (mem_bad_compose P hb).1 hp
      rcases Finset.mem_insert.1 hbF with e | h
      · rw [e] at hpb
        obtain ⟨w, hw, hpw⟩ := P.exists_wall hpb
        exact P.subset ((P.wall_rest ha hf).1 hw).1 hpw
      · obtain ⟨w, ⟨hw, hfin⟩, rfl⟩ := (mem_family P hf).1 h
        rw [P.bad_single ha hw hfin] at hpb
        exact P.subset hw hpb
  · by_cases hfin : w.Finite
    · have hws : IsWall (bad (single a w)) w := by
        have h := (P.standard_single ha hw hfin).wall
        rw [P.bad_single ha hw hfin] at h
        rw [P.bad_single ha hw hfin]
        exact h
      obtain ⟨t, ht⟩ := exists_shift_compose P hb (hmem hw hfin) hws
      refine ⟨t - level a w, fun x hx ↦ ?_⟩
      have e : t = level a w + (t - level a w) := by ring
      rw [ht x hx, P.eq_shift ha hw hfin x hx, shift_shift, ← e]
    · obtain ⟨t, ht⟩ := exists_shift_compose P hb (Finset.mem_insert_self _ _)
        ((P.wall_rest ha hf).2 ⟨hw, hfin⟩)
      exact ⟨t, fun x hx ↦ by rw [ht x hx, P.eq_rest ha hf hw hfin x hx]⟩

end Apart

/-! ## The flat ground state -/

theorem bad_const (h : ℤ) : bad (fun _ : Cell k ↦ flat h) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  cases p with
  | cell x =>
    have hp' : ¬ Regular (flat h) := hp
    exact hp' ⟨h, rfl⟩
  | face x i =>
    have hp' : flat h ≠ flat h := hp
    exact hp' rfl

/-- Standard walls with disjoint sets of vertices, together with the flat base, are a family. -/
theorem isFamily_flat {F : Finset (Cell k → Col)} (hs : ∀ b ∈ F, IsStandard b)
    (hd : ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b'))) :
    IsFamily 0 (fun _ ↦ flat 0) F where
  config := by
    refine ⟨fun _ ↦ isColumn_flat 0, Set.finite_empty.subset fun x hx ↦ ?_⟩
    have h : flat 0 ≠ flat 0 := hx
    exact (h rfl).elim
  infinite _ hw := by
    obtain ⟨p, hp, -⟩ := hw
    rw [bad_const] at hp
    exact (Set.notMem_empty p hp).elim
  standard := hs
  apart_base _ _ := by
    refine Set.disjoint_left.2 ?_
    rintro v ⟨p, hp, -⟩ -
    rw [bad_const] at hp
    exact Set.notMem_empty p hp
  apart := hd

/-! ## Removing a standard wall -/

section Removal

variable {g : Cell k → ℤ} {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}

/-- A part of a family is a family. -/
theorem isFamily_subset (hb : IsFamily g b₀ F) {F' : Finset (Cell k → Col)} (h : F' ⊆ F) :
    IsFamily g b₀ F' where
  config := hb.config
  infinite := hb.infinite
  standard b hbF := hb.standard b (h hbF)
  apart_base b hbF := hb.apart_base b (h hbF)
  apart b hbF b' hbF' := hb.apart b (h hbF) b' (h hbF')

/-- **Removing a wall.**  Outside the irregular cells of the standard wall `b`, taking `b` away only
shifts each column, by the height of `b` there. -/
theorem compose_eq_shift_erase (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col}
    (hbF : b ∈ F) {x : Cell k} (hx : Regular (b x)) :
    compose b₀ F x = shift (height (b x)) (compose b₀ (F.erase b) x) := by
  have hb' := isFamily_subset hb (Finset.erase_subset b F)
  have hne : b₀ ≠ b := by
    intro e
    rw [← e] at hbF
    exact notMem_base P hb hbF
  have hins : insert b₀ (F.erase b) = (insert b₀ F).erase b :=
    (Finset.erase_insert_of_ne hne).symm
  have hbI : b ∈ insert b₀ F := Finset.mem_insert_of_mem hbF
  by_cases h : ∃ c ∈ insert b₀ F, ¬ Regular (c x)
  · obtain ⟨c, hcF, hreg⟩ := h
    have hcb : c ≠ b := by
      intro e
      rw [e] at hreg
      exact hreg hx
    have hcF' : c ∈ insert b₀ (F.erase b) := by
      rw [hins]
      exact Finset.mem_erase.2 ⟨hcb, hcF⟩
    have h1 : ∑ b' ∈ (insert b₀ F).erase c, height (b' x) =
        height (b x) + ∑ b' ∈ ((insert b₀ F).erase c).erase b, height (b' x) :=
      (Finset.add_sum_erase _ (fun b' : Cell k → Col ↦ height (b' x))
        (Finset.mem_erase.2 ⟨hcb.symm, hbI⟩)).symm
    rw [compose_near_bad P hb hcF (near_of_irregular P hreg),
      compose_near_bad P hb' hcF' (near_of_irregular P hreg), shift_shift, hins,
      Finset.erase_right_comm, h1, add_comm]
  · have h1 : ∀ c ∈ insert b₀ F, Regular (c x) :=
      fun c hcF ↦ not_not.1 fun h2 ↦ h ⟨c, hcF, h2⟩
    have h2 : ∀ c ∈ insert b₀ (F.erase b), Regular (c x) := by
      intro c hcF
      rw [hins] at hcF
      exact h1 c (Finset.mem_of_mem_erase hcF)
    have h3 : ∑ b' ∈ insert b₀ F, height (b' x) =
        height (b x) + ∑ b' ∈ (insert b₀ F).erase b, height (b' x) :=
      (Finset.add_sum_erase _ (fun b' : Cell k → Col ↦ height (b' x)) hbI).symm
    rw [compose_of_regular h1, compose_of_regular h2, P.shift_flat, hins, h3, add_comm]

theorem add_dir_same (x : Cell k) (i : Fin k) : (x + dir i) i = x i + 1 := by
  simp [dir]

theorem add_dir_of_ne (x : Cell k) {i j : Fin k} (h : j ≠ i) : (x + dir i) j = x j := by
  simp [dir, h]

/-- A function that does not change across the faces with the vertex `v` is constant on the cells
with this vertex. -/
theorem eq_around {B : Type} {f : Cell k → B} {v : Cell k}
    (hf : ∀ x i, v ∈ (Piece.face x i).verts → f x = f (x + dir i)) {x : Cell k}
    (hx : v ∈ (Piece.cell x).verts) : f x = f v := by
  have key : ∀ (s : Finset (Fin k)) (x : Cell k), (∀ j, x j ≤ v j ∧ v j ≤ x j + 1) →
      (∀ j, v j = x j + 1 → j ∈ s) → f x = f v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx hs
      have e : x = v := by
        funext j
        have h1 := hx j
        have h2 : ¬ v j = x j + 1 := fun h ↦ Finset.notMem_empty j (hs j h)
        omega
      rw [e]
    | insert i s _ ih =>
      intro x hx hs
      by_cases h : v i = x i + 1
      · have hy : ∀ j, (x + dir i) j ≤ v j ∧ v j ≤ (x + dir i) j + 1 := by
          intro j
          by_cases hj : j = i
          · rw [hj, add_dir_same]
            omega
          · rw [add_dir_of_ne x hj]
            exact hx j
        have hxf : v ∈ (Piece.face x i).verts := ⟨h, hx⟩
        rw [hf x i hxf]
        refine ih (x + dir i) hy fun j hj ↦ ?_
        have hji : j ≠ i := by
          intro e
          rw [e, add_dir_same] at hj
          omega
        rw [add_dir_of_ne x hji] at hj
        exact (Finset.mem_insert.1 (hs j hj)).resolve_left hji
      · refine ih x hx fun j hj ↦ ?_
        refine (Finset.mem_insert.1 (hs j hj)).resolve_left fun e ↦ h ?_
        rw [← e]
        exact hj
  exact key Finset.univ x hx fun j _ ↦ Finset.mem_univ j

/-- Around a vertex that does not belong to the bad pieces of `b`, the columns of `b` are regular
and equal. -/
theorem eq_of_common_vertex {b : Cell k → Col} {v x y : Cell k} (hv : v ∉ vset (bad b))
    (hx : v ∈ (Piece.cell x).verts) (hy : v ∈ (Piece.cell y).verts) :
    Regular (b y) ∧ b x = b y := by
  have hf : ∀ z i, v ∈ (Piece.face z i).verts → b z = b (z + dir i) := by
    intro z i h
    by_contra hcon
    exact hv ⟨Piece.face z i, hcon, h⟩
  refine ⟨?_, (eq_around hf hx).trans (eq_around hf hy).symm⟩
  by_contra hcon
  exact hv ⟨Piece.cell y, hcon, hy⟩

/-- Let `C` be a set of cells without a vertex in common with the bad pieces of `b`.  If `x` and `y`
are joined by a chain of cells in `C`, in which consecutive ones have a common vertex, and `z` has a
common vertex with `y`, then the column of `b` at `z` is regular and equal to the one at `x`. -/
theorem eq_of_chain {b : Cell k → Col} {C : Set (Cell k)}
    (hC : ∀ x ∈ C, ∀ v ∈ (Piece.cell x).verts, v ∉ vset (bad b)) {x y z v : Cell k} (hx : x ∈ C)
    (hy : Relation.ReflTransGen
      (fun p q ↦ p ∈ C ∧ q ∈ C ∧ ∃ u, u ∈ (Piece.cell p).verts ∧ u ∈ (Piece.cell q).verts) x y)
    (hvy : v ∈ (Piece.cell y).verts) (hvz : v ∈ (Piece.cell z).verts) :
    Regular (b z) ∧ b x = b z := by
  have key : ∀ y', Relation.ReflTransGen
      (fun p q ↦ p ∈ C ∧ q ∈ C ∧ ∃ u, u ∈ (Piece.cell p).verts ∧ u ∈ (Piece.cell q).verts) x y' →
        y' ∈ C ∧ b x = b y' := by
    intro y' hy'
    induction hy' with
    | refl => exact ⟨hx, rfl⟩
    | tail _ h ih =>
      obtain ⟨hp, hq, u, hup, huq⟩ := h
      exact ⟨hq, ih.2.trans (eq_of_common_vertex (hC _ hp u hup) hup huq).2⟩
  have h1 := key y hy
  have h2 := eq_of_common_vertex (hC y h1.1 v hvy) hvy hvz
  exact ⟨h2.1, h1.2.trans h2.2⟩

/-- **What a connected set of cells sees.**  If `C` is as in `eq_of_chain`, then removing the
standard wall `b` shifts all columns over the cells that have a common vertex with a cell of `C` by
one and the same number. -/
theorem exists_shift_erase (P : Facts k) (hb : IsFamily g b₀ F) {b : Cell k → Col} (hbF : b ∈ F)
    {C : Set (Cell k)} (hC : ∀ x ∈ C, ∀ v ∈ (Piece.cell x).verts, v ∉ vset (bad b))
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen
      (fun p q ↦ p ∈ C ∧ q ∈ C ∧ ∃ u, u ∈ (Piece.cell p).verts ∧ u ∈ (Piece.cell q).verts) x y) :
    ∃ t, ∀ z, (∃ y ∈ C, ∃ v, v ∈ (Piece.cell y).verts ∧ v ∈ (Piece.cell z).verts) →
      compose b₀ F z = shift t (compose b₀ (F.erase b) z) := by
  rcases C.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · refine ⟨0, ?_⟩
    rintro z ⟨y, hy, -⟩
    rw [h0] at hy
    exact (Set.notMem_empty y hy).elim
  · refine ⟨height (b x), ?_⟩
    rintro z ⟨y, hy, v, hvy, hvz⟩
    obtain ⟨h1, h2⟩ := eq_of_chain hC hx (hconn x hx y hy) hvy hvz
    rw [compose_eq_shift_erase P hb hbF h1, h2]

end Removal

end ColdIsing.Walls.Compose

/-! ## The main statements -/

namespace ColdIsing.Walls

open Compose

variable {k : ℕ}

/-- **From a configuration to a family and back.**  The hypothesis `Tame g` says that each
configuration with the ground state `g` has only finitely many finite walls.  For the flat ground
state `g = 0` it is `Facts.tame_zero`. -/
theorem family_of_config (P : Facts k) {g : Cell k → ℤ} (hg : Tame g) {a : Cell k → Col}
    (ha : IsConfig g a) : IsFamily g (rest a) (family a) ∧ compose (rest a) (family a) = a :=
  ⟨isFamily_family P ha (hg a ha), compose_family P ha (hg a ha)⟩

/-- **From a family to a configuration and back.** -/
theorem config_of_family (P : Facts k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {F : Finset (Cell k → Col)} (h : IsFamily g b₀ F) :
    IsConfig g (compose b₀ F) ∧ FewWalls (compose b₀ F) ∧ rest (compose b₀ F) = b₀ ∧
      family (compose b₀ F) = F :=
  ⟨isConfig_compose P h, fewWalls_compose P h, rest_compose P h, family_compose P h⟩

/-- The bad pieces of the composition are those of the base and of the standard walls.  By
`disjoint_bad_base` and `disjoint_bad` this is a disjoint union. -/
theorem bad_compose (P : Facts k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {F : Finset (Cell k → Col)} (h : IsFamily g b₀ F) :
    bad (compose b₀ F) = bad b₀ ∪ ⋃ b ∈ F, bad b := by
  classical
  ext p
  rw [mem_bad_compose P h, Set.mem_union, Set.mem_iUnion₂]
  constructor
  · rintro ⟨b, hb, hp⟩
    rcases Finset.mem_insert.1 hb with e | hbF
    · rw [e] at hp
      exact Or.inl hp
    · exact Or.inr ⟨b, hbF, hp⟩
  · rintro (hp | ⟨b, hbF, hp⟩)
    · exact ⟨b₀, Finset.mem_insert_self b₀ F, hp⟩
    · exact ⟨b, Finset.mem_insert_of_mem hbF, hp⟩

theorem disjoint_bad_base (P : Facts k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {F : Finset (Cell k → Col)} (h : IsFamily g b₀ F) {b : Cell k → Col} (hb : b ∈ F) :
    Disjoint (bad b₀) (bad b) :=
  disjoint_of_vset P (h.apart_base b hb)

theorem disjoint_bad (P : Facts k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {F : Finset (Cell k → Col)} (h : IsFamily g b₀ F) {b b' : Cell k → Col} (hb : b ∈ F)
    (hb' : b' ∈ F) (hne : b ≠ b') : Disjoint (bad b) (bad b') :=
  disjoint_of_vset P (h.apart b hb b' hb' hne)

/-- The walls of the composition are the walls of the base and the standard walls. -/
theorem isWall_compose (P : Facts k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {F : Finset (Cell k → Col)} (h : IsFamily g b₀ F) {w : Set (Piece k)} :
    IsWall (bad (compose b₀ F)) w ↔ IsWall (bad b₀) w ∨ ∃ b ∈ F, bad b = w := by
  classical
  constructor
  · intro hw
    obtain ⟨b, hb, hwb⟩ := (wall_compose P h).1 hw
    rcases Finset.mem_insert.1 hb with e | hbF
    · rw [e] at hwb
      exact Or.inl hwb
    · exact Or.inr ⟨b, hbF, (eq_bad P (h.standard b hbF) hwb).symm⟩
  · rintro (hw | hw)
    · exact (wall_compose P h).2 ⟨b₀, Finset.mem_insert_self b₀ F, hw⟩
    · exact ((finite_wall_compose P h).2 hw).1

/-- **Configurations are the same as families.**  A configuration with the ground state `g`
corresponds to a base with the ground state `g`, which has only infinite walls, and a finite set of
standard walls, all with disjoint sets of vertices.  The hypothesis `Tame g` says that each
configuration with the ground state `g` has only finitely many finite walls.  For the flat ground
state `g = 0` it is `Facts.tame_zero`. -/
noncomputable def decomposition (P : Facts k) {g : Cell k → ℤ} (hg : Tame g) :
    {a : Cell k → Col // IsConfig g a} ≃
      {q : (Cell k → Col) × Finset (Cell k → Col) // IsFamily g q.1 q.2} where
  toFun a := ⟨(rest a.1, family a.1), isFamily_family P a.2 (hg a.1 a.2)⟩
  invFun q := ⟨compose q.1.1 q.1.2, isConfig_compose P q.2⟩
  left_inv a := Subtype.ext (compose_family P a.2 (hg a.1 a.2))
  right_inv q := Subtype.ext (Prod.ext (rest_compose P q.2) (family_compose P q.2))

/-- **Every family occurs, and exactly once.**  With the flat ground state, each finite set of
standard walls with disjoint sets of vertices is the set of the standard walls of exactly one
configuration. -/
theorem existsUnique_config (P : Facts k) {F : Finset (Cell k → Col)}
    (hs : ∀ b ∈ F, IsStandard b)
    (hd : ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b'))) :
    ∃! a : Cell k → Col, IsConfig 0 a ∧ family a = F := by
  have hb := isFamily_flat hs hd
  refine ⟨compose (fun _ ↦ flat 0) F, ⟨isConfig_compose P hb, family_compose P hb⟩, ?_⟩
  rintro a ⟨ha, rfl⟩
  have h := compose_family P ha (P.tame_zero a ha)
  rw [P.rest_zero ha] at h
  exact h.symm

end ColdIsing.Walls

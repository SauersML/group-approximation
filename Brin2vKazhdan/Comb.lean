/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Comb.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Cells
public import Brin2vKazhdan.Tiling
public import Brin2vKazhdan.Trace
public import Mathlib.Data.List.Forall2

/-!
# Exchanges connect any two tilings with the same number of cells

`Conn P Q` says that one product of exchanges moves the cells of the list `P` to those of `Q`, in order.

* `Conn.vert`: it can be done inside the two halves separately;
* `conn_rotate`, `conn_baker`: regrouping three blocks, and turning a vertical cut into a horizontal one;
* `conn_perm`: the order of pairwise disjoint cells can be changed at will;
* `IsTiling.conn_comb`: every tiling with `n + 1` cells is connected with the comb `comb n`, whose cells are
  `0, 10, 110, …` on tape one.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

/-- `t` moves the cells of `P` to those of `Q`, in order, each by one prefix replacement. -/
def Moves (t : brinTwoV) (P Q : List Cell) : Prop :=
  List.Forall₂ (fun r s : Cell ↦ ReplacesPrefixes t.1 r.1 r.2 s.1 s.2) P Q

/-- A product of exchanges moves the cells of `P` to those of `Q`, in order. -/
def Conn (P Q : List Cell) : Prop := ∃ t ∈ exchGroup, Moves t P Q

theorem Conn.refl (P : List Cell) : Conn P P :=
  ⟨1, exchGroup.one_mem, List.forall₂_same.2 fun r _ ↦ mapsRect_one r.1 r.2⟩

theorem Conn.symm {P Q : List Cell} (h : Conn P Q) : Conn Q P := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t⁻¹, exchGroup.inv_mem ht, ?_⟩
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.inv ih

theorem Conn.trans {P Q R : List Cell} (h : Conn P Q) (h' : Conn Q R) : Conn P R := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  refine ⟨t' * t, exchGroup.mul_mem ht' ht, ?_⟩
  unfold Moves at h h' ⊢
  induction h generalizing R with
  | nil =>
    cases h'
    exact .nil
  | cons h _ ih =>
    cases h' with
    | cons h1 h2 => exact .cons (h.comp h1) (ih h2)

/-! ### Working inside the two halves -/

theorem inside_mem_exchGroup (p q : List Bool) {g : brinTwoV} (hg : g ∈ exchGroup) :
    inside p q g ∈ exchGroup := by
  have h : exchGroup ≤ exchGroup.comap (inside p q) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨a, b, c, d, rfl⟩
    show inside p q (exch a b c d) ∈ exchGroup
    rw [inside_exch]
    exact exch_mem _ _ _ _
  exact h hg

theorem mapsRect_inside_of_disjoint {p q c d : List Bool} (h : Disjoint (rect c d) (rect p q))
    (g : brinTwoV) : ReplacesPrefixes (inside p q g).1 c d c d :=
  fun u v ↦ inside_of_not (Set.disjoint_left.1 h (prepend_mem_rect c d u v)) g

theorem disjoint_first {e e' : Bool} (h : e ≠ e') (p q b : List Bool) :
    Disjoint (rect (e :: p) q) (rect [e'] b) :=
  disjoint_rect_fst q b (fun hp ↦ h (List.cons_prefix_cons.1 hp).1)
    fun hp ↦ h (List.cons_prefix_cons.1 hp).1.symm

theorem Conn.vert {P P' Q Q' : List Cell} (h : Conn P P') (h' : Conn Q Q') :
    Conn (vert P Q) (vert P' Q') := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  refine ⟨inside [false] [] t * inside [true] [] t',
    exchGroup.mul_mem (inside_mem_exchGroup _ _ ht) (inside_mem_exchGroup _ _ ht'), ?_⟩
  refine List.rel_append ?_ ?_
  · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun r s hrs ↦ ?_))
    exact (mapsRect_inside_of_disjoint (disjoint_first (by decide) _ _ _) t').comp
      (hrs.inside [false] [])
  · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h'.imp fun r s hrs ↦ ?_))
    exact (hrs.inside [true] []).comp
      (mapsRect_inside_of_disjoint (disjoint_first (by decide) _ _ _) t)

/-! ### Regrouping -/

theorem moves_map {t : brinTwoV} {f g : Cell → Cell}
    (h : ∀ r : Cell, ReplacesPrefixes t.1 (f r).1 (f r).2 (g r).1 (g r).2) (P : List Cell) :
    Moves t (P.map f) (P.map g) :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r _ ↦ h r))

theorem Moves.append {t : brinTwoV} {P P' Q Q' : List Cell} (h : Moves t P P') (h' : Moves t Q Q') :
    Moves t (P ++ Q) (P' ++ Q') := List.rel_append h h'

theorem conn_rotate (P Q R : List Cell) :
    Conn (Brin2vKazhdan.vert (Brin2vKazhdan.vert P Q) R) (Brin2vKazhdan.vert P (Brin2vKazhdan.vert Q R)) := by
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_rotation
  refine ⟨t, ht, ?_⟩
  have e1 : Brin2vKazhdan.vert (Brin2vKazhdan.vert P Q) R =
      P.map (fun r ↦ (false :: false :: r.1, r.2)) ++ (Q.map (fun r ↦ (false :: true :: r.1, r.2)) ++
        R.map fun r ↦ (true :: r.1, r.2)) := by
    simp [Brin2vKazhdan.vert, Function.comp_def]
  have e2 : Brin2vKazhdan.vert P (Brin2vKazhdan.vert Q R) =
      P.map (fun r ↦ (false :: r.1, r.2)) ++ (Q.map (fun r ↦ (true :: false :: r.1, r.2)) ++
        R.map fun r ↦ (true :: true :: r.1, r.2)) := by
    simp [Brin2vKazhdan.vert, Function.comp_def]
  rw [e1, e2]
  exact (moves_map (fun r ↦ h1.append r.1 r.2) P).append
    ((moves_map (fun r ↦ h2.append r.1 r.2) Q).append (moves_map (fun r ↦ h3.append r.1 r.2) R))

theorem conn_baker (P Q : List Cell) : Conn (Brin2vKazhdan.vert P Q) (Brin2vKazhdan.horiz P Q) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_baker
  exact ⟨t, ht, (moves_map (fun r ↦ h1.append r.1 r.2) P).append
    (moves_map (fun r ↦ h2.append r.1 r.2) Q)⟩

/-! ### Changing the order -/

theorem conn_perm {P Q : List Cell} (h : P.Perm Q) : ∀ Z : List Cell,
    (Z ++ P).Pairwise Apart → Conn (Z ++ P) (Z ++ Q) := by
  induction h with
  | nil => exact fun Z _ ↦ Conn.refl _
  | cons x _ ih =>
    intro Z hZ
    have h1 := ih (Z ++ [x]) (by rwa [List.append_assoc, List.singleton_append])
    rwa [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h1
  | swap x y l =>
    intro Z hZ
    obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hZ
    obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h2
    obtain ⟨h6, -⟩ := List.pairwise_cons.1 h5
    have hyx : Apart y x := h4 x List.mem_cons_self
    refine ⟨exch y.1 y.2 x.1 x.2, exch_mem _ _ _ _, List.rel_append ?_ (.cons ?_ (.cons ?_ ?_))⟩
    · exact List.forall₂_same.2 fun r hr ↦ mapsRect_exch_of_disjoint (h3 r hr y List.mem_cons_self)
        (h3 r hr x (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact exch_left hyx
    · exact exch_right hyx
    · exact List.forall₂_same.2 fun r hr ↦ mapsRect_exch_of_disjoint
        (h4 r (List.mem_cons_of_mem _ hr)).symm (h6 r hr).symm
  | trans h1 _ ih1 ih2 =>
    intro Z hZ
    refine (ih1 Z hZ).trans (ih2 Z ?_)
    exact ((h1.append_left Z).pairwise_iff fun {_ _} h ↦ Apart.symm h).1 hZ

/-! ### Combs -/

/-- The tiling with cells `0, 10, 110, …, 1…10, 1…1` on tape one. -/
def comb : ℕ → List Cell
  | 0 => [([], [])]
  | n + 1 => Brin2vKazhdan.vert [([], [])] (comb n)

theorem conn_comb_add (k l : ℕ) : Conn (Brin2vKazhdan.vert (comb k) (comb l)) (comb (k + l + 1)) := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact Conn.refl _
  | succ k ih =>
    rw [show k + 1 + l + 1 = (k + l + 1) + 1 by omega]
    exact (conn_rotate _ _ _).trans ((Conn.refl _).vert ih)

theorem Cut.conn_comb {P : List Cell} (h : Cut P) : ∃ n, P.length = n + 1 ∧ Conn (comb n) P := by
  induction h with
  | one => exact ⟨0, rfl, Conn.refl _⟩
  | vert _ _ ih ih' =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨l, hl, h'⟩ := ih'
    exact ⟨k + l + 1, by rw [length_vert]; omega, (conn_comb_add k l).symm.trans (h.vert h')⟩
  | horiz _ _ ih ih' =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨l, hl, h'⟩ := ih'
    exact ⟨k + l + 1, by rw [length_horiz]; omega,
      ((conn_comb_add k l).symm.trans (h.vert h')).trans (conn_baker _ _)⟩

/-- Every tiling is connected with the comb with the same number of cells. -/
theorem IsTiling.conn_comb {L : List Cell} (h : IsTiling L) :
    ∃ n, L.length = n + 1 ∧ Conn (comb n) L := by
  obtain ⟨L', hp, hc⟩ := h.exists_cut
  obtain ⟨n, hn, h1⟩ := hc.conn_comb
  exact ⟨n, hp.length_eq ▸ hn, h1.trans (conn_perm hp [] (h.perm hp.symm).apart)⟩

/-- **Exchanges connect any two tilings with the same number of cells.** -/
theorem IsTiling.conn {L L' : List Cell} (h : IsTiling L) (h' : IsTiling L')
    (hl : L.length = L'.length) : Conn L L' := by
  obtain ⟨n, hn, h1⟩ := h.conn_comb
  obtain ⟨m, hm, h2⟩ := h'.conn_comb
  obtain rfl : n = m := by omega
  exact h1.symm.trans h2

end Brin2vKazhdan

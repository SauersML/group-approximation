/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Arrows
public import HenryConjecture641.StrictCat.BarTable
public import Mathlib.Data.Fintype.OfMap

/-!
# The arrows of the two crossing bars as a table of arrows

In every strict category without identities in which the diagram of the two bars is drawn, its 837
arrows form an `ArrowTable`: the values are `Cells.val`, the marks are the tables of numbers
`BarCell.tab`, and all composites of the diagram are in the list. That they hold in the category is
`Cells.Drawn.val_comp`.

The diagram of the two bars is in print: Zhenyu Sun, *Counterexamples to homotopical pasting for
positive polygraphs*, Zenodo 25218849, 15 December 2026; see also Zenodo 25337574, 17 December 2026.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

/-- All 27 cells. -/
def BarCell.all : List BarCell :=
  [.x 0, .x 1, .x 2, .f 0, .f 1, .f 2, .g 0, .g 1, .g 2, .l1 .p, .l1 .p', .l1 .a, .l1 .s,
    .l2 .p, .l2 .p', .l2 .a, .l2 .s, .r4 .p, .r4 .p', .r4 .a, .r4 .s,
    .r3 .p, .r3 .p', .r3 .a, .r3 .s, .A, .B]

instance : Fintype BarCell := Fintype.ofList BarCell.all (by decide +kernel)

/-- **The arrows of the two bars**, with their values in `E`, their marks and all their
composites. -/
noncomputable def Cells.Drawn.table {E : NUCat.{0}} {D : Cells E.carrier} (H : D.Drawn E.str)
    (hD : D.HasDims E.str) : ArrowTable E where
  A := Arr
  dim := Arr.dim
  f := Arr.face
  dim_f := Arr.face_dim
  ff := Arr.face_face
  val := D.val E.str
  val_dim := H.val_dim E.nonUnital hD
  val_src t _ := H.src_val (t.dim - 1) t
  val_tgt t _ := H.tgt_val (t.dim - 1) t
  V := BarCell
  vdim := BarCell.dim
  mark := BarCell.tab
  mk_top := Arr.tab_eq
  mk_gt := Arr.tab_gt
  mk_lt := Arr.tab_lt
  Comp k s t r := s.tgt k = t.src k ∧ r = .comp k s t
  comp_val k s t r h := h.2 ▸ H.val_comp h.1
  comp_fit k s t r h e v := congrFun (congrFun (Arr.tab_cut h.1) e) v
  comp_mk k s t r h e v := by
    rw [h.2, Arr.tab_comp h.1]
    cases e <;> rfl

end HenryConjecture641.Lib

/-
The two bars exist over `EM A 3`, with prescribed values.

Let `p : E → EM A 3` be a trivial fibration, and `v`, `w` two elements of `A` with `v + v = 0` and
`w + w = 0`. Then `E` contains the diagram of the two bars, with the value `v` on the 3-cells `a1`,
`a3`, the value `w` on `b2`, `b4`, and zero on the starred ones. The reason: an arrow with given
parallel ends in `E` can have every value that `EM A 3` allows. The bar `A` runs from a 3-cell with
the value `v + v` to one with the value `0`, and in dimension 4 this needs `v + v = 0`.

Only existence is claimed, so the cells need not be different: one point, one 1-cell `f` and one
2-cell `P` do for all places. The value of every composite without a bar is the sum of the values of
its cells (`Arr.value`).
-/
import GroupApproximation.StrictCat.BarArrows
import GroupApproximation.StrictCat.EM
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe u

namespace NUCat

variable {A : Type u} [AddCommGroup A] {n : ℕ} {E : NUCat.{u}} {p : E ⟶ EM A n}

/-- Two arrows of dimension `m + 1` with the same ends are parallel. -/
theorem parallel_of_hom {m : ℕ} {x y s t : E.carrier} (hx : E.str.HasDim (m + 1) x)
    (hy : E.str.HasDim (m + 1) y) (h : E.str.Hom m x s t) (h' : E.str.Hom m y s t) :
    E.Parallel (m + 1) x y := by
  obtain ⟨σ, hσ⟩ := exists_fills hx
  exact parallel_iff.2 ⟨σ, hσ, hy, (h'.src.trans h.src.symm).trans hσ.2.1,
    (h'.tgt.trans h.tgt.symm).trans hσ.2.2⟩

/-- **Lifting one arrow.** Between parallel arrows `s`, `t` of dimension `m` in `E` there is an
arrow with the value `v`, if `v` is allowed: zero below dimension `n`, and above it the value of
both ends. -/
theorem exists_arrow (hp : TrivFib p) {m : ℕ} {s t : E.carrier} (h : E.Parallel m s t) (v : A)
    (low : m + 1 < n → v = 0) (hs : n ≤ m → EM.val (p.toFun s) = v)
    (ht : n ≤ m → EM.val (p.toFun t) = v) :
    ∃ c, E.str.HasDim (m + 1) c ∧ E.str.Hom m c s t ∧ EM.val (p.toFun c) = v := by
  have ends (e : E.carrier) (he : E.str.HasDim m e) (hv : n ≤ m → EM.val (p.toFun e) = v) :
      (EM A n).str.src m (EM.mk (m + 1) v low) = p.toFun e := by
    have hd : EM.dim (p.toFun e) = m := EM.hasDim_iff.1 (p.map_dim m e he)
    refine EM.ext ?_ ?_
    · rw [EM.dim_src, EM.dim_mk, hd]
      exact Nat.min_eq_left (Nat.le_succ m)
    · rcases Nat.lt_or_ge m n with hm | hm
      · rw [EM.val_src_lt hm, EM.val_eq_zero (by rw [hd]; exact hm)]
      · rw [EM.val_src hm, EM.val_mk, hv hm]
  obtain ⟨c, hc, e⟩ := hp (m + 1) ⟨(s, t), h⟩ (EM.mk (m + 1) v low)
    ⟨EM.hasDim_iff.2 (EM.dim_mk _ _ _), ends s h.1 hs, ends t h.2.1 ht⟩
  exact ⟨c, hc.1, ⟨hc.2.1, hc.2.2⟩, by rw [e, EM.val_mk]⟩

/-- Composition in a direction below `n` adds the values. -/
theorem val_mul {k : ℕ} (hk : k < n) {x y : E.carrier} (h : E.str.tgt k x = E.str.src k y) :
    EM.val (p.toFun (E.str.mul k x y)) = EM.val (p.toFun x) + EM.val (p.toFun y) := by
  rw [InfCat.mul_eq h]
  exact EM.value_comp_lt p hk x y h

end NUCat

/-! ## The value of an arrow -/

section Value

variable {A : Type u} [AddCommGroup A]

/-- The value of what stands at a place whose unstarred 3-cell has the value `r`. -/
def St.value (r : A) : St → A
  | .a => r
  | _ => 0

/-- The value of what stands in a column, with `r` at the lower and `s` at the upper place. -/
def Col.value (r s : A) : Col → A
  | .e _ => 0
  | .lo x => x.value r
  | .hi y => y.value s
  | .both x y => x.value r + y.value s

/-- The sum of the values of the 3-cells in an arrow without a bar, if `a1`, `a3` have the value `v`
and `b2`, `b4` the value `w`. For arrows with a bar it is not used. -/
def Arr.value (v w : A) : Arr → A
  | .L c => c.value v w
  | .R d => d.value w v
  | .LR c d => c.value v w + d.value w v
  | _ => 0

end Value

open NUCat InfCat

/-- **The two bars over `EM A 3`**, for two elements `v`, `w` of `A` that are killed by 2. -/
theorem exists_bars_of_two {A : Type u} [AddCommGroup A] {E : NUCat.{u}} {p : E ⟶ EM A 3}
    (hp : TrivFib p) {v w : A} (hv : v + v = 0) (hw : w + w = 0) :
    ∃ D : Cells E.carrier, D.Drawn E.str ∧ D.HasDims E.str ∧
      ∀ t : Arr, t.dim ≤ 3 → EM.val (p.toFun (D.val E.str t)) = t.value v w := by
  have refl {m : ℕ} {x : E.carrier} (h : E.str.HasDim m x) : E.Parallel m x x :=
    ⟨h, h, fun _ _ => ⟨rfl, rfl⟩⟩
  -- one point, one 1-cell, one 2-cell
  obtain ⟨x, hx, ex⟩ := hp 0 PUnit.unit (EM.mk 0 0 fun _ => rfl)
    (EM.hasDim_iff.2 (EM.dim_mk _ _ _))
  have hx : E.str.HasDim 0 x := hx
  have vx : EM.val (p.toFun x) = 0 := by rw [ex, EM.val_mk]
  obtain ⟨f, df, hf, vf⟩ := exists_arrow hp (refl hx) 0 (fun _ => rfl) (by omega) (by omega)
  obtain ⟨P, dP, hP, vP⟩ := exists_arrow hp (refl df) 0 (fun _ => rfl) (by omega) (by omega)
  -- the 3-cells, with the values `v`, `w`, `0`
  have cell (r : A) := exists_arrow hp (refl dP) r (by omega) (by omega) (by omega)
  obtain ⟨a, da, ha, va⟩ := cell v
  obtain ⟨b, db, hb, vb⟩ := cell w
  obtain ⟨o, d0, h0, v0⟩ := cell 0
  -- the bars
  have loop0 {c : E.carrier} (hc : E.str.Hom 2 c P P) : E.str.Hom 0 c x x :=
    (hc.low hP (by decide)).low hf (by decide)
  have bar {c : E.carrier} {r : A} (dc : E.str.HasDim 3 c) (hc : E.str.Hom 2 c P P)
      (vc : EM.val (p.toFun c) = r) (hr : r + r = 0) :
      ∃ α, E.str.HasDim 4 α ∧ E.str.Hom 3 α (E.str.mul 0 c c) (E.str.mul 0 o o) := by
    have glue {d : E.carrier} (hd : E.str.Hom 2 d P P) : E.str.tgt 0 d = E.str.src 0 d :=
      (loop0 hd).tgt.trans (loop0 hd).src.symm
    have dim {d : E.carrier} (dd : E.str.HasDim 3 d) (hd : E.str.Hom 2 d P P) :
        E.str.HasDim 3 (E.str.mul 0 d d) :=
      mul_dim E.nonUnital dd dd (loop0 hd) (loop0 hd)
    have ends {d : E.carrier} (hd : E.str.Hom 2 d P P) :
        E.str.Hom 2 (E.str.mul 0 d d) (E.str.mul 0 P P) (E.str.mul 0 P P) :=
      hd.mul_gt hd (loop0 hd) (loop0 hd) (by decide)
    obtain ⟨α, dα, hα, -⟩ := exists_arrow hp
      (parallel_of_hom (dim dc hc) (dim d0 h0) (ends hc) (ends h0)) 0 (fun _ => rfl)
      (fun _ => by rw [val_mul (by decide) (glue hc), vc, hr])
      (fun _ => by rw [val_mul (by decide) (glue h0), v0, add_zero])
    exact ⟨α, dα, hα⟩
  obtain ⟨α, dα, hα⟩ := bar da ha va hv
  obtain ⟨β, dβ, hβ⟩ := bar db hb vb hw
  -- what stands at a place, with the 3-cell `c`
  let at' (c : E.carrier) : St → E.carrier
    | .p | .p' => P
    | .a => c
    | .s => o
  have dim {c : E.carrier} (dc : E.str.HasDim 3 c) (y : St) : E.str.HasDim y.dim (at' c y) := by
    cases y <;> assumption
  have hom1 {c : E.carrier} (hc : E.str.Hom 2 c P P) (y : St) : E.str.Hom 1 (at' c y) f f := by
    cases y with
    | p | p' => exact hP
    | a => exact hc.low hP (by decide)
    | s => exact h0.low hP (by decide)
  have hom2 {c : E.carrier} (hc : E.str.Hom 2 c P P) (y : St) :
      E.str.Hom 2 (at' c y) (at' c y.src) (at' c y.tgt) := by
    cases y with
    | p | p' => exact dP.rest (Nat.le_refl 2)
    | a => exact hc
    | s => exact h0
  have val {c : E.carrier} {r : A} (hc : EM.val (p.toFun c) = r) (y : St) :
      EM.val (p.toFun (at' c y)) = y.value r := by
    cases y <;> assumption
  let D : Cells E.carrier :=
    ⟨fun _ => x, fun _ => f, fun _ => f, at' a, at' b, at' b, at' a, α, β⟩
  have hD : D.HasDims E.str :=
    ⟨fun _ => hx, fun _ => df, fun _ => df, dim da, dim db, dim db, dim da, dα, dβ⟩
  have H : D.Drawn E.str := Cells.drawn_of_dims hD (fun _ => hf) (fun _ => hf) (hom1 ha) (hom1 hb)
    (hom1 hb) (hom1 ha) (hom2 ha) (hom2 hb) (hom2 hb) (hom2 ha) hα hβ
  -- the values of the composites
  have col {c d : E.carrier} {r s : A} (hc : E.str.Hom 2 c P P) (hd : E.str.Hom 2 d P P)
      (vc : EM.val (p.toFun c) = r) (vd : EM.val (p.toFun d) = s) (y : Col) :
      EM.val (p.toFun (Column.val E.str (fun _ => f) (at' c) (at' d) y)) = y.value r s := by
    cases y with
    | e i => exact vf
    | lo y => exact val vc y
    | hi y => exact val vd y
    | both y z =>
      refine (val_mul (by decide) ((hom1 hc y).tgt.trans (hom1 hd z).src.symm)).trans ?_
      rw [val vc, val vd]
      rfl
  refine ⟨D, H, hD, fun t ht => ?_⟩
  cases t with
  | pt i => exact vx
  | L c => exact col ha hb va vb c
  | R d => exact col hb ha vb va d
  | LR c d =>
    refine (val_mul (by decide) ((H.L.val0 c).tgt.trans (H.R.val0 d).src.symm)).trans ?_
    exact congr (congrArg HAdd.hAdd (col ha hb va vb c)) (col hb ha vb va d)
  | A u v => exact absurd ht (by decide : ¬ 4 ≤ 3)
  | B u v => exact absurd ht (by decide : ¬ 4 ≤ 3)
  | AB => exact absurd ht (by decide)

/-- The case that is used: `A` is the group with four elements killed by 2. -/
theorem exists_bars {E : NUCat.{0}} {p : E ⟶ EM (ZMod 2 × ZMod 2) 3} (hp : TrivFib p) :
    ∃ D : Cells E.carrier, D.Drawn E.str ∧ D.HasDims E.str ∧
      ∀ t : Arr, t.dim ≤ 3 → EM.val (p.toFun (D.val E.str t)) = t.value (1, 0) (0, 1) :=
  exists_bars_of_two hp (by decide) (by decide)

end Simpson

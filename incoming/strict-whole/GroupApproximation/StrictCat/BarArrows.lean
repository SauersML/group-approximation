import GroupApproximation.StrictCat.TwoBars

/-!
# Every composite of the two crossing bars has one value

`Arr` lists the arrows that can be built from the 27 cells of the diagram of the two bars, and
`Cells.val` gives their values in a category in which the diagram is drawn. The main statement is
`Cells.Drawn.val_comp`: composites go to composites. So the value of a composite depends only on the
arrow, not on the way in which it is built.

The reason. Without the bars there are two columns side by side, each with two places on top of each
other, and by interchange everything can be done place by place. A bar `A` fills one place in each
column; the two places that are left are below it on the right and above it on the left, and what
happens there slides past `A`. Only one arrow contains both bars, and for it the equations of
`InfCat.loop` say that all ways to build it agree.

The diagram of the two bars is in print: Zhenyu Sun, *Counterexamples to homotopical pasting for
positive polygraphs*, Zenodo 25218849, 15 December 2026; see also Zenodo 25337574, 17 December 2026.
-/

set_option autoImplicit false

namespace Simpson

universe u

/-! ## The arrows -/

/-- What can stand at a place: two parallel 2-cells `p → p'`, and two 3-cells `a`, `s` from the
first to the second (`s` for the starred one). -/
inductive St | p | p' | a | s
  deriving DecidableEq, Repr

namespace St

/-- Source in direction 2. -/
def src : St → St
  | p => p | p' => p' | a => p | s => p

/-- Target in direction 2. -/
def tgt : St → St
  | p => p | p' => p' | a => p' | s => p'

/-- Composite in direction 2: one of the two is always at rest. -/
def comp : St → St → St
  | x, p' => x
  | _, y => y

end St

/-- What can stand in a column of two places: a 1-cell, something at the lower place, at the upper
place, or at both. -/
inductive Col | e (i : Fin 3) | lo (x : St) | hi (x : St) | both (x y : St)
  deriving DecidableEq, Repr

namespace Col

/-- The 1-cell at the lower end. -/
def bot : Col → Fin 3
  | e i => i | lo _ => 0 | hi _ => 1 | both _ _ => 0

/-- The 1-cell at the upper end. -/
def top : Col → Fin 3
  | e i => i | lo _ => 1 | hi _ => 2 | both _ _ => 2

/-- The same operation at every place. -/
def map (f : St → St) : Col → Col
  | e i => e i | lo x => lo (f x) | hi x => hi (f x) | both x y => both (f x) (f y)

/-- Source in a direction from 1 on. -/
def src : Nat → Col → Col
  | 0, c | 1, c => e c.bot
  | 2, c => c.map St.src
  | _ + 3, c => c

/-- Target in a direction from 1 on. -/
def tgt : Nat → Col → Col
  | 0, c | 1, c => e c.top
  | 2, c => c.map St.tgt
  | _ + 3, c => c

/-- On top of each other. -/
def comp1 : Col → Col → Col
  | e _, y => y
  | lo x, hi y => both x y
  | x, _ => x

/-- One after the other in direction 2. -/
def comp2 : Col → Col → Col
  | lo x, lo y => lo (x.comp y)
  | hi x, hi y => hi (x.comp y)
  | both x y, both x' y' => both (x.comp x') (y.comp y')
  | x, _ => x

/-- Composite in a direction from 1 on. -/
def comp : Nat → Col → Col → Col
  | 0, x, y | 1, x, y => comp1 x y
  | 2, x, y => comp2 x y
  | _ + 3, x, _ => x

end Col

/-! ## More about directions -/

namespace InfCat

variable {X : Type u} {C : InfCat X}

theorem Hom.assoc {n : Nat} {x y z s t r q : X} (hx : C.Hom n x s t) (hy : C.Hom n y t r)
    (hz : C.Hom n z r q) : C.mul n (C.mul n x y) z = C.mul n x (C.mul n y z) := by
  obtain ⟨a, e⟩ := isMul_mul ((hx.mul hy).tgt.trans hz.src.symm)
  have b := isMul_mul (hx.tgt.trans hy.src.symm)
  obtain ⟨b, e'⟩ := b
  have a' : C.tgt n (C.comp n x y b) = C.src n z := by rw [e']; exact a
  obtain ⟨c, d, e''⟩ := C.assoc' n x y z b a'
  have h₁ : C.IsMul n (C.mul n x y) z (C.comp n x (C.comp n y z c) d) := by
    rw [← e']; exact ⟨a', e''⟩
  have h₂ : C.IsMul n y z (C.comp n y z c) := ⟨c, rfl⟩
  rw [h₁.mul, h₂.mul]
  exact (IsMul.mul ⟨d, rfl⟩).symm

/-- An arrow is at rest in all directions from its dimension on. -/
theorem HasDim.rest {n k : Nat} {x : X} (h : C.HasDim n x) (hk : n ≤ k) : C.Hom k x x x :=
  ⟨h.src_ge hk, h.tgt_ge hk⟩

end InfCat

namespace St

/-- One of two arrows that can be composed in direction 2 is the end of the other. -/
theorem comp_cases {x y : St} (h : x.tgt = y.src) :
    x = y.src ∧ x.comp y = y ∨ y = x.tgt ∧ x.comp y = x := by
  cases x <;> cases y <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩ | cases h

end St

/-- A column drawn in a category: the three 1-cells and what stands at the two places. -/
structure Column {X : Type u} (C : InfCat X) (y0 y1 : X) (f : Fin 3 → X) (l h : St → X) :
    Prop where
  hf : ∀ i, C.Hom 0 (f i) y0 y1
  hl : ∀ x, C.Hom 1 (l x) (f 0) (f 1)
  hh : ∀ x, C.Hom 1 (h x) (f 1) (f 2)
  l2 : ∀ x, C.Hom 2 (l x) (l x.src) (l x.tgt)
  h2 : ∀ x, C.Hom 2 (h x) (h x.src) (h x.tgt)
  l3 : ∀ x k, 3 ≤ k → C.Hom k (l x) (l x) (l x)
  h3 : ∀ x k, 3 ≤ k → C.Hom k (h x) (h x) (h x)

namespace Column

open InfCat

variable {X : Type u} {C : InfCat X} {y0 y1 : X} {f : Fin 3 → X} {l h : St → X}

/-- The value of what stands in a column. -/
noncomputable def val (C : InfCat X) (f : Fin 3 → X) (l h : St → X) : Col → X
  | .e i => f i
  | .lo x => l x
  | .hi x => h x
  | .both x y => C.mul 1 (l x) (h y)

/-- A 1-cell of the column is at rest in all directions from 1 on. -/
theorem f_rest (H : Column C y0 y1 f l h) (i : Fin 3) {k : Nat} (hk : 1 ≤ k) :
    C.Hom k (f i) (f i) (f i) :=
  match i with
  | 0 => (H.hl .p).rest_src hk
  | 1 => (H.hl .p).rest_tgt hk
  | 2 => (H.hh .p).rest_tgt hk

theorem val1 (H : Column C y0 y1 f l h) (c : Col) :
    C.Hom 1 (val C f l h c) (f c.bot) (f c.top) := by
  cases c with
  | e i => exact H.f_rest i (Nat.le_refl 1)
  | lo x => exact H.hl x
  | hi x => exact H.hh x
  | both x y => exact (H.hl x).mul (H.hh y)

theorem val0 (H : Column C y0 y1 f l h) (c : Col) : C.Hom 0 (val C f l h c) y0 y1 :=
  (H.val1 c).low (H.hf _) (by decide)

/-- Source and target of what stands in a column. -/
theorem val_hom (H : Column C y0 y1 f l h) (c : Col) {k : Nat} (hk : 1 ≤ k) :
    C.Hom k (val C f l h c) (val C f l h (c.src k)) (val C f l h (c.tgt k)) := by
  match k with
  | 1 => exact H.val1 c
  | 2 =>
    cases c with
    | e i => exact H.f_rest i hk
    | lo x => exact H.l2 x
    | hi x => exact H.h2 x
    | both x y => exact (H.l2 x).mul_gt (H.h2 y) (H.hl x) (H.hh y) (by decide)
  | k + 3 =>
    have h3 : 3 ≤ k + 3 := Nat.le_add_left 3 k
    cases c with
    | e i => exact H.f_rest i hk
    | lo x => exact H.l3 x _ h3
    | hi x => exact H.h3 x _ h3
    | both x y => exact (H.l3 x _ h3).mul_gt (H.h3 y _ h3) (H.hl x) (H.hh y) (by omega)

/-- Composition at a place, in direction 2. -/
theorem place {g : St → X} (hg : ∀ x, C.Hom 2 (g x) (g x.src) (g x.tgt)) {x y : St}
    (e : x.tgt = y.src) : C.mul 2 (g x) (g y) = g (x.comp y) := by
  rcases St.comp_cases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₂, e₁]; exact (hg y).left
  · rw [e₂, e₁]; exact (hg x).right

/-- **Composition in a column.** -/
theorem val_comp (H : Column C y0 y1 f l h) {c d : Col} {k : Nat} (hk : 1 ≤ k)
    (e : c.tgt k = d.src k) :
    C.mul k (val C f l h c) (val C f l h d) = val C f l h (c.comp k d) := by
  match k with
  | 1 =>
    have e : c.top = d.bot := Col.e.inj e
    cases c with
    | e i =>
      have e : i = d.bot := e
      subst e
      exact (H.val1 d).left
    | lo x =>
      cases d with
      | e i => obtain rfl : 1 = i := e; exact (H.hl x).right
      | hi y => rfl
      | lo y => cases e
      | both y z => cases e
    | hi x =>
      cases d with
      | e i => obtain rfl : 2 = i := e; exact (H.hh x).right
      | hi y => cases e
      | lo y => cases e
      | both y z => cases e
    | both x x' =>
      cases d with
      | e i => obtain rfl : 2 = i := e; exact (H.val1 (.both x x')).right
      | hi y => cases e
      | lo y => cases e
      | both y z => cases e
  | 2 =>
    cases c <;> cases d <;> try cases e
    · exact (H.f_rest _ hk).left
    · exact place H.l2 (Col.lo.inj e)
    · exact place H.h2 (Col.hi.inj e)
    · rename_i x y x' y'
      obtain ⟨e₁, e₂⟩ := Col.both.inj e
      have r := Hom.inter (by decide : 1 < 2) (H.l2 x) (e₁ ▸ H.l2 x') (H.h2 y) (e₂ ▸ H.h2 y')
        (H.hl _) (H.hh _)
      rw [place H.l2 e₁, place H.h2 e₂] at r
      exact r.symm
  | k + 3 =>
    obtain rfl : c = d := e
    exact (H.val_hom c hk).left

end Column

/-! ## Two columns side by side -/

namespace InfCat

variable {X : Type u} {C : InfCat X}

theorem tower_hom {n : Nat} {x y z s s' t t' r r' p q o l : X} (hx : C.Hom n x s s')
    (hy : C.Hom n y t t') (hz : C.Hom n z r r') (x1 : C.Hom 1 x p q) (y1 : C.Hom 1 y q o)
    (z1 : C.Hom 1 z o l) (hn : 1 < n) :
    C.Hom n (C.tower x y z) (C.tower s t r) (C.tower s' t' r') :=
  Hom.tower hx hy hz x1 y1 z1 hn

/-- Two columns of three things: row by row is the same as column by column. -/
theorem tower_flat {a b c a' b' c' o0 o1 o2 p0 p1 p2 p3 q0 q1 q2 q3 : X}
    (ha : C.Hom 1 a p0 p1) (hb : C.Hom 1 b p1 p2) (hc : C.Hom 1 c p2 p3)
    (ha' : C.Hom 1 a' q0 q1) (hb' : C.Hom 1 b' q1 q2) (hc' : C.Hom 1 c' q2 q3)
    (h1 : C.Hom 0 p1 o0 o1) (h2 : C.Hom 0 p2 o0 o1) (h1' : C.Hom 0 q1 o1 o2)
    (h2' : C.Hom 0 q2 o1 o2) :
    C.tower (C.mul 0 a a') (C.mul 0 b b') (C.mul 0 c c') =
      C.mul 0 (C.tower a b c) (C.tower a' b' c') := by
  have k : 0 < 1 := by decide
  unfold tower
  rw [← Hom.inter k ha hb ha' hb' h1 h1', ← Hom.inter k (ha.mul hb) hc (ha'.mul hb') hc' h2 h2']

end InfCat

/-- One after the other in direction 2, at a place that may be empty. -/
def ocomp : Option St → Option St → Option St
  | some x, some y => some (x.comp y)
  | x, _ => x

theorem ocomp_cases {u v : Option St} (h : u.map St.tgt = v.map St.src) :
    u = v.map St.src ∧ ocomp u v = v ∨ v = u.map St.tgt ∧ ocomp u v = u := by
  cases u with
  | none => cases v with
    | none => exact .inl ⟨rfl, rfl⟩
    | some y => cases h
  | some x => cases v with
    | none => cases h
    | some y =>
      rcases St.comp_cases (Option.some.inj h) with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inl ⟨congrArg some e, congrArg some e'⟩
      · exact .inr ⟨congrArg some e, congrArg some e'⟩

/-! ## A bar with something below and something above it -/

/-- A bar `M` in the middle; `below`, `above` are what can stand below and above it (`none`:
nothing), and `mid x` is what stands in the middle instead of `M`. -/
structure Slab {X : Type u} (C : InfCat X) (q1 q2 : X) (qb qa : Option St → X)
    (below : Option St → X) (mid : St → X) (above : Option St → X) (M : X) : Prop where
  b0 : below none = q1
  a0 : above none = q2
  b1 : ∀ u, C.Hom 1 (below u) (qb u) q1
  a1 : ∀ v, C.Hom 1 (above v) q2 (qa v)
  m1 : ∀ x, C.Hom 1 (mid x) q1 q2
  b2 : ∀ u, C.Hom 2 (below u) (below (u.map St.src)) (below (u.map St.tgt))
  a2 : ∀ v, C.Hom 2 (above v) (above (v.map St.src)) (above (v.map St.tgt))
  m2 : ∀ x, C.Hom 2 (mid x) (mid x.src) (mid x.tgt)
  b3 : ∀ u k, 3 ≤ k → C.Hom k (below u) (below u) (below u)
  a3 : ∀ v k, 3 ≤ k → C.Hom k (above v) (above v) (above v)
  M3 : C.Hom 3 M (mid .a) (mid .s)
  M4 : ∀ k, 4 ≤ k → C.Hom k M M M

namespace Slab

open InfCat

variable {X : Type u} {C : InfCat X} {q1 q2 M : X} {qb qa below above : Option St → X}
  {mid : St → X}

theorem M2 (S : Slab C q1 q2 qb qa below mid above M) : C.Hom 2 M (mid .p) (mid .p') :=
  S.M3.low (S.m2 .a) (by decide)

theorem M1 (S : Slab C q1 q2 qb qa below mid above M) : C.Hom 1 M q1 q2 :=
  S.M3.low (S.m1 .a) (by decide)

theorem hom1 (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) :
    C.Hom 1 (C.tower (below u) M (above v)) (qb u) (qa v) :=
  ((S.b1 u).mul S.M1).mul (S.a1 v)

theorem hom2 (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) :
    C.Hom 2 (C.tower (below u) M (above v))
      (C.tower (below (u.map St.src)) (mid .p) (above (v.map St.src)))
      (C.tower (below (u.map St.tgt)) (mid .p') (above (v.map St.tgt))) :=
  tower_hom (S.b2 u) S.M2 (S.a2 v) (S.b1 u) S.M1 (S.a1 v) (by decide)

theorem hom3 (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) :
    C.Hom 3 (C.tower (below u) M (above v)) (C.tower (below u) (mid .a) (above v))
      (C.tower (below u) (mid .s) (above v)) :=
  tower_hom (S.b3 u 3 (by decide)) S.M3 (S.a3 v 3 (by decide)) (S.b1 u) S.M1 (S.a1 v) (by decide)

theorem hom4 (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) {k : Nat}
    (hk : 4 ≤ k) : C.Hom k (C.tower (below u) M (above v)) (C.tower (below u) M (above v))
      (C.tower (below u) M (above v)) :=
  tower_hom (S.b3 u k (by omega)) (S.M4 k hk) (S.a3 v k (by omega)) (S.b1 u) S.M1 (S.a1 v)
    (by omega)

/-- Something above the bar. -/
theorem comp_above (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) :
    C.mul 1 (C.tower (below u) M (above none)) (above v) = C.tower (below u) M (above v) := by
  unfold tower
  rw [S.a0, ((S.b1 u).mul S.M1).right]

/-- Something below the bar. -/
theorem comp_below (S : Slab C q1 q2 qb qa below mid above M) (u v : Option St) :
    C.mul 1 (below u) (C.tower (below none) M (above v)) = C.tower (below u) M (above v) := by
  unfold tower
  rw [S.b0, S.M1.left, (S.b1 u).assoc S.M1 (S.a1 v)]

theorem place {g : Option St → X}
    (hg : ∀ u, C.Hom 2 (g u) (g (u.map St.src)) (g (u.map St.tgt))) {u v : Option St}
    (e : u.map St.tgt = v.map St.src) : C.mul 2 (g u) (g v) = g (ocomp u v) := by
  rcases ocomp_cases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₂, e₁]; exact (hg v).left
  · rw [e₂, e₁]; exact (hg u).right

/-- The bar first, then something in direction 2 in which the middle is at rest. -/
theorem comp_after (S : Slab C q1 q2 qb qa below mid above M) {u v u' v' : Option St}
    (hu : u.map St.tgt = u'.map St.src) (hv : v.map St.tgt = v'.map St.src) :
    C.mul 2 (C.tower (below u) M (above v)) (C.tower (below u') (mid .p') (above v')) =
      C.tower (below (ocomp u u')) M (above (ocomp v v')) := by
  have b := S.b2 u'
  have a := S.a2 v'
  rw [← hu] at b
  rw [← hv] at a
  have low {g : Option St → X} (hg : ∀ u, C.Hom 2 (g u) (g (u.map St.src)) (g (u.map St.tgt)))
      (w : Option St) {p q : X} (h : C.Hom 1 (g w) p q) : C.Hom 1 (g (w.map St.tgt)) p q := by
    have e := (hg w).tgt
    exact ⟨by rw [← e, C.src_tgt_lt _ (by decide), h.src],
      by rw [← e, C.tgt_tgt_lt _ (by decide), h.tgt]⟩
  rw [tower_inter (S.b2 u) b S.M2 (S.m2 .p') (S.a2 v) a (low S.b2 u (S.b1 u)) (S.m1 .p')
    (low S.a2 v (S.a1 v)), place S.b2 hu, place S.a2 hv, S.M2.right]

/-- The same with the bar as the second. -/
theorem comp_before (S : Slab C q1 q2 qb qa below mid above M) {u v u' v' : Option St}
    (hu : u'.map St.tgt = u.map St.src) (hv : v'.map St.tgt = v.map St.src) :
    C.mul 2 (C.tower (below u') (mid .p) (above v')) (C.tower (below u) M (above v)) =
      C.tower (below (ocomp u' u)) M (above (ocomp v' v)) := by
  have b := S.b2 u
  have a := S.a2 v
  rw [← hu] at b
  rw [← hv] at a
  have low {g : Option St → X} (hg : ∀ u, C.Hom 2 (g u) (g (u.map St.src)) (g (u.map St.tgt)))
      (w : Option St) {p q : X} (h : C.Hom 1 (g w) p q) : C.Hom 1 (g (w.map St.tgt)) p q := by
    have e := (hg w).tgt
    exact ⟨by rw [← e, C.src_tgt_lt _ (by decide), h.src],
      by rw [← e, C.tgt_tgt_lt _ (by decide), h.tgt]⟩
  rw [tower_inter (S.b2 u') b (S.m2 .p) S.M2 (S.a2 v') a (low S.b2 u' (S.b1 u')) (S.m1 .p)
    (low S.a2 v' (S.a1 v')), place S.b2 hu, place S.a2 hv, S.M2.left]

end Slab

/-! ## All arrows of the diagram -/

/-- `x` at the lower place, `v` above it. -/
def lowMid (x : St) : Option St → Col
  | none => .lo x
  | some y => .both x y

/-- `x` at the upper place, `u` below it. -/
def midHi : Option St → St → Col
  | none, x => .hi x
  | some y, x => .both y x

namespace Col

/-- What stands at the lower place. -/
def lower : Col → Option St
  | lo x | both x _ => some x
  | _ => none

/-- What stands at the upper place. -/
def upper : Col → Option St
  | hi x | both _ x => some x
  | _ => none

end Col

/-- The arrows built from the 27 cells: three points; something in the left column, in the right
column, or in both; the bar `A` or `B` with something below and above it; and the arrow that
contains both bars. In the left column stand `P1`, `a1` below and `P2`, `b2` above, in the right one
`P4`, `b4` below and `P3`, `a3` above. -/
inductive Arr
  | pt (i : Fin 3) | L (c : Col) | R (c : Col) | LR (c d : Col)
  | A (u v : Option St) | B (u v : Option St) | AB
  deriving DecidableEq, Repr

namespace Arr

/-- Source and target of arrows without a bar that go from the first to the last point. -/
def srcLR : Nat → Col → Col → Arr
  | 0, _, _ => pt 0
  | k + 1, c, d => LR (c.src (k + 1)) (d.src (k + 1))
def tgtLR : Nat → Col → Col → Arr
  | 0, _, _ => pt 2
  | k + 1, c, d => LR (c.tgt (k + 1)) (d.tgt (k + 1))

/-- Source in direction `k`. -/
def src : Nat → Arr → Arr
  | _, pt i => pt i
  | 0, L _ => pt 0
  | k + 1, L c => L (c.src (k + 1))
  | 0, R _ => pt 1
  | k + 1, R c => R (c.src (k + 1))
  | k, LR c d => srcLR k c d
  | _ + 4, A u v => A u v
  | k, A u v => srcLR k (lowMid .a v) (midHi u .a)
  | _ + 4, B u v => B u v
  | k, B u v => srcLR k (midHi u .a) (lowMid .a v)
  | _ + 4, AB => AB
  | k, AB => srcLR k (.both .a .a) (.both .a .a)

/-- Target in direction `k`. -/
def tgt : Nat → Arr → Arr
  | _, pt i => pt i
  | 0, L _ => pt 1
  | k + 1, L c => L (c.tgt (k + 1))
  | 0, R _ => pt 2
  | k + 1, R c => R (c.tgt (k + 1))
  | k, LR c d => tgtLR k c d
  | _ + 4, A u v => A u v
  | 3, A u v => LR (lowMid .s v) (midHi u .s)
  | k, A u v => tgtLR k (lowMid .a v) (midHi u .a)
  | _ + 4, B u v => B u v
  | 3, B u v => LR (midHi u .s) (lowMid .s v)
  | k, B u v => tgtLR k (midHi u .a) (lowMid .a v)
  | _ + 4, AB => AB
  | 3, AB => LR (.both .s .s) (.both .s .s)
  | k, AB => tgtLR k (.both .a .a) (.both .a .a)

/-- A bar with `u` below and `v` above it, and then something in direction `k` with `u'`, `v'` at
these two places. -/
def after (k : Nat) (M : Option St → Option St → Arr) (u v u' v' : Option St) : Arr :=
  match k with
  | 1 => M u (v.or v')
  | 2 => M (ocomp u u') (ocomp v v')
  | _ => M u v

/-- The same with the bar as the second. -/
def before (k : Nat) (M : Option St → Option St → Arr) (u' v' u v : Option St) : Arr :=
  match k with
  | 1 => M (u.or u') v
  | 2 => M (ocomp u' u) (ocomp v' v)
  | _ => M u v

/-- The composite in direction `k`, where it exists. -/
def comp (k : Nat) : Arr → Arr → Arr
  | AB, _ | _, AB => AB
  | A _ _, B _ _ | B _ _, A _ _ => AB
  | A u v, LR c d => after k A u v d.lower c.upper
  | LR c d, A u v => before k A d.lower c.upper u v
  | B u v, LR c d => after k B u v c.lower d.upper
  | LR c d, B u v => before k B c.lower d.upper u v
  | A u v, _ | _, A u v => A u v
  | B u v, _ | _, B u v => B u v
  | LR c d, LR c' d' => LR (c.comp k c') (d.comp k d')
  | L c, L c' => L (c.comp k c')
  | R c, R c' => R (c.comp k c')
  | L c, R d => LR c d
  | pt _, y => y
  | x, _ => x

end Arr

/-! ## A number for every arrow without a bar -/

section Value

universe v

variable {A : Type u} [Add A] [Zero A]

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

/-- Maps that keep sums and zero carry values to values. -/
theorem Arr.map_value {B : Type v} [Add B] [Zero B] {φ : A → B} (h₀ : φ 0 = 0)
    (h : ∀ x y, φ (x + y) = φ x + φ y) (v w : A) (t : Arr) :
    φ (t.value v w) = t.value (φ v) (φ w) := by
  have st (r : A) (y : St) : φ (y.value r) = y.value (φ r) := by
    cases y <;> first | rfl | exact h₀
  have col (r s : A) (c : Col) : φ (c.value r s) = c.value (φ r) (φ s) := by
    cases c with
    | e i => exact h₀
    | lo x => exact st r x
    | hi y => exact st s y
    | both x y => exact (h _ _).trans (congr (congrArg HAdd.hAdd (st r x)) (st s y))
  cases t with
  | L c => exact col v w c
  | R d => exact col w v d
  | LR c d => exact (h _ _).trans (congr (congrArg HAdd.hAdd (col v w c)) (col w v d))
  | _ => exact h₀

end Value

/-! ## The values of the arrows in a category -/

/-- `e` where nothing stands. -/
def orElse {X : Type u} (e : X) (g : St → X) : Option St → X
  | none => e
  | some x => g x

namespace Column

open InfCat

variable {X : Type u} {C : InfCat X} {y0 y1 : X} {f : Fin 3 → X} {l h : St → X}

theorem low1 (H : Column C y0 y1 f l h) (u : Option St) :
    C.Hom 1 (orElse (f 1) l u) (orElse (f 1) (fun _ => f 0) u) (f 1) := by
  cases u with
  | none => exact H.f_rest 1 (Nat.le_refl 1)
  | some x => exact H.hl x

theorem up1 (H : Column C y0 y1 f l h) (v : Option St) :
    C.Hom 1 (orElse (f 1) h v) (f 1) (orElse (f 1) (fun _ => f 2) v) := by
  cases v with
  | none => exact H.f_rest 1 (Nat.le_refl 1)
  | some x => exact H.hh x

theorem low2 (H : Column C y0 y1 f l h) (u : Option St) :
    C.Hom 2 (orElse (f 1) l u) (orElse (f 1) l (u.map St.src)) (orElse (f 1) l (u.map St.tgt)) := by
  cases u with
  | none => exact H.f_rest 1 (by decide)
  | some x => exact H.l2 x

theorem up2 (H : Column C y0 y1 f l h) (v : Option St) :
    C.Hom 2 (orElse (f 1) h v) (orElse (f 1) h (v.map St.src)) (orElse (f 1) h (v.map St.tgt)) := by
  cases v with
  | none => exact H.f_rest 1 (by decide)
  | some x => exact H.h2 x

theorem low3 (H : Column C y0 y1 f l h) (u : Option St) {k : Nat} (hk : 3 ≤ k) :
    C.Hom k (orElse (f 1) l u) (orElse (f 1) l u) (orElse (f 1) l u) := by
  cases u with
  | none => exact H.f_rest 1 (by omega)
  | some x => exact H.l3 x k hk

theorem up3 (H : Column C y0 y1 f l h) (v : Option St) {k : Nat} (hk : 3 ≤ k) :
    C.Hom k (orElse (f 1) h v) (orElse (f 1) h v) (orElse (f 1) h v) := by
  cases v with
  | none => exact H.f_rest 1 (by omega)
  | some x => exact H.h3 x k hk

theorem low0 (H : Column C y0 y1 f l h) (u : Option St) : C.Hom 0 (orElse (f 1) l u) y0 y1 :=
  (H.low1 u).low (by cases u <;> exact H.hf _) (by decide)

theorem up0 (H : Column C y0 y1 f l h) (v : Option St) : C.Hom 0 (orElse (f 1) h v) y0 y1 :=
  (H.up1 v).low (H.hf 1) (by decide)

theorem tower_lowMid (H : Column C y0 y1 f l h) (x : St) (v : Option St) :
    C.tower (f 0) (l x) (orElse (f 1) h v) = val C f l h (lowMid x v) := by
  unfold tower
  rw [(H.hl x).left]
  cases v with
  | none => exact (H.hl x).right
  | some y => rfl

theorem tower_midHi (H : Column C y0 y1 f l h) (u : Option St) (x : St) :
    C.tower (orElse (f 1) l u) (h x) (f 2) = val C f l h (midHi u x) := by
  unfold tower
  rw [((H.low1 u).mul (H.hh x)).right]
  cases u with
  | none => exact (H.hh x).left
  | some y => rfl

end Column

/-- The 27 cells: points `x`, 1-cells `f` (left) and `g` (right), what can stand at the four places,
and the bars. -/
structure Cells (X : Type u) where
  x : Fin 3 → X
  f : Fin 3 → X
  g : Fin 3 → X
  l1 : St → X
  l2 : St → X
  r4 : St → X
  r3 : St → X
  A : X
  B : X

namespace Cells

open InfCat

variable {X : Type u}

/-- The cells fit together as in the diagram. This says nothing about their dimensions (see
`HasDims`; with them the conditions of rest follow, `drawn_of_dims`), and the cells may coincide. -/
structure Drawn (D : Cells X) (C : InfCat X) : Prop where
  L : Column C (D.x 0) (D.x 1) D.f D.l1 D.l2
  R : Column C (D.x 1) (D.x 2) D.g D.r4 D.r3
  A3 : C.Hom 3 D.A (C.mul 0 (D.l1 .a) (D.r3 .a)) (C.mul 0 (D.l1 .s) (D.r3 .s))
  B3 : C.Hom 3 D.B (C.mul 0 (D.l2 .a) (D.r4 .a)) (C.mul 0 (D.l2 .s) (D.r4 .s))
  A4 : ∀ k, 4 ≤ k → C.Hom k D.A D.A D.A
  B4 : ∀ k, 4 ≤ k → C.Hom k D.B D.B D.B

/-- Both columns, side by side. -/
noncomputable def pair (D : Cells X) (C : InfCat X) (c d : Col) : X :=
  C.mul 0 (Column.val C D.f D.l1 D.l2 c) (Column.val C D.g D.r4 D.r3 d)

/-- What stands below and above the bars. -/
noncomputable def belowA (D : Cells X) (C : InfCat X) (u : Option St) : X :=
  C.mul 0 (D.f 0) (orElse (D.g 1) D.r4 u)
noncomputable def aboveA (D : Cells X) (C : InfCat X) (v : Option St) : X :=
  C.mul 0 (orElse (D.f 1) D.l2 v) (D.g 2)
noncomputable def belowB (D : Cells X) (C : InfCat X) (u : Option St) : X :=
  C.mul 0 (orElse (D.f 1) D.l1 u) (D.g 0)
noncomputable def aboveB (D : Cells X) (C : InfCat X) (v : Option St) : X :=
  C.mul 0 (D.f 2) (orElse (D.g 1) D.r3 v)

/-- The bars with something below and above them. -/
noncomputable def valA (D : Cells X) (C : InfCat X) (u v : Option St) : X :=
  C.tower (D.belowA C u) D.A (D.aboveA C v)
noncomputable def valB (D : Cells X) (C : InfCat X) (u v : Option St) : X :=
  C.tower (D.belowB C u) D.B (D.aboveB C v)

/-- **The value of an arrow.** -/
noncomputable def val (D : Cells X) (C : InfCat X) : Arr → X
  | .pt i => D.x i
  | .L c => Column.val C D.f D.l1 D.l2 c
  | .R c => Column.val C D.g D.r4 D.r3 c
  | .LR c d => D.pair C c d
  | .A u v => D.valA C u v
  | .B u v => D.valB C u v
  | .AB => C.mul 2 (D.valA C (some .p) (some .p)) (D.valB C (some .p') (some .p'))

variable {D : Cells X} {C : InfCat X}

theorem Drawn.pair_hom (H : D.Drawn C) (c d : Col) {k : Nat} (hk : 1 ≤ k) :
    C.Hom k (D.pair C c d) (D.pair C (c.src k) (d.src k)) (D.pair C (c.tgt k) (d.tgt k)) :=
  (H.L.val_hom c hk).mul_gt (H.R.val_hom d hk) (H.L.val0 c) (H.R.val0 d) hk

theorem Drawn.pair0 (H : D.Drawn C) (c d : Col) : C.Hom 0 (D.pair C c d) (D.x 0) (D.x 2) :=
  (H.L.val0 c).mul (H.R.val0 d)

theorem Drawn.pair_comp (H : D.Drawn C) {c d c' d' : Col} {k : Nat} (hk : 1 ≤ k)
    (e : c.tgt k = c'.src k) (e' : d.tgt k = d'.src k) :
    C.mul k (D.pair C c d) (D.pair C c' d') = D.pair C (c.comp k c') (d.comp k d') := by
  have h₁ := H.L.val_hom c' hk
  have h₂ := H.R.val_hom d' hk
  rw [← e] at h₁
  rw [← e'] at h₂
  have r := Hom.inter hk (H.L.val_hom c hk) h₁ (H.R.val_hom d hk) h₂ (H.L.val0 _) (H.R.val0 _)
  rw [H.L.val_comp hk e, H.R.val_comp hk e'] at r
  exact r.symm

/-- `A` in its frame. -/
theorem Drawn.slabA (H : D.Drawn C) :
    Slab C (C.mul 0 (D.f 0) (D.g 1)) (C.mul 0 (D.f 1) (D.g 2))
      (fun u => C.mul 0 (D.f 0) (orElse (D.g 1) (fun _ => D.g 0) u))
      (fun v => C.mul 0 (orElse (D.f 1) (fun _ => D.f 2) v) (D.g 2))
      (D.belowA C) (fun x => C.mul 0 (D.l1 x) (D.r3 x)) (D.aboveA C) D.A where
  b0 := rfl
  a0 := rfl
  b1 u := (H.L.f_rest 0 (Nat.le_refl 1)).mul_gt (H.R.low1 u) (H.L.hf 0) (H.R.low0 u) (by decide)
  a1 v := (H.L.up1 v).mul_gt (H.R.f_rest 2 (Nat.le_refl 1)) (H.L.up0 v) (H.R.hf 2) (by decide)
  m1 x := (H.L.hl x).mul_gt (H.R.hh x) (H.L.val0 (.lo x)) (H.R.val0 (.hi x)) (by decide)
  b2 u := (H.L.f_rest 0 (by decide)).mul_gt (H.R.low2 u) (H.L.hf 0) (H.R.low0 u) (by decide)
  a2 v := (H.L.up2 v).mul_gt (H.R.f_rest 2 (by decide)) (H.L.up0 v) (H.R.hf 2) (by decide)
  m2 x := (H.L.l2 x).mul_gt (H.R.h2 x) (H.L.val0 (.lo x)) (H.R.val0 (.hi x)) (by decide)
  b3 u k hk := (H.L.f_rest 0 (by omega)).mul_gt (H.R.low3 u hk) (H.L.hf 0) (H.R.low0 u) (by omega)
  a3 v k hk := (H.L.up3 v hk).mul_gt (H.R.f_rest 2 (by omega)) (H.L.up0 v) (H.R.hf 2) (by omega)
  M3 := H.A3
  M4 := H.A4

/-- `B` in its frame. -/
theorem Drawn.slabB (H : D.Drawn C) :
    Slab C (C.mul 0 (D.f 1) (D.g 0)) (C.mul 0 (D.f 2) (D.g 1))
      (fun u => C.mul 0 (orElse (D.f 1) (fun _ => D.f 0) u) (D.g 0))
      (fun v => C.mul 0 (D.f 2) (orElse (D.g 1) (fun _ => D.g 2) v))
      (D.belowB C) (fun x => C.mul 0 (D.l2 x) (D.r4 x)) (D.aboveB C) D.B where
  b0 := rfl
  a0 := rfl
  b1 u := (H.L.low1 u).mul_gt (H.R.f_rest 0 (Nat.le_refl 1)) (H.L.low0 u) (H.R.hf 0) (by decide)
  a1 v := (H.L.f_rest 2 (Nat.le_refl 1)).mul_gt (H.R.up1 v) (H.L.hf 2) (H.R.up0 v) (by decide)
  m1 x := (H.L.hh x).mul_gt (H.R.hl x) (H.L.val0 (.hi x)) (H.R.val0 (.lo x)) (by decide)
  b2 u := (H.L.low2 u).mul_gt (H.R.f_rest 0 (by decide)) (H.L.low0 u) (H.R.hf 0) (by decide)
  a2 v := (H.L.f_rest 2 (by decide)).mul_gt (H.R.up2 v) (H.L.hf 2) (H.R.up0 v) (by decide)
  m2 x := (H.L.h2 x).mul_gt (H.R.l2 x) (H.L.val0 (.hi x)) (H.R.val0 (.lo x)) (by decide)
  b3 u k hk := (H.L.low3 u hk).mul_gt (H.R.f_rest 0 (by omega)) (H.L.low0 u) (H.R.hf 0) (by omega)
  a3 v k hk := (H.L.f_rest 2 (by omega)).mul_gt (H.R.up3 v hk) (H.L.hf 2) (H.R.up0 v) (by omega)
  M3 := H.B3
  M4 := H.B4

/-- The frame of `A` with something at rest in the middle, seen as two columns. -/
theorem Drawn.flatA (H : D.Drawn C) (u v : Option St) (x : St) :
    C.tower (D.belowA C u) (C.mul 0 (D.l1 x) (D.r3 x)) (D.aboveA C v) =
      D.pair C (lowMid x v) (midHi u x) := by
  unfold belowA aboveA pair
  rw [tower_flat (H.L.f_rest 0 (Nat.le_refl 1)) (H.L.hl x) (H.L.up1 v) (H.R.low1 u) (H.R.hh x)
    (H.R.f_rest 2 (Nat.le_refl 1)) (H.L.hf 0) (H.L.hf 1) (H.R.hf 1) (H.R.hf 2),
    H.L.tower_lowMid, H.R.tower_midHi]

theorem Drawn.flatB (H : D.Drawn C) (u v : Option St) (x : St) :
    C.tower (D.belowB C u) (C.mul 0 (D.l2 x) (D.r4 x)) (D.aboveB C v) =
      D.pair C (midHi u x) (lowMid x v) := by
  unfold belowB aboveB pair
  rw [tower_flat (H.L.low1 u) (H.L.hh x) (H.L.f_rest 2 (Nat.le_refl 1))
    (H.R.f_rest 0 (Nat.le_refl 1)) (H.R.hl x) (H.R.up1 v) (H.L.hf 1) (H.L.hf 2) (H.R.hf 0)
    (H.R.hf 1), H.L.tower_midHi, H.R.tower_lowMid]

theorem Drawn.pt_hom (H : D.Drawn C) (i : Fin 3) (k : Nat) :
    C.Hom k (D.x i) (D.x i) (D.x i) :=
  match i with
  | 0 => (H.L.hf 0).rest_src (Nat.zero_le k)
  | 1 => (H.L.hf 0).rest_tgt (Nat.zero_le k)
  | 2 => (H.R.hf 0).rest_tgt (Nat.zero_le k)

/-- The diagram in the form of `InfCat.Bars`. -/
theorem Drawn.bars (H : D.Drawn C) :
    Bars C (D.x 0) (D.x 1) (D.x 2) (D.f 0) (D.f 1) (D.f 2) (D.g 0) (D.g 1) (D.g 2)
      (D.l1 .p) (D.l1 .p') (D.l2 .p) (D.l2 .p') (D.r3 .p) (D.r3 .p') (D.r4 .p) (D.r4 .p')
      (D.l1 .a) (D.l1 .s) (D.r3 .a) (D.r3 .s) (D.l2 .a) (D.l2 .s) (D.r4 .a) (D.r4 .s)
      D.A D.B :=
  ⟨H.L.hf 0, H.L.hf 1, H.L.hf 2, H.R.hf 0, H.R.hf 1, H.R.hf 2, H.L.hl .p, H.L.hl .p', H.L.hh .p,
    H.L.hh .p', H.R.hl .p, H.R.hl .p', H.R.hh .p, H.R.hh .p', H.L.l2 .a, H.L.l2 .s, H.R.h2 .a,
    H.R.h2 .s, H.L.h2 .a, H.L.h2 .s, H.R.l2 .a, H.R.l2 .s, H.A3, H.B3⟩

/-- **The equations of the crossing**: the four ways to build the arrow with both bars. -/
theorem Drawn.crossing (H : D.Drawn C) :
    C.mul 2 (D.valB C (some .p) (some .p)) (D.valA C (some .p') (some .p')) = D.val C .AB ∧
    C.mul 3 (D.valA C (some .a) (some .a)) (D.valB C (some .s) (some .s)) = D.val C .AB ∧
    C.mul 3 (D.valB C (some .a) (some .a)) (D.valA C (some .s) (some .s)) = D.val C .AB := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := loop H.bars
  exact ⟨h₃.trans h₄, h₁.symm, h₄⟩

theorem Drawn.homA (H : D.Drawn C) (u v : Option St) :
    C.Hom 3 (D.valA C u v) (D.pair C (lowMid .a v) (midHi u .a))
      (D.pair C (lowMid .s v) (midHi u .s)) := by
  rw [← H.flatA, ← H.flatA]; exact H.slabA.hom3 u v

theorem Drawn.homB (H : D.Drawn C) (u v : Option St) :
    C.Hom 3 (D.valB C u v) (D.pair C (midHi u .a) (lowMid .a v))
      (D.pair C (midHi u .s) (lowMid .s v)) := by
  rw [← H.flatB, ← H.flatB]; exact H.slabB.hom3 u v

theorem Drawn.homAB (H : D.Drawn C) :
    C.Hom 3 (D.val C .AB) (D.pair C (.both .a .a) (.both .a .a))
      (D.pair C (.both .s .s) (.both .s .s)) := by
  rw [← H.crossing.2.1]
  exact ⟨((H.homA (some .a) (some .a)).mul (H.homB (some .s) (some .s))).src,
    ((H.homA (some .a) (some .a)).mul (H.homB (some .s) (some .s))).tgt⟩

theorem Drawn.homAB4 (H : D.Drawn C) {k : Nat} (hk : 4 ≤ k) :
    C.Hom k (D.val C .AB) (D.val C .AB) (D.val C .AB) := by
  rw [← H.crossing.2.1]
  exact (H.slabA.hom4 _ _ hk).mul_gt (H.slabB.hom4 _ _ hk) (H.homA (some .a) (some .a))
    (H.homB (some .s) (some .s)) (by omega)

/-- **Ends go to ends.** -/
theorem Drawn.val_hom (H : D.Drawn C) (k : Nat) (t : Arr) :
    C.Hom k (D.val C t) (D.val C (t.src k)) (D.val C (t.tgt k)) := by
  have low {M : X} {c d c' d' : Col} (h : C.Hom 3 M (D.pair C c d) (D.pair C c' d')) :
      C.Hom 0 M (D.x 0) (D.x 2) ∧
      C.Hom 1 M (D.pair C (c.src 1) (d.src 1)) (D.pair C (c.tgt 1) (d.tgt 1)) ∧
      C.Hom 2 M (D.pair C (c.src 2) (d.src 2)) (D.pair C (c.tgt 2) (d.tgt 2)) :=
    ⟨h.low (H.pair0 c d) (by decide), h.low (H.pair_hom c d (by decide)) (by decide),
      h.low (H.pair_hom c d (by decide)) (by decide)⟩
  cases t with
  | pt i => exact H.pt_hom i k
  | L c => cases k with
    | zero => exact H.L.val0 c
    | succ k => exact H.L.val_hom c (Nat.succ_le_succ (Nat.zero_le k))
  | R c => cases k with
    | zero => exact H.R.val0 c
    | succ k => exact H.R.val_hom c (Nat.succ_le_succ (Nat.zero_le k))
  | LR c d => cases k with
    | zero => exact H.pair0 c d
    | succ k => exact H.pair_hom c d (Nat.succ_le_succ (Nat.zero_le k))
  | A u v => match k with
    | 0 => exact (low (H.homA u v)).1
    | 1 => exact (low (H.homA u v)).2.1
    | 2 => exact (low (H.homA u v)).2.2
    | 3 => exact H.homA u v
    | k + 4 => exact H.slabA.hom4 u v (Nat.le_add_left 4 k)
  | B u v => match k with
    | 0 => exact (low (H.homB u v)).1
    | 1 => exact (low (H.homB u v)).2.1
    | 2 => exact (low (H.homB u v)).2.2
    | 3 => exact H.homB u v
    | k + 4 => exact H.slabB.hom4 u v (Nat.le_add_left 4 k)
  | AB => match k with
    | 0 => exact (low H.homAB).1
    | 1 => exact (low H.homAB).2.1
    | 2 => exact (low H.homAB).2.2
    | 3 => exact H.homAB
    | k + 4 => exact H.homAB4 (Nat.le_add_left 4 k)

theorem Drawn.right_of (H : D.Drawn C) {k : Nat} {s t : Arr} (h : t = s.tgt k) :
    C.mul k (D.val C s) (D.val C t) = D.val C s := by
  rw [h]; exact (H.val_hom k s).right

theorem Drawn.left_of (H : D.Drawn C) {k : Nat} {s t : Arr} (h : s = t.src k) :
    C.mul k (D.val C s) (D.val C t) = D.val C t := by
  rw [h]; exact (H.val_hom k t).left

end Cells

/-! ## What can be composed with a bar -/

namespace St

theorem eq_p' {x : St} (h : .p' = x.src) : x = .p' := by cases x <;> first | rfl | cases h
theorem eq_p {x : St} (h : x.tgt = .p) : x = .p := by cases x <;> first | rfl | cases h

theorem map_p' {u : Option St} (h : u.map St.src = some .p') : u = some .p' := by
  cases u with
  | none => cases h
  | some x => exact congrArg some (eq_p' (Option.some.inj h).symm)

theorem map_p {u : Option St} (h : u.map St.tgt = some .p) : u = some .p := by
  cases u with
  | none => cases h
  | some x => exact congrArg some (eq_p (Option.some.inj h))

end St

theorem lowMid_map (g : St → St) (x : St) (v : Option St) :
    (lowMid x v).map g = lowMid (g x) (v.map g) := by cases v <;> rfl

theorem midHi_map (g : St → St) (u : Option St) (x : St) :
    (midHi u x).map g = midHi (u.map g) (g x) := by cases u <;> rfl

theorem lowMid_top (x y : St) (v : Option St) : (lowMid x v).top = (lowMid y v).top := by
  cases v <;> rfl

theorem midHi_top (u : Option St) (x : St) : (midHi u x).top = 2 := by cases u <;> rfl
theorem lowMid_bot (x : St) (v : Option St) : (lowMid x v).bot = 0 := by cases v <;> rfl

namespace Col

theorem lowMid_after {c : Col} {w : Option St} (h : lowMid .p' w = c.map St.src) :
    c = lowMid .p' c.upper ∧ w = c.upper.map St.src := by
  cases w <;> cases c <;> first | (cases h; done) | skip
  · exact ⟨congrArg lo (St.eq_p' (lo.inj h)), rfl⟩
  · exact ⟨congrArg (both · _) (St.eq_p' (both.inj h).1), congrArg some (both.inj h).2⟩

theorem midHi_after {c : Col} {w : Option St} (h : midHi w .p' = c.map St.src) :
    c = midHi c.lower .p' ∧ w = c.lower.map St.src := by
  cases w <;> cases c <;> first | (cases h; done) | skip
  · exact ⟨congrArg hi (St.eq_p' (hi.inj h)), rfl⟩
  · exact ⟨congrArg (both _) (St.eq_p' (both.inj h).2), congrArg some (both.inj h).1⟩

theorem lowMid_before {c : Col} {w : Option St} (h : c.map St.tgt = lowMid .p w) :
    c = lowMid .p c.upper ∧ c.upper.map St.tgt = w := by
  cases w <;> cases c <;> first | (cases h; done) | skip
  · exact ⟨congrArg lo (St.eq_p (lo.inj h)), rfl⟩
  · exact ⟨congrArg (both · _) (St.eq_p (both.inj h).1), congrArg some (both.inj h).2⟩

theorem midHi_before {c : Col} {w : Option St} (h : c.map St.tgt = midHi w .p) :
    c = midHi c.lower .p ∧ c.lower.map St.tgt = w := by
  cases w <;> cases c <;> first | (cases h; done) | skip
  · exact ⟨congrArg hi (St.eq_p (hi.inj h)), rfl⟩
  · exact ⟨congrArg (both _) (St.eq_p (both.inj h).2), congrArg some (both.inj h).1⟩

/-- The same column seen from both bars: both places are filled. -/
theorem cross {x y : St} {v u : Option St} (h : lowMid x v = midHi u y) :
    v = some y ∧ u = some x := by
  cases v <;> cases u <;> first | (cases h; done) | skip
  exact ⟨congrArg some (both.inj h).2, congrArg some (both.inj h).1.symm⟩

theorem eq_e2 {c : Col} (h : 2 = c.bot) : c = e 2 := by
  cases c with
  | e i => exact congrArg e h.symm
  | _ => cases h

theorem eq_e0 {c : Col} (h : c.top = 0) : c = e 0 := by
  cases c with
  | e i => exact congrArg e h
  | _ => cases h

end Col

namespace Column

open InfCat

variable {X : Type u} {C : InfCat X} {f : Fin 3 → X} {l h : St → X}

theorem val_upper {c : Col} (hc : 1 = c.bot) : val C f l h c = orElse (f 1) h c.upper := by
  cases c with
  | e i => exact congrArg f (show i = 1 from hc.symm)
  | hi x => rfl
  | _ => cases hc

theorem val_lower {c : Col} (hc : c.top = 1) : val C f l h c = orElse (f 1) l c.lower := by
  cases c with
  | e i => exact congrArg f hc
  | lo x => rfl
  | _ => cases hc

end Column

namespace Cells

open InfCat

variable {X : Type u} {D : Cells X} {C : InfCat X}

theorem pt_ne {i j : Fin 3} (h : Arr.pt i = Arr.pt j) (hn : i ≠ j) {P : Prop} : P :=
  absurd (Arr.pt.inj h) hn

theorem Drawn.afterA (H : D.Drawn C) {k : Nat} {u v : Option St} {c d : Col}
    (h : (Arr.A u v).tgt k = (Arr.LR c d).src k) :
    C.mul k (D.valA C u v) (D.pair C c d) = D.val C (.after k .A u v d.lower c.upper) := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    have h₁ : (lowMid .a v).top = c.bot := Col.e.inj h₁
    have h₂ : 2 = d.bot := (midHi_top u .a).symm.trans (Col.e.inj h₂)
    obtain rfl := Col.eq_e2 h₂
    cases v with
    | none =>
      have e : D.pair C c (.e 2) = D.aboveA C c.upper := by
        unfold pair aboveA
        rw [Column.val_upper h₁]; rfl
      rw [e]
      exact H.slabA.comp_above u c.upper
    | some y =>
      obtain rfl := Col.eq_e2 h₁
      exact (H.slabA.hom1 u (some y)).right
  | 2 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₁'⟩ := Col.lowMid_after ((lowMid_map St.tgt .a v).symm.trans h₁)
    obtain ⟨e₂, e₂'⟩ := Col.midHi_after ((midHi_map St.tgt u .a).symm.trans h₂)
    have e : D.pair C c d = C.tower (D.belowA C d.lower) (C.mul 0 (D.l1 .p') (D.r3 .p'))
        (D.aboveA C c.upper) := by
      rw [H.flatA, ← e₁, ← e₂]
    rw [e]
    exact H.slabA.comp_after e₂' e₁'
  | 3 => exact H.right_of (s := .A u v) (t := .LR c d) h.symm
  | k + 4 => cases h

theorem Drawn.afterB (H : D.Drawn C) {k : Nat} {u v : Option St} {c d : Col}
    (h : (Arr.B u v).tgt k = (Arr.LR c d).src k) :
    C.mul k (D.valB C u v) (D.pair C c d) = D.val C (.after k .B u v c.lower d.upper) := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    have h₁ : 2 = c.bot := (midHi_top u .a).symm.trans (Col.e.inj h₁)
    have h₂ : (lowMid .a v).top = d.bot := Col.e.inj h₂
    obtain rfl := Col.eq_e2 h₁
    cases v with
    | none =>
      have e : D.pair C (.e 2) d = D.aboveB C d.upper := by
        unfold pair aboveB
        rw [Column.val_upper h₂]; rfl
      rw [e]
      exact H.slabB.comp_above u d.upper
    | some y =>
      obtain rfl := Col.eq_e2 h₂
      exact (H.slabB.hom1 u (some y)).right
  | 2 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₁'⟩ := Col.midHi_after ((midHi_map St.tgt u .a).symm.trans h₁)
    obtain ⟨e₂, e₂'⟩ := Col.lowMid_after ((lowMid_map St.tgt .a v).symm.trans h₂)
    have e : D.pair C c d = C.tower (D.belowB C c.lower) (C.mul 0 (D.l2 .p') (D.r4 .p'))
        (D.aboveB C d.upper) := by
      rw [H.flatB, ← e₁, ← e₂]
    rw [e]
    exact H.slabB.comp_after e₁' e₂'
  | 3 => exact H.right_of (s := .B u v) (t := .LR c d) h.symm
  | k + 4 => cases h

theorem Drawn.beforeA (H : D.Drawn C) {k : Nat} {u v : Option St} {c d : Col}
    (h : (Arr.LR c d).tgt k = (Arr.A u v).src k) :
    C.mul k (D.pair C c d) (D.valA C u v) = D.val C (.before k .A d.lower c.upper u v) := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    have h₁ : c.top = 0 := (Col.e.inj h₁).trans (lowMid_bot .a v)
    have h₂ : d.top = (midHi u .a).bot := Col.e.inj h₂
    obtain rfl := Col.eq_e0 h₁
    cases u with
    | none =>
      have e : D.pair C (.e 0) d = D.belowA C d.lower := by
        unfold pair belowA
        rw [Column.val_lower h₂]; rfl
      rw [e]
      exact H.slabA.comp_below d.lower v
    | some y =>
      obtain rfl := Col.eq_e0 h₂
      exact (H.slabA.hom1 (some y) v).left
  | 2 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₁'⟩ := Col.lowMid_before (h₁.trans (lowMid_map St.src .a v))
    obtain ⟨e₂, e₂'⟩ := Col.midHi_before (h₂.trans (midHi_map St.src u .a))
    have e : D.pair C c d = C.tower (D.belowA C d.lower) (C.mul 0 (D.l1 .p) (D.r3 .p))
        (D.aboveA C c.upper) := by
      rw [H.flatA, ← e₁, ← e₂]
    rw [e]
    exact H.slabA.comp_before e₂' e₁'
  | 3 => exact H.left_of (s := .LR c d) (t := .A u v) h
  | k + 4 => cases h

theorem Drawn.beforeB (H : D.Drawn C) {k : Nat} {u v : Option St} {c d : Col}
    (h : (Arr.LR c d).tgt k = (Arr.B u v).src k) :
    C.mul k (D.pair C c d) (D.valB C u v) = D.val C (.before k .B c.lower d.upper u v) := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    have h₁ : c.top = (midHi u .a).bot := Col.e.inj h₁
    have h₂ : d.top = 0 := (Col.e.inj h₂).trans (lowMid_bot .a v)
    obtain rfl := Col.eq_e0 h₂
    cases u with
    | none =>
      have e : D.pair C c (.e 0) = D.belowB C c.lower := by
        unfold pair belowB
        rw [Column.val_lower h₁]; rfl
      rw [e]
      exact H.slabB.comp_below c.lower v
    | some y =>
      obtain rfl := Col.eq_e0 h₁
      exact (H.slabB.hom1 (some y) v).left
  | 2 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₁'⟩ := Col.midHi_before (h₁.trans (midHi_map St.src u .a))
    obtain ⟨e₂, e₂'⟩ := Col.lowMid_before (h₂.trans (lowMid_map St.src .a v))
    have e : D.pair C c d = C.tower (D.belowB C c.lower) (C.mul 0 (D.l2 .p) (D.r4 .p))
        (D.aboveB C d.upper) := by
      rw [H.flatB, ← e₁, ← e₂]
    rw [e]
    exact H.slabB.comp_before e₁' e₂'
  | 3 => exact H.left_of (s := .LR c d) (t := .B u v) h
  | k + 4 => cases h

/-! ### The arrow with both bars -/

theorem Drawn.compAB (H : D.Drawn C) {k : Nat} {u v u' v' : Option St}
    (h : (Arr.A u v).tgt k = (Arr.B u' v').src k) :
    C.mul k (D.valA C u v) (D.valB C u' v') = D.val C .AB := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    have h₂ := (Col.e.inj (Arr.LR.inj h).2).symm.trans (midHi_top u .a)
    rw [lowMid_bot] at h₂
    exact absurd h₂ (by decide)
  | 2 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₂⟩ := Col.cross ((lowMid_map St.tgt .a v).symm.trans
      (h₁.trans (midHi_map St.src u' .a)))
    obtain ⟨e₃, e₄⟩ := Col.cross ((lowMid_map St.src .a v').symm.trans
      (h₂.symm.trans (midHi_map St.tgt u .a)))
    obtain rfl := St.map_p e₁
    obtain rfl := St.map_p' e₂
    obtain rfl := St.map_p' e₃
    obtain rfl := St.map_p e₄
    rfl
  | 3 =>
    obtain ⟨h₁, h₂⟩ := Arr.LR.inj h
    obtain ⟨rfl, rfl⟩ := Col.cross h₁
    obtain ⟨rfl, rfl⟩ := Col.cross h₂.symm
    exact H.crossing.2.1
  | k + 4 => cases h

theorem Drawn.compBA (H : D.Drawn C) {k : Nat} {u v u' v' : Option St}
    (h : (Arr.B u v).tgt k = (Arr.A u' v').src k) :
    C.mul k (D.valB C u v) (D.valA C u' v') = D.val C .AB := by
  match k with
  | 0 => exact pt_ne h (by decide)
  | 1 =>
    have h₂ := (Col.e.inj (Arr.LR.inj h).1).symm.trans (midHi_top u .a)
    rw [lowMid_bot] at h₂
    exact absurd h₂ (by decide)
  | 2 =>
    obtain ⟨h₂, h₁⟩ := Arr.LR.inj h
    obtain ⟨e₁, e₂⟩ := Col.cross ((lowMid_map St.tgt .a v).symm.trans
      (h₁.trans (midHi_map St.src u' .a)))
    obtain ⟨e₃, e₄⟩ := Col.cross ((lowMid_map St.src .a v').symm.trans
      (h₂.symm.trans (midHi_map St.tgt u .a)))
    obtain rfl := St.map_p e₁
    obtain rfl := St.map_p' e₂
    obtain rfl := St.map_p' e₃
    obtain rfl := St.map_p e₄
    exact H.crossing.1
  | 3 =>
    obtain ⟨h₂, h₁⟩ := Arr.LR.inj h
    obtain ⟨rfl, rfl⟩ := Col.cross h₁
    obtain ⟨rfl, rfl⟩ := Col.cross h₂.symm
    exact H.crossing.2.2
  | k + 4 => cases h

end Cells

namespace Arr

/-- After the arrow with both bars only ends can follow, and before it only ends can come. -/
theorem eq_tgt_AB {k : Nat} {t : Arr} (h : AB.tgt k = t.src k) : t = AB.tgt k := by
  match k with
  | 0 => cases t <;> first | exact h.symm | exact absurd (pt.inj h) (by decide)
  | 1 =>
    cases t with
    | LR c d =>
      obtain ⟨h₁, h₂⟩ := LR.inj h
      rw [Col.eq_e2 (Col.e.inj h₁), Col.eq_e2 (Col.e.inj h₂)]; rfl
    | A u v => cases v <;> cases (LR.inj h).1
    | B u v => cases v <;> cases (LR.inj h).2
    | _ => cases h
  | 2 =>
    have key {c : Col} (e : Col.both .p' .p' = c.map St.src) : c = .both .p' .p' := by
      obtain ⟨e₁, e₂⟩ := Col.lowMid_after (w := some .p') e
      rw [St.map_p' e₂.symm] at e₁; exact e₁
    cases t with
    | LR c d =>
      obtain ⟨h₁, h₂⟩ := LR.inj h
      rw [key h₁, key h₂]; rfl
    | A u v => cases v <;> cases (LR.inj h).1
    | B u v => cases v <;> cases (LR.inj h).2
    | _ => cases h
  | 3 =>
    cases t with
    | LR c d => exact h.symm
    | A u v => cases v <;> cases (LR.inj h).1
    | B u v => cases v <;> cases (LR.inj h).2
    | _ => cases h
  | k + 4 => cases t <;> first | rfl | cases h

theorem eq_src_AB {k : Nat} {t : Arr} (h : t.tgt k = AB.src k) : t = AB.src k := by
  match k with
  | 0 => cases t <;> first | exact h | exact absurd (pt.inj h) (by decide)
  | 1 =>
    cases t with
    | LR c d =>
      obtain ⟨h₁, h₂⟩ := LR.inj h
      rw [Col.eq_e0 (Col.e.inj h₁), Col.eq_e0 (Col.e.inj h₂)]; rfl
    | A u v => cases u <;> cases (LR.inj h).2
    | B u v => cases u <;> cases (LR.inj h).1
    | _ => cases h
  | 2 =>
    have key {c : Col} (e : c.map St.tgt = Col.both .p .p) : c = .both .p .p := by
      obtain ⟨e₁, e₂⟩ := Col.lowMid_before (w := some .p) e
      rw [St.map_p e₂] at e₁; exact e₁
    cases t with
    | LR c d =>
      obtain ⟨h₁, h₂⟩ := LR.inj h
      rw [key h₁, key h₂]; rfl
    | A u v => cases v <;> cases (LR.inj h).1
    | B u v => cases v <;> cases (LR.inj h).2
    | _ => cases h
  | 3 =>
    cases t with
    | LR c d => exact h
    | A u v => cases v <;> cases (LR.inj h).1
    | B u v => cases v <;> cases (LR.inj h).2
    | _ => cases h
  | k + 4 => cases t <;> first | rfl | cases h

/-- The same bar twice: only one after the other in a direction in which it is at rest. -/
theorem eq_AA {k : Nat} {u v u' v' : Option St} (h : (A u v).tgt k = (A u' v').src k) :
    A u' v' = (A u v).tgt k := by
  match k with
  | 0 => exact absurd (pt.inj h) (by decide)
  | 1 => cases v <;> cases v' <;> cases (LR.inj h).1
  | 2 => cases v <;> cases v' <;> cases (LR.inj h).1
  | 3 => cases v <;> cases v' <;> cases (LR.inj h).1
  | k + 4 => exact h.symm

theorem eq_BB {k : Nat} {u v u' v' : Option St} (h : (B u v).tgt k = (B u' v').src k) :
    B u' v' = (B u v).tgt k := by
  match k with
  | 0 => exact absurd (pt.inj h) (by decide)
  | 1 => cases v <;> cases v' <;> cases (LR.inj h).2
  | 2 => cases v <;> cases v' <;> cases (LR.inj h).2
  | 3 => cases v <;> cases v' <;> cases (LR.inj h).2
  | k + 4 => exact h.symm

end Arr

namespace Cells

open InfCat

variable {X : Type u} {D : Cells X} {C : InfCat X}

/-- **Composites go to composites**, for all arrows of the diagram. -/
theorem Drawn.mul_val (H : D.Drawn C) {k : Nat} {s t : Arr} (h : s.tgt k = t.src k) :
    C.mul k (D.val C s) (D.val C t) = D.val C (.comp k s t) := by
  have no {P : Prop} {i j : Fin 3} (hn : i ≠ j) (h : Arr.pt i = Arr.pt j) : P := pt_ne h hn
  cases s with
  | pt i =>
    have e : C.mul k (D.val C (.pt i)) (D.val C t) = D.val C t := H.left_of h
    cases t <;> exact e
  | AB =>
    have e : C.mul k (D.val C .AB) (D.val C t) = D.val C .AB := H.right_of (Arr.eq_tgt_AB h)
    cases t <;> exact e
  | L c =>
    cases t with
    | pt i => exact H.right_of h.symm
    | AB => exact H.left_of (Arr.eq_src_AB h)
    | L c' => cases k with
      | zero => exact no (by decide) h
      | succ k => exact H.L.val_comp (Nat.succ_le_succ (Nat.zero_le k)) (Arr.L.inj h)
    | R d => cases k with
      | zero => rfl
      | succ k => cases h
    | LR c' d => cases k with
      | zero => exact no (by decide) h
      | succ k => cases h
    | A u v => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | B u v => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
  | R c =>
    cases t with
    | pt i => exact H.right_of h.symm
    | AB => exact H.left_of (Arr.eq_src_AB h)
    | L c' => cases k with
      | zero => exact no (by decide) h
      | succ k => cases h
    | R d => cases k with
      | zero => exact no (by decide) h
      | succ k => exact H.R.val_comp (Nat.succ_le_succ (Nat.zero_le k)) (Arr.R.inj h)
    | LR c' d => cases k with
      | zero => exact no (by decide) h
      | succ k => cases h
    | A u v => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | B u v => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
  | LR c d =>
    cases t with
    | pt i => exact H.right_of h.symm
    | AB => exact H.left_of (Arr.eq_src_AB h)
    | L c' => cases k with
      | zero => exact no (by decide) h
      | succ k => cases h
    | R d => cases k with
      | zero => exact no (by decide) h
      | succ k => cases h
    | LR c' d' => cases k with
      | zero => exact no (by decide) h
      | succ k =>
        exact H.pair_comp (Nat.succ_le_succ (Nat.zero_le k)) (Arr.LR.inj h).1 (Arr.LR.inj h).2
    | A u v => exact H.beforeA h
    | B u v => exact H.beforeB h
  | A u v =>
    cases t with
    | pt i => exact H.right_of h.symm
    | AB => exact H.left_of (Arr.eq_src_AB h)
    | L c' => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | R d => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | LR c d => exact H.afterA h
    | A u' v' => exact H.right_of (Arr.eq_AA h)
    | B u' v' => exact H.compAB h
  | B u v =>
    cases t with
    | pt i => exact H.right_of h.symm
    | AB => exact H.left_of (Arr.eq_src_AB h)
    | L c' => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | R d => match k with
      | 0 => exact no (by decide) h
      | 1 | 2 | 3 | k + 4 => cases h
    | LR c d => exact H.afterB h
    | A u' v' => exact H.compBA h
    | B u' v' => exact H.right_of (Arr.eq_BB h)

/-- The same with the existence of the composite. -/
theorem Drawn.val_comp (H : D.Drawn C) {k : Nat} {s t : Arr} (h : s.tgt k = t.src k) :
    C.IsMul k (D.val C s) (D.val C t) (D.val C (.comp k s t)) := by
  rw [← H.mul_val h]
  refine isMul_mul ?_
  rw [(H.val_hom k s).tgt, (H.val_hom k t).src, h]

theorem Drawn.src_val (H : D.Drawn C) (k : Nat) (t : Arr) :
    C.src k (D.val C t) = D.val C (t.src k) := (H.val_hom k t).src

theorem Drawn.tgt_val (H : D.Drawn C) (k : Nat) (t : Arr) :
    C.tgt k (D.val C t) = D.val C (t.tgt k) := (H.val_hom k t).tgt

/-! ### Dimensions -/

end Cells

/-- Dimensions of what stands at a place, in a column, and of all arrows. -/
def St.dim : St → Nat
  | .p | .p' => 2
  | .a | .s => 3

def Col.dim : Col → Nat
  | .e _ => 1
  | .lo x | .hi x => x.dim
  | .both x y => max x.dim y.dim

def Arr.dim : Arr → Nat
  | .pt _ => 0
  | .L c | .R c => c.dim
  | .LR c d => max c.dim d.dim
  | .A _ _ | .B _ _ | .AB => 4

namespace InfCat

variable {X : Type u} {C : InfCat X}

theorem mul_dim (hC : C.NonUnital) {k n m : Nat} {x y s t r : X} (hx : C.HasDim n x)
    (hy : C.HasDim m y) (h : C.Hom k x s t) (h' : C.Hom k y t r) :
    C.HasDim (max n m) (C.mul k x y) := by
  rw [mul_eq (h.tgt.trans h'.src.symm)]
  exact hC.comp_dim k n m x y _ hx hy

end InfCat

namespace Cells

open InfCat

variable {X : Type u} {D : Cells X} {C : InfCat X}

/-- The 27 cells have the dimensions that the diagram gives them. -/
structure HasDims (D : Cells X) (C : InfCat X) : Prop where
  x : ∀ i, C.HasDim 0 (D.x i)
  f : ∀ i, C.HasDim 1 (D.f i)
  g : ∀ i, C.HasDim 1 (D.g i)
  l1 : ∀ y, C.HasDim y.dim (D.l1 y)
  l2 : ∀ y, C.HasDim y.dim (D.l2 y)
  r4 : ∀ y, C.HasDim y.dim (D.r4 y)
  r3 : ∀ y, C.HasDim y.dim (D.r3 y)
  A : C.HasDim 4 D.A
  B : C.HasDim 4 D.B

theorem _root_.Simpson.Column.val_dim (hC : C.NonUnital) {y0 y1 : X} {f : Fin 3 → X}
    {l h : St → X} (H : Column C y0 y1 f l h) (hf : ∀ i, C.HasDim 1 (f i))
    (hl : ∀ y, C.HasDim y.dim (l y)) (hh : ∀ y, C.HasDim y.dim (h y)) (c : Col) :
    C.HasDim c.dim (Column.val C f l h c) := by
  cases c with
  | e i => exact hf i
  | lo x => exact hl x
  | hi x => exact hh x
  | both x y => exact mul_dim hC (hl x) (hh y) (H.hl x) (H.hh y)

theorem orElse_dim {e : X} {g : St → X} (he : C.HasDim 1 e) (hg : ∀ y, C.HasDim y.dim (g y))
    (u : Option St) : ∃ n, n ≤ 3 ∧ C.HasDim n (orElse e g u) := by
  cases u with
  | none => exact ⟨1, by decide, he⟩
  | some x => exact ⟨x.dim, by cases x <;> decide, hg x⟩

theorem _root_.Simpson.Slab.dim (hC : C.NonUnital) {q1 q2 M : X} {qb qa below above : Option St → X}
    {mid : St → X} (S : Slab C q1 q2 qb qa below mid above M) (hM : C.HasDim 4 M)
    (hb : ∀ u, ∃ n, n ≤ 3 ∧ C.HasDim n (below u)) (ha : ∀ v, ∃ n, n ≤ 3 ∧ C.HasDim n (above v))
    (u v : Option St) : C.HasDim 4 (C.tower (below u) M (above v)) := by
  obtain ⟨n, hn, h⟩ := hb u
  obtain ⟨m, hm, h'⟩ := ha v
  have r := mul_dim hC (mul_dim hC h hM (S.b1 u) S.M1) h' ((S.b1 u).mul S.M1) (S.a1 v)
  have e : max (max n 4) m = 4 := by omega
  rw [e] at r
  exact r

/-- **Every arrow has its dimension.** -/
theorem Drawn.val_dim (H : D.Drawn C) (hC : C.NonUnital) (hD : D.HasDims C) (t : Arr) :
    C.HasDim t.dim (D.val C t) := by
  have dA (u v : Option St) : C.HasDim 4 (D.valA C u v) :=
    H.slabA.dim hC hD.A
      (fun u => by
        obtain ⟨n, hn, h⟩ := orElse_dim (hD.g 1) hD.r4 u
        exact ⟨max 1 n, by omega, mul_dim hC (hD.f 0) h (H.L.hf 0) (H.R.low0 u)⟩)
      (fun v => by
        obtain ⟨n, hn, h⟩ := orElse_dim (hD.f 1) hD.l2 v
        exact ⟨max n 1, by omega, mul_dim hC h (hD.g 2) (H.L.up0 v) (H.R.hf 2)⟩) u v
  have dB (u v : Option St) : C.HasDim 4 (D.valB C u v) :=
    H.slabB.dim hC hD.B
      (fun u => by
        obtain ⟨n, hn, h⟩ := orElse_dim (hD.f 1) hD.l1 u
        exact ⟨max n 1, by omega, mul_dim hC h (hD.g 0) (H.L.low0 u) (H.R.hf 0)⟩)
      (fun v => by
        obtain ⟨n, hn, h⟩ := orElse_dim (hD.g 1) hD.r3 v
        exact ⟨max 1 n, by omega, mul_dim hC (hD.f 2) h (H.L.hf 2) (H.R.up0 v)⟩) u v
  cases t with
  | pt i => exact hD.x i
  | L c => exact H.L.val_dim hC hD.f hD.l1 hD.l2 c
  | R c => exact H.R.val_dim hC hD.g hD.r4 hD.r3 c
  | LR c d =>
    exact mul_dim hC (H.L.val_dim hC hD.f hD.l1 hD.l2 c) (H.R.val_dim hC hD.g hD.r4 hD.r3 d)
      (H.L.val0 c) (H.R.val0 d)
  | A u v => exact dA u v
  | B u v => exact dB u v
  | AB =>
    have h : (Arr.A (some .p) (some .p)).tgt 2 = (Arr.B (some .p') (some .p')).src 2 := rfl
    have hB := H.val_hom 2 (.B (some .p') (some .p'))
    rw [← h] at hB
    exact mul_dim hC (dA _ _) (dB _ _) (H.val_hom 2 (.A (some .p) (some .p))) hB

/-- Cells of the right dimensions whose ends are right form the diagram. -/
theorem drawn_of_dims {D : Cells X} (hD : D.HasDims C)
    (hf : ∀ i, C.Hom 0 (D.f i) (D.x 0) (D.x 1)) (hg : ∀ i, C.Hom 0 (D.g i) (D.x 1) (D.x 2))
    (h1 : ∀ x, C.Hom 1 (D.l1 x) (D.f 0) (D.f 1)) (h2 : ∀ x, C.Hom 1 (D.l2 x) (D.f 1) (D.f 2))
    (h4 : ∀ x, C.Hom 1 (D.r4 x) (D.g 0) (D.g 1)) (h3 : ∀ x, C.Hom 1 (D.r3 x) (D.g 1) (D.g 2))
    (k1 : ∀ x, C.Hom 2 (D.l1 x) (D.l1 x.src) (D.l1 x.tgt))
    (k2 : ∀ x, C.Hom 2 (D.l2 x) (D.l2 x.src) (D.l2 x.tgt))
    (k4 : ∀ x, C.Hom 2 (D.r4 x) (D.r4 x.src) (D.r4 x.tgt))
    (k3 : ∀ x, C.Hom 2 (D.r3 x) (D.r3 x.src) (D.r3 x.tgt))
    (hA : C.Hom 3 D.A (C.mul 0 (D.l1 .a) (D.r3 .a)) (C.mul 0 (D.l1 .s) (D.r3 .s)))
    (hB : C.Hom 3 D.B (C.mul 0 (D.l2 .a) (D.r4 .a)) (C.mul 0 (D.l2 .s) (D.r4 .s))) :
    D.Drawn C := by
  have le (y : St) : y.dim ≤ 3 := by cases y <;> decide
  exact ⟨⟨hf, h1, h2, k1, k2, fun x k hk => (hD.l1 x).rest (Nat.le_trans (le x) hk),
      fun x k hk => (hD.l2 x).rest (Nat.le_trans (le x) hk)⟩,
    ⟨hg, h4, h3, k4, k3, fun x k hk => (hD.r4 x).rest (Nat.le_trans (le x) hk),
      fun x k hk => (hD.r3 x).rest (Nat.le_trans (le x) hk)⟩,
    hA, hB, fun _ hk => hD.A.rest hk, fun _ hk => hD.B.rest hk⟩

end Cells

/-! ## From one category with the diagram to another -/

end Simpson

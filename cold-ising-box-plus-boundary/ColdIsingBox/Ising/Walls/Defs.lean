/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Interfaces and walls: definitions, and the statements between the three parts

The base is `ℤ^k`; the interfaces live in dimension `k + 1`, so `k = 2` is dimension three.  A
configuration gives each cell `x` of the base a *column*, a function of the height that is `1`
(minus) far below and `0` (plus) far above.  A column is *regular* if it changes only once.

The *bad* pieces of the base are the cells with an irregular column and the faces between two cells
with different columns.  Two bad pieces are *linked* if they have a common vertex, and the classes
of this relation are the *walls* (R. Dobrushin, 1972).

The ground state is given by the heights `g x` of regular columns, and a configuration agrees with
it at all but finitely many cells.  The case `g = 0` is the flat boundary condition.  With a step
there is exactly one infinite wall; this is proved on paper only, in section 4 of the text
"Interfaces and families of standard walls", and no theorem here states it.  Both cases are
treated together: a configuration `a` is taken apart into

* its *base* `rest a`, a configuration with the same ground state that has only infinite walls, and
* a standard wall `single a w`, with ground state `0`, for each finite wall `w` of `a`.

`compose` puts them together again.  For `g = 0` the base is the flat configuration.

* First part: from a configuration to its walls.  It proves `Facts k`.
* Second part: `compose` is inverse to the decomposition; energy; removing a wall.
* Third part: `a` is a connected interface if and only if its base and its standard walls are.

The second and the third part use the first one only through a hypothesis `P : Facts k`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls

/-! ## Columns -/

/-- A function of the height.  The columns are such functions, with values `0` and `1`; differences
of columns are such functions too. -/
abbrev Col : Type := ℤ → ℤ

/-- The regular column of height `h`: it is `1` below `h` and `0` from `h` on. -/
def flat (h : ℤ) : Col := fun z ↦ if z < h then 1 else 0

/-- A column: values `0` and `1`, equal to `1` far below and to `0` far above. -/
structure IsColumn (a : Col) : Prop where
  zero_or_one : ∀ z, a z = 0 ∨ a z = 1
  below : ∃ m : ℤ, ∀ z, z < m → a z = 1
  above : ∃ m : ℤ, ∀ z, m ≤ z → a z = 0

/-- A column that changes only once. -/
def Regular (a : Col) : Prop := ∃ h : ℤ, a = flat h

/-- The vertical shift by `t`. -/
def shift (t : ℤ) (a : Col) : Col := fun z ↦ a (z - t)

/-- The sum of the values of a function with finite support. -/
noncomputable def mass (a : Col) : ℤ := ∑ᶠ z, a z

/-- The height of a column; for `flat h` it is `h`.  It is defined for irregular columns too, and a
shift by `t` adds `t` to it. -/
noncomputable def height (a : Col) : ℤ := mass (a - flat 0)

/-! ## The base -/

/-- A cell of the base `ℤ^k`, or a vertex.  The cell `x` is the cube `x + [0,1]^k`. -/
abbrev Cell (k : ℕ) : Type := Fin k → ℤ

variable {k : ℕ}

/-- The unit vector in the direction `i`. -/
def dir (i : Fin k) : Cell k := Pi.single i 1

/-- A piece of the base: the cell `x`, or the common face of the cells `x` and `x + dir i`. -/
inductive Piece (k : ℕ) : Type
  | cell (x : Cell k) : Piece k
  | face (x : Cell k) (i : Fin k) : Piece k

/-- The vertices of a piece. -/
def Piece.verts : Piece k → Set (Cell k)
  | .cell x => {v | ∀ j, x j ≤ v j ∧ v j ≤ x j + 1}
  | .face x i => {v | v i = x i + 1 ∧ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1}

/-- The vertices of the pieces in `w`. -/
def vset (w : Set (Piece k)) : Set (Cell k) := {v | ∃ p ∈ w, v ∈ p.verts}

/-- The cells that have a vertex in common with a piece in `w`. -/
def near (w : Set (Piece k)) : Set (Cell k) := {x | ∃ v ∈ vset w, v ∈ (Piece.cell x).verts}

/-- Two pieces in `S` with a common vertex. -/
def Linked (S : Set (Piece k)) (p q : Piece k) : Prop :=
  p ∈ S ∧ q ∈ S ∧ ∃ v, v ∈ p.verts ∧ v ∈ q.verts

/-- `w` is one of the classes into which `S` is divided by the relation `Linked`. -/
def IsWall (S w : Set (Piece k)) : Prop :=
  ∃ p ∈ S, w = {q | Relation.ReflTransGen (Linked S) p q}

/-- A cell of `near w` that depends only on `w`: the cell `v`, where `v` is a vertex of `w` that is
extreme in one direction. -/
noncomputable def top (w : Set (Piece k)) : Cell k :=
  open scoped Classical in
  if h : ∃ v ∈ vset w, ∃ i : Fin k, ∀ v' ∈ vset w, v' i ≤ v i then h.choose else 0

/-! ## Configurations -/

/-- A configuration with the ground state `g`: columns that are `flat (g x)` at all but finitely
many cells `x`. -/
structure IsConfig (g : Cell k → ℤ) (a : Cell k → Col) : Prop where
  column : ∀ x, IsColumn (a x)
  finite : {x | a x ≠ flat (g x)}.Finite

/-- The bad pieces: cells with an irregular column, faces between different columns. -/
def bad (a : Cell k → Col) : Set (Piece k) :=
  {p | match p with
    | .cell x => ¬ Regular (a x)
    | .face x i => a x ≠ a (x + dir i)}

/-- Only finitely many walls of `a` are finite. -/
def FewWalls (a : Cell k → Col) : Prop := {w | IsWall (bad a) w ∧ w.Finite}.Finite

/-- Each configuration with the ground state `g` has only finitely many finite walls. -/
def Tame (g : Cell k → ℤ) : Prop := ∀ a, IsConfig g a → FewWalls a

/-! ## The difference equation -/

section Equation

variable {A : Type} [AddCommGroup A]

/-- The change of `f` across the face `(x, i)`. -/
def diff (f : Cell k → A) (x : Cell k) (i : Fin k) : A := f (x + dir i) - f x

/-- Around each unit square the changes add up to zero. -/
def Closed (δ : Cell k → Fin k → A) : Prop :=
  ∀ x i j, δ x i + δ (x + dir i) j = δ x j + δ (x + dir j) i

/-- `δ` on the faces in `w`, and `0` on the others. -/
noncomputable def cut (w : Set (Piece k)) (δ : Cell k → Fin k → A) : Cell k → Fin k → A :=
  open scoped Classical in
  fun x i ↦ if Piece.face x i ∈ w then δ x i else 0

/-- The function with finite support whose changes are `δ`, if there is one. -/
noncomputable def solve (δ : Cell k → Fin k → A) : Cell k → A :=
  open scoped Classical in
  if h : ∃ f : Cell k → A, (Function.support f).Finite ∧ diff f = δ then h.choose else 0

/-- What the finite wall `w` contributes to `f`: the function with finite support that changes like
`f` across the faces in `w`, and across no others. -/
noncomputable def part (w : Set (Piece k)) (f : Cell k → A) : Cell k → A := solve (cut w (diff f))

end Equation

/-! ## Taking apart and putting together -/

/-- The height at which the finite wall `w` of `a` stands. -/
noncomputable def level (a : Cell k → Col) (w : Set (Piece k)) : ℤ :=
  open scoped Classical in
  if h : ∃ t : ℤ, ∀ x ∈ near w, a x = flat t + part w a x then h.choose else 0

/-- The finite wall `w` of `a`, alone and shifted to height `0`. -/
noncomputable def single (a : Cell k → Col) (w : Set (Piece k)) : Cell k → Col :=
  fun x ↦ flat 0 + shift (-level a w) (part w a x)

/-- The finite walls of `a`. -/
noncomputable def finWalls (a : Cell k → Col) : Finset (Set (Piece k)) :=
  open scoped Classical in
  if h : FewWalls a then Set.Finite.toFinset h else ∅

/-- The base of `a`: what is left when all finite walls are taken away. -/
noncomputable def rest (a : Cell k → Col) : Cell k → Col :=
  fun x ↦ a x - ∑ w ∈ finWalls a, part w a x

/-- The standard walls of `a`. -/
noncomputable def family (a : Cell k → Col) : Finset (Cell k → Col) :=
  open scoped Classical in
  (finWalls a).image (single a)

/-- A standard wall: a configuration with the ground state `0` and with exactly one wall. -/
structure IsStandard (b : Cell k → Col) : Prop where
  config : IsConfig 0 b
  wall : IsWall (bad b) (bad b)

/-- A base with the ground state `g` that has only infinite walls, and finitely many standard walls,
all with disjoint sets of vertices. -/
structure IsFamily (g : Cell k → ℤ) (b₀ : Cell k → Col) (F : Finset (Cell k → Col)) : Prop where
  config : IsConfig g b₀
  infinite : ∀ w, IsWall (bad b₀) w → w.Infinite
  standard : ∀ b ∈ F, IsStandard b
  apart_base : ∀ b ∈ F, Disjoint (vset (bad b₀)) (vset (bad b))
  apart : ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b'))

/-- The base `b₀` and the standard walls in `F` in one configuration.  At each cell at most one of
them is irregular, and it is shifted by the sum of the heights of the others. -/
noncomputable def compose (b₀ : Cell k → Col) (F : Finset (Cell k → Col)) : Cell k → Col :=
  open scoped Classical in
  fun x ↦ if h : ∃ b ∈ insert b₀ F, ¬ Regular (b x) then
    shift (∑ b ∈ (insert b₀ F).erase h.choose, height (b x)) (h.choose x)
  else flat (∑ b ∈ insert b₀ F, height (b x))

/-! ## Plaquettes -/

/-- A plaquette of the lattice of dimension `k + 1`: a horizontal one over the cell `x`, between the
heights `z - 1` and `z`, or a vertical one over the face `(x, i)`, at the height `z`. -/
inductive Plaq (k : ℕ) : Type
  | hor (x : Cell k) (z : ℤ) : Plaq k
  | ver (x : Cell k) (i : Fin k) (z : ℤ) : Plaq k

/-- The piece of the base under a plaquette. -/
def Plaq.under : Plaq k → Piece k
  | .hor x _ => .cell x
  | .ver x i _ => .face x i

/-- The plaquettes of a configuration. -/
def surface (a : Cell k → Col) : Set (Plaq k) :=
  {p | match p with
    | .hor x z => a x (z - 1) ≠ a x z
    | .ver x i z => a x z ≠ a (x + dir i) z}

/-- The four plaquettes around the horizontal edge over the face `(x, i)` at the height `z`. -/
def flatEdge (x : Cell k) (i : Fin k) (z : ℤ) : Set (Plaq k) :=
  {Plaq.hor x z, Plaq.hor (x + dir i) z, Plaq.ver x i (z - 1), Plaq.ver x i z}

/-- The four plaquettes at the height `z` around the vertical edge in the middle of the cells `x`,
`x + dir i`, `x + dir j` and `x + dir i + dir j`. -/
def uprightEdge (x : Cell k) (i j : Fin k) (z : ℤ) : Set (Plaq k) :=
  {Plaq.ver x i z, Plaq.ver (x + dir i) j z, Plaq.ver x j z, Plaq.ver (x + dir j) i z}

/-- Two plaquettes with a common edge (for `k = 2`; in general a common face of dimension
`k - 1`). -/
def Adjacent (p q : Plaq k) : Prop :=
  (∃ x i z, p ∈ flatEdge x i z ∧ q ∈ flatEdge x i z) ∨
    ∃ x i j z, i ≠ j ∧ p ∈ uprightEdge x i j z ∧ q ∈ uprightEdge x i j z

/-- The plaquettes of `a` are connected.  Plaquettes are joined by common edges here, while others,
for example Gheissari and Lubetzky, use common vertices. -/
def IsInterface (a : Cell k → Col) : Prop :=
  ∀ p ∈ surface a, ∀ q ∈ surface a,
    Relation.ReflTransGen (fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q) p q

/-- The number of plaquettes of `b` over its bad pieces. -/
noncomputable def size (b : Cell k → Col) : ℕ := {p ∈ surface b | p.under ∈ bad b}.ncard

/-- The excess of `b`: its number of plaquettes over bad pieces minus the number of its irregular
cells. -/
noncomputable def excess (b : Cell k → Col) : ℤ :=
  (size b : ℤ) - ({x | ¬ Regular (b x)}.ncard : ℤ)

/-! ## The statements between the parts -/

/-- **What the first part proves** (for `k ≥ 2`) and the other parts use. -/
structure Facts (k : ℕ) : Prop where
  -- Regular columns.
  flat_inj : ∀ {h h' : ℤ}, flat h = flat h' → h = h'
  column_flat : ∀ h : ℤ, IsColumn (flat h)
  shift_flat : ∀ t h : ℤ, shift t (flat h) = flat (h + t)
  -- Vertices.
  /-- The vertices of a face are the common vertices of the two cells beside it. -/
  mem_face : ∀ {x v : Cell k} {i : Fin k}, v ∈ (Piece.face x i).verts ↔
    v ∈ (Piece.cell x).verts ∧ v ∈ (Piece.cell (x + dir i)).verts
  /-- The four faces around a unit square have a common vertex. -/
  square : ∀ (x : Cell k) {i j : Fin k}, i ≠ j →
    x + dir i + dir j ∈ (Piece.face x i).verts ∧
      x + dir i + dir j ∈ (Piece.face (x + dir i) j).verts ∧
      x + dir i + dir j ∈ (Piece.face x j).verts ∧
      x + dir i + dir j ∈ (Piece.face (x + dir j) i).verts
  near_cell : ∀ {w : Set (Piece k)} {x : Cell k}, Piece.cell x ∈ w → x ∈ near w
  near_face : ∀ {w : Set (Piece k)} {x : Cell k} {i : Fin k}, Piece.face x i ∈ w →
    x ∈ near w ∧ x + dir i ∈ near w
  /-- A function that does not change across any face is constant. -/
  const : ∀ {B : Type} {f : Cell k → B}, (∀ x i, f x = f (x + dir i)) → ∀ x y, f x = f y
  -- Walls as classes.
  subset : ∀ {S w : Set (Piece k)}, IsWall S w → w ⊆ S
  nonempty : ∀ {S w : Set (Piece k)}, IsWall S w → w.Nonempty
  /-- A piece of `S` that has a vertex in common with a wall belongs to it. -/
  mem_wall : ∀ {S w : Set (Piece k)} {p : Piece k} {v : Cell k}, IsWall S w → p ∈ S →
    v ∈ p.verts → v ∈ vset w → p ∈ w
  exists_wall : ∀ {S : Set (Piece k)} {p : Piece k}, p ∈ S → ∃ w, IsWall S w ∧ p ∈ w
  disjoint : ∀ {S w w' : Set (Piece k)}, IsWall S w → IsWall S w' → w ≠ w' →
    Disjoint (vset w) (vset w')
  /-- If `f` does not change across the faces that have a vertex in common with a wall, then it is
  constant on the cells near the wall. -/
  const_near : ∀ {B : Type} {S w : Set (Piece k)} {f : Cell k → B}, IsWall S w →
    (∀ x i, ∀ v ∈ (Piece.face x i).verts, v ∈ vset w → f x = f (x + dir i)) →
      ∀ x ∈ near w, ∀ y ∈ near w, f x = f y
  -- Closed functions on the faces.  The wall may be infinite here.
  closed_diff : ∀ {A : Type} [AddCommGroup A] (f : Cell k → A), Closed (diff f)
  closed_cut : ∀ {A : Type} [AddCommGroup A] {S w : Set (Piece k)} {δ : Cell k → Fin k → A},
    IsWall S w → Closed δ → (∀ x i, Piece.face x i ∉ S → δ x i = 0) → Closed (cut w δ)
  -- The contribution of a finite wall to a function `f` that changes only across faces in `S`.
  part_finite : ∀ {A : Type} [AddCommGroup A] {S w : Set (Piece k)} {f : Cell k → A}, IsWall S w →
    w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) →
      (Function.support (part w f)).Finite
  diff_part : ∀ {A : Type} [AddCommGroup A] {S w : Set (Piece k)} {f : Cell k → A}, IsWall S w →
    w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) →
      diff (part w f) = cut w (diff f)
  /-- Two functions with finite support and the same changes are equal. -/
  eq_of_diff : ∀ {A : Type} [AddCommGroup A] {f f' : Cell k → A}, (Function.support f).Finite →
    (Function.support f').Finite → diff f = diff f' → f = f'
  /-- Near its wall, `part w f` is `f` up to a constant. -/
  sub_part : ∀ {A : Type} [AddCommGroup A] {S w : Set (Piece k)} {f : Cell k → A}, IsWall S w →
    w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) →
      ∀ x ∈ near w, ∀ y ∈ near w, f x - part w f x = f y - part w f y
  /-- Near another wall, `part w f` is constant. -/
  part_near : ∀ {A : Type} [AddCommGroup A] {S w w' : Set (Piece k)} {f : Cell k → A},
    IsWall S w → w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) → IsWall S w' →
      w' ≠ w → ∀ x ∈ near w', ∀ y ∈ near w', part w f x = part w f y
  /-- Near an infinite wall, `part w f` is zero. -/
  part_infinite : ∀ {A : Type} [AddCommGroup A] {S w w' : Set (Piece k)} {f : Cell k → A},
    IsWall S w → w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) → IsWall S w' →
      w'.Infinite → ∀ x ∈ near w', part w f x = 0
  -- The top cell of a finite wall.
  top_near : ∀ {S w : Set (Piece k)}, IsWall S w → w.Finite → top w ∈ near w
  top_notMem : ∀ {S w : Set (Piece k)}, IsWall S w → w.Finite → Piece.cell (top w) ∉ S
  part_top : ∀ {A : Type} [AddCommGroup A] {S w : Set (Piece k)} {f : Cell k → A}, IsWall S w →
    w.Finite → (∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) → part w f (top w) = 0
  -- The decomposition.
  mem_finWalls : ∀ {a : Cell k → Col} {w : Set (Piece k)}, FewWalls a →
    (w ∈ finWalls a ↔ IsWall (bad a) w ∧ w.Finite)
  /-- A finite wall stands at one height. -/
  eq_level : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    IsWall (bad a) w → w.Finite → ∀ x ∈ near w, a x = flat (level a w) + part w a x
  apply_top : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    IsWall (bad a) w → w.Finite → a (top w) = flat (level a w)
  /-- Near a finite wall, `a` is the standard wall, shifted. -/
  eq_shift : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    IsWall (bad a) w → w.Finite → ∀ x ∈ near w, a x = shift (level a w) (single a w x)
  standard_single : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    IsWall (bad a) w → w.Finite → IsStandard (single a w)
  bad_single : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    IsWall (bad a) w → w.Finite → bad (single a w) = w
  config_rest : ∀ {g : Cell k → ℤ} {a : Cell k → Col}, IsConfig g a → FewWalls a →
    IsConfig g (rest a)
  /-- The walls of the base are the infinite walls. -/
  wall_rest : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    FewWalls a → (IsWall (bad (rest a)) w ↔ IsWall (bad a) w ∧ w.Infinite)
  /-- Near the infinite walls, `a` is its base. -/
  eq_rest : ∀ {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}, IsConfig g a →
    FewWalls a → IsWall (bad a) w → w.Infinite → ∀ x ∈ near w, a x = rest a x
  -- The flat ground state.
  tame_zero : Tame (0 : Cell k → ℤ)
  rest_zero : ∀ {a : Cell k → Col}, IsConfig 0 a → rest a = fun _ ↦ flat 0

end ColdIsing.Walls

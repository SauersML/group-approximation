import GroupApproximation.StrictCat.BarTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# A cycle of 188 cells around two crossing bars

The diagram of the two crossing bars is in print: Zhenyu Sun, *Counterexamples to homotopical
pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026. This file cuts it into small
pastings and arranges them in a cycle of dimension 6.

In the diagram `A : a1 a3 → a1* a3*` and `B : b2 b4 → b2* b4*` cross. So the places of `a1`, `a3`
always share one state, and so do the places of `b2`, `b4`. A state is at rest (`P` or `P'`), moving
(`a` or `a*`), or the bar itself. The boundary of a moving state is `P + P'`, that of the bar is
`a + a*`.

`CertCell` lists the 188 cells. A cell has
* a degree `deg` and a boundary `bdl` modulo 2 (a list of cells of one degree less),
* a pasting `arrs`: the arrows `gens` with all their sources and targets,
* two lists `ml`, `wl` with at most one arrow, the chains `m` and `w` of the cup product.

The flag `b` exchanges the two bars, and with them the two columns: `b = false` belongs to `A`,
`b = true` to `B`. All statements at the end are finite checks. The only place where strictness
enters is `gens` of `rr false` and `rr true`: they are two ways to paste the same arrow `AB`.
-/

namespace Simpson

/-! ## States -/

namespace St

/-- The two states at rest. -/
def rest : Bool → St
  | false => .p
  | true => .p'

/-- The two moving states. -/
def mov : Bool → St
  | false => .a
  | true => .s

/-- The boundary of a state. -/
def down : St → List St
  | .p | .p' => []
  | .a | .s => [.p, .p']

/-- What is added to the boundary if the state is at rest. -/
def still {α : Type} (x : St) (l : List α) : List α :=
  match x with
  | .p | .p' => l
  | .a | .s => []

/-- 0 at rest, 1 if moving. -/
def size : St → ℕ
  | .p | .p' => 0
  | .a | .s => 1

/-- For the ranking of arrows. -/
def rk : St → ℕ
  | .p => 0
  | .a => 10
  | .s => 12
  | .p' => 20

end St

/-- A state or the bar (`none`): the boundary, the size, and what is added at rest. -/
def downBar : Option St → List (Option St)
  | none => [some .a, some .s]
  | some x => x.down.map some

def sizeBar : Option St → ℕ
  | none => 2
  | some x => x.size

def stillBar {α : Type} : Option St → List α → List α
  | none, _ => []
  | some x, l => x.still l

/-- A state or the bar: at rest, or moving (`none` is the bar). -/
def view : Option St → Bool ⊕ Option Bool
  | none => .inr none
  | some .p => .inl false
  | some .p' => .inl true
  | some .a => .inr (some false)
  | some .s => .inr (some true)

/-- The size of a moving state or of the bar. -/
def sizeMov : Option Bool → ℕ
  | none => 2
  | some _ => 1

/-! ## The cells -/

/-- The six pairs `f_i g_j` of 1-cells that occur. -/
inductive Pr | p11 | p12 | p21 | p23 | p32 | p33
  deriving DecidableEq, Repr

namespace Pr

def f : Pr → Fin 3
  | p11 | p12 => 0
  | p21 | p23 => 1
  | p32 | p33 => 2

def g : Pr → Fin 3
  | p11 | p21 => 0
  | p12 | p32 => 1
  | p23 | p33 => 2

/-- Exchange of the columns, if `b` holds. -/
def flip (b : Bool) : Pr → Pr
  | p11 => p11
  | p12 => cond b p21 p12
  | p21 => cond b p12 p21
  | p23 => cond b p32 p23
  | p32 => cond b p23 p32
  | p33 => p33

end Pr

/-- The 188 cells. For `b = false`:
* `pt`, `edge`, `fg`, `sp`: a point; one 1-cell; the composite `f_i g_j`; `f_i` and `g_j` side by
  side;
* `lo`, `hi`, `mid`, `loX`, `hiX`: one arrow, made of the state at the lower place, at the upper
  place, at both; at the lower place and `g1`; at the upper place and `f3`;
* `midS`, `loS`, `hiS`: the same with the two halves side by side;
* `q`, `qa`: an arrow from `f1 g1` to `f3 g3`, both bars at rest, or one of them moving;
* `y`, `yM`, `m`: the same with both moving, as one arrow; `rr`: `m` cut in direction 3;
* `ab`: first the one bar moves, then the other;
* `tow`: one bar in the middle, the states of the other below and above it;
* `fine`: all four places side by side. -/
inductive CertCell
  | pt (i : Fin 3) | edge (b : Bool) (i : Fin 3) | fg (p : Pr) | sp (p : Pr)
  | lo (b : Bool) (x : St) | hi (b : Bool) (x : St) | loX (b : Bool) (x : St)
  | hiX (b : Bool) (x : St) | mid (b : Bool) (s : Option St)
  | loS (b : Bool) (x : St) | hiS (b : Bool) (x : St) | midS (b : Bool) (x : St)
  | q (i j : Bool) | qa (b r : Bool) (s : Option Bool)
  | y (i j : Bool) | yM (b j : Bool) | m | rr (b : Bool)
  | ab (b : Bool) (s t : Option Bool) | tow (b : Bool) (s : Option St) (x : St) | fine (x y : St)
  deriving DecidableEq, Repr

namespace CertCell

/-- The degree. -/
def deg : CertCell → ℕ
  | pt _ => 0
  | edge _ _ | fg _ => 1
  | sp _ | q _ _ => 2
  | lo _ x | hi _ x | loX _ x | hiX _ x => 2 + x.size
  | mid _ s => 2 + sizeBar s
  | loS _ x | hiS _ x | midS _ x => 3 + x.size
  | qa _ _ s => 2 + sizeMov s
  | y _ _ => 3
  | yM _ _ | m => 4
  | rr _ => 5
  | ab _ s t => 2 + sizeMov s + sizeMov t
  | tow _ s x => 3 + sizeBar s + x.size
  | fine x z => 4 + x.size + z.size

/-- `q` and `y` with the state of the bar `b` first. -/
def qq (b i j : Bool) : CertCell := cond b (q j i) (q i j)
def yy (b i j : Bool) : CertCell := cond b (y j i) (y i j)

/-- The part of the boundary of `tow` with everything between `f1 g1` and `f3 g3`. -/
def theta (b : Bool) (s t : Bool ⊕ Option Bool) : List CertCell :=
  match s, t with
  | .inl i, .inl j => [qq b i j]
  | .inr s, .inl j => [qa b j s]
  | .inl i, .inr t => [qa (!b) i t]
  | .inr s, .inr t => [ab b s t, ab (!b) t s]

/-- **The boundary**, a list of cells without repetition. -/
def bdl : CertCell → List CertCell
  | pt _ => []
  | edge false _ => [pt 0, pt 1]
  | edge true _ => [pt 1, pt 2]
  | fg _ => [pt 0, pt 2]
  | sp p => [edge false p.f, edge true p.g, fg p]
  | lo b x => x.down.map (lo b) ++ x.still [edge b 0, edge b 1]
  | hi b x => x.down.map (hi b) ++ x.still [edge (!b) 1, edge (!b) 2]
  | loX b x => x.down.map (loX b) ++ x.still [fg .p11, fg (Pr.p21.flip b)]
  | hiX b x => x.down.map (hiX b) ++ x.still [fg (Pr.p32.flip b), fg .p33]
  | mid b s => (downBar s).map (mid b) ++ stillBar s [fg (Pr.p12.flip b), fg (Pr.p23.flip b)]
  | loS b x => x.down.map (loS b) ++ x.still [sp .p11, sp (Pr.p21.flip b)] ++ [loX b x, lo b x]
  | hiS b x => x.down.map (hiS b) ++ x.still [sp (Pr.p32.flip b), sp .p33] ++ [hiX b x, hi b x]
  | midS b x => x.down.map (midS b) ++ x.still [sp (Pr.p12.flip b), sp (Pr.p23.flip b)] ++
      [mid b (some x), lo b x, hi b x]
  | q _ _ => [fg .p11, fg .p33]
  | qa b r none => [qa b r (some false), qa b r (some true)]
  | qa b r (some _) => [qq b false r, qq b true r]
  | y _ _ => [q false false, q true true]
  | yM b j => [yy b false j, yy b true j]
  | m => [y false false, y true true]
  | rr b => [m, yM b false, yM (!b) true]
  | ab b none none => [ab b (some false) none, ab b (some true) none, ab b none (some false),
      ab b none (some true), rr false, rr true]
  | ab b none (some t) => [ab b (some false) (some t), ab b (some true) (some t), qa b false none,
      yM b t]
  | ab b (some s) none => [ab b (some s) (some false), ab b (some s) (some true),
      qa (!b) true none, yM (!b) s]
  | ab b (some s) (some t) => [qa b false (some s), qa (!b) true (some t), yy b s t]
  | tow b s x => (downBar s).map (fun r => tow b r x) ++ x.down.map (tow b s) ++
      theta b (view s) (view (some x)) ++ x.still [mid b s] ++ stillBar s [loX (!b) x, hiX (!b) x]
  | fine x z => x.down.map (fun r => fine r z) ++ z.down.map (fine x) ++
      [tow false (some x) z, tow true (some z) x] ++
      z.still [loS false x, hiS false x, midS false x] ++
      x.still [loS true z, hiS true z, midS true z]

/-- The cells of degree 6. Their sum is the cycle. -/
def tops : List CertCell :=
  [ab false none none, ab true none none, tow false none .a, tow false none .s, tow true none .a,
    tow true none .s, fine .a .a, fine .a .s, fine .s .a, fine .s .s]

end CertCell

/-! ## Numbers for arrows

The finite checks compare arrows very often, and numbers are compared much faster. -/

def St.code : St → ℕ
  | .p => 0
  | .a => 1
  | .s => 2
  | .p' => 3

def St.dec : ℕ → St
  | 0 => .p
  | 1 => .a
  | 2 => .s
  | _ => .p'

def barCode : Option St → ℕ
  | none => 0
  | some x => x.code + 1

def barDec : ℕ → Option St
  | 0 => none
  | n + 1 => some (St.dec n)

def Col.code : Col → ℕ
  | .e i => i.val
  | .lo x => 3 + x.code
  | .hi x => 7 + x.code
  | .both x z => 11 + 4 * x.code + z.code

def Col.dec : ℕ → Col
  | 0 => .e 0
  | 1 => .e 1
  | 2 => .e 2
  | n + 3 =>
    if n < 4 then .lo (St.dec n) else if n < 8 then .hi (St.dec (n - 4)) else
      .both (St.dec ((n - 8) / 4)) (St.dec ((n - 8) % 4))

namespace Arr

/-- The number of an arrow, below 837. -/
def code : Arr → ℕ
  | .pt i => i.val
  | .L c => 3 + c.code
  | .R c => 30 + c.code
  | .LR c d => 57 + 27 * c.code + d.code
  | .A u v => 786 + 5 * barCode u + barCode v
  | .B u v => 811 + 5 * barCode u + barCode v
  | .AB => 836

/-- The arrow with a given number. -/
def dec (n : ℕ) : Arr :=
  if n < 3 then .pt (if n = 0 then 0 else if n = 1 then 1 else 2) else
  if n < 30 then .L (Col.dec (n - 3)) else
  if n < 57 then .R (Col.dec (n - 30)) else
  if n < 786 then .LR (Col.dec ((n - 57) / 27)) (Col.dec ((n - 57) % 27)) else
  if n < 811 then .A (barDec ((n - 786) / 5)) (barDec ((n - 786) % 5)) else
  if n < 836 then .B (barDec ((n - 811) / 5)) (barDec ((n - 811) % 5)) else .AB

theorem dec_code : ∀ a : Arr, dec a.code = a := by decide +kernel

theorem eq_of_code {a b : Arr} (h : a.code = b.code) : a = b :=
  (dec_code a).symm.trans ((congrArg dec h).trans (dec_code b))

/-- Equality of arrows by their numbers. -/
def eqB (a b : Arr) : Bool := Nat.beq a.code b.code

theorem eq_of_eqB {a b : Arr} (h : eqB a b = true) : a = b :=
  eq_of_code (Nat.eq_of_beq_eq_true h)

/-- Is the arrow in the list? -/
def memB (l : List Arr) (a : Arr) : Bool := l.any (eqB a)

theorem mem_of_memB {l : List Arr} {a : Arr} (h : memB l a = true) : a ∈ l := by
  obtain ⟨b, hb, h'⟩ := List.any_eq_true.1 h
  rw [eq_of_eqB h']
  exact hb

/-- The list without repetitions. -/
def nodupB (l : List Arr) : List Arr :=
  l.foldr (fun a l' => cond (memB l' a) l' (a :: l')) []

end Arr

/-! ## The pastings -/

namespace Arr

/-- Exchange of the columns and of the bars, if `b` holds. -/
def flip (b : Bool) (a : Arr) : Arr :=
  match b, a with
  | false, a => a
  | true, .pt i => .pt i.rev
  | true, .L c => .R c
  | true, .R c => .L c
  | true, .LR c d => .LR d c
  | true, .A u v => .B u v
  | true, .B u v => .A u v
  | true, .AB => .AB

/-- From `f1 g1` to `f3 g3`, with the state `x` at the places of `a1`, `a3` and `y` at those of
`b2`, `b4`. -/
def two (x y : St) : Arr := .LR (.both x y) (.both y x)

/-- The bar `A` or one of its ends, while the other places are at rest. -/
def one (r : Bool) : Option Bool → Arr
  | none => .A (some (.rest r)) (some (.rest r))
  | some j => two (.mov j) (.rest r)

/-- A state at the places of `a1`, `a3`, or the bar `A`, with nothing else. -/
def bar : Option St → Arr
  | none => .A none none
  | some x => .LR (.lo x) (.hi x)

/-- An arrow with all its sources and targets. -/
def hull (a : Arr) : List Arr := a :: (List.range a.dim).flatMap fun k => [a.src k, a.tgt k]

end Arr

namespace CertCell

/-- The arrows that are pasted together. -/
def gens : CertCell → List Arr
  | pt i => [.pt i]
  | edge b i => [(Arr.L (.e i)).flip b]
  | fg p => [.LR (.e p.f) (.e p.g)]
  | sp p => [.L (.e p.f), .R (.e p.g)]
  | lo b x => [(Arr.L (.lo x)).flip b]
  | hi b x => [(Arr.R (.hi x)).flip b]
  | loX b x => [(Arr.LR (.lo x) (.e 0)).flip b]
  | hiX b x => [(Arr.LR (.e 2) (.hi x)).flip b]
  | mid b s => [(Arr.bar s).flip b]
  | loS b x => [(Arr.L (.lo x)).flip b, (Arr.R (.e 0)).flip b]
  | hiS b x => [(Arr.L (.e 2)).flip b, (Arr.R (.hi x)).flip b]
  | midS b x => [(Arr.L (.lo x)).flip b, (Arr.R (.hi x)).flip b]
  | q i j => [.two (.rest i) (.rest j)]
  | qa b r s => [(Arr.one r s).flip b]
  | y i j => [.two (.mov i) (.mov j)]
  | yM b j => [(Arr.A (some (.mov j)) (some (.mov j))).flip b]
  | m => [.AB]
  | rr b => [(Arr.A (some .a) (some .a)).flip b, (Arr.B (some .s) (some .s)).flip b]
  | ab b s t => [(Arr.one false s).flip b, (Arr.one true t).flip (!b)]
  | tow b s x => [(Arr.LR (.e 0) (.lo x)).flip b, (Arr.bar s).flip b,
      (Arr.LR (.hi x) (.e 2)).flip b]
  | fine x z => [.L (.lo x), .L (.hi z), .R (.lo z), .R (.hi x)]

/-- The arrows of the pasting. -/
def arrs (e : CertCell) : List Arr := Arr.nodupB (e.gens.flatMap Arr.hull)

/-- Its lowest point. -/
def base (e : CertCell) : Arr :=
  cond (Arr.memB e.arrs (Arr.pt 0)) (Arr.pt 0)
    (cond (Arr.memB e.arrs (Arr.pt 1)) (Arr.pt 1) (Arr.pt 2))

/-- The chain `m`: the arrow itself, if the pasting is generated by one arrow. -/
def ml (e : CertCell) : List Arr :=
  match e.gens with
  | [a] => [a]
  | _ => []

/-- The chain `w`. -/
def wl : CertCell → List Arr
  | lo false .a | loX false .a | hiX false .a => [.pt 0]
  | hi false .a => [.pt 1]
  | midS false .a => [.L (.e 1)]
  | hiS false .a => [.L (.e 2)]
  | fine .a z => [.L (.hi z)]
  | _ => []

/-- Which of the two families of functionals (`Arr.dl`) fits to the cell. -/
def side : CertCell → Bool
  | mid b _ | ab b _ _ | tow b _ _ | rr b => b
  | loX b _ | hiX b _ => !b
  | qa b r _ => b ^^ r
  | yM b j => b ^^ j
  | _ => false

end CertCell

/-! ## Ranking, functionals, composites -/

/-- For the ranking of arrows. -/
def Col.rk (c : Col) : ℕ :=
  100 * (c.bot.val + c.top.val) +
    match c with
    | .e _ => 0
    | .lo x | .hi x => x.rk
    | .both x y => x.rk + y.rk

namespace Arr

/-- A ranking of all arrows: each one lies between its source and its target. -/
def rk : Arr → ℕ
  | .pt i => 1500 * i.val
  | .L c => 1 + c.rk
  | .R c => 1501 + c.rk
  | .LR c d => 1 + c.rk + d.rk
  | .A u v => 2 + (lowMid .a v).rk + (midHi u .a).rk
  | .B u v => 2 + (midHi u .a).rk + (lowMid .a v).rk
  | .AB => 442

/-- The functional for an arrow with the states `x`, `y` in all places. -/
def dlBoth (b : Bool) : St → St → List (BarCell × ℤ)
  | .p, .p => cond b [(.l2 .p, 1)] [(.l1 .p, 1)]
  | .a, .a => cond b [(.l2 .a, 1)] [(.l1 .a, 1)]
  | .p', .p' => cond b [(.l1 .p', 1)] [(.l2 .p', 1)]
  | .s, .s => cond b [(.l1 .s, 1)] [(.l2 .s, 1)]
  | .p', .p => [(.l1 .p', 1), (.l2 .p', -1)]
  | .p, .p' => [(.l2 .p', 1), (.l1 .p', -1)]
  | .s, .a => [(.l1 .s, 1), (.l2 .s, -1)]
  | .a, .s => [(.l2 .s, 1), (.l1 .s, -1)]
  | .a, _ => [(.l1 .a, 1)]
  | .s, _ => [(.l1 .s, 1)]
  | _, y => [(.l2 y, 1)]

/-- A functional on the cells that is 1 on this arrow and 0 on the other arrows of the same
dimension in a pasting. For six arrows it depends on the pasting (`b = CertCell.side`). -/
def dl (b : Bool) : Arr → List (BarCell × ℤ)
  | .pt i => [(.x i, 1)]
  | .L (.e i) => [(.f i, 1)]
  | .L (.lo x) => [(.l1 x, 1)]
  | .L (.hi x) => [(.l2 x, 1)]
  | .R (.e i) => [(.g i, 1)]
  | .R (.lo x) => [(.r4 x, 1)]
  | .R (.hi x) => [(.r3 x, 1)]
  | .LR (.e i) (.e j) => cond b (if j = 0 then [(.f i, 1)] else [(.g j, 1)])
      (if i = 0 then [(.g j, 1)] else [(.f i, 1)])
  | .LR (.lo x) _ => [(.l1 x, 1)]
  | .LR (.hi x) _ => [(.l2 x, 1)]
  | .LR (.e _) (.lo x) => [(.r4 x, 1)]
  | .LR (.e _) (.hi x) => [(.r3 x, 1)]
  | .LR (.both x y) _ => dlBoth b x y
  | .A _ _ | .AB => [(.A, 1)]
  | .B _ _ => [(.B, 1)]
  | _ => []

/-- Ways to write an arrow as a composite: `(k, a, b)` stands for `a #_k b`. -/
def split : Arr → List (ℕ × Arr × Arr)
  | .L (.both x y) => [(1, .L (.lo x), .L (.hi y))]
  | .R (.both x y) => [(1, .R (.lo x), .R (.hi y))]
  | .LR (.both x y) (.both z w) =>
    [(0, .L (.both x y), .R (.both z w)),
      (1, .LR (.e 0) (.lo z), .LR (.both x y) (.hi w)),
      (1, .LR (.lo x) (.e 0), .LR (.hi y) (.both z w)),
      (2, .LR (.both x .p) (.both .p w), .LR (.both .p' y) (.both z .p')),
      (2, .LR (.both .p y) (.both z .p), .LR (.both x .p') (.both .p' w))]
  | .LR (.both x y) (.hi w) =>
    [(0, .L (.both x y), .R (.hi w)), (1, .LR (.lo x) (.hi w), .LR (.hi y) (.e 2))]
  | .LR (.hi y) (.both z w) =>
    [(0, .L (.hi y), .R (.both z w)), (1, .LR (.hi y) (.lo z), .LR (.e 2) (.hi w))]
  | .LR c d => [(0, .L c, .R d)]
  | .A (some u) (some v) =>
    [(1, .LR (.e 0) (.lo u), .A none (some v)),
      (2, .A (some .p) (some .p), .LR (.both .p' v) (.both u .p')),
      (2, .LR (.both .p v) (.both u .p), .A (some .p') (some .p'))]
  | .A none (some v) => [(1, .A none none, .LR (.hi v) (.e 2))]
  | .B (some u) (some v) =>
    [(1, .LR (.lo u) (.e 0), .B none (some v)),
      (2, .B (some .p) (some .p), .LR (.both u .p') (.both .p' v)),
      (2, .LR (.both u .p) (.both .p v), .B (some .p') (some .p'))]
  | .B none (some v) => [(1, .B none none, .LR (.e 2) (.hi v))]
  | .AB =>
    [(2, .A (some .p) (some .p), .B (some .p') (some .p')),
      (2, .B (some .p) (some .p), .A (some .p') (some .p')),
      (3, .A (some .a) (some .a), .B (some .s) (some .s)),
      (3, .B (some .a) (some .a), .A (some .s) (some .s))]
  | _ => []

/-- Is the arrow composed of arrows of the list, by at most `n` layers of the composites above? -/
def reachB (l : List Arr) : ℕ → Arr → Bool
  | 0, a => memB l a
  | n + 1, a => memB l a || (split a).any fun t =>
      eqB (t.2.1.tgt t.1) (t.2.2.src t.1) && eqB (Arr.comp t.1 t.2.1 t.2.2) a &&
        reachB l n t.2.1 && reachB l n t.2.2

/-- How often a cell occurs in an arrow of the same dimension, modulo 2. -/
def mu (a : Arr) (v : BarCell) : ZMod 2 :=
  ((if v.dim = a.dim then BarCell.tab a true v else 0 : ℕ) : ZMod 2)

theorem rk_src : ∀ a : Arr, 0 < a.dim → (a.face false).rk < a.rk := by decide +kernel

theorem rk_tgt : ∀ a : Arr, 0 < a.dim → a.rk < (a.face true).rk := by decide +kernel

theorem dim_le : ∀ a : Arr, a.dim ≤ 5 := by decide +kernel

end Arr

/-! ## Deciding statements about all cells -/

instance decAllMov (p : Option Bool → Prop) [DecidablePred p] : Decidable (∀ y, p y) :=
  decidable_of_iff (p none ∧ p (some false) ∧ p (some true))
    ⟨fun h y => match y with
      | none => h.1
      | some false => h.2.1
      | some true => h.2.2, fun h => ⟨h _, h _, h _⟩⟩

instance Pr.decAll (p : Pr → Prop) [DecidablePred p] : Decidable (∀ y, p y) :=
  decidable_of_iff (p .p11 ∧ p .p12 ∧ p .p21 ∧ p .p23 ∧ p .p32 ∧ p .p33)
    ⟨fun h y => match y with
      | .p11 => h.1
      | .p12 => h.2.1
      | .p21 => h.2.2.1
      | .p23 => h.2.2.2.1
      | .p32 => h.2.2.2.2.1
      | .p33 => h.2.2.2.2.2, fun h => ⟨h _, h _, h _, h _, h _, h _⟩⟩

namespace CertCell

instance decAll (p : CertCell → Prop) [DecidablePred p] : Decidable (∀ e, p e) :=
  decidable_of_iff
    (((∀ i, p (.pt i)) ∧ (∀ b i, p (.edge b i)) ∧ (∀ i, p (.fg i)) ∧ ∀ i, p (.sp i)) ∧
      ((∀ b x, p (.lo b x)) ∧ (∀ b x, p (.hi b x)) ∧ (∀ b x, p (.loX b x)) ∧
        (∀ b x, p (.hiX b x)) ∧ ∀ b s, p (.mid b s)) ∧
      ((∀ b x, p (.loS b x)) ∧ (∀ b x, p (.hiS b x)) ∧ ∀ b x, p (.midS b x)) ∧
      ((∀ i j, p (.q i j)) ∧ (∀ b r s, p (.qa b r s)) ∧ (∀ i j, p (.y i j)) ∧
        (∀ b j, p (.yM b j)) ∧ p .m ∧ ∀ b, p (.rr b)) ∧
      (∀ b s t, p (.ab b s t)) ∧ (∀ b s x, p (.tow b s x)) ∧ ∀ x y, p (.fine x y))
    ⟨fun ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇, h₈, h₉⟩, ⟨k₁, k₂, k₃⟩, ⟨k₄, k₅, k₆, k₇, k₈, k₉⟩,
        l₁, l₂, l₃⟩ e =>
      match e with
      | .pt i => h₁ i
      | .edge b i => h₂ b i
      | .fg i => h₃ i
      | .sp i => h₄ i
      | .lo b x => h₅ b x
      | .hi b x => h₆ b x
      | .loX b x => h₇ b x
      | .hiX b x => h₈ b x
      | .mid b s => h₉ b s
      | .loS b x => k₁ b x
      | .hiS b x => k₂ b x
      | .midS b x => k₃ b x
      | .q i j => k₄ i j
      | .qa b r s => k₅ b r s
      | .y i j => k₆ i j
      | .yM b j => k₇ b j
      | .m => k₈
      | .rr b => k₉ b
      | .ab b s t => l₁ b s t
      | .tow b s x => l₂ b s x
      | .fine x z => l₃ x z,
      fun h => ⟨⟨fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _⟩,
        ⟨fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _⟩,
        ⟨fun _ _ => h _, fun _ _ => h _, fun _ _ => h _⟩,
        ⟨fun _ _ => h _, fun _ _ _ => h _, fun _ _ => h _, fun _ _ => h _, h _, fun _ => h _⟩,
        fun _ _ _ => h _, fun _ _ _ => h _, fun _ _ => h _⟩⟩

end CertCell

/-! ## Numbers for cells -/

def Pr.code : Pr → ℕ
  | .p11 => 0
  | .p12 => 1
  | .p21 => 2
  | .p23 => 3
  | .p32 => 4
  | .p33 => 5

def movCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

namespace CertCell

/-- The number of a cell, below 188. -/
def code : CertCell → ℕ
  | pt i => i.val
  | edge b i => 3 + 3 * b.toNat + i.val
  | fg p => 9 + p.code
  | sp p => 15 + p.code
  | lo b x => 21 + 4 * b.toNat + x.code
  | hi b x => 29 + 4 * b.toNat + x.code
  | loX b x => 37 + 4 * b.toNat + x.code
  | hiX b x => 45 + 4 * b.toNat + x.code
  | mid b s => 53 + 5 * b.toNat + barCode s
  | loS b x => 63 + 4 * b.toNat + x.code
  | hiS b x => 71 + 4 * b.toNat + x.code
  | midS b x => 79 + 4 * b.toNat + x.code
  | q i j => 87 + 2 * i.toNat + j.toNat
  | qa b r s => 91 + 6 * b.toNat + 3 * r.toNat + movCode s
  | y i j => 103 + 2 * i.toNat + j.toNat
  | yM b j => 107 + 2 * b.toNat + j.toNat
  | m => 111
  | rr b => 112 + b.toNat
  | ab b s t => 114 + 9 * b.toNat + 3 * movCode s + movCode t
  | tow b s x => 132 + 20 * b.toNat + 4 * barCode s + x.code
  | fine x z => 172 + 4 * x.code + z.code

theorem eq_of_code : ∀ e f : CertCell, e.code = f.code → e = f := by decide +kernel

/-- Equality of cells is decided by their numbers. -/
instance (priority := 2000) decEqCode : DecidableEq CertCell := fun e f =>
  decidable_of_iff (e.code = f.code) ⟨eq_of_code e f, congrArg code⟩

/-! ## The boundary -/

theorem bdl_nodup : ∀ e : CertCell, e.bdl.Nodup := by decide +kernel

theorem bdl_deg : ∀ e : CertCell, ∀ f ∈ e.bdl, f.deg + 1 = e.deg := by decide +kernel

/-- The boundary of the boundary is zero. -/
theorem bdl_bdl : ∀ e : CertCell, ∀ g ∈ e.bdl.flatMap bdl,
    (e.bdl.map fun f => if g ∈ f.bdl then (1 : ZMod 2) else 0).sum = 0 := by decide +kernel

theorem bdl_ends : ∀ e : CertCell, e.deg = 1 → (e.bdl.map fun _ => (1 : ZMod 2)).sum = 0 := by
  decide +kernel

theorem tops_nodup : tops.Nodup := by decide +kernel

theorem tops_deg : ∀ e ∈ tops, e.deg = 6 := by decide +kernel

/-- The sum of the cells of degree 6 is a cycle. -/
theorem tops_closed : ∀ f : CertCell,
    (tops.map fun e => if f ∈ e.bdl then (1 : ZMod 2) else 0).sum = 0 := by decide +kernel

/-! ## The pastings -/

theorem dl_dim : ∀ e : CertCell, ∀ a ∈ e.arrs, ∀ p ∈ a.dl e.side, p.1.dim = a.dim := by
  decide +kernel

theorem dl_code : ∀ e : CertCell, ∀ a ∈ e.arrs, ∀ b ∈ e.arrs, b.dim = a.dim →
    ((a.dl e.side).map fun p => (BarCell.tab b true p.1 : ℤ) * p.2).sum =
      if b.code = a.code then 1 else 0 := by decide +kernel

theorem dl_eq (e : CertCell) (a : Arr) (ha : a ∈ e.arrs) (b : Arr) (hb : b ∈ e.arrs)
    (h : b.dim = a.dim) :
    ((a.dl e.side).map fun p => (BarCell.tab b true p.1 : ℤ) * p.2).sum =
      if b = a then 1 else 0 := by
  rw [e.dl_code a ha b hb h]
  by_cases h' : b = a
  · rw [if_pos h', if_pos (congrArg Arr.code h')]
  · rw [if_neg h', if_neg fun k => h' (Arr.eq_of_code k)]

/-- From here on equality of arrows is decided by their numbers. -/
local instance (priority := 2000) arrDecEqCode : DecidableEq Arr := fun a b =>
  decidable_of_iff (a.code = b.code) ⟨Arr.eq_of_code, congrArg Arr.code⟩

theorem face_mem : ∀ e : CertCell, ∀ a ∈ e.arrs, 0 < a.dim → ∀ s, a.face s ∈ e.arrs := by
  decide +kernel

theorem base_mem : ∀ e : CertCell, e.base ∈ e.arrs := by decide +kernel

theorem base_eq : ∀ e : CertCell, ∀ b ∈ e.arrs, b.dim = 0 →
    b = e.base ∨ ∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b := by decide +kernel

theorem fresh_eq : ∀ e : CertCell, ∀ b ∈ e.arrs, ∀ b' ∈ e.arrs, 0 < b.dim → 0 < b'.dim →
    b.face true = b'.face true → b = b' ∨ (∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b) ∨
      ∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b' := by decide +kernel

/-- The arrows of a cell of the boundary are composed of arrows of the cell. -/
theorem reach : ∀ e : CertCell, ∀ f ∈ e.bdl, ∀ a ∈ f.arrs, Arr.reachB e.arrs 2 a = true := by
  decide +kernel

/-! ## The chains -/

theorem ml_nodup : ∀ e : CertCell, e.ml.Nodup := by decide +kernel

theorem wl_nodup : ∀ e : CertCell, e.wl.Nodup := by decide +kernel

theorem ml_mem : ∀ e : CertCell, ∀ a ∈ e.ml, a ∈ e.arrs := by decide +kernel

theorem wl_mem : ∀ e : CertCell, ∀ a ∈ e.wl, a ∈ e.arrs := by decide +kernel

theorem ml_dim : ∀ e : CertCell, e.deg ≤ 3 → ∀ a ∈ e.ml, a.dim = e.deg := by decide +kernel

theorem wl_dim : ∀ e : CertCell, 3 ≤ e.deg → ∀ a ∈ e.wl, a.dim + 3 = e.deg := by decide +kernel

theorem ml_zero : ∀ e : CertCell, e.deg = 0 → (e.ml.map fun _ => (1 : ZMod 2)).sum = 1 := by
  decide +kernel

theorem ml_bd : ∀ e : CertCell, 1 ≤ e.deg → e.deg ≤ 3 → ∀ v,
    (e.ml.map fun a => (a.face true).mu v + (a.face false).mu v).sum =
      (e.bdl.map fun f => (f.ml.map fun a => a.mu v).sum).sum := by decide +kernel

theorem wl_bd : ∀ e : CertCell, 4 ≤ e.deg → e.deg ≤ 6 → ∀ v,
    (e.wl.map fun a => (a.face true).mu v + (a.face false).mu v).sum =
      (e.bdl.map fun f => (f.wl.map fun a => a.mu v).sum).sum := by decide +kernel

end CertCell

end Simpson

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.BarCells

/-!
# Numbers for the arrows and the cells of the two bars

The finite checks on the 188 cells of `BarCells` are made by the kernel of Lean. Two things keep
them small.
* Arrows and cells have numbers (`Arr.code`, `CertCell.code`). A set of them is one binary number,
  its `mask`, and sums modulo 2 are sums of such numbers without carry (`xorAll`).
* `force n f` is `f n`, but the kernel calculates `n` first. So the ends and the marks of an arrow
  are calculated once, and not again for every cell in which the arrow occurs. There are 188
  pastings, but only 82 arrows.

The checks on the boundary are at the end of this file, those on the pastings in `BarChecks`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

/-! ## Binary numbers as sets -/

/-- The number whose binary digits are given by the list. -/
def mask (l : List ℕ) : ℕ := l.foldr (fun n k => k ||| 2 ^ n) 0

theorem testBit_mask {l : List ℕ} {n : ℕ} : (mask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    have h : mask (a :: l) = mask l ||| 2 ^ a := rfl
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons]
    exact ⟨fun h => h.elim Or.inr fun h => Or.inl h.symm,
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

/-- The sum without carry. -/
def xorAll (l : List ℕ) : ℕ := l.foldr (fun n k => n ^^^ k) 0

/-- A binary digit, modulo 2. -/
def digit (k n : ℕ) : ZMod 2 := if k.testBit n = true then 1 else 0

theorem digit_zero (n : ℕ) : digit 0 n = 0 :=
  ite_eq_right fun h => Bool.false_ne_true ((Nat.zero_testBit n).symm.trans h)

theorem digit_xor (a b n : ℕ) : digit (a ^^^ b) n = digit a n + digit b n := by
  unfold digit
  rw [Nat.testBit_xor]
  cases a.testBit n <;> cases b.testBit n <;> decide

theorem digit_xorAll {α : Type} (F : α → ℕ) (n : ℕ) (l : List α) :
    digit (xorAll (l.map F)) n = (l.map fun a => digit (F a) n).sum := by
  induction l with
  | nil => exact digit_zero n
  | cons a l ih =>
    have h : xorAll ((a :: l).map F) = F a ^^^ xorAll (l.map F) := rfl
    rw [h, digit_xor, ih, List.map_cons, List.sum_cons]

/-! ## Calculating first -/

/-- `f n`, but the kernel calculates `n` first. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-- The same for a truth value. -/
def forceB {α : Type} (b : Bool) (f : Bool → α) : α :=
  match b with
  | false => f false
  | true => f true

theorem forceB_eq {α : Type} (b : Bool) (f : Bool → α) : forceB b f = f b := by
  cases b <;> rfl

def allB (l : List ℕ) (p : ℕ → Bool) : Bool := l.all fun n => force n p

theorem of_allB {l : List ℕ} {p : ℕ → Bool} (h : allB l p = true) {n : ℕ} (hn : n ∈ l) :
    p n = true := by
  have h' := List.all_eq_true.1 h n hn
  exact (force_eq n p).symm.trans h'

def anyB (l : List ℕ) (p : ℕ → Bool) : Bool := l.any fun n => force n p

theorem of_anyB {l : List ℕ} {p : ℕ → Bool} (h : anyB l p = true) : ∃ n ∈ l, p n = true := by
  obtain ⟨n, hn, h'⟩ := List.any_eq_true.1 h
  exact ⟨n, hn, (force_eq n p).symm.trans h'⟩

/-- The list without repetitions. -/
def nodupC (l : List ℕ) : List ℕ :=
  l.foldr (fun n l' => cond (l'.any (Nat.beq n)) l' (n :: l')) []

/-! ## Numbers for arrows -/

def fin3 : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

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

def Col.dec (n : ℕ) : Col :=
  if n < 3 then .e (fin3 n) else
  if n < 7 then .lo (St.dec (n - 3)) else
  if n < 11 then .hi (St.dec (n - 7)) else
    .both (St.dec ((n - 11) / 4)) (St.dec ((n - 11) % 4))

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
  if n < 3 then .pt (fin3 n) else
  if n < 30 then .L (Col.dec (n - 3)) else
  if n < 57 then .R (Col.dec (n - 30)) else
  if n < 786 then .LR (Col.dec ((n - 57) / 27)) (Col.dec ((n - 57) % 27)) else
  if n < 811 then .A (barDec ((n - 786) / 5)) (barDec ((n - 786) % 5)) else
  if n < 836 then .B (barDec ((n - 811) / 5)) (barDec ((n - 811) % 5)) else .AB

theorem dec_code : ∀ a : Arr, dec a.code = a := by decide +kernel

theorem eq_of_code {a b : Arr} (h : a.code = b.code) : a = b :=
  (dec_code a).symm.trans ((congrArg dec h).trans (dec_code b))

/-- The two ends in dimension `d`; in its own dimension the arrow itself. -/
def hull (a : Arr) (d : ℕ) : List Arr :=
  if d < a.dim then [a.src d, a.tgt d] else if d = a.dim then [a] else []

/-- `hull` in numbers. -/
def hullC (d n : ℕ) : List ℕ := ((dec n).hull d).map code

/-- `face` in numbers. -/
def faceC (s : Bool) (n : ℕ) : ℕ := ((dec n).face s).code

theorem faceC_code (s : Bool) (a : Arr) : faceC s a.code = (a.face s).code := by
  rw [faceC, dec_code]

/-- The value of the functional of `a` on `b`. -/
def pairing (s : Bool) (a b : Arr) : ℤ :=
  ((a.dl s).map fun p => (BarCell.tab b true p.1 : ℤ) * p.2).sum

/-- The functional of `a` is 1 on `a` and 0 on the other arrows. -/
def pairC (s : Bool) (a b : ℕ) : Bool :=
  decide (pairing s (dec a) (dec b) = if b = a then 1 else 0)

/-- The functional of an arrow lives in the dimension `d`. -/
def dlDim (s : Bool) (d n : ℕ) : Bool := ((dec n).dl s).all fun p => Nat.beq p.1.dim d

/-- The composites of `split` that fit, in numbers. -/
def splitC (n : ℕ) : List (ℕ × ℕ) :=
  (dec n).split.flatMap fun t =>
    if (t.2.1.tgt t.1).code = (t.2.2.src t.1).code ∧ (Arr.comp t.1 t.2.1 t.2.2).code = n then
      [(t.2.1.code, t.2.2.code)] else []

theorem of_splitC {n : ℕ} {t : ℕ × ℕ} (h : t ∈ splitC n) : ∃ (k : ℕ) (b c : Arr),
    t = (b.code, c.code) ∧ b.tgt k = c.src k ∧ dec n = Arr.comp k b c := by
  obtain ⟨⟨k, b, c⟩, _, h⟩ := List.mem_flatMap.1 h
  have h₁ : t ∈ (if (b.tgt k).code = (c.src k).code ∧ (Arr.comp k b c).code = n then
      [(b.code, c.code)] else []) := h
  by_cases h₂ : (b.tgt k).code = (c.src k).code ∧ (Arr.comp k b c).code = n
  · rw [ite_eq_left h₂, List.mem_singleton] at h₁
    exact ⟨k, b, c, h₁, eq_of_code h₂.1, by rw [← h₂.2, dec_code]⟩
  · rw [ite_eq_right h₂] at h₁
    cases h₁

/-- Is the arrow with the number `n` composed of arrows of the set `r`, in at most `k` layers? -/
def reachC (r : ℕ) : ℕ → ℕ → Bool
  | 0, n => r.testBit n
  | k + 1, n => r.testBit n || (splitC n).any fun t =>
      force t.1 (fun i => reachC r k i) && force t.2 (fun i => reachC r k i)

end Arr

/-! ## Marks modulo 2 -/

namespace BarCell

def code : BarCell → ℕ
  | .x i => i.val
  | .f i => 3 + i.val
  | .g i => 6 + i.val
  | .l1 z => 9 + z.code
  | .l2 z => 13 + z.code
  | .r4 z => 17 + z.code
  | .r3 z => 21 + z.code
  | .A => 25
  | .B => 26

theorem eq_of_code : ∀ v w : BarCell, v.code = w.code → v = w := by decide +kernel

/-- All 27 cells. -/
def list : List BarCell :=
  [.x 0, .x 1, .x 2, .f 0, .f 1, .f 2, .g 0, .g 1, .g 2, .A, .B] ++
    ([.p, .p', .a, .s] : List St).flatMap fun z => [.l1 z, .l2 z, .r4 z, .r3 z]

theorem mem_list : ∀ v : BarCell, v ∈ list := by decide +kernel

end BarCell

namespace Arr

/-- The cells that occur in an arrow in its own dimension, modulo 2, as one number. -/
def muC (n : ℕ) : ℕ :=
  mask ((BarCell.list.filter fun v =>
    decide (v.dim = (dec n).dim ∧ BarCell.tab (dec n) true v % 2 = 1)).map BarCell.code)

theorem mu_eq (a : Arr) (v : BarCell) : a.mu v = digit (muC a.code) v.code := by
  have h : (muC a.code).testBit v.code = true ↔ v.dim = a.dim ∧ BarCell.tab a true v % 2 = 1 := by
    rw [muC, testBit_mask, List.mem_map, dec_code]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have h₁ := BarCell.eq_of_code w v hw'
      have h₂ := of_decide_eq_true (List.mem_filter.1 hw).2
      rw [h₁] at h₂
      exact h₂
    · exact fun h₁ => ⟨v, List.mem_filter.2 ⟨BarCell.mem_list v, decide_eq_true h₁⟩, rfl⟩
  have h₀ : ((BarCell.tab a true v : ℕ) : ZMod 2) = ((BarCell.tab a true v % 2 : ℕ) : ZMod 2) :=
    (ZMod.natCast_mod _ 2).symm
  rw [mu, digit]
  by_cases h₁ : v.dim = a.dim
  · rw [ite_eq_left h₁, h₀]
    rcases Nat.mod_two_eq_zero_or_one (BarCell.tab a true v) with h₂ | h₂
    · rw [h₂, ite_eq_right fun k => absurd ((h.1 k).2.symm.trans h₂) one_ne_zero, Nat.cast_zero]
    · rw [h₂, ite_eq_left (h.2 ⟨h₁, h₂⟩), Nat.cast_one]
  · rw [ite_eq_right h₁, ite_eq_right fun k => h₁ (h.1 k).1, Nat.cast_zero]

/-- The marks of the two faces, added. -/
def muBd (n : ℕ) : ℕ := force (faceC true n) muC ^^^ force (faceC false n) muC

/-- The marks of a chain, added. -/
def chainC (l : List Arr) : ℕ := xorAll (l.map fun a => force a.code muC)

/-- The marks of the boundary of a chain, added. -/
def bdC (l : List Arr) : ℕ := xorAll (l.map fun a => force a.code muBd)

theorem digit_chainC (l : List Arr) (v : BarCell) :
    digit (chainC l) v.code = (l.map fun a => a.mu v).sum := by
  rw [chainC, digit_xorAll]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  have h : digit (force a.code muC) v.code = a.mu v := by rw [force_eq, mu_eq]
  exact h

theorem digit_bdC (l : List Arr) (v : BarCell) :
    digit (bdC l) v.code = (l.map fun a => (a.face true).mu v + (a.face false).mu v).sum := by
  rw [bdC, digit_xorAll]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  have h : digit (force a.code muBd) v.code = (a.face true).mu v + (a.face false).mu v := by
    rw [force_eq, muBd, force_eq, force_eq, digit_xor, faceC_code, faceC_code, mu_eq, mu_eq]
  exact h

end Arr

/-! ## Numbers for cells -/

def Pr.code : Pr → ℕ
  | .p11 => 0
  | .p12 => 1
  | .p21 => 2
  | .p23 => 3
  | .p32 => 4
  | .p33 => 5

def Pr.dec : ℕ → Pr
  | 0 => .p11
  | 1 => .p12
  | 2 => .p21
  | 3 => .p23
  | 4 => .p32
  | _ => .p33

def movCode : Option Bool → ℕ
  | none => 0
  | some b => b.toNat + 1

def movDec : ℕ → Option Bool
  | 0 => none
  | n + 1 => some (Nat.beq n 1)

namespace CertCell

/-- The number of a cell. The remainder modulo 21 is the kind of the cell. -/
def code : CertCell → ℕ
  | pt i => 21 * i.val
  | edge b i => 21 * (b.toNat + 2 * i.val) + 1
  | fg p => 21 * p.code + 2
  | sp p => 21 * p.code + 3
  | lo b x => 21 * (b.toNat + 2 * x.code) + 4
  | hi b x => 21 * (b.toNat + 2 * x.code) + 5
  | loX b x => 21 * (b.toNat + 2 * x.code) + 6
  | hiX b x => 21 * (b.toNat + 2 * x.code) + 7
  | mid b s => 21 * (b.toNat + 2 * barCode s) + 8
  | loS b x => 21 * (b.toNat + 2 * x.code) + 9
  | hiS b x => 21 * (b.toNat + 2 * x.code) + 10
  | midS b x => 21 * (b.toNat + 2 * x.code) + 11
  | q i j => 21 * (i.toNat + 2 * j.toNat) + 12
  | qa b r s => 21 * (b.toNat + 2 * (r.toNat + 2 * movCode s)) + 13
  | y i j => 21 * (i.toNat + 2 * j.toNat) + 14
  | yM b j => 21 * (b.toNat + 2 * j.toNat) + 15
  | m => 16
  | rr b => 21 * b.toNat + 17
  | ab b s t => 21 * (b.toNat + 2 * (movCode s + 3 * movCode t)) + 18
  | tow b s x => 21 * (b.toNat + 2 * (x.code + 4 * barCode s)) + 19
  | fine x z => 21 * (x.code + 4 * z.code) + 20

/-- The cell of a given kind: `b` is the first entry, if that is a truth value, and `k` the rest;
`n` holds all entries together. -/
def ofKind (b : Bool) (k n : ℕ) : ℕ → CertCell
  | 0 => pt (fin3 n)
  | 1 => edge b (fin3 k)
  | 2 => fg (Pr.dec n)
  | 3 => sp (Pr.dec n)
  | 4 => lo b (St.dec k)
  | 5 => hi b (St.dec k)
  | 6 => loX b (St.dec k)
  | 7 => hiX b (St.dec k)
  | 8 => mid b (barDec k)
  | 9 => loS b (St.dec k)
  | 10 => hiS b (St.dec k)
  | 11 => midS b (St.dec k)
  | 12 => q b (Nat.beq k 1)
  | 13 => qa b (Nat.beq (k % 2) 1) (movDec (k / 2))
  | 14 => y b (Nat.beq k 1)
  | 15 => yM b (Nat.beq k 1)
  | 16 => m
  | 17 => rr b
  | 18 => ab b (movDec (k % 3)) (movDec (k / 3))
  | 19 => tow b (barDec (k / 4)) (St.dec (k % 4))
  | _ => fine (St.dec (n % 4)) (St.dec (n / 4))

/-- The cell with a given number. -/
def dec (n : ℕ) : CertCell := ofKind (Nat.beq (n / 21 % 2) 1) (n / 42) (n / 21) (n % 21)

theorem dec_code : ∀ e : CertCell, dec e.code = e := by decide +kernel

theorem eq_of_code {e f : CertCell} (h : e.code = f.code) : e = f :=
  (dec_code e).symm.trans ((congrArg dec h).trans (dec_code f))

/-- Equality of cells is decided by their numbers. -/
instance (priority := 2000) decEqCode : DecidableEq CertCell := fun e f =>
  decidable_of_iff (e.code = f.code) ⟨eq_of_code, congrArg code⟩

/-! ## The boundary -/

theorem bdl_nodup : ∀ e : CertCell, e.bdl.Nodup := by decide +kernel

theorem bdl_deg : ∀ e : CertCell, ∀ f ∈ e.bdl, f.deg + 1 = e.deg := by decide +kernel

theorem bdl_ends : ∀ e : CertCell, e.deg = 1 → (e.bdl.map fun _ => (1 : ZMod 2)).sum = 0 := by
  decide +kernel

theorem tops_nodup : tops.Nodup := by decide +kernel

theorem tops_deg : ∀ e ∈ tops, e.deg = 6 := by decide +kernel

/-- The boundary as one number. -/
def bmask (f : CertCell) : ℕ := mask (f.bdl.map code)

theorem mem_bdl (f g : CertCell) :
    (if g ∈ f.bdl then (1 : ZMod 2) else 0) = digit f.bmask g.code := by
  have h : f.bmask.testBit g.code = true ↔ g ∈ f.bdl := by
    rw [bmask, testBit_mask, List.mem_map]
    exact ⟨fun ⟨k, hk, h⟩ => eq_of_code h ▸ hk, fun h => ⟨g, h, rfl⟩⟩
  rw [digit]
  by_cases k : g ∈ f.bdl
  · rw [ite_eq_left k, ite_eq_left (h.2 k)]
  · rw [ite_eq_right k, ite_eq_right fun k' => k (h.1 k')]

theorem sum_mem_bdl (l : List CertCell) (h : xorAll (l.map bmask) = 0) (g : CertCell) :
    (l.map fun f => if g ∈ f.bdl then (1 : ZMod 2) else 0).sum = 0 := by
  have h₁ : (l.map fun f => if g ∈ f.bdl then (1 : ZMod 2) else 0) =
      l.map fun f => digit f.bmask g.code := List.map_congr_left fun f _ => mem_bdl f g
  rw [h₁, ← digit_xorAll bmask g.code l, h, digit_zero]

theorem bdl_xor : ∀ e : CertCell, xorAll (e.bdl.map bmask) = 0 := by decide +kernel

theorem tops_xor : xorAll (tops.map bmask) = 0 := by decide +kernel

/-- The boundary of the boundary is zero. -/
theorem bdl_bdl (e g : CertCell) :
    (e.bdl.map fun f => if g ∈ f.bdl then (1 : ZMod 2) else 0).sum = 0 :=
  sum_mem_bdl e.bdl (bdl_xor e) g

/-- The sum of the cells of degree 6 is a cycle. -/
theorem tops_closed (g : CertCell) :
    (tops.map fun e => if g ∈ e.bdl then (1 : ZMod 2) else 0).sum = 0 :=
  sum_mem_bdl tops tops_xor g

end CertCell

end HenryConjecture641.Lib

/-
Two crossing bars in a strict infinity-category: `A | B = B | A`.

The definition is S. Henry, arXiv:1711.00744, Definition 1.1.1 (R. Street's one-sorted
definition), and A.5 for the non-unital ones, axiom by axiom and in the same order.
No library is used.

The diagram and its loop of interchange laws are in print: Zhenyu Sun, *Counterexamples to
homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026, Theorem 1.2 and
section 4.4; we found them separately two days later. The crossing itself, one dimension lower, is
due to S. Forest and S. Mimram (LICS 2019; Forest, arXiv:1903.00282, section 1.4).

What this file does NOT show: that the loop is a Whitehead product in a space, or anything about
Henry's Conjecture 6.4.1 (arXiv:1807.02627). It contains only what the strict laws give.
-/

namespace TwoBars

universe u

/-- Henry, 1711.00744, Definition 1.1.1. `src k`, `tgt k` are `pi_k^-`, `pi_k^+`, and
`comp n x y h` is `x #_n y`, which exists exactly if `pi_n^+ x = pi_n^- y`. -/
structure InfCat (X : Type u) where
  src : Nat → X → X
  tgt : Nat → X → X
  /-- axiom 1 -/
  comp : (n : Nat) → (x y : X) → tgt n x = src n y → X
  /-- axiom 2 -/
  exists_dim : ∀ x, ∃ n, src n x = x ∧ tgt n x = x
  /-- axiom 3, `n < m` -/
  src_src_lt : ∀ {n m} x, n < m → src n (src m x) = src n x
  src_tgt_lt : ∀ {n m} x, n < m → src n (tgt m x) = src n x
  tgt_src_lt : ∀ {n m} x, n < m → tgt n (src m x) = tgt n x
  tgt_tgt_lt : ∀ {n m} x, n < m → tgt n (tgt m x) = tgt n x
  /-- axiom 3, `n ≥ m` -/
  src_src_ge : ∀ {n m} x, m ≤ n → src n (src m x) = src m x
  src_tgt_ge : ∀ {n m} x, m ≤ n → src n (tgt m x) = tgt m x
  tgt_src_ge : ∀ {n m} x, m ≤ n → tgt n (src m x) = src m x
  tgt_tgt_ge : ∀ {n m} x, m ≤ n → tgt n (tgt m x) = tgt m x
  /-- axiom 4 -/
  src_comp_self : ∀ n x (h : tgt n (src n x) = src n x), comp n (src n x) x h = x
  comp_tgt_self : ∀ n x (h : tgt n x = src n (tgt n x)), comp n x (tgt n x) h = x
  /-- axiom 5 -/
  src_comp : ∀ n x y h, src n (comp n x y h) = src n x
  tgt_comp : ∀ n x y h, tgt n (comp n x y h) = tgt n y
  src_comp_gt : ∀ {n k} x y h, n < k → ∃ h', src k (comp n x y h) = comp n (src k x) (src k y) h'
  tgt_comp_gt : ∀ {n k} x y h, n < k → ∃ h', tgt k (comp n x y h) = comp n (tgt k x) (tgt k y) h'
  /-- axiom 6: if one side is defined, so is the other, and they are equal -/
  assoc : ∀ n x y z h₁ h₂, ∃ h₃ h₄, comp n x (comp n y z h₁) h₂ = comp n (comp n x y h₃) z h₄
  assoc' : ∀ n x y z h₃ h₄, ∃ h₁ h₂, comp n (comp n x y h₃) z h₄ = comp n x (comp n y z h₁) h₂
  /-- axiom 7: if the left side is defined, so is the right, and they are equal -/
  interchange : ∀ {k n} x y z w h₁ h₂ h₃, k < n → ∃ h₄ h₅ h₆,
    comp k (comp n x y h₁) (comp n z w h₂) h₃ = comp n (comp k x z h₄) (comp k y w h₅) h₆

namespace InfCat

variable {X : Type u} (C : InfCat X)

/-- `x` is an arrow of dimension at most `n` (Henry's "n-arrow"). -/
def IsArrow (n : Nat) (x : X) : Prop := C.src n x = x

/-- `x` has dimension exactly `n`. -/
def HasDim (n : Nat) (x : X) : Prop := C.IsArrow n x ∧ ∀ m, m < n → ¬ C.IsArrow m x

/-- Henry, 1711.00744, A.5: the two additional axioms of a non-unital infinity-category. -/
structure NonUnital : Prop where
  src_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.src n x)
  tgt_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.tgt n x)
  comp_dim : ∀ k n m x y h, C.HasDim n x → C.HasDim m y → C.HasDim (max n m) (C.comp k x y h)

/-- The composite as a relation: `z` is `x #_n y`. All calculations are done with it. -/
def Is (n : Nat) (x y z : X) : Prop := ∃ h, C.comp n x y h = z

variable {C}

theorem Is.unique {n x y z z'} (h : C.Is n x y z) (h' : C.Is n x y z') : z = z' := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; rfl

theorem Is.glue {n x y z} (h : C.Is n x y z) : C.tgt n x = C.src n y := h.1

theorem Is.src {n x y z} (h : C.Is n x y z) : C.src n z = C.src n x := by
  obtain ⟨a, rfl⟩ := h; exact C.src_comp ..

theorem Is.tgt {n x y z} (h : C.Is n x y z) : C.tgt n z = C.tgt n y := by
  obtain ⟨a, rfl⟩ := h; exact C.tgt_comp ..

theorem Is.src_gt {n k x y z} (h : C.Is n x y z) (hk : n < k) :
    C.Is n (C.src k x) (C.src k y) (C.src k z) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, e⟩ := C.src_comp_gt x y a hk
  exact ⟨b, e.symm⟩

theorem Is.tgt_gt {n k x y z} (h : C.Is n x y z) (hk : n < k) :
    C.Is n (C.tgt k x) (C.tgt k y) (C.tgt k z) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, e⟩ := C.tgt_comp_gt x y a hk
  exact ⟨b, e.symm⟩

/-- Composing with an end changes nothing. -/
theorem is_left {n s x} (h : C.src n x = s) : C.Is n s x x := by
  subst h
  exact ⟨C.tgt_src_ge x (Nat.le_refl n), C.src_comp_self ..⟩

theorem is_right {n t x} (h : C.tgt n x = t) : C.Is n x t x := by
  subst h
  exact ⟨(C.src_tgt_ge x (Nat.le_refl n)).symm, C.comp_tgt_self ..⟩

/-- Interchange, in the form in which it is used: rows `x y`, `z w` in direction `n`,
columns in direction `k < n`. -/
theorem Is.inter {k n x y z w xy zw xz yw t} (hk : k < n)
    (h₁ : C.Is n x y xy) (h₂ : C.Is n z w zw) (h₃ : C.Is k xy zw t)
    (h₄ : C.Is k x z xz) (h₅ : C.Is k y w yw) : C.Is n xz yw t := by
  obtain ⟨a, rfl⟩ := h₁; obtain ⟨b, rfl⟩ := h₂; obtain ⟨c, rfl⟩ := h₃
  obtain ⟨d, rfl⟩ := h₄; obtain ⟨e, rfl⟩ := h₅
  obtain ⟨d', e', f, h⟩ := C.interchange x y z w a b c hk
  exact ⟨f, h.symm⟩

end InfCat

/-! ## The composite as a total function

`C.mul n x y` is `x #_n y` if that exists, and `x` otherwise. It is used only where it exists. -/

namespace InfCat

variable {X : Type u} {C : InfCat X}

open Classical in
/-- `x #_n y` where it exists. -/
noncomputable def mul (C : InfCat X) (n : Nat) (x y : X) : X :=
  if h : C.tgt n x = C.src n y then C.comp n x y h else x

theorem mul_eq {n x y} (h : C.tgt n x = C.src n y) : C.mul n x y = C.comp n x y h := by
  simp [mul, h]

theorem Is.mul {n x y z} (h : C.Is n x y z) : C.mul n x y = z := by
  obtain ⟨a, rfl⟩ := h; exact mul_eq a

theorem is_mul {n x y} (h : C.tgt n x = C.src n y) : C.Is n x y (C.mul n x y) :=
  ⟨h, (mul_eq h).symm⟩

/-- `x : s → t` in direction `n`: the `n`-source of `x` is `s`, the `n`-target is `t`. -/
structure Hom (C : InfCat X) (n : Nat) (x s t : X) : Prop where
  src : C.src n x = s
  tgt : C.tgt n x = t

namespace Hom

/-- An arrow between parallel arrows `s, t : u → v` runs from `u` to `v` in the lower direction. -/
theorem low {m n x s t p q} (h : C.Hom n x s t) (hs : C.Hom m s p q) (hm : m < n) :
    C.Hom m x p q :=
  ⟨by rw [← C.src_src_lt x hm, h.src, hs.src], by rw [← C.tgt_src_lt x hm, h.src, hs.tgt]⟩

/-- The source of an arrow, seen in a direction at least as high, does not move. -/
theorem rest_src {m n x s t} (h : C.Hom m x s t) (hm : m ≤ n) : C.Hom n s s s :=
  ⟨by rw [← h.src, C.src_src_ge x hm], by rw [← h.src, C.tgt_src_ge x hm]⟩

theorem rest_tgt {m n x s t} (h : C.Hom m x s t) (hm : m ≤ n) : C.Hom n t t t :=
  ⟨by rw [← h.tgt, C.src_tgt_ge x hm], by rw [← h.tgt, C.tgt_tgt_ge x hm]⟩

theorem mul {n x y s t r} (h : C.Hom n x s t) (h' : C.Hom n y t r) :
    C.Hom n (C.mul n x y) s r :=
  have i := is_mul (h.tgt.trans h'.src.symm)
  ⟨i.src.trans h.src, i.tgt.trans h'.tgt⟩

/-- Composing in a direction `k` below `n`: source and target are composed in the same way. -/
theorem mul_gt {k n x y s t s' t' p q r} (hx : C.Hom n x s t) (hy : C.Hom n y s' t')
    (h : C.Hom k x p q) (h' : C.Hom k y q r) (hk : k < n) :
    C.Hom n (C.mul k x y) (C.mul k s s') (C.mul k t t') := by
  have i := is_mul (h.tgt.trans h'.src.symm)
  have a := (i.src_gt hk).mul
  have b := (i.tgt_gt hk).mul
  rw [hx.src, hy.src] at a
  rw [hx.tgt, hy.tgt] at b
  exact ⟨a.symm, b.symm⟩

theorem left {n x s t} (h : C.Hom n x s t) : C.mul n s x = x := (is_left h.src).mul
theorem right {n x s t} (h : C.Hom n x s t) : C.mul n x t = x := (is_right h.tgt).mul

/-- Interchange: `x` before `y` and `z` before `w` in direction `n`, the first pair before the
second in direction `k < n`. -/
theorem inter {k n x y z w s t r s' t' r' p q o} (hk : k < n)
    (hx : C.Hom n x s t) (hy : C.Hom n y t r) (hz : C.Hom n z s' t') (hw : C.Hom n w t' r')
    (kt : C.Hom k t p q) (kt' : C.Hom k t' q o) :
    C.mul k (C.mul n x y) (C.mul n z w) = C.mul n (C.mul k x z) (C.mul k y w) := by
  have kx : C.Hom k x p q :=
    ⟨by rw [← C.src_tgt_lt x hk, hx.tgt, kt.src], by rw [← C.tgt_tgt_lt x hk, hx.tgt, kt.tgt]⟩
  have kz : C.Hom k z q o :=
    ⟨by rw [← C.src_tgt_lt z hk, hz.tgt, kt'.src], by rw [← C.tgt_tgt_lt z hk, hz.tgt, kt'.tgt]⟩
  have ky := hy.low kt hk
  have kw := hw.low kt' hk
  have i₁ := is_mul (hx.tgt.trans hy.src.symm)
  have i₂ := is_mul (hz.tgt.trans hw.src.symm)
  have g : C.tgt k (C.mul n x y) = C.src k (C.mul n z w) := by
    rw [← C.tgt_src_lt _ hk, i₁.src, C.tgt_src_lt _ hk, ← C.src_src_lt _ hk, i₂.src,
      C.src_src_lt _ hk, kx.tgt, kz.src]
  exact (Is.inter hk i₁ i₂ (is_mul g) (is_mul (kx.tgt.trans kz.src.symm))
    (is_mul (ky.tgt.trans kw.src.symm))).mul.symm

end Hom

/-! ## The two bars -/

/-- The cells of the diagram `X` in a strict infinity-category. Two columns `x0 → x1 → x2` of
three 1-cells; four places `P1 P2` (left, `P1` below `P2`) and `P4 P3` (right, `P4` below `P3`),
each in two copies; on each place two parallel 3-cells; and the two bars `A`, `B`.
Primes are the second copies, `s` marks the starred cells. -/
structure Bars (C : InfCat X)
    (x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4' : X)
    (a1 a1s a3 a3s b2 b2s b4 b4s A B : X) : Prop where
  hf1 : C.Hom 0 f1 x0 x1
  hf2 : C.Hom 0 f2 x0 x1
  hf3 : C.Hom 0 f3 x0 x1
  hg1 : C.Hom 0 g1 x1 x2
  hg2 : C.Hom 0 g2 x1 x2
  hg3 : C.Hom 0 g3 x1 x2
  hP1 : C.Hom 1 P1 f1 f2
  hP1' : C.Hom 1 P1' f1 f2
  hP2 : C.Hom 1 P2 f2 f3
  hP2' : C.Hom 1 P2' f2 f3
  hP4 : C.Hom 1 P4 g1 g2
  hP4' : C.Hom 1 P4' g1 g2
  hP3 : C.Hom 1 P3 g2 g3
  hP3' : C.Hom 1 P3' g2 g3
  ha1 : C.Hom 2 a1 P1 P1'
  ha1s : C.Hom 2 a1s P1 P1'
  ha3 : C.Hom 2 a3 P3 P3'
  ha3s : C.Hom 2 a3s P3 P3'
  hb2 : C.Hom 2 b2 P2 P2'
  hb2s : C.Hom 2 b2s P2 P2'
  hb4 : C.Hom 2 b4 P4 P4'
  hb4s : C.Hom 2 b4s P4 P4'
  hA : C.Hom 3 A (C.mul 0 a1 a3) (C.mul 0 a1s a3s)
  hB : C.Hom 3 B (C.mul 0 b2 b4) (C.mul 0 b2s b4s)

/-- Three things on top of each other in direction 1. -/
noncomputable def tower (C : InfCat X) (x y z : X) : X := C.mul 1 (C.mul 1 x y) z

end InfCat

namespace InfCat

variable {X : Type u} {C : InfCat X}

theorem Hom.tower {n x y z s s' t t' r r' p q o l} (hx : C.Hom n x s s') (hy : C.Hom n y t t')
    (hz : C.Hom n z r r') (x1 : C.Hom 1 x p q) (y1 : C.Hom 1 y q o) (z1 : C.Hom 1 z o l)
    (hn : 1 < n) : C.Hom n (C.tower x y z) (C.tower s t r) (C.tower s' t' r') :=
  (hx.mul_gt hy x1 y1 hn).mul_gt hz (x1.mul y1) z1 hn

/-- Interchange of directions 1 and 2 for three things on top of each other. -/
theorem tower_inter {x x' y y' z z' s t r s' t' r' s'' t'' r'' p q o l}
    (hx : C.Hom 2 x s s') (hx' : C.Hom 2 x' s' s'') (hy : C.Hom 2 y t t') (hy' : C.Hom 2 y' t' t'')
    (hz : C.Hom 2 z r r') (hz' : C.Hom 2 z' r' r'')
    (s1 : C.Hom 1 s' p q) (t1 : C.Hom 1 t' q o) (r1 : C.Hom 1 r' o l) :
    C.mul 2 (C.tower x y z) (C.tower x' y' z') =
      C.tower (C.mul 2 x x') (C.mul 2 y y') (C.mul 2 z z') := by
  have low {v w w' a b : X} (h : C.Hom 2 v w w') (h' : C.Hom 1 w' a b) : C.Hom 1 v a b :=
    ⟨by rw [← C.src_tgt_lt v (by decide : 1 < 2), h.tgt, h'.src],
     by rw [← C.tgt_tgt_lt v (by decide : 1 < 2), h.tgt, h'.tgt]⟩
  have i₁ := Hom.inter (by decide : 1 < 2) hx hx' hy hy' s1 t1
  have i₂ := Hom.inter (by decide : 1 < 2)
    (hx.mul_gt hy (low hx s1) (low hy t1) (by decide)) (hx'.mul_gt hy' (hx'.low s1 (by decide))
      (hy'.low t1 (by decide)) (by decide)) hz hz' (s1.mul t1) r1
  unfold tower
  rw [i₁, i₂]

/-- **A bar slides past a step (1).** `A` runs in the middle, and `x`, `z` below and above it.
Doing `A` before `x, z` is the same as doing all at once. -/
theorem slide_after {x A z s s' t t' r r' p q o l}
    (hx : C.Hom 2 x s s') (hA : C.Hom 2 A t t') (hz : C.Hom 2 z r r')
    (s1 : C.Hom 1 s p q) (t1 : C.Hom 1 t' q o) (r1 : C.Hom 1 r o l) :
    C.mul 2 (C.tower s A r) (C.tower x t' z) = C.tower x A z := by
  rw [tower_inter (hx.rest_src (Nat.le_refl 2)) hx hA (hA.rest_tgt (Nat.le_refl 2))
    (hz.rest_src (Nat.le_refl 2)) hz s1 t1 r1, hx.left, hA.right, hz.left]

/-- The same, with `A` after `x, z`. -/
theorem slide_before {x A z s s' t t' r r' p q o l}
    (hx : C.Hom 2 x s s') (hA : C.Hom 2 A t t') (hz : C.Hom 2 z r r')
    (s1 : C.Hom 1 s' p q) (t1 : C.Hom 1 t q o) (r1 : C.Hom 1 r' o l) :
    C.mul 2 (C.tower x t z) (C.tower s' A r') = C.tower x A z := by
  rw [tower_inter hx (hx.rest_tgt (Nat.le_refl 2)) (hA.rest_src (Nat.le_refl 2)) hA hz
    (hz.rest_tgt (Nat.le_refl 2)) s1 t1 r1, hx.right, hA.left, hz.right]

/-- **One after the other (2), first form:** `A | B = (A | b) #3 (a' | B)`. -/
theorem first_then {A B a a' b b' p q o} (hA : C.Hom 3 A a a') (hB : C.Hom 3 B b b')
    (ha : C.Hom 2 a' p q) (hb : C.Hom 2 b q o) :
    C.mul 2 A B = C.mul 3 (C.mul 2 A b) (C.mul 2 a' B) := by
  rw [← Hom.inter (by decide : 2 < 3) hA (hA.rest_tgt (Nat.le_refl 3))
    (hB.rest_src (Nat.le_refl 3)) hB ha hb, hA.right, hB.left]

/-- **One after the other (2), second form:** `A | B = (a | B) #3 (A | b')`. -/
theorem second_then {A B a a' b b' p q o} (hA : C.Hom 3 A a a') (hB : C.Hom 3 B b b')
    (ha : C.Hom 2 a p q) (hb : C.Hom 2 b' q o) :
    C.mul 2 A B = C.mul 3 (C.mul 2 a B) (C.mul 2 A b') := by
  rw [← Hom.inter (by decide : 2 < 3) (hA.rest_src (Nat.le_refl 3)) hA hB
    (hB.rest_tgt (Nat.le_refl 3)) ha hb, hA.left, hB.right]

/-- **Heights (0).** Two columns side by side, `p` below `q` on the left, `r` below `s` on the
right. Whether `p, s` or `q, r` are put at the same height makes no difference. -/
theorem heights {x0 x1 x2 f1 f2 f3 g1 g2 g3 p q r s : X}
    (f1h : C.Hom 0 f1 x0 x1) (f2h : C.Hom 0 f2 x0 x1) (f3h : C.Hom 0 f3 x0 x1)
    (g1h : C.Hom 0 g1 x1 x2) (g2h : C.Hom 0 g2 x1 x2) (g3h : C.Hom 0 g3 x1 x2)
    (hp : C.Hom 1 p f1 f2) (hq : C.Hom 1 q f2 f3) (hr : C.Hom 1 r g1 g2) (hs : C.Hom 1 s g2 g3) :
    C.tower (C.mul 0 f1 r) (C.mul 0 p s) (C.mul 0 q g3) =
      C.tower (C.mul 0 p g1) (C.mul 0 q r) (C.mul 0 f3 s) := by
  have k : 0 < 1 := by decide
  have e := Nat.le_refl 1
  have u₁ := Hom.inter k (hp.rest_src e) hp hr hs f1h g2h
  have u₂ := Hom.inter k hp hq (hr.mul hs) (hs.rest_tgt e) f2h g3h
  have u₃ := Hom.inter k hp hq (hr.rest_src e) hr f2h g1h
  have u₄ := Hom.inter k (hp.mul hq) (hq.rest_tgt e) hr hs f3h g2h
  unfold tower
  rw [← u₁, hp.left, ← u₂, (hr.mul hs).right, ← u₃, hr.left, ← u₄, (hp.mul hq).right]

section

variable {x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4' : X}
  {a1 a1s a3 a3s b2 b2s b4 b4s A B : X}

/-- `A` with the places `P4` below and `P2` above it in the states `u`, `v`. -/
noncomputable def barA (C : InfCat X) (f1 g3 A u v : X) : X :=
  C.tower (C.mul 0 f1 u) A (C.mul 0 v g3)

/-- `B` with the places `P1` below and `P3` above it in the states `u`, `v`. -/
noncomputable def barB (C : InfCat X) (f3 g1 B u v : X) : X :=
  C.tower (C.mul 0 u g1) B (C.mul 0 f3 v)

/-- (Working version, with the existence of the outer composites.) The closed chain of the four equations. `A | B` is "first `A`, then `B`" in direction 2.
Both orders are equal to "one after the other" in direction 3, in two ways. -/
theorem loop_full (h : Bars C x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4'
      a1 a1s a3 a3s b2 b2s b4 b4s A B) :
    let AB := C.mul 2 (barA C f1 g3 A P4 P2) (barB C f3 g1 B P1' P3')
    let BA := C.mul 2 (barB C f3 g1 B P1 P3) (barA C f1 g3 A P4' P2')
    let AthenB := C.mul 3 (barA C f1 g3 A b4 b2) (barB C f3 g1 B a1s a3s)
    let BthenA := C.mul 3 (barB C f3 g1 B a1 a3) (barA C f1 g3 A b4s b2s)
    (AB = AthenB ∧ AthenB = BA ∧ BA = BthenA ∧ BthenA = AB) ∧
      C.tgt 2 (barA C f1 g3 A P4 P2) = C.src 2 (barB C f3 g1 B P1' P3') ∧
      C.tgt 2 (barB C f3 g1 B P1 P3) = C.src 2 (barA C f1 g3 A P4' P2') ∧
      C.tgt 3 (barA C f1 g3 A b4 b2) = C.src 3 (barB C f3 g1 B a1s a3s) ∧
      C.tgt 3 (barB C f3 g1 B a1 a3) = C.src 3 (barA C f1 g3 A b4s b2s) := by
  have k01 : 0 < 1 := by decide
  have k02 : 0 < 2 := by decide
  have k12 : 1 < 2 := by decide
  have k13 : 1 < 3 := by decide
  have k23 : 2 < 3 := by decide
  -- the 1-cells at the four corners rest in every direction above 0
  have F1 {n} (hn : 1 ≤ n) := h.hP1.rest_src hn
  have F3 {n} (hn : 1 ≤ n) := h.hP2.rest_tgt hn
  have G1 {n} (hn : 1 ≤ n) := h.hP4.rest_src hn
  have G3 {n} (hn : 1 ≤ n) := h.hP3.rest_tgt hn
  -- one thing at a place with a 1-cell beside it, or two things beside each other
  have pA {n r s t} (hn : 1 ≤ n) (hr : C.Hom n r s t) (h1 : C.Hom 1 r g1 g2) :=
    (F1 hn).mul_gt hr h.hf1 (h1.low h.hg1 k01) hn
  have pA' {n r s t} (hn : 1 ≤ n) (hr : C.Hom n r s t) (h1 : C.Hom 1 r f2 f3) :=
    hr.mul_gt (G3 hn) (h1.low h.hf2 k01) h.hg3 hn
  have pB {n r s t} (hn : 1 ≤ n) (hr : C.Hom n r s t) (h1 : C.Hom 1 r f1 f2) :=
    hr.mul_gt (G1 hn) (h1.low h.hf1 k01) h.hg1 hn
  have pB' {n r s t} (hn : 1 ≤ n) (hr : C.Hom n r s t) (h1 : C.Hom 1 r g2 g3) :=
    (F3 hn).mul_gt hr h.hf3 (h1.low h.hg2 k01) hn
  have mA {n p s q r q' r'} (hn : 1 ≤ n) (hp : C.Hom n p q r) (hs : C.Hom n s q' r')
      (p1 : C.Hom 1 p f1 f2) (s1 : C.Hom 1 s g2 g3) :=
    hp.mul_gt hs (p1.low h.hf1 k01) (s1.low h.hg2 k01) hn
  have mB {n p s q r q' r'} (hn : 1 ≤ n) (hp : C.Hom n p q r) (hs : C.Hom n s q' r')
      (p1 : C.Hom 1 p f2 f3) (s1 : C.Hom 1 s g1 g2) :=
    hp.mul_gt hs (p1.low h.hf2 k01) (s1.low h.hg1 k01) hn
  have e1 := Nat.le_refl 1
  have l2 : 1 ≤ 2 := by decide
  have l3 : 1 ≤ 3 := by decide
  have l23 : 2 ≤ 3 := by decide
  -- the two bars in directions 2 and 1
  have A2 := h.hA.low (mA l2 h.ha1 h.ha3 (h.ha1.low h.hP1 k12) (h.ha3.low h.hP3 k12)) k23
  have B2 := h.hB.low (mB l2 h.hb2 h.hb4 (h.hb2.low h.hP2 k12) (h.hb4.low h.hP4 k12)) k23
  have A1 := A2.low (mA e1 h.hP1 h.hP3 h.hP1 h.hP3) k12
  have B1 := B2.low (mB e1 h.hP2 h.hP4 h.hP2 h.hP4) k12
  -- the bars with the places they do not touch in the first or in the second state
  have A3 := Hom.tower (pA l3 (h.hb4.rest_src l23) h.hP4) h.hA (pA' l3 (h.hb2.rest_src l23) h.hP2)
    (pA e1 h.hP4 h.hP4) A1 (pA' e1 h.hP2 h.hP2) k13
  have A3' := Hom.tower (pA l3 (h.hb4.rest_tgt l23) h.hP4') h.hA
    (pA' l3 (h.hb2.rest_tgt l23) h.hP2') (pA e1 h.hP4' h.hP4') A1 (pA' e1 h.hP2' h.hP2') k13
  have B3 := Hom.tower (pB l3 (h.ha1.rest_src l23) h.hP1) h.hB (pB' l3 (h.ha3.rest_src l23) h.hP3)
    (pB e1 h.hP1 h.hP1) B1 (pB' e1 h.hP3 h.hP3) k13
  have B3' := Hom.tower (pB l3 (h.ha1.rest_tgt l23) h.hP1') h.hB
    (pB' l3 (h.ha3.rest_tgt l23) h.hP3') (pB e1 h.hP1' h.hP1') B1 (pB' e1 h.hP3' h.hP3') k13
  -- (0)
  have H {p q r s} (hp : C.Hom 1 p f1 f2) (hq : C.Hom 1 q f2 f3) (hr : C.Hom 1 r g1 g2)
      (hs : C.Hom 1 s g2 g3) := heights h.hf1 h.hf2 h.hf3 h.hg1 h.hg2 h.hg3 hp hq hr hs
  -- the step of the ends of `A`, and that of the ends of `B`, written with `A`'s heights
  have sa {x y u v} (hx : C.Hom 2 x P1 P1') (hy : C.Hom 2 y P3 P3') (hu : C.Hom 1 u g1 g2)
      (hv : C.Hom 1 v f2 f3) (hu2 : C.Hom 2 u u u) (hv2 : C.Hom 2 v v v) :=
    Hom.tower (pA l2 hu2 hu) (mA l2 hx hy (hx.low h.hP1 k12) (hy.low h.hP3 k12)) (pA' l2 hv2 hv)
      (pA e1 hu hu) (mA e1 (hx.low h.hP1 k12) (hy.low h.hP3 k12) (hx.low h.hP1 k12)
        (hy.low h.hP3 k12)) (pA' e1 hv hv) k12
  have sb {x y u v} (hx : C.Hom 2 x P4 P4') (hy : C.Hom 2 y P2 P2') (hu : C.Hom 1 u f1 f2)
      (hv : C.Hom 1 v g2 g3) (hu2 : C.Hom 2 u u u) (hv2 : C.Hom 2 v v v) :=
    Hom.tower (pA l2 hx (hx.low h.hP4 k12)) (mA l2 hu2 hv2 hu hv) (pA' l2 hy (hy.low h.hP2 k12))
      (pA e1 (hx.low h.hP4 k12) (hx.low h.hP4 k12)) (mA e1 hu hv hu hv)
      (pA' e1 (hy.low h.hP2 k12) (hy.low h.hP2 k12)) k12
  have r2 := Nat.le_refl 2
  -- (1), four times
  have afterA {x y} (hx : C.Hom 2 x P4 P4') (hy : C.Hom 2 y P2 P2') :
      C.mul 2 (barA C f1 g3 A P4 P2) (C.tower (C.mul 0 f1 x) (C.mul 0 P1' P3') (C.mul 0 y g3)) =
        barA C f1 g3 A x y :=
    slide_after (pA l2 hx (hx.low h.hP4 k12)) A2 (pA' l2 hy (hy.low h.hP2 k12))
      (pA e1 h.hP4 h.hP4) (mA e1 h.hP1' h.hP3' h.hP1' h.hP3') (pA' e1 h.hP2 h.hP2)
  have beforeA {x y} (hx : C.Hom 2 x P4 P4') (hy : C.Hom 2 y P2 P2') :
      C.mul 2 (C.tower (C.mul 0 f1 x) (C.mul 0 P1 P3) (C.mul 0 y g3)) (barA C f1 g3 A P4' P2') =
        barA C f1 g3 A x y :=
    slide_before (pA l2 hx (hx.low h.hP4 k12)) A2 (pA' l2 hy (hy.low h.hP2 k12))
      (pA e1 h.hP4' h.hP4') (mA e1 h.hP1 h.hP3 h.hP1 h.hP3) (pA' e1 h.hP2' h.hP2')
  have afterB {x y} (hx : C.Hom 2 x P1 P1') (hy : C.Hom 2 y P3 P3') :
      C.mul 2 (barB C f3 g1 B P1 P3) (C.tower (C.mul 0 f1 P4') (C.mul 0 x y) (C.mul 0 P2' g3)) =
        barB C f3 g1 B x y := by
    rw [H (hx.low h.hP1 k12) h.hP2' h.hP4' (hy.low h.hP3 k12)]
    exact slide_after (pB l2 hx (hx.low h.hP1 k12)) B2 (pB' l2 hy (hy.low h.hP3 k12))
      (pB e1 h.hP1 h.hP1) (mB e1 h.hP2' h.hP4' h.hP2' h.hP4') (pB' e1 h.hP3 h.hP3)
  have beforeB {x y} (hx : C.Hom 2 x P1 P1') (hy : C.Hom 2 y P3 P3') :
      C.mul 2 (C.tower (C.mul 0 f1 P4) (C.mul 0 x y) (C.mul 0 P2 g3)) (barB C f3 g1 B P1' P3') =
        barB C f3 g1 B x y := by
    rw [H (hx.low h.hP1 k12) h.hP2 h.hP4 (hy.low h.hP3 k12)]
    exact slide_before (pB l2 hx (hx.low h.hP1 k12)) B2 (pB' l2 hy (hy.low h.hP3 k12))
      (pB e1 h.hP1' h.hP1') (mB e1 h.hP2 h.hP4 h.hP2 h.hP4) (pB' e1 h.hP3' h.hP3')
  -- the ends of `B`, written with `A`'s heights
  rw [← H h.hP1 (h.hb2.low h.hP2 k12) (h.hb4.low h.hP4 k12) h.hP3,
    ← H h.hP1 (h.hb2s.low h.hP2 k12) (h.hb4s.low h.hP4 k12) h.hP3] at B3
  rw [← H h.hP1' (h.hb2.low h.hP2 k12) (h.hb4.low h.hP4 k12) h.hP3',
    ← H h.hP1' (h.hb2s.low h.hP2 k12) (h.hb4s.low h.hP4 k12) h.hP3'] at B3'
  have q1 := h.ha1.rest_src r2
  have q1' := h.ha1.rest_tgt r2
  have q3 := h.ha3.rest_src r2
  have q3' := h.ha3.rest_tgt r2
  have q2 := h.hb2.rest_src r2
  have q2' := h.hb2.rest_tgt r2
  have q4 := h.hb4.rest_src r2
  have q4' := h.hb4.rest_tgt r2
  -- (2), four times
  have w1 := first_then A3 B3' (sa h.ha1s h.ha3s h.hP4 h.hP2 q4 q2)
    (sb h.hb4 h.hb2 h.hP1' h.hP3' q1' q3')
  have w2 := second_then B3 A3' (sb h.hb4 h.hb2 h.hP1 h.hP3 q1 q3)
    (sa h.ha1s h.ha3s h.hP4' h.hP2' q4' q2')
  have w3 := first_then B3 A3' (sb h.hb4s h.hb2s h.hP1 h.hP3 q1 q3)
    (sa h.ha1 h.ha3 h.hP4' h.hP2' q4' q2')
  have w4 := second_then A3 B3' (sa h.ha1 h.ha3 h.hP4 h.hP2 q4 q2)
    (sb h.hb4s h.hb2s h.hP1' h.hP3' q1' q3')
  have v1 := afterA h.hb4 h.hb2
  have v2 := beforeB h.ha1s h.ha3s
  have v3 := beforeA h.hb4 h.hb2
  have v4 := afterB h.ha1s h.ha3s
  have v5 := afterB h.ha1 h.ha3
  have v6 := beforeA h.hb4s h.hb2s
  have v7 := beforeB h.ha1 h.ha3
  have v8 := afterA h.hb4s h.hb2s
  unfold barA barB at *
  rw [v1, v2] at w1
  rw [v3, v4] at w2
  rw [v5, v6] at w3
  rw [v7, v8] at w4
  -- the outer composites exist: direction 2
  have A2h := Hom.tower (pA l2 q4 h.hP4) A2 (pA' l2 q2 h.hP2)
    (pA e1 h.hP4 h.hP4) A1 (pA' e1 h.hP2 h.hP2) k12
  have A2h' := Hom.tower (pA l2 q4' h.hP4') A2 (pA' l2 q2' h.hP2')
    (pA e1 h.hP4' h.hP4') A1 (pA' e1 h.hP2' h.hP2') k12
  have B2h := Hom.tower (pB l2 q1 h.hP1) B2 (pB' l2 q3 h.hP3)
    (pB e1 h.hP1 h.hP1) B1 (pB' e1 h.hP3 h.hP3) k12
  have B2h' := Hom.tower (pB l2 q1' h.hP1') B2 (pB' l2 q3' h.hP3')
    (pB e1 h.hP1' h.hP1') B1 (pB' e1 h.hP3' h.hP3') k12
  rw [← H h.hP1 h.hP2 h.hP4 h.hP3, ← H h.hP1 h.hP2' h.hP4' h.hP3] at B2h
  rw [← H h.hP1' h.hP2 h.hP4 h.hP3', ← H h.hP1' h.hP2' h.hP4' h.hP3'] at B2h'
  -- and direction 3
  have c1 := A3.mul_gt (B3'.rest_src (Nat.le_refl 3)) A2h
    (sb h.hb4 h.hb2 h.hP1' h.hP3' q1' q3') k23
  have c2 := (A3.rest_tgt (Nat.le_refl 3)).mul_gt B3' (sa h.ha1s h.ha3s h.hP4 h.hP2 q4 q2) B2h' k23
  have c3 := B3.mul_gt (A3'.rest_src (Nat.le_refl 3)) B2h
    (sa h.ha1 h.ha3 h.hP4' h.hP2' q4' q2') k23
  have c4 := (B3.rest_tgt (Nat.le_refl 3)).mul_gt A3' (sb h.hb4s h.hb2s h.hP1 h.hP3 q1 q3) A2h' k23
  rw [v1] at c1
  rw [v2] at c2
  rw [v5] at c3
  rw [v6] at c4
  exact ⟨⟨w1, w2.symm, w3, w4.symm⟩, A2h.tgt.trans B2h'.src.symm, B2h.tgt.trans A2h'.src.symm,
    c1.tgt.trans c2.src.symm, c3.tgt.trans c4.src.symm⟩

/-- The closed chain of the four equations. `A | B` is "first `A`, then `B`" in direction 2.
Both orders are equal to "one after the other" in direction 3, in two ways.
Every composite in the statement exists, see `loop_exists`, `barA_exists`, `barB_exists`,
`bars_exist`.
Associativity (axiom 6) and the axioms of A.5 are not used. -/
theorem loop (h : Bars C x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4'
      a1 a1s a3 a3s b2 b2s b4 b4s A B) :
    let AB := C.mul 2 (barA C f1 g3 A P4 P2) (barB C f3 g1 B P1' P3')
    let BA := C.mul 2 (barB C f3 g1 B P1 P3) (barA C f1 g3 A P4' P2')
    let AthenB := C.mul 3 (barA C f1 g3 A b4 b2) (barB C f3 g1 B a1s a3s)
    let BthenA := C.mul 3 (barB C f3 g1 B a1 a3) (barA C f1 g3 A b4s b2s)
    AB = AthenB ∧ AthenB = BA ∧ BA = BthenA ∧ BthenA = AB :=
  (loop_full h).1

/-- **Nothing is empty.** `mul` gives its first argument where a composite does not exist. In the
four equations all outer composites exist. `loop` uses `mul` in three more places: inside `barA`
and `barB`, see `barA_exists` and `barB_exists`, and in the hypotheses `hA`, `hB` of `Bars`, see
`bars_exist`. -/
theorem loop_exists (h : Bars C x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4'
      a1 a1s a3 a3s b2 b2s b4 b4s A B) :
    C.tgt 2 (barA C f1 g3 A P4 P2) = C.src 2 (barB C f3 g1 B P1' P3') ∧
    C.tgt 2 (barB C f3 g1 B P1 P3) = C.src 2 (barA C f1 g3 A P4' P2') ∧
    C.tgt 3 (barA C f1 g3 A b4 b2) = C.src 3 (barB C f3 g1 B a1s a3s) ∧
    C.tgt 3 (barB C f3 g1 B a1 a3) = C.src 3 (barA C f1 g3 A b4s b2s) :=
  (loop_full h).2

/-- The four composites in the hypotheses `hA`, `hB` of `Bars` exist: the 3-cells on the left end
in `x1`, and those on the right start there. -/
theorem bars_exist (h : Bars C x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4'
      a1 a1s a3 a3s b2 b2s b4 b4s A B) :
    C.tgt 0 a1 = C.src 0 a3 ∧ C.tgt 0 a1s = C.src 0 a3s ∧
    C.tgt 0 b2 = C.src 0 b4 ∧ C.tgt 0 b2s = C.src 0 b4s := by
  have k := (by decide : 0 < 1)
  have k' := (by decide : 1 < 2)
  exact ⟨((h.ha1.low h.hP1 k').low h.hf1 k).tgt.trans ((h.ha3.low h.hP3 k').low h.hg2 k).src.symm,
    ((h.ha1s.low h.hP1 k').low h.hf1 k).tgt.trans ((h.ha3s.low h.hP3 k').low h.hg2 k).src.symm,
    ((h.hb2.low h.hP2 k').low h.hf2 k).tgt.trans ((h.hb4.low h.hP4 k').low h.hg1 k).src.symm,
    ((h.hb2s.low h.hP2 k').low h.hf2 k).tgt.trans ((h.hb4s.low h.hP4 k').low h.hg1 k).src.symm⟩

/-- The composites of `A` with `u` below and `v` above it exist; the first one is in the source of
`A`. Here `u` is `P4`, `P4'`, or a 3-cell `b4`, `b4s`, for which `hu` comes from `Hom.low`
(`h.hb4.low h.hP4`); likewise `v`. -/
theorem barA_exists {x0 x1 x2 f1 f2 f3 g1 g2 g3 p s p' s' u v A : X}
    (hf1 : C.Hom 0 f1 x0 x1) (hf2 : C.Hom 0 f2 x0 x1)
    (hg1 : C.Hom 0 g1 x1 x2) (hg2 : C.Hom 0 g2 x1 x2) (hg3 : C.Hom 0 g3 x1 x2)
    (hp : C.Hom 1 p f1 f2) (hs : C.Hom 1 s g2 g3)
    (hu : C.Hom 1 u g1 g2) (hv : C.Hom 1 v f2 f3)
    (hA : C.Hom 2 A (C.mul 0 p s) (C.mul 0 p' s')) :
    C.tgt 0 p = C.src 0 s ∧ C.tgt 0 f1 = C.src 0 u ∧ C.tgt 0 v = C.src 0 g3 ∧
    C.tgt 1 (C.mul 0 f1 u) = C.src 1 A ∧
    C.tgt 1 (C.mul 1 (C.mul 0 f1 u) A) = C.src 1 (C.mul 0 v g3) := by
  have k := (by decide : 0 < 1)
  have e := Nat.le_refl 1
  have U := (hp.rest_src e).mul_gt hu hf1 (hu.low hg1 k) k
  have V := hv.mul_gt (hs.rest_tgt e) (hv.low hf2 k) hg3 k
  have A1 := hA.low (hp.mul_gt hs (hp.low hf1 k) (hs.low hg2 k) k) (by decide : 1 < 2)
  exact ⟨(hp.low hf1 k).tgt.trans (hs.low hg2 k).src.symm, hf1.tgt.trans (hu.low hg1 k).src.symm,
    (hv.low hf2 k).tgt.trans hg3.src.symm, U.tgt.trans A1.src.symm,
    (U.mul A1).tgt.trans V.src.symm⟩

/-- The composites of `B` with `u` below and `v` above it exist; the first one is in the source of
`B`. Here `u` is `P1`, `P1'`, or a 3-cell `a1`, `a1s`, for which `hu` comes from `Hom.low`
(`h.ha1.low h.hP1`); likewise `v`. -/
theorem barB_exists {x0 x1 x2 f1 f2 f3 g1 g2 g3 q r q' r' u v B : X}
    (hf1 : C.Hom 0 f1 x0 x1) (hf2 : C.Hom 0 f2 x0 x1) (hf3 : C.Hom 0 f3 x0 x1)
    (hg1 : C.Hom 0 g1 x1 x2) (hg2 : C.Hom 0 g2 x1 x2)
    (hq : C.Hom 1 q f2 f3) (hr : C.Hom 1 r g1 g2)
    (hu : C.Hom 1 u f1 f2) (hv : C.Hom 1 v g2 g3)
    (hB : C.Hom 2 B (C.mul 0 q r) (C.mul 0 q' r')) :
    C.tgt 0 q = C.src 0 r ∧ C.tgt 0 u = C.src 0 g1 ∧ C.tgt 0 f3 = C.src 0 v ∧
    C.tgt 1 (C.mul 0 u g1) = C.src 1 B ∧
    C.tgt 1 (C.mul 1 (C.mul 0 u g1) B) = C.src 1 (C.mul 0 f3 v) := by
  have k := (by decide : 0 < 1)
  have e := Nat.le_refl 1
  have U := hu.mul_gt (hr.rest_src e) (hu.low hf1 k) hg1 k
  have V := (hq.rest_tgt e).mul_gt hv hf3 (hv.low hg2 k) k
  have B1 := hB.low (hq.mul_gt hr (hq.low hf2 k) (hr.low hg1 k) k) (by decide : 1 < 2)
  exact ⟨(hq.low hf2 k).tgt.trans (hr.low hg1 k).src.symm, (hu.low hf1 k).tgt.trans hg1.src.symm,
    hf3.tgt.trans (hv.low hg2 k).src.symm, U.tgt.trans B1.src.symm,
    (U.mul B1).tgt.trans V.src.symm⟩

/-- **Two crossing bars may be done in either order:** `A | B = B | A`. -/
theorem bars_commute (h : Bars C x0 x1 x2 f1 f2 f3 g1 g2 g3 P1 P1' P2 P2' P3 P3' P4 P4'
      a1 a1s a3 a3s b2 b2s b4 b4s A B) :
    C.mul 2 (barA C f1 g3 A P4 P2) (barB C f3 g1 B P1' P3') =
      C.mul 2 (barB C f3 g1 B P1 P3) (barA C f1 g3 A P4' P2') :=
  let l := loop h
  l.1.trans l.2.1

end

end InfCat

/-! ## The hypotheses can be met

The non-unital category with exactly one arrow in each dimension (the terminal one). It satisfies
both axioms of A.5 and contains two bars with all cells in the right dimensions. -/

/-- One arrow in each dimension: the arrow `n` has dimension `n`. -/
def oneEach : InfCat Nat where
  src k n := min k n
  tgt k n := min k n
  comp _ m n _ := max m n
  exists_dim n := ⟨n, by omega, by omega⟩
  src_src_lt := by intros; omega
  src_tgt_lt := by intros; omega
  tgt_src_lt := by intros; omega
  tgt_tgt_lt := by intros; omega
  src_src_ge := by intros; omega
  src_tgt_ge := by intros; omega
  tgt_src_ge := by intros; omega
  tgt_tgt_ge := by intros; omega
  src_comp_self := by intros; omega
  comp_tgt_self := by intros; omega
  src_comp := by intros; omega
  tgt_comp := by intros; omega
  src_comp_gt := by intros; exact ⟨by omega, by omega⟩
  tgt_comp_gt := by intros; exact ⟨by omega, by omega⟩
  assoc := by intros; exact ⟨by omega, by omega, by omega⟩
  assoc' := by intros; exact ⟨by omega, by omega, by omega⟩
  interchange := by intros; exact ⟨by omega, by omega, by omega, by omega⟩

theorem oneEach_hasDim {n x : Nat} : oneEach.HasDim n x ↔ x = n := by
  constructor
  · rintro ⟨h, h'⟩
    have h : min n x = x := h
    by_cases e : x < n
    · exact absurd (show min x x = x by omega) (h' x e)
    · omega
  · rintro rfl
    exact ⟨show min x x = x by omega, fun m hm (h : min m x = x) => by omega⟩

theorem oneEach_nonUnital : oneEach.NonUnital where
  src_dim n m x h hn := by
    rw [oneEach_hasDim] at *; show min n x = n; omega
  tgt_dim n m x h hn := by
    rw [oneEach_hasDim] at *; show min n x = n; omega
  comp_dim k n m x y h hx hy := by
    rw [oneEach_hasDim] at *; show max x y = max n m; omega

theorem oneEach_mul {k m n : Nat} (h : min k m = min k n) : oneEach.mul k m n = max m n :=
  InfCat.mul_eq h

theorem oneEach_bars :
    InfCat.Bars oneEach 0 0 0 1 1 1 1 1 1 2 2 2 2 2 2 2 2 3 3 3 3 3 3 3 3 4 4 := by
  have e : oneEach.mul 0 3 3 = 3 := oneEach_mul rfl
  constructor <;> (try rw [e]) <;> exact ⟨rfl, rfl⟩

#print axioms InfCat.loop
#print axioms InfCat.bars_commute
#print axioms InfCat.loop_exists
#print axioms InfCat.bars_exist
#print axioms InfCat.barA_exists
#print axioms InfCat.barB_exists
#print axioms oneEach_nonUnital
#print axioms oneEach_bars

end TwoBars

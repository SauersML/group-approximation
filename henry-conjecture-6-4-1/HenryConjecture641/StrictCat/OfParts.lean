/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Arrows
public import HenryConjecture641.StrictCat.OfCells
public import Mathlib.Algebra.CharP.Two

/-!
# The certificate from one table of arrows

`PartTable T`: cells with a boundary modulo 2, and for every cell a part of the table `T` of arrows
over `E`. It gives a `CellTable`, so a diagram with a cycle.

`PartTable.Checks`: what is left to verify for the value of the cup product. All conditions on
chains are equations between marks modulo 2, that is, between sums of vectors over the field with
two elements indexed by the finite set `T.V`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-! ## Marks modulo 2 determine a chain -/

namespace CellTable

variable {E : NUCat.{0}} (T : CellTable E)

/-- A chain in one dimension is determined by its marks modulo 2. -/
theorem eq_of_marks (e : T.Q) {X Y : (T.shape e).B → ZMod 2} {n : ℕ}
    (hX : ∀ b, X b ≠ 0 → (T.shape e).dim b = n) (hY : ∀ b, Y b ≠ 0 → (T.shape e).dim b = n)
    (h : ∀ v, ∑ b, X b * (T.mark e b v : ZMod 2) = ∑ b, Y b * (T.mark e b v : ZMod 2)) : X = Y := by
  have key (Z : (T.shape e).B → ZMod 2) (hZ : ∀ b, Z b ≠ 0 → (T.shape e).dim b = n)
      (b : (T.shape e).B) (hb : (T.shape e).dim b = n) :
      Z b = ∑ v, (∑ c, Z c * (T.mark e c v : ZMod 2)) * (T.dual e b v : ZMod 2) := by
    have h₁ (c : (T.shape e).B) : ∑ v, Z c * (T.mark e c v : ZMod 2) * (T.dual e b v : ZMod 2) =
        Z c * if c = b then 1 else 0 := by
      by_cases hc : Z c = 0
      · rw [hc, zero_mul]
        exact Finset.sum_eq_zero fun v _ => by rw [zero_mul, zero_mul]
      · have h₂ := congrArg (Int.cast : ℤ → ZMod 2)
          (T.mark_dual e b c ((hZ c hc).trans hb.symm))
        rw [Int.cast_sum] at h₂
        have h₃ : ((if c = b then (1 : ℤ) else 0 : ℤ) : ZMod 2) = if c = b then 1 else 0 := by
          by_cases hcb : c = b
          · rw [ite_eq_left hcb, ite_eq_left hcb, Int.cast_one]
          · rw [ite_eq_right hcb, ite_eq_right hcb, Int.cast_zero]
        rw [← h₃, ← h₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => h₁ c, Finset.sum_eq_single b]
    · rw [ite_eq_left rfl, mul_one]
    · intro c _ hc
      rw [ite_eq_right hc, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  funext b
  by_cases hb : (T.shape e).dim b = n
  · rw [key X hX b hb, key Y hY b hb]
    exact Finset.sum_congr rfl fun v _ => congrArg (· * (T.dual e b v : ZMod 2)) (h v)
  · have h₁ : X b = 0 := Classical.byContradiction fun h' => hb (hX b h')
    have h₂ : Y b = 0 := Classical.byContradiction fun h' => hb (hY b h')
    rw [h₁, h₂]

/-- The marks of a pushforward. -/
theorem push_mark (m : T.Chain) (e : T.Q) (v : T.V) :
    ∑ a, T.cycle.push m e a * (T.mark e a v : ZMod 2) =
      ∑ f, T.bd e f * ∑ b, m f b * (T.mark f b v : ZMod 2) := by
  have h₁ (a : (T.shape e).B) : T.cycle.push m e a * (T.mark e a v : ZMod 2) =
      ∑ f, T.bd e f * ∑ b, m f b * (T.coef e f b a * (T.mark e a v : ZMod 2)) := by
    rw [T.push_eq m e a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    exact congrArg (T.bd e f * ·) (Finset.sum_congr rfl fun b _ => mul_assoc _ _ _)
  have h₀ : ∑ a : (T.shape e).B, T.cycle.push m e a * (T.mark e a v : ZMod 2) =
      ∑ a : (T.shape e).B, ∑ f, T.bd e f *
        ∑ b, m f b * (T.coef e f b a * (T.mark e a v : ZMod 2)) :=
    Finset.sum_congr rfl fun a _ => h₁ a
  refine h₀.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum]
  by_cases hb : T.bd e f = 0
  · rw [hb, zero_mul, zero_mul]
  · refine congrArg (T.bd e f * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    refine congrArg (m f b * ·) ?_
    obtain ⟨c, hc, hm, _⟩ := T.step e f hb
    have h₂ := congrArg (Nat.cast : ℕ → ZMod 2) (hm b v)
    rw [Nat.cast_sum] at h₂
    refine Eq.trans ?_ h₂.symm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_mul, hc b a]

/-- A pushforward lies one dimension lower. -/
theorem push_dim (m : T.Chain) (e : T.Q) {n : ℕ}
    (hm : ∀ f, T.bd e f ≠ 0 → ∀ b, m f b ≠ 0 → (T.shape f).dim b = n)
    (hc : ∀ f b a, T.coef e f b a ≠ 0 → (T.shape e).dim a = (T.shape f).dim b)
    (a : (T.shape e).B) (ha : T.cycle.push m e a ≠ 0) : (T.shape e).dim a = n := by
  rw [T.push_eq m e a] at ha
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hf)
  exact (hc f b a (right_ne_zero_of_mul hb)).trans
    (hm f (left_ne_zero_of_mul hf) b (left_ne_zero_of_mul hb))

end CellTable

/-! ## Parts of one table -/

/-- Cells with a boundary modulo 2, and a part of the table for every cell. -/
structure PartTable {E : NUCat.{0}} (T : ArrowTable E) where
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
  part : Q → Part T
  acyclic : ∀ e, (part e).cx.Acyclic
  low : ∀ a : T.A, T.dim a ≤ 5
  reach : ∀ e f, bd e f ≠ 0 → ∀ a ∈ (part f).S, (part e).Reach a

attribute [instance] PartTable.fin

namespace PartTable

variable {E : NUCat.{0}} {T : ArrowTable E} (P : PartTable T)

/-- The table of cells. -/
noncomputable def toTable : CellTable E where
  Q := P.Q
  fin := P.fin
  deg := P.deg
  bd := P.bd
  ζ := P.ζ
  bd_deg := P.bd_deg
  ζ_deg := P.ζ_deg
  bd_bd := P.bd_bd
  ends := P.ends
  closed := P.closed
  shape e := (P.part e).cx
  good e := (P.part e).good
  acyclic := P.acyclic
  low e b := P.low b.1
  map e := (P.part e).map
  V := T.V
  finV := T.finV
  mark e := (P.part e).mark
  dual e b v := (P.part e).dual b.1 v
  mark_dual e b b' h := Part.mark_dual (S := P.part e) b b' h
  coef e f a b := if T.dim b.1 = T.dim a.1 then
    ((∑ v, (T.mark a.1 false v : ℤ) * (P.part e).dual b.1 v : ℤ) : ZMod 2) else 0
  step e f h := by
    obtain ⟨c, h₁, h₂, h₃⟩ := Part.exists_chMap (S := P.part e) (S' := P.part f) (P.reach e f h)
    refine ⟨c, fun a b => ?_, h₂, h₃⟩
    have h₄ := congrArg (Int.cast : ℤ → ZMod 2) (h₁ a b)
    rw [Int.cast_natCast] at h₄
    refine h₄.trans ?_
    by_cases hd : T.dim b.1 = T.dim a.1
    · rw [ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd, ite_eq_right hd, Int.cast_zero]

variable [Fintype T.A]

/-- A sum over a shape is a sum over the table. -/
theorem sum_part (S : Part T) (F : T.A → ZMod 2) (h : ∀ a, a ∉ S.S → F a = 0) :
    ∑ b : S.glob.B, F b.1 = ∑ a, F a := by
  have h₁ : ∑ a ∈ S.S, F a = ∑ b : S.glob.B, F b.1 :=
    Finset.sum_subtype S.S (fun _ => Iff.rfl) F
  rw [← h₁]
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => h a ha

variable (T) in
/-- The marks of an arrow in its own dimension, modulo 2. -/
def mu (a : T.A) (v : T.V) : ZMod 2 :=
  ((if T.vdim v = T.dim a then T.mark a true v else 0 : ℕ) : ZMod 2)

/-- What remains to be verified: `m` and `w` are families of chains of arrows, `z` and `z'` the
values of the two classes on the arrows. -/
structure Checks (z z' : T.A → ZMod 2) (m w : P.Q → T.A → ZMod 2) : Prop where
  m_mem : ∀ e a, m e a ≠ 0 → a ∈ (P.part e).S
  w_mem : ∀ e a, w e a ≠ 0 → a ∈ (P.part e).S
  m_dim : ∀ e a, P.deg e ≤ 3 → m e a ≠ 0 → T.dim a = P.deg e
  w_dim : ∀ e a, 3 ≤ P.deg e → w e a ≠ 0 → T.dim a + 3 = P.deg e
  m_zero : ∀ e, P.deg e = 0 → ∑ a, m e a = 1
  w_zero : ∀ e, P.deg e = 3 → ∑ a, w e a = ∑ a, m e a * z a
  m_bd : ∀ e v, 1 ≤ P.deg e → P.deg e ≤ 3 →
    ∑ a, m e a * (mu T (T.f true a) v + mu T (T.f false a) v) =
      ∑ f, P.bd e f * ∑ a, m f a * mu T a v
  w_bd : ∀ e v, 4 ≤ P.deg e → P.deg e ≤ 6 →
    ∑ a, w e a * (mu T (T.f true a) v + mu T (T.f false a) v) =
      ∑ f, P.bd e f * ∑ a, w f a * mu T a v
  value : ∑ e, P.ζ e * ∑ a, w e a * z' a = 1

/-- A family of chains of arrows as chains on the shapes. -/
def res (m : P.Q → T.A → ZMod 2) : P.toTable.Chain := fun e (b : (P.part e).glob.B) => m e b.1

theorem sum_res (m : P.Q → T.A → ZMod 2) (e : P.Q) (hm : ∀ a, m e a ≠ 0 → a ∈ (P.part e).S)
    (F : T.A → ZMod 2) :
    ∑ b : (P.part e).glob.B, m e b.1 * F b.1 = ∑ a, m e a * F a :=
  sum_part (P.part e) (fun a => m e a * F a) fun a ha => by
    have h : m e a = 0 := Classical.byContradiction fun h' => ha (hm a h')
    change m e a * F a = 0
    rw [h, zero_mul]

/-- The boundary in the shape of a cell agrees with the pushforward if the marks agree. -/
theorem bdry_eq_push (m : P.Q → T.A → ZMod 2) (hm : ∀ e a, m e a ≠ 0 → a ∈ (P.part e).S)
    (e : P.Q) {n : ℕ} (he : ∀ a, m e a ≠ 0 → T.dim a = n + 1)
    (hf : ∀ f, P.bd e f ≠ 0 → ∀ a, m f a ≠ 0 → T.dim a = n)
    (h : ∀ v, ∑ a, m e a * (mu T (T.f true a) v + mu T (T.f false a) v) =
      ∑ f, P.bd e f * ∑ a, m f a * mu T a v) (a : (P.part e).glob.B) :
    P.toTable.cycle.bdry (P.res m) e a = P.toTable.cycle.push (P.res m) e a := by
  let G := (P.part e).glob
  have hb (a : G.B) : P.toTable.cycle.bdry (P.res m) e a =
      ∑ b : G.B, m e b.1 * (G.cx.d b a : ZMod 2) := rfl
  refine congrFun (P.toTable.eq_of_marks e (n := n) (fun a ha => ?_) (fun a ha => ?_)
    fun v => ?_) a
  · have ha' : ∑ b : G.B, m e b.1 * (G.cx.d b a : ZMod 2) ≠ 0 := ha
    obtain ⟨b, _, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha'
    have h₁ := he b.1 (left_ne_zero_of_mul hb')
    have h₂ : G.cx.d b a ≠ 0 := fun h' => right_ne_zero_of_mul hb' (by rw [h', Int.cast_zero])
    have h₃ : G.cx.dim a + 1 = G.cx.dim b := G.cx.dim_of_d_ne_zero h₂
    have h₄ : G.cx.dim b = T.dim b.1 := rfl
    change G.cx.dim a = n
    omega
  · exact P.toTable.push_dim (P.res m) e (n := n) (fun f hbf b hmb => hf f hbf b.1 hmb)
      (fun f b a hc => Classical.byContradiction fun h' => hc (ite_eq_right h')) a ha
  · refine Eq.trans ?_ ((h v).trans ?_)
    · have h₁ (b : G.B) (hb₀ : m e b.1 ≠ 0) :
          ∑ a : G.B, (G.cx.d b a : ZMod 2) * mu T a.1 v =
            mu T (T.f true b.1) v + mu T (T.f false b.1) v := by
        have hd : 0 < T.dim b.1 := by rw [he b.1 hb₀]; exact Nat.succ_pos n
        have h₂ := congrArg (Int.cast : ℤ → ZMod 2) (G.sum_bd1_sub (c := b)
          (fun a => (((if T.vdim v = T.dim a.1 then T.mark a.1 true v else 0 : ℕ) : ℤ))) hd)
        rw [Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          (P.part e).glob_f true b hd, (P.part e).glob_f false b hd, CharTwo.sub_eq_add] at h₂
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h₂
        rw [Int.cast_mul, Int.cast_natCast]
        rfl
      rw [← P.sum_res m e (hm e) fun a => mu T (T.f true a) v + mu T (T.f false a) v]
      have h₂ (a : G.B) : P.toTable.cycle.bdry (P.res m) e a * (P.toTable.mark e a v : ZMod 2) =
          ∑ b : G.B, m e b.1 * ((G.cx.d b a : ZMod 2) * mu T a.1 v) := by
        rw [hb a, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
      have h₃ : ∑ a : G.B, P.toTable.cycle.bdry (P.res m) e a * (P.toTable.mark e a v : ZMod 2) =
          ∑ a : G.B, ∑ b : G.B, m e b.1 * ((G.cx.d b a : ZMod 2) * mu T a.1 v) :=
        Finset.sum_congr rfl fun a _ => h₂ a
      refine h₃.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      by_cases hb₀ : m e b.1 = 0
      · rw [hb₀, zero_mul, zero_mul]
      · exact congrArg (fun s => m e b.1 * s) (h₁ b hb₀)
    · refine Eq.trans ?_ (P.toTable.push_mark (P.res m) e v).symm
      exact Finset.sum_congr rfl fun f _ => congrArg (P.bd e f * ·)
        (P.sum_res m f (hm f) fun a => mu T a v).symm

/-- **The checks give the certificate.** `z` and `z'` are given on the arrows of the table; `Z` and
`Z'` are the corresponding cochains on the shapes. -/
theorem Checks.fills {z z' : T.A → ZMod 2} {m w : P.Q → T.A → ZMod 2} (h : P.Checks z z' m w)
    {Z Z' : ∀ e, (P.toTable.shape e).B → ZMod 2}
    (hZ : ∀ e (b : (P.part e).glob.B), Z e b = z b.1)
    (hZ' : ∀ e (b : (P.part e).glob.B), Z' e b = z' b.1) :
    P.toTable.cycle.Fills Z (P.res m) (P.res w) ∧ P.toTable.cycle.value Z' (P.res w) = 1 := by
  have one (x : P.Q → T.A → ZMod 2) (hx : ∀ e a, x e a ≠ 0 → a ∈ (P.part e).S) (e : P.Q) :
      ∑ b : (P.part e).glob.B, x e b.1 = ∑ a, x e a :=
    sum_part (P.part e) (x e) fun a ha => Classical.byContradiction fun h' => ha (hx e a h')
  refine ⟨⟨fun e b => h.m_dim e b.1, fun e he => (one m h.m_mem e).trans (h.m_zero e he),
    fun e a h₁ h₂ => ?_, fun e b => h.w_dim e b.1, fun e he => ?_, fun e a h₁ h₂ => ?_⟩, ?_⟩
  · have h₁' : 1 ≤ P.deg e := h₁
    have h₂' : P.deg e ≤ 3 := h₂
    refine P.bdry_eq_push m h.m_mem e (n := P.deg e - 1) (fun a ha => ?_) (fun f hf a ha => ?_)
      (fun v => h.m_bd e v h₁' h₂') a
    · rw [h.m_dim e a h₂' ha]
      omega
    · have h₃ := P.bd_deg e f hf
      rw [h.m_dim f a (by omega) ha]
      omega
  · refine (one w h.w_mem e).trans ((h.w_zero e he).trans ?_)
    refine (P.sum_res m e (h.m_mem e) z).symm.trans ?_
    exact Finset.sum_congr rfl fun b _ => congrArg (m e b.1 * ·) (hZ e b).symm
  · have h₁' : 4 ≤ P.deg e := h₁
    have h₂' : P.deg e ≤ 6 := h₂
    refine P.bdry_eq_push w h.w_mem e (n := P.deg e - 4) (fun a ha => ?_) (fun f hf a ha => ?_)
      (fun v => h.w_bd e v h₁' h₂') a
    · have h₃ := h.w_dim e a (by omega) ha
      omega
    · have h₃ := P.bd_deg e f hf
      have h₄ := h.w_dim f a (by omega) ha
      omega
  · refine Eq.trans ?_ h.value
    refine Finset.sum_congr rfl fun e _ => congrArg (P.ζ e * ·) ?_
    refine Eq.trans ?_ (P.sum_res w e (h.w_mem e) z')
    exact Finset.sum_congr rfl fun b _ => congrArg (w e b.1 * ·) (hZ' e b)

end PartTable

/-- The value of the first class on an arrow; zero outside dimension 3. -/
def StrictCup.fstVal (S : StrictCup) (T : ArrowTable S.E) (a : T.A) : ZMod 2 :=
  if T.dim a = 3 then (EM.val (S.p.toFun (T.val a))).1 else 0

/-- The value of the second class on an arrow; zero outside dimension 3. -/
def StrictCup.sndVal (S : StrictCup) (T : ArrowTable S.E) (a : T.A) : ZMod 2 :=
  if T.dim a = 3 then (EM.val (S.p.toFun (T.val a))).2 else 0

/-- **What the finite table has to give**, over every strict cup product. -/
theorem cellCertificate_of_parts
    (h : ∀ S : StrictCup, ∃ (T : ArrowTable S.E) (_ : Fintype T.A) (P : PartTable T)
      (m w : P.Q → T.A → ZMod 2), P.Checks (S.fstVal T) (S.sndVal T) m w) : CellCertificate := by
  refine CellTable.cellCertificate_of_table fun S => ?_
  obtain ⟨T, _, P, m, w, hc⟩ := h S
  refine ⟨P.toTable, P.res m, P.res w, hc.fills P (fun e b => ?_) fun e b => ?_⟩
  · have h₁ := (P.part e).map_atom b
    change (if T.dim b.1 = 3 then (EM.val (S.p.toFun ((P.part e).map.toFun
      (DirCx.atom (P.part e).good b)))).1 else 0) = _
    rw [h₁]
    rfl
  · have h₁ := (P.part e).map_atom b
    change (if T.dim b.1 = 3 then (EM.val (S.p.toFun ((P.part e).map.toFun
      (DirCx.atom (P.part e).good b)))).2 else 0) = _
    rw [h₁]
    rfl

end HenryConjecture641.Lib

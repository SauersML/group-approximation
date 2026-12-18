/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Free
public import HenryConjecture641.StrictCat.Join

/-!
# The join is functorial for all strict functors

Every functor `νK ⟶ νL` that keeps dimensions comes from exactly one chain map that sends each basis
element to a non-empty sum of basis elements of the same dimension (`DirCx.ofHom`,
`DirCx.functor_ofHom`, `DirCx.ofHom_functor`). The reason is R. Steiner's theorem that every arrow
is built from atoms (arXiv:math/0403237, Theorem 5.6), and that in a composite the parts of a fixed
dimension add up, or one of them is kept. Such a chain map can be joined with the identity of a
third complex, and so can the functor.

* `DirCx.joinMap`: the functor `g ⋆ id`.
* `DirCx.joinMap_id`, `DirCx.joinMap_comp`: it is functorial in `g`.
* `DirCx.joinInl_joinMap`, `DirCx.joinInr_joinMap`: it is `g` on the first part and the identity on
  the second.
* `DirCx.joinRight_joinMap`: it is natural in the second part.
* `DirCx.joinMap_pair`, `DirCx.joinMap_pair_zero`: the top part of the image of the atom of `c ⋆ m`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {K L M N : DirCx}

/-! ## Every functor comes from a chain map -/

theorem hasDim_le {n j : ℕ} {x : K.Cell} (h : K.cat.HasDim n x)
    (hj : ∀ e a, j < K.dim a → x.x e a = 0) : n ≤ j := by
  obtain ⟨_, b, hb, hx⟩ := hasDim_iff.1 h
  exact Classical.byContradiction fun hn => hx (hj false b (by omega))

section OfHom

variable {hK : K.Good} {hL : L.Good} (g : K.nu hK ⟶ L.nu hL)

/-- The value of a functor, as a table. -/
def val (x : K.Cell) : L.Cell := g.toFun x

/-- How often `b` occurs in the top part of the image of the atom of `a`. -/
def mat (a : K.B) (b : L.B) : ℕ := if L.dim b = K.dim a then (val g (atom hK a)).x true b else 0

theorem mat_sum_congr {u v : K.B → ℕ} {b : L.B} (h : ∀ a, K.dim a = L.dim b → u a = v a) :
    ∑ a, u a * mat g a b = ∑ a, v a * mat g a b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : L.dim b = K.dim a
  · rw [h a ha.symm]
  · rw [mat, ite_eq_right ha, mul_zero, mul_zero]

theorem val_cut (s : Bool) (k : ℕ) (x : K.Cell) : val g (x.cut s k) = (val g x).cut s k := by
  cases s
  · exact g.map_src k x
  · exact g.map_tgt k x

theorem val_comp (k : ℕ) (x y : K.Cell) (h : x.cut true k = y.cut false k) :
    ∃ h', val g (x.comp k y h) = (val g x).comp k (val g y) h' :=
  g.map_comp k x y h

theorem val_hasDim (a : K.B) : L.cat.HasDim (K.dim a) (val g (atom hK a)) :=
  g.map_dim _ _ (isAtom_atom hK a).hasDim

/-- The highest part of an arrow determines the highest part of its image. -/
theorem val_top {j : ℕ} {x : K.Cell} (hx : K.cat.Gen (atom hK) x) :
    (∀ e a, j < K.dim a → x.x e a = 0) → ∀ e b, L.dim b = j →
      (val g x).x e b = ∑ a, x.x e a * mat g a b := by
  induction hx with
  | gen a =>
    intro hj e b hb
    have hA := isAtom_atom hK a
    have h₀ := (hasDim_iff.1 (val_hasDim g a)).1
    have hle : K.dim a ≤ j := hasDim_le hA.hasDim hj
    rcases Nat.lt_or_ge (K.dim a) j with h | h
    · rw [h₀ e b (by omega)]
      refine (Finset.sum_eq_zero fun a' _ => ?_).symm
      by_cases ha' : L.dim b = K.dim a'
      · rw [hA.above e a' (by omega), zero_mul]
      · rw [mat, ite_eq_right ha', mul_zero]
    · have hab : L.dim b = K.dim a := by omega
      rw [Finset.sum_eq_single a]
      · rw [hA.top e a rfl, ite_eq_left rfl, one_mul, mat, ite_eq_left hab]
        cases e
        · exact (Cell.flat _ h₀ hab).symm
        · rfl
      · intro a' _ ha'
        by_cases hd : L.dim b = K.dim a'
        · rw [hA.top e a' (by omega), ite_eq_right ha', zero_mul]
        · rw [mat, ite_eq_right hd, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ a) h'
  | @comp n x y z h _ _ ihx ihy =>
    intro hj e b hb
    obtain ⟨hc, rfl⟩ := h
    have hc₁ : x.cut true n = y.cut false n := hc
    have hj₁ : ∀ e a, j < K.dim a → (x.comp n y hc₁).x e a = 0 := hj
    obtain ⟨p, hp⟩ := InfCat.exists_hasDim (C := K.cat) x
    obtain ⟨q, hq⟩ := InfCat.exists_hasDim (C := K.cat) y
    have hpq := hasDim_le (comp_dim hc₁ hp hq) hj₁
    have hx := ihx (fun e a ha => (hasDim_iff.1 hp).1 e a (by omega))
    have hy := ihy (fun e a ha => (hasDim_iff.1 hq).1 e a (by omega))
    obtain ⟨hc₂, e₁⟩ := val_comp g n x y hc₁
    change (val g (x.comp n y hc₁)).x e b = ∑ a, (x.comp n y hc₁).x e a * mat g a b
    rw [e₁]
    rcases Nat.lt_trichotomy j n with hjn | hjn | hjn
    · rw [Cell.comp_lt hc₂ e (by omega), hx e b hb]
      exact mat_sum_congr g fun a ha => (Cell.comp_lt hc₁ e (by omega)).symm
    · cases e
      · rw [Cell.comp_false hc₂ (by omega), hx false b hb]
        exact mat_sum_congr g fun a ha => (Cell.comp_false hc₁ (by omega)).symm
      · rw [Cell.comp_true hc₂ (by omega), hy true b hb]
        exact mat_sum_congr g fun a ha => (Cell.comp_true hc₁ (by omega)).symm
    · rw [Cell.comp_gt hc₂ e (by omega), hx e b hb, hy e b hb, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun a _ => (Nat.add_mul _ _ _).symm).trans ?_
      exact mat_sum_congr g fun a ha => (Cell.comp_gt hc₁ e (by omega)).symm

/-- The table of the image is the table of the arrow times the matrix. -/
theorem val_x (x : K.Cell) (e : Bool) (b : L.B) :
    (val g x).x e b = ∑ a, x.x e a * mat g a b := by
  have h₁ := val_top g (gen_atoms hK (x.cut e (L.dim b))) (fun e' a ha => Cell.cut_gt x e' ha)
    e b rfl
  have h₂ : (val g (x.cut e (L.dim b))).x e b = (val g x).x e b := by
    rw [val_cut]
    exact Cell.cut_eq _ e rfl
  exact h₂.symm.trans (h₁.trans (mat_sum_congr g fun a ha => Cell.cut_eq x e ha))

theorem mat_comm (a : K.B) (b : L.B) :
    ∑ e, (mat g a e : ℤ) * L.d e b = ∑ e, K.d a e * (mat g e b : ℤ) := by
  have hA := isAtom_atom hK a
  by_cases h : L.dim b + 1 = K.dim a
  · have h₁ : ∑ e, (mat g a e : ℤ) * L.d e b =
        ∑ e, ((val g (atom hK a)).x true e : ℤ) * L.d e b := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : L.dim e = K.dim a
      · rw [mat, ite_eq_left he]
      · rw [d_eq_zero (by omega), mul_zero, mul_zero]
    have h₂ (c : K.B) (hc : K.dim c + 1 = K.dim a) :
        ((atom hK a).x true c : ℤ) - (atom hK a).x false c = K.d a c := by
      rw [← (atom hK a).bdry true c, Finset.sum_eq_single a]
      · rw [hA.top true a rfl, ite_eq_left rfl, Nat.cast_one, one_mul]
      · intro a' _ ha'
        by_cases hd : K.dim a' = K.dim a
        · rw [hA.top true a' hd, ite_eq_right ha', Nat.cast_zero, zero_mul]
        · rw [d_eq_zero (by omega), mul_zero]
      · exact fun h' => absurd (Finset.mem_univ a) h'
    rw [h₁, (val g (atom hK a)).bdry true b, val_x, val_x, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul]
    by_cases hc : L.dim b = K.dim c
    · rw [h₂ c (by omega)]
    · rw [mat, ite_eq_right hc, Nat.cast_zero, mul_zero, mul_zero]
  · refine (Finset.sum_eq_zero fun e _ => ?_).trans (Finset.sum_eq_zero fun e _ => ?_).symm
    · by_cases he : L.dim e = K.dim a
      · rw [d_eq_zero (by omega), mul_zero]
      · rw [mat, ite_eq_right he, Nat.cast_zero, zero_mul]
    · by_cases he : L.dim b = K.dim e
      · rw [d_eq_zero (by omega), zero_mul]
      · rw [mat, ite_eq_right he, Nat.cast_zero, mul_zero]

/-- The chain map of a functor. -/
def ofHom : ChMap K L where
  c := mat g
  dim_eq a b h := Classical.byContradiction fun h' => h (ite_eq_right h')
  comm := mat_comm g
  aug a ha := by
    have h := (val g (atom hK a)).aug true
    rw [Finset.sum_filter] at h
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    rw [mat, ha]
  pos a := by
    obtain ⟨h₀, b, hb, hx⟩ := hasDim_iff.1 (val_hasDim g a)
    refine ⟨b, ?_⟩
    rw [mat, ite_eq_left hb, Cell.flat _ h₀ hb]
    exact hx

/-- Every functor is the functor of its chain map. -/
theorem functor_ofHom : (ofHom g).functor hK hL = g :=
  NUCat.hom_ext fun x => cell_eq fun e b => (val_x g x e b).symm

/-- The chain map is determined by the functor. -/
theorem ofHom_functor (m : ChMap K L) : ofHom (m.functor hK hL) = m := by
  refine ChMap.ext (funext fun a => funext fun b => ?_)
  change (if L.dim b = K.dim a then ∑ a', (atom hK a).x true a' * m.c a' b else 0) = m.c a b
  have hA := isAtom_atom hK a
  by_cases h : L.dim b = K.dim a
  · rw [ite_eq_left h, Finset.sum_eq_single a]
    · rw [hA.top true a rfl, ite_eq_left rfl, one_mul]
    · intro a' _ ha'
      by_cases hd : K.dim a' = K.dim a
      · rw [hA.top true a' hd, ite_eq_right ha', zero_mul]
      · rw [m.c_zero (by omega), mul_zero]
    · exact fun h' => absurd (Finset.mem_univ a) h'
  · rw [ite_eq_right h, m.c_zero h]

end OfHom

/-! ## Joining a chain map with an identity -/

theorem sum_fst {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → ℤ) (b : Y)
    (F : X × Y → ℤ) : ∑ q : X × Y, (if b = q.2 then f q.1 else 0) * F q = ∑ x, f x * F (x, b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
  · exact fun y _ hy => by rw [ite_eq_right fun h => hy h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ b) h

namespace ChMap

variable (g : ChMap K L)

/-- A chain map with the empty face, which goes to the empty face. -/
def o : Option K.B → Option L.B → ℕ
  | none, none => 1
  | some a, some b => g.c a b
  | none, some _ => 0
  | some _, none => 0

theorem o_odim {a : Option K.B} {b : Option L.B} (h : g.o a b ≠ 0) : L.odim b = K.odim a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact absurd rfl h
  | some a =>
    cases b with
    | none => exact absurd rfl h
    | some b => exact congrArg (· + 1) (g.dim_eq a b h)

/-- The rule about augmentations is the commutation at the empty face. -/
theorem o_comm (a : Option K.B) (b : Option L.B) :
    ∑ e, (g.o a e : ℤ) * L.od e b = ∑ e, K.od a e * (g.o e b : ℤ) := by
  have z₁ (e : L.B) : g.o none (some e) = 0 := rfl
  have z₂ (e : K.B) : g.o (some e) none = 0 := rfl
  have z₃ : g.o none none = 1 := rfl
  rw [Fintype.sum_option, Fintype.sum_option, od_none, mul_zero, zero_add]
  cases a with
  | none =>
    rw [od_none, zero_mul, zero_add]
    refine (Finset.sum_eq_zero fun e _ => ?_).trans (Finset.sum_eq_zero fun e _ => ?_).symm
    · rw [z₁, Nat.cast_zero, zero_mul]
    · rw [od_none, zero_mul]
  | some c =>
    cases b with
    | some b =>
      rw [z₁, Nat.cast_zero, mul_zero, zero_add]
      exact g.comm c b
    | none =>
      have h₁ : ∑ e, K.od (some c) (some e) * (g.o (some e) none : ℤ) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [z₂, Nat.cast_zero, mul_zero]
      rw [h₁, add_zero, z₃, Nat.cast_one, mul_one, od_some_none]
      by_cases hc : K.dim c = 0
      · have h₂ : ((∑ e, g.c c e : ℕ) : ℤ) = 1 := by rw [g.aug c hc, Nat.cast_one]
        rw [Nat.cast_sum] at h₂
        rw [ite_eq_left hc]
        refine (Finset.sum_congr rfl fun e _ => ?_).trans h₂
        change (g.c c e : ℤ) * L.od (some e) none = g.c c e
        by_cases he : g.c c e = 0
        · rw [he, Nat.cast_zero, zero_mul]
        · rw [od_some_none, ite_eq_left ((g.dim_eq c e he).trans hc), mul_one]
      · rw [ite_eq_right hc]
        refine Finset.sum_eq_zero fun e _ => ?_
        change (g.c c e : ℤ) * L.od (some e) none = 0
        by_cases he : g.c c e = 0
        · rw [he, Nat.cast_zero, zero_mul]
        · rw [od_some_none, ite_eq_right fun h => hc ((g.dim_eq c e he).symm.trans h), mul_zero]

/-- The matrix of `g ⋆ id`. -/
def jc (p : Option K.B × Option M.B) (q : Option L.B × Option M.B) : ℕ :=
  if p.2 = q.2 then g.o p.1 q.1 else 0

theorem jc_ne {p : Option K.B × Option M.B} {q : Option L.B × Option M.B} (h : g.jc p q ≠ 0) :
    p.2 = q.2 ∧ g.o p.1 q.1 ≠ 0 := by
  by_cases h₁ : p.2 = q.2
  · exact ⟨h₁, fun h₂ => h ((ite_eq_left h₁).trans h₂)⟩
  · exact absurd (ite_eq_right h₁) h

theorem jc_cast (p : Option K.B × Option M.B) (q : Option L.B × Option M.B) :
    (g.jc p q : ℤ) = if p.2 = q.2 then (g.o p.1 q.1 : ℤ) else 0 := by
  by_cases h : p.2 = q.2
  · rw [jc, ite_eq_left h, ite_eq_left h]
  · rw [jc, ite_eq_right h, ite_eq_right h, Nat.cast_zero]

theorem jc_empty : g.jc ((none, none) : Option K.B × Option M.B) (none, none) = 1 :=
  ite_eq_left rfl

theorem jc_empty_left {r : Option L.B × Option M.B} (hr : r ≠ (none, none)) :
    g.jc ((none, none) : Option K.B × Option M.B) r = 0 := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨h₁, h₂⟩ := g.jc_ne h
  obtain ⟨a, b⟩ := r
  have hb : none = b := h₁
  cases a with
  | none => exact hr (by rw [← hb])
  | some a => exact h₂ rfl

theorem jc_empty_right {p : Option K.B × Option M.B} (hp : p ≠ (none, none)) :
    g.jc p ((none, none) : Option L.B × Option M.B) = 0 := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨h₁, h₂⟩ := g.jc_ne h
  obtain ⟨a, b⟩ := p
  have hb : b = none := h₁
  cases a with
  | none => exact hp (by rw [hb])
  | some a => exact h₂ rfl

theorem jc_comm (p : Option K.B × Option M.B) (r : Option L.B × Option M.B) :
    ∑ q, (g.jc p q : ℤ) * L.jd M q r = ∑ q, K.jd M p q * (g.jc q r : ℤ) := by
  have l₁ : ∑ q, (g.jc p q : ℤ) * L.jd M q r = ∑ x, (g.o p.1 x : ℤ) * L.jd M (x, p.2) r := by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      (sum_fst (fun x => (g.o p.1 x : ℤ)) p.2 fun q => L.jd M q r)
    rw [g.jc_cast p q]
  have l₂ : ∑ x, (g.o p.1 x : ℤ) * L.jd M (x, p.2) r =
      (if p.2 = r.2 then ∑ x, (g.o p.1 x : ℤ) * L.od x r.1 else 0) +
        (g.o p.1 r.1 : ℤ) * (L.sg r.1 * M.od p.2 r.2) := by
    simp only [jd_eq', mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : p.2 = r.2
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
    · rw [Finset.sum_eq_single r.1]
      · rw [ite_eq_left rfl]
      · exact fun x _ hx => by rw [ite_eq_right hx, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  have r₁ : ∑ q, K.jd M p q * (g.jc q r : ℤ) = ∑ x, K.od p.1 x * (g.jc (x, p.2) r : ℤ) +
      ∑ y, K.sg p.1 * M.od p.2 y * (g.jc (p.1, y) r : ℤ) := by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      (tsum_left (K.od p.1) (fun y => K.sg p.1 * M.od p.2 y) p.1 p.2 fun q => (g.jc q r : ℤ))
    rw [jd_eq p q]
  have r₂ : ∑ x, K.od p.1 x * (g.jc (x, p.2) r : ℤ) =
      if p.2 = r.2 then ∑ x, K.od p.1 x * (g.o x r.1 : ℤ) else 0 := by
    by_cases h : p.2 = r.2
    · simp only [jc_cast, ite_eq_left h]
    · simp only [jc_cast, ite_eq_right h, mul_zero, Finset.sum_const_zero]
  have r₃ : ∑ y, K.sg p.1 * M.od p.2 y * (g.jc (p.1, y) r : ℤ) =
      K.sg p.1 * M.od p.2 r.2 * (g.o p.1 r.1 : ℤ) := by
    simp only [jc_cast]
    rw [Finset.sum_eq_single r.2]
    · rw [ite_eq_left rfl]
    · exact fun y _ hy => by rw [ite_eq_right hy, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [l₁, l₂, r₁, r₂, r₃, g.o_comm p.1 r.1]
  refine congrArg _ ?_
  by_cases h : g.o p.1 r.1 = 0
  · rw [h, Nat.cast_zero, zero_mul, mul_zero]
  · have hs : L.sg r.1 = K.sg p.1 := by
      rw [sg, sg, fl, fl, g.o_odim h]
    rw [hs]
    ring

/-- The chain map `g ⋆ id`. -/
def join (M : DirCx) : ChMap (K.join M) (L.join M) where
  c p q := g.jc p.1 q.1
  dim_eq p q h := by
    obtain ⟨h₁, h₂⟩ := g.jc_ne h
    change L.odim q.1.1 + M.odim q.1.2 - 1 = K.odim p.1.1 + M.odim p.1.2 - 1
    rw [g.o_odim h₂, h₁]
  comm p r := by
    have h₁ := sum_ne (fun q => (g.jc p.1 q : ℤ) * L.jd M q r.1)
      (by simp only [jd_empty_left, mul_zero])
    have h₂ := sum_ne (fun q => K.jd M p.1 q * (g.jc q r.1 : ℤ))
      (by simp only [g.jc_empty_left r.2, Nat.cast_zero, mul_zero])
    exact h₁.trans ((g.jc_comm p.1 r.1).trans h₂.symm)
  aug p hp := by
    have hp₁ : K.odim p.1.1 + M.odim p.1.2 = 1 := by
      have h₁ := odim_pos p.2
      have h₂ : K.odim p.1.1 + M.odim p.1.2 - 1 = 0 := hp
      omega
    have h₁ : ∑ q : {q : Option L.B × Option M.B // q ≠ (none, none)}, (g.jc p.1 q.1 : ℤ) = 1 := by
      have h₂ := sum_ne (fun q => (g.jc p.1 q : ℤ) * L.jd M q (none, none))
        (by simp only [jd_empty_left, mul_zero])
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
        (h₂.trans ((g.jc_comm p.1 (none, none)).trans ?_))
      · refine (?_ : (g.jc p.1 q.1 : ℤ) = (g.jc p.1 q.1 : ℤ) * L.jd M q.1 (none, none))
        by_cases hq : g.jc p.1 q.1 = 0
        · rw [hq, Nat.cast_zero, zero_mul]
        · obtain ⟨h₃, h₄⟩ := g.jc_ne hq
          have h₅ : L.odim q.1.1 + M.odim q.1.2 = 1 := by
            rw [g.o_odim h₄, ← h₃]
            exact hp₁
          rw [jd_empty_right h₅, mul_one]
      · rw [Finset.sum_eq_single ((none, none) : Option K.B × Option M.B)]
        · rw [jd_empty_right hp₁, g.jc_empty, Nat.cast_one, mul_one]
        · exact fun q _ hq => by rw [g.jc_empty_right hq, Nat.cast_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
    have h₂ : ((∑ q : {q : Option L.B × Option M.B // q ≠ (none, none)}, g.jc p.1 q.1 : ℕ) : ℤ) =
        ((1 : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_one]
      exact h₁
    exact Nat.cast_injective h₂
  pos p := by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    cases a with
    | none =>
      refine ⟨⟨(none, b), fun h => hp ?_⟩, fun h => ?_⟩
      · have hb : b = none := congrArg Prod.snd h
        rw [hb]
      · have h₁ : g.jc ((none, b) : Option K.B × Option M.B) (none, b) = 1 := ite_eq_left rfl
        exact one_ne_zero (h₁.symm.trans h)
    | some a =>
      obtain ⟨c, hc⟩ := g.pos a
      refine ⟨⟨(some c, b), fun h => Option.some_ne_none c (congrArg Prod.fst h)⟩, fun h => hc ?_⟩
      have h₁ : g.jc ((some a, b) : Option K.B × Option M.B) (some c, b) = g.c a c :=
        ite_eq_left rfl
      exact h₁.symm.trans h

theorem o_trans (h : ChMap L N) (a : Option K.B) (c : Option N.B) :
    (g.trans h).o a c = ∑ b, g.o a b * h.o b c := by
  have z₁ (e : L.B) : g.o none (some e) = 0 := rfl
  have z₂ (e : K.B) : g.o (some e) none = 0 := rfl
  have z₃ (e : L.B) : h.o (some e) none = 0 := rfl
  rw [Fintype.sum_option]
  cases a with
  | none =>
    rw [Finset.sum_eq_zero fun e _ => by rw [z₁, zero_mul], add_zero]
    cases c with
    | none => rfl
    | some c => rfl
  | some a =>
    rw [z₂, zero_mul, zero_add]
    cases c with
    | none => exact (Finset.sum_eq_zero fun e _ => by rw [z₃, mul_zero]).symm
    | some c => rfl

/-- Joining is compatible with composition. -/
theorem join_trans (h : ChMap L N) (M : DirCx) :
    (g.trans h).join M = (g.join M).trans (h.join M) := by
  refine ChMap.ext (funext fun p => funext fun r => ?_)
  have h₁ : ∑ q : Option L.B × Option M.B, (g.jc p.1 q : ℤ) * (h.jc q r.1 : ℤ) =
      ((g.trans h).jc p.1 r.1 : ℕ) := by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      ((sum_fst (fun x => (g.o p.1.1 x : ℤ)) p.1.2 fun q => (h.jc q r.1 : ℤ)).trans ?_)
    · rw [g.jc_cast p.1 q]
    · by_cases h₂ : p.1.2 = r.1.2
      · simp only [jc_cast, ite_eq_left h₂, o_trans, Nat.cast_sum, Nat.cast_mul]
      · simp only [jc_cast, ite_eq_right h₂, mul_zero, Finset.sum_const_zero]
  have h₂ := sum_ne (fun q => (g.jc p.1 q : ℤ) * (h.jc q r.1 : ℤ))
    (by simp only [g.jc_empty_right p.2, Nat.cast_zero, zero_mul])
  have h₃ : (((g.trans h).jc p.1 r.1 : ℕ) : ℤ) =
      ((∑ q : {q : Option L.B × Option M.B // q ≠ (none, none)}, g.jc p.1 q.1 * h.jc q.1 r.1 : ℕ) :
        ℤ) := by
    rw [Nat.cast_sum, ← h₁, ← h₂]
    exact Finset.sum_congr rfl fun q _ => (Nat.cast_mul _ _).symm
  exact Nat.cast_injective h₃

end ChMap

/-! ## Chain maps before and after an inclusion -/

namespace Incl

theorem toCh_trans_c (i : Incl K L) (h : ChMap L M) (a : K.B) (c : M.B) :
    (i.toCh.trans h).c a c = h.c (i.toFun a) c := by
  have h₁ : ∑ b, (if i.toFun a = b then 1 else 0) * h.c b c = h.c (i.toFun a) c := by
    rw [Finset.sum_eq_single (i.toFun a)]
    · rw [ite_eq_left rfl, one_mul]
    · exact fun b _ hb => by rw [ite_eq_right fun h' => hb h'.symm, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  exact h₁

theorem trans_toCh_c (h : ChMap K L) (i : Incl L M) (a : K.B) (b : L.B) :
    (h.trans i.toCh).c a (i.toFun b) = h.c a b := by
  have h₁ : ∑ b', h.c a b' * (if i.toFun b' = i.toFun b then 1 else 0) = h.c a b := by
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left rfl, mul_one]
    · exact fun b' _ hb => by rw [ite_eq_right fun h' => hb (i.inj h'), mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  exact h₁

theorem trans_toCh_out (h : ChMap K L) (i : Incl L M) (a : K.B) {c : M.B}
    (hc : c ∉ Set.range i.toFun) : (h.trans i.toCh).c a c = 0 := by
  have h₁ : ∑ b', h.c a b' * (if i.toFun b' = c then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun b' _ => by rw [ite_eq_right fun h' => hc ⟨b', h'⟩, mul_zero]
  exact h₁

end Incl

theorem joinInl_ch (g : ChMap K L) (M : DirCx) :
    (joinInl K M).toCh.trans (g.join M) = g.trans (joinInl L M).toCh := by
  refine ChMap.ext (funext fun a => funext fun r => ?_)
  rw [Incl.toCh_trans_c]
  by_cases hr : r ∈ Set.range (joinInl L M).toFun
  · obtain ⟨b, rfl⟩ := hr
    rw [Incl.trans_toCh_c]
    have h₁ : g.jc ((some a, none) : Option K.B × Option M.B) (some b, none) = g.c a b :=
      ite_eq_left rfl
    exact h₁
  · rw [Incl.trans_toCh_out _ _ _ hr]
    refine Classical.byContradiction fun h => ?_
    obtain ⟨h₁, h₂⟩ := g.jc_ne h
    obtain ⟨⟨c, b⟩, hr'⟩ := r
    cases c with
    | none => exact h₂ rfl
    | some c => exact hr ⟨c, Subtype.ext (Prod.ext rfl h₁)⟩

theorem joinInr_ch (g : ChMap K L) (M : DirCx) :
    (joinInr K M).toCh.trans (g.join M) = (joinInr L M).toCh := by
  refine ChMap.ext (funext fun b => funext fun r => ?_)
  rw [Incl.toCh_trans_c]
  change g.jc ((none, some b) : Option K.B × Option M.B) r.1 =
    if (joinInr L M).toFun b = r then 1 else 0
  by_cases h : (joinInr L M).toFun b = r
  · rw [ite_eq_left h, ← h]
    exact ite_eq_left rfl
  · rw [ite_eq_right h]
    refine Classical.byContradiction fun h' => ?_
    obtain ⟨h₁, h₂⟩ := g.jc_ne h'
    obtain ⟨⟨c, b'⟩, hr'⟩ := r
    cases c with
    | none => exact h (Subtype.ext (Prod.ext rfl h₁))
    | some c => exact h₂ rfl

theorem joinRight_ch (g : ChMap K L) (i : Incl M N) :
    (i.joinRight K).toCh.trans (g.join N) = (g.join M).trans (i.joinRight L).toCh := by
  refine ChMap.ext (funext fun p => funext fun r => ?_)
  rw [Incl.toCh_trans_c]
  by_cases hr : r ∈ Set.range (i.joinRight L).toFun
  · obtain ⟨q, rfl⟩ := hr
    rw [Incl.trans_toCh_c]
    change (if i.o p.1.2 = i.o q.1.2 then g.o p.1.1 q.1.1 else 0) =
      if p.1.2 = q.1.2 then g.o p.1.1 q.1.1 else 0
    exact if_congr i.o_inj.eq_iff rfl rfl
  · rw [Incl.trans_toCh_out _ _ _ hr]
    refine Classical.byContradiction fun h => ?_
    obtain ⟨h₁, h₂⟩ := g.jc_ne h
    obtain ⟨⟨c, d⟩, hr'⟩ := r
    have hd : i.o p.1.2 = d := h₁
    refine hr ⟨⟨(c, p.1.2), fun h' => hr' ?_⟩, Subtype.ext (Prod.ext rfl hd)⟩
    have h₃ : c = none := congrArg Prod.fst h'
    have h₄ : p.1.2 = none := congrArg Prod.snd h'
    rw [← hd, h₃, h₄]
    rfl

theorem join_refl_ch (K M : DirCx) : (Incl.refl K).toCh.join M = (Incl.refl (K.join M)).toCh := by
  refine ChMap.ext (funext fun p => funext fun q => ?_)
  change (Incl.refl K).toCh.jc p.1 q.1 = if p = q then 1 else 0
  have h₀ (a : Option K.B) : (Incl.refl K).toCh.o a a = 1 := by
    cases a with
    | none => rfl
    | some a => exact ite_eq_left rfl
  by_cases h : p = q
  · rw [ite_eq_left h, ← h]
    exact (ite_eq_left rfl).trans (h₀ p.1.1)
  · rw [ite_eq_right h]
    refine Classical.byContradiction fun h' => ?_
    obtain ⟨h₁, h₂⟩ := (Incl.refl K).toCh.jc_ne h'
    have h₃ : p.1.1 = q.1.1 := by
      revert h₂
      cases p.1.1 with
      | none =>
        cases q.1.1 with
        | none => exact fun _ => rfl
        | some b => exact fun h₂ => absurd rfl h₂
      | some a =>
        cases q.1.1 with
        | none => exact fun h₂ => absurd rfl h₂
        | some b =>
          exact fun h₂ => congrArg some (Classical.byContradiction fun hab => h₂ (ite_eq_right hab))
    exact h (Subtype.ext (Prod.ext h₃ h₁))

/-! ## Joining a functor with an identity -/

/-- The functor `g ⋆ id`. -/
def joinMap {hK : K.Good} {hL : L.Good} (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) :
    (K.join M).nu (join_good hK hM) ⟶ (L.join M).nu (join_good hL hM) :=
  ((ofHom g).join M).functor (join_good hK hM) (join_good hL hM)

section JoinMap

variable {hK : K.Good} {hL : L.Good}

theorem joinMap_id (hK : K.Good) (hM : M.Good) :
    joinMap (𝟙 (K.nu hK)) hM = 𝟙 ((K.join M).nu (join_good hK hM)) := by
  have h : ofHom (𝟙 (K.nu hK)) = (Incl.refl K).toCh := by
    rw [← Incl.functor_refl hK]
    exact ofHom_functor _
  rw [joinMap, h, join_refl_ch]
  exact Incl.functor_refl _

theorem joinMap_comp {hN : N.Good} (g : K.nu hK ⟶ L.nu hL) (h : L.nu hL ⟶ N.nu hN)
    (hM : M.Good) : joinMap (g ≫ h) hM = joinMap g hM ≫ joinMap h hM := by
  have h₁ : ofHom (g ≫ h) = (ofHom g).trans (ofHom h) := by
    have h₂ : g ≫ h = ((ofHom g).trans (ofHom h)).functor hK hN := by
      rw [ChMap.functor_trans _ _ hK hL hN, functor_ofHom, functor_ofHom]
    rw [h₂]
    exact ofHom_functor _
  rw [joinMap, h₁, ChMap.join_trans]
  exact ChMap.functor_trans _ _ _ _ _

/-- On the first part `g ⋆ id` is `g`. -/
theorem joinInl_joinMap (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) :
    (joinInl K M).functor hK (join_good hK hM) ≫ joinMap g hM =
      g ≫ (joinInl L M).functor hL (join_good hL hM) := by
  have h₁ := ChMap.functor_trans (joinInl K M).toCh ((ofHom g).join M) hK (join_good hK hM)
    (join_good hL hM)
  have h₂ := ChMap.functor_trans (ofHom g) (joinInl L M).toCh hK hL (join_good hL hM)
  rw [functor_ofHom] at h₂
  rw [joinInl_ch] at h₁
  exact h₁.symm.trans h₂

/-- On the second part `g ⋆ id` is the identity. -/
theorem joinInr_joinMap (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) :
    (joinInr K M).functor hM (join_good hK hM) ≫ joinMap g hM =
      (joinInr L M).functor hM (join_good hL hM) := by
  have h₁ := ChMap.functor_trans (joinInr K M).toCh ((ofHom g).join M) hM (join_good hK hM)
    (join_good hL hM)
  rw [joinInr_ch] at h₁
  exact h₁.symm

/-- `g ⋆ id` is natural in the second part. -/
theorem joinRight_joinMap (i : Incl M N) (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) (hN : N.Good) :
    (i.joinRight K).functor (join_good hK hM) (join_good hK hN) ≫ joinMap g hN =
      joinMap g hM ≫ (i.joinRight L).functor (join_good hL hM) (join_good hL hN) := by
  have h₁ := ChMap.functor_trans (i.joinRight K).toCh ((ofHom g).join N) (join_good hK hM)
    (join_good hK hN) (join_good hL hN)
  have h₂ := ChMap.functor_trans ((ofHom g).join M) (i.joinRight L).toCh (join_good hK hM)
    (join_good hL hM) (join_good hL hN)
  rw [joinRight_ch] at h₁
  exact h₁.symm.trans h₂

/-- The top part of the image of the atom of `c ⋆ m` is the top part of the image of the atom of
`c`, joined with `m`. -/
theorem joinMap_atom (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) (p : (K.join M).B) (r : (L.join M).B)
    (h : (L.join M).dim r = (K.join M).dim p) (e : Bool) :
    (val (joinMap g hM) (atom (join_good hK hM) p)).x e r = (ofHom g).jc p.1 r.1 := by
  have h₁ : mat (joinMap g hM) p r = (ofHom g).jc p.1 r.1 :=
    congrFun (congrFun (congrArg ChMap.c (ofHom_functor (hK := join_good hK hM)
      (hL := join_good hL hM) ((ofHom g).join M))) p) r
  rw [mat, ite_eq_left h] at h₁
  cases e
  · exact (Cell.flat _ (hasDim_iff.1 (val_hasDim (joinMap g hM) p)).1 h).symm.trans h₁
  · exact h₁

/-- The coefficient of `c' ⋆ m` in the image of the atom of `c ⋆ m` is the coefficient of `c'` in
the image of the atom of `c`, if `c'` has the dimension of `c`. -/
theorem joinMap_pair (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) (c : K.B) (m : M.B) (c' : L.B)
    (h : L.dim c' = K.dim c) (e : Bool) :
    ((joinMap g hM).toFun (atom (join_good hK hM) (joinPair c m)) : (L.join M).Cell).x e
      (joinPair c' m) = (g.toFun (atom hK c) : L.Cell).x e c' := by
  have hd : (L.join M).dim (joinPair c' m) = (K.join M).dim (joinPair c m) := by
    change L.dim c' + 1 + (M.dim m + 1) - 1 = K.dim c + 1 + (M.dim m + 1) - 1
    rw [h]
  have h₁ : (ofHom g).jc ((some c, some m) : Option K.B × Option M.B) (some c', some m) =
      mat g c c' := ite_eq_left rfl
  refine (joinMap_atom g hM _ _ hd e).trans (h₁.trans ?_)
  rw [mat, ite_eq_left h]
  cases e
  · exact Cell.flat _ (hasDim_iff.1 (val_hasDim g c)).1 h
  · rfl

/-- All other coefficients in the dimension of `c ⋆ m` are 0. -/
theorem joinMap_pair_zero (g : K.nu hK ⟶ L.nu hL) (hM : M.Good) (c : K.B) (m : M.B)
    (r : (L.join M).B) (hr : (L.join M).dim r = (K.join M).dim (joinPair c m))
    (h : ∀ c', L.dim c' = K.dim c → r ≠ joinPair c' m) (e : Bool) :
    ((joinMap g hM).toFun (atom (join_good hK hM) (joinPair c m)) : (L.join M).Cell).x e r = 0 := by
  refine (joinMap_atom g hM _ _ hr e).trans (Classical.byContradiction fun h₀ => ?_)
  obtain ⟨h₁, h₂⟩ := (ofHom g).jc_ne h₀
  obtain ⟨⟨a, b⟩, hr'⟩ := r
  have hb : some m = b := h₁
  cases a with
  | none => exact h₂ rfl
  | some c' => exact h c' ((ofHom g).dim_eq c c' h₂) (Subtype.ext (Prod.ext rfl hb.symm))

end JoinMap

end DirCx

end HenryConjecture641.Lib

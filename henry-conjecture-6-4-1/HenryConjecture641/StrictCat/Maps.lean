/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.CatMathlib
public import HenryConjecture641.StrictCat.Nu

/-!
# Chain maps give functors

R. Steiner, *Omega-categories and chain complexes*, arXiv:math/0403237, Definition 2.8: `ν` is a
functor. Here for the maps that we need: a chain map that sends each basis element to a non-empty
sum of basis elements of the same dimension (`DirCx.ChMap`). It gives a functor that keeps the
dimension of every arrow. The inclusion of a subcomplex (`DirCx.Incl`) is the special case in which
each basis element goes to one basis element; then atoms go to atoms.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

/-! ## Chain maps -/

/-- A chain map that keeps dimensions. `c a b` says how often `b` occurs in the image of `a`. -/
@[ext] structure ChMap (K L : DirCx) where
  c : K.B → L.B → ℕ
  dim_eq : ∀ a b, c a b ≠ 0 → L.dim b = K.dim a
  comm : ∀ a b, ∑ e, (c a e : ℤ) * L.d e b = ∑ e, K.d a e * (c e b : ℤ)
  aug : ∀ a, K.dim a = 0 → ∑ b, c a b = 1
  pos : ∀ a, ∃ b, c a b ≠ 0

namespace ChMap

variable {K L M : DirCx} (g : ChMap K L)

theorem c_zero {a : K.B} {b : L.B} (h : L.dim b ≠ K.dim a) : g.c a b = 0 :=
  Classical.byContradiction fun h' => h (g.dim_eq a b h')

/-- The image of a double sequence. -/
def pushX (x : Bool → K.B → ℕ) (e : Bool) (b : L.B) : ℕ := ∑ a, x e a * g.c a b

theorem pushX_congr {x y : Bool → K.B → ℕ} {e e' : Bool} {b : L.B}
    (h : ∀ a, K.dim a = L.dim b → x e a = y e' a) : g.pushX x e b = g.pushX y e' b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : K.dim a = L.dim b
  · rw [h a ha]
  · rw [g.c_zero fun h' => ha h'.symm, mul_zero, mul_zero]

theorem pushX_zero {x : Bool → K.B → ℕ} {e : Bool} {b : L.B}
    (h : ∀ a, K.dim a = L.dim b → x e a = 0) : g.pushX x e b = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : K.dim a = L.dim b
  · rw [h a ha, zero_mul]
  · rw [g.c_zero fun h' => ha h'.symm, mul_zero]

theorem pushX_aug (x : K.Cell) (e : Bool) : ∑ b with L.dim b = 0, g.pushX x.x e b = 1 := by
  refine Eq.trans ?_ (x.aug e)
  rw [Finset.sum_filter, Finset.sum_filter]
  have h₁ (b : L.B) : (if L.dim b = 0 then g.pushX x.x e b else 0) =
      ∑ a, (if K.dim a = 0 then x.x e a else 0) * g.c a b := by
    by_cases hb : L.dim b = 0
    · rw [ite_eq_left hb]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : K.dim a = 0
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha, g.c_zero (by omega), mul_zero, mul_zero]
    · rw [ite_eq_right hb]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases ha : K.dim a = 0
      · rw [g.c_zero (by omega), mul_zero]
      · rw [ite_eq_right ha, zero_mul]
  refine (Finset.sum_congr rfl fun b _ => h₁ b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  by_cases ha : K.dim a = 0
  · rw [ite_eq_left ha, g.aug a ha, mul_one]
  · rw [ite_eq_right ha, zero_mul]

theorem pushX_bdry (x : K.Cell) (e : Bool) (b : L.B) :
    ∑ c, (g.pushX x.x e c : ℤ) * L.d c b =
      (g.pushX x.x true b : ℤ) - g.pushX x.x false b := by
  have h₁ : ∑ c, (g.pushX x.x e c : ℤ) * L.d c b =
      ∑ a, (x.x e a : ℤ) * ∑ c, (g.c a c : ℤ) * L.d c b := by
    simp only [pushX, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  have h₂ (e' : K.B) : ∑ a, (x.x e a : ℤ) * (K.d a e' * (g.c e' b : ℤ)) =
      ((x.x true e' : ℤ) - x.x false e') * g.c e' b := by
    rw [← x.bdry e e', Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  rw [h₁]
  simp only [g.comm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun e' _ => h₂ e').trans ?_
  simp only [sub_mul, Finset.sum_sub_distrib, pushX, Nat.cast_sum, Nat.cast_mul]

/-- The image of an arrow. -/
def push (x : K.Cell) : L.Cell where
  x := g.pushX x.x
  aug := g.pushX_aug x
  bdry := g.pushX_bdry x

theorem push_x (x : K.Cell) (e : Bool) (b : L.B) :
    (g.push x).x e b = ∑ a, x.x e a * g.c a b :=
  rfl

theorem push_cut (s : Bool) (k : ℕ) (x : K.Cell) : g.push (x.cut s k) = (g.push x).cut s k := by
  refine cell_eq fun e b => ?_
  rcases Nat.lt_trichotomy (L.dim b) k with hb | hb | hb
  · exact (g.pushX_congr fun a ha => Cell.cut_lt x e (by omega)).trans
      (Cell.cut_lt (g.push x) e hb).symm
  · exact (g.pushX_congr fun a ha => Cell.cut_eq x e (by omega)).trans
      (Cell.cut_eq (g.push x) e hb).symm
  · exact (g.pushX_zero fun a ha => Cell.cut_gt x e (by omega)).trans
      (Cell.cut_gt (g.push x) e hb).symm

theorem push_comp (k : ℕ) (x y : K.Cell) (h : x.cut true k = y.cut false k) :
    ∃ h', g.push (x.comp k y h) = (g.push x).comp k (g.push y) h' := by
  have h' : (g.push x).cut true k = (g.push y).cut false k := by
    rw [← push_cut, h, push_cut]
  refine ⟨h', cell_eq fun e b => ?_⟩
  rcases Nat.lt_trichotomy (L.dim b) k with hb | hb | hb
  · exact (g.pushX_congr fun a ha => Cell.comp_lt h e (by omega)).trans
      (Cell.comp_lt h' e hb).symm
  · cases e
    · exact (g.pushX_congr fun a ha => Cell.comp_false h (by omega)).trans
        (Cell.comp_false h' hb).symm
    · exact (g.pushX_congr fun a ha => Cell.comp_true h (by omega)).trans
        (Cell.comp_true h' hb).symm
  · refine Eq.trans ?_ (Cell.comp_gt h' e hb).symm
    refine (g.pushX_congr (y := fun e a => x.x e a + y.x e a) (e' := e)
      fun a ha => Cell.comp_gt h e (by omega)).trans ?_
    simp only [pushX, push_x, add_mul, Finset.sum_add_distrib]

theorem push_hasDim {n : ℕ} {x : K.Cell} (h : K.cat.HasDim n x) : L.cat.HasDim n (g.push x) := by
  obtain ⟨h₀, a, ha, hx⟩ := hasDim_iff.1 h
  obtain ⟨b, hb⟩ := g.pos a
  have hd := g.dim_eq a b hb
  refine hasDim_iff.2 ⟨fun e b' hb' => g.pushX_zero fun a' ha' => h₀ e a' (by omega), b,
    by omega, fun hz => ?_⟩
  have hz₁ : ∑ a', x.x false a' * g.c a' b = 0 := hz
  exact Nat.mul_ne_zero hx hb (Finset.sum_eq_zero_iff.1 hz₁ a (Finset.mem_univ a))

/-- The functor of a chain map. -/
def functor (hK : K.Good) (hL : L.Good) : K.nu hK ⟶ L.nu hL :=
  (⟨g.push, g.push_cut false, g.push_cut true, g.push_comp, fun _ _ h => g.push_hasDim h⟩ :
    NUCat.Hom (K.nu hK) (L.nu hL))

theorem functor_apply (hK : K.Good) (hL : L.Good) (x : K.Cell) :
    (g.functor hK hL).toFun x = g.push x :=
  rfl

/-- First `g`, then `h`. -/
def trans (h : ChMap L M) : ChMap K M where
  c a c := ∑ b, g.c a b * h.c b c
  dim_eq a c hac := by
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hac
    rw [h.dim_eq b c (right_ne_zero_of_mul hb), g.dim_eq a b (left_ne_zero_of_mul hb)]
  comm a c := by
    have h₁ : ∑ e, ((∑ b, g.c a b * h.c b e : ℕ) : ℤ) * M.d e c =
        ∑ b, (g.c a b : ℤ) * ∑ e, (h.c b e : ℤ) * M.d e c := by
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    have h₂ : ∑ e, K.d a e * ((∑ b, g.c e b * h.c b c : ℕ) : ℤ) =
        ∑ b, (∑ e, K.d a e * (g.c e b : ℤ)) * (h.c b c : ℤ) := by
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    simp only [h.comm, ← g.comm, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  aug a ha := by
    change ∑ c, ∑ b, g.c a b * h.c b c = 1
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (g.aug a ha)
    rw [← Finset.mul_sum]
    by_cases hb : g.c a b = 0
    · rw [hb, zero_mul]
    · rw [h.aug b ((g.dim_eq a b hb).trans ha), mul_one]
  pos a := by
    obtain ⟨b, hb⟩ := g.pos a
    obtain ⟨c, hc⟩ := h.pos b
    refine ⟨c, fun hz => ?_⟩
    have hz₁ : ∑ b', g.c a b' * h.c b' c = 0 := hz
    exact Nat.mul_ne_zero hb hc (Finset.sum_eq_zero_iff.1 hz₁ b (Finset.mem_univ b))

theorem push_trans (h : ChMap L M) (x : K.Cell) : (g.trans h).push x = h.push (g.push x) := by
  refine cell_eq fun e c => ?_
  have h₁ : ∑ a, x.x e a * ∑ b, g.c a b * h.c b c = ∑ b, (∑ a, x.x e a * g.c a b) * h.c b c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  exact h₁

theorem functor_trans (h : ChMap L M) (hK : K.Good) (hL : L.Good) (hM : M.Good) :
    (g.trans h).functor hK hM = g.functor hK hL ≫ h.functor hL hM :=
  NUCat.hom_ext fun x => g.push_trans h x

end ChMap

/-! ## Inclusions -/

/-- `K` is a part of `L`, closed under boundaries. -/
structure Incl (K L : DirCx) where
  toFun : K.B → L.B
  inj : Function.Injective toFun
  dim_eq : ∀ a, L.dim (toFun a) = K.dim a
  bd_eq : ∀ e a a', L.bd e (toFun a) (toFun a') = K.bd e a a'
  closed : ∀ e a c, L.bd e (toFun a) c ≠ 0 → c ∈ Set.range toFun

namespace Incl

variable {K L M : DirCx}

theorem ext' {i j : Incl K L} (h : ∀ a, i.toFun a = j.toFun a) : i = j := by
  obtain ⟨f, _, _, _, _⟩ := i
  obtain ⟨g, _, _, _, _⟩ := j
  obtain rfl : f = g := funext h
  rfl

/-- The identity. -/
def refl (K : DirCx) : Incl K K where
  toFun a := a
  inj _ _ h := h
  dim_eq _ := rfl
  bd_eq _ _ _ := rfl
  closed _ _ b _ := ⟨b, rfl⟩

/-- First `i`, then `j`. -/
def trans (i : Incl K L) (j : Incl L M) : Incl K M where
  toFun a := j.toFun (i.toFun a)
  inj _ _ h := i.inj (j.inj h)
  dim_eq a := (j.dim_eq _).trans (i.dim_eq a)
  bd_eq e a a' := (j.bd_eq e _ _).trans (i.bd_eq e a a')
  closed e a c h := by
    obtain ⟨b, rfl⟩ := j.closed e _ c h
    rw [j.bd_eq] at h
    obtain ⟨a', rfl⟩ := i.closed e a b h
    exact ⟨a', rfl⟩

variable (i : Incl K L)

theorem d_eq (a a' : K.B) : L.d (i.toFun a) (i.toFun a') = K.d a a' := by
  rw [DirCx.d, DirCx.d, i.bd_eq, i.bd_eq]

theorem d_out (a : K.B) {b : L.B} (hb : b ∉ Set.range i.toFun) : L.d (i.toFun a) b = 0 := by
  have h (e : Bool) : L.bd e (i.toFun a) b = 0 :=
    Classical.byContradiction fun h => hb (i.closed e a b h)
  rw [DirCx.d, h, h, Nat.cast_zero, sub_zero]

/-- An inclusion is a chain map. -/
def toCh : ChMap K L where
  c a b := if i.toFun a = b then 1 else 0
  dim_eq a b h := by
    have hab : i.toFun a = b := Classical.byContradiction fun h' => h (ite_eq_right h')
    rw [← hab, i.dim_eq]
  comm a b := by
    have h₁ : ∑ e, ((if i.toFun a = e then 1 else 0 : ℕ) : ℤ) * L.d e b = L.d (i.toFun a) b := by
      rw [Finset.sum_eq_single (i.toFun a)]
      · rw [ite_eq_left rfl, Nat.cast_one, one_mul]
      · intro e _ he
        rw [ite_eq_right fun h => he h.symm, Nat.cast_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine h₁.trans ?_
    by_cases hb : b ∈ Set.range i.toFun
    · obtain ⟨a', rfl⟩ := hb
      rw [i.d_eq, Finset.sum_eq_single a']
      · rw [ite_eq_left rfl, Nat.cast_one, mul_one]
      · intro e _ he
        rw [ite_eq_right fun h => he (i.inj h), Nat.cast_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [i.d_out a hb]
      refine (Finset.sum_eq_zero fun e _ => ?_).symm
      rw [ite_eq_right fun h => hb ⟨e, h⟩, Nat.cast_zero, mul_zero]
  aug a _ := by
    rw [Finset.sum_eq_single (i.toFun a)]
    · exact ite_eq_left rfl
    · exact fun e _ he => ite_eq_right fun h => he h.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  pos a := by
    refine ⟨i.toFun a, ?_⟩
    rw [ite_eq_left rfl]
    exact one_ne_zero

/-- An arrow of `νK`, seen in `νL`. -/
def push (x : K.Cell) : L.Cell := i.toCh.push x

theorem push_f (x : K.Cell) (e : Bool) (a : K.B) : (i.push x).x e (i.toFun a) = x.x e a := by
  have h : ∑ a', x.x e a' * (if i.toFun a' = i.toFun a then 1 else 0) = x.x e a := by
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, mul_one]
    · intro a' _ ha'
      rw [ite_eq_right fun h => ha' (i.inj h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact h

theorem push_out (x : K.Cell) (e : Bool) {b : L.B} (hb : b ∉ Set.range i.toFun) :
    (i.push x).x e b = 0 := by
  have h : ∑ a', x.x e a' * (if i.toFun a' = b then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [ite_eq_right fun h => hb ⟨a', h⟩, mul_zero]
  exact h

theorem push_isAtom {x : K.Cell} {a : K.B} (h : IsAtom x a) : IsAtom (i.push x) (i.toFun a) where
  above e b hb := by
    by_cases hb' : b ∈ Set.range i.toFun
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f]
      exact h.above e a' (by rwa [i.dim_eq, i.dim_eq] at hb)
    · exact i.push_out x e hb'
  top e b hb := by
    by_cases hb' : b ∈ Set.range i.toFun
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f, h.top e a' (by rwa [i.dim_eq, i.dim_eq] at hb)]
      by_cases haa : a' = a
      · rw [ite_eq_left haa, ite_eq_left (show i.toFun a' = i.toFun a by rw [haa])]
      · rw [ite_eq_right haa,
          ite_eq_right (show ¬ i.toFun a' = i.toFun a from fun h' => haa (i.inj h'))]
    · rw [i.push_out x e hb', ite_eq_right (show ¬ b = i.toFun a from fun h' => hb' ⟨a, h'.symm⟩)]
  disj b hb := by
    by_cases hb' : b ∈ Set.range i.toFun
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f, push_f]
      exact h.disj a' (by rwa [i.dim_eq, i.dim_eq] at hb)
    · exact Or.inl (i.push_out x false hb')

/-- The functor of an inclusion. -/
def functor (hK : K.Good) (hL : L.Good) : K.nu hK ⟶ L.nu hL := i.toCh.functor hK hL

theorem functor_apply (hK : K.Good) (hL : L.Good) (x : K.Cell) :
    (i.functor hK hL).toFun x = i.push x :=
  rfl

/-- Atoms go to atoms. -/
theorem functor_atom (hK : K.Good) (hL : L.Good) (b : K.B) :
    (i.functor hK hL).toFun (atom hK b) = atom hL (i.toFun b) :=
  (i.push_isAtom (isAtom_atom hK b)).eq_atom hL

theorem push_refl (x : K.Cell) : (refl K).push x = x :=
  cell_eq fun e b => (refl K).push_f x e b

theorem toCh_trans (j : Incl L M) : (i.trans j).toCh = i.toCh.trans j.toCh := by
  refine ChMap.ext (funext fun a => funext fun c => ?_)
  have h : (if j.toFun (i.toFun a) = c then 1 else 0) =
      ∑ b, (if i.toFun a = b then 1 else 0) * (if j.toFun b = c then 1 else 0) := by
    rw [Finset.sum_eq_single (i.toFun a)]
    · rw [ite_eq_left rfl, one_mul]
    · intro b _ hb
      rw [ite_eq_right fun h => hb h.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact h

theorem functor_refl (hK : K.Good) : (refl K).functor hK hK = 𝟙 (K.nu hK) :=
  NUCat.hom_ext fun x => push_refl x

theorem functor_trans (j : Incl L M) (hK : K.Good) (hL : L.Good) (hM : M.Good) :
    (i.trans j).functor hK hM = i.functor hK hL ≫ j.functor hL hM := by
  unfold functor
  rw [toCh_trans, ChMap.functor_trans _ _ hK hL hM]

end Incl

end DirCx

end HenryConjecture641.Lib

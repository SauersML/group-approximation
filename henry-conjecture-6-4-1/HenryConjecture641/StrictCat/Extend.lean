/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Acyclic
public import HenryConjecture641.StrictCat.Join
public import HenryConjecture641.StrictCat.Simplex

/-!
# Extending a cocycle over a join

Let `K` be good and acyclic modulo 2, and let `T` be a basis element of `M` that lies in no boundary
(for example the whole simplex). The elements `c ⋆ T` and `T` of `K ⋆ M` form, up to a shift, the
complex of `K` together with its empty face. That one has no cohomology, so every cocycle modulo 2
that is given on the other elements of `K ⋆ M` extends to all of `K ⋆ M`.

* `DirCx.Acyclic.extend`: the extension, in all dimensions at once.
* `DirCx.Acyclic.extend_dim`: the same for cocycles of one degree.
* `DirCx.simplexOn_top`: the whole simplex lies in no boundary.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {K M : DirCx}

/-! ## The boundary of a join modulo 2 -/

theorem add_self_two (a : ZMod 2) : a + a = 0 :=
  (congrArg (a + ·) (ZMod.neg_eq_self_mod_two a).symm).trans (add_neg_cancel a)

theorem eq_of_add_two {a b : ZMod 2} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two b)

theorem cast_sg (a : Option K.B) : ((K.sg a : ℤ) : ZMod 2) = 1 := by
  rw [sg]
  cases K.fl a
  · exact Int.cast_one
  · change ((-1 : ℤ) : ZMod 2) = 1
    rw [Int.cast_neg, Int.cast_one]
    exact ZMod.neg_eq_self_mod_two 1

theorem jd_two (p r : Option K.B × Option M.B) : ((K.jd M p r : ℤ) : ZMod 2) =
    (if p.2 = r.2 then ((K.od p.1 r.1 : ℤ) : ZMod 2) else 0) +
      (if p.1 = r.1 then ((M.od p.2 r.2 : ℤ) : ZMod 2) else 0) := by
  rw [jd_eq, Int.cast_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : p.2 = r.2
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]
  · by_cases h : p.1 = r.1
    · rw [ite_eq_left h, ite_eq_left h, Int.cast_mul, cast_sg, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

theorem jd_sum (p : Option K.B × Option M.B) (z : Option K.B × Option M.B → ZMod 2) :
    ∑ q, ((K.jd M p q : ℤ) : ZMod 2) * z q =
      ∑ a, ((K.od p.1 a : ℤ) : ZMod 2) * z (a, p.2) +
        ∑ b, ((M.od p.2 b : ℤ) : ZMod 2) * z (p.1, b) := by
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
    (tsum_left (fun a => ((K.od p.1 a : ℤ) : ZMod 2)) (fun b => ((M.od p.2 b : ℤ) : ZMod 2))
      p.1 p.2 z)
  rw [jd_two p q]

theorem od_od_two (c a : Option K.B) :
    ∑ b, ((K.od c b : ℤ) : ZMod 2) * ((K.od b a : ℤ) : ZMod 2) = 0 := by
  have h : ((∑ b, K.od c b * K.od b a : ℤ) : ZMod 2) = 0 := by rw [od_od, Int.cast_zero]
  rw [Int.cast_sum] at h
  exact (Finset.sum_congr rfl fun b _ => (Int.cast_mul _ _).symm).trans h

theorem od_top {T : M.B} (hT : ∀ e b, M.bd e b T = 0) (b : Option M.B) :
    M.od b (some T) = 0 := by
  cases b with
  | none => exact od_none _
  | some b =>
    change (M.bd true b T : ℤ) - M.bd false b T = 0
    rw [hT, hT, sub_self]

/-- A good complex that is not empty has an element of dimension 0. -/
theorem Good.exists_point (hK : K.Good) (h : Nonempty K.B) : ∃ b, K.dim b = 0 := by
  obtain ⟨b₀⟩ := h
  have key (n : ℕ) : ∀ b, K.dim b = n → ∃ a, K.dim a = 0 := by
    induction n with
    | zero => exact fun b hb => ⟨b, hb⟩
    | succ n ih =>
      intro b hb
      obtain ⟨a, ha⟩ := hK.pos true b (by omega)
      have h := K.bd_dim _ _ _ ha
      exact ih a (by omega)
  exact key _ b₀ rfl

/-! ## The equation for the new values -/

/-- The boundary of `a ⋆ T` consists of `∂a ⋆ T` and `a ⋆ ∂T`. The values on `a ⋆ ∂T` are given, and
because `K` is acyclic there are values `y` on the elements `a ⋆ T` that cancel them. -/
theorem exists_values (hK : K.Good) (hA : K.Acyclic) {T : M.B} (hT : ∀ e b, M.bd e b T = 0)
    (z : Option K.B × Option M.B → ZMod 2)
    (hz : ∀ p : Option K.B × Option M.B, p.2 ≠ some T →
      ∑ q, ((K.jd M p q : ℤ) : ZMod 2) * z q = 0) :
    ∃ y : Option K.B → ZMod 2, ∀ a, ∑ a', ((K.od a a' : ℤ) : ZMod 2) * y a' =
      ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) * z (a, b) := by
  obtain ⟨f, hfd⟩ : ∃ f : Option K.B → ZMod 2,
      ∀ a, f a = ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) * z (a, b) := ⟨_, fun _ => rfl⟩
  have hf (c : Option K.B) : ∑ a, ((K.od c a : ℤ) : ZMod 2) * f a = 0 := by
    have h₁ : ∑ a, ((K.od c a : ℤ) : ZMod 2) * f a = ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) *
        ∑ a, ((K.od c a : ℤ) : ZMod 2) * z (a, b) := by
      simp only [hfd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    have h₂ (b : Option M.B) : ((M.od (some T) b : ℤ) : ZMod 2) *
        ∑ a, ((K.od c a : ℤ) : ZMod 2) * z (a, b) = ((M.od (some T) b : ℤ) : ZMod 2) *
          ∑ b', ((M.od b b' : ℤ) : ZMod 2) * z (c, b') := by
      by_cases hb : b = some T
      · rw [hb, od_top hT (some T), Int.cast_zero, zero_mul, zero_mul]
      · have h₃ : ∑ a, ((K.od c a : ℤ) : ZMod 2) * z (a, b) +
            ∑ b', ((M.od b b' : ℤ) : ZMod 2) * z (c, b') = 0 :=
          (jd_sum (c, b) z).symm.trans (hz (c, b) hb)
        rw [eq_of_add_two h₃]
    have h₄ : ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) *
        ∑ b', ((M.od b b' : ℤ) : ZMod 2) * z (c, b') =
          ∑ b', (∑ b, ((M.od (some T) b : ℤ) : ZMod 2) * ((M.od b b' : ℤ) : ZMod 2)) *
            z (c, b') := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    refine h₁.trans ((Finset.sum_congr rfl fun b _ => h₂ b).trans (h₄.trans ?_))
    exact Finset.sum_eq_zero fun b' _ => by rw [od_od_two, zero_mul]
  obtain ⟨c₀, hc₀⟩ := hK.exists_point hA.1
  have hf₀ : f none = 0 := by
    have h := hf (some c₀)
    have z₀ (a : K.B) : K.od (some c₀) (some a) = 0 :=
      od_eq_zero (show K.dim a + 1 + 1 ≠ K.dim c₀ + 1 by omega)
    have z₁ : ∑ a, ((K.od (some c₀) (some a) : ℤ) : ZMod 2) * f (some a) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [z₀, Int.cast_zero, zero_mul]
    rw [Fintype.sum_option, od_some_none, ite_eq_left hc₀, Int.cast_one, one_mul, z₁, add_zero] at h
    exact h
  have hc (c : K.B) : ∑ a, ((K.d c a : ℤ) : ZMod 2) * f (some a) = 0 := by
    have h := hf (some c)
    rw [Fintype.sum_option, hf₀, mul_zero, zero_add] at h
    exact h
  obtain ⟨w, t, hw⟩ := hA.2 (fun a => f (some a)) hc
  refine ⟨fun a => a.elim t w, fun a => ?_⟩
  rw [← hfd]
  cases a with
  | none =>
    rw [hf₀]
    exact Finset.sum_eq_zero fun a' _ => by rw [od_none, Int.cast_zero, zero_mul]
  | some b =>
    have h₁ : ((K.od (some b) none : ℤ) : ZMod 2) * t = if K.dim b = 0 then t else 0 := by
      rw [od_some_none]
      by_cases hb : K.dim b = 0
      · rw [ite_eq_left hb, ite_eq_left hb, Int.cast_one, one_mul]
      · rw [ite_eq_right hb, ite_eq_right hb, Int.cast_zero, zero_mul]
    refine Eq.trans ((Fintype.sum_option _).trans ((add_comm _ _).trans ?_)) (hw b).symm
    exact congrArg₂ (· + ·) rfl h₁

/-! ## The extension -/

/-- A function on the join, with the value 0 at the empty face. -/
def ez (x : (K.join M).B → ZMod 2) (q : Option K.B × Option M.B) : ZMod 2 :=
  if h : q ≠ (none, none) then x ⟨q, h⟩ else 0

theorem ez_val (x : (K.join M).B → ZMod 2) (r : (K.join M).B) : ez x r.1 = x r := dite_eq_left r.2

theorem ez_empty (x : (K.join M).B → ZMod 2) : ez x (none, none) = 0 := dite_eq_right fun h => h rfl

theorem sum_ez (x : (K.join M).B → ZMod 2) (p : (K.join M).B) :
    ∑ r, (((K.join M).d p r : ℤ) : ZMod 2) * x r =
      ∑ q, ((K.jd M p.1 q : ℤ) : ZMod 2) * ez x q := by
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
    (sum_ne (fun q => ((K.jd M p.1 q : ℤ) : ZMod 2) * ez x q)
      (by simp only [ez_empty, mul_zero]))
  exact congrArg (fun v => ((K.jd M p.1 r.1 : ℤ) : ZMod 2) * v) (ez_val x r).symm

/-- A cocycle modulo 2 on the elements of `K ⋆ M` other than `T` and `c ⋆ T` extends to `K ⋆ M`, if
`K` is good and acyclic and `T` lies in no boundary. -/
theorem Acyclic.extend (hA : K.Acyclic) (hK : K.Good) {T : M.B} (hT : ∀ e b, M.bd e b T = 0)
    (x : (K.join M).B → ZMod 2)
    (hx : ∀ p : (K.join M).B, p.1.2 ≠ some T →
      ∑ r, (((K.join M).d p r : ℤ) : ZMod 2) * x r = 0) :
    ∃ x' : (K.join M).B → ZMod 2, (∀ r : (K.join M).B, r.1.2 ≠ some T → x' r = x r) ∧
      ∀ p, ∑ r, (((K.join M).d p r : ℤ) : ZMod 2) * x' r = 0 := by
  have hz (p : Option K.B × Option M.B) (hp : p.2 ≠ some T) :
      ∑ q, ((K.jd M p q : ℤ) : ZMod 2) * ez x q = 0 := by
    by_cases h : p = (none, none)
    · rw [h]
      exact Finset.sum_eq_zero fun q _ => by rw [jd_empty_left, Int.cast_zero, zero_mul]
    · exact (sum_ez x ⟨p, h⟩).symm.trans (hx ⟨p, h⟩ hp)
  obtain ⟨y, hy⟩ := exists_values hK hA hT (ez x) hz
  refine ⟨fun r => if r.1.2 = some T then y r.1.1 else x r, fun r hr => ite_eq_right hr,
    fun p => ?_⟩
  have h₀ : ((K.jd M p.1 (none, none) : ℤ) : ZMod 2) *
      (if (none : Option M.B) = some T then y none else ez x (none, none)) = 0 := by
    rw [ite_eq_right (Option.some_ne_none T).symm, ez_empty, mul_zero]
  have h₁ (r : (K.join M).B) : (if r.1.2 = some T then y r.1.1 else x r) =
      if r.1.2 = some T then y r.1.1 else ez x r.1 := by
    rw [ez_val]
  have h₂ : ∑ r : (K.join M).B, (((K.join M).d p r : ℤ) : ZMod 2) *
      (if r.1.2 = some T then y r.1.1 else x r) =
        ∑ a, ((K.od p.1.1 a : ℤ) : ZMod 2) * (if p.1.2 = some T then y a else ez x (a, p.1.2)) +
          ∑ b, ((M.od p.1.2 b : ℤ) : ZMod 2) *
            (if b = some T then y p.1.1 else ez x (p.1.1, b)) :=
    (Finset.sum_congr rfl fun r _ =>
      congrArg (fun v => (((K.join M).d p r : ℤ) : ZMod 2) * v) (h₁ r)).trans
        ((sum_ne (fun q => ((K.jd M p.1 q : ℤ) : ZMod 2) *
          (if q.2 = some T then y q.1 else ez x q)) h₀).trans
            (jd_sum p.1 fun q => if q.2 = some T then y q.1 else ez x q))
  refine h₂.trans ?_
  by_cases hp : p.1.2 = some T
  · have s₁ : ∑ a, ((K.od p.1.1 a : ℤ) : ZMod 2) *
        (if p.1.2 = some T then y a else ez x (a, p.1.2)) =
          ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) * ez x (p.1.1, b) := by
      simp only [ite_eq_left hp]
      exact hy p.1.1
    have s₂ : ∑ b, ((M.od p.1.2 b : ℤ) : ZMod 2) *
        (if b = some T then y p.1.1 else ez x (p.1.1, b)) =
          ∑ b, ((M.od (some T) b : ℤ) : ZMod 2) * ez x (p.1.1, b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hp]
      by_cases hb : b = some T
      · rw [hb, od_top hT (some T), Int.cast_zero, zero_mul, zero_mul]
      · rw [ite_eq_right hb]
    rw [s₁, s₂]
    exact add_self_two _
  · refine Eq.trans ?_ ((jd_sum p.1 (ez x)).symm.trans (hz p.1 hp))
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
      (Finset.sum_congr rfl fun b _ => ?_)
    · rw [ite_eq_right hp]
    · by_cases hb : b = some T
      · rw [hb, od_top hT p.1.2, Int.cast_zero, zero_mul, zero_mul]
      · rw [ite_eq_right hb]

/-- The part of one degree of a cocycle is a cocycle. -/
theorem cocycle_part {x : K.B → ZMod 2} (hx : ∀ p, ∑ r, ((K.d p r : ℤ) : ZMod 2) * x r = 0)
    (n : ℕ) (p : K.B) :
    ∑ r, ((K.d p r : ℤ) : ZMod 2) * (if K.dim r = n then x r else 0) = 0 := by
  by_cases h : n + 1 = K.dim p
  · refine (Finset.sum_congr rfl fun r _ => ?_).trans (hx p)
    by_cases hr : K.dim r = n
    · rw [ite_eq_left hr]
    · rw [d_eq_zero (by omega), Int.cast_zero, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : K.dim r = n
    · rw [d_eq_zero (by omega), Int.cast_zero, zero_mul]
    · rw [ite_eq_right hr, mul_zero]

/-- The extension for a cocycle of degree `n`. -/
theorem Acyclic.extend_dim (hA : K.Acyclic) (hK : K.Good) {T : M.B}
    (hT : ∀ e b, M.bd e b T = 0) (n : ℕ) (x : (K.join M).B → ZMod 2)
    (hn : ∀ r : (K.join M).B, r.1.2 ≠ some T → (K.join M).dim r ≠ n → x r = 0)
    (hx : ∀ p : (K.join M).B, p.1.2 ≠ some T →
      ∑ r, (((K.join M).d p r : ℤ) : ZMod 2) * x r = 0) :
    ∃ x' : (K.join M).B → ZMod 2, (∀ r : (K.join M).B, r.1.2 ≠ some T → x' r = x r) ∧
      (∀ r, (K.join M).dim r ≠ n → x' r = 0) ∧
        ∀ p, ∑ r, (((K.join M).d p r : ℤ) : ZMod 2) * x' r = 0 := by
  obtain ⟨x', h₁, h₂⟩ := hA.extend hK hT x hx
  refine ⟨fun r => if (K.join M).dim r = n then x' r else 0, fun r hr => ?_,
    fun r hr => ite_eq_right hr, cocycle_part h₂ n⟩
  by_cases h : (K.join M).dim r = n
  · exact (ite_eq_left h).trans (h₁ r hr)
  · exact (ite_eq_right h).trans (hn r hr h).symm

/-- The whole simplex lies in no boundary. -/
theorem simplexOn_top {V : Type} [Fintype V] [LinearOrder V] [Nonempty V] (e : Bool)
    (b : (simplexOn V).B) :
    (simplexOn V).bd e b ⟨Finset.univ, Finset.univ_nonempty⟩ = 0 := by
  refine Classical.byContradiction fun h => ?_
  have h₁ : (Finset.univ : Finset V).card + 1 = b.1.card := Simplex.fbd_card h
  have h₂ := Finset.card_le_card (Finset.subset_univ b.1)
  omega

end DirCx

end HenryConjecture641.Lib

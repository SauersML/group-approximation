import GroupApproximation.PropertyT.FinitelyGeneratedRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basis

/-!
# A finitely generated ring of characteristic two that contains two shifts of itself

For a finite word `w` in two letters let `Lev (|w| + 1)` be the ring of `3 × 3` matrices over
`Lev |w|`, starting from the field with two elements; all these rings are finite.  Inside the
product of the rings `Lev (|w| + 1)` over all words we take the subring `selfRing` that is generated
by eight elements: the matrix units of the first row and of the first column, the same at every
word, and two elements `code true`, `code false`.  The value of `code i` at the word `i w` is a
matrix which stores the values of all eight generators at the word `w` in eight of its nine places;
at all other words it is zero.

The shift `shift i` puts the value at `w` into the upper left corner at the word `i w`, and zero at
the words that do not start with `i`.  It is additive and multiplicative (it does not preserve `1`).
The point of the file is that both shifts map the finitely generated ring `selfRing` into itself
(`shift_mem`), because every generator can be read off from `code i` with two matrix units
(`shift_gen`).
-/

namespace GroupApproximation
namespace FreeExtension

open scoped BigOperators

noncomputable section

/-! ### Finite rings and matrices over them -/

/-- A finite nonzero ring in which `2 = 0`. -/
structure FinRing where
  /-- the underlying type -/
  carrier : Type
  [ring : Ring carrier]
  [finite : Finite carrier]
  [nontriv : Nontrivial carrier]
  two : (2 : carrier) = 0

attribute [instance] FinRing.ring FinRing.finite FinRing.nontriv

theorem matrix_two {A : Type} [Ring A] (h : (2 : A) = 0) :
    (2 : Matrix (Fin 3) (Fin 3) A) = 0 := by
  have h1 : (1 : A) + 1 = 0 := by rw [one_add_one_eq_two, h]
  rw [← one_add_one_eq_two]
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs
  · exact h1
  · exact add_zero 0

/-- The ring of `3 × 3` matrices. -/
def FinRing.step (S : FinRing) : FinRing where
  carrier := Matrix (Fin 3) (Fin 3) S.carrier
  ring := Matrix.instRing
  finite := inferInstance
  nontriv := inferInstance
  two := matrix_two S.two

namespace FinRing

variable (S : FinRing)

/-- The matrix with the entry `a` at the place `(p, q)` and zeros elsewhere. -/
def unit (p q : Fin 3) : S.carrier →+ S.step.carrier :=
  Matrix.singleAddMonoidHom p q

theorem unit_mul_same (p q r : Fin 3) (a b : S.carrier) :
    S.unit p q a * S.unit q r b = S.unit p r (a * b) :=
  Matrix.single_mul_single_same (c := a) p q r b

theorem unit_mul_ne (p r : Fin 3) {q q' : Fin 3} (h : q ≠ q') (a b : S.carrier) :
    S.unit p q a * S.unit q' r b = 0 :=
  Matrix.single_mul_single_of_ne (c := a) p q q' h b

theorem sum_unit : ∑ p, S.unit p p 1 = 1 :=
  Matrix.sum_single_one

theorem unit_injective (p q : Fin 3) : Function.Injective (S.unit p q) := by
  intro a b h
  have h1 : Matrix.single p q a p q = Matrix.single p q b p q := congrFun (congrFun h p) q
  rwa [Matrix.single_apply_same, Matrix.single_apply_same] at h1

end FinRing

/-- The tower of finite rings, from the field with two elements upwards. -/
def tower : ℕ → FinRing
  | 0 =>
    { carrier := ZMod 2
      ring := inferInstance
      finite := inferInstance
      nontriv := inferInstance
      two := CharTwo.two_eq_zero }
  | n + 1 => (tower n).step

/-- The ring of level `n`. -/
abbrev Lev (n : ℕ) : Type := (tower n).carrier

/-- The matrix of level `n + 1` with one entry of level `n`. -/
def unit (n : ℕ) (p q : Fin 3) : Lev n →+ Lev (n + 1) := (tower n).unit p q

theorem unit_mul_same (n : ℕ) (p q r : Fin 3) (a b : Lev n) :
    unit n p q a * unit n q r b = unit n p r (a * b) :=
  (tower n).unit_mul_same p q r a b

/-- The inclusion of a ring of the tower as the upper left corner of the next one. -/
def corner (n : ℕ) : Lev n →ₙ+* Lev (n + 1) where
  toFun := unit n 0 0
  map_mul' a b := (unit_mul_same n 0 0 0 a b).symm
  map_zero' := map_zero (unit n 0 0)
  map_add' := map_add (unit n 0 0)

theorem corner_injective (n : ℕ) : Function.Injective (corner n) :=
  (tower n).unit_injective 0 0

/-! ### Families over the words, and the two shifts -/

/-- Families of matrices, one for each word. -/
abbrev Fam : Type := ∀ w : List Bool, Lev (w.length + 1)

/-- The function behind `shift`. -/
def shiftFun (i : Bool) (r : Fam) : Fam
  | [] => 0
  | j :: w => if j = i then unit (w.length + 1) 0 0 (r w) else 0

theorem shiftFun_same (i : Bool) (r : Fam) (w : List Bool) :
    shiftFun i r (i :: w) = unit (w.length + 1) 0 0 (r w) :=
  if_pos rfl

theorem shiftFun_ne {i j : Bool} (h : j ≠ i) (r : Fam) (w : List Bool) :
    shiftFun i r (j :: w) = 0 :=
  if_neg h

/-- The shift by a letter: it moves the value at `w` to the word `i w`, into the corner. -/
def shift (i : Bool) : Fam →ₙ+* Fam where
  toFun := shiftFun i
  map_mul' r r' := by
    funext w
    cases w with
    | nil => exact (mul_zero (0 : Lev 1)).symm
    | cons j w =>
      by_cases h : j = i
      · subst h
        exact (shiftFun_same j (r * r') w).trans
          ((unit_mul_same (w.length + 1) 0 0 0 (r w) (r' w)).symm.trans
            (congrArg₂ (fun a b : Lev (w.length + 1 + 1) ↦ a * b)
              (shiftFun_same j r w).symm (shiftFun_same j r' w).symm))
      · exact (shiftFun_ne h (r * r') w).trans
          ((mul_zero (0 : Lev (w.length + 1 + 1))).symm.trans
            (congrArg₂ (fun a b : Lev (w.length + 1 + 1) ↦ a * b)
              (shiftFun_ne h r w).symm (shiftFun_ne h r' w).symm))
  map_zero' := by
    funext w
    cases w with
    | nil => rfl
    | cons j w =>
      by_cases h : j = i
      · subst h
        exact (shiftFun_same j 0 w).trans (map_zero (unit (w.length + 1) 0 0))
      · exact shiftFun_ne h 0 w
  map_add' r r' := by
    funext w
    cases w with
    | nil => exact (add_zero (0 : Lev 1)).symm
    | cons j w =>
      by_cases h : j = i
      · subst h
        exact (shiftFun_same j (r + r') w).trans
          ((map_add (unit (w.length + 1) 0 0) (r w) (r' w)).trans
            (congrArg₂ (fun a b : Lev (w.length + 1 + 1) ↦ a + b)
              (shiftFun_same j r w).symm (shiftFun_same j r' w).symm))
      · exact (shiftFun_ne h (r + r') w).trans
          ((add_zero (0 : Lev (w.length + 1 + 1))).symm.trans
            (congrArg₂ (fun a b : Lev (w.length + 1 + 1) ↦ a + b)
              (shiftFun_ne h r w).symm (shiftFun_ne h r' w).symm))

/-! ### The eight generators -/

/-- The names of the generators: three for the first row, three for the first column, two codes. -/
abbrev Gen : Type := Fin 3 ⊕ Fin 3 ⊕ Bool

/-- The generator `p` of the first row. -/
abbrev row (p : Fin 3) : Gen := Sum.inl p

/-- The generator `q` of the first column. -/
abbrev col (q : Fin 3) : Gen := Sum.inr (Sum.inl q)

/-- The generator that stores the others behind the letter `i`. -/
abbrev code (i : Bool) : Gen := Sum.inr (Sum.inr i)

/-- The place in a `3 × 3` matrix at which a generator is stored. -/
def place : Gen → Fin 3 × Fin 3 :=
  Sum.elim (fun p ↦ (p, 0)) (Sum.elim (fun q ↦ (q, 1)) fun i ↦ (cond i 1 0, 2))

theorem place_injective : Function.Injective place := by
  decide

/-- Eight elements of a ring, stored in one matrix. -/
def FinRing.store (S : FinRing) (f : Gen → S.carrier) : S.step.carrier :=
  ∑ g, S.unit (place g).1 (place g).2 (f g)

/-- Reading one of the stored elements. -/
theorem FinRing.read (S : FinRing) (f : Gen → S.carrier) (g : Gen) :
    S.unit 0 (place g).1 1 * S.store f * S.unit (place g).2 0 1 = S.unit 0 0 (f g) := by
  rw [FinRing.store, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single g]
  · rw [S.unit_mul_same, S.unit_mul_same, one_mul, mul_one]
  · intro g' _ hg'
    by_cases h1 : (place g).1 = (place g').1
    · have h2 : (place g').2 ≠ (place g).2 := fun h ↦ hg' (place_injective (Prod.ext h1.symm h))
      rw [mul_assoc, S.unit_mul_ne _ _ h2, mul_zero]
    · rw [S.unit_mul_ne _ _ h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ g) h

/-- The values of the eight generators at the words. -/
def gen : ∀ w : List Bool, Gen → Lev (w.length + 1)
  | [] => Sum.elim (fun p ↦ unit 0 0 p 1) (Sum.elim (fun q ↦ unit 0 q 0 1) fun _ ↦ 0)
  | j :: w => Sum.elim (fun p ↦ unit (w.length + 1) 0 p 1)
      (Sum.elim (fun q ↦ unit (w.length + 1) q 0 1)
        fun i ↦ if j = i then (tower (w.length + 1)).store (gen w) else 0)

theorem gen_row (w : List Bool) (p : Fin 3) : gen w (row p) = unit w.length 0 p 1 := by
  cases w <;> rfl

theorem gen_col (w : List Bool) (q : Fin 3) : gen w (col q) = unit w.length q 0 1 := by
  cases w <;> rfl

theorem gen_code_same (i : Bool) (w : List Bool) :
    gen (i :: w) (code i) = (tower (w.length + 1)).store (gen w) :=
  if_pos rfl

theorem gen_code_ne {i j : Bool} (h : j ≠ i) (w : List Bool) : gen (j :: w) (code i) = 0 :=
  if_neg h

/-- The eight generators as families over the words. -/
def genFam (g : Gen) : Fam := fun w ↦ gen w g

/-- The shift of a generator is read off from the code. -/
theorem shift_gen (i : Bool) (g : Gen) :
    shift i (genFam g) =
      genFam (row (place g).1) * genFam (code i) * genFam (col (place g).2) := by
  funext w
  cases w with
  | nil =>
    show (0 : Lev 1) = gen [] (row (place g).1) * 0 * gen [] (col (place g).2)
    rw [mul_zero, zero_mul]
  | cons j w =>
    by_cases h : j = i
    · subst h
      exact (shiftFun_same j (genFam g) w).trans
        (((tower (w.length + 1)).read (gen w) g).symm.trans
          (congrArg (fun t : Lev (w.length + 1 + 1) ↦
            unit (w.length + 1) 0 (place g).1 1 * t * unit (w.length + 1) (place g).2 0 1)
            (gen_code_same j w)).symm)
    · refine (shiftFun_ne h (genFam g) w).trans (Eq.symm ?_)
      have h0 : ∀ a b : Lev (w.length + 1 + 1), a * 0 * b = 0 := fun a b ↦ by
        rw [mul_zero, zero_mul]
      exact (congrArg (fun t : Lev (w.length + 1 + 1) ↦
        unit (w.length + 1) 0 (place g).1 1 * t * unit (w.length + 1) (place g).2 0 1)
        (gen_code_ne h w)).trans (h0 _ _)

/-- The unit of the product is a sum of products of generators. -/
theorem one_eq : (1 : Fam) = ∑ q, genFam (col q) * genFam (row q) := by
  funext w
  rw [Finset.sum_apply]
  refine ((tower w.length).sum_unit).symm.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
  show unit w.length q q 1 = gen w (col q) * gen w (row q)
  rw [gen_col, gen_row, unit_mul_same, mul_one]

/-! ### The ring -/

/-- The ring generated by the eight families. -/
def selfRing : Subring Fam := Subring.closure (Set.range genFam)

theorem genFam_mem (g : Gen) : genFam g ∈ selfRing :=
  Subring.subset_closure ⟨g, rfl⟩

theorem shift_gen_mem (i : Bool) (g : Gen) : shift i (genFam g) ∈ selfRing := by
  rw [shift_gen]
  exact mul_mem (mul_mem (genFam_mem _) (genFam_mem _)) (genFam_mem _)

/-- Both shifts map the ring into itself. -/
theorem shift_mem (i : Bool) {r : Fam} (hr : r ∈ selfRing) : shift i r ∈ selfRing := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact shift_gen_mem i g
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | one =>
    have h : shift i 1 = ∑ q, shift i (genFam (col q)) * shift i (genFam (row q)) := by
      rw [one_eq, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ map_mul _ _ _
    rw [h]
    exact sum_mem fun q _ ↦ mul_mem (shift_gen_mem i _) (shift_gen_mem i _)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The shift as a map of the ring into itself. -/
def alpha (i : Bool) : selfRing →ₙ+* selfRing where
  toFun r := ⟨shift i r, shift_mem i r.2⟩
  map_mul' r r' := Subtype.ext (map_mul (shift i) (r : Fam) r')
  map_zero' := Subtype.ext (map_zero (shift i))
  map_add' r r' := Subtype.ext (map_add (shift i) (r : Fam) r')

/-- The value at a word. -/
def ev (w : List Bool) : selfRing →ₙ+* Lev (w.length + 1) where
  toFun r := (r : Fam) w
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_one (w : List Bool) : ev w 1 = 1 := rfl

theorem ev_alpha_same (i : Bool) (w : List Bool) (r : selfRing) :
    ev (i :: w) (alpha i r) = corner (w.length + 1) (ev w r) :=
  shiftFun_same i r w

theorem ev_alpha_ne {i j : Bool} (h : j ≠ i) (w : List Bool) (r : selfRing) :
    ev (j :: w) (alpha i r) = 0 :=
  shiftFun_ne h r w

theorem ev_alpha_nil (i : Bool) (r : selfRing) : ev [] (alpha i r) = 0 := rfl

/-- The ring is finitely generated. -/
theorem selfRing_isFinitelyGeneratedRing : IsFinitelyGeneratedRing selfRing := by
  classical
  refine ⟨Finset.univ.image fun g ↦ (⟨genFam g, genFam_mem g⟩ : selfRing), ?_⟩
  rw [eq_top_iff]
  rintro ⟨r, hr⟩ -
  induction hr using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem selfRing_one_ne_zero : (1 : selfRing) ≠ 0 := by
  intro h
  have h1 : (1 : Lev 1) = 0 := congrArg (ev []) h
  exact one_ne_zero h1

/-- The ring has characteristic two. -/
instance selfRing_charP : CharP selfRing 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero selfRing_one_ne_zero ?_
  rw [← one_add_one_eq_two]
  refine Subtype.ext (funext fun w ↦ ?_)
  show (1 : Lev (w.length + 1)) + 1 = 0
  rw [one_add_one_eq_two]
  exact (tower (w.length + 1)).two

end

end FreeExtension
end GroupApproximation

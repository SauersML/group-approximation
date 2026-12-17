import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

/-!
# Higman's group with four generators

`Higman = ⟨x₀, x₁, x₂, x₃ | x_{i+1}⁻¹ x_i x_{i+1} = x_i²⟩`, with `i` modulo 4.

* `Higman.perfect`: the group is perfect.
* `Higman.normalClosure_gen_zero`: it is the normal closure of `x₀`.
* `Higman.gen_zero_zpow`: `x₀` has infinite order. So the group is not trivial.

This is the group `P` in Section 8 of `research/aspherical-degree-one-self-map-with-kernel-proof.md`. That it is
acyclic is not proved here.

The first two are short computations. For the third the group is mapped to an amalgam of amalgams (Higman's
argument). Let `B` be a group with elements `x`, `y` such that `x y = y x²` and no power of `x` is a power of
`y`, except the trivial ones. Then

* `Lower = B *_ℤ B`, where `y` of the first copy is `x` of the second. It contains `a = x`, `b = y = x'`,
  `c = y'`, and `a`, `c` generate a free group, because no power of them lies in the amalgamated `⟨b⟩`;
* `Upper = Lower *_F Lower`, where `F` is free on two letters and the second copy is glued with `a` and `c`
  exchanged. There the four relations hold, and `B` embeds.

For `B` we take permutations of `ℚ × ℤ`.
-/

noncomputable section

namespace AsphericalRow

open Monoid
open scoped commutatorElement

/-! ## Free products inside amalgams -/

/-- Let `Z i → G i` be maps such that only `1` is sent into the amalgamated subgroup `H`. Then the free product
of the `Z i` embeds in the amalgam of the `G i` over `H`. -/
theorem coprod_to_pushout_injective {ι : Type*} {Z : ι → Type*} {G : ι → Type*} {H : Type*}
    [∀ i, Group (Z i)] [∀ i, Group (G i)] [Group H] (φ : ∀ i, H →* G i)
    (hφ : ∀ i, Function.Injective (φ i)) (u : ∀ i, Z i →* G i)
    (hu : ∀ i z, u i z ∈ (φ i).range → z = 1) :
    Function.Injective (CoprodI.lift fun i => (PushoutI.of (φ := φ) i).comp (u i)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro h hh
  obtain ⟨w, rfl⟩ : ∃ w : CoprodI.Word Z, w.prod = h :=
    ⟨CoprodI.Word.equiv h, CoprodI.Word.equiv.symm_apply_apply h⟩
  -- the same word, with its letters in the groups `G i`
  let w' : CoprodI.Word G :=
    { toList := w.toList.map fun s => ⟨s.1, u s.1 s.2⟩
      ne_one := by
        intro _ hl h1
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
        have h2 : u s.1 s.2 = 1 := h1
        exact w.ne_one s hs (hu s.1 s.2 (by rw [h2]; exact one_mem _))
      chain_ne := (List.isChain_map _).2 w.chain_ne }
  have hred : PushoutI.Reduced φ w' := by
    intro _ hl hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    exact w.ne_one s hs (hu s.1 s.2 hr)
  have hprod : ∀ l : List (Σ i, Z i),
      PushoutI.ofCoprodI (φ := φ)
          ((l.map fun s => (⟨s.1, u s.1 s.2⟩ : Σ i, G i)).map fun s => CoprodI.of s.2).prod =
        (CoprodI.lift fun i => (PushoutI.of (φ := φ) i).comp (u i))
          (l.map fun s => CoprodI.of s.2).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, PushoutI.ofCoprodI_of, CoprodI.lift_of,
        MonoidHom.comp_apply]
  have h1 : PushoutI.ofCoprodI (φ := φ) w'.prod = 1 := (hprod w.toList).trans hh
  have hw' : w' = CoprodI.Word.empty :=
    hred.eq_empty_of_mem_range hφ (by rw [h1]; exact one_mem _)
  have h2 : w.toList.map (fun s => (⟨s.1, u s.1 s.2⟩ : Σ i, G i)) = [] :=
    congrArg CoprodI.Word.toList hw'
  have hw : w = CoprodI.Word.empty := CoprodI.Word.ext (List.map_eq_nil_iff.1 h2)
  rw [hw, CoprodI.Word.prod_empty]

/-! ## Four elements, each squared by the next -/

section Tower

variable {Z B : Type} [Group Z] [Group B] (x y : Z →* B)

/-- the letter over `false` is `x`, the letter over `true` is `y` -/
def side : Bool → (Z →* B)
  | false => x
  | true => y

/-- the amalgamated subgroup: `y` in the copy `false`, `x` in the copy `true` -/
def glue1 (i : Bool) : Z →* B := side x y (!i)

/-- two copies of `B`; `y` of the first is `x` of the second -/
abbrev Lower : Type := PushoutI (G := fun _ : Bool => B) (glue1 x y)

variable {x y} in
theorem side_range (hxy : ∀ m n, x m = y n → m = 1 ∧ n = 1) (i : Bool) (z : Z)
    (h : side x y i z ∈ (glue1 x y i).range) : z = 1 := by
  obtain ⟨n, hn⟩ := h
  cases i with
  | false => exact (hxy z n hn.symm).1
  | true => exact (hxy n z hn).2

variable {x y} in
theorem glue1_injective (hxy : ∀ m n, x m = y n → m = 1 ∧ n = 1) (i : Bool) :
    Function.Injective (glue1 x y i) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  refine side_range hxy (!i) z ?_
  have h : side x y (!i) z = 1 := hz
  rw [h]
  exact one_mem _

/-- a letter of the free product of two copies of `Z` -/
def letter (i : Bool) (z : Z) : CoprodI (fun _ : Bool => Z) :=
  CoprodI.of (M := fun _ : Bool => Z) (i := i) z

/-- the free product of two copies of `Z`, on `x` of the first copy of `B` and `y` of the second -/
def pair : CoprodI (fun _ : Bool => Z) →* Lower x y :=
  CoprodI.lift fun i => (PushoutI.of (G := fun _ : Bool => B) (φ := glue1 x y) i).comp (side x y i)

theorem pair_letter (i : Bool) (z : Z) :
    pair x y (letter i z) = PushoutI.of (G := fun _ : Bool => B) (φ := glue1 x y) i (side x y i z) := by
  unfold pair letter
  exact CoprodI.lift_of _ _

variable {x y} in
theorem pair_injective (hxy : ∀ m n, x m = y n → m = 1 ∧ n = 1) : Function.Injective (pair x y) :=
  coprod_to_pushout_injective (Z := fun _ : Bool => Z) (G := fun _ : Bool => B) (glue1 x y)
    (glue1_injective hxy) (side x y) (side_range hxy)

/-- the exchange of the two copies of `Z` -/
def swap : CoprodI (fun _ : Bool => Z) →* CoprodI (fun _ : Bool => Z) :=
  CoprodI.lift fun i => CoprodI.of (M := fun _ : Bool => Z) (i := !i)

theorem swap_letter (i : Bool) (z : Z) : swap (letter i z) = letter (!i) z := by
  unfold swap letter
  exact CoprodI.lift_of _ _

theorem swap_swap (h : CoprodI (fun _ : Bool => Z)) : swap (swap h) = h := by
  have e : (swap (Z := Z)).comp swap = MonoidHom.id _ := by
    refine CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun z => ?_
    show swap (swap (letter i z)) = letter i z
    rw [swap_letter, swap_letter, Bool.not_not]
  exact DFunLike.congr_fun e h

/-- the amalgamated free group: as it is in the copy `false`, exchanged in the copy `true` -/
def glue2 : Bool → (CoprodI (fun _ : Bool => Z) →* Lower x y)
  | false => pair x y
  | true => (pair x y).comp swap

variable {x y} in
theorem glue2_injective (hxy : ∀ m n, x m = y n → m = 1 ∧ n = 1) (i : Bool) :
    Function.Injective (glue2 x y i) := by
  have hs : Function.Injective (swap (Z := Z)) := fun h _ e => by
    rw [← swap_swap h, e, swap_swap]
  cases i with
  | false => exact pair_injective hxy
  | true => exact fun _ _ e => hs (pair_injective hxy e)

/-- two copies of `Lower`, glued along the free group, with its two letters exchanged -/
abbrev Upper : Type := PushoutI (G := fun _ : Bool => Lower x y) (glue2 x y)

variable {x y} in
/-- If `x y = y x²` in `B` and no power of `x` is a power of `y`, except the trivial ones, then `Upper` has four
elements, each squared by the next in cyclic order, and the first of them is the image of `x` under an embedding
of `B`. -/
theorem exists_four (hxy : ∀ m n, x m = y n → m = 1 ∧ n = 1) (g : Z)
    (hrel : x g * y g = y g * (x g * x g)) :
    ∃ (a b c d : Upper x y) (j : B →* Upper x y), Function.Injective j ∧ a = j (x g) ∧
      a * b = b * (a * a) ∧ b * c = c * (b * b) ∧ c * d = d * (c * c) ∧ d * a = a * (d * d) := by
  -- the two copies of `B` in `Lower`, the two copies of `Lower` in `Upper`
  let i₀ : B →* Lower x y := PushoutI.of (G := fun _ : Bool => B) (φ := glue1 x y) false
  let i₁ : B →* Lower x y := PushoutI.of (G := fun _ : Bool => B) (φ := glue1 x y) true
  let j₀ : Lower x y →* Upper x y := PushoutI.of (G := fun _ : Bool => Lower x y) (φ := glue2 x y) false
  let j₁ : Lower x y →* Upper x y := PushoutI.of (G := fun _ : Bool => Lower x y) (φ := glue2 x y) true
  -- what is glued in `Lower`
  have hb : i₀ (y g) = i₁ (x g) := by
    have h₀ : i₀ (y g) = PushoutI.base (G := fun _ : Bool => B) (glue1 x y) g :=
      PushoutI.of_apply_eq_base (G := fun _ : Bool => B) (glue1 x y) false g
    have h₁ : i₁ (x g) = PushoutI.base (G := fun _ : Bool => B) (glue1 x y) g :=
      PushoutI.of_apply_eq_base (G := fun _ : Bool => B) (glue1 x y) true g
    exact h₀.trans h₁.symm
  -- what is glued in `Upper`
  have glued : ∀ h : CoprodI (fun _ : Bool => Z), j₀ (pair x y h) = j₁ (pair x y (swap h)) := fun h => by
    have h₀ : j₀ (pair x y h) = PushoutI.base (G := fun _ : Bool => Lower x y) (glue2 x y) h :=
      PushoutI.of_apply_eq_base (G := fun _ : Bool => Lower x y) (glue2 x y) false h
    have h₁ : j₁ (pair x y (swap h)) = PushoutI.base (G := fun _ : Bool => Lower x y) (glue2 x y) h :=
      PushoutI.of_apply_eq_base (G := fun _ : Bool => Lower x y) (glue2 x y) true h
    exact h₀.trans h₁.symm
  have p₀ : pair x y (letter false g) = i₀ (x g) := pair_letter x y false g
  have p₁ : pair x y (letter true g) = i₁ (y g) := pair_letter x y true g
  have s₀ : swap (letter false g) = letter true g := swap_letter false g
  have s₁ : swap (letter true g) = letter false g := swap_letter true g
  have ha : j₀ (i₀ (x g)) = j₁ (i₁ (y g)) := by
    have h := glued (letter false g)
    rw [s₀, p₀, p₁] at h
    exact h
  have hc : j₀ (i₁ (y g)) = j₁ (i₀ (x g)) := by
    have h := glued (letter true g)
    rw [s₁, p₀, p₁] at h
    exact h
  -- the relations in `Lower`: `a b = b a²` and `b c = c b²`
  have r₀ : i₀ (x g) * i₀ (y g) = i₀ (y g) * (i₀ (x g) * i₀ (x g)) := by
    rw [← map_mul, hrel, map_mul, map_mul]
  have r₁ : i₀ (y g) * i₁ (y g) = i₁ (y g) * (i₀ (y g) * i₀ (y g)) := by
    rw [hb, ← map_mul, hrel, map_mul, map_mul]
  -- the relations in `Upper`
  have lift₀ : ∀ {p q : Lower x y}, p * q = q * (p * p) → j₀ p * j₀ q = j₀ q * (j₀ p * j₀ p) :=
    fun {p q} h => by rw [← map_mul, h, map_mul, map_mul]
  have lift₁ : ∀ {p q : Lower x y}, p * q = q * (p * p) → j₁ p * j₁ q = j₁ q * (j₁ p * j₁ p) :=
    fun {p q} h => by rw [← map_mul, h, map_mul, map_mul]
  have hcd : j₀ (i₁ (y g)) * j₁ (i₀ (y g)) =
      j₁ (i₀ (y g)) * (j₀ (i₁ (y g)) * j₀ (i₁ (y g))) := by
    rw [hc]
    exact lift₁ r₀
  have hda : j₁ (i₀ (y g)) * j₀ (i₀ (x g)) =
      j₀ (i₀ (x g)) * (j₁ (i₀ (y g)) * j₁ (i₀ (y g))) := by
    rw [ha]
    exact lift₁ r₁
  have hi : Function.Injective i₀ :=
    PushoutI.of_injective (G := fun _ : Bool => B) (φ := glue1 x y) (glue1_injective hxy) false
  have hj : Function.Injective j₀ :=
    PushoutI.of_injective (G := fun _ : Bool => Lower x y) (φ := glue2 x y) (glue2_injective hxy) false
  have hinj : Function.Injective (j₀.comp i₀) := fun _ _ e => hi (hj e)
  exact ⟨j₀ (i₀ (x g)), j₀ (i₀ (y g)), j₀ (i₁ (y g)), j₁ (i₀ (y g)), j₀.comp i₀, hinj, rfl,
    lift₀ r₀, lift₀ r₁, hcd, hda⟩

end Tower

/-! ## The group `B`: permutations of `ℚ × ℤ` -/

theorem mul_zpow_neg_mul_zpow (q : ℚ) (k : ℤ) : q * (2 : ℚ) ^ (-k) * (2 : ℚ) ^ k = q := by
  rw [mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]

theorem mul_zpow_mul_zpow_neg (q : ℚ) (k : ℤ) : q * (2 : ℚ) ^ k * (2 : ℚ) ^ (-k) = q := by
  rw [mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]

/-- `m` acts by `(q, k) ↦ (q + m, k)` -/
def shiftHom : Multiplicative ℤ →* Equiv.Perm (ℚ × ℤ) where
  toFun m :=
    { toFun := fun q => (q.1 + ((Multiplicative.toAdd m : ℤ) : ℚ), q.2)
      invFun := fun q => (q.1 - ((Multiplicative.toAdd m : ℤ) : ℚ), q.2)
      left_inv := fun _ => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun _ => Prod.ext (sub_add_cancel _ _) rfl }
  map_one' := by
    refine Equiv.ext fun q => Prod.ext ?_ rfl
    show q.1 + ((0 : ℤ) : ℚ) = q.1
    rw [Int.cast_zero, add_zero]
  map_mul' m n := by
    refine Equiv.ext fun q => Prod.ext ?_ rfl
    show q.1 + ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℚ) =
      q.1 + ((Multiplicative.toAdd n : ℤ) : ℚ) + ((Multiplicative.toAdd m : ℤ) : ℚ)
    rw [Int.cast_add]
    ring

/-- `n` acts by `(q, k) ↦ (q / 2 ^ n, k + n)` -/
def scaleHom : Multiplicative ℤ →* Equiv.Perm (ℚ × ℤ) where
  toFun n :=
    { toFun := fun q => (q.1 * (2 : ℚ) ^ (-Multiplicative.toAdd n), q.2 + Multiplicative.toAdd n)
      invFun := fun q => (q.1 * (2 : ℚ) ^ (Multiplicative.toAdd n), q.2 - Multiplicative.toAdd n)
      left_inv := fun _ => Prod.ext (mul_zpow_neg_mul_zpow _ _) (add_sub_cancel_right _ _)
      right_inv := fun _ => Prod.ext (mul_zpow_mul_zpow_neg _ _) (sub_add_cancel _ _) }
  map_one' := by
    refine Equiv.ext fun q => Prod.ext ?_ ?_
    · show q.1 * (2 : ℚ) ^ (-(0 : ℤ)) = q.1
      rw [neg_zero, zpow_zero, mul_one]
    · show q.2 + 0 = q.2
      rw [add_zero]
  map_mul' m n := by
    refine Equiv.ext fun q => Prod.ext ?_ ?_
    · show q.1 * (2 : ℚ) ^ (-(Multiplicative.toAdd m + Multiplicative.toAdd n)) =
        q.1 * (2 : ℚ) ^ (-Multiplicative.toAdd n) * (2 : ℚ) ^ (-Multiplicative.toAdd m)
      rw [neg_add_rev, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), mul_assoc]
    · show q.2 + (Multiplicative.toAdd m + Multiplicative.toAdd n) =
        q.2 + Multiplicative.toAdd n + Multiplicative.toAdd m
      ring

/-- no shift is a scaling, except the identity: look at the point `(0, 0)` -/
theorem shift_scale_disjoint (m n : Multiplicative ℤ) (h : shiftHom m = scaleHom n) : m = 1 ∧ n = 1 := by
  have h0 : shiftHom m (0, 0) = scaleHom n (0, 0) := by rw [h]
  have h1 : (0 : ℚ) + ((Multiplicative.toAdd m : ℤ) : ℚ) = 0 * (2 : ℚ) ^ (-Multiplicative.toAdd n) :=
    congrArg Prod.fst h0
  have h2 : (0 : ℤ) = 0 + Multiplicative.toAdd n := congrArg Prod.snd h0
  rw [zero_add, zero_mul, Int.cast_eq_zero] at h1
  rw [zero_add] at h2
  exact ⟨Multiplicative.toAdd.injective (h1.trans toAdd_one.symm),
    Multiplicative.toAdd.injective (h2.symm.trans toAdd_one.symm)⟩

/-- the generator of `ℤ` -/
local notation "one1" => Multiplicative.ofAdd (1 : ℤ)

theorem shift_scale_rel :
    shiftHom one1 * scaleHom one1 = scaleHom one1 * (shiftHom one1 * shiftHom one1) := by
  refine Equiv.ext fun q => Prod.ext ?_ rfl
  show q.1 * (2 : ℚ) ^ (-(1 : ℤ)) + ((1 : ℤ) : ℚ) =
    (q.1 + ((1 : ℤ) : ℚ) + ((1 : ℤ) : ℚ)) * (2 : ℚ) ^ (-(1 : ℤ))
  rw [zpow_neg_one, Int.cast_one]
  ring

/-! ## Higman's group -/

/-- the relators `x_{i+1}⁻¹ x_i x_{i+1} x_i⁻²`, with `i` modulo 4 -/
def higmanRels : Set (FreeGroup (Fin 4)) :=
  Set.range fun i : Fin 4 =>
    (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i * FreeGroup.of i)⁻¹

/-- Higman's group with four generators -/
abbrev Higman : Type := PresentedGroup higmanRels

namespace Higman

/-- the generators -/
def gen (i : Fin 4) : Higman := PresentedGroup.of i

theorem gen_rel (i : Fin 4) : (gen (i + 1))⁻¹ * gen i * gen (i + 1) = gen i * gen i := by
  have h : PresentedGroup.mk higmanRels
      ((FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) *
        (FreeGroup.of i * FreeGroup.of i)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨i, rfl⟩
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.1 h

theorem gen_eq (i : Fin 4) :
    (gen i)⁻¹ * (gen (i + 1))⁻¹ * ((gen i)⁻¹)⁻¹ * gen (i + 1) = gen i := by
  have h : (gen i)⁻¹ * ((gen (i + 1))⁻¹ * gen i * gen (i + 1)) = gen i := by
    rw [gen_rel, inv_mul_cancel_left]
  rw [inv_inv]
  simpa only [mul_assoc] using h

/-- a subgroup that contains the generators is everything -/
theorem eq_top_of_gen {N : Subgroup Higman} (h : ∀ i, gen i ∈ N) : N = ⊤ :=
  eq_top_iff.2 fun z _ => PresentedGroup.generated_by higmanRels N h z

/-- Higman's group is perfect: `x_i = [x_i⁻¹, x_{i+1}⁻¹]`. -/
theorem perfect : _root_.commutator Higman = ⊤ := by
  refine eq_top_of_gen fun i => ?_
  have hm : ⁅(gen i)⁻¹, (gen (i + 1))⁻¹⁆ ∈ _root_.commutator Higman := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [commutatorElement_def, inv_inv (gen (i + 1)), gen_eq] at hm
  exact hm

/-- Higman's group is the normal closure of its first generator. -/
theorem normalClosure_gen_zero : Subgroup.normalClosure {gen 0} = ⊤ := by
  have hN : (Subgroup.normalClosure {gen 0}).Normal := Subgroup.normalClosure_normal
  -- if `x_{i+1}` is killed, then so is `x_i`
  have step : ∀ i, gen (i + 1) ∈ Subgroup.normalClosure {gen 0} →
      gen i ∈ Subgroup.normalClosure {gen 0} := fun i h => by
    have h1 := mul_mem (hN.conj_mem _ (inv_mem h) (gen i)⁻¹) h
    rw [gen_eq] at h1
    exact h1
  have h0 : gen 0 ∈ Subgroup.normalClosure {gen 0} := Subgroup.subset_normalClosure rfl
  have h3 : gen 3 ∈ Subgroup.normalClosure {gen 0} := step 3 h0
  have h2 : gen 2 ∈ Subgroup.normalClosure {gen 0} := step 2 h3
  have h1 : gen 1 ∈ Subgroup.normalClosure {gen 0} := step 1 h2
  exact eq_top_of_gen fun i => match i with
    | 0 => h0
    | 1 => h1
    | 2 => h2
    | 3 => h3

section UniversalProperty

variable {L : Type*} [Group L]

/-- four elements as a family -/
def four (a b c d : L) : Fin 4 → L
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem four_rel {a b c d : L} (hab : a * b = b * (a * a)) (hbc : b * c = c * (b * b))
    (hcd : c * d = d * (c * c)) (hda : d * a = a * (d * d)) :
    ∀ i, four a b c d i * four a b c d (i + 1) =
      four a b c d (i + 1) * (four a b c d i * four a b c d i)
  | 0 => hab
  | 1 => hbc
  | 2 => hcd
  | 3 => hda

theorem rels_hold (f : Fin 4 → L) (hf : ∀ i, f i * f (i + 1) = f (i + 1) * (f i * f i)) :
    ∀ r ∈ higmanRels, FreeGroup.lift f r = 1 := by
  rintro _ ⟨i, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one, mul_assoc, hf i, inv_mul_cancel_left]

/-- the universal property: four elements, each squared by the next, give a map from Higman's group -/
def toHom (f : Fin 4 → L) (hf : ∀ i, f i * f (i + 1) = f (i + 1) * (f i * f i)) : Higman →* L :=
  PresentedGroup.toGroup (rels_hold f hf)

theorem toHom_gen (f : Fin 4 → L) (hf : ∀ i, f i * f (i + 1) = f (i + 1) * (f i * f i)) (i : Fin 4) :
    toHom f hf (gen i) = f i :=
  PresentedGroup.toGroup.of (rels_hold f hf)

end UniversalProperty

/-- The first generator of Higman's group has infinite order. -/
theorem gen_zero_zpow {n : ℤ} (h : gen 0 ^ n = 1) : n = 0 := by
  obtain ⟨a, b, c, d, j, hj, ha, hab, hbc, hcd, hda⟩ :=
    exists_four shift_scale_disjoint one1 shift_scale_rel
  have h1 : a ^ n = 1 := by
    have h2 := congrArg (toHom (four a b c d) (four_rel hab hbc hcd hda)) h
    rw [map_zpow, map_one, toHom_gen] at h2
    exact h2
  rw [ha, ← map_zpow, ← map_zpow] at h1
  have h3 : shiftHom (one1 ^ n) = 1 := hj (h1.trans (map_one j).symm)
  have h4 : one1 ^ n = 1 :=
    (shift_scale_disjoint (one1 ^ n) 1 (h3.trans (map_one scaleHom).symm)).1
  simpa using congrArg Multiplicative.toAdd h4

theorem not_isOfFinOrder_gen_zero : ¬ IsOfFinOrder (gen 0) := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  exact hn (gen_zero_zpow h1)

instance : Nontrivial Higman :=
  ⟨gen 0, 1, fun h => one_ne_zero (α := ℤ) (gen_zero_zpow (by rw [h, one_zpow]))⟩

end Higman

/-- **Higman's group.** There is a finitely presented perfect group that is the normal closure of one element,
and this element has infinite order. (The presentation is the definition of `Higman`: four generators, four
relators.) -/
theorem higman_spec :
    _root_.commutator Higman = ⊤ ∧ Subgroup.normalClosure {Higman.gen 0} = ⊤ ∧
      ¬ IsOfFinOrder (Higman.gen 0) :=
  ⟨Higman.perfect, Higman.normalClosure_gen_zero, Higman.not_isOfFinOrder_gen_zero⟩

end AsphericalRow

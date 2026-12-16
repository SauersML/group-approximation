import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Sofic monoids: the definitions

The definitions of M. Kambites, *A large class of sofic monoids*, arXiv:1401.7248, Section 2.1,
Section 2.2 and Section 3.

* `IsSoficMonoid M`: for every finite `K ⊆ M` and `ε > 0` there are a finite set `X` and a map
  `M × X → X`, written `(m, x) ↦ m · x`, such that
  - `1 · x = x` for all `x`,
  - for `g, h ∈ K` the proportion of `x` with `g · (h · x) = (gh) · x` is at least `1 - ε`, and
  - for `g ≠ h` in `K` the proportion of `x` with `g · x = h · x` is at most `ε`.
* `JRel x y`: Green's relation `J`, that is `M x M = M y M`.
* `orbitStabiliser m`: the pointwise stabiliser of the orbit of `m` under right translation by the
  units.

The set `X` has to be nonempty, since proportions are taken in it.  This is left soficity; a monoid
is right sofic if its opposite monoid is sofic.
-/

namespace GroupApproximation

/-- The proportion of the elements of a finite set `X` that lie in `s`. -/
noncomputable def proportion {X : Type*} (s : Set X) : ℝ :=
  (s.ncard : ℝ) / Nat.card X

/-- A `(K, ε)`-action of a monoid `M` on a finite set `X`. -/
structure IsApproxAction {M : Type*} [Monoid M] (K : Finset M) (ε : ℝ) {X : Type*}
    (act : M → X → X) : Prop where
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g ∈ K, ∀ h ∈ K, 1 - ε ≤ proportion {x | act g (act h x) = act (g * h) x}
  separated : ∀ g ∈ K, ∀ h ∈ K, g ≠ h → proportion {x | act g x = act h x} ≤ ε

/-- **Sofic monoids.**  For every finite `K ⊆ M` and `ε > 0` there is a `(K, ε)`-action of `M` on a
nonempty finite set. -/
def IsSoficMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ (K : Finset M) (ε : ℝ), 0 < ε →
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (act : M → X → X), IsApproxAction K ε act

section Green

variable {M : Type*} [Monoid M]

/-- The two-sided ideal `M x M`. -/
def twoSidedIdeal (x : M) : Set M :=
  {z | ∃ a b : M, a * x * b = z}

/-- Green's relation `J`: two elements are related if they generate the same two-sided ideal. -/
def JRel (x y : M) : Prop :=
  twoSidedIdeal x = twoSidedIdeal y

/-- Units are `J`-related to the identity. -/
theorem JRel.of_isUnit {x : M} (hx : IsUnit x) : JRel x 1 := by
  obtain ⟨u, rfl⟩ := hx
  refine Set.ext fun z => ?_
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * u, b, by rw [mul_one]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * ↑u⁻¹, b, by rw [Units.inv_mul_cancel_right, mul_one]⟩

/-- An element that is `J`-related to the identity divides the identity. -/
theorem JRel.exists_mul_mul_eq_one {x : M} (hx : JRel x 1) : ∃ a b : M, a * x * b = 1 := by
  have h1 : (1 : M) ∈ twoSidedIdeal (1 : M) := ⟨1, 1, by rw [mul_one, mul_one]⟩
  rw [← (hx : twoSidedIdeal x = twoSidedIdeal 1)] at h1
  exact h1

/-- If the `J`-class of the identity is a group under the product of `M`, with identity element `e`,
then this class is the set of units. -/
theorem jRel_one_iff_isUnit_of_group {e : M}
    (h : ∀ x : M, JRel x 1 → e * x = x ∧ ∃ y : M, x * y = e ∧ y * x = e) (m : M) :
    JRel m 1 ↔ IsUnit m := by
  have hrefl : JRel (1 : M) 1 := Eq.refl (twoSidedIdeal (1 : M))
  have he : e = 1 := by
    have h1 := (h 1 hrefl).1
    rwa [mul_one] at h1
  constructor
  · intro hm
    obtain ⟨_, y, hxy, hyx⟩ := h m hm
    rw [he] at hxy hyx
    exact ⟨⟨m, y, hxy, hyx⟩, rfl⟩
  · exact JRel.of_isUnit

/-- The pointwise stabiliser of the orbit of `m` under right translation by the units: the units
`g` with `m h g = m h` for every unit `h`. -/
def orbitStabiliser (m : M) : Subgroup Mˣ where
  carrier := {g | ∀ h : Mˣ, m * h * g = m * h}
  one_mem' := fun h => by rw [Units.val_one, mul_one]
  mul_mem' := fun {a b} ha hb h => by
    have ha' : m * h * a = m * h := ha h
    have hb' : m * h * b = m * h := hb h
    rw [Units.val_mul, ← mul_assoc, ha', hb']
  inv_mem' := fun {a} ha h => by
    have ha' : m * h * a = m * h := ha h
    rw [Units.mul_inv_eq_iff_eq_mul, ha']

theorem mem_orbitStabiliser {m : M} {g : Mˣ} :
    g ∈ orbitStabiliser m ↔ ∀ h : Mˣ, m * h * g = m * h :=
  Iff.rfl

instance orbitStabiliser_normal (m : M) : (orbitStabiliser m).Normal := by
  refine ⟨fun g hg k => mem_orbitStabiliser.mpr fun h => ?_⟩
  have e := mem_orbitStabiliser.mp hg (h * k)
  rw [Units.val_mul, ← mul_assoc] at e
  rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, e, Units.mul_inv_cancel_right]

end Green

end GroupApproximation

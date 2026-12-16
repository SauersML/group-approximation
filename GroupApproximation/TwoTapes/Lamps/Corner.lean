import GroupApproximation.TwoTapes.Lamps.Reflection

/-!
# The cut to the part where the central involution is near `-1`

Let `φ` be an approximate representation of a group with a central element `c` of order two, and let `J` have
as columns an orthonormal basis of the part of the space where `φ c` is near `-1`.  Compress all matrices to
this part and round them to unitaries.  The result is an approximate representation in which `c` is near `-1`.

The errors are measured by `Small k r`, a condition that holds in the two cases of interest: when the errors
are small in Hilbert--Schmidt norm and the part is not too small, and when they are small in operator norm.

* `Cut`: what is used about `J`;
* `Cut.exists_model`: the new approximate representation.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `E` is small on every isometric copy of the space of dimension `k`. -/
def Small (k : ℕ) (r : ℝ) (E : Matrix n n ℂ) : Prop :=
  ∀ Y : Matrix n (Fin k) ℂ, Yᴴ * Y = 1 → fsq (E * Y) ≤ r * k

theorem small_of_fsq {k : ℕ} {r : ℝ} {E : Matrix n n ℂ} (h : fsq E ≤ r * k) : Small k r E :=
  fun _ hY => (fsq_mul_iso_le hY E).trans h

variable {G : Type} [Group G]

/-- The error of `φ` at the product of `a` and `b`. -/
def err (φ : G → unitaryGroup n ℂ) (a b : G) : Matrix n n ℂ :=
  (φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)

theorem unit_mul_iso (U : unitaryGroup n ℂ) {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) : ((U : Matrix n n ℂ) * Y)ᴴ * ((U : Matrix n n ℂ) * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, hY]

/-- The distance of `φ 1` from the identity is the error at `1 * 1`. -/
theorem fsq_one_sub_mul (φ : G → unitaryGroup n ℂ) {h : Type*} [Fintype h] (Y : Matrix n h ℂ) :
    fsq (((φ 1 : Matrix n n ℂ) - 1) * Y) = fsq (err φ 1 1 * Y) := by
  have h1 : err φ 1 1 = -((φ 1 : Matrix n n ℂ) * ((φ 1 : Matrix n n ℂ) - 1)) := by
    rw [err, mul_one, Matrix.mul_sub, Matrix.mul_one, neg_sub]
  rw [h1, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, fsq_unit_mul]

/-- The square of the matrix of an involution is close to `1`. -/
theorem fsq_sq_sub_mul (φ : G → unitaryGroup n ℂ) {c : G} (hc : c * c = 1) {h : Type*} [Fintype h]
    (Y : Matrix n h ℂ) : fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)
      ≤ 2 * fsq (err φ 1 1 * Y) + 2 * fsq (err φ c c * Y) := by
  have h1 : ((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y
      = ((φ 1 : Matrix n n ℂ) - 1) * Y - err φ c c * Y := by
    rw [← Matrix.sub_mul, err, hc]; congr 1; abel
  rw [h1, ← fsq_one_sub_mul]
  exact fsq_sub_le _ _

/-- The columns of `J` are an orthonormal basis of a space on which `φ c` is near `-1`, and `φ c` is near `1`
on the complement. -/
structure Cut (φ : G → unitaryGroup n ℂ) (c : G) {k : ℕ} (J : Matrix n (Fin k) ℂ) : Prop where
  iso : Jᴴ * J = 1
  near : ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ),
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y)
      ≤ fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)

theorem exists_cut (φ : G → unitaryGroup n ℂ) (c : G) : ∃ (k : ℕ) (J : Matrix n (Fin k) ℂ), Cut φ c J := by
  obtain ⟨k, J, h1, h2⟩ := exists_reflection (φ c)
  exact ⟨k, J, h1, h2⟩

namespace Cut

variable {φ : G → unitaryGroup n ℂ} {c : G} {k : ℕ} {J : Matrix n (Fin k) ℂ} {r : ℝ}

/-- The compression of `φ g`. -/
def comp (_ : Cut φ c J) (g : G) : Matrix (Fin k) (Fin k) ℂ := Jᴴ * ((φ g : Matrix n n ℂ) * J)

/-- What `φ g` moves out of the part. -/
def leak (_ : Cut φ c J) (g : G) : Matrix n (Fin k) ℂ :=
  (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))

/-- The reflection is close to `φ c`. -/
theorem near_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1)) (h2 : Small k r (err φ c c))
    {Y : Matrix n (Fin k) ℂ} (hY : Yᴴ * Y = 1) :
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y) ≤ 4 * (r * k) := by
  have h3 := (C.near Y).trans (fsq_sq_sub_mul φ hc Y)
  linarith [h1 Y hY, h2 Y hY]

theorem reflect (C : Cut φ c J) : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J
    = -J - (φ c : Matrix n n ℂ) * J := by
  have h1 : J * Jᴴ * J = J := by rw [Matrix.mul_assoc, C.iso, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, h1, Matrix.one_mul]; abel

/-- Twice the leak, as a sum of three errors; here `c` commutes with `g`. -/
theorem leak_double (C : Cut φ c J) {g : G} (hg : c * g = g * c) :
    C.leak g + C.leak g = (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
        - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)
          + (err φ g c - err φ c g) * J := by
  have e1 : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      = (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J)) - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))
        - (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : (err φ g c - err φ c g) * J = (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((φ c : Matrix n n ℂ) * J) := by
    rw [err, err, hg]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e1, e2, C.reflect, leak, Matrix.mul_sub, Matrix.mul_neg]
  abel

/-- Because `c` is central, little is moved out of the part. -/
theorem leak_le (C : Cut φ c J) (hc : c * c = 1) {g : G} (hg : c * g = g * c) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) (h3 : Small k r (err φ c g)) (h4 : Small k r (err φ g c)) :
    fsq (C.leak g) ≤ 10 * (r * k) := by
  have e3 := C.leak_double hg
  have b1 := C.near_le hc h1 h2 (unit_mul_iso (φ g) C.iso)
  have b2 := C.near_le hc h1 h2 C.iso
  have b3 : fsq ((err φ g c - err φ c g) * J) ≤ 4 * (r * k) := by
    rw [Matrix.sub_mul]
    linarith [fsq_sub_le (err φ g c * J) (err φ c g * J), h4 J C.iso, h3 J C.iso]
  have b4 := fsq_add_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) ((err φ g c - err φ c g) * J)
  have b5 := fsq_sub_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J))
    ((φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J))
  rw [fsq_unit_mul] at b5
  rw [← e3, fsq_double] at b4
  linarith

theorem gram_eq (C : Cut φ c J) (g : G) :
    (C.comp g)ᴴ * C.comp g - 1 = -(Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * C.leak g)) := by
  have h2 : Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * ((φ g : Matrix n n ℂ) * J)) = 1 := by
    rw [← Matrix.mul_assoc (φ g : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, C.iso]
  rw [leak, Matrix.mul_sub, Matrix.mul_sub, h2, neg_sub, comp, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The compressions are nearly unitary. -/
theorem gram_le (C : Cut φ c J) (g : G) : fsq ((C.comp g)ᴴ * C.comp g - 1) ≤ fsq (C.leak g) := by
  rw [C.gram_eq g, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans_eq (fsq_star_mul _ _)

theorem comp_mul_eq (C : Cut φ c J) (g h : G) : C.comp (g * h) - C.comp g * C.comp h
    = Jᴴ * (err φ g h * J) + Jᴴ * ((φ g : Matrix n n ℂ) * C.leak h) := by
  rw [comp, comp, comp, leak, err]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The compressions are nearly multiplicative. -/
theorem comp_mul_le (C : Cut φ c J) (g h : G) : fsq (C.comp (g * h) - C.comp g * C.comp h)
    ≤ 2 * fsq (err φ g h * J) + 2 * fsq (C.leak h) := by
  rw [C.comp_mul_eq g h]
  refine (fsq_add_le _ _).trans ?_
  have h2 := fsq_iso_star_mul_le C.iso (err φ g h * J)
  have h3 := fsq_iso_star_mul_le C.iso ((φ g : Matrix n n ℂ) * C.leak h)
  rw [fsq_unit_mul] at h3
  linarith

/-- Multiplying on the right by a compression does not increase the norm. -/
theorem mul_comp_le (C : Cut φ c J) (g : G) (M : Matrix (Fin k) (Fin k) ℂ) : fsq (M * C.comp g) ≤ fsq M := by
  have h1 : M * C.comp g = M * Jᴴ * (φ g : Matrix n n ℂ) * J := by
    rw [comp]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_mul_iso_le C.iso _).trans_eq ?_
  rw [fsq_mul_coiso (unit_right (φ g)), fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso)]

theorem comp_center_eq (C : Cut φ c J) :
    C.comp c + 1 = -(Jᴴ * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) := by
  rw [C.reflect, comp, Matrix.mul_sub, Matrix.mul_neg, C.iso]; abel

/-- On the part, `c` is near `-1`. -/
theorem comp_center_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) : fsq (C.comp c + 1) ≤ 4 * (r * k) := by
  rw [C.comp_center_eq, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans (C.near_le hc h1 h2 C.iso)

/-- **The cut.**  One map `ψ` into the unitaries of the part serves all finite sets of products. -/
theorem exists_model (C : Cut φ c J) (hc : c * c = 1) (hcen : ∀ g, c * g = g * c) (hr : 0 < r) (hk : 0 < k) :
    ∃ ψ : G → unitaryGroup (Fin k) ℂ, ∀ F : Finset G, 1 ∈ F → c ∈ F →
      (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) →
        (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → fsq (err ψ g h) ≤ 340 * (r * k)) ∧
          fsq ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) ≤ 50 * (r * k) := by
  have hrk : 0 < r * k := mul_pos hr (Nat.cast_pos.2 hk)
  choose ψ hψ using fun g => exists_round (C.comp g) hrk
  refine ⟨ψ, fun F h1 hcF hF => ?_⟩
  have hround : ∀ g ∈ F, fsq ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) ≤ 21 * (r * k) := fun g hg => by
    have h2 := C.leak_le hc (hcen g) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF g hg) (hF g hg c hcF)
    linarith [hψ g, C.gram_le g]
  constructor
  · intro g hg h hh hgh
    have h2 := C.leak_le hc (hcen h) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF h hh) (hF h hh c hcF)
    have h3 := (C.comp_mul_le g h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hF g hg h hh J C.iso) zero_le_two)
        (mul_le_mul_of_nonneg_left h2 zero_le_two))
    have e : err ψ g h = ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)
          + (C.comp (g * h) - C.comp g * C.comp h))
        - (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h
          + (ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h)) := by
      rw [err, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h4 := fsq_add_le ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h))
      (C.comp (g * h) - C.comp g * C.comp h)
    have h5 := fsq_add_le (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h)
      ((ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h))
    have h6 := C.mul_comp_le h ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g)
    rw [fsq_unit_mul] at h5
    rw [e]
    refine (fsq_sub_le _ _).trans ?_
    linarith [hround g hg, hround h hh, hround (g * h) hgh]
  · have h2 : (ψ c : Matrix (Fin k) (Fin k) ℂ) + 1
        = ((ψ c : Matrix (Fin k) (Fin k) ℂ) - C.comp c) + (C.comp c + 1) := by abel
    rw [h2]
    refine (fsq_add_le _ _).trans ?_
    linarith [hround c hcF, C.comp_center_le hc (hF 1 h1 1 h1) (hF c hcF c hcF)]

end Cut

end

end GroupApproximation.TwoTapes.Lamps

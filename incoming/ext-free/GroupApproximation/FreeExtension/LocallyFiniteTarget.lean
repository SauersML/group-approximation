import GroupApproximation.FreeExtension.SelfSimilarRing
import GroupApproximation.Leavitt.CornerUnitHom
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.Finiteness

/-!
# One locally finite group for all words, and the homomorphisms `theta w`

`Gam` is the elementary group of rank three over the finitely generated ring `selfRing`.  Its value
at a word `w` lies in the finite group `GL |w|` of invertible `3 × 3` matrices over `Lev (|w| + 1)`.
These finite groups are put into one group `Tar`, the direct limit along the corner inclusions; in
`Tar` every finitely generated subgroup is finite (`finite_of_fg`).

The two shifts of the ring give endomorphisms `phi true`, `phi false` of `Gam`, and the values at
the words give homomorphisms `theta w : Gam →* Tar`.  They fit together as follows:

* `theta (i :: w) (phi i g) = theta w g`,
* `theta (j :: w) (phi i g) = 1` for `j ≠ i`,
* `theta [] (phi i g) = 1`.
-/

namespace GroupApproximation
namespace FreeExtension

open ChainRadical

noncomputable section

/-! ### Two rules for the corner homomorphism -/

section Corner

variable {ι A B C : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Ring B] [Ring C]

theorem cornerUnitHom_comp_apply (ψ : B →ₙ+* C) (φ : A →ₙ+* B) (χ : A →ₙ+* C)
    (h : ∀ a, χ a = ψ (φ a)) (g : (Matrix ι ι A)ˣ) :
    cornerUnitHom χ g = cornerUnitHom ψ (cornerUnitHom φ g) := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix ι ι A, (g : Matrix ι ι A) = 1 + X :=
    ⟨(g : Matrix ι ι A) - 1, (add_sub_cancel _ _).symm⟩
  apply Units.ext
  show cornerMatrixHom χ (g : Matrix ι ι A) =
    cornerMatrixHom ψ (cornerMatrixHom φ (g : Matrix ι ι A))
  have hm : X.map χ = (X.map φ).map ψ := by
    ext k l
    exact h (X k l)
  rw [hX, cornerMatrixHom_one_add, cornerMatrixHom_one_add, cornerMatrixHom_one_add, hm]

theorem cornerUnitHom_eq_one (χ : A →ₙ+* B) (h : ∀ a, χ a = 0) (g : (Matrix ι ι A)ˣ) :
    cornerUnitHom χ g = 1 := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix ι ι A, (g : Matrix ι ι A) = 1 + X :=
    ⟨(g : Matrix ι ι A) - 1, (add_sub_cancel _ _).symm⟩
  apply Units.ext
  show cornerMatrixHom χ (g : Matrix ι ι A) = 1
  have hm : X.map χ = 0 := by
    ext k l
    exact h (X k l)
  rw [hX, cornerMatrixHom_one_add, hm, add_zero]

end Corner

/-! ### The finite groups and their direct limit -/

/-- The finite group of level `n`. -/
abbrev GL (n : ℕ) : Type := (Matrix (Fin 3) (Fin 3) (Lev (n + 1)))ˣ

/-- The inclusion of one level into the next. -/
def up (n : ℕ) : GL n →* GL (n + 1) := cornerUnitHom (corner (n + 1))

theorem up_injective (n : ℕ) : Function.Injective (up n) :=
  cornerUnitHom_injective _ (corner_injective (n + 1))

/-- The inclusion of one level into a later one. -/
def tr (k m : ℕ) (h : k ≤ m) : GL k →* GL m :=
  Nat.leRecOn (C := fun m ↦ GL k →* GL m) h (fun {m} f ↦ (up m).comp f) (MonoidHom.id (GL k))

theorem tr_self (k : ℕ) (x : GL k) : tr k k le_rfl x = x := by
  have h := DFunLike.congr_fun (Nat.leRecOn_self (C := fun m ↦ GL k →* GL m)
    (next := fun {m} f ↦ (up m).comp f) (MonoidHom.id (GL k))) x
  exact h

theorem tr_succ {k m : ℕ} (h : k ≤ m) (h' : k ≤ m + 1) (x : GL k) :
    tr k (m + 1) h' x = up m (tr k m h x) := by
  have e := DFunLike.congr_fun (Nat.leRecOn_succ (C := fun m ↦ GL k →* GL m) h (h2 := h')
    (next := fun {m} f ↦ (up m).comp f) (MonoidHom.id (GL k))) x
  exact e

theorem tr_tr {i k m : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (x : GL i) :
    tr k m hkm (tr i k hik x) = tr i m (hik.trans hkm) x := by
  induction m, hkm using Nat.le_induction with
  | base => exact tr_self k _
  | succ m hkm ih =>
    rw [tr_succ hkm, ih]
    exact (tr_succ (hik.trans hkm) _ x).symm

theorem tr_injective (k m : ℕ) (h : k ≤ m) : Function.Injective (tr k m h) := by
  induction m, h using Nat.le_induction with
  | base =>
    intro x y hxy
    rwa [tr_self, tr_self] at hxy
  | succ m h ih =>
    intro x y hxy
    rw [tr_succ h, tr_succ h] at hxy
    exact ih (up_injective m hxy)

instance directedSystem_tr : DirectedSystem GL (fun i k h ↦ ⇑(tr i k h)) where
  map_self i x := tr_self i x
  map_map _ _ _ hik hkm x := tr_tr hik hkm x

/-- The direct limit of the finite groups. -/
def Tar : Type := DirectLimit GL tr

instance : Group Tar := inferInstanceAs (Group (DirectLimit GL tr))

/-- The inclusion of a level into the limit. -/
def incl (n : ℕ) : GL n →* Tar where
  toFun x := (Quotient.mk _ ⟨n, x⟩ : DirectLimit GL tr)
  map_one' := (DirectLimit.one_def (f := tr) n).symm
  map_mul' x y := (DirectLimit.mul_def (f := tr) n x y).symm

theorem incl_injective (n : ℕ) : Function.Injective (incl n) :=
  DirectLimit.mk_injective tr tr_injective n

theorem incl_up (n : ℕ) (x : GL n) : incl (n + 1) (up n x) = incl n x := by
  have h : tr n (n + 1) n.le_succ x = up n x := by
    rw [tr_succ le_rfl, tr_self]
  rw [← h]
  exact DirectLimit.mk_apply (f := tr) n (n + 1) x n.le_succ

theorem exists_incl (t : Tar) : ∃ n x, incl n x = t := by
  obtain ⟨n, x, h⟩ := DirectLimit.exists_eq_mk (f := tr) t
  exact ⟨n, x, h.symm⟩

theorem range_incl_mono : Monotone fun n ↦ (incl n).range := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨up n x, incl_up n x⟩

instance finite_GL (n : ℕ) : Finite (GL n) :=
  Finite.of_injective (fun x : GL n ↦ (x : Matrix (Fin 3) (Fin 3) (Lev (n + 1))))
    fun _ _ h ↦ Units.ext h

/-- Every finitely generated subgroup of the limit is finite. -/
theorem finite_of_fg (K : Subgroup Tar) (hK : K.FG) : Finite K := by
  classical
  obtain ⟨s, rfl⟩ := hK
  have hs : ∃ n, ∀ t ∈ s, t ∈ (incl n).range := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun t ht ↦ absurd ht (Finset.notMem_empty t)⟩
    | insert a s _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, x, hx⟩ := exists_incl a
      refine ⟨max n m, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have h1 : (incl m).range ≤ (incl (max n m)).range := range_incl_mono (le_max_right n m)
        have h2 : t ∈ (incl m).range := ⟨x, hx⟩
        exact h1 h2
      · have h1 : (incl n).range ≤ (incl (max n m)).range := range_incl_mono (le_max_left n m)
        exact h1 (hn t ht)
  obtain ⟨n, hn⟩ := hs
  have h : Subgroup.closure (s : Set Tar) ≤ (incl n).range :=
    (Subgroup.closure_le (K := (incl n).range)).2 fun t ht ↦ hn t (Finset.mem_coe.1 ht)
  haveI : Finite (incl n).range :=
    Finite.of_surjective (incl n).rangeRestrict (incl n).rangeRestrict_surjective
  exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

/-! ### The elementary group and its homomorphisms -/

/-- The elementary group of rank three over the ring. -/
abbrev Gam : Subgroup (Matrix (Fin 3) (Fin 3) selfRing)ˣ := elementaryGroup (Fin 3) selfRing

/-- It has property (T). -/
theorem gam_hasKazhdanPropertyT : HasKazhdanPropertyT.{0, 0} Gam :=
  primeCharFinitelyGeneratedRingElementary_hasKazhdanPropertyT 2 Nat.prime_two selfRing
    selfRing_isFinitelyGeneratedRing 3 le_rfl

/-- The endomorphism given by a shift of the ring. -/
def phi (i : Bool) : Gam →* Gam :=
  ((cornerUnitHom (alpha i)).comp Gam.subtype).codRestrict Gam fun g ↦
    elementaryGroup_map_cornerUnitHom_le (alpha i) ⟨g, g.2, rfl⟩

/-- The value at the word `w`, as an element of the limit group. -/
def theta (w : List Bool) : Gam →* Tar :=
  ((incl w.length).comp (cornerUnitHom (ev w))).comp Gam.subtype

theorem theta_same (i : Bool) (w : List Bool) (g : Gam) :
    theta (i :: w) (phi i g) = theta w g := by
  have h1 : (cornerUnitHom (ev (i :: w))
      (cornerUnitHom (alpha i) (g : (Matrix (Fin 3) (Fin 3) selfRing)ˣ)) : GL (w.length + 1)) =
      up w.length (cornerUnitHom (ev w) (g : (Matrix (Fin 3) (Fin 3) selfRing)ˣ)) :=
    (cornerUnitHom_comp_apply (ev (i :: w)) (alpha i) ((ev (i :: w)).comp (alpha i))
      (fun _ ↦ rfl) _).symm.trans
      (cornerUnitHom_comp_apply (corner (w.length + 1)) (ev w) ((ev (i :: w)).comp (alpha i))
        (ev_alpha_same i w) _)
  exact (congrArg (incl (w.length + 1)) h1).trans (incl_up _ _)

theorem theta_ne {i j : Bool} (h : j ≠ i) (w : List Bool) (g : Gam) :
    theta (j :: w) (phi i g) = 1 := by
  have h1 : cornerUnitHom (ev (j :: w))
      (cornerUnitHom (alpha i) (g : (Matrix (Fin 3) (Fin 3) selfRing)ˣ)) = 1 :=
    (cornerUnitHom_comp_apply (ev (j :: w)) (alpha i) ((ev (j :: w)).comp (alpha i))
      (fun _ ↦ rfl) _).symm.trans
      (cornerUnitHom_eq_one _ (ev_alpha_ne h w) _)
  exact (congrArg (incl (j :: w).length) h1).trans (map_one _)

theorem theta_nil (i : Bool) (g : Gam) : theta [] (phi i g) = 1 := by
  have h1 : cornerUnitHom (ev [])
      (cornerUnitHom (alpha i) (g : (Matrix (Fin 3) (Fin 3) selfRing)ˣ)) = 1 :=
    (cornerUnitHom_comp_apply (ev []) (alpha i) ((ev []).comp (alpha i))
      (fun _ ↦ rfl) _).symm.trans
      (cornerUnitHom_eq_one _ (ev_alpha_nil i) _)
  exact (congrArg (incl ([] : List Bool).length) h1).trans (map_one _)

/-- At the empty word the image is not commutative. -/
theorem exists_theta_nil_ne :
    ∃ g h : Gam, theta [] g * theta [] h ≠ theta [] h * theta [] g := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let x : (Matrix (Fin 3) (Fin 3) selfRing)ˣ := elementaryUnit 0 1 h01 1
  let y : (Matrix (Fin 3) (Fin 3) selfRing)ˣ := elementaryUnit 1 2 h12 1
  have hx : cornerUnitHom (ev []) x = elementaryUnit 0 1 h01 (1 : Lev 1) :=
    cornerUnitHom_elementaryUnit (ev []) 0 1 h01 1
  have hy : cornerUnitHom (ev []) y = elementaryUnit 1 2 h12 (1 : Lev 1) :=
    cornerUnitHom_elementaryUnit (ev []) 1 2 h12 1
  refine ⟨⟨x, elementaryUnit_mem 0 1 h01 1⟩, ⟨y, elementaryUnit_mem 1 2 h12 1⟩, fun h ↦ ?_⟩
  have h1 : incl 0 (cornerUnitHom (ev []) x * cornerUnitHom (ev []) y) =
      incl 0 (cornerUnitHom (ev []) y * cornerUnitHom (ev []) x) :=
    (map_mul (incl 0) _ _).trans (h.trans (map_mul (incl 0) _ _).symm)
  have h2 := incl_injective 0 h1
  rw [hx, hy] at h2
  have h3 := elementaryUnit_commutator 0 1 2 h01 h12 h02 (1 : Lev 1) 1
  rw [commutatorElement_def, h2, mul_inv_cancel_right, mul_inv_cancel, mul_one] at h3
  rw [← elementaryUnit_zero (R := Lev 1) 0 2 h02] at h3
  exact one_ne_zero (elementaryUnit_injective 0 2 h02 h3).symm

end

end FreeExtension
end GroupApproximation

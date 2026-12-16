import GroupApproximation.TwoTapes.Perfect.Group
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# In the commutator subgroup every movement is a sum of double movements

`Dbl s` says that `1 - s` is a finite sum of products `(u - v) * (1 - h)`, in every representation of the group on
a ring.  For a commutator this is a computation; the elements with this property form a group.  So all elements of
`[P, P]` have it (`dbl_of_mem`).  This takes the place of `1 - s = (1/2) (1 - s) ^ 2` for `s ^ 2 = 1`.

`Copying.exists_moves` fixes such identities for all generators.
-/

namespace GroupApproximation.TwoTapes.Perfect

variable {P : Type} [Group P]

/-- `1 - s` is a finite sum of double movements. -/
def Dbl (s : P) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u v h : J → P), ∀ (R : Type) [Ring R] (ρ : P →* R),
    1 - ρ s = ∑ j, (ρ (u j) - ρ (v j)) * (1 - ρ (h j))

theorem dbl_one : Dbl (1 : P) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun R _ ρ => by
    rw [map_one, sub_self, Finset.univ_eq_empty, Finset.sum_empty]⟩

theorem Dbl.mul {a b : P} (ha : Dbl a) (hb : Dbl b) : Dbl (a * b) := by
  obtain ⟨J₁, _, u₁, v₁, h₁, e₁⟩ := ha
  obtain ⟨J₂, _, u₂, v₂, h₂, e₂⟩ := hb
  refine ⟨J₁ ⊕ J₂, inferInstance, Sum.elim u₁ fun j => a * u₂ j, Sum.elim v₁ fun j => a * v₂ j,
    Sum.elim h₁ h₂, fun R _ ρ => ?_⟩
  have h3 : ∑ j, (ρ (a * u₂ j) - ρ (a * v₂ j)) * (1 - ρ (h₂ j)) = ρ a * (1 - ρ b) := by
    rw [e₂ R ρ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, ← mul_sub, mul_assoc]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← e₁ R ρ, h3, map_mul, mul_sub, mul_one]
  abel

theorem Dbl.inv {a : P} (ha : Dbl a) : Dbl a⁻¹ := by
  obtain ⟨J, _, u, v, h, e⟩ := ha
  refine ⟨J, inferInstance, fun j => a⁻¹ * v j, fun j => a⁻¹ * u j, h, fun R _ ρ => ?_⟩
  calc 1 - ρ a⁻¹ = -(ρ a⁻¹ * (1 - ρ a)) := by
        rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one, neg_sub]
    _ = _ := by
        rw [e R ρ, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul]
        noncomm_ring

theorem dbl_commutator (g h : P) : Dbl (g * h * g⁻¹ * h⁻¹) := by
  obtain ⟨w, hw⟩ : ∃ w, w = g⁻¹ * h⁻¹ := ⟨_, rfl⟩
  refine ⟨Bool, inferInstance, fun b => if b = true then w else g * w, fun b => if b = true then h * w else w,
    fun b => if b = true then w⁻¹ * g * w else w⁻¹ * h * w, fun R _ ρ => ?_⟩
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have e0 : g * h * g⁻¹ * h⁻¹ = g * h * w := by rw [hw, mul_assoc (g * h)]
  have k1 : ρ w * ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have k2 : ρ h * (ρ g * ρ w) = 1 := by
    rw [← map_mul, ← map_mul, hw, mul_inv_cancel_left, mul_inv_cancel, map_one]
  have a1 : ∀ y : R, ρ w * (ρ w⁻¹ * y) = y := fun y => by rw [← mul_assoc, k1, one_mul]
  rw [e0]
  simp only [map_mul, mul_sub, sub_mul, mul_one, mul_assoc, a1, k2]
  abel

/-- The elements that move everything by double movements. -/
def dblSub (P : Type) [Group P] : Subgroup P where
  carrier := {s | Dbl s}
  mul_mem' h1 h2 := h1.mul h2
  one_mem' := dbl_one
  inv_mem' h1 := h1.inv

/-- **In the commutator subgroup every movement is a sum of double movements.** -/
theorem dbl_of_mem {s : P} (h : s ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆) : Dbl s := by
  have h1 : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ ≤ dblSub P :=
    Subgroup.commutator_le.2 fun g₁ _ g₂ _ => dbl_commutator g₁ g₂
  exact h1 h

/-! ### For the generators -/

variable {S G : Type} [Group G]

/-- For each generator `t` an identity `1 - s t = ∑ j, (u j - v j) * (1 - h j)` with elements of `P`.  All `u j` and `v j` are members of
one finite family `mv`. -/
structure Moves (D : Copying S G) where
  U : Type
  [finU : Fintype U]
  [neU : Nonempty U]
  mv : U → D.P
  J : S → Type
  [finJ : ∀ t, Fintype (J t)]
  u : ∀ t, J t → U
  v : ∀ t, J t → U
  h : ∀ t, J t → D.P
  eq : ∀ (t : S) (R : Type) [Ring R] (ρ : D.P →* R),
    1 - ρ (D.pro t) = ∑ j, (ρ (mv (u t j)) - ρ (mv (v t j))) * (1 - ρ (h t j))

attribute [instance] Moves.finU Moves.neU Moves.finJ

theorem Copying.exists_moves [Finite S] (D : Copying S G) : Nonempty (Moves D) := by
  haveI := Fintype.ofFinite S
  choose J hJ u v h e using fun t : S => dbl_of_mem (D.emb_mem ⟨D.s t, D.s_mem t⟩)
  exact ⟨{
    U := Option ((Σ t, J t) × Bool)
    finU := inferInstance
    neU := inferInstance
    mv := fun
      | none => 1
      | some (⟨t, j⟩, true) => u t j
      | some (⟨t, j⟩, false) => v t j
    J := J
    finJ := hJ
    u := fun t j => some (⟨t, j⟩, true)
    v := fun t j => some (⟨t, j⟩, false)
    h := h
    eq := fun t R _ ρ => e t R ρ }⟩

end GroupApproximation.TwoTapes.Perfect

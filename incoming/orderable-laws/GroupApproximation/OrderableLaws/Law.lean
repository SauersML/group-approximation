import GroupApproximation.OrderableLaws.Quiet
import GroupApproximation.TwoTapes.Orders.Indicable
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Left-orderable groups with a law are locally indicable

A *law* of a group `L` is an element `w ≠ 1` of a free group that every homomorphism to `L` kills.  Laws use finitely many letters, so
it is enough to take words in letters `0, 1, 2, ...`.

**Theorem** (`locallyIndicable_of_law`).  A left-orderable group with a law is locally indicable: every finitely generated subgroup
other than the trivial one has a homomorphism to `ℤ` that is not zero.

A left-ordered group `H` acts by left multiplication on the complete linear order of its lower sets.  Only the two ends are fixed by
all of `H`.  A ladder of fixed points of two elements excludes short relations between powers of the two (`Ladder.exists_pow`), hence
a law excludes long ladders, and `exists_hom_int_of_no_ladder` applies.
-/

namespace GroupApproximation.OrderableLaws

open TwoTapes.Orders

/-! ### Two letters are enough -/

/-- The shift of the letters. -/
def shift : MulAut (FreeGroup ℤ) := FreeGroup.freeGroupCongr (Equiv.addRight 1)

theorem shift_of (k : ℤ) : shift (FreeGroup.of k) = FreeGroup.of (k + 1) := rfl

theorem shift_pow (n : ℕ) : (shift ^ n) (FreeGroup.of 0) = FreeGroup.of (n : ℤ) := by
  induction n with
  | zero => rw [pow_zero, MulAut.one_apply, Nat.cast_zero]
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, shift_of, Nat.cast_succ]

/-- The conjugates of one letter under the powers of the other. -/
def twoLetters : FreeGroup ℕ →* FreeGroup Bool :=
  FreeGroup.lift fun n => FreeGroup.of true ^ n * FreeGroup.of false * (FreeGroup.of true ^ n)⁻¹

theorem twoLetters_injective : Function.Injective twoLetters := by
  let φ : Multiplicative ℤ →* MulAut (FreeGroup ℤ) := zpowersHom _ shift
  let ψ : FreeGroup Bool →* FreeGroup ℤ ⋊[φ] Multiplicative ℤ :=
    FreeGroup.lift fun b => cond b (SemidirectProduct.inr (Multiplicative.ofAdd 1)) (SemidirectProduct.inl (FreeGroup.of 0))
  have hφ : φ (Multiplicative.ofAdd 1) = shift := zpow_one shift
  have h : ψ.comp twoLetters = (SemidirectProduct.inl).comp (FreeGroup.map (Nat.cast : ℕ → ℤ)) := by
    refine FreeGroup.ext_hom _ _ fun n => ?_
    have h1 : ψ (FreeGroup.of true) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := FreeGroup.lift_apply_of
    have h2 : ψ (FreeGroup.of false) = SemidirectProduct.inl (FreeGroup.of 0) := FreeGroup.lift_apply_of
    have h3 : twoLetters (FreeGroup.of n) = FreeGroup.of true ^ n * FreeGroup.of false * (FreeGroup.of true ^ n)⁻¹ :=
      FreeGroup.lift_apply_of
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h3, map_mul, map_mul, map_inv, map_pow, h1, h2, ← map_pow, ← map_inv,
      ← SemidirectProduct.inl_aut, FreeGroup.map.of, map_pow, hφ, shift_pow]
  have hinj : Function.Injective (FreeGroup.map (Nat.cast : ℕ → ℤ)) := by
    have h1 : (FreeGroup.map Int.toNat).comp (FreeGroup.map (Nat.cast : ℕ → ℤ)) = MonoidHom.id (FreeGroup ℕ) :=
      FreeGroup.ext_hom _ _ fun n => by
        rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.map.of, Int.toNat_natCast, MonoidHom.id_apply]
    exact Function.LeftInverse.injective (g := FreeGroup.map Int.toNat) fun x => DFunLike.congr_fun h1 x
  have h4 : Function.Injective (ψ.comp twoLetters) := by
    rw [h]
    exact SemidirectProduct.inl_injective.comp hinj
  exact Function.Injective.of_comp (f := ψ) h4

/-! ### Laws -/

/-- The word `w` is a law of the group `L`: every choice of values for the letters gives `1`. -/
def IsLaw (L : Type*) [Group L] (w : FreeGroup ℕ) : Prop := ∀ x : ℕ → L, FreeGroup.lift x w = 1

theorem IsLaw.two {L : Type*} [Group L] {w : FreeGroup ℕ} (h : IsLaw L w) (x : Bool → L) : FreeGroup.lift x (twoLetters w) = 1 := by
  have h1 : (FreeGroup.lift x).comp twoLetters = FreeGroup.lift fun n => FreeGroup.lift x (twoLetters (FreeGroup.of n)) :=
    FreeGroup.ext_hom _ _ fun n => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact (DFunLike.congr_fun h1 w).trans (h _)

/-- A law excludes long ladders. -/
theorem noLadder_of_law {X H : Type*} [CompleteLinearOrder X] [Group H] (φ : H →* (X ≃o X)) {w : FreeGroup ℕ} (hw : w ≠ 1)
    (h : IsLaw H w) : NoLadder φ (2 * (twoLetters w).toWord.length + 3) := by
  intro f a s hf hl
  obtain ⟨N, hN⟩ := hl.exists_pow (twoLetters w).toWord.length le_rfl
  have hf' : ∀ b, ∃ y, φ y = f b := hf
  choose y hy using hf'
  have hne : twoLetters w ≠ 1 := fun e => hw (twoLetters_injective (e.trans (map_one _).symm))
  apply hN (twoLetters w) hne le_rfl
  have h1 : FreeGroup.lift (fun b => f b ^ N) = φ.comp (FreeGroup.lift fun b => y b ^ N) :=
    FreeGroup.ext_hom _ _ fun b => by
      rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_pow, hy]
  rw [h1, MonoidHom.comp_apply, h.two, map_one]

/-- **The dichotomy for actions.**  A finitely generated group with a law acts on a complete linear order.  If no point between some
`x₀ < ⊤` and `⊤` is fixed by the whole group, then the group has a homomorphism to `ℤ` that is not zero. -/
theorem exists_hom_int_of_law {X H : Type*} [CompleteLinearOrder X] [Group H] [Group.FG H] (φ : H →* (X ≃o X)) {w : FreeGroup ℕ}
    (hw : w ≠ 1) (h : IsLaw H w) {x₀ : X} (hx₀ : x₀ < ⊤) (hno : ∀ t, x₀ ≤ t → t < ⊤ → ∃ h, φ h t ≠ t) :
    ∃ χ : H →* Multiplicative ℤ, χ ≠ 1 :=
  exists_hom_int_of_no_ladder (noLadder_of_law φ hw h) hx₀ hno

/-! ### The action on the lower sets -/

section Cuts

variable {H : Type*} [Group H] [LinearOrder H]

/-- Left multiplication in a left-ordered group. -/
def leftMul (hle : ∀ a b c : H, b ≤ c → a * b ≤ a * c) (a : H) : H ≃o H where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := inv_mul_cancel_left a x
  right_inv x := mul_inv_cancel_left a x
  map_rel_iff' := by
    intro b c
    show a * b ≤ a * c ↔ b ≤ c
    refine ⟨fun h => ?_, hle a b c⟩
    have h1 := hle a⁻¹ _ _ h
    rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h1

/-- The action of a left-ordered group on its lower sets. -/
def cutAction (hle : ∀ a b c : H, b ≤ c → a * b ≤ a * c) : H →* (LowerSet H ≃o LowerSet H) where
  toFun a := LowerSet.map (leftMul hle a)
  map_one' := by
    ext s x
    show x ∈ LowerSet.map (leftMul hle 1) s ↔ x ∈ s
    rw [LowerSet.mem_map]
    show (1 : H)⁻¹ * x ∈ s ↔ x ∈ s
    rw [inv_one, one_mul]
  map_mul' a b := by
    ext s x
    show x ∈ LowerSet.map (leftMul hle (a * b)) s ↔ x ∈ LowerSet.map (leftMul hle a) (LowerSet.map (leftMul hle b) s)
    rw [LowerSet.mem_map, LowerSet.mem_map, LowerSet.mem_map]
    show (a * b)⁻¹ * x ∈ s ↔ b⁻¹ * (a⁻¹ * x) ∈ s
    rw [mul_inv_rev, mul_assoc]

theorem mem_cutAction (hle : ∀ a b c : H, b ≤ c → a * b ≤ a * c) {a x : H} {s : LowerSet H} (h : x ∈ s) : a * x ∈ cutAction hle a s := by
  show a * x ∈ LowerSet.map (leftMul hle a) s
  rw [LowerSet.mem_map]
  show a⁻¹ * (a * x) ∈ s
  rwa [inv_mul_cancel_left]

end Cuts

/-- A finitely generated left-orderable group with a law, other than the trivial group, has a homomorphism to `ℤ` that is not zero. -/
theorem exists_hom_int_of_leftOrderable {H : Type*} [Group H] [Group.FG H] (hH : LeftOrderable H) {w : FreeGroup ℕ} (hw : w ≠ 1)
    (h : IsLaw H w) {g : H} (hg : g ≠ 1) : ∃ χ : H →* Multiplicative ℤ, χ ≠ 1 := by
  obtain ⟨_, hle⟩ := hH
  obtain ⟨u, hu⟩ : ∃ u : H, 1 < u := by
    rcases lt_or_gt_of_ne hg with h1 | h1
    · refine ⟨g⁻¹, lt_of_le_of_ne ?_ fun e => hg (inv_eq_one.1 e.symm)⟩
      have h2 := hle g⁻¹ _ _ h1.le
      rwa [inv_mul_cancel, mul_one] at h2
    · exact ⟨g, h1⟩
  refine exists_hom_int_of_law (cutAction hle) hw h (x₀ := LowerSet.Iic 1) ?_ ?_
  · refine lt_of_le_of_ne le_top fun e => ?_
    have h1 : u ∈ LowerSet.Iic (1 : H) := by rw [e]; exact Set.mem_univ u
    exact absurd (LowerSet.mem_Iic_iff.1 h1) (not_le.2 hu)
  · intro t ht htop
    obtain ⟨k, hk⟩ : ∃ k, k ∉ t := by
      by_contra hno
      exact absurd htop (not_lt.2 fun k _ => not_not.1 fun h1 => hno ⟨k, h1⟩)
    refine ⟨k, fun e => hk ?_⟩
    have h1 : (1 : H) ∈ t := ht (LowerSet.mem_Iic_iff.2 le_rfl)
    have h2 := mem_cutAction hle (a := k) h1
    rwa [e, mul_one] at h2

/-- **A left-orderable group with a law is locally indicable.** -/
theorem locallyIndicable_of_law {L : Type*} [Group L] (hL : LeftOrderable L) {w : FreeGroup ℕ} (hw : w ≠ 1) (h : IsLaw L w) :
    LocallyIndicable L := by
  intro H hfg hne
  haveI : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hfg
  obtain ⟨g, hg⟩ : ∃ g : H, g ≠ 1 := by
    by_contra hno
    refine hne (le_bot_iff.1 fun x hx => ?_)
    have h1 : (⟨x, hx⟩ : H) = 1 := not_not.1 fun h2 => hno ⟨_, h2⟩
    exact Subgroup.mem_bot.2 (congrArg Subtype.val h1)
  have hH : LeftOrderable H := by
    obtain ⟨i, hle⟩ := hL
    exact ⟨LinearOrder.lift' (fun x : H => (x : L)) Subtype.val_injective, fun a b c hbc => hle a b c hbc⟩
  refine exists_hom_int_of_leftOrderable hH hw (fun x => ?_) hg
  apply Subtype.val_injective
  have h1 : (H.subtype).comp (FreeGroup.lift x) = FreeGroup.lift fun n => (x n : L) :=
    FreeGroup.ext_hom _ _ fun n => (congrArg H.subtype FreeGroup.lift_apply_of).trans FreeGroup.lift_apply_of.symm
  exact (DFunLike.congr_fun h1 w).trans (h _)

end GroupApproximation.OrderableLaws

import GroupApproximation.Tiles.CompletionStatement
import GroupApproximation.Tiles.FiniteKernel
import GroupApproximation.Tiles.ModularGroup
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# How many elements must be added to get a tile?  The answers

The proofs of the statements in `CompletionStatement.lean`.  The first statement follows from the lower bound
`le_of_completesWith` in `FiniteKernel.lean`.  The other four follow from `completionNumber_eq_card_ker`: let `π : G → Q`
be a surjective homomorphism with a finite kernel, and let `Q` have many independent directions and at least three
elements.  Then the completion number of `G` is the order of the kernel.

`completionNumber_le_iff` and `completionNumber_eq_top_iff` say that `completionNumber G` is what its name says: the
smallest number of elements that is always enough, and `∞` if there is none.
-/

set_option autoImplicit false

open Function

namespace GroupApproximation.Tiles

theorem CompletesWith.mono {G : Type*} [Group G] {m n : ℕ} (h : CompletesWith G m) (hmn : m ≤ n) :
    CompletesWith G n := by
  intro F hF
  obtain ⟨T, h1, h2, h3⟩ := h F hF
  exact ⟨T, h1, by omega, h3⟩

theorem le_completionNumber {G : Type*} [Group G] {n : ℕ} (h : ∀ m, CompletesWith G m → n ≤ m) :
    (n : ℕ∞) ≤ completionNumber G := by
  unfold completionNumber
  refine le_sInf ?_
  rintro k ⟨m, rfl, hm⟩
  exact Nat.cast_le.2 (h m hm)

/-- `n` additional elements are always enough if and only if the completion number is at most `n`. -/
theorem completionNumber_le_iff {G : Type*} [Group G] {n : ℕ} :
    completionNumber G ≤ n ↔ CompletesWith G n := by
  constructor
  · intro h
    by_contra hn
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ completionNumber G := le_completionNumber fun m hm => by
      by_contra hlt
      exact hn (hm.mono (by omega))
    have h2 : n + 1 ≤ n := Nat.cast_le.1 (h1.trans h)
    omega
  · intro h
    unfold completionNumber
    exact sInf_le ⟨n, rfl, h⟩

/-- The completion number is `∞` if and only if no fixed number of additional elements is always enough. -/
theorem completionNumber_eq_top_iff {G : Type*} [Group G] :
    completionNumber G = ⊤ ↔ ∀ n, ¬ CompletesWith G n := by
  constructor
  · intro h n hn
    have h1 := completionNumber_le_iff.2 hn
    rw [h] at h1
    exact ENat.coe_ne_top n (top_le_iff.1 h1)
  · intro h
    unfold completionNumber
    refine sInf_eq_top.2 ?_
    rintro k ⟨m, rfl, hm⟩
    exact (h m hm).elim

theorem completionNumber_eq {G : Type*} [Group G] {n : ℕ} (h : CompletesWith G n)
    (h' : ∀ m, CompletesWith G m → n ≤ m) : completionNumber G = n :=
  le_antisymm (completionNumber_le_iff.2 h) (le_completionNumber h')

/-- **A finite normal subgroup costs at least its order.** -/
theorem finiteNormalSubgroupsCostAtLeastTheirOrder : FiniteNormalSubgroupsCostAtLeastTheirOrder := by
  intro G _ K _ _ h
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hker : (QuotientGroup.mk' K).ker = K := QuotientGroup.ker_mk' K
  have hfin : Finite (QuotientGroup.mk' K).ker := by
    rw [hker]
    infer_instance
  refine le_completionNumber fun m hm => ?_
  have h1 := le_of_completesWith (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) ha hb hab hm
  rwa [hker] at h1

/-- **The upper bound**: `F` need not contain `1`. -/
theorem completesWith_card_ker {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (hπ : Surjective π) [Finite π.ker]
    {len : Q → ℕ} (hlen : ∀ b : Q, ∃ M, ∀ g, len g ≤ len (b * g) + M)
    (hD : ∀ B : Set Q, B.Finite → ∀ K, Nonempty (Directions len B K (Fin (Nat.card π.ker)))) :
    CompletesWith G (Nat.card π.ker) := by
  classical
  rintro F ⟨f, hf⟩
  obtain ⟨T, hFT, hT, hTile⟩ := exists_tile_of_ker π hπ hlen hD (F := F.image fun g => g * f⁻¹)
    (Finset.mem_image.2 ⟨f, hf, mul_inv_cancel f⟩)
  refine ⟨T.image fun t => t * f, fun g hg => ?_, ?_, hTile.image_mul_right f⟩
  · exact Finset.mem_image.2 ⟨g * f⁻¹, hFT (Finset.mem_image_of_mem _ hg), inv_mul_cancel_right g f⟩
  · have h1 : (T.image fun t => t * f).card ≤ T.card := Finset.card_image_le
    have h2 : (F.image fun g => g * f⁻¹).card ≤ F.card := Finset.card_image_le
    omega

/-- **The completion number is the order of the kernel.** -/
theorem completionNumber_eq_card_ker {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (hπ : Surjective π)
    [Finite π.ker] {len : Q → ℕ} (hlen : ∀ b : Q, ∃ M, ∀ g, len g ≤ len (b * g) + M)
    (hD : ∀ B : Set Q, B.Finite → ∀ K, Nonempty (Directions len B K (Fin (Nat.card π.ker)))) {a b : Q} (ha : a ≠ 1)
    (hb : b ≠ 1) (hab : a ≠ b) : completionNumber G = Nat.card π.ker :=
  completionNumber_eq (completesWith_card_ker π hπ hlen hD) fun _ hm => le_of_completesWith π hπ ha hb hab hm

/-! ### Free groups -/

theorem Free.norm_le {α : Type*} [DecidableEq α] (b : FreeGroup α) :
    ∃ M, ∀ g : FreeGroup α, g.norm ≤ (b * g).norm + M := by
  refine ⟨b.norm, fun g => ?_⟩
  have h := FreeGroup.norm_mul_le b⁻¹ (b * g)
  rw [inv_mul_cancel_left, FreeGroup.norm_inv_eq] at h
  omega

/-- A surjective homomorphism with a finite kernel onto a free group that is not abelian. -/
theorem completionNumber_of_free {G α : Type*} [Group G] [Nontrivial α] (π : G →* FreeGroup α) (hπ : Surjective π)
    [Finite π.ker] : completionNumber G = Nat.card π.ker := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact completionNumber_eq_card_ker π hπ Free.norm_le
    (fun B hB K => Free.exists_directions (a := a) (b := b) (Ne.symm hab) hB K _)
    (FreeGroup.of_ne_one a) (FreeGroup.of_ne_one b) fun h => hab (FreeGroup.of_injective h)

theorem card_ker_id (Q : Type*) [Group Q] : Nat.card (MonoidHom.id Q).ker = 1 := by
  rw [MonoidHom.ker_id]
  exact Nat.card_unique

theorem freeGroupsNeedOne : FreeGroupsNeedOne := by
  intro α _
  have hfin : Finite (MonoidHom.id (FreeGroup α)).ker :=
    Nat.finite_of_card_ne_zero (by rw [card_ker_id]; exact one_ne_zero)
  rw [completionNumber_of_free (MonoidHom.id (FreeGroup α)) surjective_id, card_ker_id, Nat.cast_one]

theorem finiteFactorsCostTheirOrder : FiniteFactorsCostTheirOrder := by
  intro K _ _
  let e : (MonoidHom.fst (FreeGroup (Fin 2)) K).ker ≃ K :=
    { toFun := fun x => x.1.2
      invFun := fun k => ⟨(1, k), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (MonoidHom.mem_ker.1 x.2).symm rfl)
      right_inv := fun _ => rfl }
  have hfin : Finite (MonoidHom.fst (FreeGroup (Fin 2)) K).ker := Finite.of_equiv K e.symm
  rw [completionNumber_of_free (MonoidHom.fst (FreeGroup (Fin 2)) K) Prod.fst_surjective, Nat.card_congr e]

/-! ### The modular group -/

theorem Modular.upper_ne {m n : ℤ} (h : m ≠ n) :
    ((Modular.upper m : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ≠
      (Modular.upper n : Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  intro e
  have h1 := QuotientGroup.eq.1 e
  obtain ⟨r, -, -, h01, -, -⟩ := Modular.of_mem_center h1
  rw [Modular.upper_inv, Modular.upper_mul_zero] at h01
  have h2 : n + -m * 1 = 0 := h01
  omega

theorem Modular.upper_zero : Modular.upper 0 = 1 :=
  Modular.ext_entries rfl rfl rfl rfl

/-- A surjective homomorphism with a finite kernel onto `PSL₂(ℤ)`. -/
theorem completionNumber_of_modular {G : Type*} [Group G]
    (π : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) (hπ : Surjective π) [Finite π.ker] :
    completionNumber G = Nat.card π.ker := by
  have h1 := Modular.upper_ne (m := 1) (n := 0) (by omega)
  have h2 := Modular.upper_ne (m := 2) (n := 0) (by omega)
  rw [Modular.upper_zero] at h1 h2
  exact completionNumber_eq_card_ker π hπ Modular.len_le (fun B hB K => Modular.exists_directions hB K _) h1 h2
    (Modular.upper_ne (by omega))

/-- **The completion number of `SL₂(ℤ)` is `2`.** -/
theorem modularGroupNeedsTwo : ModularGroupNeedsTwo := by
  have hcard : Nat.card
      (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))).ker = 2 := by
    rw [QuotientGroup.ker_mk']
    exact Modular.card_center
  have hfin : Finite (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))).ker :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact two_ne_zero)
  have h := completionNumber_of_modular (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)))
    (QuotientGroup.mk'_surjective _)
  rw [hcard] at h
  exact h

/-- **The completion number of `PSL₂(ℤ)` is `1`.** -/
theorem projectiveModularGroupNeedsOne : ProjectiveModularGroupNeedsOne := by
  have hfin : Finite (MonoidHom.id (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)).ker :=
    Nat.finite_of_card_ne_zero (by rw [card_ker_id]; exact one_ne_zero)
  have h := completionNumber_of_modular (MonoidHom.id (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)) surjective_id
  rw [card_ker_id, Nat.cast_one] at h
  exact h

end GroupApproximation.Tiles

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.Acylindrical
public import BelegradekQuestion82.Nontrivial
public import BelegradekQuestion82.Regular
public import BelegradekQuestion82.Tower
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# The answer to Belegradek's Question 8.2

`main_result`: there is a countable group `G` with `H²_b(G; ℓ²(G)) ≠ 0`, for real and for complex
coefficients, that is not acylindrically hyperbolic.

Start with `C * ⟨t⟩`, where `C` has order three, and embed it by `exists_tower` into a countable
group `G` in which every element has finite order or is conjugate to its square. By
`not_isAcylindricallyHyperbolic` the group `G` is not acylindrically hyperbolic. The orientation of
the triples in `C`, times a vector of `ℓ²(G)` that is invariant under `C`, is a bounded cocycle of
`C`. It extends to `C * ⟨t⟩` and to `G`, and by `TreeData.eq_zero_of_coboundary` the result is not
the coboundary of a bounded cochain.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter Topology

/-! ## From functions of three variables to cochains -/

theorem inCreg_of_isCoc (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [Countable G] {B : ℝ}
    {F : G → G → G → L2 𝕜 G} (hF : IsCoc (leftReg 𝕜 G) B F)
    (hne : ∀ (b : G → G → L2 𝕜 G) (C : ℝ), (∀ x y, ‖b x y‖ ≤ C) →
      (∀ k x y, b (k * x) (k * y) = leftReg 𝕜 G k (b x y)) →
        ¬ ∀ x y z, F x y z = b y z - b x z + b x y) : InCreg 𝕜 G := by
  refine ⟨inferInstance, fun g => F (g 0) (g 1) (g 2), ⟨?_, B, fun g => hF.bound _ _ _⟩, ?_, ?_⟩
  · intro k g y
    change F (k * g 0) (k * g 1) (k * g 2) (k * y) = F (g 0) (g 1) (g 2) y
    rw [hF.equiv, leftReg_apply, inv_mul_cancel_left]
  · funext g
    have p₂ : (-1 : ℤ) ^ 2 = 1 := by norm_num
    have p₃ : (-1 : ℤ) ^ 3 = -1 := by norm_num
    rw [coboundary, Fin.sum_univ_four]
    change (-1 : ℤ) ^ 0 • F (g 1) (g 2) (g 3) + (-1 : ℤ) ^ 1 • F (g 0) (g 2) (g 3) +
      (-1 : ℤ) ^ 2 • F (g 0) (g 1) (g 3) + (-1 : ℤ) ^ 3 • F (g 0) (g 1) (g 2) = 0
    rw [pow_zero, pow_one, p₂, p₃, one_smul, one_smul, neg_smul, neg_smul, one_smul, one_smul,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hF.cocycle _ _ _ _
  · rintro b ⟨hb, C, hC⟩ hbF
    refine hne (fun x y => b ![x, y]) C (fun x y => hC _) ?_ ?_
    · intro k x y
      refine lp.ext (funext fun z => ?_)
      have h1 := hb k ![x, y] (k⁻¹ * z)
      have h2 : (fun i => k * ![x, y] i) = ![k * x, k * y] := by
        funext i
        fin_cases i <;> rfl
      rw [mul_inv_cancel_left, h2] at h1
      rw [leftReg_apply]
      exact h1
    · intro x y z
      have p₂ : (-1 : ℤ) ^ 2 = 1 := by norm_num
      have h1 := congrFun hbF ![x, y, z]
      rw [coboundary, Fin.sum_univ_three] at h1
      have e₀ : (fun j => (![x, y, z] : Fin 3 → G) ((0 : Fin 3).succAbove j)) = ![y, z] := by
        funext i
        fin_cases i <;> rfl
      have e₁ : (fun j => (![x, y, z] : Fin 3 → G) ((1 : Fin 3).succAbove j)) = ![x, z] := by
        funext i
        fin_cases i <;> rfl
      have e₂ : (fun j => (![x, y, z] : Fin 3 → G) ((2 : Fin 3).succAbove j)) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [e₀, e₁, e₂] at h1
      change (-1 : ℤ) ^ 0 • b ![y, z] + (-1 : ℤ) ^ 1 • b ![x, z] + (-1 : ℤ) ^ 2 • b ![x, y] =
        F x y z at h1
      rw [pow_zero, pow_one, p₂, one_smul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg] at h1
      exact h1.symm

/-! ## The cocycle on the group of order three -/

/-- The orientation of a triple in `ℤ/3`. -/
def orient (x y z : ZMod 3) : ℤ :=
  if y = x + 1 ∧ z = y + 1 then 1 else if x = y + 1 ∧ y = z + 1 then -1 else 0

theorem orient_add : ∀ k x y z, orient (k + x) (k + y) (k + z) = orient x y z := by decide

theorem orient_swap01 : ∀ x y z, orient y x z = -orient x y z := by decide

theorem orient_swap12 : ∀ x y z, orient x z y = -orient x y z := by decide

theorem orient_cocycle : ∀ w x y z,
    orient x y z - orient w y z + orient w x z - orient w x y = 0 := by decide

theorem orient_cases : ∀ x y z, orient x y z = 0 ∨ orient x y z = 1 ∨ orient x y z = -1 := by
  decide

theorem orient_one : orient 0 1 2 = 1 := by decide

/-- The group of order three. -/
abbrev Cyc : Type := Multiplicative (ZMod 3)

theorem isCoc_orient {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (ρ : Cyc →* (V ≃ₗᵢ[𝕜] V)) {m : V} (hm : ∀ k, ρ k m = m) :
    IsCoc ρ ‖m‖ fun x y z : Cyc => orient x.toAdd y.toAdd z.toAdd • m where
  equiv k x y z := by
    rw [toAdd_mul, toAdd_mul, toAdd_mul, orient_add, map_zsmul, hm]
  swap01 x y z := by
    rw [orient_swap01 x.toAdd y.toAdd z.toAdd, neg_smul]
  swap12 x y z := by
    rw [orient_swap12 x.toAdd y.toAdd z.toAdd, neg_smul]
  cocycle w x y z := by
    rw [← sub_smul, ← add_smul, ← sub_smul, orient_cocycle, zero_smul]
  bound x y z := by
    rcases orient_cases x.toAdd y.toAdd z.toAdd with h | h | h
    · rw [h, zero_smul, norm_zero]
      exact norm_nonneg m
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul, norm_neg]

/-! ## The free product with an infinite cyclic group -/

/-- The free product of the group of order three and an infinite cyclic group. -/
abbrev Start : Type :=
  HNNExtension Cyc ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup Cyc))

theorem toSubgroup_bot (u : ℤˣ) :
    HNNExtension.toSubgroup (⊥ : Subgroup Cyc) ⊥ u = ⊥ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact HNNExtension.toSubgroup_one _ _
  · exact HNNExtension.toSubgroup_neg_one _ _

/-- The tree of the free product. -/
noncomputable def startTree :
    TreeData (HNNExtension.of : Cyc →* Start) (Edge (⊥ : Subgroup Cyc) ⊥) :=
  hnnTree _ (fun _ => 1) fun u => by rw [toSubgroup_bot, Subgroup.zpowers_one_eq_bot]

theorem startTree_s_const (g : Start) (i k : ℤ) : startTree.s g i = startTree.s g k := by
  rw [TreeData.s]
  cases startTree.E g with
  | inl a => rfl
  | inr e =>
    change e.2.out * 1 ^ i = e.2.out * 1 ^ k
    rw [one_zpow, one_zpow]

theorem startTree_E_pow (n : ℕ) :
    startTree.E (HNNExtension.t ^ (n + 1)) = Sum.inr ⟨1, QuotientGroup.mk 1⟩ := by
  have h := firstStep_pow (MulEquiv.refl (⊥ : Subgroup Cyc)) 1 n
  rw [Units.val_one, zpow_one] at h
  exact h

theorem startTree_E_pow_inv (n : ℕ) :
    startTree.E (HNNExtension.t ^ (n + 1))⁻¹ = Sum.inr ⟨-1, QuotientGroup.mk 1⟩ := by
  have h := firstStep_pow (MulEquiv.refl (⊥ : Subgroup Cyc)) (-1) n
  rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_pow] at h
  exact h

theorem startTree_s_of_E {g : Start} {u : ℤˣ}
    (h : startTree.E g = Sum.inr ⟨u, QuotientGroup.mk 1⟩) : startTree.s g = startTree.s 1 := by
  have h1 : startTree.s 1 = fun _ => 1 := by
    have h2 := startTree.s_base 1
    rwa [map_one] at h2
  have h3 : (QuotientGroup.mk 1 :
      Cyc ⧸ HNNExtension.toSubgroup (⊥ : Subgroup Cyc) ⊥ (-u)).out = 1 := by
    have h4 := (toSubgroup_bot (-u)).le (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk
      1 : Cyc ⧸ HNNExtension.toSubgroup (⊥ : Subgroup Cyc) ⊥ (-u))))
    rwa [Subgroup.mem_bot, mul_one, inv_eq_one] at h4
  rw [h1, TreeData.s, h]
  funext i
  change (QuotientGroup.mk 1 :
      Cyc ⧸ HNNExtension.toSubgroup (⊥ : Subgroup Cyc) ⊥ (-u)).out * 1 ^ i = 1
  rw [h3, one_zpow, one_mul]

theorem pow_t_injective : Function.Injective fun n : ℕ => (HNNExtension.t : Start) ^ (n + 1) := by
  have h : ¬ IsOfFinOrder (HNNExtension.t : Start) := by
    intro h
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n =>
      have h1 := startTree_E_pow n
      have h2 := startTree.E_base 1
      rw [map_one] at h2
      rw [h, h2] at h1
      exact absurd h1 (by simp)
  intro n m e
  exact Nat.succ_injective (injective_pow_iff_not_isOfFinOrder.2 h e)

/-! ## The answer -/

theorem inCreg_of_extends (𝕜 : Type) [RCLike 𝕜] {G : Type} [Group G] [Countable G]
    {j : Start →* G} (hj : Extends j) : InCreg 𝕜 G := by
  classical
  have hinj : Function.Injective fun a : Cyc => j (HNNExtension.of a) :=
    hj.injective.comp (HNNExtension.of_injective (φ := MulEquiv.refl (⊥ : Subgroup Cyc)))
  let m : L2 𝕜 G := ∑ a : Cyc, lp.single 2 (j (HNNExtension.of a)) (1 : 𝕜)
  have hm : ∀ k : Cyc, ((leftReg 𝕜 G).comp j).comp HNNExtension.of k m = m := by
    intro k
    change leftReg 𝕜 G (j (HNNExtension.of k)) m = m
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun a => ?_
    rw [leftReg_single, ← map_mul, ← map_mul]
    rfl
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 : m (j (HNNExtension.of 1)) = 1 := by
      change (∑ a : Cyc, (lp.single 2 (j (HNNExtension.of a)) (1 : 𝕜) : L2 𝕜 G))
        (j (HNNExtension.of 1)) = 1
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single 1]
      · exact lp.single_apply_self 2 _ _
      · intro a _ ha
        exact lp.single_apply_ne 2 _ _ fun e => ha (hinj e.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨F₁, hF₁, hres₁, hvan⟩ := startTree.extend ((leftReg 𝕜 G).comp j) (isCoc_orient _ hm)
  obtain ⟨F, hF, hres⟩ := hj.extend 𝕜 (L2 𝕜 G) (leftReg 𝕜 G) _ F₁ hF₁
  refine inCreg_of_isCoc 𝕜 hF fun b C hbC hbeq hb => ?_
  have h1 := startTree.eq_zero_of_coboundary startTree_s_const startTree_E_pow startTree_E_pow_inv
    (fun a h => absurd (show (-1 : ℤˣ) = 1 from congrArg Sigma.fst h) (by decide))
    (fun n => startTree_s_of_E (startTree_E_pow n))
    (fun n => startTree_s_of_E (startTree_E_pow_inv n)) ((leftReg 𝕜 G).comp j) hF₁ hvan
    (fun u v => tendsto_inner_leftReg 𝕜 (hj.injective.comp pow_t_injective) u v)
    (b := fun x y => b (j x) (j y)) (fun x y => hbC _ _)
    (fun k x y => by
      change b (j (k * x)) (j (k * y)) = leftReg 𝕜 G (j k) (b (j x) (j y))
      rw [map_mul, map_mul, hbeq])
    (fun x y z => by rw [← hres, hb])
    (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
  rw [hres₁, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, orient_one, one_smul] at h1
  exact hm0 h1

/-- **The answer to Belegradek's Question 8.2 is no.** There is a group in the class `C_reg` of Monod
and Shalom, that is, a countable group `G` with `H²_b(G; ℓ²(G)) ≠ 0`, that is not acylindrically
hyperbolic. One and the same group works for real and for complex coefficients. -/
theorem main_result : ∃ (G : Type) (_ : Group G),
    InCreg ℝ G ∧ InCreg ℂ G ∧ ¬ IsAcylindricallyHyperbolic G := by
  haveI : Countable Start := countable_hnn _
  obtain ⟨G, _, _, j, hj, hG⟩ := exists_tower Start
  exact ⟨G, inferInstance, inCreg_of_extends ℝ hj, inCreg_of_extends ℂ hj,
    not_isAcylindricallyHyperbolic hG⟩

end BelegradekQuestion82

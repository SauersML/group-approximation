/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Defs

/-!
# Separating elements from subgroups

LERF passes to subgroups and to finite extensions; subgroups are separated by homomorphisms to
finite groups; the subgroup `D ⟨s⟩` for an element `s` that normalizes `D`.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

variable {Γ Δ : Type} [Group Γ] [Group Δ]

/-- A subgroup has finite index if a map to a finite type distinguishes its cosets. -/
theorem finiteIndex_of_map {α : Type} [Finite α] (K : Subgroup Γ) (Φ : Γ → α)
    (h : ∀ p q, Φ p = Φ q → p⁻¹ * q ∈ K) : K.FiniteIndex := by
  have : Finite (Γ ⧸ K) := by
    refine Finite.of_injective (fun c : Γ ⧸ K => Φ c.out) fun c d hcd => ?_
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d]
    exact QuotientGroup.eq.2 (h _ _ hcd)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem fg_map (f : Γ →* Δ) {H : Subgroup Γ} (hH : H.FG) : (H.map f).FG := by
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).1 hH
  exact (Subgroup.fg_iff _).2 ⟨f '' S, (MonoidHom.map_closure f S).symm, hS.image f⟩

/-- LERF passes along injective homomorphisms. -/
theorem IsLERF.of_injective (f : Γ →* Δ) (hf : Function.Injective f) (h : IsLERF Δ) :
    IsLERF Γ := by
  intro H hH g hg
  obtain ⟨K, hK, hHK, hgK⟩ := h (H.map f) (fg_map f hH) (f g)
    fun h' => hg ((Subgroup.mem_map_iff_mem hf).1 h')
  have hK' : Finite (Δ ⧸ K) := Subgroup.finiteIndex_iff_finite_quotient.1 hK
  refine ⟨K.comap f, finiteIndex_of_map _ (fun p => (f p : Δ ⧸ K)) fun p q hpq => ?_,
    Subgroup.map_le_iff_le_comap.1 hHK, hgK⟩
  have h1 := QuotientGroup.eq.1 hpq
  rw [Subgroup.mem_comap, map_mul, map_inv]
  exact h1

theorem finiteIndex_subgroupOf (H K₀ : Subgroup Γ) (hK₀ : K₀.FiniteIndex) :
    (K₀.subgroupOf H).FiniteIndex := by
  have : Finite (Γ ⧸ K₀) := Subgroup.finiteIndex_iff_finite_quotient.1 hK₀
  exact finiteIndex_of_map _ (fun h : H => ((h : Γ) : Γ ⧸ K₀)) fun p q hpq =>
    Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 hpq)

/-- The intersection of a finitely generated subgroup with one of finite index is finitely
generated. -/
theorem fg_subgroupOf {H : Subgroup Γ} (hH : H.FG) (K₀ : Subgroup Γ) (hK₀ : K₀.FiniteIndex) :
    (H.subgroupOf K₀).FG := by
  have h1 : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  have h2 : (K₀.subgroupOf H).FiniteIndex := finiteIndex_subgroupOf H K₀ hK₀
  have h4 : Group.FG (K₀.subgroupOf H) := Subgroup.fg_of_index_ne_zero _
  let j : (K₀.subgroupOf H) →* K₀ :=
    { toFun := fun p => ⟨p.1.1, Subgroup.mem_subgroupOf.1 p.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h5 : (⊤ : Subgroup (K₀.subgroupOf H)).map j = H.subgroupOf K₀ := by
    ext p
    constructor
    · rintro ⟨q, -, rfl⟩
      exact Subgroup.mem_subgroupOf.2 q.1.2
    · intro hp
      exact ⟨⟨⟨p.1, Subgroup.mem_subgroupOf.1 hp⟩, Subgroup.mem_subgroupOf.2 p.2⟩, trivial, rfl⟩
  rw [← h5]
  exact fg_map j (Group.fg_def.1 h4)

/-- LERF passes from a subgroup of finite index to the whole group. -/
theorem IsLERF.of_finiteIndex (K₀ : Subgroup Γ) (hK₀ : K₀.FiniteIndex) (h : IsLERF K₀) :
    IsLERF Γ := by
  intro H hH x hx
  have hfg : (H.subgroupOf K₀).FG := fg_subgroupOf hH K₀ hK₀
  have key : ∀ y : H, ∃ K : Subgroup K₀, K.FiniteIndex ∧ H.subgroupOf K₀ ≤ K ∧
      ∀ hy : (y : Γ)⁻¹ * x ∈ K₀, (⟨(y : Γ)⁻¹ * x, hy⟩ : K₀) ∉ K := by
    intro y
    by_cases hk : (y : Γ)⁻¹ * x ∈ K₀
    · obtain ⟨K, h1, h2, h3⟩ := h _ hfg ⟨(y : Γ)⁻¹ * x, hk⟩ fun h' => hx (by
        have := H.mul_mem y.2 (Subgroup.mem_subgroupOf.1 h')
        rwa [mul_inv_cancel_left] at this)
      exact ⟨K, h1, h2, fun _ => h3⟩
    · exact ⟨⊤, inferInstance, le_top, fun h' => absurd h' hk⟩
  have hfin : Finite (H ⧸ K₀.subgroupOf H) :=
    Subgroup.finiteIndex_iff_finite_quotient.1 (finiteIndex_subgroupOf H K₀ hK₀)
  choose Kc h1 h2 h3 using fun c : H ⧸ K₀.subgroupOf H => key c.out
  have hK : (⨅ c, Kc c).FiniteIndex := Subgroup.finiteIndex_iInf h1
  have hK' : ((⨅ c, Kc c).map K₀.subtype).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK.index_ne_zero hK₀.index_ne_zero⟩
  have hN : ((⨅ c, Kc c).map K₀.subtype).normalCore.FiniteIndex := inferInstance
  refine ⟨H ⊔ ((⨅ c, Kc c).map K₀.subtype).normalCore, Subgroup.finiteIndex_of_le le_sup_right,
    le_sup_left, fun hmem => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hmem
  obtain ⟨z', hz', rfl⟩ := Subgroup.normalCore_le _ hz
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K₀.subgroupOf H) (⟨y, hy⟩ : H)
  have hkK : ((k : H) : Γ) ∈ K₀ := Subgroup.mem_subgroupOf.1 k.2
  have hout : (((⟨y, hy⟩ : H) : H ⧸ K₀.subgroupOf H).out : Γ) = y * ((k : H) : Γ) :=
    congrArg Subtype.val hk
  have e : ((((⟨y, hy⟩ : H) : H ⧸ K₀.subgroupOf H).out : Γ))⁻¹ * (y * K₀.subtype z') =
      ((k : H) : Γ)⁻¹ * (z' : Γ) := by
    rw [hout, Subgroup.subtype_apply]; group
  have hmem' : ((((⟨y, hy⟩ : H) : H ⧸ K₀.subgroupOf H).out : Γ))⁻¹ * (y * K₀.subtype z') ∈ K₀ := by
    rw [e]; exact K₀.mul_mem (K₀.inv_mem hkK) z'.2
  refine h3 ((⟨y, hy⟩ : H) : H ⧸ K₀.subgroupOf H) hmem' ?_
  have e' : (⟨_, hmem'⟩ : K₀) = (⟨((k : H) : Γ), hkK⟩ : K₀)⁻¹ * z' := Subtype.ext e
  rw [e']
  refine Subgroup.mul_mem _ (Subgroup.inv_mem _ (h2 _ (Subgroup.mem_subgroupOf.2 (k : H).2))) ?_
  exact Subgroup.mem_iInf.1 hz' _

/-- Separation by a homomorphism to a finite group. -/
theorem sep_finite [Finite Δ] (f : Γ →* Δ) (H : Subgroup Γ) (g : Γ) (hg : ∀ h ∈ H, f h ≠ f g) :
    ∃ K : Subgroup Γ, K.FiniteIndex ∧ H ≤ K ∧ g ∉ K := by
  refine ⟨(H.map f).comap f, finiteIndex_of_map _ f fun p q hpq => ?_,
    Subgroup.map_le_iff_le_comap.1 le_rfl, ?_⟩
  · rw [Subgroup.mem_comap, map_mul, map_inv, hpq, inv_mul_cancel]
    exact Subgroup.one_mem _
  · rintro ⟨h, hh, e⟩
    exact hg h hh e

theorem zpow_conj_mem {D : Subgroup Γ} {s : Γ} (h1 : ∀ d ∈ D, s * d * s⁻¹ ∈ D)
    (h2 : ∀ d ∈ D, s⁻¹ * d * s ∈ D) (n : ℤ) : ∀ d ∈ D, s ^ n * d * s ^ (-n) ∈ D := by
  induction n using Int.induction_on with
  | zero => intro d hd; simpa using hd
  | succ n ih =>
    intro d hd
    have e : s ^ ((n : ℤ) + 1) * d * s ^ (-((n : ℤ) + 1)) =
        s * (s ^ (n : ℤ) * d * s ^ (-(n : ℤ))) * s⁻¹ := by group
    rw [e]
    exact h1 _ (ih d hd)
  | pred n ih =>
    intro d hd
    have e : s ^ (-(n : ℤ) - 1) * d * s ^ (-(-(n : ℤ) - 1)) =
        s⁻¹ * (s ^ (-(n : ℤ)) * d * s ^ (-(-(n : ℤ)))) * s := by group
    rw [e]
    exact h2 _ (ih d hd)

/-- The subgroup `D ⟨s⟩`, for `s` that normalizes `D`. -/
def adj (D : Subgroup Γ) (s : Γ) (h1 : ∀ d ∈ D, s * d * s⁻¹ ∈ D)
    (h2 : ∀ d ∈ D, s⁻¹ * d * s ∈ D) : Subgroup Γ where
  carrier := {g | ∃ n : ℤ, g * s ^ (-n) ∈ D}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro g h ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have e : g * h * s ^ (-(n + m)) =
        g * s ^ (-n) * (s ^ n * (h * s ^ (-m)) * s ^ (-n)) := by group
    rw [e]
    exact D.mul_mem hn (zpow_conj_mem h1 h2 n _ hm)
  inv_mem' := by
    rintro g ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have e : g⁻¹ * s ^ (-(-n)) = s ^ (-n) * (g * s ^ (-n))⁻¹ * s ^ (-(-n)) := by group
    rw [e]
    exact zpow_conj_mem h1 h2 (-n) _ (D.inv_mem hn)

section Adj

variable {D : Subgroup Γ} {s : Γ} {h1 : ∀ d ∈ D, s * d * s⁻¹ ∈ D} {h2 : ∀ d ∈ D, s⁻¹ * d * s ∈ D}

theorem mem_adj {g : Γ} : g ∈ adj D s h1 h2 ↔ ∃ n : ℤ, g * s ^ (-n) ∈ D := Iff.rfl

theorem le_adj {d : Γ} (hd : d ∈ D) : d ∈ adj D s h1 h2 := ⟨0, by simpa using hd⟩

theorem self_mem_adj : s ∈ adj D s h1 h2 := ⟨1, by simp⟩

theorem mem_adj_of_mul {g : Γ} (n : ℤ) (h : g * s ^ (-n) ∈ D) : g ∈ adj D s h1 h2 := ⟨n, h⟩

end Adj

end BltQuestion86

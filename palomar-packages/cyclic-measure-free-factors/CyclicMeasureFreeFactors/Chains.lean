/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chains in the Cayley graph of a free group

Let the free group on `β` act on `X`. The edges of its graph are the pairs `(s, x)` in `β × X`; the edge
`(s, x)` goes from `x` to `s x`. The boundary of an edge is `[s x] - [x]`.

* `chain γ x` is the chain of the path from `x` to `γ x`; for the action on the group itself and `x = 1` it
  is the Fox derivative of `γ`.
* `boundary_injective`: for a free action the graph is a forest, that is, the boundary map is injective.
* `exists_coset_ne_zero`: for an element `g` of infinite order the image of `chain g 1` in the chains
  on the left cosets of `⟨g⟩` is not `0`. So some edge is used by the line of `g` more often in one
  direction than in the other. This needs no cyclically reduced words.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open Finsupp

variable {k : Type*} [Field k] {β : Type*} {X : Type*} [MulAction (FreeGroup β) X]

variable (k β X) in
/-- The boundary map of the graph of an action. -/
noncomputable def boundary : (β × X →₀ k) →ₗ[k] X →₀ k :=
  linearCombination k fun e => single (FreeGroup.of e.1 • e.2) 1 - single e.2 1

@[simp]
theorem boundary_single (e : β × X) :
    boundary k β X (single e 1) = single (FreeGroup.of e.1 • e.2) 1 - single e.2 1 := by
  simp [boundary]

variable (k X) in
/-- A generator moves a point and adds the edge to a chain. -/
noncomputable def stepPerm (s : β) : Equiv.Perm (X × (β × X →₀ k)) where
  toFun z := (FreeGroup.of s • z.1, z.2 + single (s, z.1) 1)
  invFun z := ((FreeGroup.of s)⁻¹ • z.1, z.2 - single (s, (FreeGroup.of s)⁻¹ • z.1) 1)
  left_inv z := by simp
  right_inv z := by simp

variable (k X) in
/-- The action of the free group on points with chains. -/
noncomputable def walk : FreeGroup β →* Equiv.Perm (X × (β × X →₀ k)) := FreeGroup.lift (stepPerm k X)

variable (k) in
/-- The chain of the path from `x` to `γ x`. -/
noncomputable def chain (γ : FreeGroup β) (x : X) : β × X →₀ k := (walk k X γ (x, 0)).2

theorem walk_of (s : β) (z : X × (β × X →₀ k)) :
    walk k X (FreeGroup.of s) z = (FreeGroup.of s • z.1, z.2 + single (s, z.1) 1) := by
  rw [walk, FreeGroup.lift_apply_of]
  rfl

theorem walk_of_inv (s : β) (z : X × (β × X →₀ k)) :
    walk k X (FreeGroup.of s)⁻¹ z =
      ((FreeGroup.of s)⁻¹ • z.1, z.2 - single (s, (FreeGroup.of s)⁻¹ • z.1) 1) := by
  rw [map_inv, walk, FreeGroup.lift_apply_of]
  rfl

theorem walk_apply (γ : FreeGroup β) :
    ∀ (x : X) (c : β × X →₀ k), walk k X γ (x, c) = (γ • x, c + chain k γ x) := by
  induction γ using FreeGroup.induction_on with
  | one => intro x c; simp [chain]
  | of s => intro x c; simp [chain, walk_of]
  | inv_of s _ =>
    intro x c
    show walk k X (FreeGroup.of s)⁻¹ (x, c) =
      ((FreeGroup.of s)⁻¹ • x, c + (walk k X (FreeGroup.of s)⁻¹ (x, 0)).2)
    rw [walk_of_inv, walk_of_inv]
    refine Prod.ext rfl ?_
    show c - single (s, (FreeGroup.of s)⁻¹ • x) 1 = c + (0 - single (s, (FreeGroup.of s)⁻¹ • x) 1)
    rw [zero_sub, sub_eq_add_neg]
  | mul a b ha hb =>
    intro x c
    have h : ∀ c : β × X →₀ k,
        walk k X (a * b) (x, c) = ((a * b) • x, c + chain k b x + chain k a (b • x)) := by
      intro c
      rw [map_mul, Equiv.Perm.mul_apply, hb, ha, mul_smul]
    have h0 : chain k (a * b) x = chain k b x + chain k a (b • x) := by
      show (walk k X (a * b) (x, 0)).2 = _
      rw [h 0, zero_add]
    rw [h c, h0, add_assoc]

theorem chain_mul (a b : FreeGroup β) (x : X) :
    chain k (a * b) x = chain k b x + chain k a (b • x) := by
  show (walk k X (a * b) (x, 0)).2 = _
  rw [map_mul, Equiv.Perm.mul_apply, walk_apply b, walk_apply a, zero_add]

@[simp]
theorem chain_one (x : X) : chain k (1 : FreeGroup β) x = 0 := by
  simp [chain]

@[simp]
theorem chain_of (s : β) (x : X) : chain k (FreeGroup.of s) x = single (s, x) 1 := by
  show (walk k X (FreeGroup.of s) (x, 0)).2 = _
  rw [walk_of, zero_add]

theorem chain_inv (γ : FreeGroup β) (x : X) : chain k γ⁻¹ x = -chain k γ (γ⁻¹ • x) := by
  have h := chain_mul (k := k) γ γ⁻¹ x
  rw [mul_inv_cancel, chain_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The chain of the path from `x` to `γ x` has boundary `[γ x] - [x]`. -/
theorem boundary_chain (γ : FreeGroup β) :
    ∀ x : X, boundary k β X (chain k γ x) = single (γ • x) 1 - single x 1 := by
  induction γ using FreeGroup.induction_on with
  | one => intro x; simp
  | of s => intro x; simp
  | inv_of s h => intro x; rw [chain_inv, map_neg, h, smul_inv_smul, neg_sub]
  | mul a b ha hb => intro x; rw [chain_mul, map_add, ha, hb, mul_smul]; abel

/-- The chain of a power is the sum over the periods. -/
theorem chain_pow (g : FreeGroup β) (x : X) (n : ℕ) :
    chain k (g ^ n) x = ∑ i ∈ Finset.range n, chain k g (g ^ i • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', chain_mul, ih, Finset.sum_range_succ]

/-- Chains are mapped to chains by equivariant maps. -/
theorem mapDomain_chain {Y : Type*} [MulAction (FreeGroup β) Y] (F : Y → X)
    (hF : ∀ (γ : FreeGroup β) (y : Y), F (γ • y) = γ • F y) (γ : FreeGroup β) :
    ∀ y : Y, mapDomain (Prod.map id F) (chain k γ y) = chain k γ (F y) := by
  induction γ using FreeGroup.induction_on with
  | one => intro y; simp
  | of s => intro y; simp [mapDomain_single]
  | inv_of s h =>
    intro y
    have hneg : ∀ v : β × Y →₀ k,
        mapDomain (Prod.map id F) (-v) = -mapDomain (Prod.map id F) v := fun v =>
      map_neg (mapDomain.addMonoidHom (M := k) (Prod.map (id : β → β) F)) v
    rw [chain_inv, chain_inv, hneg, h, hF]
  | mul a b ha hb => intro y; rw [chain_mul, chain_mul, mapDomain_add, ha, hb, hF]

section Free

variable (hfree : ∀ (γ : FreeGroup β) (x : X), γ • x = x → γ = 1)

include hfree

/-- For a free action the value of a chain on an edge can be read off in the group. -/
theorem chain_apply (g w : FreeGroup β) (s : β) (x : X) :
    chain k g x (s, w • x) = chain k g (1 : FreeGroup β) (s, w) := by
  have hinj : Function.Injective (Prod.map (id : β → β) fun a : FreeGroup β => a • x) := by
    rintro ⟨s, a⟩ ⟨s', a'⟩ h
    have h1 : s = s' := congrArg Prod.fst h
    have h2 : a • x = a' • x := congrArg Prod.snd h
    have h3 : a'⁻¹ * a = 1 := hfree _ x (by rw [mul_smul, h2, inv_smul_smul])
    rw [h1, inv_mul_eq_one.1 h3]
  have h := mapDomain_chain (k := k) (fun a : FreeGroup β => a • x) (fun γ a => mul_smul γ a x) g 1
  simp only [one_smul] at h
  rw [← h]
  exact mapDomain_apply_of_injective hinj _ (s, w)

theorem exists_smul_of_chain_ne_zero {g : FreeGroup β} {s : β} {x z : X}
    (h : chain k g x (s, z) ≠ 0) :
    ∃ w : FreeGroup β, w • x = z ∧ chain k g (1 : FreeGroup β) (s, w) ≠ 0 := by
  have h1 := mapDomain_chain (k := k) (fun a : FreeGroup β => a • x) (fun γ a => mul_smul γ a x) g 1
  simp only [one_smul] at h1
  by_cases hz : ∃ w : FreeGroup β, w • x = z
  · obtain ⟨w, rfl⟩ := hz
    exact ⟨w, rfl, by rwa [chain_apply hfree] at h⟩
  · refine absurd ?_ h
    rw [← h1]
    refine mapDomain_of_notMem_range _ _ ?_
    rintro ⟨⟨s', w⟩, hw⟩
    exact hz ⟨w, congrArg Prod.snd hw⟩

/-- The graph of a free action of a free group is a forest. -/
theorem boundary_injective : Function.Injective (boundary k β X) := by
  classical
  let rep : X → X := fun x => (Quotient.mk (MulAction.orbitRel (FreeGroup β) X) x).out
  have hrep : ∀ x, ∃ w : FreeGroup β, w • rep x = x := by
    intro x
    have h : MulAction.orbitRel (FreeGroup β) X (rep x) x := Quotient.mk_out x
    exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Setoid.symm' _ h))
  choose w hw using hrep
  have hrep' : ∀ (γ : FreeGroup β) (x : X), rep (γ • x) = rep x := by
    intro γ x
    have h : (Quotient.mk (MulAction.orbitRel (FreeGroup β) X) (γ • x)) = Quotient.mk _ x :=
      Quotient.sound (MulAction.mem_orbit x γ)
    exact congrArg Quotient.out h
  have hw' : ∀ (γ : FreeGroup β) (x : X), w (γ • x) = γ * w x := by
    intro γ x
    have h1 : (γ * w x) • rep x = γ • x := by rw [mul_smul, hw]
    have h2 : w (γ • x) • rep x = γ • x := by
      have := hw (γ • x)
      rwa [hrep'] at this
    have h3 : (w (γ • x))⁻¹ * (γ * w x) = 1 :=
      hfree _ (rep x) (by rw [mul_smul, ← h2.trans h1.symm, inv_smul_smul])
    exact inv_mul_eq_one.1 h3
  let D : (X →₀ k) →ₗ[k] β × X →₀ k := linearCombination k fun x => chain k (w x) (rep x)
  have hD : ∀ e : β × X, D (boundary k β X (single e 1)) = single e 1 := by
    rintro ⟨s, x⟩
    rw [boundary_single, map_sub]
    simp only [D, linearCombination_single, one_smul]
    rw [hrep', hw', chain_mul, chain_of, hw, add_sub_cancel_left]
  have hDid : D.comp (boundary k β X) = LinearMap.id := by
    refine Finsupp.lhom_ext fun e b => ?_
    have h1 : (single e b : β × X →₀ k) = b • single e 1 := by simp
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1, map_smul, map_smul, hD]
  intro c c' h
  have h2 := congrArg D h
  have h3 : ∀ c, D (boundary k β X c) = c := fun c => by
    rw [← LinearMap.comp_apply, hDid, LinearMap.id_apply]
  rwa [h3, h3] at h2

end Free

/-- For an element `g` of infinite order the Fox derivative of `g` does not vanish on the left cosets of
`⟨g⟩`: there is an edge type `s` and a coset `a⟨g⟩` such that its coefficients there do not add up to `0`. -/
theorem exists_coset_ne_zero {g : FreeGroup β} (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) :
    ∃ (s : β) (a : FreeGroup β),
      mapDomain (Prod.map id (QuotientGroup.mk : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g))
        (chain k g (1 : FreeGroup β)) (s, QuotientGroup.mk a) ≠ 0 := by
  classical
  let π : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g := QuotientGroup.mk
  -- the exponent of `a` with respect to a representative of its coset
  have hn : ∀ a : FreeGroup β, ∃ n : ℤ, (π a).out * g ^ n = a := by
    intro a
    have h : π (π a).out = π a := QuotientGroup.out_eq' _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
    exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩
  choose n hn using hn
  have hπ : ∀ (a : FreeGroup β) (i : ℤ), π (a * g ^ i) = π a := by
    intro a i
    refine (QuotientGroup.eq.2 ?_).symm
    rw [inv_mul_cancel_left]
    exact Subgroup.mem_zpowers_iff.2 ⟨i, rfl⟩
  have hn' : ∀ (a : FreeGroup β) (i : ℤ), n (a * g ^ i) = n a + i := by
    intro a i
    have h1 := hn (a * g ^ i)
    rw [hπ] at h1
    have h2 : (π a).out * g ^ (n a + i) = a * g ^ i := by rw [zpow_add, ← mul_assoc, hn]
    have h3 : g ^ n (a * g ^ i) = g ^ (n a + i) := mul_left_cancel (h1.trans h2.symm)
    have h4 : g ^ (n (a * g ^ i) - (n a + i)) = 1 := by rw [zpow_sub, h3, mul_inv_cancel]
    have := hg _ h4
    omega
  let ψ : FreeGroup β → k := fun a => (n a : k)
  let Λ : β × FreeGroup β → k := fun e => ψ (FreeGroup.of e.1 * e.2) - ψ e.2
  let Λ' : β × (FreeGroup β ⧸ Subgroup.zpowers g) → k := fun e => Λ (e.1, e.2.out)
  have hΛ : ∀ e : β × FreeGroup β, Λ e = Λ' (Prod.map id π e) := by
    rintro ⟨s, a⟩
    have h1 : ∀ i : ℤ, Λ (s, (π a).out * g ^ i) = Λ (s, (π a).out) := by
      intro i
      simp only [Λ, ψ]
      rw [← mul_assoc, hn', hn']
      push_cast
      ring
    have h2 := h1 (n a)
    rw [hn] at h2
    exact h2
  have hval : linearCombination k Λ (chain k g (1 : FreeGroup β)) = 1 := by
    have h1 : linearCombination k Λ = (linearCombination k ψ).comp (boundary k β (FreeGroup β)) := by
      refine Finsupp.lhom_ext fun e b => ?_
      have h1 : (single e b : β × FreeGroup β →₀ k) = b • single e 1 := by simp
      rw [LinearMap.comp_apply, h1, map_smul, map_smul, map_smul, boundary_single, map_sub]
      simp [Λ]
    rw [h1, LinearMap.comp_apply, boundary_chain, map_sub, linearCombination_single,
      linearCombination_single, one_smul, one_smul, smul_eq_mul, mul_one]
    have h2 := hn' 1 1
    rw [one_mul, zpow_one] at h2
    simp [ψ, h2]
  by_contra hcon
  push Not at hcon
  have hzero : mapDomain (Prod.map id π) (chain k g (1 : FreeGroup β)) = 0 := by
    ext ⟨s, q⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact hcon s a
  have h1 : linearCombination k Λ (chain k g (1 : FreeGroup β)) =
      linearCombination k Λ' (mapDomain (Prod.map id π) (chain k g (1 : FreeGroup β))) := by
    have h2 : Λ = Λ' ∘ Prod.map id π := funext hΛ
    rw [linearCombination_mapDomain, ← h2]
  rw [hzero, map_zero, hval] at h1
  exact one_ne_zero h1

end CyclicMeasureFreeFactors

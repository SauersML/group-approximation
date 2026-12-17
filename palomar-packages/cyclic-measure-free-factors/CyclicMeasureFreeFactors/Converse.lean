/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CyclicMeasureFreeFactors.Linear
public import CyclicMeasureFreeFactors.Defs

/-!
# A cyclic measure free factor contains its centralizer

Let `g` be an element of infinite order in a countable group `Γ`, and let `h` commute with `g`. *If `⟨g⟩` is
a measure free factor of `Γ`, then `h ∈ ⟨g⟩`* (`mem_zpowers_of_isMeasureFreeFactor`). So a proper power in a
free group does not generate a measure free factor.

Let `R = R_⟨g⟩ * S`. Relations on the orbit of `x` are relations on `Γ` by `γ ↦ γ x`. As `R_⟨g⟩` and `S`
generate `R` and are free from each other, there is exactly one `b` in the span of the differences along `S`
such that `[h] - [1] - b` is in the span of the differences along `R_⟨g⟩`. As `h` and `g` commute, `b` does
not change when `x` is replaced by `g x`, except for the translation by `g`. If `h` is not in `⟨g⟩`, the
coefficients of `b` on `⟨g⟩` have the sum `-1`. So the support of `b` meets the orbit of `x` under `⟨g⟩` in a
finite set that is not empty and depends only on this orbit. By Poincaré's recurrence theorem there is no
such measurable choice for almost all orbits.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open MeasureTheory Finsupp

universe u

section Linear

variable {k : Type*} [Field k] {Y Z : Type*}

theorem diffSpan_sup_le (R₁ R₂ : Setoid Y) :
    diffSpan k (R₁ ⊔ R₂) ≤ diffSpan k R₁ ⊔ diffSpan k R₂ := by
  rw [Setoid.sup_eq_eqvGen]
  refine diffSpan_eqvGen_le _ _ ?_
  rintro x y (h | h)
  · exact Submodule.mem_sup_left (sub_mem_diffSpan h)
  · exact Submodule.mem_sup_right (sub_mem_diffSpan h)

theorem lmapDomain_mem {R : Setoid Y} {R' : Setoid Z} (f : Y → Z) (hf : ∀ a b, R a b → R' (f a) (f b))
    {ξ : Y →₀ k} (hξ : ξ ∈ diffSpan k R) : lmapDomain k k f ξ ∈ diffSpan k R' := by
  have h : diffSpan k R ≤ (diffSpan k R').comap (lmapDomain k k f) := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨x, y, hxy, rfl⟩
    show lmapDomain k k f (single x 1 - single y 1) ∈ diffSpan k R'
    rw [map_sub, lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single]
    exact sub_mem_diffSpan (hf x y hxy)
  exact h hξ

end Linear

section Pull

variable {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]

/-- A relation on `X` as a relation on the group, by the orbit map of `x`. -/
def pull (S : Setoid X) (x : X) : Setoid Γ := S.comap fun γ => γ • x

theorem smul_cancel_of_free {x : X} (hfree : ∀ γ : Γ, γ • x = x → γ = 1) {a b : Γ}
    (h : a • x = b • x) : a = b := by
  have h1 : b⁻¹ * a = 1 := hfree _ (by rw [mul_smul, h, inv_smul_smul])
  exact (inv_mul_eq_one.1 h1).symm

theorem orbitRel_iff (Λ : Subgroup Γ) {x : X} (hfree : ∀ γ : Γ, γ • x = x → γ = 1) {a b : Γ} :
    MulAction.orbitRel Λ X (a • x) (b • x) ↔ QuotientGroup.rightRel Λ a b := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, QuotientGroup.rightRel_apply]
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    have h1 : (c * b) • x = a • x := by rw [mul_smul]; exact h
    have h2 : c * b = a := smul_cancel_of_free hfree h1
    rw [← h2, mul_inv_rev, mul_inv_cancel_left]
    exact inv_mem hc
  · intro h
    refine ⟨⟨(b * a⁻¹)⁻¹, inv_mem h⟩, ?_⟩
    show (b * a⁻¹)⁻¹ • b • x = a • x
    rw [smul_smul, mul_inv_rev, inv_inv, inv_mul_cancel_right]

variable {Λ : Subgroup Γ} {S : Setoid X} {x : X} (hfree : ∀ γ : Γ, γ • x = x → γ = 1)

include hfree

theorem disjoint_pull (hcyc : ∀ (a : Γ) (p : ℕ), 1 ≤ p → ∀ c : ℕ → X, c 0 = a • x → c (2 * p) = a • x →
      (∀ i < p, MulAction.orbitRel Λ X (c (2 * i)) (c (2 * i + 1)) ∧
        S (c (2 * i + 1)) (c (2 * i + 2))) → ∃ j < 2 * p, c j = c (j + 1)) :
    Disjoint (diffSpan ℚ (QuotientGroup.rightRel Λ)) (diffSpan ℚ (pull S x : Setoid Γ)) := by
  refine Submodule.disjoint_def.2 fun ξ h1 h2 => eq_zero_of_no_cycle h1 h2 fun a _ p hp c h0 hc hR => ?_
  obtain ⟨j, hj, e⟩ := hcyc a p hp (fun i => c i • x) (congrArg (fun b => b • x) h0)
    (congrArg (fun b => b • x) hc)
    (fun i hi => ⟨(orbitRel_iff Λ hfree).2 (hR i hi).1, (hR i hi).2⟩)
  exact ⟨j, hj, smul_cancel_of_free hfree e⟩

theorem sup_pull (hS : S ≤ MulAction.orbitRel Γ X)
    (hgen : ∀ (a : Γ) (y : X), MulAction.orbitRel Γ X (a • x) y ↔ (MulAction.orbitRel Λ X ⊔ S) (a • x) y)
    (a b : Γ) : (QuotientGroup.rightRel Λ ⊔ (pull S x : Setoid Γ)) a b := by
  have hle : ∀ y z : X, Relation.EqvGen (fun y z => MulAction.orbitRel Λ X y z ∨ S y z) y z →
      MulAction.orbitRel Γ X y z := by
    intro y z h
    have h1 : Relation.EqvGen.setoid (fun y z => MulAction.orbitRel Λ X y z ∨ S y z) ≤
        MulAction.orbitRel Γ X := by
      refine Setoid.eqvGen_le ?_
      rintro y z (h | h)
      · obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨c, hc⟩)
      · exact hS h
    exact h1 h
  have key : ∀ y z : X, Relation.EqvGen (fun y z => MulAction.orbitRel Λ X y z ∨ S y z) y z →
      ∀ a b : Γ, y = a • x → z = b • x → (QuotientGroup.rightRel Λ ⊔ (pull S x : Setoid Γ)) a b := by
    intro y z h
    induction h with
    | rel y z h =>
      rintro a b rfl rfl
      rcases h with h | h
      · exact (le_sup_left : QuotientGroup.rightRel Λ ≤ _) ((orbitRel_iff Λ hfree).1 h)
      · exact (le_sup_right : (pull S x : Setoid Γ) ≤ QuotientGroup.rightRel Λ ⊔ pull S x) h
    | refl y =>
      intro a b h1 h2
      rw [smul_cancel_of_free hfree (h1.symm.trans h2)]
    | symm y z _ ih => exact fun a b h1 h2 => Setoid.symm' _ (ih b a h2 h1)
    | trans y z w h1 _ ih1 ih2 =>
      intro a b e1 e2
      obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1
        (MulAction.orbitRel_apply.1 (Setoid.symm' _ (hle y z h1)))
      have hz : z = (c * a) • x := by rw [mul_smul, ← e1, hc]
      exact Setoid.trans' _ (ih1 a (c * a) e1 hz) (ih2 (c * a) b hz e2)
  have h := (hgen a (b • x)).1 (MulAction.orbitRel_apply.2
    (MulAction.mem_orbit_iff.2 ⟨a * b⁻¹, by rw [smul_smul, inv_mul_cancel_right]⟩))
  rw [Setoid.sup_eq_eqvGen] at h
  exact key _ _ h a b rfl rfl

end Pull

/-- **A cyclic measure free factor contains its centralizer.** -/
theorem mem_zpowers_of_isMeasureFreeFactor {Γ : Type u} [Group Γ] [Countable Γ] {g h : Γ}
    (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) (hgh : Commute h g)
    (hF : IsMeasureFreeFactor (Subgroup.zpowers g)) : h ∈ Subgroup.zpowers g := by
  classical
  by_contra hh
  obtain ⟨X, _, _, μ, _, _, hpres, hfree, S, hSm, hSle, hprod⟩ := hF
  let T : Setoid Γ := QuotientGroup.rightRel (Subgroup.zpowers g)
  let v : Γ →₀ ℚ := single h 1 - single 1 1
  -- the points at which the coefficient of `b` at `1` is not `0`
  let A : Set X := {x | ∃ (n : ℕ) (f : Fin n → ℚ) (γ δ : Fin n → Γ),
    (∀ i, S (γ i • x) (δ i • x)) ∧
      (v - ∑ i, f i • (single (γ i) 1 - single (δ i) 1) ∈ diffSpan ℚ T ∧
        (∑ i, f i • (single (γ i) 1 - single (δ i) 1) : Γ →₀ ℚ) 1 ≠ 0)}
  have hAm : MeasurableSet A := by
    refine measurableSet_setOfPred.2 (Measurable.exists fun n => Measurable.exists fun f =>
      Measurable.exists fun γ => Measurable.exists fun δ => (Measurable.forall fun i => ?_).and
        measurable_const)
    exact measurableSet_setOfPred.1 (((hpres (γ i)).measurable.prodMk (hpres (δ i)).measurable) hSm)
  have hA : ∀ x, x ∈ A ↔ ∃ b ∈ diffSpan ℚ (pull S x : Setoid Γ), v - b ∈ diffSpan ℚ T ∧ b 1 ≠ 0 := by
    intro x
    constructor
    · rintro ⟨n, f, γ, δ, h1, h2, h3⟩
      exact ⟨∑ i, f i • (single (γ i) 1 - single (δ i) 1), Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (sub_mem_diffSpan (R := (pull S x : Setoid Γ)) (h1 i)), h2, h3⟩
    · rintro ⟨b, hb, h2, h3⟩
      obtain ⟨n, f, G, hG⟩ := Submodule.mem_span_set'.1 hb
      have hG2 : ∀ i, ∃ a c : Γ, (pull S x : Setoid Γ) a c ∧
          (G i : Γ →₀ ℚ) = single a 1 - single c 1 := fun i => (G i).2
      choose γ δ h1 h4 using hG2
      have h5 : ∑ i, f i • (single (γ i) 1 - single (δ i) 1) = b := by
        rw [← hG]
        exact Finset.sum_congr rfl fun i _ => by rw [h4 i]
      exact ⟨n, f, γ, δ, h1, by rw [h5]; exact h2, by rw [h5]; exact h3⟩
  -- almost every point is good, together with its orbit
  have hnice : ∀ᵐ x ∂μ, ∀ a : Γ, (∀ γ : Γ, γ • a • x = a • x → γ = 1) ∧
      (∀ y, MulAction.orbitRel Γ X (a • x) y ↔
        (MulAction.orbitRel (Subgroup.zpowers g) X ⊔ S) (a • x) y) ∧
      (∀ p : ℕ, 1 ≤ p → ∀ c : ℕ → X, c 0 = a • x → c (2 * p) = a • x →
        (∀ i < p, MulAction.orbitRel (Subgroup.zpowers g) X (c (2 * i)) (c (2 * i + 1)) ∧
          S (c (2 * i + 1)) (c (2 * i + 2))) → ∃ j < 2 * p, c j = c (j + 1)) :=
    ae_all_iff.2 fun a => (hpres a).quasiMeasurePreserving.ae
      (hfree.and (hprod.generates.and hprod.no_cycle))
  have hTr : ∀ (n : ℤ) (a b : Γ), T a b → T (a * g ^ n) (b * g ^ n) := by
    intro n a b hab
    refine QuotientGroup.rightRel_apply.2 ?_
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    exact QuotientGroup.rightRel_apply.1 hab
  have hTv : ∀ n : ℤ, lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) v - v ∈ diffSpan ℚ T := by
    intro n
    have h1 : T (h * g ^ n) h := by
      refine QuotientGroup.rightRel_apply.2 (Subgroup.mem_zpowers_iff.2 ⟨-n, ?_⟩)
      rw [(hgh.zpow_right n).eq, mul_inv_rev, mul_inv_cancel_left, zpow_neg]
    have h2 : T (g ^ n) 1 := by
      refine QuotientGroup.rightRel_apply.2 (Subgroup.mem_zpowers_iff.2 ⟨-n, ?_⟩)
      rw [one_mul, zpow_neg]
    have h3 : lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) v - v =
        (single (h * g ^ n) 1 - single h 1) - (single (g ^ n) 1 - single 1 1) := by
      show lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) (single h 1 - single 1 1) - (single h 1 - single 1 1) = _
      rw [map_sub, lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single, one_mul]
      abel
    rw [h3]
    exact Submodule.sub_mem _ (sub_mem_diffSpan h1) (sub_mem_diffSpan h2)
  -- the element `b`, and what the powers of `g` do with it
  have key : ∀ x : X, (∀ a : Γ, (∀ γ : Γ, γ • a • x = a • x → γ = 1) ∧
      (∀ y, MulAction.orbitRel Γ X (a • x) y ↔
        (MulAction.orbitRel (Subgroup.zpowers g) X ⊔ S) (a • x) y) ∧
      (∀ p : ℕ, 1 ≤ p → ∀ c : ℕ → X, c 0 = a • x → c (2 * p) = a • x →
        (∀ i < p, MulAction.orbitRel (Subgroup.zpowers g) X (c (2 * i)) (c (2 * i + 1)) ∧
          S (c (2 * i + 1)) (c (2 * i + 2))) → ∃ j < 2 * p, c j = c (j + 1))) →
      ∃ b : Γ →₀ ℚ, v - b ∈ diffSpan ℚ T ∧ ∀ n : ℤ, g ^ n • x ∈ A ↔ b (g ^ n) ≠ 0 := by
    intro x hx
    have hex : ∀ c : Γ, ∃ b ∈ diffSpan ℚ (pull S (c • x) : Setoid Γ), v - b ∈ diffSpan ℚ T := by
      intro c
      have h1 := diffSpan_sup_le (k := ℚ) _ _ (sub_mem_diffSpan (k := ℚ) (sup_pull (hx c).1 hSle
        (fun a y => by rw [smul_smul]; exact (hx (a * c)).2.1 y) h 1))
      obtain ⟨α, hα, b, hb, hab⟩ := Submodule.mem_sup.1 h1
      refine ⟨b, hb, ?_⟩
      have h2 : v - b = α := by
        show single h 1 - single 1 1 - b = α
        rw [← hab, add_sub_cancel_right]
      rw [h2]
      exact hα
    have hfx : ∀ γ : Γ, γ • x = x → γ = 1 := by
      have := (hx 1).1
      rwa [one_smul] at this
    have hdis := disjoint_pull (Λ := Subgroup.zpowers g) (S := S) hfx fun a => (hx a).2.2
    obtain ⟨b, hb, hvb⟩ := hex 1
    rw [one_smul] at hb
    refine ⟨b, hvb, fun n => ?_⟩
    have huniq : ∀ b' ∈ diffSpan ℚ (pull S (g ^ n • x) : Setoid Γ), v - b' ∈ diffSpan ℚ T →
        b (g ^ n) = b' 1 := by
      intro b' h1 h2
      have h3 : lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) b' ∈ diffSpan ℚ (pull S x : Setoid Γ) := by
        refine lmapDomain_mem _ (fun a c hac => ?_) h1
        show S ((a * g ^ n) • x) ((c * g ^ n) • x)
        rw [mul_smul, mul_smul]
        exact hac
      have h4 : lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) v - lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) b' ∈
          diffSpan ℚ T := by
        rw [← map_sub]
        exact lmapDomain_mem _ (hTr n) h2
      have h5 : lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) b' - b ∈ diffSpan ℚ T := by
        have h6 := Submodule.add_mem _ (Submodule.sub_mem _ (hTv n) h4) hvb
        have h7 : lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) v - v -
            (lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) v - lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) b') +
              (v - b) = lmapDomain ℚ ℚ (fun a : Γ => a * g ^ n) b' - b := by abel
        rwa [h7] at h6
      have h8 := Submodule.disjoint_def.1 hdis _ h5 (Submodule.sub_mem _ h3 hb)
      rw [← sub_eq_zero.1 h8, lmapDomain_apply]
      have h9 := mapDomain_apply_of_injective (mul_left_injective (g ^ n)) b' 1
      simpa only [one_mul] using h9
    rw [hA]
    constructor
    · rintro ⟨b', h1, h2, h3⟩
      rw [huniq b' h1 h2]
      exact h3
    · intro h0
      obtain ⟨b', h1, h2⟩ := hex (g ^ n)
      exact ⟨b', h1, h2, by rw [← huniq b' h1 h2]; exact h0⟩
  -- some translate by a power of `g` lies in `A`
  have hsome : ∀ b : Γ →₀ ℚ, v - b ∈ diffSpan ℚ T → ∃ n : ℤ, b (g ^ n) ≠ 0 := by
    intro b hb
    by_contra hcon
    push Not at hcon
    have h1 := linearCombination_eq_zero (fun a : Γ => if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0)
      (fun a c hac => by
        have h2 : c * a⁻¹ ∈ Subgroup.zpowers g := QuotientGroup.rightRel_apply.1 hac
        have h3 : a ∈ Subgroup.zpowers g ↔ c ∈ Subgroup.zpowers g := by
          constructor
          · intro h4
            have := mul_mem h2 h4
            rwa [inv_mul_cancel_right] at this
          · intro h4
            have := mul_mem (inv_mem h2) h4
            rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
        show (if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0) =
          if c ∈ Subgroup.zpowers g then (1 : ℚ) else 0
        by_cases h4 : a ∈ Subgroup.zpowers g
        · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
        · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h3.2 h5)]) hb
    have h2 : linearCombination ℚ (fun a : Γ => if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0) b = 0 := by
      rw [linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      show b a • (if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0) = 0
      by_cases ha : a ∈ Subgroup.zpowers g
      · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
        rw [hcon n, zero_smul]
      · rw [ite_eq_right ha, smul_zero]
    have h3 : linearCombination ℚ (fun a : Γ => if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0) v = -1 := by
      show linearCombination ℚ (fun a : Γ => if a ∈ Subgroup.zpowers g then (1 : ℚ) else 0)
        (single h 1 - single 1 1) = -1
      rw [map_sub, linearCombination_single, linearCombination_single, ite_eq_right hh,
        ite_eq_left (one_mem _), smul_zero, one_smul, zero_sub]
    rw [map_sub, h2, h3, sub_zero] at h1
    norm_num at h1
  -- recurrence
  have hrec := (hpres g).conservative.ae_mem_imp_frequently_image_mem hAm.nullMeasurableSet
  have hnot : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [hrec, hnice] with x h1 h2 hxA
    obtain ⟨b, -, hb⟩ := key x h2
    have h3 := Nat.frequently_atTop_iff_infinite.1 (h1 hxA)
    refine h3 (Set.Finite.subset (Set.Finite.preimage (f := fun n : ℕ => g ^ n) ?_
      b.support.finite_toSet) ?_)
    · intro m _ n _ hmn
      have h4 : g ^ ((m : ℤ) - n) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast]
        exact mul_inv_eq_one.2 hmn
      have := hg _ h4
      omega
    · intro n hn
      have h4 : g ^ (n : ℤ) • x ∈ A := by
        have h5 : (fun y : X => g • y)^[n] x ∈ A := hn
        rw [smul_iterate_apply] at h5
        rwa [zpow_natCast]
      have h6 := (hb n).1 h4
      rw [zpow_natCast] at h6
      exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h6)
  have hnot' : ∀ᵐ x ∂μ, ∀ n : ℤ, g ^ n • x ∉ A :=
    ae_all_iff.2 fun n => (hpres (g ^ n)).quasiMeasurePreserving.ae hnot
  obtain ⟨x, h1, h2⟩ := (hnice.and hnot').exists
  obtain ⟨b, hb, hb'⟩ := key x h1
  obtain ⟨n, hn⟩ := hsome b hb
  exact h2 n ((hb' n).2 hn)

end CyclicMeasureFreeFactors

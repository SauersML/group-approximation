import GroupApproximation.Sofic.SoficByAmenablePermanence
import Mathlib

/-!
# Permutation representations with amenable stabilisers

Let the group `Γ` act on a set `I`. If the stabilisers are amenable, then the unitary representation
of `Γ` on `ℓ²(I)` is weakly contained in the regular representation on `ℓ²(Γ)`. In particular
this holds for the quasi-regular representation on `ℓ²(Γ/H)`, for each amenable subgroup `H`.

* `IsWeaklyRegular φ`: on each finite subset of `Γ` and up to each `ε > 0` the function `φ` is a
  finite sum of functions `g ↦ ⟨g • v, v⟩` with `v ∈ ℓ²(Γ)`. By definition a unitary representation
  is weakly contained in the regular one if all its functions `g ↦ ⟨g • x, x⟩` have this property.
* `isWeaklyRegular_finset`: vectors `c` with finite support.
* `isWeaklyRegular_lp`: all vectors of `ℓ²(I)`. Only the points `i` with `x i ≠ 0` must have an
  amenable stabiliser.
* `isWeaklyRegular_quotient`: the quasi-regular representation.

The proof for finite support: choose a point `r` in each orbit and an element `s i` that moves the
point `r` of the orbit of `i` to `i`. Let `E` be a Følner set in the stabiliser of `r`, and spread
the value `c i` evenly over the set `s i * E`. For each orbit this gives a vector `v` in `ℓ²(Γ)`.
The sum of the functions `g ↦ ⟨g • v, v⟩` over the orbits differs from the wanted function only by
the parts of the sets `E` that leave `E`.
-/

set_option autoImplicit false

namespace GroupApproximation.WeaklyRegular

open MulAction
open scoped ComplexConjugate ENNReal

variable {Γ : Type*} [Group Γ]

/-- On each finite set and up to each `ε > 0` the function `φ` is a finite sum of functions
`g ↦ ⟨g • v, v⟩` with `v ∈ ℓ²(Γ)`, where `(g • v) h = v (g⁻¹ * h)`. -/
def IsWeaklyRegular (φ : Γ → ℂ) : Prop :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (v : Fin n → Γ → ℂ), (∀ k, Memℓp (v k) 2) ∧
      ∀ g ∈ F, ‖φ g - ∑ k, ∑' h, v k (g⁻¹ * h) * conj (v k h)‖ < ε

/-- Pointwise limits of weakly regular functions are weakly regular. -/
theorem IsWeaklyRegular.of_approx {φ : Γ → ℂ}
    (h : ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ ψ : Γ → ℂ, IsWeaklyRegular ψ ∧ ∀ g ∈ F, ‖φ g - ψ g‖ < ε) : IsWeaklyRegular φ := by
  intro F ε hε
  obtain ⟨ψ, hψ, h1⟩ := h F (ε / 2) (half_pos hε)
  obtain ⟨n, v, hv, h2⟩ := hψ F (ε / 2) (half_pos hε)
  refine ⟨n, v, hv, fun g hg => ?_⟩
  have h3 := norm_sub_le_norm_sub_add_norm_sub (φ g) (ψ g)
    (∑ k, ∑' h, v k (g⁻¹ * h) * conj (v k h))
  have h4 := h1 g hg
  have h5 := h2 g hg
  linarith

/-- The vectors may be numbered by any finite set. -/
theorem exists_fin {J : Type*} (R : Finset J) (v : J → Γ → ℂ) (hv : ∀ r ∈ R, Memℓp (v r) 2) :
    ∃ (n : ℕ) (w : Fin n → Γ → ℂ), (∀ k, Memℓp (w k) 2) ∧
      ∀ g : Γ, ∑ k, ∑' h, w k (g⁻¹ * h) * conj (w k h)
        = ∑ r ∈ R, ∑' h, v r (g⁻¹ * h) * conj (v r h) :=
  ⟨R.card, fun k => v (R.equivFin.symm k), fun k => hv _ (R.equivFin.symm k).2, fun g =>
    (Equiv.sum_comp R.equivFin.symm fun r : R => ∑' h, v r (g⁻¹ * h) * conj (v r h)).trans
      (Finset.sum_coe_sort R fun r => ∑' h, v r (g⁻¹ * h) * conj (v r h))⟩

/-! ### Følner sets in a subgroup -/

theorem exists_folner_subgroup [DecidableEq Γ] {H : Subgroup Γ} (hH : Amenability.IsAmenable H)
    (K : Finset Γ) (hK : ∀ k ∈ K, k ∈ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Finset Γ, E.Nonempty ∧ (∀ e ∈ E, e ∈ H) ∧
      ∀ k ∈ K, ((E.filter fun e => k * e ∉ E).card : ℝ) ≤ δ * E.card := by
  classical
  obtain ⟨K', hK'⟩ : ∃ K' : Finset H, ∀ (k : Γ) (hk : k ∈ K), (⟨k, hK k hk⟩ : H) ∈ K' :=
    ⟨K.attach.image fun k : {x // x ∈ K} => (⟨k.1, hK k.1 k.2⟩ : H), fun k hk =>
      Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
  obtain ⟨A, hA, h⟩ := AmenableActionSofic.exists_folner hH K' hδ
  obtain ⟨j, hj⟩ : ∃ j : H ↪ Γ, ∀ a, j a = a.1 :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, fun _ => rfl⟩
  refine ⟨A.map j, Finset.map_nonempty.mpr hA, fun e he => ?_, fun k hk => ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    rw [hj]
    exact a.2
  · have h1 := h ⟨k, hK k hk⟩ (hK' k hk)
    have h0 : ∀ a : H, j (⟨k, hK k hk⟩ * a) = k * j a := fun a =>
      (hj _).trans (congrArg (fun x => k * x) (hj a)).symm
    have h2 : (A.map j).filter (fun e => k * e ∉ A.map j)
        = (AmenableActionSofic.boundary A ⟨k, hK k hk⟩).map j := by
      ext e
      constructor
      · intro he
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h3
        refine Finset.mem_map.mpr
          ⟨a, AmenableActionSofic.mem_boundary.mpr ⟨ha, fun h5 => h4 ?_⟩, rfl⟩
        exact Finset.mem_map.mpr ⟨_, h5, h0 a⟩
      · intro he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
        obtain ⟨h3, h4⟩ := AmenableActionSofic.mem_boundary.mp ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, h3, rfl⟩, fun h5 => h4 ?_⟩
        obtain ⟨b, hb, h6⟩ := Finset.mem_map.mp h5
        rw [j.injective ((h0 a).trans h6.symm)]
        exact hb
    rw [h2, Finset.card_map, Finset.card_map]
    exact h1.le

/-! ### One orbit -/

section Orbit

variable {I : Type*} [MulAction Γ I]

/-- Let `ρ i` be a chosen point in the orbit of `i`, and let `s i` move `ρ i` to `i`. Let `E` be a
finite set in the stabiliser of the chosen point `r`. Then there is a vector `v ∈ ℓ²(Γ)` such that
`⟨g • v, v⟩` is the sum over the orbit of `r`, each summand multiplied by the part of `E` that
stays in `E` under a certain element of the stabiliser. -/
theorem exists_vector [DecidableEq Γ] [DecidableEq I] (c : I → ℂ) (S : Finset I)
    (hS : ∀ i, c i ≠ 0 → i ∈ S) (ρ : I → I) (s : I → Γ) (hs : ∀ i, s i • ρ i = i) (r : I)
    (hr : ∀ h : Γ, ρ (h • r) = r) (E : Finset Γ) (hEr : ∀ e ∈ E, e • r = r) :
    ∃ v : Γ → ℂ, Memℓp v 2 ∧ ∀ g : Γ, ∑' h, v (g⁻¹ * h) * conj (v h)
      = ∑ i ∈ S.filter (fun i => ρ i = r), c (g⁻¹ • i) * conj (c i)
          * (((E.filter fun e => (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∈ E).card : ℂ) / E.card) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w * w = (E.card : ℝ)⁻¹ :=
    ⟨√((E.card : ℝ)⁻¹), Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
  have hwC : (w : ℂ) * w = (E.card : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hw, Complex.ofReal_inv, Complex.ofReal_natCast]
  obtain ⟨v, hv⟩ : ∃ v : Γ → ℂ, ∀ h, v h
      = if (s (h • r))⁻¹ * h ∈ E then (w : ℂ) * c (h • r) else 0 := ⟨_, fun _ => rfl⟩
  have hact : ∀ i ∈ S.filter (fun i => ρ i = r), ∀ e ∈ E, (s i * e) • r = i := by
    intro i hi e he
    have h1 := hs i
    rw [(Finset.mem_filter.mp hi).2] at h1
    rw [mul_smul, hEr e he, h1]
  -- the support of `v`
  obtain ⟨T, hT⟩ : ∃ T : Finset Γ, T = (S.filter (fun i => ρ i = r) ×ˢ E).image
      fun p => s p.1 * p.2 := ⟨_, rfl⟩
  have hsupp : ∀ h, h ∉ T → v h = 0 := by
    intro h hh
    by_contra h0
    rw [hv] at h0
    by_cases h1 : (s (h • r))⁻¹ * h ∈ E
    · rw [if_pos h1] at h0
      have h2 : c (h • r) ≠ 0 := right_ne_zero_of_mul h0
      refine hh ?_
      rw [hT]
      exact Finset.mem_image.mpr ⟨(h • r, (s (h • r))⁻¹ * h), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hS _ h2, hr h⟩, h1⟩, mul_inv_cancel_left _ _⟩
    · rw [if_neg h1] at h0
      exact h0 rfl
  have hmem : Memℓp v 2 := by
    have h0 : Memℓp v 0 := memℓp_zero (T.finite_toSet.subset fun h hh => by
      by_contra h1
      exact absurd (hsupp h h1) hh)
    exact h0.of_exponent_ge (zero_le (a := (2 : ℝ≥0∞)))
  refine ⟨v, hmem, fun g => ?_⟩
  have hinj : Set.InjOn (fun p : I × Γ => s p.1 * p.2)
      ((S.filter (fun i => ρ i = r) ×ˢ E : Finset (I × Γ)) : Set (I × Γ)) := by
    rintro ⟨i, e⟩ hp ⟨i', e'⟩ hq h
    obtain ⟨hi, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hi', he'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have h0 : s i * e = s i' * e' := h
    have h1 : i = i' := by
      rw [← hact i hi e he, h0]
      exact hact i' hi' e' he'
    subst h1
    rw [mul_left_cancel h0]
  have hsum : ∑' h, v (g⁻¹ * h) * conj (v h)
      = ∑ i ∈ S.filter (fun i => ρ i = r), ∑ e ∈ E,
          v (g⁻¹ * (s i * e)) * conj (v (s i * e)) := by
    have h0 : ∀ h, h ∉ T → v (g⁻¹ * h) * conj (v h) = 0 := fun h hh => by
      rw [hsupp h hh, map_zero, mul_zero]
    rw [tsum_eq_sum h0, hT, Finset.sum_image hinj]
    exact Finset.sum_product _ _ _
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hterm : ∀ e ∈ E, v (g⁻¹ * (s i * e)) * conj (v (s i * e))
      = if (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∈ E
        then (w : ℂ) * c (g⁻¹ • i) * (w * conj (c i)) else 0 := by
    intro e he
    have h1 : v (s i * e) = w * c i := by
      rw [hv, hact i hi e he, inv_mul_cancel_left, if_pos he]
    have h2 : v (g⁻¹ * (s i * e))
        = if (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∈ E then (w : ℂ) * c (g⁻¹ • i) else 0 := by
      have h3 : (s (g⁻¹ • i))⁻¹ * (g⁻¹ * (s i * e)) = (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e := by
        rw [mul_assoc (s (g⁻¹ • i))⁻¹, mul_assoc g⁻¹]
      rw [hv, mul_smul g⁻¹, hact i hi e he, h3]
    rw [h1, h2, map_mul, Complex.conj_ofReal, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, ← hwC]
  ring

/-- If `a` of `n` elements are good and at most `δ n` are bad, then `a / n` is close to `1`. -/
theorem norm_one_sub_div_le {a b n : ℕ} (hab : a + b = n) (hn : 0 < n) {δ : ℝ}
    (hb : (b : ℝ) ≤ δ * n) : ‖(1 : ℂ) - (a : ℂ) / n‖ ≤ δ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h : (1 : ℂ) - (a : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by
    have h1 : (a : ℂ) + b = n := by rw [← Nat.cast_add, hab]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, eq_div_iff hnC,
      sub_mul, one_mul, div_mul_cancel₀ _ hnC, ← h1, add_sub_cancel_left]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le),
    div_le_iff₀ hnR]
  exact hb

/-- Permutation representations with amenable stabilisers: vectors with finite support. -/
theorem isWeaklyRegular_finset (c : I → ℂ) (S : Finset I) (hS : ∀ i, c i ≠ 0 → i ∈ S)
    (hst : ∀ i ∈ S, Amenability.IsAmenable (stabilizer Γ i)) :
    IsWeaklyRegular fun g : Γ => ∑ i ∈ S, c (g⁻¹ • i) * conj (c i) := by
  classical
  intro F ε hε
  -- a point `ρ i` in each orbit
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ : I → I, (∀ (g : Γ) i, ρ (g • i) = ρ i) ∧
      ∀ i, ∃ s : Γ, s • ρ i = i := by
    refine ⟨fun i => (Quotient.mk (orbitRel Γ I) i).out, fun g i => ?_, fun i => ?_⟩
    · have h : Quotient.mk (orbitRel Γ I) (g • i) = Quotient.mk (orbitRel Γ I) i :=
        Quotient.sound (s := orbitRel Γ I) (mem_orbit i g)
      exact congrArg Quotient.out h
    · have h : (Quotient.mk (orbitRel Γ I) i).out ∈ orbit Γ i :=
        Quotient.mk_out (s := orbitRel Γ I) i
      exact mem_orbit_iff.mp (mem_orbit_symm.mp h)
  choose s hs using hρs
  have hρρ : ∀ i, ρ (ρ i) = ρ i := by
    intro i
    have h := hρ (s i) (ρ i)
    rw [hs] at h
    exact h.symm
  have hfix : ∀ (g : Γ) i, ((s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i)) • ρ i = ρ i := by
    intro g i
    have h := hs (g⁻¹ • i)
    rw [hρ] at h
    rw [mul_smul, mul_smul, hs, inv_smul_eq_iff]
    exact h.symm
  -- the constants
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i ∈ S, ∑ g ∈ F, ‖c (g⁻¹ • i) * conj (c i)‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => norm_nonneg _
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (B + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos hε hB1
  have hBδ : B * δ < ε := by
    have h : (B + 1) * δ = ε := by
      rw [hδ]
      exact mul_div_cancel₀ ε hB1.ne'
    linarith
  -- a Følner set in the stabiliser of each chosen point
  have hE : ∀ r, ∃ E : Finset Γ, E.Nonempty ∧ (∀ e ∈ E, e • r = r) ∧
      (r ∈ S.image ρ → ∀ g ∈ F, ∀ i ∈ S, ρ i = r →
        ((E.filter fun e => (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∉ E).card : ℝ) ≤ δ * E.card) := by
    intro r
    by_cases hr : r ∈ S.image ρ
    · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hr
      have ham : Amenability.IsAmenable (stabilizer Γ (ρ i₀)) :=
        SoficByAmenablePermanence.isAmenable_of_mulEquiv
          (stabilizerEquivStabilizer (hs i₀).symm) (hst i₀ hi₀)
      have hK : ∀ k ∈ ((F ×ˢ S).filter fun p => ρ p.2 = ρ i₀).image
          (fun p => (s (p.1⁻¹ • p.2))⁻¹ * (p.1⁻¹ * s p.2)), k ∈ stabilizer Γ (ρ i₀) := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        rw [mem_stabilizer_iff, ← (Finset.mem_filter.mp hp).2]
        exact hfix p.1 p.2
      obtain ⟨E, h1, h2, h3⟩ := exists_folner_subgroup ham _ hK hδ0
      refine ⟨E, h1, fun e he => mem_stabilizer_iff.mp (h2 e he), fun _ g hg i hi hir => ?_⟩
      exact h3 _ (Finset.mem_image.mpr ⟨(g, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hg, hi⟩, hir⟩, rfl⟩)
    · refine ⟨{1}, Finset.singleton_nonempty 1, fun e he => ?_, fun h => absurd h hr⟩
      rw [Finset.mem_singleton.mp he, one_smul]
  choose E hEne hEr hEF using hE
  have hv : ∀ r, ∃ v : Γ → ℂ, r ∈ S.image ρ → Memℓp v 2 ∧
      ∀ g : Γ, ∑' h, v (g⁻¹ * h) * conj (v h)
        = ∑ i ∈ S.filter (fun i => ρ i = r), c (g⁻¹ • i) * conj (c i)
          * ((((E r).filter fun e => (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∈ E r).card : ℂ)
            / (E r).card) := by
    intro r
    by_cases hr : r ∈ S.image ρ
    · have hr' : ∀ h : Γ, ρ (h • r) = r := by
        intro h
        obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hr
        rw [hρ, hρρ]
      obtain ⟨v, h1, h2⟩ := exists_vector c S hS ρ s hs r hr' (E r) (hEr r)
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose v hv using hv
  obtain ⟨n, u, hu, hsum⟩ := exists_fin (S.image ρ) v fun r hr => (hv r hr).1
  refine ⟨n, u, hu, fun g hg => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : I → ℂ, ∀ i, θ i
      = (((E (ρ i)).filter fun e => (s (g⁻¹ • i))⁻¹ * (g⁻¹ * s i) * e ∈ E (ρ i)).card : ℂ)
        / (E (ρ i)).card := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ i ∈ S, ρ i ∈ S.image ρ := fun i hi => Finset.mem_image_of_mem ρ hi
  have h1 : ∑ k, ∑' h, u k (g⁻¹ * h) * conj (u k h)
      = ∑ i ∈ S, c (g⁻¹ • i) * conj (c i) * θ i := by
    rw [hsum g, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun i => c (g⁻¹ • i) * conj (c i) * θ i)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [(hv r hr).2 g]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hθ, (Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ S, c (g⁻¹ • i) * conj (c i) - ∑ k, ∑' h, u k (g⁻¹ * h) * conj (u k h)
      = ∑ i ∈ S, c (g⁻¹ • i) * conj (c i) * (1 - θ i) := by
    rw [h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∀ i ∈ S, ‖1 - θ i‖ ≤ δ := by
    intro i hi
    rw [hθ]
    exact norm_one_sub_div_le (Finset.card_filter_add_card_filter_not _)
      (Finset.card_pos.mpr (hEne (ρ i)))
      (hEF (ρ i) (hmaps i hi) g hg i hi rfl)
  have h4 : ‖∑ i ∈ S, c (g⁻¹ • i) * conj (c i) * (1 - θ i)‖ ≤ B * δ := by
    calc ‖∑ i ∈ S, c (g⁻¹ • i) * conj (c i) * (1 - θ i)‖
        ≤ ∑ i ∈ S, ‖c (g⁻¹ • i) * conj (c i) * (1 - θ i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, (∑ g ∈ F, ‖c (g⁻¹ • i) * conj (c i)‖) * δ := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul]
          refine mul_le_mul ?_ (h3 i hi) (norm_nonneg _)
            (Finset.sum_nonneg fun g _ => norm_nonneg _)
          exact Finset.single_le_sum (f := fun g : Γ => ‖c (g⁻¹ • i) * conj (c i)‖)
            (fun g _ => norm_nonneg _) hg
      _ = B * δ := by rw [← Finset.sum_mul, hB]
  have h5 : ‖∑ i ∈ S, c (g⁻¹ • i) * conj (c i)
      - ∑ k, ∑' h, u k (g⁻¹ * h) * conj (u k h)‖ < ε := by
    rw [h2]
    exact h4.trans_lt hBδ
  exact h5

/-! ### All square summable vectors -/

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  exact two_pos

/-- The action of `Γ` on `ℓ²(I)`: `(g • x) i = x (g⁻¹ • i)`. -/
noncomputable def shift (g : Γ) (x : lp (fun _ : I => ℂ) 2) : lp (fun _ : I => ℂ) 2 :=
  ⟨fun i => x (g⁻¹ • i), by
    have h := (memℓp_gen_iff two_toReal_pos).mp (lp.memℓp x)
    have h1 : Summable ((fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) ∘ (toPerm g⁻¹ : Equiv.Perm I)) :=
      (Equiv.summable_iff _).mpr h
    have h2 : Memℓp (E := fun _ : I => ℂ) (fun i => x (g⁻¹ • i)) 2 := memℓp_gen h1
    exact h2⟩

theorem norm_shift (g : Γ) (x : lp (fun _ : I => ℂ) 2) : ‖shift g x‖ = ‖x‖ := by
  have h : ∑' i, ‖shift g x i‖ ^ (2 : ℝ≥0∞).toReal = ∑' i, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    Equiv.tsum_eq (toPerm g⁻¹ : Equiv.Perm I) fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal
  rw [lp.norm_eq_tsum_rpow two_toReal_pos (shift g x), lp.norm_eq_tsum_rpow two_toReal_pos x, h]

theorem shift_sub (g : Γ) (x y : lp (fun _ : I => ℂ) 2) :
    shift g x - shift g y = shift g (x - y) := lp.ext rfl

theorem inner_shift (g : Γ) (x y : lp (fun _ : I => ℂ) 2) :
    inner ℂ x (shift g y) = ∑' i, y (g⁻¹ • i) * conj (x i) :=
  (lp.inner_eq_tsum x (shift g y)).trans (tsum_congr fun _ => RCLike.inner_apply _ _)

/-- **Permutation representations with amenable stabilisers.** Let `Γ` act on `I`, and let
`x ∈ ℓ²(I)` be such that all points `i` with `x i ≠ 0` have an amenable stabiliser. Then the
function `g ↦ ⟨g • x, x⟩` is weakly regular. So if all stabilisers are amenable, then the
representation on `ℓ²(I)` is weakly contained in the regular representation on `ℓ²(Γ)`. -/
theorem isWeaklyRegular_lp (x : lp (fun _ : I => ℂ) 2)
    (hst : ∀ i, x i ≠ 0 → Amenability.IsAmenable (stabilizer Γ i)) :
    IsWeaklyRegular fun g : Γ => ∑' i, x (g⁻¹ • i) * conj (x i) := by
  classical
  refine IsWeaklyRegular.of_approx fun F ε hε => ?_
  have hM : 0 < 2 * ‖x‖ + 2 := by linarith [norm_nonneg x]
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (ε / (2 * ‖x‖ + 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (div_pos hε hM)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact min_le_left _ _
  have hη2 : η * (2 * ‖x‖ + 2) ≤ ε := by
    rw [← le_div_iff₀ hM, hη]
    exact min_le_right _ _
  -- a vector `y` with finite support that is close to `x`
  have hlim : Filter.Tendsto
      (fun T : Finset I => ∑ i ∈ T, lp.single (E := fun _ : I => ℂ) 2 i (x i)) Filter.atTop
      (nhds x) := lp.hasSum_single ENNReal.ofNat_ne_top x
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim η hη0
  obtain ⟨y, hy⟩ : ∃ y : lp (fun _ : I => ℂ) 2,
      y = ∑ i ∈ T, lp.single (E := fun _ : I => ℂ) 2 i (x i) := ⟨_, rfl⟩
  have hyT : ∀ j, y j = if j ∈ T then x j else 0 := by
    intro j
    have h1 : y j = ∑ i ∈ T, (Pi.single i (x i) : I → ℂ) j := by
      rw [hy, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ =>
        lp.single_apply (E := fun _ : I => ℂ) 2 i (x i) j
    rw [h1]
    exact Finset.sum_pi_single j (fun i => x i) T
  have hdist : ‖x - y‖ < η := by
    have h1 : dist y x < η := by
      rw [hy]
      exact hT T le_rfl
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1
  have hyS : ∀ i, y i ≠ 0 → i ∈ T.filter fun i => x i ≠ 0 := by
    intro i hi
    rw [hyT] at hi
    by_cases h1 : i ∈ T
    · rw [if_pos h1] at hi
      exact Finset.mem_filter.mpr ⟨h1, hi⟩
    · rw [if_neg h1] at hi
      exact absurd rfl hi
  have hψ := isWeaklyRegular_finset (Γ := Γ) (fun i => y i) (T.filter fun i => x i ≠ 0) hyS
    fun i hi => hst i (Finset.mem_filter.mp hi).2
  refine ⟨_, hψ, fun g _ => ?_⟩
  have h1 : ∑ i ∈ T.filter (fun i => x i ≠ 0), y (g⁻¹ • i) * conj (y i)
      = inner ℂ y (shift g y) := by
    have h0 : ∀ i, i ∉ T.filter (fun i => x i ≠ 0) → y (g⁻¹ • i) * conj (y i) = 0 := by
      intro i hi
      have h2 : y i = 0 := by
        by_contra h3
        exact hi (hyS i h3)
      rw [h2, map_zero, mul_zero]
    rw [inner_shift]
    exact (tsum_eq_sum h0).symm
  have h2 : ‖inner ℂ x (shift g x) - inner ℂ y (shift g y)‖ < ε := by
    have h3 : inner ℂ x (shift g x) - inner ℂ y (shift g y)
        = inner ℂ (x - y) (shift g x) + inner ℂ y (shift g x - shift g y) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have h4 : ‖inner ℂ (x - y) (shift g x)‖ ≤ ‖x - y‖ * ‖x‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (x - y) (shift g x)
      rw [norm_shift] at h
      exact h
    have h5 : ‖inner ℂ y (shift g x - shift g y)‖ ≤ ‖y‖ * ‖x - y‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) y (shift g x - shift g y)
      rw [shift_sub, norm_shift] at h
      rw [shift_sub]
      exact h
    have h6 : ‖y‖ ≤ ‖x‖ + 1 := by
      have h7 := norm_sub_norm_le y x
      rw [norm_sub_rev] at h7
      linarith
    have h7 : ‖x - y‖ * ‖x‖ ≤ η * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
    have h8 : ‖y‖ * ‖x - y‖ ≤ (‖x‖ + 1) * η :=
      mul_le_mul h6 hdist.le (norm_nonneg _) (by linarith [norm_nonneg x])
    rw [h3]
    have h9 := norm_add_le (inner ℂ (x - y) (shift g x)) (inner ℂ y (shift g x - shift g y))
    linarith
  rw [← h1, inner_shift] at h2
  exact h2

/-- **Quasi-regular representations.** If the subgroup `H` is amenable, then the representation of
`Γ` on `ℓ²(Γ/H)` is weakly contained in the regular representation on `ℓ²(Γ)`. -/
theorem isWeaklyRegular_quotient (H : Subgroup Γ) (hH : Amenability.IsAmenable H)
    (x : lp (fun _ : Γ ⧸ H => ℂ) 2) :
    IsWeaklyRegular fun g : Γ => ∑' i, x (g⁻¹ • i) * conj (x i) := by
  refine isWeaklyRegular_lp x fun i _ => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective i
  have h : (QuotientGroup.mk g : Γ ⧸ H) = g • (QuotientGroup.mk 1 : Γ ⧸ H) :=
    congrArg QuotientGroup.mk (mul_one g).symm
  have h1 : Amenability.IsAmenable (stabilizer Γ (QuotientGroup.mk 1 : Γ ⧸ H)) := by
    have h2 : stabilizer Γ (QuotientGroup.mk 1 : Γ ⧸ H) = H := stabilizer_quotient H
    rw [h2]
    exact hH
  exact SoficByAmenablePermanence.isAmenable_of_mulEquiv (stabilizerEquivStabilizer h).symm h1

end Orbit

end GroupApproximation.WeaklyRegular

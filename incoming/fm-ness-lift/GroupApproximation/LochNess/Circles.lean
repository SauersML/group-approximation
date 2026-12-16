import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Isotopy classes of circles, without curves

`X` is a topological space, `Γ` a group of homeomorphisms of `X`, `p` a point and `c` a subset of
`X`, for example a circle on a surface.

* `isotopic P`: the homeomorphisms that are isotopic to the identity, where the points of `P` stay
  fixed during the isotopy.
* `fixing Γ p`: the elements of `Γ` that fix `p`.
* `Circles Γ p c`: the isotopy classes, relative to `p`, of the sets `h '' c` for `h` in
  `fixing Γ p`. They are the cosets of the subgroup of all `h` for which `h '' c` can be moved to
  `c` by an isotopy that fixes `p`.
-/

namespace GroupApproximation.LochNess

open Set

variable {X : Type*} [TopologicalSpace X]

theorem image_mul (a b : X ≃ₜ X) (c : Set X) : ⇑(a * b) '' c = a '' (b '' c) := image_comp a b c

theorem image_inv_image (a : X ≃ₜ X) (c : Set X) :
    (a⁻¹ : X ≃ₜ X) '' (a '' c) = c := by
  rw [← image_mul, inv_mul_cancel]
  exact image_id c

/-- The homeomorphisms that are isotopic to the identity by an isotopy that fixes the points
of `P`. -/
def isotopic (P : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {h | ∃ F : unitInterval → (X ≃ₜ X),
    Continuous (fun q : unitInterval × X => F q.1 q.2) ∧ F 0 = 1 ∧ F 1 = h ∧
      ∀ t, ∀ x ∈ P, F t x = x}
  one_mem' := ⟨fun _ => 1, continuous_snd, rfl, rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨F, hF, F0, F1, FP⟩ ⟨G, hG, G0, G1, GP⟩
    refine ⟨fun t => F t * G t, hF.comp (continuous_fst.prodMk hG), ?_, ?_, fun t x hx => ?_⟩
    · change F 0 * G 0 = 1
      rw [F0, G0, one_mul]
    · change F 1 * G 1 = g * h
      rw [F1, G1]
    · change F t (G t x) = x
      rw [GP t x hx, FP t x hx]
  inv_mem' := by
    rintro h ⟨F, hF, F0, F1, FP⟩
    refine ⟨fun t => h⁻¹ * F (unitInterval.symm t), ?_, ?_, ?_, fun t x hx => ?_⟩
    · exact h.symm.continuous.comp
        (hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    · change h⁻¹ * F (unitInterval.symm 0) = 1
      rw [unitInterval.symm_zero, F1, inv_mul_cancel]
    · change h⁻¹ * F (unitInterval.symm 1) = h⁻¹
      rw [unitInterval.symm_one, F0, mul_one]
    · change h.symm (F (unitInterval.symm t) x) = x
      rw [FP _ x hx, Homeomorph.symm_apply_eq, ← F1, FP 1 x hx]

theorem conj_mem_isotopic {P : Set X} {g h : X ≃ₜ X} (hg : ∀ x ∈ P, g.symm x ∈ P)
    (hh : h ∈ isotopic P) : g * h * g⁻¹ ∈ isotopic P := by
  obtain ⟨F, hF, F0, F1, FP⟩ := hh
  refine ⟨fun t => g * F t * g⁻¹, ?_, ?_, ?_, fun t x hx => ?_⟩
  · exact g.continuous.comp
      (hF.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
  · change g * F 0 * g⁻¹ = 1
    rw [F0, mul_one, mul_inv_cancel]
  · change g * F 1 * g⁻¹ = g * h * g⁻¹
    rw [F1]
  · change g (F t (g.symm x)) = x
    rw [FP t _ (hg x hx), g.apply_symm_apply]

section Fixing

variable (Γ : Subgroup (X ≃ₜ X)) (p : X)

/-- The elements of `Γ` that fix `p`. -/
def fixing : Subgroup Γ where
  carrier := {h | (h : X ≃ₜ X) p = p}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    have hh' : (h : X ≃ₜ X) p = p := hh
    change (g : X ≃ₜ X) ((h : X ≃ₜ X) p) = p
    rw [hh']
    exact hg
  inv_mem' := by
    intro g hg
    change (g : X ≃ₜ X).symm p = p
    rw [Homeomorph.symm_apply_eq]
    exact hg.symm

variable {Γ p}

/-- An element of `fixing Γ p` as a homeomorphism. -/
def toHomeo (h : fixing Γ p) : X ≃ₜ X := ((h : Γ) : X ≃ₜ X)

theorem toHomeo_mul (g h : fixing Γ p) : toHomeo (g * h) = toHomeo g * toHomeo h := rfl

theorem toHomeo_inv (g : fixing Γ p) : toHomeo g⁻¹ = (toHomeo g)⁻¹ := rfl

theorem toHomeo_one : toHomeo (1 : fixing Γ p) = 1 := rfl

theorem toHomeo_fix (h : fixing Γ p) : toHomeo h p = p := h.2

theorem conj_toHomeo_mem (g : fixing Γ p) {u : X ≃ₜ X} (hu : u ∈ isotopic {p}) :
    toHomeo g * u * (toHomeo g)⁻¹ ∈ isotopic {p} := by
  refine conj_mem_isotopic (fun x hx => ?_) hu
  rw [mem_singleton_iff.1 hx, mem_singleton_iff, Homeomorph.symm_apply_eq]
  exact (toHomeo_fix g).symm

variable (Γ p)

/-- The elements `h` for which `h '' c` can be moved to `c` by an isotopy that fixes `p`. -/
def circleGroup (c : Set X) : Subgroup (fixing Γ p) where
  carrier := {h | ∃ u ∈ isotopic ({p} : Set X), u '' c = toHomeo h '' c}
  one_mem' := ⟨1, (isotopic {p}).one_mem, rfl⟩
  mul_mem' := by
    rintro g h ⟨u, hu, hgu⟩ ⟨v, hv, hhv⟩
    refine ⟨toHomeo g * v * (toHomeo g)⁻¹ * u,
      (isotopic {p}).mul_mem (conj_toHomeo_mem g hv) hu, ?_⟩
    rw [toHomeo_mul, image_mul, hgu, image_mul, image_inv_image, image_mul, hhv, image_mul]
  inv_mem' := by
    rintro g ⟨u, hu, hgu⟩
    refine ⟨toHomeo g⁻¹ * u⁻¹ * (toHomeo g⁻¹)⁻¹,
      conj_toHomeo_mem g⁻¹ ((isotopic {p}).inv_mem hu), ?_⟩
    rw [toHomeo_inv, inv_inv, image_mul, ← hgu, image_mul, image_inv_image]

/-- The isotopy classes, relative to `p`, of the sets `h '' c` with `h` in `fixing Γ p`. -/
abbrev Circles (c : Set X) : Type _ := fixing Γ p ⧸ circleGroup Γ p c

/-- The class of `c` itself. -/
def base (c : Set X) : Circles Γ p c := QuotientGroup.mk 1

variable {Γ p} {c : Set X}

theorem smul_base (h : fixing Γ p) : h • base Γ p c = QuotientGroup.mk h := by
  change (QuotientGroup.mk (h * 1) : Circles Γ p c) = QuotientGroup.mk h
  rw [mul_one]

theorem smul_base_eq_iff (g h : fixing Γ p) :
    g • base Γ p c = h • base Γ p c ↔ g⁻¹ * h ∈ circleGroup Γ p c := by
  rw [smul_base, smul_base]
  exact QuotientGroup.eq

theorem smul_base_eq_base_iff (h : fixing Γ p) :
    h • base Γ p c = base Γ p c ↔ ∃ u ∈ isotopic ({p} : Set X), u '' c = toHomeo h '' c := by
  have h1 := smul_base_eq_iff (c := c) 1 h
  rw [one_smul, inv_one, one_mul] at h1
  exact ⟨fun h2 => h1.1 h2.symm, fun h2 => (h1.2 h2).symm⟩

/-- An element that maps `c` to itself fixes the class of `c`. -/
theorem smul_base_of_image {h : fixing Γ p} (hc : toHomeo h '' c = c) :
    h • base Γ p c = base Γ p c :=
  (smul_base_eq_base_iff h).2 ⟨1, (isotopic {p}).one_mem, (image_id c).trans hc.symm⟩

/-- Two elements that agree on `c` move the class of `c` to the same class. -/
theorem smul_base_congr {g h : fixing Γ p} (hc : ∀ x ∈ c, toHomeo g x = toHomeo h x) :
    g • base Γ p c = h • base Γ p c := by
  have h1 : toHomeo g '' c = toHomeo h '' c := image_congr hc
  have h2 : (g⁻¹ * h) • base Γ p c = base Γ p c := by
    refine smul_base_of_image ?_
    rw [toHomeo_mul, image_mul, ← h1, toHomeo_inv, image_inv_image]
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact h2.symm

/-- An element that is isotopic to the identity relative to `p` fixes every class. -/
theorem smul_eq_of_isotopic {h : fixing Γ p} (hh : toHomeo h ∈ isotopic ({p} : Set X))
    (w : Circles Γ p c) : h • w = w := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  have h1 : (g⁻¹ * h * g) • base Γ p c = base Γ p c := by
    refine (smul_base_eq_base_iff _).2 ⟨_, conj_toHomeo_mem g⁻¹ hh, ?_⟩
    rw [toHomeo_inv, inv_inv]
    rfl
  have h2 : h * g = g * (g⁻¹ * h * g) := by group
  rw [← smul_base g, ← mul_smul, h2, mul_smul, h1]

end Fixing

end GroupApproximation.LochNess

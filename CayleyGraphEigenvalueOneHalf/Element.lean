/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Kernel

/-!
# An integral element with the eigenvalue one half

Let `P` and `f` be in `ℤ[G]` with `P = P*`, `P² = D P`, `f = f*`, `f² = 9 f`, where `D > 0` is
odd and the trace of `P / D` is larger than the trace of `f / 9`. Suppose that modulo 2 there
are `u` and `v` with `u v = P` and `f v = v`. Then some `N = N*` in `ℤ[G]` has the eigenvalue
`1/2` on `ℓ²(G)`.

Lift `u` and `v` to `U` and `V` with integer coefficients and put `t = f V P`. Modulo 2 we have
`U t = P² = P`, so `P - t* U* U t = 0` modulo 2, and `2 N = P - t* U* U t - (D - 1)` defines `N`.
By the inequality of the traces some `ξ ≠ 0` has `P ξ = D ξ` and `t ξ = 0`. So `2 N ξ = ξ`.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

noncomputable section

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] {G : Type*} [Group G]

omit [Group G] in
lemma ext_coeff {a b : MonoidAlgebra R G} (h : ∀ g, a.coeff g = b.coeff g) : a = b :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

lemma mapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapRingHom G f) :=
  MonoidAlgebra.map_surjective (f : R →+ S) hf

lemma mapRingHom_adj (f : R →+* S) (a : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom G f (adj a) = adj (MonoidAlgebra.mapRingHom G f a) :=
  ext_coeff fun g => by
    rw [MonoidAlgebra.coeff_mapRingHom, adj_coeff, adj_coeff, MonoidAlgebra.coeff_mapRingHom]

end Coefficients

variable {G : Type*} [Group G]

/-- Reduction of the coefficients modulo 2. -/
def red : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod 2))

lemma red_surjective : Function.Surjective (red (G := G)) :=
  mapRingHom_surjective ZMod.intCast_surjective

lemma red_adj (a : MonoidAlgebra ℤ G) : red (adj a) = adj (red a) := mapRingHom_adj _ a

lemma red_zsmul {r : ℤ} (hr : Odd r) (a : MonoidAlgebra ℤ G) : red (r • a) = red a :=
  ext_coeff fun g => by
    have h : ((r : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hr
    rw [red, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    change ((r : ℤ) : ZMod 2) * _ = _
    rw [h, one_mul]

/-- An element that vanishes modulo 2 is divisible by 2. -/
lemma exists_two_smul {a : MonoidAlgebra ℤ G} (h : red a = 0) :
    ∃ N : MonoidAlgebra ℤ G, a = (2 : ℤ) • N := by
  refine ⟨MonoidAlgebra.ofCoeff (a.coeff.mapRange (fun r => r / 2) (by norm_num)),
    ext_coeff fun g => ?_⟩
  have h1 : ((a.coeff g : ℤ) : ZMod 2) = 0 := by
    have h2 := congrArg (fun b : MonoidAlgebra (ZMod 2) G => b.coeff g) h
    have h3 : (red a).coeff g = ((a.coeff g : ℤ) : ZMod 2) := MonoidAlgebra.coeff_mapRingHom _ _ _
    rw [← h3]
    exact h2
  have h4 : (2 : ℤ) ∣ a.coeff g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapRange_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' h4).symm

lemma two_smul_cancel {a b : MonoidAlgebra ℤ G} (h : (2 : ℤ) • a = (2 : ℤ) • b) : a = b :=
  ext_coeff fun g => by
    have h1 := congrArg (fun c : MonoidAlgebra ℤ G => c.coeff g) h
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    omega

/-- **The element with the eigenvalue one half.** -/
theorem exists_element (P f : MonoidAlgebra ℤ G) (D : ℤ) (hP : adj P = P) (hf : adj f = f)
    (hPP : P * P = D • P) (hff : f * f = (9 : ℤ) • f) (hD : 0 < D) (hodd : Odd D)
    (htr : 0 < 9 * tau P - D * tau f) (u v : MonoidAlgebra (ZMod 2) G) (huv : u * v = red P)
    (hfv : red f * v = v) :
    ∃ (N : MonoidAlgebra ℤ G) (ξ : L2 G), adj N = N ∧ ξ ≠ 0 ∧
      rep N ξ = (((1 / 2 : ℝ)) : ℂ) • ξ := by
  obtain ⟨U, rfl⟩ := red_surjective u
  obtain ⟨V, rfl⟩ := red_surjective v
  obtain ⟨t, ht⟩ : ∃ t, t = f * V * P := ⟨_, rfl⟩
  have htP : t * P = D • t := by rw [ht, mul_assoc, hPP, mul_smul_comm]
  have hft : f * t = (9 : ℤ) • t := by
    rw [ht, ← mul_assoc, ← mul_assoc, hff, smul_mul_assoc, smul_mul_assoc]
  obtain ⟨ξ, hξ, hPξ, htξ⟩ := exists_vector P f t D 9 hP hf hPP hff htP hft hD.le (by norm_num) htr
  -- modulo 2
  have hPP2 : red P * red P = red P := by rw [← map_mul, hPP, red_zsmul hodd]
  have hUt : red (U * t) = red P := by
    rw [ht, map_mul, map_mul, map_mul, hfv, ← mul_assoc, huv, hPP2]
  have hM : red (P - adj (U * t) * (U * t) - (D - 1) • 1) = 0 := by
    have h1 : red ((D - 1) • (1 : MonoidAlgebra ℤ G)) = 0 := by
      have h2 := red_zsmul hodd (1 : MonoidAlgebra ℤ G)
      rw [sub_smul, one_smul, map_sub, h2, sub_self]
    rw [map_sub, map_sub, map_mul, red_adj, hUt, ← red_adj, hP, hPP2, h1, sub_self, sub_self]
  obtain ⟨N, hN⟩ := exists_two_smul hM
  refine ⟨N, ξ, two_smul_cancel ?_, hξ, ?_⟩
  · rw [← map_smul, ← hN, map_sub, map_sub, hP, adj_mul, adj_adj, map_smul, adj_one]
  · have h1 : ((2 : ℤ) : ℂ) • rep N ξ = ξ := by
      rw [← rep_zsmul_apply, ← hN, map_sub, map_sub, op_sub, op_sub, hPξ, map_mul rep, op_mul,
        map_mul rep U t, op_mul, htξ, map_zero, map_zero, sub_zero, rep_zsmul_apply, map_one,
        op_one, ← sub_smul]
      push_cast
      rw [sub_sub_cancel, one_smul]
    have h2 : (((1 / 2 : ℝ)) : ℂ) * ((2 : ℤ) : ℂ) = 1 := by
      push_cast
      norm_num
    calc rep N ξ = ((((1 / 2 : ℝ)) : ℂ) * ((2 : ℤ) : ℂ)) • rep N ξ := by rw [h2, one_smul]
      _ = (((1 / 2 : ℝ)) : ℂ) • ξ := by rw [mul_smul, h1]

end

end CayleyGraphEigenvalueOneHalf

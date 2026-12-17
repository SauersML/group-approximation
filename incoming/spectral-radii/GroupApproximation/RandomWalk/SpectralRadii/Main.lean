import GroupApproximation.RandomWalk.SpectralRadii.Gens
import GroupApproximation.RandomWalk.SpectralRadii.Spread
import Mathlib

/-!
# Every number above 0 and up to 1 is the spectral radius of a group

The two theorems of the statement in `Defs.lean`.
-/

open Filter

namespace SpectralRadii

/-- **Every number in `(0,1]` is the spectral radius of a group.** The generating set `S` is a
finite set (no repetition), symmetric, and does not contain `1`. -/
theorem exists_spectralRadius_eq {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        spectralRadius (fun x : S => (x : G)) = r := by
  obtain ⟨H, _, K, hK, hq, hr⟩ := exists_law' h0 h1
  exact exists_finset hK hq hr

/-- **Open Problem 7.1 of Kassabov and Pak**: `X_ρ = (0,1]`. -/
theorem openProblem71 : XRho = Set.Ioc 0 1 := by
  apply Set.Subset.antisymm
  · rintro r ⟨k, hk, G, _, s, hs, rfl⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact spectralRadius_mem hs.symm
  · rintro r ⟨h0, h1⟩
    obtain ⟨G, _, S, -, hinv, hgen, hr⟩ := exists_spectralRadius_eq h0 h1
    have hne : Nonempty S := by
      by_contra h2
      rw [not_nonempty_iff] at h2
      have h3 : spectralRadius (fun x : S => (x : G)) = 0 := by
        unfold spectralRadius
        simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, zero_mul]
        exact limsup_const 0
      rw [h3] at hr
      exact h0.ne hr
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    have hτ : ∃ τ : Equiv.Perm S, ∀ x : S, ((τ x : S) : G) = (x : G)⁻¹ :=
      ⟨⟨fun x => ⟨(x : G)⁻¹, hinv _ x.2⟩, fun x => ⟨(x : G)⁻¹, hinv _ x.2⟩,
        fun x => Subtype.ext (inv_inv _), fun x => Subtype.ext (inv_inv _)⟩, fun _ => rfl⟩
    have hτ' : ∃ τ : Equiv.Perm (Fin (Fintype.card S)), ∀ i, ((e (τ i) : S) : G) = ((e i : S) : G)⁻¹ := by
      obtain ⟨τ, hτ⟩ := hτ
      refine ⟨(e.trans τ).trans e.symm, fun i => ?_⟩
      show ((e (e.symm (τ (e i))) : S) : G) = _
      rw [e.apply_symm_apply, hτ]
    have hk : 1 ≤ Fintype.card S := Fintype.card_pos
    have : Nonempty (Fin (Fintype.card S)) := ⟨⟨0, hk⟩⟩
    refine ⟨Fintype.card S, hk, G, inferInstance, fun i => ((e i : S) : G), ⟨hτ', ?_⟩, ?_⟩
    · have h2 : Set.range (fun i => ((e i : S) : G)) = (S : Set G) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp only [e.apply_symm_apply]⟩
      rw [h2, hgen]
    · obtain ⟨q, -, hq⟩ := exists_isRad (uni fun x : S => (x : G))
      have h2 := spectralRadius_eq (uni_symm hτ) (fun _ => rfl) hq
      rw [← hr, h2]
      refine spectralRadius_eq (uni_symm hτ) (fun n => ?_) hq
      rw [prob_eq_of_equiv (L := uni fun i => ((e i : S) : G)) (K := uni fun x : S => (x : G)) e
        (fun _ => by
          show 1 / (Fintype.card S : ℝ) = 1 / (Fintype.card (Fin (Fintype.card S)) : ℝ)
          rw [Fintype.card_fin]) (fun _ => rfl) n]

end SpectralRadii

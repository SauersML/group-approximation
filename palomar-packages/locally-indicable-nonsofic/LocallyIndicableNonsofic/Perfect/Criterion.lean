/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Defs
public import LocallyIndicableNonsofic.Perfect.Cut
public import LocallyIndicableNonsofic.Perfect.Late
public import Mathlib

/-!
# The criterion

To apply the criterion to a group `G`, give a term of `FreeCopies G`: this structure in `Defs.lean` lists all hypotheses, (H0) to
(H4).  The conclusion is `FreeCopies.central_to_one`: every good enough approximate representation of `G` by unitary matrices, of
any size, sends the central element close to `1`, in the normalised Hilbert--Schmidt norm `mnorm`.  This is the finite form of
the statement that every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix algebras sends it to `1`;
ultraproducts are not used here.

So if the central element is not `1`, then `G` is not hyperlinear (`not_isHyperlinear_of_freeCopies` in `Solution.lean`).
-/

@[expose] public section

namespace LocallyIndicableNonsofic.FreeCopies

open Filter Perfect

variable {G : Type} [Group G] (H : FreeCopies G)

/-- The same data, with finitely many generators and with numbers for some of the rooms. -/
theorem exists_copying : ∃ (S : Type) (_ : Finite S) (D : Copying S G), D.c = H.central := by
  obtain ⟨T, hT, hfin⟩ := (Subgroup.fg_iff _).1 H.finGen
  let f : ℕ ↪ H.Room := Infinite.natEmbedding H.Room
  have hf : ∀ {j k : ℕ}, j ≠ k → f j ≠ f k := fun h e => h (f.injective e)
  refine ⟨{t // t ∈ T}, hfin.to_subtype, {
    A := H.A
    s := fun t => t.1
    gen := by
      have h1 : Set.range (fun t : {t // t ∈ T} => t.1) = T := Subtype.range_coe
      rw [h1, hT]
    P := H.P
    emb := H.incl
    emb_mem := H.incl_mem
    room := fun k => H.copy (f k)
    inf := H.everywhere
    σ := H.swap
    p := fun k => H.carry (f k)
    x := H.switch
    c := H.central
    z := H.check
    c_comm := H.central_comm
    σ_comm := fun a ha => by rw [← sq]; exact H.swap_sq_comm ⟨a, ha⟩
    z_mem := H.check.2
    mirror_comm := fun a ha b hb => H.outside_comm ⟨a, ha⟩ ⟨b, hb⟩
    x_comm := fun a ha => H.switch_comm ⟨a, ha⟩
    sign := by rw [H.check_switch, mul_assoc]
    p_room := fun k a => H.carry_copy (f k) a
    p_comm := fun j k h a => H.carry_comm (f j) (f k) (hf h) a
    room_comm := fun j k h b b' => H.copy_comm (f j) (f k) (hf h) b b'
    inf_comm := fun b k b' => H.everywhere_comm b (f k) b' }, rfl⟩

/-- The central element goes to `1` in all models. -/
theorem late_central {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 H.central : Mat M.1) - 1) ≤ ε := by
  obtain ⟨S, hS, D, hD⟩ := H.exists_copying
  haveI := Fintype.ofFinite S
  rw [← hD]
  exact Perfect.central_to_one (fun g => (D.c_comm g).eq) (fun ω hω hω1 => D.away hω hω1) hε

/-- **The criterion, strong form.**  For each `ε` there are a finite set `F` and a `δ > 0` such that every map from `G` to unitary
matrices that is multiplicative on `F` up to `δ` sends the central element to a matrix with distance at most `ε` from `1`. -/
theorem central_to_one {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : G → UMat d),
    (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) →
      mnorm ((φ H.central : Mat d) - 1) ≤ ε := by
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 (H.late_central hε)
  exact ⟨F, δ, hδ, fun d φ hφ => h ⟨d, φ⟩ hφ⟩

end LocallyIndicableNonsofic.FreeCopies

/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.Chains

/-!
# Barycentric subdivision is a chain map

The faces inside the subdivided simplex cancel in pairs.

Adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for 4.37;
shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

section BarycenterReindex

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-
The barycenter of a standard simplex is invariant under reindexing by an
 equivalence.
-/
theorem stdSimplex_map_barycenter_equiv (e : X ≃ Y) [Nonempty X] [Nonempty Y] :
    stdSimplex.map (S := ℝ) (X := X) (Y := Y) e
        (stdSimplex.barycenter (X := X) (𝕜 := ℝ))
      = stdSimplex.barycenter (X := Y) (𝕜 := ℝ) := by
  classical
  apply stdSimplex.ext
  funext y
  -- for an equivalence each fiber has exactly one point, namely `e.symm y`
  change FunOnFinite.linearMap ℝ ℝ e (fun _ ↦ (Fintype.card X : ℝ)⁻¹) y = (Fintype.card Y : ℝ)⁻¹
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (e.symm y)]
  · exact congrArg (fun k : ℕ ↦ (k : ℝ)⁻¹) (Fintype.card_congr e)
  · intro b hb hne
    exact absurd ((Equiv.eq_symm_apply e).mpr (Finset.mem_filter.mp hb).2) hne
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.apply_symm_apply y⟩)).elim

/-- If two maps out of the prefix domain differ only by a permutation of that
 domain, then the corresponding prefix barycenters are equal. -/
theorem prefixBarycenter_eq_of_prefix_reindex {n : ℕ}
    {π π' : Equiv.Perm (Fin (n + 1))} {k : Fin (n + 1)}
    (e : Equiv.Perm (Fin (k.val + 1)))
    (h : ∀ t : Fin (k.val + 1),
      prefixVertex n π k t = prefixVertex n π' k (e t)) :
    prefixBarycenter n π k = prefixBarycenter n π' k := by
  classical
  unfold prefixBarycenter
  calc
    stdSimplex.map (S := ℝ) (prefixVertex n π k)
        (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))
        = stdSimplex.map (S := ℝ) ((prefixVertex n π' k) ∘ e)
          (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := by
            congr 1
            funext t
            exact h t
    _ = stdSimplex.map (S := ℝ) (prefixVertex n π' k)
          (stdSimplex.map (S := ℝ) e
            (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))) := by
            rw [stdSimplex.map_comp_apply]
    _ = stdSimplex.map (S := ℝ) (prefixVertex n π' k)
          (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := by
            rw [stdSimplex_map_barycenter_equiv e]

end BarycenterReindex

/-! ## Internal adjacent swap on prefix barycenters -/

/-
Reindexing identity for the internal adjacent swap.  This is the raw
 vertex-level fact behind `prefixBarycenter_internal_swap_eq`.

Here `τ` swaps the ambient vertices `i` and `i+1`.  If `k ≠ i`, then the
 `k`-prefix for `π` is the same finite set as the `k`-prefix for `τ.trans π`,
 up to a permutation of the prefix domain.
-/
theorem prefixVertex_internal_swap_reindex {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    ∃ e : Equiv.Perm (Fin (k.val + 1)),
      ∀ t : Fin (k.val + 1),
        prefixVertex (n + 1) π k t =
          prefixVertex (n + 1)
            ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k (e t) := by
  rcases lt_trichotomy k.val i.val with hlt | heq | hgt
  · -- all positions of the prefix lie below `i`, so the swap does not touch them
    refine ⟨Equiv.refl _, fun t ↦ ?_⟩
    have ht := t.isLt
    have hkn : k.val + 1 ≤ n + 2 := k.isLt
    have h1 : Fin.castLE hkn t ≠ Fin.castSucc i := fun h ↦ by
      have h' : t.val = i.val := congrArg Fin.val h
      omega
    have h2 : Fin.castLE hkn t ≠ Fin.succ i := fun h ↦ by
      have h' : t.val = i.val + 1 := congrArg Fin.val h
      omega
    exact (congrArg π (Equiv.swap_apply_of_ne_of_ne h1 h2)).symm
  · exact absurd (Fin.ext (show k.val = (Fin.castSucc i).val from heq)) hk
  · -- both positions `i` and `i + 1` lie in the prefix, so the swap acts on it
    have hkn : k.val + 1 ≤ n + 2 := k.isLt
    have ha : i.val < k.val + 1 := by omega
    have hb : i.val + 1 < k.val + 1 := by omega
    refine ⟨Equiv.swap ⟨i.val, ha⟩ ⟨i.val + 1, hb⟩, fun t ↦ ?_⟩
    have h := (Fin.castLE_injective hkn).swap_apply ⟨i.val, ha⟩ ⟨i.val + 1, hb⟩
      (Equiv.swap ⟨i.val, ha⟩ ⟨i.val + 1, hb⟩ t)
    rw [Equiv.swap_apply_self] at h
    exact (congrArg π h).symm

/-- Prefix barycenters are unchanged by the internal adjacent swap, except at
 the deleted prefix index itself.

This is the main local affine fact needed for the internal-face cancellation in
 the proof that barycentric subdivision commutes with the singular boundary. -/
theorem prefixBarycenter_internal_swap_eq {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    prefixBarycenter (n + 1) π k =
      prefixBarycenter (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k := by
  classical
  rcases prefixVertex_internal_swap_reindex π i k hk with ⟨e, he⟩
  exact prefixBarycenter_eq_of_prefix_reindex e he

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/-- If two affine subdivision maps have the same prefix barycenters away from a
coordinate `i`, then they agree on the hyperface where the `i`-th barycentric
coordinate of the input is zero.

This is the generic linear-algebra lemma behind the internal adjacent-swap face
identity. -/
theorem affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq {m : ℕ}
    (π π' : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) (x : Delta m)
    (hx : x i = 0)
    (hprefix : ∀ k : Fin (m + 1), k ≠ i →
      prefixBarycenter m π k = prefixBarycenter m π' k) :
    affineSubdivMap m π x = affineSubdivMap m π' x := by
  apply stdSimplex.ext
  funext j
  rw [affineSubdivMap_apply, affineSubdivMap_apply]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [hx]
  · rw [hprefix k hki]

/-- Internal adjacent-swap affine face identity.

Let `τ` be the adjacent transposition swapping the `i`-th and `(i+1)`-st
positions in `Fin (n+2)`.  The two affine subdivision maps associated to `π`
and `τ.trans π` agree on the hyperface where the deleted internal coordinate
`Fin.castSucc i` is zero.

In particular, after precomposition with the ordinary coface map
`δ_i : Δ^n → Δ^(n+1)` whose image is this hyperface, this gives the usual
identity

`a_π ∘ δ_i = a_(τ.trans π) ∘ δ_i`.

The coface map itself is intentionally not mentioned in the statement, so the
lemma does not depend on how the face maps are defined. -/
theorem affineSubdiv_face_internal_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) (x : Delta (n + 1))
    (hx : x (Fin.castSucc i) = 0) :
    affineSubdivMap (n + 1) π x =
      affineSubdivMap (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) x := by
  exact affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
    π ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
    (Fin.castSucc i) x hx
    (fun k hk => prefixBarycenter_internal_swap_eq π i k hk)

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/-- The adjacent entries `i` and `i+1` in `Fin (n+2)` are distinct. -/
theorem castSucc_ne_succ_adjacent {n : ℕ} (i : Fin (n + 1)) :
    Fin.castSucc i ≠ Fin.succ i := by
  intro h
  have h' : i.val = i.val + 1 := congrArg Fin.val h
  omega

/-- Unit-valued sign identity for left composition by the adjacent transposition
swapping `i` and `i+1`.

The order is chosen to match the affine internal-swap lemma, where the swapped
permutation is written

`(Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π`.
-/
theorem permSign_units_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    Equiv.Perm.sign
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
      = - Equiv.Perm.sign π := by
  let τ : Equiv.Perm (Fin (n + 2)) :=
    Equiv.swap (Fin.castSucc i) (Fin.succ i)
  have hτ : Equiv.Perm.sign τ = (-1 : ℤˣ) := by
    dsimp [τ]
    exact Equiv.Perm.sign_swap (castSucc_ne_succ_adjacent i)
  calc
    Equiv.Perm.sign (τ.trans π)
        = Equiv.Perm.sign π * Equiv.Perm.sign τ := by
          exact Equiv.Perm.sign_trans τ π
    _ = Equiv.Perm.sign π * (-1 : ℤˣ) := by
          rw [hτ]
    _ = - Equiv.Perm.sign π := mul_neg_one _

/-- Integer-valued version of `permSign_units_adjacent_swap`. -/
theorem permSign_int_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    ((Equiv.Perm.sign
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) : ℤˣ) : ℤ)
      = - ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [permSign_units_adjacent_swap, Units.val_neg]

/-- Coefficient-ring sign identity for the internal adjacent-swap cancellation.

This is the lemma needed to pair the internal boundary face coming from `π` with
that coming from the adjacent-swapped permutation. -/
theorem permSignCoeff_adjacent_swap (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    permSignCoeff R ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
      = - permSignCoeff R π := by
  have h := permSign_int_adjacent_swap π i
  unfold permSignCoeff
  rw [h, Int.cast_neg]

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/-
Compatibility of prefix barycenters with the last-face boundary data.

If the first `n+1` values of `π` factor through a face inclusion `ι` by an
induced permutation `ρ`, then the `k`-th prefix barycenter of the
`π`-subdivision of `Δ^(n+1)` is the image under `ι` of the corresponding
`k`-th prefix barycenter of the `ρ`-subdivision of the boundary `Δ^n`.
-/
theorem prefixBarycenter_castSucc_eq_map_of_prefix {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (k : Fin (n + 1)) :
    prefixBarycenter (n + 1) π (Fin.castSucc k)
      = stdSimplex.map (S := ℝ) ι (prefixBarycenter n ρ k) := by
  -- By definition of `prefixVertex`, we can rewrite the left-hand side using the hypothesis `hιρ`.
  have h_prefixVertex : prefixVertex (n + 1) π (Fin.castSucc k)
      = fun i => ι (ρ ⟨i.val, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt k.2)⟩) := by
    funext i
    exact (hιρ ⟨i.val, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt k.2)⟩).symm
  unfold prefixBarycenter
  rw [h_prefixVertex]
  exact (stdSimplex.map_comp_apply (S := ℝ) (prefixVertex n ρ k) ι
    (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))).symm

/-
Last-face affine identity, in coordinate-face form.

Let `x : Δ^(n+1)` lie on the final domain face, so its last coordinate is zero.
Let `y : Δ^n` be the point obtained by deleting that last coordinate, expressed
here by the coordinate equality `hy`.

Under face data `(ι,ρ)` satisfying `ι (ρ t) = π (Fin.castSucc t)`, the affine
subdivision map for `π` on `x` equals the face inclusion `ι` applied to the
affine subdivision map for `ρ` on `y`.
-/
theorem affineSubdiv_face_last_eq_boundary_subdiv_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (x : Delta (n + 1)) (y : Delta n)
    (hxlast : x ⟨n + 1, by omega⟩ = 0)
    (hy : ∀ k : Fin (n + 1), y k = x (Fin.castSucc k)) :
    affineSubdivMap (n + 1) π x
      = stdSimplex.map (S := ℝ) ι (affineSubdivMap n ρ y) := by
  apply stdSimplex.ext
  funext j
  have h0 : x (Fin.last (n + 1)) = 0 := hxlast
  have h1 : ∀ k : Fin (n + 1),
      x (Fin.castSucc k) * prefixBarycenter (n + 1) π (Fin.castSucc k) j
        = ∑ i with ι i = j, y k * prefixBarycenter n ρ k i := by
    intro k
    rw [← hy k, prefixBarycenter_castSucc_eq_map_of_prefix π ι ρ hιρ k, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, Finset.mul_sum]
  rw [affineSubdivMap_apply, Fin.sum_univ_castSucc, h0, zero_mul, add_zero, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply, Finset.sum_congr rfl (fun k _ ↦ h1 k), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (affineSubdivMap_apply n ρ y i).symm

/-- A slightly shorter alias for the last-face affine identity. -/
theorem affineSubdiv_face_last_eq_boundary_subdiv {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (x : Delta (n + 1)) (y : Delta n)
    (hxlast : x ⟨n + 1, by omega⟩ = 0)
    (hy : ∀ k : Fin (n + 1), y k = x (Fin.castSucc k)) :
    affineSubdivMap (n + 1) π x
      = stdSimplex.map (S := ℝ) ι (affineSubdivMap n ρ y) :=
  affineSubdiv_face_last_eq_boundary_subdiv_of_faceData π ι ρ hιρ x y hxlast hy

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open Equiv Equiv.Perm

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace AffineBarycentricSubdivision

/-- The last vertex of `Fin (n+2)`. -/
def lastVertex (n : ℕ) : Fin (n + 2) :=
  ⟨n + 1, by omega⟩

@[simp] theorem lastVertex_val (n : ℕ) : (lastVertex n).val = n + 1 := rfl

/-- Extend a permutation of the first `n+1` indices to a permutation of
`Fin (n+2)` fixing the last index.

This uses Mathlib's `viaFintypeEmbedding`, so its sign is exactly the sign of
`ρ`. -/
noncomputable def extendLastPerm {n : ℕ}
    (ρ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) :=
  ρ.viaFintypeEmbedding (Fin.castSuccOrderEmb.toEmbedding)

@[simp] theorem sign_extendLastPerm {n : ℕ}
    (ρ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (extendLastPerm ρ) = Equiv.Perm.sign ρ := by
  classical
  unfold extendLastPerm
  exact Equiv.Perm.viaFintypeEmbedding_sign ρ (Fin.castSuccOrderEmb.toEmbedding)

/-- The order-preserving insertion permutation that sends the last domain vertex
to `j` and sends the first `n+1` domain vertices to the remaining target vertices
in increasing order.

It is implemented as:

1. `finRotate (n+2)`, sending the last input position to `0` and shifting the
   other positions to successors;
2. `j.cycleRange.symm`, sending `0` to `j` and successors to `j.succAbove _`.
-/
noncomputable def insertLastPerm {n : ℕ} (j : Fin (n + 2)) :
    Equiv.Perm (Fin (n + 2)) :=
  (finRotate (n + 2)).trans j.cycleRange.symm

@[simp] theorem insertLastPerm_last {n : ℕ} (j : Fin (n + 2)) :
    insertLastPerm j (lastVertex n) = j := by
  -- `finRotate` sends the last element to `0`, and `cycleRange.symm` sends `0` to `j`.
  have h : finRotate (n + 2) (lastVertex n) = 0 := finRotate_last
  show j.cycleRange.symm (finRotate (n + 2) (lastVertex n)) = j
  rw [h]
  exact Fin.cycleRange_symm_zero j

@[simp] theorem insertLastPerm_castSucc {n : ℕ} (j : Fin (n + 2))
    (t : Fin (n + 1)) :
    insertLastPerm j (Fin.castSucc t) = j.succAbove t := by
  classical
  unfold insertLastPerm
  -- `finRotate` sends `castSucc t` to `t.succ`, and `cycleRange.symm` sends
  -- `t.succ` to `j.succAbove t`.
  first
    | (simp; done)
    | rw [Equiv.trans_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.cycleRange_symm_succ]

/-- Sign of the insertion permutation. -/
theorem sign_insertLastPerm {n : ℕ} (j : Fin (n + 2)) :
    Equiv.Perm.sign (insertLastPerm j)
      = (-1 : ℤˣ) ^ (n + 1) * (-1 : ℤˣ) ^ j.val := by
  classical
  unfold insertLastPerm
  calc
    Equiv.Perm.sign ((finRotate (n + 2)).trans j.cycleRange.symm)
        = Equiv.Perm.sign j.cycleRange.symm
            * Equiv.Perm.sign (finRotate (n + 2)) := by
          exact Equiv.Perm.sign_trans (finRotate (n + 2)) j.cycleRange.symm
    _ = Equiv.Perm.sign j.cycleRange
            * Equiv.Perm.sign (finRotate (n + 2)) := by
          simp
    _ = (-1 : ℤˣ) ^ j.val * (-1 : ℤˣ) ^ (n + 1) := by
          simp [sign_finRotate]
    _ = (-1 : ℤˣ) ^ (n + 1) * (-1 : ℤˣ) ^ j.val := by
          ac_rfl

/-
Factorization of a permutation from last-face data.

If `π last = j` and, on the remaining first `n+1` domain vertices,
`π` is `j.succAbove ∘ ρ`, then `π` factors as the extension of `ρ` followed by
insertion of `j` in the last position.
-/
theorem factor_lastFace_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    π = (extendLastPerm ρ).trans (insertLastPerm j) := by
  classical
  apply Equiv.ext
  intro x
  change π x = insertLastPerm j (extendLastPerm ρ x)
  by_cases hx : x = lastVertex n
  · subst x
    rw [← hj]
    have hext : extendLastPerm ρ (lastVertex n) = lastVertex n := by
      have hmem : lastVertex n ∉ Set.range (Fin.castSuccOrderEmb (n := n + 1)).toEmbedding := by
        rintro ⟨t, ht⟩
        have hval : t.val = n + 1 := congrArg Fin.val ht
        have := t.isLt
        omega
      exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range ρ
        Fin.castSuccOrderEmb.toEmbedding hmem
    rw [hext, insertLastPerm_last]
  · have hlast : x ≠ Fin.last (n + 1) := by
      simpa [lastVertex, Fin.last] using hx
    let t : Fin (n + 1) := x.castPred hlast
    have ht : Fin.castSucc t = x := Fin.castSucc_castPred x hlast
    have hext : extendLastPerm ρ x = Fin.castSucc (ρ t) := by
      rw [← ht]
      exact Equiv.Perm.viaFintypeEmbedding_apply_image ρ
        Fin.castSuccOrderEmb.toEmbedding t
    rw [hext, insertLastPerm_castSucc]
    exact ((hρ t).trans (congrArg π ht)).symm

/-- Unit-valued last-face sign identity, in the face-data form used by the
last-face affine identity. -/
theorem permSign_units_last_face_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    ((-1 : ℤˣ) ^ (n + 1)) * Equiv.Perm.sign π
      = ((-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ := by
  classical
  have hfac := factor_lastFace_of_faceData π j ρ hj hρ
  calc
    ((-1 : ℤˣ) ^ (n + 1)) * Equiv.Perm.sign π
        = ((-1 : ℤˣ) ^ (n + 1))
            * Equiv.Perm.sign ((extendLastPerm ρ).trans (insertLastPerm j)) := by
          rw [hfac]
    _ = ((-1 : ℤˣ) ^ (n + 1))
            * (Equiv.Perm.sign (insertLastPerm j) * Equiv.Perm.sign (extendLastPerm ρ)) := by
          rw [Equiv.Perm.sign_trans]
    _ = ((-1 : ℤˣ) ^ (n + 1))
            * (((-1 : ℤˣ) ^ (n + 1) * (-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ) := by
          rw [sign_insertLastPerm, sign_extendLastPerm]
    _ = ((-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ := by
          -- `(-1)^(n+1) * (-1)^(n+1) = 1` in `ℤˣ`.
          have hsq : ((-1 : ℤˣ) ^ (n + 1)) * ((-1 : ℤˣ) ^ (n + 1)) = 1 := by
            rw [← pow_add]
            have : (n + 1) + (n + 1) = 2 * (n + 1) := by omega
            rw [this, pow_mul]
            norm_num
          rw [← mul_assoc, ← mul_assoc, hsq, one_mul]

/-- Coefficient-ring last-face sign identity.  This is the version to use in the
barycentric subdivision boundary computation. -/
theorem permSignCoeff_last_face_of_faceData (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    ((-1 : R) ^ (n + 1)) * permSignCoeff R π
      = ((-1 : R) ^ j.val) * permSignCoeff R ρ := by
  classical
  have h := congrArg (fun u : ℤˣ => ((u : ℤ) : R))
    (permSign_units_last_face_of_faceData π j ρ hj hρ)
  unfold permSignCoeff
  simpa [Int.cast_mul, Int.cast_pow] using h

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/--
A fixed-point-free involution cancellation principle for finite sums.

In the barycentric subdivision proof, `α` is `Equiv.Perm (Fin (n+2))`,
`ι π = (swap i i+1).trans π`, and `f π` is the corresponding internal face term.
-/
theorem finite_sum_cancel_of_fixedPointFree_involution
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (f : α → M) (hpair : ∀ a, f (ι a) = - f a) :
    (∑ a : α, f a) = 0 := by
  classical
  -- Mathlib's non-dependent involution cancellation lemma.
  -- Its result is phrased as a sum over membership in a finset; with `univ`
  -- this is exactly the ordinary Fintype sum.
  have hmain : (∑ a ∈ (Finset.univ : Finset α), f a) = 0 := by
    simpa using
      (Finset.sum_ninvolution
        (s := (Finset.univ : Finset α))
        (f := f)
        (g := ι)
        (hg₁ := by
          intro a
          rw [hpair a]
          exact add_neg_cancel (f a))
        (hg₂ := by
          intro a _ha
          exact hneq a)
        (g_mem := by
          intro a
          simp)
        (hg₃ := by
          intro a
          exact hιι a))
  simpa using hmain

/-- Internal barycentric boundary faces cancel for each fixed internal face index. -/
theorem internal_faces_cancel_for_index
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (T : α → M) (hT : ∀ a, T (ι a) = - T a) :
    (∑ a : α, T a) = 0 :=
  finite_sum_cancel_of_fixedPointFree_involution ι hιι hneq T hT

/-- Double internal-face cancellation after summing over all internal face indices. -/
theorem internal_faces_double_sum_cancel
    {ιx α M : Type} [Fintype ιx] [Fintype α] [DecidableEq α] [AddCommGroup M]
    (swapFor : ιx → α → α)
    (hswap_invol : ∀ i, Function.Involutive (swapFor i))
    (hswap_ne : ∀ i a, swapFor i a ≠ a)
    (T : α → ιx → M)
    (hpair : ∀ i a, T (swapFor i a) i = - T a i) :
    (∑ a : α, ∑ i : ιx, T a i) = 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact internal_faces_cancel_for_index
    (swapFor i) (hswap_invol i) (hswap_ne i) (fun a => T a i) (hpair i)

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace AffineBarycentricSubdivision

/-! ## 1. Naturality of `toSSetObjEquiv` and the topological coface map -/

/-- **Naturality of `TopCat.toSSetObjEquiv`.** Applying the simplicial-set map
`(toSSet.obj X).map g.op` corresponds, under `toSSetObjEquiv`, to precomposition
with the topological realization `toTop₀.map g` of the simplex-category morphism
`g`. -/
theorem toSSetObjEquiv_map_op_naturality (X : TopCat.{0}) (n m : ℕ)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋m⦌ : SimplexCategory))) :
    (TopCat.toSSetObjEquiv X (Opposite.op (⦋n⦌ : SimplexCategory)))
        ((TopCat.toSSet.obj X).map g.op σ)
      = (TopCat.toSSetObjEquiv X (Opposite.op (⦋m⦌ : SimplexCategory)) σ).comp
          (SimplexCategory.toTop₀.map g).hom := by
  apply ContinuousMap.ext
  intro x
  first
    | rfl
    | (simp only [TopCat.toSSetObjEquiv, TopCat.toSSet]; rfl)

/-- Applying a map of simplex categories to a singular simplex is the composition with the affine
map of the standard simplices. -/
theorem singularSimplexAsContinuousMap_map_op (X : TopCat.{0}) {n m : ℕ}
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (σ : singularSimplices X m) :
    singularSimplexAsContinuousMap X n ((TopCat.toSSet.obj X).map g.op σ)
      = (singularSimplexAsContinuousMap X m σ).comp
          ⟨stdSimplex.map (S := ℝ) (X := Fin (n + 1)) (Y := Fin (m + 1)) (fun i ↦ g.toOrderHom i),
            stdSimplex.continuous_map _⟩ := by
  apply ContinuousMap.ext
  intro x
  have h := congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ↦ f (bridge n x))
    (toSSetObjEquiv_map_op_naturality X n m g σ)
  exact h.trans (congrArg (X.toSSetObjEquiv (Opposite.op (⦋m⦌ : SimplexCategory)) σ)
    (bridge_map (fun i ↦ g.toOrderHom i) x).symm)

/-- The topological coface map `Δⁿ → Δⁿ⁺¹` deleting the `k`-th vertex, as the
affine inclusion sending vertex `t` to vertex `k.succAbove t`. -/
noncomputable def cofaceTop (n : ℕ) (k : Fin (n + 2)) : C(Delta n, Delta (n + 1)) :=
  ⟨stdSimplex.map (S := ℝ) (Fin.succAbove k), stdSimplex.continuous_map _⟩

/-- The `k`-coordinate of `cofaceTop n k y` is zero: the affine coface never hits
the deleted vertex `k`. -/
theorem cofaceTop_apply_base (n : ℕ) (k : Fin (n + 2)) (y : Delta n) :
    (cofaceTop n k y : Fin (n + 2) → ℝ) k = 0 := by
  show (stdSimplex.map (S := ℝ) (Fin.succAbove k) y : Fin (n + 2) → ℝ) k = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro x hx
  exact (Fin.succAbove_ne k x (Finset.mem_filter.mp hx).2).elim

/-- The last coface `cofaceTop n (last)` is the standard `castSucc` inclusion:
its `castSucc t` coordinate is the `t` coordinate of `y`. -/
theorem cofaceTop_last_castSucc (n : ℕ) (t : Fin (n + 1)) (y : Delta n) :
    (cofaceTop n (Fin.last (n + 1)) y : Fin (n + 2) → ℝ) (Fin.castSucc t) = y t := by
  show (stdSimplex.map (S := ℝ) (Fin.succAbove (Fin.last (n + 1))) y : Fin (n + 2) → ℝ)
      (Fin.castSucc t) = y t
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_last]
  rw [Finset.sum_eq_single t]
  · intro b hb hbt
    exact (hbt (Fin.castSucc_injective _ (Finset.mem_filter.mp hb).2)).elim
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- **Face as a continuous map.** The `k`-th boundary face of a singular simplex
is, under `toSSetObjEquiv`, the precomposition with the topological coface
`cofaceTop n k`. -/
theorem faceSimplex_continuousMap (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : singularSimplices X (n + 1)) :
    singularSimplexAsContinuousMap X n (AlexanderWhitney.faceSimplex X n k σ)
      = (singularSimplexAsContinuousMap X (n + 1) σ).comp (cofaceTop n k) := by
  refine (singularSimplexAsContinuousMap_map_op X (SimplexCategory.δ k) σ).trans ?_
  rfl

/-! ## 2. The subdivision summand as a map -/

/-- The barycentric subdivision summand `σ ∘ a_π`, viewed as a continuous map. -/
theorem barycentricSubdivSimplex_continuousMap (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    singularSimplexAsContinuousMap X n (barycentricSubdivSimplex X n π σ)
      = (singularSimplexAsContinuousMap X n σ).comp (affineSubdivContinuousMap n π) := by
  rw [barycentricSubdivSimplex, asContinuousMap_asSimplex]

/-! ## 3. Internal-face bridge: affine faces agree under adjacent swap -/

/-- **Internal-face identity at the chain level.** For an internal face index
`castSucc i`, the corresponding boundary face of the `π`-subdivision summand
equals that of the adjacent-swapped permutation summand. -/
theorem faceSimplex_internal_swap_eq (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) (σ : singularSimplices X (n + 1)) :
    AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
        (barycentricSubdivSimplex X (n + 1) π σ)
      = AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
          (barycentricSubdivSimplex X (n + 1)
            ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) σ) := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, faceSimplex_continuousMap,
    barycentricSubdivSimplex_continuousMap, barycentricSubdivSimplex_continuousMap]
  apply ContinuousMap.ext
  intro y
  simp only [ContinuousMap.comp_apply, affineSubdivContinuousMap_apply]
  congr 1
  exact affineSubdiv_face_internal_swap π i (cofaceTop n (Fin.castSucc i) y)
    (cofaceTop_apply_base n (Fin.castSucc i) y)

/-! ## 4. Last-face bridge and the last-face permutation bookkeeping -/

/-- `extendLastPerm ρ` sends `castSucc t` to `castSucc (ρ t)`. -/
theorem extendLastPerm_castSucc {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    extendLastPerm ρ (Fin.castSucc t) = Fin.castSucc (ρ t) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image ρ Fin.castSuccOrderEmb.toEmbedding t

/-- `extendLastPerm ρ` fixes the last vertex. -/
theorem extendLastPerm_lastVertex {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) :
    extendLastPerm ρ (lastVertex n) = lastVertex n := by
  have hmem : (lastVertex n) ∉ Set.range (Fin.castSuccOrderEmb (n := n + 1)).toEmbedding := by
    rintro ⟨t, ht⟩
    have hval : t.val = n + 1 := congrArg Fin.val ht
    have := t.isLt
    omega
  exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range ρ
    Fin.castSuccOrderEmb.toEmbedding hmem

/-- The image of `(j, ρ)` under the last-face decomposition sends the last vertex
to `j`. -/
theorem lastFaceMap_apply_last {n : ℕ} (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1))) :
    ((extendLastPerm ρ).trans (insertLastPerm j)) (lastVertex n) = j := by
  rw [Equiv.trans_apply, extendLastPerm_lastVertex, insertLastPerm_last]

/-- The image of `(j, ρ)` under the last-face decomposition sends `castSucc t` to
`j.succAbove (ρ t)`. -/
theorem lastFaceMap_apply_castSucc {n : ℕ} (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) :
    ((extendLastPerm ρ).trans (insertLastPerm j)) (Fin.castSucc t) = j.succAbove (ρ t) := by
  rw [Equiv.trans_apply, extendLastPerm_castSucc, insertLastPerm_castSucc]

/-- **Last-face identity at the chain level, face-data form.** If `j = π (last)`
and, on the remaining vertices, `π` is `j.succAbove ∘ ρ`, then the last boundary
face of the `π`-subdivision summand is the `ρ`-subdivision summand of the `j`-th
boundary face of `σ`. -/
theorem faceSimplex_last_eq_subdiv_faceData (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1)))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t))
    (σ : singularSimplices X (n + 1)) :
    AlexanderWhitney.faceSimplex X n (lastVertex n)
        (barycentricSubdivSimplex X (n + 1) π σ)
      = barycentricSubdivSimplex X n ρ (AlexanderWhitney.faceSimplex X n j σ) := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, barycentricSubdivSimplex_continuousMap,
    barycentricSubdivSimplex_continuousMap, faceSimplex_continuousMap]
  apply ContinuousMap.ext
  intro y
  simp only [ContinuousMap.comp_apply, affineSubdivContinuousMap_apply]
  congr 1
  -- key affine identity: a_π (cofaceTop last y) = cofaceTop j (a_ρ y)
  have hx :=
    affineSubdiv_face_last_eq_boundary_subdiv π (Fin.succAbove j) ρ hρ
      (cofaceTop n (lastVertex n) y) y
      (cofaceTop_apply_base n (lastVertex n) y)
      (fun k => (cofaceTop_last_castSucc n k y).symm)
  -- `cofaceTop n j` is exactly `stdSimplex.map (j.succAbove)`
  rw [hx]
  rfl

/-! ## 5. The last-face reindexing equivalence -/

/-- The map underlying the last-face decomposition equivalence:
`(j, ρ) ↦ (extendLastPerm ρ).trans (insertLastPerm j)`. -/
noncomputable def lastFaceMap (n : ℕ) :
    (Fin (n + 2) × Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 2)) :=
  fun p => (extendLastPerm p.2).trans (insertLastPerm p.1)

theorem lastFaceMap_injective (n : ℕ) : Function.Injective (lastFaceMap n) := by
  rintro ⟨j, ρ⟩ ⟨j', ρ'⟩ h
  simp only [lastFaceMap] at h
  have hj : j = j' := by
    have h1 : ((extendLastPerm ρ).trans (insertLastPerm j)) (lastVertex n)
        = ((extendLastPerm ρ').trans (insertLastPerm j')) (lastVertex n) := by rw [h]
    rwa [lastFaceMap_apply_last, lastFaceMap_apply_last] at h1
  subst hj
  have hρ : ρ = ρ' := by
    apply Equiv.ext
    intro t
    have h2 : ((extendLastPerm ρ).trans (insertLastPerm j)) (Fin.castSucc t)
        = ((extendLastPerm ρ').trans (insertLastPerm j)) (Fin.castSucc t) := by rw [h]
    rw [lastFaceMap_apply_castSucc, lastFaceMap_apply_castSucc] at h2
    exact Fin.succAbove_right_injective h2
  subst hρ
  rfl

/-- The last-face decomposition equivalence
`(Fin (n+2) × Perm (Fin (n+1))) ≃ Perm (Fin (n+2))`. -/
noncomputable def lastFaceEquiv (n : ℕ) :
    (Fin (n + 2) × Equiv.Perm (Fin (n + 1))) ≃ Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (lastFaceMap n) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨lastFaceMap_injective n, ?_⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ (n + 1)])

@[simp] theorem lastFaceEquiv_apply (n : ℕ) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    lastFaceEquiv n p = (extendLastPerm p.2).trans (insertLastPerm p.1) := rfl

/-! ## 6. Internal involution facts -/

theorem internalSwap_involutive {n : ℕ} (i : Fin (n + 1)) :
    Function.Involutive
      (fun π : Equiv.Perm (Fin (n + 2)) =>
        (Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) := by
  intro π
  ext x
  simp [Equiv.trans_apply, Equiv.swap_apply_self]

theorem internalSwap_ne {n : ℕ} (i : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 2))) :
    (Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π ≠ π := by
  intro h
  have hh := congrArg (fun e : Equiv.Perm (Fin (n + 2)) => e (Fin.castSucc i)) h
  simp only [Equiv.trans_apply, Equiv.swap_apply_left] at hh
  exact (castSucc_ne_succ_adjacent i) (π.injective hh).symm

/-! ## 7. Internal faces cancel -/

/-- The internal-face double sum vanishes by adjacent-swap involution
cancellation. -/
theorem internal_faces_sum_eq_zero (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        ∑ i : Fin (n + 1),
          permSignCoeff R π •
            ((-1 : R) ^ (Fin.castSucc i).val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
                  (barycentricSubdivSimplex X (n + 1) π σ)))) = 0 := by
  apply internal_faces_double_sum_cancel
    (swapFor := fun i π => (Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
    (hswap_invol := fun i => internalSwap_involutive i)
    (hswap_ne := fun i π => internalSwap_ne i π)
  intro i π
  rw [permSignCoeff_adjacent_swap,
    ← faceSimplex_internal_swap_eq X n π i σ]
  rw [neg_smul]

/-! ## 8. Last faces reindex to `sd (∂ σ)` -/

/-- The last-face sum equals `sd (∂ σ)` after reindexing by `lastFaceEquiv`. -/
theorem last_faces_sum_eq_subdiv_boundary (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        permSignCoeff R π •
          ((-1 : R) ^ (Fin.last (n + 1)).val •
            chainGenerator R X n
              (AlexanderWhitney.faceSimplex X n (Fin.last (n + 1))
                (barycentricSubdivSimplex X (n + 1) π σ))))
      = ∑ i : Fin (n + 2),
          (-1 : R) ^ i.val •
            barycentricSubdivisionGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by
  -- Expand the right-hand subdivision generator and reorganize as a sum over `(i, ρ)`.
  have hrhs : (∑ i : Fin (n + 2),
        (-1 : R) ^ i.val •
          barycentricSubdivisionGenerator R X n (AlexanderWhitney.faceSimplex X n i σ))
      = ∑ p : Fin (n + 2) × Equiv.Perm (Fin (n + 1)),
          (-1 : R) ^ p.1.val •
            (permSignCoeff R p.2 •
              chainGenerator R X n
                (barycentricSubdivSimplex X n p.2 (AlexanderWhitney.faceSimplex X n p.1 σ))) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [barycentricSubdivisionGenerator, Finset.smul_sum]
  rw [hrhs, ← Equiv.sum_comp (lastFaceEquiv n)]
  apply Finset.sum_congr rfl
  rintro ⟨j, ρ⟩ _
  simp only [lastFaceEquiv_apply, Fin.val_last]
  rw [show (Fin.last (n + 1) : Fin (n + 2)) = lastVertex n from rfl,
    faceSimplex_last_eq_subdiv_faceData X n ((extendLastPerm ρ).trans (insertLastPerm j)) j ρ
      (fun t => (lastFaceMap_apply_castSucc j ρ t).symm) σ,
    smul_smul,
    mul_comm (permSignCoeff R ((extendLastPerm ρ).trans (insertLastPerm j))) ((-1 : R) ^ (n + 1)),
    permSignCoeff_last_face_of_faceData R ((extendLastPerm ρ).trans (insertLastPerm j)) j ρ
      (lastFaceMap_apply_last j ρ).symm (fun t => (lastFaceMap_apply_castSucc j ρ t).symm),
    ← smul_smul]

/-! ## 9. Main theorem -/

/-- **Expanded barycentric boundary cancellation on a generator.**
The singular boundary of the barycentric subdivision of a generator equals the
barycentric subdivision of its boundary:
```text
∂ (sd σ) = sd (∂ σ).
```
This is proved over the actual expanded sums, splitting the boundary of the
subdivision into internal faces (which cancel) and last faces (which reindex to
`sd (∂ σ)`). -/
theorem expandedBarycentricBoundaryCancellation (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionGenerator R X (n + 1) σ)
      = (barycentricSubdivisionLinearMap R X n).hom
          ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by
  -- Expand the left-hand side: `∂` of the subdivision over all permutations.
  have hLHS : (singularBoundary R X n).hom (barycentricSubdivisionGenerator R X (n + 1) σ)
      = ∑ π : Equiv.Perm (Fin (n + 2)), ∑ i : Fin (n + 2),
          permSignCoeff R π •
            ((-1 : R) ^ i.val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n i (barycentricSubdivSimplex X (n + 1) π σ))) := by
    rw [barycentricSubdivisionGenerator, map_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [map_smul, singularBoundary_chainGenerator_formula, Finset.smul_sum]
  -- Expand the right-hand side: subdivision of the boundary.
  have hRHS : (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ))
      = ∑ i : Fin (n + 2),
          (-1 : R) ^ i.val •
            barycentricSubdivisionGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by
    rw [singularBoundary_chainGenerator_formula, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, barycentricSubdivisionLinearMap_generator]
  rw [hLHS, hRHS]
  -- Split the inner face sum into internal faces and the last face.
  have hsplit : ∀ π : Equiv.Perm (Fin (n + 2)),
      (∑ i : Fin (n + 2),
          permSignCoeff R π •
            ((-1 : R) ^ i.val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n i (barycentricSubdivSimplex X (n + 1) π σ))))
        = (∑ i : Fin (n + 1),
            permSignCoeff R π •
              ((-1 : R) ^ (Fin.castSucc i).val •
                chainGenerator R X n
                  (AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
                    (barycentricSubdivSimplex X (n + 1) π σ))))
          + permSignCoeff R π •
              ((-1 : R) ^ (Fin.last (n + 1)).val •
                chainGenerator R X n
                  (AlexanderWhitney.faceSimplex X n (Fin.last (n + 1))
                    (barycentricSubdivSimplex X (n + 1) π σ))) :=
    fun π => Fin.sum_univ_castSucc _
  rw [Finset.sum_congr rfl (fun π (_ : π ∈ Finset.univ) => hsplit π), Finset.sum_add_distrib,
    internal_faces_sum_eq_zero, zero_add, last_faces_sum_eq_subdiv_boundary]

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace AffineBarycentricSubdivision

/-- **Boundary commutation on a generator (chain-map form).**
On a basis generator `[σ]`, the singular boundary of its subdivision equals the
subdivision of its boundary. -/
theorem boundary_barycentricSubdivision_generator
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionLinearMap R X (n + 1)).hom (chainGenerator R X (n + 1) σ))
      =
    (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by
  rw [barycentricSubdivisionLinearMap_generator]
  exact expandedBarycentricBoundaryCancellation R X n σ

/-- **Chain-level boundary commutation.** Degree-wise barycentric subdivision is
a chain map for the singular boundary:
```text
sd ≫ ∂ = ∂ ≫ sd.
```
This lifts the generator-level cancellation to all chains by coproduct
extensionality. -/
theorem barycentricSubdivisionLinearMap_commutes_boundary
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    barycentricSubdivisionLinearMap R X (n + 1) ≫ singularBoundary R X n
      = singularBoundary R X n ≫ barycentricSubdivisionLinearMap R X n := by
  symm
  apply Sigma.hom_ext
  intro σ
  ext
  change (barycentricSubdivisionLinearMap R X n).hom
      ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) =
    (singularBoundary R X n).hom
      ((barycentricSubdivisionLinearMap R X (n + 1)).hom
        (chainGenerator R X (n + 1) σ))
  exact (boundary_barycentricSubdivision_generator R X n σ).symm

/-- **Pointwise boundary commutation.** For every singular chain `c`,
```text
∂ (sd c) = sd (∂ c).
```
This is the element-level form of
`barycentricSubdivisionLinearMap_commutes_boundary`. -/
theorem boundary_barycentricSubdivision_apply
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X (n + 1)) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionLinearMap R X (n + 1)).hom c)
      =
    (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom c) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (barycentricSubdivisionLinearMap_commutes_boundary R X n) c

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/-- The singular chain complex `C_•(X; R)` of `X` with coefficients in `R`. -/
noncomputable abbrev singularChainComplex (R : Type) [CommRing R] (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X

/-- Barycentric subdivision as a chain map. -/
noncomputable def barycentricSubdivisionChainMap
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    singularChainComplex R X ⟶ singularChainComplex R X where
  f n := barycentricSubdivisionLinearMap R X n
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    exact barycentricSubdivisionLinearMap_commutes_boundary R X j

/-- Degree-wise component of the subdivision chain map. -/
@[simp] theorem barycentricSubdivisionChainMap_f_n
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    (barycentricSubdivisionChainMap R X).f n = barycentricSubdivisionLinearMap R X n :=
  rfl

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

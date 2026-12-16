/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TwistedSymmetricGroups.KleinTwist
public import TwistedSymmetricGroups.Rigidity

/-!
# Proof of the statement in `TwistedSymmetricGroups/Challenge.lean`

A magic matrix `u` in the twist with `Δ(u i j) = ∑ k, u i k ⊗ u k j` and `ε(u i j) = δ i j` is a
matrix of functions on `S_n`. It gives an action of the twisted group on `m` points (`action`). By
the rigidity theorem `TwistedAction.eq_one` the even permutations act trivially, so the entries are
constant on the cosets of the alternating group. The functions with this property are closed under
the twisted product, so the entries do not generate the twist.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra KleinPair
open scoped TensorProduct

noncomputable section

/-! ### From a magic matrix to an action -/

section Action

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A magic matrix of size `m` in the twist, with the comultiplication and the counit of
`A_s(m)`. -/
structure MagicMatrix (K : KleinPair G) (m : ℕ) where
  /-- the entries -/
  u : Fin m → Fin m → KleinTwist K
  /-- the relations of a magic matrix -/
  magic : IsMagic u
  /-- the comultiplication -/
  comul_u (i j : Fin m) : comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j
  /-- the counit -/
  counit_u (i j : Fin m) : counit (R := ℂ) (u i j) = if i = j then 1 else 0

variable {K : KleinPair G} {m : ℕ} (W : MagicMatrix K m)

/-- The entry `u i j`, a function on `G`. -/
def entry (i j : Fin m) : G → ℂ := KleinTwist.val K (W.u i j)

lemma entry_mul_entry (i j k : Fin m) (t : G) :
    ∑ p, ∑ q, c p * c q * (entry W i j (K.a p * t * K.a q) * entry W i k (K.b p * t * K.b q)) =
      if j = k then entry W i j t else 0 := by
  have h := congrFun (congrArg (KleinTwist.val K) (W.magic.row i j k)) t
  refine Eq.trans h ?_
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
    rfl
  · rw [if_neg hjk, if_neg hjk, map_zero, Pi.zero_apply]

lemma entry_mul (i j : Fin m) (s t : G) :
    entry W i j (s * t) = ∑ k, entry W i k s * entry W k j t := by
  have h := congrArg (evalTwo (KleinTwist.val K) s t) (W.comul_u i j)
  rw [map_sum] at h
  simp only [evalTwo_tmul] at h
  exact (evalTwo_comulOf (KleinTwist.val K) s t (W.u i j)).symm.trans h

lemma entry_one (i j : Fin m) : entry W i j 1 = if i = j then 1 else 0 :=
  (KleinTwist.counit_eq K (W.u i j)).symm.trans (W.counit_u i j)

lemma entry_sum (i : Fin m) (t : G) : ∑ j, entry W i j t = 1 := by
  have h := congrFun (congrArg (KleinTwist.val K) (W.magic.row_sum i)) t
  rw [map_sum, Finset.sum_apply] at h
  exact h

/-- The matrix of functions `(u_{ij})` as a representation of `G` on the functions on `m` points. -/
def actionHom : G →* Module.End ℂ (Fin m → ℂ) where
  toFun t :=
    { toFun := fun h i => ∑ j, entry W i j t * h j
      map_add' := fun h k => funext fun i => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun z h => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  map_one' := LinearMap.ext fun h => funext fun i => by
    change ∑ j, entry W i j 1 * h j = h i
    simp only [entry_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  map_mul' s t := LinearMap.ext fun h => funext fun i => by
    change ∑ j, entry W i j (s * t) * h j =
      ∑ k, entry W i k s * ∑ j, entry W k j t * h j
    simp only [entry_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma actionHom_apply (t : G) (h : Fin m → ℂ) (i : Fin m) :
    actionHom W t h i = ∑ j, entry W i j t * h j := rfl

/-- A magic matrix with the printed comultiplication gives an action of the twisted group on `m`
points. -/
def action : TwistedAction K (Fin m) where
  V := actionHom W
  map_mul' t h k i := by
    have h1 : ∑ j, entry W i j t * (h j * k j) = ∑ j, ∑ l, h j * k l * ∑ p, ∑ q, c p * c q *
        (entry W i j (K.a p * t * K.a q) * entry W i l (K.b p * t * K.b q)) := by
      simp only [entry_mul_entry]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
        ring
      · intro l _ hl
        rw [if_neg (Ne.symm hl), mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ _) hj
    refine Eq.trans h1 ?_
    simp only [Finset.mul_sum]
    rw [rot3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rot3]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [actionHom_apply, actionHom_apply, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  map_one' t := funext fun i => by
    rw [actionHom_apply]
    simp only [Pi.one_apply, mul_one, entry_sum]

lemma action_single (t : G) (i j : Fin m) :
    (action W).V t (Pi.single j 1) i = entry W i j t := by
  change ∑ k, entry W i k t * (Pi.single j 1 : Fin m → ℂ) k = entry W i j t
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

end Action

/-! ### The symmetric group -/

section Symmetric

variable {α : Type} [Fintype α] [DecidableEq α] (p : Fin 7 ↪ α) {m : ℕ}

lemma a_mem (r : Fin 4) : (kleinPair p).a r ∈ alternatingGroup α := by
  match r with
  | 0 => exact one_mem _
  | 1 => exact kleinX_mem p
  | 2 => exact one_mem _
  | 3 => exact kleinX_mem p

lemma b_mem (r : Fin 4) : (kleinPair p).b r ∈ alternatingGroup α := by
  match r with
  | 0 => exact one_mem _
  | 1 => exact one_mem _
  | 2 => exact kleinY_mem p
  | 3 => exact kleinY_mem p

variable {p}

/-- All functions in the algebra generated by the entries are constant on the cosets of the
alternating group. -/
lemma adjoin_invariant (W : MagicMatrix (kleinPair p) m) {a : KleinTwist (kleinPair p)}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range fun q : Fin m × Fin m => W.u q.1 q.2)) :
    ∀ g ∈ alternatingGroup α, ∀ t, KleinTwist.val (kleinPair p) a (g * t) =
      KleinTwist.val (kleinPair p) a t := by
  induction ha using Algebra.adjoin_induction with
  | algebraMap z =>
    intro g _ t
    rw [KleinTwist.val_algebraMap, KleinTwist.val_algebraMap]
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    intro g hg t
    change entry W i j (g * t) = entry W i j t
    rw [← action_single, ← action_single, map_mul, (action W).eq_one hg, one_mul]
  | mul a b _ _ ha hb =>
    intro g hg t
    rw [KleinTwist.val_mul]
    have move (h : Equiv.Perm α → ℂ) (hh : ∀ g ∈ alternatingGroup α, ∀ t, h (g * t) = h t)
        {s : Equiv.Perm α} (hs : s ∈ alternatingGroup α) (s' : Equiv.Perm α) :
        h (s * (g * t) * s') = h (s * t * s') := by
      have e1 : s * (g * t) * s' = s * g * (t * s') := by group
      rw [e1, hh _ (mul_mem hs hg), mul_assoc, hh _ hs]
    unfold mulFun
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [move _ ha (a_mem p r), move _ hb (b_mem p r)]
  | add a b _ _ ha hb =>
    intro g hg t
    rw [map_add, Pi.add_apply, Pi.add_apply, ha g hg, hb g hg]

/-- On at least seven points, the twist by the four-group is not a quantum permutation algebra. -/
theorem not_isQuantumPermutationAlgebra (p : Fin 7 ↪ α) :
    ¬ IsQuantumPermutationAlgebra (KleinTwist (kleinPair p)) := by
  rintro ⟨m, u, h1, h2, h3, h4⟩
  have ha : (KleinTwist.val (kleinPair p)).symm (Pi.single 1 1) ∈
      Algebra.adjoin ℂ (Set.range fun q : Fin m × Fin m => u q.1 q.2) := by
    rw [h4]
    exact Algebra.mem_top
  have h := adjoin_invariant ⟨u, h1, h2, h3⟩ ha (kleinX p) (kleinX_mem p) 1
  rw [LinearEquiv.apply_symm_apply, mul_one, Pi.single_eq_of_ne (kleinX_ne_one p),
    Pi.single_eq_same] at h
  exact zero_ne_one h

end Symmetric

/-- The second half of the statement. -/
theorem exists_twist (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOfSymmetricGroup n H ∧ ¬ IsQuantumPermutationAlgebra H :=
  ⟨KleinTwist (kleinPair (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    ⟨FunctionAlgebra (Equiv.Perm (Fin n)), _, _, FunctionAlgebra.isFunctionAlgebra,
      KleinTwist.isTwistOf _⟩, not_isQuantumPermutationAlgebra _⟩

end

/-- The answer to question (2) in Section 15 of Banica, Bichon and Collins (2006)
is no. More exactly, for every `n ≥ 7` there is a finite quantum group that is a
twist of `S_n` and not a quantum permutation group. -/
theorem main_result :
    ¬ BanicaBichonCollinsQuestion ∧
    ∀ n : ℕ, 7 ≤ n →
      ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
        IsFiniteQuantumGroup H ∧ IsTwistOfSymmetricGroup n H ∧
          ¬ IsQuantumPermutationAlgebra H := by
  refine ⟨fun h => ?_, exists_twist⟩
  obtain ⟨H, i1, i2, i3, i4, h1, h2, h3⟩ := exists_twist 7 le_rfl
  exact h3 (h 7 H h1 h2)

end TwistedSymmetricGroups

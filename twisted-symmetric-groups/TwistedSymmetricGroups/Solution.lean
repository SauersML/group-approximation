/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TwistedSymmetricGroups.KleinTwist
public import TwistedSymmetricGroups.Rigidity

/-!
# Proof of the statements in `TwistedSymmetricGroups/Challenge.lean`

The coefficients `u i j` of an action are functions on the group. They give an action of the twisted
group on `m` points in the sense of `TwistedAction` (`action`). By the rigidity theorem
`TwistedAction.eq_one` the even permutations act trivially, so the coefficients are constant on the
cosets of the alternating group. For `A_n` they are constant functions, for `S_n` combinations of `1`
and the sign. The functions that are constant on these cosets are closed under the twisted product,
so the coefficients of an action do not generate the twist of `S_n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra KleinPair
open scoped TensorProduct

noncomputable section

/-! ### From the coefficients to an action -/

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

/-- The coefficients of an action, as such a matrix. -/
def MagicMatrix.ofIsAction {K : KleinPair G} {m : ℕ} {u : Fin m → Fin m → KleinTwist K}
    (hu : IsAction u) : MagicMatrix K m :=
  ⟨u, hu.magic, hu.comul_eq, hu.counit_eq⟩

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

/-! ### Groups that contain all even permutations -/

section Even

variable {α : Type} [Fintype α] [DecidableEq α] {G : Type} [Group G] {K : KleinPair G}
  {p : Fin 7 ↪ α} (E : EvenEmbedding K p) {m : ℕ}

lemma a_mem (r : Fin 4) : K.a r ∈ E.even := by
  match r with
  | 0 => exact one_mem _
  | 1 => exact E.x_mem
  | 2 => exact one_mem _
  | 3 => exact E.x_mem

lemma b_mem (r : Fin 4) : K.b r ∈ E.even := by
  match r with
  | 0 => exact one_mem _
  | 1 => exact one_mem _
  | 2 => exact E.y_mem
  | 3 => exact E.y_mem

variable [Fintype G] [DecidableEq G]

/-- The coefficients of an action are constant on the cosets of the group of even permutations. -/
lemma entry_invariant (W : MagicMatrix K m) (i j : Fin m) :
    ∀ g ∈ E.even, ∀ t, KleinTwist.val K (W.u i j) (g * t) = KleinTwist.val K (W.u i j) t := by
  intro g hg t
  change entry W i j (g * t) = entry W i j t
  rw [← action_single, ← action_single, map_mul, (action W).eq_one E hg, one_mul]

/-- The same holds for all functions in the algebra that the coefficients generate. -/
lemma adjoin_invariant (W : MagicMatrix K m) {a : KleinTwist K}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range fun q : Fin m × Fin m => W.u q.1 q.2)) :
    ∀ g ∈ E.even, ∀ t, KleinTwist.val K a (g * t) = KleinTwist.val K a t := by
  induction ha using Algebra.adjoin_induction with
  | algebraMap z =>
    intro g _ t
    rw [KleinTwist.val_algebraMap, KleinTwist.val_algebraMap]
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact entry_invariant E W i j
  | mul a b _ _ ha hb =>
    intro g hg t
    rw [KleinTwist.val_mul]
    have move (h : G → ℂ) (hh : ∀ g ∈ E.even, ∀ t, h (g * t) = h t) {s : G} (hs : s ∈ E.even)
        (s' : G) : h (s * (g * t) * s') = h (s * t * s') := by
      have e1 : s * (g * t) * s' = s * g * (t * s') := by group
      rw [e1, hh _ (mul_mem hs hg), mul_assoc, hh _ hs]
    unfold mulFun
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [move _ ha (a_mem E r), move _ hb (b_mem E r)]
  | add a b _ _ ha hb =>
    intro g hg t
    rw [map_add, Pi.add_apply, Pi.add_apply, ha g hg, hb g hg]

end Even

/-! ### The alternating group -/

/-- Every action of the twisted alternating group on a finite set is trivial. -/
theorem alternating_coefficient {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (p : Fin 7 ↪ α)
    (W : MagicMatrix (kleinPairAlt p) m) (i j : Fin m) : W.u i j = if i = j then 1 else 0 := by
  apply (KleinTwist.val (kleinPairAlt p)).injective
  funext t
  have h := entry_invariant (EvenEmbedding.alternating p) W i j t
    ((EvenEmbedding.alternating p).mem_even.mpr t.2) 1
  rw [mul_one] at h
  have h1 : KleinTwist.val (kleinPairAlt p) (W.u i j) 1 = if i = j then 1 else 0 := entry_one W i j
  rw [h, h1]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, KleinTwist.val_one]
  · rw [if_neg hij, if_neg hij, map_zero, Pi.zero_apply]

/-! ### The symmetric group -/

section Symmetric

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-- The sign of a permutation, as an element of the twist. -/
def signElement (p : Fin 7 ↪ α) : KleinTwist (kleinPair p) :=
  (KleinTwist.val (kleinPair p)).symm fun t => ((Equiv.Perm.sign t : ℤ) : ℂ)

lemma val_signElement (p : Fin 7 ↪ α) (t : Equiv.Perm α) :
    KleinTwist.val (kleinPair p) (signElement p) t = ((Equiv.Perm.sign t : ℤ) : ℂ) := rfl

/-- The sign is group-like. -/
lemma comul_signElement (p : Fin 7 ↪ α) :
    comul (R := ℂ) (signElement p) = signElement p ⊗ₜ[ℂ] signElement p := by
  refine tensor_ext (KleinTwist.val (kleinPair p)) fun g h => ?_
  rw [KleinTwist.comul_eq, evalTwo_comulOf, evalTwo_tmul, val_signElement, val_signElement,
    val_signElement, map_mul, Units.val_mul, Int.cast_mul]

/-- The counit of the sign is `1`. -/
lemma counit_signElement (p : Fin 7 ↪ α) : counit (R := ℂ) (signElement p) = 1 := by
  rw [KleinTwist.counit_eq, val_signElement, map_one, Units.val_one, Int.cast_one]

/-- The square of the sign is `1`, also for the twisted product, because the four-group consists of
even permutations. -/
lemma signElement_mul_self (p : Fin 7 ↪ α) : signElement p * signElement p = 1 := by
  have ha (r : Fin 4) : (kleinPair p).a r ∈ alternatingGroup α :=
    (EvenEmbedding.symmetric p).mem_even.mp (a_mem (EvenEmbedding.symmetric p) r)
  have hb (r : Fin 4) : (kleinPair p).b r ∈ alternatingGroup α :=
    (EvenEmbedding.symmetric p).mem_even.mp (b_mem (EvenEmbedding.symmetric p) r)
  have key (u v t : Equiv.Perm α) (hu : u ∈ alternatingGroup α) (hv : v ∈ alternatingGroup α) :
      KleinTwist.val (kleinPair p) (signElement p) (u * t * v) =
        ((Equiv.Perm.sign t : ℤ) : ℂ) := by
    rw [val_signElement, map_mul, map_mul, Equiv.Perm.mem_alternatingGroup.mp hu,
      Equiv.Perm.mem_alternatingGroup.mp hv, one_mul, mul_one]
  have sq (t : Equiv.Perm α) :
      ((Equiv.Perm.sign t : ℤ) : ℂ) * ((Equiv.Perm.sign t : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign t) with ht | ht
    · rw [ht, Units.val_one, Int.cast_one, one_mul]
    · rw [ht, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul_neg, one_mul]
  apply (KleinTwist.val (kleinPair p)).injective
  funext t
  have e := congrFun ((kleinPair p).one_mulFun fun _ => (1 : ℂ)) t
  simp only [mulFun, mul_one] at e
  rw [KleinTwist.val_mul, KleinTwist.val_one]
  refine Eq.trans ?_ e
  unfold mulFun
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [key _ _ t (ha i) (ha j), key _ _ t (hb i) (hb j), sq, mul_one]

lemma val_combination (p : Fin 7 ↪ α) (z w : ℂ) (t : Equiv.Perm α) :
    KleinTwist.val (kleinPair p) (z • 1 + w • signElement p) t =
      z + w * ((Equiv.Perm.sign t : ℤ) : ℂ) := by
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, val_signElement,
    smul_eq_mul, smul_eq_mul]
  exact congrArg (fun u : ℂ => u + w * ((Equiv.Perm.sign t : ℤ) : ℂ)) (mul_one z)

/-- A function that is constant on the cosets of the alternating group is a combination of `1` and
the sign. -/
theorem mem_span_sign (p : Fin 7 ↪ α) (a : KleinTwist (kleinPair p))
    (key : ∀ g ∈ alternatingGroup α, ∀ t, KleinTwist.val (kleinPair p) a (g * t) =
      KleinTwist.val (kleinPair p) a t) : a ∈ Submodule.span ℂ {1, signElement p} := by
  have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
  refine Submodule.mem_span_pair.mpr
    ⟨(KleinTwist.val (kleinPair p) a 1 +
        KleinTwist.val (kleinPair p) a (Equiv.swap (p 0) (p 1))) / 2,
      (KleinTwist.val (kleinPair p) a 1 -
        KleinTwist.val (kleinPair p) a (Equiv.swap (p 0) (p 1))) / 2, ?_⟩
  apply (KleinTwist.val (kleinPair p)).injective
  funext t
  rw [val_combination]
  rcases Int.units_eq_one_or (Equiv.Perm.sign t) with ht | ht
  · have e := key t (Equiv.Perm.mem_alternatingGroup.mpr ht) 1
    rw [mul_one] at e
    rw [e, ht, Units.val_one, Int.cast_one]
    ring
  · have hs : t * Equiv.swap (p 0) (p 1) ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, ht, Equiv.Perm.sign_swap hp, neg_mul_neg,
        one_mul]
    have e := key _ hs (Equiv.swap (p 0) (p 1))
    rw [mul_assoc, Equiv.swap_mul_self, mul_one] at e
    rw [e, ht, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring

/-- On at least seven points, the twist by the four-group is not a quantum permutation algebra. -/
theorem not_isQuantumPermutationAlgebra (p : Fin 7 ↪ α) :
    ¬ IsQuantumPermutationAlgebra (KleinTwist (kleinPair p)) := by
  rintro ⟨m, u, hu, h4⟩
  have ha : (KleinTwist.val (kleinPair p)).symm (Pi.single 1 1) ∈
      Algebra.adjoin ℂ (Set.range fun q : Fin m × Fin m => u q.1 q.2) := by
    rw [h4]
    exact Algebra.mem_top
  have h := adjoin_invariant (EvenEmbedding.symmetric p) (.ofIsAction hu) ha (kleinX p)
    ((EvenEmbedding.symmetric p).mem_even.mpr (kleinX_mem p)) 1
  rw [LinearEquiv.apply_symm_apply, mul_one, Pi.single_eq_of_ne (kleinX_ne_one p),
    Pi.single_eq_same] at h
  exact zero_ne_one h

end Symmetric

lemma isTwistOfGroup {G : Type} [Group G] [Fintype G] [DecidableEq G] (K : KleinPair G) :
    IsTwistOfGroup G (KleinTwist K) :=
  ⟨FunctionAlgebra G, _, _, FunctionAlgebra.isFunctionAlgebra, KleinTwist.isTwistOf K⟩

end

/-- **A finite quantum group that acts on finite sets only trivially.** For every
`n ≥ 7` there is a finite quantum group that is a twist of the alternating group
`A_n` and all of whose actions on finite sets are trivial: the coefficient `u i j`
is `1` for `i = j` and `0` otherwise, so every point is fixed. -/
theorem twisted_alternatingGroup_acts_trivially (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOfGroup (alternatingGroup (Fin n)) H ∧
        ∀ (m : ℕ) (u : Fin m → Fin m → H), IsAction u →
          ∀ i j, u i j = if i = j then 1 else 0 :=
  ⟨KleinTwist (kleinPairAlt (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    isTwistOfGroup _, fun _ _ hu i j => alternating_coefficient _ (.ofIsAction hu) i j⟩

/-- **A twisted symmetric group acts on finite sets only through the sign.** For every
`n ≥ 7` there is a finite quantum group that is a twist of the symmetric group `S_n`
and has a group-like element `s` with `s² = 1` such that the coefficients of every
action on a finite set are combinations of `1` and `s`. In the proof `s` is the sign,
so the even permutations act trivially, and every action comes from the group
`S_n / A_n` of order two. In particular this quantum group is not a quantum
permutation group. -/
theorem twisted_symmetricGroup_acts_through_sign (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOfGroup (Equiv.Perm (Fin n)) H ∧
        (∃ s : H, comul (R := ℂ) s = s ⊗ₜ[ℂ] s ∧ counit (R := ℂ) s = 1 ∧ s * s = 1 ∧
          ∀ (m : ℕ) (u : Fin m → Fin m → H), IsAction u →
            ∀ i j, u i j ∈ Submodule.span ℂ {1, s}) ∧
        ¬ IsQuantumPermutationAlgebra H :=
  ⟨KleinTwist (kleinPair (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    isTwistOfGroup _,
    ⟨signElement _, comul_signElement _, counit_signElement _, signElement_mul_self _,
      fun _ _ hu i j => mem_span_sign _ _ fun g hg =>
        entry_invariant (EvenEmbedding.symmetric _) (.ofIsAction hu) i j g
          ((EvenEmbedding.symmetric _).mem_even.mpr hg)⟩,
    not_isQuantumPermutationAlgebra _⟩

/-- The answer to question (2) in Section 15 of Banica, Bichon and Collins (2006)
is no. -/
theorem not_banicaBichonCollinsQuestion : ¬ BanicaBichonCollinsQuestion := by
  intro h
  obtain ⟨H, i1, i2, i3, i4, h1, h2, -, h3⟩ := twisted_symmetricGroup_acts_through_sign 7 le_rfl
  exact h3 (h 7 H h1 h2)

end TwistedSymmetricGroups

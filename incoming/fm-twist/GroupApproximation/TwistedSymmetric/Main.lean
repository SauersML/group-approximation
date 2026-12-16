import GroupApproximation.TwistedSymmetric.KleinTwist
import GroupApproximation.TwistedSymmetric.Rigidity

/-!
# Twists of symmetric groups that are not quantum permutation groups

**The question.** T. Banica, J. Bichon, B. Collins, *Quantum permutation groups: a survey*, 2006,
https://arxiv.org/abs/math/0612724, Section 15, question (2): "Consider a finite quantum group `G`
obtained as a twisting of `S_n`. Is it true that `G` is a quantum permutation group?"

**The answer is no** (`not_banicaBichonCollinsQuestion`). For every `n ≥ 7` the twist of `S_n` by
the four-group `{1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)}` is a finite quantum group that is not a
quantum permutation group (`exists_twist_not_quantumPermutation`). The cocycle is unitary, and the
star is the star of `C(S_n)` twisted by it.

**What stays open here.** The theorem says nothing about `n = 4, 5, 6`, and nothing about other
twists for `n ≥ 7`.

**The proof.** A homomorphism of Hopf algebras from `A_s(m)` to the twist is a magic matrix of
functions on `S_n`. It gives an action of the twisted group on `m` points (`action`). By the
rigidity theorem `TwistedAction.eq_one` the even permutations act trivially, so all functions in the
image are constant on the cosets of the alternating group, and the homomorphism is not surjective.

**Earlier work.** D. Nikshych, *K_0-rings and twisting of finite-dimensional semisimple Hopf
algebras*, Comm. Algebra 26 (1998), twisted the alternating groups by a four-group. T. Banica,
J. Bichon, S. Natale, *Finite quantum groups and quantum permutation groups*, 2011,
https://arxiv.org/abs/1104.1400, Theorem 7.4, found the first finite quantum groups that are not
quantum permutation groups. The Hopf algebras there are not twists of `C(S_n)`; the one of dimension
24 is the dual of a twist of `C(S_4)`.
-/

namespace TwistedSymmetric

open Coalgebra KleinPair
open scoped TensorProduct

noncomputable section

/-! ### From a homomorphism to an action -/

section Action

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {K : KleinPair G} {m : ℕ}
  (f : MagicAlgebra m →ₐc[ℂ] KleinTwist K)

/-- The image of the generator `u_{ij}`, a function on `G`. -/
def entry (i j : Fin m) : G → ℂ := KleinTwist.val K (f (MagicAlgebra.u i j))

lemma entry_mul_entry (i j k : Fin m) (t : G) :
    ∑ p, ∑ q, c p * c q * (entry f i j (K.a p * t * K.a q) * entry f i k (K.b p * t * K.b q)) =
      if j = k then entry f i j t else 0 := by
  have h := congrFun (congrArg (KleinTwist.val K)
    (congrArg f (MagicAlgebra.isMagic_u.row i j k))) t
  rw [map_mul] at h
  refine Eq.trans h ?_
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
    rfl
  · rw [if_neg hjk, if_neg hjk, map_zero, map_zero, Pi.zero_apply]

lemma entry_mul (i j : Fin m) (s t : G) :
    entry f i j (s * t) = ∑ k, entry f i k s * entry f k j t := by
  have h := congrArg (evalTwo (KleinTwist.val K) s t)
    (LinearMap.congr_fun (CoalgHomClass.map_comp_comul f) (MagicAlgebra.u i j))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MagicAlgebra.comul_u, map_sum, map_sum] at h
  simp only [TensorProduct.map_tmul, evalTwo_tmul] at h
  exact (evalTwo_comulOf (KleinTwist.val K) s t (f (MagicAlgebra.u i j))).symm.trans h.symm

lemma entry_one (i j : Fin m) : entry f i j 1 = if i = j then 1 else 0 :=
  (LinearMap.congr_fun (CoalgHomClass.counit_comp f) (MagicAlgebra.u i j)).trans
    (MagicAlgebra.counit_u i j)

lemma entry_sum (i : Fin m) (t : G) : ∑ j, entry f i j t = 1 := by
  have h := congrFun (congrArg (KleinTwist.val K)
    (congrArg f (MagicAlgebra.isMagic_u.row_sum i))) t
  rw [map_sum, map_sum, map_one, Finset.sum_apply] at h
  exact h

/-- The matrix of functions `(u_{ij})` as a representation of `G` on the functions on `m` points. -/
def actionHom : G →* Module.End ℂ (Fin m → ℂ) where
  toFun t :=
    { toFun := fun h i => ∑ j, entry f i j t * h j
      map_add' := fun h k => funext fun i => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun z h => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  map_one' := LinearMap.ext fun h => funext fun i => by
    change ∑ j, entry f i j 1 * h j = h i
    simp only [entry_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  map_mul' s t := LinearMap.ext fun h => funext fun i => by
    change ∑ j, entry f i j (s * t) * h j =
      ∑ k, entry f i k s * ∑ j, entry f k j t * h j
    simp only [entry_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma actionHom_apply (t : G) (h : Fin m → ℂ) (i : Fin m) :
    actionHom f t h i = ∑ j, entry f i j t * h j := rfl

/-- A homomorphism from `A_s(m)` to the twist gives an action of the twisted group on `m`
points. -/
def action : TwistedAction K (Fin m) where
  V := actionHom f
  map_mul' t h k i := by
    have h1 : ∑ j, entry f i j t * (h j * k j) = ∑ j, ∑ l, h j * k l * ∑ p, ∑ q, c p * c q *
        (entry f i j (K.a p * t * K.a q) * entry f i l (K.b p * t * K.b q)) := by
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
    (action f).V t (Pi.single j 1) i = entry f i j t := by
  change ∑ k, entry f i k t * (Pi.single j 1 : Fin m → ℂ) k = entry f i j t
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

/-- All functions in the image of `A_s(m)` are constant on the cosets of the alternating group. -/
lemma image_invariant (f : MagicAlgebra m →ₐc[ℂ] KleinTwist (kleinPair p)) (a : MagicAlgebra m) :
    ∀ g ∈ alternatingGroup α, ∀ t, KleinTwist.val (kleinPair p) (f a) (g * t) =
      KleinTwist.val (kleinPair p) (f a) t := by
  induction a using MagicAlgebra.induction with
  | scalar z =>
    intro g _ t
    rw [AlgHomClass.commutes f z, KleinTwist.val_algebraMap, KleinTwist.val_algebraMap]
  | gen i j =>
    intro g hg t
    change entry f i j (g * t) = entry f i j t
    rw [← action_single, ← action_single, map_mul, (action f).eq_one hg, one_mul]
  | mul a b ha hb =>
    intro g hg t
    rw [map_mul, KleinTwist.val_mul]
    have move (h : Equiv.Perm α → ℂ) (hh : ∀ g ∈ alternatingGroup α, ∀ t, h (g * t) = h t)
        {s : Equiv.Perm α} (hs : s ∈ alternatingGroup α) (s' : Equiv.Perm α) :
        h (s * (g * t) * s') = h (s * t * s') := by
      have e1 : s * (g * t) * s' = s * g * (t * s') := by group
      rw [e1, hh _ (mul_mem hs hg), mul_assoc, hh _ hs]
    unfold mulFun
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [move _ ha (a_mem p r), move _ hb (b_mem p r)]
  | add a b ha hb =>
    intro g hg t
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, ha g hg, hb g hg]

/-- On at least seven points, the twist by the four-group is not a quantum permutation algebra. -/
theorem not_isQuantumPermutationAlgebra (p : Fin 7 ↪ α) :
    ¬ IsQuantumPermutationAlgebra (KleinTwist (kleinPair p)) := by
  rintro ⟨m, f, hf⟩
  obtain ⟨a, ha⟩ := hf ((KleinTwist.val (kleinPair p)).symm (Pi.single 1 1))
  have h := image_invariant f a (kleinX p) (kleinX_mem p) 1
  rw [ha, LinearEquiv.apply_symm_apply, mul_one, Pi.single_eq_of_ne (kleinX_ne_one p),
    Pi.single_eq_same] at h
  exact zero_ne_one h

end Symmetric

/-- For every `n ≥ 7` there is a finite quantum group that is a twist of `S_n` and not a quantum
permutation group. -/
theorem exists_twist_not_quantumPermutation (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOf (FunctionAlgebra (Equiv.Perm (Fin n))) H ∧
        ¬ IsQuantumPermutationAlgebra H :=
  ⟨KleinTwist (kleinPair (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    KleinTwist.isTwistOf _, not_isQuantumPermutationAlgebra _⟩

/-- The answer to question (2) in Section 15 of Banica, Bichon and Collins is no. -/
theorem not_banicaBichonCollinsQuestion : ¬ BanicaBichonCollinsQuestion := by
  intro h
  obtain ⟨H, i1, i2, i3, i4, h1, h2, h3⟩ := exists_twist_not_quantumPermutation 7 le_rfl
  exact h3 (h 7 H h1 h2)

end

end TwistedSymmetric

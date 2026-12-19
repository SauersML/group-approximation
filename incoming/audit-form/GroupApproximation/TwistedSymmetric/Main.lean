import GroupApproximation.TwistedSymmetric.KleinTwist
import GroupApproximation.TwistedSymmetric.Rigidity

/-!
# Actions of twisted alternating and symmetric groups on finite sets

**The question.** T. Banica, J. Bichon, B. Collins, *Quantum permutation groups: a survey*, 2006,
https://arxiv.org/abs/math/0612724, Section 15, question (2): "Consider a finite quantum group `G`
obtained as a twisting of `S_n`. Is it true that `G` is a quantum permutation group?"

**The theorems.** Every finite group acts faithfully on a finite set, for example on itself. A
finite quantum group need not. Twist the alternating group `A_n` or the symmetric group `S_n`,
`n ≥ 7`, by the four-group `{1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)}`. An action of a finite quantum
group with the algebra `H` on `m` points is a homomorphism of Hopf algebras from `A_s(m)` to `H`.

* `exists_twisted_alternatingGroup_acting_trivially`: every action of the twisted `A_n` on a finite
  set is trivial.
* `exists_twisted_symmetricGroup_acting_by_sign`: every action of the twisted `S_n` on a finite set
  factors through the sign.
* `not_banicaBichonCollinsQuestion`: so the answer to the question is no. For every `n ≥ 7` the
  twisted `S_n` is not a quantum permutation group (`exists_twist_not_quantumPermutation`).

The cocycle is unitary, and the star is the star of the functions on the group twisted by it.

**What they do not say.** The theorems are about `n ≥ 7` and about one twist of each group. For
`n ≤ 4` the answer to the question is yes in print: Remark 7.5 of https://arxiv.org/abs/1104.1400
for `n ≤ 3`, and Section 16 of the survey for `n = 4`. The twist of `A_5` acts faithfully on four
points (Sections 15 and 16 of the survey).

**The proof.** A homomorphism of Hopf algebras from `A_s(m)` to the twist is a magic matrix of
functions on the group. It gives an action of the twisted group on `m` points (`action`). By the
rigidity theorem `TwistedAction.eq_one` the even permutations act trivially, so all functions in the
image are constant on the cosets of the alternating group.

**Earlier work.** D. Nikshych, *K_0-rings and twisting of finite-dimensional semisimple Hopf
algebras*, Comm. Algebra 26 (1998), twisted the alternating groups by a four-group. T. Banica, J.
Bichon, S. Natale, *Finite quantum groups and quantum permutation groups*, 2011,
https://arxiv.org/abs/1104.1400, Theorem 7.4, found the first finite quantum groups that are not
quantum permutation groups. The Hopf algebras there are not twists of `C(S_n)`; the one of dimension
24 is the dual of a twist of `C(S_4)`. *On the maximality conjecture for quantum permutation
groups*, 1 November 2026, https://doi.org/10.5281/zenodo.23858973, Section 4.1, states without proof
that a twist of `S_N` by an abelian subgroup can be a quantum permutation group only if the twisted
algebra of functions on the `N` points is commutative.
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

@[simp] lemma actionHom_apply (t : G) (h : Fin m → ℂ) (i : Fin m) :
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

/-- All functions in the image of `A_s(m)` are constant on the cosets of the group of even
permutations. -/
lemma image_invariant (f : MagicAlgebra m →ₐc[ℂ] KleinTwist K) (a : MagicAlgebra m) :
    ∀ g ∈ E.even, ∀ t, KleinTwist.val K (f a) (g * t) = KleinTwist.val K (f a) t := by
  induction a using MagicAlgebra.induction with
  | scalar z =>
    intro g _ t
    rw [AlgHomClass.commutes f z, KleinTwist.val_algebraMap, KleinTwist.val_algebraMap]
  | gen i j =>
    intro g hg t
    change entry f i j (g * t) = entry f i j t
    rw [← action_single, ← action_single, map_mul, (action f).eq_one E hg, one_mul]
  | mul a b ha hb =>
    intro g hg t
    rw [map_mul, KleinTwist.val_mul]
    have move (h : G → ℂ) (hh : ∀ g ∈ E.even, ∀ t, h (g * t) = h t) {s : G} (hs : s ∈ E.even)
        (s' : G) : h (s * (g * t) * s') = h (s * t * s') := by
      have e1 : s * (g * t) * s' = s * g * (t * s') := by group
      rw [e1, hh _ (mul_mem hs hg), mul_assoc, hh _ hs]
    unfold mulFun
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [move _ ha (a_mem E r), move _ hb (b_mem E r)]
  | add a b ha hb =>
    intro g hg t
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, ha g hg, hb g hg]

end Even

/-! ### The alternating group -/

section Alternating

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-- **A twisted alternating group has no action on a finite set except the trivial one.** Every
homomorphism of Hopf algebras from `A_s(m)` to the twist takes `a` to the number `ε(a)`. -/
theorem alternating_action_trivial (p : Fin 7 ↪ α)
    (f : MagicAlgebra m →ₐc[ℂ] KleinTwist (kleinPairAlt p)) (a : MagicAlgebra m) :
    f a = algebraMap ℂ (KleinTwist (kleinPairAlt p)) (counit (R := ℂ) a) := by
  apply (KleinTwist.val (kleinPairAlt p)).injective
  funext t
  have h := image_invariant (EvenEmbedding.alternating p) f a t
    ((EvenEmbedding.alternating p).mem_even.mpr t.2) 1
  rw [mul_one] at h
  have h1 : KleinTwist.val (kleinPairAlt p) (f a) 1 = counit (R := ℂ) a :=
    LinearMap.congr_fun (CoalgHomClass.counit_comp f) a
  rw [h, h1, KleinTwist.val_algebraMap]

end Alternating

/-! ### The symmetric group -/

section Symmetric

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-- The sign of a permutation, as an element of the twist. -/
def signElement (p : Fin 7 ↪ α) : KleinTwist (kleinPair p) :=
  (KleinTwist.val (kleinPair p)).symm fun t => ((Equiv.Perm.sign t : ℤ) : ℂ)

@[simp] lemma val_signElement (p : Fin 7 ↪ α) (t : Equiv.Perm α) :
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

/-- **Every action of a twisted symmetric group on a finite set factors through the sign.** The
image of every homomorphism of Hopf algebras from `A_s(m)` to the twist lies in the span of `1` and
the sign. -/
theorem symmetric_action_mem_span (p : Fin 7 ↪ α)
    (f : MagicAlgebra m →ₐc[ℂ] KleinTwist (kleinPair p)) (a : MagicAlgebra m) :
    f a ∈ Submodule.span ℂ {1, signElement p} := by
  have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
  have key (g : Equiv.Perm α) (hg : g ∈ alternatingGroup α) (t : Equiv.Perm α) :
      KleinTwist.val (kleinPair p) (f a) (g * t) = KleinTwist.val (kleinPair p) (f a) t :=
    image_invariant (EvenEmbedding.symmetric p) f a g
      ((EvenEmbedding.symmetric p).mem_even.mpr hg) t
  refine Submodule.mem_span_pair.mpr
    ⟨(KleinTwist.val (kleinPair p) (f a) 1 +
        KleinTwist.val (kleinPair p) (f a) (Equiv.swap (p 0) (p 1))) / 2,
      (KleinTwist.val (kleinPair p) (f a) 1 -
        KleinTwist.val (kleinPair p) (f a) (Equiv.swap (p 0) (p 1))) / 2, ?_⟩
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
  rintro ⟨m, f, hf⟩
  obtain ⟨a, ha⟩ := hf ((KleinTwist.val (kleinPair p)).symm (Pi.single 1 1))
  have h := image_invariant (EvenEmbedding.symmetric p) f a (kleinX p)
    ((EvenEmbedding.symmetric p).mem_even.mpr (kleinX_mem p)) 1
  rw [ha, LinearEquiv.apply_symm_apply, mul_one, Pi.single_eq_of_ne (kleinX_ne_one p),
    Pi.single_eq_same] at h
  exact zero_ne_one h

end Symmetric

/-! ### The theorems -/

/-- **A finite quantum group that acts on finite sets only trivially.** For every `n ≥ 7` some twist
of the alternating group `A_n` is a finite quantum group all of whose actions on finite sets are
trivial. An action on `m` points is a homomorphism of Hopf algebras from `A_s(m)`; it is trivial if
it takes every `a` to the number `ε(a)`. -/
theorem exists_twisted_alternatingGroup_acting_trivially (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOf (FunctionAlgebra (alternatingGroup (Fin n))) H ∧
        ∀ (m : ℕ) (f : MagicAlgebra m →ₐc[ℂ] H) (a : MagicAlgebra m),
          f a = algebraMap ℂ H (counit (R := ℂ) a) :=
  ⟨KleinTwist (kleinPairAlt (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    KleinTwist.isTwistOf _, fun _ f a => alternating_action_trivial _ f a⟩

/-- **A twisted symmetric group acts on finite sets only through the sign.** For every `n ≥ 7` some
twist of `S_n` is a finite quantum group with a group-like element `s`, `s² = 1`, such that in every
action on a finite set all coefficients are combinations of `1` and `s`. So every action comes from
the group of order two. This quantum group is not a quantum permutation group. -/
theorem exists_twisted_symmetricGroup_acting_by_sign (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOf (FunctionAlgebra (Equiv.Perm (Fin n))) H ∧
        (∃ s : H, comul (R := ℂ) s = s ⊗ₜ[ℂ] s ∧ counit (R := ℂ) s = 1 ∧ s * s = 1 ∧
          ∀ (m : ℕ) (f : MagicAlgebra m →ₐc[ℂ] H) (a : MagicAlgebra m),
            f a ∈ Submodule.span ℂ {1, s}) ∧
        ¬ IsQuantumPermutationAlgebra H :=
  ⟨KleinTwist (kleinPair (Fin.castLEEmb hn)), _, _, _, _, KleinTwist.isFiniteQuantumGroup _,
    KleinTwist.isTwistOf _,
    ⟨signElement _, comul_signElement _, counit_signElement _, signElement_mul_self _,
      fun _ f a => symmetric_action_mem_span _ f a⟩,
    not_isQuantumPermutationAlgebra _⟩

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

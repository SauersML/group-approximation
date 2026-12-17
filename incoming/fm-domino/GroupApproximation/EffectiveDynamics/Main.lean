import GroupApproximation.EffectiveDynamics.Tower
import GroupApproximation.EffectiveDynamics.Search
import GroupApproximation.EffectiveDynamics.FiniteGroup
import GroupApproximation.EffectiveDynamics.Integers

/-!
# Inverse limits of effective subshifts need not be factors of effective systems

S. Barbieri and L. Poirier ask (https://arxiv.org/abs/2506.00183v2, Question 5.2, page 9):

> Let G be a group with decidable word problem and decidable domino problem. Is every wEDS on G
> a topological factor of some EDS?

For all groups the question is S. Barbieri, N. Carrasco-Vargas, C. Rojas,
https://arxiv.org/abs/2401.07973, Question 8.12.

**The answer for a group with decidable word problem.** Yes if the group is finite, no if it is
infinite (`everyWEDSIsFactorOfEDS_iff_finite`). This does not depend on the domino problem
(`question_5_2`). The integers have both properties, so the literal answer to the printed question
is no (`question_5_2_no`). An effective system may live on any recursively compact subset of any
computable metric space; it need not have dimension zero.

Theorem A of the first paper gives the answer no for the groups with *undecidable* domino problem.
For these groups the answer is theirs, and the proof here is another one, which does not use
Theorem A. The infinite groups with *decidable* domino problem are the case that they leave open.
We found no earlier answer for this case. No human expert has reviewed this.

**The proof for an infinite group.** The subshifts of `Tower.lean` carry flags and, for every
machine that never stops, a bit. In a point of the inverse limit in which the flag `1` stands at
`1` and the flag `2` at `γ_e`, this bit is `true` if machine `e` never stops, and with the flag `3`
it is `false`. So if machine `e` never stops, then an invariant clopen set separates the first
points from the last ones. If machine `e` stops, then one orbit contains both, and there is no such
set. In a factor map from an effective system `U` one can take preimages. By `Search.lean` a
program can confirm that the invariant clopen set in `U` exists. So a program would list the
machines that never stop, and this is impossible.
-/

namespace EffectiveDynamics

/-- **The system has no effective cover.** The inverse limit of the sequence of `Tower.lean` is not
a topological factor of an effective dynamical system. The systems `U` may lie in any universe.
That the subshifts of the sequence are effective is `isEffective_tower`; it is not needed here. -/
theorem tower_limit_not_factor {G : Type*} [Group G] [Infinite G] {k : ℕ} {s : Fin k → G}
    (hs : Subgroup.closure (Set.range s) = ⊤) {u : ℕ → Word k} (hu : Computable u)
    (hinj : ∀ a b, wordValue s (u a) = wordValue s (u b) → a = b)
    (hne : ∀ e, wordValue s (u e) ≠ 1) {U : Type*} [TopologicalSpace U] [MulAction G U]
    (hU : IsEDS G U) (f : U → (tower hs u).limit) : ¬ IsFactorMap G f := by
  intro hf
  have hflag : Continuous fun x : U => flagAt (f x) := continuous_flagAt.comp hf.continuous
  have hV : ∀ i : Fin 4, IsClopen {x : U | flagAt (f x) = i} := fun i =>
    (isClopen_discrete ({i} : Set (Fin 4))).preimage hflag
  refine not_rePred_never ((re_invariant_clopen hU s hu (hV 1) (hV 2) (hV 3)).of_eq fun e => ?_)
  constructor
  · rintro ⟨B, -, hinv, hB, hB'⟩
    by_contra he
    obtain ⟨p, h1, h2, l, h3⟩ := exists_point (hs := hs) hinj hne he
    obtain ⟨x, hx⟩ := hf.surjective p
    have hxB : x ∈ B := by
      refine hB x ?_ ?_
      · change flagAt (f x) = 1
        rw [hx]
        exact h1
      · change flagAt (f ((wordValue s (u e))⁻¹ • x)) = 2
        rw [hf.map_smul, hx]
        exact h2
    refine hB' (l⁻¹ • x) ?_ ((hinv l⁻¹ x).2 hxB)
    change flagAt (f (l⁻¹ • x)) = 3
    rw [hf.map_smul, hx]
    exact h3
  · intro he
    have hbit : Continuous fun x : U => bitAt e (f x) := (continuous_bitAt e).comp hf.continuous
    refine ⟨{x : U | bitAt e (f x) = true},
      (isClopen_discrete ({true} : Set Bool)).preimage hbit, fun g x => ?_, fun x h1 h2 => ?_,
      fun x h3 h => ?_⟩
    · change bitAt e (f (g • x)) = true ↔ bitAt e (f x) = true
      rw [hf.map_smul, bitAt_smul]
    · have h2' : flagAt (f ((wordValue s (u e))⁻¹ • x)) = 2 := h2
      rw [hf.map_smul] at h2'
      exact bitAt_of_carries he h1 h2'
    · exact Bool.false_ne_true ((bitAt_of_three he h3).symm.trans h)

/-- **An infinite group with decidable word problem has a sequence of effective subshifts whose
inverse limit is not empty and is not a topological factor of an effective dynamical system.** -/
theorem exists_tower_not_factor (G : Type) [Group G] [Infinite G]
    (hG : HasDecidableWordProblem G) :
    ∃ T : SubshiftTower G, (∀ n, (T.space n).IsEffective) ∧ Nonempty T.limit ∧
      ∀ (U : Type) [TopologicalSpace U] [MulAction G U], IsEDS G U →
        ∀ f : U → T.limit, ¬ IsFactorMap G f := by
  obtain ⟨k, s, hs, hW⟩ := hG
  obtain ⟨u, hu, hinj, hne⟩ := exists_computable_distinct hs hW
  exact ⟨tower hs u, isEffective_tower hs hW hu, nonempty_limit,
    fun U _ _ hU f => tower_limit_not_factor hs hu hinj hne hU f⟩

/-- For an infinite group with decidable word problem some weakly effective system is not a
topological factor of an effective system. -/
theorem not_everyWEDSIsFactorOfEDS (G : Type) [Group G] [Infinite G]
    (hG : HasDecidableWordProblem G) : ¬ EveryWEDSIsFactorOfEDS G := by
  intro h
  obtain ⟨T, hT, -, hno⟩ := exists_tower_not_factor G hG
  obtain ⟨U, _, _, hU, f, hf⟩ :=
    h T.limit ⟨T, hT, Homeomorph.refl T.limit, fun _ _ => rfl⟩
  exact hno U hU f hf

/-- **The answer for all groups with decidable word problem**: every weakly effective system is a
topological factor of an effective system if and only if the group is finite. -/
theorem everyWEDSIsFactorOfEDS_iff_finite (G : Type) [Group G]
    (hG : HasDecidableWordProblem G) : EveryWEDSIsFactorOfEDS G ↔ Finite G := by
  constructor
  · intro h
    by_contra hfin
    haveI : Infinite G := not_finite_iff_infinite.1 hfin
    exact not_everyWEDSIsFactorOfEDS G hG h
  · intro h
    exact everyWEDSIsFactorOfEDS_of_finite G

/-- **Question 5.2 of Barbieri and Poirier**, with its printed hypotheses: for a group with
decidable word problem and decidable domino problem, every weakly effective system is a topological
factor of an effective system if and only if the group is finite. The second hypothesis is not
used. -/
theorem question_5_2 (G : Type) [Group G] (hG : HasDecidableWordProblem G)
    (_hD : HasDecidableDominoProblem G) : EveryWEDSIsFactorOfEDS G ↔ Finite G :=
  everyWEDSIsFactorOfEDS_iff_finite G hG

/-- **The literal answer to Question 5.2 is no**: it is not true for every group with decidable word
problem and decidable domino problem that every weakly effective system is a topological factor of
an effective system. The group of integers is a counterexample. -/
theorem question_5_2_no : ¬ ∀ (G : Type) [Group G], HasDecidableWordProblem G →
    HasDecidableDominoProblem G → EveryWEDSIsFactorOfEDS G := fun h =>
  not_everyWEDSIsFactorOfEDS (Multiplicative ℤ) hasDecidableWordProblem_int
    (h (Multiplicative ℤ) hasDecidableWordProblem_int hasDecidableDominoProblem_int)

end EffectiveDynamics

import GroupApproximation.SectionConjecture.ClockGroup
import GroupApproximation.SectionConjecture.PropertyT
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.ZMod

/-!
# The section conjecture of Bowen and Burton is false

L. Bowen and P. Burton, *Locally compact sofic groups*, arXiv:2106.09118v3, Problem 18 (page 30):

> "We conjecture: if there exists a pmp action `G ↷ (X, μ)` and a section `S ⊂ X` as above such that
> the discrete measured equivalence relation `(S, ν, R^S_G)` is sofic then `G` is sofic."

`not_soficSectionConjecture` is the negation of this sentence; the definitions are in `Defs.lean`.
No hypothesis is left open.

The example. For a commutative ring `R` let `thomG0 R` be the group of the matrices

```
1 u d
0 A v        A ∈ SL_3(R), u, v ∈ R³, d ∈ R
0 0 1
```

(A. Thom, Groups Geom. Dyn. 4 (2010), 195-208, Section 2.1, after Y. de Cornulier, Proc. Amer. Math.
Soc. 135 (2007), 951-959, Definition 2.4). The corner entries `d` form a central subgroup. Let
`R` be the profinite ring `∏ ZMod (n + 1)`. The group `G` consists of the pairs of an element `q` of
`thomG0 ℤ` modulo its corner, and an element of `thomG0 R` which is equal to `q` modulo the corner.
The corner of `thomG0 R` is a compact open central subgroup of `G`: the clock. The group `G` acts on
the profinite group `thomG0 R` by left translations, and `S` is the set of the matrices with corner
`0`.

* The relation on `S` is sofic because `thomG0 R` has many finite quotients (`isSoficRelation`).
* The group `G` is not sofic (`not_isSofic`). A sofic approximation is cut along the orbits of the
  clock. This gives almost actions of `thomG0 ℤ` on finite sets, together with an almost cocycle
  with values in the clock. The group `thomG0 ℤ` has property (T), so by the theorem of G. Kun
  (arXiv:1606.04471) the almost actions are close to disjoint unions of expanders; but the clock,
  read in finite cyclic groups of even order, gives almost invariant halves.

The nearest earlier results. The second step is close to Lemma 18 of Kun's paper (version 5), where
long cyclic covers of a sofic approximation are cut into halves in the same way. The group `G` here
is not discrete. For a single action the opposite direction fails too, by an earlier result: a sofic
group can have a free action whose orbit relation is not sofic. G. Kun and A. Thom
(arXiv:2608.06222, Corollary 3.2 and the paragraph after it) give such an action of a residually
finite group.
-/

set_option linter.unusedSectionVars false

namespace SectionConjecture

open GroupApproximation.Full.A2Endpoint
open MeasureTheory Set Topology

/-- The profinite ring `∏ ZMod (n + 1)`. -/
abbrev Zhat : Type := ∀ n : ℕ, ZMod (n + 1)

theorem intCast_zhat_injective : Function.Injective (Int.castRingHom Zhat) := by
  rw [injective_iff_map_eq_zero]
  intro n hn
  have h1 : ((n : ℤ) : ZMod (n.natAbs + 1)) = 0 := congrFun hn n.natAbs
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd n (n.natAbs + 1)).mp h1
  refine Int.eq_zero_of_abs_lt_dvd h2 ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_succ_self _

/-! ### The groups `thomG0 R` -/

section Thom

variable {R R' : Type} [CommRing R] [CommRing R']

/-- The corner entry. -/
def corner (g : thomG0 R) : R := g.1.1 0 4

theorem corner_central (a : Multiplicative R) : corner (thomCentral R a) = a.toAdd := by
  change Matrix.transvection (0 : Fin 5) 4 a.toAdd 0 4 = a.toAdd
  exact transvection_apply_self fin_zero_ne_four _

theorem corner_central_mul (a : Multiplicative R) (g : thomG0 R) :
    corner (thomCentral R a * g) = a.toAdd + corner g := by
  change (Matrix.transvection (0 : Fin 5) 4 a.toAdd * g.1.1) 0 4 = _
  have h : g.1.1 4 4 = 1 := (((mem_thomG0 R).1 g.2).row 4).trans (Matrix.one_apply_eq 4)
  rw [Matrix.transvection_mul_apply_same, h, mul_one, add_comm]
  rfl

theorem thomCentral_injective : Function.Injective (thomCentral R) := by
  intro a b h
  have h1 := congrArg corner h
  rw [corner_central, corner_central] at h1
  exact Multiplicative.toAdd.injective h1

/-- The homomorphism `thomG0 R → thomG0 R'` for a homomorphism of rings. -/
def thomMap (f : R →+* R') : thomG0 R →* thomG0 R' where
  toFun g := ⟨Matrix.SpecialLinearGroup.map f g.1, by
    have hg := (mem_thomG0 R).1 g.2
    refine (mem_thomG0 R').2 ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · change f (g.1.1 i 0) = _
      rw [hg.col, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · change f (g.1.1 4 k) = _
      rw [hg.row, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem corner_thomMap (f : R →+* R') (g : thomG0 R) : corner (thomMap f g) = f (corner g) := rfl

theorem thomMap_injective {f : R →+* R'} (hf : Function.Injective f) :
    Function.Injective (thomMap f) := by
  intro g h hgh
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i k ↦ hf ?_))
  exact congrArg (fun x : thomG0 R' ↦ x.1.1 i k) hgh

theorem thomMap_central (f : R →+* R') (a : R) :
    thomMap f (thomCentral R (Multiplicative.ofAdd a)) =
      thomCentral R' (Multiplicative.ofAdd (f a)) := by
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i k ↦ ?_))
  change f (Matrix.transvection (0 : Fin 5) 4 a i k) = Matrix.transvection (0 : Fin 5) 4 (f a) i k
  rw [Matrix.transvection, Matrix.transvection, Matrix.add_apply, Matrix.add_apply, map_add,
    Matrix.one_apply, Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem central_zpow (n : ℤ) :
    thomCentral ℤ (Multiplicative.ofAdd 1) ^ n = thomCentral ℤ (Multiplicative.ofAdd n) := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

end Thom

/-! ### The topology of `thomG0 R` for the profinite ring -/

section Topology

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_entry (i k : Fin 5) : Continuous fun g : thomG0 R ↦ g.1.1 i k :=
  (continuous_apply k).comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_subtype_val))

theorem isClosed_thomG0 [T2Space R] :
    IsClosed ((thomG0 R : Subgroup (Matrix.SpecialLinearGroup (Fin 5) R)) :
      Set (Matrix.SpecialLinearGroup (Fin 5) R)) := by
  have hent : ∀ i k : Fin 5, Continuous fun g : Matrix.SpecialLinearGroup (Fin 5) R ↦ g.1 i k :=
    fun i k ↦ (continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val)
  have h : ((thomG0 R : Subgroup (Matrix.SpecialLinearGroup (Fin 5) R)) :
      Set (Matrix.SpecialLinearGroup (Fin 5) R)) =
      (⋂ i, {g | g.1 i 0 = (1 : Matrix (Fin 5) (Fin 5) R) i 0}) ∩
        ⋂ k, {g | g.1 4 k = (1 : Matrix (Fin 5) (Fin 5) R) 4 k} := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
    exact ⟨fun hg ↦ ⟨hg.col, hg.row⟩, fun hg ↦ ⟨hg.1, hg.2⟩⟩
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_eq (hent i 0) continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_eq (hent 4 k) continuous_const)

instance [T2Space R] [CompactSpace R] : CompactSpace (thomG0 R) := by
  haveI : CompactSpace (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (CompactSpace (Fin 5 → Fin 5 → R))
  haveI : CompactSpace (Matrix.SpecialLinearGroup (Fin 5) R) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 5) (R := R)).compactSpace
  exact isCompact_iff_compactSpace.mp (isClosed_thomG0 R).isCompact

instance [T2Space R] : T2Space (thomG0 R) := by
  haveI : T2Space (Matrix (Fin 5) (Fin 5) R) := inferInstanceAs (T2Space (Fin 5 → Fin 5 → R))
  haveI : T2Space (Matrix.SpecialLinearGroup (Fin 5) R) :=
    inferInstanceAs (T2Space {A : Matrix (Fin 5) (Fin 5) R // A.det = 1})
  infer_instance

instance [SecondCountableTopology R] : SecondCountableTopology (thomG0 R) := by
  haveI : SecondCountableTopology (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (SecondCountableTopology (Fin 5 → Fin 5 → R))
  haveI : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 5) R) :=
    (IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : {A : Matrix (Fin 5) (Fin 5) R // A.det = 1} → _)).secondCountableTopology
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : thomG0 R → Matrix.SpecialLinearGroup (Fin 5) R)).secondCountableTopology

instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (thomG0 R) := by
  haveI : TotallyDisconnectedSpace (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 5 → Fin 5 → R))
  haveI : TotallyDisconnectedSpace (Matrix.SpecialLinearGroup (Fin 5) R) :=
    inferInstanceAs (TotallyDisconnectedSpace {A : Matrix (Fin 5) (Fin 5) R // A.det = 1})
  infer_instance

theorem continuous_thomCentral : Continuous (thomCentral R) := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  change Continuous fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd
  refine continuous_matrix fun i k ↦ ?_
  by_cases h : 0 = i ∧ 4 = k
  · have h1 : (fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd i k) =
        fun a ↦ (1 : Matrix (Fin 5) (Fin 5) R) i k + a.toAdd := by
      funext a
      rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_pos h]
    rw [h1]
    exact continuous_const.add continuous_toAdd
  · have h1 : (fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd i k) =
        fun _ ↦ (1 : Matrix (Fin 5) (Fin 5) R) i k + 0 := by
      funext a
      rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_neg h]
    rw [h1]
    exact continuous_const

end Topology

/-! ### The example -/

/-- The data of the example. -/
def thomClock : ClockData (Multiplicative Zhat) (thomG0 ℤ) (thomG0 Zhat) where
  κ := thomCentral Zhat
  continuous_κ := continuous_thomCentral Zhat
  central := thomCentral_comm Zhat
  ρ g := Multiplicative.ofAdd (corner g)
  continuous_ρ := continuous_ofAdd.comp (continuous_entry Zhat 0 4)
  ρ_mul a g := by
    rw [corner_central_mul, ofAdd_add, ofAdd_toAdd]
  ρ_one := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin 5) (Fin 5) Zhat) 0 4) = 1
    rw [Matrix.one_apply_ne fin_zero_ne_four, ofAdd_zero]
  j := thomMap (Int.castRingHom Zhat)
  z := thomCentral ℤ (Multiplicative.ofAdd 1)
  z_central := thomCentral_comm ℤ _
  ζ := Multiplicative.ofAdd 1
  j_z := by rw [thomMap_central, map_one]
  zpow_ζ n h := by
    refine intCast_zhat_injective ?_
    have h1 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : Zhat)) ^ n) = 0 := by
      rw [h]
      rfl
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_one] at h1
    rw [map_zero]
    exact h1
  mem_zpowers g a h := by
    have h1 : a = Multiplicative.ofAdd ((Int.castRingHom Zhat) (corner g)) := by
      rw [← corner_thomMap, h, corner_central, ofAdd_toAdd]
    rw [h1, ← thomMap_central] at h
    have h2 : thomCentral ℤ (Multiplicative.ofAdd 1) ^ corner g = g := by
      rw [central_zpow]
      exact (thomMap_injective intCast_zhat_injective h).symm
    exact Subgroup.mem_zpowers_iff.mpr ⟨corner g, h2⟩

instance : Infinite (thomG0 ℤ) := Infinite.of_injective _ (thomCentral_injective (R := ℤ))

instance : Countable (thomG0 ℤ) := by
  haveI : Countable (Matrix (Fin 5) (Fin 5) ℤ) := inferInstanceAs (Countable (Fin 5 → Fin 5 → ℤ))
  haveI : Countable (Matrix.SpecialLinearGroup (Fin 5) ℤ) :=
    inferInstanceAs (Countable {A : Matrix (Fin 5) (Fin 5) ℤ // A.det = 1})
  infer_instance

instance : PolishSpace (thomG0 Zhat) := by
  haveI : ∀ n : ℕ, TopologicalSpace.IsCompletelyMetrizableSpace (ZMod (n + 1)) :=
    fun _ ↦ TopologicalSpace.IsCompletelyMetrizableSpace.discrete
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace Zhat :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Fin 5 → Zhat) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix (Fin 5) (Fin 5) Zhat) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable (X := fun _ : Fin 5 ↦ Fin 5 → Zhat)
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace
      (Matrix.SpecialLinearGroup (Fin 5) Zhat) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 5)
      (R := Zhat)).IsCompletelyMetrizableSpace
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (thomG0 Zhat) :=
    (isClosed_thomG0 Zhat).isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  haveI : SecondCountableTopology (thomG0 Zhat) := inferInstance
  infer_instance

/-- **The section conjecture of Bowen and Burton is false.** There are a locally compact second
countable group `G`, a free action of `G` on a standard probability space which preserves the
measure, and a complete lacunary section of it with a sofic relation, such that `G` is not sofic. -/
theorem not_soficSectionConjecture : ¬SoficSectionConjecture := by
  intro h
  let D := thomClock
  letI : MeasurableSpace (Multiplicative Zhat) := borel _
  haveI : BorelSpace (Multiplicative Zhat) := ⟨rfl⟩
  haveI : T2Space (Multiplicative Zhat) := inferInstanceAs (T2Space Zhat)
  letI : MeasurableSpace (thomG0 Zhat) := borel _
  haveI : BorelSpace (thomG0 Zhat) := ⟨rfl⟩
  letI : MeasurableSpace D.G := borel _
  haveI : BorelSpace D.G := ⟨rfl⟩
  exact D.not_isSofic hasKazhdanPropertyT_thomG0_int
    (h D.G (thomG0 Zhat) (unitHaar (thomG0 Zhat))
      (Filter.Eventually.of_forall fun x g hg ↦ D.eq_one_of_smul_eq g x hg) (range D.clock) D.S
      D.isCompleteLacunarySection D.sectionMeasure D.isSectionMeasure D.isSoficRelation)

end SectionConjecture

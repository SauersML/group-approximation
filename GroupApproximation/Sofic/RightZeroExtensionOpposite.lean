import GroupApproximation.Sofic.RightZeroExtension
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The opposite of a group with right zeros is sofic

`RightZeroExtension G X` is right sofic for every sofic group `G` and every `G`-set `X`
(`isSoficMonoid_op`).  In the opposite monoid the elements of `X` are left zeros: `x * m = x`.  They
can act by constant maps.

**The model.**  Take many copies of a sofic model `Z` of `G`, and add one point for each of the
finitely many elements of `X` under consideration and one more point.  An element of `X` acts as the
constant map to its point.  An element of `G` acts on the copies of `Z` as in the model and on the
added points by the action of `G`.  With enough copies of `Z` the added points do not count.
-/

namespace GroupApproximation

open MulOpposite

/-! ## Counting -/

/-- The normalized Hamming distance is the proportion of the points where two permutations
differ. -/
theorem hammingDistance_eq_proportion (Y : FiniteModel) (p q : Equiv.Perm Y) :
    hammingDistance Y p q = proportion {y | p y ≠ q y} := by
  rw [hammingDistance, hammingDisagreement, proportion, ← ncard_setOf_eq_card_filter,
    Nat.card_eq_fintype_card]

/-- A property of the points of `Z` gives a property of the points of many copies of `Z`, with a few
points added. -/
theorem Mostly.sum_prod {Z B : Type*} [Finite Z] [Finite B] {N : ℕ} {η δ : ℝ} {p : Z → Prop}
    {q : (Z × Fin N) ⊕ B → Prop} (hp : Mostly η p) (hη : 0 ≤ η)
    (hB : (Nat.card B : ℝ) ≤ δ * Nat.card ((Z × Fin N) ⊕ B))
    (h : ∀ z i, p z → q (Sum.inl (z, i))) : Mostly (η + δ) q := by
  have hsub : {y | ¬ q y} ⊆
      Sum.inl '' ({z | ¬ p z} ×ˢ (Set.univ : Set (Fin N))) ∪ Set.range Sum.inr := by
    rintro (⟨z, i⟩ | b) hy
    · exact Or.inl ⟨(z, i), ⟨fun hz => hy (h z i hz), Set.mem_univ i⟩, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hinl : (Sum.inl '' ({z | ¬ p z} ×ˢ (Set.univ : Set (Fin N))) :
      Set ((Z × Fin N) ⊕ B)).ncard = {z | ¬ p z}.ncard * N := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_prod, Set.ncard_univ,
      Nat.card_fin]
  have hinr : (Set.range Sum.inr : Set ((Z × Fin N) ⊕ B)).ncard = Nat.card B := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
  have h1 : {y | ¬ q y}.ncard ≤ {z | ¬ p z}.ncard * N + Nat.card B := by
    rw [← hinl, ← hinr]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 : ({y | ¬ q y}.ncard : ℝ) ≤ {z | ¬ p z}.ncard * N + Nat.card B := by
    exact_mod_cast h1
  have hY : (Nat.card ((Z × Fin N) ⊕ B) : ℝ) = Nat.card Z * N + Nat.card B := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.cast_add, Nat.cast_mul]
  unfold Mostly at hp ⊢
  have h3 : ({z | ¬ p z}.ncard : ℝ) * N ≤ η * Nat.card Z * N :=
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
  have h4 : 0 ≤ η * Nat.card B := mul_nonneg hη (Nat.cast_nonneg _)
  have h5 : (η + δ) * Nat.card ((Z × Fin N) ⊕ B) =
      η * Nat.card Z * N + η * Nat.card B + δ * Nat.card ((Z × Fin N) ⊕ B) := by
    rw [add_mul]
    nth_rewrite 1 [hY]
    ring
  rw [h5]
  linarith

namespace RightZeroExtension

variable {G X : Type} [Group G] [MulAction G X]

/-! ## The action of the opposite monoid -/

open scoped Classical in
/-- The point that belongs to `x`: its own point if `x` is in the finite set `W`, and otherwise the
extra point. -/
noncomputable def point (W : Finset X) (x : X) : Option ↥W :=
  if h : x ∈ W then some ⟨x, h⟩ else none

theorem point_of_mem {W : Finset X} {x : X} (h : x ∈ W) : point W x = some ⟨x, h⟩ :=
  dif_pos h

theorem eq_of_point_eq {W : Finset X} {x y : X} (hx : x ∈ W) (hy : y ∈ W)
    (h : point W x = point W y) : x = y := by
  rw [point_of_mem hx, point_of_mem hy] at h
  exact congrArg Subtype.val (Option.some.inj h)

/-- The action of a group element on the added points. -/
noncomputable def shift (W : Finset X) (g : G) (o : Option ↥W) : Option ↥W :=
  o.bind fun w => point W (g⁻¹ • (w : X))

theorem shift_point {W : Finset X} {x : X} (h : x ∈ W) (g : G) :
    shift W g (point W x) = point W (g⁻¹ • x) := by
  rw [point_of_mem h]
  rfl

theorem shift_one (W : Finset X) (o : Option ↥W) : shift W (1 : G) o = o := by
  rcases o with _ | w
  · rfl
  · have h1 : shift W (1 : G) (some w) = point W ((1 : G)⁻¹ • (w : X)) := rfl
    rw [h1, inv_one, one_smul, point_of_mem w.2]

/-- The action of the opposite monoid on copies of `Z` and the added points. -/
noncomputable def opAct {Z : Type} {N : ℕ} (W : Finset X) (φ : G → Equiv.Perm Z)
    (m : (RightZeroExtension G X)ᵐᵒᵖ) (y : (Z × Fin N) ⊕ Option ↥W) :
    (Z × Fin N) ⊕ Option ↥W :=
  match m.unop with
  | unit g => Sum.map (fun q => (φ g q.1, q.2)) (shift W g) y
  | pt x => Sum.inr (point W x)

/-- **Right soficity.**  If `G` is sofic, then the opposite monoid is sofic. -/
theorem isSoficMonoid_op (hG : IsSofic G) : IsSoficMonoid (RightZeroExtension G X)ᵐᵒᵖ := by
  classical
  intro K ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 5 * δ = ε := ⟨ε / 5, by linarith, by ring⟩
  have hinjG : Function.Injective fun g : G => op (unit g : RightZeroExtension G X) :=
    fun _ _ h => RightZeroExtension.unit.inj (op_injective h)
  have hinjX : Function.Injective fun x : X => op (pt x : RightZeroExtension G X) :=
    fun _ _ h => RightZeroExtension.pt.inj (op_injective h)
  obtain ⟨W, hW⟩ : ∃ W : Finset X, ∀ x, op (pt x : RightZeroExtension G X) ∈ K → x ∈ W :=
    ⟨K.preimage _ hinjX.injOn, fun _ hx => Finset.mem_preimage.mpr hx⟩
  obtain ⟨F, hF1, hF⟩ : ∃ F : Finset G, 1 ∈ F ∧
      ∀ g, op (unit g : RightZeroExtension G X) ∈ K → g⁻¹ ∈ F :=
    ⟨insert 1 ((K.preimage _ hinjG.injOn).image fun g => g⁻¹), Finset.mem_insert_self _ _,
      fun g hg => Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun g : G => g⁻¹) (Finset.mem_preimage.mpr hg))⟩
  obtain ⟨M⟩ := hG F δ hδ
  haveI : Nonempty M.carrier := Fintype.card_pos_iff.mp M.nonempty
  have hmult : ∀ g ∈ F, ∀ h ∈ F, Mostly δ fun z => M.map (g * h) z = M.map g (M.map h z) := by
    intro g hg h hh
    have h1 := M.multiplicative g hg h hh
    rw [hammingDistance_eq_proportion] at h1
    exact (Mostly.not_of_proportion_le h1).mono fun _ hz => not_not.mp hz
  have hone : Mostly δ fun z => M.map 1 z = z := by
    refine (hmult 1 hF1 1 hF1).mono fun z hz => ?_
    rw [mul_one] at hz
    exact ((M.map 1).injective hz).symm
  obtain ⟨φ, hφ1, hφ⟩ : ∃ φ : G → Equiv.Perm M.carrier, φ 1 = 1 ∧
      ∀ g, Mostly δ fun z => φ g z = M.map g⁻¹ z := by
    refine ⟨fun g => if g = 1 then 1 else M.map g⁻¹, if_pos rfl, fun g => ?_⟩
    by_cases hg : g = 1
    · refine hone.mono fun z hz => ?_
      show (if g = 1 then (1 : Equiv.Perm M.carrier) else M.map g⁻¹) z = M.map g⁻¹ z
      rw [if_pos hg, Equiv.Perm.one_apply, hg, inv_one, hz]
    · refine Mostly.of_forall hδ.le fun z => ?_
      show (if g = 1 then (1 : Equiv.Perm M.carrier) else M.map g⁻¹) z = M.map g⁻¹ z
      rw [if_neg hg]
  obtain ⟨N, hN⟩ := exists_nat_ge ((Nat.card (Option ↥W) : ℝ) / δ)
  have hB : (Nat.card (Option ↥W) : ℝ) ≤
      δ * Nat.card ((M.carrier × Fin N) ⊕ Option ↥W) := by
    have h1 : (Nat.card (Option ↥W) : ℝ) ≤ N * δ := (div_le_iff₀ hδ).mp hN
    have h2 : N ≤ Nat.card ((M.carrier × Fin N) ⊕ Option ↥W) := by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]
      exact (Nat.le_mul_of_pos_left N Nat.card_pos).trans (Nat.le_add_right _ _)
    have h3 : (N : ℝ) ≤ Nat.card ((M.carrier × Fin N) ⊕ Option ↥W) := Nat.cast_le.mpr h2
    rw [mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hδ.le)
  have htrue : Mostly 0 fun _ : M.carrier => True := Mostly.of_forall le_rfl fun _ => trivial
  refine ⟨(M.carrier × Fin N) ⊕ Option ↥W, inferInstance, ⟨Sum.inr none⟩, opAct W φ, ?_, ?_, ?_⟩
  · rintro (⟨z, i⟩ | o)
    · show (Sum.inl (φ 1 z, i) : (M.carrier × Fin N) ⊕ Option ↥W) = Sum.inl (z, i)
      rw [hφ1, Equiv.Perm.one_apply]
    · exact congrArg Sum.inr (shift_one W o)
  · intro m hm m' hm'
    obtain ⟨a, rfl⟩ := op_surjective m
    obtain ⟨b, rfl⟩ := op_surjective m'
    rcases a with g | x <;> rcases b with h | y
    · have hall : Mostly (δ + δ + (δ + δ)) fun z => φ g (φ h z) = φ (h * g) z := by
        refine (((hφ h).and ((hφ g).comp_perm (φ h))).and
          ((hmult g⁻¹ (hF g hm) h⁻¹ (hF h hm')).and (hφ (h * g)))).mono fun z hz => ?_
        have e1 : φ h z = M.map h⁻¹ z := hz.1.1
        have e2 : φ g (φ h z) = M.map g⁻¹ (φ h z) := hz.1.2
        have e3 : M.map (g⁻¹ * h⁻¹) z = M.map g⁻¹ (M.map h⁻¹ z) := hz.2.1
        have e4 : φ (h * g) z = M.map (h * g)⁻¹ z := hz.2.2
        rw [e2, e1, ← e3, e4, mul_inv_rev]
      refine Mostly.le_proportion ((hall.sum_prod (by linarith) hB fun z i hz => ?_).weaken
        (by linarith))
      exact congrArg (fun z' => (Sum.inl (z', i) : (M.carrier × Fin N) ⊕ Option ↥W)) hz
    · exact Mostly.le_proportion
        (Mostly.of_forall hε.le fun _ => congrArg Sum.inr (shift_point (hW y hm') g))
    · exact Mostly.le_proportion (Mostly.of_forall hε.le fun _ => rfl)
    · exact Mostly.le_proportion (Mostly.of_forall hε.le fun _ => rfl)
  · intro m hm m' hm' hne
    obtain ⟨a, rfl⟩ := op_surjective m
    obtain ⟨b, rfl⟩ := op_surjective m'
    rcases a with g | x <;> rcases b with h | y
    · have hgh : g⁻¹ ≠ h⁻¹ := fun e => hne (by rw [inv_injective e])
      have hsep := M.separated g⁻¹ (hF g hm) h⁻¹ (hF h hm') hgh
      rw [hammingDistance_eq_proportion] at hsep
      have hall : Mostly (δ + (δ + δ)) fun z => φ g z ≠ φ h z := by
        refine ((Mostly.of_le_proportion hsep).and ((hφ g).and (hφ h))).mono fun z hz e => ?_
        have e1 : φ g z = M.map g⁻¹ z := hz.2.1
        have e2 : φ h z = M.map h⁻¹ z := hz.2.2
        exact hz.1 (e1.symm.trans (e.trans e2))
      refine Mostly.proportion_le ((hall.sum_prod (by linarith) hB fun z i hz e => ?_).weaken
        (by linarith))
      have e' : (Sum.inl (φ g z, i) : (M.carrier × Fin N) ⊕ Option ↥W) = Sum.inl (φ h z, i) := e
      exact hz (congrArg Prod.fst (Sum.inl_injective e'))
    · refine Mostly.proportion_le ((htrue.sum_prod le_rfl hB fun z i _ e => ?_).weaken
        (by linarith))
      have e' : (Sum.inl (φ g z, i) : (M.carrier × Fin N) ⊕ Option ↥W) =
        Sum.inr (point W y) := e
      exact Sum.inl_ne_inr e'
    · refine Mostly.proportion_le ((htrue.sum_prod le_rfl hB fun z i _ e => ?_).weaken
        (by linarith))
      have e' : (Sum.inr (point W x) : (M.carrier × Fin N) ⊕ Option ↥W) =
        Sum.inl (φ h z, i) := e
      exact Sum.inr_ne_inl e'
    · have hxy : x ≠ y := fun e => hne (by rw [e])
      refine Mostly.proportion_le (Mostly.of_forall hε.le fun _ e => ?_)
      have e' : (Sum.inr (point W x) : (M.carrier × Fin N) ⊕ Option ↥W) =
        Sum.inr (point W y) := e
      exact hxy (eq_of_point_eq (hW x hm) (hW y hm') (Sum.inr_injective e'))

end RightZeroExtension

end GroupApproximation

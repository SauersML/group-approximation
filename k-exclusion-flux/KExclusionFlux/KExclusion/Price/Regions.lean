/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Prices in separate regions are independent

A *region* is a set of pairs of a place and a unit of time.  `hush A` empties the readings of all
clocks outside the region `A`, and `known A` is the σ-algebra of what the clocks in `A` tell.  A
measurable function that depends only on the clocks in `A` is a function of `hush A ω`, so it is
measurable for `known A` (`measurableSet_known`).

* `iIndepFun_of_disjoint`: functions that depend only on the clocks in regions `A i` are
  independent if these regions are pairwise disjoint.  There may be infinitely many regions, and
  each of them may be infinite.
* `iIndepFun_price`: in particular, prices in pairwise disjoint regions are independent.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading poissonClock)

variable {A A' : Set (ℤ × ℕ)}

/-! ### Clocks outside a region fall silent -/

open Classical in
/-- The readings of all clocks outside the region `A` are emptied. -/
noncomputable def hush (A : Set (ℤ × ℕ)) (ω : Blocks) : Blocks :=
  fun e ↦ if e ∈ A then ω e else ⟨0, fun i ↦ i.elim0⟩

theorem hush_of_mem {e : ℤ × ℕ} (he : e ∈ A) (ω : Blocks) : hush A ω e = ω e :=
  if_pos he

theorem hush_of_notMem {e : ℤ × ℕ} (he : e ∉ A) (ω : Blocks) :
    hush A ω e = ⟨0, fun i ↦ i.elim0⟩ :=
  if_neg he

/-! ### What the clocks in a region tell -/

/-- What the clocks in the region `A` tell. -/
@[reducible]
def known (A : Set (ℤ × ℕ)) : MeasurableSpace Blocks :=
  ⨆ e ∈ A, MeasurableSpace.comap (fun ω : Blocks ↦ ω e) inferInstance

theorem comap_hush_le (A : Set (ℤ × ℕ)) :
    MeasurableSpace.comap (hush A) MeasurableSpace.pi ≤ known A := by
  change MeasurableSpace.comap (hush A)
    (⨆ e, MeasurableSpace.comap (fun ω : Blocks ↦ ω e) inferInstance) ≤ known A
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun e ↦ ?_
  rw [MeasurableSpace.comap_comp]
  by_cases he : e ∈ A
  · have h1 : (fun ω : Blocks ↦ ω e) ∘ hush A = fun ω ↦ ω e := funext fun ω ↦ hush_of_mem he ω
    rw [h1]
    exact le_iSup₂ (f := fun (e : ℤ × ℕ) (_ : e ∈ A) ↦
      MeasurableSpace.comap (fun ω : Blocks ↦ ω e) inferInstance) e he
  · have h1 : (fun ω : Blocks ↦ ω e) ∘ hush A = fun _ ↦ (⟨0, fun i ↦ i.elim0⟩ : Reading) :=
      funext fun ω ↦ hush_of_notMem he ω
    rw [h1, MeasurableSpace.comap_const]
    exact bot_le

/-- An event that depends on the clocks in `A` only is known from them. -/
theorem measurableSet_known {B : Set Blocks} (hB : MeasurableSet B)
    (h : ∀ ω ω' : Blocks, (∀ e ∈ A, ω e = ω' e) → (ω ∈ B ↔ ω' ∈ B)) :
    MeasurableSet[known A] B := by
  have h1 : hush A ⁻¹' B = B := by
    ext ω
    exact h _ _ fun e he ↦ hush_of_mem he ω
  exact comap_hush_le A B ⟨B, hB, h1⟩

/-! ### Independence -/

theorem iIndep_clocks :
    iIndep (fun e : ℤ × ℕ ↦ MeasurableSpace.comap (fun ω : Blocks ↦ ω e) inferInstance)
      blockLaw := by
  have h : iIndepFun (fun (e : ℤ × ℕ) (ω : Blocks) ↦ ω e) blockLaw := by
    have h1 : blockLaw = Measure.infinitePi fun _ : ℤ × ℕ ↦
        poissonClock (volume.restrict (Set.Ioc (0 : ℝ) 1)) := rfl
    rw [h1]
    exact iIndepFun_infinitePi (X := fun _ r ↦ r) fun _ ↦ measurable_id
  exact (iIndepFun_iff_iIndep _ _ _).1 h

/-- Events in two disjoint regions are independent. -/
theorem blockLaw_inter (hA : Disjoint A A') {B B' : Set Blocks} (hB : MeasurableSet B)
    (h : ∀ ω ω' : Blocks, (∀ e ∈ A, ω e = ω' e) → (ω ∈ B ↔ ω' ∈ B)) (hB' : MeasurableSet B')
    (h' : ∀ ω ω' : Blocks, (∀ e ∈ A', ω e = ω' e) → (ω ∈ B' ↔ ω' ∈ B')) :
    blockLaw (B ∩ B') = blockLaw B * blockLaw B' := by
  have h1 : Indep (known A) (known A') blockLaw :=
    indep_iSup_of_disjoint (fun e ↦ (measurable_pi_apply e).comap_le) iIndep_clocks hA
  exact (Indep_iff _ _ _).1 h1 B B' (measurableSet_known hB h) (measurableSet_known hB' h')

/-- **What happens in pairwise disjoint regions is independent.** -/
theorem iIndepFun_of_disjoint {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {A : ι → Set (ℤ × ℕ)} (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {f : ∀ i, Blocks → β i}
    (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ∀ ω ω' : Blocks, (∀ e ∈ A i, ω e = ω' e) → f i ω = f i ω') :
    iIndepFun f blockLaw := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 ?_
  intro S sets
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert i S hi ih =>
    intro hS
    have h1 := ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
    have h2 : MeasurableSet (⋂ j ∈ S, f j ⁻¹' sets j) :=
      Finset.measurableSet_biInter S fun j hj ↦ hf j (hS j (Finset.mem_insert_of_mem hj))
    have h3 : Disjoint (A i) (⋃ j ∈ S, A j) :=
      Set.disjoint_iUnion₂_right.2 fun j hj ↦ hA i j fun e ↦ hi (by rw [e]; exact hj)
    have h4 : ∀ ω ω' : Blocks, (∀ e ∈ ⋃ j ∈ S, A j, ω e = ω' e) →
        (ω ∈ ⋂ j ∈ S, f j ⁻¹' sets j ↔ ω' ∈ ⋂ j ∈ S, f j ⁻¹' sets j) := by
      intro ω ω' hω
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine forall₂_congr fun j hj ↦ ?_
      rw [h j ω ω' fun e he ↦ hω e (Set.mem_iUnion₂.2 ⟨j, hj, he⟩)]
    have h5 : ∀ ω ω' : Blocks, (∀ e ∈ A i, ω e = ω' e) →
        (ω ∈ f i ⁻¹' sets i ↔ ω' ∈ f i ⁻¹' sets i) := by
      intro ω ω' hω
      rw [Set.mem_preimage, Set.mem_preimage, h i ω ω' hω]
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← h1]
    exact blockLaw_inter h3 (hf i (hS i (Finset.mem_insert_self i S))) h5 h2 h4

/-- What happens in two disjoint regions is independent. -/
theorem indepFun_of_disjoint {β β' : Type*} [MeasurableSpace β] [MeasurableSpace β']
    (hA : Disjoint A A') {f : Blocks → β} {g : Blocks → β'} (hf : Measurable f)
    (h : ∀ ω ω' : Blocks, (∀ e ∈ A, ω e = ω' e) → f ω = f ω') (hg : Measurable g)
    (h' : ∀ ω ω' : Blocks, (∀ e ∈ A', ω e = ω' e) → g ω = g ω') : IndepFun f g blockLaw := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ ?_
  refine blockLaw_inter hA (hf hs) (fun ω ω' hω ↦ ?_) (hg ht) fun ω ω' hω ↦ ?_
  · rw [Set.mem_preimage, Set.mem_preimage, h ω ω' hω]
  · rw [Set.mem_preimage, Set.mem_preimage, h' ω ω' hω]

/-- **Prices in pairwise disjoint regions are independent.** -/
theorem iIndepFun_price {ι : Type*} (a b : ℝ) {A : ι → Set (ℤ × ℕ)}
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (m n : ι → ℕ) (x y : ι → ℤ) :
    iIndepFun (fun i ω ↦ price a b (A i) ω (m i) (n i) (x i) (y i)) blockLaw :=
  iIndepFun_of_disjoint hA (fun i ↦ measurable_price a b (A i) (m i) (n i) (x i) (y i))
    fun i _ _ h ↦ price_congr h (m i) (n i) (x i) (y i)

end KExclusionFlux.KExclusion.Price

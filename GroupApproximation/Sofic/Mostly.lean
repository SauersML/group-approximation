import GroupApproximation.Sofic.SoficMonoid
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties that hold at most points of a finite set

`Mostly δ p` says that `p` fails at no more than `δ |Y|` points of the finite set `Y`.  This is the
bookkeeping for approximate actions: such properties can be intersected, transported along
permutations, and combined over a finite index set, and the exceptional proportions add up.

The one fact with content is `exists_perm_mostly`: a map with an approximate right inverse agrees
at most points with a permutation.
-/

namespace GroupApproximation

/-- `p` holds at all but at most `δ |Y|` points of `Y`. -/
def Mostly {Y : Type*} (δ : ℝ) (p : Y → Prop) : Prop :=
  ({y | ¬ p y}.ncard : ℝ) ≤ δ * Nat.card Y

namespace Mostly

variable {Y : Type*} [Finite Y] {δ δ' : ℝ} {p q : Y → Prop}

theorem mono (h : Mostly δ p) (hpq : ∀ y, p y → q y) : Mostly δ q := by
  unfold Mostly at h ⊢
  refine le_trans (Nat.cast_le.mpr ?_) h
  exact Set.ncard_le_ncard (fun y hy hp => hy (hpq y hp)) (Set.toFinite _)

omit [Finite Y] in
theorem weaken (h : Mostly δ p) (hδ : δ ≤ δ') : Mostly δ' p := by
  unfold Mostly at h ⊢
  exact le_trans h (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

omit [Finite Y] in
theorem of_forall (hδ : 0 ≤ δ) (h : ∀ y, p y) : Mostly δ p := by
  have hempty : {y | ¬ p y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hy (h y)
  rw [Mostly, hempty, Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hδ (Nat.cast_nonneg _)

theorem and (hp : Mostly δ p) (hq : Mostly δ' q) : Mostly (δ + δ') fun y => p y ∧ q y := by
  have hsub : {y | ¬ (p y ∧ q y)} ⊆ {y | ¬ p y} ∪ {y | ¬ q y} := by
    intro y hy
    by_cases hpy : p y
    · exact Or.inr fun hqy => hy ⟨hpy, hqy⟩
    · exact Or.inl hpy
  have hcard : {y | ¬ (p y ∧ q y)}.ncard ≤ {y | ¬ p y}.ncard + {y | ¬ q y}.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hcast : ({y | ¬ (p y ∧ q y)}.ncard : ℝ) ≤ {y | ¬ p y}.ncard + {y | ¬ q y}.ncard := by
    exact_mod_cast hcard
  rw [Mostly, add_mul]
  exact hcast.trans (add_le_add hp hq)

theorem comp_perm (h : Mostly δ p) (σ : Equiv.Perm Y) : Mostly δ fun y => p (σ y) := by
  unfold Mostly at h ⊢
  refine le_trans (Nat.cast_le.mpr ?_) h
  exact Set.ncard_le_ncard_of_injOn σ (fun _ hy => hy) σ.injective.injOn (Set.toFinite _)

theorem forall_finset {ι : Type*} (s : Finset ι) {r : ι → Y → Prop} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, Mostly δ (r i)) : Mostly (s.card * δ) fun y => ∀ i ∈ s, r i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_forall (mul_nonneg (Nat.cast_nonneg _) hδ) (by simp)
  | insert i s hi ih =>
      have hrest := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hboth := (h i (Finset.mem_insert_self i s)).and hrest
      have hsum : δ + s.card * δ ≤ ((insert i s).card : ℝ) * δ := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring)
      refine (hboth.weaken hsum).mono fun y hy j hj => ?_
      rcases Finset.mem_insert.mp hj with hji | hjs
      · rw [hji]
        exact hy.1
      · exact hy.2 j hjs

/-- A property that holds on a proportion of at least `1 - δ` holds mostly. -/
theorem of_le_proportion [Nonempty Y] (h : 1 - δ ≤ proportion {y | p y}) : Mostly δ p := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  rw [proportion, le_div_iff₀ hpos] at h
  have hsum : {y | p y}.ncard + {y | ¬ p y}.ncard = Nat.card Y :=
    Set.ncard_add_ncard_compl {y | p y} (Set.toFinite _) (Set.toFinite _)
  have hcast : ({y | p y}.ncard : ℝ) + {y | ¬ p y}.ncard = Nat.card Y := by
    exact_mod_cast hsum
  rw [Mostly]
  linarith

/-- A property that holds on a proportion of at most `δ` fails mostly. -/
theorem not_of_proportion_le [Nonempty Y] (h : proportion {y | p y} ≤ δ) :
    Mostly δ fun y => ¬ p y := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  rw [proportion, div_le_iff₀ hpos] at h
  have hset : {y | ¬ ¬ p y} = {y | p y} := Set.ext fun _ => not_not
  have h' : ({y | ¬ ¬ p y}.ncard : ℝ) ≤ δ * Nat.card Y := by
    rw [hset]
    exact h
  exact h'

/-- The converse of `of_le_proportion`. -/
theorem le_proportion [Nonempty Y] (h : Mostly δ p) : 1 - δ ≤ proportion {y | p y} := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  rw [proportion, le_div_iff₀ hpos]
  have hsum : {y | p y}.ncard + {y | ¬ p y}.ncard = Nat.card Y :=
    Set.ncard_add_ncard_compl {y | p y} (Set.toFinite _) (Set.toFinite _)
  have hcast : ({y | p y}.ncard : ℝ) + {y | ¬ p y}.ncard = Nat.card Y := by
    exact_mod_cast hsum
  rw [Mostly] at h
  linarith

/-- The converse of `not_of_proportion_le`. -/
theorem proportion_le [Nonempty Y] (h : Mostly δ fun y => ¬ p y) :
    proportion {y | p y} ≤ δ := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  have hset : {y | ¬ ¬ p y} = {y | p y} := Set.ext fun _ => not_not
  have h' : ({y | ¬ ¬ p y}.ncard : ℝ) ≤ δ * Nat.card Y := h
  rw [hset] at h'
  rw [proportion, div_le_iff₀ hpos]
  exact h'

end Mostly

/-- The number of elements of a finite type with a given property, counted in two ways. -/
theorem ncard_setOf_eq_card_filter {Y : Type*} [Fintype Y] (p : Y → Prop) [DecidablePred p] :
    {y | p y}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

/-- **Almost permutations.**  If `f` has an approximate right inverse, then `f` agrees at most
points with a permutation. -/
theorem exists_perm_mostly {Y : Type*} [Finite Y] {δ : ℝ} (f f' : Y → Y)
    (h : Mostly δ fun y => f (f' y) = y) :
    ∃ σ : Equiv.Perm Y, Mostly δ fun y => f y = σ y := by
  classical
  haveI := Fintype.ofFinite Y
  let S : Finset Y := Finset.univ.filter fun y => f (f' y) = y
  have hS : ∀ y ∈ S, f (f' y) = y := fun y hy => (Finset.mem_filter.mp hy).2
  let T : Finset Y := S.image f'
  have hinj : Set.InjOn f (T : Set Y) := by
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rw [hS y hy, hS z hz] at hab
    rw [hab]
  have hcard : T.card = S.card := by
    refine Finset.card_image_of_injOn fun y hy z hz hyz => ?_
    rw [← hS y (Finset.mem_coe.mp hy), ← hS z (Finset.mem_coe.mp hz)]
    exact congrArg f hyz
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Y) (β := Y)
    (t := (Finset.univ : Finset Y)) Finset.card_univ.symm (s := T) (f := f)
    (Finset.subset_univ _) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv fun y => Finset.mem_univ y), ?_⟩
  have hsub : {y | ¬ f y = g.trans (Equiv.subtypeUnivEquiv fun y => Finset.mem_univ y) y} ⊆
      ((Tᶜ : Finset Y) : Set Y) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_compl]
    exact fun hyT => hy (hg y hyT).symm
  have hle : {y | ¬ f y = g.trans (Equiv.subtypeUnivEquiv fun y => Finset.mem_univ y) y}.ncard ≤
      (Tᶜ : Finset Y).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hbad : {y | ¬ f (f' y) = y}.ncard = (Tᶜ : Finset Y).card := by
    rw [ncard_setOf_eq_card_filter, Finset.card_compl, hcard, ← Finset.card_compl]
    congr 1
    ext y
    simp [S]
  have h' : ({y | ¬ f (f' y) = y}.ncard : ℝ) ≤ δ * Nat.card Y := h
  rw [hbad] at h'
  unfold Mostly
  exact le_trans (Nat.cast_le.mpr hle) h'

end GroupApproximation

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import GroupApproximation.LevelSets.LevelSet

/-!
# The level sets of a simplicial complex are manifolds

Let `K` be a simplicial complex on a finite set `ι` without the full simplex, and `0 < t < 1`. We
show that `K.level t` is a closed manifold of dimension `|ι| - 3` (`levelChartedSpace`,
`level_closed_manifold`).

Near a point `p` of the level set the indices fall into three blocks: `p i > t`, `p i = t` and
`p i < t`. None of them is empty, and nearby all entries of an earlier block stay larger than those
of a later one (`Cut.dom`). There the three conditions on `x` (largest entry `1`, threshold `t`,
smallest entry `0`) concern one block each, and each of them says that the threshold of `x` for a
suitable complex has a given value (`Cut.part`, `Cut.mem_level_iff`). A threshold moves by `c` if
all entries of its block move by `c`. So inside each block the differences to one chosen entry are
free coordinates, and they determine the point (`toModel`, `fromModel`).
-/

set_option autoImplicit false

namespace LevelSets

variable {ι : Type*} [Fintype ι]

/-! ### Blocks of coordinates with one condition each -/

section Model

variable {κ : Type*} (β : ι → κ) (r : κ → ι) (L : κ → ProperComplex ι) (θ : κ → ℝ)

open Classical in
/-- Extend a vector by `0` to the chosen indices `r k`. -/
noncomputable def extend (w : {i // i ∉ Set.range r} → ℝ) (i : ι) : ℝ :=
  if h : i ∉ Set.range r then w ⟨i, h⟩ else 0

/-- The vector with the given differences, moved in each block so that the thresholds are right. -/
noncomputable def toModel (w : {i // i ∉ Set.range r} → ℝ) (i : ι) : ℝ :=
  extend r w i - (L (β i)).tau (extend r w) + θ (β i)

/-- The differences to the chosen index of the block. -/
noncomputable def fromModel (x : ι → ℝ) (j : {i // i ∉ Set.range r}) : ℝ :=
  x j.1 - x (r (β j.1))

omit [Fintype ι] in
lemma extend_rep (w : {i // i ∉ Set.range r} → ℝ) (k : κ) : extend r w (r k) = 0 :=
  dif_neg (not_not.2 (Set.mem_range_self k))

omit [Fintype ι] in
lemma extend_free (w : {i // i ∉ Set.range r} → ℝ) {i : ι} (h : i ∉ Set.range r) :
    extend r w i = w ⟨i, h⟩ :=
  dif_pos h

omit [Fintype ι] in
lemma continuous_extend : Continuous (extend r) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ Set.range r
  · obtain ⟨k, rfl⟩ := h
    have h1 : (fun w => extend r w (r k)) = fun _ => 0 := funext fun w => extend_rep r w k
    rw [h1]
    exact continuous_const
  · have h1 : (fun w => extend r w i) = fun w => w ⟨i, h⟩ := funext fun w => extend_free r w h
    rw [h1]
    exact continuous_apply _

lemma continuous_toModel : Continuous (toModel β r L θ) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun w => extend r w i := (continuous_apply i).comp (continuous_extend r)
  have h2 : Continuous fun w => (L (β i)).tau (extend r w) :=
    (L (β i)).continuous_tau.comp (continuous_extend r)
  exact (h1.sub h2).add continuous_const

omit [Fintype ι] in
lemma continuous_fromModel : Continuous (fromModel β r) :=
  continuous_pi fun j => (continuous_apply j.1).sub (continuous_apply (r (β j.1)))

variable {β r L}

omit [Fintype ι] in
lemma extend_fromModel (hr : ∀ k, β (r k) = k) (x : ι → ℝ) (i : ι) :
    extend r (fromModel β r x) i = x i - x (r (β i)) := by
  by_cases h : i ∈ Set.range r
  · obtain ⟨k, rfl⟩ := h
    rw [extend_rep, hr, sub_self]
  · exact extend_free r _ h

lemma tau_toModel (hL : ∀ k, (L k).OnlyOn fun i => β i = k) (w : {i // i ∉ Set.range r} → ℝ)
    (k : κ) : (L k).tau (toModel β r L θ w) = θ k := by
  have h : ∀ i, β i = k →
      toModel β r L θ w i = extend r w i + (θ k - (L k).tau (extend r w)) := by
    intro i hi
    rw [toModel, hi]
    ring
  rw [(hL k).tau_add h]
  ring

lemma toModel_fromModel (hr : ∀ k, β (r k) = k) (hL : ∀ k, (L k).OnlyOn fun i => β i = k)
    {x : ι → ℝ} (hx : ∀ k, (L k).tau x = θ k) : toModel β r L θ (fromModel β r x) = x := by
  funext i
  have h : ∀ j, β j = β i →
      extend r (fromModel β r x) j = x j + -x (r (β i)) := by
    intro j hj
    rw [extend_fromModel hr, hj]
    ring
  rw [toModel, (hL (β i)).tau_add h, hx, extend_fromModel hr]
  ring

lemma fromModel_toModel (hr : ∀ k, β (r k) = k) (w : {i // i ∉ Set.range r} → ℝ) :
    fromModel β r (toModel β r L θ w) = w := by
  funext j
  have h1 : toModel β r L θ w (r (β j.1)) =
      0 - (L (β j.1)).tau (extend r w) + θ (β j.1) := by
    rw [toModel, hr, extend_rep]
  have h2 : toModel β r L θ w j.1 =
      w j - (L (β j.1)).tau (extend r w) + θ (β j.1) := by
    have h0 : extend r w j.1 = w j := extend_free r w j.2
    rw [toModel, h0]
  rw [fromModel, h1, h2]
  ring

end Model

/-- The number of free coordinates. -/
lemma card_free {κ : Type*} [Fintype κ] {r : κ → ι} (hr : Function.Injective r) :
    Nat.card {i // i ∉ Set.range r} = Fintype.card ι - Fintype.card κ := by
  classical
  have h1 : Nat.card ({i // i ∈ Set.range r} ⊕ {i // i ∉ Set.range r}) = Nat.card ι :=
    Nat.card_congr (Equiv.sumCompl fun i => i ∈ Set.range r)
  have h2 : Nat.card {i // i ∈ Set.range r} = Nat.card κ :=
    Nat.card_congr (Equiv.ofInjective r hr).symm
  have h3 : Nat.card ι = Fintype.card ι := Nat.card_eq_fintype_card
  have h4 : Nat.card κ = Fintype.card κ := Nat.card_eq_fintype_card
  rw [Nat.card_sum, h2, h3, h4] at h1
  omega

/-! ### The three blocks at a point of a level set -/

/-- The three blocks: entries above the threshold, at the threshold, below the threshold. -/
inductive Block
  | top
  | mid
  | bot
  deriving DecidableEq, Fintype

lemma card_block : Fintype.card Block = 3 := rfl

lemma block_cases (b : Block) : b = .top ∨ b = .mid ∨ b = .bot := by
  cases b with
  | top => exact Or.inl rfl
  | mid => exact Or.inr (Or.inl rfl)
  | bot => exact Or.inr (Or.inr rfl)

/-- The value of the condition that belongs to a block. -/
noncomputable def height (t : ℝ) : Block → ℝ
  | .top => 1
  | .mid => t
  | .bot => 0

namespace ProperComplex

variable (K : ProperComplex ι)

/-- A division of the indices into three nonempty blocks with one chosen index in each, so that the
first block is a face and the first two together are not. -/
structure Cut where
  /-- the block of an index -/
  block : ι → Block
  /-- the chosen index of a block -/
  rep : Block → ι
  /-- the chosen index lies in its block -/
  block_rep : ∀ k, block (rep k) = k
  /-- the first block is a face -/
  top_face : K.Face (Finset.univ.filter fun i => block i = .top)
  /-- the first two blocks together are not a face -/
  not_face : ¬ K.Face (Finset.univ.filter fun i => block i ≠ .bot)

namespace Cut

variable {K} (c : K.Cut)

/-- The index `i` lies in the block just before that of `j`. -/
def Over (i j : ι) : Prop :=
  (c.block i = .top ∧ c.block j = .mid) ∨ (c.block i = .mid ∧ c.block j = .bot)

/-- The vectors whose entries in an earlier block are larger than those in a later block. -/
def dom : Set (ι → ℝ) := {x | ∀ i j, c.Over i j → x j < x i}

lemma isOpen_dom : IsOpen c.dom := by
  have h : c.dom = ⋂ i, ⋂ j, {x : ι → ℝ | c.Over i j → x j < x i} := by
    ext x
    simp only [dom, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : c.Over i j
  · have h1 : {x : ι → ℝ | c.Over i j → x j < x i} = {x | x j < x i} :=
      Set.ext fun x => ⟨fun hx => hx hij, fun hx _ => hx⟩
    rw [h1]
    exact isOpen_lt (continuous_apply j) (continuous_apply i)
  · have h1 : {x : ι → ℝ | c.Over i j → x j < x i} = Set.univ :=
      Set.eq_univ_of_forall fun x hx => absurd hx hij
    rw [h1]
    exact isOpen_univ

open Classical in
/-- The complexes for the three conditions. For the first block: a set is a face if it avoids the
block, and the threshold is the largest entry of the block. For the last block: a set is a face if
it does not contain the whole block, and the threshold is the smallest entry. For the block in the
middle: a set is a face if together with the first block it is a face of `K`. -/
noncomputable def part : Block → ProperComplex ι
  | .top =>
    { Face := fun s => ∀ i ∈ s, c.block i ≠ .top
      down := fun h hu i hi => hu i (h hi)
      empty := fun i hi => absurd hi (Finset.notMem_empty i)
      not_univ := fun h => h (c.rep .top) (Finset.mem_univ _) (c.block_rep .top) }
  | .mid =>
    { Face := fun s =>
        K.Face (Finset.univ.filter fun i => c.block i = .top ∨ (c.block i = .mid ∧ i ∈ s))
      down := fun h hu => Face.sub (K := K) hu fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.imp id fun h1 => ⟨h1.1, h h1.2⟩⟩
      empty := c.top_face.sub fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.elim id fun h1 => absurd h1.2 (Finset.notMem_empty i)⟩
      not_univ := fun h => c.not_face (Face.sub (K := K) h fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        rcases block_cases (c.block i) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h2, Finset.mem_univ _⟩
        · exact absurd h2 hi.2) }
  | .bot =>
    { Face := fun s => ∃ i, c.block i = .bot ∧ i ∉ s
      down := fun h ⟨i, h1, h2⟩ => ⟨i, h1, fun h3 => h2 (h h3)⟩
      empty := ⟨c.rep .bot, c.block_rep .bot, Finset.notMem_empty _⟩
      not_univ := fun ⟨i, _, h1⟩ => h1 (Finset.mem_univ i) }

lemma face_top {s : Finset ι} : (c.part .top).Face s ↔ ∀ i ∈ s, c.block i ≠ .top := Iff.rfl

lemma face_bot {s : Finset ι} : (c.part .bot).Face s ↔ ∃ i, c.block i = .bot ∧ i ∉ s := Iff.rfl

open Classical in
lemma face_mid {s : Finset ι} : (c.part .mid).Face s ↔
    K.Face (Finset.univ.filter fun i => c.block i = .top ∨ (c.block i = .mid ∧ i ∈ s)) := Iff.rfl

/-- The complex of a block does not see the other blocks. -/
lemma onlyOn_part (k : Block) : (c.part k).OnlyOn fun i => c.block i = k := by
  intro s u h hs
  cases k with
  | top => exact c.face_top.2 fun i hi hi' => c.face_top.1 hs i ((h i hi').2 hi) hi'
  | mid =>
    refine c.face_mid.2 ((c.face_mid.1 hs).sub fun i hi => ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.imp id fun h1 => ⟨h1.1, (h i h1.1).2 h1.2⟩⟩
  | bot =>
    obtain ⟨i, hi, hi'⟩ := c.face_bot.1 hs
    exact c.face_bot.2 ⟨i, hi, fun h1 => hi' ((h i hi).2 h1)⟩

/-- For a set that contains the first block and avoids the last one, the complex of the block in the
middle says the same as `K`. -/
lemma face_mid_iff {s : Finset ι} (h1 : ∀ i, c.block i = .top → i ∈ s)
    (h2 : ∀ i, c.block i = .bot → i ∉ s) : (c.part .mid).Face s ↔ K.Face s := by
  constructor
  · intro h
    refine (c.face_mid.1 h).sub fun i hi => ?_
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases block_cases (c.block i) with h4 | h4 | h4
    · exact Or.inl h4
    · exact Or.inr ⟨h4, hi⟩
    · exact absurd hi (h2 i h4)
  · intro h
    refine c.face_mid.2 (h.sub fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rcases hi.2 with h3 | h3
    · exact h1 i h3
    · exact h3.2

section Dom

variable {c} {x : ι → ℝ} (hx : x ∈ c.dom)

include hx

lemma lt_of_top_mid {i j : ι} (hi : c.block i = .top) (hj : c.block j = .mid) : x j < x i :=
  hx i j (Or.inl ⟨hi, hj⟩)

lemma lt_of_mid_bot {i j : ι} (hi : c.block i = .mid) (hj : c.block j = .bot) : x j < x i :=
  hx i j (Or.inr ⟨hi, hj⟩)

/-- Inside `dom` the level set is given by one condition for each block. -/
lemma mem_level_iff {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    x ∈ K.level t ↔ ∀ k, (c.part k).tau x = height t k := by
  have r1 := c.block_rep .top
  have r2 := c.block_rep .mid
  have r3 := c.block_rep .bot
  constructor
  · rintro ⟨hb, ⟨i1, hi1⟩, ⟨i0, hi0⟩, hf, hn⟩
    -- the middle block has entries on both sides of `t`
    have hm1 : ∃ i, c.block i = .mid ∧ t ≤ x i := by
      by_contra h
      have h' : ∀ i, c.block i = .mid → x i < t := fun i hi =>
        not_le.1 fun h1 => h ⟨i, hi, h1⟩
      refine hn (c.top_face.sub fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi' : t ≤ x i := mem_atLeast.1 hi
      rcases block_cases (c.block i) with hbi | hbi | hbi
      · exact hbi
      · exact absurd hi' (not_le.2 (h' i hbi))
      · exact absurd hi' (not_le.2 ((lt_of_mid_bot hx r2 hbi).trans (h' _ r2)))
    have hm2 : ∃ i, c.block i = .mid ∧ x i ≤ t := by
      by_contra h
      have h' : ∀ i, c.block i = .mid → t < x i := fun i hi =>
        not_le.1 fun h1 => h ⟨i, hi, h1⟩
      refine c.not_face (hf.sub fun i hi => mem_above.2 ?_)
      have hi' : c.block i ≠ .bot := (Finset.mem_filter.1 hi).2
      rcases block_cases (c.block i) with hbi | hbi | hbi
      · exact (h' _ r2).trans (lt_of_top_mid hx hbi r2)
      · exact h' i hbi
      · exact absurd hbi hi'
    obtain ⟨a, ha, ha'⟩ := hm1
    obtain ⟨b, hb', hb''⟩ := hm2
    have htop : ∀ i, c.block i = .top → t < x i := fun i hi =>
      ha'.trans_lt (lt_of_top_mid hx hi ha)
    have hbot : ∀ i, c.block i = .bot → x i < t := fun i hi =>
      (lt_of_mid_bot hx hb' hi).trans_le hb''
    intro k
    cases k with
    | top =>
      change (c.part .top).tau x = 1
      refine tau_eq_iff.2 ⟨c.face_top.2 fun i hi _ => ?_, fun h => ?_⟩
      · exact absurd (mem_above.1 hi) (not_lt.2 (hb i).2)
      · refine c.face_top.1 h i1 (mem_atLeast.2 hi1.ge) ?_
        rcases block_cases (c.block i1) with hbi | hbi | hbi
        · exact hbi
        · have h1 : x i1 < 1 := (lt_of_top_mid hx r1 hbi).trans_le (hb _).2
          exact absurd hi1 h1.ne
        · exact absurd hi1 ((hbot i1 hbi).trans ht1).ne
    | mid =>
      change (c.part .mid).tau x = t
      refine tau_eq_iff.2 ⟨?_, fun h => hn ?_⟩
      · exact (c.face_mid_iff (fun i hi => mem_above.2 (htop i hi))
          fun i hi h1 => absurd (mem_above.1 h1) (not_lt.2 (hbot i hi).le)).2 hf
      · exact (c.face_mid_iff (fun i hi => mem_atLeast.2 (htop i hi).le)
          fun i hi h1 => absurd (mem_atLeast.1 h1) (not_le.2 (hbot i hi))).1 h
    | bot =>
      change (c.part .bot).tau x = 0
      refine tau_eq_iff.2 ⟨c.face_bot.2 ⟨i0, ?_, fun h => ?_⟩, fun h => ?_⟩
      · rcases block_cases (c.block i0) with hbi | hbi | hbi
        · exact absurd hi0 (ht0.trans (htop i0 hbi)).ne'
        · have h1 : 0 < x i0 := (hb _).1.trans_lt (lt_of_mid_bot hx hbi r3)
          exact absurd hi0 h1.ne'
        · exact hbi
      · exact absurd (mem_above.1 h) (not_lt.2 hi0.le)
      · obtain ⟨i, -, hi⟩ := c.face_bot.1 h
        exact hi (mem_atLeast.2 (hb i).1)
  · intro h
    obtain ⟨a1, a2⟩ : (c.part .top).Face (above x 1) ∧ ¬ (c.part .top).Face (atLeast x 1) :=
      tau_eq_iff.1 (h .top)
    obtain ⟨b1, b2⟩ : (c.part .mid).Face (above x t) ∧ ¬ (c.part .mid).Face (atLeast x t) :=
      tau_eq_iff.1 (h .mid)
    obtain ⟨c1, c2⟩ : (c.part .bot).Face (above x 0) ∧ ¬ (c.part .bot).Face (atLeast x 0) :=
      tau_eq_iff.1 (h .bot)
    have hle : ∀ i, c.block i = .top → x i ≤ 1 := fun i hi =>
      not_lt.1 fun h1 => c.face_top.1 a1 i (mem_above.2 h1) hi
    have hge : ∀ i, c.block i = .bot → 0 ≤ x i := fun i hi =>
      not_lt.1 fun h1 => c2 (c.face_bot.2 ⟨i, hi, fun h2 => absurd (mem_atLeast.1 h2)
        (not_le.2 h1)⟩)
    obtain ⟨i1, hi1, hi1'⟩ : ∃ i, c.block i = .top ∧ 1 ≤ x i := by
      by_contra h1
      exact a2 (c.face_top.2 fun i hi hi' => h1 ⟨i, hi', mem_atLeast.1 hi⟩)
    obtain ⟨i0, hi0, hi0'⟩ := c.face_bot.1 c1
    have hi0'' : x i0 ≤ 0 := not_lt.1 fun h1 => hi0' (mem_above.2 h1)
    -- the middle block has entries on both sides of `t`
    obtain ⟨a, ha, ha'⟩ : ∃ i, c.block i = .mid ∧ t ≤ x i := by
      by_contra h1
      refine b2 (c.face_mid.2 (c.top_face.sub fun i hi => ?_))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.1 hi).2 with h2 | h2
      · exact h2
      · exact (h1 ⟨i, h2.1, mem_atLeast.1 h2.2⟩).elim
    obtain ⟨b, hb', hb''⟩ : ∃ i, c.block i = .mid ∧ x i ≤ t := by
      by_contra h1
      refine c.not_face ((c.face_mid.1 b1).sub fun i hi => ?_)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hi' : c.block i ≠ .bot := (Finset.mem_filter.1 hi).2
      rcases block_cases (c.block i) with hbi | hbi | hbi
      · exact Or.inl hbi
      · exact Or.inr ⟨hbi, mem_above.2 (not_le.1 fun h2 => h1 ⟨i, hbi, h2⟩)⟩
      · exact absurd hbi hi'
    have htop : ∀ i, c.block i = .top → t < x i := fun i hi =>
      ha'.trans_lt (lt_of_top_mid hx hi ha)
    have hbot : ∀ i, c.block i = .bot → x i < t := fun i hi =>
      (lt_of_mid_bot hx hb' hi).trans_le hb''
    refine ⟨fun i => ?_, ⟨i1, le_antisymm (hle i1 hi1) hi1'⟩,
      ⟨i0, le_antisymm hi0'' (hge i0 hi0)⟩, ?_, fun h1 => b2 ?_⟩
    · rcases block_cases (c.block i) with hbi | hbi | hbi
      · exact ⟨(ht0.trans (htop i hbi)).le, hle i hbi⟩
      · exact ⟨((hge _ r3).trans_lt (lt_of_mid_bot hx hbi r3)).le,
          ((lt_of_top_mid hx r1 hbi).trans_le (hle _ r1)).le⟩
      · exact ⟨hge i hbi, ((hbot i hbi).trans ht1).le⟩
    · exact (c.face_mid_iff (fun i hi => mem_above.2 (htop i hi))
        fun i hi h1 => absurd (mem_above.1 h1) (not_lt.2 (hbot i hi).le)).1 b1
    · exact (c.face_mid_iff (fun i hi => mem_atLeast.2 (htop i hi).le)
        fun i hi h2 => absurd (mem_atLeast.1 h2) (not_le.2 (hbot i hi))).2 h1

end Dom

/-! ### The chart of a cut -/

/-- The point with given coordinates. -/
noncomputable def model (t : ℝ) (w : {i // i ∉ Set.range c.rep} → ℝ) : ι → ℝ :=
  toModel c.block c.rep c.part (height t) w

/-- The coordinates of a point. -/
noncomputable def coords (x : ι → ℝ) : {i // i ∉ Set.range c.rep} → ℝ :=
  fromModel c.block c.rep x

lemma continuous_model (t : ℝ) : Continuous (c.model t) :=
  continuous_toModel c.block c.rep c.part (height t)

lemma continuous_coords : Continuous c.coords := continuous_fromModel c.block c.rep

section Chart

variable {t : ℝ}

lemma coords_model (w : {i // i ∉ Set.range c.rep} → ℝ) : c.coords (c.model t w) = w :=
  fromModel_toModel (height t) c.block_rep w

lemma model_mem (ht0 : 0 < t) (ht1 : t < 1) {w : {i // i ∉ Set.range c.rep} → ℝ}
    (hw : c.model t w ∈ c.dom) :
    c.model t w ∈ K.level t :=
  (mem_level_iff hw ht0 ht1).2 fun k => tau_toModel (height t) c.onlyOn_part w k

lemma model_coords (ht0 : 0 < t) (ht1 : t < 1) {x : ι → ℝ} (hx : x ∈ K.level t)
    (hd : x ∈ c.dom) :
    c.model t (c.coords x) = x :=
  toModel_fromModel (height t) c.block_rep c.onlyOn_part ((mem_level_iff hd ht0 ht1).1 hx)

variable (ht0 : 0 < t) (ht1 : t < 1)

open Classical in
/-- The inverse of the chart; outside of its domain it has the value `p`. -/
noncomputable def chartInv (p : K.level t) (w : {i // i ∉ Set.range c.rep} → ℝ) : K.level t :=
  if hw : c.model t w ∈ c.dom then ⟨c.model t w, c.model_mem ht0 ht1 hw⟩ else p

lemma chartInv_val (p : K.level t) {w : {i // i ∉ Set.range c.rep} → ℝ}
    (hw : c.model t w ∈ c.dom) : (c.chartInv ht0 ht1 p w).1 = c.model t w := by
  have h : c.chartInv ht0 ht1 p w = ⟨c.model t w, c.model_mem ht0 ht1 hw⟩ := dif_pos hw
  exact congrArg Subtype.val h

lemma continuousOn_chartInv (p : K.level t) :
    ContinuousOn (c.chartInv ht0 ht1 p) {w | c.model t w ∈ c.dom} := by
  have h : ContinuousOn (Subtype.val ∘ c.chartInv ht0 ht1 p) {w | c.model t w ∈ c.dom} :=
    (c.continuous_model t).continuousOn.congr fun _ hw => c.chartInv_val ht0 ht1 p hw
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 h

/-- The chart that belongs to a cut. -/
noncomputable def chart (p : K.level t) :
    OpenPartialHomeomorph (K.level t) ({i // i ∉ Set.range c.rep} → ℝ) where
  toFun x := c.coords x.1
  invFun := c.chartInv ht0 ht1 p
  source := {x | x.1 ∈ c.dom}
  target := {w | c.model t w ∈ c.dom}
  map_source' := fun x hx => by
    change c.model t (c.coords x.1) ∈ c.dom
    rw [c.model_coords ht0 ht1 x.2 hx]
    exact hx
  map_target' := fun w hw => by
    change (c.chartInv ht0 ht1 p w).1 ∈ c.dom
    rw [c.chartInv_val ht0 ht1 p hw]
    exact hw
  left_inv' := fun x hx => by
    have h : c.model t (c.coords x.1) = x.1 := c.model_coords ht0 ht1 x.2 hx
    have h1 : c.model t (c.coords x.1) ∈ c.dom := by
      rw [h]
      exact hx
    exact Subtype.ext ((c.chartInv_val ht0 ht1 p h1).trans h)
  right_inv' := fun w hw => by
    change c.coords (c.chartInv ht0 ht1 p w).1 = w
    rw [c.chartInv_val ht0 ht1 p hw]
    exact c.coords_model w
  open_source := c.isOpen_dom.preimage continuous_subtype_val
  open_target := c.isOpen_dom.preimage (c.continuous_model t)
  continuousOn_toFun := (c.continuous_coords.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := c.continuousOn_chartInv ht0 ht1 p

end Chart

lemma card_coords : Nat.card {i // i ∉ Set.range c.rep} = Fintype.card ι - 3 := by
  have h : Function.LeftInverse c.block c.rep := c.block_rep
  rw [card_free h.injective, card_block]

/-- The coordinates in a Euclidean space. -/
noncomputable def euclid : ({i // i ∉ Set.range c.rep} → ℝ) ≃ₜ
    EuclideanSpace ℝ (Fin (Fintype.card ι - 3)) :=
  (Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Finite.equivFinOfCardEq c.card_coords)).trans
    (EuclideanSpace.equiv (Fin (Fintype.card ι - 3)) ℝ).symm.toHomeomorph

end Cut

/-! ### The manifold -/

variable {K}

/-- Every point of a level set lies in the domain of a cut: the blocks are given by `p i > t`,
`p i = t` and `p i < t`. -/
lemma exists_cut {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {p : ι → ℝ} (hp : p ∈ K.level t) :
    ∃ c : K.Cut, p ∈ c.dom := by
  obtain ⟨-, ⟨i1, hi1⟩, ⟨i0, hi0⟩, hf, hn⟩ := hp
  have hB : ∀ i, ∃ b : Block, (b = .top ↔ t < p i) ∧ (b = .mid ↔ p i = t) ∧
      (b = .bot ↔ p i < t) := by
    intro i
    rcases lt_trichotomy (p i) t with h | h | h
    · exact ⟨.bot, iff_of_false (by decide) (not_lt.2 h.le), iff_of_false (by decide) h.ne,
        iff_of_true rfl h⟩
    · exact ⟨.mid, iff_of_false (by decide) (not_lt.2 h.le), iff_of_true rfl h,
        iff_of_false (by decide) (not_lt.2 h.ge)⟩
    · exact ⟨.top, iff_of_true rfl h, iff_of_false (by decide) h.ne',
        iff_of_false (by decide) (not_lt.2 h.le)⟩
  choose β h1 h2 h3 using hB
  have hR : ∀ k, ∃ i, β i = k := by
    intro k
    cases k with
    | top => exact ⟨i1, (h1 i1).2 (by rw [hi1]; exact ht1)⟩
    | mid =>
      by_contra h
      refine hn (hf.sub fun i hi => mem_above.2 ?_)
      exact lt_of_le_of_ne (mem_atLeast.1 hi) fun h4 => h ⟨i, (h2 i).2 h4.symm⟩
    | bot => exact ⟨i0, (h3 i0).2 (by rw [hi0]; exact ht0)⟩
  choose r hr using hR
  have hA : K.Face (Finset.univ.filter fun i => β i = .top) :=
    hf.sub fun i hi => mem_above.2 ((h1 i).1 (Finset.mem_filter.1 hi).2)
  have hAB : ¬ K.Face (Finset.univ.filter fun i => β i ≠ .bot) := fun h =>
    hn (h.sub fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 =>
      absurd ((h3 i).1 h4) (not_lt.2 (mem_atLeast.1 hi))⟩)
  refine ⟨⟨β, r, hr, hA, hAB⟩, ?_⟩
  rintro i j (⟨hi, hj⟩ | ⟨hi, hj⟩)
  · exact ((h2 j).1 hj).le.trans_lt ((h1 i).1 hi)
  · exact ((h3 j).1 hj).trans_le ((h2 i).1 hi).ge

variable (K)

/-- The chart at a point of a level set. -/
noncomputable def pointChart {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : K.level t) :
    OpenPartialHomeomorph (K.level t) (EuclideanSpace ℝ (Fin (Fintype.card ι - 3))) :=
  ((exists_cut ht0 ht1 p.2).choose.chart ht0 ht1 p).transHomeomorph
    (exists_cut ht0 ht1 p.2).choose.euclid

lemma mem_pointChart_source {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : K.level t) :
    p ∈ (K.pointChart ht0 ht1 p).source :=
  (exists_cut ht0 ht1 p.2).choose_spec

/-- For `0 < t < 1` the level set of `K` at `t` is a manifold of dimension `|ι| - 3`. -/
noncomputable abbrev levelChartedSpace {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι - 3))) (K.level t) where
  atlas := Set.range (K.pointChart ht0 ht1)
  chartAt := K.pointChart ht0 ht1
  mem_chart_source := K.mem_pointChart_source ht0 ht1
  chart_mem_atlas := fun p => ⟨p, rfl⟩

/-- For `0 < t < 1` the level set of `K` at `t` is a closed manifold of dimension `|ι| - 3`: a
compact Hausdorff space with charts in the Euclidean space of this dimension. -/
theorem level_closed_manifold {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    CompactSpace (K.level t) ∧ T2Space (K.level t) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι - 3))) (K.level t)) :=
  ⟨inferInstance, inferInstance, ⟨K.levelChartedSpace ht0 ht1⟩⟩

end ProperComplex

end LevelSets

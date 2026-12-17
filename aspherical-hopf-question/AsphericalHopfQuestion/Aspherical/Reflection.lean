/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Chambers
public import AsphericalHopfQuestion.Aspherical.WeakContractible

/-!
# Davis' reflection theorem

Let `F j`, for `j` in a finite set `J`, be subsets of a space `W` (the mirrors).  The *reflected space*
consists of all `(x, y)` in `W × ℝ ^ J` such that for each `j` the number `y j` is `1` or `-1`, or `x`
lies in `F j` and `|y j| ≤ 1`.  So for every mirror there are two copies of `W`, at `y j = 1` and at
`y j = -1`, joined by the collar `F j × [-1, 1]`.  If `J` has one element this is the double of `W`
along the mirror, if the mirror has a collar in `W`; in general it is the closed manifold that
M. Davis (1983) gets from `W` by reflections.  Davis allows all Coxeter groups; here the group is the
group of signs, so only the right-angled case is treated.  The reflected space retracts to `W`.

Let `p : Z → W` be a surjective covering map.  Suppose that `p ⁻¹' F j` is the disjoint union of sets
`E b`, the *lifts* of `F j`, each open in the union, and that `⋂ b ∈ τ, E b` is weakly contractible for
every finite set `τ` of lifts that meet in pairs; for the empty set this says that `Z` is weakly
contractible.  Then all homotopy groups of the reflected space in degrees at least two vanish
(`subsingleton_homotopyGroup_reflected`).  Every mirror must have a lift, and lifts are not empty, so
no mirror is empty; for an empty mirror the reflected space would fall into two parts.

The proof writes down a covering space.  The reflected space of `Z` for the mirrors `p ⁻¹' F j` is
covered by a space `Cover S`, glued from pieces `halfOf S c`, one for each element `c` of the
right-angled Coxeter group with one generator for each lift, where two generators commute if and only
if the lifts meet.  A piece is an open set that is contractible to `Z`.  If the pieces are added in the
order of the length of `c`, then each new piece meets the union of the earlier ones in a union of open
sets whose finite intersections are weakly contractible, so the union stays weakly contractible.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric Topology Filter
open scoped unitInterval

/-! ## The reflected space -/

/-- The reflected space of `W` for the mirrors `F j`. -/
def Reflected {W J : Type*} (F : J → Set W) : Set (W × (J → ℝ)) :=
  {m | ∀ j, (m.1 ∈ F j ∧ |m.2 j| ≤ 1) ∨ |m.2 j| = 1}

theorem Reflected.abs_le_one {W J : Type*} {F : J → Set W} (m : Reflected F) (j : J) :
    |m.1.2 j| ≤ 1 := by
  rcases m.2 j with h | h
  · exact h.2
  · exact h.le

theorem eq_of_neg_one_lt {a z : ℝ} (ha : a = 1 ∨ a = -1) (hz : |z| = 1) (h : -1 < a * z) :
    z = a := by
  rcases ha with ha | ha <;> rcases (abs_eq zero_le_one).1 hz with hz | hz
  · rw [ha, hz]
  · rw [ha, hz] at h
    norm_num at h
  · rw [ha, hz] at h
    norm_num at h
  · rw [ha, hz]

/-! ## Two general remarks on products -/

theorem continuous_of_forall_right {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [DiscreteTopology K] [TopologicalSpace Y] {f : X × K → Y}
    (h : ∀ i, Continuous fun x => f (x, i)) : Continuous f := by
  refine continuous_def.2 fun s hs => ?_
  have h1 : f ⁻¹' s = ⋃ i, ((fun x => f (x, i)) ⁻¹' s) ×ˢ ({i} : Set K) := by
    ext ⟨x, i⟩
    constructor
    · exact fun hx => mem_iUnion.2 ⟨i, hx, rfl⟩
    · intro hx
      obtain ⟨k, hk, hik⟩ := mem_iUnion.1 hx
      have h2 : i = k := hik
      rw [h2]
      exact hk
  rw [h1]
  exact isOpen_iUnion fun i => (hs.preimage (h i)).prod (isOpen_discrete _)

theorem isOpenMap_of_forall_right {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace Y] {f : X × K → Y} (h : ∀ i, IsOpenMap fun x => f (x, i)) : IsOpenMap f := by
  intro O hO
  have h1 : f '' O = ⋃ i, (fun x => f (x, i)) '' {x | (x, i) ∈ O} := by
    ext y
    constructor
    · rintro ⟨⟨x, i⟩, hx, rfl⟩
      exact mem_iUnion.2 ⟨i, x, hx, rfl⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(x, i), hx, rfl⟩
  rw [h1]
  exact isOpen_iUnion fun i => h i _ (hO.preimage (continuous_id.prodMk continuous_const))

/-- A set is weakly contractible if its image under an inducing map is. -/
theorem WeaklyContractible.of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {e : X → Y} (he : IsInducing e) (h : WeaklyContractible (e '' s)) :
    WeaklyContractible s := by
  classical
  refine ⟨image_nonempty.1 h.1, fun ι _ f hf hfs => ?_⟩
  obtain ⟨g, hg, hgs, hgf⟩ := h.2 ι (e ∘ f) (he.continuous.comp_continuousOn hf)
    fun z hz => mem_image_of_mem e (hfs hz)
  have h1 : ∀ z : ι → ℝ, ∃ x, (z ∈ closedBall (0 : ι → ℝ) 1 → x ∈ s ∧ e x = g z) ∧
      (z ∈ sphere (0 : ι → ℝ) 1 → x = f z) := by
    intro z
    by_cases hz : z ∈ sphere (0 : ι → ℝ) 1
    · exact ⟨f z, fun _ => ⟨hfs hz, (hgf hz).symm⟩, fun _ => rfl⟩
    · by_cases hz' : z ∈ closedBall (0 : ι → ℝ) 1
      · obtain ⟨x, hx, hxz⟩ := hgs hz'
        exact ⟨x, fun _ => ⟨hx, hxz⟩, fun h2 => absurd h2 hz⟩
      · exact ⟨f z, fun h2 => absurd h2 hz', fun h2 => absurd h2 hz⟩
  choose k hk hk' using h1
  refine ⟨k, ?_, fun z hz => (hk z hz).1, fun z hz => hk' z hz⟩
  rw [he.continuousOn_iff]
  exact hg.congr fun z hz => (hk z hz).2

/-! ## The lifts of the mirrors -/

section Lifts

variable {Z B J : Type*} {r : B → J} {E : B → Set Z}

/-- the union of the lifts over `j` -/
def colour (r : B → J) (E : B → Set Z) (j : J) : Set Z := {x | ∃ b, r b = j ∧ x ∈ E b}

/-- two different lifts that meet -/
def Meet (E : B → Set Z) (a b : B) : Prop := a ≠ b ∧ (E a ∩ E b).Nonempty

theorem meet_irrefl (b : B) : ¬ Meet E b b := fun h => h.1 rfl

theorem meet_symm (a b : B) (h : Meet E a b) : Meet E b a :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩

/-- The hypotheses on the lifts `E b` of the mirrors. -/
structure IsLift [TopologicalSpace Z] (r : B → J) (E : B → Set Z) : Prop where
  /-- the lifts of one mirror are disjoint -/
  eq_of_mem : ∀ a b x, r a = r b → x ∈ E a → x ∈ E b → a = b
  /-- each lift is open in the union of all lifts of its mirror -/
  nhds : ∀ b, ∀ x ∈ E b, ∀ᶠ x' in 𝓝 x, x' ∈ colour r E (r b) → x' ∈ E b
  /-- lifts that meet in pairs have a weakly contractible intersection -/
  contractible : ∀ τ : Finset B, (∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) →
    WeaklyContractible (⋂ b ∈ τ, E b)

/-- the lifts in whose open collar the point `m` lies -/
def letters (r : B → J) (E : B → Set Z) (m : Z × (J → ℝ)) : Set B :=
  {b | m.1 ∈ E b ∧ |m.2 (r b)| < 1}

theorem letters_meet (m : Z × (J → ℝ)) :
    ∀ a ∈ letters r E m, ∀ b ∈ letters r E m, a ≠ b → Meet E a b :=
  fun _ ha _ hb hab => ⟨hab, m.1, ha.1, hb.1⟩

theorem IsLift.letters_inj [TopologicalSpace Z] (h : IsLift r E) (m : Z × (J → ℝ)) :
    ∀ a ∈ letters r E m, ∀ b ∈ letters r E m, r a = r b → a = b :=
  fun a ha b hb hab => h.eq_of_mem a b m.1 hab ha.1 hb.1

theorem IsLift.letters_finite [TopologicalSpace Z] [Finite J] (h : IsLift r E)
    (m : Z × (J → ℝ)) : (letters r E m).Finite :=
  Set.Finite.of_finite_image (f := r) (Set.toFinite _)
    fun a ha b hb hab => h.letters_inj m a ha b hb hab

theorem exists_letter (m : Reflected (colour r E)) {j : J} (hj : |m.1.2 j| < 1) :
    ∃ b ∈ letters r E m.1, r b = j := by
  rcases m.2 j with ⟨⟨b, hb, hx⟩, _⟩ | h
  · refine ⟨b, ⟨hx, ?_⟩, hb⟩
    rw [hb]
    exact hj
  · exact absurd h hj.ne

theorem IsLift.isOpen_letter [TopologicalSpace Z] (h : IsLift r E) (b : B) :
    IsOpen {m : Reflected (colour r E) | b ∈ letters r E m.1} := by
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  have h1 : Continuous fun m' : Reflected (colour r E) => m'.1.1 :=
    continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun m' : Reflected (colour r E) => |m'.1.2 (r b)| :=
    ((continuous_apply (r b)).comp (continuous_snd.comp continuous_subtypeVal)).abs
  have h3 : ∀ᶠ m' : Reflected (colour r E) in 𝓝 m, m'.1.1 ∈ colour r E (r b) → m'.1.1 ∈ E b :=
    (h1.tendsto m).eventually (h.nhds b _ hm.1)
  have h4 : {m' : Reflected (colour r E) | |m'.1.2 (r b)| < 1} ∈ 𝓝 m :=
    (isOpen_lt h2 continuous_const).mem_nhds hm.2
  filter_upwards [h3, h4] with m' h5 h6
  have h7 : |m'.1.2 (r b)| < 1 := h6
  refine ⟨h5 ?_, h7⟩
  rcases m'.2 (r b) with h8 | h8
  · exact h8.1
  · exact absurd h8 h7.ne

theorem IsLift.isOpen_letters [TopologicalSpace Z] [Finite J] (h : IsLift r E)
    (m₀ : Z × (J → ℝ)) :
    IsOpen {m : Reflected (colour r E) | letters r E m₀ ⊆ letters r E m.1} := by
  have h1 : {m : Reflected (colour r E) | letters r E m₀ ⊆ letters r E m.1} =
      ⋂ b ∈ letters r E m₀, {m : Reflected (colour r E) | b ∈ letters r E m.1} := by
    ext m
    constructor
    · exact fun hm => mem_iInter₂.2 fun b hb => hm hb
    · exact fun hm b hb => mem_iInter₂.1 hm b hb
  rw [h1]
  exact (h.letters_finite m₀).isOpen_biInter fun b _ => h.isOpen_letter b

end Lifts

/-! ## The covering space -/

section Cover

variable {Z B J C : Type*} {r : B → J} {E : B → Set Z}
  (S : ChamberSystem r (Meet E) C)

/-- the piece of the covering space that belongs to `c` -/
def halfOf (c : C) : Set (Reflected (colour r E)) := {m | ∀ j, -1 < S.sign c j * m.1.2 j}

theorem isOpen_half [TopologicalSpace Z] [Finite J] (c : C) : IsOpen (halfOf S c) := by
  have h1 : halfOf S c = ⋂ j, {m : Reflected (colour r E) | -1 < S.sign c j * m.1.2 j} := by
    ext m
    exact ⟨fun hm => mem_iInter.2 hm, fun hm => mem_iInter.1 hm⟩
  rw [h1]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_subtypeVal)))

variable {S}

theorem half_of_orbit {c c' : C} {m : Reflected (colour r E)} (hm : m ∈ halfOf S c)
    (ho : S.Orbit (letters r E m.1) c c') : m ∈ halfOf S c' := by
  show ∀ j, -1 < S.sign c' j * m.1.2 j
  intro j
  by_cases hj : |m.1.2 j| < 1
  · obtain ⟨h2, h3⟩ := abs_lt.1 hj
    rcases S.sign_eq c' j with h1 | h1 <;> rw [h1] <;> linarith
  · have h1 : S.sign c' j = S.sign c j := ho.sign_eq fun b hb hbj => hj (by rw [← hbj]; exact hb.2)
    rw [h1]
    exact hm j

variable (S)

/-- The gluing: `(c, m)` and `(c', m)` are the same point if `c` and `c'` differ by letters of `m`. -/
def Glue (p q : Σ c : C, halfOf S c) : Prop :=
  p.2.1 = q.2.1 ∧ S.Orbit (letters r E p.2.1.1) p.1 q.1

theorem glue_equivalence : Equivalence (Glue S) where
  refl p := ⟨rfl, ChamberSystem.Orbit.refl _ _⟩
  symm {p q} h := ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
  trans {p q s} h h' := ⟨h.1.trans h'.1, h.2.trans (by rw [h.1]; exact h'.2)⟩

/-- the setoid of the gluing -/
def glueSetoid : Setoid (Σ c : C, halfOf S c) := ⟨Glue S, glue_equivalence S⟩

/-- The covering space of the reflected space of `Z`. -/
def Cover : Type _ := Quotient (glueSetoid S)

instance [TopologicalSpace Z] : TopologicalSpace (Cover S) :=
  inferInstanceAs (TopologicalSpace (Quotient (glueSetoid S)))

namespace Cover

/-- the point of the covering space given by `c` and `m` -/
def mk (p : Σ c : C, halfOf S c) : Cover S := Quotient.mk (glueSetoid S) p

variable {S}

theorem mk_eq_iff {p q : Σ c : C, halfOf S c} : mk S p = mk S q ↔ Glue S p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem exists_mk (u : Cover S) : ∃ p, mk S p = u := Quotient.exists_rep u

variable (S)

theorem isQuotientMap_mk [TopologicalSpace Z] : IsQuotientMap (mk S) := isQuotientMap_quot_mk

/-- the projection to the reflected space of `Z` -/
def proj : Cover S → Reflected (colour r E) :=
  Quotient.lift (fun p : Σ c : C, halfOf S c => p.2.1) fun p q (h : Glue S p q) => h.1

theorem continuous_proj [TopologicalSpace Z] : Continuous (proj S) :=
  (isQuotientMap_mk S).continuous_iff.2 (continuous_sigma fun _ => continuous_subtypeVal)

variable {S}

theorem isOpenMap_mk [TopologicalSpace Z] [Finite J] (h : IsLift r E) : IsOpenMap (mk S) := by
  intro O hO
  rw [← (isQuotientMap_mk S).isOpen_preimage, isOpen_sigma_iff]
  intro c'
  refine isOpen_iff_mem_nhds.2 fun m₀ hm₀ => ?_
  obtain ⟨⟨c, x₀⟩, hO₀, h1⟩ := hm₀
  obtain ⟨h2, h3⟩ := mk_eq_iff.1 h1
  have h2' : x₀.1 = m₀.1 := h2
  obtain ⟨P, hP, hPO⟩ : ∃ P : Set (halfOf S c), IsOpen P ∧
      ∀ x, x ∈ P ↔ (⟨c, x⟩ : Σ c : C, halfOf S c) ∈ O :=
    ⟨_, isOpen_sigma_iff.1 hO c, fun _ => Iff.rfl⟩
  have h4 : IsOpen ((Subtype.val : halfOf S c → Reflected (colour r E)) '' P) :=
    (isOpen_half S c).isOpenMap_subtypeVal P hP
  have h5 : IsOpen {m : Reflected (colour r E) | letters r E x₀.1.1 ⊆ letters r E m.1} :=
    h.isOpen_letters x₀.1.1
  have h6 : (Subtype.val : halfOf S c' → Reflected (colour r E)) ⁻¹'
      ((Subtype.val : halfOf S c → Reflected (colour r E)) '' P ∩
        {m : Reflected (colour r E) | letters r E x₀.1.1 ⊆ letters r E m.1}) ∈ 𝓝 m₀ := by
    refine ((h4.inter h5).preimage continuous_subtypeVal).mem_nhds ⟨⟨x₀, (hPO x₀).2 hO₀, h2'⟩, ?_⟩
    show letters r E x₀.1.1 ⊆ letters r E m₀.1.1
    rw [h2']
  filter_upwards [h6] with m hm
  obtain ⟨⟨x, hx, hxm⟩, hm'⟩ := hm
  refine ⟨⟨c, x⟩, (hPO x).1 hx, mk_eq_iff.2 ⟨hxm, h3.mono ?_⟩⟩
  show letters r E x₀.1.1 ⊆ letters r E x.1.1
  rw [hxm]
  exact hm'

variable (S)

/-- the inclusion of a piece -/
def chart (c : C) (m : halfOf S c) : Cover S := mk S ⟨c, m⟩

variable {S}

theorem chart_injective (c : C) : Function.Injective (chart S c) :=
  fun _ _ h => Subtype.ext (mk_eq_iff.1 h).1

theorem isOpenEmbedding_chart [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C) :
    IsOpenEmbedding (chart S c) :=
  .of_continuous_injective_isOpenMap ((isQuotientMap_mk S).continuous.comp continuous_sigmaMk)
    (chart_injective c) ((isOpenMap_mk h).comp isOpenMap_sigmaMk)

/-! ### The projection is a covering map -/

theorem proj_surjective [Finite J] [Nonempty C] (hr : Function.Surjective r) :
    Function.Surjective (proj S) := by
  classical
  intro m
  obtain ⟨c, hc⟩ := ChamberSystem.exists_sign (S := S) hr
    (fun j => if m.1.2 j = -1 then -1 else 1) fun j => by
    by_cases hj : m.1.2 j = -1
    · exact Or.inr (if_pos hj)
    · exact Or.inl (if_neg hj)
  refine ⟨mk S ⟨c, m, ?_⟩, rfl⟩
  show ∀ j, -1 < S.sign c j * m.1.2 j
  intro j
  have h1 : S.sign c j = if m.1.2 j = -1 then -1 else 1 := congrFun hc j
  by_cases hj : m.1.2 j = -1
  · rw [h1, if_pos hj, hj]
    norm_num
  · rw [h1, if_neg hj, one_mul]
    exact lt_of_le_of_ne (abs_le.1 (Reflected.abs_le_one m j)).1 (Ne.symm hj)

theorem isCoveringMap_proj [TopologicalSpace Z] [Finite J] (h : IsLift r E) :
    IsCoveringMap (proj S) := by
  classical
  intro m₀
  -- the signs of the sheets over a neighbourhood of `m₀`
  obtain ⟨s₀, s1, s2⟩ : ∃ s₀ : J → ℝ, (∀ j, |m₀.1.2 j| = 1 → s₀ j = m₀.1.2 j) ∧
      ∀ j, s₀ j = 1 ∨ s₀ j = -1 := by
    refine ⟨fun j => if |m₀.1.2 j| = 1 then m₀.1.2 j else 1, fun j hj => if_pos hj, fun j => ?_⟩
    by_cases hj : |m₀.1.2 j| = 1
    · exact ((abs_eq zero_le_one).1 hj).imp (fun e => (if_pos hj).trans e)
        fun e => (if_pos hj).trans e
    · exact Or.inl (if_neg hj)
  -- the neighbourhood
  obtain ⟨V, hV⟩ : ∃ V : Set (Reflected (colour r E)), V = (⋂ j, {m : Reflected (colour r E) |
      |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j}) ∩
        {m : Reflected (colour r E) | letters r E m₀.1 ⊆ letters r E m.1} := ⟨_, rfl⟩
  have hV1 : ∀ m ∈ V, ∀ j, |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j := by
    intro m hm j
    rw [hV] at hm
    exact mem_iInter.1 hm.1 j
  have hV2 : ∀ m ∈ V, letters r E m₀.1 ⊆ letters r E m.1 := by
    intro m hm
    rw [hV] at hm
    exact hm.2
  have hVo : IsOpen V := by
    rw [hV]
    refine (isOpen_iInter_of_finite fun j => ?_).inter (h.isOpen_letters m₀.1)
    by_cases hj : |m₀.1.2 j| = 1
    · have h1 : {m : Reflected (colour r E) | |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j} =
          {m : Reflected (colour r E) | 0 < m₀.1.2 j * m.1.2 j} := by
        ext m
        exact ⟨fun h2 => h2 hj, fun h2 _ => h2⟩
      rw [h1]
      exact isOpen_lt continuous_const (continuous_const.mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtypeVal)))
    · have h1 : {m : Reflected (colour r E) | |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j} = univ :=
        eq_univ_of_forall fun m h2 => absurd h2 hj
      rw [h1]
      exact isOpen_univ
  have hm₀ : m₀ ∈ V := by
    rw [hV]
    refine ⟨mem_iInter.2 fun j hj => ?_, fun _ hb => hb⟩
    refine mul_self_pos.2 fun h0 => ?_
    rw [h0, abs_zero] at hj
    exact zero_ne_one hj
  have hhalf : ∀ m ∈ V, ∀ c, S.sign c = s₀ → m ∈ halfOf S c := by
    intro m hm c hc
    show ∀ j, -1 < S.sign c j * m.1.2 j
    intro j
    rw [hc]
    by_cases hj : |m₀.1.2 j| = 1
    · rw [s1 j hj]
      linarith [hV1 m hm j hj]
    · obtain ⟨b, hb, hbj⟩ := exists_letter m₀ (lt_of_le_of_ne (Reflected.abs_le_one m₀ j) hj)
      have h1 : |m.1.2 (r b)| < 1 := (hV2 m hm hb).2
      rw [hbj] at h1
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      rcases s2 j with h4 | h4 <;> rw [h4] <;> linarith
  letI : TopologicalSpace {c : C // S.sign c = s₀} := ⊥
  haveI : DiscreteTopology {c : C // S.sign c = s₀} := ⟨rfl⟩
  let Ψ : V × {c : C // S.sign c = s₀} → proj S ⁻¹' V := fun q =>
    ⟨chart S q.2.1 ⟨q.1.1, hhalf q.1.1 q.1.2 q.2.1 q.2.2⟩, q.1.2⟩
  have hcont : Continuous Ψ := by
    refine continuous_of_forall_right fun i => ?_
    exact ((isOpenEmbedding_chart h i.1).continuous.comp (continuous_subtypeVal.codRestrict
      fun x : V => hhalf x.1 x.2 i.1 i.2)).codRestrict fun x : V => x.2
  have hopen : IsOpenMap Ψ := by
    refine isOpenMap_of_forall_right fun i => ?_
    exact ((isOpenEmbedding_chart h i.1).isOpenMap.comp (hVo.isOpenMap_subtypeVal.codRestrict
      fun x : V => hhalf x.1 x.2 i.1 i.2)).codRestrict fun x : V => x.2
  have hinj : Function.Injective Ψ := by
    rintro ⟨⟨m, hm⟩, ⟨c, hc⟩⟩ ⟨⟨m', hm'⟩, ⟨c', hc'⟩⟩ heq
    have heq' : mk S ⟨c, m, hhalf m hm c hc⟩ = mk S ⟨c', m', hhalf m' hm' c' hc'⟩ :=
      congrArg Subtype.val heq
    have h3 : m = m' := (mk_eq_iff.1 heq').1
    have h2 : S.Orbit (letters r E m.1) c c' := (mk_eq_iff.1 heq').2
    have h4 : c' = c := ChamberSystem.Orbit.eq_of_sign_eq (letters_meet m.1) (h.letters_inj m.1) h2
      fun b _ => by rw [hc, hc']
    subst h3
    subst h4
    rfl
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨u, hu⟩
    obtain ⟨⟨c, m, hm⟩, rfl⟩ := exists_mk u
    have hmV : m ∈ V := hu
    obtain ⟨d, hd, hds⟩ := ChamberSystem.exists_orbit_sign (S := S) (letters_meet m.1)
      (h.letters_inj m.1) (h.letters_finite m.1) c s₀ s2
    have hd' : S.sign d = s₀ := by
      funext j
      by_cases hj : ∃ b ∈ letters r E m.1, r b = j
      · obtain ⟨b, hb, hbj⟩ := hj
        rw [← hbj]
        exact hds b hb
      · have h1 : S.sign d j = S.sign c j := hd.sign_eq fun b hb hbj => hj ⟨b, hb, hbj⟩
        have h2 : |m.1.2 j| = 1 := by
          by_contra h2
          exact hj (exists_letter m (lt_of_le_of_ne (Reflected.abs_le_one m j) h2))
        have h3 : m.1.2 j = S.sign c j := eq_of_neg_one_lt (S.sign_eq c j) h2 (hm j)
        have h4 : |m₀.1.2 j| = 1 := by
          by_contra h4
          obtain ⟨b, hb, hbj⟩ := exists_letter m₀ (lt_of_le_of_ne (Reflected.abs_le_one m₀ j) h4)
          exact hj ⟨b, hV2 m hmV hb, hbj⟩
        have h5 : m.1.2 j = m₀.1.2 j := eq_of_neg_one_lt ((abs_eq zero_le_one).1 h4) h2
          (by linarith [hV1 m hmV j h4])
        rw [h1, s1 j h4, ← h3, h5]
    have heq : mk S ⟨d, m, hhalf m hmV d hd'⟩ = mk S ⟨c, m, hm⟩ := mk_eq_iff.2 ⟨rfl, hd.symm⟩
    exact ⟨(⟨m, hmV⟩, ⟨d, hd'⟩), Subtype.ext heq⟩
  have hΨ : IsHomeomorph Ψ := ⟨hcont, hopen, hinj, hsurj⟩
  have hev : IsEvenlyCovered (proj S) m₀ {c : C // S.sign c = s₀} := by
    refine ⟨inferInstance, V, hm₀, hVo, hVo.preimage (continuous_proj S),
      (hΨ.homeomorph Ψ).symm, fun u => ?_⟩
    have h1 : Ψ ((hΨ.homeomorph Ψ).symm u) = u := (hΨ.homeomorph Ψ).apply_symm_apply u
    exact congrArg (fun w : proj S ⁻¹' V => proj S w.1) h1
  exact hev.to_isEvenlyCovered_preimage

/-! ### The covering space is weakly contractible -/

theorem weaklyContractible_model [TopologicalSpace Z] (h : IsLift r E) (c : C) (τ : Finset B)
    (hτ : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) :
    WeaklyContractible {p : Z × (J → ℝ) | p ∈ Reflected (colour r E) ∧
      (∀ j, -1 < S.sign c j * p.2 j) ∧ ∀ b ∈ τ, b ∈ letters r E p} := by
  classical
  have hs : ∀ j, S.sign c j * S.sign c j = 1 := by
    intro j
    rcases S.sign_eq c j with h1 | h1 <;> rw [h1] <;> norm_num
  have hs' : ∀ j, |S.sign c j| = 1 := by
    intro j
    rcases S.sign_eq c j with h1 | h1 <;> rw [h1] <;> norm_num
  obtain ⟨y, y0, y1⟩ : ∃ y : J → ℝ, (∀ b ∈ τ, y (r b) = 0) ∧
      ∀ j, (¬ ∃ b ∈ τ, r b = j) → y j = S.sign c j :=
    ⟨fun j => if ∃ b ∈ τ, r b = j then 0 else S.sign c j, fun b hb => if_pos ⟨b, hb, rfl⟩,
      fun j hj => if_neg hj⟩
  have y2 : ∀ j, 0 ≤ S.sign c j * y j := by
    intro j
    by_cases hj : ∃ b ∈ τ, r b = j
    · obtain ⟨b, hb, hbj⟩ := hj
      rw [← hbj, y0 b hb, mul_zero]
    · rw [y1 j hj, hs j]
      exact zero_le_one
  have y3 : ∀ j, |y j| ≤ 1 := by
    intro j
    by_cases hj : ∃ b ∈ τ, r b = j
    · obtain ⟨b, hb, hbj⟩ := hj
      rw [← hbj, y0 b hb, abs_zero]
      exact zero_le_one
    · rw [y1 j hj]
      exact (hs' j).le
  refine (h.contractible τ hτ).of_homotopy (fun p => p.1) (fun x => (x, y))
    continuous_fst.continuousOn (fun p hp => mem_iInter₂.2 fun b hb => (hp.2.2 b hb).1)
    (continuous_id.prodMk continuous_const).continuousOn ?_
    (fun q => (q.2.1, fun j => (1 - q.1) * q.2.2 j + q.1 * y j)) (Continuous.continuousOn ?_) ?_
    (fun p _ => Prod.ext rfl (funext fun j => ?_)) (fun p _ => Prod.ext rfl (funext fun j => ?_))
  · intro x hx
    have hx' := mem_iInter₂.1 hx
    refine ⟨fun j => ?_, fun j => ?_, fun b hb => ⟨hx' b hb, ?_⟩⟩
    · by_cases hj : ∃ b ∈ τ, r b = j
      · obtain ⟨b, hb, hbj⟩ := hj
        exact Or.inl ⟨⟨b, hbj, hx' b hb⟩, y3 j⟩
      · right
        show |y j| = 1
        rw [y1 j hj]
        exact hs' j
    · show -1 < S.sign c j * y j
      linarith [y2 j]
    · show |y (r b)| < 1
      rw [y0 b hb, abs_zero]
      exact zero_lt_one
  · refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun j => ?_)
    have h1 : Continuous fun q : ℝ × Z × (J → ℝ) => 1 - q.1 := continuous_const.sub continuous_fst
    have h2 : Continuous fun q : ℝ × Z × (J → ℝ) => q.2.2 j :=
      (continuous_apply j : Continuous fun a : J → ℝ => a j).comp
        (continuous_snd.comp continuous_snd)
    have h3 : Continuous fun q : ℝ × Z × (J → ℝ) => q.1 * y j := continuous_fst.mul continuous_const
    exact (h1.mul h2).add h3
  · rintro ⟨t, x, z⟩ ⟨ht, hp1, hp2, hp3⟩
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 ht.2
    refine ⟨fun j => ?_, fun j => ?_, fun b hb => ⟨(hp3 b hb).1, ?_⟩⟩
    · by_cases hj : x ∈ colour r E j
      · left
        refine ⟨hj, ?_⟩
        show |(1 - t) * z j + t * y j| ≤ 1
        have h1 : |z j| ≤ 1 := by
          rcases hp1 j with h1 | h1
          · exact h1.2
          · exact le_of_eq h1
        obtain ⟨h2, h3⟩ := abs_le.1 h1
        obtain ⟨h4, h5⟩ := abs_le.1 (y3 j)
        refine abs_le.2 ⟨?_, ?_⟩
        · nlinarith [mul_nonneg ht1 (show (0 : ℝ) ≤ z j + 1 by linarith),
            mul_nonneg ht0 (show (0 : ℝ) ≤ y j + 1 by linarith)]
        · nlinarith [mul_nonneg ht1 (sub_nonneg.2 h3), mul_nonneg ht0 (sub_nonneg.2 h5)]
      · right
        have h1 : |z j| = 1 := (hp1 j).resolve_left fun h1 => hj h1.1
        have h2 : z j = S.sign c j := eq_of_neg_one_lt (S.sign_eq c j) h1 (hp2 j)
        have h3 : y j = S.sign c j := y1 j fun ⟨b, hb, hbj⟩ => hj ⟨b, hbj, (hp3 b hb).1⟩
        show |(1 - t) * z j + t * y j| = 1
        have h4 : (1 - t) * z j + t * y j = S.sign c j := by
          rw [h2, h3]
          ring
        rw [h4]
        exact hs' j
    · show -1 < S.sign c j * ((1 - t) * z j + t * y j)
      have h1 : -1 < S.sign c j * z j := hp2 j
      have h2 := y2 j
      have h3 : S.sign c j * ((1 - t) * z j + t * y j) =
          (1 - t) * (S.sign c j * z j) + t * (S.sign c j * y j) := by ring
      rw [h3]
      rcases ht0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_nonneg ht1 (show (0 : ℝ) ≤ S.sign c j * z j + 1 by linarith),
          mul_nonneg ht0 h2]
    · show |(1 - t) * z (r b) + t * y (r b)| < 1
      have h1 : |z (r b)| < 1 := (hp3 b hb).2
      rw [y0 b hb, mul_zero, add_zero, abs_mul, abs_of_nonneg ht1]
      nlinarith [mul_nonneg ht0 (abs_nonneg (z (r b)))]
  · show (1 - (0 : ℝ)) * p.2 j + 0 * y j = p.2 j
    ring
  · show (1 - (1 : ℝ)) * p.2 j + 1 * y j = y j
    ring

variable (S) in
/-- the points of the piece of `c` in the open collars of the lifts in `τ` -/
def collar (c : C) (τ : Finset B) : Set (Cover S) :=
  chart S c '' {m | ∀ b ∈ τ, b ∈ letters r E m.1.1}

theorem collar_empty (c : C) : collar S c ∅ = range (chart S c) := by
  have h1 : {m : halfOf S c | ∀ b ∈ (∅ : Finset B), b ∈ letters r E m.1.1} = univ :=
    eq_univ_of_forall fun m b hb => absurd hb (Finset.notMem_empty b)
  rw [collar, h1, image_univ]

theorem isOpen_collar [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C) (τ : Finset B) :
    IsOpen (collar S c τ) := by
  refine (isOpenEmbedding_chart h c).isOpenMap _ ?_
  have h1 : {m : halfOf S c | ∀ b ∈ τ, b ∈ letters r E m.1.1} =
      ⋂ b ∈ τ, {m : halfOf S c | b ∈ letters r E m.1.1} := by
    ext m
    exact ⟨fun hm => mem_iInter₂.2 hm, fun hm => mem_iInter₂.1 hm⟩
  rw [h1]
  exact isOpen_biInter_finset fun b _ => (h.isOpen_letter b).preimage continuous_subtypeVal

theorem weaklyContractible_collar [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C)
    (τ : Finset B)
    (hτ : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) : WeaklyContractible (collar S c τ) := by
  refine WeaklyContractible.image ?_ (isOpenEmbedding_chart h c).isInducing
  have he : IsInducing (fun m : halfOf S c => m.1.1) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine WeaklyContractible.of_image he ?_
  have h1 : (fun m : halfOf S c => m.1.1) '' {m | ∀ b ∈ τ, b ∈ letters r E m.1.1} =
      {p : Z × (J → ℝ) | p ∈ Reflected (colour r E) ∧ (∀ j, -1 < S.sign c j * p.2 j) ∧
        ∀ b ∈ τ, b ∈ letters r E p} := by
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m.1.2, m.2, hm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨p, h1⟩, h2⟩, h3, rfl⟩
  rw [h1]
  exact weaklyContractible_model h c τ hτ

variable (S) in
/-- the union of the pieces of finitely many elements -/
def region (T : Finset C) : Set (Cover S) := ⋃ c ∈ T, range (chart S c)

theorem isOpen_region [TopologicalSpace Z] [Finite J] (h : IsLift r E) (T : Finset C) :
    IsOpen (region S T) :=
  isOpen_biUnion fun c _ => (isOpenEmbedding_chart h c).isOpen_range

theorem region_eq_union [DecidableEq C] {T : Finset C} {g : C} (hg : g ∈ T) :
    region S T = region S (T.erase g) ∪ range (chart S g) := by
  ext u
  constructor
  · intro hu
    obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 hu
    by_cases hcg : c = g
    · right
      rwa [hcg] at hu'
    · exact Or.inl (mem_iUnion₂.2 ⟨c, Finset.mem_erase.2 ⟨hcg, hc⟩, hu'⟩)
  · rintro (hu | hu)
    · obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 hu
      exact mem_iUnion₂.2 ⟨c, Finset.mem_of_mem_erase hc, hu'⟩
    · exact mem_iUnion₂.2 ⟨g, hg, hu⟩

/-- A piece of maximal length meets the others in the collars of its descents. -/
theorem region_inter [DecidableEq C] {T : Finset C}
    (hT : ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) {g : C} (hg : g ∈ T)
    (hmax : ∀ c ∈ T, S.len c ≤ S.len g) :
    region S (T.erase g) ∩ range (chart S g) =
      ⋃ b : {b // S.len (S.act b g) < S.len g}, collar S g {b.1} := by
  ext u
  constructor
  · rintro ⟨hu, ⟨m, rfl⟩⟩
    obtain ⟨c, hc, ⟨m', hm'⟩⟩ := mem_iUnion₂.1 hu
    obtain ⟨hcg, hcT⟩ := Finset.mem_erase.1 hc
    have h1 : mk S ⟨g, m⟩ = mk S ⟨c, m'⟩ := hm'.symm
    have h2 : S.Orbit (letters r E m.1.1) g c := (mk_eq_iff.1 h1).2
    obtain ⟨b, hb, hbg⟩ := h2.exists_descent (letters_meet m.1.1) hcg (hmax c hcT)
    refine mem_iUnion.2 ⟨⟨b, hbg⟩, m, fun a ha => ?_, rfl⟩
    rw [Finset.mem_singleton.1 ha]
    exact hb
  · intro hu
    obtain ⟨⟨b, hbg⟩, m, hm, rfl⟩ := mem_iUnion.1 hu
    have hb : b ∈ letters r E m.1.1 := hm b (Finset.mem_singleton_self b)
    have ho : S.Orbit (letters r E m.1.1) g (S.act b g) := ChamberSystem.orbit_act hb g
    refine ⟨mem_iUnion₂.2 ⟨S.act b g, Finset.mem_erase.2 ⟨fun h1 => ?_, hT g hg b hbg⟩,
      ⟨m.1, half_of_orbit m.2 ho⟩, mk_eq_iff.2 ⟨rfl, ho.symm⟩⟩, mem_range_self m⟩
    rw [h1] at hbg
    exact lt_irrefl _ hbg

theorem iInter_collar [DecidableEq B] (g : C) {P : B → Prop} (t : Finset {b // P b})
    (ht : t.Nonempty) : ⋂ b ∈ t, collar S g {b.1} = collar S g (t.image Subtype.val) := by
  ext u
  constructor
  · intro hu
    obtain ⟨b₀, hb₀⟩ := ht
    obtain ⟨m, _, hmu⟩ := mem_iInter₂.1 hu b₀ hb₀
    refine ⟨m, fun b hb => ?_, hmu⟩
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨m', hm', hmu'⟩ := mem_iInter₂.1 hu b' hb'
    have h1 : m' = m := chart_injective g (hmu'.trans hmu.symm)
    rw [← h1]
    exact hm' b'.1 (Finset.mem_singleton_self _)
  · rintro ⟨m, hm, rfl⟩
    refine mem_iInter₂.2 fun b hb => ⟨m, fun a ha => ?_, rfl⟩
    rw [Finset.mem_singleton.1 ha]
    exact hm b.1 (Finset.mem_image_of_mem _ hb)

theorem weaklyContractible_region [TopologicalSpace Z] [Finite J] (h : IsLift r E) :
    ∀ n : ℕ, ∀ T : Finset C,
    T.card = n → T.Nonempty → (∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) →
      WeaklyContractible (region S T) := by
  classical
  intro n
  induction n with
  | zero => exact fun T hT hne _ => absurd (Finset.card_eq_zero.1 hT) hne.ne_empty
  | succ n ih =>
    intro T hT hne hcl
    obtain ⟨g, hg, hmax⟩ := T.exists_max_image S.len hne
    have h1 : WeaklyContractible (range (chart S g)) := by
      rw [← collar_empty]
      exact weaklyContractible_collar h g ∅ fun a ha => absurd ha (Finset.notMem_empty a)
    rw [region_eq_union hg]
    by_cases hT' : (T.erase g).Nonempty
    · have h2 : WeaklyContractible (region S (T.erase g)) := by
        refine ih (T.erase g) ?_ hT' fun d hd b hb => ?_
        · rw [Finset.card_erase_of_mem hg, hT]
          rfl
        · have hd' := Finset.mem_of_mem_erase hd
          refine Finset.mem_erase.2 ⟨fun h3 => ?_, hcl d hd' b hb⟩
          rw [h3] at hb
          exact absurd (hmax d hd') (not_le.2 hb)
      refine WeaklyContractible.union (isOpen_region h _) (isOpenEmbedding_chart h g).isOpen_range
        h2 h1 ?_
      rw [region_inter hcl hg hmax]
      have h3 : S.len g ≠ 0 := by
        intro h3
        obtain ⟨c, hc⟩ := hT'
        obtain ⟨hcg, hcT⟩ := Finset.mem_erase.1 hc
        exact hcg (S.eq_of_len_eq_zero c g (Nat.le_zero.1 ((hmax c hcT).trans h3.le)) h3)
      haveI : Nonempty {b // S.len (S.act b g) < S.len g} := by
        obtain ⟨b, hb⟩ := S.exists_descent g h3
        exact ⟨⟨b, hb⟩⟩
      refine WeaklyContractible.iUnion _ (fun b => isOpen_collar h g {b.1}) fun t ht => ?_
      rw [iInter_collar g t ht]
      refine weaklyContractible_collar h g _ fun a ha b hb hab => ?_
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 hb
      exact S.adj_of_descents a'.1 b'.1 g a'.2 b'.2 hab
    · have h2 : region S (T.erase g) = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty.1 hT']
        exact eq_empty_of_forall_notMem fun u hu => by
          obtain ⟨c, hc, _⟩ := mem_iUnion₂.1 hu
          exact absurd hc (Finset.notMem_empty c)
      rw [h2, empty_union]
      exact h1

variable (S) in
theorem weaklyContractible_univ [TopologicalSpace Z] [Finite J] [Nonempty C] (h : IsLift r E) :
    WeaklyContractible (univ : Set (Cover S)) := by
  classical
  refine WeaklyContractible.of_compact fun K _ hK => ?_
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c => range (chart S c))
    (fun c => (isOpenEmbedding_chart h c).isOpen_range) fun u _ => by
      obtain ⟨⟨c, m⟩, rfl⟩ := exists_mk u
      exact mem_iUnion.2 ⟨c, m, rfl⟩
  choose T hT hT' using ChamberSystem.exists_finite_closed (S := S)
  obtain ⟨c₀⟩ := ‹Nonempty C›
  refine ⟨region S ((insert c₀ t).biUnion T), subset_univ _, fun u hu => ?_,
    weaklyContractible_region h _ _ rfl
      ⟨c₀, Finset.mem_biUnion.2 ⟨c₀, Finset.mem_insert_self _ _, hT c₀⟩⟩ fun d hd b hb => ?_⟩
  · obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 (ht hu)
    exact mem_iUnion₂.2 ⟨c, Finset.mem_biUnion.2 ⟨c, Finset.mem_insert_of_mem hc, hT c⟩, hu'⟩
  · obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.1 hd
    exact Finset.mem_biUnion.2 ⟨c, hc, hT' c d hdc b hb⟩

end Cover

end Cover

/-! ## Maps that lift cubes -/

/-- What we use of covering maps: maps from `ℝ ^ ι` lift, and lifts of constant maps on connected sets
are constant.  Unlike covering maps these maps can be composed. -/
structure LiftsCubes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  lift : ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → Y), Continuous f → ∀ a x, q x = f a →
    ∃ g : (ι → ℝ) → X, Continuous g ∧ g a = x ∧ ∀ z, q (g z) = f z
  const : ∀ (ι : Type) [Fintype ι] (s : Set (ι → ℝ)), IsPreconnected s →
    ∀ g : (ι → ℝ) → X, Continuous g → ∀ y, (∀ z ∈ s, q (g z) = y) → ∀ z ∈ s, ∀ z' ∈ s, g z = g z'

theorem _root_.IsCoveringMap.liftsCubes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsCoveringMap q) (hs : Function.Surjective q) : LiftsCubes q where
  continuous := hq.continuous
  surjective := hs
  lift ι _ f hf a x hx := by
    obtain ⟨g, ⟨hga, hgf⟩, _⟩ := hq.existsUnique_continuousMap_lifts ⟨f, hf⟩ a x hx
    exact ⟨g, g.continuous, hga, fun z => congrFun hgf z⟩
  const ι _ s hs g hg y hy z hz z' hz' := hq.constOn_of_comp hs hg.continuousOn
    (fun a ha a' ha' => (hy a ha).trans (hy a' ha').symm) hz hz'

theorem LiftsCubes.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {q : X → Y} {q' : Y → Z} (hq' : LiftsCubes q') (hq : LiftsCubes q) :
    LiftsCubes (q' ∘ q) where
  continuous := hq'.continuous.comp hq.continuous
  surjective := hq'.surjective.comp hq.surjective
  lift ι _ f hf a x hx := by
    obtain ⟨g, hg, hga, hgf⟩ := hq'.lift ι f hf a (q x) hx
    obtain ⟨k, hk, hka, hkg⟩ := hq.lift ι g hg a x hga.symm
    exact ⟨k, hk, hka, fun z => (congrArg q' (hkg z)).trans (hgf z)⟩
  const ι _ s hs g hg y hy z hz z' hz' :=
    hq.const ι s hs g hg (q (g z)) (fun w hw =>
      hq'.const ι s hs (fun w => q (g w)) (hq.continuous.comp hg) y hy w hw z hz) z hz z' hz'

/-- The map of reflected spaces that belongs to a map `p : Z → W`. -/
def reflectedMap {Z W J : Type*} {F : J → Set W} {G : J → Set Z} (p : Z → W)
    (hG : ∀ j, p ⁻¹' F j = G j) (m : Reflected G) : Reflected F :=
  ⟨(p m.1.1, m.1.2), fun j => by
    have h := m.2 j
    rw [← hG j] at h
    exact h⟩

theorem LiftsCubes.reflected {Z W J : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {F : J → Set W} {G : J → Set Z} {p : Z → W} (hp : LiftsCubes p)
    (hG : ∀ j, p ⁻¹' F j = G j) : LiftsCubes (reflectedMap p hG) where
  continuous := ((hp.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  surjective m := by
    obtain ⟨x, hx⟩ := hp.surjective m.1.1
    refine ⟨⟨(x, m.1.2), fun j => ?_⟩, Subtype.ext (Prod.ext hx rfl)⟩
    rw [← hG j]
    show (p x ∈ F j ∧ |m.1.2 j| ≤ 1) ∨ |m.1.2 j| = 1
    rw [hx]
    exact m.2 j
  lift ι _ f hf a x hx := by
    obtain ⟨g, hg, hga, hgf⟩ := hp.lift ι (fun z => (f z).1.1)
      (continuous_fst.comp (continuous_subtypeVal.comp hf)) a x.1.1
      (congrArg (fun m : Reflected F => m.1.1) hx)
    refine ⟨fun z => ⟨(g z, (f z).1.2), fun j => ?_⟩,
      (hg.prodMk (continuous_snd.comp (continuous_subtypeVal.comp hf))).subtype_mk _,
      Subtype.ext (Prod.ext hga (congrArg (fun m : Reflected F => m.1.2) hx).symm),
      fun z => Subtype.ext (Prod.ext (hgf z) rfl)⟩
    rw [← hG j]
    show (p (g z) ∈ F j ∧ |(f z).1.2 j| ≤ 1) ∨ |(f z).1.2 j| = 1
    rw [hgf z]
    exact (f z).2 j
  const ι _ s hs g hg y hy z hz z' hz' := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact hp.const ι s hs (fun z => (g z).1.1)
        (continuous_fst.comp (continuous_subtypeVal.comp hg)) y.1.1
        (fun w hw => congrArg (fun m : Reflected F => m.1.1) (hy w hw)) z hz z' hz'
    · exact congrArg (fun m : Reflected F => m.1.2) ((hy z hz).trans (hy z' hz').symm)

/-! ## Homotopy groups -/

/-- Two maps that agree on the equator give a map on the sphere. -/
theorem continuousOn_ite_sphere {ι X : Type*} [Fintype ι] [TopologicalSpace X] (i : ι)
    {F G : (ι → ℝ) → X} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ u ∈ sphere (0 : ι → ℝ) 1, u i = 0 → F u = G u) :
    ContinuousOn (fun u => if 0 ≤ u i then F u else G u) (sphere 0 1) := by
  have h1 : ContinuousOn (fun u => if 0 ≤ u i then F u else G u)
      (sphere 0 1 ∩ {u : ι → ℝ | 0 ≤ u i}) := hF.continuousOn.congr fun u hu => if_pos hu.2
  have h2 : ContinuousOn (fun u => if 0 ≤ u i then F u else G u)
      (sphere 0 1 ∩ {u : ι → ℝ | u i ≤ 0}) := by
    refine hG.continuousOn.congr fun u hu => ?_
    by_cases h0 : 0 ≤ u i
    · exact (if_pos h0).trans (h u hu.1 (le_antisymm hu.2 h0))
    · exact if_neg h0
  refine (h1.union_of_isClosed h2 (isClosed_sphere.inter (isClosed_le continuous_const
    (continuous_apply i))) (isClosed_sphere.inter (isClosed_le (continuous_apply i)
      continuous_const))).mono fun u hu => ?_
  rcases le_total 0 (u i) with h0 | h0
  · exact Or.inl ⟨hu, h0⟩
  · exact Or.inr ⟨hu, h0⟩

theorem WeaklyContractible.isPathConnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : WeaklyContractible s) : IsPathConnected s := by
  obtain ⟨x, hx⟩ := hs.1
  refine ⟨x, hx, fun {y} hy => ?_⟩
  have h1 : ContinuousOn (fun u : Unit → ℝ => if 0 ≤ u () then x else y) (sphere 0 1) := by
    refine continuousOn_ite_sphere () continuous_const continuous_const fun u hu h0 => ?_
    have h2 : u = 0 := funext fun _ => h0
    have h3 := mem_sphere_zero_iff_norm.1 hu
    rw [h2, norm_zero] at h3
    exact absurd h3 zero_ne_one
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 Unit _ h1 fun u _ => by
    show (if 0 ≤ u () then x else y) ∈ s
    split_ifs
    · exact hx
    · exact hy
  have hu : Continuous fun t : I => fun _ : Unit => 1 - 2 * (t : ℝ) :=
    continuous_pi fun _ => continuous_const.sub (continuous_const.mul continuous_subtypeVal)
  have hub : ∀ t : I, (fun _ : Unit => 1 - 2 * (t : ℝ)) ∈ closedBall (0 : Unit → ℝ) 1 := by
    intro t
    refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun _ => abs_le.2 ?_)
    show -1 ≤ 1 - 2 * (t : ℝ) ∧ 1 - 2 * (t : ℝ) ≤ 1
    constructor <;> linarith [t.2.1, t.2.2]
  have hus : ∀ t : I, |1 - 2 * (t : ℝ)| = 1 →
      (fun _ : Unit => 1 - 2 * (t : ℝ)) ∈ sphere (0 : Unit → ℝ) 1 := fun t ht =>
    mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hub t))
      ((le_norm_iff_abs zero_lt_one).2 ⟨(), ht.ge⟩))
  refine ⟨⟨⟨fun t : I => g fun _ => 1 - 2 * (t : ℝ), hg.comp_continuous hu hub⟩, ?_, ?_⟩,
    fun t => hgs (hub t)⟩
  · refine (hgf (hus 0 ?_)).trans (if_pos ?_)
    · show |1 - 2 * (0 : ℝ)| = 1
      norm_num
    · show (0 : ℝ) ≤ 1 - 2 * 0
      norm_num
  · refine (hgf (hus 1 ?_)).trans (if_neg ?_)
    · show |1 - 2 * (1 : ℝ)| = 1
      norm_num
    · show ¬ (0 : ℝ) ≤ 1 - 2 * 1
      norm_num

/-- If a weakly contractible space covers `Y`, then the higher homotopy groups of `Y` vanish. -/
theorem LiftsCubes.subsingleton_homotopyGroup {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : LiftsCubes q) (hX : WeaklyContractible (univ : Set X))
    {k : ℕ} (hk : 2 ≤ k) (y : Y) : Subsingleton (HomotopyGroup.Pi k Y y) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- the ball is mapped to the cube
  obtain ⟨c, hc, hcb, hcs⟩ : ∃ c : (Fin k → ℝ) → (Fin k → I), Continuous c ∧
      (∀ z, ‖z‖ = 1 → c z ∈ Cube.boundary (Fin k)) ∧
        ∀ t : Fin k → I, c (fun i => 2 * (t i : ℝ) - 1) = t := by
    refine ⟨fun z i => projIcc 0 1 zero_le_one ((z i + 1) / 2), continuous_pi fun i =>
      continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const 2),
      fun z hz => ?_, fun t => funext fun i => ?_⟩
    · obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hz.ge
      refine ⟨i, ?_⟩
      rcases le_abs.1 hi with h | h
      · exact Or.inr (projIcc_of_right_le zero_le_one (by linarith))
      · exact Or.inl (projIcc_of_le_left zero_le_one (by linarith))
    · have h : (2 * (t i : ℝ) - 1 + 1) / 2 = (t i : ℝ) := by ring
      show projIcc 0 1 zero_le_one ((2 * (t i : ℝ) - 1 + 1) / 2) = t i
      rw [h]
      exact projIcc_val zero_le_one (t i)
  obtain ⟨x₀, hx₀⟩ := hq.surjective y
  have hone : (fun _ => 1 : Fin k → ℝ) ∈ sphere (0 : Fin k → ℝ) 1 := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [pi_norm_const, norm_one]
  have hpre : IsPreconnected (sphere (0 : Fin k → ℝ) 1) := by
    refine isPreconnected_sphere ?_ 0 1
    rw [rank_fin_fun]
    have hk' : 1 < k := by omega
    exact_mod_cast hk'
  -- the lift of a loop is constant on the sphere
  have hlift : ∀ f : GenLoop (Fin k) Y y, ∃ g : (Fin k → ℝ) → X, Continuous g ∧
      (∀ z, q (g z) = f.1 (c z)) ∧ ∀ z ∈ sphere (0 : Fin k → ℝ) 1, g z = x₀ := by
    intro f
    have h1 : ∀ z ∈ sphere (0 : Fin k → ℝ) 1, f.1 (c z) = y :=
      fun z hz => f.2 (c z) (hcb z (mem_sphere_zero_iff_norm.1 hz))
    obtain ⟨g, hg, hg1, hgf⟩ := hq.lift (Fin k) (fun z => f.1 (c z)) (f.1.continuous.comp hc)
      (fun _ => 1) x₀ (hx₀.trans (h1 _ hone).symm)
    exact ⟨g, hg, hgf, fun z hz => (hq.const (Fin k) _ hpre g hg y
      (fun w hw => (hgf w).trans (h1 w hw)) z hz _ hone).trans hg1⟩
  have key : ∀ f g : GenLoop (Fin k) Y y, GenLoop.Homotopic f g := by
    intro f g
    obtain ⟨F, hF, hFf, hF0⟩ := hlift f
    obtain ⟨G, hG, hGg, hG0⟩ := hlift g
    have htail : Continuous fun (u : Option (Fin k) → ℝ) (i : Fin k) => u (some i) :=
      continuous_pi fun i => continuous_apply (some i)
    have hcont : ContinuousOn (fun u : Option (Fin k) → ℝ =>
        if 0 ≤ u none then F fun i => u (some i) else G fun i => u (some i)) (sphere 0 1) := by
      refine continuousOn_ite_sphere none (hF.comp htail) (hG.comp htail) fun u hu h0 => ?_
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      have h1 : (fun i => u (some i)) ∈ sphere (0 : Fin k → ℝ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
        · exact (norm_le_iff_abs zero_le_one).2 fun i =>
            (norm_le_iff_abs zero_le_one).1 hu1.le (some i)
        · obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hu1.ge
          refine (le_norm_iff_abs zero_lt_one).2 ?_
          cases i with
          | none =>
            rw [h0, abs_zero] at hi
            exact absurd hi (not_le.2 zero_lt_one)
          | some i => exact ⟨i, hi⟩
      exact (hF0 _ h1).trans (hG0 _ h1).symm
    obtain ⟨K, hK, _, hKs⟩ := hX.2 (Option (Fin k)) _ hcont fun _ _ => mem_univ _
    let u : I × (Fin k → I) → Option (Fin k) → ℝ :=
      fun p i => i.elim (1 - 2 * (p.1 : ℝ)) fun i => 2 * (p.2 i : ℝ) - 1
    have hu : Continuous u := by
      refine continuous_pi fun i => ?_
      cases i with
      | none =>
        exact continuous_const.sub
          (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))
      | some i =>
        exact (continuous_const.mul (continuous_subtypeVal.comp
          ((continuous_apply i).comp continuous_snd))).sub continuous_const
    have hub : ∀ p, u p ∈ closedBall (0 : Option (Fin k) → ℝ) 1 := by
      intro p
      refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun i => abs_le.2 ?_)
      cases i with
      | none =>
        show -1 ≤ 1 - 2 * (p.1 : ℝ) ∧ 1 - 2 * (p.1 : ℝ) ≤ 1
        constructor <;> linarith [p.1.2.1, p.1.2.2]
      | some i =>
        show -1 ≤ 2 * (p.2 i : ℝ) - 1 ∧ 2 * (p.2 i : ℝ) - 1 ≤ 1
        constructor <;> linarith [(p.2 i).2.1, (p.2 i).2.2]
    have hus : ∀ p i, |u p i| = 1 → u p ∈ sphere (0 : Option (Fin k) → ℝ) 1 := fun p i hi =>
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hub p))
        ((le_norm_iff_abs zero_lt_one).2 ⟨i, hi.ge⟩))
    have hval : ∀ p, u p ∈ sphere (0 : Option (Fin k) → ℝ) 1 → K (u p) =
        if 0 ≤ 1 - 2 * (p.1 : ℝ) then F fun i => 2 * (p.2 i : ℝ) - 1
          else G fun i => 2 * (p.2 i : ℝ) - 1 := fun p hp => hKs hp
    refine ⟨{ toFun := fun p => q (K (u p))
              continuous_toFun := hq.continuous.comp (hK.comp_continuous hu hub)
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun t s hs => ?_ }⟩
    · have h1 : |u (0, t) none| = 1 := by
        show |1 - 2 * (0 : ℝ)| = 1
        norm_num
      have h2 : (0 : ℝ) ≤ 1 - 2 * (0 : ℝ) := by norm_num
      have h3 : K (u (0, t)) = F fun i => 2 * (t i : ℝ) - 1 :=
        (hval (0, t) (hus _ none h1)).trans (if_pos h2)
      exact (congrArg q h3).trans ((hFf _).trans (congrArg f.1 (hcs t)))
    · have h1 : |u (1, t) none| = 1 := by
        show |1 - 2 * (1 : ℝ)| = 1
        norm_num
      have h2 : ¬ (0 : ℝ) ≤ 1 - 2 * (1 : ℝ) := by norm_num
      have h3 : K (u (1, t)) = G fun i => 2 * (t i : ℝ) - 1 :=
        (hval (1, t) (hus _ none h1)).trans (if_neg h2)
      exact (congrArg q h3).trans ((hGg _).trans (congrArg g.1 (hcs t)))
    · obtain ⟨i, hi⟩ := hs
      have h1 : |2 * (s i : ℝ) - 1| = 1 := by
        rcases hi with hi | hi
        · have h2 : (s i : ℝ) = 0 := congrArg Subtype.val hi
          rw [h2]
          norm_num
        · have h2 : (s i : ℝ) = 1 := congrArg Subtype.val hi
          rw [h2]
          norm_num
      have h2 : (fun i => 2 * (s i : ℝ) - 1) ∈ sphere (0 : Fin k → ℝ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
        · refine (norm_le_iff_abs zero_le_one).2 fun j => abs_le.2 ?_
          show -1 ≤ 2 * (s j : ℝ) - 1 ∧ 2 * (s j : ℝ) - 1 ≤ 1
          constructor <;> linarith [(s j).2.1, (s j).2.2]
        · exact (le_norm_iff_abs zero_lt_one).2 ⟨i, h1.ge⟩
      have h3 : K (u (t, s)) = x₀ := by
        refine (hval (t, s) (hus _ (some i) h1)).trans ?_
        split_ifs
        · exact hF0 _ h2
        · exact hG0 _ h2
      exact (congrArg q h3).trans (hx₀.trans (f.2 s ⟨i, hi⟩).symm)
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (key f g)

/-! ## The theorem -/

section Main

universe uW uZ uJ uB

variable {W : Type uW} {Z : Type uZ} {J : Type uJ} {B : Type uB} [TopologicalSpace W]
  [TopologicalSpace Z] [Finite J] {F : J → Set W} {p : Z → W} {r : B → J} {E : B → Set Z}

/-- The reflected space is covered by a weakly contractible space, in the sense of `LiftsCubes`. -/
theorem exists_liftsCubes_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E) :
    ∃ (X : Type (max uZ uJ uB)) (_ : TopologicalSpace X) (q : X → Reflected F),
      LiftsCubes q ∧ WeaklyContractible (univ : Set X) := by
  obtain ⟨S⟩ := exists_chamberSystem r (Meet E) meet_irrefl meet_symm
  haveI : Nonempty {P : Pile B J // Pile.Reach r (Meet E) P} := ⟨⟨_, Pile.Reach.nil⟩⟩
  exact ⟨Cover S, inferInstance, reflectedMap p hE ∘ Cover.proj S,
    ((hp.liftsCubes hps).reflected hE).comp
      ((Cover.isCoveringMap_proj h).liftsCubes (Cover.proj_surjective hr)),
    Cover.weaklyContractible_univ S h⟩

/-- **Davis' reflection theorem.**  The homotopy groups of the reflected space in degrees at least two
vanish if the lifts of the mirrors to a covering space have weakly contractible intersections. -/
theorem subsingleton_homotopyGroup_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E)
    {k : ℕ} (hk : 2 ≤ k) (m : Reflected F) :
    Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  obtain ⟨X, _, q, hq, hX⟩ := exists_liftsCubes_reflected hp hps hr hE h
  exact hq.subsingleton_homotopyGroup hX hk m

theorem pathConnectedSpace_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E) :
    PathConnectedSpace (Reflected F) := by
  obtain ⟨X, _, q, hq, hX⟩ := exists_liftsCubes_reflected hp hps hr hE h
  rw [pathConnectedSpace_iff_univ, ← hq.surjective.range_eq, ← image_univ]
  exact hX.isPathConnected.image hq.continuous

end Main

end AsphericalHopfQuestion.Aspherical

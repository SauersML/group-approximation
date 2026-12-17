import Mathlib
import GroupApproximation.Aspherical.Reflection

/-!
# The reflected space is a manifold

Suppose that at each point `x` of `W` the mirrors look like the walls of a corner: a neighbourhood of
`x` is homeomorphic to an open part of `[0, ∞) ^ s × O`, where `s` is the set of mirrors that meet it,
and the mirror `r` is given by the equation `a r = 0` (`CornerChart`).  Then the reflected space is
locally homeomorphic to `ℝ ^ s × O` (`CornerChart.exists_chart`).  In the direction of a mirror the
chart sends `(a, y)` with `a ≥ 0`, `|y| ≤ 1`, and `a = 0` or `|y| = 1`, to the number `y * (1 + a)`.

So if all `ℝ ^ s × O` have charts in `H`, then the reflected space is a manifold modelled on `H`
(`nonempty_chartedSpace_reflected`).  It is compact if `W` is compact and the mirrors are closed.
-/

namespace GroupApproximation.Aspherical

open Set Topology

/-! ## The line, folded at `1` and `-1` -/

/-- the distance from `t` to `[-1, 1]` -/
noncomputable def excess (t : ℝ) : ℝ := max (|t| - 1) 0

/-- the point of `[-1, 1]` that is nearest to `t` -/
noncomputable def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem excess_nonneg (t : ℝ) : 0 ≤ excess t := le_max_right _ _

theorem continuous_excess : Continuous excess :=
  (continuous_abs.sub continuous_const).max continuous_const

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp_cases (t : ℝ) : (-1 ≤ t ∧ t ≤ 1 ∧ excess t = 0 ∧ clamp t = t) ∨
    (1 < t ∧ excess t = t - 1 ∧ clamp t = 1) ∨ (t < -1 ∧ excess t = -t - 1 ∧ clamp t = -1) := by
  unfold excess clamp
  by_cases h : |t| ≤ 1
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    exact Or.inl ⟨h1, h2, max_eq_right (by linarith), by rw [min_eq_right h2, max_eq_right h1]⟩
  · rcases lt_abs.1 (not_le.1 h) with h1 | h1
    · refine Or.inr (Or.inl ⟨h1, ?_, ?_⟩)
      · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_left h1.le, max_eq_right (by norm_num)]
    · refine Or.inr (Or.inr ⟨by linarith, ?_, ?_⟩)
      · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem clamp_mul (t : ℝ) : clamp t * (1 + excess t) = t := by
  rcases clamp_cases t with ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2] <;> ring

theorem abs_clamp_le (t : ℝ) : |clamp t| ≤ 1 := by
  rcases clamp_cases t with ⟨h3, h4, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> rw [h2]
  · exact abs_le.2 ⟨h3, h4⟩
  · exact abs_one.le
  · rw [abs_neg, abs_one]

theorem excess_eq_zero_or (t : ℝ) : excess t = 0 ∨ |clamp t| = 1 := by
  rcases clamp_cases t with ⟨_, _, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
  · exact Or.inl h1
  · right
    rw [h2, abs_one]
  · right
    rw [h2, abs_neg, abs_one]

theorem excess_mul {y a : ℝ} (ha : 0 ≤ a) (hy : |y| ≤ 1) (h : a = 0 ∨ |y| = 1) :
    excess (y * (1 + a)) = a ∧ clamp (y * (1 + a)) = y := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    rw [h, add_zero, mul_one]
    rcases clamp_cases y with ⟨_, _, h3, h4⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
    · exact ⟨h3, h4⟩
    · exact absurd h2 (not_le.2 h3)
    · exact absurd h1 (not_le.2 h3)
  · rcases (abs_eq zero_le_one).1 h with h | h
    · have ht : y * (1 + a) = 1 + a := by rw [h, one_mul]
      rw [ht, h]
      rcases clamp_cases (1 + a) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ <;>
        rw [h3, h4] <;> constructor <;> linarith
    · have ht : y * (1 + a) = -1 - a := by
        rw [h]
        ring
      rw [ht, h]
      rcases clamp_cases (-1 - a) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ <;>
        rw [h3, h4] <;> constructor <;> linarith

/-! ## Corners -/

/-- A homeomorphism from an open part of `W` to an open part of `[0, ∞) ^ s × O`, such that the mirror
`r` in `s` is given by the equation `a r = 0` and no other mirror meets this part of `W`. -/
structure CornerChart {W J : Type*} [TopologicalSpace W] (F : J → Set W) (s : Set J) (O : Type*)
    [TopologicalSpace O] extends PartialHomeomorph W ((s → ℝ) × O) where
  open_source : IsOpen source
  /-- an open set of `ℝ ^ s × O` whose part in `[0, ∞) ^ s × O` is the target -/
  domain : Set ((s → ℝ) × O)
  open_domain : IsOpen domain
  target_eq : target = domain ∩ {p | ∀ r, 0 ≤ p.1 r}
  mem_iff : ∀ u ∈ source, ∀ r : s, u ∈ F r ↔ (toFun u).1 r = 0
  notMem : ∀ u ∈ source, ∀ j, j ∉ s → u ∉ F j

namespace CornerChart

variable {W J O : Type*} [TopologicalSpace W] [TopologicalSpace O] {F : J → Set W} {s : Set J}
  (c : CornerChart F s O)

/-- the image of the chart of the reflected space -/
def bigDomain : Set ((s → ℝ) × O) := {p | ((fun r => excess (p.1 r), p.2) : (s → ℝ) × O) ∈ c.domain}

theorem mem_target {p : (s → ℝ) × O} (hp : p ∈ c.bigDomain) :
    ((fun r => excess (p.1 r), p.2) : (s → ℝ) × O) ∈ c.target := by
  rw [c.target_eq]
  exact ⟨hp, fun r => excess_nonneg _⟩

/-- the chart of the reflected space -/
def up (m : Reflected F) : (s → ℝ) × O :=
  (fun r => m.1.2 r * (1 + (c.toFun m.1.1).1 r), (c.toFun m.1.1).2)

open Classical in
/-- its inverse; `y₀` gives the signs for the mirrors that are not near -/
noncomputable def down (y₀ : J → ℝ) (p : (s → ℝ) × O) : W × (J → ℝ) :=
  (c.invFun (fun r => excess (p.1 r), p.2), fun j => if h : j ∈ s then clamp (p.1 ⟨j, h⟩) else y₀ j)

theorem down_of_mem (y₀ : J → ℝ) (p : (s → ℝ) × O) {j : J} (hj : j ∈ s) :
    (c.down y₀ p).2 j = clamp (p.1 ⟨j, hj⟩) := dif_pos hj

theorem down_of_notMem (y₀ : J → ℝ) (p : (s → ℝ) × O) {j : J} (hj : j ∉ s) :
    (c.down y₀ p).2 j = y₀ j := dif_neg hj

theorem down_mem {y₀ : J → ℝ} (hy₀ : ∀ j, j ∉ s → |y₀ j| = 1) {p : (s → ℝ) × O}
    (hp : p ∈ c.bigDomain) : c.down y₀ p ∈ Reflected F := by
  have h1 := c.mem_target hp
  show ∀ j, ((c.down y₀ p).1 ∈ F j ∧ |(c.down y₀ p).2 j| ≤ 1) ∨ |(c.down y₀ p).2 j| = 1
  intro j
  by_cases hj : j ∈ s
  · rw [c.down_of_mem y₀ p hj]
    rcases excess_eq_zero_or (p.1 ⟨j, hj⟩) with h2 | h2
    · refine Or.inl ⟨(c.mem_iff _ (c.map_target' h1) ⟨j, hj⟩).2 ?_, abs_clamp_le _⟩
      exact (congrFun (congrArg Prod.fst (c.right_inv' h1)) ⟨j, hj⟩).trans h2
    · exact Or.inr h2
  · right
    rw [c.down_of_notMem y₀ p hj]
    exact hy₀ j hj

theorem abs_eq_one (m : Reflected F) (hm : m.1.1 ∈ c.source) {j : J} (hj : j ∉ s) :
    |m.1.2 j| = 1 := (m.2 j).resolve_left fun h => c.notMem _ hm j hj h.1

theorem excess_up (m : Reflected F) (hm : m.1.1 ∈ c.source) (r : s) :
    excess ((c.up m).1 r) = (c.toFun m.1.1).1 r ∧ clamp ((c.up m).1 r) = m.1.2 r := by
  have h1 : c.toFun m.1.1 ∈ c.target := c.map_source' hm
  rw [c.target_eq] at h1
  refine excess_mul (h1.2 r) (Reflected.abs_le_one m r) ?_
  rcases m.2 r with h | h
  · exact Or.inl ((c.mem_iff _ hm r).1 h.1)
  · exact Or.inr h

theorem up_mem (m : Reflected F) (hm : m.1.1 ∈ c.source) : c.up m ∈ c.bigDomain := by
  have h1 : c.toFun m.1.1 ∈ c.target := c.map_source' hm
  rw [c.target_eq] at h1
  have h2 : ((fun r => excess ((c.up m).1 r), (c.up m).2) : (s → ℝ) × O) = c.toFun m.1.1 :=
    Prod.ext (funext fun r => (c.excess_up m hm r).1) rfl
  show ((fun r => excess ((c.up m).1 r), (c.up m).2) : (s → ℝ) × O) ∈ c.domain
  rw [h2]
  exact h1.1

theorem down_up {y₀ : J → ℝ} (hy₀ : ∀ j, j ∉ s → |y₀ j| = 1) (m : Reflected F)
    (hm : m.1.1 ∈ c.source) (h : ∀ j, j ∉ s → 0 < y₀ j * m.1.2 j) : c.down y₀ (c.up m) = m.1 := by
  have h2 : ((fun r => excess ((c.up m).1 r), (c.up m).2) : (s → ℝ) × O) = c.toFun m.1.1 :=
    Prod.ext (funext fun r => (c.excess_up m hm r).1) rfl
  refine Prod.ext ((congrArg c.invFun h2).trans (c.left_inv' hm)) (funext fun j => ?_)
  by_cases hj : j ∈ s
  · rw [c.down_of_mem y₀ _ hj]
    exact (c.excess_up m hm ⟨j, hj⟩).2
  · rw [c.down_of_notMem y₀ _ hj]
    exact (eq_of_neg_one_lt ((abs_eq zero_le_one).1 (hy₀ j hj)) (c.abs_eq_one m hm hj)
      (by linarith [h j hj])).symm

theorem up_down {y₀ : J → ℝ} {p : (s → ℝ) × O} (hp : p ∈ c.bigDomain) (m : Reflected F)
    (hm : m.1 = c.down y₀ p) : c.up m = p := by
  have h1 : c.toFun m.1.1 = (fun r => excess (p.1 r), p.2) := by
    rw [hm]
    exact c.right_inv' (c.mem_target hp)
  have h4 := congrArg Prod.snd h1
  refine Prod.ext (funext fun r => ?_) h4
  have h2 : m.1.2 r = clamp (p.1 r) := by
    rw [hm]
    exact c.down_of_mem y₀ p r.2
  have h3 : (c.toFun m.1.1).1 r = excess (p.1 r) := congrFun (congrArg Prod.fst h1) r
  show m.1.2 r * (1 + (c.toFun m.1.1).1 r) = p.1 r
  rw [h2, h3]
  exact clamp_mul _

theorem continuous_fold :
    Continuous fun p : (s → ℝ) × O => ((fun r => excess (p.1 r), p.2) : (s → ℝ) × O) :=
  have h1 : Continuous fun p : (s → ℝ) × O => fun r => excess (p.1 r) :=
    continuous_pi fun r => continuous_excess.comp
      ((continuous_apply r : Continuous fun a : s → ℝ => a r).comp continuous_fst)
  h1.prodMk continuous_snd

theorem continuousOn_down (y₀ : J → ℝ) : ContinuousOn (c.down y₀) c.bigDomain := by
  have h1 : ContinuousOn (fun p => (c.down y₀ p).1) c.bigDomain :=
    c.continuousOn_invFun.comp continuous_fold.continuousOn fun p hp => c.mem_target hp
  have h2 : ContinuousOn (fun p => (c.down y₀ p).2) c.bigDomain := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : j ∈ s
    · have h3 : Continuous fun p : (s → ℝ) × O => clamp (p.1 ⟨j, hj⟩) := continuous_clamp.comp
        ((continuous_apply _ : Continuous fun a : s → ℝ => a ⟨j, hj⟩).comp continuous_fst)
      exact h3.continuousOn.congr fun p _ => c.down_of_mem y₀ p hj
    · have h3 : Continuous fun _ : (s → ℝ) × O => y₀ j := continuous_const
      exact h3.continuousOn.congr fun p _ => c.down_of_notMem y₀ p hj
  exact h1.prodMk h2

/-- **The reflected space has a chart in `ℝ ^ s × O` at each point over a corner.** -/
theorem exists_chart [Finite J] (m₀ : Reflected F) (h₀ : m₀.1.1 ∈ c.source) :
    ∃ e : OpenPartialHomeomorph (Reflected F) ((s → ℝ) × O), m₀ ∈ e.source := by
  classical
  have hy₀ : ∀ j, j ∉ s → |m₀.1.2 j| = 1 := fun j hj => c.abs_eq_one m₀ h₀ hj
  have hpos : ∀ j, j ∉ s → 0 < m₀.1.2 j * m₀.1.2 j := fun j hj => mul_self_pos.2 fun h => by
    have h1 := hy₀ j hj
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  obtain ⟨g, hg⟩ : ∃ g : (s → ℝ) × O → Reflected F, ∀ p ∈ c.bigDomain,
      (g p).1 = c.down m₀.1.2 p := by
    refine ⟨fun p => if h : p ∈ c.bigDomain then ⟨_, c.down_mem hy₀ h⟩ else m₀, fun p hp => ?_⟩
    have h1 : (if h : p ∈ c.bigDomain then (⟨c.down m₀.1.2 p, c.down_mem hy₀ h⟩ : Reflected F)
        else m₀) = ⟨c.down m₀.1.2 p, c.down_mem hy₀ hp⟩ := dif_pos hp
    have h2 := congrArg Subtype.val h1
    exact h2
  have hfst : Continuous fun m : Reflected F => m.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : ∀ j, Continuous fun m : Reflected F => m.1.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨{ toFun := c.up
            invFun := g
            source := {m | m.1.1 ∈ c.source ∧ ∀ j, j ∉ s → 0 < m₀.1.2 j * m.1.2 j}
            target := c.bigDomain
            map_source' := fun m hm => c.up_mem m hm.1
            map_target' := fun p hp => ?_
            left_inv' := fun m hm => Subtype.ext
              ((hg _ (c.up_mem m hm.1)).trans (c.down_up hy₀ m hm.1 hm.2))
            right_inv' := fun p hp => c.up_down hp (g p) (hg p hp)
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_
            open_source := ?_
            open_target := c.open_domain.preimage continuous_fold }, h₀, hpos⟩
  · show (g p).1.1 ∈ c.source ∧ ∀ j, j ∉ s → 0 < m₀.1.2 j * (g p).1.2 j
    rw [hg p hp]
    refine ⟨c.map_target' (c.mem_target hp), fun j hj => ?_⟩
    rw [c.down_of_notMem _ p hj]
    exact hpos j hj
  · have h1 : ContinuousOn (fun m : Reflected F => c.toFun m.1.1)
        {m | m.1.1 ∈ c.source ∧ ∀ j, j ∉ s → 0 < m₀.1.2 j * m.1.2 j} :=
      c.continuousOn_toFun.comp hfst.continuousOn fun m hm => hm.1
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun r => ?_) (continuous_snd.comp_continuousOn h1)
    have h2 : ContinuousOn (fun m : Reflected F => (c.toFun m.1.1).1 r)
        {m | m.1.1 ∈ c.source ∧ ∀ j, j ∉ s → 0 < m₀.1.2 j * m.1.2 j} :=
      (continuous_apply r : Continuous fun a : s → ℝ => a r).comp_continuousOn
        (continuous_fst.comp_continuousOn h1)
    exact (hsnd r).continuousOn.mul (continuousOn_const.add h2)
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (c.continuousOn_down m₀.1.2).congr fun p hp => hg p hp
  · have h1 : {m : Reflected F | m.1.1 ∈ c.source ∧ ∀ j, j ∉ s → 0 < m₀.1.2 j * m.1.2 j} =
        {m : Reflected F | m.1.1 ∈ c.source} ∩
          ⋂ j, {m : Reflected F | j ∉ s → 0 < m₀.1.2 j * m.1.2 j} := by
      ext m
      exact ⟨fun hm => ⟨hm.1, mem_iInter.2 hm.2⟩, fun hm => ⟨hm.1, mem_iInter.1 hm.2⟩⟩
    rw [h1]
    refine (c.open_source.preimage hfst).inter (isOpen_iInter_of_finite fun j => ?_)
    by_cases hj : j ∈ s
    · have h2 : {m : Reflected F | j ∉ s → 0 < m₀.1.2 j * m.1.2 j} = univ :=
        eq_univ_of_forall fun m h3 => absurd hj h3
      rw [h2]
      exact isOpen_univ
    · have h2 : {m : Reflected F | j ∉ s → 0 < m₀.1.2 j * m.1.2 j} =
          {m : Reflected F | 0 < m₀.1.2 j * m.1.2 j} := by
        ext m
        exact ⟨fun h3 => h3 hj, fun h3 _ => h3⟩
      rw [h2]
      exact isOpen_lt continuous_const (continuous_const.mul (hsnd j))

end CornerChart

/-! ## The reflected space -/

/-- A space with a chart at every point is a charted space. -/
theorem nonempty_chartedSpace {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) : Nonempty (ChartedSpace H X) := by
  choose e he using h
  exact ⟨{ atlas := range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := fun x => mem_range_self x }⟩

section Manifold

variable {W J : Type*} [TopologicalSpace W] {F : J → Set W}

/-- **The reflected space is a manifold** if the mirrors look like the walls of corners. -/
theorem nonempty_chartedSpace_reflected [Finite J] {H : Type*} [TopologicalSpace H]
    (h : ∀ x : W, ∃ (s : Set J) (O : Type) (_ : TopologicalSpace O) (c : CornerChart F s O),
      x ∈ c.source ∧ ∀ z : (s → ℝ) × O, ∃ e : OpenPartialHomeomorph ((s → ℝ) × O) H, z ∈ e.source) :
    Nonempty (ChartedSpace H (Reflected F)) := by
  refine nonempty_chartedSpace fun m => ?_
  obtain ⟨s, O, _, c, hc, hO⟩ := h m.1.1
  obtain ⟨e, he⟩ := c.exists_chart m hc
  obtain ⟨e', he'⟩ := hO (e m)
  refine ⟨e.trans e', ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨he, he'⟩

theorem isClosed_reflected (hF : ∀ j, IsClosed (F j)) : IsClosed (Reflected F) := by
  have h1 : Reflected F = ⋂ j, (({m : W × (J → ℝ) | m.1 ∈ F j} ∩ {m : W × (J → ℝ) | |m.2 j| ≤ 1}) ∪
      {m : W × (J → ℝ) | |m.2 j| = 1}) := by
    ext m
    exact ⟨fun hm => mem_iInter.2 fun j => hm j, fun hm j => mem_iInter.1 hm j⟩
  rw [h1]
  refine isClosed_iInter fun j => ?_
  have h2 : Continuous fun m : W × (J → ℝ) => |m.2 j| :=
    ((continuous_apply j : Continuous fun a : J → ℝ => a j).comp continuous_snd).abs
  exact (((hF j).preimage continuous_fst).inter (isClosed_le h2 continuous_const)).union
    (isClosed_eq h2 continuous_const)

theorem compactSpace_reflected [CompactSpace W] (hF : ∀ j, IsClosed (F j)) :
    CompactSpace (Reflected F) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine (isCompact_univ.prod (isCompact_univ_pi fun _ : J => isCompact_Icc (a := (-1 : ℝ))
    (b := 1))).of_isClosed_subset (isClosed_reflected hF) fun m hm => ⟨mem_univ _, fun j _ => ?_⟩
  exact abs_le.1 (Reflected.abs_le_one (⟨m, hm⟩ : Reflected F) j)

/-! ## The retraction to `W`, and maps -/

/-- the retraction of the reflected space to `W` -/
def Reflected.retract (m : Reflected F) : W := m.1.1

variable (F) in
/-- the copy of `W` in the reflected space where all `y j` are `1` -/
def Reflected.base (x : W) : Reflected F := ⟨(x, fun _ => 1), fun _ => Or.inr abs_one⟩

theorem Reflected.continuous_retract : Continuous (Reflected.retract : Reflected F → W) :=
  continuous_fst.comp continuous_subtype_val

theorem Reflected.continuous_base : Continuous (Reflected.base F) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

omit [TopologicalSpace W] in
theorem Reflected.retract_base (x : W) : Reflected.retract (Reflected.base F x) = x := rfl

/-- The map of the reflected space that belongs to a map `f` of `W` with `f (F j) ⊆ F j`. -/
def Reflected.map (f : W → W) (hf : ∀ j, MapsTo f (F j) (F j)) (m : Reflected F) : Reflected F :=
  ⟨(f m.1.1, m.1.2), fun j => (m.2 j).imp_left fun h => ⟨hf j h.1, h.2⟩⟩

theorem Reflected.continuous_map {f : W → W} (hc : Continuous f) (hf : ∀ j, MapsTo f (F j) (F j)) :
    Continuous (Reflected.map f hf) :=
  ((hc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

omit [TopologicalSpace W] in
theorem Reflected.map_base {f : W → W} (hf : ∀ j, MapsTo f (F j) (F j)) (x : W) :
    Reflected.map f hf (Reflected.base F x) = Reflected.base F (f x) := rfl

omit [TopologicalSpace W] in
theorem Reflected.retract_map {f : W → W} (hf : ∀ j, MapsTo f (F j) (F j)) (m : Reflected F) :
    Reflected.retract (Reflected.map f hf m) = f (Reflected.retract m) := rfl

end Manifold

end GroupApproximation.Aspherical

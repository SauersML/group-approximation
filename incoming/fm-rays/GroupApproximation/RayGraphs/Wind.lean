import GroupApproximation.RayGraphs.Letters

/-!
# Which word does a path read?

A space `X` with loops `b` in it is covered by an open set `U` and by disjoint open arcs `V b`, all
of them simply connected inside `X`; `U ∩ V b` has two halves, `up b` and `low b`. Such data are
called a `LoopSystem`. A path that runs through `V b` from the upper to the lower half reads the
letter `b`. So every path `γ` has a word `wind γ` in the free group on the loops.

* `wind_trans`: the word of a composed path is the product of the words.
* `wind_congr`, `homotopic_of_wind`: two paths with the same ends are homotopic if and only if they
  have the same word.
* `exists_wind`: between any two points there is a path with any given word.

The word is read off from the covering space of `X` whose fibre is the free group, with Mathlib's
theorem on the lifting of paths and homotopies. The second half of `homotopic_of_wind` is van
Kampen's argument: cut the path into small pieces.

The last part describes the effect of a continuous map `f : X → X` on words, `IsData f a κ`: a path
from `x` to `y` with word `w` goes to a path with word `(κ x)⁻¹ * a w * κ y`, where `a` is an
endomorphism of the free group.
-/

open Set Topology Filter
open scoped unitInterval

namespace RayGraphs

/-! ## Paths cut into small pieces -/

section Paths

variable {X : Type*} [TopologicalSpace X]

theorem subpath_mem {S : Set X} {x y : X} (p : Path x y) {s t : I} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, p u ∈ S) (u : I) : p.subpath s t u ∈ S := by
  have h1 : p.subpath s t u ∈ range (p.subpath s t) := mem_range_self u
  rw [Path.range_subpath_of_le p s t hst] at h1
  obtain ⟨v, hv, hvu⟩ := h1
  rw [← hvu]
  exact h v hv

/-- To prove something for a path, prove it for its small pieces and for composed paths. -/
theorem path_cut {ι : Type*} {c : ι → Set X} (hc : ∀ i, IsOpen (c i)) (hcov : ∀ x, ∃ i, x ∈ c i)
    (P : ∀ x y : X, Path x y → Prop)
    (htrans : ∀ (x y z : X) (p : Path x y) (q : Path y z) (r : Path x z),
      (p.trans q).Homotopic r → P x y p → P y z q → P x z r)
    {x y : X} (p : Path x y)
    (small : ∀ (i : ι) (s t : I), (∀ u, p.subpath s t u ∈ c i) → P _ _ (p.subpath s t)) :
    P x y p := by
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i ↦ p ⁻¹' c i) (fun i ↦ (hc i).preimage p.continuous)
    (fun s _ ↦ mem_iUnion.2 (hcov (p s)))
  have hsmall : ∀ i (s t : I), s ≤ t → (∀ u ∈ Icc s t, p u ∈ c i) → P _ _ (p.subpath s t) :=
    fun i s t hst h ↦ small i s t (subpath_mem p hst h)
  have h0 : ∀ m, P _ _ (p.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i, hi⟩ := hcov (p 0)
      refine hsmall i 0 (t 0) (le_of_eq ht0.symm) fun u hu ↦ ?_
      rw [ht0] at hu
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      rw [hu0]
      exact hi
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      exact htrans _ _ _ _ _ _ ⟨Path.Homotopy.subpathTransSubpath p 0 (t m) (t (m + 1))⟩ ih
        (hsmall i (t m) (t (m + 1)) (hmono (Nat.le_succ m)) fun u hu ↦ hi hu)
  have h1 := h0 n
  rw [hn n le_rfl, Path.subpath_zero_one] at h1
  have key : ∀ (x' y' : X) (hx : x' = x) (hy : y' = y), P x' y' (p.cast hx hy) → P x y p := by
    rintro _ _ rfl rfl h
    rwa [Path.cast_rfl_rfl] at h
  exact key _ _ p.source p.target h1

theorem trans_mem {S : Set X} {x y z : X} {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  have h : p.trans q t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact hp s
  · rw [← hs]
    exact hq s

theorem symm_mem {S : Set X} {x y : X} {p : Path x y} (hp : ∀ t, p t ∈ S) (t : I) :
    p.symm t ∈ S := hp _

/-- Any two points of `S` are joined by a path in `S`, and any two such paths are homotopic
in `X`. -/
structure SimplyJoined (S : Set X) : Prop where
  joined : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Path x y, ∀ t, p t ∈ S
  homotopic : ∀ ⦃x y : X⦄ (p q : Path x y), (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → p.Homotopic q

theorem SimplyJoined.of_contractible {S : Set X} (h : ContractibleSpace S) : SimplyJoined S := by
  refine ⟨fun x hx y hy ↦ ?_, fun x y p q hp hq ↦ ?_⟩
  · let p : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ := PathConnectedSpace.somePath _ _
    exact ⟨p.map continuous_subtype_val, fun t ↦ (p t).2⟩
  · have hx : x ∈ S := by
      have h0 := hp 0
      rwa [p.source] at h0
    have hy : y ∈ S := by
      have h0 := hp 1
      rwa [p.target] at h0
    let p' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t ↦ ⟨p t, hp t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    let q' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t ↦ ⟨q t, hq t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

/-- A set that is a continuous image of a simply connected space, with a continuous section. -/
theorem SimplyJoined.of_section {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {S : Set X} (φ : C(Y, X)) (ψ : S → Y) (hψ : Continuous ψ) (h1 : ∀ y, φ y ∈ S)
    (h2 : ∀ x : S, φ (ψ x) = x) : SimplyJoined S := by
  refine ⟨fun x hx y hy ↦ ?_, fun x y p q hp hq ↦ ?_⟩
  · let p : Path (ψ ⟨x, hx⟩) (ψ ⟨y, hy⟩) := PathConnectedSpace.somePath _ _
    exact ⟨(p.map φ.continuous).cast (h2 ⟨x, hx⟩).symm (h2 ⟨y, hy⟩).symm, fun t ↦ h1 (p t)⟩
  · have hx : x ∈ S := by
      have h0 := hp 0
      rwa [p.source] at h0
    have hy : y ∈ S := by
      have h0 := hp 1
      rwa [p.target] at h0
    have key : ∀ r : Path x y, (∀ t, r t ∈ S) → ∃ r' : Path (ψ ⟨x, hx⟩) (ψ ⟨y, hy⟩),
        r = (r'.map φ.continuous).cast (h2 ⟨x, hx⟩).symm (h2 ⟨y, hy⟩).symm := by
      intro r hr
      refine ⟨{ toFun := fun t ↦ ψ ⟨r t, hr t⟩
                continuous_toFun := hψ.comp (r.continuous.subtype_mk _)
                source' := congrArg ψ (Subtype.ext r.source)
                target' := congrArg ψ (Subtype.ext r.target) }, ?_⟩
      ext t
      exact (h2 ⟨r t, hr t⟩).symm
    obtain ⟨p', hp'⟩ := key p hp
    obtain ⟨q', hq'⟩ := key q hq
    rw [hp', hq']
    exact ((SimplyConnectedSpace.paths_homotopic p' q').map φ).pathCast _ _

/-- Homotopy classes of paths from `x` to `y`. -/
local notation "Cls" => Path.Homotopic.Quotient

/-- The class of a path. -/
local notation "cl" => Path.Homotopic.Quotient.mk

theorem cl_eq {x y : X} {p q : Path x y} (h : p.Homotopic q) : (cl p : Cls x y) = cl q :=
  Path.Homotopic.Quotient.eq.2 h

theorem cls_cancel {x y z : X} (γ : Cls x y) (δ : Cls y z) : γ.symm.trans (γ.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem cls_cancel' {x y z : X} (γ : Cls x y) (δ : Cls x z) : γ.trans (γ.symm.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem cls_symm_trans {x y z : X} (γ : Cls x y) (δ : Cls y z) :
    (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  induction δ using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg (fun r : Path z x ↦ (cl r : Cls z x)) (Path.trans_symm p q)

/-- Homotopy classes of loops at `x`, with the composition of paths as multiplication. -/
def Loops (x : X) : Type _ := Cls x x

instance (x : X) : Group (Loops x) where
  mul γ δ := Path.Homotopic.Quotient.trans γ δ
  one := Path.Homotopic.Quotient.refl x
  inv γ := Path.Homotopic.Quotient.symm γ
  mul_assoc := Path.Homotopic.Quotient.trans_assoc
  one_mul := Path.Homotopic.Quotient.refl_trans
  mul_one := Path.Homotopic.Quotient.trans_refl
  inv_mul_cancel := Path.Homotopic.Quotient.symm_trans

/-- A loop followed by a path. -/
def act {x y : X} (γ : Loops x) (δ : Cls x y) : Cls x y := Path.Homotopic.Quotient.trans γ δ

theorem act_one {x y : X} (δ : Cls x y) : act 1 δ = δ := Path.Homotopic.Quotient.refl_trans δ

theorem act_mul {x y : X} (a b : Loops x) (δ : Cls x y) : act (a * b) δ = act a (act b δ) :=
  Path.Homotopic.Quotient.trans_assoc _ _ _

theorem act_trans {x y z : X} (a : Loops x) (δ : Cls x y) (ε : Cls y z) :
    act a (δ.trans ε) = (act a δ).trans ε := (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

theorem symm_trans_act_inv {x y z : X} (a : Loops x) (γ : Cls x y) (δ : Cls x z) :
    γ.symm.trans (act a⁻¹ δ) = (act a γ).symm.trans δ := by
  have h : (act a γ).symm = γ.symm.trans (Path.Homotopic.Quotient.symm a) := cls_symm_trans _ _
  rw [h, Path.Homotopic.Quotient.trans_assoc]
  rfl

end Paths

/-! ## Loop systems and their covering spaces -/

/-- An open set `U` and disjoint open arcs `V b`, one for each loop, that cover `X`. -/
structure LoopSystem (X B : Type*) [TopologicalSpace X] where
  /-- the space without a point on each loop -/
  U : Set X
  /-- an arc of the loop `b` that contains this point -/
  V : B → Set X
  /-- the first half of `U ∩ V b` -/
  up : B → Set X
  /-- the second half of `U ∩ V b` -/
  low : B → Set X
  /-- a base point -/
  base : X
  base_mem : base ∈ U
  isOpen_U : IsOpen U
  isOpen_V : ∀ b, IsOpen (V b)
  isOpen_up : ∀ b, IsOpen (up b)
  isOpen_low : ∀ b, IsOpen (low b)
  cover : ∀ x, x ∉ U → ∃ b, x ∈ V b
  inj : ∀ x b c, x ∈ V b → x ∈ V c → b = c
  inter : ∀ b, U ∩ V b = up b ∪ low b
  disj : ∀ b x, x ∈ up b → x ∉ low b
  sj_U : SimplyJoined U
  sj_V : ∀ b, SimplyJoined (V b)
  nonempty_up : ∀ b, ∃ x, x ∈ up b
  nonempty_low : ∀ b, ∃ x, x ∈ low b
  joined_up : ∀ b, ∀ x ∈ up b, ∀ y ∈ up b, ∃ p : Path x y, ∀ t, p t ∈ up b
  joined_low : ∀ b, ∀ x ∈ low b, ∀ y ∈ low b, ∃ p : Path x y, ∀ t, p t ∈ low b

namespace LoopSystem

variable {X B : Type*} [TopologicalSpace X] (S : LoopSystem X B)

theorem mem_of_up {b : B} {x : X} (h : x ∈ S.up b) : x ∈ S.U ∧ x ∈ S.V b := by
  have h1 : x ∈ S.U ∩ S.V b := by
    rw [S.inter]
    exact Or.inl h
  exact h1

theorem mem_of_low {b : B} {x : X} (h : x ∈ S.low b) : x ∈ S.U ∧ x ∈ S.V b := by
  have h1 : x ∈ S.U ∩ S.V b := by
    rw [S.inter]
    exact Or.inr h
  exact h1

theorem up_or_low {b : B} {x : X} (h : x ∈ S.U) (h' : x ∈ S.V b) : x ∈ S.up b ∨ x ∈ S.low b := by
  have h1 : x ∈ S.up b ∪ S.low b := by
    rw [← S.inter]
    exact ⟨h, h'⟩
  exact h1

/-- The open sets of the cover. -/
def patch : Option B → Set X
  | none => S.U
  | some b => S.V b

theorem isOpen_patch : ∀ i, IsOpen (S.patch i)
  | none => S.isOpen_U
  | some b => S.isOpen_V b

open Classical in
/-- The patch in which the fibre over `x` is read. -/
noncomputable def chart (x : X) : Option B :=
  if h : x ∈ S.U then none else some (S.cover x h).choose

theorem chart_of_mem {x : X} (h : x ∈ S.U) : S.chart x = none := dif_pos h

theorem chart_of_notMem {x : X} (h : x ∉ S.U) {b : B} (hb : x ∈ S.V b) : S.chart x = some b := by
  unfold chart
  rw [dif_neg h]
  exact congrArg some (S.inj x _ _ (S.cover x h).choose_spec hb)

theorem mem_patch_chart (x : X) : x ∈ S.patch (S.chart x) := by
  by_cases h : x ∈ S.U
  · rw [S.chart_of_mem h]
    exact h
  · obtain ⟨b, hb⟩ := S.cover x h
    rw [S.chart_of_notMem h hb]
    exact hb

open Classical in
/-- The change from one patch to another: `1` in the upper halves, a letter in the lower halves. -/
noncomputable def turn : Option B → Option B → X → FreeGroup B
  | none, none, _ => 1
  | none, some b, x => if x ∈ S.low b then (FreeGroup.of b)⁻¹ else 1
  | some b, none, x => if x ∈ S.low b then FreeGroup.of b else 1
  | some _, some _, _ => 1

theorem turn_none_none (x : X) : S.turn none none x = 1 := rfl

theorem turn_some_some (b c : B) (x : X) : S.turn (some b) (some c) x = 1 := rfl

theorem turn_some_none_of_mem {b : B} {x : X} (h : x ∈ S.low b) :
    S.turn (some b) none x = FreeGroup.of b := if_pos h

theorem turn_some_none_of_notMem {b : B} {x : X} (h : x ∉ S.low b) :
    S.turn (some b) none x = 1 := if_neg h

theorem turn_none_some_of_mem {b : B} {x : X} (h : x ∈ S.low b) :
    S.turn none (some b) x = (FreeGroup.of b)⁻¹ := if_pos h

theorem turn_none_some_of_notMem {b : B} {x : X} (h : x ∉ S.low b) :
    S.turn none (some b) x = 1 := if_neg h

theorem turn_comp (i j k : Option B) {x : X} (hi : x ∈ S.patch i) (hj : x ∈ S.patch j)
    (hk : x ∈ S.patch k) : S.turn i j x * S.turn j k x = S.turn i k x := by
  rcases i with _ | b <;> rcases j with _ | c <;> rcases k with _ | d
  · exact one_mul _
  · exact one_mul _
  · by_cases h : x ∈ S.low c
    · rw [S.turn_none_some_of_mem h, S.turn_some_none_of_mem h, inv_mul_cancel, S.turn_none_none]
    · rw [S.turn_none_some_of_notMem h, S.turn_some_none_of_notMem h, one_mul, S.turn_none_none]
  · obtain rfl := S.inj x c d hj hk
    exact mul_one _
  · exact mul_one _
  · obtain rfl := S.inj x b d hi hk
    by_cases h : x ∈ S.low b
    · rw [S.turn_none_some_of_mem h, S.turn_some_none_of_mem h, mul_inv_cancel, S.turn_some_some]
    · rw [S.turn_none_some_of_notMem h, S.turn_some_none_of_notMem h, one_mul, S.turn_some_some]
  · obtain rfl := S.inj x b c hi hj
    exact one_mul _
  · exact one_mul _

theorem turn_self {i : Option B} {x : X} (hi : x ∈ S.patch i) : S.turn i i x = 1 := by
  have h := S.turn_comp i i i hi hi hi
  rwa [mul_eq_left] at h

theorem turn_eventually (i j : Option B) {x : X} (hi : x ∈ S.patch i) (hj : x ∈ S.patch j) :
    ∀ᶠ y in 𝓝 x, S.turn i j y = S.turn i j x := by
  have key : ∀ b, x ∈ S.U → x ∈ S.V b → ∀ᶠ y in 𝓝 x, (y ∈ S.low b ↔ x ∈ S.low b) := by
    intro b h1 h2
    rcases S.up_or_low h1 h2 with h3 | h3
    · filter_upwards [(S.isOpen_up b).mem_nhds h3] with y hy
      exact iff_of_false (S.disj b y hy) (S.disj b x h3)
    · filter_upwards [(S.isOpen_low b).mem_nhds h3] with y hy
      exact iff_of_true hy h3
  rcases i with _ | b <;> rcases j with _ | c
  · exact Eventually.of_forall fun _ ↦ rfl
  · filter_upwards [key c hi hj] with y hy
    by_cases h : x ∈ S.low c
    · rw [S.turn_none_some_of_mem h, S.turn_none_some_of_mem (hy.2 h)]
    · rw [S.turn_none_some_of_notMem h, S.turn_none_some_of_notMem (mt hy.1 h)]
  · filter_upwards [key b hj hi] with y hy
    by_cases h : x ∈ S.low b
    · rw [S.turn_some_none_of_mem h, S.turn_some_none_of_mem (hy.2 h)]
    · rw [S.turn_some_none_of_notMem h, S.turn_some_none_of_notMem (mt hy.1 h)]
  · exact Eventually.of_forall fun _ ↦ rfl

theorem turn_mem_letters {A : Set B} (i j : Option B) {x : X} (hi : x ∈ S.patch i)
    (hj : x ∈ S.patch j) (h : ∀ b, x ∈ S.V b → b ∈ A) : S.turn i j x ∈ letters A := by
  rcases i with _ | b <;> rcases j with _ | c
  · exact one_mem _
  · by_cases hx : x ∈ S.low c
    · rw [S.turn_none_some_of_mem hx]
      exact inv_mem (of_mem_letters (h c hj))
    · rw [S.turn_none_some_of_notMem hx]
      exact one_mem _
  · by_cases hx : x ∈ S.low b
    · rw [S.turn_some_none_of_mem hx]
      exact of_mem_letters (h b hi)
    · rw [S.turn_some_none_of_notMem hx]
      exact one_mem _
  · exact one_mem _

/-- The discrete topology on the free group, used only in this file. -/
local instance discreteFree {B : Type*} : TopologicalSpace (FreeGroup B) := ⊥

local instance discreteTopologyFree {B : Type*} : DiscreteTopology (FreeGroup B) := ⟨rfl⟩

/-- The covering space of `X` whose fibre is the free group. -/
noncomputable def core : FiberBundleCore (Option B) X (FreeGroup B) where
  baseSet := S.patch
  isOpen_baseSet := S.isOpen_patch
  indexAt := S.chart
  mem_baseSet_at := S.mem_patch_chart
  coordChange i j x v := v * S.turn i j x
  coordChange_self i x hx v := by
    change v * S.turn i i x = v
    rw [S.turn_self hx, mul_one]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h : (fun p : X × FreeGroup B ↦ p.2 * S.turn i j x) =ᶠ[𝓝 (x, v)]
        fun p ↦ p.2 * S.turn i j p.1 := by
      have h1 : ∀ᶠ p : X × FreeGroup B in 𝓝 (x, v), S.turn i j p.1 = S.turn i j x :=
        (continuous_fst.tendsto (x, v)).eventually (S.turn_eventually i j hi hj)
      filter_upwards [h1] with p hp
      rw [hp]
    have h2 : Continuous fun p : X × FreeGroup B ↦ p.2 * S.turn i j x :=
      (continuous_of_discreteTopology (f := fun w : FreeGroup B ↦ w * S.turn i j x)).comp
        continuous_snd
    exact h2.continuousAt.congr h
  coordChange_comp i j k x hx v := by
    change v * S.turn i j x * S.turn j k x = v * S.turn i k x
    rw [mul_assoc, S.turn_comp i j k hx.1.1 hx.1.2 hx.2]

/-- The point over `x` with coordinate `v`. -/
def pt (x : X) (v : FreeGroup B) : S.core.TotalSpace := ⟨x, v⟩

/-- The coordinate of a point of the covering space. -/
def val (e : S.core.TotalSpace) : FreeGroup B := e.2

theorem pt_val (e : S.core.TotalSpace) (x : X) (h : S.core.proj e = x) : S.pt x (S.val e) = e := by
  subst h
  rfl

theorem isCoveringMap_proj : IsCoveringMap S.core.proj :=
  FiberBundle.isCoveringMap (F := FreeGroup B) (E := S.core.Fiber)

theorem continuousAt_pt {Y : Type*} [TopologicalSpace Y] (f : Y → X) (s : Y → FreeGroup B)
    (y₀ : Y) :
    ContinuousAt (fun y ↦ S.pt (f y) (s y)) y₀ ↔ ContinuousAt f y₀ ∧
      ContinuousAt (fun y ↦ s y * S.turn (S.chart (f y)) (S.chart (f y₀)) (f y)) y₀ :=
  FiberBundle.continuousAt_totalSpace (FreeGroup B) (fun y ↦ S.pt (f y) (s y))

theorem continuous_mul_left (g : FreeGroup B) :
    Continuous fun e : S.core.TotalSpace ↦ S.pt (S.core.proj e) (g * S.val e) := by
  rw [continuous_iff_continuousAt]
  intro e₀
  have h0 : ContinuousAt (fun e : S.core.TotalSpace ↦ S.pt (S.core.proj e) (S.val e)) e₀ :=
    continuousAt_id
  have h := (S.continuousAt_pt S.core.proj S.val e₀).1 h0
  refine (S.continuousAt_pt _ _ e₀).2 ⟨h.1, ?_⟩
  have h1 : Continuous fun w : FreeGroup B ↦ g * w := continuous_of_discreteTopology
  refine ContinuousAt.congr (h1.continuousAt.comp h.2) (Eventually.of_forall fun e ↦ ?_)
  exact (mul_assoc _ _ _).symm

/-! ## The word of a path -/

/-- The word that a path reads: the end of its lift that starts at the coordinate `1`. -/
noncomputable def wind (γ : C(I, X)) : FreeGroup B :=
  S.val (S.isCoveringMap_proj.liftPath γ (S.pt (γ 0) 1) rfl 1)

theorem wind_eq (γ : C(I, X)) (s : I → FreeGroup B) (hs : Continuous fun t ↦ S.pt (γ t) (s t)) :
    S.wind γ = (s 0)⁻¹ * s 1 := by
  let Γ : C(I, S.core.TotalSpace) :=
    ⟨fun t ↦ S.pt (γ t) ((s 0)⁻¹ * s t), (S.continuous_mul_left (s 0)⁻¹).comp hs⟩
  have h : Γ = S.isCoveringMap_proj.liftPath γ (S.pt (γ 0) 1) rfl := by
    refine (S.isCoveringMap_proj.eq_liftPath_iff' _).2 ⟨rfl, ?_⟩
    change S.pt (γ 0) ((s 0)⁻¹ * s 0) = S.pt (γ 0) 1
    rw [inv_mul_cancel]
  have h1 : S.val (Γ 1) = S.val (S.isCoveringMap_proj.liftPath γ (S.pt (γ 0) 1) rfl 1) := by
    rw [h]
  exact h1.symm

/-- The word of a path inside one patch. -/
theorem wind_of_patch (i : Option B) {x y : X} (p : Path x y) (h : ∀ t, p t ∈ S.patch i) :
    S.wind p.toContinuousMap = (S.turn i (S.chart x) x)⁻¹ * S.turn i (S.chart y) y := by
  have h0 := S.wind_eq p.toContinuousMap (fun t ↦ S.turn i (S.chart (p t)) (p t)) (by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine (S.continuousAt_pt _ _ t₀).2 ⟨p.continuous.continuousAt, ?_⟩
    have h1 : ∀ᶠ t in 𝓝 t₀, p t ∈ S.patch (S.chart (p t₀)) :=
      (p.continuous.tendsto t₀).eventually
        ((S.isOpen_patch _).eventually_mem (S.mem_patch_chart (p t₀)))
    have h2 : ∀ᶠ t in 𝓝 t₀, S.turn i (S.chart (p t₀)) (p t) = S.turn i (S.chart (p t₀)) (p t₀) :=
      (p.continuous.tendsto t₀).eventually
        (S.turn_eventually i (S.chart (p t₀)) (h t₀) (S.mem_patch_chart (p t₀)))
    have h3 : (fun _ : I ↦ S.turn i (S.chart (p t₀)) (p t₀)) =ᶠ[𝓝 t₀] fun t ↦
        S.turn i (S.chart (p t)) (p t) * S.turn (S.chart (p t)) (S.chart (p t₀)) (p t) := by
      filter_upwards [h1, h2] with t ht ht'
      rw [S.turn_comp i _ _ (h t) (S.mem_patch_chart _) ht, ht']
    exact continuousAt_const.congr h3)
  have h1 : p 0 = x := p.source
  have h2 : p 1 = y := p.target
  simp only [h1, h2] at h0
  exact h0

theorem val_lift (γ : C(I, X)) (e : S.core.TotalSpace) (h : γ 0 = S.core.proj e) :
    S.val (S.isCoveringMap_proj.liftPath γ e h 1) = S.val e * S.wind γ := by
  obtain ⟨L, hL⟩ : ∃ L, L = S.isCoveringMap_proj.liftPath γ e h := ⟨_, rfl⟩
  have h0 : L 0 = e := by
    rw [hL]
    exact S.isCoveringMap_proj.liftPath_zero γ e h
  have hp : ∀ t, S.core.proj (L t) = γ t := by
    intro t
    rw [hL]
    exact congrFun (S.isCoveringMap_proj.liftPath_lifts γ e h) t
  have h1 : S.wind γ = (S.val (L 0))⁻¹ * S.val (L 1) := by
    refine S.wind_eq γ (fun t ↦ S.val (L t)) ?_
    have h2 : (fun t ↦ S.pt (γ t) (S.val (L t))) = L := funext fun t ↦ S.pt_val _ _ (hp t)
    rw [h2]
    exact L.continuous
  rw [← hL, h1, h0, mul_inv_cancel_left]

/-- Homotopic paths have the same word. -/
theorem wind_congr {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    S.wind p.toContinuousMap = S.wind q.toContinuousMap := by
  have h1 := S.isCoveringMap_proj.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := p.toContinuousMap) (γ₁ := q.toContinuousMap) h (S.pt x 1) p.source q.source
  have h2 := congrArg S.val h1
  rw [S.val_lift, S.val_lift] at h2
  exact mul_left_cancel h2

/-- The word of a composed path is the product of the words. -/
theorem wind_trans {x y z : X} (p : Path x y) (q : Path y z) :
    S.wind (p.trans q).toContinuousMap = S.wind p.toContinuousMap * S.wind q.toContinuousMap := by
  have h := congrArg (fun e : S.core.proj ⁻¹' {z} ↦ S.val e.1)
    (S.isCoveringMap_proj.monodromy_trans_apply
    (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q) ⟨S.pt x 1, rfl⟩)
  change S.val (S.isCoveringMap_proj.liftPath (p.trans q).toContinuousMap (S.pt x 1) _ 1) =
    S.val (S.isCoveringMap_proj.liftPath q.toContinuousMap
      (S.isCoveringMap_proj.liftPath p.toContinuousMap (S.pt x 1) _ 1) _ 1) at h
  rw [S.val_lift, S.val_lift, S.val_lift, mul_assoc] at h
  exact mul_left_cancel h

theorem wind_refl (x : X) : S.wind (Path.refl x).toContinuousMap = 1 := by
  have h := S.wind_trans (Path.refl x) (Path.refl x)
  rw [S.wind_congr (Path.Homotopic.refl_trans (Path.refl x))] at h
  exact mul_eq_left.1 h.symm

theorem wind_symm {x y : X} (p : Path x y) :
    S.wind p.symm.toContinuousMap = (S.wind p.toContinuousMap)⁻¹ := by
  have h := S.wind_congr (Path.Homotopic.trans_symm p)
  rw [S.wind_trans, S.wind_refl] at h
  exact eq_inv_of_mul_eq_one_right h

/-- A path cut at two places. -/
theorem wind_split {x y : X} (p : Path x y) (s t : I) :
    S.wind p.toContinuousMap = S.wind (p.subpath 0 s).toContinuousMap *
      S.wind (p.subpath s t).toContinuousMap * S.wind (p.subpath t 1).toContinuousMap := by
  have h1 := S.wind_congr ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩
  have h2 := S.wind_congr ⟨Path.Homotopy.subpathTransSubpath p 0 t 1⟩
  rw [S.wind_trans] at h1 h2
  rw [h1, h2, Path.subpath_zero_one]
  rfl

theorem wind_of_mem_U {x y : X} (p : Path x y) (h : ∀ t, p t ∈ S.U) :
    S.wind p.toContinuousMap = 1 := by
  have hx : x ∈ S.U := by
    have h0 := h 0
    rwa [p.source] at h0
  have hy : y ∈ S.U := by
    have h0 := h 1
    rwa [p.target] at h0
  rw [S.wind_of_patch none p h, S.chart_of_mem hx, S.chart_of_mem hy, S.turn_none_none,
    S.turn_none_none, inv_mul_cancel]

/-- A path that goes from the upper to the lower half of the arc `V b`, inside the arc. -/
theorem wind_of_mem_V {b : B} {x y : X} (p : Path x y) (h : ∀ t, p t ∈ S.V b) (hx : x ∈ S.up b)
    (hy : y ∈ S.low b) : S.wind p.toContinuousMap = FreeGroup.of b := by
  rw [S.wind_of_patch (some b) p h, S.chart_of_mem (S.mem_of_up hx).1,
    S.chart_of_mem (S.mem_of_low hy).1, S.turn_some_none_of_notMem (S.disj b x hx),
    S.turn_some_none_of_mem hy, inv_one, one_mul]

/-- A path that meets only the arcs `V b` with `b ∈ A` reads only letters from `A`. -/
theorem wind_mem_letters {A : Set B} {x y : X} (p : Path x y) (h : ∀ t b, p t ∈ S.V b → b ∈ A) :
    S.wind p.toContinuousMap ∈ letters A := by
  refine path_cut S.isOpen_patch (fun x ↦ ⟨S.chart x, S.mem_patch_chart x⟩)
    (fun x y q ↦ S.wind q.toContinuousMap ∈ letters A) ?_ p ?_
  · intro x y z p q r hr hp hq
    change S.wind r.toContinuousMap ∈ letters A
    rw [← S.wind_congr hr, S.wind_trans]
    exact mul_mem hp hq
  · intro i s t hst
    have h0 : p s ∈ S.patch i := by
      have h1 := hst 0
      rwa [(p.subpath s t).source] at h1
    have h1 : p t ∈ S.patch i := by
      have h2 := hst 1
      rwa [(p.subpath s t).target] at h2
    change S.wind (p.subpath s t).toContinuousMap ∈ letters A
    rw [S.wind_of_patch i _ hst]
    exact mul_mem (inv_mem (S.turn_mem_letters i _ h0 (S.mem_patch_chart _) (h s)))
      (S.turn_mem_letters i _ h1 (S.mem_patch_chart _) (h t))

/-! ## The word determines the path up to homotopy -/

/-- Homotopy classes of paths from `x` to `y`. -/
local notation "Cls" => Path.Homotopic.Quotient

/-- The class of a path. -/
local notation "cl" => Path.Homotopic.Quotient.mk

/-- Every path is homotopic to a standard path that depends only on its word and its ends. -/
theorem exists_normal_form : ∃ (Λ : FreeGroup B →* Loops S.base) (c : ∀ x, Cls S.base x),
    ∀ (x y : X) (p : Path x y),
      (cl p : Cls x y) = (c x).symm.trans (act (Λ (S.wind p.toContinuousMap)) (c y)) := by
  classical
  choose cU hcU using fun x (hx : x ∈ S.U) ↦ S.sj_U.joined S.base S.base_mem x hx
  choose u hu using S.nonempty_up
  choose l hl using S.nonempty_low
  have huU : ∀ b, u b ∈ S.U := fun b ↦ (S.mem_of_up (hu b)).1
  have huV : ∀ b, u b ∈ S.V b := fun b ↦ (S.mem_of_up (hu b)).2
  have hlU : ∀ b, l b ∈ S.U := fun b ↦ (S.mem_of_low (hl b)).1
  have hlV : ∀ b, l b ∈ S.V b := fun b ↦ (S.mem_of_low (hl b)).2
  choose k hk using fun b x (hx : x ∈ S.V b) ↦ (S.sj_V b).joined (u b) (huV b) x hx
  let D : B → Loops S.base := fun b ↦
    ((cl (cU (u b) (huU b))).trans (cl (k b (l b) (hlV b)))).trans (cl (cU (l b) (hlU b))).symm
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : FreeGroup B →* Loops S.base, ∀ b, Λ (FreeGroup.of b) = D b :=
    ⟨FreeGroup.lift D, fun b ↦ FreeGroup.lift_apply_of⟩
  have hc : ∀ x, ∃ c : Cls S.base x, (∀ hx : x ∈ S.U, c = cl (cU x hx)) ∧
      ∀ b (hb : x ∈ S.V b), act (Λ (S.turn (some b) (S.chart x) x)) c =
        (cl (cU (u b) (huU b))).trans (cl (k b x hb)) := by
    intro x
    by_cases hx : x ∈ S.U
    · refine ⟨cl (cU x hx), fun _ ↦ rfl, fun b hb ↦ ?_⟩
      rw [S.chart_of_mem hx]
      rcases S.up_or_low hx hb with hx' | hx'
      · obtain ⟨q, hq⟩ := S.joined_up b (u b) (hu b) x hx'
        have h2 : (cl (k b x hb) : Cls (u b) x) = cl q :=
          cl_eq ((S.sj_V b).homotopic _ _ (hk b x hb) fun t ↦ (S.mem_of_up (hq t)).2)
        have h3 : (cl (cU x hx) : Cls S.base x) = (cl (cU (u b) (huU b))).trans (cl q) :=
          cl_eq (S.sj_U.homotopic _ ((cU (u b) (huU b)).trans q) (hcU x hx)
            (trans_mem (hcU _ _) fun t ↦ (S.mem_of_up (hq t)).1))
        rw [S.turn_some_none_of_notMem (S.disj b x hx'), map_one, act_one, h2, h3]
      · obtain ⟨q, hq⟩ := S.joined_low b (l b) (hl b) x hx'
        have h2 : (cl (k b x hb) : Cls (u b) x) = (cl (k b (l b) (hlV b))).trans (cl q) :=
          cl_eq ((S.sj_V b).homotopic _ ((k b (l b) (hlV b)).trans q) (hk b x hb)
            (trans_mem (hk _ _ _) fun t ↦ (S.mem_of_low (hq t)).2))
        have h3 : (cl (cU x hx) : Cls S.base x) = (cl (cU (l b) (hlU b))).trans (cl q) :=
          cl_eq (S.sj_U.homotopic _ ((cU (l b) (hlU b)).trans q) (hcU x hx)
            (trans_mem (hcU _ _) fun t ↦ (S.mem_of_low (hq t)).1))
        rw [S.turn_some_none_of_mem hx', hΛ, h2, h3]
        change (((cl (cU (u b) (huU b))).trans (cl (k b (l b) (hlV b)))).trans
          (cl (cU (l b) (hlU b))).symm).trans ((cl (cU (l b) (hlU b))).trans (cl q)) = _
        rw [Path.Homotopic.Quotient.trans_assoc, cls_cancel, Path.Homotopic.Quotient.trans_assoc]
    · obtain ⟨b, hb⟩ := S.cover x hx
      refine ⟨(cl (cU (u b) (huU b))).trans (cl (k b x hb)), fun h ↦ absurd h hx,
        fun b' hb' ↦ ?_⟩
      obtain rfl := S.inj x b b' hb hb'
      rw [S.chart_of_notMem hx hb, S.turn_some_some, map_one, act_one]
  choose c hcU' hcV using hc
  refine ⟨Λ, c, fun x y p ↦ ?_⟩
  refine path_cut S.isOpen_patch (fun x ↦ ⟨S.chart x, S.mem_patch_chart x⟩)
    (fun x y p ↦ (cl p : Cls x y) =
      (c x).symm.trans (act (Λ (S.wind p.toContinuousMap)) (c y))) ?_ p ?_
  · intro x y z p q r hr hp hq
    have h1 : (cl r : Cls x z) = (cl p).trans (cl q) := (cl_eq hr).symm
    change (cl r : Cls x z) = _
    rw [h1, hp, hq, ← S.wind_congr hr, S.wind_trans, map_mul, act_mul,
      Path.Homotopic.Quotient.trans_assoc, ← act_trans, cls_cancel']
  · intro i s t hst
    obtain ⟨q, hq⟩ : ∃ q, q = p.subpath s t := ⟨_, rfl⟩
    rw [← hq] at hst ⊢
    have hx : p s ∈ S.patch i := by
      have h1 := hst 0
      rwa [q.source] at h1
    have hy : p t ∈ S.patch i := by
      have h1 := hst 1
      rwa [q.target] at h1
    change (cl q : Cls (p s) (p t)) = _
    rcases i with _ | b
    · have h3 : (cl (cU (p t) hy) : Cls S.base (p t)) = (cl (cU (p s) hx)).trans (cl q) :=
        cl_eq (S.sj_U.homotopic _ ((cU (p s) hx).trans q) (hcU _ hy) (trans_mem (hcU _ _) hst))
      rw [S.wind_of_mem_U q hst, map_one, act_one, hcU' _ hx, hcU' _ hy, h3, cls_cancel]
    · have h3 : (cl (k b (p t) hy) : Cls (u b) (p t)) = (cl (k b (p s) hx)).trans (cl q) :=
        cl_eq ((S.sj_V b).homotopic _ ((k b (p s) hx).trans q) (hk _ _ hy)
          (trans_mem (hk _ _ _) hst))
      rw [S.wind_of_patch (some b) q hst, map_mul, map_inv, act_mul, hcV _ b hy,
        symm_trans_act_inv, hcV _ b hx, h3,
        ← Path.Homotopic.Quotient.trans_assoc (cl (cU (u b) (huU b))), cls_cancel]

/-- Paths with the same ends and the same word are homotopic. -/
theorem homotopic_of_wind {x y : X} {p q : Path x y}
    (h : S.wind p.toContinuousMap = S.wind q.toContinuousMap) : p.Homotopic q := by
  obtain ⟨Λ, c, hc⟩ := S.exists_normal_form
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [hc x y p, hc x y q, h]

/-- A loop at the base point with a given word. -/
theorem exists_loop (w : FreeGroup B) : ∃ p : Path S.base S.base, S.wind p.toContinuousMap = w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨Path.refl _, S.wind_refl _⟩
  | of b =>
    obtain ⟨u, hu⟩ := S.nonempty_up b
    obtain ⟨l, hl⟩ := S.nonempty_low b
    obtain ⟨p, hp⟩ := S.sj_U.joined S.base S.base_mem u (S.mem_of_up hu).1
    obtain ⟨q, hq⟩ := (S.sj_V b).joined u (S.mem_of_up hu).2 l (S.mem_of_low hl).2
    obtain ⟨r, hr⟩ := S.sj_U.joined l (S.mem_of_low hl).1 S.base S.base_mem
    refine ⟨(p.trans q).trans r, ?_⟩
    rw [S.wind_trans, S.wind_trans, S.wind_of_mem_U p hp, S.wind_of_mem_U r hr,
      S.wind_of_mem_V q hq hu hl, one_mul, mul_one]
  | inv_of b h =>
    obtain ⟨p, hp⟩ := h
    exact ⟨p.symm, by rw [S.wind_symm, hp]⟩
  | mul v w hv hw =>
    obtain ⟨p, hp⟩ := hv
    obtain ⟨q, hq⟩ := hw
    exact ⟨p.trans q, by rw [S.wind_trans, hp, hq]⟩

theorem exists_path (x : X) : ∃ p : Path S.base x, S.wind p.toContinuousMap = 1 := by
  obtain ⟨p⟩ : Nonempty (Path S.base x) := by
    by_cases hx : x ∈ S.U
    · obtain ⟨p, -⟩ := S.sj_U.joined S.base S.base_mem x hx
      exact ⟨p⟩
    · obtain ⟨b, hb⟩ := S.cover x hx
      obtain ⟨u, hu⟩ := S.nonempty_up b
      obtain ⟨p, -⟩ := S.sj_U.joined S.base S.base_mem u (S.mem_of_up hu).1
      obtain ⟨q, -⟩ := (S.sj_V b).joined u (S.mem_of_up hu).2 x hb
      exact ⟨p.trans q⟩
  obtain ⟨q, hq⟩ := S.exists_loop (S.wind p.toContinuousMap)⁻¹
  exact ⟨q.trans p, by rw [S.wind_trans, hq, inv_mul_cancel]⟩

/-- Between any two points there is a path with any given word. -/
theorem exists_wind (x y : X) (w : FreeGroup B) :
    ∃ p : Path x y, S.wind p.toContinuousMap = w := by
  obtain ⟨p, hp⟩ := S.exists_path x
  obtain ⟨q, hq⟩ := S.exists_path y
  obtain ⟨r, hr⟩ := S.exists_loop w
  refine ⟨(p.symm.trans r).trans q, ?_⟩
  rw [S.wind_trans, S.wind_trans, S.wind_symm, hp, hq, hr, inv_one, one_mul, mul_one]

/-! ## The effect of a map on words -/

theorem comp_wind_congr (f : C(X, X)) {x y : X} {p q : Path x y}
    (h : S.wind p.toContinuousMap = S.wind q.toContinuousMap) :
    S.wind (f.comp p.toContinuousMap) = S.wind (f.comp q.toContinuousMap) :=
  S.wind_congr ((S.homotopic_of_wind h).map f)

theorem comp_wind_trans (f : C(X, X)) {x y z : X} (p : Path x y) (q : Path y z) :
    S.wind (f.comp (p.trans q).toContinuousMap) =
      S.wind (f.comp p.toContinuousMap) * S.wind (f.comp q.toContinuousMap) := by
  have h := S.wind_trans (p.map f.continuous) (q.map f.continuous)
  rw [← Path.map_trans] at h
  exact h

theorem comp_wind_refl (f : C(X, X)) (x : X) :
    S.wind (f.comp (Path.refl x).toContinuousMap) = 1 := S.wind_refl (f x)

theorem comp_wind_symm (f : C(X, X)) {x y : X} (p : Path x y) :
    S.wind (f.comp p.symm.toContinuousMap) = (S.wind (f.comp p.toContinuousMap))⁻¹ :=
  S.wind_symm (p.map f.continuous)

/-- The map `f` carries a path from `x` to `y` with word `w` to a path with word
`(κ x)⁻¹ * a w * κ y`. -/
def IsData (f : C(X, X)) (a : FreeGroup B →* FreeGroup B) (κ : X → FreeGroup B) : Prop :=
  ∀ ⦃x y : X⦄ (p : Path x y),
    S.wind (f.comp p.toContinuousMap) = (κ x)⁻¹ * a (S.wind p.toContinuousMap) * κ y

theorem exists_isData (f : C(X, X)) : ∃ a κ, S.IsData f a κ ∧ κ S.base = 1 := by
  choose c hc using S.exists_path
  choose g hg using S.exists_loop
  have hmul : ∀ v w, S.wind (f.comp (g (v * w)).toContinuousMap) =
      S.wind (f.comp (g v).toContinuousMap) * S.wind (f.comp (g w).toContinuousMap) := by
    intro v w
    rw [← S.comp_wind_trans]
    exact S.comp_wind_congr f (by rw [S.wind_trans, hg, hg, hg])
  refine ⟨MonoidHom.mk' (fun w ↦ S.wind (f.comp (g w).toContinuousMap)) hmul,
    fun x ↦ S.wind (f.comp (c x).toContinuousMap), fun x y p ↦ ?_, ?_⟩
  · have h1 : S.wind p.toContinuousMap =
        S.wind (((c x).symm.trans (g (S.wind p.toContinuousMap))).trans (c y)).toContinuousMap := by
      rw [S.wind_trans, S.wind_trans, S.wind_symm, hc, hc, hg, inv_one, one_mul, mul_one]
    rw [S.comp_wind_congr f h1, S.comp_wind_trans, S.comp_wind_trans, S.comp_wind_symm]
    rfl
  · change S.wind (f.comp (c S.base).toContinuousMap) = 1
    rw [S.comp_wind_congr f (p := c S.base) (q := Path.refl S.base) (by rw [hc, S.wind_refl]),
      S.comp_wind_refl]

namespace IsData

variable {S} {f g : C(X, X)} {a b : FreeGroup B →* FreeGroup B} {κ μ : X → FreeGroup B}

protected theorem id : S.IsData (ContinuousMap.id X) (MonoidHom.id _) fun _ ↦ 1 := by
  intro x y p
  rw [inv_one, one_mul, mul_one]
  rfl

protected theorem comp (hg : S.IsData g b μ) (hf : S.IsData f a κ) :
    S.IsData (g.comp f) (b.comp a) fun x ↦ b (κ x) * μ (f x) := by
  intro x y p
  have h := hg (p.map f.continuous)
  have h1 : S.wind (p.map f.continuous).toContinuousMap = _ := hf p
  rw [h1, map_mul, map_mul, map_inv] at h
  change S.wind (g.comp (p.map f.continuous).toContinuousMap) = _
  rw [h, MonoidHom.comp_apply]
  group

protected theorem conj (hf : S.IsData f a κ) (u : FreeGroup B) :
    S.IsData f ((MulAut.conj u).toMonoidHom.comp a) fun x ↦ u * κ x := by
  intro x y p
  rw [hf p]
  change _ = (u * κ x)⁻¹ * (u * a (S.wind p.toContinuousMap) * u⁻¹) * (u * κ y)
  group

/-- Two data of the same map differ by a conjugation. -/
theorem exists_conj (hf : S.IsData f a κ) (hf' : S.IsData f b μ) :
    ∃ u, (∀ w, b w = u * a w * u⁻¹) ∧ ∀ x, μ x = u * κ x := by
  have h : ∀ x y w, (κ x)⁻¹ * a w * κ y = (μ x)⁻¹ * b w * μ y := by
    intro x y w
    obtain ⟨p, hp⟩ := S.exists_wind x y w
    rw [← hp, ← hf p, ← hf' p]
  refine ⟨μ S.base * (κ S.base)⁻¹, fun w ↦ ?_, fun x ↦ ?_⟩
  · have h1 := congrArg (fun z ↦ μ S.base * z * (μ S.base)⁻¹) (h S.base S.base w)
    have h2 : b w = μ S.base * ((μ S.base)⁻¹ * b w * μ S.base) * (μ S.base)⁻¹ := by group
    rw [h2, ← h S.base S.base w]
    group
  · have h1 := h S.base x 1
    rw [map_one, map_one, mul_one, mul_one] at h1
    rw [mul_assoc, h1, mul_inv_cancel_left]

/-- A homotopy changes the data by the words of the tracks. -/
theorem of_homotopy {f' : C(X, X)} (H : f.Homotopy f') (hf : S.IsData f a κ) :
    S.IsData f' a fun x ↦ κ x * S.wind (H.evalAt x).toContinuousMap := by
  intro x y p
  have h := S.wind_congr (Path.Homotopic.map_trans_evalAt H p)
  rw [S.wind_trans, S.wind_trans] at h
  have h1 : S.wind (p.map (map_continuous f)).toContinuousMap = _ := hf p
  rw [h1] at h
  have h2 : S.wind (f'.comp p.toContinuousMap) =
      (S.wind (H.evalAt x).toContinuousMap)⁻¹ * (S.wind (H.evalAt x).toContinuousMap *
        S.wind (p.map (map_continuous f')).toContinuousMap) := by
    rw [inv_mul_cancel_left]
    rfl
  rw [h2, ← h]
  group

end IsData

end LoopSystem

end RayGraphs

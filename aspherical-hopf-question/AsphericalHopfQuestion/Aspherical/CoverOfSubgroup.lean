/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# The covering space of a subgroup of the fundamental group

* `exists_covering_of_subgroup`: **let `Y` be path connected, locally path connected and semilocally simply
  connected, and let `H` be a subgroup of `π₁(Y, y₀)`.  Then there is a path connected covering space of `Y`
  whose fundamental group has the image `H` in `π₁(Y, y₀)`.**

The covering is explicit, and the file has what one needs to work with it:

* `exists_frame`: classes of paths from `y₀` to all points can be chosen so that they change continuously
  near any given point (`PathFrame`).
* `PathFrame.Cover`: the covering space.  Its points over `z` are the classes of paths from `y₀` to `z` up to
  `H`; it is built as a bundle whose fibre is the set of cosets of `H`.
* `PathFrame.isCoveringMap`, `PathFrame.pathConnectedSpace`, `PathFrame.range_proj`, `PathFrame.t2Space`: it is
  a covering, it is path connected, its group is `H`, and it is Hausdorff if `Y` is.
* `PathFrame.exists_lift`: a map `X → Y` lifts to it, if the loops of `X` go to `H`.
* `PathFrame.exists_other_point`: if `H` is not the whole group, every fibre has more than one point.

This is classical (Hatcher, *Algebraic Topology*, Propositions 1.33 and 1.36).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Filter Set Topology

noncomputable section

/- Path classes: `cls p` is the class of `p`, `still y` that of the constant path, `join` puts two
classes one after the other, and `back` reverses. -/
local notation "PathClass" => Path.Homotopic.Quotient
local notation "cls" => Path.Homotopic.Quotient.mk
local notation "still" => Path.Homotopic.Quotient.refl
local notation "join" => Path.Homotopic.Quotient.trans
local notation "back" => Path.Homotopic.Quotient.symm

universe u v

variable {Y : Type u} [TopologicalSpace Y]

/-! ## 1. Path classes -/

section PathClasses

variable {x y z w : Y}

theorem join_back_cancel (c : PathClass x z) (d : PathClass y z) :
    join (join c (back d)) d = c := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem join_back_join (c : PathClass x z) (a : PathClass y z)
    (b : PathClass z w) : join (join c (back a)) (join a b) = join c b := by
  rw [← Path.Homotopic.Quotient.trans_assoc, join_back_cancel]

theorem eq_join_back {a : PathClass x z} {b : PathClass y z}
    {g : PathClass x y} (h : join g b = a) : g = join a (back b) := by
  rw [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

variable {X : Type v} [TopologicalSpace X] {a b c : X}

theorem mk_map_trans (p : Path a b) (q : Path b c) {f : X → Y} (hf : Continuous f) :
    cls ((p.trans q).map hf) = join (cls (p.map hf)) (cls (q.map hf)) :=
  congrArg cls (Path.map_trans p q hf)

theorem mk_map_symm (p : Path a b) {f : X → Y} (hf : Continuous f) :
    cls (p.symm.map hf) = back (cls (p.map hf)) :=
  congrArg cls (Path.ext (funext fun _ ↦ rfl))

theorem mk_map_refl (a : X) {f : X → Y} (hf : Continuous f) :
    cls ((Path.refl a).map hf) = still (f a) :=
  congrArg cls (Path.ext (funext fun _ ↦ rfl))

end PathClasses

/-! ## 2. Small sets and frames -/

variable (Y) in
/-- Every point `y` has a neighbourhood `U` such that all loops at `y` in `U` are trivial in `Y`. -/
def SemilocallySimplyConnected : Prop :=
  ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ p : Path y y, (∀ t, p t ∈ U) → p.Homotopic (Path.refl y)

/-- `U` is open and path connected, and two paths in `U` with the same ends are homotopic in `Y`. -/
structure IsPathSmall (U : Set Y) : Prop where
  isOpen : IsOpen U
  isPathConnected : IsPathConnected U
  homotopic : ∀ {x y : Y} (p q : Path x y), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q

/-- In a locally path connected and semilocally simply connected space every point has a small
neighbourhood. -/
theorem SemilocallySimplyConnected.exists_isPathSmall [LocallyPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) (y : Y) : ∃ V, IsPathSmall V ∧ y ∈ V := by
  obtain ⟨U, hU, hloop⟩ := hY y
  have hy : y ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hsub : pathComponentIn (interior U) y ⊆ U := pathComponentIn_subset.trans interior_subset
  have hV : IsPathConnected (pathComponentIn (interior U) y) := isPathConnected_pathComponentIn hy
  refine ⟨pathComponentIn (interior U) y, ⟨isOpen_interior.pathComponentIn y, hV, ?_⟩,
    mem_pathComponentIn_self hy⟩
  intro x z p q hp hq
  have hx : x ∈ pathComponentIn (interior U) y := by
    have h0 := hp 0
    rwa [p.source] at h0
  obtain ⟨r, hr⟩ := hV.joinedIn y (mem_pathComponentIn_self hy) x hx
  -- the loop `r p q⁻¹ r⁻¹` is trivial
  have h1 : range (((r.trans p).trans q.symm).trans r.symm) ⊆ U := by
    rw [Path.trans_range, Path.trans_range, Path.trans_range, Path.symm_range, Path.symm_range]
    exact (union_subset (union_subset (union_subset (range_subset_iff.2 hr) (range_subset_iff.2 hp))
      (range_subset_iff.2 hq)) (range_subset_iff.2 hr)).trans hsub
  have h2 : cls (((r.trans p).trans q.symm).trans r.symm) = cls (Path.refl y) :=
    Path.Homotopic.Quotient.eq.2 (hloop _ fun t ↦ h1 (mem_range_self t))
  change join (join (join (cls r) (cls p)) (back (cls q))) (back (cls r)) = still y at h2
  have h3 : join (join (cls r) (cls p)) (back (cls q)) = cls r := by
    rw [← join_back_cancel (join (join (cls r) (cls p)) (back (cls q))) (cls r), h2,
      Path.Homotopic.Quotient.refl_trans]
  have h4 : join (cls r) (cls p) = join (cls r) (cls q) := by
    rw [← join_back_cancel (join (cls r) (cls p)) (cls q), h3]
  have h5 := congrArg (join (back (cls r))) h4
  rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at h5
  exact Path.Homotopic.Quotient.eq.1 h5

/-- For every point `i` an open set `nb i` around it, and for every `z` a path class `d i z` from `y₀` to
`z`.  If `z` moves along a path in `nb i`, then `d i z` is continued by this path. -/
structure PathFrame (y₀ : Y) where
  nb : Y → Set Y
  isOpen : ∀ i, IsOpen (nb i)
  mem : ∀ i, i ∈ nb i
  d : ∀ _ z : Y, PathClass y₀ z
  move : ∀ (i : Y) {z z' : Y} (p : Path z z'), (∀ t, p t ∈ nb i) → d i z' = join (d i z) (cls p)

/-- A frame exists. -/
theorem exists_frame [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) (y₀ : Y) :
    Nonempty (PathFrame y₀) := by
  have key : ∀ i : Y, ∃ (U : Set Y) (d : ∀ z : Y, PathClass y₀ z), IsOpen U ∧ i ∈ U ∧
      ∀ {z z' : Y} (p : Path z z'), (∀ t, p t ∈ U) → d z' = join (d z) (cls p) := by
    intro i
    obtain ⟨U, hU, hi⟩ := hY.exists_isPathSmall i
    let γ : Path y₀ i := PathConnectedSpace.somePath y₀ i
    have hd : ∀ z : Y, ∃ c : PathClass y₀ z, ∀ q : Path i z, (∀ t, q t ∈ U) →
        c = join (cls γ) (cls q) := by
      intro z
      by_cases hz : z ∈ U
      · obtain ⟨r, hr⟩ := hU.isPathConnected.joinedIn i hi z hz
        exact ⟨join (cls γ) (cls r), fun q hq ↦
          congrArg (join (cls γ)) (Path.Homotopic.Quotient.eq.2 (hU.homotopic r q hr hq))⟩
      · refine ⟨cls (PathConnectedSpace.somePath y₀ z), fun q hq ↦ absurd ?_ hz⟩
        have h1 := hq 1
        rwa [q.target] at h1
    choose d hd using hd
    refine ⟨U, d, hU.isOpen, hi, fun {z z'} p hp ↦ ?_⟩
    have hz : z ∈ U := by
      have h0 := hp 0
      rwa [p.source] at h0
    obtain ⟨r, hr⟩ := hU.isPathConnected.joinedIn i hi z hz
    have hrp : ∀ t, (r.trans p) t ∈ U := by
      have h1 : range (r.trans p) ⊆ U := by
        rw [Path.trans_range]
        exact union_subset (range_subset_iff.2 hr) (range_subset_iff.2 hp)
      exact fun t ↦ h1 (mem_range_self t)
    rw [hd z' (r.trans p) hrp, hd z r hr, Path.Homotopic.Quotient.trans_assoc]
    rfl
  choose nb d h1 h2 h3 using key
  exact ⟨⟨nb, h1, h2, d, h3⟩⟩

/-! ## 3. The fibre -/

section Fibre

variable {y₀ : Y}

/-- The fibre: the cosets of `H`, with the discrete topology. -/
def CosetFib (H : Subgroup (FundamentalGroup Y y₀)) : Type u := FundamentalGroup Y y₀ ⧸ H

variable (H : Subgroup (FundamentalGroup Y y₀))

instance : TopologicalSpace (CosetFib H) := ⊥

instance : DiscreteTopology (CosetFib H) := ⟨rfl⟩

instance : MulAction (FundamentalGroup Y y₀) (CosetFib H) :=
  inferInstanceAs (MulAction (FundamentalGroup Y y₀) (FundamentalGroup Y y₀ ⧸ H))

/-- The coset of `g`. -/
def CosetFib.mk (g : FundamentalGroup Y y₀) : CosetFib H := QuotientGroup.mk g

theorem CosetFib.mk_mul (g : FundamentalGroup Y y₀) {h : FundamentalGroup Y y₀} (hh : h ∈ H) :
    CosetFib.mk H (g * h) = CosetFib.mk H g :=
  QuotientGroup.mk_mul_of_mem g hh

theorem CosetFib.exists_mk (v : CosetFib H) : ∃ g, CosetFib.mk H g = v :=
  QuotientGroup.mk_surjective v

theorem CosetFib.mem_of_mk_eq {g h : FundamentalGroup Y y₀}
    (e : CosetFib.mk H g = CosetFib.mk H (g * h)) : h ∈ H := by
  have h1 : g⁻¹ * (g * h) ∈ H := QuotientGroup.eq.1 e
  rwa [inv_mul_cancel_left] at h1

end Fibre

namespace PathFrame

variable {y₀ : Y} (D : PathFrame y₀) (H : Subgroup (FundamentalGroup Y y₀))

/-! ## 4. Coordinates -/

/-- The path class `c` from `y₀` to `z`, closed up by `d i z`. -/
def coord (i : Y) {z : Y} (c : PathClass y₀ z) : FundamentalGroup Y y₀ :=
  FundamentalGroup.fromPath (join c (back (D.d i z)))

/-- The change of coordinates over `z`. -/
def change (i j z : Y) : FundamentalGroup Y y₀ := D.coord j (D.d i z)

theorem change_mul_coord (i j : Y) {z : Y} (c : PathClass y₀ z) :
    D.change i j z * D.coord i c = D.coord j c :=
  congrArg FundamentalGroup.fromPath (join_back_join c (D.d i z) (back (D.d j z)))

theorem change_self (i z : Y) : D.change i i z = 1 :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_symm (D.d i z))

theorem change_mul_change (i j k z : Y) : D.change j k z * D.change i j z = D.change i k z :=
  D.change_mul_coord j k (D.d i z)

/-- A loop in front of the path does not change the coset, if it is in `H`. -/
theorem mk_coord_loop (i : Y) {h : PathClass y₀ y₀} (hh : FundamentalGroup.fromPath h ∈ H)
    {z : Y} (c : PathClass y₀ z) :
    CosetFib.mk H (D.coord i (join h c)) = CosetFib.mk H (D.coord i c) := by
  have e : D.coord i (join h c) = D.coord i c * FundamentalGroup.fromPath h :=
    congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.trans_assoc h c (back (D.d i z)))
  rw [e]
  exact CosetFib.mk_mul H _ hh

/-- The coordinate does not change, if the path is continued inside `nb i`. -/
theorem coord_trans (i : Y) {z z' : Y} (p : Path z z') (hp : ∀ t, p t ∈ D.nb i)
    (c : PathClass y₀ z) : D.coord i (join c (cls p)) = D.coord i c := by
  refine congrArg FundamentalGroup.fromPath
    (?_ : join (join c (cls p)) (back (D.d i z')) = join c (back (D.d i z)))
  refine (eq_join_back ?_).symm
  rw [D.move i p hp]
  exact join_back_join c (D.d i z) (cls p)

/-- The change of coordinates is locally constant. -/
theorem change_eventually [LocallyPathConnectedSpace Y] {i j z : Y} (hi : z ∈ D.nb i)
    (hj : z ∈ D.nb j) : ∀ᶠ z' in 𝓝 z, D.change i j z' = D.change i j z := by
  have hO : IsOpen (D.nb i ∩ D.nb j) := (D.isOpen i).inter (D.isOpen j)
  filter_upwards [(hO.pathComponentIn z).mem_nhds (mem_pathComponentIn_self ⟨hi, hj⟩)] with z' hz'
  obtain ⟨p, hp⟩ := hz'
  have e : D.change i j z' = D.coord j (join (D.d i z) (cls p)) :=
    congrArg (D.coord j) (D.move i p fun t ↦ (hp t).1)
  exact e.trans (D.coord_trans j p (fun t ↦ (hp t).2) (D.d i z))

/-! ## 5. The covering space -/

variable [LocallyPathConnectedSpace Y]

/-- The covering space as a bundle with discrete fibre. -/
def core : FiberBundleCore Y Y (CosetFib H) where
  baseSet := D.nb
  isOpen_baseSet := D.isOpen
  indexAt z := z
  mem_baseSet_at := D.mem
  coordChange i j z v := D.change i j z • v
  coordChange_self i z _ v := by
    show D.change i i z • v = v
    rw [D.change_self, one_smul]
  continuousOn_coordChange i j := by
    rintro ⟨z, v⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ p : Y × CosetFib H in 𝓝 (z, v), D.change i j z • v = D.change i j p.1 • p.2 := by
      have h2 : ({v} : Set (CosetFib H)) ∈ 𝓝 v := (isOpen_discrete {v}).mem_nhds rfl
      filter_upwards [prod_mem_nhds (D.change_eventually hi hj) h2] with p hp
      have h3 : D.change i j p.1 = D.change i j z := hp.1
      have h4 : p.2 = v := hp.2
      rw [h3, h4]
    exact continuousAt_const.congr h1
  coordChange_comp i j k z _ v := by
    show D.change j k z • D.change i j z • v = D.change i k z • v
    rw [smul_smul, D.change_mul_change]

/-- **The covering space of the subgroup `H`.** -/
abbrev Cover : Type u := (D.core H).TotalSpace

/-- The point given by a path class. -/
def point {z : Y} (c : PathClass y₀ z) : D.Cover H := ⟨z, CosetFib.mk H (D.coord z c)⟩

/-- Every point is given by a path class. -/
theorem exists_point (e : D.Cover H) :
    ∃ (z : Y) (c : PathClass y₀ z), D.point H c = e := by
  obtain ⟨z, v⟩ := e
  obtain ⟨g, hg⟩ := CosetFib.exists_mk H v
  refine ⟨z, join (FundamentalGroup.toPath g) (D.d z z), ?_⟩
  have h1 : D.coord z (join (FundamentalGroup.toPath g) (D.d z z)) = g := by
    have h0 := eq_join_back (a := join (FundamentalGroup.toPath g) (D.d z z)) (b := D.d z z)
      (g := FundamentalGroup.toPath g) rfl
    exact (congrArg FundamentalGroup.fromPath h0).symm
  have h2 : CosetFib.mk H (D.coord z (join (FundamentalGroup.toPath g) (D.d z z))) = v := by
    rw [h1, hg]
  exact congrArg (fun u : CosetFib H ↦ (⟨z, u⟩ : D.Cover H)) h2

/-- **A loop gives the base point exactly if its class is in `H`.** -/
theorem point_eq_iff (c : PathClass y₀ y₀) :
    D.point H c = D.point H (still y₀) ↔ FundamentalGroup.fromPath c ∈ H := by
  have h1 : D.coord y₀ c = D.coord y₀ (still y₀) * FundamentalGroup.fromPath c :=
    congrArg FundamentalGroup.fromPath
      (congrArg (join c) (Path.Homotopic.Quotient.refl_trans (back (D.d y₀ y₀))).symm)
  constructor
  · intro e
    have h2 : CosetFib.mk H (D.coord y₀ c) = CosetFib.mk H (D.coord y₀ (still y₀)) :=
      Bundle.TotalSpace.mk_injective y₀ e
    rw [h1] at h2
    exact CosetFib.mem_of_mk_eq H h2.symm
  · intro hc
    have h2 : CosetFib.mk H (D.coord y₀ c) = CosetFib.mk H (D.coord y₀ (still y₀)) := by
      rw [h1]
      exact CosetFib.mk_mul H _ hc
    exact congrArg (fun u : CosetFib H ↦ (⟨y₀, u⟩ : D.Cover H)) h2

/-- If `H` is not the whole group, there is another point over the same point of `Y`. -/
theorem exists_other_point (hH : H ≠ ⊤) (e : D.Cover H) :
    ∃ e' : D.Cover H, e'.proj = e.proj ∧ e' ≠ e := by
  obtain ⟨h, hh⟩ : ∃ h, h ∉ H := by
    by_contra! hall
    exact hH ((Subgroup.eq_top_iff' H).2 hall)
  obtain ⟨z, v⟩ := e
  obtain ⟨g, hg⟩ := CosetFib.exists_mk H v
  refine ⟨⟨z, CosetFib.mk H (g * h)⟩, rfl, fun e' ↦ hh ?_⟩
  have h1 : CosetFib.mk H (g * h) = v := Bundle.TotalSpace.mk_injective z e'
  exact CosetFib.mem_of_mk_eq H (hg.trans h1.symm)

theorem isCoveringMap : IsCoveringMap (Bundle.TotalSpace.proj : D.Cover H → Y) :=
  FiberBundle.isCoveringMap (F := CosetFib H) (E := (D.core H).Fiber)

/-- The projection of the covering space. -/
def proj : C(D.Cover H, Y) := ⟨Bundle.TotalSpace.proj, (D.isCoveringMap H).continuous⟩

theorem t2Space [T2Space Y] : T2Space (D.Cover H) := by
  have hq := D.isCoveringMap H
  refine ⟨fun a b hab ↦ ?_⟩
  by_cases h : a.proj = b.proj
  · exact hq.isSeparatedMap a b h hab
  · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation h
    exact ⟨_, _, hU.preimage hq.continuous, hV.preimage hq.continuous, ha, hb, hd.preimage _⟩

end PathFrame

/-! ## 6. Lifting -/

section Lift

variable [LocallyPathConnectedSpace Y]

/-- **The lifting criterion.**  If all loops of `X` at `x₀` go to `H`, then `f` lifts to the covering
space of `H`.  The lift at `x` is given by the image of any path from `x₀` to `x`. -/
theorem PathFrame.exists_lift {X : Type v} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Y)) (x₀ : X) (D : PathFrame (f x₀))
    (H : Subgroup (FundamentalGroup Y (f x₀)))
    (hH : ∀ p : Path x₀ x₀, FundamentalGroup.fromPath (cls (p.map f.continuous)) ∈ H) :
    ∃ F : C(X, D.Cover H), (∀ x, (F x).proj = f x) ∧
      ∀ (x : X) (p : Path x₀ x), F x = D.point H (cls (p.map f.continuous)) := by
  -- the coset does not depend on the path
  have hwd : ∀ (i : Y) {x : X} (p p' : Path x₀ x),
      CosetFib.mk H (D.coord i (cls (p.map f.continuous)))
        = CosetFib.mk H (D.coord i (cls (p'.map f.continuous))) := by
    intro i x p p'
    have e : cls (p.map f.continuous)
        = join (cls ((p.trans p'.symm).map f.continuous)) (cls (p'.map f.continuous)) := by
      rw [mk_map_trans, mk_map_symm, join_back_cancel]
    rw [e]
    exact D.mk_coord_loop H i (hH _) _
  let q : ∀ x, Path x₀ x := fun x ↦ PathConnectedSpace.somePath x₀ x
  let F : X → D.Cover H := fun x ↦ D.point H (cls ((q x).map f.continuous))
  have hF : ∀ (x : X) (p : Path x₀ x), F x = D.point H (cls (p.map f.continuous)) := fun x p ↦
    congrArg (fun u : CosetFib H ↦ (⟨f x, u⟩ : D.Cover H)) (hwd (f x) (q x) p)
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x ↦ ?_⟩, fun _ ↦ rfl, hF⟩
  refine (FiberBundle.continuousAt_totalSpace (CosetFib H) F).2 ⟨f.continuous.continuousAt, ?_⟩
  -- in the coordinates around `f x` the lift is locally constant
  have h1 : ∀ x', ((trivializationAt (CosetFib H) (D.core H).Fiber (F x).proj) (F x')).2
      = CosetFib.mk H (D.coord (f x) (cls ((q x').map f.continuous))) := fun x' ↦
    congrArg (CosetFib.mk H) (D.change_mul_coord (f x') (f x) (cls ((q x').map f.continuous)))
  have hO : IsOpen (f ⁻¹' D.nb (f x)) := (D.isOpen (f x)).preimage f.continuous
  have h2 : ∀ᶠ x' in 𝓝 x, CosetFib.mk H (D.coord (f x) (cls ((q x).map f.continuous)))
      = ((trivializationAt (CosetFib H) (D.core H).Fiber (F x).proj) (F x')).2 := by
    filter_upwards [(hO.pathComponentIn x).mem_nhds (mem_pathComponentIn_self (D.mem (f x)))]
      with x' hx'
    obtain ⟨p, hp⟩ := hx'
    rw [h1, hwd (f x) (q x') ((q x).trans p), mk_map_trans,
      D.coord_trans (f x) (p.map f.continuous) hp]
  exact continuousAt_const.congr h2

/-- **Lifting of paths.**  The lift of a path that starts at the point of the constant path ends at the point
of the path. -/
theorem PathFrame.exists_path (g : C(unitInterval, Y)) {y₀ z : Y} (h0 : g 0 = y₀) (h1 : g 1 = z)
    (D : PathFrame y₀) (H : Subgroup (FundamentalGroup Y y₀)) :
    ∃ γ : Path (D.point H (still y₀)) (D.point H (cls ⟨g, h0, h1⟩)), ∀ t, D.proj H (γ t) = g t := by
  subst h1
  subst h0
  haveI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  haveI : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hH : ∀ p : Path (0 : unitInterval) 0,
      FundamentalGroup.fromPath (cls (p.map g.continuous)) ∈ H := by
    intro p
    have h1 : cls p = cls (Path.refl 0) := Subsingleton.elim _ _
    have h2 : cls (p.map g.continuous) = cls ((Path.refl 0).map g.continuous) :=
      congrArg (fun c ↦ Path.Homotopic.Quotient.map c g) h1
    have h3 : FundamentalGroup.fromPath (cls (p.map g.continuous)) = 1 :=
      congrArg FundamentalGroup.fromPath (h2.trans (mk_map_refl 0 g.continuous))
    rw [h3]
    exact H.one_mem
  obtain ⟨F, hF', hF⟩ := PathFrame.exists_lift g 0 D H hH
  let u : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id unitInterval, rfl, rfl⟩
  have e0 : F 0 = D.point H (still (g 0)) :=
    (hF 0 (Path.refl 0)).trans (congrArg (D.point H) (mk_map_refl 0 g.continuous))
  have e1 : F 1 = D.point H (cls (⟨g, rfl, rfl⟩ : Path (g 0) (g 1))) :=
    (hF 1 u).trans (congrArg (D.point H) (congrArg cls (Path.ext (funext fun _ ↦ rfl))))
  exact ⟨⟨F, e0, e1⟩, hF'⟩

namespace PathFrame

variable {y₀ : Y} (D : PathFrame y₀) (H : Subgroup (FundamentalGroup Y y₀))

theorem pathConnectedSpace : PathConnectedSpace (D.Cover H) := by
  have h1 : ∀ e : D.Cover H, Joined (D.point H (still y₀)) e := by
    intro e
    obtain ⟨z, c, rfl⟩ := D.exists_point H e
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    obtain ⟨γ, -⟩ := PathFrame.exists_path p.toContinuousMap p.source p.target D H
    exact ⟨γ⟩
  exact ⟨⟨D.point H (still y₀)⟩, fun a b ↦ (h1 a).symm.trans (h1 b)⟩

/-- **The fundamental group of the covering space goes onto `H`.** -/
theorem range_proj :
    (FundamentalGroup.mapOfEq (D.proj H) (rfl : D.proj H (D.point H (still y₀)) = y₀)).range = H := by
  have key : ∀ δ : Path (D.point H (still y₀)) (D.point H (still y₀)),
      FundamentalGroup.mapOfEq (D.proj H) (rfl : D.proj H (D.point H (still y₀)) = y₀)
        (FundamentalGroup.fromPath (cls δ))
          = FundamentalGroup.fromPath (cls (δ.map (D.proj H).continuous)) := fun δ ↦
    (FundamentalGroup.mapOfEq_apply (D.proj H) rfl _).trans
      (congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.cast_rfl_rfl (cls (δ.map (D.proj H).continuous))))
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    obtain rfl : FundamentalGroup.fromPath (cls δ) = a := congrArg FundamentalGroup.fromPath hδ
    refine (congrArg (· ∈ H) (key δ)).mpr ((D.point_eq_iff H _).1 ?_)
    -- the path itself is the lift of its image
    let p : Path y₀ y₀ := δ.map (D.proj H).continuous
    obtain ⟨γ, hγ⟩ := PathFrame.exists_path p.toContinuousMap p.source p.target D H
    have h1 : (γ : unitInterval → D.Cover H) = δ :=
      (D.isCoveringMap H).eq_of_comp_eq γ.continuous δ.continuous (funext hγ) 0
        (γ.source.trans δ.source.symm)
    exact γ.target.symm.trans ((congrFun h1 1).trans δ.target)
  · intro hc
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.toPath
    obtain rfl : FundamentalGroup.fromPath (cls p) = c := congrArg FundamentalGroup.fromPath hp
    obtain ⟨γ, hγ⟩ := PathFrame.exists_path p.toContinuousMap p.source p.target D H
    have h1 : D.point H (still y₀) = D.point H (cls p) := ((D.point_eq_iff H (cls p)).2 hc).symm
    refine ⟨FundamentalGroup.fromPath (cls (γ.cast rfl h1)), (key _).trans ?_⟩
    exact congrArg (fun r : Path y₀ y₀ ↦ FundamentalGroup.fromPath (cls r))
      (Path.ext (funext hγ))

end PathFrame

/-- **Every subgroup of the fundamental group belongs to a covering space.** -/
theorem exists_covering_of_subgroup [PathConnectedSpace Y] (hY : SemilocallySimplyConnected Y) (y₀ : Y)
    (H : Subgroup (FundamentalGroup Y y₀)) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (q : C(Z, Y)) (z₀ : Z) (h₀ : q z₀ = y₀),
      IsCoveringMap q ∧ PathConnectedSpace Z ∧ (FundamentalGroup.mapOfEq q h₀).range = H := by
  obtain ⟨D⟩ := exists_frame hY y₀
  exact ⟨D.Cover H, inferInstance, D.proj H, D.point H (still y₀), rfl, D.isCoveringMap H,
    D.pathConnectedSpace H, D.range_proj H⟩

end Lift

end

end AsphericalHopfQuestion.Aspherical

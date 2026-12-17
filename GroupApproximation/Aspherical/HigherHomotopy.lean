import Mathlib

/-!
# Spaces whose homotopy groups in degree at least two vanish

`HigherHomotopyTrivial X` says that `π_k(X, x)` has one element for all `k ≥ 2` and all `x`.  A
space is aspherical if it is connected and has this property.

* `HigherHomotopyTrivial.of_isCoveringMap`: if `E → X` is a covering map onto `X` and `E` has the
  property, then `X` has it.
* `HigherHomotopyTrivial.of_isCoveringMap_base`: if `X` has it, then every covering space has it.
* `HigherHomotopyTrivial.of_contractible`, `HigherHomotopyTrivial.of_dominated`,
  `HigherHomotopyTrivial.of_homotopyEquiv`: contractible spaces have the property, and it passes
  along homotopy equivalences.
* `connectedSpace_and_higherHomotopyTrivial`: if a connected covering space of `X` has the property,
  then `X` is aspherical.  `connectedSpace_and_higherHomotopyTrivial_of_action` is the case of the
  quotient by a group action, and `connectedSpace_and_higherHomotopyTrivial_of_contractible` that of
  a contractible covering space.

Mathlib defines the homotopy groups by maps of the cube `N → I` that send the boundary to the base
point.  Two facts about the cube carry the proofs: its boundary is connected if `N` has at least two
elements (`isPreconnected_boundary`), and a map of the cube is null-homotopic relative to the
boundary as soon as it can be deformed to a constant map through maps that are constant on the
boundary (`homotopic_const_of_sweep`).
-/

namespace GroupApproximation.Aspherical

open scoped unitInterval

noncomputable section

variable {N : Type*} {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-! ## The boundary of a cube is connected -/

/-- A face of the cube is connected. -/
theorem isPreconnected_face (i : N) (a : I) : IsPreconnected {y : N → I | y i = a} := by
  classical
  have h : {y : N → I | y i = a} = Set.range fun y : N → I ↦ Function.update y i a := by
    ext y
    constructor
    · intro hy
      have hy' : y i = a := hy
      subst hy'
      exact ⟨y, Function.update_eq_self i y⟩
    · rintro ⟨z, rfl⟩
      exact Function.update_self i a z
  rw [h]
  exact isPreconnected_range (continuous_id.update i continuous_const)

/-- The boundary of a cube of dimension at least two is connected. -/
theorem isPreconnected_boundary [Nontrivial N] : IsPreconnected (Cube.boundary N) := by
  classical
  refine isPreconnected_of_forall (0 : N → I) fun y hy ↦ ?_
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := exists_ne i
  have h0 : (0 : N → I) ∈ {z : N → I | z j = 0} := (rfl : (0 : N → I) j = 0)
  have hy : y ∈ {z : N → I | z i = y i} := (rfl : y i = y i)
  have e1 : Function.update (0 : N → I) i (y i) i = y i := by rw [Function.update_self]
  have e2 : Function.update (0 : N → I) i (y i) j = (0 : N → I) j := by
    rw [Function.update_of_ne hj]
  have h1 : Function.update (0 : N → I) i (y i) ∈ {z : N → I | z i = y i} := e1
  have h2 : Function.update (0 : N → I) i (y i) ∈ {z : N → I | z j = 0} := e2
  refine ⟨{z : N → I | z i = y i} ∪ {z : N → I | z j = 0}, ?_, Or.inr h0, Or.inl hy,
    IsPreconnected.union _ h1 h2 (isPreconnected_face i (y i)) (isPreconnected_face j 0)⟩
  rintro z (hz | hz)
  · have hz' : z i = y i := hz
    exact ⟨i, hi.imp hz'.trans hz'.trans⟩
  · exact ⟨j, Or.inl hz⟩

/-! ## When a homotopy group has one element -/

/-- A homotopy group has one element if and only if every map of the cube is null-homotopic. -/
theorem subsingleton_homotopyGroup_iff {x : X} : Subsingleton (HomotopyGroup N X x) ↔
    ∀ f : GenLoop N X x, GenLoop.Homotopic f GenLoop.const := by
  constructor
  · intro h f
    have e : ∀ a b : HomotopyGroup N X x, a = b := fun a b ↦ Subsingleton.elim a b
    exact Quotient.exact (s := GenLoop.Homotopic.setoid N x)
      (e (Quotient.mk (GenLoop.Homotopic.setoid N x) f)
        (Quotient.mk (GenLoop.Homotopic.setoid N x) GenLoop.const))
  · intro h
    refine ⟨?_⟩
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (s := GenLoop.Homotopic.setoid N x) ((h f).trans (h g).symm)

/-- To give a homotopy relative to `S`, as a function on the product. -/
theorem homotopicRel_mk {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {f₀ f₁ : C(A, Y)}
    {S : Set A} (K : I × A → Y) (hK : Continuous K) (h0 : ∀ a, K (0, a) = f₀ a)
    (h1 : ∀ a, K (1, a) = f₁ a) (hS : ∀ t, ∀ a ∈ S, K (t, a) = f₀ a) : f₀.HomotopicRel f₁ S :=
  ⟨{  toFun := K
      continuous_toFun := hK
      map_zero_left := h0
      map_one_left := h1
      prop' := hS }⟩

/-! ## Covering spaces -/

/-- A map of the cube into the base of a covering is null-homotopic if all maps of the cube into
the covering space are.  Here the boundary of the cube must be connected. -/
theorem homotopic_const_of_isCoveringMap [Nontrivial N] {p : E → X} (hp : IsCoveringMap p) (e : E)
    (h : ∀ g : GenLoop N E e, GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X (p e)) :
    GenLoop.Homotopic f GenLoop.const := by
  classical
  obtain ⟨i⟩ : Nonempty N := inferInstance
  -- the lift, as a homotopy in the coordinate `i`
  obtain ⟨G, hG, hG0⟩ : ∃ G : C(I × ({j // j ≠ i} → I), E),
      (∀ z, p (G z) = f (Cube.insertAt i z)) ∧ ∀ a, G (0, a) = e := by
    let H : C(I × ({j // j ≠ i} → I), X) :=
      ⟨fun z ↦ f (Cube.insertAt i z), f.1.continuous.comp (Cube.insertAt i).continuous⟩
    have H0 : ∀ a : {j // j ≠ i} → I, f (Cube.insertAt i (0, a)) = p e := fun a ↦
      f.2 (Cube.insertAt i (0, a)) (Cube.insertAt_boundary i (Or.inl (Or.inl rfl)))
    exact ⟨hp.liftHomotopy H (ContinuousMap.const _ e) H0,
      fun z ↦ congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) z,
      fun a ↦ hp.liftHomotopy_zero H (ContinuousMap.const _ e) H0 a⟩
  have hc : Continuous fun y : N → I ↦ G (Cube.splitAt i y) :=
    G.continuous.comp (Cube.splitAt i).continuous
  have hpG : ∀ y, p (G (Cube.splitAt i y)) = f y := fun y ↦ by
    have e1 : Cube.insertAt i (Cube.splitAt i y) = y := (Cube.splitAt i).symm_apply_apply y
    rw [hG, e1]
  -- on the boundary the lift is constant
  have hb : ∀ y ∈ Cube.boundary N, G (Cube.splitAt i y) = e := by
    intro y hy
    have h0 : (0 : N → I) ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
    have hf : ∀ a ∈ Cube.boundary N, p (G (Cube.splitAt i a)) = p e := fun a ha ↦
      (hpG a).trans (f.2 a ha)
    have h1 : G (Cube.splitAt i y) = G (Cube.splitAt i (0 : N → I)) :=
      hp.constOn_of_comp (g := fun y : N → I ↦ G (Cube.splitAt i y)) isPreconnected_boundary
        hc.continuousOn (fun a ha a' ha' ↦ (hf a ha).trans (hf a' ha').symm) hy h0
    have h2 : Cube.splitAt i (0 : N → I) =
        ((0 : I), fun j : {j // j ≠ i} ↦ (0 : N → I) j.1) := rfl
    rw [h1, h2]
    exact hG0 _
  have h1 : (⟨fun y ↦ G (Cube.splitAt i y), hc⟩ : C(N → I, E)).HomotopicRel
      (ContinuousMap.const _ e) (Cube.boundary N) := h ⟨⟨fun y ↦ G (Cube.splitAt i y), hc⟩, hb⟩
  have h2 := h1.comp_continuousMap (⟨p, hp.continuous⟩ : C(E, X))
  have h3 : (⟨p, hp.continuous⟩ : C(E, X)).comp ⟨fun y ↦ G (Cube.splitAt i y), hc⟩ = f.1 :=
    ContinuousMap.ext hpG
  rw [h3] at h2
  exact h2

/-- A map of the cube into a covering space is null-homotopic if all maps of the cube into the base
are. -/
theorem homotopic_const_of_isCoveringMap_base [Nonempty N] {p : E → X} (hp : IsCoveringMap p)
    (e : E) (h : ∀ g : GenLoop N X (p e), GenLoop.Homotopic g GenLoop.const)
    (f : GenLoop N E e) : GenLoop.Homotopic f GenLoop.const := by
  have h0 : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have h1 : ∃ a ∈ Cube.boundary N, f.1 a = ContinuousMap.const (N → I) e a := ⟨0, h0, f.2 0 h0⟩
  have h2 : ∀ y ∈ Cube.boundary N, (⟨p, hp.continuous⟩ : C(E, X)).comp f.1 y = p e :=
    fun y hy ↦ congrArg p (f.2 y hy)
  exact (hp.homotopicRel_iff_comp h1).2 (h ⟨(⟨p, hp.continuous⟩ : C(E, X)).comp f.1, h2⟩)

/-! ## Deformations that move the boundary -/

/-- The interval `[1/4, 3/4]` is stretched onto `[0, 1]`, the rest goes to the ends. -/
def cubeStretch (s : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1 / 2)

/-- This is `0` at both ends and `1` on `[1/4, 3/4]`. -/
def cubeBump (s : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (min (4 * (s : ℝ)) (4 * (1 - (s : ℝ))))

theorem continuous_cubeStretch : Continuous cubeStretch := by
  have h : Continuous fun s : I ↦ 2 * (s : ℝ) - 1 / 2 := by fun_prop
  exact continuous_projIcc.comp h

theorem continuous_cubeBump : Continuous cubeBump := by
  have h : Continuous fun s : I ↦ min (4 * (s : ℝ)) (4 * (1 - (s : ℝ))) := by fun_prop
  exact continuous_projIcc.comp h

theorem cubeStretch_zero : cubeStretch 0 = 0 := by
  have h : 2 * ((0 : I) : ℝ) - 1 / 2 ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 h

theorem cubeStretch_one : cubeStretch 1 = 1 := by
  have h : (1 : ℝ) ≤ 2 * ((1 : I) : ℝ) - 1 / 2 := by norm_num
  exact projIcc_eq_one.2 h

theorem cubeBump_zero : cubeBump 0 = 0 := by
  have h : 4 * ((0 : I) : ℝ) ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 ((min_le_left _ _).trans h)

theorem cubeBump_one : cubeBump 1 = 0 := by
  have h : 4 * (1 - ((1 : I) : ℝ)) ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 ((min_le_right _ _).trans h)

/-- Where `cubeBump` is not `1`, the function `cubeStretch` has already arrived at an end. -/
theorem cubeStretch_eq_or_cubeBump_eq (s : I) :
    (cubeStretch s = 0 ∨ cubeStretch s = 1) ∨ cubeBump s = 1 := by
  rcases le_or_gt (2 * (s : ℝ) - 1 / 2) 0 with h0 | h0
  · exact Or.inl (Or.inl (projIcc_eq_zero.2 h0))
  rcases le_or_gt 1 (2 * (s : ℝ) - 1 / 2) with h1 | h1
  · exact Or.inl (Or.inr (projIcc_eq_one.2 h1))
  have h2 : 1 ≤ 4 * (s : ℝ) := by linarith
  have h3 : 1 ≤ 4 * (1 - (s : ℝ)) := by linarith
  exact Or.inr (projIcc_eq_one.2 (le_min h2 h3))

/-- The product of the values of `cubeBump`: it is `0` on the boundary of the cube. -/
def cubeWeight [Fintype N] (y : N → I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (∏ i, (cubeBump (y i) : ℝ))

theorem continuous_cubeWeight [Fintype N] : Continuous (cubeWeight : (N → I) → I) := by
  have h : Continuous fun y : N → I ↦ ∏ i, (cubeBump (y i) : ℝ) :=
    continuous_finsetProd _ fun i _ ↦
      continuous_subtype_val.comp (continuous_cubeBump.comp (continuous_apply i))
  exact continuous_projIcc.comp h

theorem cubeWeight_eq_zero [Fintype N] {y : N → I} (hy : y ∈ Cube.boundary N) :
    cubeWeight y = 0 := by
  obtain ⟨i, hi⟩ := hy
  have hb : cubeBump (y i) = 0 := by
    rcases hi with h | h
    · rw [h, cubeBump_zero]
    · rw [h, cubeBump_one]
  have hb' : (cubeBump (y i) : ℝ) = 0 := congrArg Subtype.val hb
  have hw : ∏ i, (cubeBump (y i) : ℝ) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hb'
  exact projIcc_eq_zero.2 hw.le

theorem cubeWeight_eq_one [Fintype N] {y : N → I} (hy : ∀ i, cubeBump (y i) = 1) :
    cubeWeight y = 1 := by
  have hw : ∏ i, (cubeBump (y i) : ℝ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ congrArg Subtype.val (hy i)
  exact projIcc_eq_one.2 hw.ge

/-- Where the weight is not `1`, the stretched point lies on the boundary. -/
theorem cubeStretch_mem_boundary_or [Fintype N] (y : N → I) :
    (fun i ↦ cubeStretch (y i)) ∈ Cube.boundary N ∨ cubeWeight y = 1 := by
  by_cases h : ∃ i, cubeStretch (y i) = 0 ∨ cubeStretch (y i) = 1
  · exact Or.inl h
  · exact Or.inr (cubeWeight_eq_one fun i ↦
      (cubeStretch_eq_or_cubeBump_eq (y i)).resolve_left fun hi ↦ h ⟨i, hi⟩)

/-- If a map of the cube can be deformed to a constant map through maps that are constant on the
boundary, then it is null-homotopic relative to the boundary. -/
theorem homotopic_const_of_sweep [Finite N] [Nonempty N] {x : X} (f : GenLoop N X x)
    (F : C(I × (N → I), X)) (h0 : ∀ y, F (0, y) = f y) (h1 : ∀ y, F (1, y) = F (1, 0))
    (hF : ∀ t, ∀ y ∈ Cube.boundary N, F (t, y) = F (t, 0)) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨_⟩ := nonempty_fintype N
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have hs : Continuous fun (y : N → I) (i : N) ↦ cubeStretch (y i) :=
    continuous_pi fun i ↦ continuous_cubeStretch.comp (continuous_apply i)
  have hw : Continuous fun y : N → I ↦ cubeWeight y := continuous_cubeWeight
  let f₁ : C(N → I, X) := ⟨fun y ↦ f fun i ↦ cubeStretch (y i), f.1.continuous.comp hs⟩
  let f₂ : C(N → I, X) :=
    ⟨fun y ↦ F (cubeWeight y, 0), F.continuous.comp (hw.prodMk continuous_const)⟩
  -- first stretch the cube
  have s1 : f.1.HomotopicRel f₁ (Cube.boundary N) := by
    have hc : Continuous fun (z : I × (N → I)) (i : N) ↦
        Set.Icc.convexComb (z.2 i) (cubeStretch (z.2 i)) z.1 := by
      refine continuous_pi fun i ↦ ?_
      have hi : Continuous fun z : I × (N → I) ↦ z.2 i := (continuous_apply i).comp continuous_snd
      exact Set.Icc.continuous_convexComb_prod.comp
        (hi.prodMk ((continuous_cubeStretch.comp hi).prodMk continuous_fst))
    have e0 : ∀ y : N → I, (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) 0) = y :=
      fun y ↦ funext fun i ↦ Set.Icc.convexComb_zero (y i) (cubeStretch (y i))
    have e1 : ∀ y : N → I,
        (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) 1) = fun i ↦ cubeStretch (y i) :=
      fun y ↦ funext fun i ↦ Set.Icc.convexComb_one (y i) (cubeStretch (y i))
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) t) ∈ Cube.boundary N := by
      rintro t y ⟨i, hi⟩
      have e : ∀ c : I, y i = c → cubeStretch c = c →
          Set.Icc.convexComb (y i) (cubeStretch (y i)) t = c := by
        intro c h h'
        rw [h, h', Set.Icc.convexComb_eq]
      exact ⟨i, hi.imp (fun h ↦ e 0 h cubeStretch_zero) fun h ↦ e 1 h cubeStretch_one⟩
    exact homotopicRel_mk (fun z ↦ f fun i ↦ Set.Icc.convexComb (z.2 i) (cubeStretch (z.2 i)) z.1)
      (f.1.continuous.comp hc) (fun y ↦ congrArg (fun w : N → I ↦ f w) (e0 y))
      (fun y ↦ congrArg (fun w : N → I ↦ f w) (e1 y))
      fun t y hy ↦ (f.2 _ (e2 t y hy)).trans (f.2 y hy).symm
  -- then run through the deformation, less and less far towards the boundary
  have s2 : f₁.HomotopicRel f₂ (Cube.boundary N) := by
    have hc : Continuous fun z : I × (N → I) ↦
        (Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1, fun i ↦ cubeStretch (z.2 i)) := by
      have ha : Continuous fun z : I × (N → I) ↦ Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1 :=
        Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk ((hw.comp continuous_snd).prodMk continuous_fst))
      exact ha.prodMk (hs.comp continuous_snd)
    have e0 : ∀ y : N → I,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) 0, fun i ↦ cubeStretch (y i)) =
        f fun i ↦ cubeStretch (y i) := by
      intro y
      rw [Set.Icc.convexComb_zero, h0]
    have e1 : ∀ y : N → I,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) 1, fun i ↦ cubeStretch (y i)) =
        F (cubeWeight y, 0) := by
      intro y
      rw [Set.Icc.convexComb_one]
      rcases cubeStretch_mem_boundary_or y with hy | hy
      · exact hF _ _ hy
      · rw [hy]
        exact h1 _
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) t, fun i ↦ cubeStretch (y i)) =
          f fun i ↦ cubeStretch (y i) := by
      intro t y hy
      rw [cubeWeight_eq_zero hy, Set.Icc.convexComb_eq, h0]
    exact homotopicRel_mk
      (fun z ↦ F (Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1, fun i ↦ cubeStretch (z.2 i)))
      (F.continuous.comp hc) e0 e1 e2
  -- what is left runs along the path of the boundary and back
  have s3 : f₂.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary N) := by
    have hc : Continuous fun z : I × (N → I) ↦
        (Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1, (0 : N → I)) := by
      have ha : Continuous fun z : I × (N → I) ↦ Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1 :=
        Set.Icc.continuous_convexComb_prod.comp
          ((hw.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
      exact ha.prodMk continuous_const
    have e0 : ∀ y : N → I,
        F (Set.Icc.convexComb (cubeWeight y) (0 : I) 0, 0) = F (cubeWeight y, 0) := by
      intro y
      rw [Set.Icc.convexComb_zero]
    have e1 : ∀ y : N → I, F (Set.Icc.convexComb (cubeWeight y) (0 : I) 1, 0) = x := by
      intro y
      rw [Set.Icc.convexComb_one, h0]
      exact f.2 0 hz
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        F (Set.Icc.convexComb (cubeWeight y) (0 : I) t, 0) = F (cubeWeight y, 0) := by
      intro t y hy
      rw [cubeWeight_eq_zero hy, Set.Icc.convexComb_eq]
    exact homotopicRel_mk (fun z ↦ F (Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1, 0))
      (F.continuous.comp hc) e0 e1 e2
  exact (s1.trans s2).trans s3

/-- The same, with the deformation given as a homotopy through maps with a property. -/
theorem homotopic_const_of_homotopicWith [Finite N] [Nonempty N] {x c : X} (f : GenLoop N X x)
    (h : f.1.HomotopicWith (ContinuousMap.const _ c)
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0) : GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨F⟩ := h
  exact homotopic_const_of_sweep f F.toContinuousMap (fun y ↦ F.apply_zero y)
    (fun y ↦ (F.apply_one y).trans (F.apply_one 0).symm) fun t y hy ↦ F.prop t y hy

/-! ## Homotopy equivalences and contractible spaces -/

/-- Let the identity of `X` be homotopic to a map that factors through `E`.  If all maps of the cube
into `E` are null-homotopic, then so are all maps into `X`. -/
theorem homotopic_const_of_dominated [Finite N] [Nonempty N] (u : C(E, X)) (v : C(X, E))
    (huv : (ContinuousMap.id X).Homotopic (u.comp v)) {x : X}
    (h : ∀ g : GenLoop N E (v x), GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X x) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨H⟩ := huv
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have hf : ∀ y ∈ Cube.boundary N, f y = f 0 := fun y hy ↦ (f.2 y hy).trans (f.2 0 hz).symm
  have hv : ∀ y ∈ Cube.boundary N, v.comp f.1 y = v x := fun y hy ↦ congrArg v (f.2 y hy)
  have hL : (v.comp f.1).HomotopicRel (ContinuousMap.const _ (v x)) (Cube.boundary N) :=
    h ⟨v.comp f.1, hv⟩
  obtain ⟨L⟩ := hL
  have hL' : ∀ t : I, ∀ y ∈ Cube.boundary N, L (t, y) = v x := fun t y hy ↦
    (L.eq_fst t hy).trans (hv y hy)
  have s1 : f.1.HomotopicWith (u.comp (v.comp f.1))
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0 :=
    ⟨{  toFun := fun z ↦ H (z.1, f z.2)
        continuous_toFun :=
          H.continuous.comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))
        map_zero_left := fun y ↦ H.apply_zero (f y)
        map_one_left := fun y ↦ H.apply_one (f y)
        prop' := fun t y hy ↦ congrArg (fun a ↦ H (t, a)) (hf y hy) }⟩
  have s2 : (u.comp (v.comp f.1)).HomotopicWith (ContinuousMap.const _ (u (v x)))
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0 :=
    ⟨{  toFun := fun z ↦ u (L z)
        continuous_toFun := u.continuous.comp L.continuous
        map_zero_left := fun y ↦ congrArg u (L.apply_zero y)
        map_one_left := fun y ↦ congrArg u (L.apply_one y)
        prop' := fun t y hy ↦ congrArg u ((hL' t y hy).trans (hL' t 0 hz).symm) }⟩
  exact homotopic_const_of_homotopicWith f (s1.trans s2)

/-- In a contractible space all maps of the cube are null-homotopic relative to the boundary. -/
theorem homotopic_const_of_contractible [Finite N] [Nonempty N] [ContractibleSpace X] {x : X}
    (f : GenLoop N X x) : GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨c, hc⟩ := id_nullhomotopic X
  refine homotopic_const_of_dominated (E := Unit) (ContinuousMap.const _ c)
    (ContinuousMap.const _ ()) hc (fun g ↦ ?_) f
  have e : g = GenLoop.const := Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  exact (congrArg (GenLoop.Homotopic g) e).mp (GenLoop.Homotopic.refl g)

/-! ## The statements about all degrees -/

/-- The homotopy groups in degree at least two vanish, for every base point. -/
def HigherHomotopyTrivial (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : X, Subsingleton (HomotopyGroup.Pi k X x)

namespace HigherHomotopyTrivial

/-- If a covering space of `X` has trivial homotopy groups in degree at least two, then so has
`X`. -/
theorem of_isCoveringMap {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (h : HigherHomotopyTrivial E) : HigherHomotopyTrivial X := by
  intro k hk x
  obtain ⟨e, rfl⟩ := hs x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_isCoveringMap hp e (subsingleton_homotopyGroup_iff.1 (h k hk e)))

/-- If `X` has trivial homotopy groups in degree at least two, then so has every covering space. -/
theorem of_isCoveringMap_base {p : E → X} (hp : IsCoveringMap p) (h : HigherHomotopyTrivial X) :
    HigherHomotopyTrivial E := by
  intro k hk e
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_isCoveringMap_base hp e (subsingleton_homotopyGroup_iff.1 (h k hk (p e))))

/-- If the identity of `X` is homotopic to a map that factors through `E`, then the property passes
from `E` to `X`. -/
theorem of_dominated (u : C(E, X)) (v : C(X, E))
    (huv : (ContinuousMap.id X).Homotopic (u.comp v)) (h : HigherHomotopyTrivial E) :
    HigherHomotopyTrivial X := by
  intro k hk x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_dominated u v huv (subsingleton_homotopyGroup_iff.1 (h k hk (v x))))

/-- The property passes along homotopy equivalences. -/
theorem of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv E X) (h : HigherHomotopyTrivial E) :
    HigherHomotopyTrivial X :=
  of_dominated e.toFun e.invFun e.right_inv.symm h

variable (X) in
/-- Contractible spaces have the property. -/
theorem of_contractible [ContractibleSpace X] : HigherHomotopyTrivial X := by
  intro k hk x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2 homotopic_const_of_contractible

end HigherHomotopyTrivial

/-- Let `E` be connected, with vanishing homotopy groups in degree at least two.  If `E` is a
covering space of `X`, then `X` is aspherical: it is connected and its homotopy groups in degree at
least two vanish. -/
theorem connectedSpace_and_higherHomotopyTrivial [ConnectedSpace E] (h : HigherHomotopyTrivial E)
    {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  ⟨hs.connectedSpace hp.continuous, HigherHomotopyTrivial.of_isCoveringMap hp hs h⟩

/-- The same for the quotient by a group action whose translates of small open sets are disjoint. -/
theorem connectedSpace_and_higherHomotopyTrivial_of_action [ConnectedSpace E]
    (h : HigherHomotopyTrivial E) {G : Type*} [Group G] [MulAction G E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) : ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  connectedSpace_and_higherHomotopyTrivial h hp.isCoveringMap hp.surjective

/-- A space with a contractible covering space is aspherical. -/
theorem connectedSpace_and_higherHomotopyTrivial_of_contractible [ContractibleSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  connectedSpace_and_higherHomotopyTrivial (HigherHomotopyTrivial.of_contractible E) hp hs

end

end GroupApproximation.Aspherical

import GroupApproximation.Aspherical.FanChart
import GroupApproximation.Aspherical.ReflectedPiece
import GroupApproximation.Aspherical.WCorner

/-!
# The ball, reflected in its mirrors, is a closed connected manifold

Let `Ball` be the set of the points `x` of the space of a complete fan in `ℝ^I` with `‖x‖ ≤ 1`.  Its
mirrors lie in the boundary `‖x‖ = 1`.

* `Reflected.pathConnectedSpace`: a reflected space is path connected if the space is, and no mirror is
  empty.
* `Sphere.cornerAt_Ball`: at every point the ball is a corner of `ℝ^I`, and the walls are its mirrors.
* `Sphere.compactSpace_ballReflected`, `Sphere.pathConnectedSpace_ballReflected`,
  `Sphere.nonempty_chartedSpace_ballReflected`: the reflected ball is a closed connected manifold.
-/

namespace GroupApproximation.Aspherical

open Set Topology

noncomputable section

/-! ## Paths in a reflected space -/

section Connected

variable {W J : Type*} [TopologicalSpace W] {F : J → Set W}

/-- Two points over the same point `x` of `W` are joined if they differ only at mirrors that contain `x`. -/
theorem Reflected.joined_over {x : W} {a b : J → ℝ} (ha : (x, a) ∈ Reflected F) (hb : (x, b) ∈ Reflected F)
    (h : ∀ j, x ∈ F j ∨ a j = b j) :
    Joined (⟨(x, a), ha⟩ : Reflected F) (⟨(x, b), hb⟩ : Reflected F) := by
  have hm : ∀ t : unitInterval, (x, fun j ↦ (1 - (t : ℝ)) * a j + (t : ℝ) * b j) ∈ Reflected F := by
    intro t j
    show (x ∈ F j ∧ abs ((1 - (t : ℝ)) * a j + (t : ℝ) * b j) ≤ 1) ∨
      abs ((1 - (t : ℝ)) * a j + (t : ℝ) * b j) = 1
    rcases h j with h | h
    · have h1 : -1 ≤ a j ∧ a j ≤ 1 := abs_le.1 (Reflected.abs_le_one (⟨(x, a), ha⟩ : Reflected F) j)
      have h2 : -1 ≤ b j ∧ b j ≤ 1 := abs_le.1 (Reflected.abs_le_one (⟨(x, b), hb⟩ : Reflected F) j)
      have h3 : 0 ≤ (t : ℝ) := t.2.1
      have h4 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h5 := mul_nonneg h4 (neg_le_iff_add_nonneg.1 h1.1)
      have h6 := mul_nonneg h3 (neg_le_iff_add_nonneg.1 h2.1)
      have h7 := mul_nonneg h4 (sub_nonneg.2 h1.2)
      have h8 := mul_nonneg h3 (sub_nonneg.2 h2.2)
      exact Or.inl ⟨h, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
    · have e : (1 - (t : ℝ)) * a j + (t : ℝ) * b j = a j := by
        rw [← h]
        ring
      rw [e]
      exact ha j
  refine ⟨⟨⟨fun t ↦ ⟨_, hm t⟩, ?_⟩, ?_, ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun j ↦
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))) _
  · refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    show (1 - (0 : ℝ)) * a j + (0 : ℝ) * b j = a j
    ring
  · refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    show (1 - (1 : ℝ)) * a j + (1 : ℝ) * b j = b j
    ring

/-- In one of the copies of `W` all points are joined. -/
theorem Reflected.joined_along [PathConnectedSpace W] {a : J → ℝ} (ha : ∀ j, abs (a j) = 1) (x y : W) :
    Joined (⟨(x, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F)
      (⟨(y, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F) := by
  have h : Continuous fun z : W ↦ (⟨(z, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact ⟨(PathConnectedSpace.somePath x y).map h⟩

/-- **The reflected space is path connected** if the space is, and no mirror is empty. -/
theorem Reflected.pathConnectedSpace [PathConnectedSpace W] [Finite J] (hF : ∀ j, (F j).Nonempty) :
    PathConnectedSpace (Reflected F) := by
  classical
  cases nonempty_fintype J
  obtain ⟨x₁⟩ : Nonempty W := PathConnectedSpace.nonempty
  have h1 : ∀ j : J, abs ((1 : J → ℝ) j) = 1 := fun _ ↦ abs_one
  have key : ∀ (s : Finset J) (x : W) (a : J → ℝ) (ha : ∀ j, abs (a j) = 1), (∀ j, j ∉ s → a j = 1) →
      Joined (⟨(x, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F)
        (⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩ : Reflected F) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x a ha h
      obtain rfl : a = 1 := funext fun j ↦ h j (Finset.notMem_empty j)
      exact Reflected.joined_along ha x x₁
    | insert i s _ ih =>
      intro x a ha h
      obtain ⟨y, hy⟩ := hF i
      have hb : ∀ j, abs (Function.update a i 1 j) = 1 := by
        intro j
        by_cases e : j = i
        · rw [e, Function.update_self]
          exact abs_one
        · rw [Function.update_of_ne e]
          exact ha j
      refine ((Reflected.joined_along ha x y).trans (Reflected.joined_over _ (fun j ↦ Or.inr (hb j))
        fun j ↦ ?_)).trans (ih y _ hb fun j hj ↦ ?_)
      · by_cases e : j = i
        · refine Or.inl ?_
          rw [e]
          exact hy
        · exact Or.inr (Function.update_of_ne e _ _).symm
      · by_cases e : j = i
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h j fun h' ↦ (Finset.mem_insert.1 h').elim e hj
  have all : ∀ m : Reflected F, Joined m (⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩ : Reflected F) := by
    rintro ⟨⟨x, a⟩, hm⟩
    obtain ⟨b, hb, hab⟩ : ∃ b : J → ℝ, (∀ j, abs (b j) = 1) ∧ ∀ j, abs (a j) = 1 → a j = b j := by
      refine ⟨fun j ↦ if abs (a j) = 1 then a j else 1, fun j ↦ ?_, fun j h ↦ (if_pos h).symm⟩
      show abs (if abs (a j) = 1 then a j else 1) = 1
      split_ifs with h
      · exact h
      · exact abs_one
    refine (Reflected.joined_over hm (fun j ↦ Or.inr (hb j)) fun j ↦ ?_).trans
      (key Finset.univ x b hb fun j hj ↦ absurd (Finset.mem_univ j) hj)
    exact (hm j).imp (fun h ↦ h.1) (hab j)
  exact ⟨⟨⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩⟩, fun m m' ↦ (all m).trans (all m').symm⟩

end Connected

/-! ## The ball -/

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

theorem stable_cone : HalfCube.Stable (CliqueCone S.H) where
  nonneg _ hx := hx.1
  shrink _ hx _ h0 h1 _ := ⟨h0, fun v w hvw ha ↦ (hx.2 v w hvw ha).imp (h1 v) (h1 w)⟩

/-- The space of the fan is `ℝ^I`. -/
theorem cone_euclid [Fintype I] : Nonempty (CliqueCone S.H ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I))) := by
  have h : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card I))) := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
  exact ⟨S.fanHomeo.trans (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph⟩

theorem isCompact_Ball : IsCompact S.Ball :=
  (isCompact_Icc : IsCompact (Icc (0 : S.U → ℝ) 1)).of_isClosed_subset S.isClosed_Ball
    fun _ hx ↦ ⟨fun v ↦ hx.1.1 v, fun v ↦ hx.2 v⟩

theorem zero_mem_Ball : (0 : S.U → ℝ) ∈ S.Ball :=
  ⟨⟨fun _ ↦ le_rfl, fun _ _ _ _ ↦ Or.inl rfl⟩, fun _ ↦ zero_le_one⟩

/-- The straight line from `0` to a point of the ball lies in the ball. -/
theorem smul_mem_Ball {x : S.U → ℝ} (hx : x ∈ S.Ball) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a • x ∈ S.Ball :=
  ⟨S.cone_smul_mem hx.1 h0, fun v ↦ mul_le_one₀ h1 (hx.1.1 v) (hx.2 v)⟩

theorem contractibleSpace_Ball : ContractibleSpace S.Ball :=
  StarConvex.contractibleSpace (starConvex_zero_iff.2 fun _ hx _ h0 h1 ↦ S.smul_mem_Ball hx h0 h1)
    ⟨0, S.zero_mem_Ball⟩

/-- Inside, the ball is an open piece of the space of the fan. -/
theorem exists_inside_Ball (x₀ : S.Ball) (h : ‖x₀.1‖ < 1) :
    ∃ e : OpenPartialHomeomorph S.Ball (CliqueCone S.H), x₀ ∈ e.source ∧ ∀ x ∈ e.source, ‖x.1‖ < 1 := by
  have hU : IsOpen {x : S.U → ℝ | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
  obtain ⟨e, h1, -, h3⟩ := Looks.exists_ofSets (A := S.Ball) (B := CliqueCone S.H) hU hU
    (f := fun x ↦ x) (g := fun x ↦ x) continuousOn_id continuousOn_id (fun _ hx _ _ ↦ hx.1)
    (fun x hx hx' _ ↦ ⟨hx, fun v ↦ (HalfCube.coord_le_norm hx.1 v).trans (show ‖x‖ < 1 from hx').le⟩)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) x₀ h ⟨x₀.1, x₀.2.1⟩ rfl h
  exact ⟨e, h1, fun x hx ↦ (h3 x hx).1⟩

variable [Nonempty V]

/-- The mirrors of the ball. -/
abbrev ballWall (r : S.BallMirror) : Set S.Ball := {x | S.mir r.1 x.1 = 0}

theorem isClosed_ballWall (r : S.BallMirror) : IsClosed (S.ballWall r) :=
  isClosed_eq ((HalfCube.continuous_mir r.1).comp continuous_subtype_val) continuous_const

theorem ballWall_nonempty (r : S.BallMirror) : (S.ballWall r).Nonempty := by
  obtain ⟨r, x, hx, h⟩ := r
  exact ⟨⟨x, hx⟩, h⟩

/-- **The ball has corner coordinates at every point**, and the walls are its mirrors. -/
theorem cornerAt_Ball [Fintype I] (x₀ : S.Ball) : CornerAt (Fintype.card I) S.ballWall x₀ := by
  classical
  obtain ⟨c⟩ := S.cone_euclid
  have hle : ∀ x : S.Ball, ‖x.1‖ ≤ 1 := fun x ↦ S.norm_le_one x.2
  rcases (hle x₀).lt_or_eq with h | h
  · -- inside
    obtain ⟨e, h1, h2⟩ := S.exists_inside_Ball x₀ h
    refine CornerAt.of_inside (e.trans c.toOpenPartialHomeomorph) (fun x hx r hr ↦ ?_) ?_
    · rw [OpenPartialHomeomorph.trans_source] at hx
      exact (h2 x hx.1).ne ((HalfCube.mir_eq_zero_iff (hle x) r.1).1 hr).1
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨h1, mem_univ _⟩
  · -- at the boundary
    have h0 : ∀ v, 0 ≤ x₀.1 v := x₀.2.1.1
    obtain ⟨s, hs⟩ : ∃ s : Finset (HalfCube.Cell S.U), ∀ r, r ∈ s ↔ S.mir r x₀.1 = 0 :=
      ⟨Finset.univ.filter fun r ↦ S.mir r x₀.1 = 0, fun r ↦ by simp⟩
    haveI : Nonempty s := by
      obtain ⟨r, hr⟩ := HalfCube.exists_iSup x₀.1
      exact ⟨⟨r, (hs r).2 ((HalfCube.mir_eq_zero_iff h.le r).2 ⟨h, hr⟩)⟩⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : s → S.BallMirror, ∀ r, (κ r).1 = r.1 :=
      ⟨fun r ↦ ⟨r.1, x₀.1, x₀.2, (hs r.1).1 r.2⟩, fun _ ↦ rfl⟩
    have hinj : Function.Injective κ := fun r r' e ↦ Subtype.ext (by rw [← hκ r, ← hκ r', e])
    obtain ⟨hN, hsg⟩ := HalfCube.near_of_norm_eq_one s h0 h hs
    obtain ⟨E, hE, -, hE'⟩ := HalfCube.exists_beyond s S.stable_cone ⟨x₀.1, x₀.2.1, hN, hsg⟩
    let i : S.Ball → CliqueCone S.H := fun x ↦ ⟨x.1, x.2.1⟩
    have hi : IsEmbedding i :=
      IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
    refine CornerAt.of_half hi E hinj (fun y hy ↦ ?_) (fun x hx r ↦ ?_) (fun x hx j hj ↦ ?_) (fun o ↦ ?_) hE
    · have h5 : y ∈ range i ↔ ‖(y : S.U → ℝ)‖ ≤ 1 := by
        refine ⟨?_, fun h' ↦ ⟨⟨y.1, y.2, fun v ↦ (HalfCube.coord_le_norm y.2.1 v).trans h'⟩, rfl⟩⟩
        rintro ⟨x, rfl⟩
        exact hle x
      rw [(hE' y hy).2]
      exact h5.trans (HalfCube.norm_le_one_iff s y.1)
    · obtain ⟨h5, h6⟩ := hE' _ hx
      have h7 : S.mir (κ r).1 x.1 = (E (i x)).1 r := by
        rw [hκ r]
        exact (HalfCube.mir_eq_sg s h5 r).trans (congrFun h6 r).symm
      show S.mir (κ r).1 x.1 = 0 ↔ (E (i x)).1 r = 0
      rw [h7]
    · have h8 : HalfCube.mir j.1 x.1 = 0 := hj
      have h6 : j.1 ∈ s := HalfCube.mem_of_mir_eq_zero s (hE' _ hx).1 (hle x) h8
      exact ⟨⟨j.1, h6⟩, Subtype.ext (hκ _)⟩
    · obtain ⟨E', h5, h6, -⟩ := HalfCube.exists_beyond s S.stable_cone o
      have L1 : Looks (⟨o.1, o.2.1⟩ : CliqueCone S.H) ((0 : s → ℝ), o) := ⟨E', h5, h6⟩
      obtain ⟨e, he, -⟩ := L1.symm.trans (Looks.ofHomeo c _)
      exact ⟨e, he⟩

/-! ## The reflected ball -/

theorem compactSpace_ballReflected : CompactSpace (Reflected S.ballWall) := by
  haveI : CompactSpace S.Ball := isCompact_iff_compactSpace.1 S.isCompact_Ball
  exact compactSpace_reflected S.isClosed_ballWall

theorem pathConnectedSpace_ballReflected : PathConnectedSpace (Reflected S.ballWall) := by
  haveI := S.contractibleSpace_Ball
  exact Reflected.pathConnectedSpace S.ballWall_nonempty

/-- **The reflected ball is a manifold**, and its dimension is the number of elements of `I`. -/
theorem nonempty_chartedSpace_ballReflected [Fintype I] :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card I))) (Reflected S.ballWall)) :=
  nonempty_chartedSpace_reflected S.cornerAt_Ball

end Sphere

end

end GroupApproximation.Aspherical

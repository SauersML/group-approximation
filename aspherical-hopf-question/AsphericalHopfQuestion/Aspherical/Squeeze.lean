/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ReflectedBall

/-!
# Squeezing the boundary of the ball into the mirrors

The mirror of a cell `r` consists of the points of the boundary at which the weight of `r` is the largest
one.  Let `U r` be the larger open set of the points at which the weight of `r` is nearly the largest one.
There is a map `q` of the boundary to itself, homotopic to the identity, that takes each `U r` into the
mirror of `r` (`HalfCube.exists_squeeze`, and `Sphere.exists_squeeze` for the ball of a complete fan whose
graph has at least one vertex).

The map cuts all weights off a little below the largest one and divides them by their sum.  Then all
weights that were nearly the largest are equal and the largest.  The point moves to the new weights by
`HalfCube.move`.  This keeps the coordinates `0` and `1` and the coordinates in `[1/5, 4/5]`, so the point
stays in the boundary and in every stable set.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

namespace HalfCube

variable {G : Type*} [Fintype G]

/-! ## The new weights -/

/-- The part of `K` in the boundary. -/
def Rim (K : Set (G → ℝ)) : Set (G → ℝ) := {x | x ∈ K ∧ ‖x‖ = 1}

variable [Nonempty G]

theorem cellWt_of_one {x : G → ℝ} (h : ‖x‖ = 1) (r : Cell G) : cellWt r x = wt r (sc x) := by
  unfold cellWt
  rw [stretch_of_one h]

/-- The largest weight. -/
def topWt (x : G → ℝ) : ℝ := ⨆ r, cellWt r x

theorem continuous_topWt : Continuous fun x : G → ℝ ↦ topWt x := by
  have e : (fun x : G → ℝ ↦ topWt x) =
      fun x ↦ mir (fun _ ↦ Val.v0) x + cellWt (fun _ ↦ Val.v0) x - (1 - ‖x‖) := by
    funext x
    unfold topWt mir
    ring
  rw [e]
  exact ((continuous_mir _).add (continuous_cellWt _)).sub (continuous_const.sub continuous_norm)

variable [DecidableEq G]

/-- Half of the smallest value that the largest weight can have on the boundary. -/
def tol (G : Type*) [Fintype G] [DecidableEq G] : ℝ := 1 / (2 * (Fintype.card (Cell G) : ℝ))

omit [Nonempty G] in
theorem tol_pos : 0 < tol G := by
  haveI : Nonempty (Cell G) := ⟨fun _ ↦ Val.v0⟩
  exact one_div_pos.2 (mul_pos two_pos (Nat.cast_pos.2 Fintype.card_pos))

theorem tol_lt_topWt {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ‖x‖ = 1) : tol G < topWt x := by
  haveI : Nonempty (Cell G) := ⟨fun _ ↦ Val.v0⟩
  have h2 : (0 : ℝ) < (Fintype.card (Cell G) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h3 : ∑ r : Cell G, cellWt r x = 1 := sum_cellWt h0 (by rw [h1]; norm_num)
  have h4 : ∑ r : Cell G, cellWt r x ≤ (Fintype.card (Cell G) : ℝ) * topWt x := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (topWt x) fun r _ ↦ cellWt_le_iSup r x).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]
  rw [h3] at h4
  unfold tol
  rw [div_lt_iff₀ (mul_pos two_pos h2)]
  nlinarith

/-- The weights, cut off a little below the largest one. -/
def capWt (x : G → ℝ) (r : Cell G) : ℝ := min (cellWt r x) (topWt x - tol G)

/-- The new weights: cut off, and divided by the sum. -/
def newWt (x : G → ℝ) (r : Cell G) : ℝ := capWt x r / ∑ r', capWt x r'

/-- From the old weights to the new ones on a straight line. -/
def mixWt (t : ℝ) (x : G → ℝ) (r : Cell G) : ℝ := (1 - t) * cellWt r x + t * newWt x r

theorem capWt_nonneg {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ‖x‖ = 1) (r : Cell G) : 0 ≤ capWt x r :=
  le_min (cellWt_nonneg r x) (sub_nonneg.2 (tol_lt_topWt h0 h1).le)

theorem sum_capWt_pos {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ‖x‖ = 1) : 0 < ∑ r, capWt x r := by
  obtain ⟨r, hr⟩ := exists_iSup x
  have h2 : cellWt r x = topWt x := hr
  have h3 := tol_lt_topWt h0 h1
  refine Finset.sum_pos' (fun r' _ ↦ capWt_nonneg h0 h1 r') ⟨r, Finset.mem_univ r, ?_⟩
  show 0 < min (cellWt r x) (topWt x - tol G)
  rw [h2]
  exact lt_min ((tol_pos (G := G)).trans h3) (sub_pos.2 h3)

/-- The point can be moved to these weights. -/
theorem adm_mixWt {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ‖x‖ = 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Adm x (mixWt t x) where
  nonneg r := add_nonneg (mul_nonneg (sub_nonneg.2 t1) (cellWt_nonneg r x))
    (mul_nonneg t0 (div_nonneg (capWt_nonneg h0 h1 r) (sum_capWt_pos h0 h1).le))
  sum_one := by
    have h2 : ∑ r : Cell G, cellWt r x = 1 := sum_cellWt h0 (by rw [h1]; norm_num)
    have h3 : ∑ r : Cell G, newWt x r = 1 := by
      unfold newWt
      rw [← Finset.sum_div, div_self (sum_capWt_pos h0 h1).ne']
    show ∑ r : Cell G, ((1 - t) * cellWt r x + t * newWt x r) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]
    ring
  supp r hr := by
    rw [← cellWt_of_one h1 r]
    refine lt_of_le_of_ne (cellWt_nonneg r x) fun h ↦ hr ?_
    have h2 : capWt x r = 0 := by
      show min (cellWt r x) (topWt x - tol G) = 0
      rw [← h]
      exact min_eq_left (sub_nonneg.2 (tol_lt_topWt h0 h1).le)
    show (1 - t) * cellWt r x + t * (capWt x r / ∑ r', capWt x r') = 0
    rw [h2, ← h, zero_div, mul_zero, mul_zero, add_zero]

/-! ## The move -/

omit [Nonempty G] [DecidableEq G] in
theorem inCube_of_mem {K : Set (G → ℝ)} (hK : Stable K) {x : G → ℝ} (hx : x ∈ Rim K) : InCube x :=
  fun v ↦ ⟨hK.nonneg x hx.1 v, (coord_le_norm (hK.nonneg x hx.1) v).trans hx.2.le⟩

/-- A move keeps the boundary of a stable set. -/
theorem move_mem {K : Set (G → ℝ)} (hK : Stable K) {x : G → ℝ} (hx : x ∈ Rim K) {w : Cell G → ℝ}
    (hw : Adm x w) : move x w ∈ Rim K := by
  have hc := inCube_of_mem hK hx
  obtain ⟨v, hv⟩ := exists_norm (hK.nonneg x hx.1)
  exact ⟨hK.shrink x hx.1 _ (fun v ↦ (move_unit hc hw v).1) (fun v h ↦ move_of_zero hc hw h)
    fun v h h' ↦ move_of_two hc hw (scale_eq_two_iff.2 ⟨h, h'⟩),
    norm_eq_of (fun v ↦ (move_unit hc hw v).1) (fun v ↦ (move_unit hc hw v).2)
      (move_of_one hc hw (hv.trans hx.2))⟩

theorem cellWt_move {K : Set (G → ℝ)} (hK : Stable K) {x : G → ℝ} (hx : x ∈ Rim K) {w : Cell G → ℝ}
    (hw : Adm x w) (r : Cell G) : cellWt r (move x w) = w r :=
  (cellWt_of_one (move_mem hK hx hw).2 r).trans (wt_move (inCube_of_mem hK hx) hw r)

/-- **The boundary of a stable set can be squeezed into the mirrors.**  At the time `0` the homotopy `H` is
the identity, and at the time `1` it takes the open set `U r` into the mirror of `r`. -/
theorem exists_squeeze {K : Set (G → ℝ)} (hK : Stable K) :
    ∃ (U : Cell G → Set (Rim K)) (H : C(unitInterval × Rim K, Rim K)), (∀ r, IsOpen (U r)) ∧
      (∀ x, ∃ r, x ∈ U r ∧ mir r x.1 = 0) ∧ (∀ x, H (0, x) = x) ∧
        ∀ r, ∀ x ∈ U r, mir r (H (1, x)).1 = 0 := by
  have h0 : ∀ x : Rim K, ∀ v, 0 ≤ x.1 v := fun x ↦ hK.nonneg x.1 x.2.1
  have hA : ∀ (t : unitInterval) (x : Rim K), Adm x.1 (mixWt (t : ℝ) x.1) := fun t x ↦
    adm_mixWt (h0 x) x.2.2 t.2.1 t.2.2
  have c1 : Continuous fun p : unitInterval × Rim K ↦ (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  have c2 : Continuous fun p : unitInterval × Rim K ↦ p.2.1 := continuous_subtypeVal.comp continuous_snd
  have c3 : ∀ r, Continuous fun p : unitInterval × Rim K ↦ capWt p.2.1 r := fun r ↦
    ((continuous_cellWt r).comp c2).min ((continuous_topWt.comp c2).sub continuous_const)
  have c4 : Continuous fun p : unitInterval × Rim K ↦ move p.2.1 (mixWt (p.1 : ℝ) p.2.1) := by
    refine continuous_move.comp (c2.prodMk (continuous_pi fun r ↦ ?_))
    exact ((continuous_const.sub c1).mul ((continuous_cellWt r).comp c2)).add
      (c1.mul ((c3 r).div (continuous_finsetSum _ fun r' _ ↦ c3 r') fun p ↦
        (sum_capWt_pos (h0 p.2) p.2.2.2).ne'))
  refine ⟨fun r ↦ {x | topWt x.1 - tol G < cellWt r x.1},
    ⟨fun p ↦ ⟨_, move_mem hK p.2.2 (hA p.1 p.2)⟩, c4.subtype_mk _⟩, fun r ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun r x hx ↦ ?_⟩
  · exact isOpen_lt ((continuous_topWt.comp continuous_subtypeVal).sub continuous_const)
      ((continuous_cellWt r).comp continuous_subtypeVal)
  · obtain ⟨r, hr⟩ := exists_iSup x.1
    have h2 : cellWt r x.1 = topWt x.1 := hr
    refine ⟨r, ?_, (mir_eq_zero_iff x.2.2.le r).2 ⟨x.2.2, hr⟩⟩
    show topWt x.1 - tol G < cellWt r x.1
    rw [h2]
    exact sub_lt_self _ tol_pos
  · refine Subtype.ext ?_
    have e : mixWt ((0 : unitInterval) : ℝ) x.1 = fun r ↦ wt r (sc x.1) := by
      funext r
      show (1 - (0 : ℝ)) * cellWt r x.1 + (0 : ℝ) * newWt x.1 r = wt r (sc x.1)
      rw [← cellWt_of_one x.2.2 r]
      ring
    show move x.1 (mixWt ((0 : unitInterval) : ℝ) x.1) = x.1
    rw [e]
    exact move_self (inCube_of_mem hK x.2)
  · have hx' : topWt x.1 - tol G < cellWt r x.1 := hx
    have h2 : ‖move x.1 (mixWt ((1 : unitInterval) : ℝ) x.1)‖ = 1 := (move_mem hK x.2 (hA 1 x)).2
    have h3 : ∀ r', cellWt r' (move x.1 (mixWt ((1 : unitInterval) : ℝ) x.1)) =
        capWt x.1 r' / ∑ r'', capWt x.1 r'' := by
      intro r'
      refine (cellWt_move hK x.2 (hA 1 x) r').trans ?_
      show (1 - (1 : ℝ)) * cellWt r' x.1 + (1 : ℝ) * newWt x.1 r' = newWt x.1 r'
      ring
    haveI : Nonempty (Cell G) := ⟨r⟩
    show mir r (move x.1 (mixWt ((1 : unitInterval) : ℝ) x.1)) = 0
    refine (mir_eq_zero_iff h2.le r).2 ⟨h2, le_antisymm (cellWt_le_iSup r _) (ciSup_le fun r' ↦ ?_)⟩
    rw [h3 r', h3 r]
    refine div_le_div_of_nonneg_right ?_ (sum_capWt_pos (h0 x) x.2.2).le
    have h4 : capWt x.1 r = topWt x.1 - tol G := min_eq_right hx'.le
    rw [h4]
    exact min_le_right _ _

end HalfCube

/-! ## The ball -/

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Nonempty V]

/-- The union of the mirrors is the boundary `‖x‖ = 1`. -/
theorem mem_walls_iff (x : S.Ball) : x ∈ (⋃ r, S.ballWall r) ↔ ‖x.1‖ = 1 := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨r, hr⟩
    exact ((HalfCube.mir_eq_zero_iff (S.norm_le_one x.2) r.1).1 hr).1
  · intro h
    obtain ⟨r, hr⟩ := HalfCube.exists_iSup x.1
    have h2 : S.mir r x.1 = 0 := (HalfCube.mir_eq_zero_iff h.le r).2 ⟨h, hr⟩
    exact ⟨⟨r, x.1, x.2, h2⟩, h2⟩

/-- **The union of the mirrors of the ball can be squeezed into the mirrors**: it is covered by open sets
`U r`, and a map `q` that is homotopic to the identity takes `U r` into the mirror `r`. -/
theorem exists_squeeze : ∃ (U : S.BallMirror → Set ↥(⋃ r, S.ballWall r))
    (q : C(↥(⋃ r, S.ballWall r), ↥(⋃ r, S.ballWall r))), (∀ r, IsOpen (U r)) ∧ (⋃ r, U r) = univ ∧
      q.Homotopic (ContinuousMap.id _) ∧ ∀ r, ∀ x ∈ U r, (q x : S.Ball) ∈ S.ballWall r := by
  classical
  obtain ⟨U, H, h1, h2, h3, h4⟩ := HalfCube.exists_squeeze S.stable_cone
  -- the union of the mirrors is the part of the cone with norm one
  let a : C(↥(⋃ r, S.ballWall r), HalfCube.Rim (CliqueCone S.H)) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2.1, (S.mem_walls_iff x.1).1 x.2⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  have hb : ∀ y : HalfCube.Rim (CliqueCone S.H), y.1 ∈ S.Ball := fun y ↦
    ⟨y.2.1, fun v ↦ (HalfCube.coord_le_norm y.2.1.1 v).trans y.2.2.le⟩
  let b : C(HalfCube.Rim (CliqueCone S.H), ↥(⋃ r, S.ballWall r)) :=
    ⟨fun y ↦ ⟨⟨y.1, hb y⟩, (S.mem_walls_iff ⟨y.1, hb y⟩).2 y.2.2⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  have hba : ∀ x, b (a x) = x := fun _ ↦ rfl
  let h : C(unitInterval × ↥(⋃ r, S.ballWall r), ↥(⋃ r, S.ballWall r)) :=
    ⟨fun p ↦ b (H (p.1, a p.2)), b.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (a.continuous.comp continuous_snd)))⟩
  refine ⟨fun r ↦ a ⁻¹' U r.1, ⟨fun x ↦ h (1, x), h.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun r ↦ (h1 r.1).preimage a.continuous, ?_, ?_, fun r x hx ↦ h4 r.1 (a x) hx⟩
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    obtain ⟨r, hr, hr'⟩ := h2 (a x)
    exact ⟨⟨r, x.1.1, x.1.2, hr'⟩, hr⟩
  · exact ContinuousMap.Homotopic.symm
      ⟨⟨h, fun x ↦ (congrArg b (h3 (a x))).trans (hba x), fun _ ↦ rfl⟩⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical

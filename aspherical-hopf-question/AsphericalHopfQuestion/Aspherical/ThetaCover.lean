/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ThetaRetract
public import AsphericalHopfQuestion.Aspherical.TorusInduction

/-!
# The covering of `Theta`

`thetaCover`: let the transport of a finite, nonempty voltage graph be full and faithful, and the
complex of cliques aspherical.  Then `Theta` has a covering with the group `Cgrp` that is simply
connected and has no homology in positive degrees.  In it a turn of the circle of `y` lifts to a
conjugate of `t y`, and it contains the covering complex of the graph.

The covering is the space `GaugeAtlas.Total` of the atlas of `Theta`: pairs of a point and an element
of `Cgrp`.  The two lifts are given by formulas, by `GaugeAtlas.continuous_lift`:

* for a turn the function is `gau`, with the number of passages through `-1` as exponent;
* for a point `ξ` of the covering complex it is the group element of the vertex of the support of `ξ`
  that lies over the base vertex (`height`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Filter
open scoped unitInterval

noncomputable section

/-! ## One turn in `Theta` -/

section Circle

theorem exp_eq_circ (s : ℝ) : Complex.exp (2 * Real.pi * s * Complex.I) = circ s := by
  simp only [circ, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem circ_add (s θ : ℝ) : circ (s + θ) = circ s * circ θ := by
  rw [circ, circ, circ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exists_circ {u : ℂ} (hu : ‖u‖ = 1) : ∃ θ : ℝ, circ θ = u := by
  refine ⟨Complex.arg u / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  rw [circ, ← mul_div_assoc, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', h]

theorem norm_circ_mul (s : ℝ) (z : ℂ) : ‖circ s * z‖ = ‖z‖ := by
  rw [norm_mul, norm_circ, one_mul]

theorem dir_circ_mul (s : ℝ) (z : ℂ) : dir (circ s * z) = circ s * dir z := by
  rw [dir, dir, norm_circ_mul, mul_div_assoc]

/-- A number of norm at most `1/2` is not on the boundary of the square. -/
theorem depth_pos {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1 / 2) : 0 < (toPolar z).1 := by
  have hz := norm_dir (ne_zero_of_quarter h1)
  exact div_pos (by linarith [brim_gt hz]) (brim_sub_pos hz)

end Circle

namespace Sphere

section Turn

variable {V J : Type} {G : SimpleGraph V} (S : Sphere G J)

theorem rot_ι (a : V → ℝ) (x : S.U → ℝ) (e : V × Bool) :
    S.rot a x (S.ι e) = coord (circ (a e.1) * S.om e.1 x) e.2 :=
  (S.ι.injective.extend_apply _ _ e).trans
    (congrArg (fun z : ℂ ↦ coord (z * S.om e.1 x) e.2) (exp_eq_circ (a e.1)))

theorem rot_other (a : V → ℝ) (x : S.U → ℝ) {v : S.U} (h : ¬ ∃ e, S.ι e = v) :
    S.rot a x v = x v :=
  Function.extend_apply' _ _ v h

theorem om_rot (a : V → ℝ) (x : S.U → ℝ) (y : V) :
    S.om y (S.rot a x) = circ (a y) * S.om y x :=
  S.om_of_coord fun b ↦ S.rot_ι a x (y, b)

/-- If `‖om y‖ ≤ 1/2`, then both coordinates of the pair are positive. -/
theorem both_ne {x : S.U → ℝ} {y : V} (h : ‖S.om y x‖ ≤ 1 / 2) (b : Bool) :
    x (S.ι (y, b)) ≠ 0 := by
  intro h0
  have h1 : ‖S.om y x‖ ^ 2 = (S.om y x).re ^ 2 + (S.om y x).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ‖S.om y x‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : (S.om y x).re = 1 - x (S.ι (y, true)) - x (S.ι (y, false)) := rfl
  have h4 : (S.om y x).im = x (S.ι (y, true)) - x (S.ι (y, false)) := rfl
  rw [h1, h3, h4] at h2
  cases b
  · rw [h0] at h2
    nlinarith [sq_nonneg (2 * x (S.ι (y, true)) - 1)]
  · rw [h0] at h2
    nlinarith [sq_nonneg (2 * x (S.ι (y, false)) - 1)]

variable [DecidableEq V]

theorem rot_self (y : V) (b : Bool) (s : ℝ) (x : S.U → ℝ) :
    S.rot (Pi.single y s) x (S.ι (y, b)) = coord (circ s * S.om y x) b := by
  have h : S.rot (Pi.single y s) x (S.ι (y, b)) =
      coord (circ ((Pi.single y s : V → ℝ) y) * S.om y x) b := S.rot_ι _ x (y, b)
  rwa [Pi.single_eq_same] at h

theorem om_rot_self (y : V) (s : ℝ) (x : S.U → ℝ) :
    S.om y (S.rot (Pi.single y s) x) = circ s * S.om y x := by
  rw [om_rot, Pi.single_eq_same]

theorem om_rot_ne {y p : V} (h : p ≠ y) (s : ℝ) (x : S.U → ℝ) :
    S.om p (S.rot (Pi.single y s) x) = S.om p x := by
  rw [om_rot, Pi.single_eq_of_ne h, circ_zero, one_mul]

/-- Only the coordinates of the pair of `y` change. -/
theorem rot_eq {y : V} {v : S.U} (h : ∀ b, S.ι (y, b) ≠ v) (s : ℝ) (x : S.U → ℝ) :
    S.rot (Pi.single y s) x v = x v := by
  by_cases hv : ∃ e, S.ι e = v
  · obtain ⟨⟨p, b⟩, rfl⟩ := hv
    have hp : p ≠ y := fun e ↦ h b (by rw [e])
    rw [← S.coord_om (S.rot (Pi.single y s) x) p b, S.om_rot_ne hp, coord_om]
  · exact S.rot_other _ _ hv

theorem rot_mem {x : S.U → ℝ} (hx : x ∈ S.Theta) {y : V} (h : ‖S.om y x‖ ≤ 1 / 2) (s : ℝ) :
    S.rot (Pi.single y s) x ∈ S.Theta := by
  have hnorm : ∀ p, ‖S.om p (S.rot (Pi.single y s) x)‖ = ‖S.om p x‖ := fun p ↦ by
    rw [om_rot, norm_circ_mul]
  have hval : ∀ v, 0 ≤ S.rot (Pi.single y s) x v ∧ S.rot (Pi.single y s) x v ≤ 1 := by
    intro v
    by_cases hv : ∃ b, S.ι (y, b) = v
    · obtain ⟨b, rfl⟩ := hv
      rw [← S.coord_om (S.rot (Pi.single y s) x) y b]
      refine coord_mem ((sqNorm_le _).trans ?_) b
      rw [hnorm]
      linarith
    · rw [S.rot_eq (fun b e ↦ hv ⟨b, e⟩)]
      exact ⟨hx.1.1.1 v, hx.1.2 v⟩
  refine ⟨⟨⟨fun v ↦ (hval v).1, fun v w hvw ha ↦ ?_⟩, fun v ↦ (hval v).2⟩,
    fun p ↦ (hx.2.1 p).trans (hnorm p).ge, ?_⟩
  · by_cases hv : ∃ b, S.ι (y, b) = v
    · obtain ⟨b, rfl⟩ := hv
      by_cases hw : ∃ b', S.ι (y, b') = w
      · obtain ⟨b', rfl⟩ := hw
        exact absurd ((S.full (y, b) (y, b')).2 ⟨fun e ↦ hvw (congrArg S.ι e), Or.inl rfl⟩) ha
      · right
        rw [S.rot_eq fun b e ↦ hw ⟨b, e⟩]
        exact (hx.1.1.2 _ _ hvw ha).resolve_left (S.both_ne h b)
    · by_cases hw : ∃ b', S.ι (y, b') = w
      · obtain ⟨b', rfl⟩ := hw
        left
        rw [S.rot_eq fun b e ↦ hv ⟨b, e⟩]
        exact (hx.1.1.2 _ _ hvw ha).resolve_right (S.both_ne h b')
      · rw [S.rot_eq fun b e ↦ hv ⟨b, e⟩, S.rot_eq fun b e ↦ hw ⟨b, e⟩]
        exact hx.1.1.2 v w hvw ha
  · obtain ⟨p, hp⟩ := hx.2.2
    exact ⟨p, (hnorm p).trans hp⟩

/-- The circle of `y` turns. -/
def turnPath (x : S.Theta) {y : V} (h : ‖S.om y x.1‖ ≤ 1 / 2) : C(ℝ, S.Theta) where
  toFun s := ⟨S.rot (Pi.single y s) x.1, S.rot_mem x.2 h s⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    by_cases hv : ∃ b, S.ι (y, b) = v
    · obtain ⟨b, rfl⟩ := hv
      have e : (fun s : ℝ ↦ S.rot (Pi.single y s) x.1 (S.ι (y, b))) =
          fun s ↦ coord (circ s * S.om y x.1) b := funext fun s ↦ S.rot_self y b s x.1
      rw [e]
      exact (continuous_coord b).comp (continuous_circ.mul continuous_const)
    · have e : (fun s : ℝ ↦ S.rot (Pi.single y s) x.1 v) = fun _ ↦ x.1 v :=
        funext fun s ↦ S.rot_eq (fun b e ↦ hv ⟨b, e⟩) s x.1
      rw [e]
      exact continuous_const

theorem turnPath_zero (x : S.Theta) {y : V} (h : ‖S.om y x.1‖ ≤ 1 / 2) : S.turnPath x h 0 = x := by
  refine Subtype.ext (funext fun v ↦ ?_)
  change S.rot (Pi.single y 0) x.1 v = x.1 v
  by_cases hv : ∃ b, S.ι (y, b) = v
  · obtain ⟨b, rfl⟩ := hv
    rw [rot_self, circ_zero, one_mul]
    exact S.coord_om x.1 y b
  · exact S.rot_eq (fun b e ↦ hv ⟨b, e⟩) 0 x.1

theorem turnPath_one (x : S.Theta) {y : V} (h : ‖S.om y x.1‖ ≤ 1 / 2) : S.turnPath x h 1 = x := by
  refine Subtype.ext (funext fun v ↦ ?_)
  change S.rot (Pi.single y 1) x.1 v = x.1 v
  by_cases hv : ∃ b, S.ι (y, b) = v
  · obtain ⟨b, rfl⟩ := hv
    rw [rot_self, circ_one, one_mul]
    exact S.coord_om x.1 y b
  · exact S.rot_eq (fun b e ↦ hv ⟨b, e⟩) 1 x.1

end Turn

end Sphere

/-! ## The covering complex -/

namespace Voltage

section Cover

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- The vertices of the covering complex. -/
abbrev CoverV (V Γ : Type) [Group Γ] : Type := (⊤ : Subgroup Γ) × (Set.univ : Set V)

/-- The vertex over `z` that is joined to `a`, if `z` is joined to the vertex below `a`. -/
def sheetPt (a : CoverV V Γ) (z : V) : CoverV V Γ :=
  (⟨(a.1 : Γ) * γ.g a.2 z, Subgroup.mem_top _⟩, ⟨z, Set.mem_univ z⟩)

theorem eq_sheetPt {a b : CoverV V Γ} (h : Close (γ.cover ⊤ Set.univ) a b) :
    b = γ.sheetPt a b.2 ∧ Close G (a.2 : V) (b.2 : V) := by
  have main : Close G (a.2 : V) (b.2 : V) → (b.1 : Γ) = (a.1 : Γ) * γ.g a.2 b.2 →
      b = γ.sheetPt a b.2 ∧ Close G (a.2 : V) (b.2 : V) := fun h1 h2 ↦
    ⟨Prod.ext (Subtype.ext h2) rfl, h1⟩
  rcases h with h | h
  · refine main (Or.inl (by rw [h])) ?_
    rw [h, γ.self, mul_one]
  · rcases ((SimpleGraph.fromRel_adj _ a b).1 h).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact main (Or.inr h1) h2
    · refine main (Or.inr h1.symm) ?_
      rw [h2, mul_assoc, γ.symm _ _ h1, mul_inv_cancel, mul_one]

variable {γ}

theorem eq_sheetPt_of_ne {ξ : Realization (γ.cover ⊤ Set.univ)} {a b : CoverV V Γ} (ha : ξ.1 a ≠ 0)
    (hb : ξ.1 b ≠ 0) : b = γ.sheetPt a b.2 ∧ Close G (a.2 : V) (b.2 : V) :=
  γ.eq_sheetPt (close_of_ne_zero ξ.2.1 ha hb)

/-- Below a point there is at most one vertex over each `z`. -/
theorem push_eq {ξ : Realization (γ.cover ⊤ Set.univ)} {a : CoverV V Γ} (ha : ξ.1 a ≠ 0) (z : V) :
    push ξ.1 z = ξ.1 (γ.sheetPt a z) := by
  refine finsum_eq_single (fun b : {b : CoverV V Γ // (b.2 : V) = z} ↦ ξ.1 b.1)
    ⟨γ.sheetPt a z, rfl⟩ fun b hb ↦ ?_
  by_contra h
  apply hb
  refine Subtype.ext ?_
  have h1 := (eq_sheetPt_of_ne ha h).1
  have h2 : ((b.1).2 : V) = z := b.2
  rw [h2] at h1
  exact h1

/-- The vertex over the vertex below `a`, seen from `a`, is `a` itself. -/
theorem sheetPt_self (a : CoverV V Γ) : γ.sheetPt a a.2 = a := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (a.1 : Γ) * γ.g a.2 a.2 = a.1
  rw [γ.self, mul_one]

theorem push_self {ξ : Realization (γ.cover ⊤ Set.univ)} {a : CoverV V Γ} (ha : ξ.1 a ≠ 0) :
    push ξ.1 (a.2 : V) = ξ.1 a := by
  rw [push_eq ha, sheetPt_self]

theorem close_of_push {ξ : Realization (γ.cover ⊤ Set.univ)} {a : CoverV V Γ} (ha : ξ.1 a ≠ 0)
    {z : V} (hz : push ξ.1 z ≠ 0) : Close G (a.2 : V) z := by
  rw [push_eq ha] at hz
  exact (eq_sheetPt_of_ne ha hz).2

theorem push_mem [Finite V] (ξ : Realization (γ.cover ⊤ Set.univ)) :
    push ξ.1 ∈ Realization G := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := exists_ne_zero ξ
  refine ⟨⟨fun z ↦ ?_, fun y z hyz hadj ↦ ?_⟩, Set.toFinite _, ?_⟩
  · rw [push_eq ha]
    exact ξ.2.1.1 _
  · by_contra h
    rw [not_or, push_eq ha, push_eq ha] at h
    exact ((eq_sheetPt_of_ne h.1 h.2).2 : y = z ∨ G.Adj y z).elim hyz hadj
  · have hinj : Function.Injective (γ.sheetPt a) := fun y z h ↦
      congrArg (fun b : CoverV V Γ ↦ (b.2 : V)) h
    have hsub : Function.support ξ.1 ⊆
        ((Finset.univ.image (γ.sheetPt a) : Finset (CoverV V Γ)) : Set (CoverV V Γ)) := by
      intro b hb
      rw [Finset.coe_image]
      exact ⟨b.2, Finset.mem_coe.2 (Finset.mem_univ _), (eq_sheetPt_of_ne ha hb).1.symm⟩
    have h1 := ξ.2.2.2
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image
      fun y _ z _ (h : γ.sheetPt a y = γ.sheetPt a z) ↦ hinj h] at h1
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_congr rfl fun z _ ↦ push_eq ha z).trans h1

/-- The projection of the covering complex. -/
def pushPt [Finite V] : C(Realization (γ.cover ⊤ Set.univ), Realization G) where
  toFun ξ := ⟨push ξ.1, push_mem ξ⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun z ↦ continuous_iff_continuousAt.2 fun ξ₀ ↦ ?_) _
    obtain ⟨a, ha⟩ := exists_ne_zero ξ₀
    have h1 : Continuous fun ξ : Realization (γ.cover ⊤ Set.univ) ↦ ξ.1 (γ.sheetPt a z) :=
      (continuous_apply _).comp continuous_subtypeVal
    refine h1.continuousAt.congr ?_
    filter_upwards [(isOpen_star a).mem_nhds (mem_star ha)] with ξ hξ
    exact (push_eq (ne_of_gt hξ) z).symm

end Cover

/-! ### The lift of the covering complex -/

section Height

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

variable {γ} in
/-- The point of the space of tori below a point of the covering complex. -/
def torusPt : C(Realization (γ.cover ⊤ Set.univ), XX G Set.univ) :=
  ((incXX (Set.empty_subset _)).comp (depthRetract G).i).comp pushPt

theorem torusPt_apply (ξ : Realization (γ.cover ⊤ Set.univ)) (y : V) :
    (torusPt ξ).1 y = (push ξ.1 y / ‖push ξ.1‖, 1) := rfl

theorem depth_torusPt {ξ : Realization (γ.cover ⊤ Set.univ)} {y : V} (h : push ξ.1 y ≠ 0) :
    0 < ((torusPt ξ).1 y).1 :=
  div_pos (lt_of_le_of_ne ((push_mem ξ).1.1 y) h.symm) (complexNorm_pos (pushPt ξ))

theorem push_base (ξ : Realization (γ.cover ⊤ Set.univ)) :
    push ξ.1 (base (depthPt (torusPt ξ))) ≠ 0 := by
  intro h
  refine depthPt_ne_zero.1 (base_spec (depthPt (torusPt ξ))) ?_
  rw [torusPt_apply, h, zero_div]

/-- The group element of the vertex over the base vertex. -/
def height (ξ : Realization (γ.cover ⊤ Set.univ)) : γ.Cgrp :=
  γ.ofG (((base ξ).1 : Γ) * γ.g (base ξ).2 (base (depthPt (torusPt ξ))))

/-- It can be computed from any vertex of the support. -/
theorem height_eq {ξ : Realization (γ.cover ⊤ Set.univ)} {a : CoverV V Γ} (ha : ξ.1 a ≠ 0) :
    γ.height ξ = γ.ofG ((a.1 : Γ) * γ.g a.2 (base (depthPt (torusPt ξ)))) := by
  have h0 := base_spec ξ
  obtain ⟨h1, h2⟩ := eq_sheetPt_of_ne h0 ha
  have h3 : (a.1 : Γ) = ((base ξ).1 : Γ) * γ.g (base ξ).2 a.2 :=
    congrArg (fun b : CoverV V Γ ↦ (b.1 : Γ)) h1
  have hb := γ.push_base ξ
  rw [height, h3, mul_assoc, γ.g_tri h2 (close_of_push ha hb) (close_of_push h0 hb)]

theorem isPotential_height :
    (γ.torusAtlas Set.univ).IsPotential
      (fun ξ : Realization (γ.cover ⊤ Set.univ) ↦ torusPt ξ) γ.height := by
  intro ξ₀
  obtain ⟨a, ha⟩ := exists_ne_zero ξ₀
  have low0 : ∀ f : V → ℝ × ℂ, low ∅ f = 0 := fun f ↦
    funext fun z ↦ low_neg (Finset.notMem_empty z) f
  refine ⟨((a.2 : V), ∅), ⟨depth_torusPt γ (by rw [push_self ha]; exact ha), fun z ↦
    ⟨fun h ↦ absurd h (Finset.notMem_empty z), fun _ ↦ snd_idle_ne⟩⟩, γ.ofG a.1, ?_⟩
  filter_upwards [(isOpen_star a).mem_nhds (mem_star ha)] with ξ hξ
  change γ.height ξ = γ.ofG a.1 * γ.gau (a.2 : V) (low ∅ (torusPt ξ).1) (torusPt ξ)
  rw [γ.height_eq (ne_of_gt hξ), low0, gau, γ.tor_zero, one_mul, map_mul]

/-- The group `Γ` acts on the covering complex, and only the height changes. -/
theorem height_smul {a : Γ} {ξ ξ' : Realization (γ.cover ⊤ Set.univ)}
    (h : ∀ b : CoverV V Γ, ξ'.1 (⟨a * b.1, Subgroup.mem_top _⟩, b.2) = ξ.1 b) :
    torusPt ξ' = torusPt ξ ∧ γ.height ξ' = γ.ofG a * γ.height ξ := by
  obtain ⟨b, hb⟩ := exists_ne_zero ξ
  have hb' : ξ'.1 (⟨a * b.1, Subgroup.mem_top _⟩, b.2) ≠ 0 := by
    rw [h]
    exact hb
  have e1 : push ξ'.1 = push ξ.1 := by
    funext z
    rw [push_eq hb', push_eq hb, ← h (γ.sheetPt b z)]
    refine congrArg ξ'.1 (Prod.ext (Subtype.ext ?_) rfl)
    exact mul_assoc _ _ _
  have e2 : torusPt ξ' = torusPt ξ := by
    refine Subtype.ext (funext fun y ↦ ?_)
    rw [torusPt_apply, torusPt_apply, e1]
  refine ⟨e2, ?_⟩
  rw [γ.height_eq hb', γ.height_eq hb, e2, ← map_mul]
  exact congrArg γ.ofG (mul_assoc _ _ _)

end Height

end Voltage

/-! ## The theorem -/

section Main

variable {V J : Type} [Fintype V] {G : SimpleGraph V} {Γ : Type} [Group Γ]
  (S : Sphere G J) (γ : Voltage G Γ)

/-- The atlas of `Theta`. -/
def thetaAtlas : GaugeAtlas S.Theta γ.Cgrp (V × Finset V) :=
  (γ.torusAtlas Set.univ).comap S.thetaRetract.r

theorem transport_thetaAtlas :
    (thetaAtlas S γ).transport = (γ.torusAtlas Set.univ).transport.comap S.thetaRetract.r :=
  ((γ.torusAtlas Set.univ).transport_comap S.thetaRetract.r).symm

theorem lam_eq (η : Realization G) : S.lam η.1 = S.fill (ofComplex η) := by
  have h : ∀ (r : ℝ) (b : Bool), coord (ofPolar (r, 1)) b = 3 / 8 * r := by
    intro r b
    have e : rad (r, 1) = 1 - 3 / 4 * r := by
      change (1 - r) * brim 1 + r / 4 = _
      rw [brim_one]
      ring
    have h1 : (ofPolar (r, 1)).re = 1 - 3 / 4 * r := by
      change ((rad (r, 1) : ℂ) * 1).re = _
      rw [e, mul_one, Complex.ofReal_re]
    have h2 : (ofPolar (r, 1)).im = 0 := by
      change ((rad (r, 1) : ℂ) * 1).im = _
      rw [e, mul_one, Complex.ofReal_im]
    cases b
    · rw [coord_false, h1, h2]
      ring
    · rw [coord_true, h1, h2]
      ring
  funext v
  by_cases hv : ∃ e, S.ι e = v
  · obtain ⟨e, rfl⟩ := hv
    rw [S.fill_ι]
    exact (S.ι.injective.extend_apply _ _ e).trans (h _ _).symm
  · rw [S.fill_other _ hv]
    exact Function.extend_apply' _ _ v hv

/-- **The covering complex** lies in the covering of `Theta`. -/
theorem exists_base :
    ∃ q : C(Realization (γ.cover ⊤ Set.univ), (thetaAtlas S γ).Total),
      (∀ ξ, ((thetaAtlas S γ).proj (q ξ) : S.U → ℝ) = S.lam (Voltage.push ξ.1)) ∧
        ∀ (a : Γ) (ξ ξ' : Realization (γ.cover ⊤ Set.univ)),
          (∀ b : (⊤ : Subgroup Γ) × (Set.univ : Set V),
            ξ'.1 (⟨a * b.1, Subgroup.mem_top _⟩, b.2) = ξ.1 b) → q ξ' = γ.ofG a • q ξ := by
  let F₀ : C(Realization (γ.cover ⊤ Set.univ), S.Theta) := S.thetaRetract.i.comp Voltage.torusPt
  have hF : (fun ξ ↦ S.thetaRetract.r (F₀ ξ)) =
      fun ξ : Realization (γ.cover ⊤ Set.univ) ↦ Voltage.torusPt ξ :=
    funext fun ξ ↦ S.thetaRetract.r_i (Voltage.torusPt ξ)
  have H0 : (γ.torusAtlas Set.univ).IsPotential (fun ξ ↦ S.thetaRetract.r (F₀ ξ)) γ.height := by
    rw [hF]
    exact γ.isPotential_height
  have H : (thetaAtlas S γ).IsPotential F₀ γ.height := H0
  refine ⟨⟨fun ξ ↦ ⟨F₀ ξ, (γ.height ξ)⁻¹ * 1⟩,
    (thetaAtlas S γ).continuous_lift F₀.continuous H 1⟩, fun ξ ↦ ?_, fun a ξ ξ' h ↦ ?_⟩
  · exact (lam_eq S (Voltage.pushPt ξ)).symm
  · obtain ⟨h1, h2⟩ := γ.height_smul h
    refine GaugeAtlas.Total.ext (congrArg S.thetaRetract.i h1) ?_
    change (γ.height ξ')⁻¹ * 1 = (γ.height ξ)⁻¹ * 1 * (γ.ofG a)⁻¹
    rw [h2, mul_one, mul_one, mul_inv_rev]

variable [DecidableEq V]

/-- **One turn of the circle of `y`** lifts to a conjugate of `t y`. -/
theorem exists_turn (x : (thetaAtlas S γ).Total) (y : V) (h : ‖S.om y x.pt.1‖ ≤ 1 / 2) :
    ∃ (c : γ.Cgrp) (q : C(ℝ, (thetaAtlas S γ).Total)), q 0 = x ∧
      (∀ s, ((thetaAtlas S γ).proj (q s) : S.U → ℝ) = S.rot (Pi.single y s) x.pt.1) ∧
        q 1 = (c * γ.t y * c⁻¹) • x := by
  let F₀ : C(ℝ, S.Theta) := S.turnPath x.pt h
  let F : ℝ → XX G Set.univ := fun s ↦ S.thetaRetract.r (F₀ s)
  have hF : Continuous F := S.thetaRetract.r.continuous.comp F₀.continuous
  have quarter := x.pt.2.2.1
  have val : ∀ s p, (F s).1 p = toPolar (S.om p (S.rot (Pi.single y s) x.pt.1)) := fun _ _ ↦ rfl
  have val_ne : ∀ s p, p ≠ y → (F s).1 p = toPolar (S.om p x.pt.1) := fun s p hp ↦ by
    rw [val, S.om_rot_ne hp]
  have hd : ∀ s, 0 < ((F s).1 y).1 := by
    intro s
    rw [val, S.om_rot_self]
    exact depth_pos ((quarter y).trans (norm_circ_mul s _).ge) ((norm_circ_mul s _).le.trans h)
  have hz : ∀ s p, (F s).1 p ≠ idle → Close G y p := fun s p hp ↦
    close_of_busy (F s).2.1 (busy_of_depth (hd s).ne') hp
  obtain ⟨θ, hθ⟩ := exists_circ (norm_dir (ne_zero_of_quarter (quarter y)))
  have hu : ∀ s, ((F s).1 y).2 = circ (s + θ) := by
    intro s
    rw [val, S.om_rot_self, circ_add, hθ]
    exact dir_circ_mul s _
  have ho : ∀ s s' p, p ≠ y → ((F s).1 p).2 = ((F s').1 p).2 := fun s s' p hp ↦ by
    rw [val_ne s p hp, val_ne s' p hp]
  let k : ℝ → γ.Cgrp := fun s ↦ γ.gau y (Pi.single y (wind (s + θ))) (F s)
  have H : (thetaAtlas S γ).IsPotential F₀ k := γ.isPotential_turn hF θ hd hz hu ho
  have e0 : F₀ 0 = x.pt := S.turnPath_zero x.pt h
  have e1 : F₀ 1 = x.pt := S.turnPath_one x.pt h
  have hF1 : F 1 = F 0 := congrArg S.thetaRetract.r (e1.trans e0.symm)
  have hk : (k 0)⁻¹ * k 1 = γ.tt (base (depthPt (F 0))) y := by
    have e : (1 : ℝ) + θ = 0 + θ + 1 := by ring
    change (γ.gau y (Pi.single y (wind (0 + θ))) (F 0))⁻¹ *
      γ.gau y (Pi.single y (wind (1 + θ))) (F 1) = _
    rw [hF1, e, wind_add_one]
    exact γ.gau_turn (hd 0) (hz 0) _
  refine ⟨x.val⁻¹ * γ.ofG (γ.g (base (depthPt (F 0))) y),
    ⟨fun s ↦ ⟨F₀ s, (k s)⁻¹ * (k 0 * x.val)⟩,
      (thetaAtlas S γ).continuous_lift F₀.continuous H (k 0 * x.val)⟩, ?_, fun _ ↦ rfl, ?_⟩
  · refine GaugeAtlas.Total.ext e0 ?_
    change (k 0)⁻¹ * (k 0 * x.val) = x.val
    rw [inv_mul_cancel_left]
  · refine GaugeAtlas.Total.ext e1 ?_
    change (k 1)⁻¹ * (k 0 * x.val) = x.val * (x.val⁻¹ * γ.ofG (γ.g (base (depthPt (F 0))) y) *
      γ.t y * (x.val⁻¹ * γ.ofG (γ.g (base (depthPt (F 0))) y))⁻¹)⁻¹
    have hk' : k 1 = k 0 * (γ.ofG (γ.g (base (depthPt (F 0))) y) * γ.t y *
        (γ.ofG (γ.g (base (depthPt (F 0))) y))⁻¹) := by
      change k 1 = k 0 * γ.tt (base (depthPt (F 0))) y
      rw [← hk, mul_inv_cancel_left]
    rw [hk']
    group

/-- **The covering of `Theta`** with the group `Cgrp`. -/
theorem thetaCover [Nonempty V] (h₁ : γ.transport.Full) (h₂ : γ.transport.Faithful)
    (h₃ : IsAsph (Realization G)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction γ.Cgrp E) (p : E → S.Theta),
      IsThetaCover S γ p := by
  obtain ⟨full, faithful, asph⟩ := γ.torus_main h₁ h₂ h₃
  have full' : (thetaAtlas S γ).transport.Full := by
    rw [transport_thetaAtlas]
    exact S.thetaRetract.full_comap full
  have faithful' : (thetaAtlas S γ).transport.Faithful := by
    rw [transport_thetaAtlas]
    exact S.thetaRetract.faithful_comap faithful
  haveI : Nonempty S.Theta := by
    obtain ⟨y⟩ := ‹Nonempty V›
    exact ⟨S.thetaRetract.i ⟨Function.update (fun _ ↦ idle) y (1, 1),
      (isTorus_idle G).update ⟨zero_le_one, le_rfl, norm_one⟩ fun _ _ _ ↦ Or.inr rfl,
      fun z hz ↦ absurd (Set.mem_univ z) hz, y, by rw [Function.update_self]⟩⟩
  exact ⟨(thetaAtlas S γ).Total, inferInstance, inferInstance, (thetaAtlas S γ).proj,
    { covering := (thetaAtlas S γ).isQuotientCoveringMap
      point :=
        { simplyConnected := (thetaAtlas S γ).simplyConnectedSpace full' faithful'
          acyclic := fun i hi ↦ by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
            exact (thetaAtlas S γ).isZero_homology_total (S.thetaRetract.isAsph asph) faithful' j }
      turn := exists_turn S γ
      base := exists_base S γ }⟩

end Main

end

end AsphericalHopfQuestion.Aspherical

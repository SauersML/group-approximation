/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.TorusAtlas

/-!
# The space of tori is aspherical, with group `Cgrp`

`torus_main`: let the transport of a finite voltage graph be full and faithful, and the complex of
cliques aspherical.  Then the same is true for the space `XX G univ` of tori and the transport of
its atlas, with values in `Cgrp`.

The proof adds one vertex after the other to `M`.  For `M = ∅` the space deforms to the complex
(`good_empty`).  Adding `y` to `M` puts back the wall of `y` (`good_insert`), and the four statements
of `WallStatement.lean` apply:

* crossing the wall gives the generator `t y` (`hol_cross_wall`);
* turning the circle of a neighbour `z` gives the generator of `z`, seen from `y`, on both sides of
  the wall (`hol_loop_side`).  This is all that the universal property asks for.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Filter
open scoped unitInterval

noncomputable section

/-! ## Three small points -/

theorem kap_im_nonneg {s : ℝ} (h : s ≤ 0) : 0 ≤ (kap s).im := by
  change 0 ≤ -(2 * s) / (s ^ 2 + 1)
  exact div_nonneg (by linarith) (by positivity)

theorem kap_im_neg {s : ℝ} (h : 0 < s) : (kap s).im < 0 := by
  change -(2 * s) / (s ^ 2 + 1) < 0
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem Transport.Full.push {X C D : Type*} [TopologicalSpace X] [Group C] [Group D]
    {T : Transport X C} (h : T.Full) {φ : C →* D} (hφ : Function.Surjective φ) :
    (T.push φ).Full := by
  intro x y d
  obtain ⟨a, rfl⟩ := hφ d
  obtain ⟨p, hp⟩ := h x y a
  exact ⟨p, congrArg φ hp⟩

theorem Transport.Faithful.push {X C D : Type*} [TopologicalSpace X] [Group C] [Group D]
    {T : Transport X C} (h : T.Faithful) {φ : C →* D} (hφ : Function.Injective φ) :
    (T.push φ).Faithful := by
  intro x p hp
  have hp' : φ (T.hol p) = 1 := hp
  exact h x p (hφ (hp'.trans (map_one φ).symm))

/-! ## Points where one or two vertices take part -/

section Simple

variable {V : Type} {G : SimpleGraph V} {M : Set V}

theorem isTorus_idle (G : SimpleGraph V) : IsTorus G fun _ ↦ idle :=
  ⟨fun _ ↦ coord_idle, fun _ _ _ _ ↦ Or.inl rfl⟩

/-- The base vertex, if only `y` has a positive depth. -/
theorem base_eq [Fintype V] {f : XX G M} {y : V} (h : ∀ p, p ≠ y → (f.1 p).1 = 0) :
    base (depthPt f) = y := by
  by_contra e
  exact depthPt_ne_zero.1 (base_spec (depthPt f)) (h _ e)

/-- A point where only `y` takes part, and its point is not `1`, lies in the chart of `y`. -/
theorem mem_chart_single {f : XX G M} {y : V} {u : ℂ} (hy : f.1 y = (1, u))
    (hne : ∀ p, p ≠ y → f.1 p = idle) (hu : u ≠ 1) : f ∈ chart G M (y, {y}) := by
  have hpos : 0 < (f.1 y).1 := by
    rw [hy]
    exact one_pos
  refine ⟨hpos, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [Finset.mem_singleton.1 hz, hy]
    exact hu
  · rw [hne z fun e ↦ hz (Finset.mem_singleton.2 e)]
    exact snd_idle_ne

end Simple

section Points

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {M : Set V}

/-- The vertex `y` has depth `1` and the point `v`, the vertex `z` has depth `0` and the point `w`. -/
def twoPt (y z : V) (v w : ℂ) : V → ℝ × ℂ :=
  Function.update (Function.update (fun _ ↦ idle) z (0, w)) y (1, v)

theorem twoPt_y (y z : V) (v w : ℂ) : twoPt y z v w y = (1, v) := Function.update_self ..

theorem twoPt_z {y z : V} (h : z ≠ y) (v w : ℂ) : twoPt y z v w z = (0, w) := by
  rw [twoPt, Function.update_of_ne h, Function.update_self]

theorem twoPt_other {y z p : V} (hy : p ≠ y) (hz : p ≠ z) (v w : ℂ) : twoPt y z v w p = idle := by
  rw [twoPt, Function.update_of_ne hy, Function.update_of_ne hz]

theorem twoPt_update (y z : V) (v v' w : ℂ) :
    Function.update (twoPt y z v w) y ((twoPt y z v w y).1, v') = twoPt y z v' w := by
  rw [twoPt_y]
  exact Function.update_idem ..

theorem twoPt_mem {y z : V} (hyz : G.Adj y z) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hy : v = -1 → y ∈ M) (hz : z ∈ M) : twoPt y z v w ∈ XX G M := by
  have t1 : IsTorus G (Function.update (fun _ ↦ idle) z ((0 : ℝ), w)) :=
    (isTorus_idle G).update ⟨le_rfl, zero_le_one, hw⟩ fun _ _ _ ↦ Or.inr rfl
  have t2 : IsTorus G (Function.update (Function.update (fun _ ↦ idle) z ((0 : ℝ), w)) y
      ((1 : ℝ), v)) := by
    refine t1.update ⟨zero_le_one, le_rfl, hv⟩ fun p _ ha ↦ Or.inr ?_
    have hpz : p ≠ z := fun e ↦ ha (by rw [e]; exact hyz)
    exact Function.update_of_ne hpz _ _
  refine ⟨t2, fun p hp ↦ ?_, y, by rw [twoPt_y]⟩
  by_cases h1 : p = y
  · rw [h1, twoPt_y]
    exact fun e ↦ hp (by rw [h1]; exact hy e)
  · have h2 : p ≠ z := fun e ↦ hp (by rw [e]; exact hz)
    rw [twoPt_other h1 h2]
    exact snd_idle_ne

theorem continuous_twoPt (y z : V) (v : ℂ) : Continuous fun s : ℝ ↦ twoPt y z v (circ s) := by
  have h1 : Continuous fun _ : ℝ ↦ (fun _ ↦ idle : V → ℝ × ℂ) := continuous_const
  have h2 : Continuous fun s : ℝ ↦ ((0 : ℝ), circ s) := continuous_const.prodMk continuous_circ
  exact (h1.update z h2).update y continuous_const

end Points

namespace Voltage

/-! ## Without generators -/

section Forget

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- Forget all generators. -/
def forgetT : γ.Cgrp →* Γ := γ.lift (MonoidHom.id Γ) (fun _ ↦ 1) fun _ _ _ ↦ Commute.one_left _

theorem forgetT_ofG (a : Γ) : γ.forgetT (γ.ofG a) = a := γ.lift_ofG a

theorem forgetT_t (y : V) : γ.forgetT (γ.t y) = 1 := γ.lift_t y

theorem bijective_empty : Function.Bijective ((γ.toPart ∅).comp γ.ofG) := by
  constructor
  · intro a b h
    have h1 : γ.keep ∅ (γ.ofG a) = γ.keep ∅ (γ.ofG b) := congrArg Subtype.val h
    rw [keep_ofG, keep_ofG] at h1
    have h2 := congrArg γ.forgetT h1
    rwa [forgetT_ofG, forgetT_ofG] at h2
  · intro x
    obtain ⟨x, rfl⟩ := γ.toPart_surjective ∅ x
    refine ⟨γ.forgetT x, ?_⟩
    have e : ((γ.toPart ∅).comp γ.ofG).comp γ.forgetT = γ.toPart ∅ := by
      refine γ.hom_ext (fun a ↦ ?_) fun y ↦ ?_
      · change γ.toPart ∅ (γ.ofG (γ.forgetT (γ.ofG a))) = γ.toPart ∅ (γ.ofG a)
        rw [forgetT_ofG]
      · change γ.toPart ∅ (γ.ofG (γ.forgetT (γ.t y))) = γ.toPart ∅ (γ.t y)
        rw [forgetT_t, map_one, map_one, γ.toPart_t_neg (Set.notMem_empty y)]
    exact DFunLike.congr_fun e x

end Forget

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- What is proved for every `M`. -/
structure Good (M : Set V) : Prop where
  full : (γ.torusT M).Full
  faithful : (γ.torusT M).Faithful
  asph : IsAsph (XX G M)

/-! ## No vertex turns -/

theorem torusT_empty :
    γ.torusT ∅ = (γ.transport.comap depthPt).push ((γ.toPart ∅).comp γ.ofG) := by
  refine torus_ext fun i hi c hc ↦ ?_
  have h0 : ∀ f : XX G ∅, low i.2 f.1 = 0 := fun f ↦
    funext fun z ↦ low_neg (fun hz ↦ Set.notMem_empty z (hi z hz)) _
  have hstar : ∀ t, (depthPt.comp c) t ∈ openStar G i.1 := fun t ↦
    mem_star (depthPt_ne_zero.2 (hc t).1.ne')
  have h1 : (γ.transport.comap depthPt).ev c =
      γ.g (base (depthPt (c 0))) i.1 * γ.g i.1 (base (depthPt (c 1))) := by
    rw [Transport.ev_comap]
    exact γ.ev_star _ hstar
  rw [ev_torusT, γ.ev_chart hc, h0, h0]
  change _ = γ.toPart ∅ (γ.ofG ((γ.transport.comap depthPt).ev c))
  rw [h1, gau, gau, γ.tor_zero, one_mul, one_mul, map_mul γ.ofG,
    γ.g_symm (show Close G i.1 (base (depthPt (c 0))) from (close_base (hstar 0)).symm),
    map_inv γ.ofG]

theorem good_empty (h₁ : γ.transport.Full) (h₂ : γ.transport.Faithful)
    (h₃ : IsAsph (Realization G)) : γ.Good ∅ where
  full := by
    rw [torusT_empty]
    exact ((depthRetract G).full_comap h₁).push γ.bijective_empty.2
  faithful := by
    rw [torusT_empty]
    exact ((depthRetract G).faithful_comap h₂).push γ.bijective_empty.1
  asph := (depthRetract G).isAsph h₃

/-- The transport in one chart, from the values of its function at the two ends. -/
theorem ev_of_gau {M : Set V} {y : V} {τ : Finset V} {c : C(I, XX G M)} {a b : γ.Cgrp}
    (h : ∀ t, c t ∈ chart G M (y, τ)) (ha : γ.gau y (low τ (c 0).1) (c 0) = a)
    (hb : γ.gau y (low τ (c 1).1) (c 1) = b) : (γ.torusAtlas M).transport.ev c = a⁻¹ * b := by
  subst ha hb
  exact γ.ev_chart (i := (y, τ)) (c := c) h

/-! ## One more vertex turns -/

section Step

variable [DecidableEq V] {M : Set V} {y : V}

/-- The point of the wall where only `y` takes part. -/
def wallPt (G : SimpleGraph V) (M : Set V) (y : V) : AtWall (XX G (insert y M)) y :=
  ⟨⟨Function.update (fun _ ↦ idle) y (1, -1), (isTorus_idle G).update
      ⟨zero_le_one, le_rfl, by rw [norm_neg, norm_one]⟩ fun _ _ _ ↦ Or.inr rfl, fun p hp ↦ by
        have h : p ≠ y := fun e ↦ hp (Set.mem_insert_iff.2 (Or.inl e))
        rw [Function.update_of_ne h]
        exact snd_idle_ne, y, by rw [Function.update_self]⟩, by
    change (Function.update (fun _ ↦ idle) y (1, -1) y : ℝ × ℂ).2 = -1
    rw [Function.update_self]⟩

/-- The function of the chart at a point where only `y` takes part. -/
theorem gau_single {f : XX G M} {u : ℂ} {n : ℤ} (hy : f.1 y = (1, u))
    (hne : ∀ p, p ≠ y → f.1 p = idle) (hn : lower u = n) :
    γ.gau y (low {y} f.1) f = γ.tor y (Pi.single y n) := by
  have hb : base (depthPt f) = y := base_eq fun p hp ↦ by
    rw [hne p hp]
    rfl
  have hl : low {y} f.1 = Pi.single y n := by
    funext p
    by_cases hp : p = y
    · rw [hp, low_pos (Finset.mem_singleton_self y), hy, Pi.single_eq_same]
      exact hn
    · have hp' : p ∉ ({y} : Finset V) := fun e ↦ hp (Finset.mem_singleton.1 e)
      rw [low_neg hp', Pi.single_eq_of_ne hp]
  rw [gau, hb, hl, γ.self, map_one, mul_one]

theorem gau_upper {f : XX G M} {u : ℂ} (hy : f.1 y = (1, u)) (hne : ∀ p, p ≠ y → f.1 p = idle)
    (hu : 0 ≤ u.im) : γ.gau y (low {y} f.1) f = 1 := by
  have e : (Pi.single y 0 : V → ℤ) = 0 := Pi.single_zero y
  rw [γ.gau_single hy hne (lower_nonneg hu), e, γ.tor_zero]

theorem gau_lower {f : XX G M} {u : ℂ} (hy : f.1 y = (1, u)) (hne : ∀ p, p ≠ y → f.1 p = idle)
    (hu : u.im < 0) : γ.gau y (low {y} f.1) f = γ.t y := by
  rw [γ.gau_single hy hne (lower_neg hu), γ.tor_single, γ.tt_self]

/-- **Only `y` turns**, from the upper half of the circle to the lower half, and not through `1`: this
gives `t y`. -/
theorem ev_single {c : C(I, XX G M)} {k : I → ℂ} (hy : ∀ t, (c t).1 y = (1, k t))
    (hne : ∀ t p, p ≠ y → (c t).1 p = idle) (hk : ∀ t, k t ≠ 1) (h0 : 0 ≤ (k 0).im)
    (h1 : (k 1).im < 0) : (γ.torusAtlas M).transport.ev c = γ.t y := by
  have h : (γ.torusAtlas M).transport.ev c = 1⁻¹ * γ.t y :=
    γ.ev_of_gau (y := y) (τ := {y}) (fun t ↦ mem_chart_single (hy t) (hne t) (hk t))
      (γ.gau_upper (hy 0) (hne 0) h0) (γ.gau_lower (hy 1) (hne 1) h1)
  rw [h, inv_one, one_mul]

omit [Fintype V] in
/-- On the straight path through the wall only `y` turns. -/
theorem cross_wallPt (M : Set V) (y : V) (t : I) :
    (((wallXX G M y).cross (wallPt G M y)).toContinuousMap t).1 =
      Function.update (fun _ ↦ idle) y (1, kap (2 * (t : ℝ) - 1)) := by
  change Function.update (Function.update (fun _ ↦ idle) y (1, -1)) y
    ((Function.update (fun _ ↦ idle) y (1, -1) y : ℝ × ℂ).1, kap (2 * (t : ℝ) - 1)) = _
  rw [Function.update_self]
  exact Function.update_idem ..

/-- **Crossing the wall of `y`** gives `t y`. -/
theorem hol_cross_wall (M : Set V) (y : V) :
    (γ.torusT (insert y M)).hol ((wallXX G M y).cross (wallPt G M y)) =
      γ.toPart (insert y M) (γ.t y) := by
  have val_y : ∀ t : I, (((wallXX G M y).cross (wallPt G M y)).toContinuousMap t).1 y =
      (1, kap (2 * (t : ℝ) - 1)) := fun t ↦ by
    rw [cross_wallPt, Function.update_self]
  have val_ne : ∀ (t : I) (p : V), p ≠ y →
      (((wallXX G M y).cross (wallPt G M y)).toContinuousMap t).1 p = idle := fun t p hp ↦ by
    rw [cross_wallPt, Function.update_of_ne hp]
  have h0 : 0 ≤ (kap (2 * ((0 : I) : ℝ) - 1)).im :=
    kap_im_nonneg (by rw [coe_zero_I]; norm_num)
  have h1 : (kap (2 * ((1 : I) : ℝ) - 1)).im < 0 := kap_im_neg (by rw [coe_one_I]; norm_num)
  rw [Transport.hol_eq_ev, ev_torusT]
  exact congrArg (γ.toPart (insert y M)) (γ.ev_single (k := fun t : I ↦ kap (2 * (t : ℝ) - 1))
    val_y val_ne (fun _ ↦ kap_ne_one _) h0 h1)

/-- The loop in the wall of `y` where a neighbour `z` turns. -/
def wallLoop {z : V} (hyz : G.Adj y z) (hz : z ∈ M) :
    Path (wallPt G M y) (wallPt G M y) where
  toFun t := ⟨⟨twoPt y z (-1) (circ t), twoPt_mem hyz (by rw [norm_neg, norm_one]) (norm_circ _)
    (fun _ ↦ Set.mem_insert y M) (Set.mem_insert_of_mem y hz)⟩, by
      change (twoPt y z (-1) (circ t) y).2 = -1
      rw [twoPt_y]⟩
  continuous_toFun := by
    exact (((continuous_twoPt y z (-1)).comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  source' := by
    refine Subtype.ext (Subtype.ext ?_)
    change twoPt y z (-1) (circ 0) = Function.update (fun _ ↦ idle) y (1, -1)
    rw [circ_zero, twoPt, update_eq_of (f := fun _ : V ↦ idle) (y := z) (p := (0, 1)) rfl]
  target' := by
    refine Subtype.ext (Subtype.ext ?_)
    change twoPt y z (-1) (circ 1) = Function.update (fun _ ↦ idle) y (1, -1)
    rw [circ_one, twoPt, update_eq_of (f := fun _ : V ↦ idle) (y := z) (p := (0, 1)) rfl]

/-- **Turning a neighbour `z` beside the wall of `y`** gives the generator of `z`, seen from `y`. -/
theorem hol_loop_side (hy : y ∉ M) {z : V} (hyz : G.Adj y z) (hz : z ∈ M) {r : ℝ} (hr : r ≠ 0) :
    ((γ.torusT M).comap (Retract.ofHomeomorph (restHomeo_XX G hy)).r).hol
      ((wallLoop hyz hz).map ((wallXX G M y).side hr).continuous) = γ.toPart M (γ.tt y z) := by
  have hzy : z ≠ y := hyz.ne'
  have hr0 : kap r = -1 → r = 0 := fun e ↦ by rw [← sig_kap r, e, sig_neg_one]
  have hk : kap r = -1 → y ∈ M := fun e ↦ absurd (hr0 e) hr
  let F : ℝ → XX G M := fun s ↦ ⟨twoPt y z (kap r) (circ s),
    twoPt_mem hyz (norm_kap r) (norm_circ s) hk hz⟩
  have hF : Continuous F := (continuous_twoPt y z (kap r)).subtype_mk _
  have hval : ∀ t : I, ((((wallLoop hyz hz).map ((wallXX G M y).side hr).continuous).map
      (Retract.ofHomeomorph (restHomeo_XX G hy)).r.continuous).toContinuousMap t) = F t := by
    intro t
    refine Subtype.ext ?_
    exact twoPt_update y z (-1) (kap r) (circ t)
  have hb : base (depthPt (F 0)) = y := base_eq fun p hp ↦ by
    change (twoPt y z (kap r) (circ 0) p).1 = 0
    by_cases h : p = z
    · rw [h, twoPt_z hzy]
    · rw [twoPt_other hp h]
      rfl
  have h1 := γ.ev_turn hF (y := y) (z := z) 0
    (fun s ↦ by
      change 0 < (twoPt y z (kap r) (circ s) y).1
      rw [twoPt_y]
      exact one_pos)
    (fun s p hp ↦ by
      by_cases h : p = y
      · exact Or.inr (h ▸ hyz.symm)
      by_cases h' : p = z
      · exact Or.inl h'.symm
      · exact absurd (twoPt_other h h' _ _) hp)
    (fun s ↦ by
      change (twoPt y z (kap r) (circ s) z).2 = circ (s + 0)
      rw [twoPt_z hzy, add_zero])
    (fun s s' p hp ↦ by
      change (twoPt y z (kap r) (circ s) p).2 = (twoPt y z (kap r) (circ s') p).2
      by_cases h : p = y
      · rw [h, twoPt_y, twoPt_y]
      · rw [twoPt_other h hp, twoPt_other h hp])
    (Subtype.ext (by
      change twoPt y z (kap r) (circ 1) = twoPt y z (kap r) (circ 0)
      rw [circ_one, circ_zero]))
    hval
  rw [hb] at h1
  change (γ.torusT M).hol (((wallLoop hyz hz).map ((wallXX G M y).side hr).continuous).map
    (Retract.ofHomeomorph (restHomeo_XX G hy)).r.continuous) = _
  rw [Transport.hol_eq_ev, ev_torusT]
  exact congrArg (γ.toPart M) h1

/-- **Adding one vertex.** -/
theorem good_insert (hy : y ∉ M) (h : γ.Good M) : γ.Good (insert y M) := by
  have hyM : y ∈ insert y M := Set.mem_insert y M
  let R := Retract.ofHomeomorph (restHomeo_XX G hy)
  let T₀ : Transport (wallXX G M y).rest (γ.Part M) := (γ.torusT M).comap R.r
  have full₀ : T₀.Full := R.full_comap h.full
  have faithful₀ : T₀.Faithful := R.faithful_comap h.faithful
  have hinc : (γ.torusT (insert y M)).comap (wallXX G M y).incl =
      T₀.push (γ.inc (Set.subset_insert y M)) :=
    Transport.ext_hol fun a b p ↦
      congrArg (fun S : Transport (XX G M) (γ.Part (insert y M)) ↦ S.hol (p.map R.r.continuous))
        (γ.torusT_inc (Set.subset_insert y M))
  have cr := γ.hol_cross_wall M y
  haveI := pathConnectedSpace_wallXX G hyM
  refine ⟨?_, ?_, ?_⟩
  · refine (wallXX G M y).full hinc full₀ (wallPt G M y) fun S h1 h2 g ↦ ?_
    rw [cr] at h2
    exact γ.part_induct S h1 h2 g
  · refine faithfulOverWall _ _ _ _ (wallXX G M y) (wallPt G M y) T₀
      (γ.inc (Set.subset_insert y M)) (γ.torusT (insert y M)) full₀ faithful₀ hinc ?_
    intro H _ f s hs
    rw [cr]
    refine γ.exists_extension hy f s fun z hz hyz ↦ ?_
    have h1 := hs (wallLoop hyz hz)
    have h2 : T₀.hol ((wallLoop hyz hz).map (wallXX G M y).before.continuous) =
      γ.toPart M (γ.tt y z) := γ.hol_loop_side hy hyz hz (r := -1) (by norm_num)
    have h3 : T₀.hol ((wallLoop hyz hz).map (wallXX G M y).after.continuous) =
      γ.toPart M (γ.tt y z) := γ.hol_loop_side hy hyz hz (r := 1) one_ne_zero
    rw [h2, h3] at h1
    exact h1.symm
  · exact asphericalOverWall _ _ (wallXX G M y) (isAsph_wallXX G hyM) (R.isAsph h.asph)
      ((wallXX G M y).injectiveOnLoops_incl hinc (γ.inc_injective _) faithful₀)
      ((wallShape_XX G hyM).injectiveOnLoops_after _)

end Step

/-! ## All vertices turn -/

theorem good (h₁ : γ.transport.Full) (h₂ : γ.transport.Faithful) (h₃ : IsAsph (Realization G))
    (M : Finset V) : γ.Good (M : Set V) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    exact γ.good_empty h₁ h₂ h₃
  | insert y M hy ih =>
    rw [Finset.coe_insert]
    exact γ.good_insert (fun h ↦ hy (Finset.mem_coe.1 h)) ih

/-- **The space of tori**: its transport is full and faithful, with values in `Cgrp`, and the space is
aspherical. -/
theorem torus_main (h₁ : γ.transport.Full) (h₂ : γ.transport.Faithful)
    (h₃ : IsAsph (Realization G)) :
    (γ.torusAtlas Set.univ).transport.Full ∧ (γ.torusAtlas Set.univ).transport.Faithful ∧
      IsAsph (XX G Set.univ) := by
  have h := γ.good h₁ h₂ h₃ Finset.univ
  rw [Finset.coe_univ] at h
  have inj : Function.Injective (γ.toPart Set.univ) := by
    intro a b hab
    have h1 : γ.keep Set.univ a = γ.keep Set.univ b := congrArg Subtype.val hab
    rwa [keep_univ, keep_univ] at h1
  refine ⟨fun x y g ↦ ?_, fun x p hp ↦ ?_, h.asph⟩
  · obtain ⟨p, hp⟩ := h.full x y (γ.toPart Set.univ g)
    exact ⟨p, inj hp⟩
  · exact h.faithful x p ((congrArg (γ.toPart Set.univ) hp).trans (map_one _))

end Voltage

end

end AsphericalHopfQuestion.Aspherical

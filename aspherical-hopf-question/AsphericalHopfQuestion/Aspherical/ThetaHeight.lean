/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CyclicFibre
public import AsphericalHopfQuestion.Aspherical.ThetaLocal

/-!
# The height on the covering of `Theta`

`phase` is the map from `Theta` to the circle, whose fibre over `1` is `W`, and `dir y` is the direction of the pair of
`y`. This file lifts such maps `h` to the covering `E` of `Theta` (`exists_level`): there is a function `k : E → ℝ` with
`exp (2 π i k) = h`, the group changes `k` by a homomorphism `χ` that is known on the generators, and `k` is `l a` at the
vertex `y` in the sheet `a` of the covering complex.

The homomorphism is computed on the generators. For the generator of a circle this is
the turn of that circle. For the elements of `Γ` go along the edges of the complex: the difference is a homomorphism
that is a coboundary on the edges, and because the transport is full it vanishes (`coboundary`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

/-! ## 1. Vertices and edges -/

section Points

variable {U : Type} (H : SimpleGraph U)

open Classical in
/-- The vertex `v`, as a point of the complex. -/
def vtx (v : U) : Realization H :=
  ⟨fun w ↦ if w = v then 1 else 0,
    ⟨fun w ↦ by
      change (0 : ℝ) ≤ if w = v then 1 else 0
      split_ifs
      · exact zero_le_one
      · exact le_rfl,
    fun w w' hw _ ↦ by
      by_cases h : w = v
      · exact Or.inr (if_neg fun h' ↦ hw (h.trans h'.symm))
      · exact Or.inl (if_neg h)⟩,
    (Set.finite_singleton v).subset fun _ hw ↦ not_not.1 fun h ↦ hw (if_neg h),
    (finsum_eq_single _ v fun _ hw ↦ if_neg hw).trans (if_pos rfl)⟩

variable {H}

theorem vtx_self (v : U) : (vtx H v).1 v = 1 := if_pos rfl

theorem vtx_of_ne {v w : U} (h : w ≠ v) : (vtx H v).1 w = 0 := if_neg h

theorem eq_of_vtx {v w : U} (h : (vtx H v).1 w ≠ 0) : w = v := not_not.1 fun e ↦ h (vtx_of_ne e)

theorem base_vtx (v : U) : base (vtx H v) = v := eq_of_vtx (base_spec _)

theorem near_edge {v w : U} (h : H.Adj v w) : Near (vtx H v) (vtx H w) := fun a b ha hb ↦ by
  rw [eq_of_vtx ha, eq_of_vtx hb]
  exact Or.inr h

/-- A sum over a set outside of which the function vanishes. -/
theorem finsum_of_injective {α β : Type*} {j : α → β} (hj : Function.Injective j) {f : β → ℝ}
    (h : ∀ b, f b ≠ 0 → b ∈ Set.range j) : ∑ᶠ b, f b = ∑ᶠ a, f (j a) :=
  (finsum_mem_univ f).symm.trans ((finsum_mem_inter_support_eq' f _ _ fun b hb ↦
    ⟨fun _ ↦ h b hb, fun _ ↦ Set.mem_univ b⟩).trans (finsum_mem_range hj))

end Points

namespace Voltage

variable {V Γ : Type} {G : SimpleGraph V} [Group Γ] (γ : Voltage G Γ)

/-- **A homomorphism that is a coboundary on the edges vanishes**, if the transport is full, and then the function on
the vertices is constant. -/
theorem coboundary {M : Type} [CommGroup M] (hf : γ.transport.Full) (δ : Γ →* M) (d : V → M)
    (h : ∀ y z, G.Adj y z → δ (γ.g y z) = d y * (d z)⁻¹) (a : Γ) (y z : V) : δ a = d y * (d z)⁻¹ := by
  have hc : ∀ {y z}, Close G y z → δ (γ.g y z) = d y * (d z)⁻¹ := by
    intro y z hyz
    rcases hyz with h' | h'
    · rw [h', γ.self, map_one, mul_inv_cancel]
    · exact h y z h'
  let γ' : Voltage G M :=
    { g := fun y z ↦ δ (γ.g y z)
      self := fun y ↦ by rw [γ.self, map_one]
      symm := fun y z hyz ↦ by rw [γ.symm y z hyz, map_inv]
      tri := fun x y z h1 h2 h3 ↦ by rw [← map_mul, γ.tri x y z h1 h2 h3] }
  let T : Transport (Realization G) M :=
    { hol := fun {x y} _ ↦ d (base x) * (d (base y))⁻¹
      hol_trans := fun {x y z} _ _ ↦ by group
      hol_congr := fun {_ _ _ _} _ ↦ rfl }
  have h1 : ∀ v, (γ.transport.push δ).comap ⟨Subtype.val, continuous_subtypeVal⟩ = γ'.starTransport v := fun v ↦
    Transport.ext_hol fun x y p ↦ by
      have h2 : ∀ t, (p.map continuous_subtypeVal) t ∈ openStar G v := fun t ↦ (p t).2
      change δ (γ.transport.hol (p.map continuous_subtypeVal)) =
        δ (γ.g (base x.1) v) * δ (γ.g v (base y.1))
      rw [γ.hol_star _ h2, map_mul]
  have h3 : ∀ v, T.comap ⟨Subtype.val, continuous_subtypeVal⟩ = γ'.starTransport v := fun v ↦
    Transport.ext_hol fun x y p ↦ by
      change d (base x.1) * (d (base y.1))⁻¹ = δ (γ.g (base x.1) v) * δ (γ.g v (base y.1))
      rw [hc (close_base x.2), hc (close_base y.2).symm]
      group
  have h4 : γ.transport.push δ = T := γ'.exists_transport.unique h1 h3
  obtain ⟨p, hp⟩ := hf (vtx G y) (vtx G z) a
  have h5 := congrArg (fun R : Transport (Realization G) M ↦ R.hol p) h4
  have h6 : δ (γ.transport.hol p) = d (base (vtx G y)) * (d (base (vtx G z)))⁻¹ := h5
  rwa [hp, base_vtx, base_vtx] at h6

/-! ## 2. The covering complex -/

section Push

variable {P : Subgroup Γ} {V₁ : Set V}

theorem push_at {x : P × V₁ → ℝ} {c : P × V₁} (h : ∀ a : P × V₁, (a.2 : V) = c.2 → a ≠ c → x a = 0) :
    push x c.2 = x c :=
  finsum_eq_single (fun a : {a : P × V₁ // (a.2 : V) = c.2} ↦ x a.1) ⟨c, rfl⟩ fun a ha ↦
    h a.1 a.2 fun e ↦ ha (Subtype.ext e)

theorem push_off {x : P × V₁ → ℝ} {y : V} (h : ∀ a : P × V₁, (a.2 : V) = y → x a = 0) : push x y = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun a ↦ h a.1 a.2

/-- A part of the covering, in the whole covering. -/
def up (b : P × V₁) : (⊤ : Subgroup Γ) × (Set.univ : Set V) :=
  (⟨b.1, Subgroup.mem_top _⟩, ⟨b.2, Set.mem_univ _⟩)

theorem up_injective : Function.Injective (up : P × V₁ → _) := fun a b h ↦ by
  have h1 : (a.1 : Γ) = b.1 := congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.1 : Γ)) h
  have h2 : (a.2 : V) = b.2 := congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.2 : V)) h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- A function on a part of the covering, extended by `0`. -/
def spread (x : P × V₁ → ℝ) : (⊤ : Subgroup Γ) × (Set.univ : Set V) → ℝ := Function.extend up x 0

theorem spread_up (x : P × V₁ → ℝ) (a : P × V₁) : spread x (up a) = x a := up_injective.extend_apply _ _ a

theorem spread_off (x : P × V₁ → ℝ) {b : (⊤ : Subgroup Γ) × (Set.univ : Set V)} (h : ¬∃ a : P × V₁, up a = b) :
    spread x b = 0 := Function.extend_apply' _ _ b h

theorem exists_up {x : P × V₁ → ℝ} {b : (⊤ : Subgroup Γ) × (Set.univ : Set V)} (h : spread x b ≠ 0) :
    ∃ a : P × V₁, up a = b ∧ x a ≠ 0 := by
  by_cases h1 : ∃ a : P × V₁, up a = b
  · obtain ⟨a, rfl⟩ := h1
    rw [spread_up] at h
    exact ⟨a, rfl, h⟩
  · exact absurd (spread_off x h1) h

theorem push_spread (x : P × V₁ → ℝ) (y : V) : push (spread x) y = push x y := by
  let j : {a : P × V₁ // (a.2 : V) = y} → {a : (⊤ : Subgroup Γ) × (Set.univ : Set V) // (a.2 : V) = y} :=
    fun a ↦ ⟨up a.1, a.2⟩
  have hj : Function.Injective j := fun a b h ↦ Subtype.ext (up_injective (congrArg Subtype.val h))
  have h1 := finsum_of_injective hj (f := fun b ↦ spread x b.1) fun b hb ↦ by
    obtain ⟨a, ha, -⟩ := exists_up hb
    have h2 : (a.2 : V) = y :=
      (congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.2 : V)) ha).trans b.2
    exact ⟨⟨a, h2⟩, Subtype.ext ha⟩
  exact h1.trans (finsum_congr fun a ↦ spread_up x a.1)

theorem spread_mem {x : P × V₁ → ℝ} (hx : x ∈ Realization (γ.cover P V₁)) :
    spread x ∈ Realization (γ.cover ⊤ Set.univ) := by
  refine ⟨⟨fun b ↦ ?_, fun b b' hb hadj ↦ ?_⟩, ?_, ?_⟩
  · by_cases h1 : ∃ a : P × V₁, up a = b
    · obtain ⟨a, rfl⟩ := h1
      rw [spread_up]
      exact hx.1.1 a
    · rw [spread_off x h1]
  · by_contra h
    rw [not_or] at h
    obtain ⟨a, rfl, ha⟩ := exists_up h.1
    obtain ⟨a', rfl, ha'⟩ := exists_up h.2
    rcases close_of_ne_zero hx.1 ha ha' with e | e
    · exact hb (congrArg up e)
    · exact hadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hb, ((SimpleGraph.fromRel_adj _ _ _).1 e).2⟩)
  · refine (hx.2.1.image up).subset fun b hb ↦ ?_
    obtain ⟨a, ha, h⟩ := exists_up hb
    exact ⟨a, h, ha⟩
  · refine (finsum_of_injective up_injective fun b hb ↦ ?_).trans
      ((finsum_congr fun a ↦ spread_up x a).trans hx.2.2)
    obtain ⟨a, ha, -⟩ := exists_up hb
    exact ⟨a, ha⟩

theorem continuous_spread : Continuous (spread : (P × V₁ → ℝ) → _) := by
  refine continuous_pi fun b ↦ ?_
  by_cases h1 : ∃ a : P × V₁, up a = b
  · obtain ⟨a, rfl⟩ := h1
    have e : (fun x : P × V₁ → ℝ ↦ spread x (up a)) = fun x ↦ x a := funext fun x ↦ spread_up x a
    rw [e]
    exact continuous_apply a
  · have e : (fun x : P × V₁ → ℝ ↦ spread x b) = fun _ ↦ 0 := funext fun x ↦ spread_off x h1
    rw [e]
    exact continuous_const

end Push

/-- The vertex `y` in the sheet `a` of the covering complex. -/
def sheet (a : Γ) (y : V) : (⊤ : Subgroup Γ) × (Set.univ : Set V) :=
  (⟨a, Subgroup.mem_top _⟩, ⟨y, Set.mem_univ _⟩)

theorem adj_sheet {y z : V} (h : G.Adj y z) :
    (γ.cover ⊤ Set.univ).Adj (sheet 1 y) (sheet (γ.g y z) z) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e ↦ h.ne
    (congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.2 : V)) e), Or.inl ⟨h, (one_mul _).symm⟩⟩

/-- The same vertex, as a point of the covering complex. -/
def pt (a : Γ) (y : V) : Realization (γ.cover ⊤ Set.univ) := vtx _ (sheet a y)

theorem pt_self (a : Γ) (y : V) : (γ.pt a y).1 (sheet a y) = 1 := vtx_self _

theorem pt_of_ne {a : Γ} {y : V} {b : (⊤ : Subgroup Γ) × (Set.univ : Set V)} (h : b ≠ sheet a y) :
    (γ.pt a y).1 b = 0 := vtx_of_ne h

theorem pt_of_snd {a : Γ} {y : V} {b : (⊤ : Subgroup Γ) × (Set.univ : Set V)} (h : (b.2 : V) ≠ y) :
    (γ.pt a y).1 b = 0 := γ.pt_of_ne fun e ↦
      h (congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.2 : V)) e)

theorem push_pt_self (a : Γ) (y : V) : push (γ.pt a y).1 y = 1 :=
  (push_at (c := sheet a y) fun _ _ hb ↦ γ.pt_of_ne hb).trans (γ.pt_self a y)

theorem push_pt_of_ne (a : Γ) {y z : V} (h : z ≠ y) : push (γ.pt a y).1 z = 0 :=
  push_off fun b hb ↦ γ.pt_of_snd (by rw [hb]; exact h)

theorem push_pt_nonneg (a : Γ) (y z : V) : 0 ≤ push (γ.pt a y).1 z := by
  by_cases h : z = y
  · rw [h, push_pt_self]
    exact zero_le_one
  · rw [γ.push_pt_of_ne a h]

theorem norm_push_pt [Fintype V] (a : Γ) (y : V) : ‖push (γ.pt a y).1‖ = 1 := by
  refine HalfCube.norm_eq_of (γ.push_pt_nonneg a y) (fun z ↦ ?_) (γ.push_pt_self a y)
  by_cases h : z = y
  · rw [h, push_pt_self]
  · rw [γ.push_pt_of_ne a h]
    exact zero_le_one

/-- The edge from the vertex `y` in the sheet `1` to `z`. -/
def edgePath {y z : V} (h : G.Adj y z) : Path (γ.pt 1 y) (γ.pt (γ.g y z) z) := straight (near_edge (γ.adj_sheet h))

theorem edgePath_apply {y z : V} (h : G.Adj y z) (s : unitInterval) (b : (⊤ : Subgroup Γ) × (Set.univ : Set V)) :
    (γ.edgePath h s).1 b = (1 - (s : ℝ)) * (γ.pt 1 y).1 b + s * (γ.pt (γ.g y z) z).1 b := rfl

theorem push_edge_left {y z : V} (h : G.Adj y z) (s : unitInterval) : push (γ.edgePath h s).1 y = 1 - (s : ℝ) := by
  have h1 : push (γ.edgePath h s).1 y = (γ.edgePath h s).1 (sheet 1 y) := push_at (c := sheet 1 y) fun b hb hne ↦ by
    have h2 : (b.2 : V) ≠ z := by
      rw [hb]
      exact h.ne
    rw [edgePath_apply, γ.pt_of_ne hne, γ.pt_of_snd h2, mul_zero, mul_zero, add_zero]
  have h3 : ((sheet (1 : Γ) y).2 : V) ≠ z := h.ne
  rw [h1, edgePath_apply, pt_self, γ.pt_of_snd h3, mul_one, mul_zero, add_zero]

theorem push_edge_right {y z : V} (h : G.Adj y z) (s : unitInterval) : push (γ.edgePath h s).1 z = s := by
  have h1 : push (γ.edgePath h s).1 z = (γ.edgePath h s).1 (sheet (γ.g y z) z) :=
    push_at (c := sheet (γ.g y z) z) fun b hb hne ↦ by
      have h2 : (b.2 : V) ≠ y := by
        rw [hb]
        exact h.ne.symm
      rw [edgePath_apply, γ.pt_of_ne hne, γ.pt_of_snd h2, mul_zero, mul_zero, add_zero]
  have h3 : ((sheet (γ.g y z) z).2 : V) ≠ y := h.ne.symm
  rw [h1, edgePath_apply, pt_self, γ.pt_of_snd h3, mul_one, mul_zero, zero_add]

theorem push_edge_of_ne {y z : V} (h : G.Adj y z) (s : unitInterval) {w : V} (h1 : w ≠ y) (h2 : w ≠ z) :
    push (γ.edgePath h s).1 w = 0 := push_off fun b hb ↦ by
  rw [← hb] at h1 h2
  rw [edgePath_apply, γ.pt_of_snd h1, γ.pt_of_snd h2, mul_zero, mul_zero, add_zero]

theorem push_edge_nonneg {y z : V} (h : G.Adj y z) (s : unitInterval) (w : V) : 0 ≤ push (γ.edgePath h s).1 w := by
  by_cases h1 : w = y
  · rw [h1, push_edge_left]
    exact sub_nonneg.2 s.2.2
  by_cases h2 : w = z
  · rw [h2, push_edge_right]
    exact s.2.1
  · rw [γ.push_edge_of_ne h s h1 h2]

end Voltage

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Fintype V]

/-! ## 3. The copy of the complex -/

theorem om_lam (u : V → ℝ) (y : V) : S.om y (S.lam u) = ((1 - 3 / 4 * (u y / ‖u‖) : ℝ) : ℂ) := by
  have h : ∀ b, S.lam u (S.ι (y, b)) = 3 / 8 * (u y / ‖u‖) := fun b ↦
    S.ι.injective.extend_apply _ _ (y, b)
  apply Complex.ext
  · rw [om_re, h, h, Complex.ofReal_re]
    ring
  · rw [om_im, h, h, Complex.ofReal_im]
    ring

theorem om_lam_zero {u : V → ℝ} {y : V} (h : u y = 0) : S.om y (S.lam u) = 1 := by
  rw [om_lam, h, zero_div, mul_zero, sub_zero, Complex.ofReal_one]

theorem norm_om_lam_top {u : V → ℝ} {y : V} (h : u y = ‖u‖) (h0 : 0 < u y) : ‖S.om y (S.lam u)‖ = 1 / 4 := by
  rw [om_lam, ← h, div_self h0.ne', Complex.norm_real]
  norm_num

theorem om_lam_pos {u : V → ℝ} (h0 : ∀ y, 0 ≤ u y) (y : V) : ∃ r : ℝ, 0 < r ∧ S.om y (S.lam u) = r := by
  refine ⟨_, ?_, S.om_lam u y⟩
  have h1 : u y / ‖u‖ ≤ 1 := div_le_one_of_le₀ (HalfCube.coord_le_norm h0 y) (norm_nonneg u)
  linarith

/-- A pair with the number `1` has no weight. -/
theorem nwt_eq_zero {x : S.U → ℝ} {y : V} (h : S.om y x = 1) : S.nwt y x = 0 := by
  by_contra h1
  have h2 := S.om_lt_of_nwt h1
  rw [h, norm_one] at h2
  norm_num at h2

/-! ## 4. The map to the circle, as one function -/

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The formula turns with the pairs. -/
theorem hAt_rot (y₀ : V) (a : V → ℝ) (x : S.U → ℝ) :
    S.hAt γ l y₀ (S.rot a x) = turn (∑ y, a y) * S.hAt γ l y₀ x := by
  have h1 : ∏ y, S.om y (S.rot a x) / (‖S.om y (S.rot a x)‖ : ℂ) =
      turn (∑ y, a y) * ∏ y, S.om y x / (‖S.om y x‖ : ℂ) := by
    calc ∏ y, S.om y (S.rot a x) / (‖S.om y (S.rot a x)‖ : ℂ)
        = ∏ y, turn (a y) * (S.om y x / (‖S.om y x‖ : ℂ)) :=
          Finset.prod_congr rfl fun y _ ↦ by rw [S.norm_om_rot, S.om_rot_apply, mul_div_assoc]
      _ = _ := by rw [Finset.prod_mul_distrib, turn_sum]
  rw [hAt_def, hAt_def, h1, mul_assoc]
  simp only [S.nwt_rot]

/-- If all pairs are positive real numbers, only the integers count. -/
theorem hAt_of_pos {x : S.U → ℝ} (h : ∀ y, ∃ r : ℝ, 0 < r ∧ S.om y x = r) (y₀ : V) :
    S.hAt γ l y₀ x = turn (∑ y, S.nwt y x * γ.zeta l y₀ y) := by
  have h1 : ∏ y, S.om y x / (‖S.om y x‖ : ℂ) = 1 := Finset.prod_eq_one fun y _ ↦ by
    obtain ⟨r, hr, e⟩ := h y
    rw [e, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  rw [hAt_def, h1, one_mul]

/-- The map from `Theta` to the circle. -/
def phase (x : S.Theta) : ℂ := S.hAt γ l x.2.2.2.choose x.1

theorem phase_eq (x : S.Theta) {y : V} (h : ‖S.om y x.1‖ ≤ 1 / 2) : S.phase γ l x = S.hAt γ l y x.1 :=
  S.hAt_eq γ l x.2 (x.2.2.2.choose_spec.le.trans (by norm_num)) h

theorem norm_phase (x : S.Theta) : ‖S.phase γ l x‖ = 1 := S.norm_hAt γ l x.2 _

theorem continuous_phase : Continuous (S.phase γ l) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := x.2.2.2
  have h1 : Continuous fun z : S.Theta ↦ S.hAt γ l y z.1 :=
    (S.continuousOn_hAt γ l y).comp_continuous continuous_subtypeVal fun z ↦ z.2
  have h2 : IsOpen {z : S.Theta | ‖S.om y z.1‖ < 1 / 2} :=
    isOpen_lt ((S.om_continuous y).comp continuous_subtypeVal).norm continuous_const
  have h3 : x ∈ {z : S.Theta | ‖S.om y z.1‖ < 1 / 2} := by
    change ‖S.om y x.1‖ < 1 / 2
    rw [hy]
    norm_num
  refine h1.continuousAt.congr (Filter.eventually_of_mem (h2.mem_nhds h3) fun z hz ↦ ?_)
  exact (S.phase_eq γ l z (le_of_lt hz)).symm

theorem phase_rot {x x' : S.Theta} {a : V → ℝ} (h : x'.1 = S.rot a x.1) :
    S.phase γ l x' = turn (∑ y, a y) * S.phase γ l x := by
  obtain ⟨y, hy⟩ := x.2.2.2
  have h1 : ‖S.om y x.1‖ ≤ 1 / 2 := hy.le.trans (by norm_num)
  have h2 : ‖S.om y x'.1‖ ≤ 1 / 2 := by
    rw [h, S.norm_om_rot]
    exact h1
  rw [S.phase_eq γ l x' h2, S.phase_eq γ l x h1, h, S.hAt_rot]

theorem mem_W_iff_phase (x : S.Theta) : x.1 ∈ S.W γ l ↔ S.phase γ l x = 1 := by
  obtain ⟨y, hy⟩ := x.2.2.2
  have h1 : ‖S.om y x.1‖ ≤ 1 / 2 := hy.le.trans (by norm_num)
  rw [S.phase_eq γ l x h1]
  exact S.mem_W_iff γ l x.2 h1

/-- **The map to the circle on an edge** of the copy of the complex. -/
theorem phase_edge {x : S.Theta} {u : V → ℝ} (hx : x.1 = S.lam u) {y z : V} (hyz : G.Adj y z)
    (h0 : ∀ w, 0 ≤ u w) (hne : ∀ w, w ≠ y → w ≠ z → u w = 0) (hpos : 0 < u y ∨ 0 < u z) :
    S.phase γ l x = turn (S.nwt z x.1 * γ.zeta l y z) := by
  have hr : ∀ w, ∃ r : ℝ, 0 < r ∧ S.om w x.1 = r := fun w ↦ by
    rw [hx]
    exact S.om_lam_pos h0 w
  have hn : ∀ w, w ≠ y ∧ w ≠ z → S.nwt w x.1 = 0 := fun w hw ↦ S.nwt_eq_zero (by
    rw [hx]
    exact S.om_lam_zero (hne w hw.1 hw.2))
  have hsum : S.nwt y x.1 + S.nwt z x.1 = 1 :=
    (Fintype.sum_eq_add y z hyz.ne hn).symm.trans (S.sum_nwt x.2)
  have hs : ∀ y₀, ∑ w, S.nwt w x.1 * (γ.zeta l y₀ w : ℝ) =
      S.nwt y x.1 * γ.zeta l y₀ y + S.nwt z x.1 * γ.zeta l y₀ z := fun y₀ ↦
    Fintype.sum_eq_add y z hyz.ne fun w hw ↦ by rw [hn w hw, zero_mul]
  rcases le_total (u z) (u y) with h | h
  · have h1 : u y = ‖u‖ := (HalfCube.norm_eq_of h0 (fun w ↦ by
      by_cases hy : w = y
      · rw [hy]
      by_cases hz : w = z
      · rw [hz]
        exact h
      · rw [hne w hy hz]
        exact h0 y) rfl).symm
    have h2 : 0 < u y := hpos.elim id fun h' ↦ h'.trans_le h
    have h3 : ‖S.om y x.1‖ ≤ 1 / 2 := by
      rw [hx, S.norm_om_lam_top h1 h2]
      norm_num
    rw [S.phase_eq γ l x h3, S.hAt_of_pos γ l hr, hs, γ.zeta_self, Int.cast_zero, mul_zero, zero_add]
  · have h1 : u z = ‖u‖ := (HalfCube.norm_eq_of h0 (fun w ↦ by
      by_cases hz : w = z
      · rw [hz]
      by_cases hy : w = y
      · rw [hy]
        exact h
      · rw [hne w hy hz]
        exact h0 z) rfl).symm
    have h2 : 0 < u z := hpos.elim (fun h' ↦ h'.trans_le h) id
    have h3 : ‖S.om z x.1‖ ≤ 1 / 2 := by
      rw [hx, S.norm_om_lam_top h1 h2]
      norm_num
    rw [S.phase_eq γ l x h3, S.hAt_of_pos γ l hr, hs, γ.zeta_self, Int.cast_zero, mul_zero, add_zero,
      γ.zeta_symm l hyz]
    have e : S.nwt z x.1 * (γ.zeta l y z : ℝ) =
        S.nwt y x.1 * ((-γ.zeta l y z : ℤ) : ℝ) + (γ.zeta l y z : ℝ) := by
      rw [Int.cast_neg]
      linear_combination (γ.zeta l y z : ℝ) * hsum
    rw [e, turn_add, turn_int, mul_one]

/-- On the part of the complex over which `l` is trivial, the map to the circle is `1`. -/
theorem phase_sub {x : S.Theta} {u : V → ℝ} (hx : x.1 = S.lam u) (h0 : ∀ w, 0 ≤ u w) {V₁ : Set V}
    (hV : ∀ w, u w ≠ 0 → w ∈ V₁) (hl : ∀ y ∈ V₁, ∀ z ∈ V₁, G.Adj y z → γ.zeta l y z = 0) :
    S.phase γ l x = 1 := by
  have hr : ∀ w, ∃ r : ℝ, 0 < r ∧ S.om w x.1 = r := fun w ↦ by
    rw [hx]
    exact S.om_lam_pos h0 w
  have hin : ∀ w, ‖S.om w x.1‖ ≤ 1 / 2 → w ∈ V₁ := fun w hw ↦ hV w fun h ↦ by
    rw [hx, S.om_lam_zero h, norm_one] at hw
    norm_num at hw
  obtain ⟨y, hy⟩ := x.2.2.2
  have h1 : ‖S.om y x.1‖ ≤ 1 / 2 := hy.le.trans (by norm_num)
  have hs : ∑ w, S.nwt w x.1 * (γ.zeta l y w : ℝ) = 0 := Finset.sum_eq_zero fun w _ ↦ by
    by_cases hw : S.nwt w x.1 = 0
    · rw [hw, zero_mul]
    have h2 : ‖S.om w x.1‖ ≤ 1 / 2 := (S.om_lt_of_nwt hw).le.trans (by norm_num)
    by_cases hyw : y = w
    · rw [hyw, γ.zeta_self, Int.cast_zero, mul_zero]
    · rw [hl y (hin y h1) w (hin w h2) (S.adj_of_near x.2 h1 h2 hyw), Int.cast_zero, mul_zero]
  rw [S.phase_eq γ l x h1, S.hAt_of_pos γ l hr, hs, turn_zero]

/-! ## 5. Functions from `Theta` to the circle, and their heights -/

/-- What is needed of a function `h` from `Theta` to the circle: `h` turns `m y` times with the circle of `y`, and on the
copy of the complex it is `1` at the vertices and turns `l (g y z)` times along the edge from `y` to `z`. -/
structure Circ (h : S.Theta → ℂ) (m : V → ℤ) : Prop where
  cont : Continuous h
  norm : ∀ x, ‖h x‖ = 1
  rot : ∀ (x x' : S.Theta) (a : V → ℝ), x'.1 = S.rot a x.1 → h x' = turn (∑ y, a y * m y) * h x
  vert : ∀ (x : S.Theta) (u : V → ℝ) (y : V), x.1 = S.lam u → (∀ w, 0 ≤ u w) → (∀ w, w ≠ y → u w = 0) →
    0 < u y → h x = 1
  edge : ∀ (x : S.Theta) (u : V → ℝ) (y z : V), x.1 = S.lam u → G.Adj y z → (∀ w, 0 ≤ u w) →
    (∀ w, w ≠ y → w ≠ z → u w = 0) → (0 < u y ∨ 0 < u z) → h x = turn (S.nwt z x.1 * γ.zeta l y z)

theorem circ_phase : S.Circ γ l (S.phase γ l) fun _ ↦ 1 where
  cont := S.continuous_phase γ l
  norm := S.norm_phase γ l
  rot _ _ _ h := by
    rw [S.phase_rot γ l h]
    simp only [Int.cast_one, mul_one]
  vert _ _ y hx h0 hne _ := by
    refine S.phase_sub γ l hx h0 (V₁ := {y}) (fun w hw ↦ not_not.1 fun h ↦ hw (hne w h)) fun a ha b hb hab ↦ ?_
    exact absurd ((show a = y from ha).trans (show b = y from hb).symm) hab.ne
  edge _ _ _ _ hx hyz h0 hne hpos := S.phase_edge γ l hx hyz h0 hne hpos

/-- The direction of the pair of `y`. -/
def dir (y : V) (x : S.Theta) : ℂ := S.om y x.1 / (‖S.om y x.1‖ : ℂ)

omit [Fintype V] in
theorem dir_of_pos {y : V} {x : S.Theta} (h : ∃ r : ℝ, 0 < r ∧ S.om y x.1 = r) : S.dir y x = 1 := by
  obtain ⟨r, hr, e⟩ := h
  rw [dir, e, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self (Complex.ofReal_ne_zero.2 hr.ne')]

omit [Fintype V] in
theorem dir_rot {y : V} {x x' : S.Theta} {a : V → ℝ} (h : x'.1 = S.rot a x.1) :
    S.dir y x' = turn (a y) * S.dir y x := by
  rw [dir, h, S.norm_om_rot, S.om_rot_apply, mul_div_assoc]
  rfl

theorem circ_dir [DecidableEq V] (y₀ : V) : S.Circ γ 1 (S.dir y₀) (Pi.single y₀ 1) where
  cont := ((S.om_continuous y₀).comp continuous_subtypeVal).div (Complex.continuous_ofReal.comp
    ((S.om_continuous y₀).comp continuous_subtypeVal).norm) fun x ↦
      Complex.ofReal_ne_zero.2 (S.norm_om_pos y₀ x).ne'
  norm x := by
    rw [dir, norm_div, Complex.norm_real, norm_norm]
    exact div_self (S.norm_om_pos y₀ x).ne'
  rot _ _ a h := by
    have h1 : ∑ y, a y * ((Pi.single y₀ 1 : V → ℤ) y : ℝ) = a y₀ := by
      rw [Fintype.sum_eq_single y₀ fun w hw ↦ by rw [Pi.single_eq_of_ne hw, Int.cast_zero, mul_zero],
        Pi.single_eq_same, Int.cast_one, mul_one]
    rw [h1]
    exact S.dir_rot h
  vert _ _ _ hx h0 _ _ := S.dir_of_pos (by
    rw [hx]
    exact S.om_lam_pos h0 y₀)
  edge _ _ y z hx _ h0 _ _ := by
    have h1 : γ.zeta 1 y z = 0 := rfl
    rw [h1, Int.cast_zero, mul_zero, turn_zero]
    refine S.dir_of_pos ?_
    rw [hx]
    exact S.om_lam_pos h0 y₀

/-- **The height of a function to the circle, on the covering of `Theta`.** It is a function to the real line, the group
changes it by the numbers `m` and `l`, and it is `l a` at the vertices in the sheet `a`. -/
theorem exists_level [DecidableEq V] [Nonempty V] {h : S.Theta → ℂ} {m : V → ℤ} (hh : S.Circ γ l h m)
    (hf : γ.transport.Full) {E : Type} [TopologicalSpace E] [MulAction γ.Cgrp E] {p : E → S.Theta}
    (hE : IsThetaCover S γ p) :
    ∃ (k : E → ℝ) (χ : γ.Cgrp →* Multiplicative ℤ), Continuous k ∧ (∀ e, turn (k e) = h (p e)) ∧
      (∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ)) ∧ (∀ a, χ (γ.ofG a) = l a) ∧
      (∀ y, χ (γ.t y) = Multiplicative.ofAdd (m y)) ∧
      ∃ q : C(Realization (γ.cover ⊤ Set.univ), E), (∀ ξ, (p (q ξ) : S.U → ℝ) = S.lam (Voltage.push ξ.1)) ∧
        (∀ (a : Γ) (ξ ξ' : Realization (γ.cover ⊤ Set.univ)),
          (∀ b : (⊤ : Subgroup Γ) × (Set.univ : Set V),
            ξ'.1 (⟨a * b.1, Subgroup.mem_top _⟩, b.2) = ξ.1 b) → q ξ' = γ.ofG a • q ξ) ∧
        ∀ a y, k (q (γ.pt a y)) = (Multiplicative.toAdd (l a) : ℤ) := by
  have cov := hE.covering.isCoveringMap
  haveI := hE.point.simplyConnected
  haveI := S.locallyPathConnected_Theta
  haveI := locallyPathConnected_of_cover cov
  obtain ⟨k, hk, hkh⟩ : ∃ k : E → ℝ, Continuous k ∧ ∀ e, turn (k e) = h (p e) :=
    exists_height (hh.cont.comp cov.continuous) fun e ↦ hh.norm (p e)
  obtain ⟨χ', hχ'⟩ := exists_char (h := h) hE.covering hk hkh
  obtain ⟨q, hq, hqa⟩ := hE.base
  have hom : ∀ a y z, z ≠ y → S.om z (p (q (γ.pt a y))).1 = 1 := fun a y z hz ↦ by
    rw [hq]
    exact S.om_lam_zero (γ.push_pt_of_ne a hz)
  -- along an edge
  have hedge : ∀ y z, G.Adj y z → k (q (γ.pt (γ.g y z) z)) = k (q (γ.pt 1 y)) + γ.zeta l y z := by
    intro y z hyz
    have hph : ∀ s : unitInterval, h (p (q (γ.edgePath hyz s))) =
        turn (S.nwt z (p (q (γ.edgePath hyz s))).1 * γ.zeta l y z) := fun s ↦
      hh.edge _ _ y z (hq _) hyz (γ.push_edge_nonneg hyz s) (fun w ↦ γ.push_edge_of_ne hyz s) (by
        rw [γ.push_edge_left, γ.push_edge_right]
        rcases le_total (s : ℝ) (1 / 2) with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
    have hcont : Continuous fun s : unitInterval ↦ q (γ.edgePath hyz s) := q.continuous.comp (γ.edgePath hyz).continuous
    have hF : Continuous fun s : unitInterval ↦
        k (q (γ.edgePath hyz s)) - S.nwt z (p (q (γ.edgePath hyz s))).1 * γ.zeta l y z :=
      (hk.comp hcont).sub (((S.continuousOn_nwt z).comp_continuous (continuous_subtypeVal.comp
        (cov.continuous.comp hcont)) fun s ↦ (p (q (γ.edgePath hyz s))).2).mul continuous_const)
    have hF1 : ∀ s : unitInterval, turn (k (q (γ.edgePath hyz s)) -
        S.nwt z (p (q (γ.edgePath hyz s))).1 * γ.zeta l y z) = 1 := fun s ↦ by
      obtain ⟨n, hn⟩ := turn_eq_turn ((hkh (q (γ.edgePath hyz s))).trans (hph s))
      exact turn_eq_one_iff.2 ⟨n, hn⟩
    have h1 : k (q (γ.edgePath hyz 0)) - S.nwt z (p (q (γ.edgePath hyz 0))).1 * γ.zeta l y z =
        k (q (γ.edgePath hyz 1)) - S.nwt z (p (q (γ.edgePath hyz 1))).1 * γ.zeta l y z :=
      eq_of_turn_eq_one hF hF1 0 1
    have hn0 : S.nwt z (p (q (γ.pt 1 y))).1 = 0 := S.nwt_eq_zero (hom 1 y z hyz.ne.symm)
    have hn1 : S.nwt z (p (q (γ.pt (γ.g y z) z))).1 = 1 :=
      (Fintype.sum_eq_single z fun w hw ↦ S.nwt_eq_zero (hom (γ.g y z) z w hw)).symm.trans
        (S.sum_nwt (p (q (γ.pt (γ.g y z) z))).2)
    rw [(γ.edgePath hyz).source, (γ.edgePath hyz).target, hn0, hn1, zero_mul, sub_zero, one_mul] at h1
    linarith
  -- in the sheet `a`
  have hsheet : ∀ a y, k (q (γ.pt a y)) = k (q (γ.pt 1 y)) +
      (Multiplicative.toAdd (χ' (γ.ofG a)) : ℤ) := fun a y ↦ by
    have h1 : q (γ.pt a y) = γ.ofG a • q (γ.pt 1 y) := hqa a (γ.pt 1 y) (γ.pt a y) fun b ↦ by
      by_cases hb : b = Voltage.sheet 1 y
      · rw [hb]
        have e : ((⟨a * (Voltage.sheet (1 : Γ) y).1, Subgroup.mem_top _⟩, (Voltage.sheet (1 : Γ) y).2) :
            (⊤ : Subgroup Γ) × (Set.univ : Set V)) = Voltage.sheet a y :=
          Prod.ext (Subtype.ext (mul_one a)) rfl
        exact (congrArg (γ.pt a y).1 e).trans ((γ.pt_self a y).trans (γ.pt_self 1 y).symm)
      · refine (γ.pt_of_ne fun e ↦ hb ?_).trans (γ.pt_of_ne hb).symm
        have e1 : a * (b.1 : Γ) = a :=
          congrArg (fun c : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (c.1 : Γ)) e
        have e2 : b.2 = (Voltage.sheet a y).2 := (Prod.ext_iff.1 e).2
        exact Prod.ext (Subtype.ext (mul_eq_left.1 e1)) e2
    rw [h1, hχ']
  -- the coboundary
  let δ : Γ →* Multiplicative ℝ :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp (χ'.comp γ.ofG / l)
  have hδ : ∀ a, δ a = Multiplicative.ofAdd
      (((Multiplicative.toAdd (χ' (γ.ofG a)) : ℤ) : ℝ) - (Multiplicative.toAdd (l a) : ℤ)) := fun a ↦ by
    have h1 : δ a = Multiplicative.ofAdd
        (((Multiplicative.toAdd (χ' (γ.ofG a) / l a) : ℤ)) : ℝ) := rfl
    rw [h1, toAdd_div, Int.cast_sub]
  let d : V → Multiplicative ℝ := fun y ↦ Multiplicative.ofAdd (k (q (γ.pt 1 y)))
  have hd : ∀ y z, d y * (d z)⁻¹ = Multiplicative.ofAdd (k (q (γ.pt 1 y)) - k (q (γ.pt 1 z))) := fun _ _ ↦
    ((ofAdd_sub _ _).trans (div_eq_mul_inv _ _)).symm
  have hcob := γ.coboundary hf δ d fun y z hyz ↦ by
    rw [hδ, hd]
    have h1 := hedge y z hyz
    rw [hsheet (γ.g y z) z] at h1
    have h2 : (γ.zeta l y z : ℝ) = (Multiplicative.toAdd (l (γ.g y z)) : ℤ) := rfl
    rw [h2] at h1
    exact congrArg Multiplicative.ofAdd (by linarith)
  let y₀ : V := Classical.arbitrary V
  have hΓ : ∀ a, χ' (γ.ofG a) = l a := fun a ↦ by
    have h1 := hcob a y₀ y₀
    rw [hδ, hd, sub_self] at h1
    have h2 : ((Multiplicative.toAdd (χ' (γ.ofG a)) : ℤ) : ℝ) - (Multiplicative.toAdd (l a) : ℤ) = 0 :=
      congrArg Multiplicative.toAdd h1
    have h3 : (Multiplicative.toAdd (χ' (γ.ofG a)) : ℤ) = Multiplicative.toAdd (l a) := by
      exact_mod_cast sub_eq_zero.1 h2
    exact Multiplicative.toAdd.injective h3
  have hconst : ∀ y, k (q (γ.pt 1 y)) = k (q (γ.pt 1 y₀)) := fun y ↦ by
    have h1 := hcob 1 y y₀
    rw [map_one, hd] at h1
    have h2 : (0 : ℝ) = k (q (γ.pt 1 y)) - k (q (γ.pt 1 y₀)) := congrArg Multiplicative.toAdd h1
    linarith
  -- the circles
  have htop : ∀ a y, ‖S.om y (p (q (γ.pt a y))).1‖ ≤ 1 / 2 := fun a y ↦ by
    rw [hq, S.norm_om_lam_top ((γ.push_pt_self a y).trans (γ.norm_push_pt a y).symm)
      (by rw [γ.push_pt_self]; exact one_pos)]
    norm_num
  have hcirc : ∀ y, χ' (γ.t y) = Multiplicative.ofAdd (m y) := fun y ↦ by
    obtain ⟨c, Q, hQ0, hQ, hQ1⟩ := hE.turn (q (γ.pt 1 y)) y (htop 1 y)
    have h1 : ∀ s : ℝ, turn (k (Q s) - k (Q 0) - s * m y) = 1 := fun s ↦ by
      have h2 := hh.rot _ _ _ (hQ s)
      have h3 : ∑ w, (Pi.single y s : V → ℝ) w * (m w : ℝ) = s * m y := by
        rw [Fintype.sum_eq_single y fun w hw ↦ by rw [Pi.single_eq_of_ne hw, zero_mul], Pi.single_eq_same]
      rw [h3, ← hkh, ← hkh, ← turn_add] at h2
      obtain ⟨n, hn⟩ := turn_eq_turn h2
      refine turn_eq_one_iff.2 ⟨n, ?_⟩
      rw [← hn, hQ0]
      ring
    have h3 : k (Q 1) - k (Q 0) - 1 * m y = k (Q 0) - k (Q 0) - 0 * m y := eq_of_turn_eq_one
      (((hk.comp Q.continuous).sub continuous_const).sub (continuous_id.mul continuous_const)) h1 1 0
    have h4 : χ' (c * γ.t y * c⁻¹) = χ' (γ.t y) := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ' c), mul_inv_cancel_right]
    rw [hQ1, hQ0, hχ', h4] at h3
    have h5 : ((Multiplicative.toAdd (χ' (γ.t y)) : ℤ) : ℝ) = m y := by linarith
    have h6 : (Multiplicative.toAdd (χ' (γ.t y)) : ℤ) = m y := by exact_mod_cast h5
    exact Multiplicative.toAdd.injective h6
  -- normalize
  have hint : turn (k (q (γ.pt 1 y₀))) = 1 := by
    rw [hkh]
    exact hh.vert _ _ y₀ (hq _) (γ.push_pt_nonneg 1 y₀) (fun w hw ↦ γ.push_pt_of_ne 1 hw) (by
      rw [γ.push_pt_self]
      exact one_pos)
  refine ⟨fun e ↦ k e - k (q (γ.pt 1 y₀)), χ', hk.sub continuous_const, fun e ↦ ?_, fun c e ↦ ?_, hΓ, hcirc, q, hq,
    hqa, fun a y ↦ ?_⟩
  · have h1 := turn_add (k e - k (q (γ.pt 1 y₀))) (k (q (γ.pt 1 y₀)))
    rw [sub_add_cancel, hint, mul_one] at h1
    exact h1.symm.trans (hkh e)
  · change k (c • e) - _ = k e - _ + _
    rw [hχ']
    ring
  · change k (q (γ.pt a y)) - k (q (γ.pt 1 y₀)) = _
    rw [hsheet, hconst, hΓ]
    ring

end Sphere

end

end AsphericalHopfQuestion.Aspherical

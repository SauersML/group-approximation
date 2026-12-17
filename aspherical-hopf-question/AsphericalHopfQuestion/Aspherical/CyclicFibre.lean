/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion
public import AsphericalHopfQuestion.Aspherical.Turn

/-!
# Lifting a flow to a covering, and the covering of a fibre over the circle

Let `p : E → X` be a covering with the group `C`, and `E` simply connected and locally path connected.

* `exists_lift`: an action of a real vector space on a part `Y` of `X` lifts to an action on the part of `E` over `Y`.
  The lift is unique (`IsFlowLift.eq`), it is an action again (`IsFlowLift.add`), and it commutes with `C` (`IsFlowLift.smul`).
* `exists_height`: a map `X → circle` lifts to a function `k : E → ℝ`, and `C` changes `k` by a homomorphism `C → ℤ`
  (`exists_char`).
* Suppose that some element of `C` has height one. Then the zeros of `k` are a covering of the fibre of `X → circle`, with
  the kernel of `C → ℤ` as its group (`fib_covering`).
* Now let a flow turn the circle with constant speed. Then `E` retracts to the zeros of `k` along the flow. So they are
  simply connected and have no homology in positive degrees, if `E` is so (`fib_weakPoint`). The time `-1` of the flow
  lifts to them, and acts on the group as conjugation by an element of height one (`exists_beta`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Sphere
open scoped unitInterval

noncomputable section

/-! ## 1. Lifts of actions -/

section Lift

variable {X E C L : Type*} [TopologicalSpace X] [TopologicalSpace E] [AddCommGroup L] [TopologicalSpace L]
  {p : E → X} {φ : L → X → X} {Y : Set X} {Φ : L → E → E}

/-- `L` acts on the part `Y` of `X`. -/
structure ActsOn (φ : L → X → X) (Y : Set X) : Prop where
  cont : ContinuousOn (fun q : L × X ↦ φ q.1 q.2) (Set.univ ×ˢ Y)
  maps : ∀ a, ∀ x ∈ Y, φ a x ∈ Y
  zero : ∀ x ∈ Y, φ 0 x = x
  add : ∀ a b, ∀ x ∈ Y, φ a (φ b x) = φ (a + b) x

/-- `Φ` is a lift of `φ` to the part of `E` over `Y`. -/
structure IsFlowLift (p : E → X) (φ : L → X → X) (Y : Set X) (Φ : L → E → E) : Prop where
  cont : ContinuousOn (fun q : L × E ↦ Φ q.1 q.2) (Set.univ ×ˢ (p ⁻¹' Y))
  proj : ∀ a e, p e ∈ Y → p (Φ a e) = φ a (p e)
  zero : ∀ e, p e ∈ Y → Φ 0 e = e

theorem ActsOn.continuous {A : Type*} [TopologicalSpace A] (h : ActsOn φ Y) {f : A → L} {g : A → X}
    (hf : Continuous f) (hg : Continuous g) (hY : ∀ a, g a ∈ Y) : Continuous fun a ↦ φ (f a) (g a) :=
  h.cont.comp_continuous (hf.prodMk hg) fun a ↦ ⟨Set.mem_univ _, hY a⟩

omit [TopologicalSpace X] in
theorem IsFlowLift.continuous {A : Type*} [TopologicalSpace A] (h : IsFlowLift p φ Y Φ) {f : A → L} {g : A → E}
    (hf : Continuous f) (hg : Continuous g) (hY : ∀ a, p (g a) ∈ Y) : Continuous fun a ↦ Φ (f a) (g a) :=
  h.cont.comp_continuous (hf.prodMk hg) fun a ↦ ⟨Set.mem_univ _, hY a⟩

/-- **An action of a real vector space lifts to a covering.** -/
theorem exists_lift [Module ℝ L] [ContinuousSMul ℝ L] (cov : IsCoveringMap p) (h : ActsOn φ Y) :
    ∃ Φ : L → E → E, IsFlowLift p φ Y Φ := by
  classical
  let H : C(I × (L × (p ⁻¹' Y)), X) := ⟨fun q ↦ φ ((q.1 : ℝ) • q.2.1) (p q.2.2),
    h.continuous ((continuous_subtypeVal.comp continuous_fst).smul (continuous_fst.comp continuous_snd))
      (cov.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
      fun q ↦ q.2.2.2⟩
  let f : C(L × (p ⁻¹' Y), E) := ⟨fun q ↦ q.2, continuous_subtypeVal.comp continuous_snd⟩
  have h0 : ∀ q, H (0, q) = p (f q) := fun q ↦ by
    change φ (((0 : I) : ℝ) • q.1) (p q.2) = p q.2
    rw [Set.Icc.coe_zero, zero_smul]
    exact h.zero _ q.2.2
  let K := cov.liftHomotopy H f h0
  have hK : ∀ q, p (K q) = H q := fun q ↦ congrFun (cov.liftHomotopy_lifts H f h0) q
  have hK0 : ∀ q, K (0, q) = q.2 := fun q ↦ cov.liftHomotopy_zero H f h0 q
  let Φ : L → E → E := fun a e ↦ if he : p e ∈ Y then K (1, (a, ⟨e, he⟩)) else e
  have hΦ : ∀ a e (he : p e ∈ Y), Φ a e = K (1, (a, ⟨e, he⟩)) := fun a e he ↦ dif_pos he
  refine ⟨Φ, ⟨?_, fun a e he ↦ ?_, fun e he ↦ ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e1 : (Set.univ ×ˢ (p ⁻¹' Y)).domRestrict (fun q : L × E ↦ Φ q.1 q.2) =
        fun q : (Set.univ ×ˢ (p ⁻¹' Y) : Set (L × E)) ↦ K (1, (q.1.1, ⟨q.1.2, q.2.2⟩)) :=
      funext fun q ↦ hΦ _ _ q.2.2
    rw [e1]
    refine K.continuous.comp (continuous_const.prodMk ((continuous_fst.comp continuous_subtypeVal).prodMk ?_))
    exact (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  · rw [hΦ a e he, hK]
    change φ (((1 : I) : ℝ) • a) (p e) = _
    rw [Set.Icc.coe_one, one_smul]
  · rw [hΦ 0 e he]
    have h1 : (fun t : I ↦ K (t, (0, ⟨e, he⟩))) = fun _ ↦ e := by
      refine cov.eq_of_comp_eq (K.continuous.comp (Continuous.prodMk_left _)) continuous_const
        (funext fun t ↦ ?_) 0 (hK0 _)
      change p (K (t, (0, ⟨e, he⟩))) = p e
      rw [hK]
      change φ ((t : ℝ) • (0 : L)) (p e) = p e
      rw [smul_zero]
      exact h.zero _ he
    exact congrFun h1 1

theorem IsFlowLift.maps (hΦ : IsFlowLift p φ Y Φ) (h : ActsOn φ Y) {e : E} (he : p e ∈ Y) (a : L) : p (Φ a e) ∈ Y := by
  rw [hΦ.proj a e he]
  exact h.maps a _ he

section Unique

variable [PreconnectedSpace L] (cov : IsCoveringMap p) (h : ActsOn φ Y) (hΦ : IsFlowLift p φ Y Φ)
include cov hΦ

/-- **The lift is unique**: only one map from `L` over the orbit of `p e` begins at `e`. -/
theorem IsFlowLift.eq {e : E} (he : p e ∈ Y) {g : L → E} (hg : Continuous g) (hp : ∀ a, p (g a) = φ a (p e))
    (h0 : g 0 = e) (a : L) : g a = Φ a e :=
  congrFun (cov.eq_of_comp_eq hg (hΦ.continuous continuous_id continuous_const fun _ ↦ he)
    (funext fun a ↦ (hp a).trans (hΦ.proj a e he).symm) 0 (h0.trans (hΦ.zero e he).symm)) a

include h in
/-- The lift is an action. -/
theorem IsFlowLift.add [ContinuousAdd L] {e : E} (he : p e ∈ Y) (a b : L) : Φ a (Φ b e) = Φ (a + b) e := by
  refine (hΦ.eq cov (hΦ.maps h he b) (g := fun a ↦ Φ (a + b) e)
    (hΦ.continuous (continuous_id.add continuous_const) continuous_const fun _ ↦ he) (fun a ↦ ?_) ?_ a).symm
  · rw [hΦ.proj _ e he, hΦ.proj b e he, h.add a b _ he]
  · rw [zero_add]

/-- The lift commutes with the group of the covering. -/
theorem IsFlowLift.smul [Group C] [MulAction C E] (hp : IsQuotientCoveringMap p C) {e : E} (he : p e ∈ Y) (a : L)
    (c : C) : Φ a (c • e) = c • Φ a e := by
  haveI := hp.toContinuousConstSMul
  have he' : p (c • e) ∈ Y := by
    rw [hp.map_smul]
    exact he
  refine (hΦ.eq cov he' (g := fun a ↦ c • Φ a e)
    ((hΦ.continuous continuous_id continuous_const fun _ ↦ he).const_smul c) (fun a ↦ ?_) ?_ a).symm
  · rw [hp.map_smul, hp.map_smul, hΦ.proj a e he]
  · rw [hΦ.zero e he]

end Unique

end Lift

/-! ## 2. The height -/

section Height

theorem turn_eq_one_iff {t : ℝ} : turn t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    refine ⟨n, ?_⟩
    have h1 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h2 : (t : ℂ) = n := mul_right_cancel₀ h1 (by rw [← hn]; ring)
    exact_mod_cast h2
  · rintro ⟨n, rfl⟩
    exact (Complex.exp_eq_one_iff).2 ⟨n, by push_cast; ring⟩

theorem turn_eq_turn {s t : ℝ} (h : turn s = turn t) : ∃ n : ℤ, s - t = n := by
  refine turn_eq_one_iff.1 ?_
  have h1 := turn_add (s - t) t
  rw [sub_add_cancel, h] at h1
  have h2 : turn t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_turn]; exact one_ne_zero)
  exact (mul_eq_right₀ h2).1 h1.symm

/-- A continuous function with integer values on a connected space is constant. -/
theorem eq_of_turn_eq_one {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f : A → ℝ} (hf : Continuous f)
    (h : ∀ a, turn (f a) = 1) (a b : A) : f a = f b := by
  have key : ∀ a b, ¬ f a < f b := by
    intro a b hab
    obtain ⟨m, hm⟩ := turn_eq_one_iff.1 (h a)
    obtain ⟨n, hn⟩ := turn_eq_one_iff.1 (h b)
    have hmn : m + 1 ≤ n := by
      rw [hm, hn] at hab
      exact_mod_cast hab
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hf (c := (m : ℝ) + 1 / 2)
      ⟨a, by linarith⟩ ⟨b, by linarith⟩
    obtain ⟨k, hk⟩ := turn_eq_one_iff.1 (h c)
    rw [hk] at hc
    have h1 : (m : ℝ) < k := by linarith
    have h2 : (k : ℝ) < m + 1 := by linarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m + 1 := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.1 (key b a)) (not_lt.1 (key a b))

/-- **A map to the circle has a height** on a simply connected and locally path connected space. -/
theorem exists_height {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {h : E → ℂ} (hc : Continuous h) (h1 : ∀ e, ‖h e‖ = 1) :
    ∃ k : E → ℝ, Continuous k ∧ ∀ e, turn (k e) = h e := by
  let e₀ : E := Classical.arbitrary E
  have h0 : ∀ e, h e ≠ 0 := fun e ↦ norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  let c : C(E, AddCircle (2 * Real.pi)) := ⟨fun e ↦ ((h e).arg : Real.Angle),
    continuous_iff_continuousAt.2 fun e ↦
      (Complex.continuousAt_arg_coe_angle (h0 e)).comp hc.continuousAt⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts c e₀
    (h e₀).arg rfl
  refine ⟨fun e ↦ F e / (2 * Real.pi), F.continuous.div_const _, fun e ↦ ?_⟩
  have h2 : ((F e : ℝ) : Real.Angle) = ((h e).arg : Real.Angle) := congrFun hF e
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h3 : F e / (2 * Real.pi) = (h e).arg / (2 * Real.pi) + n := by
    rw [div_add' _ _ _ hpi]
    congr 1
    linarith
  have h4 : turn ((h e).arg / (2 * Real.pi)) = h e := by
    have h7 : 2 * Real.pi * ((h e).arg / (2 * Real.pi)) = (h e).arg := by field_simp
    have h5 : (2 * Real.pi * (((h e).arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I : ℂ) =
        (h e).arg * Complex.I := by
      have h8 := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) h7
      push_cast at h8 ⊢
      exact h8
    have h6 := Complex.norm_mul_exp_arg_mul_I (h e)
    rw [h1, Complex.ofReal_one, one_mul] at h6
    unfold turn
    rw [h5]
    exact h6
  change turn (F e / (2 * Real.pi)) = h e
  rw [h3, turn_add, h4, turn_eq_one_iff.2 ⟨n, rfl⟩, mul_one]

variable {X E C : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group C] [MulAction C E] {p : E → X}
  {h : X → ℂ} {k : E → ℝ}

/-- The group of the covering changes the height by a homomorphism to the integers. -/
theorem exists_char [ConnectedSpace E] (hp : IsQuotientCoveringMap p C) (hk : Continuous k)
    (hkh : ∀ e, turn (k e) = h (p e)) :
    ∃ χ : C →* Multiplicative ℤ, ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ) := by
  haveI := hp.toContinuousConstSMul
  let e₀ : E := Classical.arbitrary E
  have h1 : ∀ c : C, ∃ n : ℤ, ∀ e, k (c • e) = k e + n := fun c ↦ by
    have h2 : ∀ e, turn (k (c • e) - k e) = 1 := fun e ↦ by
      obtain ⟨n, hn⟩ := turn_eq_turn (s := k (c • e)) (t := k e) (by rw [hkh, hkh, hp.map_smul])
      exact turn_eq_one_iff.2 ⟨n, hn⟩
    obtain ⟨n, hn⟩ := turn_eq_one_iff.1 (h2 e₀)
    refine ⟨n, fun e ↦ ?_⟩
    have h3 := eq_of_turn_eq_one ((hk.comp (continuous_const_smul c)).sub hk) h2 e e₀
    have h4 : k (c • e) - k e = n := h3.trans hn
    linarith
  choose n hn using h1
  have hinj : ∀ {a b : ℤ}, k e₀ + a = k e₀ + b → a = b := fun hab ↦ by
    exact_mod_cast add_left_cancel hab
  refine ⟨⟨⟨fun c ↦ Multiplicative.ofAdd (n c), ?_⟩, fun c d ↦ ?_⟩, hn⟩
  · have h2 := hn 1 e₀
    rw [one_smul] at h2
    have h3 : n 1 = 0 := hinj (by rw [← h2, Int.cast_zero, add_zero])
    exact congrArg Multiplicative.ofAdd h3
  · have h2 := hn (c * d) e₀
    rw [mul_smul, hn c, hn d] at h2
    have h3 : n (c * d) = n c + n d := hinj (by rw [← h2]; push_cast; ring)
    exact congrArg Multiplicative.ofAdd h3

end Height

/-! ## 3. The covering of the fibre -/

section Fibre

variable {X E C : Type} [TopologicalSpace X] [TopologicalSpace E] [Group C] [MulAction C E] {p : E → X}
  {h : X → ℂ} {k : E → ℝ} {χ : C →* Multiplicative ℤ} {φ : ℝ → X → X} {Φ : ℝ → E → E}

/-- The covering of the fibre: the points of height `0`. -/
abbrev Fib (k : E → ℝ) : Type := {e : E // k e = 0}

omit [TopologicalSpace E] in
theorem height_ker (hχ : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ)) (n : χ.ker) (e : E) :
    k ((n : C) • e) = k e := by
  rw [hχ, MonoidHom.mem_ker.1 n.2, toAdd_one, Int.cast_zero, add_zero]

/-- The kernel of `χ` acts on the points of height `0`. -/
@[implicit_reducible] def fibAction (hχ : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ)) :
    MulAction χ.ker (Fib k) where
  smul n e := ⟨(n : C) • e.1, (height_ker hχ n e).trans e.2⟩
  one_smul e := Subtype.ext (one_smul C e.1)
  mul_smul a b e := Subtype.ext (mul_smul (a : C) (b : C) e.1)

/-- The projection of the points of height `0` to the fibre. -/
def fibProj (hkh : ∀ e, turn (k e) = h (p e)) (e : Fib k) : {x : X // h x = 1} :=
  ⟨p e.1, by rw [← hkh, e.2, turn_zero]⟩

variable (hp : IsQuotientCoveringMap p C) (hk : Continuous k) (hkh : ∀ e, turn (k e) = h (p e))
  (hχ : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ))

include hp hk in
/-- **The points of height `0` are a covering of the fibre, with the group `χ.ker`.** -/
theorem fib_covering (h1 : ∃ t, χ t = Multiplicative.ofAdd 1) :
    letI := fibAction hχ
    IsQuotientCoveringMap (fibProj (k := k) hkh) χ.ker := by
  letI := fibAction hχ
  haveI := hp.toContinuousConstSMul
  have hcont : Continuous (fibProj (k := k) hkh) :=
    (hp.isCoveringMap.continuous.comp continuous_subtypeVal).subtype_mk _
  have hopen : IsOpenMap (fibProj (k := k) hkh) := by
    intro U hU
    obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.1 hU
    have h2 : IsOpen (p '' (U₀ ∩ {e | |k e| < 1 / 2})) :=
      hp.isCoveringMap.isOpenMap _ (hU₀.inter (isOpen_lt hk.abs continuous_const))
    have e1 : fibProj (k := k) hkh '' (Subtype.val ⁻¹' U₀) =
        Subtype.val ⁻¹' (p '' (U₀ ∩ {e | |k e| < 1 / 2})) := by
      ext x
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨e.1, ⟨he, ?_⟩, rfl⟩
        change |k e.1| < 1 / 2
        rw [e.2, abs_zero]
        norm_num
      · rintro ⟨e, ⟨he, hlt⟩, hx⟩
        have h3 : turn (k e) = 1 := by rw [hkh, hx, x.2]
        obtain ⟨n, hn⟩ := turn_eq_one_iff.1 h3
        have h4 : |k e| < 1 / 2 := hlt
        rw [hn, abs_lt] at h4
        have h5 : (-1 : ℝ) < n := by linarith [h4.1]
        have h6 : (n : ℝ) < 1 := by linarith [h4.2]
        have h5' : -1 < n := by exact_mod_cast h5
        have h6' : n < 1 := by exact_mod_cast h6
        have h7 : n = 0 := by omega
        exact ⟨⟨e, by rw [hn, h7, Int.cast_zero]⟩, he, Subtype.ext hx⟩
    rw [e1]
    exact h2.preimage continuous_subtypeVal
  have hsurj : Function.Surjective (fibProj (k := k) hkh) := by
    intro x
    obtain ⟨e, he⟩ := hp.surjective x.1
    obtain ⟨n, hn⟩ := turn_eq_one_iff.1 (show turn (k e) = 1 by rw [hkh, he, x.2])
    obtain ⟨t, ht⟩ := h1
    refine ⟨⟨t ^ (-n) • e, ?_⟩, Subtype.ext ((hp.map_smul _).trans he)⟩
    rw [hχ, map_zpow, ht, ← ofAdd_zsmul, toAdd_ofAdd, hn, smul_eq_mul, mul_one, Int.cast_neg,
      add_neg_cancel]
  refine { hopen.isQuotientMap hcont hsurj with
    continuous_const_smul := fun n ↦
      ((continuous_const_smul (n : C)).comp continuous_subtypeVal).subtype_mk _
    apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ⟨fun he ↦ ?_, ?_⟩
    disjoint := fun e ↦ ?_ }
  · obtain ⟨c, hc⟩ := hp.apply_eq_iff_mem_orbit.1 (congrArg Subtype.val he : p e₁.1 = p e₂.1)
    have hc' : c • e₂.1 = e₁.1 := hc
    have h2 := hχ c e₂.1
    rw [hc', e₁.2, e₂.2, zero_add] at h2
    have h3 : Multiplicative.toAdd (χ c) = 0 := by exact_mod_cast h2.symm
    exact ⟨⟨c, MonoidHom.mem_ker.2 (toAdd_eq_zero.1 h3)⟩, Subtype.ext hc⟩
  · rintro ⟨n, rfl⟩
    exact Subtype.ext (hp.map_smul (n : C))
  · obtain ⟨U, hU, hd⟩ := hp.disjoint e.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtypeVal.continuousAt.preimage_mem_nhds hU, fun g hg ↦ ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hg
    exact Subtype.ext (hd (g : C) ⟨_, ⟨z.1, hz, rfl⟩, hz'⟩)

variable (hφ : ActsOn φ Set.univ) (hΦ : IsFlowLift p φ Set.univ Φ) (hφh : ∀ s x, h (φ s x) = turn s * h x)

omit [TopologicalSpace X] in
include hk hkh hΦ hφh in
/-- The lifted flow raises the height with speed one. -/
theorem height_flow (s : ℝ) (e : E) : k (Φ s e) = k e + s := by
  have h1 : Continuous fun s ↦ k (Φ s e) - k e - s :=
    ((hk.comp (hΦ.continuous continuous_id continuous_const fun _ ↦ Set.mem_univ _)).sub
      continuous_const).sub continuous_id
  have h2 : ∀ s, turn (k (Φ s e) - k e - s) = 1 := fun s ↦ by
    have h3 : turn (k (Φ s e)) = turn (s + k e) := by
      rw [hkh, hΦ.proj s e (Set.mem_univ _), hφh, turn_add, hkh]
    obtain ⟨n, hn⟩ := turn_eq_turn h3
    exact turn_eq_one_iff.2 ⟨n, by rw [← hn]; ring⟩
  have h4 := eq_of_turn_eq_one h1 h2 s 0
  have h5 : k (Φ s e) - k e - s = k (Φ 0 e) - k e - 0 := h4
  rw [hΦ.zero e (Set.mem_univ _)] at h5
  linarith

/-- Move a point along the flow to the height `0`. -/
def toFib (hs : ∀ s e, k (Φ s e) = k e + s) (e : E) : Fib k :=
  ⟨Φ (-k e) e, by rw [hs, add_neg_cancel]⟩

omit [TopologicalSpace X] in
include hk hΦ in
theorem continuous_toFib (hs : ∀ s e, k (Φ s e) = k e + s) : Continuous (toFib (k := k) hs) :=
  (hΦ.continuous hk.neg continuous_id fun _ ↦ Set.mem_univ _).subtype_mk _

omit [TopologicalSpace X] in
include hΦ in
theorem toFib_val (hs : ∀ s e, k (Φ s e) = k e + s) (e : Fib k) : toFib (k := k) hs e.1 = e := by
  refine Subtype.ext ?_
  change Φ (-k e.1) e.1 = e.1
  rw [e.2, neg_zero]
  exact hΦ.zero _ (Set.mem_univ _)

omit [TopologicalSpace X] in
include hk hΦ in
/-- **The covering of the fibre is simply connected, and has no homology in positive degrees**, if `E` is so. -/
theorem fib_weakPoint (hs : ∀ s e, k (Φ s e) = k e + s) (hE : IsWeakPoint E) : IsWeakPoint (Fib k) := by
  let r : C(E, Fib k) := ⟨toFib hs, continuous_toFib hk hΦ hs⟩
  let i : C(Fib k, E) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h1 : (r.comp i).Homotopic (ContinuousMap.id (Fib k)) :=
    Construction.homotopic_of_eq (ContinuousMap.ext (toFib_val hΦ hs))
  have h2 : (i.comp r).Homotopic (ContinuousMap.id E) := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q ↦ Φ (-((q.1 : ℝ) * k q.2)) q.2, ?_⟩, fun e ↦ ?_, fun e ↦ ?_⟩⟩
    · exact hΦ.continuous ((continuous_subtypeVal.comp continuous_fst).mul (hk.comp continuous_snd)).neg
        continuous_snd fun _ ↦ Set.mem_univ _
    · change Φ (-(((0 : I) : ℝ) * k e)) e = e
      rw [Set.Icc.coe_zero, zero_mul, neg_zero]
      exact hΦ.zero _ (Set.mem_univ _)
    · change Φ (-(((1 : I) : ℝ) * k e)) e = Φ (-k e) e
      rw [Set.Icc.coe_one, one_mul]
  haveI := hE.simplyConnected
  refine ⟨ContinuousMap.HomotopyEquiv.simplyConnectedSpace (Y := E) ⟨i, r, h1, h2⟩, fun j hj ↦ ?_⟩
  haveI := Construction.isIso_homologyMap_of_homotopic j i r h1 h2
  exact (hE.acyclic j hj).of_iso (CategoryTheory.asIso (Construction.homologyMap j i))

include hφ hφh in
/-- The time `-1` of the flow on the fibre. -/
theorem exists_base_beta : ∃ β : {x : X // h x = 1} ≃ₜ {x : X // h x = 1}, ∀ x, (β x).1 = φ (-1) x.1 := by
  have hone : ∀ n : ℤ, ∀ x : {x : X // h x = 1}, h (φ n x.1) = 1 := fun n x ↦ by
    rw [hφh, x.2, mul_one]
    exact turn_eq_one_iff.2 ⟨n, rfl⟩
  have h1 : ∀ x : {x : X // h x = 1}, h (φ (-1) x.1) = 1 := fun x ↦ by
    have := hone (-1) x
    rwa [Int.cast_neg, Int.cast_one] at this
  have h2 : ∀ x : {x : X // h x = 1}, h (φ 1 x.1) = 1 := fun x ↦ by
    have := hone 1 x
    rwa [Int.cast_one] at this
  have hc : ∀ s : ℝ, Continuous fun x : {x : X // h x = 1} ↦ φ s x.1 := fun s ↦
    hφ.continuous continuous_const continuous_subtypeVal fun _ ↦ Set.mem_univ _
  refine ⟨⟨⟨fun x ↦ ⟨φ (-1) x.1, h1 x⟩, fun x ↦ ⟨φ 1 x.1, h2 x⟩, fun x ↦ Subtype.ext ?_,
    fun x ↦ Subtype.ext ?_⟩, (hc (-1)).subtype_mk _, (hc 1).subtype_mk _⟩, fun x ↦ rfl⟩
  · change φ 1 (φ (-1) x.1) = x.1
    rw [hφ.add _ _ _ (Set.mem_univ _), add_neg_cancel, hφ.zero _ (Set.mem_univ _)]
  · change φ (-1) (φ 1 x.1) = x.1
    rw [hφ.add _ _ _ (Set.mem_univ _), neg_add_cancel, hφ.zero _ (Set.mem_univ _)]

include hp hφ hΦ in
/-- **The time `-1` of the flow lifts to the covering of the fibre**, for each `t` of height one, and acts on the
group as conjugation by `t`. -/
theorem exists_beta (hs : ∀ s e, k (Φ s e) = k e + s) {t : C} (ht : χ t = Multiplicative.ofAdd 1) :
    letI := fibAction hχ
    ∃ β' : Fib k ≃ₜ Fib k, (∀ e, p (β' e).1 = φ (-1) (p e.1)) ∧
      ∀ (n n' : χ.ker) (e : Fib k), (n' : C) = t * n * t⁻¹ → β' (n • e) = n' • β' e := by
  letI := fibAction hχ
  haveI := hp.toContinuousConstSMul
  have cov := hp.isCoveringMap
  have u : ∀ e : E, p e ∈ (Set.univ : Set X) := fun _ ↦ Set.mem_univ _
  have hc : ∀ s : ℝ, Continuous fun e : E ↦ Φ s e := fun s ↦ hΦ.continuous continuous_const continuous_id u
  have hkt : ∀ e, k (t • e) = k e + 1 := fun e ↦ by
    rw [hχ, ht, toAdd_ofAdd, Int.cast_one]
  have hkt' : ∀ e, k (t⁻¹ • e) = k e - 1 := fun e ↦ by
    have := hkt (t⁻¹ • e)
    rw [smul_inv_smul] at this
    linarith
  let f : Fib k → Fib k := fun e ↦ ⟨t • Φ (-1) e.1, by rw [hkt, hs, e.2]; ring⟩
  let g : Fib k → Fib k := fun e ↦ ⟨Φ 1 (t⁻¹ • e.1), by rw [hs, hkt', e.2]; ring⟩
  have hgf : ∀ e, g (f e) = e := fun e ↦ Subtype.ext (by
    change Φ 1 (t⁻¹ • t • Φ (-1) e.1) = e.1
    rw [inv_smul_smul, hΦ.add cov hφ (u _), add_neg_cancel, hΦ.zero _ (u _)])
  have hfg : ∀ e, f (g e) = e := fun e ↦ Subtype.ext (by
    change t • Φ (-1) (Φ 1 (t⁻¹ • e.1)) = e.1
    rw [hΦ.add cov hφ (u _), neg_add_cancel, hΦ.zero _ (u _), smul_inv_smul])
  refine ⟨⟨⟨f, g, hgf, hfg⟩, (((hc (-1)).comp continuous_subtypeVal).const_smul t).subtype_mk _,
    ((hc 1).comp (continuous_subtypeVal.const_smul t⁻¹)).subtype_mk _⟩, fun e ↦ ?_, fun n n' e hn ↦ ?_⟩
  · change p (t • Φ (-1) e.1) = φ (-1) (p e.1)
    rw [hp.map_smul, hΦ.proj _ _ (u _)]
  · refine Subtype.ext ?_
    change t • Φ (-1) ((n : C) • e.1) = (n' : C) • t • Φ (-1) e.1
    rw [hΦ.smul cov hp (u _), hn, smul_smul, smul_smul, inv_mul_cancel_right]

end Fibre

end

end AsphericalHopfQuestion.Aspherical

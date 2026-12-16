import GroupApproximation.RayGraphs.Model
import GroupApproximation.RayGraphs.Wind
import GroupApproximation.RayGraphs.Rigidity

/-!
# Words of paths in the graphs `Γ_{n,r}`

* `graphLoops n r`: the circles of the graph as a `LoopSystem`; so every path in the graph has a
  word in the letters `(i, k)`, one for each circle, and this word determines the path up to
  homotopy. The segments on the rays have the word `1`, and the circle `(i, k)` has the word
  `(i, k)`.
* `region j K`: the part of the ray `j` with its circles that lies beyond `K + 1/2`. A path in it
  has a word in the letters `far j K`, and each such word occurs (`exists_wind_region`).
* `rayEnd j`: the end of the graph at the ray `j`. Different rays have different ends
  (`rayEnd_injective`).
-/

open Set Topology Filter TopologicalSpace
open scoped unitInterval Real

noncomputable section

namespace RayGraphs

/-! ## The circle -/

theorem continuous_coe_circle : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtype_val

/-- The argument is continuous away from the negative real axis. -/
theorem continuous_arg_of {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ} (hg : Continuous g)
    (h : ∀ y, g y ∈ Complex.slitPlane) : Continuous fun y ↦ Complex.arg (g y) :=
  continuous_iff_continuousAt.2 fun y ↦
    ContinuousAt.comp (f := g) (g := Complex.arg) (Complex.continuousAt_arg (h y)) hg.continuousAt

theorem re_im_circle (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Circle.normSq_coe]

theorem neg_mem_slitPlane {z : Circle} (h : z ≠ 1) : -(z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  rw [not_or, not_lt, not_ne_iff, Complex.neg_re, Complex.neg_im] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := re_im_circle z
  have h4 : (z : ℂ).im = 0 := by linarith
  rw [h4] at h3
  have h5 : (z : ℂ).re = 1 := by
    have h6 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · linarith
  exact h (Circle.ext (Complex.ext (by rw [h5, Circle.coe_one, Complex.one_re])
    (by rw [h4, Circle.coe_one, Complex.one_im])))

theorem exp_mem_slitPlane {t : ℝ} (h1 : -π < t) (h2 : t < π) :
    (Circle.exp t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, Circle.arg_exp h1 h2.le]
  exact ⟨h2.ne, Circle.coe_ne_zero _⟩

theorem im_exp (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem exp_ne_one' {t : ℝ} (h1 : 0 < t) (h2 : t < 2 * π) : Circle.exp t ≠ 1 := by
  have hpi := Real.pi_pos
  have h3 : t = 2 * π * (t / (2 * π)) := by field_simp
  rw [h3]
  refine exp_ne_one (by positivity) ?_
  rw [div_lt_one (by positivity)]
  exact h2

/-- The parameter in `(0, 2π)` of a point of the circle different from `1`. -/
theorem exp_arg_neg (z : Circle) : Circle.exp (Complex.arg (-(z : ℂ)) + π) = z := by
  have h1 := Circle.exp_arg (-z)
  rw [Circle.coe_neg] at h1
  rw [Circle.exp_add, h1]
  refine Circle.ext ?_
  rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring

variable {n r : ℕ}

/-! ## The arcs -/

/-- The circle `b` without its base point. -/
def arc (b : Fin n × ℕ) : Set (RayGraph n r) :=
  {x | ang x ≠ 1 ∧ (b.2 : ℝ) + 1 / 2 < pos x (Sum.inl b.1) ∧
    pos x (Sum.inl b.1) < (b.2 : ℝ) + 3 / 2}

theorem isOpen_arc (b : Fin n × ℕ) : IsOpen (arc b : Set (RayGraph n r)) := by
  have h1 : IsOpen {x : RayGraph n r | ang x ≠ 1} := isOpen_ne.preimage continuous_ang
  have h2 : IsOpen {x : RayGraph n r | (b.2 : ℝ) + 1 / 2 < pos x (Sum.inl b.1)} :=
    isOpen_lt continuous_const (continuous_pos_apply _)
  have h3 : IsOpen {x : RayGraph n r | pos x (Sum.inl b.1) < (b.2 : ℝ) + 3 / 2} :=
    isOpen_lt (continuous_pos_apply _) continuous_const
  exact h1.inter (h2.inter h3)

theorem circ_mem_arc (b : Fin n × ℕ) {z : Circle} (h : z ≠ 1) :
    circ (r := r) b.1 b.2 z ∈ arc b := by
  have h1 : pos (circ (r := r) b.1 b.2 z) (Sum.inl b.1) = (b.2 : ℝ) + 1 := by
    rw [pos_circ, Pi.single_eq_same]
  refine ⟨h, ?_, ?_⟩
  · rw [h1]
    linarith
  · rw [h1]
    linarith

theorem eq_circ_of_mem_arc {b : Fin n × ℕ} {x : RayGraph n r} (h : x ∈ arc b) :
    x = circ b.1 b.2 (ang x) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨i, k, hx⟩ := exists_circ h1
  have h4 : pos x = Pi.single (Sum.inl i) ((k : ℝ) + 1) := by
    rw [hx]
    exact pos_circ i k (ang x)
  have h5 : (0 : ℝ) ≤ (b.2 : ℝ) := Nat.cast_nonneg _
  have h6 : (Sum.inl b.1 : Fin n ⊕ Fin r) = Sum.inl i := by
    by_contra hne
    rw [h4, Pi.single_eq_of_ne hne] at h2
    linarith
  rw [h4, h6, Pi.single_eq_same] at h2 h3
  have h7 : (b.2 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have h8 : (k : ℝ) < ((b.2 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have h9 : b.2 < k + 1 := Nat.cast_lt.1 h7
  have h10 : k < b.2 + 1 := Nat.cast_lt.1 h8
  have h11 : b.2 = k := by omega
  rw [Sum.inl_injective h6, h11]
  exact hx

/-- The space without the antipodes of the base points of the circles is contractible: first turn
the circles, then shrink the rays. -/
theorem contractible_slit [Nonempty (Fin n)] :
    ContractibleSpace {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane} := by
  have hmem : ∀ (x : RayGraph n r) (z : Circle), (ang x = 1 → z = 1) →
      (pos x, z) ∈ rayGraphSet n r := by
    intro x z hz
    rcases exists_form x with ⟨j, t, ht, h, h'⟩ | ⟨i, k, h⟩
    · exact Or.inl ⟨j, t, ht, Prod.ext h (hz h')⟩
    · exact Or.inr ⟨i, k, z, Prod.ext h rfl⟩
  have hmem' : ∀ (x : RayGraph n r) (c : ℝ), 0 ≤ c →
      (c • pos x, (1 : Circle)) ∈ rayGraphSet n r := by
    intro x c hc
    obtain ⟨j, t, ht, h⟩ := exists_single x
    refine Or.inl ⟨j, c * t, mul_nonneg hc ht, Prod.ext ?_ rfl⟩
    change c • pos x = Pi.single j (c * t)
    rw [h]
    funext j'
    by_cases hj : j' = j
    · rw [hj, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, smul_eq_mul]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]
  have harg : ∀ z : Circle, z = 1 → Complex.arg z = 0 := by
    intro z hz
    rw [hz, Circle.coe_one, Complex.arg_one]
  have hθ : Continuous fun x : {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane} ↦
      Complex.arg (ang x.1) := by
    have h1 : Continuous fun x : {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane} ↦
        (ang x.1 : ℂ) := continuous_coe_circle.comp (continuous_ang.comp continuous_subtype_val)
    exact continuous_arg_of h1 fun x ↦ x.2
  have hbound : ∀ (s : I) (z : ℂ), z ∈ Complex.slitPlane →
      -π < (1 - (s : ℝ)) * Complex.arg z ∧ (1 - (s : ℝ)) * Complex.arg z < π := by
    intro s z hz
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
    have h3 := s.2.1
    have h4 := s.2.2
    have h5 := Real.pi_pos
    constructor
    · by_cases h6 : 0 ≤ Complex.arg z
      · have h7 : 0 ≤ (1 - (s : ℝ)) * Complex.arg z := mul_nonneg (by linarith) h6
        linarith
      · nlinarith [mul_nonneg h3 (neg_nonneg.2 (not_le.1 h6).le)]
    · by_cases h6 : 0 ≤ Complex.arg z
      · nlinarith [mul_nonneg h3 h6]
      · have h7 : (1 - (s : ℝ)) * Complex.arg z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_le.1 h6).le
        linarith
  let ρ : C({x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane},
      {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane}) :=
    { toFun := fun x ↦ ⟨⟨(pos x.1, 1), hmem x.1 1 fun _ ↦ rfl⟩, Complex.one_mem_slitPlane⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_pos.comp continuous_subtype_val).prodMk continuous_const) _) _ }
  have H₁ : (ContinuousMap.id _).Homotopic ρ := by
    refine ⟨{
      toFun := fun p ↦ ⟨⟨(pos p.2.1, Circle.exp ((1 - (p.1 : ℝ)) * Complex.arg (ang p.2.1))),
        hmem p.2.1 _ fun h ↦ by rw [harg _ h, mul_zero, Circle.exp_zero]⟩,
        exp_mem_slitPlane (hbound p.1 _ p.2.2).1 (hbound p.1 _ p.2.2).2⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_pos.comp (continuous_subtype_val.comp continuous_snd)
      · refine Circle.exp.continuous.comp (Continuous.mul ?_ (hθ.comp continuous_snd))
        exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · intro x
      refine Subtype.ext (ext_pos rfl ?_)
      change Circle.exp ((1 - ((0 : I) : ℝ)) * Complex.arg (ang x.1)) = ang x.1
      rw [Set.Icc.coe_zero, sub_zero, one_mul, Circle.exp_arg]
    · intro x
      refine Subtype.ext (ext_pos rfl ?_)
      change Circle.exp ((1 - ((1 : I) : ℝ)) * Complex.arg (ang x.1)) = 1
      rw [Set.Icc.coe_one, sub_self, zero_mul, Circle.exp_zero]
  have H₂ : ρ.Homotopic (ContinuousMap.const _ ⟨origin, Complex.one_mem_slitPlane⟩) := by
    refine ⟨{
      toFun := fun p ↦ ⟨⟨((1 - (p.1 : ℝ)) • pos p.2.1, 1),
        hmem' p.2.1 _ (by linarith [p.1.2.2])⟩, Complex.one_mem_slitPlane⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · have h1 : Continuous fun p : I × {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane} ↦
          1 - (p.1 : ℝ) := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous fun p : I × {x : RayGraph n r | (ang x : ℂ) ∈ Complex.slitPlane} ↦
          pos p.2.1 := continuous_pos.comp (continuous_subtype_val.comp continuous_snd)
      exact Continuous.subtype_mk (Continuous.subtype_mk
        ((h1.smul h2).prodMk continuous_const) _) _
    · intro x
      refine Subtype.ext (ext_pos ?_ rfl)
      change (1 - ((0 : I) : ℝ)) • pos x.1 = pos x.1
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    · intro x
      refine Subtype.ext (ext_pos ?_ rfl)
      change (1 - ((1 : I) : ℝ)) • pos x.1 = pos (origin : RayGraph n r)
      rw [Set.Icc.coe_one, sub_self, zero_smul, pos_origin]
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, H₁.trans H₂⟩

/-- An open piece of the circle `b`, given by an interval of angles. -/
theorem simplyJoined_piece (b : Fin n × ℕ) {S : Set (RayGraph n r)} (hS : S ⊆ arc b) {lo hi : ℝ}
    (hlo : lo < hi) (θ : S → ℝ) (hθ : Continuous θ) (hθ' : ∀ x, θ x ∈ Ioo lo hi)
    (hexp : ∀ x : S, Circle.exp (θ x) = ang x.1)
    (hmem : ∀ t ∈ Ioo lo hi, circ b.1 b.2 (Circle.exp t) ∈ S) : SimplyJoined S := by
  haveI : ContractibleSpace (Ioo lo hi) :=
    (convex_Ioo lo hi).contractibleSpace ⟨(lo + hi) / 2, by linarith, by linarith⟩
  refine SimplyJoined.of_section (Y := Ioo lo hi)
    (φ := (circ b.1 b.2).comp (Circle.exp.comp ⟨Subtype.val, continuous_subtype_val⟩))
    (ψ := fun x ↦ (⟨θ x, hθ' x⟩ : Ioo lo hi)) (hθ.subtype_mk _) (fun t ↦ hmem t.1 t.2) fun x ↦ ?_
  change circ b.1 b.2 (Circle.exp (θ x)) = x.1
  rw [hexp x]
  exact (eq_circ_of_mem_arc (hS x.2)).symm

theorem simplyJoined_arc (b : Fin n × ℕ) : SimplyJoined (arc b : Set (RayGraph n r)) := by
  have hpi := Real.pi_pos
  have hslit : ∀ x : (arc b : Set (RayGraph n r)), -(ang x.1 : ℂ) ∈ Complex.slitPlane :=
    fun x ↦ neg_mem_slitPlane x.2.1
  refine simplyJoined_piece b Subset.rfl (lo := 0) (hi := 2 * π) (by positivity)
    (fun x ↦ Complex.arg (-(ang x.1 : ℂ)) + π) ?_ (fun x ↦ ?_) (fun x ↦ exp_arg_neg _) fun t ht ↦ ?_
  · refine Continuous.add ?_ continuous_const
    have h1 : Continuous fun x : (arc b : Set (RayGraph n r)) ↦ -(ang x.1 : ℂ) :=
      (continuous_coe_circle.comp (continuous_ang.comp continuous_subtype_val)).neg
    exact continuous_arg_of h1 hslit
  · have h1 := Complex.neg_pi_lt_arg (-(ang x.1 : ℂ))
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hslit x))
    have h3 : Complex.arg (-(ang x.1 : ℂ)) + π ∈ Ioo 0 (2 * π) :=
      ⟨by linarith, by linarith⟩
    exact h3
  · exact circ_mem_arc b (exp_ne_one' ht.1 ht.2)

/-- A half of the circle `b`. -/
theorem simplyJoined_half (b : Fin n × ℕ) {S : Set (RayGraph n r)} (hS : S ⊆ arc b)
    (hslit : ∀ x ∈ S, (ang x : ℂ) ∈ Complex.slitPlane) {lo hi : ℝ} (hlo : lo < hi)
    (h : ∀ x ∈ S, Complex.arg (ang x) ∈ Ioo lo hi)
    (hmem : ∀ t ∈ Ioo lo hi, circ b.1 b.2 (Circle.exp t) ∈ S) : SimplyJoined S := by
  refine simplyJoined_piece b hS hlo (fun x ↦ Complex.arg (ang x.1)) ?_ (fun x ↦ h x.1 x.2)
    (fun x ↦ Circle.exp_arg _) hmem
  have h1 : Continuous fun x : S ↦ (ang x.1 : ℂ) :=
    continuous_coe_circle.comp (continuous_ang.comp continuous_subtype_val)
  exact continuous_arg_of h1 fun x ↦ hslit x.1 x.2

theorem ang_ne_one_of_im {x : RayGraph n r} (h : (ang x : ℂ).im ≠ 0) : ang x ≠ 1 := by
  intro h1
  rw [h1, Circle.coe_one, Complex.one_im] at h
  exact h rfl

theorem simplyJoined_up (b : Fin n × ℕ) :
    SimplyJoined {x : RayGraph n r | x ∈ arc b ∧ 0 < (ang x : ℂ).im} := by
  have hpi := Real.pi_pos
  refine simplyJoined_half b (fun x hx ↦ hx.1) (fun x hx ↦ Complex.mem_slitPlane_iff.2
    (Or.inr hx.2.ne')) hpi (fun x hx ↦ ?_) fun t ht ↦ ?_
  · have h1 : 0 ≤ Complex.arg (ang x) := Complex.arg_nonneg_iff.2 hx.2.le
    refine ⟨lt_of_le_of_ne h1 fun h2 ↦ ?_, lt_of_le_of_ne (Complex.arg_le_pi _) fun h2 ↦ ?_⟩
    · exact hx.2.ne' (Complex.arg_eq_zero_iff.1 h2.symm).2
    · exact hx.2.ne' (Complex.arg_eq_pi_iff.1 h2).2
  · refine ⟨circ_mem_arc b (exp_ne_one' ht.1 (by linarith [ht.2])), ?_⟩
    rw [ang_circ, im_exp]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

theorem simplyJoined_low (b : Fin n × ℕ) :
    SimplyJoined {x : RayGraph n r | x ∈ arc b ∧ (ang x : ℂ).im < 0} := by
  have hpi := Real.pi_pos
  refine simplyJoined_half b (fun x hx ↦ hx.1) (fun x hx ↦ Complex.mem_slitPlane_iff.2
    (Or.inr hx.2.ne)) (lo := -π) (hi := 0) (by linarith) (fun x hx ↦ ?_) fun t ht ↦ ?_
  · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 hx.2⟩
  · have h1 : (Circle.exp t : ℂ).im < 0 := by
      rw [im_exp]
      exact Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1
    refine ⟨circ_mem_arc b fun h2 ↦ ?_, h1⟩
    rw [h2, Circle.coe_one, Complex.one_im] at h1
    exact lt_irrefl _ h1

section Graph

variable [Nonempty (Fin n)]

/-- The circles of the graph as a loop system. -/
def graphLoops (n r : ℕ) [Nonempty (Fin n)] :
    LoopSystem (RayGraph n r) (Fin n × ℕ) where
  U := {x | (ang x : ℂ) ∈ Complex.slitPlane}
  V := arc
  up b := {x | x ∈ arc b ∧ 0 < (ang x : ℂ).im}
  low b := {x | x ∈ arc b ∧ (ang x : ℂ).im < 0}
  base := origin
  base_mem := Complex.one_mem_slitPlane
  isOpen_U := Complex.isOpen_slitPlane.preimage (continuous_coe_circle.comp continuous_ang)
  isOpen_V := isOpen_arc
  isOpen_up b := (isOpen_arc b).inter (isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_coe_circle.comp continuous_ang)))
  isOpen_low b := (isOpen_arc b).inter (isOpen_lt
    (Complex.continuous_im.comp (continuous_coe_circle.comp continuous_ang)) continuous_const)
  cover x hx := by
    have h1 : ang x ≠ 1 := by
      intro h
      apply hx
      change (ang x : ℂ) ∈ Complex.slitPlane
      rw [h]
      exact Complex.one_mem_slitPlane
    obtain ⟨i, k, h⟩ := exists_circ h1
    refine ⟨(i, k), ?_⟩
    rw [h]
    exact circ_mem_arc (i, k) h1
  inj x b c hb hc := by
    have h1 := congrArg pos ((eq_circ_of_mem_arc hb).symm.trans (eq_circ_of_mem_arc hc))
    rw [pos_circ, pos_circ] at h1
    obtain ⟨h2, h3⟩ := single_inj (by positivity) h1
    have h4 : (b.2 : ℝ) = c.2 := by linarith
    exact Prod.ext (Sum.inl_injective h2) (Nat.cast_injective h4)
  inter b := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := neg_mem_slitPlane h2.1
      have h1' : (ang x : ℂ) ∈ Complex.slitPlane := h1
      rw [Complex.mem_slitPlane_iff] at h1' h3
      rw [Complex.neg_re, Complex.neg_im] at h3
      have h4 : (ang x : ℂ).im ≠ 0 := by
        intro h5
        rw [h5] at h1' h3
        rcases h1' with h6 | h6
        · rcases h3 with h7 | h7
          · linarith
          · exact h7 neg_zero
        · exact h6 rfl
      rcases lt_or_gt_of_ne h4 with h5 | h5
      · exact Or.inr ⟨h2, h5⟩
      · exact Or.inl ⟨h2, h5⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr h2.ne'), h1⟩
      · exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr h2.ne), h1⟩
  disj b x h h' := lt_asymm h.2 h'.2
  sj_U := SimplyJoined.of_contractible contractible_slit
  sj_V := simplyJoined_arc
  nonempty_up b := by
    have hpi := Real.pi_pos
    refine ⟨circ b.1 b.2 (Circle.exp (π / 2)), circ_mem_arc b (exp_ne_one' (by positivity)
      (by linarith)), ?_⟩
    rw [ang_circ, im_exp]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  nonempty_low b := by
    have hpi := Real.pi_pos
    have h1 : (Circle.exp (-(π / 2)) : ℂ).im < 0 := by
      rw [im_exp]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    refine ⟨circ b.1 b.2 (Circle.exp (-(π / 2))), circ_mem_arc b fun h2 ↦ ?_, h1⟩
    rw [h2, Circle.coe_one, Complex.one_im] at h1
    exact lt_irrefl _ h1
  joined_up b := (simplyJoined_up b).joined
  joined_low b := (simplyJoined_low b).joined

/-! ## The words of the edges -/

/-- A path that stays at the base points of the circles has the word `1`. -/
theorem wind_of_ang {x y : RayGraph n r} (p : Path x y) (h : ∀ t, ang (p t) = 1) :
    (graphLoops n r).wind p.toContinuousMap = 1 := by
  refine (graphLoops n r).wind_of_mem_U p fun t ↦ ?_
  change (ang (p t) : ℂ) ∈ Complex.slitPlane
  rw [h]
  exact Complex.one_mem_slitPlane

theorem wind_edge_inl (j : Fin n ⊕ Fin r) (k : ℕ) :
    (graphLoops n r).wind (edge (.inl (j, k))).toContinuousMap = 1 :=
  wind_of_ang _ fun _ ↦ rfl

theorem wind_edge_inr (b : Fin n × ℕ) :
    (graphLoops n r).wind (edge (.inr b)).toContinuousMap = FreeGroup.of b := by
  have hpi := Real.pi_pos
  obtain ⟨i, k⟩ := b
  obtain ⟨s, hs⟩ : ∃ s : I, (s : ℝ) = 1 / 4 := ⟨⟨1 / 4, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : I, (t : ℝ) = 3 / 4 := ⟨⟨3 / 4, by norm_num, by norm_num⟩, rfl⟩
  have hst : s ≤ t := by
    change (s : ℝ) ≤ t
    rw [hs, ht]
    norm_num
  have hang : ∀ u : I, ang (edge (r := r) (.inr (i, k)) u) = Circle.exp (2 * π * u) :=
    fun _ ↦ rfl
  have h1 : ∀ u, (edge (r := r) (.inr (i, k))).subpath 0 s u ∈ (graphLoops n r).U := by
    refine subpath_mem _ unitInterval.nonneg' fun u hu ↦ ?_
    change (ang (edge (r := r) (.inr (i, k)) u) : ℂ) ∈ Complex.slitPlane
    have h2 : (u : ℝ) ≤ 1 / 4 := by
      rw [← hs]
      exact hu.2
    have h3 := u.2.1
    rw [hang]
    refine exp_mem_slitPlane ?_ ?_
    · have h4 : 0 ≤ 2 * π * (u : ℝ) := by positivity
      linarith
    · nlinarith
  have h2 : ∀ u, (edge (r := r) (.inr (i, k))).subpath t 1 u ∈ (graphLoops n r).U := by
    refine subpath_mem _ unitInterval.le_one' fun u hu ↦ ?_
    change (ang (edge (r := r) (.inr (i, k)) u) : ℂ) ∈ Complex.slitPlane
    have h2 : 3 / 4 ≤ (u : ℝ) := by
      rw [← ht]
      exact hu.1
    have h3 := u.2.2
    rw [hang, ← Circle.exp_sub_two_pi]
    refine exp_mem_slitPlane ?_ ?_
    · nlinarith
    · nlinarith
  have h3 : ∀ u, (edge (r := r) (.inr (i, k))).subpath s t u ∈ (graphLoops n r).V (i, k) := by
    refine subpath_mem _ hst fun u hu ↦ ?_
    have h2 : 1 / 4 ≤ (u : ℝ) := by
      rw [← hs]
      exact hu.1
    have h3 : (u : ℝ) ≤ 3 / 4 := by
      rw [← ht]
      exact hu.2
    change circ i k (Circle.exp (2 * π * u)) ∈ arc (i, k)
    exact circ_mem_arc (i, k) (exp_ne_one' (by nlinarith) (by nlinarith))
  have h4 : edge (r := r) (.inr (i, k)) s ∈ (graphLoops n r).up (i, k) := by
    have h6 : circ (r := r) i k (Circle.exp (2 * π * s)) ∈ arc (i, k) :=
      circ_mem_arc (i, k) (exp_ne_one' (by rw [hs]; positivity) (by rw [hs]; linarith))
    refine ⟨h6, ?_⟩
    rw [hang, im_exp, hs]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h5 : edge (r := r) (.inr (i, k)) t ∈ (graphLoops n r).low (i, k) := by
    have h6 : circ (r := r) i k (Circle.exp (2 * π * t)) ∈ arc (i, k) :=
      circ_mem_arc (i, k) (exp_ne_one' (by rw [ht]; positivity) (by rw [ht]; linarith))
    refine ⟨h6, ?_⟩
    rw [hang, im_exp, ht, ← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [(graphLoops n r).wind_split _ s t, (graphLoops n r).wind_of_mem_U _ h1,
    (graphLoops n r).wind_of_mem_U _ h2, (graphLoops n r).wind_of_mem_V _ h3 h4 h5, one_mul,
    mul_one]

/-! ## Regions -/

/-- The part of the ray `j`, with its circles, that lies beyond `K + 1/2`. -/
def region (j : Fin n ⊕ Fin r) (K : ℕ) : Set (RayGraph n r) := {x | (K : ℝ) + 1 / 2 ≤ pos x j}

/-- The letters of the circles in `region j K`. -/
def far (j : Fin n ⊕ Fin r) (K : ℕ) : Set (Fin n × ℕ) := {b | Sum.inl b.1 = j ∧ K ≤ b.2}

omit [Nonempty (Fin n)] in
theorem far_inl (i : Fin n) (K : ℕ) : (far (Sum.inl i : Fin n ⊕ Fin r) K) = tail i K := by
  ext b
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨Sum.inl_injective h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨congrArg Sum.inl h, h'⟩

omit [Nonempty (Fin n)] in
theorem far_inr (i : Fin r) (K : ℕ) : (far (Sum.inr i : Fin n ⊕ Fin r) K) = ∅ := by
  ext b
  constructor
  · rintro ⟨h, -⟩
    exact absurd h Sum.inl_ne_inr
  · exact fun h ↦ absurd h (notMem_empty b)

omit [Nonempty (Fin n)] in
theorem far_mono (j : Fin n ⊕ Fin r) {K L : ℕ} (h : K ≤ L) : far j L ⊆ far j K :=
  fun _ hb ↦ ⟨hb.1, h.trans hb.2⟩

omit [Nonempty (Fin n)] in
theorem region_mono (j : Fin n ⊕ Fin r) {K L : ℕ} (h : K ≤ L) : region j L ⊆ region j K := by
  intro x hx
  have h1 : (L : ℝ) + 1 / 2 ≤ pos x j := hx
  have h2 : (K : ℝ) ≤ L := Nat.cast_le.2 h
  change (K : ℝ) + 1 / 2 ≤ pos x j
  linarith

omit [Nonempty (Fin n)] in
theorem pos_pos_of_region {j : Fin n ⊕ Fin r} {K : ℕ} {x : RayGraph n r} (h : x ∈ region j K) :
    0 < pos x j := by
  have h1 : (K : ℝ) + 1 / 2 ≤ pos x j := h
  have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  linarith

omit [Nonempty (Fin n)] in
theorem height_of_region {j : Fin n ⊕ Fin r} {K : ℕ} {x : RayGraph n r} (h : x ∈ region j K) :
    (K : ℝ) + 1 / 2 ≤ height x := by
  rw [height_eq_of_pos (pos_pos_of_region h)]
  exact h

omit [Nonempty (Fin n)] in
theorem region_disjoint {j j' : Fin n ⊕ Fin r} {K K' : ℕ} {x : RayGraph n r} (h : x ∈ region j K)
    (h' : x ∈ region j' K') : j = j' := by
  by_contra hne
  have h1 := pos_pos_of_region h'
  rw [pos_eq_of_pos (pos_pos_of_region h), Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact lt_irrefl _ h1

omit [Nonempty (Fin n)] in
theorem exists_region {K : ℕ} {x : RayGraph n r} (h : (K : ℝ) + 1 / 2 ≤ height x) :
    ∃ j, x ∈ region j K := by
  obtain ⟨j, hj⟩ := exists_pos_eq_height x
  exact ⟨j, by change (K : ℝ) + 1 / 2 ≤ pos x j; rw [hj]; exact h⟩

omit [Nonempty (Fin n)] in
theorem ray_mem_region (j : Fin n ⊕ Fin r) {K : ℕ} {t : ℝ} (h : (K : ℝ) + 1 / 2 ≤ t) :
    ray j t ∈ region j K := by
  have h1 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  change (K : ℝ) + 1 / 2 ≤ pos (ray j t) j
  rw [pos_ray j (by linarith : 0 ≤ t), Pi.single_eq_same]
  exact h

theorem vert_mem_region (j : Fin n ⊕ Fin r) {K k : ℕ} (h : K ≤ k) :
    vert (some (j, k)) ∈ region j K := by
  have h2 : (K : ℝ) ≤ k := Nat.cast_le.2 h
  exact ray_mem_region j (by linarith)

/-- An edge far out lies in the region of its ray. -/
theorem edge_mem_region : ∀ (e : Edge n r) (K : ℕ), K < lev e → ∀ s, edge e s ∈ region (arm e) K
  | .inl (j, k), K, h, s => by
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 h
    rw [Nat.cast_add, Nat.cast_one] at h2
    change ray j ((k : ℝ) + s) ∈ region j K
    exact ray_mem_region j (by linarith [s.2.1])
  | .inr (i, k), K, h, s => by
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 h
    rw [Nat.cast_add, Nat.cast_one] at h2
    change (K : ℝ) + 1 / 2 ≤ pos (edge (r := r) (.inr (i, k)) s) (Sum.inl i)
    rw [pos_edge_inr, Pi.single_eq_same]
    linarith

omit [Nonempty (Fin n)] in
/-- Everything outside the region `j, K` is pushed to the point `K + 1/2` of the ray `j`. -/
theorem exists_push (j : Fin n ⊕ Fin r) (K : ℕ) : ∃ ρ : C(RayGraph n r, RayGraph n r),
    (∀ x, ρ x ∈ region j K) ∧ ∀ x ∈ region j K, ρ x = x := by
  classical
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨⟨fun x ↦ if (K : ℝ) + 1 / 2 ≤ pos x j then x else ray j ((K : ℝ) + 1 / 2),
    Continuous.if_le continuous_id continuous_const continuous_const (continuous_pos_apply j)
      fun x hx ↦ ?_⟩, fun x ↦ ?_, fun x hx ↦ if_pos hx⟩
  · have hx' : (K : ℝ) + 1 / 2 = pos x j := hx
    have h0 : 0 < pos x j := by linarith
    have h1 := pos_eq_of_pos h0
    rw [← hx'] at h1
    have h8 : ang x = 1 := by
      by_contra hne
      obtain ⟨i, k, h2⟩ := exists_circ hne
      have h3 : height x = (k : ℝ) + 1 := by
        rw [h2]
        exact height_circ i k (ang x)
      rw [height_of_single h1] at h3
      have h4 : (k : ℝ) < K := by linarith
      have h5 : (K : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have h6 : k < K := Nat.cast_lt.1 h4
      have h7 : K < k + 1 := Nat.cast_lt.1 h5
      omega
    exact eq_ray (by linarith) h1 h8
  · change (if (K : ℝ) + 1 / 2 ≤ pos x j then x else ray j ((K : ℝ) + 1 / 2)) ∈ region j K
    split_ifs with h
    · exact h
    · exact ray_mem_region j le_rfl

/-- The word of a path in a region. -/
theorem wind_mem_far {j : Fin n ⊕ Fin r} {K : ℕ} {x y : RayGraph n r} (p : Path x y)
    (h : ∀ t, p t ∈ region j K) :
    (graphLoops n r).wind p.toContinuousMap ∈ letters (far j K) := by
  refine (graphLoops n r).wind_mem_letters p fun t b hb ↦ ?_
  have hb' : p t ∈ arc b := hb
  have h1 := hb'.2.1
  have h2 := hb'.2.2
  have h3 : (0 : ℝ) ≤ b.2 := Nat.cast_nonneg _
  have h4 : (Sum.inl b.1 : Fin n ⊕ Fin r) = j := by
    by_contra hne
    rw [pos_eq_of_pos (pos_pos_of_region (h t)), Pi.single_eq_of_ne hne] at h1
    linarith
  refine ⟨h4, ?_⟩
  have h5 : (K : ℝ) + 1 / 2 ≤ pos (p t) j := h t
  rw [h4] at h2
  have h6 : (K : ℝ) < ((b.2 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 h6)

/-- Any two points of a region are joined inside it by a path with any word in its letters. -/
theorem exists_wind_region {j : Fin n ⊕ Fin r} {K : ℕ} {x y : RayGraph n r}
    (hx : x ∈ region j K) (hy : y ∈ region j K) {w : FreeGroup (Fin n × ℕ)}
    (hw : w ∈ letters (far j K)) :
    ∃ p : Path x y, (graphLoops n r).wind p.toContinuousMap = w ∧ ∀ t, p t ∈ region j K := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_push (n := n) (r := r) j K
  have hv : ∀ k, K ≤ k → ray j ((k : ℝ) + 1) ∈ region j K := fun k hk ↦ vert_mem_region j hk
  -- Paths in the region from the vertex `K` to any point.
  have h1 : ∀ z ∈ region j K, ∃ p : Path (ray j ((K : ℝ) + 1)) z, ∀ t, p t ∈ region j K := by
    intro z hz
    obtain ⟨p, -⟩ := (graphLoops n r).exists_wind (ray j ((K : ℝ) + 1)) z 1
    exact ⟨(p.map ρ.continuous).cast (hρ' _ (hv K le_rfl)).symm (hρ' z hz).symm, fun t ↦ hρ _⟩
  -- Loops in the region at the vertex `K`.
  have h2 : ∀ v ∈ letters (far j K), ∃ p : Path (ray j ((K : ℝ) + 1)) (ray j ((K : ℝ) + 1)),
      (graphLoops n r).wind p.toContinuousMap = v ∧ ∀ t, p t ∈ region j K := by
    intro v hv'
    refine Subgroup.closure_induction (p := fun v _ ↦
      ∃ p : Path (ray j ((K : ℝ) + 1)) (ray j ((K : ℝ) + 1)),
        (graphLoops n r).wind p.toContinuousMap = v ∧ ∀ t, p t ∈ region j K) ?_ ?_ ?_ ?_ hv'
    · rintro _ ⟨b, ⟨hbj, hbK⟩, rfl⟩
      obtain ⟨i, k⟩ := b
      have hbK' : K ≤ k := hbK
      have hbj' : (Sum.inl i : Fin n ⊕ Fin r) = j := hbj
      subst hbj'
      have hKk : (K : ℝ) ≤ k := Nat.cast_le.2 hbK'
      let q : Path (ray (r := r) (Sum.inl i) ((K : ℝ) + 1)) (ray (Sum.inl i) ((k : ℝ) + 1)) :=
        { toFun := fun t ↦ ray (Sum.inl i) ((K : ℝ) + 1 + t * (k - K))
          continuous_toFun := (ray (Sum.inl i)).continuous.comp (by fun_prop)
          source' := congrArg (⇑(ray (Sum.inl i))) (by rw [Set.Icc.coe_zero]; ring)
          target' := congrArg (⇑(ray (Sum.inl i))) (by rw [Set.Icc.coe_one]; ring) }
      have hq : ∀ t, q t ∈ region (Sum.inl i) K := by
        intro t
        refine ray_mem_region _ ?_
        have h3 : 0 ≤ (t : ℝ) * (k - K) := mul_nonneg t.2.1 (by linarith)
        linarith
      have hq' : (graphLoops n r).wind q.toContinuousMap = 1 := wind_of_ang q fun _ ↦ rfl
      let l : Path (ray (r := r) (Sum.inl i) ((k : ℝ) + 1)) (ray (Sum.inl i) ((k : ℝ) + 1)) :=
        edge (.inr (i, k))
      have hl : ∀ t, l t ∈ region (Sum.inl i) K := by
        intro t
        change (K : ℝ) + 1 / 2 ≤ pos (edge (r := r) (.inr (i, k)) t) (Sum.inl i)
        rw [pos_edge_inr, Pi.single_eq_same]
        linarith
      have hl' : (graphLoops n r).wind l.toContinuousMap = FreeGroup.of (i, k) :=
        wind_edge_inr (i, k)
      refine ⟨(q.trans l).trans q.symm, ?_, trans_mem (trans_mem hq hl) (symm_mem hq)⟩
      rw [(graphLoops n r).wind_trans, (graphLoops n r).wind_trans, (graphLoops n r).wind_symm,
        hq', hl', one_mul, inv_one, mul_one]
    · exact ⟨Path.refl _, (graphLoops n r).wind_refl _, fun _ ↦ hv K le_rfl⟩
    · rintro v w - - ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
      exact ⟨p.trans q, by rw [(graphLoops n r).wind_trans, hp, hq], trans_mem hp' hq'⟩
    · rintro v - ⟨p, hp, hp'⟩
      exact ⟨p.symm, by rw [(graphLoops n r).wind_symm, hp], symm_mem hp'⟩
  obtain ⟨p, hp⟩ := h1 x hx
  obtain ⟨q, hq⟩ := h1 y hy
  obtain ⟨l, hl, hl'⟩ :=
    h2 _ (mul_mem (mul_mem (wind_mem_far p hp) hw) (inv_mem (wind_mem_far q hq)))
  refine ⟨(p.symm.trans l).trans q, ?_, trans_mem (trans_mem (symm_mem hp) hl') hq⟩
  rw [(graphLoops n r).wind_trans, (graphLoops n r).wind_trans, (graphLoops n r).wind_symm, hl]
  group

theorem isPreconnected_region (j : Fin n ⊕ Fin r) (K : ℕ) :
    IsPreconnected (region j K : Set (RayGraph n r)) := by
  have h1 : (vert (some (j, K)) : RayGraph n r) ∈ region j K := vert_mem_region j le_rfl
  have h2 : IsPathConnected (region j K : Set (RayGraph n r)) := by
    refine ⟨_, h1, fun y hy ↦ ?_⟩
    obtain ⟨p, -, hp⟩ := exists_wind_region h1 hy (one_mem _)
    exact ⟨p, hp⟩
  exact h2.isConnected.isPreconnected

omit [Nonempty (Fin n)] in
/-- A connected set far out that meets one region lies in it. -/
theorem subset_region {T : Set (RayGraph n r)} (hT : IsPreconnected T) {K : ℕ}
    (h : ∀ x ∈ T, (K : ℝ) + 1 / 2 ≤ height x) {j : Fin n ⊕ Fin r} {x₀ : RayGraph n r}
    (h₀ : x₀ ∈ T) (h₁ : x₀ ∈ region j K) : T ⊆ region j K := by
  intro x hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  change (K : ℝ) + 1 / 2 ≤ pos x j
  by_contra hcon
  have h2 : pos x j ≤ 0 := by
    by_contra h3
    have h4 := h x hx
    rw [height_eq_of_pos (not_le.1 h3)] at h4
    exact hcon h4
  have h3 : (K : ℝ) + 1 / 2 ≤ pos x₀ j := h₁
  have h4 : IsPreconnected ((fun y : RayGraph n r ↦ pos y j) '' T) :=
    hT.image _ (continuous_pos_apply j).continuousOn
  have h5 : (1 / 4 : ℝ) ∈ Icc (pos x j) (pos x₀ j) := ⟨by linarith, by linarith⟩
  have h5' : Icc (pos x j) (pos x₀ j) ⊆ (fun y : RayGraph n r ↦ pos y j) '' T :=
    h4.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, h₀, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h5' h5
  have h6 : pos y j = 1 / 4 := hy'
  have h7 := h y hy
  have h8 : 0 < pos y j := by
    rw [h6]
    norm_num
  rw [height_eq_of_pos h8, h6] at h7
  linarith

/-! ## The ends of the rays -/

omit [Nonempty (Fin n)] in
theorem exists_region_compl (j : Fin n ⊕ Fin r) (K : Compacts (RayGraph n r)) :
    ∃ N : ℕ, region j N ⊆ (K : Set (RayGraph n r))ᶜ := by
  obtain ⟨M, hM⟩ := K.isCompact.bddAbove_image continuous_height.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨N, fun x hx hxK ↦ ?_⟩
  have h1 := height_of_region hx
  have h2 : height x ≤ M := hM ⟨x, hxK, rfl⟩
  linarith

/-- Every ray gives an end: the components that contain its far points. -/
theorem exists_rayEnd (j : Fin n ⊕ Fin r) :
    ∃ e : SpaceEnd (RayGraph n r), ∀ K, ∃ N : ℕ, region j N ⊆ e.comp K := by
  choose N hN using exists_region_compl (n := n) (r := r) j
  have hmem : ∀ K, (vert (some (j, N K)) : RayGraph n r) ∈ region j (N K) :=
    fun K ↦ vert_mem_region j le_rfl
  have hsub : ∀ K, region j (N K) ⊆
      connectedComponentIn (K : Set (RayGraph n r))ᶜ (vert (some (j, N K))) :=
    fun K ↦ (isPreconnected_region j (N K)).subset_connectedComponentIn (hmem K) (hN K)
  have hanti : ∀ K L : Compacts (RayGraph n r), K ≤ L →
      connectedComponentIn (L : Set (RayGraph n r))ᶜ (vert (some (j, N L))) ⊆
        connectedComponentIn (K : Set (RayGraph n r))ᶜ (vert (some (j, N K))) := by
    intro K L hKL
    have h1 : (vert (some (j, max (N K) (N L))) : RayGraph n r) ∈ region j (N K) :=
      vert_mem_region j (le_max_left _ _)
    have h2 : (vert (some (j, max (N K) (N L))) : RayGraph n r) ∈ region j (N L) :=
      vert_mem_region j (le_max_right _ _)
    rw [connectedComponentIn_eq (hsub K h1)]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (hsub L h2) ?_
    exact (connectedComponentIn_subset _ _).trans
      (compl_subset_compl.2 (SetLike.coe_subset_coe.2 hKL))
  exact ⟨{
    comp := fun K ↦ connectedComponentIn (K : Set (RayGraph n r))ᶜ (vert (some (j, N K)))
    isComp := fun K ↦ ⟨_, hN K (hmem K), rfl⟩
    anti := fun K L hKL ↦ hanti K L hKL }, fun K ↦ ⟨N K, hsub K⟩⟩

/-- The end of the graph at the ray `j`. -/
def rayEnd (j : Fin n ⊕ Fin r) : SpaceEnd (RayGraph n r) := (exists_rayEnd j).choose

theorem region_subset_rayEnd (j : Fin n ⊕ Fin r) (K : Compacts (RayGraph n r)) :
    ∃ N : ℕ, region j N ⊆ (rayEnd j).comp K := (exists_rayEnd j).choose_spec K

/-- The compact part of height at most `K + 1/2`. -/
def ball (n r : ℕ) [Nonempty (Fin n)] (K : ℕ) : Compacts (RayGraph n r) :=
  ⟨{x | height x ≤ (K : ℝ) + 1 / 2}, isCompact_height_le _⟩

theorem rayEnd_subset_region (j : Fin n ⊕ Fin r) (K : ℕ) :
    (rayEnd j).comp (ball n r K) ⊆ region j K := by
  obtain ⟨N, hN⟩ := region_subset_rayEnd j (ball n r K)
  have h1 : (vert (some (j, max N K)) : RayGraph n r) ∈ (rayEnd j).comp (ball n r K) :=
    hN (vert_mem_region j (le_max_left _ _))
  refine subset_region ((rayEnd j).isPreconnected _) (fun x hx ↦ ?_) h1
    (vert_mem_region j (le_max_right _ _))
  have h2 : ¬ height x ≤ (K : ℝ) + 1 / 2 := (rayEnd j).subset_compl _ hx
  exact (not_le.1 h2).le

/-- Different rays have different ends. -/
theorem rayEnd_injective :
    Function.Injective (rayEnd : Fin n ⊕ Fin r → SpaceEnd (RayGraph n r)) := by
  intro j j' h
  obtain ⟨x, hx⟩ := (rayEnd j).nonempty (ball n r 0)
  have h1 := rayEnd_subset_region j 0 hx
  rw [h] at hx
  exact region_disjoint h1 (rayEnd_subset_region j' 0 hx)

/-- A map that fixes the end of a ray carries far points of the ray to far points of the ray. -/
theorem exists_of_fixesEnd {f : C(RayGraph n r, RayGraph n r)} {j : Fin n ⊕ Fin r}
    (h : FixesEnd f (rayEnd j)) (K : ℕ) : ∃ N : ℕ, ∀ x ∈ region j N, f x ∈ region j K := by
  obtain ⟨L, hL⟩ := h (ball n r K)
  obtain ⟨N, hN⟩ := region_subset_rayEnd j L
  exact ⟨N, fun x hx ↦ rayEnd_subset_region j K (hL ⟨x, hN hx, rfl⟩)⟩

/-- A map that moves only points of bounded height fixes all ends. -/
theorem fixesEnd_of_eq {f : C(RayGraph n r, RayGraph n r)} {R₀ : ℝ}
    (h : ∀ x, R₀ ≤ height x → f x = x) (e : SpaceEnd (RayGraph n r)) : FixesEnd f e := by
  intro K
  let C : Compacts (RayGraph n r) := ⟨{x | height x ≤ R₀}, isCompact_height_le _⟩
  refine ⟨K ⊔ C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x ∉ ((K ⊔ C : Compacts (RayGraph n r)) : Set (RayGraph n r)) := e.subset_compl _ hx
  rw [Compacts.coe_sup] at h1
  have h2 : ¬ height x ≤ R₀ := fun h2 ↦ h1 (Or.inr h2)
  rw [h x (not_le.1 h2).le]
  exact e.anti le_sup_left hx

end Graph

end RayGraphs

end

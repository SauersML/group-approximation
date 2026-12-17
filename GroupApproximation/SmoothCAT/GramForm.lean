import GroupApproximation.SmoothCAT.Gram
import GroupApproximation.SmoothCAT.SphereTriangles

/-!
# Gram matrices on the simplices of a complex

* `gramForm_eq`: the form of `G` is the sum of a product of heights in the direction of a vertex `u` and
  of the form of `linkMatrix G u`.
* `Good L κ M G`: the form of `G` is at least `κ` times the usual one on each simplex, and the entries are
  at most `M`. `IsGram.exists_good`: all symmetric matrices near a Gram matrix are good, with the same
  constants. All later estimates depend on `κ` and `M` only.
* `Good.exists_coord`: a unit vector in the cone has a coordinate that is not small.
* `Good.coord_le`: coordinates are Lipschitz functions for the lengths in the simplices.
-/

open Filter
open scoped Topology

namespace SmoothCAT

/-! ### The bilinear form -/

section Form

variable {U : Type*} [Fintype U]

theorem gramForm_add_self {G : Matrix U U ℝ} (h : ∀ a b, G a b = G b a) (c e : U → ℝ) :
    gramForm G (c + e) (c + e) = gramForm G c c + 2 * gramForm G c e + gramForm G e e := by
  rw [gramForm_add_left, gramForm_add_right, gramForm_add_right, gramForm_comm h e c]
  ring

theorem gramForm_sub_self {G : Matrix U U ℝ} (h : ∀ a b, G a b = G b a) (c e : U → ℝ) :
    gramForm G (c - e) (c - e) = gramForm G c c - 2 * gramForm G c e + gramForm G e e := by
  have k : c - e = c + (-1 : ℝ) • e := by rw [neg_one_smul, sub_eq_add_neg]
  rw [k, gramForm_add_self h, gramForm_smul_right, gramForm_smul_right, gramForm_smul_left]
  ring

theorem continuous_gramForm :
    Continuous fun z : Matrix U U ℝ × (U → ℝ) × (U → ℝ) => gramForm z.1 z.2.1 z.2.2 := by
  unfold gramForm
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  have ha : Continuous fun z : Matrix U U ℝ × (U → ℝ) × (U → ℝ) => z.2.1 a :=
    (continuous_apply a).comp (continuous_fst.comp continuous_snd)
  have hb : Continuous fun z : Matrix U U ℝ × (U → ℝ) × (U → ℝ) => z.2.2 b :=
    (continuous_apply b).comp (continuous_snd.comp continuous_snd)
  exact (ha.mul (continuous_fst.matrix_elem a b)).mul hb

/-- The coordinate of `c` in the direction of the vertex `u`. -/
noncomputable def height (G : Matrix U U ℝ) (u : U) (c : U → ℝ) : ℝ :=
  (∑ a, c a * G a u) / √(G u u)

theorem gramForm_eq {G : Matrix U U ℝ} (h : ∀ a b, G a b = G b a) {u : U} (hu : 0 < G u u)
    (c c' : U → ℝ) :
    gramForm G c c' = height G u c * height G u c' + gramForm (linkMatrix G u) c c' := by
  have s : √(G u u) * √(G u u) = G u u := Real.mul_self_sqrt hu.le
  have k : ∀ a b, c a * linkMatrix G u a b * c' b =
      c a * G a b * c' b - c a * G a u * (c' b * G b u) / G u u := by
    intro a b
    unfold linkMatrix
    rw [h u b]
    ring
  have k2 : gramForm (linkMatrix G u) c c' =
      gramForm G c c' - (∑ a, c a * G a u) * (∑ b, c' b * G b u) / G u u := by
    unfold gramForm
    rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => k a b
  rw [k2]
  unfold height
  rw [div_mul_div_comm, s]
  ring

/-- The coordinate at `u` does not matter for the matrix of the link. -/
theorem gramForm_linkMatrix_congr {G : Matrix U U ℝ} {u : U} (hu : 0 < G u u) {c c' e e' : U → ℝ}
    (h1 : ∀ a, a ≠ u → c a = e a) (h2 : ∀ a, a ≠ u → c' a = e' a) :
    gramForm (linkMatrix G u) c c' = gramForm (linkMatrix G u) e e' := by
  unfold gramForm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a = u
  · have z : linkMatrix G u a b = 0 := by
      rw [ha]
      show G u b - G u u * G u b / G u u = 0
      rw [mul_div_cancel_left₀ _ hu.ne', sub_self]
    rw [z]
    ring
  by_cases hb : b = u
  · have z : linkMatrix G u a b = 0 := by
      rw [hb]
      show G a u - G a u * G u u / G u u = 0
      rw [mul_div_cancel_right₀ _ hu.ne', sub_self]
    rw [z]
    ring
  rw [h1 a ha, h2 b hb]

end Form

/-! ### Uniform constants -/

section Good

variable {U : Type*} [Fintype U]

omit [Fintype U] in
/-- The support of `c` lies in a simplex. -/
def Carries (L : Cx U) (c : U → ℝ) : Prop := ∃ s ∈ L.faces, ∀ a, c a ≠ 0 → a ∈ s

/-- The matrix `G` is symmetric, on each simplex its form is at least `κ` times the usual form, and its
entries are at most `M`. -/
structure Good (L : Cx U) (κ M : ℝ) (G : Matrix U U ℝ) : Prop where
  symm : ∀ a b, G a b = G b a
  low : ∀ c, Carries L c → κ * ∑ a, c a ^ 2 ≤ gramForm G c c
  up : ∀ a b, |G a b| ≤ M

theorem isClosed_carries (L : Cx U) : IsClosed {c | Carries L c} := by
  classical
  have e : {c | Carries L c} = ⋃ s ∈ {s : Finset U | s ∈ L.faces}, {c | ∀ a, a ∉ s → c a = 0} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Carries]
    refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun a => ?_
    exact ⟨fun k h => by_contra fun h' => h (k h'), fun k h => by_contra fun h' => h (k h')⟩
  rw [e]
  refine (Set.toFinite _).isClosed_biUnion fun s _ => ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply a) continuous_const

omit [Fintype U] in
theorem Carries.smul {L : Cx U} {c : U → ℝ} (h : Carries L c) (t : ℝ) : Carries L (t • c) := by
  obtain ⟨s, hs, k⟩ := h
  refine ⟨s, hs, fun a ha => k a fun h0 => ha ?_⟩
  rw [Pi.smul_apply, h0, smul_zero]

theorem eq_zero_of_sum_sq {c : U → ℝ} (h : ∑ a, c a ^ 2 = 0) : c = 0 := by
  funext a
  have k := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (c b)).1 h a (Finset.mem_univ a)
  exact (pow_eq_zero_iff two_ne_zero).1 k

/-- All symmetric matrices near a Gram matrix are good, with the same constants. -/
theorem IsGram.exists_good {L : Cx U} {G : Matrix U U ℝ} (h : IsGram L G) :
    ∃ κ > 0, ∃ M > 0, ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → Good L κ M G' := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set (U → ℝ), S = {c | Carries L c} ∩ {c | ∑ a, c a ^ 2 = 1} := ⟨_, rfl⟩
  have cS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [hS]
      exact (isClosed_carries L).inter (isClosed_eq
        (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : U → ℝ)) (r := 1)).subset fun c hc => ?_
      rw [hS] at hc
      have h1 : ∑ a, c a ^ 2 = 1 := hc.2
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      rw [one_pow, ← h1]
      exact Finset.single_le_sum (f := fun a => c a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have cont : Continuous fun z : Matrix U U ℝ × (U → ℝ) => gramForm z.1 z.2 z.2 :=
    continuous_gramForm.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have pos : ∀ c ∈ S, 0 < gramForm G c c := by
    intro c hc
    rw [hS] at hc
    obtain ⟨⟨s, hs, k⟩, h1⟩ := hc
    refine h.pos s hs c k ?_
    rintro rfl
    have h1' : ∑ a : U, (0 : U → ℝ) a ^ 2 = 1 := h1
    simp at h1'
  obtain ⟨κ, hκ, low⟩ : ∃ κ > 0, ∀ c ∈ S, κ < gramForm G c c := by
    rcases S.eq_empty_or_nonempty with e | ne
    · refine ⟨1, one_pos, fun c hc => ?_⟩
      rw [e] at hc
      exact hc.elim
    · have ct : Continuous fun c : U → ℝ => gramForm G c c :=
        cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨c₀, h0, hmin⟩ := cS.exists_isMinOn ne ct.continuousOn
      have p := pos c₀ h0
      refine ⟨gramForm G c₀ c₀ / 2, half_pos p, fun c hc => ?_⟩
      have k : gramForm G c₀ c₀ ≤ gramForm G c c := hmin hc
      linarith
  have ev : ∀ᶠ G' in 𝓝 G, ∀ c ∈ S, κ < gramForm G' c c :=
    cS.eventually_forall_of_forall_eventually fun c hc =>
      (isOpen_lt continuous_const cont).mem_nhds (low c hc)
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + ∑ a, ∑ b, |G a b| := ⟨_, rfl⟩
  have lt : ∀ a b, |G a b| < M := by
    intro a b
    have k1 : |G a b| ≤ ∑ b, |G a b| :=
      Finset.single_le_sum (f := fun b => |G a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have k2 : ∑ b, |G a b| ≤ ∑ a, ∑ b, |G a b| :=
      Finset.single_le_sum (f := fun a => ∑ b, |G a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    rw [hM]
    linarith
  have M0 : 0 < M := by
    rw [hM]
    have : 0 ≤ ∑ a, ∑ b, |G a b| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have up : ∀ᶠ G' in 𝓝 G, ∀ a b, |G' a b| < M := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    exact (isOpen_lt (continuous_id.matrix_elem a b).abs continuous_const).mem_nhds (lt a b)
  refine ⟨κ, hκ, M, M0, (ev.and up).mono fun G' h' sy => ⟨sy, fun c hc => ?_, fun a b =>
    (h'.2 a b).le⟩⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ a, c a ^ 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    rw [ht]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← ht]
  rcases eq_or_lt_of_le t0 with q | q
  · have z : c = 0 := eq_zero_of_sum_sq (ht.symm.trans q.symm)
    rw [z, gramForm_zero_left, ← q, mul_zero]
  · have r : 0 < √t := Real.sqrt_pos.2 q
    have r2 : √t * √t = t := Real.mul_self_sqrt t0
    have r3 : (√t)⁻¹ * (√t)⁻¹ = t⁻¹ := by rw [← mul_inv, r2]
    have m : (√t)⁻¹ • c ∈ S := by
      rw [hS]
      refine ⟨hc.smul _, ?_⟩
      show ∑ a, ((√t)⁻¹ • c) a ^ 2 = 1
      have e : ∀ a, ((√t)⁻¹ • c) a ^ 2 = t⁻¹ * c a ^ 2 := by
        intro a
        rw [Pi.smul_apply, smul_eq_mul, ← r3]
        ring
      rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, ← ht, inv_mul_cancel₀ q.ne']
    have k := h'.1 _ m
    rw [gramForm_smul_left, gramForm_smul_right, ← mul_assoc, r3] at k
    have k2 := mul_lt_mul_of_pos_right k q
    have e : t⁻¹ * gramForm G' c c * t = gramForm G' c c := by
      rw [mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ q.ne', mul_one]
    rw [e] at k2
    exact k2.le

variable {L : Cx U} {κ M : ℝ} {G : Matrix U U ℝ}

theorem Good.isGram (h : Good L κ M G) (hκ : 0 < κ) : IsGram L G where
  symm := h.symm
  pos s hs c hc hne := by
    refine lt_of_lt_of_le (mul_pos hκ ?_) (h.low c ⟨s, hs, hc⟩)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun e => hne ?_
    exact eq_zero_of_sum_sq e.symm

theorem Good.nonneg (h : Good L κ M G) (hκ : 0 < κ) {c : U → ℝ} (hc : Carries L c) :
    0 ≤ gramForm G c c :=
  (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h.low c hc)

theorem Good.vertex_pos (h : Good L κ M G) (hκ : 0 < κ) {u : U} (hu : {u} ∈ L.faces) :
    0 < G u u := by
  classical
  have k := (h.isGram hκ).pos {u} hu (Pi.single u 1) (fun a ha => by
    by_contra n
    rw [Finset.mem_singleton] at n
    exact ha (Pi.single_eq_of_ne n 1)) (by
      intro e
      have := congrFun e u
      rw [Pi.single_eq_same] at this
      exact one_ne_zero this)
  have e : gramForm G (Pi.single u 1) (Pi.single u 1) = G u u := by
    unfold gramForm
    rw [Fintype.sum_eq_single u, Fintype.sum_eq_single u, Pi.single_eq_same, one_mul, mul_one]
    · intro b hb
      rw [Pi.single_eq_of_ne hb, mul_zero]
    · intro a ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.single_eq_of_ne ha, zero_mul, zero_mul]
  rwa [e] at k

/-! ### Two unit vectors in one simplex -/

section Cell

variable {c c' : U → ℝ} (h : Good L κ M G) (hκ : 0 < κ) (hc : ∃ s ∈ L.faces, (∀ a, c a ≠ 0 → a ∈ s) ∧
  ∀ a, c' a ≠ 0 → a ∈ s)
include h hκ hc

omit [Fintype U] h hκ in
theorem carries_add_smul (t : ℝ) : Carries L (c + t • c') := by
  obtain ⟨s, hs, h1, h2⟩ := hc
  refine ⟨s, hs, fun a ha => ?_⟩
  by_contra n
  have e1 : c a = 0 := by_contra fun k => n (h1 a k)
  have e2 : c' a = 0 := by_contra fun k => n (h2 a k)
  exact ha (by rw [Pi.add_apply, Pi.smul_apply, e1, e2, smul_zero, add_zero])

omit [Fintype U] h hκ in
theorem carries_sub : Carries L (c - c') := by
  have k := carries_add_smul hc (-1)
  rwa [neg_one_smul, ← sub_eq_add_neg] at k

theorem Good.form_mem (h1 : gramForm G c c = 1) (h2 : gramForm G c' c' = 1) :
    -1 ≤ gramForm G c c' ∧ gramForm G c c' ≤ 1 := by
  have k1 := h.nonneg hκ (carries_sub hc)
  have k2 := h.nonneg hκ (carries_add_smul hc 1)
  rw [gramForm_sub_self h.symm, h1, h2] at k1
  rw [one_smul, gramForm_add_self h.symm, h1, h2] at k2
  constructor <;> linarith

/-- The coordinates are Lipschitz functions for the lengths in the simplices. -/
theorem Good.coord_le (h1 : gramForm G c c = 1) (h2 : gramForm G c' c' = 1) (a : U) :
    √κ * |c a - c' a| ≤ Real.arccos (gramForm G c c') := by
  obtain ⟨m1, m2⟩ := h.form_mem hκ hc h1 h2
  have k1 := h.low _ (carries_sub hc)
  rw [gramForm_sub_self h.symm, h1, h2] at k1
  have k2 : (c a - c' a) ^ 2 ≤ ∑ b, (c - c') b ^ 2 :=
    Finset.single_le_sum (f := fun b => (c - c') b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have k3 := two_sub_le_arccos_sq m1 m2
  have k4 := mul_le_mul_of_nonneg_left k2 hκ.le
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg κ) (abs_nonneg _))
    (Real.arccos_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hκ.le, sq_abs]
  linarith

end Cell

/-- The bound for the largest coordinate of a unit vector. -/
noncomputable def coordBound (U : Type*) [Fintype U] (M : ℝ) : ℝ :=
  1 / (((Fintype.card U : ℝ) + 1) * (M + 1))

theorem coordBound_pos (hM : 0 < M) : 0 < coordBound U M := by
  unfold coordBound
  positivity

theorem Good.exists_coord (h : Good L κ M G) (hM : 0 < M) {c : U → ℝ} (h0 : ∀ a, 0 ≤ c a)
    (h1 : gramForm G c c = 1) : ∃ u, coordBound U M ≤ c u := by
  by_contra hn
  push Not at hn
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ a, c a := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by
    rw [hσ]
    exact Finset.sum_nonneg fun a _ => h0 a
  have s1 : σ ≤ Fintype.card U * coordBound U M := by
    rw [hσ]
    refine (Finset.sum_le_sum fun a _ => (hn a).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have s2 : σ * (M + 1) ≤ 1 := by
    have D : coordBound U M * (((Fintype.card U : ℝ) + 1) * (M + 1)) = 1 :=
      one_div_mul_cancel (by positivity)
    have D' : (Fintype.card U : ℝ) * coordBound U M * (M + 1) + coordBound U M * (M + 1) = 1 := by
      linear_combination D
    have k := mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ M + 1)
    have k' : 0 ≤ coordBound U M * (M + 1) :=
      mul_nonneg (coordBound_pos hM).le (by positivity)
    linarith
  have f : gramForm G c c ≤ M * (σ * σ) := by
    have e : M * (σ * σ) = ∑ a, ∑ b, c a * M * c b := by
      rw [hσ, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (h.up a b)) (h0 a)) (h0 b)
  rw [h1] at f
  have k1 : M * (σ * σ) ≤ σ := by
    have := mul_le_mul_of_nonneg_left s2 σ0
    nlinarith [mul_nonneg σ0 σ0]
  have k2 : 1 ≤ σ := f.trans k1
  have k3 := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ M + 1)
  linarith

end Good

end SmoothCAT

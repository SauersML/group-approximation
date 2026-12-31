/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.CutMeas

/-!
# Contacts are events

The points of the map may be replaced by countably many candidates: points of rational height on
the faces, and clamped points of rational parameter on the edges.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped Topology

namespace ProximityRoutesKPZ
namespace Cut

universe u

variable {M : Map}

/-- A property of points of the map which persists to points which are near along a road. -/
def Stable (M : Map) (Φ : ℂ → Prop) : Prop :=
  ∀ y, OnMap M y → Φ y → ∃ δ > (0 : ℝ), ∀ y', OnMap M y' → dist y y' < δ →
    Cheap M y y' (M.K * δ) → Φ y'

variable {Ω : Type u} [MeasurableSpace Ω] {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {n μ K : ℝ}

/-- Some candidate has the property. -/
def Cands {α : Type u} (E : Set ℂ → ℂ → ℂ → Prop) (V : α → Set ℂ) (n μ K : ℝ)
    (Q : α → ℂ → Prop) (p : α) : Prop :=
  (∃ θ : ℚ, Q p ⟨0, θ⟩ ∨ Q p ⟨n, θ⟩) ∨
    ∃ θ : ℚ, (0 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ 1) ∧ ∃ w : Fin 2 → ℂ, (∀ i, w i ∈ V p ∪ ∅) ∧
      E (V p ∪ ∅) (w 0) (w 1) ∧ Q p (clamp ⟨E, ∅, n, μ, K⟩ (AffineMap.lineMap (w 0) (w 1) (θ : ℝ)))

lemma measurable_clamp (M : Map) : Measurable (clamp M) := by
  have e : clamp M = fun p : ℂ => ((max 0 (min M.n p.re) : ℝ) : ℂ) + p.im * Complex.I := by
    funext p
    apply Complex.ext <;> simp [clamp]
  have c : Continuous (clamp M) := by
    rw [e]
    fun_prop
  exact c.measurable

lemma measurableSet_cands (h : Meas.RandomPoints ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {α : Type u} [MeasurableSpace α] {f : α → Ω}
    (hf : Measurable f) {Q : α → ℂ → Prop}
    (hQ : ∀ (β : Type u) [MeasurableSpace β] (g : β → α) (y : β → ℂ), Measurable g →
      Measurable y → (∀ b, 0 ≤ (y b).re ∧ (y b).re ≤ n) → MeasurableSet {b | Q (g b) (y b)}) :
    MeasurableSet {p | Cands E (fun p => ω (f p)) n μ K Q p} := by
  have face : ∀ c : ℝ, 0 ≤ c → c ≤ n → ∀ θ : ℝ, MeasurableSet {p | Q p ⟨c, θ⟩} :=
    fun c c0 cn θ => hQ α id (fun _ => ⟨c, θ⟩) measurable_id measurable_const
      fun _ => ⟨c0, cn⟩
  have edge : ∀ θ : ℝ, MeasurableSet {p | ∃ w : Fin 2 → ℂ, (∀ i, w i ∈ ω (f p) ∪ ∅) ∧
      (p, w) ∈ {r : α × (Fin 2 → ℂ) | E (ω (f r.1) ∪ ∅) (r.2 0) (r.2 1)} ∩
        {r : α × (Fin 2 → ℂ) |
          Q r.1 (clamp ⟨E, ∅, n, μ, K⟩ (AffineMap.lineMap (r.2 0) (r.2 1) θ))}} := by
    intro θ
    refine h.meas_tuple finite_empty 2 hf (MeasurableSet.inter ?_ ?_)
    · exact Meas.meas_adj h finite_empty hE (hf.comp measurable_fst)
        ((measurable_pi_apply 0).comp measurable_snd)
        ((measurable_pi_apply 1).comp measurable_snd)
    · refine hQ (α × (Fin 2 → ℂ)) Prod.fst _ measurable_fst ?_
        fun b => (clamp_mem hv _)
      refine (measurable_clamp _).comp ?_
      have c : Continuous fun w : Fin 2 → ℂ => (AffineMap.lineMap (w 0) (w 1) θ : ℂ) := by
        simp only [AffineMap.lineMap_apply_module]
        exact ((continuous_apply 0).const_smul _).add ((continuous_apply 1).const_smul _)
      exact c.measurable.comp measurable_snd
  have e : {p | Cands E (fun p => ω (f p)) n μ K Q p}
      = (⋃ θ : ℚ, ({p | Q p ⟨0, θ⟩} ∪ {p | Q p ⟨n, θ⟩})) ∪
        ⋃ θ : ℚ, ⋃ _ : 0 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ 1,
          {p | ∃ w : Fin 2 → ℂ, (∀ i, w i ∈ ω (f p) ∪ ∅) ∧
            (p, w) ∈ {r : α × (Fin 2 → ℂ) | E (ω (f r.1) ∪ ∅) (r.2 0) (r.2 1)} ∩
              {r : α × (Fin 2 → ℂ) | Q r.1
                (clamp ⟨E, ∅, n, μ, K⟩ (AffineMap.lineMap (r.2 0) (r.2 1) (θ : ℝ)))}} := by
    ext p
    simp only [mem_union, mem_iUnion, mem_setOf_eq, exists_prop, mem_inter_iff]
    rfl
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun θ => ?_)
    (MeasurableSet.iUnion fun θ => MeasurableSet.iUnion fun _ => edge θ)
  exact (face 0 le_rfl hv.n_nonneg θ).union (face n hv.n_nonneg le_rfl θ)

lemma cands_iff {α : Type u} {V : α → Set ℂ} {Q : α → ℂ → Prop} {p : α} {Φ : ℂ → Prop}
    (hv : Valid ⟨E, V p, n, μ, K⟩) (stable : Stable ⟨E, V p, n, μ, K⟩ Φ)
    (eq : ∀ y, OnMap ⟨E, V p, n, μ, K⟩ y → (Q p y ↔ Φ y)) :
    Cands E V n μ K Q p ↔ ∃ y, OnMap ⟨E, V p, n, μ, K⟩ y ∧ Φ y := by
  set M : Map := ⟨E, V p, n, μ, K⟩ with hM
  have K0 : 0 ≤ K := le_trans zero_le_one hv.one_le_K
  have face : ∀ c θ : ℝ, c = 0 ∨ c = n → OnMap M ⟨c, θ⟩ := by
    intro c θ hc
    refine ⟨?_, Or.inr hc⟩
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hv.n_nonneg⟩
    · exact ⟨hv.n_nonneg, le_rfl⟩
  have edge : ∀ a b : ℂ, a ∈ V p → b ∈ V p → E (V p) a b → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      OnMap M (clamp M (AffineMap.lineMap a b θ)) := by
    intro a b ha hb ab θ θ0 θ1
    set z : ℂ := AffineMap.lineMap a b θ with hz
    have zseg : z ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      exact ⟨θ, ⟨θ0, θ1⟩, rfl⟩
    have on : OnEdge M z z := ⟨a, b, ha, hb, ab, zseg, zseg⟩
    refine ⟨clamp_mem hv _, ?_⟩
    by_cases side : (clamp M z).re = 0 ∨ (clamp M z).re = M.n
    · exact Or.inr side
    have e : clamp M z = z := by
      rw [not_or] at side
      refine Complex.ext ?_ rfl
      change max 0 (min M.n z.re) = z.re
      have s1 : max 0 (min M.n z.re) ≠ 0 := side.1
      have s2 : max 0 (min M.n z.re) ≠ M.n := side.2
      have h0 : 0 < min M.n z.re := by
        by_contra hc
        exact s1 (max_eq_left (not_lt.1 hc))
      rw [max_eq_right h0.le] at s2 ⊢
      exact min_eq_right (le_of_not_ge fun hc => s2 (min_eq_left hc))
    rw [e]
    exact Or.inl on
  constructor
  · rintro (⟨θ, hq | hq⟩ | ⟨θ, hθ, w, hw, hadj, hq⟩)
    · have m := face 0 θ (Or.inl rfl)
      exact ⟨_, m, (eq _ m).1 hq⟩
    · have m := face n θ (Or.inr rfl)
      exact ⟨_, m, (eq _ m).1 hq⟩
    · simp only [union_empty] at hw hadj
      have m := edge _ _ (hw 0) (hw 1) hadj θ hθ.1 hθ.2
      exact ⟨_, m, (eq _ m).1 hq⟩
  · rintro ⟨y, my, hy⟩
    obtain ⟨δ, δ0, near⟩ := stable y my hy
    rcases my.2 with on | side
    · obtain ⟨a, b, ha, hb, ab, ys, -⟩ := on
      have ys' := ys
      rw [segment_eq_image_lineMap] at ys'
      obtain ⟨θ0, hθ0, e0⟩ := ys'
      set r := δ / (dist a b + 1) with hr
      have den : 0 < dist a b + 1 := by positivity
      have r0 : 0 < r := div_pos δ0 den
      have lt : max 0 (θ0 - r) < min 1 (θ0 + r) := by
        have := hθ0.1
        have := hθ0.2
        exact max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨θ, h1, h2⟩ := exists_rat_btwn lt
      have θ0' : 0 ≤ (θ : ℝ) := (le_max_left _ _).trans h1.le
      have θ1 : (θ : ℝ) ≤ 1 := h2.le.trans (min_le_left _ _)
      set z : ℂ := AffineMap.lineMap a b (θ : ℝ) with hz
      have zseg : z ∈ segment ℝ a b := by
        rw [segment_eq_image_lineMap]
        exact ⟨θ, ⟨θ0', θ1⟩, rfl⟩
      have close : |θ0 - θ| < r := by
        have u := (le_max_right _ _).trans_lt h1
        have v := h2.trans_le (min_le_right _ _)
        rw [abs_lt]
        constructor <;> linarith
      have dz : dist y z < δ := by
        rw [← e0, hz, dist_lineMap_lineMap, Real.dist_eq]
        have h3 : |θ0 - θ| * dist a b ≤ r * dist a b :=
          mul_le_mul_of_nonneg_right close.le dist_nonneg
        have h4 : r * dist a b < δ := by
          have : r * (dist a b + 1) = δ := div_mul_cancel₀ δ den.ne'
          linarith
        linarith
      have onyz : OnEdge M y z := ⟨a, b, ha, hb, ab, ys, zseg⟩
      have c := cheap_clamp hv onyz
      rw [clamp_of_mem my.1] at c
      have m := edge a b ha hb ab θ θ0' θ1
      have dclamp : dist y (clamp M z) < δ := by
        have := dist_clamp_le (M := M) y z
        rw [clamp_of_mem my.1] at this
        exact this.trans_lt dz
      have hy' := near _ m dclamp (c.mono (mul_le_mul_of_nonneg_left dz.le K0))
      refine Or.inr ⟨θ, ⟨θ0', θ1⟩, ![a, b], fun i => ?_, ?_, (eq _ m).2 hy'⟩
      · rw [union_empty]
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ha
        · rw [Subsingleton.elim i 0]
          exact hb
      · rw [union_empty]
        exact ab
    · have lt : y.im - δ < y.im + δ := by linarith
      obtain ⟨θ, h1, h2⟩ := exists_rat_btwn lt
      set z : ℂ := ⟨y.re, θ⟩ with hz
      have dz : dist y z < δ := by
        have e : y - z = ((y.im - θ : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hz]
        rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have m : OnMap M z := face y.re θ side
      have s : Step M y z := ⟨my.1, m.1, Or.inr ⟨rfl, side⟩⟩
      have c := Cheap.of_step hv s
      have hy' := near z m dz (c.mono (mul_le_mul_of_nonneg_left dz.le K0))
      refine Or.inl ⟨θ, ?_⟩
      rcases side with s0 | sn
      · have e : (⟨0, θ⟩ : ℂ) = z := by rw [hz, s0]
        rw [e]
        exact Or.inl ((eq _ m).2 hy')
      · have sn' : y.re = n := sn
        have e : (⟨n, θ⟩ : ℂ) = z := by rw [hz, sn']
        rw [e]
        exact Or.inr ((eq _ m).2 hy')

/-! ### Costs along roads -/

lemma d_along (hv : Valid M) (conn : Connected M) {o y y' : ℂ} (mo : OnMap M o) (my : OnMap M y)
    {c : ℝ} (hc : Cheap M y y' c) (my' : OnMap M y') :
    d M o y' ≤ d M o y + c ∧ d M o y ≤ d M o y' + c := by
  have h1 := d_triangle hv (conn o y mo my) hc.1
  have h2 := d_triangle hv (conn o y' mo my') hc.symm.1
  have h3 := hc.2
  have h4 := hc.symm.2
  constructor <;> linarith

lemma toRight_along (hv : Valid M) (conn : Connected M) {y y' : ℂ} (my : OnMap M y)
    (my' : OnMap M y') {c : ℝ} (hc : Cheap M y y' c) :
    toRight M y' ≤ toRight M y + c ∧ toRight M y ≤ toRight M y' + c := by
  have one : ∀ a b : ℂ, OnMap M a → OnMap M b → Cheap M a b c →
      toRight M a - c ≤ toRight M b := by
    intro a b ma mb h
    refine le_toRight hv fun z zs ze => ?_
    have mz : OnMap M z := ⟨zs, Or.inr (Or.inr ze)⟩
    have t := d_triangle hv h.1 (conn b z mb mz)
    have := toRight_le hv a zs ze
    have := h.2
    linarith
  have h1 := one y' y my' my hc.symm
  have h2 := one y y' my my' hc
  constructor <;> linarith

lemma stable_type (hv : Valid M) (conn : Connected M) {o o' x : ℂ} (mo : OnMap M o)
    (mo' : OnMap M o') (c c' h : ℝ) :
    Stable M fun y => dist y x < h ∧ d M o y + c < d M o' y + c' := by
  intro y my hy
  have K0 : 0 < M.K := lt_of_lt_of_le one_pos hv.one_le_K
  set gap := (d M o' y + c') - (d M o y + c) with hgap
  have g0 : 0 < gap := by linarith [hy.2]
  have h0 : 0 < h - dist y x := by linarith [hy.1]
  set δ := min (h - dist y x) (gap / (4 * M.K)) with hδ
  have δ0 : 0 < δ := lt_min h0 (by positivity)
  have δ1 : δ ≤ h - dist y x := min_le_left _ _
  have δ2 : M.K * δ ≤ gap / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (h - dist y x) (gap / (4 * M.K))) K0.le
    have e : M.K * (gap / (4 * M.K)) = gap / 4 := by
      field_simp
    rwa [e] at this
  refine ⟨δ, δ0, fun y' my' dy ch => ?_⟩
  have a := (d_along hv conn mo my ch my').1
  have b := (d_along hv conn mo' my ch my').2
  have t := dist_triangle y' y x
  rw [dist_comm y' y] at t
  exact ⟨by linarith, by linarith⟩

lemma stable_low (hv : Valid M) (conn : Connected M) {S : Sources} (m1 : OnMap M S.o₁)
    (m2 : OnMap M S.o₂) (x : ℂ) (h g : ℝ) :
    Stable M fun y => dist y x < h ∧ pot M S y + toRight M y < best M S + g := by
  intro y my hy
  have K0 : 0 < M.K := lt_of_lt_of_le one_pos hv.one_le_K
  set gap := (best M S + g) - (pot M S y + toRight M y) with hgap
  have g0 : 0 < gap := by linarith [hy.2]
  have h0 : 0 < h - dist y x := by linarith [hy.1]
  set δ := min (h - dist y x) (gap / (4 * M.K)) with hδ
  have δ0 : 0 < δ := lt_min h0 (by positivity)
  have δ1 : δ ≤ h - dist y x := min_le_left _ _
  have δ2 : M.K * δ ≤ gap / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (h - dist y x) (gap / (4 * M.K))) K0.le
    have e : M.K * (gap / (4 * M.K)) = gap / 4 := by
      field_simp
    rwa [e] at this
  refine ⟨δ, δ0, fun y' my' dy ch => ?_⟩
  have a := (d_along hv conn m1 my ch my').1
  have b := (d_along hv conn m2 my ch my').1
  have r := (toRight_along hv conn my my' ch).1
  have p : pot M S y' ≤ pot M S y + M.K * δ := by
    unfold pot
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have t := dist_triangle y' y x
  rw [dist_comm y' y] at t
  exact ⟨by linarith, by linarith⟩

/-! ### The events -/

/-- **Contacts and the exceptional case are events**, up to the null set where the map is not
connected, also with random delays. -/
lemma exists_measurable_contact (h : Meas.RandomPoints ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {α : Type u} [MeasurableSpace α] {f : α → Ω}
    (hf : Measurable f) {o₁ o₂ : ℂ} (s₁ : o₁.re = 0) (s₂ : o₂.re = 0) {c₁ c₂ : α → ℝ}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) (x : ℂ) (r g : ℝ) :
    ∃ D D' : Set α, MeasurableSet D ∧ MeasurableSet D' ∧
      ∀ p, Connected ⟨E, ω (f p), n, μ, K⟩ →
        (p ∈ D ↔ Contact ⟨E, ω (f p), n, μ, K⟩ ⟨o₁, o₂, c₁ p, c₂ p⟩ x r g) ∧
          (p ∈ D' ↔ Special ⟨E, ω (f p), n, μ, K⟩ ⟨o₁, o₂, c₁ p, c₂ p⟩ x r) := by
  have face : ∀ o : ℂ, o.re = 0 → 0 ≤ o.re ∧ o.re ≤ n :=
    fun o ho => ⟨ho.ge, ho.le.trans hv.n_nonneg⟩
  -- costs as measurable functions
  have D : ∀ (β : Type u) [MeasurableSpace β] (g : β → α) (y : β → ℂ), Measurable g →
      Measurable y → ∀ o : ℂ, o.re = 0 →
        Measurable fun b => level ⟨E, ω (f (g b)), n, μ, K⟩ same o (y b) :=
    fun β _ g y hg hy o ho => measurable_level h hE hv isClosed_same (hf.comp hg)
      measurable_const hy fun _ => face o ho
  have T : ∀ (β : Type u) [MeasurableSpace β] (g : β → α) (y : β → ℂ), Measurable g →
      Measurable y → (∀ b, 0 ≤ (y b).re ∧ (y b).re ≤ n) →
        Measurable fun b => level ⟨E, ω (f (g b)), n, μ, K⟩ (rightFace n) (y b) 0 :=
    fun β _ g y hg hy ys => measurable_level h hE hv (isClosed_rightFace n) (hf.comp hg)
      hy measurable_const ys
  set Q : ℂ → ℂ → (α → ℝ) → (α → ℝ) → α → ℂ → Prop := fun o o' c c' p y =>
    dist y x < r ∧ level ⟨E, ω (f p), n, μ, K⟩ same o y + c p
      < level ⟨E, ω (f p), n, μ, K⟩ same o' y + c' p with hQ
  set B : α → ℝ := fun p =>
    min (level ⟨E, ω (f p), n, μ, K⟩ (rightFace n) o₁ 0 + c₁ p)
      (level ⟨E, ω (f p), n, μ, K⟩ (rightFace n) o₂ 0 + c₂ p) with hB
  have Bm : Measurable B :=
    ((T α id _ measurable_id measurable_const fun _ => face o₁ s₁).add hc₁).min
      ((T α id _ measurable_id measurable_const fun _ => face o₂ s₂).add hc₂)
  set R : α → ℂ → Prop := fun p y =>
    dist y x < r ∧ min (level ⟨E, ω (f p), n, μ, K⟩ same o₁ y + c₁ p)
        (level ⟨E, ω (f p), n, μ, K⟩ same o₂ y + c₂ p)
      + level ⟨E, ω (f p), n, μ, K⟩ (rightFace n) y 0 < B p + g with hR
  have Qm : ∀ o o' : ℂ, o.re = 0 → o'.re = 0 → ∀ c c' : α → ℝ, Measurable c → Measurable c' →
      ∀ (β : Type u) [MeasurableSpace β] (g : β → α) (y : β → ℂ), Measurable g →
        Measurable y → (∀ b, 0 ≤ (y b).re ∧ (y b).re ≤ n) →
          MeasurableSet {b | Q o o' c c' (g b) (y b)} := by
    intro o o' ho ho' c c' hc hc' β _ g y hg hy _
    exact (measurableSet_lt (hy.dist measurable_const) measurable_const).inter
      (measurableSet_lt ((D β g y hg hy o ho).add (hc.comp hg))
        ((D β g y hg hy o' ho').add (hc'.comp hg)))
  have Rm : ∀ (β : Type u) [MeasurableSpace β] (g : β → α) (y : β → ℂ), Measurable g →
      Measurable y → (∀ b, 0 ≤ (y b).re ∧ (y b).re ≤ n) →
        MeasurableSet {b | R (g b) (y b)} := by
    intro β _ g' y hg hy ys
    exact (measurableSet_lt (hy.dist measurable_const) measurable_const).inter
      (measurableSet_lt ((((D β g' y hg hy o₁ s₁).add (hc₁.comp hg)).min
        ((D β g' y hg hy o₂ s₂).add (hc₂.comp hg))).add (T β g' y hg hy ys))
        ((Bm.comp hg).add_const g))
  set dd : α → ℝ := fun p => level ⟨E, ω (f p), n, μ, K⟩ same o₁ o₂ with hdd
  have ddm : Measurable dd := D α id _ measurable_id measurable_const o₁ s₁
  refine ⟨{p | Cands E (fun p => ω (f p)) n μ K (Q o₁ o₂ c₁ c₂) p} ∩
      {p | Cands E (fun p => ω (f p)) n μ K (Q o₂ o₁ c₂ c₁) p} ∩
      {p | Cands E (fun p => ω (f p)) n μ K R p},
    ({p | |c₁ p - c₂ p - dd p| ≤ r} ∩ {_p | dist o₁ x ≤ r}) ∪
      ({p | |c₂ p - c₁ p - dd p| ≤ r} ∩ {_p | dist o₂ x ≤ r}),
    ((measurableSet_cands h hE hv hf (Qm o₁ o₂ s₁ s₂ c₁ c₂ hc₁ hc₂)).inter
      (measurableSet_cands h hE hv hf (Qm o₂ o₁ s₂ s₁ c₂ c₁ hc₂ hc₁))).inter
      (measurableSet_cands h hE hv hf Rm),
    ((measurableSet_le (continuous_abs.measurable.comp ((hc₁.sub hc₂).sub ddm))
      measurable_const).inter (MeasurableSet.const _)).union
      ((measurableSet_le (continuous_abs.measurable.comp ((hc₂.sub hc₁).sub ddm))
        measurable_const).inter (MeasurableSet.const _)), fun p conn => ?_⟩
  set M : Map := ⟨E, ω (f p), n, μ, K⟩ with hM
  have valid : Valid M := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
  have mo : ∀ o : ℂ, o.re = 0 → OnMap M o := fun o ho => ⟨face o ho, Or.inr (Or.inl ho)⟩
  have m1 := mo o₁ s₁
  have m2 := mo o₂ s₂
  have De : ∀ o y, OnMap M o → OnMap M y → level M same o y = d M o y :=
    fun o y a b => level_same valid (conn o y a b)
  have Te : ∀ y, OnMap M y → level M (rightFace n) y 0 = toRight M y := by
    intro y my
    exact level_right valid fun z zs ze => conn y z my ⟨zs, Or.inr (Or.inr ze)⟩
  have Qe : ∀ (o o' : ℂ), OnMap M o → OnMap M o' → ∀ c c' : α → ℝ,
      Cands E (fun p => ω (f p)) n μ K (Q o o' c c') p ↔
        ∃ y, OnMap M y ∧ dist y x < r ∧ d M o y + c p < d M o' y + c' p := by
    intro o o' a a' c c'
    refine cands_iff valid (stable_type valid conn a a' (c p) (c' p) r) fun y my => ?_
    change (dist y x < r ∧ level M same o y + c p < level M same o' y + c' p) ↔ _
    rw [De o y a my, De o' y a' my]
  have Be : B p = best M ⟨o₁, o₂, c₁ p, c₂ p⟩ := by
    change min (level M (rightFace n) o₁ 0 + c₁ p) (level M (rightFace n) o₂ 0 + c₂ p) = _
    rw [Te o₁ m1, Te o₂ m2]
    rfl
  have Re : Cands E (fun p => ω (f p)) n μ K R p ↔
      ∃ y, OnMap M y ∧ dist y x < r ∧ pot M ⟨o₁, o₂, c₁ p, c₂ p⟩ y + toRight M y
        < best M ⟨o₁, o₂, c₁ p, c₂ p⟩ + g := by
    refine cands_iff valid (stable_low (S := ⟨o₁, o₂, c₁ p, c₂ p⟩) valid conn m1 m2 x r g)
      fun y my => ?_
    change (dist y x < r ∧ min (level M same o₁ y + c₁ p) (level M same o₂ y + c₂ p)
      + level M (rightFace n) y 0 < B p + g) ↔ _
    rw [De o₁ y m1 my, De o₂ y m2 my, Te y my, Be]
    rfl
  constructor
  · rw [mem_inter_iff, mem_inter_iff, mem_setOf_eq, mem_setOf_eq, mem_setOf_eq,
      Qe o₁ o₂ m1 m2, Qe o₂ o₁ m2 m1, Re]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.one, h.two⟩, h.low⟩⟩
  · have e : dd p = d M o₁ o₂ := De o₁ o₂ m1 m2
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, e]
    rfl

end Cut
end ProximityRoutesKPZ

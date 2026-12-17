import GroupApproximation.HopfDegreeOne.Basic
import GroupApproximation.HopfDegreeOne.Retract

/-!
# The self-map of the double

Let `D` be a compact domain in `ℝ^ι` and `r, s` self-maps of it with `r ∘ s` homotopic to the
identity.  Let `Q` be the product of `D` with a cube of dimension `|ι| + |κ|`.  Then the double of
`Q` has a self-map `f` that takes a part of the open top homeomorphically onto the open top, lets
nothing else land there, and does on the bottom what `r` does (`exists_selfMap_restrictsTo`).

* `exists_doubleMap`: such an `f` exists if a homeomorphism `J` of the whole space puts the domain
  into its own interior and has a left inverse `R` up to homotopy.
* `exists_shear`: the homeomorphism `J (x, t) = (S x + a t, b x)`, where `S` extends `s`.

The idea of the double and the formulas are due to big-map and nil-lead, two AI agents.
-/

noncomputable section

namespace GroupApproximation.HopfDegreeOne

open Topology ContinuousMap Set
open scoped unitInterval

namespace Domain

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Pushing down along the field of directions -/

/-- The slightly larger domain `{H ≤ c}`. -/
def thick (D : Domain ι) : Set (ι → ℝ) := {x | D.H x ≤ D.c}

theorem H_sub_dir (D : Domain ι) {x : ι → ℝ} {s : ℝ} (hx : |D.H x| ≤ D.c)
    (hs : |D.H x - s| ≤ D.c) : D.H (x - s • D.dir x) = D.H x - s := by
  have h := D.H_add_dir x (-s) hx (by rwa [← sub_eq_add_neg])
  rwa [neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- Move `x` down along the directions, `s` times the way to the level `l`. -/
def push (D : Domain ι) (l s : ℝ) (x : ι → ℝ) : ι → ℝ :=
  x - (s * max (D.H x - l) 0) • D.dir x

theorem continuous_push (D : Domain ι) (l : ℝ) :
    Continuous fun p : ℝ × (ι → ℝ) ↦ D.push l p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × (ι → ℝ) ↦ D.H p.2 := D.H.continuous.comp continuous_snd
  have h2 : Continuous fun p : ℝ × (ι → ℝ) ↦ D.dir p.2 := D.dir.continuous.comp continuous_snd
  exact continuous_snd.sub
    ((continuous_fst.mul ((h1.sub continuous_const).max continuous_const)).smul h2)

theorem push_zero (D : Domain ι) (l : ℝ) (x : ι → ℝ) : D.push l 0 x = x := by
  simp [push]

theorem push_of_le (D : Domain ι) {l : ℝ} (s : ℝ) {x : ι → ℝ} (h : D.H x ≤ l) :
    D.push l s x = x := by
  simp [push, max_eq_right (sub_nonpos.mpr h)]

theorem H_of_push (D : Domain ι) {l s : ℝ} {x : ι → ℝ} (hl : -D.c ≤ l) (hx : D.H x ≤ D.c)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : D.H (D.push l s x) = D.H x - s * max (D.H x - l) 0 := by
  rcases le_or_gt (D.H x) l with h | h
  · rw [D.push_of_le s h, max_eq_right (sub_nonpos.mpr h), mul_zero, sub_zero]
  · have h0 : 0 ≤ D.H x - l := (sub_pos.mpr h).le
    have h1 : s * (D.H x - l) ≤ D.H x - l := mul_le_of_le_one_left h0 hs1
    have h2 : 0 ≤ s * (D.H x - l) := mul_nonneg hs h0
    unfold push
    rw [max_eq_left h0]
    exact D.H_sub_dir (abs_le.mpr ⟨by linarith, hx⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem H_of_push_le (D : Domain ι) {l s : ℝ} {x : ι → ℝ} (hl : -D.c ≤ l) (hx : D.H x ≤ D.c)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : D.H (D.push l s x) ≤ D.H x := by
  rw [D.H_of_push hl hx hs hs1]
  linarith [mul_nonneg hs (le_max_right (D.H x - l) 0)]

theorem push_one_mem (D : Domain ι) {l : ℝ} {x : ι → ℝ} (hl : -D.c ≤ l) (hx : D.H x ≤ D.c) :
    D.H (D.push l 1 x) ≤ l := by
  rw [D.H_of_push hl hx zero_le_one le_rfl, one_mul]
  linarith [le_max_left (D.H x - l) 0]

theorem neg_c_le_zero (D : Domain ι) : -D.c ≤ 0 := neg_nonpos.mpr D.c_pos.le

theorem H_le_zero (D : Domain ι) (x : D.carrier) : D.H x ≤ 0 := x.2

theorem H_le_c (D : Domain ι) (x : D.carrier) : D.H x ≤ D.c := (D.H_le_zero x).trans D.c_pos.le

theorem H_thick_le (D : Domain ι) (x : D.thick) : D.H x ≤ D.c := x.2

/-- The inclusion of the domain in the larger one. -/
def toThick (D : Domain ι) : C(D.carrier, D.thick) where
  toFun x := ⟨x, D.H_le_c x⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The retraction of the larger domain onto the domain. -/
def toCarrier (D : Domain ι) : C(D.thick, D.carrier) where
  toFun x := ⟨D.push 0 1 x, D.push_one_mem D.neg_c_le_zero (D.H_thick_le x)⟩
  continuous_toFun := ((D.continuous_push 0).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem toThick_comp_toCarrier (D : Domain ι) :
    (D.toThick.comp D.toCarrier).Homotopic (.id D.thick) := by
  refine Homotopic.symm ⟨⟨⟨fun p ↦ ⟨D.push 0 (p.1 : ℝ) p.2, ?_⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (D.H_of_push_le D.neg_c_le_zero (D.H_thick_le p.2) p.1.2.1 p.1.2.2).trans
      (D.H_thick_le p.2)
  · exact ((D.continuous_push 0).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact Subtype.ext (D.push_zero 0 x)
  · rfl

/-- Shrinking the domain into `{H ≤ -c}`. -/
def shrink (D : Domain ι) : C(D.carrier, D.carrier) where
  toFun x := ⟨D.push (-D.c) 1 x,
    (D.push_one_mem le_rfl (D.H_le_c x)).trans D.neg_c_le_zero⟩
  continuous_toFun := ((D.continuous_push _).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem H_shrink_neg (D : Domain ι) (x : D.carrier) : D.H (D.shrink x) < 0 :=
  (D.push_one_mem le_rfl (D.H_le_c x)).trans_lt (neg_lt_zero.mpr D.c_pos)

theorem shrink_homotopic (D : Domain ι) : D.shrink.Homotopic (.id D.carrier) := by
  refine Homotopic.symm
    ⟨⟨⟨fun p ↦ ⟨D.push (-D.c) (p.1 : ℝ) p.2, ?_⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (D.H_of_push_le le_rfl (D.H_le_c p.2) p.1.2.1 p.1.2.2).trans
      (D.H_le_zero p.2)
  · exact ((D.continuous_push _).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact Subtype.ext (D.push_zero _ x)
  · rfl

/-! ## Points of the double -/

theorem mem_double_of (D : Domain ι) {z : ι → ℝ} {y : ℝ} (hz : D.H z ≤ 0) (hy : |y| ≤ 1)
    (h : D.H z = 0 ∨ |y| = 1) : ((z, y) : (ι → ℝ) × ℝ) ∈ D.double := by
  change max (D.H z) (|y| - 1) = 0
  rcases h with h | h
  · rw [h, max_eq_left (by linarith)]
  · rw [h, sub_self, max_eq_right hz]

theorem abs_snd_of_neg (D : Domain ι) (p : D.double) (h : D.H p.1.1 < 0) : |p.1.2| = 1 := by
  have hp : max (D.H p.1.1) (|p.1.2| - 1) = 0 := p.2
  rcases max_choice (D.H p.1.1) (|p.1.2| - 1) with h' | h'
  · rw [h'] at hp
    exact absurd hp h.ne
  · rw [h'] at hp
    linarith

/-! ## From an embedding with a left inverse to a self-map of the double -/

/-- A map of the whole space that takes `{H ≤ c}` into the interior of the domain. -/
def mapThick (P : Domain ι) (J : C(ι → ℝ, ι → ℝ)) (hJ : ∀ z, P.H z ≤ P.c → P.H (J z) < 0) :
    C(P.thick, P.carrier) where
  toFun z := ⟨J z, (hJ z z.2).le⟩
  continuous_toFun := (J.continuous.comp continuous_subtype_val).subtype_mk _

/-- Let the homeomorphism `J` put the domain into its own interior, and let `R` be a left inverse
of it up to homotopy.  Then the double has a self-map that is the inverse of `J` over the open top
and `R` on the bottom. -/
theorem exists_doubleMap (P : Domain ι) (J : (ι → ℝ) ≃ₜ (ι → ℝ))
    (hJ : ∀ z, P.H z ≤ P.c → P.H (J z) < 0) (R : C(P.carrier, P.carrier))
    (hRJ : (R.comp ((P.mapThick J hJ).comp P.toThick)).Homotopic (.id P.carrier)) :
    ∃ f : C(P.double, P.double), f.comp P.bottom = P.bottom.comp R ∧ P.CoversTopOnce f := by
  have hc := P.c_pos
  -- the homotopy from the retraction to `R ∘ J` on the larger domain
  have hF : P.toCarrier.Homotopic (R.comp (P.mapThick J hJ)) := by
    have h1 : P.toCarrier.Homotopic
        ((R.comp ((P.mapThick J hJ).comp P.toThick)).comp P.toCarrier) :=
      hRJ.symm.comp (.refl P.toCarrier)
    have h2 : ((R.comp (P.mapThick J hJ)).comp (P.toThick.comp P.toCarrier)).Homotopic
        ((R.comp (P.mapThick J hJ)).comp (.id P.thick)) :=
      (Homotopic.refl (R.comp (P.mapThick J hJ))).comp P.toThick_comp_toCarrier
    exact h1.trans h2
  obtain ⟨F⟩ := hF
  -- the time of the homotopy and the height, as functions of `H`
  let v : P.thick → I := fun z ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * P.H z / P.c - 1)
  let h : P.thick → ℝ := fun z ↦ max (-1) (min 1 (1 - 4 * P.H z / P.c))
  have hHc : Continuous fun z : P.thick ↦ P.H z := P.H.continuous.comp continuous_subtype_val
  have hvc : Continuous v :=
    continuous_projIcc.comp (((continuous_const.mul hHc).div_const _).sub continuous_const)
  have hhc : Continuous h := continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_const.mul hHc).div_const _)))
  have hv0 : ∀ z : P.thick, P.H z ≤ P.c / 2 → v z = 0 := by
    intro z hz
    refine projIcc_of_le_left zero_le_one ?_
    rw [sub_nonpos, div_le_one hc]
    linarith
  have hv1 : ∀ z : P.thick, P.H z = P.c → v z = 1 := by
    intro z hz
    refine projIcc_of_right_le zero_le_one ?_
    rw [hz, mul_div_assoc, div_self hc.ne']
    norm_num
  have hh1 : ∀ z : P.thick, P.H z ≤ 0 → h z = 1 := by
    intro z hz
    have h4 : 4 * P.H z / P.c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    change max (-1) (min 1 (1 - 4 * P.H z / P.c)) = 1
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hh2 : ∀ z : P.thick, P.c / 2 ≤ P.H z → h z = -1 := by
    intro z hz
    have h4 : 2 ≤ 4 * P.H z / P.c := by
      rw [le_div_iff₀ hc]
      linarith
    change max (-1) (min 1 (1 - 4 * P.H z / P.c)) = -1
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hh3 : ∀ z : P.thick, |h z| ≤ 1 := fun z ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hh4 : ∀ z : P.thick, h z = 1 → P.H z ≤ 0 := by
    intro z hz
    by_contra hlt
    have h4 : 0 < 4 * P.H z / P.c := div_pos (by linarith [not_le.mp hlt]) hc
    have h5 : h z < 1 := max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
    exact h5.ne hz
  have hF0 : ∀ z : P.thick, P.H z ≤ P.c / 2 → F (v z, z) = P.toCarrier z := by
    intro z hz
    rw [hv0 z hz]
    exact F.apply_zero z
  -- the map on the larger domain
  have hGmem : ∀ z : P.thick, (((F (v z, z) : P.carrier) : ι → ℝ), h z) ∈ P.double := by
    intro z
    refine P.mem_double_of (F (v z, z)).2 (hh3 z) ?_
    rcases le_total (P.H z) (P.c / 2) with hz | hz
    · rcases le_total (P.H z) 0 with hz0 | hz0
      · exact Or.inr (by rw [hh1 z hz0, abs_one])
      · left
        rw [hF0 z hz]
        change P.H (P.push 0 1 z) = 0
        rw [P.H_of_push P.neg_c_le_zero (P.H_thick_le z) zero_le_one le_rfl, sub_zero,
          max_eq_left hz0, one_mul, sub_self]
    · exact Or.inr (by rw [hh2 z hz, abs_neg, abs_one])
  have hFc : Continuous fun z : P.thick ↦ ((F (v z, z) : P.carrier) : ι → ℝ) :=
    continuous_subtype_val.comp ((map_continuous F).comp (hvc.prodMk continuous_id))
  let G : C(P.thick, P.double) :=
    { toFun := fun z ↦ ⟨(((F (v z, z) : P.carrier) : ι → ℝ), h z), hGmem z⟩
      continuous_toFun := Continuous.subtype_mk (hFc.prodMk hhc) hGmem }
  have hG1 : ∀ z : P.thick, P.H z ≤ 0 → ((G z : P.double) : (ι → ℝ) × ℝ) = (z.1, 1) := by
    intro z hz
    refine Prod.ext ?_ (hh1 z hz)
    change ((F (v z, z) : P.carrier) : ι → ℝ) = z
    rw [hF0 z (hz.trans (by linarith))]
    change P.push 0 1 z = z
    exact P.push_of_le 1 hz
  -- which points lie in the image of the larger domain, on the top
  let θ : P.double → ℝ := fun p ↦ max (P.H (J.symm p.1.1)) (P.c * (1 - p.1.2))
  have hzc : Continuous fun p : P.double ↦ J.symm p.1.1 :=
    J.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hθc : Continuous θ := (P.H.continuous.comp hzc).max
    (continuous_const.mul (continuous_const.sub (continuous_snd.comp continuous_subtype_val)))
  have hθ1 : ∀ p : P.double, θ p ≤ P.c → P.H (J.symm p.1.1) ≤ P.c := fun p hp ↦
    le_trans (le_max_left (P.H (J.symm p.1.1)) (P.c * (1 - p.1.2))) hp
  have hθ2 : ∀ p : P.double, θ p ≤ P.c → P.c * (1 - p.1.2) ≤ P.c := fun p hp ↦
    le_trans (le_max_right (P.H (J.symm p.1.1)) (P.c * (1 - p.1.2))) hp
  have hθ : ∀ p : P.double, θ p ≤ P.c → P.H p.1.1 < 0 ∧ p.1.2 = 1 := by
    intro p hp
    have h1 : P.H p.1.1 < 0 := by
      have := hJ (J.symm p.1.1) (hθ1 p hp)
      rwa [J.apply_symm_apply] at this
    refine ⟨h1, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq (P.abs_snd_of_neg p h1) with h2 | h2
    · exact h2
    · have h3 : P.c * (1 - p.1.2) ≤ P.c := hθ2 p hp
      rw [h2] at h3
      linarith
  classical
  let f₁ : P.double → P.double := fun p ↦
    if hp : P.H (J.symm p.1.1) ≤ P.c then G ⟨J.symm p.1.1, hp⟩ else p
  let f₂ : P.double → P.double := fun p ↦ P.bottom (R (P.fold p))
  have hf₁ : ContinuousOn f₁ {p | θ p ≤ P.c} := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : {p | θ p ≤ P.c}.restrict f₁ =
        fun q : ({p | θ p ≤ P.c} : Set P.double) ↦ G ⟨J.symm q.1.1.1, hθ1 q.1 q.2⟩ := by
      funext q
      exact dif_pos (hθ1 q.1 q.2)
    have h2 : Continuous fun q : ({p | θ p ≤ P.c} : Set P.double) ↦
        (⟨J.symm q.1.1.1, hθ1 q.1 q.2⟩ : P.thick) :=
      Continuous.subtype_mk (hzc.comp continuous_subtype_val) fun q ↦ hθ1 q.1 q.2
    rw [h1]
    exact G.continuous.comp h2
  have hf₂ : Continuous f₂ :=
    P.bottom.continuous.comp (R.continuous.comp P.fold.continuous)
  have hglue : ∀ p, θ p = P.c → f₁ p = f₂ p := by
    intro p hp
    obtain ⟨-, h2⟩ := hθ p hp.le
    have h3 : P.H (J.symm p.1.1) ≤ P.c := hθ1 p hp.le
    have h4 : P.H (J.symm p.1.1) = P.c := by
      have h5 : max (P.H (J.symm p.1.1)) (P.c * (1 - p.1.2)) = P.c := hp
      rw [h2, sub_self, mul_zero] at h5
      rcases max_choice (P.H (J.symm p.1.1)) 0 with h6 | h6
      · exact h6.symm.trans h5
      · exact absurd (h6.symm.trans h5) hc.ne
    have h5 : f₁ p = G ⟨J.symm p.1.1, h3⟩ := dif_pos h3
    rw [h5]
    refine Subtype.ext (Prod.ext ?_ (hh2 ⟨J.symm p.1.1, h3⟩ (by
      change P.c / 2 ≤ P.H (J.symm p.1.1)
      linarith)))
    change ((F (v ⟨J.symm p.1.1, h3⟩, ⟨J.symm p.1.1, h3⟩) : P.carrier) : ι → ℝ) = R (P.fold p)
    rw [hv1 ⟨J.symm p.1.1, h3⟩ h4, F.apply_one]
    have h6 : P.mapThick J hJ ⟨J.symm p.1.1, h3⟩ = P.fold p :=
      Subtype.ext (J.apply_symm_apply p.1.1)
    exact congrArg (fun w : P.carrier ↦ ((R w : P.carrier) : ι → ℝ)) h6
  let f : C(P.double, P.double) :=
    ⟨fun p ↦ if θ p ≤ P.c then f₁ p else f₂ p,
      continuous_if_le hθc continuous_const hf₁ hf₂.continuousOn hglue⟩
  have hfneg : ∀ p, ¬ θ p ≤ P.c → f p = f₂ p := fun p hp ↦ if_neg hp
  have hfpos : ∀ p (hp : θ p ≤ P.c),
      f p = G ⟨J.symm p.1.1, hθ1 p hp⟩ := by
    intro p hp
    have h1 : f p = f₁ p := if_pos hp
    rw [h1]
    exact dif_pos (hθ1 p hp)
  -- what lands on the open top
  have htop : ∀ p, f p ∈ P.openTop → ∃ _ : θ p ≤ P.c, P.H (J.symm p.1.1) < 0 ∧
      ((f p : P.double) : (ι → ℝ) × ℝ) = (J.symm p.1.1, 1) := by
    intro p hp
    by_cases h1 : θ p ≤ P.c
    · refine ⟨h1, ?_⟩
      have h2 := hfpos p h1
      rw [h2] at hp
      have h3 : P.H (J.symm p.1.1) ≤ 0 := hh4 ⟨J.symm p.1.1, hθ1 p h1⟩ hp.2
      have h4 := hG1 ⟨J.symm p.1.1, hθ1 p h1⟩ h3
      refine ⟨?_, by rw [h2]; exact h4⟩
      have h5 : P.H ((G ⟨J.symm p.1.1, hθ1 p h1⟩ : P.double) : (ι → ℝ) × ℝ).1 < 0 := hp.1
      rw [h4] at h5
      exact h5
    · exfalso
      rw [hfneg p h1] at hp
      have h2 : (-1 : ℝ) = 1 := hp.2
      norm_num at h2
  refine ⟨f, ?_, ?_, ?_⟩
  · ext1 z
    refine hfneg (P.bottom z) fun h1 ↦ ?_
    have h2 : (-1 : ℝ) = 1 := (hθ _ h1).2
    norm_num at h2
  · intro p hp
    obtain ⟨h1, -⟩ := htop p hp
    exact hθ p h1
  · refine ⟨⟨fun w ↦ ⟨(J w.1.1.1, 1), ?_⟩, ?_⟩, ?_, ?_⟩
    · exact P.mem_double_of (hJ _ (w.2.1.le.trans hc.le)).le (by rw [abs_one]) (Or.inr abs_one)
    · exact ((J.continuous.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          continuous_const).subtype_mk _
    · intro w
      have h1 : J.symm (J w.1.1.1) = w.1.1.1 := J.symm_apply_apply _
      have hw : ((J w.1.1.1, 1) : (ι → ℝ) × ℝ) ∈ P.double :=
        P.mem_double_of (hJ _ (w.2.1.le.trans hc.le)).le (by rw [abs_one]) (Or.inr abs_one)
      have h2 : θ ⟨(J w.1.1.1, 1), hw⟩ ≤ P.c := by
        change max (P.H (J.symm (J w.1.1.1))) (P.c * (1 - 1)) ≤ P.c
        rw [h1, sub_self, mul_zero]
        exact max_le (w.2.1.le.trans hc.le) hc.le
      refine (hfpos _ h2).trans (Subtype.ext ?_)
      refine (hG1 _ ?_).trans ?_
      · change P.H (J.symm (J w.1.1.1)) ≤ 0
        rw [h1]
        exact w.2.1.le
      · exact Prod.ext h1 w.2.2.symm
    · intro q hq
      obtain ⟨h1, -, h2⟩ := htop q hq
      refine Subtype.ext (Prod.ext ?_ (hθ q h1).2.symm)
      change J (f q).1.1 = q.1.1
      rw [h2]
      exact J.apply_symm_apply _

/-! ## The product with a cube, and the shear -/

namespace IsCube

variable {D : Domain ι} {Q : Domain (ι ⊕ κ)}

/-- The projection of the product onto the domain. -/
def proj (h : D.IsCube Q) : C(Q.carrier, D.carrier) where
  toFun z := ⟨fun i ↦ z.1 (.inl i), ((h.le_iff z.1 0 le_rfl).mp z.2).1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (Sum.inl i)).comp continuous_subtype_val

/-- The domain as the middle of the product. -/
def zero (h : D.IsCube Q) : C(D.carrier, Q.carrier) where
  toFun x := ⟨Sum.elim x.1 fun _ ↦ 0, (h.le_iff _ 0 le_rfl).mpr ⟨x.2, fun j ↦ by simp⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (i | j)
    · exact (continuous_apply i).comp continuous_subtype_val
    · exact (continuous_const : Continuous fun _ : D.carrier ↦ (0 : ℝ))

theorem proj_comp_zero (h : D.IsCube Q) : h.proj.comp h.zero = .id D.carrier :=
  ContinuousMap.ext fun _ ↦ rfl

theorem zero_comp_proj (h : D.IsCube Q) : (h.zero.comp h.proj).Homotopic (.id Q.carrier) := by
  refine ⟨⟨⟨fun p ↦ ⟨Sum.elim (fun i ↦ p.2.1 (.inl i)) fun j ↦ (p.1 : ℝ) * p.2.1 (.inr j), ?_⟩,
    ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (h.le_iff p.2.1 0 le_rfl).mp p.2.2
    refine (h.le_iff _ 0 le_rfl).mpr ⟨h1, fun j ↦ ?_⟩
    change |(p.1 : ℝ) * p.2.1 (.inr j)| - 1 ≤ 0
    rw [abs_mul, abs_of_nonneg p.1.2.1]
    have h3 := mul_le_of_le_one_left (abs_nonneg (p.2.1 (.inr j))) p.1.2.2
    linarith [h2 j]
  · refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (i | j)
    · exact (continuous_apply (Sum.inl i)).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_apply (Sum.inr j)).comp (continuous_subtype_val.comp continuous_snd))
  · refine Subtype.ext (funext ?_)
    rintro (i | j)
    · rfl
    · change (0 : ℝ) * z.1 (Sum.inr j) = 0
      exact zero_mul _
  · refine Subtype.ext (funext ?_)
    rintro (i | j)
    · rfl
    · change (1 : ℝ) * z.1 (Sum.inr j) = z.1 (Sum.inr j)
      exact one_mul _

end IsCube

/-- The shear `(x, t, t') ↦ (S x + a t, b x, t' / 2)`, a homeomorphism of the whole space for every
continuous `S`. -/
def shear (S : C(ι → ℝ, ι → ℝ)) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ι ⊕ (ι ⊕ κ) → ℝ) ≃ₜ (ι ⊕ (ι ⊕ κ) → ℝ) where
  toFun z := Sum.elim (fun i ↦ S (fun k ↦ z (.inl k)) i + a * z (.inr (.inl i)))
    (Sum.elim (fun i ↦ b * z (.inl i)) fun j ↦ z (.inr (.inr j)) / 2)
  invFun w := Sum.elim (fun i ↦ w (.inr (.inl i)) / b)
    (Sum.elim (fun i ↦ (w (.inl i) - S (fun k ↦ w (.inr (.inl k)) / b) i) / a)
      fun j ↦ 2 * w (.inr (.inr j)))
  left_inv z := by
    have h1 : (fun k ↦ b * z (.inl k) / b) = fun k ↦ z (.inl k) := by
      funext k
      exact mul_div_cancel_left₀ _ hb
    funext m
    rcases m with i | i | j
    · change b * z (.inl i) / b = z (.inl i)
      exact mul_div_cancel_left₀ _ hb
    · change (S (fun k ↦ z (.inl k)) i + a * z (.inr (.inl i)) -
        S (fun k ↦ b * z (.inl k) / b) i) / a = z (.inr (.inl i))
      rw [h1, add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
    · change 2 * (z (.inr (.inr j)) / 2) = z (.inr (.inr j))
      ring
  right_inv w := by
    funext m
    rcases m with i | i | j
    · change S (fun k ↦ w (.inr (.inl k)) / b) i +
        a * ((w (.inl i) - S (fun k ↦ w (.inr (.inl k)) / b) i) / a) = w (.inl i)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha]
      ring
    · change b * (w (.inr (.inl i)) / b) = w (.inr (.inl i))
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb]
    · change 2 * w (.inr (.inr j)) / 2 = w (.inr (.inr j))
      ring
  continuous_toFun := by
    have hS : Continuous fun z : ι ⊕ (ι ⊕ κ) → ℝ ↦ S fun k ↦ z (.inl k) :=
      S.continuous.comp (continuous_pi fun k ↦ continuous_apply _)
    refine continuous_pi ?_
    rintro (i | i | j)
    · exact ((continuous_apply i).comp hS).add (continuous_const.mul (continuous_apply _))
    · exact continuous_const.mul (continuous_apply _)
    · exact (continuous_apply _).div_const _
  continuous_invFun := by
    have hS : Continuous fun w : ι ⊕ (ι ⊕ κ) → ℝ ↦ S fun k ↦ w (.inr (.inl k)) / b :=
      S.continuous.comp (continuous_pi fun k ↦ (continuous_apply _).div_const _)
    refine continuous_pi ?_
    rintro (i | i | j)
    · exact (continuous_apply _).div_const _
    · have h1 : Continuous fun w : ι ⊕ (ι ⊕ κ) → ℝ ↦ w (.inl i) := continuous_apply _
      have h2 : Continuous fun w : ι ⊕ (ι ⊕ κ) → ℝ ↦ (S fun k ↦ w (.inr (.inl k)) / b) i :=
        (continuous_apply i).comp hS
      exact (h1.sub h2).div_const a
    · exact continuous_const.mul (continuous_apply _)

/-- The double of the product of `D` with a large cube has a self-map that covers the open top once
and is `r` on `D`, as soon as `D` has self-maps `r, s` with `r ∘ s` homotopic to the identity. -/
theorem exists_selfMap_restrictsTo (D : Domain ι) (Q : Domain (ι ⊕ (ι ⊕ κ))) (hQ : D.IsCube Q)
    (r s : C(D.carrier, D.carrier)) (hrs : (r.comp s).Homotopic (.id D.carrier)) :
    ∃ f : C(Q.double, Q.double), RestrictsTo f r ∧ Q.CoversTopOnce f := by
  have hc := Q.c_pos
  have hthick : IsClosed D.thick := isClosed_le D.H.continuous continuous_const
  -- extend the section to the whole space, with values in the interior near the domain
  obtain ⟨S, hS⟩ := ContinuousMap.exists_restrict_eq hthick
    (⟨fun x ↦ ((D.shrink (s (D.toCarrier x)) : D.carrier) : ι → ℝ),
      continuous_subtype_val.comp (D.shrink.continuous.comp
        (s.continuous.comp D.toCarrier.continuous))⟩ : C(D.thick, ι → ℝ))
  have hS' : ∀ x (hx : x ∈ D.thick), S x = D.shrink (s (D.toCarrier ⟨x, hx⟩)) := fun x hx ↦
    DFunLike.congr_fun hS ⟨x, hx⟩
  -- the number `a`
  have hK : IsCompact (D.thick ×ˢ Metric.closedBall (0 : ι → ℝ) 2) :=
    D.isCompact_le.prod (isCompact_closedBall _ _)
  have hcont : Continuous fun p : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦ D.H (S p.2.1 + p.1 • p.2.2) :=
    D.H.continuous.comp ((S.continuous.comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))
  have hev : ∀ᶠ a : ℝ in 𝓝 0, ∀ p ∈ D.thick ×ˢ Metric.closedBall (0 : ι → ℝ) 2,
      D.H (S p.1 + a • p.2) < 0 := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun (a : ℝ) (p : (ι → ℝ) × (ι → ℝ)) ↦ D.H (S p.1 + a • p.2) < 0) fun p hp ↦ ?_
    refine (isOpen_lt hcont continuous_const).mem_nhds ?_
    change D.H (S p.1 + (0 : ℝ) • p.2) < 0
    rw [zero_smul, add_zero, hS' p.1 hp.1]
    exact D.H_shrink_neg _
  obtain ⟨a, ha, ha0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi (0 : ℝ))).exists
  have ha1 : ∀ x ∈ D.thick, ∀ t : ι → ℝ, (∀ i, |t i| ≤ 2) → D.H (S x + a • t) < 0 := by
    intro x hx t ht
    refine ha (x, t) ⟨hx, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦ (Real.norm_eq_abs _).trans_le (ht i)
  -- the number `b`
  obtain ⟨B, hB⟩ := D.isCompact_le.exists_bound_of_continuousOn (f := fun x ↦ x) continuousOn_id
  obtain ⟨b, hb0, hb1⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ D.thick, ∀ i, |b * x i| < 1 := by
    refine ⟨1 / (|B| + 1), by positivity, fun x hx i ↦ ?_⟩
    have h1 : |x i| ≤ |B| := ((norm_le_pi_norm x i).trans (hB x hx)).trans (le_abs_self B)
    have h2 : 0 < |B| + 1 := by positivity
    have h3 : 0 < 1 / (|B| + 1) := by positivity
    rw [abs_mul, abs_of_pos h3, one_div, inv_mul_lt_iff₀ h2, mul_one]
    linarith
  let J : (ι ⊕ (ι ⊕ κ) → ℝ) ≃ₜ (ι ⊕ (ι ⊕ κ) → ℝ) := shear S a b (mem_Ioi.mp ha0).ne' hb0.ne'
  -- the coordinates of a point of the larger product
  have hcoord : ∀ z, Q.H z ≤ Q.c → (fun i ↦ z (.inl i)) ∈ D.thick ∧ ∀ j, |z (.inr j)| < 2 := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hQ.le_iff z Q.c hc.le).mp hz
    exact ⟨h1.trans hQ.c_le, fun j ↦ by linarith [h2 j, Q.c_lt_one]⟩
  have hJ : ∀ z, Q.H z ≤ Q.c → Q.H (J z) < 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hcoord z hz
    refine (hQ.lt_iff _).mpr ⟨ha1 _ h1 (fun i ↦ z (.inr (.inl i))) fun i ↦ (h2 _).le, ?_⟩
    rintro (i | j)
    · change |b * z (.inl i)| - 1 < 0
      linarith [hb1 _ h1 i]
    · change |z (.inr (.inr j)) / 2| - 1 < 0
      rw [abs_div, abs_two]
      linarith [h2 (.inr j)]
  let R : C(Q.carrier, Q.carrier) := hQ.zero.comp (r.comp hQ.proj)
  -- the first entry of `J`, moved to `S` and then to the identity
  let A : C(Q.carrier, D.carrier) := hQ.proj.comp ((Q.mapThick J hJ).comp Q.toThick)
  have hA1 : A.Homotopic (D.shrink.comp (s.comp hQ.proj)) := by
    have hmem : ∀ z : Q.carrier, Q.H z.1 ≤ Q.c := Q.H_le_c
    refine Homotopic.symm ⟨⟨⟨fun p ↦ ⟨S (fun i ↦ p.2.1 (.inl i)) +
      a • ((p.1 : ℝ) • fun i ↦ p.2.1 (.inr (.inl i))), ?_⟩, ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hcoord p.2.1 (hmem p.2)
      refine (ha1 _ h1 _ fun i ↦ ?_).le
      change |(p.1 : ℝ) * p.2.1 (.inr (.inl i))| ≤ 2
      rw [abs_mul, abs_of_nonneg p.1.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans (h2 _).le
    · refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun p : I × Q.carrier ↦ fun i ↦ p.2.1 (.inl i) :=
        continuous_pi fun i ↦
          (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      have h2 : Continuous fun p : I × Q.carrier ↦ fun i ↦ p.2.1 (.inr (.inl i)) :=
        continuous_pi fun i ↦
          (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      exact (S.continuous.comp h1).add
        (((continuous_subtype_val.comp continuous_fst).smul h2).const_smul a)
    · refine Subtype.ext ?_
      change S (fun i ↦ z.1 (.inl i)) + a • ((0 : ℝ) • fun i ↦ z.1 (.inr (.inl i))) =
        D.shrink (s (hQ.proj z))
      rw [zero_smul, smul_zero, add_zero, hS' _ (hcoord z.1 (hmem z)).1]
      have h3 : D.toCarrier ⟨fun i ↦ z.1 (.inl i), (hcoord z.1 (hmem z)).1⟩ = hQ.proj z :=
        Subtype.ext (D.push_of_le 1 (hQ.proj z).2)
      rw [h3]
    · refine Subtype.ext (funext fun i ↦ ?_)
      change S (fun i ↦ z.1 (.inl i)) i + a * ((1 : ℝ) * z.1 (.inr (.inl i))) =
        S (fun i ↦ z.1 (.inl i)) i + a * z.1 (.inr (.inl i))
      rw [one_mul]
  have hA2 : A.Homotopic (s.comp hQ.proj) :=
    hA1.trans (D.shrink_homotopic.comp (.refl (s.comp hQ.proj)))
  have hRJ : (R.comp ((Q.mapThick J hJ).comp Q.toThick)).Homotopic (.id Q.carrier) := by
    have h1 : (hQ.zero.comp (r.comp A)).Homotopic
        (hQ.zero.comp (r.comp (s.comp hQ.proj))) :=
      (Homotopic.refl hQ.zero).comp ((Homotopic.refl r).comp hA2)
    have h2 : (hQ.zero.comp ((r.comp s).comp hQ.proj)).Homotopic
        (hQ.zero.comp ((ContinuousMap.id D.carrier).comp hQ.proj)) :=
      (Homotopic.refl hQ.zero).comp (hrs.comp (.refl hQ.proj))
    exact (h1.trans h2).trans hQ.zero_comp_proj
  obtain ⟨f, hf1, hf2⟩ := Q.exists_doubleMap J hJ R hRJ
  -- on the bottom half `f` is `r`, and folding takes the bottom half back to the domain
  have h0 : (hQ.proj.comp Q.fold).comp (Q.bottom.comp hQ.zero) = .id D.carrier :=
    ContinuousMap.ext fun _ ↦ rfl
  have h1 : f.comp (Q.bottom.comp hQ.zero) = (Q.bottom.comp hQ.zero).comp r :=
    congrArg (fun F : C(Q.carrier, Q.double) ↦ F.comp hQ.zero) hf1
  refine ⟨f, ⟨Q.bottom.comp hQ.zero, hQ.proj.comp Q.fold, ?_, ?_⟩, hf2⟩
  · exact Eq.subst (motive := fun F : C(D.carrier, D.carrier) ↦ F.Homotopic (.id D.carrier))
      h0.symm (Homotopic.refl _)
  · exact Eq.subst (motive := fun F ↦ (f.comp (Q.bottom.comp hQ.zero)).Homotopic F) h1
      (Homotopic.refl _)

/-- The same with the loss of a loop: if `r` kills a loop, so does the self-map of the double. -/
theorem exists_selfMap (D : Domain ι) (Q : Domain (ι ⊕ (ι ⊕ κ))) (hQ : D.IsCube Q)
    (r s : C(D.carrier, D.carrier)) (hrs : (r.comp s).Homotopic (.id D.carrier))
    (hr : KillsLoop r) :
    ∃ f : C(Q.double, Q.double), KillsLoop f ∧ Q.CoversTopOnce f := by
  obtain ⟨f, hf, htop⟩ := D.exists_selfMap_restrictsTo Q hQ r s hrs
  exact ⟨f, hf.killsLoop hr, htop⟩

end Domain

end GroupApproximation.HopfDegreeOne

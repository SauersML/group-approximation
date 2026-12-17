import GroupApproximation.Cobordism.Statement
import GroupApproximation.Cobordism.CheckDualizable

/-!
# Checks of the bordisms, and the case n = 1 with values in a commutative monoid

The main result `range_evalPoint_le` is the first half of the cobordism hypothesis in dimension 1 for targets that
are commutative monoids: the value of a symmetric monoidal functor `Bord 1 → A` at the framed point is fully
dualizable, that is, invertible.

The proof uses the geometry. The parabola `x = -v²` with cut points `-1` and `1` is a bordism from two points with
opposite framings to the empty manifold (`par`). Three families over the affine 1-simplex
* move the parabola away from the cut point `1` (`leave`),
* move its vertex to infinity, which leaves the two lines `v = 1` and `v = -1` (`bend`),
* move the line `v = -1` to the standard point (`slide`).

If the definition of `Bord` had no bent curves, or if framings, cut points or parts were treated wrongly, this
proof would break.
-/

set_option autoImplicit false

open CategoryTheory Opposite
open scoped ContDiff Topology

universe u

noncomputable section

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

/-! ## Framed curves given by a quadratic equation -/

/-- A family of framed curves `P v² + Q v + R x + S = 0` in the plane with coordinates `v` and `x`, framed by the
vector `(α, β v + γ)`. All coefficients are smooth functions of the parameter `s`. -/
structure Curve (m k l : ℕ) where
  P : (Fin (l + 1) → ℝ) → ℝ
  Q : (Fin (l + 1) → ℝ) → ℝ
  R : (Fin (l + 1) → ℝ) → ℝ
  S : (Fin (l + 1) → ℝ) → ℝ
  α : (Fin (l + 1) → ℝ) → ℝ
  β : (Fin (l + 1) → ℝ) → ℝ
  γ : (Fin (l + 1) → ℝ) → ℝ
  /-- the part to which a point belongs -/
  lab : ℝ → Fin m
  cut : Fin (k + 1) → (Fin (l + 1) → ℝ) → ℝ
  /-- a bound for `|v|` in terms of `x` and `s` -/
  bd : ℝ → (Fin (l + 1) → ℝ) → ℝ
  hP : ContDiff ℝ ∞ P
  hQ : ContDiff ℝ ∞ Q
  hR : ContDiff ℝ ∞ R
  hS : ContDiff ℝ ∞ S
  hα : ContDiff ℝ ∞ α
  hβ : ContDiff ℝ ∞ β
  hγ : ContDiff ℝ ∞ γ
  hcut : ∀ j, ContDiff ℝ ∞ (cut j)
  hbd : Continuous fun y : ℝ × (Fin (l + 1) → ℝ) => bd y.1 y.2
  cut_mono : ∀ s, Monotone fun j => cut j s
  tangent : ∀ s v x, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * x + S s = 0 →
    (2 * P s * v + Q s) * α s + R s * (β s * v + γ s) = 0
  regular : ∀ s v x, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * x + S s = 0 →
    2 * P s * v + Q s ≠ 0 ∨ R s ≠ 0
  nonzero : ∀ s v x, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * x + S s = 0 →
    α s ≠ 0 ∨ β s * v + γ s ≠ 0
  bounded : ∀ s v x, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * x + S s = 0 → |v| ≤ bd x s
  lab_const : ∀ s v x, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * x + S s = 0 →
    ∀ᶠ v' in 𝓝 v, lab v' = lab v
  transverse : ∀ s v j, ∑ i, s i = 1 → P s * (v * v) + Q s * v + R s * cut j s + S s = 0 →
    β s * v + γ s ≠ 0

lemma continuous_loc (N : ℕ) {n l : ℕ} : Continuous (loc (n := n) (l := l) N) :=
  (continuous_pi fun r : Fin N => (continuous_apply r.val).comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

namespace Curve

variable {m k l : ℕ} (C : Curve m k l)

/-- The left side of the equation. -/
def eq (s : Fin (l + 1) → ℝ) (v x : ℝ) : ℝ := C.P s * (v * v) + C.Q s * v + C.R s * x + C.S s

/-- The point lies on the curve. -/
def On (p : Pt 1 l) : Prop :=
  (∀ r, 1 ≤ r → p.1 r = 0) ∧ C.eq p.2.2.1 (p.1 0) (p.2.1 0) = 0

open Classical in
/-- The curve with its parts. -/
def col (p : Pt 1 l) : Option (Fin m) := if C.On p then some (C.lab (p.1 0)) else none

open Classical in
/-- The framing. -/
def frame (p : Pt 1 l) : Fin 1 → (ℕ → ℝ) × (Fin 1 → ℝ) :=
  if C.On p then fun _ => (fun r => if r = 0 then C.α p.2.2.1 else 0,
    fun _ => C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1) else 0

lemma col_eq {p : Pt 1 l} (h : C.On p) : C.col p = some (C.lab (p.1 0)) := if_pos h

lemma col_eq_none {p : Pt 1 l} (h : ¬ C.On p) : C.col p = none := if_neg h

lemma frame_eq {p : Pt 1 l} (h : C.On p) :
    C.frame p = fun _ => (fun r => if r = 0 then C.α p.2.2.1 else 0,
      fun _ => C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1) := if_pos h

lemma col_ne_none_iff (p : Pt 1 l) : C.col p ≠ none ↔ C.On p := by
  constructor
  · intro h
    by_contra h'
    exact h (C.col_eq_none h')
  · intro h
    rw [C.col_eq h]
    exact Option.some_ne_none _

/-- The equation in the chart. -/
def locF (z : Loc 1 1 l) : Fin 1 → ℝ := fun _ => C.eq z.2.2 (z.1 0) (z.2.1 0)

/-- The framing in the chart. -/
def locG (z : Loc 1 1 l) : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  fun _ => (fun _ => C.α z.2.2, fun _ => C.β z.2.2 * z.1 0 + C.γ z.2.2)

lemma contDiff_s : ContDiff ℝ ∞ fun z : Loc 1 1 l => z.2.2 := contDiff_snd.comp contDiff_snd

lemma contDiff_v : ContDiff ℝ ∞ fun z : Loc 1 1 l => z.1 0 :=
  (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst

lemma contDiff_x : ContDiff ℝ ∞ fun z : Loc 1 1 l => z.2.1 0 :=
  (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)

lemma contDiff_locF : ContDiff ℝ ∞ C.locF :=
  contDiff_pi.2 fun _ => ((((C.hP.comp contDiff_s).mul (contDiff_v.mul contDiff_v)).add
    ((C.hQ.comp contDiff_s).mul contDiff_v)).add ((C.hR.comp contDiff_s).mul contDiff_x)).add
      (C.hS.comp contDiff_s)

lemma contDiff_locG : ContDiff ℝ ∞ C.locG :=
  contDiff_pi.2 fun _ => (contDiff_pi.2 fun _ => C.hα.comp contDiff_s).prodMk
    (contDiff_pi.2 fun _ => ((C.hβ.comp contDiff_s).mul contDiff_v).add (C.hγ.comp contDiff_s))

lemma vertDeriv_locF (z : Loc 1 1 l) (w : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    vertDeriv C.locF z w = fun _ =>
      (2 * C.P z.2.2 * z.1 0 + C.Q z.2.2) * w.1 0 + C.R z.2.2 * w.2 0 := by
  let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let p₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  have h₁ : HasFDerivAt (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.1 0) p₁ (z.1, z.2.1) :=
    p₁.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0) p₂ (z.1, z.2.1) :=
    p₂.hasFDerivAt
  have h := (((h₁.mul h₁).const_mul (C.P z.2.2)).add (h₁.const_mul (C.Q z.2.2))).add
    (h₂.const_mul (C.R z.2.2))
  have h' := h.add_const (C.S z.2.2)
  have e : vertDeriv C.locF z = _ := (hasFDerivAt_pi.2 fun _ : Fin 1 => h').fderiv
  rw [e]
  funext i
  change C.P z.2.2 * (z.1 0 * w.1 0 + z.1 0 * w.1 0) + C.Q z.2.2 * w.1 0 + C.R z.2.2 * w.2 0 = _
  ring

lemma smoothAt {p : Pt 1 l} (hp : C.On p) : SmoothAt C.col C.frame 1 p := by
  have hs : ∑ i, p.2.2.1 i = 1 := p.2.2.2
  refine ⟨fun r hr => ⟨hp.1 r hr, fun a => ?_⟩, C.locF, C.locG, C.contDiff_locF.contDiffAt,
    C.contDiff_locG.contDiffAt, ?_, fun y => ?_, ?_, fun a => ?_⟩
  · rw [C.frame_eq hp]
    exact if_neg (Nat.one_le_iff_ne_zero.1 hr)
  · have hc : Continuous fun q : Pt 1 l => q.1 0 := (continuous_apply 0).comp continuous_fst
    have hl : ∀ᶠ q : Pt 1 l in 𝓝 p, C.lab (q.1 0) = C.lab (p.1 0) :=
      (hc.tendsto p).eventually (C.lab_const _ _ _ hs hp.2)
    refine hl.mono fun q hq => ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, fun a => ?_⟩⟩
    · exact ⟨((C.col_ne_none_iff q).1 h).1, funext fun _ => ((C.col_ne_none_iff q).1 h).2⟩
    · exact (C.col_ne_none_iff q).2 ⟨h.1, congrFun h.2 0⟩
    · rw [C.col_eq ((C.col_ne_none_iff q).1 h), C.col_eq hp, hq]
    · rw [C.frame_eq ((C.col_ne_none_iff q).1 h)]
      refine Prod.ext (funext fun r => ?_) rfl
      obtain rfl : r = 0 := Subsingleton.elim _ _
      exact if_pos rfl
  · rcases C.regular _ _ _ hs hp.2 with h | h
    · refine ⟨(fun _ => y 0 * (2 * C.P p.2.2.1 * p.1 0 + C.Q p.2.2.1)⁻¹, fun _ => 0), ?_⟩
      rw [C.vertDeriv_locF]
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change (2 * C.P p.2.2.1 * p.1 0 + C.Q p.2.2.1) *
        (y 0 * (2 * C.P p.2.2.1 * p.1 0 + C.Q p.2.2.1)⁻¹) + C.R p.2.2.1 * 0 = y 0
      rw [mul_left_comm, mul_inv_cancel₀ h, mul_one, mul_zero, add_zero]
    · refine ⟨(fun _ => 0, fun _ => y 0 * (C.R p.2.2.1)⁻¹), ?_⟩
      rw [C.vertDeriv_locF]
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change (2 * C.P p.2.2.1 * p.1 0 + C.Q p.2.2.1) * 0 +
        C.R p.2.2.1 * (y 0 * (C.R p.2.2.1)⁻¹) = y 0
      rw [mul_left_comm, mul_inv_cancel₀ h, mul_one, mul_zero, zero_add]
  · rw [linearIndependent_unique_iff]
    intro h0
    have h1 : C.α p.2.2.1 = 0 := congrFun (congrArg Prod.fst h0) 0
    have h2 : C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1 = 0 := congrFun (congrArg Prod.snd h0) 0
    rcases C.nonzero _ _ _ hs hp.2 with h | h
    · exact h h1
    · exact h h2
  · rw [C.vertDeriv_locF]
    funext i
    exact C.tangent _ _ _ hs hp.2

/-- A family of framed curves as a bordism. -/
def toCell : Cell 1 m (fun _ => k) l where
  col := C.col
  frame := C.frame
  frame_off p h := if_neg fun h' => (C.col_ne_none_iff p).2 h' h
  cut _ j s := C.cut j s.1
  cut_mono _ s := C.cut_mono s.1
  cut_smooth _ j := ⟨C.cut j, C.hcut j, fun _ => rfl⟩
  proper K hK := by
    have hc : Continuous fun y : (Fin 1 → ℝ) × AffSimplex l => C.bd (y.1 0) y.2.1 :=
      C.hbd.comp (((continuous_apply 0).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    obtain ⟨ρ, hρ⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    have hbox : IsCompact ((Set.univ.pi fun _ : ℕ => Set.Icc (-ρ) ρ) ×ˢ K) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod hK
    refine hbox.of_isClosed_subset ?_ ?_
    · have e : {p : Pt 1 l | C.col p ≠ none ∧ p.2 ∈ K} =
          ((⋂ r, ⋂ _ : 1 ≤ r, {p : Pt 1 l | p.1 r = 0}) ∩ {p : Pt 1 l | C.locF (loc 1 p) = 0}) ∩
            Prod.snd ⁻¹' K := by
        ext p
        refine and_congr ((C.col_ne_none_iff p).trans (and_congr ?_ ?_)) Iff.rfl
        · simp only [Set.mem_iInter, Set.mem_setOf_eq]
        · exact ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩
      rw [e]
      refine ((isClosed_iInter fun r => isClosed_iInter fun _ => ?_).inter ?_).inter
        (hK.isClosed.preimage continuous_snd)
      · exact isClosed_eq ((continuous_apply r).comp continuous_fst) continuous_const
      · exact isClosed_eq (C.contDiff_locF.continuous.comp (continuous_loc 1)) continuous_const
    · rintro p ⟨hp, hpK⟩
      have hon : C.On p := (C.col_ne_none_iff p).1 hp
      have hb : |p.1 0| ≤ ρ :=
        (C.bounded _ _ _ p.2.2.2 hon.2).trans ((Real.le_norm_self _).trans (hρ p.2 hpK))
      have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hb
      refine ⟨fun r _ => ?_, hpK⟩
      by_cases hr : r = 0
      · subst hr
        exact abs_le.1 hb
      · have h0 : p.1 r = 0 := hon.1 r (Nat.one_le_iff_ne_zero.2 hr)
        change -ρ ≤ p.1 r ∧ p.1 r ≤ ρ
        rw [h0]
        exact ⟨neg_nonpos.2 hρ0, hρ0⟩
  smooth := ⟨1, fun p hp => C.smoothAt ((C.col_ne_none_iff p).1 hp)⟩
  transverse i j p hp hx y := by
    have hon : C.On p := (C.col_ne_none_iff p).1 hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hx' : p.2.1 0 = C.cut j p.2.2.1 := hx
    have h0 : C.P p.2.2.1 * (p.1 0 * p.1 0) + C.Q p.2.2.1 * p.1 0 + C.R p.2.2.1 * C.cut j p.2.2.1 +
        C.S p.2.2.1 = 0 := by
      rw [← hx']
      exact hon.2
    have hb := C.transverse _ _ _ p.2.2.2 h0
    refine ⟨fun _ => y 0 * (C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1)⁻¹, fun b _ => ?_⟩
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [Fin.sum_univ_one, C.frame_eq hon]
    change y 0 * (C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1)⁻¹ * (C.β p.2.2.1 * p.1 0 + C.γ p.2.2.1) = y 0
    rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]

end Curve

/-! ## Comparison of curves after reindexing -/

lemma option_ext {m : ℕ} {o o' : Option (Fin m)} (h : ∀ c, o = some c ↔ o' = some c) : o = o' := by
  rcases o with _ | c
  · rcases o' with _ | c'
    · rfl
    · exact (h c').2 rfl
  · exact ((h c).1 rfl).symm

lemma pullCol_eq_some_iff {m m' k l l' : ℕ} (C : Curve m k l) (φ : Fin m → Option (Fin m'))
    (θ : Fin (l' + 1) → Fin (l + 1)) (p : Pt 1 l') (c : Fin m') :
    pullCol φ θ C.col p = some c ↔ (∀ r, 1 ≤ r → p.1 r = 0) ∧
      C.eq (sumAlong θ p.2.2.1) (p.1 0) (p.2.1 0) = 0 ∧ φ (C.lab (p.1 0)) = some c := by
  by_cases h : C.On (movePt θ p)
  · have e : pullCol φ θ C.col p = φ (C.lab (p.1 0)) :=
      congrArg (fun o => Option.bind o φ) (C.col_eq h)
    rw [e]
    exact ⟨fun hc => ⟨h.1, h.2, hc⟩, fun hc => hc.2.2⟩
  · have e : pullCol φ θ C.col p = none := bind_of_none (C.col_eq_none h) φ
    rw [e]
    exact ⟨fun hc => absurd hc.symm (Option.some_ne_none c), fun hc => absurd ⟨hc.1, hc.2.1⟩ h⟩

/-- Two families of curves agree after reindexing if their equations, parts, framings and cut points do. -/
lemma pull_toCell_eq {m₁ m₂ m k₁ k₂ k l₁ l₂ l : ℕ} (C₁ : Curve m₁ k₁ l₁) (C₂ : Curve m₂ k₂ l₂)
    (φ₁ : Fin m₁ → Option (Fin m)) (φ₂ : Fin m₂ → Option (Fin m))
    (g₁ : Fin (k + 1) →o Fin (k₁ + 1)) (g₂ : Fin (k + 1) →o Fin (k₂ + 1))
    (θ₁ : Fin (l + 1) → Fin (l₁ + 1)) (θ₂ : Fin (l + 1) → Fin (l₂ + 1))
    (hcol : ∀ s : Fin (l + 1) → ℝ, ∑ i, s i = 1 → ∀ v x c,
      (C₁.eq (sumAlong θ₁ s) v x = 0 ∧ φ₁ (C₁.lab v) = some c) ↔
        (C₂.eq (sumAlong θ₂ s) v x = 0 ∧ φ₂ (C₂.lab v) = some c))
    (hframe : ∀ s : Fin (l + 1) → ℝ, ∑ i, s i = 1 → ∀ v x, C₁.eq (sumAlong θ₁ s) v x = 0 →
      φ₁ (C₁.lab v) ≠ none → C₁.α (sumAlong θ₁ s) = C₂.α (sumAlong θ₂ s) ∧
        C₁.β (sumAlong θ₁ s) * v + C₁.γ (sumAlong θ₁ s) =
          C₂.β (sumAlong θ₂ s) * v + C₂.γ (sumAlong θ₂ s))
    (hcut : ∀ s : Fin (l + 1) → ℝ, ∑ i, s i = 1 → ∀ j,
      C₁.cut (g₁ j) (sumAlong θ₁ s) = C₂.cut (g₂ j) (sumAlong θ₂ s)) :
    C₁.toCell.pull φ₁ (fun _ => g₁) θ₁ = C₂.toCell.pull φ₂ (fun _ => g₂) θ₂ := by
  have hc : ∀ p, pullCol φ₁ θ₁ C₁.col p = pullCol φ₂ θ₂ C₂.col p := fun p => option_ext fun c =>
    (pullCol_eq_some_iff C₁ φ₁ θ₁ p c).trans
      ((and_congr Iff.rfl (hcol p.2.2.1 p.2.2.2 (p.1 0) (p.2.1 0) c)).trans
        (pullCol_eq_some_iff C₂ φ₂ θ₂ p c).symm)
  refine Cell.ext (funext hc) (funext fun p => ?_)
    (funext fun _ => funext fun j => funext fun s => hcut s.1 s.2 j)
  change pullFrame φ₁ θ₁ C₁.col C₁.frame p = pullFrame φ₂ θ₂ C₂.col C₂.frame p
  by_cases h : pullCol φ₁ θ₁ C₁.col p = none
  · exact (if_pos h).trans (if_pos ((hc p).symm.trans h)).symm
  · have h' : ¬ pullCol φ₂ θ₂ C₂.col p = none := fun e => h ((hc p).trans e)
    have on₁ : C₁.On (movePt θ₁ p) := (C₁.col_ne_none_iff _).1 (ne_none_of_bind h)
    have on₂ : C₂.On (movePt θ₂ p) := (C₂.col_ne_none_iff _).1 (ne_none_of_bind h')
    have e : pullCol φ₁ θ₁ C₁.col p = φ₁ (C₁.lab (p.1 0)) :=
      congrArg (fun o => Option.bind o φ₁) (C₁.col_eq on₁)
    obtain ⟨ha, hb⟩ := hframe p.2.2.1 p.2.2.2 (p.1 0) (p.2.1 0) on₁.2 fun e' => h (e.trans e')
    have e₁ : pullFrame φ₁ θ₁ C₁.col C₁.frame p = C₁.frame (movePt θ₁ p) := if_neg h
    have e₂ : pullFrame φ₂ θ₂ C₂.col C₂.frame p = C₂.frame (movePt θ₂ p) := if_neg h'
    rw [e₁, e₂, C₁.frame_eq on₁, C₂.frame_eq on₂]
    exact funext fun _ => Prod.ext
      (funext fun r => congrArg (fun a : ℝ => if r = 0 then a else 0) ha) (funext fun _ => hb)

/-! ## The five curves -/

lemma abs_le_of_mul_self_le {v c : ℝ} (h : v * v ≤ c) : |v| ≤ 1 + c := by
  have h1 : |v| * |v| = v * v := abs_mul_abs_self v
  nlinarith [mul_self_nonneg (|v| - 1), mul_self_nonneg v]

lemma contDiff_time : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => s 1 := contDiff_apply ℝ ℝ (1 : Fin 2)

lemma contDiff_one_sub : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => 1 - s 1 :=
  contDiff_const.sub contDiff_time

lemma continuous_time : Continuous fun y : ℝ × (Fin 2 → ℝ) => y.2 1 :=
  (continuous_apply 1).comp continuous_snd

/-- The parabola `x = -v²` with cut points `-1` and `1`: two points at the lower end, none at the upper end. -/
def par : Curve 1 1 0 where
  P _ := 1
  Q _ := 0
  R _ := 1
  S _ := 0
  α _ := 1
  β _ := -2
  γ _ := 0
  lab _ := 0
  cut j _ := 2 * (j.val : ℝ) - 1
  bd x _ := 1 + |x|
  hP := contDiff_const
  hQ := contDiff_const
  hR := contDiff_const
  hS := contDiff_const
  hα := contDiff_const
  hβ := contDiff_const
  hγ := contDiff_const
  hcut _ := contDiff_const
  hbd := continuous_const.add (continuous_abs.comp continuous_fst)
  cut_mono _ i j h := by
    have h' : (i.val : ℝ) ≤ j.val := Nat.cast_le.2 (Fin.le_def.1 h)
    change 2 * (i.val : ℝ) - 1 ≤ 2 * (j.val : ℝ) - 1
    linarith
  tangent _ v _ _ _ := by
    change (2 * 1 * v + 0) * 1 + 1 * (-2 * v + 0) = 0
    ring
  regular _ _ _ _ _ := Or.inr one_ne_zero
  nonzero _ _ _ _ _ := Or.inl one_ne_zero
  bounded _ v x _ h := by
    have h' : 1 * (v * v) + 0 * v + 1 * x + 0 = 0 := h
    exact abs_le_of_mul_self_le (by linarith [neg_abs_le x])
  lab_const _ _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  transverse _ v j _ h h0 := by
    have h' : 1 * (v * v) + 0 * v + 1 * (2 * (j.val : ℝ) - 1) + 0 = 0 := h
    have h0' : -2 * v + 0 = 0 := h0
    have hv : v = 0 := by linarith
    rw [hv] at h'
    have h1 : 2 * (j.val : ℝ) = 1 := by linarith
    have h2 : 2 * j.val = 1 := by exact_mod_cast h1
    omega

lemma leave_aux {t v x : ℝ}
    (h : (1 - t) * (1 - t) * (v * v) + 0 * v + (1 - t) * (1 - t) * x + t * t = 0) :
    (1 - t) * (1 - t) ≠ 0 ∧ v * v + x ≤ 0 := by
  have h1 : (1 - t) * (1 - t) ≠ 0 := by
    intro h0
    have ht : t = 1 := by linarith [mul_self_eq_zero.1 h0]
    rw [ht] at h
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc
  have h2 : 0 < (1 - t) * (1 - t) := lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm h1)
  have h3 : 0 < (1 - t) * (1 - t) * (v * v + x) := mul_pos h2 (not_le.1 hc)
  rw [mul_add] at h3
  linarith [mul_self_nonneg t]

/-- The parabola moves down and disappears: `(1 - t)² (v² + x) + t² = 0`, cut at `1`. -/
def leave : Curve 1 0 1 where
  P s := (1 - s 1) * (1 - s 1)
  Q _ := 0
  R s := (1 - s 1) * (1 - s 1)
  S s := s 1 * s 1
  α _ := 1
  β _ := -2
  γ _ := 0
  lab _ := 0
  cut _ _ := 1
  bd x _ := 1 + |x|
  hP := contDiff_one_sub.mul contDiff_one_sub
  hQ := contDiff_const
  hR := contDiff_one_sub.mul contDiff_one_sub
  hS := contDiff_time.mul contDiff_time
  hα := contDiff_const
  hβ := contDiff_const
  hγ := contDiff_const
  hcut _ := contDiff_const
  hbd := continuous_const.add (continuous_abs.comp continuous_fst)
  cut_mono _ := monotone_const
  tangent s v _ _ _ := by
    change (2 * ((1 - s 1) * (1 - s 1)) * v + 0) * 1 + (1 - s 1) * (1 - s 1) * (-2 * v + 0) = 0
    ring
  regular _ _ _ _ h := Or.inr (leave_aux h).1
  nonzero _ _ _ _ _ := Or.inl one_ne_zero
  bounded _ v x _ h := by
    have h' : v * v + x ≤ 0 := (leave_aux h).2
    exact abs_le_of_mul_self_le (by linarith [neg_abs_le x])
  lab_const _ _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  transverse _ v _ _ h _ := by
    have h' : v * v + 1 ≤ 0 := (leave_aux h).2
    linarith [mul_self_nonneg v]

lemma bend_aux {t v x : ℝ} (h : 1 * (v * v) + 0 * v + (1 - t) * x + -t = 0) :
    1 - t ≠ 0 ∨ v ≠ 0 := by
  by_cases ht : 1 - t = 0
  · right
    intro hv
    rw [ht, hv] at h
    linarith
  · exact Or.inl ht

/-- The vertex of the parabola moves to infinity: `v² + (1 - t) x - t = 0`, cut at `-1`. -/
def bend : Curve 1 0 1 where
  P _ := 1
  Q _ := 0
  R s := 1 - s 1
  S s := -s 1
  α s := 1 - s 1
  β _ := -2
  γ _ := 0
  lab _ := 0
  cut _ _ := -1
  bd x s := 1 + (|1 - s 1| * |x| + |s 1|)
  hP := contDiff_const
  hQ := contDiff_const
  hR := contDiff_one_sub
  hS := contDiff_time.neg
  hα := contDiff_one_sub
  hβ := contDiff_const
  hγ := contDiff_const
  hcut _ := contDiff_const
  hbd := continuous_const.add (((continuous_abs.comp (continuous_const.sub continuous_time)).mul
    (continuous_abs.comp continuous_fst)).add (continuous_abs.comp continuous_time))
  cut_mono _ := monotone_const
  tangent s v _ _ _ := by
    change (2 * 1 * v + 0) * (1 - s 1) + (1 - s 1) * (-2 * v + 0) = 0
    ring
  regular _ v _ _ h := by
    rcases bend_aux h with ht | hv
    · exact Or.inr ht
    · left
      change 2 * 1 * v + 0 ≠ 0
      intro h0
      exact hv (by linarith)
  nonzero _ v _ _ h := by
    rcases bend_aux h with ht | hv
    · exact Or.inl ht
    · right
      change -2 * v + 0 ≠ 0
      intro h0
      exact hv (by linarith)
  bounded s v x _ h := by
    have h' : 1 * (v * v) + 0 * v + (1 - s 1) * x + -s 1 = 0 := h
    have h1 : -(|1 - s 1| * |x|) ≤ (1 - s 1) * x := by
      rw [← abs_mul]
      exact neg_abs_le _
    exact abs_le_of_mul_self_le (by linarith [le_abs_self (s 1)])
  lab_const _ _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  transverse s v _ _ h h0 := by
    have h' : 1 * (v * v) + 0 * v + (1 - s 1) * -1 + -s 1 = 0 := h
    have h0' : -2 * v + 0 = 0 := h0
    have hv : v = 0 := by linarith
    rw [hv] at h'
    linarith

lemma two_aux {v x : ℝ} (h : 1 * (v * v) + 0 * v + 0 * x + -1 = 0) : v ≠ 0 := by
  intro hv
  rw [hv] at h
  linarith

/-- The two lines `v = 1` and `v = -1` as two parts, with opposite framings, cut at `-1`. -/
def two : Curve 2 0 0 where
  P _ := 1
  Q _ := 0
  R _ := 0
  S _ := -1
  α _ := 0
  β _ := -2
  γ _ := 0
  lab v := if 0 < v then 0 else 1
  cut _ _ := -1
  bd _ _ := 1 + 1
  hP := contDiff_const
  hQ := contDiff_const
  hR := contDiff_const
  hS := contDiff_const
  hα := contDiff_const
  hβ := contDiff_const
  hγ := contDiff_const
  hcut _ := contDiff_const
  hbd := continuous_const
  cut_mono _ := monotone_const
  tangent _ v _ _ _ := by
    change (2 * 1 * v + 0) * 0 + 0 * (-2 * v + 0) = 0
    ring
  regular _ v _ _ h := by
    left
    change 2 * 1 * v + 0 ≠ 0
    intro h0
    exact two_aux h (by linarith)
  nonzero _ v _ _ h := by
    right
    change -2 * v + 0 ≠ 0
    intro h0
    exact two_aux h (by linarith)
  bounded _ v x _ h := by
    have h' : 1 * (v * v) + 0 * v + 0 * x + -1 = 0 := h
    exact abs_le_of_mul_self_le (by linarith)
  lab_const _ v _ _ h := by
    change ∀ᶠ v' in 𝓝 v, (if 0 < v' then (0 : Fin 2) else 1) = if 0 < v then 0 else 1
    rcases lt_or_gt_of_ne (two_aux h) with hv | hv
    · filter_upwards [Iio_mem_nhds hv] with v' hv'
      have h1 : v' < 0 := hv'
      rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 hv.le)]
    · filter_upwards [Ioi_mem_nhds hv] with v' hv'
      have h1 : 0 < v' := hv'
      rw [if_pos h1, if_pos hv]
  transverse _ v _ _ h h0 := by
    have h0' : -2 * v + 0 = 0 := h0
    exact two_aux h (by linarith)

/-- The line `v = -1` moves to `v = 0`, its framing vector shrinks from `2` to `1`, and the cut point moves from `-1`
to `0`. -/
def slide : Curve 1 0 1 where
  P _ := 0
  Q _ := 1
  R _ := 0
  S s := 1 - s 1
  α _ := 0
  β _ := 0
  γ s := 1 + (1 - s 1) * (1 - s 1)
  lab _ := 0
  cut _ s := s 1 - 1
  bd _ s := |1 - s 1|
  hP := contDiff_const
  hQ := contDiff_const
  hR := contDiff_const
  hS := contDiff_one_sub
  hα := contDiff_const
  hβ := contDiff_const
  hγ := contDiff_const.add (contDiff_one_sub.mul contDiff_one_sub)
  hcut _ := contDiff_time.sub contDiff_const
  hbd := continuous_abs.comp (continuous_const.sub continuous_time)
  cut_mono _ := monotone_const
  tangent s v _ _ _ := by
    change (2 * 0 * v + 1) * 0 + 0 * (0 * v + (1 + (1 - s 1) * (1 - s 1))) = 0
    ring
  regular _ v _ _ _ := by
    left
    change 2 * 0 * v + 1 ≠ 0
    intro h0
    linarith
  nonzero s v _ _ _ := by
    right
    change 0 * v + (1 + (1 - s 1) * (1 - s 1)) ≠ 0
    intro h0
    linarith [mul_self_nonneg (1 - s 1)]
  bounded s v x _ h := by
    have h' : 0 * (v * v) + 1 * v + 0 * x + (1 - s 1) = 0 := h
    have hv : v = -(1 - s 1) := by linarith
    change |v| ≤ |1 - s 1|
    rw [hv, abs_neg]
  lab_const _ _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  transverse s v _ _ _ h0 := by
    have h0' : 0 * v + (1 + (1 - s 1) * (1 - s 1)) = 0 := h0
    linarith [mul_self_nonneg (1 - s 1)]

/-! ## How the curves fit together -/

/-- The vertices of the 1-simplex. -/
abbrev vertex (i : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ i

/-- The identity of the 0-simplex. -/
abbrev one₀ : ⦋0⦌ ⟶ ⦋0⦌ := 𝟙 ⦋0⦌

/-- The restriction of a bordism of curves. -/
abbrev restr {m m' k k' l l' : ℕ} (c : Cell 1 m (fun _ => k) l) (φ : Fin m → Option (Fin m'))
    (g : ⦋k'⦌ ⟶ ⦋k⦌) (θ : ⦋l'⦌ ⟶ ⦋l⦌) : Cell 1 m' (fun _ => k') l' :=
  c.pull φ (fun _ => SimplexCategory.Hom.toOrderHom g) (SimplexCategory.Hom.toOrderHom θ)

/-- The parameter of a family over the 1-simplex at its vertex `i`. -/
abbrev time (i : Fin 2) (s : Fin 1 → ℝ) : ℝ :=
  sumAlong (SimplexCategory.Hom.toOrderHom (vertex i)) s 1

lemma time_zero (s : Fin 1 → ℝ) : time 0 s = 0 := by
  change ∑ i : Fin 1, (if (0 : Fin 2) = 1 then s i else 0) = 0
  exact Finset.sum_eq_zero fun i _ => if_neg (by decide)

lemma time_one (s : Fin 1 → ℝ) (hs : ∑ i, s i = 1) : time 1 s = 1 := by
  change ∑ i : Fin 1, (if (1 : Fin 2) = 1 then s i else 0) = 1
  exact (Finset.sum_congr rfl fun i _ => if_pos rfl).trans hs

lemma par_cut_one : (1 : ℝ) = 2 * (((1 : Fin 2).val : ℕ) : ℝ) - 1 := by norm_num

lemma par_cut_zero : (-1 : ℝ) = 2 * (((0 : Fin 2).val : ℕ) : ℝ) - 1 := by norm_num

/-- At time 0 `leave` is the parabola at its upper end. -/
lemma leave_zero : restr leave.toCell some one₀ (vertex 0) = restr par.toCell some (vertex 1) one₀ := by
  refine pull_toCell_eq _ _ _ _ _ _ _ _ (fun s _ v x _ => and_congr (Eq.congr ?_ rfl) Iff.rfl)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ => par_cut_one
  change (1 - time 0 s) * (1 - time 0 s) * (v * v) + 0 * v + (1 - time 0 s) * (1 - time 0 s) * x +
    time 0 s * time 0 s = 1 * (v * v) + 0 * v + 1 * x + 0
  rw [time_zero]
  ring

/-- At time 1 `leave` is empty. -/
lemma leave_one : restr leave.toCell some one₀ (vertex 1) =
    restr par.toCell (fun _ => none) (vertex 1) one₀ := by
  have key : ∀ s : Fin 1 → ℝ, ∑ i, s i = 1 → ∀ v x,
      leave.eq (sumAlong (SimplexCategory.Hom.toOrderHom (vertex 1)) s) v x ≠ 0 := by
    intro s hs v x h
    have h' : (1 - time 1 s) * (1 - time 1 s) * (v * v) + 0 * v +
      (1 - time 1 s) * (1 - time 1 s) * x + time 1 s * time 1 s = 0 := h
    rw [time_one s hs] at h'
    linarith
  exact pull_toCell_eq _ _ _ _ _ _ _ _
    (fun s hs v x c => ⟨fun h => absurd h.1 (key s hs v x),
      fun h => absurd h.2.symm (Option.some_ne_none c)⟩)
    (fun s hs v x h => absurd h (key s hs v x)) fun _ _ _ => par_cut_one

/-- At time 0 `bend` is the parabola at its lower end. -/
lemma bend_zero : restr bend.toCell some one₀ (vertex 0) = restr par.toCell some (vertex 0) one₀ := by
  refine pull_toCell_eq _ _ _ _ _ _ _ _ (fun s _ v x _ => and_congr (Eq.congr ?_ rfl) Iff.rfl)
    (fun s _ _ _ _ _ => ⟨?_, rfl⟩) fun _ _ _ => par_cut_zero
  · change 1 * (v * v) + 0 * v + (1 - time 0 s) * x + -time 0 s = 1 * (v * v) + 0 * v + 1 * x + 0
    rw [time_zero]
    ring
  · change 1 - time 0 s = 1
    rw [time_zero, sub_zero]

/-- At time 1 `bend` consists of the two lines, as one part. -/
lemma bend_one : restr bend.toCell some one₀ (vertex 1) =
    restr two.toCell (fun _ => some (0 : Fin 1)) one₀ one₀ := by
  refine pull_toCell_eq _ _ _ _ _ _ _ _ (fun s hs v x _ => and_congr (Eq.congr ?_ rfl) Iff.rfl)
    (fun s hs _ _ _ _ => ⟨?_, rfl⟩) fun _ _ _ => rfl
  · change 1 * (v * v) + 0 * v + (1 - time 1 s) * x + -time 1 s = 1 * (v * v) + 0 * v + 0 * x + -1
    rw [time_one s hs]
    ring
  · change 1 - time 1 s = 0
    rw [time_one s hs, sub_self]

/-- The second of two parts. -/
def secondPart (j : Fin 2) : Option (Fin 1) := if j = 1 then some 0 else none

/-- At time 0 `slide` is the second of the two lines. -/
lemma slide_zero : restr slide.toCell some one₀ (vertex 0) =
    restr two.toCell secondPart one₀ one₀ := by
  have key : ∀ (s : Fin 1 → ℝ) (v x : ℝ),
      slide.eq (sumAlong (SimplexCategory.Hom.toOrderHom (vertex 0)) s) v x = v + 1 := by
    intro s v x
    change 0 * (v * v) + 1 * v + 0 * x + (1 - time 0 s) = v + 1
    rw [time_zero]
    ring
  refine pull_toCell_eq _ _ _ _ _ _ _ _ (fun s _ v x c => ⟨fun h => ?_, fun h => ?_⟩)
    (fun s _ v x h _ => ⟨rfl, ?_⟩) fun s _ _ => ?_
  · have h1 : v + 1 = 0 := (key s v x).symm.trans h.1
    have hv : v = -1 := by linarith
    obtain rfl : c = 0 := Subsingleton.elim _ _
    refine ⟨?_, ?_⟩
    · change 1 * (v * v) + 0 * v + 0 * x + -1 = 0
      rw [hv]
      ring
    · change secondPart (if 0 < v then (0 : Fin 2) else 1) = some (0 : Fin 1)
      rw [if_neg (show ¬ 0 < v by linarith)]
      exact if_pos rfl
  · have h1 : 1 * (v * v) + 0 * v + 0 * x + -1 = 0 := h.1
    have h2 : secondPart (if 0 < v then (0 : Fin 2) else 1) = some c := h.2
    have h3 : ¬ 0 < v := by
      intro hv
      rw [if_pos hv] at h2
      have h4 : secondPart 0 = none := if_neg (by decide)
      exact Option.some_ne_none c (h2.symm.trans h4)
    have h4 : (v + 1) * (v - 1) = 0 := by
      have h5 : (v + 1) * (v - 1) = v * v - 1 := by ring
      rw [h5]
      linarith
    refine ⟨(key s v x).trans ?_, congrArg some (Subsingleton.elim _ _)⟩
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h5
    · exact absurd (show 0 < v by linarith) h3
  · have h1 : v + 1 = 0 := (key s v x).symm.trans h
    change 0 * v + (1 + (1 - time 0 s) * (1 - time 0 s)) = -2 * v + 0
    rw [time_zero]
    linarith
  · change time 0 s - 1 = -1
    rw [time_zero, zero_sub]

/-- At time 1 `slide` is the standard point. -/
lemma slide_one : restr slide.toCell some one₀ (vertex 1) = pointCell 1 (fun _ => 0) 0 := by
  have hon : ∀ p : Pt 1 0, slide.On (movePt (SimplexCategory.Hom.toOrderHom (vertex 1)) p) ↔
      p.1 = 0 := by
    intro p
    have key : slide.eq (sumAlong (SimplexCategory.Hom.toOrderHom (vertex 1)) p.2.2.1) (p.1 0)
        (p.2.1 0) = p.1 0 := by
      change 0 * (p.1 0 * p.1 0) + 1 * p.1 0 + 0 * p.2.1 0 + (1 - time 1 p.2.2.1) = p.1 0
      rw [time_one _ p.2.2.2]
      ring
    constructor
    · rintro ⟨h, h'⟩
      funext r
      by_cases hr : r = 0
      · subst hr
        exact key.symm.trans h'
      · exact h r (Nat.one_le_iff_ne_zero.2 hr)
    · intro h
      exact ⟨fun r _ => congrFun h r, key.trans (congrFun h 0)⟩
  have hcol : ∀ p : Pt 1 0,
      pullCol some (SimplexCategory.Hom.toOrderHom (vertex 1)) slide.col p = pointCol 1 0 p := by
    intro p
    refine (bind_some_eq _).trans ?_
    by_cases h : p.1 = 0
    · exact (slide.col_eq ((hon p).2 h)).trans (pointCol_eq h).symm
    · exact (slide.col_eq_none fun h' => h ((hon p).1 h')).trans (if_neg h).symm
  refine Cell.ext (funext hcol) (funext fun p => ?_)
    (funext fun _ => funext fun _ => funext fun s => ?_)
  · change pullFrame some (SimplexCategory.Hom.toOrderHom (vertex 1)) slide.col slide.frame p =
      pointFrame 1 0 p
    by_cases h : p.1 = 0
    · have h1 : ¬ pullCol some (SimplexCategory.Hom.toOrderHom (vertex 1)) slide.col p = none := by
        rw [hcol p, pointCol_eq h]
        exact Option.some_ne_none _
      have e : pullFrame some (SimplexCategory.Hom.toOrderHom (vertex 1)) slide.col slide.frame p =
        slide.frame (movePt (SimplexCategory.Hom.toOrderHom (vertex 1)) p) := if_neg h1
      rw [e, slide.frame_eq ((hon p).2 h), pointFrame_eq h]
      funext a
      refine Prod.ext (funext fun r => ?_) (funext fun b => ?_)
      · change (if r = 0 then (0 : ℝ) else 0) = 0
        exact ite_self _
      · obtain rfl : b = a := Subsingleton.elim _ _
        change 0 * p.1 0 + (1 + (1 - time 1 p.2.2.1) * (1 - time 1 p.2.2.1)) =
          (Pi.single b (1 : ℝ) : Fin 1 → ℝ) b
        rw [time_one _ p.2.2.2, Pi.single_eq_same]
        ring
    · have h1 : pointCol 1 0 p = none := if_neg h
      exact (if_pos ((hcol p).trans h1)).trans (pointFrame_off p h1).symm
  · change time 1 s.1 - 1 = 0
    rw [time_one s.1 s.2, sub_self]

/-! ## Functors from `Bord 1` to a commutative monoid -/

section Monoid

variable {A : Type u} [AddCommMonoid A]

/-- The multi-index with `m` parts and one simplex. -/
abbrev idx (m k : ℕ) : Idx 1 := (⟨m⟩, fun _ => op ⦋k⦌)

/-- The value of a functor `Bord 1 → A` at a bordism: one element of `A` for each part. -/
def val (F : MapSimplex (Bord 1) (monoidPresheaf A 1) ⦋0⦌) {m k l : ℕ}
    (c : Cell 1 m (fun _ => k) l) : Fin m → A :=
  F.app (idx m k) (op ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0) c

/-- The values are natural: they do not change along simplices, and parts add up. -/
lemma val_restr (F : MapSimplex (Bord 1) (monoidPresheaf A 1) ⦋0⦌) {m m' k k' l l' : ℕ}
    (c : Cell 1 m (fun _ => k) l) (φ : Fin m → Option (Fin m')) (g : ⦋k'⦌ ⟶ ⦋k⦌) (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    val F (restr c φ g θ) = sumMap φ (val F c) := by
  let f : idx m k ⟶ idx m' k' := Prod.mkHom φ fun _ => g.op
  have h1 := F.simplex (idx m k) θ.op (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0) c
  have h2 := F.index f (op ⦋l'⦌) (SimplexCategory.const ⦋l'⦌ ⦋0⦌ 0)
    (c.pull some (fun _ => OrderHom.id) (SimplexCategory.Hom.toOrderHom θ))
  have e : restr c φ g θ =
      (c.pull some (fun _ => OrderHom.id) (SimplexCategory.Hom.toOrderHom θ)).pull φ
        (fun _ => SimplexCategory.Hom.toOrderHom g) id :=
    (c.pull_pull some (fun _ => OrderHom.id) (SimplexCategory.Hom.toOrderHom θ) φ
      (fun _ => SimplexCategory.Hom.toOrderHom g) id).symm
  rw [e]
  exact h2.trans (congrArg (fun y : Fin m → A => sumMap φ y) h1)

/-- **The parabola makes the value at the point invertible.** -/
theorem val_point_invertible (F : MapSimplex (Bord 1) (monoidPresheaf A 1) ⦋0⦌) :
    ∃ y : A, val F (pointCell 1 (fun _ => 0) 0) 0 + y = 0 := by
  have h1 : val F leave.toCell = val F par.toCell := by
    have h := congrArg (val F) leave_zero
    rwa [val_restr, val_restr, sumMap_some, sumMap_some] at h
  have h2 : val F leave.toCell = 0 := by
    have h := congrArg (val F) leave_one
    rw [val_restr, val_restr, sumMap_some] at h
    rw [h]
    funext i
    simp [sumMap]
  have h3 : val F bend.toCell = 0 := by
    have h := congrArg (val F) bend_zero
    rw [val_restr, val_restr, sumMap_some, sumMap_some] at h
    rw [h, ← h1, h2]
  have h4 : val F two.toCell 0 + val F two.toCell 1 = 0 := by
    have h := congrArg (val F) bend_one
    rw [val_restr, val_restr, sumMap_some, h3] at h
    have e : sumMap (fun _ : Fin 2 => some (0 : Fin 1)) (val F two.toCell) 0 =
        val F two.toCell 0 + val F two.toCell 1 := by
      change ∑ i : Fin 2, (if some (0 : Fin 1) = some 0 then val F two.toCell i else 0) = _
      rw [Fin.sum_univ_two, if_pos rfl, if_pos rfl]
    exact e.symm.trans (congrFun h 0).symm
  have h5 : val F slide.toCell 0 = val F two.toCell 1 := by
    have h := congrArg (val F) slide_zero
    rw [val_restr, val_restr, sumMap_some] at h
    rw [h]
    exact sumMap_proj (1 : Fin 2) _ 0
  have h6 : val F slide.toCell = val F (pointCell 1 (fun _ => 0) 0) := by
    have h := congrArg (val F) slide_one
    rwa [val_restr, sumMap_some] at h
  refine ⟨val F two.toCell 0, ?_⟩
  rw [← h6, h5, add_comm]
  exact h4

lemma idx_eq_cell : idx 1 0 = cell 1 0 := rfl

variable (A)

/-- **The first half of the cobordism hypothesis in dimension 1 for commutative monoids**: evaluation at the point has
values in the fully dualizable objects. -/
theorem range_evalPoint_le :
    SSet.Subcomplex.range (evalPoint (ofMonoid A 1)) ≤ fullyDualizable (ofMonoid A 1).X := by
  rintro L _ ⟨h, rfl⟩
  intro v
  let F : MapSimplex (Bord 1) (monoidPresheaf A 1) ⦋0⦌ :=
    (mapSpace (Bord 1) (monoidPresheaf A 1)).map (SimplexCategory.const ⦋0⦌ L.unop v).op h
  have e : ((ofMonoid A 1).X.obj (cell 1 0)).map (SimplexCategory.const ⦋0⦌ L.unop v).op
      ((evalPoint (ofMonoid A 1)).app L h) = (evalPoint (ofMonoid A 1)).app (op ⦋0⦌) F :=
    (ConcreteCategory.congr_hom
      ((evalPoint (ofMonoid A 1)).naturality (SimplexCategory.const ⦋0⦌ L.unop v).op) h).symm
  have e' : (evalPoint (ofMonoid A 1)).app (op ⦋0⦌) F = val F (pointCell 1 (fun _ => 0) 0) := by
    have h1 : degenerate ((Bord 1).obj (cell 1 0)) (point 1) (op ⦋0⦌) = pointCell 1 (fun _ => 0) 0 :=
      pull_pointCell _ _
    have h2 : 𝟙 ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 := SimplexCategory.const_eq_id.symm
    change F.app (cell 1 0) (op ⦋0⦌) (𝟙 ⦋0⦌) (degenerate ((Bord 1).obj (cell 1 0)) (point 1) (op ⦋0⦌)) = _
    rw [h1, h2]
    rfl
  have goal := (isFullyDualizable_ofMonoid_iff (A := A) Nat.one_pos
    (val F (pointCell 1 (fun _ => 0) 0))).2 (val_point_invertible F)
  rw [← e.trans e'] at goal
  exact goal

end Monoid

end GroupApproximation.Cobordism

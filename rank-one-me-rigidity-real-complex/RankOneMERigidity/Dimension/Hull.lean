/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from github.com/constantterm/gln (Apache-2.0), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
files GaussianModel/Foundations/Existence/TracialUltrapower/ClosedSpan.lean and TraceAlgebra.lean.
Changes: module system, namespace, Lean 4.37, only what the hull construction uses.
-/
module

public import RankOneMERigidity.Dimension.Polar

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section
namespace RankOneMERigidity.Lib.Dim

open Filter Topology Submodule Function ComplexConjugate Set
open scoped InnerProductSpace ComplexOrder

variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M] {r s t : Set N}
  {x y z : N} {a : ℕ → N}

abbrev hilbert (s : Set N) : Submodule ℂ (L2 N) := ((span ℂ s).map (toL2 (N := N)).toLinearMap).topologicalClosure

def Spans (s : Set N) (x : N) : Prop := toL2 x ∈ hilbert s

theorem spans_iff_closure : Spans s x ↔ toL2 x ∈ closure (toL2 '' (span ℂ s : Set N)) := .rfl
theorem spans_iff : Spans s x ↔ ∀ ε > 0, ∃ y ∈ span ℂ s, ‖x - y‖₂ < ε := by simp [spans_iff_closure, Metric.mem_closure_iff, dist_toL2]

namespace Spans

theorem mem (h : x ∈ s) : Spans s x := spans_iff_closure.2 (subset_closure ⟨x, subset_span h, rfl⟩)
theorem zero : Spans s 0 := by simp [Spans]
theorem add (h : Spans s x) (k : Spans s y) : Spans s (x + y) := by rw [Spans, map_add]; exact add_mem h k
theorem smul (c : ℂ) (h : Spans s x) : Spans s (c • x) := by rw [Spans, _root_.map_smul]; exact smul_mem _ c h
theorem conv (h : ∀ n, Spans s (a n)) (k : Conv atTop a x) : Spans s x := (isClosed_topologicalClosure _).mem_of_tendsto k (.of_forall h)

@[elab_as_elim] theorem induction {p : N → Prop} (h : Spans s x) (mem : ∀ x ∈ s, p x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) (conv : ∀ (a : ℕ → N) x, (∀ n, p (a n)) → Conv atTop a x → p x) : p x := by
  obtain ⟨v, m, t⟩ := mem_closure_iff_seq_limit.1 (spans_iff_closure.1 h)
  choose a m e using m
  exact conv a x (fun n => span_induction mem zero (fun x y _ _ => add x y) (fun c x _ => smul c x) (m n)) (by simpa [Conv, e])

theorem map (h : Spans s x) {t : Set M} (f : N →ₗ[ℂ] M) (c : ∀ (a : ℕ → N) x, Conv atTop a x → Conv atTop (fun n => f (a n)) (f x))
    (k : ∀ x ∈ s, Spans t (f x)) : Spans t (f x) :=
  h.induction k (by simpa using zero) (fun _ _ h k => by simpa using h.add k) (fun c _ h => by simpa using h.smul c) fun a x h t => conv h (c a x t)

theorem trans (h : Spans s x) (k : ∀ x ∈ s, Spans t x) : Spans t x := h.map .id (fun _ _ => id) k
theorem mono (h : Spans s x) (l : s ⊆ t) : Spans t x := h.trans fun _ m => mem (l m)

theorem conj_spans (h : Spans s x) (y z) (k : ∀ x ∈ s, Spans t (y * x * z)) : Spans t (y * x * z) :=
  h.map (.mulLeftRight ℂ (y, z)) (fun _ _ t => (t.const_mul y).mul_const z) k

theorem mul (h : Spans s x) (k : Spans t y) (m : ∀ x ∈ s, ∀ y ∈ t, x * y ∈ r) : Spans r (x * y) :=
  h.map (.mulRight ℂ y) (fun _ _ t => t.mul_const y) fun x h => k.map (.mulLeft ℂ x) (fun _ _ t => t.const_mul x) fun y k => mem (m x h y k)

protected theorem star (h : Spans s x) (k : ∀ x ∈ s, star x ∈ s) : Spans s (star x) :=
  h.induction (fun x m => mem (k x m)) (by simpa using zero) (fun _ _ h k => by simpa using h.add k) (fun c _ h => by simpa using h.smul _)
    fun _ _ h t => conv h t.star

theorem commute (h : Spans s x) (k : ∀ x ∈ s, Commute y x) : Commute y x :=
  h.induction k (.zero_right _) (fun _ _ => .add_right) (fun c _ h => h.smul_right c) fun _ _ h t => (t.const_mul y).eq (t.mul_const y) (.of_forall h)

theorem τ_eq (h : Spans s x) (k : ∀ x ∈ s, τ (y * x) = τ (z * x)) : τ (y * x) = τ (z * x) :=
  h.induction k (by simp) (by simp +contextual [mul_add]) (by simp +contextual) fun _ _ h t =>
    tendsto_nhds_unique ((t.const_mul y).τ.congr h) (t.const_mul z).τ

theorem square (l : r ⊆ t) (g : ∀ x ∈ s, ∃ y, Spans r y ∧ ∀ w ∈ t, τ (star x * w) = τ (star y * w)) (h : Spans s y) (k : Spans t z)
    (o : ∀ w ∈ t, τ (star y * w) = τ (star z * w)) : Spans r z := by
  have P {y z} (k : Spans t z) (o : ∀ w ∈ t, τ (star y * w) = τ (star z * w)) : (hilbert t).starProjection (toL2 y) = toL2 z := by
    refine eq_starProjection_of_mem_orthogonal k ?_
    rw [orthogonal_closure, mem_orthogonal']
    rintro _ ⟨w, m, rfl⟩
    simp [inner_sub_left, inner_toL2, τ_eq (spans_iff_closure.2 (subset_closure ⟨w, m, rfl⟩)) o]
  rw [Spans, ← P k o]
  refine h.induction (fun x m => ?_) (by simp) (fun _ _ h k => by simpa using add_mem h k) (fun c _ h => by simpa using smul_mem _ c h) fun a x h t =>
    (isClosed_topologicalClosure _).mem_of_tendsto (((ContinuousLinearMap.continuous _).tendsto _).comp t) (.of_forall h)
  obtain ⟨y, k, o⟩ := g x m
  rwa [P (k.mono l) o]

end Spans

theorem exists_subalgebra {B : Type} [CStarAlgebra B] (S : StarSubalgebra ℂ B) (c : IsClosed (S : Set B)) :
    ∃ (N : Type) (_ : CStarAlgebra N) (i : N →⋆ₐ[ℂ] B), Injective i ∧ ∀ x, x ∈ S ↔ ∃ y, i y = x :=
  ⟨S, inferInstance, S.subtype, Subtype.val_injective, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩⟩

section

variable {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : A → H}

def form (K : A → A → ℂ) (s : Finset A) (c : A → ℂ) : ℂ := ∑ a ∈ s, ∑ b ∈ s, conj (c a) * K a b * c b

theorem form_inner (v : A → H) (s c) : form (fun a b => ⟪v a, v b⟫_ℂ) s c = ⟪∑ a ∈ s, c a • v a, ∑ a ∈ s, c a • v a⟫_ℂ := by
  rw [sum_inner]; simp only [form, inner_sum, inner_smul_left, inner_smul_right]; congr! 2; ring

theorem norm_sum_eq (v : A → H) (s c) : ‖∑ a ∈ s, c a • v a‖ = √(form (fun a b => ⟪v a, v b⟫_ℂ) s c).re := by
  rw [form_inner, norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl

theorem posSemidef_of_form {K : A → A → ℂ} (h : ∀ a b, conj (K b a) = K a b) (p : ∀ s c, 0 ≤ form K s c) : (Matrix.of K).PosSemidef :=
  ⟨Matrix.ext h, fun x => p x.support x⟩

theorem exists_vectors {K : A → A → ℂ} (p : (Matrix.of K).PosSemidef) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (v : A → H), Dense (span ℂ (range v) : Set H) ∧ ∀ a b, ⟪v a, v b⟫_ℂ = K a b := by
  have h a b : conj (K b a) = K a b := p.1.apply a b
  let c : PreInnerProductSpace.Core ℂ (A →₀ ℂ) :=
    { inner x y := x.sum fun a c => y.sum fun b d => conj c * K a b * d
      conj_inner_symm x y := by
        rw [Finsupp.sum_comm]; simp only [Finsupp.sum, map_sum, map_mul, h, Complex.conj_conj]; congr! 2; ring
      re_inner_nonneg x := (p.2 x).1
      add_left x y z := Finsupp.sum_add_index' (by simp) (by simp [add_mul])
      smul_left x y c := by simp [Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc] }
  let _ := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let _ := InnerProductSpace.ofCore c
  let i : (A →₀ ℂ) →ₗᵢ[ℂ] UniformSpace.Completion (A →₀ ℂ) := UniformSpace.Completion.toComplₗᵢ
  refine ⟨UniformSpace.Completion (A →₀ ℂ), inferInstance, inferInstance, inferInstance, fun a => i (.single a 1),
    UniformSpace.Completion.denseRange_coe.mono ?_, fun a b => ?_⟩
  · rintro _ ⟨x, rfl⟩
    change i x ∈ span ℂ _
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h k => rw [map_add]; exact add_mem h k
    | single a c => rw [← Finsupp.smul_single_one, i.map_smul]; exact smul_mem _ _ (subset_span ⟨a, rfl⟩)
  · rw [i.inner_map_map]; change Finsupp.sum _ _ = _; simp

section
variable (d : Dense (span ℂ (range v) : Set H))
include d

theorem ext_vector {x y : H} (h : ∀ a, ⟪x, v a⟫_ℂ = ⟪y, v a⟫_ℂ) : x = y :=
  ext_inner_right ℂ (DFunLike.congr_fun (ContinuousLinearMap.ext_on d (f := innerSL ℂ x) (g := innerSL ℂ y) (forall_mem_range.2 h)))

theorem ext_operator {T S : H →L[ℂ] H} (h : ∀ a, T (v a) = S (v a)) : T = S := ContinuousLinearMap.ext_on d (forall_mem_range.2 h)

variable [CompleteSpace H]

theorem exists_operator (σ : ℂ →+* ℂ) (w : A → H) (C : ℝ) (h : ∀ (s : Finset A) (c : A → ℂ), ‖∑ a ∈ s, σ (c a) • w a‖ ≤ C * ‖∑ a ∈ s, c a • v a‖) :
    ∃ T : H →SL[σ] H, ∀ a, T (v a) = w a := by
  let f : (A →₀ ℂ) →ₛₗ[σ] H := ⟨⟨fun x => x.sum fun a c => σ c • w a, fun _ _ => Finsupp.sum_add_index' (by simp) (by simp [add_smul])⟩,
    by simp [Finsupp.sum_smul_index', Finsupp.smul_sum, mul_smul]⟩
  have e : DenseRange (Finsupp.linearCombination ℂ v) := by rwa [← Finsupp.range_linearCombination] at d
  exact ⟨f.extendOfNorm (Finsupp.linearCombination ℂ v), fun a => by simpa [f] using f.extendOfNorm_eq e ⟨C, fun x => h x.support x⟩ (.single a 1)⟩

theorem star_operator {T S : H →L[ℂ] H} (h : ∀ a b, ⟪v a, T (v b)⟫_ℂ = ⟪S (v a), v b⟫_ℂ) : star T = S :=
  ext_operator d fun a => ext_vector d fun b => (T.adjoint_inner_left _ _).trans (h a b)

end

theorem exists_hull [Monoid A] [StarMul A] (φ : A → ℂ) (comm : ∀ a b, φ (a * b) = φ (b * a)) (pos : (Matrix.of fun a b => φ (star a * b)).PosSemidef)
    (bound : ∀ x : A, ∃ C : ℝ, ∀ s c, (form (fun a b => φ (star (x * a) * (x * b))) s c).re ≤ C ^ 2 * (form (fun a b => φ (star a * b)) s c).re) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : A →* N), (∀ a, π (star a) = star (π a)) ∧ (∀ a, τ (π a) = φ a) ∧ ∀ x, Spans (range π) x := by
  obtain ⟨H, _, _, _, v, d, I⟩ := exists_vectors pos
  choose C B using bound
  choose L hL using fun x => exists_operator d (.id ℂ) (fun a => v (x * a)) |C x| fun s c => by
    simp only [norm_sum_eq, I, RingHom.id_apply]; grw [B, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  obtain ⟨J, hJ⟩ := exists_operator d (starRingEnd ℂ) (fun a => v (star a)) 1 fun s c => le_of_eq <| by
    simp only [norm_sum_eq, I, one_mul, form, star_star, Complex.conj_conj, comm (star _)]; rw [Finset.sum_comm]; congr! 4; ring
  obtain ⟨R, hR⟩ : ∃ R : A → H →L[ℂ] H, ∀ x a, R x (v a) = v (a * x) := ⟨fun x => J.comp ((L (star x)).comp J), by simp [hJ, hL]⟩
  have sR x : star (R x) = R (star x) := star_operator d fun a b => by simp [hR, I, mul_assoc, comm x]
  have sJ x y : ⟪J x, y⟫_ℂ = ⟪J y, x⟫_ℂ := by
    have k x (h : ∀ a, ⟪J x, v a⟫_ℂ = ⟪J (v a), x⟫_ℂ) y : ⟪J x, y⟫_ℂ = ⟪J y, x⟫_ℂ :=
      DFunLike.congr_fun (ContinuousLinearMap.ext_on d (f := innerSL ℂ (J x)) (g := (innerSLFlip ℂ x).comp J) (forall_mem_range.2 h)) y
    exact k x (fun a => (k _ (fun b => by simp [hJ, I, comm a]) x).symm) y
  obtain ⟨N, _, i, j, m⟩ := exists_subalgebra (StarSubalgebra.centralizer ℂ (range R)) (isClosed_centralizer _)
  replace m T : (∀ a, R a * T = T * R a) ↔ ∃ x, i x = T := by
    simp only [← m, StarSubalgebra.mem_centralizer_iff, forall_mem_range, sR]; exact ⟨fun h _ => ⟨h _, h _⟩, fun h a => (h a).1⟩
  have iv x a : i x (v a) = R a (i x (v 1)) := by simpa [hR] using congr($((m _).2 ⟨x, rfl⟩ a) (v 1)).symm
  have adj (T : H →L[ℂ] H) x y : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := T.adjoint_inner_left _ _
  have iJ x : star (i x) (v 1) = J (i x (v 1)) := ext_vector d fun a => by rw [adj, iv, ← adj (R a), sR, hR, one_mul, sJ, hJ]
  let w : N →ₗ[ℂ] H := ⟨⟨fun x => i x (v 1), by simp⟩, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : N →ₗ[ℂ] ℂ, ∀ x, t x = ⟪v 1, i x (v 1)⟫_ℂ := ⟨innerₛₗ ℂ (v 1) ∘ₗ w, fun _ => rfl⟩
  have tm x y : t (x * y) = ⟪star (i x) (v 1), i y (v 1)⟫_ℂ := by simp [ht, adj]
  have tn x : t (star x * x) = (‖w x‖ ^ 2 : ℝ) := by simp [tm, map_star, w]
  have full (x : ℕ → N) (B : ∀ n, ‖x n‖ ≤ 1) (k : CauchySeq fun n => w (x n)) : ∃ y, Tendsto (fun n => w (x n)) atTop (𝓝 (w y)) := by
    obtain ⟨z, k⟩ := cauchySeq_tendsto_of_complete k
    obtain ⟨T, hT⟩ := exists_operator d (.id ℂ) (R · z) 1 fun s c =>
      le_of_tendsto' (tendsto_finsetSum s fun a _ => (((R a).continuous.tendsto _).comp k).const_smul (c a)).norm fun n => by
        simpa [w, ← iv] using (i (x n)).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le i _).trans (B n)) (∑ a ∈ s, c a • v a)
    have mul a b : R (b * a) = R a * R b := ext_operator d (by simp [hR, mul_assoc])
    have one : R 1 = 1 := ext_operator d (by simp [hR])
    obtain ⟨y, rfl⟩ := (m T).1 fun a => ext_operator d (by simp [hR, hT, mul])
    exact ⟨y, by simpa [w, hT, one] using k⟩
  choose π e using fun a => (m (L a)).1 fun b => ext_operator d (by simp [hL, hR, mul_assoc])
  let _ := CStarAlgebra.spectralOrder N
  have _ := CStarAlgebra.spectralOrderedRing N
  let T : TracialVonNeumannAlgebra N :=
    { τ := t
      τ_comm x y := by rw [tm, tm, iJ, iJ, sJ]
      τ_pos {x} h := by
        rw [tn, Complex.zero_lt_real, sq_pos_iff, norm_ne_zero_iff]
        exact fun (k : i x (v 1) = 0) => h (j (ext_operator d fun a => by rw [iv, k]; simp))
      ball_complete x B k := by
        simp only [tn] at k ⊢
        obtain ⟨y, k⟩ := full x B (cauchySeq_iff_tendsto_dist_atTop_0.2 (by simpa [dist_eq_norm] using k.norm.sqrt))
        exact ⟨y, by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 k).pow 2).ofReal⟩ }
  refine ⟨N, T, ⟨⟨π, j (ext_operator d (by simp [e, hL]))⟩, fun a b => j (ext_operator d (by simp [e, hL, mul_assoc]))⟩, fun a => j ?_,
    fun a => (ht _).trans (by simp [e, hL, I]), fun x => spans_iff.2 fun ε p => ?_⟩
  · simpa [map_star, e] using (star_operator d (by simp [hL, I, mul_assoc])).symm
  · have : span ℂ (range v) = (span ℂ (range π)).map w := by simp [map_span, ← range_comp', w, e, hL]
    obtain ⟨_, ⟨y, h, rfl⟩, k⟩ := (this ▸ d).exists_dist_lt (w x) p
    refine ⟨y, h, ?_⟩
    change √(t _).re < ε
    rwa [tn, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _), map_sub, ← dist_eq_norm]

end

end RankOneMERigidity.Lib.Dim

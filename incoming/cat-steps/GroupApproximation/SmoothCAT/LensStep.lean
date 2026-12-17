import GroupApproximation.SmoothCAT.Arcs
import GroupApproximation.SmoothCAT.EasyP
import GroupApproximation.SmoothCAT.Outer
import GroupApproximation.SmoothCAT.Shape
import GroupApproximation.SmoothCAT.Tube

/-!
# The step across a lens in a tube

Let `φ' ≤ φ` be two functions that fall on the lines of a tube, and that are equal off a small part of the tube. A
small lens in the sphere, with the faces `H1 = 0` and `H2 = 0`, gives the functions
`φ1 = min φ (max φ' h1)` and `φ2 = min φ1 (max φ' h2)`. Here the step from `φ2` to `φ1` is made (`isGood_lens`).

* In a lens there are coordinates `x` in a disc and `η` with `|η| ≤ W x` (`IsLens`, `LensIsDisc.exists_isLens`). The
  faces are `η = -W x` and `η = W x`.
* On each line of the tube over the lens both functions have one zero, `σ' ≤ σ` (`IsSheet`, `IsTube.exists_sheets`).
* So for fixed `x` and fixed coordinate across the tube, the zeros of `φ2` and of `φ1` form the two arcs in the
  boundary of the set `σ' ≤ τ ≤ σ`, `|η| ≤ W x`. The step moves each point of the first arc to the point of the second
  one with the same parameter.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Coordinates in a lens -/

/-- Coordinates `x` and `η`, with `|η| ≤ W x`, in the set `{0 ≤ H1, H2 ≤ 0}`. -/
structure IsLens {X Ω : Type*} [TopologicalSpace X] [TopologicalSpace Ω] (W : X → ℝ) (J : X → ℝ → Ω)
    (H1 H2 : Ω → ℝ) : Prop where
  cont : Continuous W
  nonneg : ∀ x, 0 ≤ W x
  le_one : ∀ x, W x ≤ 1
  contJ : ContinuousOn (fun q : X × ℝ => J q.1 q.2) {q | |q.2| ≤ W q.1}
  inj : ∀ x η x' η', |η| ≤ W x → |η'| ≤ W x' → J x η = J x' η' → x = x' ∧ η = η'
  range : ∀ ω, 0 ≤ H1 ω ∧ H2 ω ≤ 0 ↔ ∃ x η, |η| ≤ W x ∧ J x η = ω
  low : ∀ x η, |η| ≤ W x → (H1 (J x η) = 0 ↔ η = -W x)
  high : ∀ x η, |η| ≤ W x → (H2 (J x η) = 0 ↔ η = W x)

theorem LensIsDisc.exists_isLens {n : ℕ} {Ω : Type} [MetricSpace Ω] {z' o' : Ω} {k k' b : ℝ}
    (h : LensIsDisc n z' o' k k' b) :
    ∃ (W : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
      (J : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → Ω),
      IsLens W J (fun ω => dist o' ω - dist o' z' - k * dist z' ω + b)
        fun ω => dist o' ω - dist o' z' + k' * dist z' ω - b := by
  classical
  obtain ⟨F, cF, h1, h2, h3, h4⟩ := h
  haveI : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨W, hW⟩ : ∃ W : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      ∀ x, W x = 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ := ⟨fun x => 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖, fun _ => rfl⟩
  have W0 : ∀ x, 0 ≤ W x := fun x => by
    rw [hW]
    exact sub_nonneg.2 (mem_closedBall_zero_iff.1 x.2)
  have W1 : ∀ x, W x ≤ 1 := fun _ => by
    rw [hW]
    exact sub_le_self 1 (norm_nonneg _)
  have cW : Continuous W := by
    have e : W = fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ :=
      funext hW
    rw [e]
    exact continuous_const.sub continuous_subtype_val.norm
  have rim : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ W x = 0 := by
    intro x
    rw [hW, sub_eq_zero]
    exact eq_comm
  obtain ⟨G, hG⟩ : ∃ G : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (-1 : ℝ) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ, ∀ x s, G (x, s) = (x, W x * (s : ℝ)) :=
    ⟨fun q => (q.1, W q.1 * (q.2 : ℝ)), fun _ _ => rfl⟩
  have cG : Continuous G := by
    have e : G = fun q => (q.1, W q.1 * (q.2 : ℝ)) := funext fun q => hG q.1 q.2
    rw [e]
    exact continuous_fst.prodMk ((cW.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have ker : ∀ p q, G p = G q ↔ F p = F q := by
    rintro ⟨x, s⟩ ⟨x', s'⟩
    rw [h2, hG, hG, Prod.mk.injEq]
    show (x = x' ∧ W x * (s : ℝ) = W x' * (s' : ℝ)) ↔
      (x = x' ∧ (s = s' ∨ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1))
    constructor
    · rintro ⟨rfl, e2⟩
      refine ⟨rfl, ?_⟩
      by_cases w : W x = 0
      · exact Or.inr ((rim x).2 w)
      · exact Or.inl (Subtype.ext (mul_left_cancel₀ w e2))
    · rintro ⟨rfl, e2 | e2⟩
      · exact ⟨rfl, by rw [e2]⟩
      · exact ⟨rfl, by rw [(rim x).1 e2, zero_mul, zero_mul]⟩
  obtain ⟨T, hT⟩ := exists_homeo_of_param cG cF ker
  have frac : ∀ x (η : ℝ), |η| ≤ W x → ∃ s : Icc (-1 : ℝ) 1, W x * (s : ℝ) = η := fun x η hη => by
    rcases (W0 x).eq_or_lt with w | w
    · refine ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩
      rw [← w] at hη
      show W x * 0 = η
      rw [mul_zero, abs_nonpos_iff.1 hη]
    · have k := abs_le.1 hη
      refine ⟨⟨η / W x, ?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ w]
        linarith only [k.1]
      · rw [div_le_iff₀ w]
        linarith only [k.2]
      · show W x * (η / W x) = η
        rw [mul_comm, div_mul_cancel₀ η w.ne']
  have dom : ∀ x (η : ℝ), |η| ≤ W x → (x, η) ∈ range G := fun x η hη => by
    obtain ⟨s, hs⟩ := frac x η hη
    exact ⟨(x, s), by rw [hG, hs]⟩
  obtain ⟨J, hJ⟩ : ∃ J : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → Ω,
      ∀ q : range G, J q.1.1 q.1.2 = (T q : Ω) :=
    ⟨fun x η => if h : (x, η) ∈ range G then (T ⟨(x, η), h⟩ : Ω) else z', fun q => dif_pos q.2⟩
  have JF : ∀ x (s : Icc (-1 : ℝ) 1), J x (W x * (s : ℝ)) = F (x, s) := fun x s => by
    have k : J (G (x, s)).1 (G (x, s)).2 = F (x, s) := (hJ ⟨G (x, s), mem_range_self _⟩).trans (hT (x, s))
    rwa [hG] at k
  have mem : ∀ x (s : Icc (-1 : ℝ) 1), |W x * (s : ℝ)| ≤ W x := fun x s => by
    rw [abs_mul, abs_of_nonneg (W0 x)]
    exact mul_le_of_le_one_right (W0 x) (abs_le.2 s.2)
  refine ⟨W, J,
    { cont := cW
      nonneg := W0
      le_one := W1
      contJ := ?_
      inj := fun x η x' η' hη hη' e => ?_
      range := fun ω => ?_
      low := fun x η hη => ?_
      high := fun x η hη => ?_ }⟩
  · rw [continuousOn_iff_continuous_restrict]
    have c1 : Continuous fun q : {q : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ | |q.2| ≤ W q.1} =>
        (⟨q.1, dom q.1.1 q.1.2 q.2⟩ : range G) := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (T.continuous.comp c1)).congr fun q => (hJ ⟨q.1, dom _ _ q.2⟩).symm
  · obtain ⟨s, rfl⟩ := frac x η hη
    obtain ⟨s', rfl⟩ := frac x' η' hη'
    rw [JF, JF, ← ker, hG, hG] at e
    exact Prod.mk.inj e
  · have k := h1 ω
    show (0 ≤ dist o' ω - dist o' z' - k * dist z' ω + b ∧
      dist o' ω - dist o' z' + k' * dist z' ω - b ≤ 0) ↔ _
    constructor
    · rintro ⟨a1, a2⟩
      obtain ⟨⟨x, s⟩, e⟩ := k.2 ⟨by linarith only [a1], by linarith only [a2]⟩
      exact ⟨x, W x * (s : ℝ), mem x s, by rw [JF]; exact e⟩
    · rintro ⟨x, η, hη, e⟩
      obtain ⟨s, rfl⟩ := frac x η hη
      rw [JF] at e
      obtain ⟨a1, a2⟩ := k.1 ⟨(x, s), e⟩
      exact ⟨by linarith only [a1], by linarith only [a2]⟩
  · obtain ⟨s, rfl⟩ := frac x η hη
    show dist o' (J x (W x * (s : ℝ))) - dist o' z' - k * dist z' (J x (W x * (s : ℝ))) + b = 0 ↔ _
    rw [JF]
    have q := h3 (x, s)
    constructor
    · intro a
      rcases q.1 (by linarith only [a]) with a1 | a1
      · have a2 : (s : ℝ) = -1 := a1
        rw [a2, mul_neg, mul_one]
      · rw [(rim x).1 a1, zero_mul, neg_zero]
    · intro a
      have a1 : dist o' (F (x, s)) - dist o' z' = -b + k * dist z' (F (x, s)) := by
        refine q.2 ?_
        by_cases w : W x = 0
        · exact Or.inr ((rim x).2 w)
        · exact Or.inl (mul_left_cancel₀ w (by rw [mul_neg, mul_one]; exact a))
      linarith only [a1]
  · obtain ⟨s, rfl⟩ := frac x η hη
    show dist o' (J x (W x * (s : ℝ))) - dist o' z' + k' * dist z' (J x (W x * (s : ℝ))) - b = 0 ↔ _
    rw [JF]
    have q := h4 (x, s)
    constructor
    · intro a
      rcases q.1 (by linarith only [a]) with a1 | a1
      · have a2 : (s : ℝ) = 1 := a1
        rw [a2, mul_one]
      · rw [(rim x).1 a1, zero_mul]
    · intro a
      have a1 : dist o' (F (x, s)) - dist o' z' = b - k' * dist z' (F (x, s)) := by
        refine q.2 ?_
        by_cases w : W x = 0
        · exact Or.inr ((rim x).2 w)
        · exact Or.inl (mul_left_cancel₀ w (by rw [mul_one]; exact a))
      linarith only [a1]

/-! ### The zeros of the two functions, as numbers -/

section Numbers

variable {a a' u v : ℝ}

theorem cut1_zero (l : a' ≤ a) (u0 : 0 ≤ u) : min a (max a' u) = 0 ↔ a = 0 ∨ (u = 0 ∧ a' ≤ 0 ∧ 0 ≤ a) := by
  constructor
  · intro h
    have k1 : 0 ≤ a := h.symm.le.trans (min_le_left _ _)
    have k2 : a' ≤ 0 := (le_min l (le_max_left _ _)).trans h.le
    rcases min_choice a (max a' u) with e | e
    · exact Or.inl (e.symm.trans h)
    · exact Or.inr ⟨le_antisymm ((le_max_right a' u).trans (e.symm.trans h).le) u0, k2, k1⟩
  · rintro (h | ⟨h, k2, k1⟩)
    · rw [h]
      exact min_eq_left (u0.trans (le_max_right _ _))
    · rw [h, max_eq_right k2]
      exact min_eq_right k1

theorem cut2_zero (l : a' ≤ a) (u0 : 0 ≤ u) (v0 : v ≤ 0) :
    min (min a (max a' u)) (max a' v) = 0 ↔ a' = 0 ∨ (v = 0 ∧ a' ≤ 0 ∧ 0 ≤ a) := by
  constructor
  · intro h
    have k1 : 0 ≤ a := h.symm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have k2 : a' ≤ 0 := (le_min (le_min l (le_max_left _ _)) (le_max_left _ _)).trans h.le
    rcases le_max_iff.1 (h.symm.le.trans (min_le_right _ _)) with e | e
    · exact Or.inl (le_antisymm k2 e)
    · exact Or.inr ⟨le_antisymm v0 e, k2, k1⟩
  · have key : a' ≤ 0 → 0 ≤ a → max a' v = 0 → min (min a (max a' u)) (max a' v) = 0 := fun _ k1 e => by
      rw [e]
      exact min_eq_right (le_min k1 (u0.trans (le_max_right _ _)))
    rintro (h | ⟨h, k2, k1⟩)
    · exact key h.le (h.symm.le.trans l) (by rw [h]; exact max_eq_left v0)
    · exact key k2 k1 (by rw [h]; exact max_eq_right k2)

theorem cut_out (h : u < 0 ∨ 0 < v) :
    min (min a (max a' u)) (max a' v) = 0 ↔ min a (max a' u) = 0 := by
  rcases h with h | h
  · have low : 0 ≤ min a (max a' u) → 0 ≤ a' := fun k =>
      (le_max_iff.1 (k.trans (min_le_right _ _))).resolve_right (not_le.2 h)
    constructor
    · intro e
      have k1 : 0 ≤ min a (max a' u) := e.symm.le.trans (min_le_left _ _)
      rcases min_choice (min a (max a' u)) (max a' v) with k | k
      · exact k.symm.trans e
      · have k3 : a' ≤ 0 := (le_max_left a' v).trans (k.symm.trans e).le
        exact le_antisymm ((min_le_right _ _).trans (max_le k3 h.le)) k1
    · intro e
      rw [e]
      exact min_eq_left ((low e.symm.le).trans (le_max_left _ _))
  · have k0 : 0 < max a' v := h.trans_le (le_max_right _ _)
    constructor
    · intro e
      rcases min_choice (min a (max a' u)) (max a' v) with k | k
      · exact k.symm.trans e
      · exact absurd (k.symm.trans e) k0.ne'
    · intro e
      rw [e]
      exact min_eq_left k0.le

end Numbers

/-! ### The zeros on the lines of a tube -/

variable {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [MetricSpace Ω] {U : Set Y} {w : Y → V}
  {τ : Y → ℝ} {pr : Y → Ω} {E : Set V} {Ψ : V → ℝ → Ω → Y} {z' : Ω} {a L q r Λ : ℝ} {B : Set Y} {A : Set V}
  {φ φ' h1 h2 : Y → ℝ} {σ σ' : V → Ω → ℝ} {p p' : V} {ω ω' : Ω} {t t' : ℝ}

/-- For `p` in `A` and `ω` near `z'`, the function `φ` falls on the line `Ψ p · ω`, and it is 0 at `σ p ω`. -/
structure IsSheet (E : Set V) (Ψ : V → ℝ → Ω → Y) (z' : Ω) (a q r Λ : ℝ) (A : Set V) (φ : Y → ℝ)
    (σ : V → Ω → ℝ) : Prop where
  pos : 0 < r
  Λ0 : 0 ≤ Λ
  le : q ≤ a
  base : ∀ p ∈ A, p ∈ E ∧ ‖p‖ ≤ a
  lip : ∀ x y, |φ x - φ y| ≤ Λ * dist x y
  fall : ∀ p t t' ω, Box E z' a p t ω → Box E z' a p t' ω → t ≤ t' →
    φ (Ψ p t' ω) ≤ φ (Ψ p t ω) - r * (t' - t)
  zero : ∀ p ∈ A, ∀ ω, dist ω z' ≤ q → |σ p ω| ≤ 3 * a / 4 ∧ φ (Ψ p (σ p ω) ω) = 0

theorem IsSheet.box (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A) (hω : dist ω z' ≤ q) (ht : |t| ≤ a) :
    Box E z' a p t ω := ⟨(S.base p hp).1, (S.base p hp).2, ht, hω.trans S.le⟩

theorem IsSheet.bound (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A) (hω : dist ω z' ≤ q) : |σ p ω| ≤ a := by
  have k := (S.zero p hp ω hω).1
  have k1 := (abs_nonneg _).trans k
  linarith only [k, k1]

theorem IsSheet.nonpos_iff (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A) (hω : dist ω z' ≤ q) (ht : |t| ≤ a) :
    φ (Ψ p t ω) ≤ 0 ↔ σ p ω ≤ t := by
  have b := S.box hp hω ht
  have b' := S.box hp hω (S.bound hp hω)
  have e := (S.zero p hp ω hω).2
  constructor
  · intro h
    by_contra k
    have k' := not_le.1 k
    have k1 := S.fall p _ _ ω b b' k'.le
    have k2 := mul_pos S.pos (sub_pos.2 k')
    linarith only [h, k1, k2, e]
  · intro h
    have k1 := S.fall p _ _ ω b' b h
    have k2 := mul_nonneg S.pos.le (sub_nonneg.2 h)
    linarith only [k1, k2, e]

theorem IsSheet.nonneg_iff (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A) (hω : dist ω z' ≤ q) (ht : |t| ≤ a) :
    0 ≤ φ (Ψ p t ω) ↔ t ≤ σ p ω := by
  have b := S.box hp hω ht
  have b' := S.box hp hω (S.bound hp hω)
  have e := (S.zero p hp ω hω).2
  constructor
  · intro h
    by_contra k
    have k' := not_le.1 k
    have k1 := S.fall p _ _ ω b' b k'.le
    have k2 := mul_pos S.pos (sub_pos.2 k')
    linarith only [h, k1, k2, e]
  · intro h
    have k1 := S.fall p _ _ ω b b' h
    have k2 := mul_nonneg S.pos.le (sub_nonneg.2 h)
    linarith only [k1, k2, e]

theorem IsSheet.zero_iff (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A) (hω : dist ω z' ≤ q) (ht : |t| ≤ a) :
    φ (Ψ p t ω) = 0 ↔ t = σ p ω := by
  constructor
  · intro h
    exact le_antisymm ((S.nonneg_iff hp hω ht).1 h.symm.le) ((S.nonpos_iff hp hω ht).1 h.le)
  · intro h
    rw [h]
    exact (S.zero p hp ω hω).2

/-- The zero is a Lipschitz function of the line. -/
theorem IsSheet.close (T : IsTube U w τ pr E Ψ z' a L B) (S : IsSheet E Ψ z' a q r Λ A φ σ) (hp : p ∈ A)
    (hω : dist ω z' ≤ q) (hp' : p' ∈ A) (hω' : dist ω' z' ≤ q) :
    |σ p ω - σ p' ω'| ≤ Λ * L / r * (‖p - p'‖ + dist ω ω') := by
  have key : ∀ p ∈ A, ∀ p' ∈ A, ∀ ω ω', dist ω z' ≤ q → dist ω' z' ≤ q →
      σ p' ω' - σ p ω ≤ Λ * L / r * (‖p - p'‖ + dist ω ω') := by
    intro p hp p' hp' ω ω' hω hω'
    rcases le_total (σ p' ω') (σ p ω) with st | st
    · have k1 := mul_nonneg (div_nonneg (mul_nonneg S.Λ0 T.L0.le) S.pos.le)
        (add_nonneg (norm_nonneg (p - p')) (dist_nonneg : 0 ≤ dist ω ω'))
      linarith only [k1, st]
    · have b := S.box hp hω (S.bound hp' hω')
      have b' := S.box hp' hω' (S.bound hp' hω')
      have k1 := S.fall p _ _ ω (S.box hp hω (S.bound hp hω)) b st
      rw [(S.zero p hp ω hω).2] at k1
      have k2 := (abs_le.1 (S.lip (Ψ p (σ p' ω') ω) (Ψ p' (σ p' ω') ω'))).1
      rw [(S.zero p' hp' ω' hω').2] at k2
      have k3 := T.lip _ _ _ _ _ _ b b'
      rw [sub_self, abs_zero, add_zero] at k3
      have k4 := mul_le_mul_of_nonneg_left k3 S.Λ0
      rw [div_mul_eq_mul_div, le_div_iff₀ S.pos]
      linarith only [k1, k2, k4]
  have k1 := key p hp p' hp' ω ω' hω hω'
  have k2 := key p' hp' p hp ω' ω hω' hω
  rw [norm_sub_rev, dist_comm] at k2
  exact abs_le.2 ⟨by linarith only [k1], k2⟩

theorem IsSheet.continuous_comp (T : IsTube U w τ pr E Ψ z' a L B) (S : IsSheet E Ψ z' a q r Λ A φ σ)
    {Z : Type*} [TopologicalSpace Z] {f : Z → V} {g : Z → Ω} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ i, f i ∈ A) (hg : ∀ i, dist (g i) z' ≤ q) : Continuous fun i => σ (f i) (g i) := by
  refine continuous_iff_continuousAt.2 fun i₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Tendsto (fun i => Λ * L / r * (‖f i - f i₀‖ + dist (g i) (g i₀))) (𝓝 i₀) (𝓝 0) := by
    have c1 : Continuous fun i => Λ * L / r * (‖f i - f i₀‖ + dist (g i) (g i₀)) :=
      continuous_const.mul ((cf.sub continuous_const).norm.add (cg.dist continuous_const))
    have k := c1.tendsto i₀
    rwa [sub_self, norm_zero, dist_self, add_zero, mul_zero] at k
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [Real.dist_eq]
    exact S.close T (hf i) (hg i) (hf i₀) (hg i₀)) lim

/-- The lines that meet the set `{φ' ≤ 0 ≤ φ}` in the inner half of the tube. -/
def baseSet (U : Set Y) (w : Y → V) (τ : Y → ℝ) (pr : Y → Ω) (z' : Ω) (a q : ℝ) (φ' φ : Y → ℝ) : Set V :=
  w '' {x | x ∈ U ∧ ‖w x‖ ≤ a / 2 ∧ |τ x| ≤ a / 2 ∧ dist (pr x) z' ≤ q ∧ φ' x ≤ 0 ∧ 0 ≤ φ x}

theorem IsTube.isCompact_baseSet (T : IsTube U w τ pr E Ψ z' a L B) (qa : q ≤ a) (c' : Continuous φ')
    (c : Continuous φ) : IsCompact (baseSet U w τ pr z' a q φ' φ) := by
  have cB := T.compact.isClosed
  have cl : IsClosed (((B ∩ (fun x => ‖w x‖) ⁻¹' Iic (a / 2)) ∩ (B ∩ (fun x => |τ x|) ⁻¹' Iic (a / 2))) ∩
      ((B ∩ (fun x => dist (pr x) z') ⁻¹' Iic q) ∩ ({x | φ' x ≤ 0} ∩ {x | 0 ≤ φ x}))) := by
    refine ((?_ : IsClosed _).inter ?_).inter ((?_ : IsClosed _).inter
      ((isClosed_le c' continuous_const).inter (isClosed_le continuous_const c)))
    · exact ((T.cw.mono T.sub).norm).preimage_isClosed_of_isClosed cB isClosed_Iic
    · exact (continuous_abs.comp_continuousOn (T.ct.mono T.sub)).preimage_isClosed_of_isClosed cB isClosed_Iic
    · have k : ContinuousOn (fun x => dist (pr x) z') B :=
        (continuous_id.dist continuous_const).comp_continuousOn (T.cpr.mono T.sub)
      exact k.preimage_isClosed_of_isClosed cB isClosed_Iic
  have a0 := T.pos
  have e : {x | x ∈ U ∧ ‖w x‖ ≤ a / 2 ∧ |τ x| ≤ a / 2 ∧ dist (pr x) z' ≤ q ∧ φ' x ≤ 0 ∧ 0 ≤ φ x} =
      ((B ∩ (fun x => ‖w x‖) ⁻¹' Iic (a / 2)) ∩ (B ∩ (fun x => |τ x|) ⁻¹' Iic (a / 2))) ∩
      ((B ∩ (fun x => dist (pr x) z') ⁻¹' Iic q) ∩ ({x | φ' x ≤ 0} ∩ {x | 0 ≤ φ x})) := by
    ext x
    constructor
    · rintro ⟨x0, x1, x2, x3, x4, x5⟩
      have xB := (T.mem x x0 (by linarith only [x1, a0]) (by linarith only [x2, a0]) (x3.trans qa)).1
      exact ⟨⟨⟨xB, x1⟩, ⟨xB, x2⟩⟩, ⟨xB, x3⟩, x4, x5⟩
    · rintro ⟨⟨⟨xB, x1⟩, ⟨-, x2⟩⟩, ⟨-, x3⟩, x4, x5⟩
      exact ⟨T.sub xB, x1, x2, x3, x4, x5⟩
  unfold baseSet
  rw [e]
  exact (T.compact.of_isClosed_subset cl fun _ hx => hx.1.1.1).image_of_continuousOn
    (T.cw.mono fun _ hx => T.sub hx.1.1.1)

/-- On a line of the tube both functions have a zero. -/
theorem IsTube.exists_sheets (T : IsTube U w τ pr E Ψ z' a L B) (r0 : 0 < r) (Λ0 : 0 ≤ Λ) (qa : q ≤ a)
    (small : Λ * L / r * (2 * q) ≤ a / 4) (lip' : ∀ x y, |φ' x - φ' y| ≤ Λ * dist x y)
    (lip : ∀ x y, |φ x - φ y| ≤ Λ * dist x y)
    (fall' : ∀ p t t' ω, Box E z' a p t ω → Box E z' a p t' ω → t ≤ t' →
      φ' (Ψ p t' ω) ≤ φ' (Ψ p t ω) - r * (t' - t))
    (fall : ∀ p t t' ω, Box E z' a p t ω → Box E z' a p t' ω → t ≤ t' →
      φ (Ψ p t' ω) ≤ φ (Ψ p t ω) - r * (t' - t))
    (off : ∀ x, φ' x ≠ φ x → x ∈ U ∧ ‖w x‖ < a / 4 ∧ |τ x| < a / 4) :
    ∃ σ' σ : V → Ω → ℝ, IsSheet E Ψ z' a q r Λ (baseSet U w τ pr z' a q φ' φ) φ' σ' ∧
      IsSheet E Ψ z' a q r Λ (baseSet U w τ pr z' a q φ' φ) φ σ := by
  have a0 := T.pos
  have base : ∀ p ∈ baseSet U w τ pr z' a q φ' φ, p ∈ E ∧ ‖p‖ ≤ a := by
    rintro _ ⟨x, ⟨x0, x1, x2, x3, -, -⟩, rfl⟩
    exact ⟨(T.mem x x0 (by linarith only [x1, a0]) (by linarith only [x2, a0]) (x3.trans qa)).2.1,
      by linarith only [x1, a0]⟩
  have small' : Λ * L * (2 * q) ≤ a / 4 * r := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ r0] at small
  -- the signs at the two ends
  have ends : ∀ p ∈ baseSet U w τ pr z' a q φ' φ, ∀ ω, dist ω z' ≤ q →
      (0 ≤ φ' (Ψ p (-(3 * a / 4)) ω) ∧ φ' (Ψ p (3 * a / 4) ω) ≤ 0) ∧
        0 ≤ φ (Ψ p (-(3 * a / 4)) ω) ∧ φ (Ψ p (3 * a / 4) ω) ≤ 0 := by
    intro p hp ω hω
    obtain ⟨pE, pa⟩ := base p hp
    obtain ⟨x, ⟨x0, x1, x2, x3, x4, x5⟩, xp⟩ := hp
    have xm := (T.mem x x0 (by linarith only [x1, a0]) (by linarith only [x2, a0]) (x3.trans qa)).2.2
    rw [xp] at xm
    have a1 : 0 ≤ 3 * a / 4 := by linarith only [a0]
    have u1 : |3 * a / 4| ≤ a := by
      rw [abs_of_nonneg a1]
      linarith only [a0]
    have u2 : |-(3 * a / 4)| ≤ a := by
      rw [abs_neg]
      exact u1
    have b : ∀ s ω', |s| ≤ a → dist ω' z' ≤ q → Box E z' a p s ω' := fun _ _ h1 h2 => ⟨pE, pa, h1, h2.trans qa⟩
    have bx := b (τ x) (pr x) (by linarith only [x2, a0]) x3
    obtain ⟨y1, y2⟩ := abs_le.1 x2
    have dω : dist ω (pr x) ≤ 2 * q := by
      have k := dist_triangle_right ω (pr x) z'
      linarith only [k, hω, x3]
    have move : ∀ s, |s| ≤ a → Λ * dist (Ψ p s ω) (Ψ p s (pr x)) ≤ a / 4 * r := fun s hs => by
      have k := T.lip _ _ _ _ _ _ (b s ω hs hω) (b s (pr x) hs x3)
      rw [sub_self, norm_zero, sub_self, abs_zero, add_zero, zero_add] at k
      have k1 := mul_le_mul_of_nonneg_left k Λ0
      have k2 := mul_le_mul_of_nonneg_left dω (mul_nonneg Λ0 T.L0.le)
      linarith only [k1, k2, small']
    have e1 : φ' (Ψ p (-(3 * a / 4)) ω) = φ (Ψ p (-(3 * a / 4)) ω) := by
      by_contra k
      have k1 := (off _ k).2.2
      rw [(T.coord _ _ _ (b _ ω u2 hω)).2.2.1, abs_neg, abs_of_nonneg a1] at k1
      linarith only [k1, a0]
    have e2 : φ' (Ψ p (3 * a / 4) ω) = φ (Ψ p (3 * a / 4) ω) := by
      by_contra k
      have k1 := (off _ k).2.2
      rw [(T.coord _ _ _ (b _ ω u1 hω)).2.2.1, abs_of_nonneg a1] at k1
      linarith only [k1, a0]
    have f1 := fall p _ _ (pr x) (b _ _ u2 x3) bx (by linarith only [y1, a0])
    have f2 := fall' p _ _ (pr x) bx (b _ _ u1 x3) (by linarith only [y2, a0])
    rw [xm] at f1 f2
    have g1 := (abs_le.1 (lip (Ψ p (-(3 * a / 4)) ω) (Ψ p (-(3 * a / 4)) (pr x)))).1
    have g2 := (abs_le.1 (lip' (Ψ p (3 * a / 4) ω) (Ψ p (3 * a / 4) (pr x)))).2
    have g3 := move _ u2
    have g4 := move _ u1
    have m1 : r * (a / 4) ≤ r * (τ x - -(3 * a / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith only [y1]) r0.le
    have m2 : r * (a / 4) ≤ r * (3 * a / 4 - τ x) := mul_le_mul_of_nonneg_left (by linarith only [y2]) r0.le
    have s1 : 0 ≤ φ (Ψ p (-(3 * a / 4)) ω) := by linarith only [f1, g1, g3, m1, x5]
    have s2 : φ' (Ψ p (3 * a / 4) ω) ≤ 0 := by linarith only [f2, g2, g4, m2, x4]
    exact ⟨⟨by rw [e1]; exact s1, s2⟩, s1, by rw [← e2]; exact s2⟩
  -- a zero of one function
  have one : ∀ ψ : Y → ℝ, (∀ x y, |ψ x - ψ y| ≤ Λ * dist x y) → (∀ p ∈ baseSet U w τ pr z' a q φ' φ, ∀ ω,
      dist ω z' ≤ q → 0 ≤ ψ (Ψ p (-(3 * a / 4)) ω) ∧ ψ (Ψ p (3 * a / 4) ω) ≤ 0) →
      ∃ σ : V → Ω → ℝ, ∀ p ∈ baseSet U w τ pr z' a q φ' φ, ∀ ω, dist ω z' ≤ q →
        |σ p ω| ≤ 3 * a / 4 ∧ ψ (Ψ p (σ p ω) ω) = 0 := by
    intro ψ lψ sψ
    have cψ : Continuous ψ := by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
      rw [Real.dist_eq]
      exact (lψ x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)
    have ex : ∀ (p : V) (ω : Ω), ∃ s : ℝ, p ∈ baseSet U w τ pr z' a q φ' φ → dist ω z' ≤ q →
        |s| ≤ 3 * a / 4 ∧ ψ (Ψ p s ω) = 0 := fun p ω => by
      by_cases hp : p ∈ baseSet U w τ pr z' a q φ' φ
      · by_cases hω : dist ω z' ≤ q
        · obtain ⟨pE, pa⟩ := base p hp
          have cΨ : ContinuousOn (fun s => Ψ p s ω) (Icc (-(3 * a / 4)) (3 * a / 4)) := by
            refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun s hs s' hs' => ?_).continuousOn
            have b : ∀ s ∈ Icc (-(3 * a / 4)) (3 * a / 4), Box E z' a p s ω := fun _ hs =>
              ⟨pE, pa, (abs_le.2 hs).trans (by linarith only [a0]), hω.trans qa⟩
            have k := T.lip _ _ _ _ _ _ (b s hs) (b s' hs')
            rw [sub_self, norm_zero, dist_self, zero_add, add_zero] at k
            rw [Real.dist_eq]
            exact k.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
          have mem : (0 : ℝ) ∈ Icc (ψ (Ψ p (3 * a / 4) ω)) (ψ (Ψ p (-(3 * a / 4)) ω)) :=
            ⟨(sψ p hp ω hω).2, (sψ p hp ω hω).1⟩
          obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' (by linarith only [a0])
            (cψ.comp_continuousOn cΨ) mem
          exact ⟨s, fun _ _ => ⟨abs_le.2 hs, hs'⟩⟩
        · exact ⟨0, fun _ k => absurd k hω⟩
      · exact ⟨0, fun k _ => absurd k hp⟩
    choose σ hσ using ex
    exact ⟨σ, fun p hp ω hω => hσ p ω hp hω⟩
  obtain ⟨σ', z1⟩ := one φ' lip' fun p hp ω hω => (ends p hp ω hω).1
  obtain ⟨σ, z2⟩ := one φ lip fun p hp ω hω => (ends p hp ω hω).2
  exact ⟨σ', σ, ⟨r0, Λ0, qa, base, lip', fall', z1⟩, ⟨r0, Λ0, qa, base, lip, fall, z2⟩⟩

/-! ### The data of the step -/

/-- A tube, a small lens in the sphere, and two functions that are equal off the inner part of the tube. -/
structure IsLensStep {X : Type} [TopologicalSpace X] (U : Set Y) (w : Y → V) (τ : Y → ℝ) (pr : Y → Ω) (E : Set V)
    (Ψ : V → ℝ → Ω → Y) (z' : Ω) (a L : ℝ) (B : Set Y) (W : X → ℝ) (J : X → ℝ → Ω) (H1 H2 : Ω → ℝ)
    (q r Λ : ℝ) (A : Set V) (φ' φ : Y → ℝ) (σ' σ : V → Ω → ℝ) (h1 h2 : Y → ℝ) : Prop where
  T : IsTube U w τ pr E Ψ z' a L B
  I : IsLens W J H1 H2
  S' : IsSheet E Ψ z' a q r Λ A φ' σ'
  S : IsSheet E Ψ z' a q r Λ A φ σ
  lens : ∀ ω, 0 ≤ H1 ω → H2 ω ≤ 0 → dist ω z' ≤ q
  le : ∀ x, φ' x ≤ φ x
  e1 : ∀ x ∈ U, h1 x = H1 (pr x)
  e2 : ∀ x ∈ U, h2 x = H2 (pr x)
  off : ∀ x, φ' x ≠ φ x → x ∈ U ∧ ‖w x‖ < a / 4 ∧ |τ x| < a / 4
  cover : ∀ x ∈ U, ‖w x‖ ≤ a / 2 → |τ x| ≤ a / 2 → dist (pr x) z' ≤ q → φ' x ≤ 0 → 0 ≤ φ x → w x ∈ A
  small : Λ * L / r * (2 * q) ≤ a / 4

variable {X : Type} [TopologicalSpace X] {W : X → ℝ} {J : X → ℝ → Ω} {H1 H2 : Ω → ℝ} {x x' : X} {η η' e : ℝ}

/-- The zeros over the points of one line of the lens. -/
def sec (σ : V → Ω → ℝ) (J : X → ℝ → Ω) (p : V) (x : X) (η : ℝ) : ℝ := σ p (J x η)

/-- The points of the first arc: these are zeros of `φ2`. -/
noncomputable def arcTwo (Ψ : V → ℝ → Ω → Y) (W : X → ℝ) (J : X → ℝ → Ω) (σ' σ : V → Ω → ℝ) (e : ℝ) (p : V)
    (x : X) (t : ℝ) : Y :=
  Ψ p (arcT (sec σ' J p x) (W x) e (t * arcLen (sec σ' J p x) (sec σ J p x) (W x) e))
    (J x (arcH (W x) e (t * arcLen (sec σ' J p x) (sec σ J p x) (W x) e)))

/-- The points of the second arc: these are zeros of `φ1`. -/
noncomputable def arcOne (Ψ : V → ℝ → Ω → Y) (W : X → ℝ) (J : X → ℝ → Ω) (σ' σ : V → Ω → ℝ) (e : ℝ) (p : V)
    (x : X) (t : ℝ) : Y :=
  Ψ p (-arcT (arcOpp (sec σ J p x)) (W x) e
      ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e))
    (J x (-arcH (W x) e ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e)))

/-- The part of the boundary that is not moved. -/
def fixedSet (U : Set Y) (w : Y → V) (τ : Y → ℝ) (a : ℝ) (φ' φ h1 h2 : Y → ℝ) : Set Y :=
  {y | (cut φ' φ h1 y = 0 ∧ cut φ' (cut φ' φ h1) h2 y = 0) ∧
    ((h1 y ≤ 0 ∨ 0 ≤ h2 y) ∨ ¬(y ∈ U ∧ ‖w y‖ < a / 2 ∧ |τ y| < a / 2))}

theorem OnArc.bound {s s' : ℝ → ℝ} {W c t η : ℝ} (h : OnArc s' s W t η) (k' : ∀ η, |η| ≤ W → |s' η| ≤ c)
    (k : ∀ η, |η| ≤ W → |s η| ≤ c) : |t| ≤ c := by
  obtain ⟨h1, h2 | ⟨-, h3, h4⟩⟩ := h
  · rw [h2]
    exact k' η h1
  · have w : |W| ≤ W := (abs_of_nonneg ((abs_nonneg η).trans h1)).le
    exact abs_le.2 ⟨(abs_le.1 (k' W w)).1.trans h3, h4.trans (abs_le.1 (k W w)).2⟩

theorem ArcsMeet.eq {Y V Ω X : Type} {Ψ : V → ℝ → Ω → Y} {W : X → ℝ} {J : X → ℝ → Ω} {σ' σ : V → Ω → ℝ} {p : V}
    {x : X} {e t : ℝ} (h : ArcsMeet (sec σ' J p x) (sec σ J p x) (W x) e t) :
    arcOne Ψ W J σ' σ e p x t = arcTwo Ψ W J σ' σ e p x t := by
  obtain ⟨h1, h2⟩ := h
  unfold arcOne arcTwo
  rw [h1, h2]

section Step

variable (M : IsLensStep U w τ pr E Ψ z' a L B W J H1 H2 q r Λ A φ' φ σ' σ h1 h2)
include M

theorem IsLensStep.at_lens (hη : |η| ≤ W x) : dist (J x η) z' ≤ q ∧ 0 ≤ H1 (J x η) ∧ H2 (J x η) ≤ 0 := by
  have k := (M.I.range (J x η)).2 ⟨x, η, hη, rfl⟩
  exact ⟨M.lens _ k.1 k.2, k⟩

/-- The coordinates and the values of `h1` and `h2` at a point over the lens. -/
theorem IsLensStep.value (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a) :
    (Ψ p t (J x η) ∈ U ∧ w (Ψ p t (J x η)) = p ∧ τ (Ψ p t (J x η)) = t ∧ pr (Ψ p t (J x η)) = J x η) ∧
      h1 (Ψ p t (J x η)) = H1 (J x η) ∧ h2 (Ψ p t (J x η)) = H2 (J x η) := by
  obtain ⟨c1, c2, c3, c4⟩ := M.T.coord _ _ _ (M.S.box hp (M.at_lens hη).1 ht)
  have c0 := M.T.sub c1
  exact ⟨⟨c0, c2, c3, c4⟩, by rw [M.e1 _ c0, c4], by rw [M.e2 _ c0, c4]⟩

theorem IsLensStep.inj (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a) (hp' : p' ∈ A) (hη' : |η'| ≤ W x')
    (ht' : |t'| ≤ a) (h : Ψ p t (J x η) = Ψ p' t' (J x' η')) : p = p' ∧ t = t' ∧ x = x' ∧ η = η' := by
  obtain ⟨-, a1, a2, a3⟩ := (M.value hp hη ht).1
  obtain ⟨-, b1, b2, b3⟩ := (M.value hp' hη' ht').1
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, M.I.inj _ _ _ _ hη hη' (a3.symm.trans b3)⟩

theorem IsLensStep.sec_le (hp : p ∈ A) (hη : |η| ≤ W x) : sec σ' J p x η ≤ sec σ J p x η := by
  have d := (M.at_lens hη).1
  have k := M.S.bound hp d
  refine (M.S'.nonpos_iff hp d k).1 ((M.le _).trans ?_)
  exact (M.S.zero p hp _ d).2.le

/-- Over the lens, the zeros of `φ2` form the first arc. -/
theorem IsLensStep.arc2 (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a) :
    cut φ' (cut φ' φ h1) h2 (Ψ p t (J x η)) = 0 ↔ OnArc (sec σ' J p x) (sec σ J p x) (W x) t η := by
  obtain ⟨d, u0, v0⟩ := M.at_lens hη
  obtain ⟨-, c1, c2⟩ := M.value hp hη ht
  have k : cut φ' (cut φ' φ h1) h2 (Ψ p t (J x η)) = 0 ↔ φ' (Ψ p t (J x η)) = 0 ∨
      (h2 (Ψ p t (J x η)) = 0 ∧ φ' (Ψ p t (J x η)) ≤ 0 ∧ 0 ≤ φ (Ψ p t (J x η))) :=
    cut2_zero (M.le _) (by rw [c1]; exact u0) (by rw [c2]; exact v0)
  rw [k, M.S'.zero_iff hp d ht, M.S'.nonpos_iff hp d ht, M.S.nonneg_iff hp d ht, c2, M.I.high x η hη]
  constructor
  · rintro (h | ⟨h, h3, h4⟩)
    · exact ⟨hη, Or.inl h⟩
    · rw [h] at h3 h4
      exact ⟨hη, Or.inr ⟨h, h3, h4⟩⟩
  · rintro ⟨-, h | ⟨h, h3, h4⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_, ?_⟩
      · rw [h]
        exact h3
      · rw [h]
        exact h4

/-- Over the lens, the zeros of `φ1` form the second arc. -/
theorem IsLensStep.arc1 (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a) :
    cut φ' φ h1 (Ψ p t (J x η)) = 0 ↔
      OnArc (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) (-t) (-η) := by
  obtain ⟨d, u0, -⟩ := M.at_lens hη
  obtain ⟨-, c1, -⟩ := M.value hp hη ht
  have k : cut φ' φ h1 (Ψ p t (J x η)) = 0 ↔ φ (Ψ p t (J x η)) = 0 ∨
      (h1 (Ψ p t (J x η)) = 0 ∧ φ' (Ψ p t (J x η)) ≤ 0 ∧ 0 ≤ φ (Ψ p t (J x η))) :=
    cut1_zero (M.le _) (by rw [c1]; exact u0)
  have e3 : arcOpp (sec σ J p x) (-η) = -σ p (J x η) := by
    unfold arcOpp sec
    rw [neg_neg]
  rw [k, M.S.zero_iff hp d ht, M.S'.nonpos_iff hp d ht, M.S.nonneg_iff hp d ht, c1, M.I.low x η hη]
  have hη' : |-η| ≤ W x := by
    rw [abs_neg]
    exact hη
  constructor
  · rintro (h | ⟨h, h3, h4⟩)
    · exact ⟨hη', Or.inl (by rw [e3, h])⟩
    · rw [h] at h3 h4
      exact ⟨hη', Or.inr ⟨by rw [h, neg_neg], neg_le_neg h4, neg_le_neg h3⟩⟩
  · rintro ⟨-, h | ⟨h, h3, h4⟩⟩
    · exact Or.inl (neg_injective (h.trans e3))
    · have h' : η = -W x := by rw [← h, neg_neg]
      refine Or.inr ⟨h', ?_, ?_⟩
      · rw [h']
        exact neg_le_neg_iff.1 h4
      · rw [h']
        exact neg_le_neg_iff.1 h3

theorem IsLensStep.end_mem : |W x| ≤ W x ∧ |-W x| ≤ W x := by
  have k := (abs_of_nonneg (M.I.nonneg x)).le
  exact ⟨k, by rw [abs_neg]; exact k⟩

/-- The point of the first arc with the parameter `t`. -/
theorem IsLensStep.on2 (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    OnArc (sec σ' J p x) (sec σ J p x) (W x)
      (arcT (sec σ' J p x) (W x) e (t * arcLen (sec σ' J p x) (sec σ J p x) (W x) e))
      (arcH (W x) e (t * arcLen (sec σ' J p x) (sec σ J p x) (W x) e)) :=
  onArc_pos e0 (M.I.nonneg x) (M.sec_le hp M.end_mem.1) t0 t1

/-- The point of the second arc with the parameter `t`. -/
theorem IsLensStep.on1 (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    OnArc (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x)
      (arcT (arcOpp (sec σ J p x)) (W x) e
        ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e))
      (arcH (W x) e ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e)) :=
  onArc_pos e0 (M.I.nonneg x) (neg_le_neg (M.sec_le hp M.end_mem.2)) (by linarith only [t1])
    (by linarith only [t0])

theorem IsLensStep.bound2 (hp : p ∈ A) (h : OnArc (sec σ' J p x) (sec σ J p x) (W x) t η) : |t| ≤ a :=
  h.bound (fun _ k => M.S'.bound hp (M.at_lens k).1) fun _ k => M.S.bound hp (M.at_lens k).1

theorem IsLensStep.bound1 (hp : p ∈ A)
    (h : OnArc (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) t η) : |t| ≤ a := by
  refine h.bound (fun ζ k => ?_) fun ζ k => ?_
  · show |-σ p (J x (-ζ))| ≤ a
    rw [abs_neg]
    exact M.S.bound hp (M.at_lens (by rw [abs_neg]; exact k)).1
  · show |-σ' p (J x (-ζ))| ≤ a
    rw [abs_neg]
    exact M.S'.bound hp (M.at_lens (by rw [abs_neg]; exact k)).1

/-- If a line has a point off the inner part of the tube between the two zeros, then the two functions have the same
zeros on all lines that are near this one. -/
theorem IsLensStep.flat (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a) (k' : φ' (Ψ p t (J x η)) ≤ 0)
    (k : 0 ≤ φ (Ψ p t (J x η))) (hG : ¬(‖p‖ < a / 2 ∧ |t| < a / 2)) :
    ∀ ζ, |ζ| ≤ W x → sec σ' J p x ζ = sec σ J p x ζ := by
  intro ζ hζ
  have a0 := M.T.pos
  have d := (M.at_lens hη).1
  have d' := (M.at_lens hζ).1
  have b := M.S.bound hp d'
  obtain ⟨⟨-, c2, c3, -⟩, -⟩ := M.value hp hζ b
  have c3' := (M.value hp hη ht).1.2.2.1
  have e : φ' (Ψ p (σ p (J x ζ)) (J x ζ)) = φ (Ψ p (σ p (J x ζ)) (J x ζ)) := by
    by_contra q1
    obtain ⟨-, f1, f2⟩ := M.off _ q1
    rw [c2] at f1
    rw [c3] at f2
    have t2 : a / 2 ≤ |t| := not_lt.1 fun q2 => hG ⟨by linarith only [f1, a0], q2⟩
    have e' : φ' (Ψ p t (J x η)) = φ (Ψ p t (J x η)) := by
      by_contra q3
      have f3 := (M.off _ q3).2.2
      rw [c3'] at f3
      linarith only [f3, t2, a0]
    have t3 : t = σ p (J x η) := (M.S.zero_iff hp d ht).1 (le_antisymm (e'.symm.le.trans k') k)
    have cl := M.S.close M.T hp d hp d'
    rw [← t3, sub_self, norm_zero, zero_add] at cl
    have dd := dist_triangle_right (J x η) (J x ζ) z'
    have m := mul_le_mul_of_nonneg_left (show dist (J x η) (J x ζ) ≤ 2 * q by linarith only [dd, d, d'])
      (div_nonneg (mul_nonneg M.S.Λ0 M.T.L0.le) M.S.pos.le)
    have tr := abs_sub_abs_le_abs_sub t (σ p (J x ζ))
    have sm := M.small
    linarith only [cl, m, tr, sm, f2, t2]
  exact ((M.S'.zero_iff hp d' b).1 (e.trans (M.S.zero p hp _ d').2)).symm

/-- At a point that is not moved the two arcs meet for a simple reason. -/
theorem IsLensStep.fixed (hp : p ∈ A) (hη : |η| ≤ W x) (ht : |t| ≤ a)
    (hC : Ψ p t (J x η) ∈ fixedSet U w τ a φ' φ h1 h2) :
    (∀ ζ, |ζ| ≤ W x → sec σ' J p x ζ = sec σ J p x ζ) ∨
      ((η = W x ∨ η = -W x) ∧ OnArc (sec σ' J p x) (sec σ J p x) (W x) t η ∧
        OnArc (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) (-t) (-η)) := by
  obtain ⟨⟨z1, z2⟩, h⟩ := hC
  have o2 := (M.arc2 hp hη ht).1 z2
  have o1 := (M.arc1 hp hη ht).1 z1
  obtain ⟨-, u0, v0⟩ := M.at_lens hη
  obtain ⟨⟨c0, c2, c3, -⟩, d1, d2⟩ := M.value hp hη ht
  rcases h with (h | h) | h
  · rw [d1] at h
    exact Or.inr ⟨Or.inr ((M.I.low x η hη).1 (le_antisymm h u0)), o2, o1⟩
  · rw [d2] at h
    exact Or.inr ⟨Or.inl ((M.I.high x η hη).1 (le_antisymm v0 h)), o2, o1⟩
  · rw [c2, c3] at h
    refine Or.inl (M.flat hp hη ht ?_ ?_ fun k => h ⟨c0, k⟩)
    · exact (le_cut M.le _).trans z1.le
    · exact z1.symm.le.trans (cut_le _)

/-- A zero is not moved, or it is a point over the lens. -/
theorem IsLensStep.split {y : Y} (h : cut φ' (cut φ' φ h1) h2 y = 0 ∨ cut φ' φ h1 y = 0) :
    y ∈ fixedSet U w τ a φ' φ h1 h2 ∨ ∃ p ∈ A, ∃ x η t, |η| ≤ W x ∧ |t| ≤ a ∧ Ψ p t (J x η) = y := by
  have a0 := M.T.pos
  have l1 : cut φ' φ h1 y ≤ φ y := cut_le y
  have l2 : φ' y ≤ cut φ' φ h1 y := le_cut M.le y
  have l3 : cut φ' (cut φ' φ h1) h2 y ≤ cut φ' φ h1 y := cut_le y
  have l4 : φ' y ≤ cut φ' (cut φ' φ h1) h2 y := le_cut (le_cut M.le) y
  by_cases out : h1 y < 0 ∨ 0 < h2 y
  · have k : cut φ' (cut φ' φ h1) h2 y = 0 ↔ cut φ' φ h1 y = 0 := cut_out out
    have z1 : cut φ' φ h1 y = 0 := h.elim k.1 id
    exact Or.inl ⟨⟨z1, k.2 z1⟩, Or.inl (out.imp le_of_lt le_of_lt)⟩
  · obtain ⟨o1, o2⟩ := not_or.1 out
    have u0 := not_lt.1 o1
    have v0 := not_lt.1 o2
    by_cases hG : y ∈ U ∧ ‖w y‖ < a / 2 ∧ |τ y| < a / 2
    · obtain ⟨y0, y1, y2⟩ := hG
      rw [M.e1 y y0] at u0
      rw [M.e2 y y0] at v0
      have d := M.lens _ u0 v0
      have s : φ' y ≤ 0 ∧ 0 ≤ φ y := by
        rcases h with h | h
        · exact ⟨by linarith only [h, l4], by linarith only [h, l3, l1]⟩
        · exact ⟨by linarith only [h, l2], by linarith only [h, l1]⟩
      obtain ⟨x, η, hη, hJ⟩ := (M.I.range (pr y)).1 ⟨u0, v0⟩
      refine Or.inr ⟨w y, M.cover y y0 y1.le y2.le d s.1 s.2, x, η, τ y, hη, by linarith only [y2, a0], ?_⟩
      rw [hJ]
      exact (M.T.mem y y0 (by linarith only [y1, a0]) (by linarith only [y2, a0]) (d.trans M.S.le)).2.2
    · have e : φ' y = φ y := by
        by_contra k
        obtain ⟨k0, k1, k2⟩ := M.off y k
        exact hG ⟨k0, by linarith only [k1, a0], by linarith only [k2, a0]⟩
      have z : cut φ' φ h1 y = 0 ∧ cut φ' (cut φ' φ h1) h2 y = 0 := by
        rcases h with h | h
        · exact ⟨by linarith only [h, l3, l1, l4, e], h⟩
        · exact ⟨h, by linarith only [h, l3, l1, l2, l4, e]⟩
      exact Or.inl ⟨z, Or.inr hG⟩

theorem IsLensStep.mem2 (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    cut φ' (cut φ' φ h1) h2 (arcTwo Ψ W J σ' σ e p x t) = 0 := by
  have o := M.on2 (x := x) e0 hp t0 t1
  exact (M.arc2 hp o.1 (M.bound2 hp o)).2 o

theorem IsLensStep.neg1 (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |-arcH (W x) e ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e)| ≤ W x ∧
      |-arcT (arcOpp (sec σ J p x)) (W x) e
        ((1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e)| ≤ a := by
  have o := M.on1 (x := x) e0 hp t0 t1
  rw [abs_neg, abs_neg]
  exact ⟨o.1, M.bound1 hp o⟩

theorem IsLensStep.mem1 (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    cut φ' φ h1 (arcOne Ψ W J σ' σ e p x t) = 0 := by
  obtain ⟨n1, n2⟩ := M.neg1 (x := x) e0 hp t0 t1
  refine (M.arc1 hp n1 n2).2 ?_
  rw [neg_neg, neg_neg]
  exact M.on1 e0 hp t0 t1

/-- The points that are not moved. -/
theorem IsLensStep.fix (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : arcTwo Ψ W J σ' σ e p x t ∈ fixedSet U w τ a φ' φ h1 h2 ∨
      arcOne Ψ W J σ' σ e p x t ∈ fixedSet U w τ a φ' φ h1 h2) :
    arcOne Ψ W J σ' σ e p x t = arcTwo Ψ W J σ' σ e p x t := by
  have W0 := M.I.nonneg x
  obtain ⟨w1, w2⟩ := M.end_mem (x := x)
  have w3 : |(- -W x)| ≤ W x := by
    rw [neg_neg]
    exact w1
  rcases h with h | h
  · have o := M.on2 (x := x) e0 hp t0 t1
    rcases M.fixed hp o.1 (M.bound2 hp o) h with k | ⟨k, -, k1⟩
    · exact (arcsMeet_of_eq e0 W0 t0 t1 k).eq
    · exact (arcsMeet_of_end e0 W0 t0 t1 (M.sec_le hp w1) (M.sec_le hp w2) k1 k).eq
  · obtain ⟨n1, n2⟩ := M.neg1 (x := x) e0 hp t0 t1
    rcases M.fixed hp n1 n2 h with k | ⟨k, k1, -⟩
    · exact (arcsMeet_of_eq e0 W0 t0 t1 k).eq
    · have g : ArcsMeet (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e (1 - t) := by
        refine arcsMeet_of_end e0 W0 (by linarith only [t1]) (by linarith only [t0])
          (neg_le_neg (M.sec_le hp w2)) (neg_le_neg (M.sec_le hp w3)) ?_ ?_
        · rw [arcOpp_arcOpp, arcOpp_arcOpp]
          exact k1
        · rcases k with k | k
          · exact Or.inr (neg_eq_iff_eq_neg.1 k)
          · exact Or.inl (neg_injective k)
      exact g.symm.eq

/-- Both arcs identify the same parameters. -/
theorem IsLensStep.ker (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hp' : p' ∈ A) (t0' : 0 ≤ t')
    (t1' : t' ≤ 1) : arcTwo Ψ W J σ' σ e p x t = arcTwo Ψ W J σ' σ e p' x' t' ↔
      arcOne Ψ W J σ' σ e p x t = arcOne Ψ W J σ' σ e p' x' t' := by
  constructor
  · intro h
    have o := M.on2 (x := x) e0 hp t0 t1
    have o' := M.on2 (x := x') e0 hp' t0' t1'
    obtain ⟨rfl, k1, rfl, k2⟩ := M.inj hp o.1 (M.bound2 hp o) hp' o'.1 (M.bound2 hp' o') h
    have i := arc_inv (s' := sec σ' J p x) (W := W x)
      (r := t * arcLen (sec σ' J p x) (sec σ J p x) (W x) e) e0
    have i' := arc_inv (s' := sec σ' J p x) (W := W x)
      (r := t' * arcLen (sec σ' J p x) (sec σ J p x) (W x) e) e0
    rw [k1, k2, i'] at i
    have j := arc_ker e0 (M.I.nonneg x) (M.sec_le hp M.end_mem.1) i.symm
    unfold arcOne
    rw [j]
  · intro h
    obtain ⟨n1, n2⟩ := M.neg1 (x := x) e0 hp t0 t1
    obtain ⟨n1', n2'⟩ := M.neg1 (x := x') e0 hp' t0' t1'
    obtain ⟨rfl, k1, rfl, k2⟩ := M.inj hp n1 n2 hp' n1' n2' h
    have i := arc_inv (s' := arcOpp (sec σ J p x)) (W := W x)
      (r := (1 - t) * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e) e0
    have i' := arc_inv (s' := arcOpp (sec σ J p x)) (W := W x)
      (r := (1 - t') * arcLen (arcOpp (sec σ J p x)) (arcOpp (sec σ' J p x)) (W x) e) e0
    rw [neg_injective k1, neg_injective k2, i'] at i
    have j := arc_ker (s' := arcOpp (sec σ J p x)) (s := arcOpp (sec σ' J p x)) e0 (M.I.nonneg x)
      (neg_le_neg (M.sec_le hp M.end_mem.2)) i.symm
    rw [arcOpp_arcOpp, arcOpp_arcOpp, sub_sub_cancel, sub_sub_cancel] at j
    unfold arcTwo
    rw [j]

/-- Points with the same parameters are close. -/
theorem IsLensStep.err (e0 : 0 < e) (hp : p ∈ A) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    dist (arcTwo Ψ W J σ' σ e p x t) (arcOne Ψ W J σ' σ e p x t) ≤
      L * (4 * (Λ * L / r * (2 * q)) + 6 * e + 2 * q) := by
  have o := M.on2 (x := x) e0 hp t0 t1
  obtain ⟨n1, n2⟩ := M.neg1 (x := x) e0 hp t0 t1
  obtain ⟨w1, w2⟩ := M.end_mem (x := x)
  have cst : 0 ≤ Λ * L / r := div_nonneg (mul_nonneg M.S.Λ0 M.T.L0.le) M.S.pos.le
  have dd : ∀ η η', |η| ≤ W x → |η'| ≤ W x → dist (J x η) (J x η') ≤ 2 * q := fun η η' h h' => by
    have k := dist_triangle_right (J x η) (J x η') z'
    have k1 := (M.at_lens h).1
    have k2 := (M.at_lens h').1
    linarith only [k, k1, k2]
  have q0 : 0 ≤ 2 * q := dist_nonneg.trans (dd _ _ w1 w1)
  have osc' : ∀ η η', |η| ≤ W x → |η'| ≤ W x → |sec σ' J p x η - sec σ' J p x η'| ≤ Λ * L / r * (2 * q) :=
    fun η η' h h' => by
      have k := M.S'.close M.T hp (M.at_lens h).1 hp (M.at_lens h').1
      rw [sub_self, norm_zero, zero_add] at k
      exact k.trans (mul_le_mul_of_nonneg_left (dd η η' h h') cst)
  have osc : ∀ η η', |η| ≤ W x → |η'| ≤ W x → |sec σ J p x η - sec σ J p x η'| ≤ Λ * L / r * (2 * q) :=
    fun η η' h h' => by
      have k := M.S.close M.T hp (M.at_lens h).1 hp (M.at_lens h').1
      rw [sub_self, norm_zero, zero_add] at k
      exact k.trans (mul_le_mul_of_nonneg_left (dd η η' h h') cst)
  have k1 := arc_err e0 (M.I.nonneg x) t0 t1 (mul_nonneg cst q0) (M.sec_le hp w1) (M.sec_le hp w2) osc' osc
  have k2 := M.T.lip _ _ _ _ _ _ (M.S.box hp (M.at_lens o.1).1 (M.bound2 hp o))
    (M.S.box hp (M.at_lens n1).1 n2)
  rw [sub_self, norm_zero, zero_add, sub_neg_eq_add] at k2
  have k3 := dd _ _ o.1 n1
  have k4 : e * W x ≤ e := mul_le_of_le_one_right e0.le (M.I.le_one x)
  exact k2.trans (mul_le_mul_of_nonneg_left (by linarith only [k1, k3, k4]) M.T.L0.le)

theorem IsLensStep.isClosed_fixedSet (c' : Continuous φ') (c : Continuous φ) (c1 : Continuous h1)
    (c2 : Continuous h2) : IsClosed (fixedSet U w τ a φ' φ h1 h2) := by
  have d1 : Continuous (cut φ' φ h1) := c.min (c'.max c1)
  have d2 : Continuous (cut φ' (cut φ' φ h1) h2) := d1.min (c'.max c2)
  have op : IsOpen {y | y ∈ U ∧ ‖w y‖ < a / 2 ∧ |τ y| < a / 2} := by
    have o1 := M.T.cw.norm.isOpen_inter_preimage M.T.isOpen (isOpen_Iio (a := a / 2))
    have o2 := (continuous_abs.comp_continuousOn M.T.ct).isOpen_inter_preimage M.T.isOpen
      (isOpen_Iio (a := a / 2))
    have e : {y | y ∈ U ∧ ‖w y‖ < a / 2 ∧ |τ y| < a / 2} =
        (U ∩ (fun y => ‖w y‖) ⁻¹' Iio (a / 2)) ∩ (U ∩ (abs ∘ τ) ⁻¹' Iio (a / 2)) := by
      ext y
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    rw [e]
    exact o1.inter o2
  exact ((isClosed_eq d1 continuous_const).inter (isClosed_eq d2 continuous_const)).inter
    (((isClosed_le c1 continuous_const).union (isClosed_le continuous_const c2)).union op.isClosed_compl)

/-- The points of the arcs depend continuously on the parameters. -/
theorem IsLensStep.continuous_arcs (e0 : 0 < e) :
    (Continuous fun i : A × X × Icc (0 : ℝ) 1 => arcTwo Ψ W J σ' σ e i.1 i.2.1 i.2.2) ∧
      Continuous fun i : A × X × Icc (0 : ℝ) 1 => arcOne Ψ W J σ' σ e i.1 i.2.1 i.2.2 := by
  have cp : Continuous fun i : A × X × Icc (0 : ℝ) 1 => (i.1 : V) := continuous_subtype_val.comp continuous_fst
  have cx : Continuous fun i : A × X × Icc (0 : ℝ) 1 => i.2.1 := continuous_fst.comp continuous_snd
  have ct : Continuous fun i : A × X × Icc (0 : ℝ) 1 => (i.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have cW : Continuous fun i : A × X × Icc (0 : ℝ) 1 => W i.2.1 := M.I.cont.comp cx
  have cJ : ∀ f : A × X × Icc (0 : ℝ) 1 → ℝ, Continuous f → (∀ i, |f i| ≤ W i.2.1) →
      Continuous fun i => J i.2.1 (f i) := fun _ cf hf => M.I.contJ.comp_continuous (cx.prodMk cf) hf
  have cS' : ∀ f : A × X × Icc (0 : ℝ) 1 → ℝ, Continuous f → (∀ i, |f i| ≤ W i.2.1) →
      Continuous fun i => sec σ' J i.1 i.2.1 (f i) := fun f cf hf =>
    M.S'.continuous_comp M.T cp (cJ f cf hf) (fun i => i.1.2) fun i => (M.at_lens (hf i)).1
  have cS : ∀ f : A × X × Icc (0 : ℝ) 1 → ℝ, Continuous f → (∀ i, |f i| ≤ W i.2.1) →
      Continuous fun i => sec σ J i.1 i.2.1 (f i) := fun f cf hf =>
    M.S.continuous_comp M.T cp (cJ f cf hf) (fun i => i.1.2) fun i => (M.at_lens (hf i)).1
  have flip : ∀ f : A × X × Icc (0 : ℝ) 1 → ℝ, (∀ i, |f i| ≤ W i.2.1) → ∀ i, |-f i| ≤ W i.2.1 :=
    fun _ hf i => by
      rw [abs_neg]
      exact hf i
  constructor
  · obtain ⟨k1, k2⟩ := continuous_circleArc cW (fun _ => M.I.nonneg _) ct (fun i => i.2.2.2.1) e0
      (s' := fun i => sec σ' J i.1 i.2.1) (s := fun i => sec σ J i.1 i.2.1) cS' cS
      fun i => M.sec_le i.1.2 M.end_mem.1
    have o := fun i : A × X × Icc (0 : ℝ) 1 => M.on2 (x := i.2.1) e0 i.1.2 i.2.2.2.1 i.2.2.2.2
    exact M.T.continuous_comp cp k2 (cJ _ k1 fun i => (o i).1) fun i =>
      M.S.box i.1.2 (M.at_lens (o i).1).1 (M.bound2 i.1.2 (o i))
  · obtain ⟨k1, k2⟩ := continuous_circleArc cW (fun _ => M.I.nonneg _) (continuous_const.sub ct)
      (fun i => sub_nonneg.2 i.2.2.2.2) e0 (s' := fun i => arcOpp (sec σ J i.1 i.2.1))
      (s := fun i => arcOpp (sec σ' J i.1 i.2.1)) (fun f cf hf => (cS _ cf.neg (flip f hf)).neg)
      (fun f cf hf => (cS' _ cf.neg (flip f hf)).neg)
      fun i => neg_le_neg (M.sec_le i.1.2 M.end_mem.2)
    have n := fun i : A × X × Icc (0 : ℝ) 1 => M.neg1 (x := i.2.1) e0 i.1.2 i.2.2.2.1 i.2.2.2.2
    exact M.T.continuous_comp cp k2.neg (cJ _ k1.neg fun i => (n i).1) fun i =>
      M.S.box i.1.2 (M.at_lens (n i).1).1 (n i).2

/-- THE STEP ACROSS THE LENS. -/
theorem isGood_lens [CompactSpace X] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {κ δ ε : ℝ} (h : IsRadial o R c)
    (κ0 : 0 < κ) (δ0 : 0 ≤ δ) (e0 : 0 < e) (cA : IsCompact A) (c1 : Continuous h1) (c2 : Continuous h2)
    (b1 : IsBody o R c κ Λ (cut φ' φ h1)) (b2 : IsBody o R c κ Λ (cut φ' (cut φ' φ h1) h2)) (c' : Continuous φ')
    (cφ : Continuous φ) (hε : (1 + Λ / κ) * (L * (4 * (Λ * L / r * (2 * q)) + 6 * e + 2 * q)) ≤ ε)
    (ε0 : 0 ≤ ε) : IsGood o c δ ε (cut φ' (cut φ' φ h1) h2) (cut φ' φ h1) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 cA
  have Λ0 := M.S.Λ0
  obtain ⟨k1, k2⟩ := M.continuous_arcs e0
  refine isGood_of_param h κ0 Λ0 ε0 b1 k1 k2 (fun i j => ?_) (M.isClosed_fixedSet c' cφ c1 c2)
    (fun y => ⟨fun hy => ?_, ?_⟩) (fun y => ⟨fun hy => ?_, ?_⟩) (fun i hi => ?_) fun i s hs => ?_
  · exact M.ker e0 i.1.2 i.2.2.2.1 i.2.2.2.2 j.1.2 j.2.2.2.1 j.2.2.2.2
  · rcases M.split (Or.inl hy) with k | ⟨p, hp, x, η, t, hη, ht, rfl⟩
    · exact Or.inl k
    · obtain ⟨t', t0, t1, a1, a2⟩ := arc_surj e0 (M.I.nonneg x) (M.sec_le hp M.end_mem.1)
        ((M.arc2 hp hη ht).1 hy)
      refine Or.inr ⟨(⟨p, hp⟩, x, ⟨t', t0, t1⟩), ?_⟩
      show arcTwo Ψ W J σ' σ e p x t' = Ψ p t (J x η)
      unfold arcTwo
      rw [a1, a2]
  · rintro (k | ⟨i, rfl⟩)
    · exact k.1.2
    · exact M.mem2 e0 i.1.2 i.2.2.2.1 i.2.2.2.2
  · rcases M.split (Or.inr hy) with k | ⟨p, hp, x, η, t, hη, ht, rfl⟩
    · exact Or.inl k
    · obtain ⟨t', t0, t1, a1, a2⟩ := arc_surj (s' := arcOpp (sec σ J p x)) (s := arcOpp (sec σ' J p x)) e0
        (M.I.nonneg x) (neg_le_neg (M.sec_le hp M.end_mem.2)) ((M.arc1 hp hη ht).1 hy)
      refine Or.inr ⟨(⟨p, hp⟩, x, ⟨1 - t', by linarith only [t1], by linarith only [t0]⟩), ?_⟩
      show arcOne Ψ W J σ' σ e p x (1 - t') = Ψ p t (J x η)
      unfold arcOne
      rw [sub_sub_cancel, a1, a2, neg_neg, neg_neg]
  · rintro (k | ⟨i, rfl⟩)
    · exact k.1.1
    · exact M.mem1 e0 i.1.2 i.2.2.2.1 i.2.2.2.2
  · exact M.fix e0 i.1.2 i.2.2.2.1 i.2.2.2.2 hi
  · have z1 := M.mem1 (x := i.2.1) e0 i.1.2 i.2.2.2.1 i.2.2.2.2
    have z2 := M.mem2 (x := i.2.1) e0 i.1.2 i.2.2.2.1 i.2.2.2.2
    have a1 := b1.dist_hit_le h κ0 Λ0 (b2.inside _ z2.le) z1 hs
    have a2 := mul_le_mul_of_nonneg_left (M.err (x := i.2.1) e0 i.1.2 i.2.2.2.1 i.2.2.2.2)
      (add_nonneg zero_le_one (div_nonneg Λ0 κ0.le) : 0 ≤ 1 + Λ / κ)
    have a3 := mul_nonneg δ0 hs.1
    linarith only [a1, a2, a3, hε]

end Step

end SmoothCAT

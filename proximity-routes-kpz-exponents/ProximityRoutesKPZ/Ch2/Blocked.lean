/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.LocalErrors
public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Law
public import ProximityRoutesKPZ.Measurability

/-!
# Chapter 2, §2: localized segment costs

`locCost` is the route length from `x` to `x + s`, truncated at `M`, and equal to `M` when the grid
around `x` has a hole. It is decided by the points of a disc around `x`, so costs of segments which
are far apart are independent.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real ProbabilityTheory
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
  ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V V' : Set ℂ} {x : ℂ} {s M : ℝ}

/-- The cell at offset `i` from the cell of `x`. -/
noncomputable def cellAt (x : ℂ) (i : ℤ × ℤ) : ℤ × ℤ := (⌊x.re⌋ + i.1, ⌊x.im⌋ + i.2)

/-- All cells of the square of half side `n` around `x` are occupied at scale `σ`. -/
def AllOcc (V : Set ℂ) (x : ℂ) (n : ℕ) (σ : ℝ) : Prop := ∀ i ∈ box n, Occ V (cellAt x i) σ

/-- The route length from `x` to `y`, truncated at `M`. -/
noncomputable def cut (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x y : ℂ) (M : ℝ) : ℝ :=
  sInf (insert M (pathLength '' {l | Connects E V (nearest V x) (nearest V y) l}))

open scoped Classical in
/-- The localized cost. -/
noncomputable def locCost (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x y : ℂ) (M : ℝ) (n : ℕ)
    (σ : ℝ) : ℝ := if AllOcc V x n σ then cut E V x y M else M

lemma cut_bdd (hM : 0 ≤ M) (x y : ℂ) :
    BddBelow (insert M (pathLength '' {l | Connects E V (nearest V x) (nearest V y) l})) :=
  ⟨0, by
    rintro _ (rfl | ⟨l, -, rfl⟩)
    exacts [hM, pathLength_nonneg l]⟩

lemma cut_le (hM : 0 ≤ M) (x y : ℂ) : cut E V x y M ≤ M :=
  csInf_le (cut_bdd hM x y) (mem_insert _ _)

lemma cut_nonneg (hM : 0 ≤ M) (x y : ℂ) : 0 ≤ cut E V x y M :=
  le_csInf ⟨M, mem_insert _ _⟩ (by
    rintro _ (rfl | ⟨l, -, rfl⟩)
    exacts [hM, pathLength_nonneg l])

lemma locCost_nonneg (hM : 0 ≤ M) (x y : ℂ) (n : ℕ) (σ : ℝ) : 0 ≤ locCost E V x y M n σ := by
  unfold locCost
  split
  exacts [cut_nonneg hM x y, hM]

lemma locCost_le (hM : 0 ≤ M) (x y : ℂ) (n : ℕ) (σ : ℝ) : locCost E V x y M n σ ≤ M := by
  unfold locCost
  split
  exacts [cut_le hM x y, le_rfl]

/-! ### Locality -/

lemma dist_xc_cellAt {n : ℕ} {i : ℤ × ℤ} (hi : i ∈ box n) (x : ℂ) :
    dist (xc (cellAt x i)) x ≤ 2 * n + 4 := by
  rw [sqr, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
  have key : ∀ (k : ℤ) (t : ℝ), -(n : ℤ) ≤ k → k ≤ n →
      |((⌊t⌋ + k : ℤ) : ℝ) + 1 / 2 - t| ≤ n + 2 := by
    intro k t h1 h2
    have a : -(n : ℝ) ≤ k := by exact_mod_cast h1
    have b : (k : ℝ) ≤ n := by exact_mod_cast h2
    have c := Int.floor_le t
    have d := Int.lt_floor_add_one t
    rw [abs_le]
    push_cast
    constructor <;> linarith
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := key i.1 x.re hi.1.1 hi.1.2
  have h2 := key i.2 x.im hi.2.1 hi.2.2
  have e1 : (xc (cellAt x i) - x).re = ((⌊x.re⌋ + i.1 : ℤ) : ℝ) + 1 / 2 - x.re := rfl
  have e2 : (xc (cellAt x i) - x).im = ((⌊x.im⌋ + i.2 : ℤ) : ℝ) + 1 / 2 - x.im := rfl
  rw [e1, e2]
  linarith

/-- The cell which holds `w` is one of the cells around `x`. -/
lemma exists_cell {n : ℕ} {w x : ℂ} (h : dist w x + 2 ≤ n) :
    ∃ i ∈ box n, dist w (xc (cellAt x i)) ≤ 1 := by
  set i : ℤ × ℤ := (⌊w.re⌋ - ⌊x.re⌋, ⌊w.im⌋ - ⌊x.im⌋) with hi
  have e : cellAt x i = (⌊w.re⌋, ⌊w.im⌋) := by
    simp [cellAt, hi]
  have hwx : ‖w - x‖ + 2 ≤ n := by rwa [← dist_eq_norm]
  have key : ∀ a b : ℝ, |a - b| + 2 ≤ n →
      -(n : ℝ) - 1 < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) ∧ ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < n + 1 := by
    intro a b hab
    have h1 := abs_le.1 (le_refl |a - b|)
    have a1 := Int.floor_le a
    have a2 := Int.lt_floor_add_one a
    have b1 := Int.floor_le b
    have b2 := Int.lt_floor_add_one b
    push_cast
    constructor <;> linarith [h1.1, h1.2]
  have k1 := key w.re x.re (le_trans (add_le_add (Complex.abs_re_le_norm (w - x)) le_rfl) hwx)
  have k2 := key w.im x.im (le_trans (add_le_add (Complex.abs_im_le_norm (w - x)) le_rfl) hwx)
  refine ⟨i, mem_box k1.1 k1.2 k2.1 k2.2, ?_⟩
  rw [e, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have c : ∀ a : ℝ, |a - ((⌊a⌋ : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    intro a
    have a1 := Int.floor_le a
    have a2 := Int.lt_floor_add_one a
    rw [abs_le]
    constructor <;> linarith
  have e1 : (w - xc (⌊w.re⌋, ⌊w.im⌋)).re = w.re - ((⌊w.re⌋ : ℝ) + 1 / 2) := rfl
  have e2 : (w - xc (⌊w.re⌋, ⌊w.im⌋)).im = w.im - ((⌊w.im⌋ : ℝ) + 1 / 2) := rfl
  rw [e1, e2]
  linarith [c w.re, c w.im]

variable {n : ℕ} {σ ρ : ℝ}

lemma agree_cell (hσ : 0 < σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ)
    (e : V ∩ closedBall x ρ = V' ∩ closedBall x ρ) {i : ℤ × ℤ} (hi : i ∈ box n) :
    V ∩ ball (xc (cellAt x i)) (22 * σ) = V' ∩ ball (xc (cellAt x i)) (22 * σ) := by
  have sub : ball (xc (cellAt x i)) (22 * σ) ⊆ closedBall x ρ := by
    intro w hw
    have h1 := mem_ball.1 hw
    have h2 := dist_xc_cellAt hi x
    have := dist_triangle w (xc (cellAt x i)) x
    exact mem_closedBall.2 (by linarith)
  rw [← inter_eq_self_of_subset_right sub, ← inter_assoc, ← inter_assoc, e]

lemma allOcc_of_agree (hσ : 0 < σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ)
    (e : V ∩ closedBall x ρ = V' ∩ closedBall x ρ) (h : AllOcc V x n σ) : AllOcc V' x n σ :=
  fun i hi => (occ_iff_of_agree hσ (agree_cell hσ hρ e hi)).1 (h i hi)

/-- Short routes stay when the points far from `x` change. -/
lemma connects_of_agree (hE : IsNetworkRule E) (hσ : 10 ≤ σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ)
    (e : V ∩ closedBall x ρ = V' ∩ closedBall x ρ) (h : AllOcc V x n σ) {y : ℂ}
    (hn : M + 2 * σ + dist x y + 3 ≤ n) {l : List ℂ}
    (hl : Connects E V (nearest V x) (nearest V y) l) (hlen : pathLength l < M) :
    Connects E V' (nearest V' x) (nearest V' y) l := by
  have hσ0 : 0 < σ := by linarith
  have hM : 0 < M := (pathLength_nonneg l).trans_lt hlen
  have hxy : 0 ≤ dist x y := dist_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h' := allOcc_of_agree hσ0 hρ e h
  -- there are points near both ends
  have close : ∀ W : Set ℂ, AllOcc W x n σ → ∀ z : ℂ, dist z x ≤ dist x y →
      ∃ v ∈ W, dist v z < 3 / 2 * σ := by
    intro W hW z hz
    obtain ⟨i, hi, hzi⟩ := exists_cell (n := n) (w := z) (x := x) (by linarith)
    exact (hW i hi).fill hσ0 (by linarith)
  have to' : ∀ v ∈ V, dist v x ≤ ρ → v ∈ V' := fun v hv hd =>
    (e ▸ ⟨hv, mem_closedBall.2 hd⟩ : v ∈ V' ∩ closedBall x ρ).1
  have back : ∀ v ∈ V', dist v x ≤ ρ → v ∈ V := fun v hv hd =>
    (e.symm ▸ ⟨hv, mem_closedBall.2 hd⟩ : v ∈ V ∩ closedBall x ρ).1
  have near : ∀ z : ℂ, dist z x ≤ dist x y → ∀ u ∈ nearest V z,
      u ∈ nearest V' z ∧ dist u z < 3 / 2 * σ := by
    intro z hz u hu
    obtain ⟨v, hv, hvz⟩ := close V h z hz
    have huz : dist u z < 3 / 2 * σ := by
      rw [dist_comm]
      exact (hu.2 v hv).trans_lt (by rwa [dist_comm])
    have hux : dist u x ≤ ρ := by
      have := dist_triangle u z x
      linarith
    refine ⟨⟨to' u hu.1 hux, fun w hw => ?_⟩, huz⟩
    by_contra hcon
    rw [not_le] at hcon
    have hwz : dist w z < 3 / 2 * σ := by
      rw [dist_comm]
      refine hcon.trans ?_
      rwa [dist_comm]
    have hwx : dist w x ≤ ρ := by
      have := dist_triangle w z x
      linarith
    exact absurd (hu.2 w (back w hw hwx)) (not_le.2 hcon)
  obtain ⟨u, hu, huh⟩ := hl.head
  obtain ⟨t, ht, htl⟩ := hl.last
  have h0 : dist x x ≤ dist x y := by rwa [dist_self]
  have hyx : dist y x ≤ dist x y := (dist_comm y x).le
  obtain ⟨hu', hux⟩ := near x h0 u hu
  have all : ∀ w ∈ l, dist w x + 2 ≤ n ∧ dist w x ≤ ρ := by
    intro w hw
    have h1 := dist_le_pathLength_of_mem l u w huh hw
    have h2 := dist_triangle w u x
    rw [dist_comm w u] at h2
    constructor <;> linarith
  refine ⟨fun w hw => to' w (hl.mem w hw) (all w hw).2, ?_, ⟨u, hu', huh⟩,
    ⟨t, (near y hyx t ht).1, htl⟩⟩
  refine hl.chain.imp_of_mem_imp fun a b ha _ hab => ?_
  obtain ⟨i, hi, hai⟩ := exists_cell (all a ha).1
  exact adj_of_agree hE hσ (h i hi) (agree_cell hσ0 hρ e hi) hab (left_mem_segment ℝ a b) hai

lemma cut_le_of_agree (hE : IsNetworkRule E) (hσ : 10 ≤ σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ)
    (e : V ∩ closedBall x ρ = V' ∩ closedBall x ρ) (h : AllOcc V x n σ) {y : ℂ} (hM : 0 ≤ M)
    (hn : M + 2 * σ + dist x y + 3 ≤ n) : cut E V' x y M ≤ cut E V x y M := by
  refine le_csInf ⟨M, mem_insert _ _⟩ ?_
  rintro b (rfl | ⟨l, hl, rfl⟩)
  · exact cut_le hM x y
  rcases lt_or_ge (pathLength l) M with hlt | hge
  · exact csInf_le (cut_bdd hM x y)
      (mem_insert_of_mem _ ⟨l, connects_of_agree hE hσ hρ e h hn hl hlt, rfl⟩)
  · exact (cut_le hM x y).trans hge

/-- **The localized cost is decided by the points of a disc.** -/
lemma locCost_of_agree (hE : IsNetworkRule E) (hσ : 10 ≤ σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ)
    (e : V ∩ closedBall x ρ = V' ∩ closedBall x ρ) {y : ℂ} (hM : 0 ≤ M)
    (hn : M + 2 * σ + dist x y + 3 ≤ n) : locCost E V x y M n σ = locCost E V' x y M n σ := by
  have hσ0 : 0 < σ := by linarith
  unfold locCost
  by_cases h : AllOcc V x n σ
  · have h' := allOcc_of_agree hσ0 hρ e h
    rw [if_pos h, if_pos h']
    exact le_antisymm (cut_le_of_agree hE hσ hρ e.symm h' hM hn)
      (cut_le_of_agree hE hσ hρ e h hM hn)
  · rw [if_neg h, if_neg fun h' => h (allOcc_of_agree hσ0 hρ e.symm h')]

/-! ### Measurability -/

lemma measurableSet_occ_points (h : Meas.RandomPoints ω) (q : ℤ × ℤ) {σ : ℝ} (hσ : 0 < σ) :
    MeasurableSet {a | Occ (ω a) q σ} := by
  set I : Set (ℤ × ℤ) := (fun w => idx σ (w - xc q)) '' ball (xc q) (20 * σ) with hI
  have e : {a | Occ (ω a) q σ} = ⋂ i ∈ I, {a | ∃ v ∈ ω a, v ∈ {v | idx σ (v - xc q) = i}} := by
    ext a
    simp only [mem_iInter]
    constructor
    · rintro g i ⟨w, hw, rfl⟩
      exact g w hw
    · intro g w hw
      exact g _ ⟨w, hw, rfl⟩
  rw [e]
  refine MeasurableSet.biInter (to_countable I) fun i _ => ?_
  have hm : MeasurableSet {v : ℂ | idx σ (v - xc q) = i} :=
    (measurableSet_square hσ i).preimage (measurable_id.sub_const _)
  exact h.meas_exists (f := id) measurable_id (G := Prod.snd ⁻¹' _) (hm.preimage measurable_snd)

lemma measurableSet_allOcc (h : Meas.RandomPoints ω) (x : ℂ) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    MeasurableSet {a | AllOcc (ω a) x n σ} := by
  have e : {a | AllOcc (ω a) x n σ} = ⋂ i ∈ box n, {a | Occ (ω a) (cellAt x i) σ} := by
    ext a
    simp only [mem_iInter]
    rfl
  rw [e]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_occ_points h _ hσ

lemma measurable_locCost (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (x y : ℂ)
    (hM : 0 ≤ M) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Measurable fun a => locCost E (ω a) x y M n σ := by
  classical
  have hc : Measurable fun a => cut E (ω a) x y M := by
    refine measurable_of_Iio fun r => ?_
    have e : (fun a => cut E (ω a) x y M) ⁻¹' Iio r = {_a | M < r} ∪ {a | ∃ l,
        Connects E (ω a) (nearest (ω a) x) (nearest (ω a) y) l ∧ pathLength l < r} := by
      ext a
      change cut E (ω a) x y M < r ↔ M < r ∨ _
      unfold cut
      rw [csInf_lt_iff (cut_bdd hM x y) ⟨M, mem_insert _ _⟩]
      constructor
      · rintro ⟨b, rfl | ⟨l, hl, rfl⟩, hb⟩
        exacts [Or.inl hb, Or.inr ⟨l, hl, hb⟩]
      · rintro (h | ⟨l, hl, hb⟩)
        exacts [⟨M, mem_insert _ _, h⟩, ⟨_, mem_insert_of_mem _ ⟨l, hl, rfl⟩, hb⟩]
    rw [e]
    exact (MeasurableSet.const _).union ((Meas.measurableSet_route h hE x y).1 r)
  exact Measurable.ite (measurableSet_allOcc h x n hσ) hc measurable_const

/-! ### Independence -/

/-- **Localized costs of segments far apart are independent.** -/
theorem indepFun_locCost [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    (hE : IsNetworkRule E) (hσ : 10 ≤ σ) (hρ : 2 * n + 4 + 22 * σ ≤ ρ) (hM : 0 ≤ M)
    {x y x' y' : ℂ} (hn : M + 2 * σ + dist x y + 3 ≤ n) (hn' : M + 2 * σ + dist x' y' + 3 ≤ n)
    (hfar : 2 * ρ < dist x x') :
    IndepFun (fun a => locCost E (ω a) x y M n σ) (fun a => locCost E (ω a) x' y' M n σ) P := by
  have hσ0 : 0 < σ := by linarith
  -- each cost is a function of the numbers of points in the sets inside its disc
  have key : ∀ z w : ℂ, M + 2 * σ + dist z w + 3 ≤ n →
      ∃ g : (Inside (closedBall z ρ) → ℕ) → ℝ, Measurable g ∧
        (fun a => locCost E (ω a) z w M n σ)
          = g ∘ fun a (A : Inside (closedBall z ρ)) => (ω a ∩ A.1).ncard := by
    intro z w hzw
    have hF : Measurable fun W : Law.Config => locCost E W.1 z w M n σ :=
      measurable_locCost Law.randomPoints hE z w hM n hσ0
    obtain ⟨g, hg, e⟩ := Measurable.exists_eq_measurable_comp (f := Law.counts) hF
    set Φ : (Inside (closedBall z ρ) → ℕ) → Inside (univ : Set ℂ) → ℕ := fun m A =>
      m ⟨A.1 ∩ closedBall z ρ, A.2.1.inter measurableSet_closedBall,
        A.2.2.1.subset inter_subset_left, inter_subset_right⟩ with hΦ
    have hΦm : Measurable Φ := Measurable.of_eval fun A => measurable_pi_apply _
    refine ⟨g ∘ Φ, hg.comp hΦm, funext fun a => ?_⟩
    set W : Law.Config := ⟨ω a ∩ closedBall z ρ, fun R =>
      (h.locallyFinite a R).subset (inter_subset_inter_left _ inter_subset_left)⟩ with hW
    have e1 : locCost E (ω a) z w M n σ = locCost E W.1 z w M n σ := by
      refine locCost_of_agree hE hσ hρ ?_ hM hzw
      change ω a ∩ closedBall z ρ = ω a ∩ closedBall z ρ ∩ closedBall z ρ
      rw [inter_assoc, inter_self]
    have e2 : Law.counts W = Φ fun A : Inside (closedBall z ρ) => (ω a ∩ A.1).ncard := by
      funext A
      change (ω a ∩ closedBall z ρ ∩ A.1).ncard = (ω a ∩ (A.1 ∩ closedBall z ρ)).ncard
      rw [inter_assoc, inter_comm (closedBall z ρ)]
    rw [e1]
    have := congrFun e W
    simp only [Function.comp_apply] at this ⊢
    rw [this, e2]
  obtain ⟨g, hg, e⟩ := key x y hn
  obtain ⟨g', hg', e'⟩ := key x' y' hn'
  have disj : closedBall x' ρ ⊆ (closedBall x ρ)ᶜ := by
    intro v hv hv'
    have h1 := mem_closedBall.1 hv
    have h2 := mem_closedBall.1 hv'
    have := dist_triangle x v x'
    rw [dist_comm x v] at this
    linarith
  set pr : (Inside (closedBall x ρ)ᶜ → ℕ) → Inside (closedBall x' ρ) → ℕ := fun m A =>
    m ⟨A.1, A.2.1, A.2.2.1, A.2.2.2.trans disj⟩ with hpr
  have hprm : Measurable pr := Measurable.of_eval fun A => measurable_pi_apply _
  rw [e, e']
  exact (h.indepFun_counts (closedBall x ρ)).comp hg (hg'.comp hprm)

end Ch2
end ProximityRoutesKPZ

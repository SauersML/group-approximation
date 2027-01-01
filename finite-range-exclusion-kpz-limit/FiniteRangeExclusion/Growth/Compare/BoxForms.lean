/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.BoxWindows
public import FiniteRangeExclusion.Growth.Sign.Window

/-!
# The two forms of the box in terms of flips

* `energy_le`: the energy between two increasing functions, a sum over the flips at inner sites, is
  at most `flipForm`.
* `windowForm_le`: the form of the window moves is a sum of covariances, and a covariance in a
  window is at most twice the product of the two sums of increments over the flips in this window.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

theorem ofReal_tsum_le {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∑' x, f x) ≤ ∑' x, ENNReal.ofReal (f x) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg h0 h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact zero_le

/-- An increasing function of the front, on the fronts of the box. -/
theorem unitMono_box {F : Front → ℝ} (h1 : Monotone F) (h2 : ∀ h, 0 ≤ F h) (h3 : ∀ h, F h ≤ 1) :
    UnitMono (height (N := N)) (fun h : TidyFront N ↦ F h.1) where
  mono h g e := h1 (h.2.le_of_box g.2 fun x h4 h5 ↦ e ⟨x, Finset.mem_Icc.2 ⟨h4, h5⟩⟩)
  nonneg h := h2 h.1
  le_one h := h3 h.1

theorem Flip.le_fronts (e : Flip (height (N := N))) : e.lo.1 ≤ e.hi.1 :=
  e.lo.2.le_of_box e.hi.2 fun x h4 h5 ↦ e.lo_le ⟨x, Finset.mem_Icc.2 ⟨h4, h5⟩⟩

/-! ### The form of the single flips -/

/-- A sum over the inner sites, written in two ways. -/
theorem sum_innerSites {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ v : Site N, (if v ∈ innerSites N then f v.1 else 0) = ∑ y : Inner N, f y.1 := by
  have e1 : ∑ y : Inner N, f y.1 = ∑ y ∈ Finset.Ioo (-(N : ℤ)) N, f y :=
    Finset.sum_coe_sort (Finset.Ioo (-(N : ℤ)) N) f
  have e2 : ∑ v : Site N, (if -(N : ℤ) < v.1 ∧ v.1 < N then f v.1 else 0) =
      ∑ y ∈ Finset.Icc (-(N : ℤ)) N, if -(N : ℤ) < y ∧ y < N then f y else 0 :=
    Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) fun y ↦ if -(N : ℤ) < y ∧ y < N then f y else 0
  have e3 : (Finset.Icc (-(N : ℤ)) N).filter (fun y ↦ -(N : ℤ) < y ∧ y < N) =
      Finset.Ioo (-(N : ℤ)) N := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
    omega
  rw [e1, ← e3, Finset.sum_filter, ← e2]
  exact Finset.sum_congr rfl fun v _ ↦ if_congr mem_innerSites rfl rfl

theorem down_le_up (y : ℤ) (h : Front) : h.down y ≤ h.up y := by
  refine Front.le_iff.2 fun z ↦ ?_
  rw [Front.down_apply, Front.up_apply]
  split_ifs <;> omega

theorem flipDiff_nonneg {F : Front → ℝ} (hF : Monotone F) (y : ℤ) (h : Front) :
    0 ≤ flipDiff y F h :=
  sub_nonneg.2 (hF (down_le_up y h))

/-- The increment of a function over a flip at an inner site. -/
theorem Flip.sub_eq_flipDiff (e : Flip (height (N := N))) (he : e.site ∈ innerSites N)
    (F : Front → ℝ) : F e.hi.1 - F e.lo.1 = flipDiff e.site.1 F e.lo.1 := by
  obtain ⟨hv, hu⟩ := e.valley he
  have h1 : ¬ e.lo.1.Peak e.site.1 := by
    intro h2
    have h3 := h2.1
    have h4 := hv.1
    omega
  have h5 : e.lo.1.down e.site.1 = e.lo.1 := if_neg h1
  rw [flipDiff, h5, hu]

/-- **The energy is at most the form of the single flips.** -/
theorem energy_le (hN : 0 < N) (a b : ℝ) {F G : Front → ℝ} (hF : Monotone F) (hG : Monotone G)
    (hs : ∀ y : Inner N, Summable fun h ↦
      boxWeight N a b h * (flipDiff y F h * flipDiff y G h)) :
    energy height (mass a b) (innerSites N) (fun h : TidyFront N ↦ F h.1) (fun h ↦ G h.1) ≤
      ENNReal.ofReal (flipForm N a b F G) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ → Front → ℝ, ∀ y h,
      u y h = boxWeight N a b h * (flipDiff y F h * flipDiff y G h) := ⟨_, fun _ _ ↦ rfl⟩
  have hu0 : ∀ y h, 0 ≤ u y h := by
    intro y h
    rw [hu]
    exact mul_nonneg (Front.boxWeight_nonneg N a b h)
      (mul_nonneg (flipDiff_nonneg hF y h) (flipDiff_nonneg hG y h))
  have hs' : ∀ y : Inner N, Summable (u y.1) := fun y ↦ (hs y).congr fun h ↦ (hu y.1 h).symm
  have h1 : ENNReal.ofReal (flipForm N a b F G) =
      ∑ y : Inner N, ∑' h : Front, ENNReal.ofReal (u y.1 h) := by
    have e : flipForm N a b F G = ∑ y : Inner N, ∑' h : Front, u y.1 h :=
      Finset.sum_congr rfl fun y _ ↦ tsum_congr fun h ↦ (hu y.1 h).symm
    rw [e, ENNReal.ofReal_sum_of_nonneg fun (y : Inner N) _ ↦ tsum_nonneg fun h ↦ hu0 y.1 h]
    exact Finset.sum_congr rfl fun y _ ↦
      ENNReal.ofReal_tsum_of_nonneg (fun h ↦ hu0 y.1 h) (hs' y)
  -- one flip
  have h2 : ∀ e : Flip (height (N := N)),
      (if e.site ∈ innerSites N then
        mass a b e.lo * (e.jump (fun h ↦ F h.1) * e.jump fun h ↦ G h.1) else 0) ≤
        if e.site ∈ innerSites N then ENNReal.ofReal (u e.site.1 e.lo.1) else 0 := by
    intro e
    by_cases he : e.site ∈ innerSites N
    · rw [if_pos he, if_pos he, hu, ← e.sub_eq_flipDiff he F, ← e.sub_eq_flipDiff he G,
        ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _),
        ENNReal.ofReal_mul (sub_nonneg.2 (hF e.le_fronts))]
      exact le_rfl
    · rw [if_neg he, if_neg he]
  calc energy height (mass a b) (innerSites N) (fun h : TidyFront N ↦ F h.1) (fun h ↦ G h.1)
      ≤ ∑' e : Flip (height (N := N)),
          if e.site ∈ innerSites N then ENNReal.ofReal (u e.site.1 e.lo.1) else 0 :=
        ENNReal.tsum_le_tsum h2
    _ ≤ ∑' p : Site N × TidyFront N,
          (if p.1 ∈ innerSites N then ENNReal.ofReal (u p.1.1 p.2.1) else 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective (flip_injective (isHeights_box hN))
          fun p : Site N × TidyFront N ↦
            if p.1 ∈ innerSites N then ENNReal.ofReal (u p.1.1 p.2.1) else 0
    _ = ∑' (v : Site N) (h : TidyFront N),
          (if v ∈ innerSites N then ENNReal.ofReal (u v.1 h.1) else 0) :=
        ENNReal.tsum_prod (f := fun (v : Site N) (h : TidyFront N) ↦
          if v ∈ innerSites N then ENNReal.ofReal (u v.1 h.1) else 0)
    _ ≤ ∑ v : Site N, (if v ∈ innerSites N then ∑' h : Front, ENNReal.ofReal (u v.1 h) else 0) := by
        rw [tsum_fintype]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hv : v ∈ innerSites N
        · simp only [if_pos hv]
          exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            fun h : Front ↦ ENNReal.ofReal (u v.1 h)
        · simp only [if_neg hv, tsum_zero, le_refl]
    _ = ENNReal.ofReal (flipForm N a b F G) := by
        rw [h1]
        exact sum_innerSites fun y ↦ ∑' h : Front, ENNReal.ofReal (u y h)

/-! ### The form of the windows -/

/-- A covariance in a class is at most twice the product of the oscillations. -/
theorem cov_le {X : Type*} [Lattice X] (W : Sign.Classes X) {F G : X → ℝ} {A B : ℝ} (h : X)
    (hA : ∀ g ∈ W.cls h, |F g - F h| ≤ A) (hB : ∀ g ∈ W.cls h, |G g - G h| ≤ B) :
    W.cov F G h ≤ 2 * (A * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA h (W.self_mem h))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h (W.self_mem h))
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (W.cls h).card := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact W.card_pos h
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ g ∈ W.cls h, F g := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ g ∈ W.cls h, G g := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ g ∈ W.cls h, F g * G g := ⟨_, rfl⟩
  have e1 : ∑ g ∈ W.cls h, (F g - F h) * (G g - G h) = U - S * G h - F h * T + n * (F h * G h) := by
    have e : ∀ g, (F g - F h) * (G g - G h) = F g * G g - F g * G h - F h * G g + F h * G h :=
      fun g ↦ by ring
    rw [Finset.sum_congr rfl fun g _ ↦ e g, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      ← hS, ← hT, ← hU, ← hn]
  have e2 : ∑ g ∈ W.cls h, (F g - F h) = S - n * F h := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hS, ← hn]
  have e3 : ∑ g ∈ W.cls h, (G g - G h) = T - n * G h := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hT, ← hn]
  have b1 : |U - S * G h - F h * T + n * (F h * G h)| ≤ n * (A * B) := by
    rw [← e1]
    calc |∑ g ∈ W.cls h, (F g - F h) * (G g - G h)|
        ≤ ∑ g ∈ W.cls h, |(F g - F h) * (G g - G h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ W.cls h, A * B := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hA g hg) (hB g hg) (abs_nonneg _) hA0
      _ = n * (A * B) := by rw [Finset.sum_const, nsmul_eq_mul, ← hn]
  have b2 : |S - n * F h| ≤ n * A := by
    rw [← e2]
    calc |∑ g ∈ W.cls h, (F g - F h)| ≤ ∑ g ∈ W.cls h, |F g - F h| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ W.cls h, A := Finset.sum_le_sum fun g hg ↦ hA g hg
      _ = n * A := by rw [Finset.sum_const, nsmul_eq_mul, ← hn]
  have b3 : |T - n * G h| ≤ n * B := by
    rw [← e3]
    calc |∑ g ∈ W.cls h, (G g - G h)| ≤ ∑ g ∈ W.cls h, |G g - G h| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ W.cls h, B := Finset.sum_le_sum fun g hg ↦ hB g hg
      _ = n * B := by rw [Finset.sum_const, nsmul_eq_mul, ← hn]
  have b4 : -((S - n * F h) * (T - n * G h)) ≤ n * A * (n * B) := by
    calc -((S - n * F h) * (T - n * G h)) ≤ |(S - n * F h) * (T - n * G h)| := neg_le_abs _
      _ = |S - n * F h| * |T - n * G h| := abs_mul _ _
      _ ≤ n * A * (n * B) := mul_le_mul b2 b3 (abs_nonneg _) (mul_nonneg hn0.le hA0)
  have e4 : W.cov F G h = U / n - S / n * (T / n) := by
    rw [hU, hS, hT, hn]
    rfl
  have e5 : U / n - S / n * (T / n) = (n * (U - S * G h - F h * T + n * (F h * G h)) -
      (S - n * F h) * (T - n * G h)) / (n * n) := by
    field_simp
    ring
  rw [e4, e5, div_le_iff₀ (mul_pos hn0 hn0)]
  have b5 := mul_le_mul_of_nonneg_left (le_of_abs_le b1) hn0.le
  have e6 : 2 * (A * B) * (n * n) = n * (n * (A * B)) + n * A * (n * B) := by ring
  rw [e6]
  linarith

/-- The sum of the increments over all flips in the window with the surroundings of `h`. -/
noncomputable def osc (m : ℕ) (x : ℤ) (F : Front → ℝ) (h : Front) : ℝ :=
  ∑ y ∈ Words.window x m, ∑ f ∈ (Front.sameOff (Words.window x m) h).filter fun f ↦ f.Valley y,
    |F (f.up y) - F f|

theorem abs_sub_le_osc {x : ℤ} (F : Front → ℝ) {h g : Front}
    (hg : g ∈ Sign.Front.windowClass m x h) : |F g - F h| ≤ osc m x F h :=
  Front.abs_sub_le F fun y hy ↦
    (Sign.Front.mem_windowClass.1 hg y fun h1 ↦ hy (Words.mem_window_int.2 h1)).symm

/-- These flips are flips in the window, so their sum is at most `winSum`. -/
theorem osc_le (hN : 0 < N) {F : Front → ℝ} (hF : Monotone F) (x : Place N m) (h : TidyFront N) :
    ENNReal.ofReal (osc m x.1 F h.1) ≤
      winSum height (wins N m x) h fun e ↦ e.jump fun g : TidyFront N ↦ F g.1 := by
  classical
  have hx := place_bounds hN x
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℤ × Front), P = ((Words.window x.1 m) ×ˢ
      (Front.sameOff (Words.window x.1 m) h.1)).filter fun p ↦ p.2.Valley p.1 := ⟨_, rfl⟩
  have e1 : osc m x.1 F h.1 = ∑ p ∈ P, |F (p.2.up p.1) - F p.2| := by
    rw [hP, osc, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_filter _ _
  -- the flip that belongs to a pair
  have key : ∀ p : {p // p ∈ P}, ∃ e : Flip (height (N := N)), e.site.1 = p.1.1 ∧ e.lo.1 = p.1.2 ∧
      e.hi.1 = p.1.2.up p.1.1 ∧ e.site ∈ wins N m x ∧ AgreeOff height (wins N m x) h e.lo := by
    rintro ⟨⟨y, f⟩, hp⟩
    rw [hP, Finset.mem_filter, Finset.mem_product, Words.mem_window_int, Front.mem_sameOff] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have h1' : x.1 < y ∧ y ≤ x.1 + (m : ℤ) := h1
    have h4 : ∀ z : ℤ, ¬ (x.1 < z ∧ z ≤ x.1 + (m : ℤ)) → f z = h.1 z :=
      fun z hz ↦ h2 z fun h5 ↦ hz (Words.mem_window_int.1 h5)
    have hf : Tidy N f := h.2.congr_outside fun z hz ↦ h4 z (by omega)
    have hv : (⟨y, Finset.mem_Icc.2 (by omega)⟩ : Site N) ∈ innerSites N :=
      mem_innerSites.2 (show -(N : ℤ) < y ∧ y < N by omega)
    exact ⟨flipAt _ hv ⟨f, hf⟩ h3, rfl, rfl, rfl, mem_sites.2 h1',
      fun z hz ↦ (h4 z.1 fun h5 ↦ hz (mem_sites.2 h5)).symm⟩
  choose ψ h1 h2 h3 h4 h5 using key
  have hψ : Function.Injective ψ := by
    intro p p' e
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 p, ← h1 p', e]
    · rw [← h2 p, ← h2 p', e]
  calc ENNReal.ofReal (osc m x.1 F h.1)
      = ∑ p ∈ P, ENNReal.ofReal |F (p.2.up p.1) - F p.2| := by
        rw [e1]
        exact ENNReal.ofReal_sum_of_nonneg fun p _ ↦ abs_nonneg _
    _ = ∑ p : {p // p ∈ P}, ENNReal.ofReal |F (p.1.2.up p.1.1) - F p.1.2| :=
        (Finset.sum_coe_sort P fun p ↦ ENNReal.ofReal |F (p.2.up p.1) - F p.2|).symm
    _ = ∑' p : {p // p ∈ P}, (if (ψ p).site ∈ wins N m x ∧
          AgreeOff height (wins N m x) h (ψ p).lo then
            (ψ p).jump (fun g : TidyFront N ↦ F g.1) else 0) := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h6 : (ψ p).site ∈ wins N m x ∧ AgreeOff height (wins N m x) h (ψ p).lo := ⟨h4 p, h5 p⟩
        rw [if_pos h6, Flip.jump, ← h3 p, ← h2 p,
          abs_of_nonneg (sub_nonneg.2 (hF (ψ p).le_fronts))]
    _ ≤ winSum height (wins N m x) h fun e ↦ e.jump fun g : TidyFront N ↦ F g.1 := by
        rw [winSum]
        convert ENNReal.tsum_comp_le_tsum_of_injective hψ fun e : Flip (height (N := N)) ↦
          if e.site ∈ wins N m x ∧ AgreeOff height (wins N m x) h e.lo then
            e.jump (fun g : TidyFront N ↦ F g.1) else 0

/-- **The form of the windows** is at most twice the sum over the windows of the integral of the
product of the two sums of increments. -/
theorem windowForm_le (hN : 0 < N) (a b : ℝ) {F G : Front → ℝ} (hF : Monotone F)
    (hG : Monotone G) (hFb : Sign.Bdd F) (hs : ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Sign.Front.windowClasses m x).move G h) :
    ENNReal.ofReal (windowForm N m a b F G) ≤
      2 * ∑ x : Place N m, ∑' h : TidyFront N, mass a b h *
        (winSum height (wins N m x) h (fun e ↦ e.jump fun g : TidyFront N ↦ F g.1) *
          winSum height (wins N m x) h fun e ↦ e.jump fun g : TidyFront N ↦ G g.1) := by
  have h0 : ∀ (x : Place N m) (h : Front),
      0 ≤ boxWeight N a b h * (Sign.Front.windowClasses m x).cov F G h := fun x h ↦
    mul_nonneg (Front.boxWeight_nonneg N a b h) (Sign.Classes.cov_nonneg _ hF hG h)
  rw [Sign.windowForm_eq hFb hs,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ tsum_nonneg fun h ↦ h0 x h, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc ENNReal.ofReal (∑' h, boxWeight N a b h * (Sign.Front.windowClasses m x).cov F G h)
      ≤ ∑' h : Front, ENNReal.ofReal
          (boxWeight N a b h * (Sign.Front.windowClasses m x).cov F G h) :=
        ofReal_tsum_le (h0 x)
    _ = ∑' h : TidyFront N, ENNReal.ofReal
          (boxWeight N a b h.1 * (Sign.Front.windowClasses m x).cov F G h.1) := by
        refine (tsum_tidy (N := N) (u := fun h ↦ ENNReal.ofReal
          (boxWeight N a b h * (Sign.Front.windowClasses m x).cov F G h)) fun h ht ↦ ?_).symm
        rw [boxWeight_of_not_tidy a b ht, zero_mul, ENNReal.ofReal_zero]
    _ ≤ ∑' h : TidyFront N, 2 * (mass a b h *
          (winSum height (wins N m x) h (fun e ↦ e.jump fun g : TidyFront N ↦ F g.1) *
            winSum height (wins N m x) h fun e ↦ e.jump fun g : TidyFront N ↦ G g.1)) := by
        refine ENNReal.tsum_le_tsum fun h ↦ ?_
        have h1 := cov_le (Sign.Front.windowClasses m x) (F := F) (G := G) h.1
          (fun g hg ↦ abs_sub_le_osc F hg) fun g hg ↦ abs_sub_le_osc G hg
        have h2 : 0 ≤ osc m x.1 F h.1 :=
          Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun f _ ↦ abs_nonneg _
        rw [ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _), mul_left_comm]
        refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal h1).trans ?_)
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl (mul_le_mul' (osc_le hN hF x h) (osc_le hN hG x h))
    _ = 2 * ∑' h : TidyFront N, mass a b h *
          (winSum height (wins N m x) h (fun e ↦ e.jump fun g : TidyFront N ↦ F g.1) *
            winSum height (wins N m x) h fun e ↦ e.jump fun g : TidyFront N ↦ G g.1) :=
        ENNReal.tsum_mul_left

end FiniteRangeExclusion.Growth.Compare

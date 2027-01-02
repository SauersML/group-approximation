/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Lemma11

/-!
# Chapter 3, Lemma 1.1 for contacts

Two contacts whose values differ by little are at places which are close: otherwise the shortest
routes of the two make three disjoint ways between two discs.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map} {J L : ℕ} {q q' : ℤ × ℤ}

/-- The two points of different types of a contact, with the margins by which they differ. -/
structure Types (M : Map) (S : Sources) (p : ℂ) (L : ℕ) (y₁ y₂ : ℂ) : Prop where
  map₁ : OnMap M y₁
  map₂ : OnMap M y₂
  near₁ : dist y₁ p < sa L ^ 7
  near₂ : dist y₂ p < sa L ^ 7
  one : d M S.o₁ y₁ + S.c₁ < d M S.o₂ y₁ + S.c₂
  two : d M S.o₂ y₂ + S.c₂ < d M S.o₁ y₂ + S.c₁

lemma exists_types {S : Sources} {p : ℂ} {g : ℝ} (c : Contact M S p (sa L ^ 7) g) :
    ∃ y₁ y₂, Types M S p L y₁ y₂ := by
  obtain ⟨y1, m1, d1, t1⟩ := c.one
  obtain ⟨y2, m2, d2, t2⟩ := c.two
  exact ⟨y1, y2, ⟨m1, m2, d1, d2, t1, t2⟩⟩

/-- **Lemma 1.1.** -/
theorem contacts_close (h : Regular M L q) (h' : Regular M L q') (hJ : Regular M J q)
    (hJ' : Regular M J q') (conn : Connected M) {S : Sources} (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) {g : ℝ} (g0 : 0 ≤ g) {x₀ x₀' y₁ y₂ y₁' y₂' : ℂ}
    (site : Site M S (xc q) L g x₀) (site' : Site M S (xc q') L g x₀')
    (ty : Types M S (xc q) L y₁ y₂) (ty' : Types M S (xc q') L y₁' y₂')
    (big : sa L ^ 7 + M.μ * (g + |pot M S x₀ - pot M S x₀'| + gap L + 2) < sa J) :
    dist (xc q) (xc q') ≤ sa L ^ 7 + 145 / 100 * sa J
      + M.μ * (|pot M S x₀ - pot M S x₀'| + g + gap L + 1 + sa J ^ 5 / 10) := by
  by_contra far
  rw [not_le] at far
  have hv := h.valid
  have μ0 : 0 < M.μ := one_pos.trans_le hv.one_le_μ
  have μ1 := hv.one_le_μ
  have gp0 := gap_nonneg L
  have a6 := sa_big J
  have aL := pow_nonneg (show 0 ≤ sa L by linarith [sa_big L]) 7
  set Δ : ℝ := |pot M S x₀ - pot M S x₀'| with hΔ
  have Δ0 : 0 ≤ Δ := abs_nonneg _
  have up : pot M S x₀ - pot M S x₀' ≤ Δ := le_abs_self _
  have dn : pot M S x₀' - pot M S x₀ ≤ Δ := by rw [hΔ, abs_sub_comm]; exact le_abs_self _
  have spare : 0 ≤ M.μ * (g + Δ + gap L + 2) := mul_nonneg μ0.le (by linarith)
  have LJ : sa L ^ 7 ≤ sa J := by linarith
  have m1 := onMap_source hv s1
  have m2 := onMap_source hv s2
  have up' : pot M S x₀' - pot M S x₀ ≤ Δ := dn
  have dn' : pot M S x₀ - pot M S x₀' ≤ Δ := up
  -- the margin
  have margin : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      d M S.o₁ y₁ + S.c₁ + ε < d M S.o₂ y₁ + S.c₂ ∧
      d M S.o₂ y₂ + S.c₂ + ε < d M S.o₁ y₂ + S.c₁ ∧
      d M S.o₁ y₁' + S.c₁ + ε < d M S.o₂ y₁' + S.c₂ ∧
      d M S.o₂ y₂' + S.c₂ + ε < d M S.o₁ y₂' + S.c₁ := by
    have a := ty.one
    have b := ty.two
    have c := ty'.one
    have e := ty'.two
    set m : ℝ := min (min (d M S.o₂ y₁ + S.c₂ - (d M S.o₁ y₁ + S.c₁))
        (d M S.o₁ y₂ + S.c₁ - (d M S.o₂ y₂ + S.c₂)))
      (min (d M S.o₂ y₁' + S.c₂ - (d M S.o₁ y₁' + S.c₁))
        (d M S.o₁ y₂' + S.c₁ - (d M S.o₂ y₂' + S.c₂))) with hm
    have m0 : 0 < m := lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))
    have h1 : m ≤ d M S.o₂ y₁ + S.c₂ - (d M S.o₁ y₁ + S.c₁) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : m ≤ d M S.o₁ y₂ + S.c₁ - (d M S.o₂ y₂ + S.c₂) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h3 : m ≤ d M S.o₂ y₁' + S.c₂ - (d M S.o₁ y₁' + S.c₁) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h4 : m ≤ d M S.o₁ y₂' + S.c₁ - (d M S.o₂ y₂' + S.c₂) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have k1 := min_le_left (m / 2) (1 / 2)
    have k2 := min_le_right (m / 2) (1 / 2)
    exact ⟨min (m / 2) (1 / 2), lt_min (half_pos m0) (by norm_num), k2, by linarith,
      by linarith, by linarith, by linarith⟩
  obtain ⟨ε, ε0, ε1, t1, t2, t1', t2'⟩ := margin
  -- the routes
  have pre : ∀ o y : ℂ, OnMap M o → OnMap M y → ∃ l, Walk M o y l ∧ cost M l ≤ d M o y + ε := by
    intro o y mo my
    obtain ⟨l, w, lt⟩ := exists_walk_lt (conn o y mo my) ε0
    exact ⟨l, w, lt.le⟩
  have tl : ∀ x : ℂ, OnMap M x → ∃ e l, Walk M x e l ∧ e ∈ strip M ∧ e.re = M.n ∧
      cost M l ≤ toRight M x + ε := by
    intro x mx
    obtain ⟨e, l, w, ee, lt⟩ := Ch2.exists_near_opt hv conn mx ε0
    exact ⟨e, l, w, (onMap_of_walk w.reverse mx).1, ee, lt.le⟩
  obtain ⟨P1, w1, n1⟩ := pre _ _ m1 ty.map₁
  obtain ⟨P2, w2, n2⟩ := pre _ _ m2 ty.map₂
  obtain ⟨P1', w1', n1'⟩ := pre _ _ m1 ty'.map₁
  obtain ⟨P2', w2', n2'⟩ := pre _ _ m2 ty'.map₂
  obtain ⟨e, T, wt, es, ee, nt⟩ := tl _ site.map
  obtain ⟨e', T', wt', es', ee', nt'⟩ := tl _ site'.map
  have me : OnMap M e := ⟨es, Or.inr (Or.inr ee)⟩
  have me' : OnMap M e' := ⟨es', Or.inr (Or.inr ee')⟩
  have pot1 : ∀ w, pot M S w ≤ d M S.o₁ w + S.c₁ := fun w => min_le_left _ _
  have pot2 : ∀ w, pot M S w ≤ d M S.o₂ w + S.c₂ := fun w => min_le_right _ _
  have ty1 : d M S.o₁ y₁ + S.c₁ ≤ pot M S y₁ := le_min le_rfl ty.one.le
  have ty2 : d M S.o₂ y₂ + S.c₂ ≤ pot M S y₂ := le_min ty.two.le le_rfl
  have ty1' : d M S.o₁ y₁' + S.c₁ ≤ pot M S y₁' := le_min le_rfl ty'.one.le
  have ty2' : d M S.o₂ y₂' + S.c₂ ≤ pot M S y₂' := le_min ty'.two.le le_rfl
  -- prefixes of different types are disjoint
  have diff : ∀ (a b : ℂ) (A B : List ℂ), Walk M S.o₁ a A → Walk M S.o₂ b B → OnMap M a →
      OnMap M b → cost M A ≤ d M S.o₁ a + ε → cost M B ≤ d M S.o₂ b + ε →
      d M S.o₁ a + S.c₁ + ε < d M S.o₂ a + S.c₂ → d M S.o₂ b + S.c₂ + ε < d M S.o₁ b + S.c₁ →
      ∀ z, z ∈ Trace A → z ∈ Trace B → False :=
    fun a b A B wa wb ma mb na nb ta tb z za zb =>
      types_apart hv conn m1 m2 wa wb ma mb na nb ta tb za zb
  -- a prefix and a tail meet only near both places
  have mix : ∀ (o y' x x' e0 : ℂ) (c : ℝ) (A B : List ℂ) (p p' : ℂ),
      (∀ w, pot M S w ≤ d M o w + c) → d M o y' + c ≤ pot M S x' + gap L → Walk M o y' A →
      cost M A ≤ d M o y' + ε → OnMap M y' → dist y' p' < sa L ^ 7 → Walk M x e0 B →
      e0 ∈ strip M → e0.re = M.n → cost M B ≤ toRight M x + ε → dist x p < sa L ^ 7 →
      pot M S x + toRight M x < best M S + g → pot M S x' - pot M S x ≤ Δ →
      ∀ z, z ∈ Trace A → z ∈ Trace B → dist z p < sa J ∧ dist z p' < sa J := by
    intro o y' x x' e0 c A B p p' po hoy wa na my dy wt0 es0 ee0 nt0 dx low dif z za zb
    have m := meet_close hv conn s1 s2 po hoy wa na wt0 es0 ee0 nt0 low za zb
    have me0 : OnMap M e0 := ⟨es0, Or.inr (Or.inr ee0)⟩
    have mz := trace_strip hv wt0 me0 zb
    have mx : OnMap M x := trace_strip hv wt0 me0 (head_mem_trace _ _ wt0.head)
    have j1 := conn x z mx mz
    have j2 := conn z y' mz my
    have n1 := d_nonneg hv x z
    have n2 := d_nonneg hv z y'
    have k1 := dist_le_mul hv j1 (show d M x z ≤ g + Δ + gap L + 2 by linarith)
    have k2 := dist_le_mul hv j2 (show d M z y' ≤ g + Δ + gap L + 2 by linarith)
    constructor
    · have := dist_triangle z x p
      rw [dist_comm z x] at this
      linarith
    · have := dist_triangle z y' p'
      linarith
  have low_y : ∀ (h0 : Regular M L q) (y : ℂ), OnMap M y → dist y (xc q) < sa L ^ 7 →
      pot M S y ≤ pot M S x₀ + gap L := by
    intro h0 y my dy
    have a := cheap_window h0 site.map my site.near dy
    exact (pot_le hv conn s1 s2 site.map my).trans (add_le_add le_rfl a.2)
  have low_y' : ∀ (y : ℂ), OnMap M y → dist y (xc q') < sa L ^ 7 →
      pot M S y ≤ pot M S x₀' + gap L := by
    intro y my dy
    have a := cheap_window h' site'.map my site'.near dy
    exact (pot_le hv conn s1 s2 site'.map my).trans (add_le_add le_rfl a.2)
  have hoy1 := ty1.trans (low_y h y₁ ty.map₁ ty.near₁)
  have hoy2 := ty2.trans (low_y h y₂ ty.map₂ ty.near₂)
  have hoy1' := ty1'.trans (low_y' y₁' ty'.map₁ ty'.near₁)
  have hoy2' := ty2'.trans (low_y' y₂' ty'.map₂ ty'.near₂)
  have selfΔ : ∀ a : ℝ, a - a ≤ Δ := fun a => by linarith
  -- routes keep out of the other disc
  have bnd : ∀ a : ℝ, a ≤ Δ + g + gap L + 1 + sa J ^ 5 / 10 →
      M.μ * a ≤ M.μ * (Δ + g + gap L + 1 + sa J ^ 5 / 10) := fun a ha =>
    mul_le_mul_of_nonneg_left ha μ0.le
  have awayP : ∀ (o y : ℂ) (c : ℝ) (A : List ℂ), (∀ w, pot M S w ≤ d M o w + c) →
      OnMap M y → dist y (xc q) < sa L ^ 7 → d M o y + c ≤ pot M S y → Walk M o y A →
      cost M A ≤ d M o y + ε → ∀ z ∈ Trace A, sa J < dist z (xc q') := by
    intro o y c A po my dy ty0 wa na z za
    by_contra dz
    rw [not_lt] at dz
    have := prefix_disc h hJ' LJ conn s1 s2 site site' po my dy ty0 wa na za
      (trace_strip hv wa my za) (dz.trans (by linarith))
    have := bnd (pot M S x₀ - pot M S x₀' + gap L + ε + sa J ^ 5 / 10) (by linarith)
    linarith
  have awayP' : ∀ (o y : ℂ) (c : ℝ) (A : List ℂ), (∀ w, pot M S w ≤ d M o w + c) →
      OnMap M y → dist y (xc q') < sa L ^ 7 → d M o y + c ≤ pot M S y → Walk M o y A →
      cost M A ≤ d M o y + ε → ∀ z ∈ Trace A, sa J < dist z (xc q) := by
    intro o y c A po my dy ty0 wa na z za
    by_contra dz
    rw [not_lt] at dz
    have := prefix_disc h' hJ LJ conn s1 s2 site' site po my dy ty0 wa na za
      (trace_strip hv wa my za) (dz.trans (by linarith))
    rw [dist_comm] at this
    have := bnd (pot M S x₀' - pot M S x₀ + gap L + ε + sa J ^ 5 / 10) (by linarith)
    linarith
  have awayT : ∀ z ∈ Trace T, sa J < dist z (xc q') := by
    intro z za
    by_contra dz
    rw [not_lt] at dz
    have := tail_disc h hJ' LJ conn s1 s2 site site' wt es ee nt za (dz.trans (by linarith))
    have := bnd (pot M S x₀' - pot M S x₀ + g + ε + sa J ^ 5 / 10) (by linarith)
    linarith
  have awayT' : ∀ z ∈ Trace T', sa J < dist z (xc q) := by
    intro z za
    by_contra dz
    rw [not_lt] at dz
    have := tail_disc h' hJ LJ conn s1 s2 site' site wt' es' ee' nt' za (dz.trans (by linarith))
    rw [dist_comm] at this
    have := bnd (pot M S x₀ - pot M S x₀' + g + ε + sa J ^ 5 / 10) (by linarith)
    linarith
  have height : S.o₁.im ≠ S.o₂.im := by
    intro e12
    have eo : S.o₁ = S.o₂ := Complex.ext (by rw [s1, s2]) e12
    have a := ty.one
    have b := ty.two
    rw [← eo] at a b
    linarith
  have R0 : 0 < sa J := by linarith
  have big5 : sa J * 10 ≤ sa J ^ 5 / 10 := by
    have e : sa J ^ 5 = sa J * sa J ^ 4 := by ring
    have h4 : (100 : ℝ) ≤ sa J ^ 4 :=
      (show (100 : ℝ) ≤ sa J by linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
    have := mul_le_mul_of_nonneg_left h4 R0.le
    linarith
  have two : 2 * sa J < dist (xc q) (xc q') := by
    have x1 : sa J ^ 5 / 10 ≤ Δ + g + gap L + 1 + sa J ^ 5 / 10 := by linarith
    have x2 : 0 ≤ Δ + g + gap L + 1 + sa J ^ 5 / 10 := by linarith
    have x3 := le_mul_of_one_le_left x2 μ1
    linarith
  have mT : ∀ z, z ∈ Trace T.reverse → z ∈ Trace T := fun z hz => by rwa [trace_reverse] at hz
  have mT' : ∀ z, z ∈ Trace T'.reverse → z ∈ Trace T' := fun z hz => by
    rwa [trace_reverse] at hz
  refine routes_false (M := M) (p := xc q) (p' := xc q') (R := sa J) hv R0 two
    ⟨h.centre.1, h.centre.2⟩ ⟨h'.centre.1, h'.centre.2⟩ ![S.o₁, S.o₂, e] ![S.o₁, S.o₂, e']
    ![y₁, y₂, x₀] ![y₁', y₂', x₀'] ![-1, -1, 1] ![P1, P2, T.reverse] ![P1', P2', T'.reverse]
    (fun k => ?_) (fun k => ?_) (fun k hk => ?_) (fun i j ij hi => ?_) (fun k z hz => ?_)
    (fun k z hz => ?_) (fun i j ij z z1 z2 => ?_) (fun i j ij z z1 z2 => ?_)
    (fun i j ij z z1 z2 => ?_) (fun i j ij hi hj => ?_)
  · fin_cases k
    · exact ⟨w1.head, w1.last, fun z hz => trace_strip hv w1 ty.map₁ hz,
        ty.near₁.le.trans LJ, Or.inl ⟨rfl, s1⟩⟩
    · exact ⟨w2.head, w2.last, fun z hz => trace_strip hv w2 ty.map₂ hz,
        ty.near₂.le.trans LJ, Or.inl ⟨rfl, s2⟩⟩
    · exact ⟨wt.reverse.head, wt.reverse.last,
        fun z hz => trace_strip hv wt.reverse site.map hz, site.near.le.trans LJ,
        Or.inr ⟨rfl, ee⟩⟩
  · fin_cases k
    · exact ⟨w1'.head, w1'.last, fun z hz => trace_strip hv w1' ty'.map₁ hz,
        ty'.near₁.le.trans LJ, Or.inl ⟨rfl, s1⟩⟩
    · exact ⟨w2'.head, w2'.last, fun z hz => trace_strip hv w2' ty'.map₂ hz,
        ty'.near₂.le.trans LJ, Or.inl ⟨rfl, s2⟩⟩
    · exact ⟨wt'.reverse.head, wt'.reverse.last,
        fun z hz => trace_strip hv wt'.reverse site'.map hz, site'.near.le.trans LJ,
        Or.inr ⟨rfl, ee'⟩⟩
  · fin_cases k
    · rfl
    · rfl
    · change (1 : ℝ) = -1 at hk
      norm_num at hk
  · fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · change (-1 : ℝ) = 1 at hi
      norm_num at hi
    · change (-1 : ℝ) = 1 at hi
      norm_num at hi
    · change (-1 : ℝ) = 1 at hi
      norm_num at hi
    · exact absurd rfl ij
    · change (-1 : ℝ) = 1 at hi
      norm_num at hi
    · rfl
    · rfl
    · exact absurd rfl ij
  · fin_cases k
    · exact awayP _ _ _ _ pot1 ty.map₁ ty.near₁ ty1 w1 n1 z hz
    · exact awayP _ _ _ _ pot2 ty.map₂ ty.near₂ ty2 w2 n2 z hz
    · exact awayT z (mT z hz)
  · fin_cases k
    · exact awayP' _ _ _ _ pot1 ty'.map₁ ty'.near₁ ty1' w1' n1' z hz
    · exact awayP' _ _ _ _ pot2 ty'.map₂ ty'.near₂ ty2' w2' n2' z hz
    · exact awayT' z (mT' z hz)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact (diff _ _ _ _ w1 w2 ty.map₁ ty.map₂ n1 n2 t1 t2 z z1 z2).elim
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1 w1 n1 ty.map₁ ty.near₁ wt es ee nt site.near
        site.low (selfΔ _) z z1 (mT z z2)).1
    · exact (diff _ _ _ _ w1 w2 ty.map₁ ty.map₂ n1 n2 t1 t2 z z2 z1).elim
    · exact absurd rfl ij
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2 w2 n2 ty.map₂ ty.near₂ wt es ee nt site.near
        site.low (selfΔ _) z z1 (mT z z2)).1
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1 w1 n1 ty.map₁ ty.near₁ wt es ee nt site.near
        site.low (selfΔ _) z z2 (mT z z1)).1
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2 w2 n2 ty.map₂ ty.near₂ wt es ee nt site.near
        site.low (selfΔ _) z z2 (mT z z1)).1
    · exact absurd rfl ij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact (diff _ _ _ _ w1' w2' ty'.map₁ ty'.map₂ n1' n2' t1' t2' z z1 z2).elim
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1' w1' n1' ty'.map₁ ty'.near₁ wt' es' ee' nt'
        site'.near site'.low (selfΔ _) z z1 (mT' z z2)).1
    · exact (diff _ _ _ _ w1' w2' ty'.map₁ ty'.map₂ n1' n2' t1' t2' z z2 z1).elim
    · exact absurd rfl ij
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2' w2' n2' ty'.map₂ ty'.near₂ wt' es' ee' nt'
        site'.near site'.low (selfΔ _) z z1 (mT' z z2)).1
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1' w1' n1' ty'.map₁ ty'.near₁ wt' es' ee' nt'
        site'.near site'.low (selfΔ _) z z2 (mT' z z1)).1
    · exact (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2' w2' n2' ty'.map₂ ty'.near₂ wt' es' ee' nt'
        site'.near site'.low (selfΔ _) z z2 (mT' z z1)).1
    · exact absurd rfl ij
  · -- routes of different kinds of the two contacts
    fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact diff _ _ _ _ w1 w2' ty.map₁ ty'.map₂ n1 n2' t1 t2' z z1 z2
    · have a := awayP _ _ _ _ pot1 ty.map₁ ty.near₁ ty1 w1 n1 z z1
      have b := (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1 w1 n1 ty.map₁ ty.near₁ wt' es' ee' nt'
        site'.near site'.low dn' z z1 (mT' z z2)).1
      exact (lt_asymm a b).elim
    · exact diff _ _ _ _ w1' w2 ty'.map₁ ty.map₂ n1' n2 t1' t2 z z2 z1
    · exact absurd rfl ij
    · have a := awayP _ _ _ _ pot2 ty.map₂ ty.near₂ ty2 w2 n2 z z1
      have b := (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2 w2 n2 ty.map₂ ty.near₂ wt' es' ee' nt'
        site'.near site'.low dn' z z1 (mT' z z2)).1
      exact (lt_asymm a b).elim
    · have a := awayP' _ _ _ _ pot1 ty'.map₁ ty'.near₁ ty1' w1' n1' z z2
      have b := (mix _ _ _ _ _ _ _ _ _ _ pot1 hoy1' w1' n1' ty'.map₁ ty'.near₁ wt es ee nt
        site.near site.low up' z z2 (mT z z1)).1
      exact (lt_asymm a b).elim
    · have a := awayP' _ _ _ _ pot2 ty'.map₂ ty'.near₂ ty2' w2' n2' z z2
      have b := (mix _ _ _ _ _ _ _ _ _ _ pot2 hoy2' w2' n2' ty'.map₂ ty'.near₂ wt es ee nt
        site.near site.low up' z z2 (mT z z1)).1
      exact (lt_asymm a b).elim
    · exact absurd rfl ij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact height
    · change (1 : ℝ) = -1 at hj
      norm_num at hj
    · exact height.symm
    · exact absurd rfl ij
    · change (1 : ℝ) = -1 at hj
      norm_num at hj
    · change (1 : ℝ) = -1 at hi
      norm_num at hi
    · change (1 : ℝ) = -1 at hi
      norm_num at hi
    · exact absurd rfl ij

end Ch3
end ProximityRoutesKPZ

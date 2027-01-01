/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ModelSym
public import ColdIsingBox.Stepped.Psi
public import ColdIsingBox.Stepped.BlockCount

/-!
# The weights of the defects are small (P7 S4)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

namespace Par

variable {P : Par} {p : P.DBlock}

/-- The loads of a block are large only away from its ends. -/
theorem mem_large (B : Block P.r P.N₀ P.s) {u : Cell 2} (h : P.N₀ < Groups.plaqs B.b u) :
    u ∈ B.large := by
  have room := P.room
  have load := P.load
  have window : ((P.r : ℤ) - 3) < tm P.s u ∧ tm P.s u < B.n - P.r + 3 := by
    by_contra c
    have few : Groups.plaqs B.b u ≤ 27 := by
      refine straight_plaqs_le B.good.near fun t t1 t2 ↦ ?_
      by_cases a : t < P.r
      · by_cases z : t < 0
        · exact B.straight t (Or.inl z)
        · exact B.clear_start.straight t (by omega) (by omega)
      · by_cases z : (B.n : ℤ) ≤ t
        · exact B.straight t (Or.inr z)
        · exact B.clear_end.straight t (by omega) (by omega)
    omega
  have ne : Groups.plaqs B.b u ≠ 0 := by omega
  unfold Groups.plaqs at ne
  obtain ⟨q, -, -, near⟩ := Set.nonempty_of_ncard_ne_zero ne
  have t := ptime_near (s := P.s) near
  unfold Block.large
  rw [mem_filter, mem_biUnion]
  refine ⟨⟨q.under, mem_winP.2 ⟨by assumption, by omega, by omega⟩, mem_pcells.2 near⟩,
    h, by omega, by omega⟩

theorem large_subset (B : Block P.r P.N₀ P.s) (E : ℕ) : B.large ⊆ loaded B E := by
  intro u hu
  unfold Block.large at hu
  rw [mem_filter, mem_biUnion] at hu
  obtain ⟨⟨q, hq, hu⟩, load, -⟩ := hu
  rw [mem_loaded]
  have w : halfWin E = 4 * E + 150 := rfl
  have m := mem_winP.1 hq
  exact ⟨by omega, q, mem_winP.2 ⟨m.1, by omega, by omega⟩, mem_pcells.1 hu⟩

theorem exists_plaqs_le (B : Block P.r P.N₀ P.s) : ∃ N, ∀ u, Groups.plaqs B.b u ≤ N := by
  refine ⟨max P.N₀ (B.large.sup fun u ↦ Groups.plaqs B.b u), fun u ↦ ?_⟩
  by_cases h : P.N₀ < Groups.plaqs B.b u
  · exact le_max_of_le_right (le_sup (f := fun u ↦ Groups.plaqs B.b u) (mem_large B h))
  · exact le_max_of_le_left (not_lt.1 h)

/-- The constant of the sum over the decorations. -/
def Arel (rm : ℕ) : ℕ := 4 * (2 * rm + 5) ^ 2 + 600000

/-- **The relevance of the decorations of a block is bounded by its size.** -/
theorem sum_dec_relevance_le (h : P.Defect p) (far : 2 * P.rm + 8 ≤ P.r) {c : ℝ} (hc : 20 ≤ c) :
    ∑ R ∈ p.2, Real.exp (-(c / 4) * R.card) * nR P.rm P.N₀ p.1.b R ≤
      Real.exp (-(c / 4)) * Arel P.rm * ((p.1.exc + p.1.n : ℤ) + 1) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, (E : ℤ) = p.1.exc + p.1.n :=
    ⟨(p.1.exc + p.1.n).toNat, Int.toNat_of_nonneg (by
      have := p.1.exc_nonneg
      omega)⟩
  have column := p.1.good.near.column
  obtain ⟨Pl, hPl⟩ : ∃ Pl : Finset (Plaq 2), Pl = (winP p.1 0 p.1.n).biUnion fun q ↦
      (finite_fiber column q).toFinset := ⟨_, rfl⟩
  have linked : ∀ R ∈ p.2, FootLinked R := fun R hR ↦ (h.dec R hR).linked
  have inP : ∀ R ∈ p.2, ∀ q ∈ relPlaq P.rm R p.1.b, q ∈ Pl := by
    intro R hR q hq
    obtain ⟨surf, bad, u, near, w, hw, gap⟩ := hq
    have inside := (h.dec R hR).inside w hw
    have t := ptime_near (s := P.s) near
    have d := abs_le.1 (abs_tm_sub_le (s := P.s) u w)
    rw [hPl, mem_biUnion]
    refine ⟨q.under, mem_winP.2 ⟨bad, by omega, by omega⟩, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨surf, rfl⟩
  have one := sum_exp_relPlaq_le (c := c / 2) (by linarith) column P.rm p.2 linked Pl inP
  obtain ⟨N, hN⟩ := exists_plaqs_le p.1
  have two := sum_exp_relBig_le (c := c / 2) (by linarith) hN P.N₀ p.2 linked p.1.large
    fun R _ q hq ↦ mem_large p.1 hq.2.1
  have e : -(c / 2 / 2) = -(c / 4) := by ring
  rw [e] at one two
  have cardP : (Pl.card : ℝ) ≤ 2 * E := by
    have a : Pl.card ≤ ∑ q ∈ winP p.1 0 p.1.n, platesOver p.1.b q := by
      rw [hPl]
      refine card_biUnion_le.trans (sum_le_sum fun q _ ↦ le_of_eq ?_)
      exact (Set.ncard_eq_toFinset_card _ (finite_fiber column q)).symm
    have b := sum_plates_winP (B := p.1) (a := 0) (b := p.1.n) le_rfl le_rfl
    rw [sub_zero, ← hE, ← Nat.cast_sum] at b
    have c : Pl.card ≤ 2 * E := by omega
    exact_mod_cast c
  have loads : ∑ u ∈ p.1.large, (Groups.plaqs p.1.b u : ℝ) ≤ 18 * (9 * E + 332) := by
    have a : ∑ u ∈ p.1.large, Groups.plaqs p.1.b u ≤ 18 * (9 * E + 332) :=
      (sum_le_sum_of_subset (large_subset p.1 E)).trans (sum_loaded_le hE.ge)
    exact_mod_cast a
  have split : ∑ R ∈ p.2, Real.exp (-(c / 4) * R.card) * nR P.rm P.N₀ p.1.b R =
      (∑ R ∈ p.2, Real.exp (-(c / 4) * R.card) * (relPlaq P.rm R p.1.b).ncard) +
        ∑ R ∈ p.2, Real.exp (-(c / 4) * R.card) *
          (relBig P.N₀ R (Groups.plaqs p.1.b)).ncard := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold nR
    rw [Nat.cast_add, mul_add]
  rw [split]
  refine (add_le_add one two).trans ?_
  have eE : ((p.1.exc + p.1.n : ℤ) : ℝ) = (E : ℝ) := by
    rw [← hE]
    norm_num
  rw [eE]
  have x0 := (Real.exp_pos (-(c / 4))).le
  have E0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ P.rm := Nat.cast_nonneg _
  have A : (Arel P.rm : ℝ) = 4 * (2 * (P.rm : ℝ) + 5) ^ 2 + 600000 := by
    unfold Arel
    push_cast
    ring
  have key : 2 * ((2 * (P.rm : ℝ) + 5) ^ 2 * Pl.card) +
      2 * 49 * ∑ u ∈ p.1.large, (Groups.plaqs p.1.b u : ℝ) ≤ Arel P.rm * ((E : ℝ) + 1) := by
    have a := mul_le_mul_of_nonneg_left cardP (sq_nonneg (2 * (P.rm : ℝ) + 5))
    have b := sq_nonneg (2 * (P.rm : ℝ) + 5)
    rw [A]
    nlinarith
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left key x0).trans_eq (by ring))

theorem xB_nonneg (B : Block P.r P.N₀ P.s) (rm ρ₀ : ℕ) (c : ℝ) : 0 ≤ B.xB rm ρ₀ c := by
  have psi : ∀ R : Finset (Cell 2), 0 ≤ psiR c R := fun R ↦ (Real.exp_pos _).le
  unfold Block.xB psiBar chi
  refine add_nonneg (sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun R _ ↦ psi R)) (sum_nonneg fun u _ ↦ sum_nonneg fun R _ ↦
    mul_nonneg (psi R) (Nat.cast_nonneg _))

/-- The cells within `rm` of a vertical plaquette. -/
noncomputable def Vcells (rm : ℕ) : Finset (Cell 2) :=
  (pcells (.face 0 0)).biUnion fun u ↦ Groups.cube u rm

theorem psiV_le {c : ℝ} (hc : 10 ≤ c) (rm ρ₀ : ℕ) :
    psiV c rm ρ₀ ≤ 2 * (Vcells rm).card * Real.exp (-(c / 2)) := by
  unfold psiV psiBar psiR
  refine sum_exp_linked_le hc (Vcells rm) _ fun R hR ↦ ?_
  obtain ⟨linked, -, u, hu, w, hw, gap⟩ := mem_nearSets.1 hR
  exact ⟨linked, w, mem_biUnion.2 ⟨u, hu, Groups.mem_cube.2 gap⟩, hw⟩

/-- The constant of the weight bound. -/
noncomputable def Zw (r rm : ℕ) : ℝ :=
  2 * (Vcells rm).card * (38 * r + 201) + 4 * Arel rm * (38 * r + 203)

theorem Zw_nonneg (r rm : ℕ) : 0 ≤ Zw r rm := by
  unfold Zw
  positivity

/-- **S4.**  The weight of a defect is exponentially small in its excess. -/
theorem wt_le (h : P.Defect p) (far : 2 * P.rm + 8 ≤ P.r) (hc : 20 ≤ P.c)
    (th : ∀ R : Finset (Cell 2),
      |p.1.thFlat P.Q₀ P.H P.L P.M P.β R| ≤ p.1.xR P.rm P.c R)
    {m : ℝ} (mβ : m ≤ P.β) (mc : m ≤ P.c / 4) :
    p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c ≤
      Real.exp (-((m - Zw P.r P.rm) * (p.1.ex p.2 : ℝ))) := by
  have q : ∀ R ∈ p.2, p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R ≤
      Real.exp (-(P.c / 4) * R.card +
        4 * (Real.exp (-(P.c / 4) * R.card) * nR P.rm P.N₀ p.1.b R)) := by
    intro R _
    refine (Block.qR_le (th R)).trans ?_
    obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (-(P.c / 4) * R.card) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = nR P.rm P.N₀ p.1.b R := ⟨_, rfl⟩
    have z0 : 0 ≤ z := hz ▸ (Real.exp_pos _).le
    have z1 : z ≤ 1 := by
      rw [hz, Real.exp_le_one_iff]
      have := mul_nonneg (show 0 ≤ P.c / 4 by linarith) (Nat.cast_nonneg (α := ℝ) R.card)
      linarith
    have n0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
    have x : p.1.xR P.rm P.c R = z * (z * n) := by
      unfold Block.xR
      rw [← mul_assoc, hz, hn, ← Real.exp_add]
      congr 2
      ring_nf
    rw [x, ← hz, ← hn, Real.exp_add, ← hz]
    have y0 : 0 ≤ z * n := mul_nonneg z0 n0
    have a : 2 * (z * n) ≤ Real.exp (2 * (z * n)) := by
      have := Real.add_one_le_exp (2 * (z * n))
      linarith
    have b : Real.exp (2 * (z * (z * n))) ≤ Real.exp (2 * (z * n)) := by
      rw [Real.exp_le_exp]
      have := mul_le_of_le_one_left y0 z1
      linarith
    have e : Real.exp (4 * (z * n)) = Real.exp (2 * (z * n)) * Real.exp (2 * (z * n)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e, show 2 * (z * (z * n)) * Real.exp (2 * (z * (z * n))) =
      z * (2 * (z * n) * Real.exp (2 * (z * (z * n)))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a b (Real.exp_pos _).le (Real.exp_pos _).le) z0
  have pr : ∏ R ∈ p.2, p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R ≤
      Real.exp (∑ R ∈ p.2, (-(P.c / 4) * R.card +
        4 * (Real.exp (-(P.c / 4) * R.card) * nR P.rm P.N₀ p.1.b R))) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun R hR ↦ (h.dec R hR).pos.le) q
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum] at pr
  have rel := sum_dec_relevance_le h far hc
  have X := xB_nonneg p.1 P.rm P.ρ₀ P.c
  have V := psiV_le (c := P.c) (by linarith) P.rm P.ρ₀
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p.1.ex p.2 : ℝ) := ⟨_, rfl⟩
  have e1 : (1 : ℝ) ≤ e := by
    rw [he]
    exact_mod_cast one_le_ex h
  have split : e = (p.1.exc : ℝ) + ((∑ R ∈ p.2, R.card : ℕ) : ℝ) := by
    rw [he]
    unfold Block.ex
    push_cast
    ring
  have tot := total_le h
  have nE : (p.1.n : ℝ) ≤ (38 * P.r + 201) * e := by
    rw [he]
    exact_mod_cast tot.1
  have E1 : ((p.1.exc + p.1.n : ℤ) : ℝ) + 1 ≤ (38 * P.r + 203) * e := by
    have a : p.1.exc + p.1.n ≤ (38 * P.r + 202) * p.1.ex p.2 := by
      refine le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) tot.2.2
    have b : ((p.1.exc + p.1.n : ℤ) : ℝ) ≤ (38 * P.r + 202) * e := by
      rw [he]
      exact_mod_cast a
    nlinarith
  have exc0 : (0 : ℝ) ≤ p.1.exc := by exact_mod_cast p.1.exc_nonneg
  have S0 : (0 : ℝ) ≤ ((∑ R ∈ p.2, R.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have x1 : Real.exp (-(P.c / 4)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have x2 : Real.exp (-(P.c / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  unfold Block.wt
  refine (mul_le_mul_of_nonneg_left pr (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← he]
  have A0 : (0 : ℝ) ≤ Arel P.rm := Nat.cast_nonneg _
  have V0 : (0 : ℝ) ≤ (Vcells P.rm).card := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ p.1.n := Nat.cast_nonneg _
  have one : psiV P.c P.rm P.ρ₀ * p.1.n ≤
      2 * (Vcells P.rm).card * ((38 * P.r + 201) * e) := by
    refine mul_le_mul (V.trans ?_) nE n0 (by positivity)
    exact mul_le_of_le_one_right (by positivity) x2
  have E0 : (0 : ℝ) ≤ ((p.1.exc + p.1.n : ℤ) : ℝ) + 1 := by
    have : (0 : ℤ) ≤ p.1.exc + p.1.n := by
      have := p.1.exc_nonneg
      omega
    have : (0 : ℝ) ≤ ((p.1.exc + p.1.n : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have two : ∑ R ∈ p.2, Real.exp (-(P.c / 4) * R.card) * nR P.rm P.N₀ p.1.b R ≤
      Arel P.rm * ((38 * P.r + 203) * e) := by
    refine rel.trans (mul_le_mul ?_ E1 E0 A0)
    exact mul_le_of_le_one_left A0 x1
  have a := mul_le_mul_of_nonneg_right mβ exc0
  have b := mul_le_mul_of_nonneg_right mc S0
  have me : m * e = m * p.1.exc + m * ((∑ R ∈ p.2, R.card : ℕ) : ℝ) := by
    rw [split]
    ring
  have z : Zw P.r P.rm * e = 2 * (Vcells P.rm).card * ((38 * P.r + 201) * e) +
      4 * (Arel P.rm * ((38 * P.r + 203) * e)) := by
    unfold Zw
    ring
  rw [sub_mul, me, z]
  linarith only [one, two, a, b, X]

/-- **S4, the tail of the weights.**  For `c` large (depending on `r` and `rm`) and then `β`
large the weights of the defects satisfy the tail bound. -/
theorem exists_small_tail (r rm : ℕ) (far : 2 * rm + 8 ≤ r) : ∃ c₀ : ℝ, ∀ c ≥ c₀, ∃ β₀ : ℝ,
    ∀ β ≥ β₀, ∀ P : Par, P.r = r → P.rm = rm → P.c = c → P.β = β →
      Nat.sqrt P.N₀ + 1 ≤ rm → ∀ l : ℕ,
        ∑ b : (P.strips l).Letter 1 l, ((P.strips l).W b.1 * (P.strips l).lam 1 l ^ b.1.length) *
          Real.exp (30 * ((P.strips l).bsize b.1 : ℝ)) ≤ 1 / 1000 := by
  obtain ⟨c₂, c20, count⟩ := exists_count_words rm r
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Zw r rm + c₂ + 38 * (200 * r + 1000) := ⟨_, rfl⟩
  have Z0 := Zw_nonneg r rm
  refine ⟨max 24 (4 * m), fun c hc ↦ ?_⟩
  have c24 : 24 ≤ c := (le_max_left _ _).trans hc
  have cm : 4 * m ≤ c := (le_max_right _ _).trans hc
  obtain ⟨β₁, th⟩ := abs_thFlat_le c24
  refine ⟨max β₁ m, fun β hβ P hr hrm hcP hβP root l ↦ ?_⟩
  have K : (0 : ℝ) < 200 * r + 1000 := by positivity
  refine Strips.small_tail_of_count (good_strips l) (r := 1) (l := l)
    (a := (m - Zw r rm) / (200 * r + 1000)) (c := c₂ / (200 * r + 1000)) (fun b hb ↦ ?_)
    (count P hrm hr l) ?_
  · obtain ⟨x, rfl⟩ : ∃ x : P.Small l, b = code x := hb.2.2.2.2
    rw [W_code, bsize_code]
    have good := x.spec.1.sym
    have bound := wt_le x.spec.1 (by omega) (by rw [hcP]; linarith)
      (fun R ↦ by
        rw [hcP, hβP]
        exact th β ((le_max_left _ _).trans hβ) P.Q₀ P.H P.L P.M P.r P.rm P.N₀ P.s x.1.1
          (Block.good_canon good) (Block.good_canon (good.mirror P.room1)) (by omega) R)
      (m := m) (by rw [hβP]; exact (le_max_right _ _).trans hβ) (by rw [hcP]; linarith)
    refine bound.trans_eq ?_
    rw [hr, hrm]
    have size : (P.size x.1 : ℝ) = (200 * r + 1000) * (x.1.1.ex x.1.2 : ℝ) := by
      have a := cast_size x.spec.1
      have k : (P.Kc : ℤ) = 200 * r + 1000 := by
        unfold Kc
        rw [hr]
        push_cast
        ring
      rw [k] at a
      exact_mod_cast a
    rw [size]
    congr 1
    field_simp
  · rw [show c₂ / (200 * (r : ℝ) + 1000) + 38 =
      (c₂ + 38 * (200 * r + 1000)) / (200 * r + 1000) by field_simp]
    rw [div_le_div_iff_of_pos_right K, hm]
    linarith

/-- **S4.**  The kinds of the defects are good. -/
theorem good_kinds (l : ℕ) (small : ∑ b : (P.strips l).Letter 1 l,
      ((P.strips l).W b.1 * (P.strips l).lam 1 l ^ b.1.length) *
        Real.exp (30 * ((P.strips l).bsize b.1 : ℝ)) ≤ 1 / 1000)
    {T l₁ : ℕ} {Y : ℤ} (even_TY : Even ((T : ℤ) + Y)) (Y_le : |Y| ≤ 1 + (l₁ / 100 : ℕ))
    (T_large : 1000 ≤ T) (l_le : 100 * l ≤ T) (l₁_le : 4 * l₁ ≤ T) :
    ((P.strips l).kinds 1 l T Y l₁).Good :=
  Strips.good_of_small (good_strips l) small even_TY Y_le T_large l_le l₁_le

end Par

end ColdIsing.Stepped

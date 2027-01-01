/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Planes in `R^6` that meet like the simplices of the squared lattice

`lem:planes` of the written proof.  The *vertices* are the points `n / 2` of `R^4` for which `n` is
either even in all coordinates (a lattice point) or odd in exactly two (the centre of a unit square).
Cutting every unit square into four triangles from its centre gives a flag complex on these vertices.
To a vertex belongs the affine function `w n (a, z) = z + |a|^2 + i G a - omega n a`, with
`omega n a = |a - n/2|^2 + kappa n + i G (a - n/2)`, and the plane `{w n = 0}`.

For every simplex `S` of this complex there is a point of `R^4 x C` at which `w n = 0` for `n` in `S`
and `Re (w u) <= - mu` for all other vertices `u` (`exists_point_triangle` and the other three), and
the linear parts of the `w n` of a triangle are independent (`surjective_triangle`).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Planes

/-- The coefficients of the quadratic form. -/
def Gm : Fin 4 → Fin 4 → ℤ :=
  ![![0, 4, 5, 8], ![4, 0, 8, 5], ![5, 8, 0, -4], ![8, 5, -4, 0]]

theorem Gm_diag : ∀ i, Gm i i = 0 := by decide

theorem Gm_symm : ∀ i j, Gm i j = Gm j i := by decide

/-- `∑ p q, Gm p q * x p * y q`. -/
def bil (x y : Fin 4 → ℝ) : ℝ := ∑ p, ∑ q, (Gm p q : ℝ) * x p * y q

theorem bil_symm (x y : Fin 4 → ℝ) : bil x y = bil y x := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Gm_symm q p]
  ring

theorem bil_sub_sub (x y : Fin 4 → ℝ) :
    bil (x - y) (x - y) = bil x x - 2 * bil x y + bil y y := by
  have h : bil (x - y) (x - y) = bil x x - bil x y - bil y x + bil y y := by
    simp only [bil, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [h, bil_symm y x]
  ring

/-- `∑ q, Gm p q * x q`. -/
def row (x : Fin 4 → ℝ) (p : Fin 4) : ℝ := ∑ q, (Gm p q : ℝ) * x q

theorem bil_eq_row (x y : Fin 4 → ℝ) : bil x y = ∑ p, row x p * y p := by
  rw [bil_symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [row, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The quadratic form. -/
def G (η : ℝ) (x : Fin 4 → ℝ) : ℝ := η / 2 * bil x x

/-- The position of a vertex. -/
def pos (n : Fin 4 → ℤ) : Fin 4 → ℝ := fun l => (n l : ℝ) / 2

/-- A lattice point or the centre of a unit square, in doubled coordinates. -/
def IsVertex (n : Fin 4 → ℤ) : Prop :=
  (∀ l, Even (n l)) ∨ (Finset.univ.filter fun l => Odd (n l)).card = 2

open Classical in
/-- The shift of the centres. -/
def kap (κ : ℝ) (n : Fin 4 → ℤ) : ℝ := if ∀ l, Even (n l) then 0 else κ

/-- The value that belongs to the vertex `n` at `a`. -/
def omega (κ η : ℝ) (n : Fin 4 → ℤ) (a : Fin 4 → ℝ) : ℂ :=
  ⟨∑ l, (a l - pos n l) ^ 2 + kap κ n, G η (a - pos n)⟩

/-- The function whose zero set is the plane of the vertex `n`. -/
def w (κ η : ℝ) (n : Fin 4 → ℤ) (p : (Fin 4 → ℝ) × ℂ) : ℂ :=
  p.2 + ⟨∑ l, p.1 l ^ 2, G η p.1⟩ - omega κ η n p.1

/-- The linear part of `w n - w v`. -/
def lin (η : ℝ) (d : Fin 4 → ℤ) (a : Fin 4 → ℝ) : ℂ :=
  ⟨∑ l, a l * d l, η / 2 * bil a (fun l => (d l : ℝ))⟩

/-- The four directions. -/
theorem exists_other : ∀ i j : Fin 4, i ≠ j → ∃ k m : Fin 4,
    k ≠ i ∧ k ≠ j ∧ m ≠ i ∧ m ≠ j ∧ k ≠ m ∧ (Finset.univ : Finset (Fin 4)) = {i, j, k, m} := by
  decide

theorem det_bounds : ∀ i j k m : Fin 4, i ≠ j → k ≠ i → k ≠ j → m ≠ i → m ≠ j → k ≠ m →
    Gm i k * Gm j m - Gm i m * Gm j k ≠ 0 ∧
    41 * |Gm i j * Gm j m| ≤ 40 * |Gm i k * Gm j m - Gm i m * Gm j k| ∧
    41 * |Gm i j * Gm j k| ≤ 40 * |Gm i k * Gm j m - Gm i m * Gm j k| := by
  decide

theorem sum_four {i j k m : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hmi : m ≠ i)
    (hmj : m ≠ j) (hkm : k ≠ m) (hu : (Finset.univ : Finset (Fin 4)) = {i, j, k, m})
    (f : Fin 4 → ℝ) : ∑ l, f l = f i + f j + f k + f m := by
  rw [hu, Finset.sum_insert (by simp [hij, hki.symm, hmi.symm]),
    Finset.sum_insert (by simp [hkj.symm, hmj.symm]), Finset.sum_insert (by simp [hkm]),
    Finset.sum_singleton]
  ring

theorem cases_four {i j k m : Fin 4} (hu : (Finset.univ : Finset (Fin 4)) = {i, j, k, m})
    (l : Fin 4) : l = i ∨ l = j ∨ l = k ∨ l = m := by
  have := Finset.mem_univ l
  rw [hu] at this
  simpa using this

theorem even_sum_of_isVertex : ∀ d : Fin 4 → ℤ, IsVertex d → Even (∑ l, d l) := by
  intro d h
  have key : Even (Finset.univ.filter fun l => Odd (d l)).card := by
    rcases h with h | h
    · have : (Finset.univ.filter fun l => Odd (d l)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun l _ => Int.not_odd_iff_even.2 (h l)
      simp [this]
    · rw [h]
      exact even_two
  have e : ∑ l, d l = (∑ l, (d l - if Odd (d l) then 1 else 0)) +
      ((Finset.univ.filter fun l => Odd (d l)).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole]
    ring
  rw [e]
  refine (Finset.even_sum _ fun l _ => ?_).add ((Int.even_coe_nat _).2 key)
  split_ifs with h1
  · exact h1.sub_odd odd_one
  · rw [sub_zero]
    exact Int.not_odd_iff_even.1 h1

theorem isVertex_sub {n v : Fin 4 → ℤ} (hv : ∀ l, Even (v l)) (hn : IsVertex n) :
    IsVertex (n - v) := by
  have he : ∀ l, Even ((n - v) l) ↔ Even (n l) := fun l => by
    simp [Int.even_sub, hv l]
  have ho : ∀ l, Odd ((n - v) l) ↔ Odd (n l) := fun l => by
    rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, he]
  rcases hn with h | h
  · exact Or.inl fun l => (he l).2 (h l)
  · refine Or.inr (h ▸ congrArg Finset.card (Finset.filter_congr fun l _ => ho l))

theorem kap_sub (κ : ℝ) {n v : Fin 4 → ℤ} (hv : ∀ l, Even (v l)) :
    kap κ (n - v) = kap κ n := by
  have he : ∀ l, Even ((n - v) l) ↔ Even (n l) := fun l => by
    simp [Int.even_sub, hv l]
  unfold kap
  simp only [he]

/-- Moving the point and the vertex together does not change `omega`. -/
theorem omega_add (κ η : ℝ) {v n : Fin 4 → ℤ} (hv : ∀ l, Even (v l)) (a : Fin 4 → ℝ) :
    omega κ η n (a + pos v) = omega κ η (n - v) a := by
  have h : a + pos v - pos n = a - pos (n - v) := by
    funext l
    simp only [pos, Pi.sub_apply, Pi.add_apply, Int.cast_sub]
    ring
  unfold omega
  rw [h, kap_sub κ hv]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by
    have := congrFun h l
    simp only [Pi.sub_apply, Pi.add_apply] at this
    rw [Pi.add_apply, this]

/-- The unit vector `s * e i`. -/
def unit (i : Fin 4) (s : ℤ) : Fin 4 → ℤ := Pi.single i s

/-- **The vertices that are close to the middle of a lattice edge.** -/
theorem near_or_far (i : Fin 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (d : Fin 4 → ℤ) (hd : IsVertex d) :
    3 ≤ ∑ l, (d l - unit i σ l) ^ 2 ∨
      ∃ (n : Fin 4) (τ : ℤ), (τ = 1 ∨ τ = -1) ∧ d = unit i σ + unit n τ := by
  set f : Fin 4 → ℤ := fun l => d l - unit i σ l with hf
  have hodd : Odd (∑ l, f l ^ 2) := by
    have h1 : Even (∑ l, (f l ^ 2 - f l)) := by
      refine Finset.even_sum _ fun l _ => ?_
      have e : f l ^ 2 - f l = (f l - 1) * (f l - 1 + 1) := by ring
      rw [e]
      exact Int.even_mul_succ_self _
    have h2 : Odd (∑ l, f l) := by
      have e : ∑ l, f l = (∑ l, d l) - σ := by
        simp only [hf, Finset.sum_sub_distrib, unit, Finset.sum_pi_single', Finset.mem_univ,
          if_true]
      rw [e]
      have hσo : Odd σ := by
        rcases hσ with h | h <;> rw [h] <;> decide
      exact (even_sum_of_isVertex d hd).sub_odd hσo
    have e : ∑ l, f l ^ 2 = (∑ l, (f l ^ 2 - f l)) + ∑ l, f l := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [e]
    exact h1.add_odd h2
  have hnn : 0 ≤ ∑ l, f l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  by_cases h3 : 3 ≤ ∑ l, f l ^ 2
  · exact Or.inl h3
  have h1 : ∑ l, f l ^ 2 = 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
    by_contra hc
    have : ∑ l, f l ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by
      rw [not_not.1 (not_exists.1 hc l)]
      rfl
    omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun l => f l ^ 2) (Finset.mem_univ n)
  have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase n, f l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hpos : 0 < f n ^ 2 := by positivity
  have hfn : f n ^ 2 = 1 := by omega
  have hr0 : ∑ l ∈ Finset.univ.erase n, f l ^ 2 = 0 := by omega
  refine Or.inr ⟨n, f n, sq_eq_one_iff.1 hfn, funext fun l => ?_⟩
  have hl : unit n (f n) l = f l := by
    by_cases h : l = n
    · subst h
      simp [unit]
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (f l)).1 hr0 l
        (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
      have : f l = 0 := by simpa using h0
      simp [unit, h, this]
  rw [Pi.add_apply, hl]
  simp [hf]

/-- **Far vertices.**  Let `a` be within `κ` of the middle `σ e_i / 2` of an edge.  A vertex that is
not next to the middle is much farther from `a` than the ends of the edge. -/
theorem far_bound {i : Fin 4} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12)
    {a : Fin 4 → ℝ} (hai : a i = σ / 2) (ha : ∀ l, l ≠ i → |a l| ≤ κ) (d : Fin 4 → ℤ)
    (hfar : 3 ≤ ∑ l, (d l - unit i σ l) ^ 2) :
    (∑ l, a l ^ 2) + 1 / 4 ≤ ∑ l, (a l - pos d l) ^ 2 + kap κ d := by
  have hkap : 0 ≤ kap κ d := by
    unfold kap
    split
    · rfl
    · exact hκ.le
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have term : ∀ l, (1 - 4 * κ) / 4 * ((d l - unit i σ l : ℤ) : ℝ) ^ 2 - (if l = i then 1 / 4 else 0)
      + (if l = i then κ * ((d l - unit i σ l : ℤ) : ℝ) ^ 2 else 0)
      ≤ (a l - pos d l) ^ 2 - a l ^ 2 := by
    intro l
    by_cases h : l = i
    · subst h
      simp only [if_true, unit, Pi.single_eq_same, Int.cast_sub, pos, hai]
      nlinarith
    · simp only [if_neg h, sub_zero, add_zero, unit, Pi.single_eq_of_ne h, pos]
      have h1 := abs_le.1 (ha l h)
      have h2 : |(d l : ℝ)| ≤ (d l : ℝ) ^ 2 := by
        have h3 : |d l| ≤ d l ^ 2 := by
          rcases eq_or_ne (d l) 0 with h0 | h0
          · simp [h0]
          · rw [← sq_abs]
            have := abs_pos.2 h0
            nlinarith
        exact_mod_cast h3
      have h4 : a l * d l ≤ κ * (d l : ℝ) ^ 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (ha l h) h2 (abs_nonneg _) hκ.le
      nlinarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => term l
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ i),
    if_pos (Finset.mem_univ i)] at hsum
  have h3 : (3 : ℝ) ≤ ∑ l, ((d l - unit i σ l : ℤ) : ℝ) ^ 2 := by exact_mod_cast hfar
  have h5 : 0 ≤ κ * ((d i - unit i σ i : ℤ) : ℝ) ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 - 4 * κ) / 4 by linarith)
  linarith

/-- The vertices of the triangle with the lattice edge from `0` to `σ e_i` and the centre
`(σ e_i + ς e_j) / 2`, in doubled coordinates. -/
def tri (i j : Fin 4) (σ ς : ℤ) : Finset (Fin 4 → ℤ) :=
  {0, unit i (2 * σ), unit i σ + unit j ς}

/-- The point that belongs to a triangle, for the corner `0`. -/
theorem exists_base_triangle {i j : Fin 4} (hij : i ≠ j) {σ ς : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hς : ς = 1 ∨ ς = -1) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (η : ℝ) :
    ∃ a : Fin 4 → ℝ,
      (∀ d ∈ tri i j σ ς, omega κ η d a = omega κ η 0 a) ∧
        ∀ d, IsVertex d → d ∉ tri i j σ ς →
          (omega κ η 0 a).re + κ / 41 ≤ (omega κ η d a).re := by
  obtain ⟨k, m, hki, hkj, hmi, hmj, hkm, hu⟩ := exists_other i j hij
  obtain ⟨hΔ, hb1, hb2⟩ := det_bounds i j k m hij hki hkj hmi hmj hkm
  set Δ : ℝ := ((Gm i k * Gm j m - Gm i m * Gm j k : ℤ) : ℝ) with hΔdef
  have hΔ0 : Δ ≠ 0 := by
    rw [hΔdef]
    exact_mod_cast hΔ
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hς2 : (ς : ℝ) ^ 2 = 1 := by
    rcases hς with h | h <;> rw [h] <;> norm_num
  have hσa : |(σ : ℝ)| = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hςa : |(ς : ℝ)| = 1 := by
    rcases hς with h | h <;> rw [h] <;> norm_num
  set ak : ℝ := -(ς * κ) * (Gm i j * Gm j m : ℤ) / Δ with hak
  set am : ℝ := (ς * κ) * (Gm i j * Gm j k : ℤ) / Δ with ham
  set a : Fin 4 → ℝ := fun l =>
    if l = i then (σ : ℝ) / 2 else if l = j then (ς : ℝ) * κ else if l = k then ak else am with ha
  have hai : a i = σ / 2 := by simp [ha]
  have haj : a j = ς * κ := by simp [ha, hij.symm]
  have hak' : a k = ak := by simp [ha, hki, hkj]
  have ham' : a m = am := by simp [ha, hmi, hmj, hkm.symm]
  -- the sizes of the two other coordinates
  have hbound : ∀ N : ℤ, 41 * |N| ≤ 40 * |Gm i k * Gm j m - Gm i m * Gm j k| →
      |(ς * κ) * (N : ℝ) / Δ| ≤ 40 / 41 * κ := by
    intro N hN
    have hN' : 41 * |(N : ℝ)| ≤ 40 * |Δ| := by
      rw [hΔdef]
      exact_mod_cast hN
    rw [abs_div, abs_mul, abs_mul, hςa, one_mul, abs_of_pos hκ,
      div_le_iff₀ (abs_pos.2 hΔ0)]
    nlinarith
  have hkb : |ak| ≤ 40 / 41 * κ := by
    have e : ak = -((ς * κ) * (Gm i j * Gm j m : ℤ) / Δ) := by
      rw [hak]
      ring
    rw [e, abs_neg]
    exact hbound _ hb1
  have hmb : |am| ≤ 40 / 41 * κ := hbound _ hb2
  have hsmall : ∀ l, l ≠ i → |a l| ≤ κ := by
    intro l hl
    rcases cases_four hu l with h | h | h | h <;> subst h
    · exact absurd rfl hl
    · rw [haj, abs_mul, hςa, one_mul, abs_of_pos hκ]
    · rw [hak']
      linarith
    · rw [ham']
      linarith
  have S := sum_four hij hki hkj hmi hmj hkm hu
  -- the two rows of the matrix
  have rowi : row a i = 0 := by
    rw [row, S, hai, haj, hak', ham', Gm_diag, hak, ham]
    push_cast
    field_simp
    rw [hΔdef]
    push_cast
    ring
  have rowj : row a j = σ * Gm i j / 2 := by
    rw [row, S, hai, haj, hak', ham', Gm_diag, Gm_symm j i, hak, ham]
    push_cast
    field_simp
    ring
  -- the differences of `omega`
  have diff_re : ∀ d, (omega κ η d a).re - (omega κ η 0 a).re
      = ∑ l, (a l - pos d l) ^ 2 + kap κ d - ∑ l, a l ^ 2 := by
    intro d
    have h0 : kap κ 0 = 0 := by simp [kap]
    have p0 : ∀ l, pos 0 l = 0 := fun l => by simp [pos]
    simp only [omega, h0, p0, sub_zero, add_zero]
  have kap_odd : ∀ d : Fin 4 → ℤ, (∃ l, ¬ Even (d l)) → kap κ d = κ := fun d ⟨l, hl⟩ => by
    unfold kap
    exact if_neg fun h => hl (h l)
  have kap_even : kap κ (unit i (2 * σ)) = 0 := by
    unfold kap
    refine if_pos fun l => ?_
    by_cases h : l = i
    · subst h
      simp [unit]
    · simp [unit, h]
  -- the positions
  have pos_unit : ∀ (n : Fin 4) (s : ℤ), pos (unit n s) = Pi.single n ((s : ℝ) / 2) := by
    intro n s
    funext l
    by_cases h : l = n
    · subst h
      simp [pos, unit]
    · simp [pos, unit, h]
  have sq_single : ∀ (n : Fin 4) (c : ℝ),
      ∑ l, (a l - (Pi.single n c : Fin 4 → ℝ) l) ^ 2 = (∑ l, a l ^ 2) - 2 * a n * c + c ^ 2 := by
    intro n c
    have e : ∀ l, (a l - (Pi.single n c : Fin 4 → ℝ) l) ^ 2
        = a l ^ 2 + (if l = n then -(2 * a n * c) + c ^ 2 else 0) := fun l => by
      by_cases h : l = n
      · subst h
        rw [Pi.single_eq_same, if_pos rfl]
        ring
      · rw [Pi.single_eq_of_ne h, if_neg h]
        ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    ring
  have hpc : pos (unit i σ + unit j ς)
      = Pi.single i ((σ : ℝ) / 2) + Pi.single j ((ς : ℝ) / 2) := by
    rw [← pos_unit, ← pos_unit]
    funext l
    simp only [pos, Pi.add_apply, Int.cast_add]
    ring
  have sq_two : ∑ l, (a l - pos (unit i σ + unit j ς) l) ^ 2
      = (∑ l, a l ^ 2) - a i * σ - a j * ς + 1 / 2 := by
    rw [hpc, S, S]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
      Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hmi,
      Pi.single_eq_of_ne hmj, add_zero, zero_add, sub_zero]
    linear_combination (1 / 4 : ℝ) * hσ2 + (1 / 4 : ℝ) * hς2
  have kap_c : kap κ (unit i σ + unit j ς) = κ := by
    refine kap_odd _ ⟨i, ?_⟩
    have e : (unit i σ + unit j ς) i = σ := by simp [unit, hij]
    rw [e, Int.not_even_iff_odd]
    rcases hσ with h | h <;> rw [h] <;> decide
  have bil_single : ∀ (n : Fin 4) (c : ℝ), bil a (Pi.single n c) = row a n * c := by
    intro n c
    rw [bil_eq_row]
    rw [Finset.sum_eq_single n (fun l _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have bil_single_single : ∀ (n n' : Fin 4) (c c' : ℝ),
      bil (Pi.single n c) (Pi.single n' c') = (Gm n n' : ℝ) * c * c' := by
    intro n n' c c'
    rw [bil]
    rw [Finset.sum_eq_single n (fun l _ h => Finset.sum_eq_zero fun q _ => by
        rw [Pi.single_eq_of_ne h, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single n' (fun q _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, Pi.single_eq_same]
  have bil_add_right : ∀ x y z : Fin 4 → ℝ, bil x (y + z) = bil x y + bil x z := fun x y z => by
    simp only [bil_eq_row, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have p0 : pos 0 = 0 := by
    funext l
    simp [pos]
  have im_eq : ∀ d, bil (pos d) (pos d) = 2 * bil a (pos d) →
      G η (a - pos d) = G η (a - pos 0) := by
    intro d h
    rw [p0, sub_zero]
    unfold G
    rw [bil_sub_sub, h]
    ring
  refine ⟨a, fun d hd => ?_, fun d hd hnot => ?_⟩
  · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · rfl
    · refine Complex.ext ?_ (im_eq _ ?_)
      · have h := diff_re (unit i (2 * σ))
        rw [kap_even, pos_unit, sq_single, hai] at h
        push_cast at h
        nlinarith
      · rw [pos_unit, bil_single_single, bil_single, Gm_diag, rowi]
        simp
    · refine Complex.ext ?_ (im_eq _ ?_)
      · have h := diff_re (unit i σ + unit j ς)
        rw [kap_c, sq_two, hai, haj] at h
        have e1 : (σ : ℝ) / 2 * σ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hσ2
        have e2 : (ς : ℝ) * κ * ς = κ := by linear_combination κ * hς2
        linarith
      · have hs : bil (Pi.single i ((σ : ℝ) / 2)) (Pi.single j ((ς : ℝ) / 2))
            = bil (Pi.single j ((ς : ℝ) / 2)) (Pi.single i ((σ : ℝ) / 2)) := bil_symm _ _
        have hq : bil (pos (unit i σ + unit j ς)) (pos (unit i σ + unit j ς))
            = 2 * ((Gm i j : ℝ) * (σ / 2) * (ς / 2)) := by
          rw [hpc, bil_add_right, bil_symm, bil_add_right, bil_symm (_ + _), bil_add_right]
          rw [bil_single_single, bil_single_single, bil_single_single, bil_single_single,
            Gm_diag, Gm_diag, Gm_symm j i]
          push_cast
          ring
        rw [hq, hpc, bil_add_right, bil_single, bil_single, rowi, rowj]
        ring
  · have hd' := near_or_far i hσ d hd
    rw [← sub_nonneg]
    have key : κ / 41 ≤ (omega κ η d a).re - (omega κ η 0 a).re := by
      rw [diff_re]
      rcases hd' with hfar | ⟨n, τ, hτ, rfl⟩
      · have := far_bound hσ hκ hκ' hai hsmall d hfar
        linarith
      · have hτ2 : (τ : ℝ) ^ 2 = 1 := by
          rcases hτ with h | h <;> rw [h] <;> norm_num
        have hτa : |(τ : ℝ)| = 1 := by
          rcases hτ with h | h <;> rw [h] <;> norm_num
        by_cases hni : n = i
        · exfalso
          subst hni
          refine hnot ?_
          have e : unit n σ + unit n τ = 0 ∨ unit n σ + unit n τ = unit n (2 * σ) := by
            have hst : σ + τ = 0 ∨ σ + τ = 2 * σ := by omega
            have e' : unit n σ + unit n τ = unit n (σ + τ) := by
              unfold unit
              rw [Pi.single_add]
            rcases hst with h | h
            · exact Or.inl (by rw [e', h]; exact Pi.single_zero n)
            · exact Or.inr (by rw [e', h])
          simp only [tri, Finset.mem_insert, Finset.mem_singleton]
          rcases e with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · have hk : kap κ (unit i σ + unit n τ) = κ := by
            refine kap_odd _ ⟨i, ?_⟩
            have e : (unit i σ + unit n τ) i = σ := by
              simp [unit, Ne.symm hni]
            rw [e, Int.not_even_iff_odd]
            rcases hσ with h | h <;> rw [h] <;> decide
          have hsq : ∑ l, (a l - pos (unit i σ + unit n τ) l) ^ 2
              = (∑ l, a l ^ 2) - a n * τ := by
            have e : pos (unit i σ + unit n τ)
                = Pi.single i ((σ : ℝ) / 2) + Pi.single n ((τ : ℝ) / 2) := by
              rw [← pos_unit, ← pos_unit]
              funext l
              simp only [pos, Pi.add_apply, Int.cast_add]
              ring
            have split : ∀ l, (a l - pos (unit i σ + unit n τ) l) ^ 2 = a l ^ 2
                + (if l = i then -(2 * a i * (σ / 2)) + (σ / 2) ^ 2 else 0)
                + (if l = n then -(2 * a n * (τ / 2)) + (τ / 2) ^ 2 else 0) := by
              intro l
              rw [e, Pi.add_apply]
              by_cases h1 : l = i
              · subst h1
                rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hni), if_pos rfl,
                  if_neg (Ne.symm hni)]
                ring
              by_cases h2 : l = n
              · subst h2
                rw [Pi.single_eq_same, Pi.single_eq_of_ne h1, if_pos rfl, if_neg h1]
                ring
              · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, if_neg h1, if_neg h2]
                ring
            simp_rw [split]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.sum_ite_eq', if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ n), hai]
            linear_combination (-1 / 4 : ℝ) * hσ2 + (1 / 4 : ℝ) * hτ2
          rw [hk, hsq]
          by_cases hnj : n = j
          · subst hnj
            rcases eq_or_ne τ ς with h | h
            · refine absurd ?_ hnot
              simp [tri, h]
            · have h' : τ = -ς := by omega
              rw [haj, h']
              push_cast
              have e2 : (ς : ℝ) * κ * -ς = -κ := by linear_combination (-κ) * hς2
              linarith
          · have hab : |a n| ≤ 40 / 41 * κ := by
              rcases cases_four hu n with h | h | h | h
              · exact absurd h hni
              · exact absurd h hnj
              · rw [h, hak']
                exact hkb
              · rw [h, ham']
                exact hmb
            have h1 : a n * τ ≤ 40 / 41 * κ := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, hτa, mul_one]
              exact hab
            linarith
    linarith

/-- **The linear parts of a triangle are independent.** -/
theorem surjective_triangle {i j : Fin 4} (hij : i ≠ j) {σ ς : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hς : ς = 1 ∨ ς = -1) {η : ℝ} (hη : η ≠ 0) (c₁ c₂ : ℂ) :
    ∃ a : Fin 4 → ℝ, lin η (unit i (2 * σ)) a = c₁ ∧ lin η (unit i σ + unit j ς) a = c₂ := by
  obtain ⟨k, m, hki, hkj, hmi, hmj, hkm, hu⟩ := exists_other i j hij
  obtain ⟨hΔ, -, -⟩ := det_bounds i j k m hij hki hkj hmi hmj hkm
  set Δ : ℝ := ((Gm i k * Gm j m - Gm i m * Gm j k : ℤ) : ℝ) with hΔdef
  have hΔ0 : Δ ≠ 0 := by
    rw [hΔdef]
    exact_mod_cast hΔ
  have hσ2 : (σ : ℝ) * σ = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hς2 : (ς : ℝ) * ς = 1 := by
    rcases hς with h | h <;> rw [h] <;> norm_num
  have S := sum_four hij hki hkj hmi hmj hkm hu
  -- the two coordinates `a i`, `a j` and the two rows
  set x : ℝ := σ * c₁.re / 2 with hx
  set y : ℝ := ς * (c₂.re - c₁.re / 2) with hy
  set P : ℝ := σ * c₁.im / η - Gm i j * y with hP
  set Q : ℝ := ς * (2 * c₂.im - c₁.im) / η - Gm j i * x with hQ
  set ak : ℝ := (P * Gm j m - Gm i m * Q) / Δ with hak
  set am : ℝ := (Gm i k * Q - P * Gm j k) / Δ with ham
  set a : Fin 4 → ℝ := fun l =>
    if l = i then x else if l = j then y else if l = k then ak else am with ha
  have hai : a i = x := by simp [ha]
  have haj : a j = y := by simp [ha, hij.symm]
  have hak' : a k = ak := by simp [ha, hki, hkj]
  have ham' : a m = am := by simp [ha, hmi, hmj, hkm.symm]
  have rowi : row a i = σ * c₁.im / η := by
    have h : Gm i k * ak + Gm i m * am = P := by
      rw [hak, ham]
      field_simp
      rw [hΔdef]
      push_cast
      ring
    rw [row, S, hai, haj, hak', ham', Gm_diag]
    push_cast
    rw [hP] at h
    linear_combination h
  have rowj : row a j = ς * (2 * c₂.im - c₁.im) / η := by
    have h : Gm j k * ak + Gm j m * am = Q := by
      rw [hak, ham]
      field_simp
      rw [hΔdef]
      push_cast
      ring
    rw [row, S, hai, haj, hak', ham', Gm_diag]
    push_cast
    rw [hQ] at h
    linear_combination h
  have cast_unit : ∀ (n : Fin 4) (s : ℤ),
      (fun l => ((unit n s l : ℤ) : ℝ)) = Pi.single n (s : ℝ) := by
    intro n s
    funext l
    by_cases h : l = n
    · subst h
      simp [unit]
    · simp [unit, h]
  have sum_single : ∀ (n : Fin 4) (s : ℝ), ∑ l, a l * (Pi.single n s : Fin 4 → ℝ) l = a n * s := by
    intro n s
    rw [Finset.sum_eq_single n (fun l _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have bil_single : ∀ (n : Fin 4) (s : ℝ), bil a (Pi.single n s) = row a n * s := by
    intro n s
    rw [bil_eq_row]
    rw [Finset.sum_eq_single n (fun l _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  refine ⟨a, ?_, ?_⟩
  · refine Complex.ext ?_ ?_
    · change ∑ l, a l * ((unit i (2 * σ) l : ℤ) : ℝ) = c₁.re
      rw [show (∑ l, a l * ((unit i (2 * σ) l : ℤ) : ℝ)) = a i * ((2 * σ : ℤ) : ℝ) by
        rw [← sum_single i]
        exact Finset.sum_congr rfl fun l _ => by rw [← cast_unit], hai, hx]
      push_cast
      linear_combination c₁.re * hσ2
    · change η / 2 * bil a (fun l => ((unit i (2 * σ) l : ℤ) : ℝ)) = c₁.im
      rw [cast_unit, bil_single, rowi]
      push_cast
      field_simp
      linear_combination c₁.im * hσ2
  · have e : (fun l => (((unit i σ + unit j ς) l : ℤ) : ℝ))
        = Pi.single i (σ : ℝ) + Pi.single j (ς : ℝ) := by
      rw [← cast_unit, ← cast_unit]
      funext l
      simp only [Pi.add_apply, Int.cast_add]
    refine Complex.ext ?_ ?_
    · change ∑ l, a l * (((unit i σ + unit j ς) l : ℤ) : ℝ) = c₂.re
      have h : ∀ l, (((unit i σ + unit j ς) l : ℤ) : ℝ)
          = (Pi.single i (σ : ℝ) : Fin 4 → ℝ) l + (Pi.single j (ς : ℝ) : Fin 4 → ℝ) l :=
        fun l => congrFun e l
      simp_rw [h, mul_add]
      rw [Finset.sum_add_distrib, sum_single, sum_single, hai, haj, hx, hy]
      linear_combination (c₁.re / 2) * hσ2 + (c₂.re - c₁.re / 2) * hς2
    · change η / 2 * bil a (fun l => (((unit i σ + unit j ς) l : ℤ) : ℝ)) = c₂.im
      have hadd : ∀ y z : Fin 4 → ℝ, bil a (y + z) = bil a y + bil a z := fun y z => by
        simp only [bil_eq_row, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [e, hadd, bil_single, bil_single, rowi, rowj]
      field_simp
      linear_combination c₁.im * hσ2 + (2 * c₂.im - c₁.im) * hς2

end SmoothAsphericalDimFour.Planes

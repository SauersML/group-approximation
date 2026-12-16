/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FirstOrderRadicalClass.Class
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The group SL₂(k) in characteristic 2 is in the class

Let `k` be a field with `2 = 0` that contains an element `s` with `s⁴ ≠ 1` and
`s ≠ 0`. Then `SL₂(k)` is in the class (`sl2_inK`). In characteristic 2 this group has trivial
centre, so there is no need to pass to a quotient. All calculations are done with explicit
matrices; inverses in `k` are given by equations such as `r * j = 1`.
-/

@[expose] public section

namespace FirstOrderRadicalClass

variable {k : Type*} [Field k]

/-- The group of 2 by 2 matrices of determinant 1. -/
abbrev SL2 (k : Type*) [Field k] : Type _ := Matrix.SpecialLinearGroup (Fin 2) k

/-- The matrix with rows `a, b` and `c, d`. -/
def mk2 (a b c d : k) (h : a * d - b * c = 1) : SL2 k :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

theorem mk2_congr {a b c d a' b' c' d' : k} {h : a * d - b * c = 1}
    {h' : a' * d' - b' * c' = 1} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    mk2 a b c d h = mk2 a' b' c' d' h' := by
  subst ha hb hc hd
  rfl

theorem mk2_mul (a b c d a' b' c' d' : k) (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) :
    mk2 a b c d h * mk2 a' b' c' d' h' =
      mk2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        (by linear_combination (a' * d' - b' * c') * h + h') :=
  Subtype.ext (Matrix.mul_fin_two _ _ _ _ _ _ _ _)

theorem mk2_one (h : (1 : k) * 1 - 0 * 0 = 1) : mk2 (1 : k) 0 0 1 h = 1 :=
  Subtype.ext Matrix.one_fin_two.symm

theorem exists_mk2 (g : SL2 k) : ∃ (a b c d : k) (h : a * d - b * c = 1), g = mk2 a b c d h := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact ⟨g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1, h, Subtype.ext (Matrix.eta_fin_two _)⟩

theorem mk2_inj {a b c d a' b' c' d' : k} {h : a * d - b * c = 1}
    {h' : a' * d' - b' * c' = 1} (e : mk2 a b c d h = mk2 a' b' c' d' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e' : !![a, b; c, d] = !![a', b'; c', d'] := congrArg Subtype.val e
  exact ⟨congrFun (congrFun e' 0) 0, congrFun (congrFun e' 0) 1, congrFun (congrFun e' 1) 0,
    congrFun (congrFun e' 1) 1⟩

/-- In characteristic 2 the only square root of 1 is 1. -/
theorem eq_one_of_sq (h2 : (2 : k) = 0) {x : k} (hx : x * x = 1) : x = 1 := by
  have h : (x - 1) * (x - 1) = 0 := by linear_combination hx + (1 - x) * h2
  exact sub_eq_zero.1 (mul_self_eq_zero.1 h)

/-! ### Two kinds of matrices -/

/-- The companion matrix with rows `0, -i` and `e, t`, where `e * i = 1`. -/
def Mt (e i t : k) (h : e * i = 1) : SL2 k := mk2 0 (-i) e t (by linear_combination h)

/-- The diagonal matrix with entries `r` and `j`, where `r * j = 1`. -/
def Dl (r j : k) (h : r * j = 1) : SL2 k := mk2 r 0 0 j (by linear_combination h)

/-- Every nontrivial element is conjugate to a companion matrix. -/
theorem exists_companion (h2 : (2 : k) = 0) {g : SL2 k} (hg : g ≠ 1) :
    ∃ (P : SL2 k) (e i t : k) (h : e * i = 1), g * P = P * Mt e i t h := by
  obtain ⟨a, b, c, d, hd, rfl⟩ := exists_mk2 g
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      have hne : d - a ≠ 0 := by
        intro h0
        have hda : d = a := sub_eq_zero.1 h0
        rw [hda] at hd
        have ha1 : a = 1 := eq_one_of_sq h2 (by linear_combination hd)
        exact hg ((mk2_congr ha1 rfl rfl (hda.trans ha1)).trans (mk2_one (by ring)))
      obtain ⟨i, hi⟩ : ∃ i, (d - a) * i = 1 := ⟨(d - a)⁻¹, mul_inv_cancel₀ hne⟩
      refine ⟨mk2 1 (a * i) 1 (d * i) (by linear_combination hi), d - a, i, a + d, hi, ?_⟩
      unfold Mt
      rw [mk2_mul, mk2_mul]
      exact mk2_congr (by linear_combination (-a) * hi) (by linear_combination (-i) * hd)
        (by linear_combination (-d) * hi) (by linear_combination (-i) * hd)
    · obtain ⟨u, hu⟩ : ∃ u, b * u = 1 := ⟨b⁻¹, mul_inv_cancel₀ hb⟩
      refine ⟨mk2 0 (-1) 1 (-(d * u)) (by ring), -b, -u, a + d, by linear_combination hu, ?_⟩
      unfold Mt
      rw [mk2_mul, mk2_mul]
      exact mk2_congr (by ring) (by linear_combination (-d) * hu)
        (by linear_combination (-d) * hu) (by linear_combination u * hd)
  · obtain ⟨i, hi⟩ : ∃ i, c * i = 1 := ⟨c⁻¹, mul_inv_cancel₀ hc⟩
    refine ⟨mk2 1 (a * i) 0 1 (by ring), c, i, a + d, hi, ?_⟩
    unfold Mt
    rw [mk2_mul, mk2_mul]
    exact mk2_congr (by linear_combination (-a) * hi) (by linear_combination (-b) * hi - i * hd)
      (by ring) (by linear_combination a * hi)

/-- A companion matrix with trace `r + j` is conjugate to the diagonal matrix. -/
theorem companion_diag {e i r j w : k} (h : e * i = 1) (hr : r * j = 1) (hw : (r - j) * w = 1) :
    ∃ P : SL2 k, Mt e i (r + j) h * P = P * Dl r j hr := by
  refine ⟨mk2 1 (i * w) (-(e * r)) (-(j * w)) (by linear_combination (r * w) * h + hw), ?_⟩
  unfold Mt Dl
  rw [mk2_mul, mk2_mul]
  exact mk2_congr (by linear_combination r * h) (by ring) (by linear_combination (-e) * hr)
    (by linear_combination w * h - w * hr)

/-- An upper triangular matrix with diagonal `r, j` is conjugate to the diagonal matrix. -/
theorem upper_diag {r j w : k} (m : k) (hr : r * j = 1) (hw : (r - j) * w = 1) :
    ∃ P : SL2 k, mk2 r m 0 j (by linear_combination hr) * P = P * Dl r j hr := by
  refine ⟨mk2 1 (-(m * w)) 0 1 (by ring), ?_⟩
  unfold Dl
  rw [mk2_mul, mk2_mul]
  exact mk2_congr (by ring) (by linear_combination (-m) * hw) (by ring) (by ring)

/-- A lower triangular matrix with diagonal `j, r` is conjugate to the diagonal matrix with
entries `r, j`. -/
theorem lower_diag {r j w : k} (q : k) (hr : r * j = 1) (hw : (r - j) * w = 1) :
    ∃ P : SL2 k, mk2 j 0 q r (by linear_combination hr) * P = P * Dl r j hr := by
  refine ⟨mk2 0 (-1) 1 (q * w) (by ring), ?_⟩
  unfold Dl
  rw [mk2_mul, mk2_mul]
  exact mk2_congr (by ring) (by ring) (by ring) (by linear_combination q * hw)

/-! ### Relations between them -/

theorem scaled {e i r j : k} (h : e * i = 1) (hr : r * j = 1) : e * j * (i * r) = 1 := by
  linear_combination (r * j) * h + hr

/-- A companion matrix is a lower triangular matrix times another companion matrix. -/
theorem companion_eq_lower_mul {e i r j : k} (t : k) (h : e * i = 1) (hr : r * j = 1) :
    Mt e i t h = mk2 j 0 ((r * t - t) * (e * j)) r (by linear_combination hr) *
      Mt (e * j) (i * r) t (scaled h hr) := by
  unfold Mt
  rw [mk2_mul]
  exact mk2_congr (by ring) (by linear_combination i * hr) (by linear_combination (-e) * hr)
    (by linear_combination ((r * t - t) * (r * j)) * h + (r * t - t) * hr)

/-- A companion matrix is a product of two matrices with trace `r + j`. -/
theorem companion_eq_mul {e i r j : k} (t : k) (h : e * i = 1) (hr : r * j = 1) :
    Mt e i t h = Mt (e * j) (i * r) (r + j) (scaled h hr) *
      mk2 r ((t - (r + j) * j) * (i * r)) 0 j (by linear_combination hr) := by
  unfold Mt
  rw [mk2_mul]
  exact mk2_congr (by ring) (by linear_combination i * hr) (by linear_combination (-e) * hr)
    (by linear_combination (-(t - (r + j) * j) * (r * j)) * h + (-(t - (r + j) * j)) * hr)

/-- Conjugation of a companion matrix by a diagonal matrix. -/
theorem diag_mul_companion {e i s s' : k} (t : k) (h : e * i = 1) (hs : s * s' = 1)
    (hr : s * s * (s' * s') = 1) :
    Dl s s' hs * Mt e i t h = Mt (e * (s' * s')) (i * (s * s)) t (scaled h hr) * Dl s s' hs := by
  unfold Mt Dl
  rw [mk2_mul, mk2_mul]
  exact mk2_congr (by ring) (by linear_combination (i * s) * hs)
    (by linear_combination (-(s' * e)) * hs) (by ring)

/-- Only 1 commutes with two companion matrices that differ by the factor `j`. -/
theorem eq_one_of_comm_companions (h2 : (2 : k) = 0) {e i r j w t : k} (h : e * i = 1)
    (hr : r * j = 1) (hw : (r - j) * w = 1) {y : SL2 k}
    (h₁ : y * Mt e i t h = Mt e i t h * y)
    (h₂ : y * Mt (e * j) (i * r) t (scaled h hr) = Mt (e * j) (i * r) t (scaled h hr) * y) :
    y = 1 := by
  obtain ⟨p, q, z, v, hy, rfl⟩ := exists_mk2 y
  unfold Mt at h₁ h₂
  rw [mk2_mul, mk2_mul] at h₁ h₂
  obtain ⟨E₁, E₂, _, _⟩ := mk2_inj h₁
  obtain ⟨F₁, _, _, _⟩ := mk2_inj h₂
  have hq : q * e * (r - j) = 0 := by linear_combination r * E₁ - F₁
  have q0 : q = 0 := by
    linear_combination (i * w) * hq - (q * ((r - j) * w)) * h - q * hw
  have z0 : z = 0 := by linear_combination e * E₁ - (e * e) * q0 - z * h
  have pv : p = v := by linear_combination (-e) * E₂ + (t * e) * q0 - (p - v) * h
  have p1 : p = 1 := eq_one_of_sq h2 (by linear_combination hy + p * pv + z * q0)
  have v1 : v = 1 := pv.symm.trans p1
  subst q0 z0 p1 v1
  exact mk2_one _

/-! ### The conditions -/

section conj

variable {G : Type*} [Group G]

theorem eq_cj {n m x : G} (h : n * x = x * m) : n = cj x m := by
  rw [cj, ← h, mul_inv_cancel_right]

theorem eq_cj_inv {n m x : G} (h : n * x = x * m) : m = cj x⁻¹ n := by
  rw [cj, inv_inv, mul_assoc, h, inv_mul_cancel_left]

/-- If `D` is a product of a conjugate of `g` and a conjugate of its inverse, and `h` is a product
of two conjugates of `D`, then `h` is a product of four conjugates. -/
theorem eq_wd {g D h x y a b : G} (hD : D = cj x g * (cj y g)⁻¹) (hh : h = cj a D * cj b D) :
    h = wd (a * x) (a * y) (b * x) (b * y) g := by
  rw [wd_eq, hh, hD, cj_mul, cj_mul, cj_inv, cj_inv, cj_cj, cj_cj, cj_cj, cj_cj]
  simp only [mul_assoc]

end conj

theorem sl2_inK (h2 : (2 : k) = 0) {s s' : k} (hs : s * s' = 1) (hne : s * s * (s * s) ≠ 1) :
    InK (SL2 k) := by
  have hr : s * s * (s' * s') = 1 := by linear_combination (s * s' + 1) * hs
  have hw0 : s * s - s' * s' ≠ 0 := by
    intro h0
    apply hne
    linear_combination (s * s) * h0 + hr
  obtain ⟨w, hw⟩ : ∃ w, (s * s - s' * s') * w = 1 := ⟨_, mul_inv_cancel₀ hw0⟩
  -- the diagonal matrix is a conjugate of `g` times a conjugate of the inverse of `g`
  have F₁ : ∀ g : SL2 k, g ≠ 1 → ∃ x y, Dl (s * s) (s' * s') hr = cj x g * (cj y g)⁻¹ := by
    intro g hg
    obtain ⟨P, e, i, t, h, hP⟩ := exists_companion h2 hg
    obtain ⟨P', hP'⟩ := lower_diag ((s * s * t - t) * (e * (s' * s'))) hr hw
    have e₁ : Mt e i t h = cj P⁻¹ g := eq_cj_inv hP
    have e₂ : Mt (e * (s' * s')) (i * (s * s)) t (scaled h hr) = cj (Dl s s' hs) (Mt e i t h) :=
      eq_cj (diag_mul_companion t h hs hr).symm
    have e₃ := companion_eq_lower_mul t h hr
    have e₄ := eq_cj_inv hP'
    have e₅ := eq_mul_inv_of_mul_eq e₃.symm
    refine ⟨P'⁻¹ * P⁻¹, P'⁻¹ * Dl s s' hs * P⁻¹, ?_⟩
    rw [e₄, e₅, e₂, e₁, cj_mul, cj_inv, cj_cj, cj_cj, cj_cj]
  -- every element is a product of two conjugates of the diagonal matrix
  have F₂ : ∀ g : SL2 k, ∃ a b,
      g = cj a (Dl (s * s) (s' * s') hr) * cj b (Dl (s * s) (s' * s') hr) := by
    intro g
    by_cases hg : g = 1
    · obtain ⟨P', hP'⟩ := lower_diag 0 hr hw
      refine ⟨1, P', ?_⟩
      rw [← eq_cj hP', cj_one, hg]
      unfold Dl
      rw [mk2_mul]
      refine (mk2_one (by ring)).symm.trans ?_
      exact mk2_congr (by linear_combination -hr) (by ring) (by ring) (by linear_combination -hr)
    · obtain ⟨P, e, i, t, h, hP⟩ := exists_companion h2 hg
      obtain ⟨P₁, hP₁⟩ := companion_diag (scaled h hr) hr hw
      obtain ⟨P₂, hP₂⟩ := upper_diag ((t - (s * s + s' * s') * (s' * s')) * (i * (s * s))) hr hw
      refine ⟨P * P₁, P * P₂, ?_⟩
      rw [eq_cj hP, companion_eq_mul t h hr, cj_mul, eq_cj hP₁, eq_cj hP₂, cj_cj, cj_cj]
  have F : ∀ g : SL2 k, g ≠ 1 → ∀ h : SL2 k, ∃ x₁ y₁ x₂ y₂, h = wd x₁ y₁ x₂ y₂ g := by
    intro g hg h
    obtain ⟨x, y, hD⟩ := F₁ g hg
    obtain ⟨a, b, hh⟩ := F₂ h
    exact ⟨_, _, _, _, eq_wd hD hh⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g => ?_⟩
  · by_cases hg : g = 1
    · exact ⟨1, 1, 1, 1, by rw [hg]; simp [wd, cj]⟩
    · exact F g hg g
  · by_cases hg : g = 1
    · exact ⟨1, 1, 1, 1, fun z => by rw [hg]; simp [wd, cj]⟩
    · obtain ⟨x₁, y₁, x₂, y₂, e⟩ := F g hg h
      exact ⟨x₁, y₁, x₂, y₂, fun z => by rw [← e, inv_mul_cancel, one_mul, mul_one]⟩
  · by_cases hg : g = 1
    · exact ⟨1, 1, fun y _ _ z => by rw [hg]; simp [cj]⟩
    · obtain ⟨P, e, i, t, h, hP⟩ := exists_companion h2 hg
      have e₁ : Mt e i t h = cj P⁻¹ g := eq_cj_inv hP
      have e₂ : Mt (e * (s' * s')) (i * (s * s)) t (scaled h hr) = cj (Dl s s' hs * P⁻¹) g := by
        rw [eq_cj (diag_mul_companion t h hs hr).symm, e₁, cj_cj]
      refine ⟨P⁻¹, Dl s s' hs * P⁻¹, fun y h₁ h₂ z => ?_⟩
      rw [← e₁] at h₁
      rw [← e₂] at h₂
      rw [eq_one_of_comm_companions h2 h hr hw h₁ h₂, one_mul, mul_one]

/-! ### An element of infinite order -/

theorem Dl_pow {s s' : k} (hs : s * s' = 1) (n : ℕ) :
    ∃ h : s ^ n * s' ^ n = 1, Dl s s' hs ^ n = Dl (s ^ n) (s' ^ n) h := by
  induction n with
  | zero =>
    refine ⟨by ring, ?_⟩
    rw [pow_zero]
    unfold Dl
    refine (mk2_one (by ring)).symm.trans ?_
    exact mk2_congr (by ring) rfl rfl (by ring)
  | succ n ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨by linear_combination (s * s') * h + hs, ?_⟩
    rw [pow_succ, e]
    unfold Dl
    rw [mk2_mul]
    exact mk2_congr (by ring) (by ring) (by ring) (by ring)

theorem Dl_pow_ne_one {s s' : k} (hs : s * s' = 1) (hinf : ∀ n : ℕ, 0 < n → s ^ n ≠ 1) {n : ℕ}
    (hn : 0 < n) : Dl s s' hs ^ n ≠ 1 := by
  intro e
  obtain ⟨h, e'⟩ := Dl_pow hs n
  rw [e', ← mk2_one (k := k) (by ring)] at e
  unfold Dl at e
  exact hinf n hn (mk2_inj e).1

/-! ### The field of rational functions over the field with two elements -/

/-- The field of rational functions over the field with two elements. -/
abbrev RatF : Type := FractionRing (Polynomial (ZMod 2))

theorem ratF_two : (2 : RatF) = 0 := by
  have h : (2 : Polynomial (ZMod 2)) = 0 := by
    have h' : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    exact_mod_cast h'
  have h' := congrArg (algebraMap (Polynomial (ZMod 2)) RatF) h
  rwa [map_ofNat, map_zero] at h'

/-- The variable. -/
noncomputable def ratX : RatF := algebraMap (Polynomial (ZMod 2)) RatF Polynomial.X

theorem ratX_pow_ne_one (n : ℕ) (hn : 0 < n) : ratX ^ n ≠ 1 := by
  intro h
  have h1 : algebraMap (Polynomial (ZMod 2)) RatF (Polynomial.X ^ n) =
      algebraMap (Polynomial (ZMod 2)) RatF 1 := by
    rw [map_pow, map_one]
    exact h
  have h2 : (Polynomial.X ^ n : Polynomial (ZMod 2)) = 1 :=
    IsFractionRing.injective (Polynomial (ZMod 2)) RatF h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  omega

theorem ratX_ne_zero : ratX ≠ 0 := by
  intro h
  have h1 : algebraMap (Polynomial (ZMod 2)) RatF Polynomial.X =
      algebraMap (Polynomial (ZMod 2)) RatF 0 := by
    rw [map_zero]
    exact h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial (ZMod 2)) RatF h1)

theorem ratX_mul_inv : ratX * ratX⁻¹ = 1 := mul_inv_cancel₀ ratX_ne_zero

theorem sl2_ratF_inK : InK (SL2 RatF) := by
  refine sl2_inK ratF_two ratX_mul_inv ?_
  intro h
  have h4 : ratX ^ 4 = ratX * ratX * (ratX * ratX) := by ring
  exact ratX_pow_ne_one 4 (by norm_num) (h4.trans h)

end FirstOrderRadicalClass

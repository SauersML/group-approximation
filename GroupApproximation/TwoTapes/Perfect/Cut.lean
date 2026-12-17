import GroupApproximation.Sofic.Hyperlinear
import GroupApproximation.TwoTapes.Hotel.Fill
import GroupApproximation.TwoTapes.Lamps.Main
import GroupApproximation.TwoTapes.Near
import GroupApproximation.TwoTapes.Perfect.Rival

/-!
# If a central element does not go to `1`, then in some good models it is close to another scalar

Let `c` be central in a group, and suppose that arbitrarily good models do not send `c` close to `1`.  In a tracial ultraproduct
one could cut at a point of the spectrum of `c`.  Here is a proof in the matrices.  Let `ctr c M` be the normalised trace of the
matrix of `c`, and let `R` be the largest value that `|ctr c M - 1| ^ 2` can have, up to small errors, in arbitrarily good
models `M`.  Then `R > 0`.  In a good model that nearly reaches `R`, the matrix of `c` is close to the scalar `ctr c M`:
otherwise one of the two rivals in `Rival.lean` would be a good model with a larger value.

* `frequently_separated`: a hyperlinear group has arbitrarily good models that separate `c` from `1`;
* `late_vary`: the comparison with the rivals;
* `exists_near_scalar`: the statement of the title;
* `central_to_one`: if the matrices of `c` stay away from each scalar `ω ≠ 1` with `|ω| = 1`, then they go to `1` in all models;
* `not_isHyperlinear_of_away`: and then the group is not hyperlinear, unless `c = 1`.
-/

namespace GroupApproximation.TwoTapes.Perfect

open Matrix Filter Topology Lamps
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Scalars and the norm -/

section norm

variable {d : ℕ}

theorem fsq_le_of_mnorm (hd : d ≠ 0) {x : Mat d} {t : ℝ} (h : mnorm x ≤ t) : fsq x ≤ t ^ 2 * d := by
  have h1 := pow_le_pow_left₀ (mnorm_nonneg x) h 2
  rwa [mnorm_sq, msq_eq_fsq, div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))] at h1

theorem mnorm_of_zero (hd : d = 0) (x : Mat d) : mnorm x = 0 := by
  subst hd
  simp [mnorm, msq]

theorem mnorm_unitary (hd : d ≠ 0) (u : UMat d) : mnorm (u : Mat d) = 1 := by
  rw [← lnorm_unit]
  exact Hotel.lnorm_full hd (Full.unit u)

theorem mnorm_scalar (hd : d ≠ 0) (ω : ℂ) : mnorm (ω • (1 : Mat d)) = ‖ω‖ := by
  have h1 : (fun _ : Unit => ω • (1 : Mat d)) = ω • fun _ : Unit => (1 : Mat d) := rfl
  have h2 : mnorm (1 : Mat d) = 1 := mnorm_unitary hd 1
  rw [← lnorm_unit, h1, lnorm_smul, lnorm_unit, h2, mul_one]

end norm

variable {G : Type} [Group G]

/-- The normalised trace of the matrix of `c`. -/
def ctr (c : G) (M : Model G) : ℂ := trace (M.2 c : Mat M.1) / (M.1 : ℂ)

theorem trace_eq (c : G) {M : Model G} (hd : M.1 ≠ 0) : trace (M.2 c : Mat M.1) = (M.1 : ℂ) * ctr c M := by
  have h : (M.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [ctr]
  field_simp

theorem norm_ctr_le (c : G) {M : Model G} (hd : M.1 ≠ 0) : ‖ctr c M‖ ≤ 1 := by
  have hd0 : (0 : ℝ) < M.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have h1 := norm_trace_sq_le (M.2 c : Mat M.1)
  rw [fsq_unitary, Fintype.card_fin, trace_eq c hd, norm_mul, Complex.norm_natCast] at h1
  have h2 : ((M.1 : ℝ) * ‖ctr c M‖) ^ 2 ≤ ((M.1 : ℝ) * 1) ^ 2 := by
    rw [mul_one, sq (M.1 : ℝ)]
    exact h1
  have h3 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  exact le_of_mul_le_mul_left h3 hd0

theorem mnorm_sub_one_sq (c : G) {M : Model G} (hd : M.1 ≠ 0) :
    mnorm ((M.2 c : Mat M.1) - 1) ^ 2 = 2 * (1 - (ctr c M).re) := by
  have hd0 : (M.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have h1 : ip (M.2 c : Mat M.1) 1 = M.1 * (ctr c M).re := by
    rw [ip, Matrix.mul_one, trace_conjTranspose, Complex.star_def, Complex.conj_re, trace_eq c hd,
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [mnorm_sq, msq_eq_fsq, fsq_sub, h1, fsq_unitary, fsq_one, Fintype.card_fin]
  field_simp
  ring

/-! ### Hyperlinear groups -/

/-- Arbitrarily good models separate `c` from `1`. -/
theorem frequently_separated (hG : IsHyperlinear G) {c : G} (hc1 : c ≠ 1) :
    ∃ᶠ M in late G, M.1 ≠ 0 ∧ 1 ≤ mnorm ((M.2 c : Mat M.1) - (M.2 1 : Mat M.1)) := by
  classical
  unfold Filter.Frequently
  intro hev
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 hev
  obtain ⟨M⟩ := hG (insert 1 (insert c F)) (min (δ ^ 2) 1) (lt_min (pow_pos hδ 2) one_pos)
  obtain ⟨φ, hφ1, hφ2, -⟩ := exists_fin_model fun g => (⟨M.map g, M.isUnitary g⟩ : unitaryGroup M.carrier ℂ)
  have hcard : (0 : ℝ) < Fintype.card M.carrier := Nat.cast_pos.2 M.nonempty
  have hfsq : ∀ A B : Matrix M.carrier M.carrier ℂ,
      fsq (A - B) = hsDistSq M.carrier A B * Fintype.card M.carrier := fun A B => by
    rw [hsDistSq, div_mul_cancel₀ _ hcard.ne', fsq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply]
  have h1 : AlmostHom F δ φ := fun a ha b hb => by
    refine mnorm_le_of_fsq M.nonempty hδ.le ?_
    rw [hφ1]
    show fsq (M.map (a * b) - M.map a * M.map b) ≤ _
    rw [hfsq]
    exact mul_le_mul_of_nonneg_right ((M.multiplicative a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
      b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))).trans (min_le_left _ _)) hcard.le
  refine h ⟨_, φ⟩ h1 ⟨M.nonempty.ne', ?_⟩
  have h3 := M.separated c (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) 1
    (Finset.mem_insert_self _ _) hc1
  have h4 : min (δ ^ 2) 1 ≤ 1 := min_le_right _ _
  have h5 : fsq ((φ c : Mat (Fintype.card M.carrier)) - (φ 1 : Mat (Fintype.card M.carrier)))
      = hsDistSq M.carrier (M.map c) (M.map 1) * Fintype.card M.carrier := by
    rw [hφ2, ← hfsq]
  show (1 : ℝ) ≤ mnorm ((φ c : Mat (Fintype.card M.carrier)) - (φ 1 : Mat (Fintype.card M.carrier)))
  rw [mnorm, Real.le_sqrt' one_pos, msq_eq_fsq, le_div_iff₀ hcard, h5]
  exact mul_le_mul_of_nonneg_right (by linarith) hcard.le

/-! ### The comparison with the rivals -/

/-- Suppose that good models do not have values above `R + ε₁`.  In a good model with a value of at least `R - ε₁` the real
part of `ζ • c` does not correlate with `c`. -/
theorem late_vary {c : G} (hc : ∀ g, c * g = g * c) {R ε₁ : ℝ} (h0 : 0 < ε₁) (h1 : ε₁ ≤ 1)
    (hP : ∀ᶠ M in late G, M.1 ≠ 0 → ‖ctr c M - 1‖ ^ 2 ≤ R + ε₁) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ᶠ M in late G, M.1 ≠ 0 → R - ε₁ ≤ ‖ctr c M - 1‖ ^ 2 → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖trace (part ζ (M.2 c : Mat M.1) * (M.2 c : Mat M.1)) - ctr c M * trace (part ζ (M.2 c : Mat M.1))‖
        ≤ M.1 * (2 * √(7 * ε₁) + 4 / L) := by
  classical
  obtain ⟨F, δ, hδ, hgood⟩ := eventually_late.1 hP
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min 1 (min (δ ^ 2 / 52) (ε₁ ^ 2 / 3)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hr1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have hrδ : 52 * r ≤ δ ^ 2 := by
    have h2 : r ≤ δ ^ 2 / 52 := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrε : 3 * r ≤ ε₁ ^ 2 := by
    have h2 : r ≤ ε₁ ^ 2 / 3 := by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨max 4 ⌈16 / r⌉₊, fun L hL => eventually_late.2
    ⟨insert c (F ∪ Finset.image₂ (· * ·) F F), r / 32, by positivity, fun M hM hd hRM ζ hζ => ?_⟩⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hLr : 16 / r ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hL))
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hcard : Fintype.card (Fin M.1) = M.1 := Fintype.card_fin _
  have hd0 : 0 < M.1 := Nat.pos_of_ne_zero hd
  obtain ⟨κ, E, hκ, hE, e1, e2, e3, hψ⟩ := exists_rivals M.2 (by rw [hcard]; exact hd0) hc (F := F)
    (Finset.mem_insert_self c _)
    (fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
    (fun g hg g' hg' => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg')))
    hr0 hr1 (fun a ha b hb => by rw [hcard]; exact fsq_le_of_mnorm hd (hM a ha b hb)) hL4 hLr hζ
  have hz : ∑ a, E a = Fintype.card (Fin M.1) * ctr c M := by
    rw [e1, hcard]
    exact trace_eq c hd
  have key : ‖∑ a, (κ a : ℂ) * (E a - ctr c M)‖ ≤ Fintype.card (Fin M.1) * (2 * √(7 * ε₁) + 4 / L) := by
    refine vary hκ L hE hz (by rw [hcard]; exact hd0) hL4 fun b => ?_
    obtain ⟨ψ, hψ1, hψ2⟩ := hψ b
    obtain ⟨φ, hφ1, -, hφ3⟩ := exists_fin_model ψ
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Fintype.card (Lev (hgt κ L b)) := ⟨_, rfl⟩
    have hKs : K = ∑ a, (hgt κ L b a : ℝ) := by rw [hK, card_lev]
    have hK0 : 0 < K := by
      rw [hKs]
      exact Finset.sum_pos (fun a _ => lt_of_lt_of_le (by positivity) (le_hgt hκ L hL4 b a))
        ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
    have hkn : 0 < Fintype.card (Lev (hgt κ L b)) := by
      rw [hK] at hK0
      exact Nat.cast_pos.1 hK0
    -- the rival is a good model
    have hAH : AlmostHom F δ φ := fun g hg g' hg' => by
      refine mnorm_le_of_fsq hkn hδ.le ?_
      rw [hφ1]
      refine (hψ1 g hg g' hg').trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrδ (Nat.cast_nonneg _)
    obtain ⟨w, hw⟩ : ∃ w, w = ctr c (⟨_, φ⟩ : Model G) := ⟨_, rfl⟩
    have h2 : ‖w - 1‖ ^ 2 ≤ R + ε₁ := by rw [hw]; exact hgood ⟨_, φ⟩ hAH hkn.ne'
    have h3 : ‖w‖ ≤ 1 := by rw [hw]; exact norm_ctr_le c (M := ⟨_, φ⟩) hkn.ne'
    have h4 : trace (ψ c : Matrix (Lev (hgt κ L b)) (Lev (hgt κ L b)) ℂ) = (K : ℂ) * w := by
      rw [← hφ3, hK, hw, Complex.ofReal_natCast]
      exact trace_eq c (M := ⟨_, φ⟩) hkn.ne'
    -- so the weighted trace is not further from `1` either
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ a, (hgt κ L b a : ℂ) * E a := ⟨_, rfl⟩
    have h5 : ∑ a, (hgt κ L b a : ℂ) * (E a - 1) = s - (K : ℂ) := by
      rw [hs, hKs, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_natCast]; ring
    have h6 : ‖(K : ℂ) * w - s‖ ≤ ε₁ * K := by
      rw [h4, ← hs, ← hK] at hψ2
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hψ2.trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hrε (sq_nonneg _)
    have h7 : ‖s - (K : ℂ)‖ ≤ K * (ε₁ + ‖w - 1‖) := by
      have e : s - (K : ℂ) = (K : ℂ) * (w - 1) - ((K : ℂ) * w - s) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK0]
      linarith
    have h8 : ‖w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [h5, ← hKs]
    refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    have h9 : ε₁ * ‖w - 1‖ ≤ ε₁ * 2 := mul_le_mul_of_nonneg_left h8 h0.le
    have h10 : ε₁ * ε₁ ≤ ε₁ * 1 := mul_le_mul_of_nonneg_left h1 h0.le
    nlinarith
  have e4 : ∑ a, (κ a : ℂ) * (E a - ctr c M)
      = trace (part ζ (M.2 c : Mat M.1) * (M.2 c : Mat M.1)) - ctr c M * trace (part ζ (M.2 c : Mat M.1)) := by
    rw [← e2, ← e3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e4, hcard] at key
  exact key

/-- **If `c` does not go to `1`, then in some good models `c` is close to a scalar, and not to `1`.** -/
theorem exists_near_scalar {c : G} (hc : ∀ g, c * g = g * c) {s : ℝ} (hs : 0 < s)
    (hsep : ∃ᶠ M in late G, M.1 ≠ 0 ∧ s ≤ mnorm ((M.2 c : Mat M.1) - 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ M in late G, M.1 ≠ 0 ∧ c₀ ≤ ‖ctr c M - 1‖ ^ 2 ∧ ‖ctr c M‖ ≤ 1 ∧
      mnorm ((M.2 c : Mat M.1) - ctr c M • (1 : Mat M.1)) ≤ ε := by
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = {t | ∃ᶠ M in late G, M.1 ≠ 0 ∧ t ≤ ‖ctr c M - 1‖ ^ 2} := ⟨_, rfl⟩
  have hTi : ∀ t, t ∈ T ↔ ∃ᶠ M in late G, M.1 ≠ 0 ∧ t ≤ ‖ctr c M - 1‖ ^ 2 := fun t => by rw [hT]; rfl
  have hbdd : BddAbove T := by
    refine ⟨4, fun t ht => ?_⟩
    obtain ⟨M, hd, h⟩ := ((hTi t).1 ht).exists
    have h1 : ‖ctr c M - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_ctr_le c hd])
    nlinarith [norm_nonneg (ctr c M - 1)]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = (s ^ 2 / 2) ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t₀ := by rw [ht₀]; positivity
  have h0 : t₀ ∈ T := by
    refine (hTi _).2 (hsep.mono ?_)
    rintro M ⟨hd, h2⟩
    refine ⟨hd, ?_⟩
    have h6 := pow_le_pow_left₀ hs.le h2 2
    rw [mnorm_sub_one_sq c hd] at h6
    have h7 : 1 - (ctr c M).re ≤ ‖ctr c M - 1‖ := by
      have h8 := Complex.re_le_norm (1 - ctr c M)
      rwa [Complex.sub_re, Complex.one_re, norm_sub_rev] at h8
    rw [ht₀]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  obtain ⟨R, hR⟩ : ∃ R, R = sSup T := ⟨_, rfl⟩
  have hR0 : t₀ ≤ R := by rw [hR]; exact le_csSup hbdd h0
  refine ⟨t₀ / 2, half_pos ht0, fun ε hε => ?_⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min (min 1 (t₀ / 2)) (ε ^ 4 / 448) := ⟨_, rfl⟩
  have hε0 : 0 < ε₁ := by rw [hε₁]; exact lt_min (lt_min one_pos (half_pos ht0)) (by positivity)
  have hε1 : ε₁ ≤ 1 := by rw [hε₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεt : ε₁ ≤ t₀ / 2 := by rw [hε₁]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε4 : ε₁ ≤ ε ^ 4 / 448 := by rw [hε₁]; exact min_le_right _ _
  -- good models have no values above `R`
  have hP : ∀ᶠ M in late G, M.1 ≠ 0 → ‖ctr c M - 1‖ ^ 2 ≤ R + ε₁ := by
    by_contra hno
    have h1 : R + ε₁ ∈ T := (hTi _).2 ((Filter.not_eventually.1 hno).mono fun M hM => by
      rw [Classical.not_imp, not_le] at hM
      exact ⟨hM.1, hM.2.le⟩)
    have h2 := le_csSup hbdd h1
    rw [← hR] at h2
    linarith
  obtain ⟨L₀, hL₀⟩ := late_vary hc hε0 hε1 hP
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (16 / ε ^ 2)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ (max L₁ 1) := ⟨_, rfl⟩
  have hLa : L₀ ≤ L := by rw [hL]; exact le_max_left _ _
  have hLb : L₁ ≤ L := by rw [hL]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hLc : 1 ≤ L := by rw [hL]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL16 : 16 / ε ^ 2 ≤ L := hL₁.trans (Nat.cast_le.2 hLb)
  -- take a good model with a value close to `R`
  obtain ⟨t, ht, htR⟩ := exists_lt_of_lt_csSup ⟨_, h0⟩ (show R - ε₁ < sSup T by rw [← hR]; linarith)
  refine (((hTi t).1 ht).and_eventually (hL₀ L hLa)).mono ?_
  rintro M ⟨⟨hd, h1⟩, h2⟩
  have h3 := h2 hd (by linarith)
  refine ⟨hd, by linarith, norm_ctr_le c hd, ?_⟩
  have h4 := scalar_of_vary (M.2 c) (z := ctr c M) (θ := 2 * √(7 * ε₁) + 4 / L)
    (by rw [Fintype.card_fin]; exact trace_eq c hd) fun ζ hζ => by rw [Fintype.card_fin]; exact h3 ζ hζ
  rw [Fintype.card_fin] at h4
  refine mnorm_le_of_fsq (Nat.pos_of_ne_zero hd) hε.le
    (h4.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  have h5 : √(7 * ε₁) ≤ ε ^ 2 / 8 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (ε ^ 2 / 8) ^ 2 = ε ^ 4 / 64 := by ring
    rw [e]
    linarith
  have h6 : 4 / (L : ℝ) ≤ ε ^ 2 / 4 := by
    rw [div_le_iff₀ (pow_pos hε 2)] at hL16
    rw [div_le_iff₀ hL0]
    linarith
  linarith

/-! ### The conclusion -/

/-- **A central element that stays away from all other scalars goes to `1`**, in all models. -/
theorem central_to_one {c : G} (hc : ∀ g, c * g = g * c)
    (haway : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
      ε < mnorm ((M.2 c : Mat M.1) - ω • (1 : Mat M.1))) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ M in late G, mnorm ((M.2 c : Mat M.1) - 1) ≤ s := by
  by_contra hno
  obtain ⟨c₀, hc₀, hnear⟩ := exists_near_scalar hc hs ((Filter.not_eventually.1 hno).mono fun M hM => by
    refine ⟨fun hd => hM ?_, (not_le.1 hM).le⟩
    rw [mnorm_of_zero hd]
    exact hs.le)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set ℂ, Ω = Metric.closedBall 0 1 ∩ {ω | c₀ ≤ ‖ω - 1‖ ^ 2} := ⟨_, rfl⟩
  have hcomp : IsCompact Ω := by
    rw [hΩ]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm.pow 2))
  have hpt : ∀ ω ∈ Ω, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
      ε < mnorm ((M.2 c : Mat M.1) - ω • (1 : Mat M.1)) := by
    intro ω hω
    rw [hΩ] at hω
    have h1 : ‖ω‖ ≤ 1 := mem_closedBall_zero_iff.1 hω.1
    have h2 : c₀ ≤ ‖ω - 1‖ ^ 2 := hω.2
    have h3 : ω ≠ 1 := fun e => by
      rw [e, sub_self, norm_zero, zero_pow two_ne_zero] at h2
      linarith
    rcases h1.eq_or_lt with h4 | h4
    · exact haway ω h4 h3
    · refine ⟨(1 - ‖ω‖) / 2, by linarith, Eventually.of_forall fun M hd => ?_⟩
      have h5 := mnorm_add_le ((M.2 c : Mat M.1) - ω • (1 : Mat M.1)) (ω • (1 : Mat M.1))
      rw [sub_add_cancel, mnorm_unitary hd, mnorm_scalar hd] at h5
      linarith
  -- one distance for all scalars
  have hall : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
      ∀ ω ∈ Ω, ε < mnorm ((M.2 c : Mat M.1) - ω • (1 : Mat M.1)) := by
    refine hcomp.induction_on (p := fun s => ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
      ∀ ω ∈ s, ε < mnorm ((M.2 c : Mat M.1) - ω • (1 : Mat M.1))) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, Eventually.of_forall fun M _ ω hω => absurd hω (Set.notMem_empty ω)⟩
    · rintro s s' hss ⟨ε, hε, h⟩
      exact ⟨ε, hε, h.mono fun M hM hd ω hω => hM hd ω (hss hω)⟩
    · rintro s s' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', lt_min hε hε', ?_⟩
      filter_upwards [h, h'] with M h1 h2 hd ω hω
      rcases hω with hω | hω
      · exact (min_le_left _ _).trans_lt (h1 hd ω hω)
      · exact (min_le_right _ _).trans_lt (h2 hd ω hω)
    · intro ω hω
      obtain ⟨ε, hε, h⟩ := hpt ω hω
      refine ⟨Metric.ball ω (ε / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω (half_pos hε)), ε / 2,
        half_pos hε, ?_⟩
      filter_upwards [h] with M h1 hd ω' hω'
      have h2 := h1 hd
      have h3 := mnorm_sub_le (M.2 c : Mat M.1) (ω' • (1 : Mat M.1)) (ω • (1 : Mat M.1))
      rw [← sub_smul, mnorm_scalar hd] at h3
      rw [Metric.mem_ball, dist_eq_norm] at hω'
      linarith
  obtain ⟨ε, hε, hev⟩ := hall
  obtain ⟨M, ⟨hd, h1, h2, h3⟩, h4⟩ := ((hnear ε hε).and_eventually hev).exists
  have h5 := h4 hd (ctr c M) (by rw [hΩ]; exact ⟨mem_closedBall_zero_iff.2 h2, h1⟩)
  linarith

/-- **So the group is not hyperlinear**, if `c ≠ 1`. -/
theorem not_isHyperlinear_of_away {c : G} (hc : ∀ g, c * g = g * c) (hc1 : c ≠ 1)
    (haway : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
      ε < mnorm ((M.2 c : Mat M.1) - ω • (1 : Mat M.1))) : ¬ IsHyperlinear G := by
  intro hG
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨M, ⟨_, h1⟩, h2, h3⟩ := ((frequently_separated hG hc1).and_eventually
    ((central_to_one hc haway h4).and (late_one (G := G) h4))).exists
  have h5 := mnorm_sub_le (M.2 c : Mat M.1) 1 (M.2 1 : Mat M.1)
  rw [mnorm_sub_rev 1] at h5
  linarith

end

end GroupApproximation.TwoTapes.Perfect

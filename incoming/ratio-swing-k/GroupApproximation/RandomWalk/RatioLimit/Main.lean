import GroupApproximation.RandomWalk.RatioLimit.Continuity
import GroupApproximation.RandomWalk.RatioLimit.Door
import GroupApproximation.RandomWalk.RatioLimit.Family
import GroupApproximation.RandomWalk.RatioLimit.Lattice
import GroupApproximation.RandomWalk.RatioLimit.Swing
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Aperiodic random walks need not have the strong ratio limit property

Each pair of normal subgroups `N false`, `N true` of the free group `F` gives a walk on the free
product of the two groups `F / N i × Z`, where `Z` is a power of `ℤ`. In the closure of the nice
subgroups both the nice subgroups and the subgroups with small return probabilities are dense. So
by Baire's theorem there is a pair for which each of the two doors has, at infinitely many times,
a share of less than `θ` in all returns. Here `θ > 0` is as small as one likes, if `Z` is large.

The share of a door is a sum of finitely many quotients `p n x / p n 1` with positive weights. If no
quotient would swing by the factor `K`, then each one would stay between two numbers `l x` and
`c * l x` with `c = 7 / 6 * K` from some time on, and so would the two sums. For `θ = 1 / (1 + c)`
the first sum is infinitely often less than the second one divided by `c`, and also the other way
round, which is impossible.
-/

open Filter Topology

namespace RatioLimit

/-! ### The space of normal subgroups -/

/-- The normal subgroups of the free group. -/
abbrev Nml := {N : Subgroup F // N.Normal}

instance (N : Nml) : N.1.Normal := N.2

open Classical in
/-- The indicator function of a normal subgroup. -/
noncomputable def chi (N : Nml) (w : F) : Bool := decide (w ∈ N.1)

theorem chi_eq_true {N : Nml} {w : F} : chi N w = true ↔ w ∈ N.1 := by simp [chi]

noncomputable instance : TopologicalSpace Nml := TopologicalSpace.induced chi inferInstance

theorem chi_injective : Function.Injective chi := by
  intro N N' h
  refine Subtype.ext (Subgroup.ext fun w => ?_)
  rw [← chi_eq_true, ← chi_eq_true, h]

theorem isClosed_three (P : Bool → Bool → Bool → Prop) (a b c : F) :
    IsClosed {χ : F → Bool | P (χ a) (χ b) (χ c)} := by
  have h : Continuous fun χ : F → Bool => (χ a, χ b, χ c) :=
    (continuous_apply a).prodMk ((continuous_apply b).prodMk (continuous_apply c))
  have h2 : IsClosed {p : Bool × Bool × Bool | P p.1 p.2.1 p.2.2} := isClosed_discrete _
  exact h2.preimage h

theorem isClosed_range_chi : IsClosed (Set.range chi) := by
  have h : Set.range chi = {χ : F → Bool | χ 1 = true} ∩
      ((⋂ x : F, ⋂ y : F, {χ : F → Bool | χ x = true → χ y = true → χ (x * y) = true}) ∩
      ((⋂ x : F, {χ : F → Bool | χ x = true → χ x⁻¹ = true}) ∩
      ⋂ x : F, ⋂ g : F, {χ : F → Bool | χ x = true → χ (g * x * g⁻¹) = true})) := by
    ext χ
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨N, rfl⟩
      simp only [chi_eq_true]
      exact ⟨N.1.one_mem, fun x y hx hy => N.1.mul_mem hx hy, fun x hx => N.1.inv_mem hx,
        fun x g hx => N.2.conj_mem x hx g⟩
    · rintro ⟨h1, h2, h3, h4⟩
      let N : Subgroup F :=
        { carrier := {x | χ x = true}
          one_mem' := h1
          mul_mem' := fun {x y} hx hy => h2 x y hx hy
          inv_mem' := fun {x} hx => h3 x hx }
      refine ⟨⟨N, ⟨fun x hx g => h4 x g hx⟩⟩, funext fun w => ?_⟩
      rw [Bool.eq_iff_iff, chi_eq_true]
      exact Iff.rfl
  rw [h]
  refine (isClosed_three (fun a _ _ => a = true) 1 1 1).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_three (fun a b c => a = true → b = true → c = true) x y (x * y)
  · exact isClosed_iInter fun x => isClosed_three (fun a b _ => a = true → b = true) x x⁻¹ 1
  · exact isClosed_iInter fun x => isClosed_iInter fun g =>
      isClosed_three (fun a b _ => a = true → b = true) x (g * x * g⁻¹) 1

theorem isClosedEmbedding_chi : IsClosedEmbedding chi :=
  ⟨⟨⟨rfl⟩, chi_injective⟩, isClosed_range_chi⟩

instance : CompactSpace Nml := isClosedEmbedding_chi.compactSpace

instance : T2Space Nml := isClosedEmbedding_chi.isEmbedding.t2Space

theorem continuous_chi (w : F) : Continuous fun N => chi N w :=
  (continuous_apply w).comp isClosedEmbedding_chi.continuous

theorem tendsto_nml {κ : Type*} {l : Filter κ} {N : κ → Nml} {N₀ : Nml}
    (h : ∀ w, ∀ᶠ k in l, (w ∈ (N k).1 ↔ w ∈ N₀.1)) : Tendsto N l (𝓝 N₀) := by
  rw [isClosedEmbedding_chi.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h w] with k hk
  show chi N₀ w = chi (N k) w
  rw [Bool.eq_iff_iff, chi_eq_true, chi_eq_true]
  exact hk.symm

/-! ### The factors -/

section Pairs

variable {θ : ℝ} (E : Slow θ)

/-- The walk on `F / N × Z`. -/
noncomputable def fac (N : Nml) : Law ((F ⧸ N.1) × E.Z) :=
  (law₀.lazy.map (QuotientGroup.mk' N.1)).prod E.law

theorem fac_prob (N : Nml) (k : ℕ) : (fac E N).prob k 1 =
    (law₀.lazy.map (QuotientGroup.mk' N.1)).prob k 1 * E.law.prob k 1 := prob_prod_one _ _ _

theorem mk_eq_one {N : Nml} {w : F} : QuotientGroup.mk' N.1 w = 1 ↔ w ∈ N.1 :=
  QuotientGroup.eq_one_iff w

theorem fac_prob' (N : Nml) (k : ℕ) : (fac E N).prob k 1 =
    law₀.lazy.ex k (fun w => cond (chi N w) 1 0) * E.law.prob k 1 := by
  have h : (fun w => dirac (QuotientGroup.mk' N.1 w)) = fun w => cond (chi N w) (1 : ℝ) 0 := by
    funext w
    by_cases hw : w ∈ N.1
    · rw [mk_eq_one.2 hw, chi_eq_true.2 hw, dirac_one]; rfl
    · have h1 : chi N w = false := by
        rw [← Bool.not_eq_true, chi_eq_true]; exact hw
      rw [dirac_of_ne fun h2 => hw (mk_eq_one.1 h2), h1]; rfl
  rw [fac_prob E, Law.prob_map, h]

theorem fac_nonneg (N : Nml) (k : ℕ) : 0 ≤ (fac E N).prob k 1 := (fac E N).prob_nonneg k 1

theorem fac_le (N : Nml) (k : ℕ) : (fac E N).prob k 1 ≤ E.law.prob k 1 := by
  rw [fac_prob E]
  exact mul_le_of_le_one_left (E.law.prob_nonneg k 1) (Law.prob_le_one _ k 1)

theorem fac_summable (N : Nml) : Summable fun k => (fac E N).prob k 1 :=
  Summable.of_nonneg_of_le (fac_nonneg E N) (fac_le E N) E.summable'

theorem continuous_fac (k : ℕ) : Continuous fun N => (fac E N).prob k 1 := by
  simp only [fac_prob' E]
  refine Continuous.mul ?_ continuous_const
  refine (Law.continuous_ex _ k).comp (continuous_pi fun w => ?_)
  have h : Continuous fun b : Bool => cond b (1 : ℝ) 0 := continuous_of_discreteTopology
  exact h.comp (continuous_chi w)

/-- The expected number of returns. -/
noncomputable def gr (N : Nml) : ℝ := ∑' k, (fac E N).prob k 1

theorem gr_pos (N : Nml) : 0 < gr E N :=
  (fac_summable E N).tsum_pos (fac_nonneg E N) 0 (by rw [Law.prob_zero, dirac_one]; exact one_pos)

theorem continuous_gr : Continuous (gr E) := by
  refine continuous_tsum (continuous_fac E) E.summable' fun k N => ?_
  rw [Real.norm_of_nonneg (fac_nonneg E N k)]
  exact fac_le E N k

theorem law₀_lazy_full : law₀.lazy.Full := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  have h1 : ∀ i, FreeGroup.of i ∈ Submonoid.closure (Set.range law₀.lazy.g) := fun i =>
    Submonoid.subset_closure ⟨some (i, true), rfl⟩
  have h2 : ∀ i, (FreeGroup.of i)⁻¹ ∈ Submonoid.closure (Set.range law₀.lazy.g) := fun i =>
    Submonoid.subset_closure ⟨some (i, false), rfl⟩
  exact FreeGroup.induction_on x (one_mem _) h1 (fun i _ => h2 i) fun _ _ h h' => mul_mem h h'

theorem fac_full (N : Nml) : (fac E N).Full :=
  (law₀_lazy_full.map (QuotientGroup.mk'_surjective N.1)).prod E.full

theorem fac_symm (N : Nml) : (fac E N).Symm := (law₀_symm.lazy.map _).prod E.symm

/-- For a nice subgroup the return series diverges beyond `1`. -/
theorem nice_not_summable {N : Nml} (hN : Nice N.1) {z : ℝ} (hz : 1 < z) :
    ¬ Summable fun k => (fac E N).prob k 1 * z ^ k := by
  intro hs
  have hz0 : 0 < z := by linarith
  set q : ℝ := (1 + 1 / z) / 2 with hq
  have hzi : 1 / z < 1 := by rw [div_lt_one hz0]; exact hz
  have hzi0 : 0 < 1 / z := by positivity
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hqz : 1 < q * z := by
    have h : q * z = (z + 1) / 2 := by
      rw [hq, div_mul_eq_mul_div, add_mul, one_mul, one_div, inv_mul_cancel₀ hz0.ne']
    rw [h]; linarith
  obtain ⟨C, hC, hC'⟩ := hN.le_prob hq0.le hq1
  have t1 : Tendsto (fun j : ℕ => 2 ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat 1)
  have t2 := (hs.tendsto_atTop_zero.mul (tendsto_pow_const_div_const_pow_of_one_lt E.d hqz)).comp t1
  rw [mul_zero] at t2
  have h0 : 0 < C / 2 ^ E.d := by positivity
  suffices h9 : C / 2 ^ E.d ≤ 0 by linarith
  refine ge_of_tendsto' t2 fun j => ?_
  show C / 2 ^ E.d ≤ (fac E N).prob (2 ^ (j + 1)) 1 * z ^ 2 ^ (j + 1) *
    (((2 ^ (j + 1) : ℕ) : ℝ) ^ E.d / (q * z) ^ 2 ^ (j + 1))
  have h1 := hC' j
  have hn : 0 < 2 ^ (j + 1) := by positivity
  have h2 := E.ge _ hn
  generalize 2 ^ (j + 1) = n at h1 h2 hn ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (1 / (2 * (n : ℝ))) ^ E.d * (n : ℝ) ^ E.d = 1 / 2 ^ E.d := by
    rw [← mul_pow]
    have h : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
    rw [h, one_div_pow]
  have e2 : q ^ n * z ^ n / (q * z) ^ n = 1 := by
    rw [← mul_pow]; exact div_self (by positivity)
  have h3 : C * q ^ n * (1 / (2 * (n : ℝ))) ^ E.d ≤ (fac E N).prob n 1 := by
    rw [fac_prob E]
    exact mul_le_mul h1 h2 (by positivity) (Law.prob_nonneg _ n 1)
  calc C / 2 ^ E.d
      = C * (q ^ n * z ^ n / (q * z) ^ n) * ((1 / (2 * (n : ℝ))) ^ E.d * (n : ℝ) ^ E.d) := by
        rw [e1, e2, mul_one, mul_one_div]
    _ = C * q ^ n * (1 / (2 * (n : ℝ))) ^ E.d * z ^ n * ((n : ℝ) ^ E.d / (q * z) ^ n) := by
        generalize (1 / (2 * (n : ℝ))) ^ E.d = u
        generalize (n : ℝ) ^ E.d = v
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity))
        (by positivity)

/-- For a subgroup of the kernel of some `phi k` the return series is small a little beyond `1`. -/
theorem small_bound {N : Nml} {k : ℕ} (h : N.1 ≤ (phi k).ker) :
    ∃ σ : ℝ, 0 < σ ∧ Summable (fun j : ℕ => (j : ℝ) * (fac E N).prob j 1 * (1 + σ) ^ j) ∧
      ∑' j : ℕ, (j : ℝ) * (fac E N).prob j 1 * (1 + σ) ^ j ≤ 5 / 6 * θ := by
  obtain ⟨ρ, h0, h1, hρ⟩ := prob_phi_le k
  have hle : ∀ n, (law₀.lazy.map (QuotientGroup.mk' N.1)).prob n 1 ≤ ρ ^ n := by
    intro n
    refine le_trans ?_ (hρ n)
    rw [Law.prob_map, Law.prob_map]
    refine Law.ex_mono _ n fun w => ?_
    by_cases hw : w ∈ N.1
    · have h2 : phi k w = 1 := h hw
      rw [h2, dirac_one]; exact dirac_le_one _
    · rw [dirac_of_ne fun h2 => hw (mk_eq_one.1 h2)]; exact dirac_nonneg _
  have hρ1 : 0 < 1 + ρ := by linarith
  have hσ : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) hρ1
  refine ⟨(1 - ρ) / (1 + ρ), hσ, ?_⟩
  have hs : 1 + (1 - ρ) / (1 + ρ) = 2 / (1 + ρ) := by
    rw [eq_div_iff hρ1.ne', add_mul, div_mul_cancel₀ _ hρ1.ne']; ring
  have hb : ρ * (1 + (1 - ρ) / (1 + ρ)) ≤ 1 := by
    rw [hs, ← mul_div_assoc, div_le_one hρ1]; linarith
  have hs0 : 0 ≤ 1 + (1 - ρ) / (1 + ρ) := by linarith
  generalize 1 + (1 - ρ) / (1 + ρ) = s at hb hs0 ⊢
  have hnn : ∀ j : ℕ, 0 ≤ (j : ℝ) * (fac E N).prob j 1 * s ^ j := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (fac_nonneg E N j)) (pow_nonneg hs0 j)
  have hterm : ∀ j : ℕ, (j : ℝ) * (fac E N).prob j 1 * s ^ j ≤ (j : ℝ) * E.law.prob j 1 := by
    intro j
    have h5 : (law₀.lazy.map (QuotientGroup.mk' N.1)).prob j 1 * s ^ j ≤ 1 :=
      calc _ ≤ ρ ^ j * s ^ j := mul_le_mul_of_nonneg_right (hle j) (pow_nonneg hs0 j)
        _ = (ρ * s) ^ j := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (mul_nonneg h0 hs0) hb
    rw [fac_prob E]
    generalize (law₀.lazy.map (QuotientGroup.mk' N.1)).prob j 1 = a at h5
    calc (j : ℝ) * (a * E.law.prob j 1) * s ^ j = (j : ℝ) * E.law.prob j 1 * (a * s ^ j) := by ring
      _ ≤ (j : ℝ) * E.law.prob j 1 * 1 := mul_le_mul_of_nonneg_left h5 (E.term_nonneg j)
      _ = _ := mul_one _
  have hsum := Summable.of_nonneg_of_le hnn hterm E.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hterm E.summable).trans E.tsum_le⟩

/-! ### The closure of the nice subgroups -/

/-- The closure of the nice subgroups. -/
def Sp : Set Nml := closure {N | Nice N.1}

instance : CompactSpace Sp := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

instance : Nonempty Sp := ⟨⟨⟨Kinf, inferInstance⟩, subset_closure nice_Kinf⟩⟩

theorem dense_nice : Dense {x : Sp | Nice x.1.1} :=
  Subtype.dense_iff.2 (closure_mono fun _ hN => ⟨⟨_, subset_closure hN⟩, hN, rfl⟩)

theorem dense_small : Dense {x : Sp | ∃ k, x.1.1 ≤ (phi k).ker} := by
  rw [Subtype.dense_iff]
  refine closure_minimal (fun N hN => ?_) isClosed_closure
  have hN' : Nice N.1 := hN
  let cut (k : ℕ) : Nml := ⟨N.1 ⊓ (phi k).ker, inferInstance⟩
  have hcut : ∀ k, cut k ∈ Sp := by
    intro k
    let c (n : ℕ) : Nml := ⟨N.1 ⊓ (phiMod k (n + 1)).ker, inferInstance⟩
    have hc : Tendsto c atTop (𝓝 (cut k)) := by
      refine tendsto_nml fun w => ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_phiMod k w)] with n hn
      show (w ∈ N.1 ∧ phiMod k (n + 1) w = 1) ↔ (w ∈ N.1 ∧ phi k w = 1)
      exact and_congr_right fun _ => hn
    exact mem_closure_of_tendsto hc (Eventually.of_forall fun n => hN'.inf_ker k (n + 1))
  have hc : Tendsto cut atTop (𝓝 N) := tendsto_nml fun w => hN'.eventually_mem w
  exact mem_closure_of_tendsto hc
    (Eventually.of_forall fun k => ⟨⟨cut k, hcut k⟩, ⟨k, inf_le_right⟩, rfl⟩)

/-! ### The walk that belongs to a pair -/

/-- The weights of the two factors: proportional to the expected numbers of returns. -/
noncomputable def wt (y : Bool → Nml) (i : Bool) : ℝ :=
  gr E (y i) / (gr E (y false) + gr E (y true))

theorem wt_pos (y : Bool → Nml) (i : Bool) : 0 < wt E y i :=
  div_pos (gr_pos E _) (add_pos (gr_pos E _) (gr_pos E _))

theorem wt_sum (y : Bool → Nml) : wt E y false + wt E y true = 1 := by
  rw [wt, wt, ← add_div]
  exact div_self (add_pos (gr_pos E _) (gr_pos E _)).ne'

/-- The free product. -/
abbrev Fp (y : Bool → Nml) : Type := Monoid.CoprodI fun i => (F ⧸ (y i).1) × E.Z

/-- The walk on the free product. -/
noncomputable def W (y : Bool → Nml) : Law (Fp E y) :=
  FreeProduct.mix (fun i => fac E (y i)) (wt E y) (wt_pos E y) (wt_sum E y)

/-- The number `H` of `TwoDoors` for the walk on the free product. -/
noncomputable def HW (y : Bool → Nml) : Bool → ℕ → ℕ → ℝ :=
  FreeProduct.H (fun i => fac E (y i)) (wt E y) (wt_pos E y) (wt_sum E y)

theorem doors (y : Bool → Nml) : TwoDoors (fun n => (W E y).prob n 1) (wt E y)
    (fun i k => (fac E (y i)).prob k 1)
    (fun i n => FreeProduct.V (fun i => fac E (y i)) (wt E y) i n 1) (HW E y) :=
  FreeProduct.twoDoors _ _ _ _

/-- The pairs for which the door `!i` is used seldom at some time after `N`. -/
def Low (i : Bool) (N : ℕ) : Set (Bool → Sp) :=
  {y | ∃ n, N ≤ n ∧ wt E (fun j => (y j).1) (!i) * HW E (fun j => (y j).1) (!i) 1 n <
    θ * (W E fun j => (y j).1).prob (n + 1) 1}

theorem continuous_coord (j : Bool) : Continuous fun y : Bool → Sp => (y j).1 :=
  continuous_subtype_val.comp (continuous_apply j)

theorem continuous_wt (i : Bool) : Continuous fun y : Bool → Sp => wt E (fun j => (y j).1) i := by
  have h : ∀ j, Continuous fun y : Bool → Sp => gr E (y j).1 := fun j =>
    (continuous_gr E).comp (continuous_coord j)
  exact (h i).div ((h false).add (h true)) fun _ => (add_pos (gr_pos E _) (gr_pos E _)).ne'

theorem isOpen_low (i : Bool) (N : ℕ) : IsOpen (Low E i N) := by
  have hc := TwoDoors.continuous (X := Bool → Sp) (fun y => doors E fun j => (y j).1)
    (continuous_wt E) fun i k => (continuous_fac E k).comp (continuous_coord i)
  have h : Low E i N = ⋃ n, ⋃ _ : N ≤ n, {y : Bool → Sp |
      wt E (fun j => (y j).1) (!i) * HW E (fun j => (y j).1) (!i) 1 n <
        θ * (W E fun j => (y j).1).prob (n + 1) 1} := by
    ext y
    simp only [Low, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    isOpen_lt ((continuous_wt E _).mul ((hc n).2.2 _ 1)) (continuous_const.mul (hc (n + 1)).1)

theorem dense_low (i : Bool) (N : ℕ) : Dense (Low E i N) := by
  have h : Dense (Set.univ.pi fun j => if j = i then {x : Sp | Nice x.1.1}
      else {x : Sp | ∃ k, x.1.1 ≤ (phi k).ker}) := by
    refine dense_pi _ fun j _ => ?_
    by_cases hj : j = i
    · rw [if_pos hj]; exact dense_nice
    · rw [if_neg hj]; exact dense_small
  refine h.mono fun y hy => ?_
  have h1 : Nice (y i).1.1 := by
    have h2 := hy i (Set.mem_univ i)
    simpa using h2
  have h3 : ∃ k, (y (!i)).1.1 ≤ (phi k).ker := by
    have h2 := hy (!i) (Set.mem_univ _)
    simpa using h2
  obtain ⟨k, hk⟩ := h3
  refine (doors E fun j => (y j).1).exists_lt E.pos i (fun j => fac_summable E _) ?_
    (fun z hz => nice_not_summable E h1 hz) (small_bound E hk) N
  show wt E (fun j => (y j).1) i * gr E (y (!i)).1 = wt E (fun j => (y j).1) (!i) * gr E (y i).1
  unfold wt; ring

/-- There is a pair for which each of the two doors is used seldom at infinitely many times. -/
theorem exists_pair : ∃ y : Bool → Nml, ∀ i N, ∃ n, N ≤ n ∧
    wt E y i * HW E y i 1 n < θ * (W E y).prob (n + 1) 1 := by
  have h := dense_iInter_of_isOpen (f := fun q : Bool × ℕ => Low E q.1 q.2)
    (fun _ => isOpen_low E _ _) fun _ => dense_low E _ _
  obtain ⟨y, hy⟩ := h.nonempty
  refine ⟨fun j => (y j).1, fun i N => ?_⟩
  have h1 : y ∈ Low E (!i) N := Set.mem_iInter.1 hy (!i, N)
  obtain ⟨n, hn, h2⟩ := h1
  rw [Bool.not_not] at h2
  exact ⟨n, hn, h2⟩

end Pairs

/-! ### The end -/

/-- **Some quotient swings by the factor `K`**, if each door is used seldom at infinitely many
times. -/
theorem exists_swings {K : ℝ} (hK : 0 < K) (E : Slow (1 + 7 / 6 * K)⁻¹) (y : Bool → Nml)
    (hF : (W E y).Full) (hS : (W E y).Symm) (hy : ∀ i N, ∃ n, N ≤ n ∧
      wt E y i * HW E y i 1 n < (1 + 7 / 6 * K)⁻¹ * (W E y).prob (n + 1) 1) :
    ∃ x, Swings K fun n => (W E y).prob n x / (W E y).prob n 1 := by
  by_contra! hno
  obtain ⟨s, hs⟩ := hF.one
  have hpos : ∀ n, 0 < (W E y).prob n 1 := fun n => (W E y).prob_one_pos hs n
  -- the bounds for the quotients that belong to the steps
  let st (i : Bool) (s : (fac E (y i)).ι) : (W E y).ι := (⟨i, s⟩ : Σ i, (fac E (y i)).ι)
  have h1 : ∀ (i : Bool) (s : (fac E (y i)).ι), ∃ l, 0 < l ∧ ∀ᶠ n in atTop,
      l ≤ (W E y).prob n ((W E y).g (st i s))⁻¹ / (W E y).prob n 1 ∧
        (W E y).prob n ((W E y).g (st i s))⁻¹ / (W E y).prob n 1 ≤ 7 / 6 * K * l :=
    fun i s => hS.exists_bounds hK hpos (st i s) (hno _)
  choose l _ hl using h1
  -- the bounds for the two doors
  obtain ⟨A, hA⟩ : ∃ A : Bool → ℝ, ∀ i, A i = ∑ s, (fac E (y i)).w s * l i s := ⟨_, fun _ => rfl⟩
  have h2 : ∀ i, ∀ᶠ n in atTop, A i ≤ HW E y i 1 n / (W E y).prob n 1 ∧
      HW E y i 1 n / (W E y).prob n 1 ≤ 7 / 6 * K * A i := by
    intro i
    filter_upwards [eventually_all.2 (hl i)] with n hn
    have h3 : HW E y i 1 n = ∑ s, (fac E (y i)).w s * (W E y).prob n ((W E y).g (st i s))⁻¹ :=
      FreeProduct.H_one _ _ _ _ i n
    rw [h3, Finset.sum_div, hA, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun s _ => ?_, Finset.sum_le_sum fun s _ => ?_⟩
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hn s).1 ((fac E (y i)).w_pos s).le
    · rw [mul_div_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hn s).2 ((fac E (y i)).w_pos s).le
  -- each door has the smaller bound
  have hc : 0 < 7 / 6 * K := by linarith
  have hc1 : 0 < 1 + 7 / 6 * K := by linarith
  have h4 : ∀ i, wt E y i * A i < wt E y (!i) * A (!i) := by
    intro i
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h2 i).and (h2 (!i)))
    obtain ⟨n, hn, h5⟩ := hy i N
    obtain ⟨⟨h6, -⟩, -, h7⟩ := hN n hn
    have h8 : (W E y).prob (n + 1) 1 = wt E y i * HW E y i 1 n + wt E y (!i) * HW E y (!i) 1 n := by
      have h9 : (W E y).prob (n + 1) 1 =
          wt E y false * HW E y false 1 n + wt E y true * HW E y true 1 n :=
        (doors E y).p_succ n
      cases i
      · exact h9
      · exact h9.trans (add_comm _ _)
    rw [le_div_iff₀ (hpos n)] at h6
    rw [div_le_iff₀ (hpos n)] at h7
    have h10 := mul_le_mul_of_nonneg_left h6 (wt_pos E y i).le
    have h11 := mul_le_mul_of_nonneg_left h7 (wt_pos E y (!i)).le
    rw [h8] at h5
    have h12 := mul_lt_mul_of_pos_left h5 hc1
    rw [mul_inv_cancel_left₀ hc1.ne'] at h12
    have h13 := mul_le_mul_of_nonneg_left h10 hc.le
    refine lt_of_mul_lt_mul_left ?_ hc.le
    refine lt_of_mul_lt_mul_right ?_ (hpos n).le
    linarith
  exact lt_asymm (h4 false) (h4 true)

/-- **The quotients of an aperiodic random walk can swing by any factor for ever.** For every real
number `K` there is a group with a symmetric, aperiodic random walk with finitely many kinds of
steps and with `0 < μ 1`, and there are an element `x` and a number `a > 0`, such that
`P^m_{x,1} / P^m_{1,1}` is less than `a` for infinitely many `m` and greater than `K * a` for
infinitely many `m`. -/
theorem exists_swinging_quotient (K : ℝ) :
    ∃ (G : Type) (_ : Group G) (μ : G → ℝ),
      IsStepLaw μ ∧ (∀ g, μ g⁻¹ = μ g) ∧ 0 < μ 1 ∧ IsAperiodic μ ∧
        ∃ (x : G) (a : ℝ), 0 < a ∧
          (∃ᶠ m in atTop, stepProb μ m x 1 / stepProb μ m 1 1 < a) ∧
          (∃ᶠ m in atTop, K * a < stepProb μ m x 1 / stepProb μ m 1 1) := by
  have hK : 0 < max K 1 := lt_max_of_lt_right one_pos
  obtain ⟨E⟩ := exists_slow (θ := (1 + 7 / 6 * max K 1)⁻¹) (inv_pos.2 (by linarith))
  obtain ⟨y, hy⟩ := exists_pair E
  have hF : (W E y).Full := FreeProduct.mix_full _ _ fun i => fac_full E (y i)
  have hS : (W E y).Symm := FreeProduct.mix_symm _ _ fun i => fac_symm E (y i)
  obtain ⟨s, hs⟩ := hF.one
  obtain ⟨x, a, ha, h1, h2⟩ := exists_swings hK E y hF hS hy
  have h3 : ∀ m, stepProb ((W E y).prob 1) m x⁻¹ 1 / stepProb ((W E y).prob 1) m 1 1 =
      (W E y).prob m x / (W E y).prob m 1 := fun m => by
    rw [Law.stepProb_eq, Law.stepProb_eq, inv_inv, mul_one, inv_one, one_mul]
  refine ⟨Fp E y, inferInstance, (W E y).prob 1, hF.isStepLaw, hS.prob_one_inv,
    (W E y).prob_one_pos hs 1, hF.isAperiodic, x⁻¹, a, ha, ?_, ?_⟩
  · simp only [h3]
    exact h1
  · simp only [h3]
    exact h2.mono fun m h =>
      (mul_le_mul_of_nonneg_right (le_max_left K 1) ha.le).trans_lt h

/-- **Aperiodic random walks need not satisfy SRLP.** There is a group with a symmetric, aperiodic
random walk with finitely many kinds of steps and with `0 < μ 1` that does not have the strong ratio
limit property. -/
theorem exists_not_strongRatioLimitProperty :
    ∃ (G : Type) (_ : Group G) (μ : G → ℝ),
      IsStepLaw μ ∧ (∀ g, μ g⁻¹ = μ g) ∧ 0 < μ 1 ∧ IsAperiodic μ ∧
        ¬ StrongRatioLimitProperty μ := by
  obtain ⟨G, _, μ, h₁, h₂, h₃, h₄, x, a, ha, h₅, h₆⟩ := exists_swinging_quotient 2
  refine ⟨G, inferInstance, μ, h₁, h₂, h₃, h₄, fun h => ?_⟩
  obtain ⟨L, hL⟩ := h x 1 1
  have h₇ : L ≤ a := le_of_tendsto_of_frequently hL (h₅.mono fun _ h => h.le)
  have h₈ : L ∈ Set.Ici (2 * a) :=
    isClosed_Ici.mem_of_frequently_of_tendsto (h₆.mono fun _ h => Set.mem_Ici.2 h.le) hL
  linarith [Set.mem_Ici.1 h₈]

/-- The answer to the question in the form in which it was asked. -/
theorem not_forall_aperiodic_strongRatioLimitProperty :
    ¬ ∀ (G : Type) [Group G] (μ : G → ℝ),
      IsStepLaw μ → IsAperiodic μ → StrongRatioLimitProperty μ := by
  intro h
  obtain ⟨G, _, μ, h₁, -, -, h₂, h₃⟩ := exists_not_strongRatioLimitProperty
  exact h₃ (h G μ h₁ h₂)

end RatioLimit

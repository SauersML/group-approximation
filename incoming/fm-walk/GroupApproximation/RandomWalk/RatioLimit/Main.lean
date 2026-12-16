import GroupApproximation.RandomWalk.RatioLimit.Continuity
import GroupApproximation.RandomWalk.RatioLimit.Door
import GroupApproximation.RandomWalk.RatioLimit.Family
import GroupApproximation.RandomWalk.RatioLimit.Lattice
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Aperiodic random walks need not have the strong ratio limit property

Each pair of normal subgroups `N false`, `N true` of the free group `F` gives a walk on the free product
of the two groups `F / N i × ℤ^6`. In the closure of the nice subgroups both the nice subgroups and the
subgroups with small return probabilities are dense. So by Baire's theorem there is a pair for which
each of the two doors is, at infinitely many times, used in less than a third of all returns. If the
strong ratio limit property held, then the shares of the two doors would converge, to two numbers of sum
one which are both at most a third.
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

/-- The walk on `F / N × ℤ^6`. -/
noncomputable def fac (N : Nml) : Law ((F ⧸ N.1) × Z6) :=
  (law₀.lazy.map (QuotientGroup.mk' N.1)).prod lat

theorem fac_prob (N : Nml) (k : ℕ) : (fac N).prob k 1 =
    (law₀.lazy.map (QuotientGroup.mk' N.1)).prob k 1 * lat.prob k 1 := prob_prod_one _ _ _

theorem mk_eq_one {N : Nml} {w : F} : QuotientGroup.mk' N.1 w = 1 ↔ w ∈ N.1 :=
  QuotientGroup.eq_one_iff w

theorem fac_prob' (N : Nml) (k : ℕ) : (fac N).prob k 1 =
    law₀.lazy.ex k (fun w => cond (chi N w) 1 0) * lat.prob k 1 := by
  have h : (fun w => dirac (QuotientGroup.mk' N.1 w)) = fun w => cond (chi N w) (1 : ℝ) 0 := by
    funext w
    by_cases hw : w ∈ N.1
    · rw [mk_eq_one.2 hw, chi_eq_true.2 hw, dirac_one]; rfl
    · have h1 : chi N w = false := by
        rw [← Bool.not_eq_true, chi_eq_true]; exact hw
      rw [dirac_of_ne fun h2 => hw (mk_eq_one.1 h2), h1]; rfl
  rw [fac_prob, Law.prob_map, h]

theorem fac_nonneg (N : Nml) (k : ℕ) : 0 ≤ (fac N).prob k 1 := (fac N).prob_nonneg k 1

theorem fac_le (N : Nml) (k : ℕ) : (fac N).prob k 1 ≤ lat.prob k 1 := by
  rw [fac_prob]
  exact mul_le_of_le_one_left (lat.prob_nonneg k 1) (Law.prob_le_one _ k 1)

theorem fac_summable (N : Nml) : Summable fun k => (fac N).prob k 1 :=
  Summable.of_nonneg_of_le (fac_nonneg N) (fac_le N) lat_summable'

theorem continuous_fac (k : ℕ) : Continuous fun N => (fac N).prob k 1 := by
  simp only [fac_prob']
  refine Continuous.mul ?_ continuous_const
  refine (Law.continuous_ex _ k).comp (continuous_pi fun w => ?_)
  have h : Continuous fun b : Bool => cond b (1 : ℝ) 0 := continuous_of_discreteTopology
  exact h.comp (continuous_chi w)

/-- The expected number of returns. -/
noncomputable def gr (N : Nml) : ℝ := ∑' k, (fac N).prob k 1

theorem gr_pos (N : Nml) : 0 < gr N :=
  (fac_summable N).tsum_pos (fac_nonneg N) 0 (by rw [Law.prob_zero, dirac_one]; exact one_pos)

theorem continuous_gr : Continuous gr := by
  refine continuous_tsum continuous_fac lat_summable' fun k N => ?_
  rw [Real.norm_of_nonneg (fac_nonneg N k)]
  exact fac_le N k

theorem law₀_lazy_full : law₀.lazy.Full := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  have h1 : ∀ i, FreeGroup.of i ∈ Submonoid.closure (Set.range law₀.lazy.g) := fun i =>
    Submonoid.subset_closure ⟨some (i, true), rfl⟩
  have h2 : ∀ i, (FreeGroup.of i)⁻¹ ∈ Submonoid.closure (Set.range law₀.lazy.g) := fun i =>
    Submonoid.subset_closure ⟨some (i, false), rfl⟩
  exact FreeGroup.induction_on x (one_mem _) h1 (fun i _ => h2 i) fun _ _ h h' => mul_mem h h'

theorem fac_full (N : Nml) : (fac N).Full :=
  (law₀_lazy_full.map (QuotientGroup.mk'_surjective N.1)).prod lat_full

theorem fac_symm (N : Nml) : (fac N).Symm := (law₀_symm.lazy.map _).prod lat_symm

/-- For a nice subgroup the return series diverges beyond `1`. -/
theorem nice_not_summable {N : Nml} (hN : Nice N.1) {z : ℝ} (hz : 1 < z) :
    ¬ Summable fun k => (fac N).prob k 1 * z ^ k := by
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
  have t2 := (hs.tendsto_atTop_zero.mul (tendsto_pow_const_div_const_pow_of_one_lt 6 hqz)).comp t1
  rw [mul_zero] at t2
  have h0 : 0 < C / 64 := by positivity
  suffices h9 : C / 64 ≤ 0 by linarith
  refine ge_of_tendsto' t2 fun j => ?_
  show C / 64 ≤ (fac N).prob (2 ^ (j + 1)) 1 * z ^ 2 ^ (j + 1) *
    (((2 ^ (j + 1) : ℕ) : ℝ) ^ 6 / (q * z) ^ 2 ^ (j + 1))
  have h1 := hC' j
  have hn : 0 < 2 ^ (j + 1) := by positivity
  have h2 := lat_ge hn
  generalize 2 ^ (j + 1) = n at h1 h2 hn ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (1 / (2 * (n : ℝ))) ^ 6 * (n : ℝ) ^ 6 = 1 / 64 := by
    rw [← mul_pow]
    have h : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
    rw [h]; norm_num
  have e2 : q ^ n * z ^ n / (q * z) ^ n = 1 := by
    rw [← mul_pow]; exact div_self (by positivity)
  have h3 : C * q ^ n * (1 / (2 * (n : ℝ))) ^ 6 ≤ (fac N).prob n 1 := by
    rw [fac_prob]
    exact mul_le_mul h1 h2 (by positivity) (Law.prob_nonneg _ n 1)
  calc C / 64 = C * (q ^ n * z ^ n / (q * z) ^ n) * ((1 / (2 * (n : ℝ))) ^ 6 * (n : ℝ) ^ 6) := by
        rw [e1, e2]; ring
    _ = C * q ^ n * (1 / (2 * (n : ℝ))) ^ 6 * z ^ n * ((n : ℝ) ^ 6 / (q * z) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity))
        (by positivity)

/-- For a subgroup of the kernel of some `phi k` the return series is small a little beyond `1`. -/
theorem small_bound {N : Nml} {k : ℕ} (h : N.1 ≤ (phi k).ker) :
    ∃ σ : ℝ, 0 < σ ∧ Summable (fun j : ℕ => (j : ℝ) * (fac N).prob j 1 * (1 + σ) ^ j) ∧
      ∑' j : ℕ, (j : ℝ) * (fac N).prob j 1 * (1 + σ) ^ j ≤ 1 / 4 := by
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
  have hnn : ∀ j : ℕ, 0 ≤ (j : ℝ) * (fac N).prob j 1 * s ^ j := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (fac_nonneg N j)) (pow_nonneg hs0 j)
  have hterm : ∀ j : ℕ, (j : ℝ) * (fac N).prob j 1 * s ^ j ≤ (j : ℝ) * lat.prob j 1 := by
    intro j
    have h5 : (law₀.lazy.map (QuotientGroup.mk' N.1)).prob j 1 * s ^ j ≤ 1 :=
      calc _ ≤ ρ ^ j * s ^ j := mul_le_mul_of_nonneg_right (hle j) (pow_nonneg hs0 j)
        _ = (ρ * s) ^ j := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (mul_nonneg h0 hs0) hb
    rw [fac_prob]
    generalize (law₀.lazy.map (QuotientGroup.mk' N.1)).prob j 1 = a at h5
    calc (j : ℝ) * (a * lat.prob j 1) * s ^ j = (j : ℝ) * lat.prob j 1 * (a * s ^ j) := by ring
      _ ≤ (j : ℝ) * lat.prob j 1 * 1 := mul_le_mul_of_nonneg_left h5 (lat_term_nonneg j)
      _ = _ := mul_one _
  have hsum := Summable.of_nonneg_of_le hnn hterm lat_summable
  exact ⟨hsum, (hsum.tsum_le_tsum hterm lat_summable).trans lat_tsum_le⟩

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
noncomputable def wt (y : Bool → Nml) (i : Bool) : ℝ := gr (y i) / (gr (y false) + gr (y true))

theorem wt_pos (y : Bool → Nml) (i : Bool) : 0 < wt y i :=
  div_pos (gr_pos _) (add_pos (gr_pos _) (gr_pos _))

theorem wt_sum (y : Bool → Nml) : wt y false + wt y true = 1 := by
  rw [wt, wt, ← add_div]
  exact div_self (add_pos (gr_pos _) (gr_pos _)).ne'

/-- The free product. -/
abbrev Fp (y : Bool → Nml) : Type := Monoid.CoprodI fun i => (F ⧸ (y i).1) × Z6

/-- The walk on the free product. -/
noncomputable def W (y : Bool → Nml) : Law (Fp y) :=
  FreeProduct.mix (fun i => fac (y i)) (wt y) (wt_pos y) (wt_sum y)

/-- The number `H` of `TwoDoors` for the walk on the free product. -/
noncomputable def HW (y : Bool → Nml) : Bool → ℕ → ℕ → ℝ :=
  FreeProduct.H (fun i => fac (y i)) (wt y) (wt_pos y) (wt_sum y)

theorem doors (y : Bool → Nml) : TwoDoors (fun n => (W y).prob n 1) (wt y)
    (fun i k => (fac (y i)).prob k 1)
    (fun i n => FreeProduct.V (fun i => fac (y i)) (wt y) i n 1) (HW y) :=
  FreeProduct.twoDoors _ _ _ _

/-- The pairs for which the door `!i` is used seldom at some time after `N`. -/
def Low (i : Bool) (N : ℕ) : Set (Bool → Sp) :=
  {y | ∃ n, N ≤ n ∧ wt (fun j => (y j).1) (!i) * HW (fun j => (y j).1) (!i) 1 n <
    1 / 3 * (W fun j => (y j).1).prob (n + 1) 1}

theorem continuous_coord (j : Bool) : Continuous fun y : Bool → Sp => (y j).1 :=
  continuous_subtype_val.comp (continuous_apply j)

theorem continuous_wt (i : Bool) : Continuous fun y : Bool → Sp => wt (fun j => (y j).1) i := by
  have h : ∀ j, Continuous fun y : Bool → Sp => gr (y j).1 := fun j =>
    continuous_gr.comp (continuous_coord j)
  exact (h i).div ((h false).add (h true)) fun _ => (add_pos (gr_pos _) (gr_pos _)).ne'

theorem isOpen_low (i : Bool) (N : ℕ) : IsOpen (Low i N) := by
  have hc := TwoDoors.continuous (X := Bool → Sp) (fun y => doors fun j => (y j).1) continuous_wt
    fun i k => (continuous_fac k).comp (continuous_coord i)
  have h : Low i N = ⋃ n, ⋃ _ : N ≤ n, {y : Bool → Sp |
      wt (fun j => (y j).1) (!i) * HW (fun j => (y j).1) (!i) 1 n <
        1 / 3 * (W fun j => (y j).1).prob (n + 1) 1} := by
    ext y
    simp only [Low, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    isOpen_lt ((continuous_wt _).mul ((hc n).2.2 _ 1)) (continuous_const.mul (hc (n + 1)).1)

theorem dense_low (i : Bool) (N : ℕ) : Dense (Low i N) := by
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
  refine (doors fun j => (y j).1).exists_lt i (fun j => fac_summable _) ?_
    (fun z hz => nice_not_summable h1 hz) (small_bound hk) N
  show wt (fun j => (y j).1) i * gr (y (!i)).1 = wt (fun j => (y j).1) (!i) * gr (y i).1
  unfold wt; ring

/-- There is a pair for which each of the two doors is used seldom at infinitely many times. -/
theorem exists_pair : ∃ y : Bool → Nml, ∀ i N, ∃ n, N ≤ n ∧
    wt y i * HW y i 1 n < 1 / 3 * (W y).prob (n + 1) 1 := by
  have h := dense_iInter_of_isOpen (f := fun q : Bool × ℕ => Low q.1 q.2)
    (fun _ => isOpen_low _ _) fun _ => dense_low _ _
  obtain ⟨y, hy⟩ := h.nonempty
  refine ⟨fun j => (y j).1, fun i N => ?_⟩
  have h1 : y ∈ Low (!i) N := Set.mem_iInter.1 hy (!i, N)
  obtain ⟨n, hn, h2⟩ := h1
  rw [Bool.not_not] at h2
  exact ⟨n, hn, h2⟩

/-! ### The end -/

/-- If the quotients of the walk converge, then so does the share of each door. -/
theorem FreeProduct.exists_tendsto_H {M : Bool → Type*} [∀ i, Group (M i)] (L : ∀ i, Law (M i))
    (α : Bool → ℝ) (hα : ∀ i, 0 < α i) (hs : α false + α true = 1)
    (h : ∀ x, ∃ l, Tendsto (fun n => (FreeProduct.mix L α hα hs).prob n x /
      (FreeProduct.mix L α hα hs).prob n 1) atTop (𝓝 l)) (i : Bool) :
    ∃ l, Tendsto (fun n => FreeProduct.H L α hα hs i 1 n / (FreeProduct.mix L α hα hs).prob n 1)
      atTop (𝓝 l) := by
  choose lim hlim using h
  refine ⟨∑ s, (L i).w s * lim (Monoid.CoprodI.of ((L i).g s))⁻¹, ?_⟩
  have h1 : ∀ n, FreeProduct.H L α hα hs i 1 n / (FreeProduct.mix L α hα hs).prob n 1 =
      ∑ s, (L i).w s * ((FreeProduct.mix L α hα hs).prob n (Monoid.CoprodI.of ((L i).g s))⁻¹ /
        (FreeProduct.mix L α hα hs).prob n 1) := by
    intro n
    rw [FreeProduct.H_one, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => mul_div_assoc _ _ _
  simp only [h1]
  exact tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (hlim _)

theorem not_srlp (y : Bool → Nml) (hF : (W y).Full) (hy : ∀ i N, ∃ n, N ≤ n ∧
    wt y i * HW y i 1 n < 1 / 3 * (W y).prob (n + 1) 1) :
    ¬ StrongRatioLimitProperty ((W y).prob 1) := by
  intro h
  obtain ⟨s, hs⟩ := hF.one
  have hpos : ∀ n, 0 < (W y).prob n 1 := fun n => (W y).prob_one_pos hs n
  have hlim : ∀ x, ∃ l, Tendsto (fun n => (W y).prob n x / (W y).prob n 1) atTop (𝓝 l) := by
    intro x
    obtain ⟨l, hl⟩ := h 1 x x
    refine ⟨l, hl.congr fun n => ?_⟩
    rw [Law.stepProb_eq, Law.stepProb_eq, inv_one, one_mul, inv_mul_cancel]
  have hH : ∀ i, ∃ l, Tendsto (fun n => wt y i * HW y i 1 n / (W y).prob n 1) atTop (𝓝 l) := by
    intro i
    obtain ⟨l, hl⟩ := FreeProduct.exists_tendsto_H (fun i => fac (y i)) (wt y) (wt_pos y) (wt_sum y)
      hlim i
    exact ⟨wt y i * l, (hl.const_mul (wt y i)).congr fun _ => (mul_div_assoc _ _ _).symm⟩
  choose l hl using hH
  have hq : Tendsto (fun n => (W y).prob (n + 1) 1 / (W y).prob n 1) atTop
      (𝓝 (l false + l true)) := by
    refine ((hl false).add (hl true)).congr fun n => ?_
    have h2 : (W y).prob (n + 1) 1 = wt y false * HW y false 1 n + wt y true * HW y true 1 n :=
      (doors y).p_succ n
    rw [← add_div, h2]
  have hw : (W y).w s ≤ l false + l true :=
    ge_of_tendsto' hq fun n => (le_div_iff₀ (hpos n)).2 ((W y).prob_succ_ge hs n 1)
  have hthird : ∀ i, l i ≤ 1 / 3 * (l false + l true) := by
    intro i
    refine le_of_tendsto_of_tendsto_of_frequently (hl i) (hq.const_mul (1 / 3)) ?_
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨n, hn, h1⟩ := hy i N
    refine ⟨n, hn, ?_⟩
    show wt y i * HW y i 1 n / (W y).prob n 1 ≤ 1 / 3 * ((W y).prob (n + 1) 1 / (W y).prob n 1)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1.le (hpos n).le
  have h1 := hthird false
  have h2 := hthird true
  have h3 := (W y).w_pos s
  linarith

/-- **Aperiodic random walks need not satisfy SRLP.** There is a group with a symmetric, lazy,
aperiodic random walk with finitely many kinds of steps that does not have the strong ratio limit
property. -/
theorem exists_not_strongRatioLimitProperty :
    ∃ (G : Type) (_ : Group G) (μ : G → ℝ),
      IsStepLaw μ ∧ (∀ g, μ g⁻¹ = μ g) ∧ 0 < μ 1 ∧ IsAperiodic μ ∧
        ¬ StrongRatioLimitProperty μ := by
  obtain ⟨y, hy⟩ := exists_pair
  have hF : (W y).Full := FreeProduct.mix_full _ _ fun i => fac_full (y i)
  have hS : (W y).Symm := FreeProduct.mix_symm _ _ fun i => fac_symm (y i)
  obtain ⟨s, hs⟩ := hF.one
  exact ⟨Fp y, inferInstance, (W y).prob 1, hF.isStepLaw, hS.prob_one_inv,
    (W y).prob_one_pos hs 1, hF.isAperiodic, not_srlp y hF hy⟩

/-- The answer to the question in the form in which it was asked. -/
theorem not_forall_aperiodic_strongRatioLimitProperty :
    ¬ ∀ (G : Type) [Group G] (μ : G → ℝ),
      IsStepLaw μ → IsAperiodic μ → StrongRatioLimitProperty μ := by
  intro h
  obtain ⟨G, _, μ, h₁, -, -, h₂, h₃⟩ := exists_not_strongRatioLimitProperty
  exact h₃ (h G μ h₁ h₂)

end RatioLimit

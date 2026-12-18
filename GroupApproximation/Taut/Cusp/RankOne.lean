import GroupApproximation.Taut.Cusp.Frame
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A linear representation gives the facts on the cusps

`RankOne G A ι` describes a group `G` of rank one by a representation `ρ` in a normed algebra `A`.
The unit of `A` is a sum of projections, and `ρ (a s)` is the multiplication by `exp (-s w i)` on
the part `i`. The stabiliser `P` of a point at infinity is the group of the elements that keep the
part with the largest weight. Besides this there are the decompositions of Cartan, `G = K a K`, and
of Bruhat, `G = P ∪ P w P`, and a curve in the horosphere.

All fields of `CuspFrame` follow (`RankOne.toCuspFrame`):

* a wild element `α` fixes a point at infinity, and what commutes with `α` fixes it as well. For
  along an ultrafilter the powers of `α`, divided by their norms, tend to `ρ k e ρ k'`, where `e` is
  the projection to the largest weight (`exists_limit`);
* an element of `P` that keeps the horospheres and fixes a second point has gauge 0, since the
  translations in one direction expand it and in the other direction it stays bounded (`unique`);
* an element of `P` with non-zero level fixes at most one point of the curve besides the point at
  infinity (`exists_escape`).
-/

open Filter Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp

/-- A group of rank one, with a linear representation and its weights. -/
structure RankOne (G : Type*) [Group G] [TopologicalSpace G] (A : Type*) [NormedRing A]
    [NormedAlgebra ℝ A] (ι : Type) [Fintype ι] extends Horo G where
  /-- the representation -/
  ρ : G →* A
  /-- the projections to the weight spaces -/
  proj : ι → A
  /-- the weights -/
  wt : ι → ℝ
  /-- the largest weight -/
  top : ι
  /-- the element that turns the translations around -/
  weyl : G
  /-- a curve in the horosphere -/
  path : ℝ → G
  continuous_ρ : Continuous ρ
  injective_ρ : Function.Injective ρ
  isCompact_ρ : ∀ R, IsCompact {g | ‖ρ g‖ ≤ R}
  sum_proj : ∑ i, proj i = 1
  proj_mul : ∀ i j, i ≠ j → proj i * proj j = 0
  a_mul_proj : ∀ s i, ρ (a s) * proj i = Real.exp (-(s * wt i)) • proj i
  proj_mul_a : ∀ s i, proj i * ρ (a s) = Real.exp (-(s * wt i)) • proj i
  wt_lt : ∀ i, i ≠ top → wt i < wt top
  mem_P : ∀ g, ρ g * proj top = proj top * (ρ g * proj top) → g ∈ P
  block : ∀ p ∈ P, ∀ i j, wt i < wt j → proj i * ρ p * proj j = 0
  cartan : ∀ g, ∃ k ∈ K, ∃ s, 0 ≤ s ∧ ∃ k' ∈ K, g = k * a (-s) * k'
  weyl_conj : ∀ s, weyl * a s * weyl⁻¹ = a (-s)
  bruhat : ∀ g, g ∉ P → ∃ u ∈ P, lev u = 0 ∧ ∃ p ∈ P, g = u * weyl * p
  continuous_path : Continuous path
  path_mem : ∀ s, path s ∈ P ∧ lev (path s) = 0
  path_gauge : ∀ s t, gauge ((path s)⁻¹ * path t) = 0 → s = t

namespace RankOne

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {ι : Type} [Fintype ι] (R : RankOne G A ι)

/-! ### The representation -/

theorem proj_idem (i : ι) : R.proj i * R.proj i = R.proj i := by
  classical
  have h := congrArg (R.proj i * ·) R.sum_proj
  simp only [Finset.mul_sum, mul_one] at h
  rwa [Finset.sum_eq_single i (fun j _ hj => R.proj_mul i j hj.symm)
    (fun hi => absurd (Finset.mem_univ i) hi)] at h

theorem ρ_mul_inv (g : G) : R.ρ g * R.ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem ρ_inv_mul (g : G) : R.ρ g⁻¹ * R.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem ρ_a_neg (s : ℝ) : R.ρ (R.a (-s)) = ∑ i, Real.exp (s * R.wt i) • R.proj i := by
  rw [← mul_one (R.ρ (R.a (-s))), ← R.sum_proj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.a_mul_proj]
  congr 2
  ring

/-- Divided by their norms, the translations tend to the projection to the largest weight. -/
theorem tendsto_translation : Tendsto (fun s : ℝ => Real.exp (-(s * R.wt R.top)) • R.ρ (R.a (-s)))
    atTop (𝓝 (R.proj R.top)) := by
  classical
  have h1 : ∀ s : ℝ, Real.exp (-(s * R.wt R.top)) • R.ρ (R.a (-s)) =
      ∑ i, Real.exp (-(s * (R.wt R.top - R.wt i))) • R.proj i := fun s => by
    rw [R.ρ_a_neg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have h2 : R.proj R.top = ∑ i, (if i = R.top then (1 : ℝ) else 0) • R.proj i := by
    rw [Finset.sum_eq_single R.top (fun i _ hi => by rw [if_neg hi, zero_smul])
      (fun hi => absurd (Finset.mem_univ _) hi), if_pos rfl, one_smul]
  rw [h2]
  refine (tendsto_finsetSum _ fun i _ => ?_).congr fun s => (h1 s).symm
  refine Tendsto.smul_const ?_ (R.proj i)
  by_cases hi : i = R.top
  · rw [if_pos hi, hi]
    refine tendsto_const_nhds.congr fun s => ?_
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero]
  · rw [if_neg hi]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (sub_pos.2 (R.wt_lt i hi)))

theorem mem_P_of_eq {g : G} {Y : A} (h : R.ρ g * R.proj R.top = R.proj R.top * Y) : g ∈ R.P :=
  R.mem_P g (by rw [h, ← mul_assoc, R.proj_idem])

theorem isClosed_stabiliser [T2Space A] :
    IsClosed {g | R.ρ g * R.proj R.top = R.proj R.top * (R.ρ g * R.proj R.top)} :=
  isClosed_eq (R.continuous_ρ.mul continuous_const)
    (continuous_const.mul (R.continuous_ρ.mul continuous_const))

/-! ### The size -/

/-- The distance to `1` in the representation. -/
noncomputable def size (g : G) : ℝ := ‖R.ρ g - 1‖

theorem size_one : R.size 1 = 0 := by rw [size, map_one, sub_self, norm_zero]

theorem continuous_size : Continuous R.size := (R.continuous_ρ.sub continuous_const).norm

theorem isCompact_size (r : ℝ) : IsCompact {g | R.size g ≤ r} := by
  refine (R.isCompact_ρ (r + ‖(1 : A)‖)).of_isClosed_subset
    (isClosed_le R.continuous_size continuous_const) fun g hg => ?_
  have h1 : ‖R.ρ g - 1‖ ≤ r := hg
  have h2 := norm_add_le (R.ρ g - 1) 1
  rw [sub_add_cancel] at h2
  exact h2.trans (add_le_add h1 le_rfl)

theorem exists_isSize : ∃ ε, IsSize R.size ε := by
  obtain ⟨ε, hε, h⟩ := exists_norm_commutator_le A
  refine ⟨ε, hε, fun g hg => norm_pos_iff.2 fun h1 => hg (R.injective_ρ ?_), fun g k hg hk => ?_⟩
  · rw [map_one]
    exact sub_eq_zero.1 h1
  · have h1 := h (R.ρ.toHomUnits g) (R.ρ.toHomUnits k) hg hk
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h1
    exact h1

/-- The constant in the growth of the size. -/
noncomputable def grow : ℝ := 1 + ∑ i, ∑ j, ‖R.proj i‖ * ‖R.proj j‖

theorem one_le_grow : 1 ≤ R.grow := le_add_of_nonneg_right
  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
    (norm_nonneg _))

/-- **On the way out the size does not decrease,** up to a constant. -/
theorem size_le {p : G} (hp : p ∈ R.P) {s : ℝ} (hs : 0 ≤ s) :
    R.size p ≤ R.grow * R.size (R.a (-s) * p * R.a s) := by
  obtain ⟨X, hX⟩ : ∃ X, X = R.ρ (R.a (-s) * p * R.a s) - 1 := ⟨_, rfl⟩
  have hsum : R.ρ p - 1 = ∑ i, ∑ j, R.proj i * (R.ρ p - 1) * R.proj j := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, R.sum_proj, one_mul, mul_one]
  have hterm : ∀ i j, ‖R.proj i * (R.ρ p - 1) * R.proj j‖ ≤ ‖R.proj i‖ * ‖R.proj j‖ * ‖X‖ := by
    intro i j
    have h1 : R.proj i * X * R.proj j =
        Real.exp (s * (R.wt i - R.wt j)) • (R.proj i * R.ρ p * R.proj j) -
          R.proj i * R.proj j := by
      have h2 : R.proj i * R.ρ (R.a (-s) * p * R.a s) * R.proj j =
          (R.proj i * R.ρ (R.a (-s))) * R.ρ p * (R.ρ (R.a s) * R.proj j) := by
        rw [map_mul, map_mul]
        noncomm_ring
      rw [hX, mul_sub, sub_mul, mul_one, h2, R.proj_mul_a, R.a_mul_proj, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
      congr 3
      ring
    have h3 : R.proj i * (R.ρ p - 1) * R.proj j =
        R.proj i * R.ρ p * R.proj j - R.proj i * R.proj j := by
      rw [mul_sub, sub_mul, mul_one]
    have h4 : ‖R.proj i * (R.ρ p - 1) * R.proj j‖ ≤ ‖R.proj i * X * R.proj j‖ := by
      by_cases hij : i = j
      · rw [h1, h3, hij, sub_self, mul_zero, Real.exp_zero, one_smul]
      rw [h1, h3, R.proj_mul i j hij, sub_zero, sub_zero]
      rcases lt_or_ge (R.wt i) (R.wt j) with h5 | h5
      · rw [R.block p hp i j h5, smul_zero]
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg hs (sub_nonneg.2 h5)))
    refine h4.trans ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans_eq ?_))
    ring
  have h1 : R.size p ≤ (∑ i, ∑ j, ‖R.proj i‖ * ‖R.proj j‖) * ‖X‖ := by
    change ‖R.ρ p - 1‖ ≤ _
    rw [hsum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun j _ => hterm i j
  have h2 : R.size (R.a (-s) * p * R.a s) = ‖X‖ := by rw [hX, size]
  rw [h2, grow, add_mul, one_mul]
  linarith [norm_nonneg X]

/-! ### Wild elements -/

variable [IsTopologicalGroup G]

/-- **A wild element fixes a point at infinity,** and so does everything that commutes with it. -/
theorem exists_limit {α : G} (hα : Wild α) :
    ∃ k, ∀ β, β * α = α * β → k⁻¹ * β * k ∈ R.P := by
  have h1 : ∀ n : ℕ, ∃ (j : ℤ) (k : G) (s : ℝ) (k' : G), k ∈ R.K ∧ k' ∈ R.K ∧ (n : ℝ) ≤ s ∧
      α ^ j = k * R.a (-s) * k' := fun n => by
    obtain ⟨j, hj⟩ := hα (R.K * R.a '' Icc (-(n : ℝ)) 0 * R.K)
      ((R.isCompact_K.mul (isCompact_Icc.image R.continuous_a)).mul R.isCompact_K)
    obtain ⟨k, hk, s, hs, k', hk', e⟩ := R.cartan (α ^ j)
    refine ⟨j, k, s, k', hk, hk', ?_, e⟩
    by_contra h2
    refine hj ?_
    rw [e]
    exact Set.mul_mem_mul (Set.mul_mem_mul hk (mem_image_of_mem R.a
      ⟨neg_le_neg (not_le.1 h2).le, neg_nonpos.2 hs⟩)) hk'
  choose j k s k' hk hk' hs e using h1
  obtain ⟨k₀, -, hk₀⟩ := isCompact_iff_ultrafilter_le_nhds'.1 R.isCompact_K ((hyperfilter ℕ).map k)
    (Ultrafilter.mem_map.2 (univ_mem' hk))
  obtain ⟨k₁, -, hk₁⟩ := isCompact_iff_ultrafilter_le_nhds'.1 R.isCompact_K ((hyperfilter ℕ).map k')
    (Ultrafilter.mem_map.2 (univ_mem' hk'))
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hsT : Tendsto s (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop).mono_left hle
  have hT : Tendsto (fun n => Real.exp (-(s n * R.wt R.top)) • R.ρ (α ^ j n)) (hyperfilter ℕ)
      (𝓝 (R.ρ k₀ * R.proj R.top * R.ρ k₁)) := by
    have h2 : Tendsto (fun n => R.ρ (k n) * (Real.exp (-(s n * R.wt R.top)) • R.ρ (R.a (-s n))) *
        R.ρ (k' n)) (hyperfilter ℕ) (𝓝 (R.ρ k₀ * R.proj R.top * R.ρ k₁)) :=
      (((R.continuous_ρ.tendsto k₀).comp hk₀).mul (R.tendsto_translation.comp hsT)).mul
        ((R.continuous_ρ.tendsto k₁).comp hk₁)
    refine h2.congr fun n => ?_
    rw [e n, map_mul, map_mul, mul_smul_comm, smul_mul_assoc]
  refine ⟨k₀, fun β hβ => ?_⟩
  have hβj : ∀ n, R.ρ β * R.ρ (α ^ j n) = R.ρ (α ^ j n) * R.ρ β := fun n => by
    rw [← map_mul, ← map_mul]
    exact congrArg R.ρ (Commute.zpow_right (show Commute β α from hβ) (j n)).eq
  have h3 : R.ρ β * (R.ρ k₀ * R.proj R.top * R.ρ k₁) =
      R.ρ k₀ * R.proj R.top * R.ρ k₁ * R.ρ β := by
    refine tendsto_nhds_unique (hT.const_mul (R.ρ β)) ((hT.mul_const (R.ρ β)).congr fun n => ?_)
    rw [smul_mul_assoc, mul_smul_comm, hβj]
  refine R.mem_P_of_eq (Y := R.ρ k₁ * R.ρ β * R.ρ k₁⁻¹) ?_
  calc R.ρ (k₀⁻¹ * β * k₀) * R.proj R.top
      = R.ρ k₀⁻¹ * (R.ρ β * (R.ρ k₀ * R.proj R.top * (R.ρ k₁ * R.ρ k₁⁻¹))) := by
        rw [R.ρ_mul_inv, map_mul, map_mul]
        noncomm_ring
    _ = R.ρ k₀⁻¹ * (R.ρ β * (R.ρ k₀ * R.proj R.top * R.ρ k₁)) * R.ρ k₁⁻¹ := by noncomm_ring
    _ = R.ρ k₀⁻¹ * (R.ρ k₀ * R.proj R.top * R.ρ k₁ * R.ρ β) * R.ρ k₁⁻¹ := by rw [h3]
    _ = R.ρ k₀⁻¹ * R.ρ k₀ * (R.proj R.top * (R.ρ k₁ * R.ρ β * R.ρ k₁⁻¹)) := by noncomm_ring
    _ = R.proj R.top * (R.ρ k₁ * R.ρ β * R.ρ k₁⁻¹) := by rw [R.ρ_inv_mul, one_mul]

/-- The conjugates of an element of `P` by the translations inwards stay bounded. -/
theorem exists_compact_conj {y : G} (hy : y ∈ R.P) :
    ∃ C, IsCompact C ∧ ∀ s, 0 ≤ s → R.a s * y * R.a (-s) ∈ C := by
  refine ⟨{u | u ∈ R.flat ∧ R.gauge u ≤ R.gauge (y * R.a (-R.lev y))} * {R.a (R.lev y)},
    (R.isCompact_ball _).mul isCompact_singleton, fun s hs => ?_⟩
  have h1 := R.mul_a_mem_flat hy
  have e : R.a s * y * R.a (-s) =
      R.a s * (y * R.a (-R.lev y)) * R.a (-s) * R.a (R.lev y) := by
    have h2 : R.a (-s) = R.a (-R.lev y) * R.a (-s) * R.a (R.lev y) := by
      rw [← R.a_add, ← R.a_add]
      congr 1
      ring
    rw [mul_assoc (R.a s * (y * R.a (-R.lev y)))]
    conv_lhs => rw [h2]
    simp only [mul_assoc]
  rw [e]
  refine Set.mul_mem_mul ⟨R.conj_a_mem_flat h1 s, ?_⟩ (Set.mem_singleton _)
  rw [R.gauge_conj _ h1.1 h1.2]
  exact mul_le_of_le_one_left (R.gauge_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))

/-- What keeps the horospheres and fixes a second point at infinity has gauge 0. -/
theorem gauge_eq_zero {x : G} (hx : x ∈ R.flat) (h : R.weyl⁻¹ * x * R.weyl ∈ R.P) :
    R.gauge x = 0 := by
  obtain ⟨C, hC, hCs⟩ := R.exists_compact_conj h
  obtain ⟨M, hM⟩ := R.exists_gauge_le ((fun y => R.weyl * y * R.weyl⁻¹) '' C)
    (hC.image ((continuous_const.mul continuous_id).mul continuous_const))
  have h1 : ∀ s, 0 ≤ s → Real.exp s * R.gauge x ≤ M := fun s hs => by
    have h2 := R.conj_a_mem_flat hx (-s)
    have h3 := R.gauge_conj x hx.1 hx.2 (-s)
    rw [neg_neg] at h2 h3
    rw [← h3]
    refine hM _ ⟨_, hCs s hs, ?_⟩ h2.1 h2.2
    have h4 := R.weyl_conj s
    have h5 := R.weyl_conj (-s)
    rw [neg_neg] at h5
    calc R.weyl * (R.a s * (R.weyl⁻¹ * x * R.weyl) * R.a (-s)) * R.weyl⁻¹
        = R.weyl * R.a s * R.weyl⁻¹ * x * (R.weyl * R.a (-s) * R.weyl⁻¹) := by
          simp only [mul_assoc]
      _ = R.a (-s) * x * R.a s := by rw [h4, h5]
  refine le_antisymm (not_lt.1 fun hpos => ?_) (R.gauge_nonneg x)
  obtain ⟨s, hs, hs0⟩ := ((Real.tendsto_exp_atTop.atTop_mul_const hpos).eventually_gt_atTop M |>.and
    (eventually_ge_atTop 0)).exists
  exact absurd (h1 s hs0) (not_le.2 hs)

/-- **A wild element that keeps the horospheres fixes only one point at infinity.** -/
theorem unique {α : G} (hα : α ∈ R.flat) (hw : Wild α) {g : G} (h : g⁻¹ * α * g ∈ R.P) :
    g ∈ R.P := by
  by_contra hg
  obtain ⟨u, hu, hu0, p, hp, rfl⟩ := R.bruhat g hg
  have hu' : u ∈ R.flat := ⟨hu, hu0⟩
  have hx : u⁻¹ * α * u ∈ R.flat := R.flat.mul_mem (R.flat.mul_mem (R.flat.inv_mem hu') hα) hu'
  have h1 : R.weyl⁻¹ * (u⁻¹ * α * u) * R.weyl ∈ R.P := by
    refine (R.conj_mem_P _ hp).1 ?_
    have e : p⁻¹ * (R.weyl⁻¹ * (u⁻¹ * α * u) * R.weyl) * p =
        (u * R.weyl * p)⁻¹ * α * (u * R.weyl * p) := by group
    rwa [e]
  exact (R.gauge_pos hx (hw.conj u)).ne' (R.gauge_eq_zero hx h1)

/-- What commutes with an element of negative level is in `P`. -/
theorem centre_of_neg {q : G} (hq : q ∈ R.P) (ht : R.lev q < 0) {β : G} (hβ : β * q = q * β) :
    β ∈ R.P := by
  obtain ⟨t, ht'⟩ : ∃ t, t = R.lev q⁻¹ := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [ht', R.lev_inv hq]
    exact neg_pos.2 ht
  have hbound := R.gauge_pow_le (R.P.inv_mem hq) (ht' ▸ htpos)
  rw [← ht'] at hbound
  obtain ⟨u, hu⟩ : ∃ u : ℕ → G, ∀ j, u j = q⁻¹ ^ j * R.a (-(j * t)) := ⟨_, fun _ => rfl⟩
  obtain ⟨u₀, -, hu₀⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (R.isCompact_ball _)
    ((hyperfilter ℕ).map u) (Ultrafilter.mem_map.2 (univ_mem' fun j => by
      rw [mem_preimage, hu]
      exact hbound j))
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hsT : Tendsto (fun j : ℕ => (j : ℝ) * t) (hyperfilter ℕ) atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const htpos).mono_left hle
  have hT : Tendsto (fun j : ℕ => Real.exp (-(j * t * R.wt R.top)) • R.ρ (q ^ j)) (hyperfilter ℕ)
      (𝓝 (R.proj R.top * R.ρ u₀⁻¹)) := by
    have h2 : Tendsto (fun j : ℕ => (Real.exp (-(j * t * R.wt R.top)) • R.ρ (R.a (-(j * t)))) *
        R.ρ (u j)⁻¹) (hyperfilter ℕ) (𝓝 (R.proj R.top * R.ρ u₀⁻¹)) :=
      (R.tendsto_translation.comp hsT).mul
        (((R.continuous_ρ.comp continuous_inv).tendsto u₀).comp hu₀)
    refine h2.congr fun j => ?_
    rw [smul_mul_assoc, ← map_mul]
    congr 2
    rw [hu]
    group
  have h3 : R.ρ β * (R.proj R.top * R.ρ u₀⁻¹) = R.proj R.top * R.ρ u₀⁻¹ * R.ρ β := by
    refine tendsto_nhds_unique (hT.const_mul (R.ρ β)) ((hT.mul_const (R.ρ β)).congr fun j => ?_)
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul,
      (Commute.pow_right (show Commute β q from hβ) j).eq]
  refine R.mem_P_of_eq (Y := R.ρ u₀⁻¹ * R.ρ β * R.ρ u₀) ?_
  calc R.ρ β * R.proj R.top = R.ρ β * (R.proj R.top * (R.ρ u₀⁻¹ * R.ρ u₀)) := by
        rw [R.ρ_inv_mul, mul_one]
    _ = R.ρ β * (R.proj R.top * R.ρ u₀⁻¹) * R.ρ u₀ := by noncomm_ring
    _ = R.proj R.top * (R.ρ u₀⁻¹ * R.ρ β * R.ρ u₀) := by
        rw [h3]
        noncomm_ring

/-- **What commutes with a wild element of `P` is in `P`.** -/
theorem centre {α : G} (hα : α ∈ R.P) (hw : Wild α) {β : G} (hβ : β * α = α * β) : β ∈ R.P := by
  rcases lt_trichotomy (R.lev α) 0 with h | h | h
  · exact R.centre_of_neg hα h hβ
  · obtain ⟨k, hk⟩ := R.exists_limit hw
    have h1 : k ∈ R.P := R.unique ⟨hα, h⟩ hw (hk α rfl)
    exact (R.conj_mem_P β h1).1 (hk β hβ)
  · refine R.centre_of_neg (R.P.inv_mem hα) ?_ (Commute.inv_right (show Commute β α from hβ)).eq
    rw [R.lev_inv hα]
    exact neg_lt_zero.2 h

/-- An element of `P` with non-zero gauge gets longer without bound on the way out. -/
theorem tendsto_size {x : G} (hx : x ∈ R.P) (h : 0 < R.gauge (x * R.a (-R.lev x))) :
    Tendsto (fun s => R.size (R.a (-s) * x * R.a s)) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨M, hM⟩ := R.exists_gauge_le _ ((R.isCompact_size r).mul
    (isCompact_singleton (x := R.a (-R.lev x))))
  have h1 : Tendsto (fun s => Real.exp s * R.gauge (x * R.a (-R.lev x))) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const h
  filter_upwards [h1.eventually_gt_atTop M] with s hs
  by_contra h2
  have hu := R.mul_a_mem_flat hx
  have h3 := R.conj_a_mem_flat hu (-s)
  have h4 := R.gauge_conj _ hu.1 hu.2 (-s)
  rw [neg_neg] at h3 h4
  have e : R.a (-s) * (x * R.a (-R.lev x)) * R.a s = R.a (-s) * x * R.a s * R.a (-R.lev x) := by
    have h5 : R.a (-R.lev x) * R.a s = R.a s * R.a (-R.lev x) := by
      rw [← R.a_add, ← R.a_add, add_comm]
    rw [← mul_assoc (R.a (-s)), mul_assoc _ _ (R.a s), h5, ← mul_assoc]
  have h5 := hM _ (by
    rw [e]
    exact Set.mul_mem_mul (not_le.1 h2).le rfl) h3.1 h3.2
  rw [h4] at h5
  exact absurd h5 (not_le.2 hs)

/-- An element of `P` with non-zero level fixes at most one point of the horosphere, up to elements
of gauge 0. -/
theorem gauge_eq_zero_of_two {γ l l' : G} (hγ : γ ∈ R.P) (ht : R.lev γ ≠ 0) (hl : l ∈ R.flat)
    (hl' : l' ∈ R.flat) (h : R.gauge (l⁻¹ * γ * l * R.a (-R.lev γ)) = 0)
    (h' : R.gauge (l'⁻¹ * γ * l' * R.a (-R.lev γ)) = 0) : R.gauge (l⁻¹ * l') = 0 := by
  obtain ⟨t, ht'⟩ : ∃ t, t = R.lev γ := ⟨_, rfl⟩
  have key : ∀ l ∈ R.flat, R.gauge (l⁻¹ * γ * l * R.a (-R.lev γ)) = 0 →
      l⁻¹ * γ * l * R.a (-t) ∈ R.core := fun l hl h => by
    have h1 := R.mul_a_mem_flat ((R.conj_mem_P γ hl.1).2 hγ)
    rw [R.lev_conj hl.1 hγ] at h1
    rw [ht']
    exact ⟨h1, h⟩
  obtain ⟨m, hm⟩ : ∃ m, m = l⁻¹ * γ * l * R.a (-t) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = l'⁻¹ * γ * l' * R.a (-t) := ⟨_, rfl⟩
  have k1 : m ∈ R.core := hm ▸ key l hl h
  have k2 : m' ∈ R.core := hm' ▸ key l' hl' h'
  have hn : l⁻¹ * l' ∈ R.flat := R.flat.mul_mem (R.flat.inv_mem hl) hl'
  have hq := R.conj_a_mem_flat hn t
  have e : R.a t * (l⁻¹ * l') * R.a (-t) = m⁻¹ * (l⁻¹ * l') * m' := by
    rw [hm, hm', R.a_neg]
    group
  have h1 := R.gauge_conj _ hn.1 hn.2 t
  have g1 : R.gauge (m⁻¹ * (l⁻¹ * l') * m') ≤ R.gauge (l⁻¹ * l') := by
    have h2 := R.gauge_mul_le (R.flat.mul_mem (R.core.inv_mem k1).1 hn) k2.1
    have h3 := R.gauge_mul_le (R.core.inv_mem k1).1 hn
    linarith [(R.core.inv_mem k1).2, k2.2]
  have g2 : R.gauge (l⁻¹ * l') ≤ R.gauge (m⁻¹ * (l⁻¹ * l') * m') := by
    have hz := R.flat.mul_mem (R.flat.mul_mem (R.core.inv_mem k1).1 hn) k2.1
    have h2 := R.gauge_mul_le (R.flat.mul_mem k1.1 hz) (R.core.inv_mem k2).1
    have h3 := R.gauge_mul_le k1.1 hz
    have e2 : m * (m⁻¹ * (l⁻¹ * l') * m') * m'⁻¹ = l⁻¹ * l' := by group
    rw [e2] at h2
    linarith [k1.2, (R.core.inv_mem k2).2]
  rw [← e, h1] at g1 g2
  have h3 : (Real.exp (-t) - 1) * R.gauge (l⁻¹ * l') = 0 := by linarith
  refine (mul_eq_zero.1 h3).resolve_left fun h4 => ht ?_
  have h5 : Real.exp (-t) = 1 := by linarith
  rw [← ht']
  exact neg_eq_zero.1 (Real.exp_injective (h5.trans Real.exp_zero.symm))

theorem exists_escape : ∃ L : Set G, IsCompact L ∧ (∀ l ∈ L, l ∈ R.P) ∧ ∀ S : Set G, S.Countable →
    (∀ γ ∈ S, γ ∈ R.P ∧ Wild γ) → ∃ l ∈ L, ∀ γ ∈ S,
      Tendsto (fun s => R.size (R.a (-s) * (l⁻¹ * γ * l) * R.a s)) atTop atTop := by
  refine ⟨R.path '' Icc 0 1, isCompact_Icc.image R.continuous_path, ?_, fun S hS hSw => ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact (R.path_mem s).1
  obtain ⟨B, hB⟩ : ∃ B : G → Set ℝ, ∀ γ, B γ =
      {s | R.gauge ((R.path s)⁻¹ * γ * R.path s * R.a (-R.lev γ)) = 0} := ⟨_, fun _ => rfl⟩
  have hsub : ∀ γ ∈ S, (B γ).Subsingleton := fun γ hγ s hs t ht => by
    rw [hB] at hs ht
    have hs' : R.gauge ((R.path s)⁻¹ * γ * R.path s * R.a (-R.lev γ)) = 0 := hs
    by_cases h0 : R.lev γ = 0
    · exfalso
      rw [h0, neg_zero, R.a_zero, mul_one] at hs'
      have hf := R.path_mem s
      exact (R.gauge_pos (R.flat.mul_mem (R.flat.mul_mem (R.flat.inv_mem hf) ⟨(hSw γ hγ).1, h0⟩) hf)
        ((hSw γ hγ).2.conj _)).ne' hs'
    · exact R.path_gauge s t (R.gauge_eq_zero_of_two (hSw γ hγ).1 h0 (R.path_mem s)
        (R.path_mem t) hs' ht)
  have hcount : (⋃ γ ∈ S, B γ).Countable := (hS.biUnion_iff).2 fun γ hγ => (hsub γ hγ).countable
  obtain ⟨s, hs, hsB⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s ∉ ⋃ γ ∈ S, B γ := by
    by_contra hno
    have h1 : (Icc (0 : ℝ) 1).Countable := hcount.mono fun s hs => by
      by_contra h2
      exact hno ⟨s, hs, h2⟩
    have h2 := Cardinal.le_aleph0_iff_set_countable.2 h1
    rw [Cardinal.mk_Icc_real one_pos] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  refine ⟨R.path s, mem_image_of_mem _ hs, fun γ hγ => ?_⟩
  have hP := (R.path_mem s).1
  refine R.tendsto_size ((R.conj_mem_P γ hP).2 (hSw γ hγ).1) ?_
  rw [R.lev_conj hP (hSw γ hγ).1]
  refine (R.gauge_nonneg _).lt_of_ne fun h1 => hsB (mem_iUnion₂.2 ⟨γ, hγ, ?_⟩)
  rw [hB]
  exact h1.symm

/-- **The data for the cusps from a linear representation.** -/
noncomputable def toCuspFrame : CuspFrame G where
  toHoro := R.toHoro
  size := R.size
  ε := R.exists_isSize.choose
  grow := R.grow
  isSize := R.exists_isSize.choose_spec
  size_one := R.size_one
  continuous_size := R.continuous_size
  isCompact_size := R.isCompact_size
  one_le_grow := R.one_le_grow
  size_le _ hp _ hs := R.size_le hp hs
  exists_fix α hα := (R.exists_limit hα).imp fun _ hk => hk α rfl
  centre _ hα hw _ hβ := R.centre hα hw hβ
  unique _ hα h0 hw _ h := R.unique ⟨hα, h0⟩ hw h
  exists_escape := R.exists_escape

end RankOne

end GroupApproximation.Taut.Cusp

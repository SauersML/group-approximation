/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cond
public import ColdIsingBox.Stepped.PairSum
public import ColdIsingBox.Stepped.Rare
public import ColdIsingBox.Ising.GroupLoad
public import ColdIsingBox.Ising.FlatInterface

/-!
# The variance given the special group, bounded by the flip energy

`exists_given_vari_le`: in dimension three, summed over any set of classes (base and special group)
near the level, the variance of a conditional mean given the class is at most a power of `L` times
the flip energy, plus small errors.  This joins `exists_cond_vari_le` and `exists_pair_sum_le`; the
paths are removals of the standard groups.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site spins)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder Sizes IsRegion AtScales cube vari)
open ColdIsing.TypicalInterfaces (IsTypical typicalInterfaces mem_typicalInterfaces)
open Bubbles (massOf meanOf flipEnergy coldFrom farSets prob)

/-- A conditional mean of a function with values in `[a, b]` has values in `[a, b]`. -/
theorem meanOf_between {d : ℕ} {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ U, a ≤ f U ∧ f U ≤ b) (U : Finset (Site d)) :
    a ≤ meanOf β η Λ f U ∧ meanOf β η Λ f U ≤ b := by
  have hM := Bubbles.massOf_pos (β := β) (η := η) (Λ := Λ) U
  unfold meanOf
  rw [le_div_iff₀ hM, div_le_iff₀ hM]
  unfold massOf
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun V _ ↦ ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hf _).1 (Bubbles.prob_pos _).le
  · refine Finset.sum_le_sum fun V _ ↦ ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hf _).2 (Bubbles.prob_pos _).le

/-- The short cylinder is a region for the removal paths. -/
theorem isRegion_short {Q : Finset (Site 2)} {p H : ℕ} {R : ℝ} (hp : p ≤ H) (hRp : R ≤ p) :
    IsRegion Q H R (cylinder Q p p) where
  inside := by
    intro x hx
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_cylinder.1 hx
    exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩
  free := by
    intro x hx h₁ h₂
    refine mem_cylinder.2 ⟨⟨?_, ?_⟩, (mem_cylinder.1 hx).2⟩
    · have h : -(p : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by linarith
      exact_mod_cast h
    · have h : ((x 0 : ℤ) : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast h
  escapes := Flat.escapes_cylinder Q p p

/-- **The variance given the special group is bounded by the flip energy.** -/
theorem exists_given_vari_le : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ AtScales fun _ β L ↦
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H : ℕ),
      StepData g Q H → Sizes 2 L H L Q → 32768 * L ^ 3 ≤ H → H ≤ L ^ 6 →
      ∀ keys : Finset ((Cell 2 → Col) × Finset (Cell 2 → Col)),
        (∀ κ ∈ keys, Low g (H / 4) (compose κ.1 κ.2)) →
        ∀ (F : Finset (Site (2 + 1)) → ℝ) (lo hi : ℝ), (∀ W, lo ≤ F W ∧ F W ≤ hi) →
          ∀ n : ℕ, 6 ≤ n →
          ∑ κ ∈ keys, (∑ U ∈ stepClass g Q H L κ.1 κ.2,
                massOf β (ground g) (cylinder Q H H) U) *
              vari (stepClass g Q H L κ.1 κ.2) (massOf β (ground g) (cylinder Q H H))
                (meanOf β (ground g) (cylinder Q H H) F) ≤
            2 * Real.exp 2 * (6 * ((L : ℝ) ^ (c * β)) ^ 5 *
              (6 * ((cylinder Q H H).card : ℝ) ^ 3 * Real.exp (3 * β * n) *
                  flipEnergy β (ground g) (cylinder Q H H) F +
                2 * ((cylinder Q H H).card : ℝ) ^ 2 *
                  Real.exp (-(β - coldFrom 3) * n) * (hi - lo) ^ 2)) +
              (L : ℝ) ^ (c' - β / c') * (hi - lo) ^ 2 := by
  obtain ⟨c₁, c, hc₁, hc, hpair⟩ := exists_pair_sum_le (m := 1) le_rfl
  obtain ⟨c', hc', hcond⟩ := exists_cond_vari_le (m := 1) le_rfl
  refine ⟨c, c', by linarith, hc', ?_⟩
  have hscales : AtScales fun C β L ↦
      c ≤ C ∧ c + C ≤ β ∧ 9 ≤ β ∧ coldFrom 3 ≤ β ∧ 3 ≤ (L : ℝ) ∧ C ≤ L ∧
        C * Real.log L ≤ L := by
    refine (Filter.eventually_ge_atTop c).mono fun C hC ↦
      ((Filter.eventually_ge_atTop (c + C)).and ((Filter.eventually_ge_atTop (9 : ℝ)).and
        (Filter.eventually_ge_atTop (coldFrom 3)))).mono fun β hβ ↦
        ((Filter.eventually_ge_atTop (max 3 ⌈C⌉₊)).and (Flat.eventually_log_le
          (show 0 < 16 * C by linarith))).mono fun L hL' ↦ by
          obtain ⟨hL, hlog⟩ := hL'
          refine ⟨hC, hβ.1, hβ.2.1, hβ.2.2, ?_, ?_, by linarith⟩
          · exact_mod_cast (le_max_left 3 ⌈C⌉₊).trans hL
          · exact (Nat.le_ceil C).trans (Nat.cast_le.2 ((le_max_right 3 ⌈C⌉₊).trans hL))
  refine ((hcond fun _ ↦ 4).and hscales).mono ?_
  rintro C β L ⟨hcond', hC, hβ, hβ9, hcold, hL, hCL, hCl⟩ g Q H hD hS hHlo hHhi keys hkeys F lo hi hF
    n hn
  have hL₃ : 3 ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hlog : 1 ≤ Real.log L := TypicalInterfaces.one_le_log hL
  have hlogL : Real.log L ≤ L := Real.log_le_self hL₀.le
  have hC₁ : 1 ≤ C := hc.trans hC
  have hC₀ : 0 ≤ C := by linarith
  have hk : 2 ≤ 1 + 1 := le_rfl
  -- powers of `L`
  have hM₁ : 3 * L ≤ L * L := Nat.mul_le_mul_right L hL₃
  have hM₂ : 3 * (L * L) ≤ L ^ 3 := by
    have h := Nat.mul_le_mul_right (L * L) hL₃
    have e : L ^ 3 = L * (L * L) := by ring
    omega
  have hQcard : Q.card ≤ L ^ 2 := by
    have h := Finset.card_le_card hS.base
    rwa [Flat.card_cube] at h
  have hLH : L ≤ H := by omega
  have hH₄ : 4 ≤ H := by omega
  have hroom : 4096 * (1 + 2) * L * (Q.card + 1) ≤ H := by
    have h₁ : Q.card + 1 ≤ 2 * L ^ 2 := by
      have h : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    refine (Nat.mul_le_mul_left _ h₁).trans (le_trans ?_ hHlo)
    have e : 4096 * (1 + 2) * L * (2 * L ^ 2) = 24576 * L ^ 3 := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by norm_num)
  -- the rows
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈c₁ * Real.log L⌉₊ := ⟨_, rfl⟩
  have hr₁ : c₁ * Real.log L ≤ r := by
    rw [hr]
    exact Nat.le_ceil _
  have hr₂ : (r : ℝ) ≤ (c₁ + 1) * Real.log L := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hc₁ (show 0 ≤ Real.log L by linarith))).le
    rw [← hr] at h
    linarith
  have hJcard : ((GroupLoad.rows L r).card : ℝ) ≤ (L : ℝ) ^ (4 : ℝ) := by
    have h₁ : ((GroupLoad.rows L r).card : ℝ) ≤ (((L + 2) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 (GroupLoad.card_rows_le L r)
    refine (h₁.trans (TypicalInterfaces.cells_le_exp 2 hL)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hL₀]
    exact congrArg Real.exp (by push_cast; ring)
  have hrows : ∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
      (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) →
        ∃ I ∈ GroupLoad.rows L r, J ⊆ I ∧ I.card ≤ r + 1 := by
    intro J hJ h₀ h₁
    rcases J.eq_empty_or_nonempty with e | hne
    · refine ⟨GroupLoad.row 0 0 r, Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, rfl⟩, ?_, GroupLoad.card_row_le 0 0 r⟩
      · exact ⟨le_rfl, (by omega : (0 : ℤ) ≤ (L : ℤ) + 1)⟩
      · exact ⟨le_rfl, (by omega : (0 : ℤ) ≤ (L : ℤ) + 1)⟩
      · rw [e]
        exact Finset.empty_subset _
    · refine GroupLoad.exists_row hne h₀ (fun v hv w hw ↦ h₁ v hv w hw 1) fun v hv i ↦ ?_
      have h₂ := Frame.mem_cube.1 (hS.base (hJ hv)) i
      constructor <;> omega
  -- the typical interfaces of all classes
  obtain ⟨Ts, hTs⟩ : ∃ Ts, Ts = keys.biUnion fun κ ↦
      typClass g Q H L C (GroupLoad.rows L r) κ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = H / 4 + (⌊C * Real.log L / 8⌋₊ + 1) + 1 := ⟨_, rfl⟩
  have hStep : StepSet g Q H ρ
      (typicalInterfaces C L (GroupLoad.rows L r) (cylinder Q H H)) Ts := by
    have key : ∀ U ∈ Ts, ∃ κ ∈ keys, U ∈ stepClass g Q H L κ.1 κ.2 ∧
        IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) (GroupLoad.rows L r)
          (flatOf g U) := by
      intro U hU
      rw [hTs] at hU
      obtain ⟨κ, hκ, hU'⟩ := Finset.mem_biUnion.1 hU
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hU'
      exact ⟨κ, hκ, h₁, h₂⟩
    refine ⟨hD, fun U hU ↦ ?_, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
    · obtain ⟨κ, -, h₁, -⟩ := key U hU
      exact ⟨L, κ.1, κ.2, h₁⟩
    · obtain ⟨κ, -, h₁, h₂⟩ := key U hU
      exact mem_typicalInterfaces.2 ⟨(flatOf_mem_capped hk hD hS h₁).1, h₂⟩
    · obtain ⟨κ, hκ, h₁, h₂⟩ := key U hU
      rw [hρ]
      refine low_of_typical hk hD (by omega) (hkeys κ hκ) h₁
        (E := ⌊C * Real.log L / 8⌋₊ + 1) (by omega) ?_
        (h₂.inSlab hk (Frame.flat_of_mem_capped (flatOf_mem_capped hk hD hS h₁).1))
      have h := Nat.lt_floor_add_one (C * Real.log L / 8)
      push_cast
      linarith
  -- the parameters of the paths
  have hlogs : C * Real.log L / 2 ≤ L := by
    have h := mul_nonneg hC₀ (show 0 ≤ Real.log L by linarith)
    linarith
  have hDreg : IsRegion Q H (C * Real.log L / 2) (cylinder Q L L) := by
    refine isRegion_short hLH ?_
    exact hlogs
  have hDcard : (cylinder Q L L).card ≤ L ^ (1 + 1 + 2) := by
    refine (Flat.card_cylinder_le Q L L).trans ?_
    refine (Nat.mul_le_mul_left _ hQcard).trans ?_
    have h := Nat.mul_le_mul_right (L ^ 3) (show 2 ≤ L by omega)
    have e₁ : (L + L) * L ^ 2 = 2 * L ^ 3 := by ring
    have e₂ : L ^ (1 + 1 + 2) = L * L ^ 3 := by ring
    omega
  have hcard : ((cylinder Q H H).card : ℝ) ≤ Real.exp (9 * Real.log L) := by
    have h₁ : (cylinder Q H H).card ≤ L ^ 9 := by
      refine (Flat.card_cylinder_le Q H H).trans ?_
      refine (Nat.mul_le_mul (Nat.add_le_add hHhi hHhi) hQcard).trans ?_
      have h := Nat.mul_le_mul_right (L ^ 8) (show 2 ≤ L by omega)
      have e₁ : (L ^ 6 + L ^ 6) * L ^ 2 = 2 * L ^ 8 := by ring
      have e₂ : L ^ 9 = L * L ^ 8 := by ring
      omega
    have e : Real.exp (9 * Real.log L) = (L : ℝ) ^ 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL₀]
    rw [e]
    exact_mod_cast h₁
  have hHexp : (H : ℝ) ≤ Real.exp (9 * Real.log L) := by
    have e : Real.exp (9 * Real.log L) = (L : ℝ) ^ 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL₀]
    rw [e]
    exact_mod_cast hHhi.trans (Nat.pow_le_pow_right (by omega) (by norm_num : 6 ≤ 9))
  have hfar : 4 * L + 2 * ρ + 2 * ⌊Real.log L⌋₊ + ⌈9 * Real.log L⌉₊ + 30 ≤ H := by
    have h₁ : ⌊Real.log L⌋₊ ≤ L := Nat.floor_le_of_le hlogL
    have h₂ : ⌈9 * Real.log L⌉₊ ≤ 9 * L := Nat.ceil_le.2 (by push_cast; linarith)
    have h₃ : ⌊C * Real.log L / 8⌋₊ ≤ L * L := by
      refine Nat.floor_le_of_le ?_
      have h := mul_le_mul hCL hlogL (by linarith) hL₀.le
      have h' : 0 ≤ C * Real.log L := mul_nonneg hC₀ (by linarith)
      push_cast
      linarith
    omega
  have hDh : ∀ w ∈ cylinder Q L L, |w 0| ≤ (L : ℤ) := by
    intro w hw
    obtain ⟨⟨h₁, h₂⟩, -⟩ := mem_cylinder.1 hw
    rw [abs_le]
    omega
  have hpairs := hpair C β 9 L H r Q (cylinder Q L L) (GroupLoad.rows L r) hC hβ hL hCL hS hDreg
    hDcard hr₁ hr₂ hrows g H ρ L Ts hStep hDh (by norm_num) hcard hfar hβ9 hHexp hcold F lo hi
    (fun W _ ↦ hF W) n hn
  have hconds := hcond' g Q H (GroupLoad.rows L r) hD hS hroom hJcard keys hkeys
    (meanOf β (ground g) (cylinder Q H H) F) lo hi (meanOf_between hF)
  have hsum : ∑ κ ∈ keys, ∑ U ∈ typClass g Q H L C (GroupLoad.rows L r) κ, ∑ G ∈ stdGroups g U,
        massOf β (ground g) (cylinder Q H H) U *
          (meanOf β (ground g) (cylinder Q H H) F U -
            meanOf β (ground g) (cylinder Q H H) F (removeW g U G)) ^ 2 =
      ∑ U ∈ Ts, ∑ G ∈ stdGroups g U, massOf β (ground g) (cylinder Q H H) U *
          (meanOf β (ground g) (cylinder Q H H) F U -
            meanOf β (ground g) (cylinder Q H H) F (removeW g U G)) ^ 2 := by
    rw [hTs, Finset.sum_biUnion]
    intro κ _ κ' _ hne
    refine Finset.disjoint_left.2 fun U hU hU' ↦ hne ?_
    obtain ⟨-, a₁, a₂, -⟩ := mem_stepClass.1 (Finset.mem_filter.1 hU).1
    obtain ⟨-, b₁, b₂, -⟩ := mem_stepClass.1 (Finset.mem_filter.1 hU').1
    exact Prod.ext (a₁.symm.trans b₁) (a₂.symm.trans b₂)
  rw [hsum] at hconds
  exact hconds.trans (add_le_add
    (mul_le_mul_of_nonneg_left hpairs (by positivity)) le_rfl)

/-- **The law of total variance** over disjoint classes: the variance over their union is the mean
of the variances given the class, plus the variance of the class means under the class masses.  With
`exists_given_vari_le` for the first part, the second (the law of the special group) is what remains
of the estimate for a boundary condition with a step. -/
theorem mass_mul_vari_biUnion {ι Ω : Type*} (K : Finset ι) (S : ι → Finset Ω) (μ f : Ω → ℝ)
    (hdis : Set.PairwiseDisjoint (↑K) S) (hμ : ∀ x, 0 < μ x) :
    (∑ x ∈ K.biUnion S, μ x) * vari (K.biUnion S) μ f =
      (∑ κ ∈ K, (∑ x ∈ S κ, μ x) * vari (S κ) μ f) +
        (∑ κ ∈ K, ∑ x ∈ S κ, μ x) *
          vari K (fun κ ↦ ∑ x ∈ S κ, μ x) (fun κ ↦ Frame.avg (S κ) μ f) := by
  have hM : ∑ x ∈ K.biUnion S, μ x = ∑ κ ∈ K, ∑ x ∈ S κ, μ x := Finset.sum_biUnion hdis
  rcases (K.biUnion S).eq_empty_or_nonempty with he | hne
  · have h0 : ∀ κ ∈ K, S κ = ∅ := fun κ hκ ↦
      Finset.subset_empty.1 (he ▸ Finset.subset_biUnion_of_mem S hκ)
    have h1 : ∑ κ ∈ K, (∑ x ∈ S κ, μ x) * vari (S κ) μ f = 0 :=
      Finset.sum_eq_zero fun κ hκ ↦ by rw [h0 κ hκ, Finset.sum_empty, zero_mul]
    have h2 : ∑ κ ∈ K, ∑ x ∈ S κ, μ x = 0 :=
      Finset.sum_eq_zero fun κ hκ ↦ by rw [h0 κ hκ, Finset.sum_empty]
    rw [h1, h2, he, Finset.sum_empty, zero_mul, zero_mul, add_zero]
  have hpos : 0 < ∑ x ∈ K.biUnion S, μ x := Finset.sum_pos (fun x _ ↦ hμ x) hne
  have hpos' : 0 < ∑ κ ∈ K, ∑ x ∈ S κ, μ x := hM ▸ hpos
  have hfirst : ∀ κ, ∑ x ∈ S κ, μ x * f x = (∑ x ∈ S κ, μ x) * Frame.avg (S κ) μ f := by
    intro κ
    rcases (S κ).eq_empty_or_nonempty with e | h
    · rw [e, Finset.sum_empty, Finset.sum_empty, zero_mul]
    · have h' : (∑ x ∈ S κ, μ x) ≠ 0 := (Finset.sum_pos (fun x _ ↦ hμ x) h).ne'
      unfold Frame.avg
      rw [mul_div_cancel₀ _ h']
  have ht : Frame.avg K (fun κ ↦ ∑ x ∈ S κ, μ x) (fun κ ↦ Frame.avg (S κ) μ f) =
      Frame.avg (K.biUnion S) μ f := by
    unfold Frame.avg
    rw [Finset.sum_biUnion hdis, Finset.sum_biUnion hdis]
    exact congrArg (· / _) (Finset.sum_congr rfl fun κ _ ↦ (hfirst κ).symm)
  obtain ⟨t, htdef⟩ : ∃ t, t = Frame.avg (K.biUnion S) μ f := ⟨_, rfl⟩
  have hsplit : ∀ κ, ∑ x ∈ S κ, μ x * (f x - t) ^ 2 =
      (∑ x ∈ S κ, μ x) * vari (S κ) μ f +
        (∑ x ∈ S κ, μ x) * (Frame.avg (S κ) μ f - t) ^ 2 := by
    intro κ
    rcases (S κ).eq_empty_or_nonempty with e | h
    · rw [e, Finset.sum_empty, Finset.sum_empty, zero_mul, zero_mul, add_zero]
    have h' : 0 < ∑ x ∈ S κ, μ x := Finset.sum_pos (fun x _ ↦ hμ x) h
    rw [← ColdIsing.Flat.sum_sq_avg h' f]
    obtain ⟨m, hm⟩ : ∃ m, m = Frame.avg (S κ) μ f := ⟨_, rfl⟩
    have h₀ : ∑ x ∈ S κ, μ x * (f x - m) = 0 := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hfirst κ, ← hm, sub_self]
    rw [← hm]
    have e : ∀ x, μ x * (f x - t) ^ 2 =
        μ x * (f x - m) ^ 2 + 2 * (m - t) * (μ x * (f x - m)) + μ x * (m - t) ^ 2 :=
      fun x ↦ by ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h₀,
      mul_zero, add_zero]
  rw [← ColdIsing.Flat.sum_sq_avg hpos f, ← ColdIsing.Flat.sum_sq_avg hpos'
    (fun κ ↦ Frame.avg (S κ) μ f), ht, ← htdef, Finset.sum_biUnion hdis,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun κ _ ↦ hsplit κ

end ColdIsing.Stepped

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Geo

/-!
# The cut chain maps as bounded operators
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset Finsupp MeasureTheory Lib.Chains
open scoped InnerProductSpace ENNReal Pointwise

/-! ### Cochains -/

section Cochains

variable {G : Type} [Group G] (R : Sc G)

/-- A cochain is determined by its values on the simplices of a chain. -/
theorem ev_eq_of {n : ℕ} (w : L2 (Tup R n)) (f : Ch G n →ₗ[ℝ] ℂ) (c : Ch G n)
    (h : ∀ y ∈ c.support, ext0 R w y = f (single y 1)) : ev R w c = f c := by
  conv_rhs => rw [← c.sum_single]
  rw [ev, linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [h y hy, ← map_smul, Finsupp.smul_single_one]

theorem ev_dop {n : ℕ} (v : L2 (Tup R (n + 1))) (c : Ch G (n + 2))
    (hc : ∀ t ∈ c.support, Rips R t) : ev R (dop R (n + 1) v) c = ev R v (bd (n + 1) c) := by
  refine ev_eq_of R _ ((ev R v).comp (bd (n + 1))) c fun t ht => ?_
  rw [ext0_val R (dop R (n + 1) v) ⟨t, hc t ht⟩, dop_apply]
  rfl

theorem dop_dop (n : ℕ) (v : L2 (Tup R (n + 1))) : dop R (n + 2) (dop R (n + 1) v) = 0 := by
  ext t
  rw [dop_apply, ev_dop R v _ (rips_bd R t.2), bd_bd, map_zero]
  rfl

end Cochains

theorem adj_conj {E E' F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A A' : E →L[ℂ] F) (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F) (h : ∀ x, A' (U x) = V (A x)) (w : F) :
    adjoint A' (V w) = U (adjoint A w) := by
  refine ext_inner_right ℂ fun x => ?_
  obtain ⟨x, rfl⟩ := U.surjective x
  rw [adjoint_inner_left, h, V.inner_map_map, U.inner_map_map, adjoint_inner_left]

theorem sop_conj {I J : Type*} {a a' : I → J →₀ ℝ} {N N' : ℕ} (h : Sparse a N) (h' : Sparse a' N')
    (σ : I ≃ I) (τ : J ≃ J) (e : ∀ i j, a' (σ i) (τ j) = a i j) (v : L2 J) :
    sop a' (perm τ v) = perm σ (sop a v) := by
  ext i
  obtain ⟨i, rfl⟩ := σ.surjective i
  rw [sop_apply h', perm_apply, σ.symm_apply_apply, sop_apply h]
  have hs : (a' (σ i)).support = (a i).support.map τ.toEmbedding := by
    ext j
    obtain ⟨j, rfl⟩ := τ.surjective j
    rw [Finsupp.mem_support_iff, e, ← Finsupp.mem_support_iff]
    exact (mem_map' τ.toEmbedding).symm
  rw [rowv, rowv, hs, sum_map]
  refine sum_congr rfl fun j _ => ?_
  change (a' (σ i) (τ j) : ℂ) * perm τ v (τ j) = _
  rw [e, perm_apply, τ.symm_apply_apply]

namespace Geo

variable {G H : Type} [Group G] [Group H] [Countable G] [Countable H]
  {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]
  {R : Sc G} {R' : Sc H} {k : ℕ} {μ : Measure Ω} (𝒢 : Geo R R' k μ)

/-- The chain map `H → G` of a point. -/
def β (ω : Ω) (n : ℕ) : Ch H n →ₗ[ℝ] Ch G n := (𝒢.ρ n).comp (push (𝒢.v ω) n)

theorem β_single (ω : Ω) {n : ℕ} (x : Fin n → H) :
    𝒢.β ω n (single x 1) = 𝒢.ρ n (single (𝒢.v ω ∘ x) 1) := by
  rw [β, LinearMap.comp_apply, push_single]

theorem β_rips (ω : Ω) {n : ℕ} (c : Ch H n) : ∀ t ∈ (𝒢.β ω n c).support, Rips R t := by
  classical
  intro t ht
  have e : 𝒢.β ω n c = ∑ x ∈ c.support, c x • 𝒢.β ω n (single x 1) := by
    conv_lhs => rw [← c.sum_single]
    rw [Finsupp.sum, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← map_smul, Finsupp.smul_single_one]
  rw [e] at ht
  obtain ⟨x, -, hx⟩ := mem_biUnion.1 (Finsupp.support_finsetSum ht)
  have h := support_smul hx
  rw [β_single] at h
  exact 𝒢.ρ_rips n _ t h

theorem β_bd (ω : Ω) (n : ℕ) (c : Ch H (n + 1)) :
    𝒢.β ω n (bd n c) = bd n (𝒢.β ω (n + 1) c) := by
  simp only [β, LinearMap.comp_apply]
  rw [← bd_push, 𝒢.ρ_bd]

open Classical in
def Brow (n : ℕ) (ω : Ω) (x : Tup R' (k + 2)) : Tup R (k + 2) →₀ ℝ :=
  if 𝒢.Bg n ω x.1 then row R (𝒢.β ω (k + 2) (single x.1 1)) else 0

open Classical in
def Arow (n : ℕ) (ω : Ω) (x : Tup R (k + 2)) : Tup R' (k + 2) →₀ ℝ :=
  if 𝒢.Ag n ω x.1 then row R' (𝒢.θ ω (k + 2) (single x.1 1)) else 0

open Classical in
def Urow (n : ℕ) (ω : Ω) (y : Tup R (k + 1)) : Tup R (k + 2) →₀ ℝ :=
  if 𝒢.Ug n ω y.1 then row R (𝒢.U ω (single y.1 1)) else 0

open Classical in
def Jrow (n : ℕ) (ω : Ω) (x : Tup R (k + 2)) : Tup R (k + 2) →₀ ℝ :=
  if 𝒢.Ag n ω x.1 then 0 else single x 1

/-! ### Sparseness, uniformly in the point -/

theorem sparse_B (n : ℕ) : ∃ N, ∀ ω, Sparse (𝒢.Brow n ω) N := by
  classical
  set W : Finset (Fin (k + 2) → G) := Fintype.piFinset fun _ => smallSet G n with hW
  set S : Finset (Fin (k + 2) → G) :=
    W.biUnion fun w => (𝒢.ρ (k + 2) (single w 1)).support with hS
  obtain ⟨M, hM⟩ := exists_nat_ge
    (∑ w ∈ W, ∑ s ∈ S, |𝒢.ρ (k + 2) (single w 1) s|)
  set N := S.card + M + S.card * n * (ball R').card ^ (k + 2) with hN
  have pat : ∀ ω (x : Tup R' (k + 2)), 𝒢.Bg n ω x.1 → ∃ w ∈ W,
      𝒢.β ω (k + 2) (single x.1 1) =
        push (𝒢.v ω (x.1 0) * ·) (k + 2) (𝒢.ρ (k + 2) (single w 1)) := by
    intro ω x hx
    refine ⟨fun i => (𝒢.v ω (x.1 0))⁻¹ * 𝒢.v ω (x.1 i), Fintype.mem_piFinset.2 fun i =>
      mem_smallSet.2 (hx.2.2 0 i), ?_⟩
    have e : 𝒢.v ω ∘ x.1 = (fun g : G => 𝒢.v ω (x.1 0) * g) ∘
        fun i => (𝒢.v ω (x.1 0))⁻¹ * 𝒢.v ω (x.1 i) :=
      funext fun i => (mul_inv_cancel_left (𝒢.v ω (x.1 0)) (𝒢.v ω (x.1 i))).symm
    rw [β_single, ← 𝒢.ρ_g, push_single, ← e]
  have val : ∀ ω (x : Tup R' (k + 2)) (t : Tup R (k + 2)), 𝒢.Brow n ω x t ≠ 0 →
      𝒢.Bg n ω x.1 ∧ ∃ w ∈ W, ∃ s ∈ S, t.1 = (𝒢.v ω (x.1 0) * ·) ∘ s ∧
        𝒢.Brow n ω x t = 𝒢.ρ (k + 2) (single w 1) s := by
    intro ω x t ht
    by_cases hx : 𝒢.Bg n ω x.1
    swap
    · rw [Brow, if_neg hx] at ht
      exact absurd rfl ht
    refine ⟨hx, ?_⟩
    obtain ⟨w, hw, e⟩ := pat ω x hx
    set s := ((𝒢.v ω (x.1 0))⁻¹ * ·) ∘ t.1 with hs
    have ets : t.1 = (𝒢.v ω (x.1 0) * ·) ∘ s :=
      funext fun i => (mul_inv_cancel_left _ _).symm
    have ev : 𝒢.Brow n ω x t = 𝒢.ρ (k + 2) (single w 1) s := by
      rw [Brow, if_pos hx, row_apply, e, ets,
        push_apply_of_injective (mul_right_injective _)]
    rw [ev] at ht
    exact ⟨w, hw, s, mem_biUnion.2 ⟨w, hw, Finsupp.mem_support_iff.2 ht⟩, ets, ev⟩
  refine ⟨N, fun ω => ⟨fun x => ?_, fun t => ?_, fun x t => ?_⟩⟩
  · by_cases hx : 𝒢.Bg n ω x.1
    swap
    · rw [Brow, if_neg hx]
      simp
    have : (𝒢.Brow n ω x).support.card ≤ S.card := by
      refine card_le_card_of_injOn
        (fun t => ((𝒢.v ω (x.1 0))⁻¹ * ·) ∘ t.1) (fun t ht => ?_) fun a _ b _ h =>
        Subtype.ext (funext fun i => mul_right_injective _ (congrFun h i))
      obtain ⟨-, w, -, s, hs, ets, -⟩ := val ω x t (Finsupp.mem_support_iff.1 ht)
      have : ((𝒢.v ω (x.1 0))⁻¹ * ·) ∘ t.1 = s := by
        rw [ets]
        exact funext fun i => inv_mul_cancel_left _ _
      change ((𝒢.v ω (x.1 0))⁻¹ * ·) ∘ t.1 ∈ S
      rwa [this]
    omega
  · set F : Finset H := (S.image fun s => t.1 0 * (s 0)⁻¹).biUnion fun g =>
      if h : (𝒢.fiber ω g).Finite ∧ (𝒢.fiber ω g).ncard ≤ n then h.1.toFinset else ∅ with hF
    refine ⟨starts R' F (k + 1), ?_, fun x hx => ?_⟩
    · refine (card_starts R' F (k + 1)).trans ?_
      have hF' : F.card ≤ S.card * n := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ n fun g _ => ?_).trans ?_)
        · by_cases h : (𝒢.fiber ω g).Finite ∧ (𝒢.fiber ω g).ncard ≤ n
          · rw [dif_pos h, ← Set.ncard_eq_toFinset_card _ h.1]
            exact h.2
          · rw [dif_neg h]
            exact Nat.zero_le _
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ card_image_le
      exact (Nat.mul_le_mul_right _ hF').trans le_add_self
    · obtain ⟨hg, w, -, s, hs, ets, -⟩ := val ω x t hx
      refine mem_starts R' (mem_biUnion.2 ⟨𝒢.v ω (x.1 0), mem_image.2 ⟨s, hs, ?_⟩, ?_⟩)
      · rw [ets, Function.comp_apply, mul_inv_cancel_right]
      · have h : (𝒢.fiber ω (𝒢.v ω (x.1 0))).Finite ∧
            (𝒢.fiber ω (𝒢.v ω (x.1 0))).ncard ≤ n := ⟨𝒢.fib ω hg.1 _, hg.2.1 0⟩
        rw [dif_pos h, Set.Finite.mem_toFinset]
        rfl
  · by_cases h : 𝒢.Brow n ω x t = 0
    · rw [h, abs_zero]
      exact Nat.cast_nonneg _
    obtain ⟨-, w, hw, s, hs, -, e⟩ := val ω x t h
    rw [e]
    have h1 : |𝒢.ρ (k + 2) (single w 1) s| ≤ (M : ℝ) := by
      refine le_trans ?_ hM
      refine le_trans ?_ (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun s _ => abs_nonneg _) hw)
      exact Finset.single_le_sum (f := fun s => |𝒢.ρ (k + 2) (single w 1) s|)
        (fun s _ => abs_nonneg _) hs
    exact h1.trans (by exact_mod_cast (show M ≤ N by omega))

theorem sparse_A (n : ℕ) : ∃ N, ∀ ω, Sparse (𝒢.Arow n ω) N := by
  classical
  set N := n + n * (ball R).card ^ (k + 2) with hN
  have val : ∀ ω (x : Tup R (k + 2)) (y : Tup R' (k + 2)), 𝒢.Arow n ω x y ≠ 0 →
      𝒢.Ag n ω x.1 ∧ 𝒢.θ ω (k + 2) (single x.1 1) y.1 ≠ 0 ∧
        𝒢.Arow n ω x y = 𝒢.θ ω (k + 2) (single x.1 1) y.1 := by
    intro ω x y h
    by_cases hx : 𝒢.Ag n ω x.1
    · rw [Arow, if_pos hx, row_apply] at h ⊢
      exact ⟨hx, h, rfl⟩
    · rw [Arow, if_neg hx] at h
      exact absurd rfl h
  refine ⟨N, fun ω => ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩⟩
  · by_cases hx : 𝒢.Ag n ω x.1
    swap
    · rw [Arow, if_neg hx]
      simp
    have : (𝒢.Arow n ω x).support.card ≤ (𝒢.θ ω (k + 2) (single x.1 1)).support.card := by
      refine card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) fun a _ b _ h => Subtype.ext h
      exact Finsupp.mem_support_iff.2 (val ω x y (Finsupp.mem_support_iff.1 hy)).2.1
    exact (this.trans hx.2.1).trans (Nat.le_add_right _ _)
  · refine ⟨starts R ((smallSet G n).image fun s => 𝒢.v ω (y.1 0) * s⁻¹) (k + 1), ?_,
      fun x hx => ?_⟩
    · exact (card_starts R _ _).trans ((Nat.mul_le_mul_right _
        (card_image_le.trans (card_smallSet n))).trans le_add_self)
    · obtain ⟨h1, h2, -⟩ := val ω x y hx
      exact mem_starts R (h1.2.2.1 _ h2).2.2.mem_left
  · by_cases h : 𝒢.Arow n ω x y = 0
    · rw [h, abs_zero]
      exact Nat.cast_nonneg _
    obtain ⟨h1, h2, e⟩ := val ω x y h
    rw [e]
    exact (h1.2.2.1 _ h2).1.trans (by exact_mod_cast Nat.le_add_right _ _)

theorem sparse_U (n : ℕ) : ∃ N, ∀ ω, Sparse (𝒢.Urow n ω) N := by
  classical
  set N := n + n * (ball R).card ^ (k + 1) with hN
  have val : ∀ ω (x : Tup R (k + 1)) (y : Tup R (k + 2)), 𝒢.Urow n ω x y ≠ 0 →
      𝒢.Ug n ω x.1 ∧ 𝒢.U ω (single x.1 1) y.1 ≠ 0 ∧
        𝒢.Urow n ω x y = 𝒢.U ω (single x.1 1) y.1 := by
    intro ω x y h
    by_cases hx : 𝒢.Ug n ω x.1
    · rw [Urow, if_pos hx, row_apply] at h ⊢
      exact ⟨hx, h, rfl⟩
    · rw [Urow, if_neg hx] at h
      exact absurd rfl h
  refine ⟨N, fun ω => ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩⟩
  · by_cases hx : 𝒢.Ug n ω x.1
    swap
    · rw [Urow, if_neg hx]
      simp
    have : (𝒢.Urow n ω x).support.card ≤ (𝒢.U ω (single x.1 1)).support.card := by
      refine card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) fun a _ b _ h => Subtype.ext h
      exact Finsupp.mem_support_iff.2 (val ω x y (Finsupp.mem_support_iff.1 hy)).2.1
    exact (this.trans hx.1).trans (Nat.le_add_right _ _)
  · refine ⟨starts R ((smallSet G n).image fun s => y.1 0 * s⁻¹) k, ?_, fun x hx => ?_⟩
    · exact (card_starts R _ _).trans ((Nat.mul_le_mul_right _
        (card_image_le.trans (card_smallSet n))).trans le_add_self)
    · obtain ⟨h1, h2, -⟩ := val ω x y hx
      exact mem_starts R (h1.2 _ h2).2.mem_left
  · by_cases h : 𝒢.Urow n ω x y = 0
    · rw [h, abs_zero]
      exact Nat.cast_nonneg _
    obtain ⟨h1, h2, e⟩ := val ω x y h
    rw [e]
    exact (h1.2 _ h2).1.trans (by exact_mod_cast Nat.le_add_right _ _)

theorem sparse_J (n : ℕ) (ω : Ω) : Sparse (𝒢.Jrow n ω) 1 := by
  classical
  have val : ∀ x y, 𝒢.Jrow n ω x y ≠ 0 → y = x ∧ 𝒢.Jrow n ω x y = 1 := by
    intro x y h
    by_cases hx : 𝒢.Ag n ω x.1
    · rw [Jrow, if_pos hx] at h
      exact absurd rfl h
    · rw [Jrow, if_neg hx] at h ⊢
      rw [Finsupp.single_apply] at h ⊢
      split_ifs at h ⊢ with e
      · exact ⟨e, rfl⟩
      · exact absurd rfl h
  refine ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · refine (card_le_card (s := (𝒢.Jrow n ω x).support) (t := {x}) fun y hy => ?_).trans
      (card_singleton _).le
    exact mem_singleton.2 (val x y (Finsupp.mem_support_iff.1 hy)).1
  · exact ⟨{y}, (card_singleton _).le, fun x hx => mem_singleton.2 (val x y hx).1.symm⟩
  · by_cases h : 𝒢.Jrow n ω x y = 0
    · rw [h, abs_zero]
      exact Nat.cast_nonneg _
    rw [(val x y h).2]
    simp

/-! ### The operators -/

def Bop (n : ℕ) (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R' (k + 2)) := sop (𝒢.Brow n ω)

def Aop (n : ℕ) (ω : Ω) : L2 (Tup R' (k + 2)) →L[ℂ] L2 (Tup R (k + 2)) := sop (𝒢.Arow n ω)

def Uop (n : ℕ) (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R (k + 1)) := sop (𝒢.Urow n ω)

def Jop (n : ℕ) (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R (k + 2)) := sop (𝒢.Jrow n ω)

theorem Bop_apply {n : ℕ} {ω : Ω} (η : L2 (Tup R (k + 2))) (x : Tup R' (k + 2))
    (hx : 𝒢.Bg n ω x.1) : 𝒢.Bop n ω η x = ev R η (𝒢.β ω (k + 2) (single x.1 1)) := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_B n
  rw [Bop, sop_apply (h ω)]
  have e : 𝒢.Brow n ω x = row R (𝒢.β ω (k + 2) (single x.1 1)) := by
    rw [Brow, if_pos hx]
  rw [rowv, e]
  exact rowv_row R (fun x : Tup R' (k + 2) => 𝒢.β ω (k + 2) (single x.1 1)) η x (𝒢.β_rips ω _)

theorem ev_Bop {n : ℕ} {ω : Ω} (η : L2 (Tup R (k + 2))) (c : Ch H (k + 2))
    (hc : ∀ y ∈ c.support, Rips R' y ∧ 𝒢.Bg n ω y) :
    ev R' (𝒢.Bop n ω η) c = ev R η (𝒢.β ω (k + 2) c) := by
  refine ev_eq_of R' _ ((ev R η).comp (𝒢.β ω (k + 2))) c fun y hy => ?_
  rw [ext0_val R' (𝒢.Bop n ω η) ⟨y, (hc y hy).1⟩]
  exact 𝒢.Bop_apply η _ (hc y hy).2

theorem Aop_apply {n : ℕ} {ω : Ω} (z : L2 (Tup R' (k + 2))) (x : Tup R (k + 2))
    (hx : 𝒢.Ag n ω x.1) : 𝒢.Aop n ω z x = ev R' z (𝒢.θ ω (k + 2) (single x.1 1)) := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_A n
  rw [Aop, sop_apply (h ω)]
  have e : 𝒢.Arow n ω x = row R' (𝒢.θ ω (k + 2) (single x.1 1)) := by
    rw [Arow, if_pos hx]
  rw [rowv, e]
  exact rowv_row R' (fun x : Tup R (k + 2) => 𝒢.θ ω (k + 2) (single x.1 1)) z x
    (𝒢.θ_rips ω hx.1 _ _ x.2)

theorem Uop_apply {n : ℕ} {ω : Ω} (hω : ω ∈ 𝒢.good) (η : L2 (Tup R (k + 2))) (y : Tup R (k + 1))
    (hy : 𝒢.Ug n ω y.1) : 𝒢.Uop n ω η y = ev R η (𝒢.U ω (single y.1 1)) := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_U n
  rw [Uop, sop_apply (h ω)]
  have e : 𝒢.Urow n ω y = row R (𝒢.U ω (single y.1 1)) := by
    rw [Urow, if_pos hy]
  rw [rowv, e]
  exact rowv_row R (fun y : Tup R (k + 1) => 𝒢.U ω (single y.1 1)) η y (𝒢.U_rips ω hω _ y.2)

/-- **The homotopy identity** on the good rows. -/
theorem Aop_Bop {n : ℕ} {ω : Ω} {η : L2 (Tup R (k + 2))} (hη : dop R (k + 2) η = 0)
    (x : Tup R (k + 2)) (hx : 𝒢.Ag n ω x.1) :
    𝒢.Aop n ω (𝒢.Bop n ω η) x = η x - dop R (k + 1) (𝒢.Uop n ω η) x := by
  have hω := hx.1
  rw [𝒢.Aop_apply _ x hx, 𝒢.ev_Bop η _ fun y hy =>
    ⟨𝒢.θ_rips ω hω _ _ x.2 y hy, (hx.2.2.1 y (Finsupp.mem_support_iff.1 hy)).2.1⟩]
  have h := 𝒢.homotopy ω hω x.1 x.2
  have e : 𝒢.β ω (k + 2) (𝒢.θ ω (k + 2) (single x.1 1)) =
      single x.1 1 - bd (k + 2) (𝒢.U' ω (single x.1 1)) -
        𝒢.U ω (bd (k + 1) (single x.1 1)) := h
  rw [e, map_sub, map_sub, ev_single, ext0_val,
    ← ev_dop R η _ (𝒢.U'_rips ω hω _ x.2), hη]
  have h0 : ev R (0 : L2 (Tup R (k + 3))) (𝒢.U' ω (single x.1 1)) = 0 := by
    refine ev_eq_of R _ 0 _ fun y _ => ?_
    unfold ext0
    split <;> rfl
  rw [h0, sub_zero, dop_apply]
  congr 1
  refine (ev_eq_of R _ ((ev R η).comp (𝒢.U ω)) _ fun y hy => ?_).symm
  obtain ⟨i, rfl⟩ := rips_of_mem_bd R x.2 hy
  have hr : Rips R (x.1 ∘ i.succAbove) := rips_comp R x.2 _
  rw [ext0_val R (𝒢.Uop n ω η) ⟨_, hr⟩]
  exact 𝒢.Uop_apply hω η _ (hx.2.2.2 i)

/-- The cut of `B` commutes with the coboundary on good rows. -/
theorem dop_Bop {n : ℕ} {ω : Ω} (η : L2 (Tup R (k + 2))) (y : Tup R' (k + 3))
    (hy : 𝒢.Bg n ω y.1) : dop R' (k + 2) (𝒢.Bop n ω η) y =
      ev R (dop R (k + 2) η) (𝒢.β ω (k + 3) (single y.1 1)) := by
  rw [dop_apply, 𝒢.ev_Bop η _ fun z hz => ?_, 𝒢.β_bd,
    ← ev_dop R η _ (𝒢.β_rips ω _)]
  obtain ⟨i, rfl⟩ := rips_of_mem_bd R' y.2 hz
  exact ⟨rips_comp R' y.2 _, 𝒢.Bg_comp hy _⟩

end Geo

end RankOneMERigidity.Lib.Pull

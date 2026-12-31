/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Paper
public import ColdIsingBox.Mixing.Rigidity

/-!
# The resets of the chain (Lemma 1 of the paper)

`PaperInputs n` asks that the equilibria of `W` almost agree in the box at each reset. Here:

* at the first and the last reset they do, by the rigidity of the flat interface;
* at a reset from a level to the next one along the last coordinate of the level, the two
  equilibria are equal;
* so only the resets at which another coordinate of the level changes are left. There are none if
  the dimension is three.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond Escapes touching)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.PlusStart (frozen)
open ColdIsing.Frame (cube cylinder Sizes)

namespace ColdIsing.Mixing

noncomputable section

/-! ## 1. Translations -/

section Shift

variable {d : ℕ}

theorem mem_shift {D : Finset (Site d)} {s x : Site d} :
    x ∈ D.map (addRightEmbedding s) ↔ x - s ∈ D := by
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y + s - s ∈ D
    rwa [add_sub_cancel_right]
  · exact fun h ↦ ⟨x - s, h, sub_add_cancel x s⟩

/-- The configurations of a translated set. -/
def shiftConfig (D : Finset (Site d)) (s : Site d) :
    (D → Bool) ≃ (D.map (addRightEmbedding s) → Bool) where
  toFun σ w := σ ⟨(w : Site d) - s, mem_shift.1 w.2⟩
  invFun τ x := τ ⟨(x : Site d) + s, mem_shift.2 (by rw [add_sub_cancel_right]; exact x.2)⟩
  left_inv σ := funext fun x ↦ congrArg σ (Subtype.ext (add_sub_cancel_right (x : Site d) s))
  right_inv τ := funext fun w ↦ congrArg τ (Subtype.ext (sub_add_cancel (w : Site d) s))

theorem glue_shift (D : Finset (Site d)) (s : Site d) (η : Site d → Bool) (σ : D → Bool)
    (x : Site d) :
    glue (fun y ↦ η (y - s)) (D.map (addRightEmbedding s)) (shiftConfig D s σ) x =
      glue η D σ (x - s) := by
  by_cases h : x - s ∈ D
  · rw [glue_of_mem _ (mem_shift.2 h), glue_of_mem _ h]
    rfl
  · rw [glue_of_notMem _ (mt mem_shift.1 h), glue_of_notMem _ h]

theorem unequal_shift (D : Finset (Site d)) (s : Site d) (f : Site d → Bool) :
    unequal (D.map (addRightEmbedding s)) f = unequal D fun x ↦ f (x + s) := by
  have htip : ∀ e : Bond d, tip (e.1 - s, e.2) = tip e - s := fun e ↦
    sub_add_eq_add_sub e.1 s _
  have htip' : ∀ e : Bond d, tip (e.1 + s, e.2) = tip e + s := fun e ↦
    add_right_comm e.1 s _
  unfold unequal
  refine sum_bij' (fun e _ ↦ (e.1 - s, e.2)) (fun e _ ↦ (e.1 + s, e.2)) (fun e he ↦ ?_)
    (fun e he ↦ ?_) (fun e _ ↦ ?_) (fun e _ ↦ ?_) fun e _ ↦ ?_
  · rw [mem_touching_iff, mem_shift, mem_shift] at he
    rw [mem_touching_iff, htip]
    exact he
  · rw [mem_touching_iff] at he
    rw [mem_touching_iff, htip', mem_shift, mem_shift, add_sub_cancel_right,
      add_sub_cancel_right]
    exact he
  · exact Prod.ext (sub_add_cancel e.1 s) rfl
  · exact Prod.ext (add_sub_cancel_right e.1 s) rfl
  · unfold bad
    rw [htip]
    simp only [sub_add_cancel]

theorem weight_shift (b : ℝ) (D : Finset (Site d)) (s : Site d) (η : Site d → Bool)
    (σ : D → Bool) :
    weight b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩ (shiftConfig D s σ) =
      weight b ⟨D, η⟩ σ := by
  have h : unequal (D.map (addRightEmbedding s))
      (glue (fun y ↦ η (y - s)) (D.map (addRightEmbedding s)) (shiftConfig D s σ)) =
      unequal D (glue η D σ) := by
    rw [unequal_shift]
    congr 1
    funext x
    rw [glue_shift, add_sub_cancel_right]
  change Real.exp (-b * unequal (D.map (addRightEmbedding s))
    (glue (fun y ↦ η (y - s)) (D.map (addRightEmbedding s)) (shiftConfig D s σ))) =
    Real.exp (-b * unequal D (glue η D σ))
  rw [h]

theorem mean_law_shift (b : ℝ) (D : Finset (Site d)) (s : Site d) (η : Site d → Bool)
    (f : (D.map (addRightEmbedding s) → Bool) → ℝ) :
    mean (law b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩) f =
      mean (law b ⟨D, η⟩) fun σ ↦ f (shiftConfig D s σ) := by
  have hpart : part b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩ = part b ⟨D, η⟩ := by
    rw [part_eq, part_eq, ← Equiv.sum_comp (shiftConfig D s)]
    exact sum_congr rfl fun σ _ ↦ weight_shift b D s η σ
  unfold mean
  rw [← Equiv.sum_comp (shiftConfig D s)]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [law_eq, law_eq, hpart, weight_shift]

theorem reach_shift {D : Finset (Site d)} {s : Site d} {f g : Site d → Bool}
    (hfg : ∀ x, f x = g (x - s)) {val : Bool} {x : Site d}
    (h : Reach f (D.map (addRightEmbedding s)) val x) : Reach g D val (x - s) := by
  induction h with
  | base hx hv => exact Reach.base (mt mem_shift.2 hx) (by rw [← hfg]; exact hv)
  | @step x y _ hxy hv ih =>
    refine Reach.step ih ?_ (by rw [← hfg]; exact hv)
    obtain ⟨j, h | h⟩ := hxy
    · exact ⟨j, Or.inl (by rw [h, add_sub_right_comm])⟩
    · exact ⟨j, Or.inr (by rw [h, add_sub_right_comm])⟩

end Shift

/-! ## 2. The long box is a translated cylinder -/

variable {n : ℕ}

/-- The base of `W` without its first coordinate. -/
def base (n L K : ℕ) : Finset (Site (n + 1)) :=
  Fintype.piFinset fun j : Fin (n + 1) ↦
    Icc (1 : ℤ) (if (j : ℕ) + 1 < n then (L : ℤ) + 8 * K + 1 else L)

/-- The translation that takes the cylinder to `W`, with the height `h` at `0`. -/
def shiftBy (n K : ℕ) (h : ℤ) : Site (n + 2) :=
  fun j ↦ if (j : ℕ) = 0 then h else if (j : ℕ) < n then -(4 * K : ℤ) - 1 else 0

theorem mem_base {L K : ℕ} {x : Site (n + 1)} :
    x ∈ base n L K ↔ ∀ j : Fin (n + 1),
      1 ≤ x j ∧ x j ≤ (if (j : ℕ) + 1 < n then (L : ℤ) + 8 * K + 1 else L) := by
  unfold base
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ Finset.mem_Icc

theorem wide_eq_map (hn : 1 ≤ n) {L K p q : ℕ} {h : ℤ} (hp : (p : ℤ) = h + 4 * K)
    (hq : (q : ℤ) = L + 4 * K - h + 1) :
    wide n L K = (cylinder (base n L K) p q).map (addRightEmbedding (shiftBy n K h)) := by
  ext x
  have hsplit : (∀ j : Fin (n + 2), lo n K j ≤ x j ∧ x j ≤ hi n L K j) ↔
      (lo n K 0 ≤ x 0 ∧ x 0 ≤ hi n L K 0) ∧
        ∀ j : Fin (n + 1), lo n K j.succ ≤ x j.succ ∧ x j.succ ≤ hi n L K j.succ :=
    Fin.forall_fin_succ
  rw [mem_shift, mem_cylinder', mem_wide, mem_base, hsplit]
  have h0 : shiftBy n K h 0 = h := by
    unfold shiftBy
    rw [if_pos (show ((0 : Fin (n + 2)) : ℕ) = 0 from rfl)]
  refine and_congr ?_ (forall_congr' fun j ↦ ?_)
  · have hn0 : ((0 : Fin (n + 2)) : ℕ) < n := by
      rw [Fin.val_zero]
      omega
    unfold lo hi
    rw [if_pos hn0, if_pos hn0, Pi.sub_apply, h0]
    omega
  · have e : Fin.tail (x - shiftBy n K h) j = x j.succ - shiftBy n K h j.succ := rfl
    have hs : shiftBy n K h j.succ =
        if (j : ℕ) + 1 < n then -(4 * K : ℤ) - 1 else 0 := by
      unfold shiftBy
      rw [Fin.val_succ, if_neg (Nat.succ_ne_zero _)]
    rw [e, hs]
    unfold lo hi
    rw [Fin.val_succ]
    split_ifs <;> omega

theorem sizes_base (hn : 1 ≤ n) (L K : ℕ) :
    Sizes (n + 1) (L + 8 * K + 1)
      (max ((L + 8 * K + 1) ^ (n + 1)) (8 * (L + 8 * K + 1) * (L + 8 * K + 1)))
      (L + 8 * K + 1) (base n L K) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, by omega, by omega, le_max_left _ _, le_max_right _ _⟩
  · unfold cube
    rw [Fintype.mem_piFinset]
    intro j
    have h := mem_base.1 hx j
    rw [Finset.mem_Icc]
    push_cast
    split_ifs at h <;> omega
  · rw [mem_base, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have key : ∀ t : ℤ, (x i + t < 1 ∨
        (if (i : ℕ) + 1 < n then (L : ℤ) + 8 * K + 1 else L) < x i + t) →
          x + (Pi.single i t : Site (n + 1)) ∉ base n L K := by
      intro t ht h
      have h1 := mem_base.1 h i
      rw [Pi.add_apply, Pi.single_eq_same] at h1
      omega
    refine ⟨i, ?_⟩
    by_cases h : x i < 1
    · exact Or.inr fun m ↦ ⟨key _ (Or.inl (by omega)), rfl⟩
    · exact Or.inl fun m ↦ ⟨key _ (Or.inr (by omega)), rfl⟩

theorem card_base_le (L K : ℕ) : (base n L K).card ≤ (L + 8 * K + 1) ^ (n + 1) := by
  unfold base
  rw [Fintype.card_piFinset]
  refine le_trans (prod_le_prod' (g := fun _ ↦ L + 8 * K + 1) fun j _ ↦ ?_) ?_
  · rw [Int.card_Icc]
    split_ifs <;> omega
  · rw [prod_const, card_univ, Fintype.card_fin]

/-! ## 3. No deep paths in `W` -/

/-- The bound for the chance of a deep path. -/
def pathBound (c b : ℝ) (n L K : ℕ) : ℝ :=
  c * (c * ((L + 8 * K + 1 : ℕ) : ℝ) ^ (n + 1) *
      Real.exp (-((b - c) * ((K : ℝ) / 2 - 1))) +
    Real.exp (-(b * (max ((L + 8 * K + 1) ^ (n + 1))
      (8 * (L + 8 * K + 1) * (L + 8 * K + 1)) : ℕ) / 8)) +
    ((base n L K).card : ℝ) * Real.exp (-((b - c) * ((K : ℝ) / 2) / 2)))

theorem exists_wide_reach (hn : 1 ≤ n) : ∃ c β₀ : ℝ, 0 ≤ c ∧ ∀ b ≥ β₀, ∀ L K : ℕ, 4 ≤ K →
    pathBound c b n L K ≤ 1 → ∀ (h : ℤ), h = (L : ℤ) + 2 * K ∨ h = 1 - 2 * (K : ℤ) →
    ∀ (val : Bool), val = true ∧ h = (L : ℤ) + 2 * K ∨ val = false ∧ h = 1 - 2 * (K : ℤ) →
    ∀ (v : Site (n + 2)), 1 ≤ v 0 → v 0 ≤ L →
    ∀ [DecidablePred fun σ : wide n L K → Bool ↦
        Reach (glue (flatB h) (wide n L K) σ) (wide n L K) val v],
      (mean (law b ⟨wide n L K, flatB h⟩) fun σ ↦
        if Reach (glue (flatB h) (wide n L K) σ) (wide n L K) val v then 1 else 0) ≤
        pathBound c b n L K := by
  obtain ⟨c, β₀, hc, H⟩ := exists_reach_small (k := n + 1) (by omega)
  refine ⟨c, β₀, hc, fun b hb L K hK hle h hh val hval v hv1 hv2 _ ↦ ?_⟩
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = h + 4 * K := ⟨(h + 4 * K).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = L + 4 * K - h + 1 :=
    ⟨((L : ℤ) + 4 * K - h + 1).toNat, by omega⟩
  have e := wide_eq_map hn (L := L) (K := K) hp hq
  obtain ⟨s, hs⟩ : ∃ s, s = shiftBy n K h := ⟨_, rfl⟩
  rw [← hs] at e
  have hs0 : s 0 = h := by
    rw [hs]
    unfold shiftBy
    rw [if_pos (show ((0 : Fin (n + 2)) : ℕ) = 0 from rfl)]
  have hflat : (flatB h : Site (n + 2) → Bool) = fun y ↦ flatB 0 (y - s) := by
    funext y
    unfold flatB
    rw [Pi.sub_apply, hs0]
    exact decide_eq_decide.2 (by omega)
  have hr : (2 : ℝ) ≤ (K : ℝ) / 2 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hKp : 2 * K ≤ p := by omega
  have hKq : 2 * K ≤ q := by omega
  have h4r : ∀ m : ℕ, 2 * K ≤ m → 4 * ((K : ℝ) / 2) ≤ m := by
    intro m hm
    have : ((2 * K : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this
    linarith
  have hsq : ∀ m : ℕ, m ≤ L + 8 * K + 1 →
      m ≤ max ((L + 8 * K + 1) ^ (n + 1)) (8 * (L + 8 * K + 1) * (L + 8 * K + 1)) := by
    intro m hm
    refine hm.trans (le_trans ?_ (le_max_right _ _))
    exact le_trans (by omega : L + 8 * K + 1 ≤ 8 * (L + 8 * K + 1))
      (Nat.le_mul_of_pos_right _ (by omega))
  have hvs : val = true ∧ (((v - s) 0 : ℤ) : ℝ) < -(2 * ((K : ℝ) / 2)) ∨
      val = false ∧ 2 * ((K : ℝ) / 2) ≤ (((v - s) 0 : ℤ) : ℝ) := by
    have e2 : 2 * ((K : ℝ) / 2) = ((K : ℤ) : ℝ) := by
      push_cast
      ring
    rw [Pi.sub_apply, hs0, e2, ← Int.cast_neg, Int.cast_lt, Int.cast_le]
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  have hmain := H b hb (L + 8 * K + 1) (base n L K) (sizes_base hn L K) p q ((K : ℝ) / 2) hr
    (h4r p hKp) (h4r q hKq) (hsq p (by omega)) (hsq q (by omega)) (pathBound c b n L K) rfl hle
    val (v - s) hvs
  have key : ∀ (W : Finset (Site (n + 2))) [DecidablePred fun σ : W → Bool ↦
      Reach (glue (flatB h) W σ) W val v],
      W = (cylinder (base n L K) p q).map (addRightEmbedding s) →
      (mean (law b ⟨W, flatB h⟩) fun σ ↦
        if Reach (glue (flatB h) W σ) W val v then 1 else 0) ≤ pathBound c b n L K := by
    intro W _ hW
    subst hW
    have hcongr : ∀ (η η' : Site (n + 2) → Bool), η = η' →
        ∀ (W : Finset (Site (n + 2))) (f : (W → Bool) → ℝ),
          mean (law b ⟨W, η⟩) f = mean (law b ⟨W, η'⟩) f := by
      rintro η _ rfl W f
      rfl
    rw [hcongr _ _ hflat, mean_law_shift]
    refine le_trans (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
      ((isProbability_law b _).nonneg σ)) hmain
    beta_reduce
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (reach_shift (fun x ↦ by rw [hflat]; exact glue_shift _ s (flatB 0) σ x) h1) h2
    · exact zero_le_one
    · exact le_rfl
  exact key _ e

/-! ## 4. Closeness in the box -/

theorem trace_eq {L K : ℕ} (η : Site (n + 2) → Bool) (σ : wide n L K → Bool) :
    trace (frozen (cube (n + 2) L)) ⟨wide n L K, η⟩ σ =
      fun v : cube (n + 2) L ↦ σ ⟨v, box_subset_wide L K v.2⟩ :=
  funext fun v ↦ glue_of_mem σ (box_subset_wide L K v.2)

theorem mean_marginal (b : ℝ) {L K : ℕ} (η : Site (n + 2) → Bool)
    (f : (cube (n + 2) L → Bool) → ℝ) :
    mean (marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, η⟩) f =
      mean (law b ⟨wide n L K, η⟩) fun σ ↦ f fun v ↦ σ ⟨v, box_subset_wide L K v.2⟩ := by
  refine (mean_transport _ _ f).trans ?_
  exact sum_congr rfl fun σ _ ↦ by beta_reduce; rw [trace_eq]

/-- The marginals of two boundary conditions between `lo` and `hi` are close if the spins of `lo`
and `hi` are. -/
theorem near_of_between {b ε : ℝ} (hb : 0 ≤ b) {L K : ℕ} {η₁ η₂ low high : Site (n + 2) → Bool}
    (h₁ : low ≤ η₁) (h₁' : η₁ ≤ high) (h₂ : low ≤ η₂) (h₂' : η₂ ≤ high) {δ : ℝ}
    (hδ : ∀ v : cube (n + 2) L,
      mean (law b ⟨wide n L K, high⟩) (spinAt ⟨v, box_subset_wide L K v.2⟩) -
        mean (law b ⟨wide n L K, low⟩) (spinAt ⟨v, box_subset_wide L K v.2⟩) ≤ δ)
    (hε : 2 * ((cube (n + 2) L).card * δ) ≤ ε) :
    Near b ε (frozen (cube (n + 2) L)) ⟨wide n L K, η₁⟩ ⟨wide n L K, η₂⟩ := by
  have hprob : ∀ η : Site (n + 2) → Bool,
      IsProbability (marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, η⟩) :=
    fun η ↦ isProbability_transport _ (isProbability_law b _)
  have hmono : ∀ {η η' : Site (n + 2) → Bool}, η ≤ η' →
      ∀ f : (cube (n + 2) L → Bool) → ℝ, Monotone f →
        mean (marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, η⟩) f ≤
          mean (marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, η'⟩) f := by
    intro η η' h f hf
    rw [mean_marginal, mean_marginal]
    exact law_mono hb h _ fun σ τ hστ ↦ hf fun v ↦ hστ _
  refine le_trans (tv_le_of_between (hprob η₁) (hprob η₂)
    (lo := marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, low⟩)
    (hi := marginal b (frozen (cube (n + 2) L)) ⟨wide n L K, high⟩)
    (fun f hf ↦ ⟨hmono h₁ f hf, hmono h₁' f hf⟩)
    fun f hf ↦ ⟨hmono h₂ f hf, hmono h₂' f hf⟩) (le_trans ?_ hε)
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_card_nsmul _ _ δ fun v _ ↦ ?_)
    (le_of_eq ?_)) zero_le_two
  · exact (congrArg₂ (· - ·) (mean_marginal b high (spinAt v))
      (mean_marginal b low (spinAt v))).trans_le (hδ v)
  · rw [nsmul_eq_mul]
    congr 2
    exact Fintype.card_coe (cube (n + 2) L)

/-- Below the flat boundary condition at the top, minus and plus above agree in the box. -/
theorem diff_top {b δ : ℝ} (hb : 0 ≤ b) {A : Finset (Site (n + 2))} (η : Site (n + 2) → Bool)
    (w : A) [DecidablePred fun σ : A → Bool ↦ Reach (glue η A σ) A true w]
    (h : (mean (law b ⟨A, η⟩) fun σ ↦
      if Reach (glue η A σ) A true w then 1 else 0) ≤ δ) :
    mean (law b ⟨A, η⟩) (spinAt w) - mean (law b ⟨A, fun _ ↦ false⟩) (spinAt w) ≤ δ := by
  have h1 : mean (law b ⟨A, η⟩) (spinAt w) ≤ mean (law b ⟨A, fun _ ↦ false⟩) (spinAt w) +
      mean (law b ⟨A, η⟩) (fun σ ↦ if Reach (glue η A σ) A true w then 1 else 0) :=
    (barrier hb η w).trans (le_of_eq (by
      first
      | (congr; done)
      | (congr; funext σ; split_ifs <;> rfl)))
  linarith

/-- The same with plus and minus exchanged. -/
theorem diff_bottom {b δ : ℝ} (hb : 0 ≤ b) {A : Finset (Site (n + 2))} (η : Site (n + 2) → Bool)
    (w : A) [DecidablePred fun σ : A → Bool ↦ Reach (glue η A σ) A false w]
    (h : (mean (law b ⟨A, η⟩) fun σ ↦
      if Reach (glue η A σ) A false w then 1 else 0) ≤ δ) :
    mean (law b ⟨A, fun _ ↦ true⟩) (spinAt w) - mean (law b ⟨A, η⟩) (spinAt w) ≤ δ := by
  classical
  have hsum : ∀ η' : Site (n + 2) → Bool,
      mean (law b ⟨A, fun x ↦ !η' x⟩) (spinAt w) = 1 - mean (law b ⟨A, η'⟩) (spinAt w) := by
    intro η'
    rw [mean_law_not]
    unfold mean
    rw [← (isProbability_law b (⟨A, η'⟩ : Stage (n + 2))).sum_eq_one, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    unfold spinAt
    cases h : σ w <;> simp [h]
  have h1 : mean (law b ⟨A, fun x ↦ !η x⟩) (spinAt w) ≤
      mean (law b ⟨A, fun _ ↦ false⟩) (spinAt w) + mean (law b ⟨A, fun x ↦ !η x⟩)
        (fun σ ↦ if Reach (glue (fun x ↦ !η x) A σ) A true w then 1 else 0) := by
    refine (barrier hb (fun x ↦ !η x) w).trans (le_of_eq ?_)
    first
    | (congr; done)
    | (congr; funext σ; split_ifs <;> rfl)
  have h2 := hsum η
  have h3 := hsum fun _ ↦ true
  have h4 : (mean (law b ⟨A, fun x ↦ !η x⟩) fun σ ↦
      if Reach (glue (fun x ↦ !η x) A σ) A true w then 1 else 0) ≤ δ := by
    rw [mean_law_not]
    refine le_trans (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
      ((isProbability_law b _).nonneg σ)) h
    beta_reduce
    split_ifs with h5 h6
    · exact le_rfl
    · rw [glue_not] at h5
      exact absurd (reach_not h5) h6
    · exact zero_le_one
    · exact le_rfl
  have e : (fun _ : Site (n + 2) ↦ !true) = fun _ ↦ false := rfl
  rw [e] at h3
  linarith

/-! ## 5. Sites outside -/

/-- Boundary conditions that agree next to `W` give the same equilibrium. -/
theorem near_of_agree {b ε : ℝ} (hε : 0 ≤ ε) {d : ℕ} {c : Stage d} {A : Finset (Site d)}
    {η η' : Site d → Bool}
    (hc : c.free ⊆ A) (h : ∀ u ∈ A, ∀ w ∉ A, Adj u w → η w = η' w) :
    Near b ε c ⟨A, η⟩ ⟨A, η'⟩ := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ∑ e ∈ touching A,
      (bad (glue η' A fun _ ↦ false) e - bad (glue η A fun _ ↦ false) e) := ⟨_, rfl⟩
  have htip : ∀ e : Bond d, tip e = e.1 + (Pi.single e.2 1 : Site d) := fun _ ↦ rfl
  have key : ∀ σ : A → Bool,
      unequal A (glue η' A σ) = unequal A (glue η A σ) + k := by
    intro σ
    rw [hk]
    unfold unequal
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    by_cases h1 : e.1 ∈ A
    · by_cases h2 : tip e ∈ A
      · have hz : ∀ (ζ : Site d → Bool) (τ : A → Bool),
            bad (glue ζ A τ) e = bad (glue (fun _ ↦ false) A τ) e := fun ζ τ ↦
          bad_congr (by rw [glue_of_mem _ h1, glue_of_mem _ h1])
            (by rw [glue_of_mem _ h2, glue_of_mem _ h2])
        rw [hz η', hz η, hz η' (fun _ ↦ false), hz η (fun _ ↦ false), sub_self, sub_self]
      · have h3 := h e.1 h1 _ h2 ⟨e.2, Or.inl (htip e)⟩
        have hz : ∀ τ : A → Bool, bad (glue η' A τ) e = bad (glue η A τ) e := fun τ ↦
          bad_congr (by rw [glue_of_mem _ h1, glue_of_mem _ h1])
            (by rw [glue_of_notMem _ h2, glue_of_notMem _ h2, h3])
        rw [hz, hz, sub_self, sub_self]
    · have h2 : tip e ∈ A := (mem_touching_iff.1 he).resolve_left h1
      have h3 := h _ h2 e.1 h1 ⟨e.2, Or.inr (htip e)⟩
      have hz : ∀ τ : A → Bool, bad (glue η' A τ) e = bad (glue η A τ) e := fun τ ↦
        bad_congr (by rw [glue_of_notMem _ h1, glue_of_notMem _ h1, h3])
          (by rw [glue_of_mem _ h2, glue_of_mem _ h2])
      rw [hz, hz, sub_self, sub_self]
  have hw : ∀ σ : A → Bool,
      weight b ⟨A, η'⟩ σ = Real.exp (-b * k) * weight b ⟨A, η⟩ σ := by
    intro σ
    change Real.exp (-b * unequal A (glue η' A σ)) =
      Real.exp (-b * k) * Real.exp (-b * unequal A (glue η A σ))
    rw [key, ← Real.exp_add, mul_add, add_comm]
  have hlaw : law b ⟨A, η'⟩ = law b ⟨A, η⟩ := by
    funext σ
    have hpart : part b ⟨A, η'⟩ = Real.exp (-b * k) * part b ⟨A, η⟩ := by
      rw [part_eq, part_eq, mul_sum]
      exact sum_congr rfl fun τ _ ↦ hw τ
    rw [law_eq, law_eq, hw, hpart, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have htr : trace c ⟨A, η'⟩ = trace c ⟨A, η⟩ := by
    funext σ v
    change glue η' A σ v = glue η A σ v
    rw [glue_of_mem σ (hc v.2), glue_of_mem σ (hc v.2)]
  unfold Near marginal
  have e : transport (trace c ⟨A, η'⟩) (law b ⟨A, η'⟩) =
      transport (trace c ⟨A, η⟩) (law b ⟨A, η⟩) := by
    rw [hlaw, htr]
  exact le_of_eq_of_le (by rw [e, tv_self]) hε

/-! ## 6. The resets -/

/-- The highest and the lowest level. -/
def topLevel (n L K : ℕ) : Lex (Fin n → ℤ) :=
  toLex fun _ ↦ (L : ℤ) + 2 * K

def bottomLevel (n K : ℕ) : Lex (Fin n → ℤ) :=
  toLex fun _ ↦ -(2 * K : ℤ)

theorem mem_levels {L K : ℕ} {t : Lex (Fin n → ℤ)} :
    t ∈ levels n L K ↔ ∀ j, -(2 * K : ℤ) ≤ ofLex t j ∧ ofLex t j ≤ (L : ℤ) + 2 * K := by
  unfold levels
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy j)
  · exact fun h ↦ ⟨ofLex t, Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 (h j), rfl⟩

theorem eq_topLevel {L K : ℕ} {p : Lex (Fin n → ℤ)} (hp : p ∈ levels n L K)
    (h : ∀ r ∈ levels n L K, r ≤ p) : p = topLevel n L K := by
  refine le_antisymm (Pi.toLex_monotone fun j ↦ (mem_levels.1 hp j).2) (h _ ?_)
  refine mem_levels.2 fun j ↦ ?_
  change -(2 * K : ℤ) ≤ (L : ℤ) + 2 * K ∧ (L : ℤ) + 2 * K ≤ (L : ℤ) + 2 * K
  omega

theorem eq_bottomLevel {L K : ℕ} {p : Lex (Fin n → ℤ)} (hp : p ∈ levels n L K)
    (h : ∀ r ∈ levels n L K, p ≤ r) : p = bottomLevel n K := by
  refine le_antisymm (h _ ?_) (Pi.toLex_monotone fun j ↦ (mem_levels.1 hp j).1)
  refine mem_levels.2 fun j ↦ ?_
  change -(2 * K : ℤ) ≤ -(2 * K : ℤ) ∧ -(2 * K : ℤ) ≤ (L : ℤ) + 2 * K
  omega

/-- A lower first coordinate of the level makes a lower level. -/
theorem lex_lt_of_first (hn : 1 ≤ n) {s t : Lex (Fin n → ℤ)}
    (h : ofLex s ⟨0, hn⟩ < ofLex t ⟨0, hn⟩) : s < t :=
  ⟨⟨0, hn⟩, fun _ hj ↦ absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero _), h⟩

theorem level_first (hn : 1 ≤ n) (x : Site (n + 2)) : ofLex (level x) ⟨0, hn⟩ = x 0 := by
  refine congrArg x (Fin.ext ?_)
  rfl

open scoped Classical in
/-- The boundary condition at the top lies below plus from the height `L + 2 K` on. -/
theorem bdry_top_le (hn : 1 ≤ n) (L K : ℕ) :
    bdry L (topLevel n L K) 0 ≤ flatB (k := n + 1) ((L : ℤ) + 2 * K) := by
  intro x
  refine Bool.le_iff_imp.2 fun h ↦ decide_eq_true ?_
  unfold bdry at h
  rcases of_decide_eq_true h with h | ⟨k, hk, _⟩
  · by_contra hcon
    refine lt_asymm h (lex_lt_of_first hn ?_)
    rw [level_first hn]
    exact not_le.1 hcon
  · exact absurd hk (Nat.not_lt_zero k)

open scoped Classical in
/-- Plus from the height `1 - 2 K` on lies below the boundary condition at the bottom. -/
theorem le_bdry_bottom (hn : 1 ≤ n) (L K i : ℕ) :
    flatB (k := n + 1) (1 - 2 * (K : ℤ)) ≤ bdry L (bottomLevel n K) i := by
  intro x
  refine Bool.le_iff_imp.2 fun h ↦ decide_eq_true (Or.inl (lex_lt_of_first hn ?_))
  rw [level_first hn]
  have h1 : 1 - 2 * (K : ℤ) ≤ x 0 := of_decide_eq_true h
  change -(2 * K : ℤ) < x 0
  omega

theorem box_first {L : ℕ} (v : cube (n + 2) L) :
    1 ≤ (v : Site (n + 2)) 0 ∧ (v : Site (n + 2)) 0 ≤ (L : ℤ) :=
  mem_box.1 v.2 0

/-- **The first and the last reset** (parts of Lemma 1). -/
theorem exists_end_resets (hn : 1 ≤ n) : ∃ c β₀ : ℝ, 0 ≤ c ∧ 0 ≤ β₀ ∧ ∀ b ≥ β₀,
    ∀ L K : ℕ, 4 ≤ K → pathBound c b n L K ≤ 1 →
    ∀ ε : ℝ, 2 * ((cube (n + 2) L).card * pathBound c b n L K) ≤ ε →
      Near b ε (frozen (cube (n + 2) L)) ⟨wide n L K, fun _ ↦ false⟩
        (desc L K (topLevel n L K) 0) ∧
      ∀ i, Near b ε (frozen (cube (n + 2) L)) (desc L K (bottomLevel n K) i)
        ⟨wide n L K, fun _ ↦ true⟩ := by
  obtain ⟨c, β₀, hc, H⟩ := exists_wide_reach hn
  refine ⟨c, max β₀ 0, hc, le_max_right _ _, fun b hb L K hK hle ε hε ↦ ?_⟩
  classical
  have hb0 : 0 ≤ b := (le_max_right _ _).trans hb
  have hbβ : β₀ ≤ b := (le_max_left _ _).trans hb
  constructor
  · refine near_of_between hb0 (low := fun _ ↦ false)
      (high := flatB ((L : ℤ) + 2 * K)) le_rfl (fun _ ↦ Bool.false_le _)
      (fun _ ↦ Bool.false_le _) (bdry_top_le hn L K) (fun v ↦ ?_) hε
    exact diff_top hb0 _ _ (H b hbβ L K hK hle _ (Or.inl rfl) true (Or.inl ⟨rfl, rfl⟩) v
      (box_first v).1 (box_first v).2)
  · intro i
    refine near_of_between hb0 (low := flatB (1 - 2 * (K : ℤ))) (high := fun _ ↦ true)
      (le_bdry_bottom hn L K i) (fun _ ↦ Bool.le_true _) (fun _ ↦ Bool.le_true _) le_rfl
      (fun v ↦ ?_) hε
    exact diff_bottom hb0 _ _ (H b hbβ L K hK hle _ (Or.inr rfl) false (Or.inr ⟨rfl, rfl⟩) v
      (box_first v).1 (box_first v).2)

/-! ## 7. The reset to the next level along the last coordinate -/

/-- The `4 L` sites of `side` are all the neighbours of the square. -/
theorem exists_side {L : ℕ} {a c : ℤ}
    (h : (1 ≤ a ∧ a ≤ L ∧ (c = 0 ∨ c = (L : ℤ) + 1)) ∨
      (1 ≤ c ∧ c ≤ L ∧ (a = 0 ∨ a = (L : ℤ) + 1))) :
    ∃ k < 4 * L, side L k = (a, c) := by
  unfold side
  rcases h with ⟨h1, h2, rfl | rfl⟩ | ⟨h1, h2, rfl | rfl⟩
  · refine ⟨2 * L + (2 * ((L : ℤ) - a).toNat + 1), by omega, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl
  · refine ⟨2 * ((L : ℤ) - a).toNat, by omega, ?_⟩
    rw [if_pos (by omega), if_pos (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl
  · refine ⟨2 * L + 2 * ((L : ℤ) - c).toNat, by omega, ?_⟩
    rw [if_neg (by omega), if_pos (by omega)]
    exact Prod.ext rfl (by dsimp only; omega)
  · refine ⟨2 * ((L : ℤ) - c).toNat + 1, by omega, ?_⟩
    rw [if_pos (by omega), if_neg (by omega)]
    exact Prod.ext rfl (by dsimp only; omega)

theorem level_add_single {x : Site (n + 2)} {j : Fin (n + 2)} (hj : n ≤ (j : ℕ)) (t : ℤ) :
    level (x + Pi.single j t : Site (n + 2)) = level x := by
  refine congrArg toLex (funext fun i ↦ ?_)
  have h : Fin.castAdd 2 i ≠ j := by
    intro e
    rw [← e, Fin.val_castAdd] at hj
    omega
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- A site next to `W` at a level that is visited is one of the `4 L` neighbours of a square. -/
theorem eq_siteAt_of_adj {L K : ℕ} {u w : Site (n + 2)} (hu : u ∈ wide n L K)
    (hw : w ∉ wide n L K) (hadj : Adj u w) (hlev : level w ∈ levels n L K) (hK : 1 ≤ K) :
    ∃ k < 4 * L, w = siteAt (level w) (side L k) := by
  have huW := mem_wide.1 hu
  obtain ⟨j, hj⟩ := hadj
  have hwu : ∀ i, i ≠ j → w i = u i := by
    intro i hi
    rcases hj with h | h
    · rw [h, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    · rw [h, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hwj : w j = u j + 1 ∨ u j = w j + 1 := by
    rcases hj with h | h
    · exact Or.inl (by rw [h, Pi.add_apply, Pi.single_eq_same])
    · exact Or.inr (by rw [h, Pi.add_apply, Pi.single_eq_same])
  have hout : ¬(lo n K j ≤ w j ∧ w j ≤ hi n L K j) := by
    intro h
    refine hw (mem_wide.2 fun i ↦ ?_)
    by_cases hi : i = j
    · rwa [hi]
    · rw [hwu i hi]
      exact huW i
  have hjn : ¬(j : ℕ) < n := by
    intro h
    refine hout ?_
    have h1 := mem_levels.1 hlev ⟨j, h⟩
    have e : ofLex (level w) ⟨j, h⟩ = w j := congrArg w (Fin.ext rfl)
    rw [e] at h1
    unfold lo hi
    rw [if_pos h, if_pos h]
    omega
  have hq : ∀ i : Fin 2, ofLex (level w) = ofLex (level w) ∧
      (Fin.natAdd n i ≠ j → 1 ≤ w (Fin.natAdd n i) ∧ w (Fin.natAdd n i) ≤ (L : ℤ)) := by
    refine fun i ↦ ⟨rfl, fun hi ↦ ?_⟩
    have h1 := huW (Fin.natAdd n i)
    have h2 : ¬((Fin.natAdd n i : Fin (n + 2)) : ℕ) < n := by
      rw [Fin.val_natAdd]
      omega
    unfold lo Mixing.hi at h1
    rw [if_neg h2, if_neg h2] at h1
    rwa [hwu _ hi]
  have hend : w j = 0 ∨ w j = (L : ℤ) + 1 := by
    have h1 := huW j
    unfold lo Mixing.hi at h1 hout
    rw [if_neg hjn, if_neg hjn] at h1 hout
    omega
  have hj2 : j = Fin.natAdd n 0 ∨ j = Fin.natAdd n 1 := by
    have h1 := j.isLt
    by_cases h : (j : ℕ) = n
    · exact Or.inl (Fin.ext (by rw [Fin.val_natAdd]; simpa using h))
    · refine Or.inr (Fin.ext ?_)
      rw [Fin.val_natAdd, Fin.val_one]
      omega
  have h01 : (Fin.natAdd n 0 : Fin (n + 2)) ≠ Fin.natAdd n 1 := by
    intro e
    have h1 := congrArg Fin.val e
    rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one] at h1
    omega
  have hside : (1 ≤ w (Fin.natAdd n 0) ∧ w (Fin.natAdd n 0) ≤ L ∧
        (w (Fin.natAdd n 1) = 0 ∨ w (Fin.natAdd n 1) = (L : ℤ) + 1)) ∨
      (1 ≤ w (Fin.natAdd n 1) ∧ w (Fin.natAdd n 1) ≤ L ∧
        (w (Fin.natAdd n 0) = 0 ∨ w (Fin.natAdd n 0) = (L : ℤ) + 1)) := by
    rcases hj2 with h | h
    · have h1 := (hq 1).2 (h ▸ h01.symm)
      exact Or.inr ⟨h1.1, h1.2, h ▸ hend⟩
    · have h1 := (hq 0).2 (h ▸ h01)
      exact Or.inl ⟨h1.1, h1.2, h ▸ hend⟩
  obtain ⟨k, hk, e⟩ := exists_side hside
  refine ⟨k, hk, ?_⟩
  unfold siteAt
  rw [e]
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    fin_cases a <;> rfl

theorem level_siteAt (p : Lex (Fin n → ℤ)) (q : ℤ × ℤ) : level (siteAt p q) = p := by
  refine congrArg toLex (funext fun i ↦ ?_)
  unfold siteAt
  rw [Fin.append_left]
  rfl

open scoped Classical in
/-- **The reset from a level to the next one**, if there is no level of `ℤ ^ n` in between: the two
equilibria are equal. -/
theorem near_next {b ε : ℝ} (hε : 0 ≤ ε) {L K : ℕ} (hK : 1 ≤ K) {p p' : Lex (Fin n → ℤ)}
    (hp : p ∈ levels n L K) (hlt : p' < p) (hnext : ∀ t, p' < t → p ≤ t) :
    Near b ε (frozen (cube (n + 2) L)) (desc L K p (4 * L)) (desc L K p' 0) := by
  refine near_of_agree hε (box_subset_wide L K) fun u hu w hw hadj ↦ ?_
  unfold bdry
  refine decide_eq_decide.2 ⟨fun h ↦ Or.inl ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨k, _, e⟩
    · exact hlt.trans h
    · rw [e, level_siteAt]
      exact hlt
  · rcases h with h | ⟨k, hk, _⟩
    · rcases (hnext _ h).lt_or_eq with h1 | h1
      · exact Or.inl h1
      · obtain ⟨k, hk, e⟩ := eq_siteAt_of_adj hu hw hadj (h1 ▸ hp) hK
        exact Or.inr ⟨k, hk, by rw [h1]; exact e⟩
    · exact absurd hk (Nat.not_lt_zero k)

end

end ColdIsing.Mixing

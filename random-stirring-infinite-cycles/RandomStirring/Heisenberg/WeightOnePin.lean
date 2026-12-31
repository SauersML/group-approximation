/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Heisenberg.PinDensity
public import RandomStirring.Yard

/-!
# The pin test at cycle weight one

The ported proof has a pin test for cycle weight two, from stable polynomials. At weight one
the pin law is the law of the independent coins, and the test is the product inequality for first
returns (`RandomStirring.yard_negdep`).
-/

@[expose] public section

namespace OAI.Heisenberg.LayeredExchange

open Finset Equiv
open OAI.Heisenberg.Pin OAI.Heisenberg.Return OAI.Heisenberg.Cycle
open scoped Classical

variable {V : Type*} [Fintype V] {n : ℕ}

/-- What the layers do to a point: move to the next layer, and swap if the coin says so. -/
lemma coinWiring_apply [DecidableEq V] (a b : Fin (n + 1) → V) (c : Fin (n + 1) → Bool)
    (t : Fin (n + 1)) (w : V) :
    coinWiring (finRotate (n + 1)) a b c (t, w) =
      (finRotate (n + 1) t, (if c t then Equiv.swap (a t) (b t) else 1 : Perm V) w) := by
  refine (wiring_apply _ _ _ _).trans (Prod.ext rfl ?_)
  dsimp only
  split_ifs
  · simp only [Equiv.swap_apply_def]
    split_ifs <;> rfl
  · rfl

/-- One period of layers, as a product of factors: one swap per layer, then the move to the next
layer. -/
lemma coinWiring_eq_yardPerm (a b : Fin (n + 1) → V) (c : Fin (n + 1) → Bool) :
    coinWiring (finRotate (n + 1)) a b c =
      RandomStirring.yardPerm
        (Fin.snoc (fun _ => 1) (Equiv.prodCongr (finRotate (n + 1)) (Equiv.refl V)))
        (fun j => (j, a j)) (fun j => (j, b j)) c := by
  set f : Fin (n + 1) → Perm (Fin (n + 1) × V) :=
    fun j => if c j then Equiv.swap (j, a j) (j, b j) else 1 with hf
  have fapp : ∀ j t v, f j (t, v) =
      (t, if t = j then (if c j then Equiv.swap (a j) (b j) else 1) v else v) := by
    intro j t v
    by_cases h : t = j
    · subst h
      simp only [hf, if_true]
      split
      · simp only [Equiv.swap_apply_def, Prod.mk.injEq, true_and]
        split_ifs <;> rfl
      · rfl
    · rw [if_neg h]
      simp only [hf]
      split
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Prod.fst e))
          (fun e => h (congrArg Prod.fst e))]
      · rfl
  have prod : ∀ l : List (Fin (n + 1)), l.Nodup → ∀ t v,
      (l.foldl (fun σ j => f j * σ) 1) (t, v) =
        (t, if t ∈ l then (if c t then Equiv.swap (a t) (b t) else 1) v else v) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ t v; simp
    | append_singleton l j ih =>
      intro nd t v
      rw [List.nodup_append] at nd
      have jl : j ∉ l := fun h => nd.2.2 j h j (List.mem_singleton_self j) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Perm.mul_apply, ih nd.1, fapp]
      by_cases h : t = j
      · subst h
        simp [jl]
      · simp [h]
  have split : RandomStirring.yardPerm
        (Fin.snoc (fun _ => 1) (Equiv.prodCongr (finRotate (n + 1)) (Equiv.refl V)))
        (fun j => (j, a j)) (fun j => (j, b j)) c
      = Equiv.prodCongr (finRotate (n + 1)) (Equiv.refl V) *
          (List.finRange (n + 1)).foldl (fun σ j => f j * σ) 1 := by
    unfold RandomStirring.yardPerm
    conv_rhs => rw [List.finRange_succ_last]
    conv_lhs => rw [List.finRange_succ_last]
    rw [List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil, Fin.snoc_last, Fin.snoc_castSucc, one_mul]
    rw [mul_assoc]
  rw [split]
  ext ⟨t, v⟩ : 1
  rw [Perm.mul_apply, prod _ (List.nodup_finRange _), if_pos (List.mem_finRange _)]
  rfl

lemma nextPoint_eq_firstReturn {W : Type*} [Fintype W] [DecidableEq W] (π : Perm W)
    (P : Set W) (i : P) (S : Finset W) (mem : ∀ x, x ∈ S ↔ x ∈ P) :
    (nextPermutation π P i : W) = RandomStirring.firstReturn π S i.val := by
  have h : ∃ m, 0 < m ∧ (π ^ m) i.val ∈ S :=
    ⟨nextTime π P i, nextTime_pos π P i, (mem _).2 (by
      rw [nextPoint_spec]; exact (nextPoint π P i).property)⟩
  have e : Nat.find h = nextTime π P i := by
    refine le_antisymm (Nat.find_min' h ⟨nextTime_pos π P i, (mem _).2 (by
      rw [nextPoint_spec]; exact (nextPoint π P i).property)⟩) ?_
    obtain ⟨h1, h2⟩ := Nat.find_spec h
    exact nextTime_min π P i h1 ((mem _).1 h2)
  unfold RandomStirring.firstReturn
  rw [dif_pos h, e, nextPoint_spec]
  rfl

/-- **The pin test at weight one**, in the form used by the induction. -/
theorem wiring_pin_test (a b : Fin (n + 1) → V) (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (E : Set (Fin (n + 1) × V))
    (T : Finset (Fin (n + 1) × V)) (hT : T.Nonempty)
    (hET : Disjoint E (T : Set (Fin (n + 1) × V))) :
    (∑ c, if ∀ i ∈ T, ¬ HasHit (coinWiring (finRotate (n + 1)) a b c) E i then
      pinDensity (layerWeight p) (coinWiring (finRotate (n + 1)) a b) E c else 0) ≤
      (2 * returnFraction (layerWeight p) (coinWiring (finRotate (n + 1)) a b) E T) ^ T.card := by
  set π := coinWiring (finRotate (n + 1)) a b with hπ
  set μ := layerWeight p with hμ
  have dens : ∀ (P : Set (Fin (n + 1) × V)) c, pinDensity μ π P c = μ c := by
    intro P c
    have one : ∑ c, μ c = 1 := by
      have := layerWeight_sum p
      convert this using 2
    unfold pinDensity pinPartition
    simp only [one_pow, mul_one, one, div_one]
  set P : Set (Fin (n + 1) × V) := E ∪ (T : Set (Fin (n + 1) × V)) with hP
  set S : Finset (Fin (n + 1) × V) := univ.filter (· ∈ P) with hS
  have TS : T ⊆ S := fun t ht => mem_filter.2 ⟨mem_univ _, Or.inr ht⟩
  set fr := fun c t => RandomStirring.firstReturn (π c) S t with hfr
  set ret := fun t => ∑ c, if fr c t ∈ T then μ c else 0 with hret
  have μ0 : ∀ c, 0 ≤ μ c := layerWeight_nonneg p hp
  have r0 : ∀ t ∈ T, 0 ≤ ret t := fun t _ =>
    sum_nonneg fun c _ => by split_ifs; exacts [μ0 c, le_rfl]
  have nx : ∀ c, ∀ i : P, (nextPermutation (π c) P i : Fin (n + 1) × V) = fr c i.val :=
    fun c i => nextPoint_eq_firstReturn (π c) P i S (fun x => by simp [hS])
  have frac : returnFraction μ π E T = (∑ t ∈ T, ret t) / T.card := by
    unfold returnFraction
    congr 1
    refine Finset.sum_bij (fun i _ => i.val) (fun i hi => (mem_testPins E T i).1 hi)
      (fun i _ j _ h => Subtype.ext h) (fun t ht => ⟨⟨t, Or.inr ht⟩,
        (mem_testPins E T _).2 ht, rfl⟩) (fun i _ => ?_)
    refine sum_congr rfl fun c _ => ?_
    rw [dens]
    have e : nextPermutation (π c) P i ∈ testPins E T ↔ fr c i.val ∈ T := by
      rw [mem_testPins, nx]
    by_cases h : fr c i.val ∈ T
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (mt e.1 h)]
  have event : ∀ c, (∀ i ∈ T, ¬ HasHit (π c) E i) ↔ ∀ t ∈ T, fr c t ∈ T := by
    intro c
    rw [← testPins_event (π c) E T hET]
    constructor
    · intro h t ht
      have := h ⟨t, Or.inr ht⟩ ((mem_testPins E T _).2 ht)
      rwa [mem_testPins, nx] at this
    · intro h i hi
      rw [mem_testPins, nx]
      exact h _ ((mem_testPins E T i).1 hi)
  have nd := RandomStirring.yard_negdep
    (Fin.snoc (fun _ => 1) (Equiv.prodCongr (finRotate (n + 1)) (Equiv.refl V)))
    (fun j => (j, a j)) (fun j => (j, b j)) p (fun j => ⟨(hp j).1, (hp j).2⟩) S T TS
    (fun v => if v ∈ T then 1 else 0) (fun v => by split_ifs <;> norm_num)
  have cp : ∀ c, RandomStirring.coinProb p c = μ c := fun c => rfl
  have yp : ∀ c, RandomStirring.yardPerm
      (Fin.snoc (fun _ => 1) (Equiv.prodCongr (finRotate (n + 1)) (Equiv.refl V)))
      (fun j => (j, a j)) (fun j => (j, b j)) c = π c :=
    fun c => (coinWiring_eq_yardPerm a b c).symm
  simp only [cp, yp] at nd
  have lhs : (∑ c, if ∀ i ∈ T, ¬ HasHit (π c) E i then pinDensity μ π E c else 0)
      = ∑ c, μ c * ∏ t ∈ T, (if fr c t ∈ T then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun c _ => ?_
    rw [dens, prod_boole, mul_ite, mul_one, mul_zero]
    by_cases h : ∀ t ∈ T, fr c t ∈ T
    · rw [if_pos h, if_pos ((event c).2 h)]
    · rw [if_neg h, if_neg (mt (event c).1 h)]
  have rhs : (∏ t ∈ T, ∑ c, μ c * (if fr c t ∈ T then (1 : ℝ) else 0)) = ∏ t ∈ T, ret t := by
    refine prod_congr rfl fun t _ => sum_congr rfl fun c _ => ?_
    rw [mul_ite, mul_one, mul_zero]
  rw [lhs]
  have step : (∑ c, μ c * ∏ t ∈ T, (if fr c t ∈ T then (1 : ℝ) else 0)) ≤ ∏ t ∈ T, ret t :=
    rhs ▸ nd
  refine step.trans ?_
  have hcard : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have am := Real.geom_mean_le_arith_mean_weighted T (fun _ => (T.card : ℝ)⁻¹) ret
    (fun _ _ => inv_nonneg.2 hcard.le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) r0
  rw [Real.finsetProd_rpow T ret r0, ← mul_sum] at am
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg r0) _) am T.card
  rw [Real.rpow_inv_natCast_pow (prod_nonneg r0) hT.card_pos.ne'] at h
  refine h.trans ?_
  rw [frac, inv_mul_eq_div]
  have q0 : 0 ≤ (∑ t ∈ T, ret t) / T.card := div_nonneg (sum_nonneg r0) hcard.le
  exact pow_le_pow_left₀ q0 (by linarith) _

end OAI.Heisenberg.LayeredExchange

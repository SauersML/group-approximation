import GroupApproximation.NaiveEntropy.Weights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Shearer's inequality for finite sets of words

Let `E` be a finite set of words `w z : V → Q`, and choose `z ∈ E` at random with equal probabilities.  For a finite
`S ⊆ V` let `wordEntropy w E S` be the entropy of the word restricted to `S`, multiplied by the number of elements of `E`.
It is the sum of `log |E| - log n(z)` over `z ∈ E`, where `n(z)` is the number of words that agree with `w z` on `S`.

* `wordEntropy_sub`: a new letter tells less if more letters are known already.
* `shearer`: if every letter lies in at least `k` of the sets `S j`, then `k` times the entropy of the word is at most the
  sum of the entropies on the sets `S j`.  Letters that lie in fewer sets are allowed; each of them costs `k M`, where `M`
  bounds the entropy of one letter.
* `wordEntropy_eq_L`: the same entropy, computed from the numbers of words with a given pattern.
-/

set_option autoImplicit false

namespace SoficEntropy

open Finset

/-- **Shearer's inequality**, for a monotone submodular function `H` of finite sets, with exceptional points. -/
theorem shearer {V J : Type*} [DecidableEq V] [Fintype J] {H : Finset V → ℝ} {M : ℝ} (h0 : H ∅ = 0)
    (hmono : ∀ A u, H A ≤ H (insert u A))
    (hsub : ∀ A B u, A ⊆ B → u ∉ B → H (insert u B) - H B ≤ H (insert u A) - H A)
    (hM : ∀ u, H (insert u ∅) ≤ M) (S : J → Finset V) (k : ℕ) (B : Finset V) :
    (k : ℝ) * H B ≤ ∑ j, H (S j ∩ B) + (k : ℝ) * M * (#{u ∈ B | #{j | u ∈ S j} < k} : ℝ) := by
  induction B using Finset.induction_on with
  | empty =>
    have h1 : ∑ j, H (S j ∩ ∅) = 0 := sum_eq_zero fun j _ => by rw [inter_empty, h0]
    rw [h1, h0, filter_empty, card_empty, Nat.cast_zero, mul_zero, mul_zero, add_zero]
  | insert u B hu ih =>
    obtain ⟨d, hd⟩ : ∃ d, d = H (insert u B) - H B := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by
      rw [hd]
      exact sub_nonneg.2 (hmono B u)
    have hdM : d ≤ M := by
      have h1 := hsub ∅ B u (empty_subset B) hu
      rw [h0, sub_zero] at h1
      rw [hd]
      exact h1.trans (hM u)
    have hj : ∀ j, H (S j ∩ B) + (if u ∈ S j then d else 0) ≤ H (S j ∩ insert u B) := by
      intro j
      by_cases h : u ∈ S j
      · rw [if_pos h, inter_insert_of_mem h, hd]
        linarith [hsub (S j ∩ B) B u inter_subset_right hu]
      · rw [if_neg h, inter_insert_of_notMem h, add_zero]
    have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hj j
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hs
    have hk : (k : ℝ) * H (insert u B) = k * H B + k * d := by
      rw [hd]
      ring
    rw [filter_insert, hk]
    by_cases hc : #{j | u ∈ S j} < k
    · have hnot : u ∉ B.filter fun u => #{j | u ∈ S j} < k := fun h => hu (mem_filter.1 h).1
      rw [if_pos hc, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      have h1 : (k : ℝ) * d ≤ k * M := mul_le_mul_of_nonneg_left hdM (Nat.cast_nonneg k)
      have h2 : (0 : ℝ) ≤ (#{j | u ∈ S j} : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd0
      linarith
    · rw [if_neg hc]
      have h1 : (k : ℝ) * d ≤ (#{j | u ∈ S j} : ℝ) * d :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (not_lt.1 hc)) hd0
      linarith

section Words

/-- The words `w x` and `w z` agree on `S`. -/
def Same {V Q I : Type*} (w : I → V → Q) (S : Finset V) (x z : I) : Prop := ∀ u ∈ S, w x u = w z u

instance instDecidableSame {V Q I : Type*} [DecidableEq Q] (w : I → V → Q) (S : Finset V) (x z : I) :
    Decidable (Same w S x z) :=
  inferInstanceAs (Decidable (∀ u ∈ S, w x u = w z u))

/-- The number of words in `E` that agree with `w z` on `S`. -/
def agree {V Q I : Type*} [DecidableEq Q] (w : I → V → Q) (E : Finset I) (S : Finset V) (z : I) : ℕ :=
  #{x ∈ E | Same w S x z}

/-- The entropy of a random word of `E`, restricted to `S`, times the number of words. -/
noncomputable def wordEntropy {V Q I : Type*} [DecidableEq Q] (w : I → V → Q) (E : Finset I) (S : Finset V) : ℝ :=
  ∑ z ∈ E, (Real.log (#E : ℝ) - Real.log (agree w E S z : ℝ))

variable {V Q I : Type*} [DecidableEq V] [DecidableEq Q] (w : I → V → Q) (E : Finset I)

omit [DecidableEq V] in
theorem agree_pos (S : Finset V) {z : I} (hz : z ∈ E) : (0 : ℝ) < agree w E S z :=
  Nat.cast_pos.2 (card_pos.2 ⟨z, mem_filter.2 ⟨hz, fun _ _ => rfl⟩⟩)

omit [DecidableEq V] in
theorem agree_congr {S : Finset V} {z z' : I} (h : Same w S z z') : agree w E S z = agree w E S z' :=
  congrArg card (filter_congr fun _ _ =>
    ⟨fun hx u hu => (hx u hu).trans (h u hu), fun hx u hu => (hx u hu).trans (h u hu).symm⟩)

omit [DecidableEq V] in
theorem wordEntropy_empty : wordEntropy w E ∅ = 0 := by
  have h : ∀ z, agree w E ∅ z = #E := fun z =>
    congrArg card (filter_true_of_mem fun x _ u hu => absurd hu (notMem_empty u))
  unfold wordEntropy
  exact sum_eq_zero fun z _ => by rw [h z, sub_self]

theorem wordEntropy_mono (A : Finset V) (u : V) : wordEntropy w E A ≤ wordEntropy w E (insert u A) := by
  unfold wordEntropy
  refine sum_le_sum fun z hz => sub_le_sub_left (Real.log_le_log (agree_pos w E _ hz) (Nat.cast_le.2 ?_)) _
  refine card_le_card fun x hx => ?_
  have h := mem_filter.1 hx
  exact mem_filter.2 ⟨h.1, fun v hv => h.2 v (mem_insert_of_mem hv)⟩

/-- The double count behind submodularity. -/
theorem sum_ratio_le {A B : Finset V} (hAB : A ⊆ B) (u : V) :
    ∑ z ∈ E, (agree w E B z : ℝ) * agree w E (insert u A) z / (agree w E (insert u B) z * agree w E A z) ≤ #E := by
  obtain ⟨C, hC⟩ : ∃ C : I → ℝ, ∀ z, C z = ((agree w E (insert u B) z : ℝ) * agree w E A z)⁻¹ := ⟨_, fun _ => rfl⟩
  have h1 : ∀ z ∈ E, (agree w E B z : ℝ) * agree w E (insert u A) z / (agree w E (insert u B) z * agree w E A z)
      = ∑ x ∈ E, ∑ y ∈ E, if Same w B x z ∧ Same w (insert u A) y z then C z else 0 := by
    intro z _
    have e1 : (agree w E B z : ℝ) = ∑ x ∈ E, if Same w B x z then (1 : ℝ) else 0 := natCast_card_filter _ _
    have e2 : (agree w E (insert u A) z : ℝ) = ∑ y ∈ E, if Same w (insert u A) y z then (1 : ℝ) else 0 :=
      natCast_card_filter _ _
    rw [div_eq_mul_inv, ← hC z, e1, e2, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases hx : Same w B x z
    · by_cases hy : Same w (insert u A) y z
      · rw [if_pos hx, if_pos hy, if_pos ⟨hx, hy⟩, one_mul, one_mul]
      · have hn : ¬(Same w B x z ∧ Same w (insert u A) y z) := fun h => hy h.2
        rw [if_neg hy, if_neg hn, mul_zero, zero_mul]
    · have hn : ¬(Same w B x z ∧ Same w (insert u A) y z) := fun h => hx h.1
      rw [if_neg hx, if_neg hn, zero_mul, zero_mul]
  have h2 : ∀ x ∈ E, ∑ z ∈ E, ∑ y ∈ E, (if Same w B x z ∧ Same w (insert u A) y z then C z else 0) ≤ 1 := by
    intro x hx
    rw [sum_comm]
    have h3 : ∀ y ∈ E, ∑ z ∈ E, (if Same w B x z ∧ Same w (insert u A) y z then C z else 0)
        ≤ if Same w A y x then (agree w E A x : ℝ)⁻¹ else 0 := by
      intro y _
      by_cases h : ∃ z ∈ E, Same w B x z ∧ Same w (insert u A) y z
      · obtain ⟨z₀, hz₀, hB, hA⟩ := h
        have hyx : Same w A y x := fun v hv => (hA v (mem_insert_of_mem hv)).trans (hB v (hAB hv)).symm
        have s1 : ∀ z, Same w B x z ∧ Same w (insert u A) y z → Same w (insert u B) z z₀ := by
          intro z hz v hv
          rcases mem_insert.1 hv with hv | hv
          · have hv' : v ∈ insert u A := mem_insert.2 (Or.inl hv)
            exact (hz.2 v hv').symm.trans (hA v hv')
          · exact (hz.1 v hv).symm.trans (hB v hv)
        have h4 : ∀ z ∈ E.filter (fun z => Same w B x z ∧ Same w (insert u A) y z),
            C z = ((agree w E (insert u B) z₀ : ℝ) * agree w E A x)⁻¹ := by
          intro z hz
          have hz' := (mem_filter.1 hz).2
          have s2 : Same w A z x := fun v hv => (hz'.1 v (hAB hv)).symm
          rw [hC z, agree_congr w E (s1 z hz'), agree_congr w E s2]
        have h5 : #(E.filter fun z => Same w B x z ∧ Same w (insert u A) y z) ≤ agree w E (insert u B) z₀ :=
          card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, s1 z (mem_filter.1 hz).2⟩
        have hN := agree_pos w E (insert u B) hz₀
        have hN' := agree_pos w E A hx
        have h6 : (#(E.filter fun z => Same w B x z ∧ Same w (insert u A) y z) : ℝ) ≤ agree w E (insert u B) z₀ :=
          Nat.cast_le.2 h5
        rw [if_pos hyx, ← sum_filter, sum_congr rfl h4, sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h6 (inv_nonneg.2 (mul_pos hN hN').le)).trans (le_of_eq ?_)
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
      · have h7 : ∑ z ∈ E, (if Same w B x z ∧ Same w (insert u A) y z then C z else 0) = 0 :=
          sum_eq_zero fun z hz => if_neg fun h' => h ⟨z, hz, h'⟩
        rw [h7]
        split_ifs
        · exact inv_nonneg.2 (Nat.cast_nonneg _)
        · exact le_rfl
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (agree_pos w E A hx).ne'
  rw [sum_congr rfl h1, sum_comm]
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- A new letter tells less if more letters are known already. -/
theorem wordEntropy_sub {A B : Finset V} (hAB : A ⊆ B) (u : V) :
    wordEntropy w E (insert u B) - wordEntropy w E B ≤ wordEntropy w E (insert u A) - wordEntropy w E A := by
  have key : ∀ z ∈ E, Real.log (agree w E B z : ℝ) + Real.log (agree w E (insert u A) z : ℝ)
      - Real.log (agree w E (insert u B) z : ℝ) - Real.log (agree w E A z : ℝ)
      ≤ (agree w E B z : ℝ) * agree w E (insert u A) z / (agree w E (insert u B) z * agree w E A z) - 1 := by
    intro z hz
    have a := agree_pos w E B hz
    have b := agree_pos w E (insert u A) hz
    have c := agree_pos w E (insert u B) hz
    have d := agree_pos w E A hz
    have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos a b) (mul_pos c d))
    rw [Real.log_div (mul_pos a b).ne' (mul_pos c d).ne', Real.log_mul a.ne' b.ne', Real.log_mul c.ne' d.ne'] at h1
    linarith
  have h := sum_le_sum key
  have h' := sum_ratio_le w E hAB u
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  simp only [wordEntropy, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

omit [DecidableEq V] in
/-- If `pat` tells exactly the restriction of the word to `S`, the entropy is that of the numbers of words with a given
pattern. -/
theorem wordEntropy_eq_L {P : Type*} [Fintype P] [DecidableEq P] {S : Finset V} (pat : I → P)
    (h : ∀ x z, Same w S x z ↔ pat x = pat z) :
    wordEntropy w E S = NaiveEntropy.L fun p : P => (#{z ∈ E | pat z = p} : ℝ) := by
  have h1 : ∀ z ∈ E, Real.log (agree w E S z : ℝ) = Real.log (#{x ∈ E | pat x = pat z} : ℝ) := fun z _ =>
    congrArg (fun n : ℕ => Real.log (n : ℝ)) (congrArg card (filter_congr fun x _ => h x z))
  have h2 : ∑ z ∈ E, Real.log (#{x ∈ E | pat x = pat z} : ℝ)
      = ∑ p, (#{z ∈ E | pat z = p} : ℝ) * Real.log (#{z ∈ E | pat z = p} : ℝ) := by
    rw [← sum_fiberwise E pat]
    refine sum_congr rfl fun p _ => ?_
    have h3 : ∀ z ∈ E.filter (fun z => pat z = p), Real.log (#{x ∈ E | pat x = pat z} : ℝ)
        = Real.log (#{x ∈ E | pat x = p} : ℝ) := fun z hz => by rw [(mem_filter.1 hz).2]
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  have h4 : ∑ p, (#{z ∈ E | pat z = p} : ℝ) = (#E : ℝ) := by
    have h5 : #E = ∑ p, #{z ∈ E | pat z = p} :=
      card_eq_sum_card_fiberwise (f := pat) (s := E) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
    rw [h5, Nat.cast_sum]
  have h5 : ∑ p, Real.negMulLog (#{z ∈ E | pat z = p} : ℝ)
      = -∑ p, (#{z ∈ E | pat z = p} : ℝ) * Real.log (#{z ∈ E | pat z = p} : ℝ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Real.negMulLog]
    ring
  have h6 : Real.negMulLog (#E : ℝ) = -((#E : ℝ) * Real.log (#E : ℝ)) := by
    rw [Real.negMulLog]
    ring
  rw [NaiveEntropy.L, h4, h5, h6, wordEntropy, sum_sub_distrib, sum_congr rfl h1, h2, sum_const, nsmul_eq_mul]
  ring

/-- The entropy of one letter is at most `log |Q|`; here both sides are multiplied by `|E|`. -/
theorem wordEntropy_single_le [Fintype Q] (u : V) :
    wordEntropy w E (insert u ∅) ≤ (#E : ℝ) * Real.log (Fintype.card Q : ℝ) := by
  have h : ∀ x z, Same w (insert u ∅) x z ↔ w x u = w z u := fun x z =>
    ⟨fun h => h u (mem_insert_self u ∅), fun h v hv => by
      rcases mem_insert.1 hv with hv | hv
      · rw [hv]
        exact h
      · exact absurd hv (notMem_empty v)⟩
  have h4 : ∑ p, (#{z ∈ E | w z u = p} : ℝ) = (#E : ℝ) := by
    have h5 : #E = ∑ p, #{z ∈ E | w z u = p} :=
      card_eq_sum_card_fiberwise (f := fun z => w z u) (s := E) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
    rw [h5, Nat.cast_sum]
  have h6 : NaiveEntropy.L (fun p : Q => (#{z ∈ E | w z u = p} : ℝ))
      ≤ (∑ p, (#{z ∈ E | w z u = p} : ℝ)) * Real.log (#(univ : Finset Q) : ℝ) :=
    NaiveEntropy.L_le_card (fun _ => Nat.cast_nonneg _) univ fun p hp => absurd (mem_univ p) hp
  rw [wordEntropy_eq_L w E (fun z => w z u) h]
  rwa [h4, card_univ] at h6

omit [DecidableEq V] in
/-- If the words are different, the entropy of the whole word is `log |E|`.  Since `wordEntropy` is the entropy times
`|E|`, the formula has `|E| log |E|`. -/
theorem wordEntropy_univ [Fintype V] (hw : ∀ z ∈ E, ∀ z' ∈ E, w z = w z' → z = z') :
    wordEntropy w E univ = (#E : ℝ) * Real.log (#E : ℝ) := by
  have h : ∀ z ∈ E, Real.log (#E : ℝ) - Real.log (agree w E univ z : ℝ) = Real.log (#E : ℝ) := by
    intro z hz
    have h1 : agree w E univ z = 1 := card_eq_one.2 ⟨z, by
      ext x
      rw [mem_filter, mem_singleton]
      constructor
      · intro hx
        exact hw x hx.1 z hz (funext fun u => hx.2 u (mem_univ u))
      · intro hx
        rw [hx]
        exact ⟨hz, fun _ _ => rfl⟩⟩
    rw [h1, Nat.cast_one, Real.log_one, sub_zero]
  rw [wordEntropy, sum_congr rfl h, sum_const, nsmul_eq_mul]

end Words

end SoficEntropy

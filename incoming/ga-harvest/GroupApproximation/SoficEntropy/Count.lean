import GroupApproximation.SoficEntropy.Shearer
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Counting good models

`log_card_le` bounds the number of words `w z : V → Q`, `z ∈ E`, by the patterns that they show along the sets
`{σ f v : f ∈ F}`, `v ∈ V`.  Here `σ f` are permutations of `V`, and `F` is finite.  Suppose that any two of the
permutations `σ f`, `f ∈ F`, agree at few points only.  If for every word the distribution of the patterns over `v ∈ V` is
near `m`, then `log |E|` is at most `|V| / |F|` times the entropy of `m`, up to small errors.

The proof is Shearer's inequality for the sets `{σ f v : f ∈ F}`.  Every `u ∈ V` lies in `|F|` of these sets, except if
`(σ f)⁻¹ u = (σ f')⁻¹ u` for two different `f, f' ∈ F`.
-/

set_option autoImplicit false

namespace SoficEntropy

open Finset NaiveEntropy

/-! ### More on the entropy of weights -/

section Weights

variable {α : Type*} [Fintype α]

theorem L_mul (c : ℝ) (w : α → ℝ) : L (fun a => c * w a) = c * L w := by
  have h : ∀ a, Real.negMulLog (c * w a) = w a * Real.negMulLog c + c * Real.negMulLog (w a) := fun a =>
    Real.negMulLog_mul c (w a)
  rw [L, L, sum_congr rfl fun a _ => h a, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, Real.negMulLog_mul]
  ring

theorem L_sum_ge {ι : Type*} (s : Finset ι) {c : ι → α → ℝ} (hc : ∀ i a, 0 ≤ c i a) :
    ∑ i ∈ s, L (c i) ≤ L fun a => ∑ i ∈ s, c i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun a : α => ∑ i ∈ (∅ : Finset ι), c i a) = fun _ => 0 := funext fun a => sum_empty
    rw [h, L_zero, sum_empty]
  | insert i s hi ih =>
    have h : (fun a : α => ∑ j ∈ insert i s, c j a) = fun a => c i a + ∑ j ∈ s, c j a :=
      funext fun a => sum_insert hi
    rw [h, sum_insert hi]
    exact (add_le_add le_rfl ih).trans (L_add_ge (hc i) fun a => sum_nonneg fun j _ => hc j a)

theorem continuous_L : Continuous fun w : α → ℝ => L w := by
  have h1 : Continuous fun w : α → ℝ => ∑ a, Real.negMulLog (w a) :=
    continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_apply a)
  have h2 : Continuous fun w : α → ℝ => ∑ a, w a := continuous_finsetSum _ fun a _ => continuous_apply a
  exact h1.sub (Real.continuous_negMulLog.comp h2)

/-- Weights near `m` have at most a little more entropy than `m`. -/
theorem exists_near (m : α → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ p : α → ℝ, (∀ a, |p a - m a| < κ) → L p ≤ L m + η := by
  have hlt : L m < L m + η := lt_add_of_pos_right _ hη
  have hc : Filter.Tendsto (fun p : α → ℝ => L p) (nhds m) (nhds (L m)) := continuous_L.tendsto m
  have h1 : ∀ᶠ p in nhds m, L p < L m + η := hc (isOpen_Iio.mem_nhds hlt)
  obtain ⟨κ, hκ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨κ, hκ, fun p hp => (h2 ((dist_pi_lt_iff hκ).2 fun a => ?_)).le⟩
  rw [Real.dist_eq]
  exact hp a

end Weights

/-- The pattern of the word `w z` at `v`. -/
def patternAt {G V Q I : Type*} (F : Finset G) (σ : G → Equiv.Perm V) (w : I → V → Q) (z : I) (v : V) :
    F → Q := fun f => w z (σ f v)

section Count

variable {G V Q I : Type*} [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

omit [DecidableEq G] in
/-- If for any two different `f, f' ∈ F` the permutations `σ f`, `σ f'` agree on at most the part `b` of `V`, then at most
`|F|² b |V|` points lie in fewer than `|F|` of the sets `{σ f v : f ∈ F}`, `v ∈ V`. -/
theorem card_exceptional_le (F : Finset G) (σ : G → Equiv.Perm V) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → (#{v | σ f v = σ f' v} : ℝ) ≤ b * Fintype.card V) :
    (#{u ∈ (univ : Finset V) | #{v | u ∈ F.image fun f => σ f v} < #F} : ℝ) ≤ (#F : ℝ) ^ 2 * (b * Fintype.card V) := by
  have h1 : (univ : Finset V).filter (fun u => #{v | u ∈ F.image fun f => σ f v} < #F)
      ⊆ F.offDiag.biUnion fun p => (univ : Finset V).filter fun u => (σ p.1).symm u = (σ p.2).symm u := by
    intro u hu
    obtain ⟨f, hf, f', hf', hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (mem_filter.1 hu).2
      (f := fun f => (σ f).symm u) fun f hf =>
        mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨f, mem_coe.1 hf, (σ f).apply_symm_apply u⟩⟩)
    exact mem_biUnion.2 ⟨(f, f'), mem_offDiag.2 ⟨hf, hf', hne⟩, mem_filter.2 ⟨mem_univ u, he⟩⟩
  have h2 : ∀ p ∈ F.offDiag, (#{u | (σ p.1).symm u = (σ p.2).symm u} : ℝ) ≤ b * Fintype.card V := by
    intro p hp
    have hp' := mem_offDiag.1 hp
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun u => (σ p.1).symm u) (fun u hu => ?_)
      fun u _ u' _ h => (σ p.1).symm.injective h)) (hb p.1 hp'.1 p.2 hp'.2.1 hp'.2.2)
    have h3 : (σ p.1).symm u = (σ p.2).symm u := (mem_filter.1 (mem_coe.1 hu)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show σ p.1 ((σ p.1).symm u) = σ p.2 ((σ p.1).symm u)
    rw [Equiv.apply_symm_apply, h3, Equiv.apply_symm_apply]
  have h3 : (#(F.offDiag) : ℝ) ≤ (#F : ℝ) ^ 2 := by
    have h4 : #(F.offDiag) ≤ #F * #F := by
      rw [offDiag_card]
      exact Nat.sub_le _ _
    rw [pow_two]
    exact (Nat.cast_le.2 h4).trans (le_of_eq (Nat.cast_mul _ _))
  have h4 : (#{u ∈ (univ : Finset V) | #{v | u ∈ F.image fun f => σ f v} < #F} : ℝ)
      ≤ ∑ p ∈ F.offDiag, (#{u | (σ p.1).symm u = (σ p.2).symm u} : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
  refine h4.trans ((sum_le_sum h2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hb0 (Nat.cast_nonneg _))

/-- Shearer's inequality for the sets `{σ f v : f ∈ F}`, and concavity of the entropy. -/
theorem card_mul_log_card_le (F : Finset G) (σ : G → Equiv.Perm V) (w : I → V → Q) (E : Finset I)
    (hw : ∀ z ∈ E, ∀ z' ∈ E, w z = w z' → z = z') :
    (#F : ℝ) * ((#E : ℝ) * Real.log (#E : ℝ))
      ≤ L (fun i : F → Q => ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ))
        + (#F : ℝ) * ((#E : ℝ) * Real.log (Fintype.card Q : ℝ))
          * (#{u ∈ (univ : Finset V) | #{v | u ∈ F.image fun f => σ f v} < #F} : ℝ) := by
  have h1 : (#F : ℝ) * wordEntropy w E univ ≤ ∑ v : V, wordEntropy w E ((F.image fun f => σ f v) ∩ univ)
      + (#F : ℝ) * ((#E : ℝ) * Real.log (Fintype.card Q : ℝ))
        * (#{u ∈ (univ : Finset V) | #{v | u ∈ F.image fun f => σ f v} < #F} : ℝ) :=
    shearer (H := wordEntropy w E) (M := (#E : ℝ) * Real.log (Fintype.card Q : ℝ)) (wordEntropy_empty w E)
      (wordEntropy_mono w E) (fun A B u hAB _ => wordEntropy_sub w E hAB u) (wordEntropy_single_le w E)
      (fun v : V => F.image fun f => σ f v) #F univ
  rw [wordEntropy_univ w E hw] at h1
  have h2 : ∀ v : V, wordEntropy w E ((F.image fun f => σ f v) ∩ univ)
      = L fun i : F → Q => (#{z ∈ E | patternAt F σ w z v = i} : ℝ) := by
    intro v
    rw [inter_univ]
    refine wordEntropy_eq_L w E (fun z => patternAt F σ w z v) fun x z => ⟨fun h => funext fun f => ?_, fun h u hu => ?_⟩
    · exact h _ (mem_image_of_mem (fun f => σ f v) f.2)
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 hu
      exact congrFun h ⟨f, hf⟩
  have h3 : (fun i : F → Q => ∑ v, (#{z ∈ E | patternAt F σ w z v = i} : ℝ))
      = fun i => ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ) := by
    funext i
    have e1 : ∀ v : V, (#{z ∈ E | patternAt F σ w z v = i} : ℝ)
        = ∑ z ∈ E, if patternAt F σ w z v = i then (1 : ℝ) else 0 := fun v => natCast_card_filter _ _
    have e2 : ∀ z : I, (#{v | patternAt F σ w z v = i} : ℝ)
        = ∑ v, if patternAt F σ w z v = i then (1 : ℝ) else 0 := fun z => natCast_card_filter _ _
    rw [sum_congr rfl fun v _ => e1 v, sum_congr rfl fun z _ => e2 z, sum_comm]
  have h4 : ∑ v : V, L (fun i : F → Q => (#{z ∈ E | patternAt F σ w z v = i} : ℝ))
      ≤ L fun i : F → Q => ∑ v, (#{z ∈ E | patternAt F σ w z v = i} : ℝ) :=
    L_sum_ge (univ : Finset V) fun _ _ => Nat.cast_nonneg _
  rw [h3] at h4
  rw [sum_congr rfl fun v _ => h2 v] at h1
  exact h1.trans (add_le_add h4 le_rfl)

/-- **The estimate.**  `E` is a set of different words.  For each of them the distribution of the patterns is within `κ` of
`m`, and all weights within `κ` of `m` have entropy at most `h`.  For any two different `f, f' ∈ F` the permutations `σ f`
and `σ f'` agree on at most the part `b` of `V`.  Then `log |E|` is at most `|V| (h / |F| + |F|² b log |Q|)`. -/
theorem log_card_le [Nonempty V] {F : Finset G} (hF : F.Nonempty) (σ : G → Equiv.Perm V) (w : I → V → Q) {E : Finset I}
    (hE : E.Nonempty) (hw : ∀ z ∈ E, ∀ z' ∈ E, w z = w z' → z = z') {m : (F → Q) → ℝ} {κ h b : ℝ}
    (hκ : ∀ p : (F → Q) → ℝ, (∀ i, |p i - m i| < κ) → L p ≤ h)
    (hP : ∀ z ∈ E, ∀ i, |(#{v | patternAt F σ w z v = i} : ℝ) / Fintype.card V - m i| < κ) (hb0 : 0 ≤ b)
    (hb : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → (#{v | σ f v = σ f' v} : ℝ) ≤ b * Fintype.card V) :
    Real.log (#E : ℝ)
      ≤ Fintype.card V * (h / (#F : ℝ) + (#F : ℝ) ^ 2 * b * Real.log (Fintype.card Q : ℝ)) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have he : (0 : ℝ) < #E := Nat.cast_pos.2 (card_pos.2 hE)
  have hk : (0 : ℝ) < #F := Nat.cast_pos.2 (card_pos.2 hF)
  have hl : 0 ≤ Real.log (Fintype.card Q : ℝ) := Real.log_natCast_nonneg _
  obtain ⟨p, hp⟩ : ∃ p : (F → Q) → ℝ, ∀ i,
      p i = (∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ) / Fintype.card V) / (#E : ℝ) := ⟨_, fun _ => rfl⟩
  have h1 : (fun i : F → Q => ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ))
      = fun i => ((#E : ℝ) * Fintype.card V) * p i := by
    funext i
    rw [hp i, ← sum_div, div_div]
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ) := ⟨_, rfl⟩
    have h2 : ((#E : ℝ) * Fintype.card V) * (S / (Fintype.card V * (#E : ℝ)))
        = S / (Fintype.card V * (#E : ℝ)) * (Fintype.card V * (#E : ℝ)) := by ring
    rw [← hS, h2, div_mul_cancel₀ _ (mul_pos hn he).ne']
  have h2 : L p ≤ h := by
    refine hκ p fun i => ?_
    have hup : ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ) / Fintype.card V < ∑ _z ∈ E, (m i + κ) :=
      sum_lt_sum_of_nonempty hE fun z hz => by linarith [(abs_lt.1 (hP z hz i)).2]
    have hlo : ∑ _z ∈ E, (m i - κ) < ∑ z ∈ E, (#{v | patternAt F σ w z v = i} : ℝ) / Fintype.card V :=
      sum_lt_sum_of_nonempty hE fun z hz => by linarith [(abs_lt.1 (hP z hz i)).1]
    rw [sum_const, nsmul_eq_mul] at hup hlo
    have hup' := (div_lt_iff₀' he).2 hup
    have hlo' := (lt_div_iff₀' he).2 hlo
    rw [← hp i] at hup' hlo'
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h3 := card_mul_log_card_le F σ w E hw
  rw [h1, L_mul] at h3
  have h4 := card_exceptional_le F σ hb0 hb
  have h5 : (#F : ℝ) * ((#E : ℝ) * Real.log (#E : ℝ)) ≤ (#E : ℝ) * Fintype.card V * h
      + (#F : ℝ) * ((#E : ℝ) * Real.log (Fintype.card Q : ℝ)) * ((#F : ℝ) ^ 2 * (b * Fintype.card V)) :=
    h3.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (mul_pos he hn).le)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg hk.le (mul_nonneg he.le hl))))
  have h6 : (#E : ℝ) * Fintype.card V * h
      + (#F : ℝ) * ((#E : ℝ) * Real.log (Fintype.card Q : ℝ)) * ((#F : ℝ) ^ 2 * (b * Fintype.card V))
      = ((#F : ℝ) * (#E : ℝ))
        * (Fintype.card V * (h / (#F : ℝ) + (#F : ℝ) ^ 2 * b * Real.log (Fintype.card Q : ℝ))) := by
    have h7 : h / (#F : ℝ) * (#F : ℝ) = h := div_mul_cancel₀ _ hk.ne'
    have h8 : ((#F : ℝ) * (#E : ℝ))
        * (Fintype.card V * (h / (#F : ℝ) + (#F : ℝ) ^ 2 * b * Real.log (Fintype.card Q : ℝ)))
        = (#E : ℝ) * Fintype.card V * (h / (#F : ℝ) * (#F : ℝ))
          + (#F : ℝ) * ((#E : ℝ) * Real.log (Fintype.card Q : ℝ)) * ((#F : ℝ) ^ 2 * (b * Fintype.card V)) := by ring
    rw [h8, h7]
  rw [h6, ← mul_assoc] at h5
  exact le_of_mul_le_mul_left h5 (mul_pos hk he)

end Count

end SoficEntropy

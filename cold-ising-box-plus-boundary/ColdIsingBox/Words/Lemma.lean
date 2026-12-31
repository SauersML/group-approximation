/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Moves
public import ColdIsingBox.Words.Arrangements

/-!
# Words with quiet ends relax by local moves

Lemma 5 of the paper on surfaces, `Kinds.variance_words_le`: the law of the words of duration `T`
and displacement `Y` with quiet ends and small defects satisfies a weak Poincare inequality, with a
constant polynomial in `T` and exponential in the largest size `l` (which is of order `log L`), and
an exponentially small error, for the exchanges of adjacent letters and
the replacements of one defect by signs.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

attribute [local instance 2000] sumBEq optionBEq

/-- Exchange the letters at the places `i` and `i + 1`. -/
def swapAt {α : Type*} (i : ℕ) (w : List α) : List α :=
  match w[i]?, w[i + 1]? with
  | some a, some b => (w.set i b).set (i + 1) a
  | _, _ => w

theorem swapAt_ofFn {α : Type*} {N : ℕ} (w : Fin N → α) (i j : Fin N) (hij : (j : ℕ) = i + 1) :
    swapAt (i : ℕ) (List.ofFn w) = List.ofFn (w ∘ Equiv.swap i j) := by
  have hj : (i : ℕ) + 1 < N := hij ▸ j.isLt
  have e1 : (List.ofFn w)[(i : ℕ)]? = some (w i) := by
    rw [List.getElem?_ofFn, dif_pos i.isLt]
  have e2 : (List.ofFn w)[(i : ℕ) + 1]? = some (w j) := by
    rw [List.getElem?_ofFn, dif_pos hj]
    congr 2
    exact Fin.ext hij.symm
  unfold swapAt
  rw [e1, e2]
  dsimp only
  refine List.ext_getElem (by simp) fun m h1 h2 ↦ ?_
  have hm : m < N := by simpa using h2
  rw [List.getElem_set, List.getElem_set, List.getElem_ofFn, List.getElem_ofFn,
    Function.comp_apply, Equiv.swap_apply_def]
  by_cases c1 : (i : ℕ) + 1 = m
  · have : (⟨m, hm⟩ : Fin N) = j := Fin.ext (by dsimp only; omega)
    have ne : j ≠ i := fun c ↦ by
      have := congrArg Fin.val c
      omega
    rw [if_pos c1, this, if_neg ne, if_pos rfl]
  rw [if_neg c1]
  by_cases c2 : (i : ℕ) = m
  · have : (⟨m, hm⟩ : Fin N) = i := Fin.ext c2.symm
    rw [if_pos c2, this, if_pos rfl]
  have n1 : (⟨m, hm⟩ : Fin N) ≠ i := fun c ↦ c2 (congrArg Fin.val c).symm
  have n2 : (⟨m, hm⟩ : Fin N) ≠ j := fun c ↦ c1 (by
    have := congrArg Fin.val c
    dsimp only at this
    omega)
  rw [if_neg c2, if_neg n1, if_neg n2]

theorem count_ofFn_eq {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (z : α) :
    (List.ofFn f).count z = (univ.filter fun k ↦ f k = z).card := by
  have e : ((List.ofFn f : List α) : Multiset α) = (univ : Finset (Fin N)).val.map f :=
    (Fin.univ_val_map f).symm
  rw [← Multiset.coe_count, e, Multiset.count_map]
  refine congrArg Multiset.card (Multiset.filter_congr fun x _ ↦ ?_)
  exact eq_comm

theorem exists_perm_of_count {α : Type*} [DecidableEq α] {N : ℕ} (w c : Fin N → α)
    (h : ∀ z, (List.ofFn w).count z = (List.ofFn c).count z) :
    ∃ σ : Equiv.Perm (Fin N), c ∘ σ = w := by
  have e : ∀ z, Nonempty ({k // w k = z} ≃ {k // c k = z}) := by
    intro z
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_ofFn_eq, ← count_ofFn_eq, h z]
  refine ⟨Equiv.ofFiberEquiv fun z ↦ (e z).some, funext fun k ↦ ?_⟩
  exact Equiv.ofFiberEquiv_map _ _

theorem card_inner (N l : ℕ) : (inner N l).card = N - l - l := by
  have e : (inner N l).map Fin.valEmbedding = Ico l (N - l) := by
    ext k
    rw [mem_map, mem_Ico]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [mem_inner] at hm
      change l ≤ (m : ℕ) ∧ (m : ℕ) < N - l
      omega
    · intro hk
      exact ⟨⟨k, by omega⟩, mem_inner.2 (by dsimp only; omega), rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A} (h : K.Good)
include h

/-- The squared changes of `g` under the allowed exchanges of adjacent letters. -/
noncomputable def swapSum (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1))
    (x : List (Bool ⊕ A)) : ℝ :=
  ∑ i ∈ range K.T with swapAt i x ∈ K.words n, (g x - g (swapAt i x)) ^ 2

/-- Part (a) for the words with the numbers `n` of defects. -/
theorem V_le (g : List (Bool ⊕ A) → ℝ) {n : A → Fin (K.T + 1)} (hn : n ∈ K.typical) :
    K.V g n ≤ 72 * (K.T : ℝ) ^ 7 *
      ((∑ x ∈ K.words n, K.swapSum g n x) / (K.words n).card) := by
  have cpos := card_words_pos h hn
  obtain ⟨x₀, hx₀⟩ := card_pos.1 cpos
  obtain ⟨hf, hc0, hq0⟩ := mem_words.1 hx₀
  set N := x₀.length with hN
  set c : Fin N → Bool ⊕ A := fun k ↦ x₀[(k : ℕ)]'k.isLt with hcdef
  have ec : List.ofFn c = x₀ := List.ext_getElem (by rw [List.length_ofFn]) fun i h1 h2 ↦ by
    rw [List.getElem_ofFn]
  set D : Bool ⊕ A → Prop := fun z ↦ z.isRight = true with hD
  set O := quietWords c D K.l₁ with hO
  have quiet_iff : ∀ w : Fin N → Bool ⊕ A, K.Quiet (List.ofFn w) ↔
      ∀ k, D (w k) → k ∈ inner N K.l₁ := by
    intro w
    constructor
    · intro hq k hk
      obtain ⟨a, ha⟩ := Sum.isRight_iff.1 hk
      have := hq k a (by rw [List.getElem?_ofFn, dif_pos k.isLt, ← ha])
      rw [List.length_ofFn] at this
      exact mem_inner.2 this
    · intro hq i a hi
      rw [List.getElem?_ofFn] at hi
      split_ifs at hi with hiN
      have := hq ⟨i, hiN⟩ (by
        rw [hD]
        dsimp only
        rw [Option.some.inj hi]
        rfl)
      rw [List.length_ofFn]
      exact mem_inner.1 this
  have memO : ∀ w : Fin N → Bool ⊕ A, w ∈ O ↔ List.ofFn w ∈ K.words n := by
    intro w
    rw [hO, quietWords, mem_filter, mem_image, mem_words, ← quiet_iff]
    refine ⟨fun ⟨⟨σ, _, hσ⟩, hq⟩ ↦ ⟨hf, fun z ↦ ?_, hq⟩, fun ⟨_, hz, hq⟩ ↦ ⟨?_, hq⟩⟩
    · rw [← hσ, (Equiv.Perm.ofFn_comp_perm σ c).count_eq, ec, hc0]
    · obtain ⟨σ, hσ⟩ := exists_perm_of_count w c fun z ↦ by rw [hz, ec, hc0]
      exact ⟨σ, mem_univ _, hσ⟩
  have img : K.words n = O.image List.ofFn := by
    ext x
    rw [mem_image]
    constructor
    · intro hx
      have lx : x.length = N := by
        have h1 := length_words h hx
        have h2 := length_words h hx₀
        rw [← hN] at h2
        omega
      set w : Fin N → Bool ⊕ A := fun k ↦ x[(k : ℕ)]'(by omega) with hw
      have ew : List.ofFn w = x := List.ext_getElem (by rw [List.length_ofFn, lx]) fun i h1 h2 ↦ by
        rw [List.getElem_ofFn]
      exact ⟨w, (memO w).2 (ew ▸ hx), ew⟩
    · rintro ⟨w, hw, rfl⟩
      exact (memO w).1 hw
  have NT : N ≤ K.T := length_words_le h hx₀
  have defects : (univ.filter fun k ↦ D (c k)).card < (inner N K.l₁).card := by
    have ndef : (univ.filter fun k ↦ D (c k)).card = ∑ a, (n a : ℕ) := by
      have e : (univ.filter fun k ↦ D (c k)) =
          univ.biUnion fun a ↦ univ.filter fun k ↦ c k = .inr a := by
        ext k
        rw [mem_filter, mem_biUnion]
        simp only [mem_univ, true_and, mem_filter, hD, Sum.isRight_iff]
      rw [e, card_biUnion]
      · refine sum_congr rfl fun a _ ↦ ?_
        rw [← count_ofFn_eq, ec, hc0]
        rfl
      · intro a _ b _ hab
        rw [Function.onFun, disjoint_left]
        intro k h1 h2
        exact hab (Sum.inr.inj ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))
    have len := length_words h hx₀
    rw [← hN, k₁_eq_sum] at len
    have b := typical_bounds h hn
    have hl := h.l₁_le
    have hT := h.T_large
    rw [ndef, card_inner]
    omega
  have main := variance_le_quietWords c D K.l₁ defects fun w ↦ g (List.ofFn w)
  rw [← hO] at main
  have inj : Set.InjOn (List.ofFn : (Fin N → Bool ⊕ A) → List (Bool ⊕ A)) O :=
    fun _ _ _ _ e ↦ List.ofFn_injective e
  have card : (K.words n).card = O.card := by rw [img, card_image_of_injOn inj]
  have sums : ∀ f : List (Bool ⊕ A) → ℝ, ∑ x ∈ K.words n, f x = ∑ w ∈ O, f (List.ofFn w) := by
    intro f
    rw [img, sum_image inj]
  have eF : K.F g n = (∑ w ∈ O, g (List.ofFn w)) / O.card := by
    unfold F
    rw [sums, card]
  have moves : ∑ p ∈ adjacent N, ∑ w ∈ O with w ∘ Equiv.swap p.1 p.2 ∈ O,
        (g (List.ofFn w) - g (List.ofFn (w ∘ Equiv.swap p.1 p.2))) ^ 2 ≤
      ∑ x ∈ K.words n, K.swapSum g n x := by
    rw [sums]
    simp only [sum_filter, swapSum]
    rw [sum_comm]
    refine sum_le_sum fun w _ ↦ ?_
    set q : ℕ → ℝ := fun i ↦ if swapAt i (List.ofFn w) ∈ K.words n then
      (g (List.ofFn w) - g (swapAt i (List.ofFn w))) ^ 2 else 0 with hq
    have q0 : ∀ i, 0 ≤ q i := by
      intro i
      rw [hq]
      dsimp only
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have e : ∀ p ∈ adjacent N, (if w ∘ Equiv.swap p.1 p.2 ∈ O then
        (g (List.ofFn w) - g (List.ofFn (w ∘ Equiv.swap p.1 p.2))) ^ 2 else 0) = q (p.1 : ℕ) := by
      intro p hp
      have hp' : (p.2 : ℕ) = p.1 + 1 := (mem_filter.1 hp).2
      rw [hq]
      dsimp only
      rw [swapAt_ofFn w p.1 p.2 hp']
      exact if_congr (memO _) rfl rfl
    rw [sum_congr rfl e, ← sum_image (f := q) (g := fun p : Fin N × Fin N ↦ (p.1 : ℕ))]
    · refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ q0 i
      obtain ⟨p, -, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (lt_of_lt_of_le p.1.isLt NT)
    · intro p hp p' hp' e
      have h1 : (p.2 : ℕ) = p.1 + 1 := (mem_filter.1 hp).2
      have h2 : (p'.2 : ℕ) = p'.1 + 1 := (mem_filter.1 hp').2
      dsimp only at e
      exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
  have Opos : (0 : ℝ) < O.card := by
    rw [← card]
    exact_mod_cast cpos
  have S0 : 0 ≤ ∑ x ∈ K.words n, K.swapSum g n x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold V
  rw [sums, eF, card, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (main.trans ?_) Opos.le
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast NT) 7) (by norm_num)) moves ?_ (by positivity)
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The mean of `g` under the law of the words. -/
noncomputable def wordMean (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) : ℝ :=
  ∑ n, K.law n * K.F g n

/-- The variance of `g` under the law of the words. -/
noncomputable def wordVar (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) : ℝ :=
  ∑ n, K.law n * ((∑ x ∈ K.words n, (g x - K.wordMean g) ^ 2) / (K.words n).card)

/-- The energy of `g` for the local moves, over the typical words. -/
noncomputable def wordEnergy (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) : ℝ :=
  ∑ n ∈ K.typical, K.law n *
    ((∑ x ∈ K.words n, (K.swapSum g n x + ∑ i ∈ range K.T, (g x - g (K.repl i x)) ^ 2))
      / (K.words n).card)

/-- **Lemma 5: words with quiet ends.** -/
theorem variance_words_le (h1 : Real.exp (1 - K.T / 250) ≤ 1 / 2)
    (h2 : (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) ≤ 1 / 2)
    (g : List (Bool ⊕ A) → ℝ) (lo hi : ℝ) (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    K.wordVar g ≤ 2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * K.wordEnergy g
      + (4 * Real.exp (1 - K.T / 250) + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000)))
        * (hi - lo) ^ 2 := by
  classical
  set G := K.typical with hG
  have hT := h.T_large
  have T1 : (1 : ℝ) ≤ K.T := by exact_mod_cast (show 1 ≤ K.T by omega)
  set O := hi - lo with hO
  have lohi : lo ≤ hi := (hg []).1.trans (hg []).2
  have lprob := law_isProbability h
  have l0 := law_nonneg h
  have nonempty : ∀ n, K.law n ≠ 0 → 0 < (K.words n).card := by
    intro n hn
    refine Nat.pos_of_ne_zero fun c ↦ hn ?_
    unfold law
    rw [exact_eq_card h n, c, Nat.cast_zero, mul_zero, zero_mul, zero_div]
  have Fb : ∀ n, 0 < (K.words n).card → lo ≤ K.F g n ∧ K.F g n ≤ hi := by
    intro n hn
    have c : (0 : ℝ) < (K.words n).card := by exact_mod_cast hn
    unfold F
    rw [le_div_iff₀ c, div_le_iff₀ c, mul_comm lo, mul_comm hi, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact ⟨card_nsmul_le_sum _ _ _ fun x _ ↦ (hg x).1,
      sum_le_card_nsmul _ _ _ fun x _ ↦ (hg x).2⟩
  set F' : (A → Fin (K.T + 1)) → ℝ := fun n ↦ if 0 < (K.words n).card then K.F g n else lo with hF'
  have F'b : ∀ n, lo ≤ F' n ∧ F' n ≤ hi := by
    intro n
    rw [hF']
    dsimp only
    split_ifs with c
    · exact Fb n c
    · exact ⟨le_rfl, lohi⟩
  have lawF : ∀ n, K.law n * F' n = K.law n * K.F g n := by
    intro n
    by_cases c : K.law n = 0
    · rw [c, zero_mul, zero_mul]
    · rw [hF']
      dsimp only
      rw [if_pos (nonempty n c)]
  have emean : mean K.law F' = K.wordMean g := sum_congr rfl fun n _ ↦ lawF n
  have split : K.wordVar g = ∑ n, K.law n * K.V g n + variance K.law F' := by
    unfold wordVar variance
    rw [← sum_add_distrib, emean]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases c : K.law n = 0
    · rw [c, zero_mul, zero_mul, zero_mul, add_zero]
    have cp := nonempty n c
    have c' : (0 : ℝ) < (K.words n).card := by exact_mod_cast cp
    have eF' : F' n = K.F g n := if_pos cp
    rw [eF', ← mul_add]
    congr 1
    have e : ∑ x ∈ K.words n, (g x - K.wordMean g) ^ 2 =
        ∑ x ∈ K.words n, (g x - K.F g n) ^ 2 +
          (K.words n).card * (K.F g n - K.wordMean g) ^ 2 := by
      have z : ∑ x ∈ K.words n, (g x - K.F g n) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        unfold F
        field_simp
        ring
      have : ∀ x, (g x - K.wordMean g) ^ 2 = (g x - K.F g n) ^ 2 +
          (2 * (K.F g n - K.wordMean g)) * (g x - K.F g n) + (K.F g n - K.wordMean g) ^ 2 :=
        fun x ↦ by ring
      rw [sum_congr rfl fun x _ ↦ this x, sum_add_distrib, sum_add_distrib, ← mul_sum, z,
        mul_zero, add_zero, sum_const, nsmul_eq_mul]
    unfold V
    rw [e, add_div, mul_div_cancel_left₀ _ c'.ne']
  -- the variances inside
  have Vle : ∀ n, 0 < (K.words n).card → K.V g n ≤ O ^ 2 := by
    intro n cp
    have c' : (0 : ℝ) < (K.words n).card := by exact_mod_cast cp
    unfold V
    rw [div_le_iff₀ c', mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ ↦ sq_le_sq' ?_ ?_ <;>
      linarith [(hg x).1, (hg x).2, (Fb n cp).1, (Fb n cp).2]
  set W : ℝ := ∑ n ∈ G, K.law n * K.V g n with hW
  have W0 : 0 ≤ W := sum_nonneg fun n _ ↦ mul_nonneg (l0 n) (V_nonneg g n)
  have μc : ∑ n ∈ Gᶜ, K.law n ≤ (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) := by
    have t := sum_exact_untypical h
    have le0 : K.exact K.none0 ≤ ∑ n, K.exact n :=
      single_le_sum (fun n _ ↦ exact_nonneg h n) (mem_univ _)
    unfold law
    rw [← sum_div, div_le_iff₀ (sum_exact_pos h), mul_comm]
    exact t.trans (mul_le_mul_of_nonneg_right le0 (by positivity))
  have inside : ∑ n, K.law n * K.V g n ≤
      W + (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) * O ^ 2 := by
    rw [← sum_add_sum_compl G]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right μc (sq_nonneg _)))
    rw [sum_mul]
    refine sum_le_sum fun n _ ↦ ?_
    by_cases c : K.law n = 0
    · rw [c, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (Vle n (nonempty n c)) (l0 n)
  -- the numbers of defects
  have law' := variance_law_le h h1 h2 F' lo hi F'b
  set Ea : ℝ := ∑ n ∈ G, ∑ a, K.law n * K.E g a n with hEa
  have Ea0 : 0 ≤ Ea := sum_nonneg fun n _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (l0 n) (E_nonneg g a n)
  -- reindexing by the word with one more defect
  have re : ∀ (a : A) (q : (A → Fin (K.T + 1)) → ℝ), (∀ m, 0 ≤ q m) →
      ∑ n ∈ G with up n a ∈ G, q (up n a) ≤ ∑ m ∈ G with 0 < (m a : ℕ), q m := by
    intro a q q0
    have inj : Set.InjOn (fun n : A → Fin (K.T + 1) ↦ up n a) ↑(G.filter fun n ↦ up n a ∈ G) := by
      intro n hn n' hn' e
      rw [mem_coe, mem_filter] at hn hn'
      have h3 := lt_of_mem_typical h hn.1 a
      have h4 := lt_of_mem_typical h hn'.1 a
      have := congrArg (fun m ↦ down m a) e
      simpa only [down_up h3, down_up h4] using this
    rw [← sum_image (f := q) inj]
    refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ q0 m
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
    rw [mem_filter] at hn ⊢
    exact ⟨hn.2, by rw [up_same (lt_of_mem_typical h hn.1 a)]; omega⟩
  have good : ∑ n ∈ G, ∑ a with up n a ∈ G, K.law n * K.birth a n * (F' (up n a) - F' n) ^ 2 ≤
      3 * 200 ^ K.l * ((K.T : ℝ) / 200 * W + Ea + K.T / 1000 * W) := by
    have each : ∀ n ∈ G, ∀ a, up n a ∈ G →
        K.law n * K.birth a n * (F' (up n a) - F' n) ^ 2 ≤
          3 * 200 ^ K.l * (K.law (up n a) * ((up n a a : ℕ) : ℝ) * K.V g (up n a)
            + K.law (up n a) * K.E g a (up n a)
            + K.law n * K.V g n * (K.T * K.p a * 4 ^ K.t a)) := by
      intro n hn a hu
      have ha := lt_of_mem_typical h hn a
      have c1 := card_words_pos h hn
      have c2 := card_words_pos h hu
      have e1 : F' (up n a) = K.F g (up n a) := if_pos c2
      have e2 : F' n = K.F g n := if_pos c1
      rw [e1, e2]
      have s := sq_F_sub_le h g ha hn hu
      have b := law_balance h ha hn hu
      have d := birth_mul_density h ha hn hu
      set B : ℝ := K.T * (K.words n).card / (((n a : ℕ) + 1) * (K.words (up n a)).card) with hB
      have m0 : 0 ≤ K.law n * K.birth a n := mul_nonneg (l0 n) (birth_nonneg h a n)
      have na : ((up n a a : ℕ) : ℝ) = (n a : ℕ) + 1 := by
        rw [up_same ha]
        push_cast
        ring
      have npos : (0 : ℝ) < (n a : ℕ) + 1 := by positivity
      have s' : (K.F g (up n a) - K.F g n) ^ 2 ≤
          3 * 200 ^ K.l * (K.V g (up n a) + K.E g a (up n a) / ((n a : ℕ) + 1) + B * K.V g n) := by
        refine s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (h.w_le a)) (by norm_num)) ?_)
        refine add_nonneg (add_nonneg (V_nonneg g _) (div_nonneg (E_nonneg g a _) npos.le))
          (mul_nonneg ?_ (V_nonneg g _))
        rw [hB]
        positivity
      refine (mul_le_mul_of_nonneg_left s' m0).trans ?_
      have t3 : K.law n * K.birth a n * (B * K.V g n) ≤
          K.law n * K.V g n * (K.T * K.p a * 4 ^ K.t a) := by
        have := mul_le_mul_of_nonneg_left d (mul_nonneg (l0 n) (V_nonneg g n))
        calc K.law n * K.birth a n * (B * K.V g n)
            = K.law n * K.V g n * (K.birth a n * B) := by ring
          _ ≤ _ := this
      have t2 : K.law n * K.birth a n * (K.E g a (up n a) / ((n a : ℕ) + 1)) =
          K.law (up n a) * K.E g a (up n a) := by
        rw [b]
        field_simp
      have t1 : K.law n * K.birth a n * K.V g (up n a) =
          K.law (up n a) * ((up n a a : ℕ) : ℝ) * K.V g (up n a) := by
        rw [b, na]
      calc K.law n * K.birth a n * (3 * 200 ^ K.l * (K.V g (up n a)
              + K.E g a (up n a) / ((n a : ℕ) + 1) + B * K.V g n))
          = 3 * 200 ^ K.l * (K.law n * K.birth a n * K.V g (up n a)
              + K.law n * K.birth a n * (K.E g a (up n a) / ((n a : ℕ) + 1))
              + K.law n * K.birth a n * (B * K.V g n)) := by ring
        _ ≤ _ := by
            rw [t1, t2]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl t3) (by positivity)
    refine (sum_le_sum fun n hn ↦ sum_le_sum fun a ha ↦
      each n hn a (mem_filter.1 ha).2).trans ?_
    simp only [← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
    · set q : A → (A → Fin (K.T + 1)) → ℝ := fun a m ↦ K.law m * ((m a : ℕ) : ℝ) * K.V g m with hq
      have q0 : ∀ a m, 0 ≤ q a m := fun a m ↦
        mul_nonneg (mul_nonneg (l0 m) (Nat.cast_nonneg _)) (V_nonneg g m)
      have sw : ∑ n ∈ G, ∑ a with up n a ∈ G, q a (up n a) =
          ∑ a, ∑ n ∈ G with up n a ∈ G, q a (up n a) := by
        simp only [sum_filter]
        exact sum_comm
      change ∑ n ∈ G, ∑ a with up n a ∈ G, q a (up n a) ≤ _
      rw [sw]
      refine (sum_le_sum fun a _ ↦ (re a (q a) (q0 a)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦ q0 a m)).trans ?_
      rw [sum_comm, hW, mul_sum]
      refine sum_le_sum fun m hm ↦ ?_
      rw [hq]
      dsimp only
      rw [← sum_mul, ← mul_sum, mul_right_comm, mul_comm ((K.T : ℝ) / 200)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (l0 m) (V_nonneg g m))
      have hs : K.size m ≤ K.M := by simpa [hG, typical] using hm
      have h3 : ∑ a, (m a : ℕ) ≤ K.M :=
        (sum_le_sum fun a _ ↦ Nat.le_mul_of_pos_right _ (h.w_pos a)).trans hs
      have h4 : 200 * K.M ≤ K.T := Nat.mul_div_le _ _
      have h5 : ((200 * ∑ a, (m a : ℕ) : ℕ) : ℝ) ≤ K.T := by exact_mod_cast (by omega)
      rw [Nat.cast_mul, Nat.cast_sum] at h5
      push_cast at h5
      linarith
    · set q : A → (A → Fin (K.T + 1)) → ℝ := fun a m ↦ K.law m * K.E g a m with hq
      have q0 : ∀ a m, 0 ≤ q a m := fun a m ↦ mul_nonneg (l0 m) (E_nonneg g a m)
      have sw : ∑ n ∈ G, ∑ a with up n a ∈ G, q a (up n a) =
          ∑ a, ∑ n ∈ G with up n a ∈ G, q a (up n a) := by
        simp only [sum_filter]
        exact sum_comm
      change ∑ n ∈ G, ∑ a with up n a ∈ G, q a (up n a) ≤ _
      rw [sw]
      refine (sum_le_sum fun a _ ↦ (re a (q a) (q0 a)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦ q0 a m)).trans ?_
      rw [sum_comm]
    · rw [hW, mul_sum]
      refine sum_le_sum fun n _ ↦ ?_
      have le : ∑ a with up n a ∈ G, K.T * K.p a * 4 ^ K.t a ≤ (K.T : ℝ) / 1000 := by
        have t0 : ∀ a, 0 ≤ (K.T : ℝ) * K.p a * 4 ^ K.t a := fun a ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.p_pos a).le) (by positivity)
        refine (sum_le_univ_sum_of_nonneg t0).trans ?_
        have e : ∀ a, (K.T : ℝ) * K.p a * 4 ^ K.t a ≤
            K.T * (K.p a * Real.exp (30 * K.w a)) := by
          intro a
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h.p_pos a).le)
            (Nat.cast_nonneg _)
          have e4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.exp_one_gt_d9
            have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]
              norm_num
            rw [e]
            nlinarith
          refine (pow_le_pow_left₀ (by norm_num) e4 _).trans ?_
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have t2 : (K.t a : ℝ) ≤ 2 * K.w a := by exact_mod_cast h.t_le a
          have w0 : (0 : ℝ) ≤ K.w a := Nat.cast_nonneg _
          linarith
        refine (sum_le_sum fun a _ ↦ e a).trans ?_
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
      rw [mul_comm ((K.T : ℝ) / 1000)]
      exact mul_le_mul_of_nonneg_left le (mul_nonneg (l0 n) (V_nonneg g n))
  -- the energies
  set S : ℝ := ∑ n ∈ G, K.law n * ((∑ x ∈ K.words n, K.swapSum g n x) / (K.words n).card) with hS
  set R : ℝ := ∑ n ∈ G, K.law n *
    ((∑ x ∈ K.words n, ∑ i ∈ range K.T, (g x - g (K.repl i x)) ^ 2) / (K.words n).card) with hR
  have eSR : K.wordEnergy g = S + R := by
    unfold wordEnergy
    rw [hS, hR, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [sum_add_distrib, add_div, mul_add]
  have S0 : 0 ≤ S := sum_nonneg fun n _ ↦ mul_nonneg (l0 n) (div_nonneg
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
  have R0 : 0 ≤ R := sum_nonneg fun n _ ↦ mul_nonneg (l0 n) (div_nonneg
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
  have WS : W ≤ 72 * (K.T : ℝ) ^ 7 * S := by
    rw [hW, hS, mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (V_le h g hn) (l0 n)
  have ER : Ea ≤ R := by
    refine sum_le_sum fun n _ ↦ ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (l0 n)
    unfold E
    rw [← sum_div, sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (Nat.cast_nonneg _)
    have disj : (↑(univ : Finset A) : Set A).PairwiseDisjoint fun a ↦
        letterPlaces x (.inr a : Bool ⊕ A) := by
      intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro i h3 h4
      have := (mem_filter.1 h3).2.symm.trans (mem_filter.1 h4).2
      exact hab (Sum.inr.inj (Option.some.inj this))
    rw [← sum_biUnion disj]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    obtain ⟨a, -, hia⟩ := mem_biUnion.1 hi
    exact mem_range.2 (lt_of_lt_of_le (mem_range.1 (mem_filter.1 hia).1) (length_words_le h hx))
  have T7 : (1 : ℝ) ≤ (K.T : ℝ) ^ 7 := one_le_pow₀ T1
  have T8 : (K.T : ℝ) ^ 8 = K.T * (K.T : ℝ) ^ 7 := by ring
  have final0 : W + 8 * (3 * ((K.T : ℝ) / 200 * W + Ea + K.T / 1000 * W)) ≤
      2000 * (K.T : ℝ) ^ 8 * (S + R) := by
    have a1 : W + 8 * (3 * ((K.T : ℝ) / 200 * W + Ea + K.T / 1000 * W)) ≤
        2 * K.T * W + 24 * R := by
      have := mul_le_mul_of_nonneg_right T1 W0
      have := mul_nonneg (Nat.cast_nonneg K.T : (0 : ℝ) ≤ K.T) W0
      linarith
    have a2 : 2 * (K.T : ℝ) * W ≤ 2000 * (K.T : ℝ) ^ 8 * S := by
      have h3 := mul_le_mul_of_nonneg_left WS (show (0 : ℝ) ≤ 2 * K.T by positivity)
      refine h3.trans ?_
      rw [T8]
      have : 0 ≤ (K.T : ℝ) * (K.T : ℝ) ^ 7 * S :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) S0
      nlinarith
    have a3 : 24 * R ≤ 2000 * (K.T : ℝ) ^ 8 * R := by
      refine mul_le_mul_of_nonneg_right ?_ R0
      have : (1 : ℝ) ≤ (K.T : ℝ) ^ 8 := one_le_pow₀ T1
      linarith
    linarith
  have M1 : (1 : ℝ) ≤ 200 ^ K.l := one_le_pow₀ (by norm_num)
  have final : W + 8 * (3 * 200 ^ K.l * ((K.T : ℝ) / 200 * W + Ea + K.T / 1000 * W)) ≤
      2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * (S + R) := by
    have m := mul_le_mul_of_nonneg_left final0 (zero_le_one.trans M1)
    have w := mul_le_mul_of_nonneg_right M1 W0
    linarith
  rw [split, eSR]
  linarith

end Kinds

end ColdIsing.Words

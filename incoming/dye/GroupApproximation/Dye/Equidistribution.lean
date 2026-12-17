import GroupApproximation.Dye.Fibres
import GroupApproximation.Dye.Model

/-!
# Positions and types are equally distributed

Let `T` be a transformation with types, for run lengths `2 ^ R t` with `R t + t < R (t + 1)`.  The
types of level `i` are equally distributed (`TypeModel.measureReal_typ_eq`).  More is true: a
`T`-invariant set is independent of the pair (position in the tile of size `2 ^ n`, type of level
`i`), if `n ≤ R (2 ^ (i + 1))` (`TypeModel.measureReal_inter_eq_mul`).  Both follow by counting on
the tiles of size `2 ^ R (2 ^ (i + 2))`, on which the type of level `i + 1` is constant.
-/

open Finset MeasureTheory

namespace NoQuantitativeDye

/-- In a tile every pair of a position modulo `2 ^ n` and a number in a later window occurs equally
often. -/
theorem cnt_mod_window {n r i N p l : ℕ} (hnr : n ≤ r) (hN : r + i ≤ N) (hp : p < 2 ^ n)
    (hl : l < 2 ^ i) :
    cnt (2 ^ N) (fun q ↦ q % 2 ^ n = p ∧ q / 2 ^ r % 2 ^ i = l) = 2 ^ (N - (n + i)) := by
  have h := card_fibre (g := 2 ^ (r - n)) (Nat.two_pow_pos _) hp hl (2 ^ (N - (r + i)))
  have e1 : 2 ^ n * 2 ^ (r - n) = 2 ^ r := by rw [← pow_add, Nat.add_sub_cancel' hnr]
  have e2 : 2 ^ r * (2 ^ i * 2 ^ (N - (r + i))) = 2 ^ N := by
    rw [← pow_add, ← pow_add]
    exact congrArg (fun x ↦ 2 ^ x) (by omega)
  have e3 : 2 ^ (r - n) * 2 ^ (N - (r + i)) = 2 ^ (N - (n + i)) := by
    rw [← pow_add]
    exact congrArg (fun x ↦ 2 ^ x) (by omega)
  rw [e1, e2, e3] at h
  exact (cnt_eq_card _ _).trans h

theorem strictMono_of_gap {R : ℕ → ℕ} (hR : ∀ t, R t + t < R (t + 1)) : StrictMono R :=
  strictMono_nat_of_lt_succ fun t ↦ (Nat.le_add_right _ _).trans_lt (hR t)

/-- A window of level `i` ends before the first place for level `i + 1`. -/
theorem place_add_le {R : ℕ → ℕ} (hR : ∀ t, R t + t < R (t + 1)) {i k : ℕ} (hk : k < 2 ^ (i + 1)) :
    R (2 ^ (i + 1) + k) + i ≤ R (2 ^ (i + 1 + 1)) := by
  have h1 := hR (2 ^ (i + 1) + k)
  have h2 : R (2 ^ (i + 1) + k + 1) ≤ R (2 ^ (i + 1 + 1)) :=
    (strictMono_of_gap hR).monotone (by rw [pow_succ 2 (i + 1)]; omega)
  have h3 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  omega

/-- An invariant set contains the whole orbit of each of its points. -/
theorem iterate_mem_iff {Z : Type*} {f : Z → Z} {E : Set Z} (hE : f ⁻¹' E = E) (q : ℕ) (z : Z) :
    f^[q] z ∈ E ↔ z ∈ E := by
  induction q with
  | zero => exact Iff.rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact (Set.ext_iff.1 hE (f^[q] z)).trans ih

namespace TypeModel

variable {R : ℕ → ℕ} (M : TypeModel R) (hR : ∀ t, R t + t < R (t + 1))

include hR

/-- **Equidistribution.**  In a `T`-invariant set all pairs of a position in the tile of size
`2 ^ n` and a type of level `i` have the same measure. -/
theorem measureReal_inter_pos_typ {E : Set M.Y} (hE : MeasurableSet E) (hTE : M.T ⁻¹' E = E)
    {n i p l : ℕ} (hn : n ≤ R (2 ^ (i + 1))) (hp : p < 2 ^ n) (hl : l < 2 ^ i) :
    M.ν.real (E ∩ {y | pos n (M.π y) = p ∧ M.typ i y = l}) = (1 / 2) ^ (n + i) * M.ν.real E := by
  obtain ⟨N, hN⟩ : ∃ N, N = R (2 ^ (i + 1 + 1)) := ⟨_, rfl⟩
  have hms : MeasurableSet {y | pos n (M.π y) = p ∧ M.typ i y = l} :=
    (((measurable_pos n).comp M.measurable_π) (measurableSet_singleton p)).inter
      (M.measurable_typ i (measurableSet_singleton l))
  refine measureReal_eq_of_tower M.mp M.measurable_π M.π_T N (hE.inter hms) hE (by positivity) ?_
  filter_upwards [M.ae_good] with z hz h0
  by_cases hzE : z ∈ E
  · have hw : R (2 ^ (i + 1) + M.typ (i + 1) z) + i ≤ N := by
      rw [hN]
      exact place_add_le hR (M.typ_lt _ z)
    have hr : n ≤ R (2 ^ (i + 1) + M.typ (i + 1) z) :=
      hn.trans ((strictMono_of_gap hR).monotone (Nat.le_add_right _ _))
    have hnN : n ≤ N := by omega
    have h1 : cnt (2 ^ N) (fun q ↦ M.T^[q] z ∈ E ∩ {y | pos n (M.π y) = p ∧ M.typ i y = l}) =
        2 ^ (N - (n + i)) := by
      rw [← cnt_mod_window hr hw hp hl]
      refine cnt_congr fun q hq ↦ ?_
      have h2 : M.typ (i + 1) (M.T^[q] z) = M.typ (i + 1) z :=
        hz.typ_block (by rwa [← hN, h0, zero_add])
      have h3 : M.typ i (M.T^[q] z) =
          q / 2 ^ R (2 ^ (i + 1) + M.typ (i + 1) z) % 2 ^ i := by
        rw [(hz.iterate q).typ_eq i, h2, map_iterate M.T M.π_T, win_add_of_base hw h0]
      have h4 : pos n (M.π (M.T^[q] z)) = q % 2 ^ n := by
        rw [map_iterate M.T M.π_T, pos_add_natCast, pos_zero_of_le hnN h0, zero_add]
      rw [Set.mem_inter_iff, Set.mem_setOf_eq, h3, h4]
      exact and_iff_right ((iterate_mem_iff hTE q z).2 hzE)
    have h5 : cnt (2 ^ N) (fun q ↦ M.T^[q] z ∈ E) = 2 ^ N :=
      cnt_of_forall fun q _ ↦ (iterate_mem_iff hTE q z).2 hzE
    have h6 : (2 : ℝ) ^ N = 2 ^ (n + i) * 2 ^ (N - (n + i)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h1, h5, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h6, ← mul_assoc, ← mul_pow,
      one_div_mul_cancel (two_ne_zero' ℝ), one_pow, one_mul]
  · have h1 : cnt (2 ^ N) (fun q ↦ M.T^[q] z ∈ E ∩ {y | pos n (M.π y) = p ∧ M.typ i y = l}) = 0 :=
      cnt_of_forall_not fun q _ h ↦ hzE ((iterate_mem_iff hTE q z).1 h.1)
    have h2 : cnt (2 ^ N) (fun q ↦ M.T^[q] z ∈ E) = 0 :=
      cnt_of_forall_not fun q _ h ↦ hzE ((iterate_mem_iff hTE q z).1 h)
    rw [h1, h2, Nat.cast_zero, mul_zero]

/-- **All types of level `i` have the same measure.** -/
theorem measureReal_typ_eq {i l : ℕ} (hl : l < 2 ^ i) :
    M.ν.real {y | M.typ i y = l} = (1 / 2) ^ i := by
  have h := M.measureReal_inter_pos_typ hR MeasurableSet.univ Set.preimage_univ (n := 0)
    (Nat.zero_le _) (Nat.two_pow_pos 0) hl
  have h0 : ∀ y, pos 0 (M.π y) = 0 := fun y ↦
    Nat.lt_one_iff.1 ((pos_lt 0 (M.π y)).trans_eq (pow_zero 2))
  have hs : {y | M.typ i y = l} = {y | pos 0 (M.π y) = 0 ∧ M.typ i y = l} :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨h0 y, hy⟩, fun hy ↦ hy.2⟩
  rwa [zero_add, probReal_univ, mul_one, Set.univ_inter, ← hs] at h

/-- **A `T`-invariant set is independent of the position in a tile and the type.** -/
theorem measureReal_inter_eq_mul {E : Set M.Y} (hE : MeasurableSet E) (hTE : M.T ⁻¹' E = E)
    {n i : ℕ} (hn : n ≤ R (2 ^ (i + 1))) (G : ℕ → ℕ → Prop) :
    M.ν.real (E ∩ {y | G (pos n (M.π y)) (M.typ i y)}) =
      M.ν.real E * M.ν.real {y | G (pos n (M.π y)) (M.typ i y)} := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (ℕ × ℕ), ∀ x, x ∈ s ↔
      (x.1 < 2 ^ n ∧ x.2 < 2 ^ i) ∧ G x.1 x.2 :=
    ⟨(range (2 ^ n) ×ˢ range (2 ^ i)).filter fun x ↦ G x.1 x.2, fun x ↦ by
      rw [mem_filter, mem_product, mem_range, mem_range]⟩
  have key : ∀ F : Set M.Y, MeasurableSet F → M.T ⁻¹' F = F →
      M.ν.real (F ∩ {y | G (pos n (M.π y)) (M.typ i y)}) =
        #s * (1 / 2) ^ (n + i) * M.ν.real F := by
    intro F hF hTF
    have hset : F ∩ {y | G (pos n (M.π y)) (M.typ i y)} =
        ⋃ x ∈ s, F ∩ {y | pos n (M.π y) = x.1 ∧ M.typ i y = x.2} := by
      ext y
      rw [Set.mem_iUnion₂]
      constructor
      · intro hy
        exact ⟨(pos n (M.π y), M.typ i y), (hs _).2 ⟨⟨pos_lt _ _, M.typ_lt _ _⟩, hy.2⟩,
          hy.1, rfl, rfl⟩
      · rintro ⟨x, hx, hy, h1, h2⟩
        refine ⟨hy, ?_⟩
        rw [Set.mem_setOf_eq, h1, h2]
        exact ((hs x).1 hx).2
    have hdis : Set.PairwiseDisjoint (↑s : Set (ℕ × ℕ))
        fun x : ℕ × ℕ ↦ F ∩ {y | pos n (M.π y) = x.1 ∧ M.typ i y = x.2} :=
      fun x _ x' _ hne ↦ Set.disjoint_left.2 fun y h h' ↦
        hne (Prod.ext (h.2.1.symm.trans h'.2.1) (h.2.2.symm.trans h'.2.2))
    have hms : ∀ x ∈ s, MeasurableSet (F ∩ {y | pos n (M.π y) = x.1 ∧ M.typ i y = x.2}) :=
      fun x _ ↦ hF.inter
        ((((measurable_pos n).comp M.measurable_π) (measurableSet_singleton x.1)).inter
          (M.measurable_typ i (measurableSet_singleton x.2)))
    have hval : ∀ x ∈ s, M.ν.real (F ∩ {y | pos n (M.π y) = x.1 ∧ M.typ i y = x.2}) =
        (1 / 2) ^ (n + i) * M.ν.real F := fun x hx ↦ by
      have h1 := ((hs x).1 hx).1
      exact M.measureReal_inter_pos_typ hR hF hTF hn h1.1 h1.2
    rw [hset, measureReal_biUnion_finset (μ := M.ν) hdis hms, sum_congr rfl hval, sum_const,
      nsmul_eq_mul, mul_assoc]
  have h1 := key E hE hTE
  have h2 := key Set.univ MeasurableSet.univ Set.preimage_univ
  rw [Set.univ_inter, probReal_univ, mul_one] at h2
  rw [h1, h2, mul_comm]

end TypeModel

end NoQuantitativeDye

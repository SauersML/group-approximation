/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Defect
public import ColdIsingBox.Words.Letters

/-!
# The strip model of the defect blocks (P7 S1–S3, S5)

A defect block of duration `n` is written as `n` strips: a sign, `n - 2` strips which carry the
block and their position, and a sign.  The first inner strip carries the weight, the size and
the rest of the displacement.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

/-- The constants of the block model. -/
structure Par where
  r : ℕ
  N₀ : ℕ
  s : ℤ
  Q₀ : Finset (Contours.Site 2)
  H : ℕ
  L : ℕ
  M : ℕ
  rm : ℕ
  ρ₀ : ℕ
  β : ℝ
  c : ℝ
  room : 7 ≤ r
  load : 108 ≤ N₀

namespace Par

variable (P : Par)

/-- The factor between excess and size. -/
def Kc : ℕ := 200 * P.r + 1000

/-- A block with decorations. -/
abbrev DBlock : Type := Block P.r P.N₀ P.s × Finset (Finset (Cell 2))

variable {P}

/-- It is a defect block. -/
def Defect (p : P.DBlock) : Prop := p.1.IsDefect p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c

/-- The size of a decorated block. -/
noncomputable def size (p : P.DBlock) : ℕ := P.Kc * (p.1.ex p.2).toNat

/-- The last step of a block. -/
noncomputable def e₂ (B : Block P.r P.N₀ P.s) : ℤ :=
  if AtTime P.s B.b (B.n - 1) (B.v - 1) then 1 else -1

theorem e₂_cases (B : Block P.r P.N₀ P.s) : P.e₂ B = 1 ∨ P.e₂ B = -1 := by
  unfold e₂
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## The size of a defect -/

variable {p : P.DBlock}

theorem one_le_ex (h : P.Defect p) : 1 ≤ p.1.ex p.2 :=
  p.1.one_le_ex P.load h.long h.nc

theorem cast_size (h : P.Defect p) : (P.size p : ℤ) = P.Kc * p.1.ex p.2 := by
  have := one_le_ex h
  unfold size
  rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]

theorem total_le (h : P.Defect p) :
    (p.1.n : ℤ) ≤ (38 * P.r + 201) * p.1.ex p.2 ∧
      |p.1.v| ≤ 2 * p.1.ex p.2 + 3 * p.1.n ∧
      p.1.exc + p.1.n + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) ≤ (38 * P.r + 202) * p.1.ex p.2 := by
  have a := p.1.dur_le_ex P.load h.long h.nc
  have b := abs_disp_le p.1
  rw [h.u0, sub_zero] at b
  have c := p.1.exc_nonneg
  have e : p.1.ex p.2 = p.1.exc + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) := rfl
  have z : (0 : ℤ) ≤ ((∑ R ∈ p.2, R.card : ℕ) : ℤ) := Nat.cast_nonneg _
  refine ⟨a, by omega, ?_⟩
  rw [show (38 * (P.r : ℤ) + 202) * p.1.ex p.2 =
    (38 * P.r + 201) * p.1.ex p.2 + p.1.ex p.2 by ring]
  omega

theorem n_add_le_size (h : P.Defect p) :
    p.1.n + (|p.1.v| + 2) ≤ (P.size p : ℤ) := by
  obtain ⟨a, b, -⟩ := total_le h
  have o := one_le_ex h
  rw [cast_size h]
  have k : (P.Kc : ℤ) = 200 * P.r + 1000 := by
    unfold Kc
    push_cast
    ring
  have r0 : (0 : ℤ) ≤ P.r := Nat.cast_nonneg _
  rw [k]
  nlinarith

theorem two_r_lt (h : P.Defect p) : 2 * P.r < p.1.n := by
  by_contra short
  have room := P.room
  have zero : p.1.exc = 0 := by
    unfold Block.exc
    refine sum_eq_zero fun i hi ↦ ?_
    rw [mem_range] at hi
    by_cases a : i < P.r
    · exact p.1.clear_start.straight _ (by omega) (by omega)
    · exact p.1.clear_end.straight _ (by omega) (by omega)
  have none : p.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun R hR ↦ ?_
    have d := h.dec R hR
    rcases R.eq_empty_or_nonempty with e | ⟨w, hw⟩
    · have z : nR P.rm P.N₀ p.1.b R = 0 := by
        have a : relPlaq P.rm R p.1.b = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
          obtain ⟨-, -, -, -, w, hw, -⟩ := hq
          rw [e] at hw
          exact notMem_empty w hw
        have b : relBig P.N₀ R (Groups.plaqs p.1.b) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
          have m := hq.1
          rw [e] at m
          exact notMem_empty _ m
        unfold nR
        rw [a, b, Set.ncard_empty, Set.ncard_empty]
      have := d.relevant
      omega
    · have := d.inside w hw
      omega
  have o := one_le_ex h
  have : p.1.ex p.2 = 0 := by
    unfold Block.ex
    rw [zero, none]
    simp
  omega

theorem n_le (h : P.Defect p) : p.1.n ≤ P.size p := by
  have := n_add_le_size h
  have := abs_nonneg p.1.v
  omega

theorem three_le (h : P.Defect p) : 3 ≤ p.1.n := by
  have := two_r_lt h
  have := P.room
  omega

/-! ## Finiteness and count -/

/-- The count of defects: the constant depends on `rm` only. -/
theorem card_le_of_total {c₁ : ℝ}
    (count : ∀ (r N₀ : ℕ) (s : ℤ) (Q₀ : Finset (Contours.Site 2)) (H L M ρ₀ : ℕ) (β c : ℝ)
      (E : ℕ) (𝔅 : Finset (Block r N₀ s × Finset (Finset (Cell 2)))),
      (∀ p ∈ 𝔅, p.1.IsDefect p.2 Q₀ H L M P.rm ρ₀ β c ∧
        p.1.exc + p.1.n + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) ≤ E) →
          (𝔅.card : ℝ) ≤ 2 * Real.exp (c₁ * (E + 1)))
    (e : ℕ) (𝔅 : Finset P.DBlock) (h : ∀ p ∈ 𝔅, P.Defect p ∧ p.1.ex p.2 ≤ e) :
    (𝔅.card : ℝ) ≤ 2 * Real.exp (c₁ * (((38 * P.r + 202) * e : ℕ) + 1)) := by
  refine count P.r P.N₀ P.s P.Q₀ P.H P.L P.M P.ρ₀ P.β P.c ((38 * P.r + 202) * e) 𝔅
    fun p hp ↦ ?_
  obtain ⟨d, le⟩ := h p hp
  refine ⟨d, (total_le d).2.2.trans ?_⟩
  rw [Nat.cast_mul]
  push_cast
  exact mul_le_mul_of_nonneg_left le (by positivity)

variable (P)

/-- The defects of size at most `l`. -/
def small (l : ℕ) : Set P.DBlock := {p | P.Defect p ∧ P.size p ≤ l}

theorem finite_small (l : ℕ) : (P.small l).Finite := by
  obtain ⟨c₁, -, count⟩ := exists_card_defects P.rm
  by_contra inf
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.exp (c₁ * (((38 * P.r + 202) * l : ℕ) + 1)))
  obtain ⟨𝔅, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf N
  have le := card_le_of_total (P := P) count l 𝔅 fun p hp ↦ by
    obtain ⟨d, sl⟩ := sub (mem_coe.2 hp)
    refine ⟨d, ?_⟩
    have o := one_le_ex d
    have c := cast_size d
    have k : (1 : ℤ) ≤ P.Kc := by
      unfold Kc
      push_cast
      omega
    have : p.1.ex p.2 ≤ P.Kc * p.1.ex p.2 := le_mul_of_one_le_left (by omega) k
    omega
  rw [card] at le
  linarith

/-- The type of the defects of size at most `l`. -/
abbrev Small (l : ℕ) : Type := ↥(P.finite_small l).toFinset

variable {P}

variable {l : ℕ}

theorem Small.spec (x : P.Small l) : P.Defect x.1 ∧ P.size x.1 ≤ l :=
  (P.finite_small l).mem_toFinset.1 x.2

theorem Small.n_le (x : P.Small l) : x.1.1.n ≤ l :=
  (Par.n_le x.spec.1).trans x.spec.2

/-! ## The strips -/

variable (P)

/-- The block and the position of an inner strip. -/
abbrev Tau (l : ℕ) : Type := P.Small l × Fin l

variable {P}

/-- The inner strips of a block. -/
noncomputable def inner (x : P.Small l) : List (Bool ⊕ P.Tau l) :=
  (List.finRange (x.1.1.n - 2)).map fun j ↦
    .inr (x, ⟨j.1 + 1, by
      have := x.n_le
      omega⟩)

/-- The word of a block. -/
noncomputable def code (x : P.Small l) : List (Bool ⊕ P.Tau l) :=
  .inl (decide (x.1.1.e = 1)) :: (inner x ++ [.inl (decide (P.e₂ x.1.1 = 1))])

variable (P)

/-- **The strip model.** -/
noncomputable def strips (l : ℕ) : Strips (P.Tau l) where
  q t := if t.2.1 = 1 then
    t.1.1.1.wt t.1.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c else 1
  sz t := if t.2.1 = 1 then P.size t.1.1 - (t.1.1.1.n - 1) else 1
  d t := if t.2.1 = 1 then t.1.1.1.v - t.1.1.1.e - P.e₂ t.1.1.1 else 0
  ok b := ∃ x : P.Small l, b = code x

variable {P}

theorem good_strips (l : ℕ) : (P.strips l).Good := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · change 0 < ite _ _ _
    split_ifs
    · exact t.1.1.1.wt_pos fun R hR ↦ (t.1.spec.1.dec R hR).pos
    · exact one_pos
  · change 1 ≤ ite _ _ _
    split_ifs
    · have := Par.n_le t.1.spec.1
      have := three_le t.1.spec.1
      omega
    · exact le_rfl
  · change |ite _ _ _| ≤ ((ite _ _ _ : ℕ) : ℤ)
    split_ifs
    · have a := n_add_le_size t.1.spec.1
      have n := Par.n_le t.1.spec.1
      have o := three_le t.1.spec.1
      have c : ((P.size t.1.1 - (t.1.1.1.n - 1) : ℕ) : ℤ) =
          P.size t.1.1 - t.1.1.1.n + 1 := by omega
      rw [c, abs_le]
      have v₁ := neg_abs_le t.1.1.1.v
      have v₂ := le_abs_self t.1.1.1.v
      rcases t.1.1.1.e_cases with e | e <;> rcases P.e₂_cases t.1.1.1 with f | f <;>
        rw [e, f] <;> omega
    · simp

theorem length_inner (x : P.Small l) : (inner x).length = x.1.1.n - 2 := by
  unfold inner
  rw [List.length_map, List.length_finRange]

theorem length_code (x : P.Small l) : (code x).length = x.1.1.n := by
  have := three_le x.spec.1
  unfold code
  rw [List.length_cons, List.length_append, length_inner, List.length_singleton]
  omega

/-- A sum over the inner strips: the first one and `1` for each of the others. -/
theorem sum_inner {α : Type*} [AddCommMonoid α] (x : P.Small l) (f : Bool ⊕ P.Tau l → α)
    (a b : α) (first : ∀ t : P.Tau l, t.1 = x → t.2.1 = 1 → f (.inr t) = a)
    (later : ∀ t : P.Tau l, t.1 = x → t.2.1 ≠ 1 → f (.inr t) = b) :
    ((inner x).map f).sum = a + (x.1.1.n - 3) • b := by
  have n3 := three_le x.spec.1
  obtain ⟨m, hm⟩ : ∃ m, x.1.1.n - 2 = m + 1 := ⟨x.1.1.n - 3, by omega⟩
  have e : ((inner x).map f).sum = ∑ j : Fin (x.1.1.n - 2),
      f (.inr (x, ⟨j.1 + 1, by
        have := x.n_le
        omega⟩)) := by
    unfold inner
    rw [List.map_map, Fin.sum_univ_def]
    rfl
  have g : ∀ j : Fin (x.1.1.n - 2), f (.inr (x, ⟨j.1 + 1, by
      have := x.n_le
      omega⟩)) = if j.1 = 0 then a else b := by
    intro j
    split_ifs with z
    · exact first _ rfl (show j.1 + 1 = 1 by omega)
    · exact later _ rfl (show j.1 + 1 ≠ 1 by omega)
  rw [e, sum_congr rfl fun j _ ↦ g j,
    Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then a else b), hm, sum_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, if_true, sum_const, card_range]
  rw [add_comm, show m = x.1.1.n - 3 by omega]

theorem disp_sign (e : ℤ) (h : e = 1 ∨ e = -1) (t : P.Tau l → ℤ) (S : Strips (P.Tau l)) :
    S.disp1 (.inl (decide (e = 1))) = e := by
  rcases h with rfl | rfl <;> rfl

theorem bsize_code (x : P.Small l) : (P.strips l).bsize (code x) = P.size x.1 := by
  have n3 := three_le x.spec.1
  have le := Par.n_le x.spec.1
  have i := sum_inner x (P.strips l).size1 (P.size x.1 - (x.1.1.n - 1)) 1
    (fun t h one ↦ by
      change ite _ _ _ = _
      rw [if_pos one, h])
    (fun t _ ne ↦ if_neg ne)
  unfold Strips.bsize code
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, i]
  simp only [Strips.size1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    smul_eq_mul, mul_one]
  omega

theorem bdisp_code (x : P.Small l) : (P.strips l).bdisp (code x) = x.1.1.v := by
  have i := sum_inner x (P.strips l).disp1 (x.1.1.v - x.1.1.e - P.e₂ x.1.1) 0
    (fun t h one ↦ by
      change ite _ _ _ = _
      rw [if_pos one, h])
    (fun t _ ne ↦ if_neg ne)
  unfold Strips.bdisp code
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, i, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil,
    disp_sign _ x.1.1.e_cases (fun _ ↦ 0), disp_sign _ (P.e₂_cases x.1.1) (fun _ ↦ 0),
    smul_zero]
  ring

theorem W_code (x : P.Small l) : (P.strips l).W (code x) =
    x.1.1.wt x.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c := by
  have n3 := three_le x.spec.1
  have i := sum_inner x (fun y ↦ Additive.ofMul ((P.strips l).weight1 y))
    (Additive.ofMul (x.1.1.wt x.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c)) 0
    (fun t h one ↦ by
      change Additive.ofMul (ite _ _ _) = _
      rw [if_pos one, h])
    (fun t _ ne ↦ by
      change Additive.ofMul (ite _ _ _) = _
      rw [if_neg ne, ofMul_one])
  rw [smul_zero, add_zero] at i
  have j : ((inner x).map (P.strips l).weight1).prod =
      x.1.1.wt x.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c := by
    have k := congrArg Additive.toMul i
    rw [toMul_list_sum, List.map_map, toMul_ofMul] at k
    exact k
  unfold Strips.W code
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, j]
  simp [Strips.weight1]

theorem getElem_code (x : P.Small l) (i : ℕ) (h0 : 0 < i) (h1 : i < x.1.1.n - 1) :
    ∃ t : P.Tau l, (code x)[i]? = some (.inr t) ∧ t.1 = x ∧ t.2.1 = i := by
  have n3 := three_le x.spec.1
  have le := x.n_le
  refine ⟨(x, ⟨i, by omega⟩), ?_, rfl, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  unfold code
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [length_inner]; omega)]
  unfold inner
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; omega),
    List.getElem_finRange]
  rfl

theorem simple_code_zero (x : P.Small l) (y : Bool ⊕ P.Tau l) (h : (code x)[0]? = some y) :
    Strips.Simple y := by
  unfold code at h
  rw [List.getElem?_cons_zero, Option.some.injEq] at h
  rw [← h]
  rfl

theorem simple_code_last (x : P.Small l) (y : Bool ⊕ P.Tau l)
    (h : (code x)[x.1.1.n - 1]? = some y) : Strips.Simple y := by
  have n3 := three_le x.spec.1
  unfold code at h
  obtain ⟨k, hk⟩ : ∃ k, x.1.1.n - 1 = k + 1 := ⟨x.1.1.n - 2, by omega⟩
  rw [hk, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_inner]; omega), length_inner,
    show k - (x.1.1.n - 2) = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h
  rw [← h]
  rfl

theorem irreducible_code (x : P.Small l) : Irreducible Strips.Simple 1 (code x) := by
  have n3 := three_le x.spec.1
  have len := length_code x
  refine ⟨by unfold code; exact List.cons_ne_nil _ _, fun i y hi h₁ h₂ ↦ ?_,
    fun i y hi h₁ h₂ ↦ ?_, fun j j0 jn h ↦ ?_⟩
  · have e : i = 0 := by omega
    subst e
    exact simple_code_zero x y hi
  · have lt := (List.getElem?_eq_some_iff.1 hi).1
    have e : i = x.1.1.n - 1 := by omega
    subst e
    exact simple_code_last x y hi
  · obtain ⟨i, i0, i1, a, b⟩ : ∃ i, 0 < i ∧ i < x.1.1.n - 1 ∧ j ≤ i + 1 ∧ i < j + 1 := by
      rcases eq_or_ne j 1 with e | e
      · exact ⟨1, by omega, by omega, by omega, by omega⟩
      · exact ⟨j - 1, by omega, by omega, by omega, by omega⟩
    obtain ⟨t, ht, -⟩ := getElem_code x i i0 i1
    have := h i _ ht a b
    exact Bool.false_ne_true this

/-- **S3.**  The word of a block is a defect of the strip model. -/
theorem isDefect_code (x : P.Small l) : (P.strips l).IsDefect 1 l (code x) := by
  have n3 := three_le x.spec.1
  refine ⟨irreducible_code x, by rw [length_code]; omega,
    by rw [bsize_code]; exact x.spec.2, ?_, x, rfl⟩
  rw [length_code, bdisp_code, Int.even_iff]
  have a := x.1.1.at_start.1
  have b := x.1.1.at_end.1
  rw [x.spec.1.u0] at a
  omega

theorem code_injective : Function.Injective (code : P.Small l → List (Bool ⊕ P.Tau l)) := by
  intro x y e
  have nx := three_le x.spec.1
  have ny := three_le y.spec.1
  obtain ⟨t, ht, a, -⟩ := getElem_code x 1 one_pos (by omega)
  obtain ⟨u, hu, b, -⟩ := getElem_code y 1 one_pos (by omega)
  rw [e, hu, Option.some.injEq] at ht
  rw [← a, ← b, Sum.inr.inj ht]

/-- **L11 for the words.** -/
theorem exists_count_words (rm r : ℕ) : ∃ c₂ : ℝ, 0 ≤ c₂ ∧
    ∀ P : Par, P.rm = rm → P.r = r → ∀ (l n : ℕ) (B : Finset (List (Bool ⊕ P.Tau l))),
      (∀ b ∈ B, (P.strips l).IsDefect 1 l b ∧ (P.strips l).bsize b = n) →
        (B.card : ℝ) ≤ Real.exp (c₂ / (200 * r + 1000) * n) := by
  obtain ⟨c₁, c0, count⟩ := exists_card_defects rm
  refine ⟨c₁ * (38 * r + 203) + 1, by positivity, ?_⟩
  intro P hrm hr l n B h
  subst hrm hr
  have K : (P.Kc : ℝ) = 200 * P.r + 1000 := by
    unfold Kc
    push_cast
    ring
  have Kpos : 0 < P.Kc := by
    unfold Kc
    omega
  rcases B.eq_empty_or_nonempty with em | ⟨b₀, hb₀⟩
  · rw [em, card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  have rep : ∀ b ∈ B, ∃ x : P.Small l, b = code x ∧ P.size x.1 = n := by
    intro b hb
    obtain ⟨d, sz⟩ := h b hb
    obtain ⟨x, rfl⟩ : ∃ x : P.Small l, b = code x := d.2.2.2.2
    exact ⟨x, rfl, by rw [← sz, bsize_code]⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (P.Small l), X = univ.filter fun x ↦ P.size x.1 = n := ⟨_, rfl⟩
  have le : B.card ≤ (X.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    refine (card_le_card fun b hb ↦ ?_).trans (card_image_le (f := code) (s := X))
    obtain ⟨x, e, sz⟩ := rep b hb
    rw [mem_image, hX]
    exact ⟨x, mem_filter.2 ⟨mem_univ _, sz⟩, e.symm⟩
  obtain ⟨x₀, -, s₀⟩ := rep b₀ hb₀
  obtain ⟨e, he⟩ : ∃ e, e = (x₀.1.1.ex x₀.1.2).toNat := ⟨_, rfl⟩
  have ne : n = P.Kc * e := by
    rw [← s₀, he]
    rfl
  have e1 : 1 ≤ e := by
    have := one_le_ex x₀.spec.1
    omega
  have bound := card_le_of_total (P := P) count e (X.image Subtype.val) fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    rw [hX, mem_filter] at hx
    refine ⟨(Small.spec x).1, ?_⟩
    have a : P.size x.1 = P.Kc * e := hx.2.trans ne
    have b : (x.1.1.ex x.1.2).toNat = e := Nat.eq_of_mul_eq_mul_left Kpos a
    omega
  have leR : (B.card : ℝ) ≤ ((X.image Subtype.val).card : ℝ) := by exact_mod_cast le
  refine leR.trans (bound.trans ?_)
  have eR : (1 : ℝ) ≤ e := by exact_mod_cast e1
  have two : (2 : ℝ) ≤ Real.exp e := by
    have := Real.add_one_le_exp (e : ℝ)
    linarith
  refine (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ne, Nat.cast_mul (α := ℝ) P.Kc e, K]
  have Kr : (0 : ℝ) < 200 * P.r + 1000 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ Kr]
  push_cast
  have r0 : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ Kr.le |>.trans_eq (by ring :
    (c₁ * (38 * P.r + 203) + 1) * e * (200 * P.r + 1000) =
      (c₁ * (38 * P.r + 203) + 1) * ((200 * P.r + 1000) * e))
  nlinarith [mul_nonneg c0 (sub_nonneg.2 eR)]

end Par

end ColdIsing.Stepped

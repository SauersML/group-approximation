import GroupApproximation.KassabovPak.Free

/-!
# The speed: the example

The group is `F₂ × F₂`, with the twenty generators `(x, 1)` and `(x, y)`, where `x` and `y` are
letters. Every step moves the first coordinate by one letter, and the second coordinate may
ride along.

* `wordLength_passenger_le`: `|(q, n)| ≤ |q| + max (|n| + 1 - |q|) 0`. As long as the second
  coordinate is shorter than the first one, it costs nothing.
* `walkMean_potential_le`: the first coordinate moves away from `1` at speed `1/2`, the second
  one only at speed `2/5`. In numbers: the mean of
  `(15/16)^|q| ((16/15)^|n| + (1/2)^|n|)` goes down by a constant factor in every step.
* So the mean length is `n / 2` up to a bounded error, for the group (`meanLength_passenger_le`)
  and for the free group (`half_le_meanLength_letter`).
-/

open Filter Topology

namespace KassabovPak

/-! ### The word length of the free group -/

theorem letter_mul_mk (x : Letter) (l : List Letter) :
    letter x * FreeGroup.mk l = FreeGroup.mk (x :: l) :=
  FreeGroup.mul_mk

theorem prod_letters (l : List Letter) : (l.map letter).prod = FreeGroup.mk l := by
  induction l with
  | nil => exact FreeGroup.one_eq_mk
  | cons x l ih => rw [List.map_cons, List.prod_cons, ih, letter_mul_mk]

theorem wordLength_letter (g : F2) : wordLength letter g = FreeGroup.norm g := by
  have e : ((FreeGroup.toWord g).map letter).prod = g := by
    rw [prod_letters, FreeGroup.mk_toWord]
  apply le_antisymm
  · have h := wordLength_prod_le letter (FreeGroup.toWord g)
    rw [e] at h
    exact h
  · obtain ⟨l, h1, h2⟩ := exists_word letter (FreeGroup.toWord g) e
    have h3 : FreeGroup.norm (FreeGroup.mk l) ≤ l.length := FreeGroup.norm_mk_le
    rw [prod_letters] at h2
    rw [h2, h1] at h3
    exact h3

/-! ### The mean length in the free group is `n / 2` up to a bounded error -/

/-- The length, corrected so that every step adds exactly `1/2` to its mean. -/
noncomputable def drift (g : F2) : ℝ :=
  (FreeGroup.norm g : ℝ) + 3 / 4 * (1 / 3) ^ FreeGroup.norm g

theorem stepMean_drift (g : F2) : stepMean letter drift g = drift g + 1 / 2 := by
  show (∑ x : Letter, drift (letter x * g)) / (Fintype.card Letter : ℝ) = drift g + 1 / 2
  rw [card_letter]
  by_cases hg : g = 1
  · subst hg
    have h : ∑ x : Letter, drift (letter x * 1) =
        4 * (((1 : ℕ) : ℝ) + 3 / 4 * (1 / 3) ^ 1) :=
      sum_letter_mul_one fun k => (k : ℝ) + 3 / 4 * (1 / 3) ^ k
    rw [h, drift, FreeGroup.norm_one]
    norm_num
  · obtain ⟨y, l, -, hn⟩ := exists_cons hg
    have h : ∑ x : Letter, drift (letter x * g) =
        3 * (((l.length + 2 : ℕ) : ℝ) + 3 / 4 * (1 / 3) ^ (l.length + 2)) +
          ((l.length : ℝ) + 3 / 4 * (1 / 3) ^ l.length) :=
      sum_letter_mul (fun k => (k : ℝ) + 3 / 4 * (1 / 3) ^ k) hn
    rw [h, drift, hn]
    push_cast
    ring

theorem walkMean_drift (n : ℕ) : walkMean letter n drift = (n : ℝ) / 2 + 3 / 4 := by
  rw [walkMean_add_steps letter stepMean_drift n, drift, FreeGroup.norm_one]
  push_cast
  ring

theorem meanLength_letter (n : ℕ) :
    meanLength letter n = walkMean letter n fun g => (FreeGroup.norm g : ℝ) := by
  have h : (fun g => (wordLength letter g : ℝ)) = fun g => (FreeGroup.norm g : ℝ) :=
    funext fun g => by rw [wordLength_letter]
  rw [meanLength_eq, h]

theorem meanLength_letter_le (n : ℕ) : meanLength letter n ≤ (n : ℝ) / 2 + 3 / 4 := by
  rw [meanLength_letter, ← walkMean_drift]
  refine walkMean_mono letter n fun g => ?_
  have h : (0 : ℝ) ≤ 3 / 4 * (1 / 3) ^ FreeGroup.norm g := by positivity
  show (FreeGroup.norm g : ℝ) ≤ drift g
  unfold drift
  linarith

theorem half_le_meanLength_letter (n : ℕ) : (n : ℝ) / 2 ≤ meanLength letter n := by
  have h1 : walkMean letter n drift ≤
      walkMean letter n fun g => (FreeGroup.norm g : ℝ) + 3 / 4 := by
    refine walkMean_mono letter n fun g => ?_
    have h : ((1 : ℝ) / 3) ^ FreeGroup.norm g ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    show drift g ≤ (FreeGroup.norm g : ℝ) + 3 / 4
    unfold drift
    linarith
  rw [walkMean_drift, walkMean_add, walkMean_const, ← meanLength_letter] at h1
  linarith

/-! ### The twenty generators -/

/-- The twenty generators of `F₂ × F₂`: `(x, 1)` and `(x, y)` for letters `x` and `y`. -/
def passenger (p : Letter × Option Letter) : G2 := (letter p.1, p.2.elim 1 letter)

theorem passenger_fst (p : Letter × Option Letter) : (passenger p).1 = letter p.1 := rfl

theorem passenger_injective : Function.Injective passenger := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  have hx : x = y := letter_injective (congrArg Prod.fst h)
  subst hx
  have h2 : u.elim 1 letter = v.elim 1 letter := congrArg Prod.snd h
  rcases u with _ | u
  · rcases v with _ | v
    · rfl
    · have h3 : (1 : F2) = letter v := h2
      exact absurd h3.symm (letter_ne_one v)
  · rcases v with _ | v
    · have h3 : letter u = (1 : F2) := h2
      exact absurd h3 (letter_ne_one u)
    · have h3 : letter u = letter v := h2
      rw [letter_injective h3]

theorem isSymmGen_passenger : IsSymmGen passenger where
  symm := by
    have ho : ∀ m : Option Letter, (m.map opp).map opp = m := by
      intro m
      rcases m with _ | y
      · rfl
      · exact congrArg some (opp_opp y)
    refine ⟨⟨fun p => (opp p.1, p.2.map opp), fun p => (opp p.1, p.2.map opp),
      fun p => ?_, fun p => ?_⟩, ?_⟩
    · exact Prod.ext (opp_opp p.1) (ho p.2)
    · exact Prod.ext (opp_opp p.1) (ho p.2)
    · rintro ⟨x, u⟩
      show passenger (opp x, u.map opp) = (passenger (x, u))⁻¹
      rcases u with _ | y
      · exact Prod.ext (letter_opp x) inv_one.symm
      · exact Prod.ext (letter_opp x) (letter_opp y)
  gen := by
    have h1 : ∀ x, (letter x, (1 : F2)) ∈ Subgroup.closure (Set.range passenger) :=
      fun x => Subgroup.subset_closure ⟨(x, none), rfl⟩
    have h2 : ∀ x, (letter x, letter x) ∈ Subgroup.closure (Set.range passenger) :=
      fun x => Subgroup.subset_closure ⟨(x, some x), rfl⟩
    refine eq_top_of_letters h1 fun x => ?_
    have h := Subgroup.mul_mem _ (Subgroup.inv_mem _ (h1 x)) (h2 x)
    have e : ((letter x, (1 : F2)) : G2)⁻¹ * (letter x, letter x) = (1, letter x) :=
      Prod.ext (inv_mul_cancel _) (by simp)
    rwa [e] at h

/-! ### The second coordinate rides along -/

/-- A word for the first coordinate and a word for the second one that is not longer can be
written at the same time. -/
theorem exists_passenger_word (l : List Letter) : ∀ m : List Letter, m.length ≤ l.length →
    ∃ z : List (Letter × Option Letter), z.length = l.length ∧
      (z.map passenger).prod = ((FreeGroup.mk l, FreeGroup.mk m) : G2) := by
  induction l with
  | nil =>
    intro m h
    have hm : m = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst hm
    exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    intro m h
    rcases m with _ | ⟨y, m⟩
    · obtain ⟨z, h1, h2⟩ := ih [] (Nat.zero_le _)
      refine ⟨(x, none) :: z, by rw [List.length_cons, List.length_cons, h1], ?_⟩
      rw [List.map_cons, List.prod_cons, h2]
      exact Prod.ext (letter_mul_mk x l) (one_mul _)
    · obtain ⟨z, h1, h2⟩ := ih m (Nat.le_of_succ_le_succ h)
      refine ⟨(x, some y) :: z, by rw [List.length_cons, List.length_cons, h1], ?_⟩
      rw [List.map_cons, List.prod_cons, h2]
      exact Prod.ext (letter_mul_mk x l) (letter_mul_mk y m)

/-- Every element of the free group is written by words of length `|q| + 2 j`: put
`a a⁻¹` in front `j` times. -/
theorem exists_long_word (q : F2) (j : ℕ) :
    ∃ l : List Letter, l.length = FreeGroup.norm q + 2 * j ∧ FreeGroup.mk l = q := by
  induction j with
  | zero => exact ⟨FreeGroup.toWord q, rfl, FreeGroup.mk_toWord⟩
  | succ j ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨(0, true) :: (0, false) :: l, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, h1]
      omega
    · have e : letter (0, false) = (letter (0, true))⁻¹ := letter_opp (0, true)
      rw [← letter_mul_mk, ← letter_mul_mk, h2, e, mul_inv_cancel_left]

theorem wordLength_passenger_le (q n : F2) :
    wordLength passenger ((q, n) : G2) ≤
      FreeGroup.norm q + (FreeGroup.norm n + 1 - FreeGroup.norm q) := by
  obtain ⟨l, h1, h2⟩ :=
    exists_long_word q ((FreeGroup.norm n + 1 - FreeGroup.norm q) / 2)
  have h0 : (FreeGroup.toWord n).length ≤ l.length := by
    rw [h1]
    show FreeGroup.norm n ≤ _
    omega
  obtain ⟨z, h3, h4⟩ := exists_passenger_word l (FreeGroup.toWord n) h0
  rw [h2, FreeGroup.mk_toWord] at h4
  have h := wordLength_prod_le passenger z
  rw [h4, h3, h1] at h
  omega

/-! ### The second coordinate stays behind the first one -/

/-- The part of the potential that belongs to the second coordinate. -/
noncomputable def grow (k : ℕ) : ℝ := (16 / 15) ^ k + (1 / 2) ^ k

theorem grow_pos (k : ℕ) : 0 < grow k := by
  unfold grow
  positivity

/-- `(15/16)^|q| ((16/15)^|n| + (1/2)^|n|)`. -/
noncomputable def potential (x : G2) : ℝ :=
  (15 / 16) ^ FreeGroup.norm x.1 * grow (FreeGroup.norm x.2)

theorem excess_le (p k : ℕ) :
    ((k + 1 - p : ℕ) : ℝ) ≤ 16 * ((15 / 16) ^ p * (16 / 15) ^ k) := by
  rcases Nat.lt_or_ge k p with h | h
  · have e : k + 1 - p = 0 := by omega
    rw [e, Nat.cast_zero]
    positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : p + d + 1 - p = d + 1 := by omega
    have h1 : ((15 : ℝ) / 16) ^ p * (16 / 15) ^ (p + d) = (16 / 15) ^ d := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 15 by norm_num) d
    have h3 : (1 : ℝ) + 1 / 15 = 16 / 15 := by norm_num
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [h3] at h2
    rw [e, h1]
    push_cast
    linarith

theorem sum_first_le (g : F2) :
    ∑ x : Letter, ((15 : ℝ) / 16) ^ FreeGroup.norm (letter x * g) ≤
      931 / 240 * (15 / 16) ^ FreeGroup.norm g := by
  by_cases hg : g = 1
  · subst hg
    have h : ∑ x : Letter, ((15 : ℝ) / 16) ^ FreeGroup.norm (letter x * 1) =
        4 * (15 / 16) ^ 1 := sum_letter_mul_one fun k => ((15 : ℝ) / 16) ^ k
    rw [h, FreeGroup.norm_one]
    norm_num
  · obtain ⟨y, l, -, hn⟩ := exists_cons hg
    have h : ∑ x : Letter, ((15 : ℝ) / 16) ^ FreeGroup.norm (letter x * g) =
        3 * (15 / 16) ^ (l.length + 2) + (15 / 16) ^ l.length :=
      sum_letter_mul (fun k => ((15 : ℝ) / 16) ^ k) hn
    rw [h, hn]
    exact le_of_eq (by ring)

theorem sum_second_le (g : F2) :
    grow (FreeGroup.norm g) + ∑ x : Letter, grow (FreeGroup.norm (letter x * g)) ≤
      411 / 80 * grow (FreeGroup.norm g) := by
  by_cases hg : g = 1
  · subst hg
    rw [sum_letter_mul_one grow, FreeGroup.norm_one]
    unfold grow
    norm_num
  · obtain ⟨y, l, -, hn⟩ := exists_cons hg
    rw [sum_letter_mul grow hn, hn]
    unfold grow
    have h1 : ((16 : ℝ) / 15) ^ (l.length + 1) = (16 / 15) ^ l.length * (16 / 15) :=
      pow_succ _ _
    have h2 : ((16 : ℝ) / 15) ^ (l.length + 2) = (16 / 15) ^ l.length * (256 / 225) := by
      ring
    have h3 : ((1 : ℝ) / 2) ^ (l.length + 1) = (1 / 2) ^ l.length * (1 / 2) := pow_succ _ _
    have h4 : ((1 : ℝ) / 2) ^ (l.length + 2) = (1 / 2) ^ l.length * (1 / 4) := by ring
    have h5 : (0 : ℝ) < (1 / 2) ^ l.length := by positivity
    rw [h1, h2, h3, h4]
    linarith

theorem card_passenger : Fintype.card (Letter × Option Letter) = 20 := by
  simp [Letter]

/-- One step multiplies the mean of the potential by at most `382641 / 384000 < 1`. -/
theorem stepMean_potential_le (g : G2) :
    stepMean passenger potential g ≤ 382641 / 384000 * potential g := by
  have h : ∑ p : Letter × Option Letter, potential (passenger p * g) =
      (∑ x : Letter, ((15 : ℝ) / 16) ^ FreeGroup.norm (letter x * g.1)) *
        (grow (FreeGroup.norm g.2) +
          ∑ y : Letter, grow (FreeGroup.norm (letter y * g.2))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e0 : potential (passenger (x, none) * g) =
        (15 / 16) ^ FreeGroup.norm (letter x * g.1) * grow (FreeGroup.norm g.2) := by
      show (15 / 16) ^ FreeGroup.norm (letter x * g.1) *
        grow (FreeGroup.norm ((1 : F2) * g.2)) = _
      rw [one_mul]
    have e1 : ∀ y : Letter, potential (passenger (x, some y) * g) =
        (15 / 16) ^ FreeGroup.norm (letter x * g.1) *
          grow (FreeGroup.norm (letter y * g.2)) := fun y => rfl
    rw [Fintype.sum_option, mul_add, Finset.mul_sum, e0]
    simp only [e1]
  have h1 := sum_first_le g.1
  have h2 := sum_second_le g.2
  have h3 : 0 ≤ grow (FreeGroup.norm g.2) +
      ∑ y : Letter, grow (FreeGroup.norm (letter y * g.2)) :=
    add_nonneg (grow_pos _).le (Finset.sum_nonneg fun _ _ => (grow_pos _).le)
  have h4 : (0 : ℝ) ≤ 931 / 240 * (15 / 16) ^ FreeGroup.norm g.1 := by positivity
  have h5 := mul_le_mul h1 h2 h3 h4
  show (∑ p : Letter × Option Letter, potential (passenger p * g)) /
    (Fintype.card (Letter × Option Letter) : ℝ) ≤ 382641 / 384000 * potential g
  have h6 : (0 : ℝ) < ((20 : ℕ) : ℝ) := by norm_num
  rw [h, card_passenger, div_le_iff₀ h6]
  refine h5.trans (le_of_eq ?_)
  unfold potential
  push_cast
  ring

theorem potential_one : potential 1 = 2 := by
  show (15 / 16) ^ FreeGroup.norm (1 : F2) * grow (FreeGroup.norm (1 : F2)) = 2
  rw [FreeGroup.norm_one]
  unfold grow
  norm_num

theorem walkMean_potential_le (n : ℕ) : walkMean passenger n potential ≤ 2 := by
  have h1 := walkMean_le_pow passenger (by norm_num) stepMean_potential_le n
  have h2 : ((382641 : ℝ) / 384000) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [potential_one] at h1
  linarith

theorem wordLength_passenger_le_potential (g : G2) :
    (wordLength passenger g : ℝ) ≤ (FreeGroup.norm g.1 : ℝ) + 16 * potential g := by
  obtain ⟨q, n⟩ := g
  have h1 : (wordLength passenger ((q, n) : G2) : ℝ) ≤ (FreeGroup.norm q : ℝ) +
      ((FreeGroup.norm n + 1 - FreeGroup.norm q : ℕ) : ℝ) := by
    exact_mod_cast wordLength_passenger_le q n
  have h2 := excess_le (FreeGroup.norm q) (FreeGroup.norm n)
  have h3 : potential (q, n) =
      (15 / 16) ^ FreeGroup.norm q * (16 / 15) ^ FreeGroup.norm n +
        (15 / 16) ^ FreeGroup.norm q * (1 / 2) ^ FreeGroup.norm n := mul_add _ _ _
  have h4 : (0 : ℝ) ≤ (15 / 16) ^ FreeGroup.norm q * (1 / 2) ^ FreeGroup.norm n := by
    positivity
  show (wordLength passenger ((q, n) : G2) : ℝ) ≤
    (FreeGroup.norm q : ℝ) + 16 * potential (q, n)
  linarith

/-- The mean length of the walk on `F₂ × F₂` is at most `n / 2` plus a constant. -/
theorem meanLength_passenger_le (n : ℕ) :
    meanLength passenger n ≤ (n : ℝ) / 2 + (3 / 4 + 32) := by
  have h1 : meanLength passenger n ≤
      walkMean passenger n fun g => (FreeGroup.norm g.1 : ℝ) + 16 * potential g := by
    rw [meanLength_eq]
    exact walkMean_mono passenger n wordLength_passenger_le_potential
  have h2 : (walkMean passenger n fun g => (FreeGroup.norm g.1 : ℝ)) = meanLength letter n := by
    rw [meanLength_letter]
    have e1 := walkMean_map (MonoidHom.fst F2 F2) passenger n
      fun q => (FreeGroup.norm q : ℝ)
    have e2 := walkMean_comp (Equiv.refl (Letter × Option Letter)) letter n
      fun q => (FreeGroup.norm q : ℝ)
    exact e1.symm.trans e2
  rw [walkMean_add, walkMean_const_mul, h2] at h1
  have h3 := meanLength_letter_le n
  have h4 := walkMean_potential_le n
  linarith

end KassabovPak

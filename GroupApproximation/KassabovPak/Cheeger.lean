import GroupApproximation.KassabovPak.Free

/-!
# The Cheeger constant: general facts, and the example

* `cheeger_map_le`: the Cheeger constant never goes up in a quotient.
* `cheeger_comp`: it does not change if every generator is listed the same number of times.
* `half_le_cheeger_letter`: for the free group of rank two with its four standard generators
  it is at least `1/2`. In a finite set of `n` elements at most `2 n` of the `4 n` pairs
  (element, letter) stay inside, because every edge has a longer end, and every element is the
  longer end of at most one edge.
* `cheeger_rider_le`: for `F₂ × F₂` with the generators `(a, 1), (a, a'), (b, 1), (b, b')` and
  their inverses it is at most `1/2`. The first two generate a copy of `ℤ²`, and large squares
  in it lose only the edges that belong to `b`.
-/

namespace KassabovPak

/-! ### Edges that leave a finite set -/

section General

variable {G H ι κ μ : Type*} [Group G] [Group H]

theorem edgeBoundary_eq_card [Fintype ι] [DecidableEq G] (s : ι → G) (X : Finset G) :
    edgeBoundary s X =
      ((X ×ˢ (Finset.univ : Finset ι)).filter fun p => ¬ p.1 * s p.2 ∈ X).card := by
  unfold edgeBoundary
  exact congrArg Finset.card (Finset.ext fun p => by simp only [Finset.mem_filter])

theorem edgeBoundary_eq_sum [Fintype ι] [DecidableEq G] (s : ι → G) (X : Finset G) :
    edgeBoundary s X = ∑ x ∈ X, ∑ i, if x * s i ∈ X then 0 else 1 := by
  rw [edgeBoundary_eq_card, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x * s i ∈ X <;> simp [h]

theorem cheeger_nonneg_term [Fintype ι] (s : ι → G) (X : Finset G) :
    0 ≤ (edgeBoundary s X : ℝ) / (Fintype.card ι * X.card) :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem bddBelow_cheeger [Fintype ι] (s : ι → G) :
    BddBelow (Set.range fun X : {X : Finset G // X.Nonempty} =>
      (edgeBoundary s X.1 : ℝ) / (Fintype.card ι * X.1.card)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, rfl⟩
  exact cheeger_nonneg_term s X.1

/-- The defining property of the Cheeger constant, without a quotient. -/
theorem cheeger_mul_le [Fintype ι] [Nonempty ι] (s : ι → G) {X : Finset G}
    (hX : X.Nonempty) : cheeger s * (Fintype.card ι * X.card) ≤ edgeBoundary s X := by
  have h1 : cheeger s ≤ (edgeBoundary s X : ℝ) / (Fintype.card ι * X.card) :=
    ciInf_le (bddBelow_cheeger s) ⟨X, hX⟩
  have h2 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h3 : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  exact (le_div_iff₀ (mul_pos h2 h3)).mp h1

theorem nonempty_finsets (G : Type*) [Group G] : Nonempty {X : Finset G // X.Nonempty} :=
  ⟨⟨{1}, Finset.singleton_nonempty 1⟩⟩

/-- The Cheeger constant does not change if every generator is listed the same number of
times. -/
theorem cheeger_comp [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty μ] (e : κ ≃ ι × μ)
    (s : ι → G) : cheeger (fun j => s (e j).1) = cheeger s := by
  classical
  have hne : (Fintype.card μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cheeger
  refine iInf_congr fun X => ?_
  have h : edgeBoundary (fun j => s (e j).1) X.1 = Fintype.card μ * edgeBoundary s X.1 := by
    rw [edgeBoundary_eq_sum, edgeBoundary_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (sum_comp_fst (M := ℕ) e fun i => if x * s i ∈ X.1 then 0 else 1).trans
      (smul_eq_mul _ _)
  rw [h, card_eq_mul e, Nat.cast_mul, Nat.cast_mul, mul_comm (Fintype.card ι : ℝ), mul_assoc,
    mul_div_mul_left _ _ hne]

theorem cheeger_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι) (s : ι → G) :
    cheeger (fun j => s (e j)) = cheeger s :=
  cheeger_comp (μ := PUnit.{1}) (e.trans (Equiv.prodPUnit ι).symm) s

/-! ### The Cheeger constant never goes up in a quotient -/

/-- The inequality that defines the Cheeger constant holds for functions with values in `ℕ`
instead of finite sets. Proof: cut the function into its layers. -/
theorem layers [Fintype ι] (s : ι → H) {c : ℝ}
    (hc : ∀ Y : Finset H, Y.Nonempty → c * Y.card ≤ edgeBoundary s Y) (Y : Finset H) (M : ℕ) :
    ∀ u : H → ℕ, (∀ q, u q ≤ M) → (∀ q, u q ≠ 0 → q ∈ Y) →
      c * ((∑ q ∈ Y, u q : ℕ) : ℝ) ≤ ((∑ q ∈ Y, ∑ i, (u q - u (q * s i)) : ℕ) : ℝ) := by
  classical
  induction M with
  | zero =>
    intro u h0 _
    have h1 : ∑ q ∈ Y, u q = 0 := Finset.sum_eq_zero fun q _ => Nat.le_zero.mp (h0 q)
    rw [h1, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  | succ M ih =>
    intro u hM hY
    have h1 : c * ((∑ q ∈ Y, (u q - 1) : ℕ) : ℝ) ≤
        ((∑ q ∈ Y, ∑ i, ((u q - 1) - (u (q * s i) - 1)) : ℕ) : ℝ) := by
      refine ih (fun q => u q - 1) (fun q => ?_) fun q hq => hY q ?_
      · have h := hM q
        show u q - 1 ≤ M
        omega
      · have h : u q - 1 ≠ 0 := hq
        omega
    have h2 : ∑ q ∈ Y, u q = (Y.filter fun q => u q ≠ 0).card + ∑ q ∈ Y, (u q - 1) := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h <;> omega
    have hmem : ∀ q, q ∈ Y.filter (fun q => u q ≠ 0) ↔ u q ≠ 0 := fun q =>
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hY q h, h⟩⟩
    have h3 : ∑ q ∈ Y, ∑ i, (u q - u (q * s i)) =
        edgeBoundary s (Y.filter fun q => u q ≠ 0) +
          ∑ q ∈ Y, ∑ i, ((u q - 1) - (u (q * s i) - 1)) := by
      rw [edgeBoundary_eq_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : u q = 0
      · rw [if_neg (show ¬ (u q ≠ 0) from not_not.mpr hq), hq, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        omega
      · rw [if_pos (show u q ≠ 0 from hq), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : u (q * s i) = 0
        · have hn : ¬ q * s i ∈ Y.filter fun q => u q ≠ 0 := fun h => (hmem _).mp h hi
          rw [if_neg hn, hi]
          omega
        · rw [if_pos ((hmem _).mpr hi)]
          omega
    have h4 : c * ((Y.filter fun q => u q ≠ 0).card : ℝ) ≤
        edgeBoundary s (Y.filter fun q => u q ≠ 0) := by
      rcases Finset.eq_empty_or_nonempty (Y.filter fun q => u q ≠ 0) with h | h
      · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      · exact hc _ h
    rw [h2, h3, Nat.cast_add, Nat.cast_add, mul_add]
    exact add_le_add h4 h1

/-- The Cheeger constant does not go up under a homomorphism. -/
theorem cheeger_map_le [Fintype ι] [Nonempty ι] (f : G →* H) (s : ι → G) :
    cheeger (fun i => f (s i)) ≤ cheeger s := by
  classical
  haveI := nonempty_finsets G
  show cheeger (fun i => f (s i)) ≤ ⨅ X : {X : Finset G // X.Nonempty},
    (edgeBoundary s X.1 : ℝ) / (Fintype.card ι * X.1.card)
  refine le_ciInf fun X => ?_
  obtain ⟨X, hX⟩ := X
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hx : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have h1 := layers (fun i => f (s i))
    (c := cheeger (fun i => f (s i)) * Fintype.card ι)
    (fun Y hY => by rw [mul_assoc]; exact cheeger_mul_le _ hY) (X.image f) X.card
    (fun q => (X.filter fun x => f x = q).card) (fun q => Finset.card_filter_le _ _)
    (fun q hq => by
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hq
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x, hx1, hx2⟩)
  beta_reduce at h1
  have h2 : ∑ q ∈ X.image f, (X.filter fun x => f x = q).card = X.card :=
    (Finset.card_eq_sum_card_image f X).symm
  have h3 : ∑ q ∈ X.image f, ∑ i, ((X.filter fun x => f x = q).card -
      (X.filter fun x => f x = q * f (s i)).card) ≤ edgeBoundary s X := by
    have e : edgeBoundary s X = ∑ q ∈ X.image f, ∑ x ∈ X.filter (fun x => f x = q),
        ∑ i, if x * s i ∈ X then 0 else 1 := by
      rw [edgeBoundary_eq_sum]
      exact (Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem f hx) _).symm
    rw [e]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : ∑ x ∈ X.filter (fun x => f x = q), (if x * s i ∈ X then 0 else 1) =
        ((X.filter fun x => f x = q).filter fun x => ¬ x * s i ∈ X).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : x * s i ∈ X <;> simp [h]
    have e2 := Finset.card_filter_add_card_filter_not (s := X.filter fun x => f x = q)
      (fun x => x * s i ∈ X)
    have e3 : ((X.filter fun x => f x = q).filter fun x => x * s i ∈ X).card ≤
        (X.filter fun x => f x = q * f (s i)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x * s i) ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨-, hx3⟩ := Finset.mem_filter.mp hx1
        have hx4 : f (x * s i) = q * f (s i) := by rw [map_mul, hx3]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx2, hx4⟩)
      · intro x _ y _ hxy
        exact mul_right_cancel hxy
    rw [e1]
    omega
  have h4 : cheeger (fun i => f (s i)) * Fintype.card ι * (X.card : ℝ) ≤
      edgeBoundary s X := by
    rw [h2] at h1
    exact h1.trans (Nat.cast_le.mpr h3)
  show cheeger (fun i => f (s i)) ≤ (edgeBoundary s X : ℝ) / (Fintype.card ι * X.card)
  rw [le_div_iff₀ (mul_pos hk hx), ← mul_assoc]
  exact h4

/-- The Cheeger constant never goes up in a quotient, so the inequality
`φ(G, S) < φ(G/N, S′)` that is printed in Conjecture 6.2 never holds. -/
theorem cheeger_proj_le [Fintype ι] [Nonempty ι] (s : ι → G) (N : Subgroup G) [N.Normal] :
    cheeger (proj N s) ≤ cheeger s :=
  cheeger_map_le (QuotientGroup.mk' N) s

end General

/-! ### The free group of rank two: at least one half -/

theorem mul_letter_opp (g : F2) (x : Letter) : g * letter x * letter (opp x) = g := by
  rw [letter_opp, mul_inv_cancel_right]

/-- At most `2 |X|` of the `4 |X|` pairs (element of `X`, letter) stay in `X`. -/
theorem card_inner_le (X : Finset F2) :
    ((X ×ˢ (Finset.univ : Finset Letter)).filter fun p => p.1 * letter p.2 ∈ X).card ≤
      2 * X.card := by
  set A := (X ×ˢ (Finset.univ : Finset Letter)).filter fun p => p.1 * letter p.2 ∈ X with hA
  have hmem : ∀ p ∈ A, p.1 ∈ X ∧ p.1 * letter p.2 ∈ X := by
    intro p hp
    rw [hA] at hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp h1).1, h2⟩
  have h1 : (A.filter fun p =>
      FreeGroup.norm (p.1 * letter p.2) < FreeGroup.norm p.1).card ≤ X.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact Finset.mem_coe.mpr
        (hmem p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · rintro ⟨g, x⟩ hp ⟨g', x'⟩ hp' h
      have hg : g = g' := h
      subst hg
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
      have hx : x = x' := shorter_unique h2 h3
      rw [hx]
  have h2 : (A.filter fun p =>
      ¬ FreeGroup.norm (p.1 * letter p.2) < FreeGroup.norm p.1).card ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1 * letter p.2) ?_ ?_
    · intro p hp
      exact Finset.mem_coe.mpr
        (hmem p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).2
    · rintro ⟨g, x⟩ hp ⟨g', x'⟩ hp' h
      have hg : g * letter x = g' * letter x' := h
      have h2 : ¬ FreeGroup.norm (g * letter x) < FreeGroup.norm g :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have h3 : ¬ FreeGroup.norm (g' * letter x') < FreeGroup.norm g' :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
      have h4 : FreeGroup.norm (g * letter x * letter (opp x)) <
          FreeGroup.norm (g * letter x) := by
        rw [mul_letter_opp]
        exact lt_of_le_of_ne (not_lt.mp h2) (norm_mul_letter_ne g x).symm
      have h5 : FreeGroup.norm (g * letter x * letter (opp x')) <
          FreeGroup.norm (g * letter x) := by
        rw [hg, mul_letter_opp]
        exact lt_of_le_of_ne (not_lt.mp h3) (norm_mul_letter_ne g' x').symm
      have hx := congrArg opp (shorter_unique h4 h5)
      rw [opp_opp, opp_opp] at hx
      subst hx
      rw [mul_right_cancel hg]
  have h3 := Finset.card_filter_add_card_filter_not (s := A)
    (fun p => FreeGroup.norm (p.1 * letter p.2) < FreeGroup.norm p.1)
  omega

theorem half_le_cheeger_letter : (1 : ℝ) / 2 ≤ cheeger letter := by
  haveI := nonempty_finsets F2
  show (1 : ℝ) / 2 ≤ ⨅ X : {X : Finset F2 // X.Nonempty},
    (edgeBoundary letter X.1 : ℝ) / (Fintype.card Letter * X.1.card)
  refine le_ciInf fun X => ?_
  obtain ⟨X, hX⟩ := X
  have h1 := card_inner_le X
  have h2 : ((X ×ˢ (Finset.univ : Finset Letter)).filter
      fun p => p.1 * letter p.2 ∈ X).card + edgeBoundary letter X = X.card * 4 := by
    have h := Finset.card_product X (Finset.univ : Finset Letter)
    rw [Finset.card_univ, card_letter] at h
    rw [edgeBoundary_eq_card, ← h]
    exact Finset.card_filter_add_card_filter_not _
  have h3 : 2 * X.card ≤ edgeBoundary letter X := by omega
  have h4 : (2 : ℝ) * X.card ≤ edgeBoundary letter X := by exact_mod_cast h3
  have h5 : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have h6 : (0 : ℝ) < ((4 : ℕ) : ℝ) * X.card := mul_pos (by norm_num) h5
  show (1 : ℝ) / 2 ≤ (edgeBoundary letter X : ℝ) / (Fintype.card Letter * X.card)
  rw [card_letter, le_div_iff₀ h6]
  push_cast
  linarith

/-! ### The example: at most one half -/

/-- The eight generators of `F₂ × F₂`: `(x, 1)` and `(x, x)` for the four letters `x`. -/
def rider (p : Letter × Bool) : G2 := (letter p.1, if p.2 then letter p.1 else 1)

theorem rider_fst (p : Letter × Bool) : (rider p).1 = letter p.1 := rfl

theorem rider_injective : Function.Injective rider := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  have hx : x = y := letter_injective (congrArg Prod.fst h)
  subst hx
  have hne := letter_ne_one x
  have h2 : (if u then letter x else 1) = (if v then letter x else 1) := congrArg Prod.snd h
  cases u <;> cases v
  · rfl
  · exact absurd h2.symm (by simpa using hne)
  · exact absurd h2 (by simpa using hne)
  · rfl

theorem isSymmGen_rider : IsSymmGen rider where
  symm := by
    refine ⟨⟨fun p => (opp p.1, p.2), fun p => (opp p.1, p.2), fun p => ?_, fun p => ?_⟩, ?_⟩
    · exact Prod.ext (opp_opp p.1) rfl
    · exact Prod.ext (opp_opp p.1) rfl
    · rintro ⟨x, u⟩
      show rider (opp x, u) = (rider (x, u))⁻¹
      cases u
      · exact Prod.ext (letter_opp x) inv_one.symm
      · exact Prod.ext (letter_opp x) (letter_opp x)
  gen := by
    have h1 : ∀ x, (letter x, (1 : F2)) ∈ Subgroup.closure (Set.range rider) := fun x =>
      Subgroup.subset_closure ⟨(x, false), rfl⟩
    have h2 : ∀ x, (letter x, letter x) ∈ Subgroup.closure (Set.range rider) := fun x =>
      Subgroup.subset_closure ⟨(x, true), rfl⟩
    refine eq_top_of_letters h1 fun x => ?_
    have h := Subgroup.mul_mem _ (Subgroup.inv_mem _ (h1 x)) (h2 x)
    have e : ((letter x, (1 : F2)) : G2)⁻¹ * (letter x, letter x) = (1, letter x) :=
      Prod.ext (inv_mul_cancel _) (by simp)
    rwa [e] at h

/-- The generator `a`. -/
def genA : F2 := FreeGroup.of 0

/-- The square `{(a^i, a^j) : i, j < n}`. -/
def square (n : ℕ) : Finset G2 :=
  (Finset.range n ×ˢ Finset.range n).image fun p => (genA ^ p.1, genA ^ p.2)

theorem genA_pow_injective : Function.Injective fun n : ℕ => genA ^ n := by
  intro m n h
  have h' := congrArg FreeGroup.norm h
  have e : ∀ k : ℕ, FreeGroup.norm (genA ^ k) = k := FreeGroup.norm_of_pow 0
  simpa only [e] using h'

theorem square_injective :
    Function.Injective fun p : ℕ × ℕ => ((genA ^ p.1, genA ^ p.2) : G2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  exact Prod.ext (genA_pow_injective (congrArg Prod.fst h))
    (genA_pow_injective (congrArg Prod.snd h))

theorem card_square (n : ℕ) : (square n).card = n * n := by
  rw [square, Finset.card_image_of_injective _ square_injective, Finset.card_product,
    Finset.card_range]

theorem mem_square {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ((genA ^ i, genA ^ j) : G2) ∈ square n :=
  Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩

/-- Away from the border of the square, the generators over `a` and `a⁻¹` stay inside. -/
theorem mul_rider_mem_square {n i j : ℕ} (hi : i + 2 < n) (hj : j + 2 < n) (b u : Bool) :
    ((genA ^ (i + 1), genA ^ (j + 1)) : G2) * rider ((0, b), u) ∈ square n := by
  have hp : letter (0, true) = genA := rfl
  have hm : letter (0, false) = genA⁻¹ := letter_opp (0, true)
  have up : ∀ k : ℕ, genA ^ (k + 1) * genA = genA ^ (k + 2) := fun k =>
    (pow_succ genA (k + 1)).symm
  have down : ∀ k : ℕ, genA ^ (k + 1) * genA⁻¹ = genA ^ k := fun k => by
    rw [pow_succ, mul_inv_cancel_right]
  cases b <;> cases u
  · have e : ((genA ^ (i + 1), genA ^ (j + 1)) : G2) * rider ((0, false), false) =
        (genA ^ i, genA ^ (j + 1)) := by
      refine Prod.ext ?_ (mul_one _)
      show genA ^ (i + 1) * letter (0, false) = genA ^ i
      rw [hm, down]
    rw [e]
    exact mem_square (by omega) (by omega)
  · have e : ((genA ^ (i + 1), genA ^ (j + 1)) : G2) * rider ((0, false), true) =
        (genA ^ i, genA ^ j) := by
      refine Prod.ext ?_ ?_
      · show genA ^ (i + 1) * letter (0, false) = genA ^ i
        rw [hm, down]
      · show genA ^ (j + 1) * letter (0, false) = genA ^ j
        rw [hm, down]
    rw [e]
    exact mem_square (by omega) (by omega)
  · have e : ((genA ^ (i + 1), genA ^ (j + 1)) : G2) * rider ((0, true), false) =
        (genA ^ (i + 2), genA ^ (j + 1)) := by
      refine Prod.ext ?_ (mul_one _)
      show genA ^ (i + 1) * letter (0, true) = genA ^ (i + 2)
      rw [hp, up]
    rw [e]
    exact mem_square (by omega) (by omega)
  · have e : ((genA ^ (i + 1), genA ^ (j + 1)) : G2) * rider ((0, true), true) =
        (genA ^ (i + 2), genA ^ (j + 2)) := by
      refine Prod.ext ?_ ?_
      · show genA ^ (i + 1) * letter (0, true) = genA ^ (i + 2)
        rw [hp, up]
      · show genA ^ (j + 1) * letter (0, true) = genA ^ (j + 2)
        rw [hp, up]
    rw [e]
    exact mem_square (by omega) (by omega)

/-- `1` at the two ends of the interval `{0, …, n - 1}`, else `0`. -/
def atEnd (n i : ℕ) : ℕ := (if i = 0 then 1 else 0) + if i = n - 1 then 1 else 0

theorem sum_atEnd_le (n : ℕ) : ∑ i ∈ Finset.range n, atEnd n i ≤ 2 := by
  have h : ∀ a : ℕ, ∑ i ∈ Finset.range n, (if i = a then 1 else 0) ≤ 1 := by
    intro a
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h0 := h 0
  have h1 := h (n - 1)
  have e : ∑ i ∈ Finset.range n, atEnd n i =
      ∑ i ∈ Finset.range n, (if i = 0 then 1 else 0) +
        ∑ i ∈ Finset.range n, (if i = n - 1 then 1 else 0) := by
    simp only [atEnd, Finset.sum_add_distrib]
  omega

/-- The number of generators that lead out of the square at `(a^i, a^j)`: at most the four
that belong to `b`, except at the border. -/
theorem leave_le {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (∑ p : Letter × Bool,
      if ((genA ^ i, genA ^ j) : G2) * rider p ∈ square n then 0 else 1) ≤
      4 + 4 * atEnd n i + 4 * atEnd n j := by
  by_cases h : (i ≠ 0 ∧ i ≠ n - 1) ∧ j ≠ 0 ∧ j ≠ n - 1
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
    have h5 : (∑ p : Letter × Bool,
        if ((genA ^ (i' + 1), genA ^ (j' + 1)) : G2) * rider p ∈ square n then 0 else 1) ≤
        ∑ p : Letter × Bool, if p.1.1 = 0 then 0 else 1 := by
      refine Finset.sum_le_sum fun p _ => ?_
      obtain ⟨⟨x, b⟩, u⟩ := p
      by_cases hx : x = 0
      · subst hx
        have h7 := mul_rider_mem_square (n := n) (i := i') (j := j') (by omega) (by omega) b u
        rw [if_pos h7]
        exact Nat.zero_le _
      · have h6 : ¬ ((x, b), u).1.1 = 0 := hx
        rw [if_neg h6]
        split_ifs <;> omega
    have h6 : (∑ p : Letter × Bool, if p.1.1 = 0 then 0 else 1) = 4 := by decide
    exact (h5.trans h6.le).trans (by omega)
  · have h5 : (∑ p : Letter × Bool,
        if ((genA ^ i, genA ^ j) : G2) * rider p ∈ square n then 0 else 1) ≤
        ∑ _p : Letter × Bool, 1 :=
      Finset.sum_le_sum fun p _ => by split_ifs <;> omega
    have h6 : (∑ _p : Letter × Bool, 1) = 8 := by decide
    have h7 : 1 ≤ atEnd n i + atEnd n j := by
      unfold atEnd
      split_ifs <;> omega
    omega

theorem edgeBoundary_square_le (n : ℕ) :
    edgeBoundary rider (square n) ≤ 4 * (n * n) + 16 * n := by
  have hs := sum_atEnd_le n
  have e1 : edgeBoundary rider (square n) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ∑ p : Letter × Bool,
        if ((genA ^ i, genA ^ j) : G2) * rider p ∈ square n then 0 else 1 := by
    rw [edgeBoundary_eq_sum]
    have h := Finset.sum_image (s := Finset.range n ×ˢ Finset.range n)
      (g := fun p : ℕ × ℕ => ((genA ^ p.1, genA ^ p.2) : G2))
      (f := fun x => ∑ p : Letter × Bool, if x * rider p ∈ square n then 0 else 1)
      square_injective.injOn
    exact h.trans (Finset.sum_product _ _ _)
  have e2 : edgeBoundary rider (square n) ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (4 + 4 * atEnd n i + 4 * atEnd n j) := by
    rw [e1]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      leave_le (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have e3 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (4 + 4 * atEnd n i + 4 * atEnd n j) =
      4 * (n * n) + 8 * (n * ∑ i ∈ Finset.range n, atEnd n i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  have e4 : n * ∑ i ∈ Finset.range n, atEnd n i ≤ n * 2 := Nat.mul_le_mul_left n hs
  omega

theorem cheeger_rider_le : cheeger rider ≤ 1 / 2 := by
  by_contra hlt
  have hpos : 0 < cheeger rider - 1 / 2 := by linarith [not_le.mp hlt]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (cheeger rider - 1 / 2))
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos two_pos hpos) hn
  have hn1 : 0 < n := Nat.cast_pos.mp hn0
  have h1 : (square n).Nonempty := ⟨_, mem_square hn1 hn1⟩
  have h2 := cheeger_mul_le rider h1
  have h3 : (edgeBoundary rider (square n) : ℝ) ≤ 4 * (n * n) + 16 * n := by
    exact_mod_cast edgeBoundary_square_le n
  have h4 : Fintype.card (Letter × Bool) = 8 := by
    simp [Letter]
  rw [h4, card_square] at h2
  push_cast at h2
  have h5 : 2 < (n : ℝ) * (cheeger rider - 1 / 2) := (div_lt_iff₀ hpos).mp hn
  have h6 : 0 < (n : ℝ) * ((n : ℝ) * (cheeger rider - 1 / 2) - 2) :=
    mul_pos hn0 (by linarith)
  nlinarith

end KassabovPak

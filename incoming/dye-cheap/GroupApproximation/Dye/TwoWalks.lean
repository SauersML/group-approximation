import GroupApproximation.Dye.BlockOrders
import GroupApproximation.Dye.Patterns
import GroupApproximation.Dye.Scales
import GroupApproximation.Dye.Shuffles

/-!
# The walks of `Q` and `T`

Let `q = 2 ^ (i + 5)`.  A block of level `i` has one of `q ^ 2` types `a + q b`, which are given by
its number in the block of level `i + 1`.  A block of level `i + 1` and type `f` is visited in `q`
*phases* `t`.  In the phase `t` come the types `(a, b)` on the graph of the row `t` of the pattern
`f`, one after the other, again and again: `Q` stays at each of them for `2 ^ S i` steps, and `T`
for `2 ^ R i` steps only.

* The odometer, `Q` and `T` are `φ`-integrably orbit equivalent, each one to the next
  (`Scales.odometer_long`, `Scales.long_short`).
* Along `T` the type of level `i` is a function of the type of level `i + 1` and the place
  (`Scales.typ_eq_place`).
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

/-- The letter of the pattern `f` in the column `a` and the row `t`, for `2 ^ (i + 5)` letters. -/
noncomputable def pattern (i f a : ℕ) : Equiv.Perm ℕ :=
  (exists_patterns (k := i + 5) (by omega)).choose f a

theorem pattern_lt_iff (i f a t : ℕ) : pattern i f a t < 2 ^ (i + 5) ↔ t < 2 ^ (i + 5) :=
  (exists_patterns (k := i + 5) (by omega)).choose_spec.1 f a t

theorem card_pattern_eq_le (i : ℕ) {f f' : ℕ} (hf : f < 2 ^ (2 * (i + 5) + 2))
    (hf' : f' < 2 ^ (2 * (i + 5) + 2)) (hne : f ≠ f') {t t' : ℕ} (ht : t < 2 ^ (i + 5))
    (ht' : t' < 2 ^ (i + 5)) :
    #{a ∈ range (2 ^ (i + 5)) | pattern i f a t = pattern i f' a t'} ≤ 3 :=
  (exists_patterns (k := i + 5) (by omega)).choose_spec.2 f f' hf hf' hne t t' ht ht'

namespace Scales

variable {φ : ℝ≥0 → ℝ≥0} (c : Scales φ)

theorem strictMono_h : StrictMono c.h := strictMono_nat_of_lt_succ fun i ↦ by
  have h1 := c.h_succ i
  have h2 := c.h_lt i
  have h3 := c.R_le i
  have h4 := c.S_le i
  have h5 := c.S'_le i
  omega

/-- The numbers of values of the digits of a block number of level `i`. -/
def shape (i : ℕ) : Shape where
  r := 2 ^ (c.R i - c.h i)
  v := 2 ^ (c.S i - c.R i)
  E := 2 ^ (c.S' i - c.S i)
  q := 2 ^ (i + 5)
  G := 2 ^ (c.m i - (i + 5) - c.S' i)
  r_pos := Nat.two_pow_pos _
  v_pos := Nat.two_pow_pos _
  E_pos := Nat.two_pow_pos _
  q_pos := Nat.two_pow_pos _
  G_pos := Nat.two_pow_pos _

theorem shape_q (i : ℕ) : (c.shape i).q = 2 ^ (i + 5) := rfl

theorem shape_r (i : ℕ) : (c.shape i).r = 2 ^ (c.R i - c.h i) := rfl

theorem shape_rv (i : ℕ) : (c.shape i).r * (c.shape i).v = 2 ^ (c.S i - c.h i) := by
  have h2 := c.h_lt i
  have h3 := c.R_le i
  change 2 ^ (c.R i - c.h i) * 2 ^ (c.S i - c.R i) = _
  rw [← pow_add]
  congr 1
  omega

theorem shape_rvE (i : ℕ) :
    (c.shape i).r * (c.shape i).v * (c.shape i).E = 2 ^ (c.S' i - c.h i) := by
  have h2 := c.h_lt i
  have h3 := c.R_le i
  have h4 := c.S_le i
  rw [shape_rv]
  change _ * 2 ^ (c.S' i - c.S i) = _
  rw [← pow_add]
  congr 1
  omega

theorem shape_rvEG (i : ℕ) :
    (c.shape i).r * (c.shape i).q * (c.shape i).v * (c.shape i).E * (c.shape i).G =
      2 ^ (c.m i - c.h i) := by
  have h2 := c.h_lt i
  have h3 := c.R_le i
  have h4 := c.S_le i
  have h5 := c.S'_le i
  have h6 : (c.shape i).r * (c.shape i).q * (c.shape i).v * (c.shape i).E * (c.shape i).G =
      (c.shape i).r * (c.shape i).v * (c.shape i).E * ((c.shape i).q * (c.shape i).G) := by ring
  rw [h6, shape_rvE]
  change _ * (2 ^ (i + 5) * 2 ^ (c.m i - (i + 5) - c.S' i)) = _
  rw [← pow_add, ← pow_add]
  congr 1
  omega

theorem shape_size (i : ℕ) : (c.shape i).size = 2 ^ (c.h (i + 1) - c.h i) := by
  have h1 := c.h_succ i
  have h2 := c.h_lt i
  have h3 := c.R_le i
  have h4 := c.S_le i
  have h5 := c.S'_le i
  have h6 : (c.shape i).size =
      (c.shape i).r * (c.shape i).q * (c.shape i).v * (c.shape i).E * (c.shape i).G *
        (c.shape i).q := by
    unfold Shape.size
    ring
  rw [h6, shape_rvEG, shape_q, ← pow_add]
  congr 1
  omega

/-- The type of the block with the number `x`. -/
def typeOf (i x : ℕ) : ℕ :=
  (c.shape i).col x + 2 ^ (i + 5) * (c.shape i).letter x

theorem col_lt (i x : ℕ) : (c.shape i).col x < 2 ^ (i + 5) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem letter_lt (i x : ℕ) : (c.shape i).letter x < 2 ^ (i + 5) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The types of the blocks. -/
noncomputable def typing : Typing c.h where
  h_zero := c.h_zero
  strictMono_h := c.strictMono_h
  typ i z := c.typeOf i (blockNo c.h i z)
  measurable_typ i := (Measurable.of_discrete (f := c.typeOf i)).comp (measurable_blockNo _ i)
  typ_eq i z z' ha := congrArg (c.typeOf i) (div_pos_eq _ ha)

/-- The type of the block of level `i` of `z`. -/
noncomputable def typ (i : ℕ) (z : ℤ_[2]) : ℕ := c.typing.typ i z

theorem typ_eq_typeOf (i : ℕ) (z : ℤ_[2]) : c.typ i z = c.typeOf i (blockNo c.h i z) := rfl

theorem typ_lt (i : ℕ) (z : ℤ_[2]) : c.typ i z < 2 ^ (2 * (i + 5)) := by
  have h1 := c.col_lt i (blockNo c.h i z)
  have h2 := Nat.mul_le_mul_left (2 ^ (i + 5)) (c.letter_lt i (blockNo c.h i z))
  rw [Nat.mul_succ, ← pow_add] at h2
  rw [typ_eq_typeOf, two_mul]
  unfold typeOf
  omega

theorem blockNo_lt_size (i : ℕ) (z : ℤ_[2]) : blockNo c.h i z < (c.shape i).size := by
  rw [shape_size]
  exact blockNo_lt c.typing i z

/-- The order with long runs: this is the walk of `Q`. -/
noncomputable def longOrder : BlockOrder c.typing where
  ord i f := (c.shape i).long (pattern i f)
  ord_lt i z x hx := by
    rw [← shape_size] at hx ⊢
    exact Shape.long_lt (pattern_lt_iff i _) hx
  ord_inj i z x x' hx hx' h := by
    rw [← shape_size] at hx hx'
    exact Shape.long_inj (pattern_lt_iff i _) hx hx' h

/-- The order with short runs: this is the walk of `T`. -/
noncomputable def shortOrder : BlockOrder c.typing where
  ord i f := (c.shape i).short (pattern i f)
  ord_lt i z x hx := by
    rw [← shape_size] at hx ⊢
    exact Shape.short_lt (pattern_lt_iff i _) hx
  ord_inj i z x x' hx hx' h := by
    rw [← shape_size] at hx hx'
    exact Shape.short_inj (pattern_lt_iff i _) hx hx' h

/-! ## The two cheap steps -/

section Cheap

variable (hφ : Monotone φ)

include hφ

theorem cheap_next (i : ℕ) : φ (2 ^ (c.h (i + 1) + 1)) * 2 ^ (i + 1) ≤ 2 ^ c.S' i := by
  have h1 := c.h_succ i
  refine le_trans (mul_le_mul_left (hφ ?_) _) (c.cheap_S' i)
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem cheap_long (i : ℕ) :
    φ (2 ^ (c.S' i + 2 * (i + 5))) * 2 ^ (i + 1) ≤ 2 ^ c.S i :=
  le_trans (mul_le_mul_left (hφ (pow_le_pow_right₀ one_le_two (by omega))) _) (c.cheap_S i)

theorem cheap_short (i : ℕ) :
    φ (2 ^ (c.S i + (i + 5) + 1)) * 2 ^ (i + 1) ≤ 2 ^ c.R i :=
  le_trans (mul_le_mul_left (hφ (pow_le_pow_right₀ one_le_two (by omega))) _) (c.cheap_R i)

omit hφ in
theorem le_levels (i : ℕ) : (c.h i ≤ c.R i ∧ c.R i ≤ c.h (i + 1)) ∧
    (c.h i ≤ c.S i ∧ c.S i ≤ c.h (i + 1)) ∧ (c.h i ≤ c.S' i ∧ c.S' i ≤ c.h (i + 1)) := by
  have h1 := c.h_succ i
  have h2 := c.h_lt i
  have h3 := c.R_le i
  have h4 := c.S_le i
  have h5 := c.S'_le i
  omega

omit hφ in
/-- The products of the shape as powers of two. -/
theorem shape_long (i : ℕ) :
    (c.shape i).r * (c.shape i).v * (c.shape i).q * (c.shape i).E =
        2 ^ (c.S' i - c.h i) * 2 ^ (i + 5) ∧
      (c.shape i).r * (c.shape i).v * (c.shape i).E * (c.shape i).q * (c.shape i).q =
        2 ^ (c.S' i + 2 * (i + 5) - c.h i) ∧
      2 * ((c.shape i).r * (c.shape i).v * (c.shape i).q) = 2 ^ (c.S i + (i + 5) + 1 - c.h i) := by
  obtain ⟨-, ⟨h1, -⟩, h2, -⟩ := c.le_levels i
  refine ⟨?_, ?_, ?_⟩
  · rw [← shape_rvE, ← c.shape_q]
    ring
  · rw [shape_rvE, shape_q, ← pow_add, ← pow_add]
    congr 1
    omega
  · rw [shape_rv, shape_q, ← pow_add, ← pow_succ']
    congr 1
    omega

theorem odometer_long {Q : ℤ_[2] ≃ᵐ ℤ_[2]} (hQ : c.longOrder.walk.Follows Q) :
    IntegrablyOrbitEquivalent φ haar odometer haar Q := by
  have hle : ∀ i, 2 ^ (c.S' i - c.h i) * 2 ^ (i + 5) ≤ 2 ^ (c.S' i + 2 * (i + 5) - c.h i) := by
    intro i
    obtain ⟨-, -, h2, -⟩ := c.le_levels i
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine Walk.integrablyOrbitEquivalent hφ (BlockOrder.follows_idOrder (t := c.typing)) hQ ?_ ?_
  · -- the steps of `Q` along the odometer
    refine BlockOrder.cheap_of_jumps hφ c.S c.S' (fun i ↦ c.S' i + 2 * (i + 5))
      (fun i ↦ (c.le_levels i).2.1) (fun i ↦ (c.le_levels i).2.2)
      (fun i ↦ (c.le_levels i).2.2.1.trans (Nat.le_add_right _ _)) (c.cheap_long hφ)
      (c.cheap_next hφ) fun i z x x' hx hx' h ↦ ?_
    rw [← shape_size] at hx hx'
    rcases Shape.of_long_succ (pattern_lt_iff i _) hx hx' h with h1 | ⟨h1, h2⟩ | h1
    · exact Or.inl h1
    · rw [shape_rv] at h1
      rw [(c.shape_long i).2.1] at h2
      exact Or.inr (Or.inl ⟨h1, h2⟩)
    · rw [(c.shape_long i).1] at h1
      exact Or.inr (Or.inr ((Nat.dvd_mul_right _ _).trans h1))
  · -- the steps of the odometer along `Q`
    refine BlockOrder.cheap_of_jumps hφ c.S c.S' (fun i ↦ c.S' i + 2 * (i + 5))
      (fun i ↦ (c.le_levels i).2.1) (fun i ↦ (c.le_levels i).2.2)
      (fun i ↦ (c.le_levels i).2.2.1.trans (Nat.le_add_right _ _)) (c.cheap_long hφ)
      (c.cheap_next hφ) fun i z x x' hx hx' h ↦ ?_
    rw [← shape_size] at hx hx'
    have h' : x' = x + 1 := h
    subst h'
    rcases Shape.long_succ (pattern_lt_iff i (c.typing.typ (i + 1) z)) hx' with h1 | ⟨h1, h2⟩ | h1
    · exact Or.inl h1
    · rw [shape_rv] at h1
      rw [(c.shape_long i).1] at h2
      exact Or.inr (Or.inl ⟨h1, h2.trans_le (hle i)⟩)
    · rw [shape_rvE] at h1
      exact Or.inr (Or.inr h1)

theorem long_short {Q T : ℤ_[2] ≃ᵐ ℤ_[2]} (hQ : c.longOrder.walk.Follows Q)
    (hT : c.shortOrder.walk.Follows T) : IntegrablyOrbitEquivalent φ haar Q haar T := by
  have hJ : ∀ i, c.h i ≤ c.S i + (i + 5) + 1 := fun i ↦ by
    have h1 := (c.le_levels i).2.1.1
    omega
  refine Walk.integrablyOrbitEquivalent hφ hQ hT ?_ ?_
  · refine BlockOrder.cheap_of_jumps hφ c.R c.S' (fun i ↦ c.S i + (i + 5) + 1)
      (fun i ↦ (c.le_levels i).1) (fun i ↦ (c.le_levels i).2.2) hJ (c.cheap_short hφ)
      (c.cheap_next hφ) fun i z x x' hx hx' h ↦ ?_
    rw [← shape_size] at hx hx'
    rcases Shape.long_of_short_succ (pattern_lt_iff i _) hx hx' h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · rw [(c.shape_long i).2.2] at h2
      exact Or.inr (Or.inl ⟨h1, h2⟩)
  · refine BlockOrder.cheap_of_jumps hφ c.R c.S' (fun i ↦ c.S i + (i + 5) + 1)
      (fun i ↦ (c.le_levels i).1) (fun i ↦ (c.le_levels i).2.2) hJ (c.cheap_short hφ)
      (c.cheap_next hφ) fun i z x x' hx hx' h ↦ ?_
    rw [← shape_size] at hx hx'
    rcases Shape.short_of_long_succ (pattern_lt_iff i _) hx hx' h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · rw [(c.shape_long i).2.2] at h2
      exact Or.inr (Or.inl ⟨h1, h2⟩)

end Cheap

/-! ## The types along `T` -/

/-- The place of `z` in its block of level `i`, for the walk of `T`. -/
noncomputable def place (i : ℕ) (z : ℤ_[2]) : ℕ := c.shortOrder.walk.p i z

/-- The type of level `i` at the place `v` of a block of level `i + 1` and type `f`. -/
noncomputable def typeAt (i f v : ℕ) : ℕ :=
  v / 2 ^ c.R i % 2 ^ (i + 5) +
    2 ^ (i + 5) * pattern i f (v / 2 ^ c.R i % 2 ^ (i + 5)) (v / 2 ^ c.m i)

theorem place_div_lt (i : ℕ) (z : ℤ_[2]) : c.place (i + 1) z / 2 ^ c.m i < 2 ^ (i + 5) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add, ← c.h_succ]
  exact c.shortOrder.walk.p_lt (i + 1) z

theorem typ_eq_typeAt (i : ℕ) (z : ℤ_[2]) :
    c.typ i z = c.typeAt i (c.typ (i + 1) z) (c.place (i + 1) z) := by
  obtain ⟨⟨h1, -⟩, -⟩ := c.le_levels i
  have hm : c.h i ≤ c.m i := by
    have h2 := c.S'_le i
    have h3 := (c.le_levels i).2.2.1
    omega
  have hx := c.blockNo_lt_size i z
  have hd : ∀ a, c.h i ≤ a → c.place (i + 1) z / 2 ^ a =
      (c.shape i).short (pattern i (c.typ (i + 1) z)) (blockNo c.h i z) / 2 ^ (a - c.h i) := by
    intro a ha
    have h2 := c.shortOrder.place_div i z
    have h3 : c.place (i + 1) z / 2 ^ a = c.place (i + 1) z / 2 ^ c.h i / 2 ^ (a - c.h i) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' ha]
    rw [h3]
    exact congrArg (· / 2 ^ (a - c.h i)) h2
  have hcol := Shape.col_eq_short (pattern_lt_iff i (c.typ (i + 1) z)) hx
  have hrow := Shape.row_eq_short (pattern_lt_iff i (c.typ (i + 1) z)) hx
  rw [shape_r, shape_q, ← hd _ h1] at hcol
  rw [shape_rvEG, ← hd _ hm] at hrow
  unfold Shape.row at hrow
  rw [Equiv.symm_apply_eq] at hrow
  rw [typ_eq_typeOf]
  unfold typeOf typeAt
  rw [hrow, hcol]

/-- All types have the probability `1 / q ^ 2`. -/
theorem measureReal_typ_eq_le (i l : ℕ) :
    haar.real {z | c.typ i z = l} ≤ (1 / 2) ^ (2 * (i + 5)) := by
  have hS : c.h i ≤ c.S' i := (c.le_levels i).2.2.1
  have hS' : c.S' i + 2 * (i + 5) ≤ c.h (i + 1) := by
    have h1 := c.S'_le i
    have h2 := c.h_succ i
    omega
  -- the type can be read off from a window of digits
  have hw : ∀ z, win (c.S' i) (2 * (i + 5)) z =
      (c.shape i).letter (blockNo c.h i z) + 2 ^ (i + 5) * (c.shape i).col (blockNo c.h i z) := by
    intro z
    have h1 : win (c.S' i) (2 * (i + 5)) z =
        pos (c.h (i + 1)) z / 2 ^ c.S' i % (2 ^ (i + 5) * 2 ^ (i + 5)) := by
      unfold win
      rw [← pos_mod hS', pow_add, Nat.mod_mul_right_div_self, two_mul, pow_add]
    have h2 : ∀ a, blockNo c.h i z / 2 ^ (c.S' i - c.h i) = pos (c.h (i + 1)) z / 2 ^ c.S' i ∧
        blockNo c.h i z / (2 ^ (c.S' i - c.h i) * a) = pos (c.h (i + 1)) z / 2 ^ c.S' i / a := by
      intro a
      have h3 : blockNo c.h i z / 2 ^ (c.S' i - c.h i) = pos (c.h (i + 1)) z / 2 ^ c.S' i := by
        unfold blockNo
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hS]
      exact ⟨h3, by rw [← Nat.div_div_eq_div_mul, h3]⟩
    unfold Shape.letter Shape.col
    rw [shape_rvE, shape_q, (h2 1).1, (h2 _).2, h1, Nat.mod_mul]
  have hs : {z | c.typ i z = l} ⊆ {z | win (c.S' i) (2 * (i + 5)) z =
      l / 2 ^ (i + 5) + 2 ^ (i + 5) * (l % 2 ^ (i + 5))} := by
    intro z hz
    have h1 : (c.shape i).col (blockNo c.h i z) +
        2 ^ (i + 5) * (c.shape i).letter (blockNo c.h i z) = l := hz
    have h2 := c.col_lt i (blockNo c.h i z)
    have h3 : l / 2 ^ (i + 5) = (c.shape i).letter (blockNo c.h i z) := by
      rw [← h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, zero_add]
    have h4 : l % 2 ^ (i + 5) = (c.shape i).col (blockNo c.h i z) := by
      rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    rw [Set.mem_setOf_eq, hw, h3, h4]
  refine (measureReal_mono hs).trans ?_
  generalize l / 2 ^ (i + 5) + 2 ^ (i + 5) * (l % 2 ^ (i + 5)) = l'
  generalize c.S' i = r
  generalize 2 * (i + 5) = k
  have h1 := haar_le_of_tiles (r + k) (E := {z | win r k z = l'}) (E' := Set.univ)
    (measurable_win r k (MeasurableSet.singleton l')) MeasurableSet.univ (c := (1 / 2) ^ k)
    (by positivity) (Eventually.of_forall fun z _ ↦ ?_)
  · rwa [probReal_univ, mul_one] at h1
  · rw [cnt_of_forall (P := fun q ↦ z + (q : ℕ) ∈ (Set.univ : Set ℤ_[2])) fun _ _ ↦ Set.mem_univ _]
    have h2 : (1 / 2 : ℝ) ^ k * ((2 ^ (r + k) : ℕ) : ℝ) = 2 ^ r := by
      push_cast
      rw [pow_add, mul_left_comm, ← mul_pow, one_div_mul_cancel (two_ne_zero' ℝ), one_pow, mul_one]
    rw [h2]
    by_cases hl : l' < 2 ^ k
    · have h3 := card_eq_cnt.symm.trans (card_filter_win_eq (r := r) hl z)
      exact_mod_cast h3.le
    · rw [cnt_of_forall_not fun q _ (h4 : win r k (z + (q : ℕ)) = l') ↦ hl (h4 ▸ win_lt r k _),
        Nat.cast_zero]
      positivity

end Scales

end NoQuantitativeDye

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Function.Iterate
import GroupApproximation.Growth.Line.Moves

/-!
# Powers of the generator on functions of finitely many sites

Let the moves be local, with at most `b` moves changing a given site, at most `c` sites seen by a move,
and each move bounded by `M`.  If `F` sees at most `s` sites and `|F| ≤ B`, then the `k`-th power of the
generator satisfies `|A.gen^[k] F| ≤ B * (b * M * (s + c)) ^ k * k!` (`Moves.Range.iterate_le`).  For
`A.gen^[k] F` is a sum over words of `k` moves; the letter number `i + 1` must change one of the at most
`s + c * i` sites seen so far.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth

variable {V J E Ω : Type*}

/-! ### Functions of finitely many sites -/

theorem Sees.mono {val : Ω → V → E} {S T : Finset V} {F : Ω → ℝ} (hF : Sees val S F) (h : S ⊆ T) :
    Sees val T F :=
  fun g g' e ↦ hF g g' fun v hv ↦ e v (h hv)

theorem Sees.sum {val : Ω → V → E} {S : Finset V} {α : Type*} {s : Finset α} {G : α → Ω → ℝ}
    (hG : ∀ a ∈ s, Sees val S (G a)) : Sees val S fun h ↦ ∑ a ∈ s, G a h :=
  fun g g' e ↦ Finset.sum_congr rfl fun a ha ↦ hG a ha g g' e

theorem IsLocal.nearly {val : Ω → V → E} {F : Ω → ℝ} (hF : IsLocal val F) : NearlyLocal val F := by
  obtain ⟨⟨S, hS⟩, hB⟩ := hF
  refine ⟨fun ε hε ↦ ⟨S, fun h h' e ↦ ?_⟩, hB⟩
  rw [hS h h' e, sub_self, abs_zero]
  exact hε.le

namespace Moves.Range

variable [DecidableEq V] {A : Moves V J E Ω} {b c : ℕ} {M : ℝ}

/-- The moves that change one of the sites in `S`. -/
noncomputable def touch (R : A.Range b c M) (S : Finset V) : Finset J :=
  open Classical in S.biUnion R.near.choose

/-- The sites seen by these moves, together with `S`. -/
noncomputable def reach (R : A.Range b c M) (S : Finset V) : Finset V :=
  S ∪ (R.touch S).biUnion R.look.choose

theorem card_touch (R : A.Range b c M) (S : Finset V) : (R.touch S).card ≤ S.card * b := by
  classical
  exact Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ R.near.choose_spec.1 v

theorem move_eq_zero (R : A.Range b c M) {S : Finset V} {F : Ω → ℝ} (hF : Sees A.val S F) {j : J}
    (hj : j ∉ R.touch S) : A.move j F = 0 := by
  classical
  refine R.near.choose_spec.2 j S F hF fun v hv h ↦ hj ?_
  exact Finset.mem_biUnion.mpr ⟨v, hv, h⟩

theorem move_sees (R : A.Range b c M) {S : Finset V} {F : Ω → ℝ} (hF : Sees A.val S F) (j : J) :
    Sees A.val (S ∪ R.look.choose j) (A.move j F) :=
  R.look.choose_spec.2 j S F hF

theorem card_look (R : A.Range b c M) (S : Finset V) (j : J) :
    (S ∪ R.look.choose j).card ≤ S.card + c :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (R.look.choose_spec.1 j) _)

theorem look_subset (R : A.Range b c M) {S : Finset V} {j : J} (hj : j ∈ R.touch S) :
    S ∪ R.look.choose j ⊆ R.reach S :=
  Finset.union_subset_union_right (Finset.subset_biUnion_of_mem R.look.choose hj)

/-- The generator of a function that sees the sites in `S` is a finite sum. -/
theorem gen_eq (R : A.Range b c M) {S : Finset V} {F : Ω → ℝ} (hF : Sees A.val S F) :
    A.gen F = fun h ↦ ∑ j ∈ R.touch S, A.move j F h := by
  funext h
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  by_contra h1
  exact hj (congrFun (R.move_eq_zero hF h1) h)

theorem gen_sees (R : A.Range b c M) {S : Finset V} {F : Ω → ℝ} (hF : Sees A.val S F) :
    Sees A.val (R.reach S) (A.gen F) := by
  rw [R.gen_eq hF]
  exact Sees.sum fun j hj ↦ (R.move_sees hF j).mono (R.look_subset hj)

theorem gen_local (R : A.Range b c M) {F : Ω → ℝ} (hF : IsLocal A.val F) :
    IsLocal A.val (A.gen F) := by
  obtain ⟨⟨S, hS⟩, B, hB⟩ := hF
  refine ⟨⟨R.reach S, R.gen_sees hS⟩, (R.touch S).card • (M * B), fun h ↦ ?_⟩
  rw [R.gen_eq hS]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ R.bound j F B hB h)

theorem iterate_local (R : A.Range b c M) {F : Ω → ℝ} (hF : IsLocal A.val F) (k : ℕ) :
    IsLocal A.val (A.gen^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact R.gen_local ih

theorem gen_sum (R : A.Range b c M) {S : Finset V} {α : Type*} {s : Finset α} {G : α → Ω → ℝ}
    (hG : ∀ a ∈ s, Sees A.val S (G a)) :
    A.gen (fun h ↦ ∑ a ∈ s, G a h) = fun h ↦ ∑ a ∈ s, A.gen (G a) h := by
  have e : (fun h ↦ ∑ a ∈ s, G a h) = ∑ a ∈ s, G a := by
    funext h
    rw [Finset.sum_apply]
  funext h
  have h1 : ∑ a ∈ s, A.gen (G a) h = ∑ a ∈ s, ∑ j ∈ R.touch S, A.move j (G a) h :=
    Finset.sum_congr rfl fun a ha ↦ congrFun (R.gen_eq (hG a ha)) h
  have h2 : A.gen (fun h ↦ ∑ a ∈ s, G a h) h =
      ∑ j ∈ R.touch S, A.move j (fun h ↦ ∑ a ∈ s, G a h) h :=
    congrFun (R.gen_eq (Sees.sum hG)) h
  rw [h2, h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e, map_sum, Finset.sum_apply]

theorem iterate_sum (R : A.Range b c M) {α : Type*} {s : Finset α} (k : ℕ) :
    ∀ {S : Finset V} {G : α → Ω → ℝ}, (∀ a ∈ s, Sees A.val S (G a)) →
      A.gen^[k] (fun h ↦ ∑ a ∈ s, G a h) = fun h ↦ ∑ a ∈ s, A.gen^[k] (G a) h := by
  induction k with
  | zero => exact fun _ ↦ rfl
  | succ k ih =>
    intro S G hG
    simp only [Function.iterate_succ_apply]
    rw [R.gen_sum hG]
    exact ih fun a ha ↦ R.gen_sees (hG a ha)

/-- The bound for the powers of the generator, as a product. -/
theorem iterate_le_prod (R : A.Range b c M) (k : ℕ) :
    ∀ (s : ℕ) (S : Finset V) (F : Ω → ℝ) (B : ℝ), Sees A.val S F → S.card ≤ s →
      (∀ h, |F h| ≤ B) → ∀ h,
        |A.gen^[k] F h| ≤ (∏ i ∈ Finset.range k, (b * M * (s + c * i) : ℝ)) * B := by
  have hM := R.nonneg
  induction k with
  | zero =>
    intro s S F B _ _ hB h
    simpa using hB h
  | succ k ih =>
    intro s S F B hF hS hB h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h)
    have h1 : A.gen^[k + 1] F = fun h ↦ ∑ j ∈ R.touch S, A.gen^[k] (A.move j F) h := by
      rw [Function.iterate_succ_apply, R.gen_eq hF]
      exact R.iterate_sum k fun j hj ↦ (R.move_sees hF j).mono (R.look_subset hj)
    have h2 : ∀ j ∈ R.touch S, |A.gen^[k] (A.move j F) h| ≤
        (∏ i ∈ Finset.range k, (b * M * ((s + c : ℕ) + c * i) : ℝ)) * (M * B) := fun j _ ↦
      ih (s + c) _ _ _ (R.move_sees hF j) ((R.card_look S j).trans (Nat.add_le_add_right hS c))
        (R.bound j F B hB) h
    have h3 : 0 ≤ (∏ i ∈ Finset.range k, (b * M * ((s + c : ℕ) + c * i) : ℝ)) * (M * B) :=
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) (mul_nonneg hM hB0)
    have h4 : ((R.touch S).card : ℝ) ≤ (s : ℝ) * b := by
      exact_mod_cast (R.card_touch S).trans (Nat.mul_le_mul_right b hS)
    have h5 : ∏ i ∈ Finset.range (k + 1), (b * M * (s + c * i) : ℝ) =
        (∏ i ∈ Finset.range k, (b * M * ((s + c : ℕ) + c * i) : ℝ)) * (b * M * s) := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      · push_cast
        ring
    rw [h1, h5]
    calc |∑ j ∈ R.touch S, A.gen^[k] (A.move j F) h|
        ≤ ∑ j ∈ R.touch S, |A.gen^[k] (A.move j F) h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (R.touch S).card •
          ((∏ i ∈ Finset.range k, (b * M * ((s + c : ℕ) + c * i) : ℝ)) * (M * B)) :=
        Finset.sum_le_card_nsmul _ _ _ h2
      _ ≤ (s * b : ℝ) * ((∏ i ∈ Finset.range k, (b * M * ((s + c : ℕ) + c * i) : ℝ)) * (M * B)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h4 h3
      _ = _ := by ring

/-- **The powers of the generator grow at most like `a ^ k * k!`.** -/
theorem iterate_le (R : A.Range b c M) {s : ℕ} {S : Finset V} {F : Ω → ℝ} {B : ℝ}
    (hF : Sees A.val S F) (hS : S.card ≤ s) (hB : ∀ h, |F h| ≤ B) (k : ℕ) (h : Ω) :
    |A.gen^[k] F h| ≤ B * ((b * M * (s + c)) ^ k * (k.factorial : ℝ)) := by
  have hM := R.nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h)
  refine (R.iterate_le_prod k s S F B hF hS hB h).trans ?_
  rw [mul_comm _ B]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have h1 : ∏ i ∈ Finset.range k, (b * M * (s + c * i) : ℝ) ≤
      ∏ i ∈ Finset.range k, (b * M * (s + c)) * ((i + 1 : ℕ) : ℝ) := by
    refine Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [mul_assoc (b * M : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg b) hM)
    have h2 : (0 : ℝ) ≤ s * i := by positivity
    have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    push_cast
    linarith [mul_add (s + c : ℝ) i 1, add_mul (s : ℝ) c i]
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]

end Moves.Range

end GroupApproximation.Growth

import GroupApproximation.Branch.Alt5
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Free products of finite groups: residually finite, with an unbounded quasimorphism

Every element of a free product is a reduced word in a unique way: no letter is `1`, and neighbours come from different
factors. The free product acts on the reduced words from the left.

* `letterSum c g` is the sum of the numbers `c s` over the letters `s` of the word of `g`. If `c s⁻¹ = - c s` and
  `|c s| ≤ 1`, it is a quasimorphism with defect at most `3` (`abs_letterSum_le`; after P. Rolli). Write the letters of
  `g` in front of the word of `h`, one after the other, from the last to the first. As long as they cancel, nothing is
  lost, because `c s⁻¹ = - c s`. When for the first time a letter does not cancel, it may melt with the letter that
  stands there, and this costs at most `3`. After that all other letters are just put in front.
* `cut n` is the action on the reduced words with at most `n` letters: a factor moves a word only if there is room for
  one more letter. A reduced word with at most `n` letters, applied to the empty word, gives itself (`cut_prod`). So an
  element that is not `1` acts nontrivially for all large `n`, and if the free product has finitely many finite factors,
  it is residually finite (`eventually_notMem_ker_cut`).

At the end this is used for the free product `FreeAlt` of two copies of the alternating group on five points.
-/

set_option autoImplicit false

open Equiv Monoid

namespace BranchGroup

section Words

variable {ι : Type} {M : ι → Type} [∀ i, Group (M i)]

/-- The sum of the values of `c` over the letters of a reduced word. -/
def total (c : ∀ i, M i → ℝ) (w : CoprodI.Word M) : ℝ := (w.toList.map fun l => c l.1 l.2).sum

theorem total_empty (c : ∀ i, M i → ℝ) : total c (CoprodI.Word.empty : CoprodI.Word M) = 0 := rfl

theorem total_cons (c : ∀ i, M i → ℝ) {i : ι} (m : M i) (w : CoprodI.Word M) (h1 : w.fstIdx ≠ some i) (h2 : m ≠ 1) :
    total c (CoprodI.Word.cons m w h1 h2) = c i m + total c w := by
  simp only [total, CoprodI.Word.cons, List.map_cons, List.sum_cons]

variable [∀ i, DecidableEq (M i)]

theorem total_rcons {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) {i : ι} (p : CoprodI.Word.Pair M i) :
    total c (CoprodI.Word.rcons p) = c i p.head + total c p.tail := by
  by_cases h : p.head = 1
  · rw [CoprodI.Word.rcons, dif_pos h, h, hc, zero_add]
  · rw [CoprodI.Word.rcons, dif_neg h, total_cons]

theorem fstIdx_rcons {i : ι} (p : CoprodI.Word.Pair M i) (h : p.head ≠ 1) :
    (CoprodI.Word.rcons p).fstIdx = some i := by
  rw [CoprodI.Word.rcons, dif_neg h, CoprodI.Word.fstIdx_cons]

theorem length_rcons_le {i : ι} (p : CoprodI.Word.Pair M i) :
    (CoprodI.Word.rcons p).toList.length ≤ p.tail.toList.length + 1 := by
  by_cases h : p.head = 1
  · rw [CoprodI.Word.rcons, dif_pos h]
    exact Nat.le_succ _
  · rw [CoprodI.Word.rcons, dif_neg h]
    exact le_refl _

variable [DecidableEq ι]

/-- A word is its first letter from the factor `i`, or `1` if there is none, and the rest. -/
theorem total_eq {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) (i : ι) (w : CoprodI.Word M) :
    total c w = c i (CoprodI.Word.equivPair i w).head + total c (CoprodI.Word.equivPair i w).tail := by
  have h := total_rcons hc (CoprodI.Word.equivPair i w)
  rwa [← CoprodI.Word.equivPair_symm, Equiv.symm_apply_apply] at h

theorem total_of_smul {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) {i : ι} (m : M i) (w : CoprodI.Word M) :
    total c (CoprodI.of m • w) =
      c i (m * (CoprodI.Word.equivPair i w).head) + total c (CoprodI.Word.equivPair i w).tail := by
  rw [CoprodI.Word.of_smul_def]
  exact total_rcons hc _

theorem fstIdx_of_smul {i : ι} (m : M i) (w : CoprodI.Word M) (h : m * (CoprodI.Word.equivPair i w).head ≠ 1) :
    (CoprodI.of m • w).fstIdx = some i := by
  rw [CoprodI.Word.of_smul_def]
  exact fstIdx_rcons _ h

theorem head_eq_one {i : ι} {w : CoprodI.Word M} (h : w.fstIdx ≠ some i) :
    (CoprodI.Word.equivPair i w).head = 1 := by
  rw [CoprodI.Word.equivPair_eq_of_fstIdx_ne h]

theorem tail_eq_self {i : ι} {w : CoprodI.Word M} (h : w.fstIdx ≠ some i) :
    (CoprodI.Word.equivPair i w).tail = w := by
  rw [CoprodI.Word.equivPair_eq_of_fstIdx_ne h]

/-- A letter from another factor than the first letter is just put in front. -/
theorem smul_new {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) {i : ι} {m : M i} (hm : m ≠ 1) {w : CoprodI.Word M}
    (h : w.fstIdx ≠ some i) :
    total c (CoprodI.of m • w) = c i m + total c w ∧ (CoprodI.of m • w).fstIdx = some i := by
  refine ⟨?_, fstIdx_of_smul m w ?_⟩
  · rw [total_of_smul hc, head_eq_one h, tail_eq_self h, mul_one]
  · rw [head_eq_one h, mul_one]
    exact hm

/-! ### The quasimorphism -/

/-- The word of `u` in front of the word `w`: either nothing is lost, or at most `3` is lost and the first letter comes
from the same factor as the first letter of `u`. -/
theorem total_prod_smul {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) (hinv : ∀ i m, c i m⁻¹ = -c i m)
    (hb : ∀ i m, |c i m| ≤ 1) (u : CoprodI.Word M) :
    ∀ w : CoprodI.Word M, total c (u.prod • w) = total c u + total c w ∨
      (|total c (u.prod • w) - total c u - total c w| ≤ 3 ∧ (u.prod • w).fstIdx = u.fstIdx) := by
  induction u using CoprodI.Word.consRecOn with
  | empty =>
    intro w
    left
    rw [CoprodI.Word.prod_empty, one_smul, total_empty, zero_add]
  | cons i m u h1 h2 ih =>
    intro w
    obtain ⟨x, hx⟩ : ∃ x, x = u.prod • w := ⟨_, rfl⟩
    have h3 : (CoprodI.Word.cons m u h1 h2).prod • w = CoprodI.of m • x := by
      rw [CoprodI.Word.prod_cons, mul_smul, hx]
    have h4 := total_of_smul hc m x
    have h5 := total_eq hc i x
    have h6 := ih w
    rw [← hx] at h6
    rw [h3, total_cons, CoprodI.Word.fstIdx_cons]
    rcases h6 with h6 | ⟨h6, h7⟩
    · by_cases h8 : m * (CoprodI.Word.equivPair i x).head = 1
      · left
        have h9 : (CoprodI.Word.equivPair i x).head = m⁻¹ := eq_inv_of_mul_eq_one_right h8
        rw [h8, hc] at h4
        rw [h9, hinv] at h5
        linarith
      · right
        refine ⟨?_, fstIdx_of_smul m x h8⟩
        have a1 := abs_le.1 (hb i (m * (CoprodI.Word.equivPair i x).head))
        have a2 := abs_le.1 (hb i (CoprodI.Word.equivPair i x).head)
        have a3 := abs_le.1 (hb i m)
        refine abs_le.2 ⟨?_, ?_⟩
        · linarith [a1.1, a2.2, a3.2]
        · linarith [a1.2, a2.1, a3.1]
    · right
      have h8 : x.fstIdx ≠ some i := by
        rw [h7]
        exact h1
      obtain ⟨h9, h10⟩ := smul_new hc h2 h8
      refine ⟨?_, h10⟩
      have h11 : total c (CoprodI.of m • x) - (c i m + total c u) - total c w = total c x - total c u - total c w := by
        rw [h9]
        ring
      rw [h11]
      exact h6

/-- The sum of the values of `c` over the letters of the reduced word of `g`. -/
def letterSum (c : ∀ i, M i → ℝ) (g : CoprodI M) : ℝ := total c (g • (CoprodI.Word.empty : CoprodI.Word M))

theorem prod_smul_empty (g : CoprodI M) : (g • (CoprodI.Word.empty : CoprodI.Word M)).prod = g := by
  rw [CoprodI.Word.prod_smul, CoprodI.Word.prod_empty, mul_one]

theorem abs_letterSum_le {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) (hinv : ∀ i m, c i m⁻¹ = -c i m)
    (hb : ∀ i m, |c i m| ≤ 1) (g h : CoprodI M) : |letterSum c (g * h) - letterSum c g - letterSum c h| ≤ 3 := by
  have h1 := total_prod_smul hc hinv hb (g • (CoprodI.Word.empty : CoprodI.Word M))
    (h • (CoprodI.Word.empty : CoprodI.Word M))
  rw [prod_smul_empty, ← mul_smul] at h1
  rcases h1 with h1 | h1
  · have h2 : letterSum c (g * h) - letterSum c g - letterSum c h = 0 := by
      rw [letterSum, h1, letterSum, letterSum]
      ring
    rw [h2, abs_zero]
    norm_num
  · exact h1.1

/-- On the powers of a product of two letters from different factors the sum grows linearly. -/
theorem letterSum_pow {c : ∀ i, M i → ℝ} (hc : ∀ i, c i 1 = 0) {i j : ι} (hij : i ≠ j) {a : M i} {b : M j} (ha : a ≠ 1)
    (hb : b ≠ 1) (n : ℕ) : letterSum c ((CoprodI.of a * CoprodI.of b) ^ n) = n * (c i a + c j b) := by
  have key : ∀ n : ℕ, letterSum c ((CoprodI.of a * CoprodI.of b) ^ n) = n * (c i a + c j b) ∧
      ((CoprodI.of a * CoprodI.of b) ^ n • (CoprodI.Word.empty : CoprodI.Word M)).fstIdx ≠ some j := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [letterSum, pow_zero, one_smul, total_empty, Nat.cast_zero, zero_mul]
      · rw [pow_zero, one_smul]
        exact (Option.some_ne_none j).symm
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := smul_new hc hb h2
      have h5 : (CoprodI.of b • (CoprodI.of a * CoprodI.of b) ^ n • (CoprodI.Word.empty : CoprodI.Word M)).fstIdx ≠
          some i := by
        rw [h4]
        exact fun h => hij (Option.some.inj h).symm
      obtain ⟨h6, h7⟩ := smul_new hc ha h5
      have h8 : (CoprodI.of a * CoprodI.of b) ^ (n + 1) • (CoprodI.Word.empty : CoprodI.Word M) =
          CoprodI.of a • CoprodI.of b • (CoprodI.of a * CoprodI.of b) ^ n • CoprodI.Word.empty := by
        rw [pow_succ', mul_smul, mul_smul]
      refine ⟨?_, ?_⟩
      · rw [letterSum, h8, h6, h3]
        rw [letterSum] at h1
        rw [h1]
        push_cast
        ring
      · rw [h8, h7]
        exact fun h => hij (Option.some.inj h)
  exact (key n).1

/-! ### The action on short words -/

variable (M) in
/-- The reduced words with at most `n` letters. -/
abbrev Short (n : ℕ) : Type := {w : CoprodI.Word M // w.toList.length ≤ n}

/-- An element of a factor moves a short word only if there is room for one more letter. -/
def cutFun (n : ℕ) {i : ι} (m : M i) (w : Short M n) : Short M n :=
  if h : (CoprodI.Word.equivPair i w.1).tail.toList.length < n then
    ⟨CoprodI.of m • w.1, by
      rw [CoprodI.Word.of_smul_def]
      exact (length_rcons_le _).trans h⟩
  else w

theorem cutFun_pos {n : ℕ} {i : ι} (m : M i) {w : Short M n}
    (h : (CoprodI.Word.equivPair i w.1).tail.toList.length < n) : (cutFun n m w).1 = CoprodI.of m • w.1 := by
  rw [cutFun, dif_pos h]

theorem cutFun_neg {n : ℕ} {i : ι} (m : M i) {w : Short M n}
    (h : ¬(CoprodI.Word.equivPair i w.1).tail.toList.length < n) : cutFun n m w = w := by
  rw [cutFun, dif_neg h]

theorem cutFun_one {n : ℕ} {i : ι} (w : Short M n) : cutFun n (1 : M i) w = w := by
  by_cases h : (CoprodI.Word.equivPair i w.1).tail.toList.length < n
  · refine Subtype.ext ?_
    rw [cutFun_pos _ h, map_one, one_smul]
  · exact cutFun_neg _ h

theorem cutFun_mul {n : ℕ} {i : ι} (m m' : M i) (w : Short M n) :
    cutFun n (m * m') w = cutFun n m (cutFun n m' w) := by
  by_cases h : (CoprodI.Word.equivPair i w.1).tail.toList.length < n
  · have h1 : (CoprodI.Word.equivPair i (cutFun n m' w).1).tail.toList.length < n := by
      rw [cutFun_pos _ h, CoprodI.Word.equivPair_smul_same]
      exact h
    refine Subtype.ext ?_
    rw [cutFun_pos _ h, cutFun_pos _ h1, cutFun_pos _ h, map_mul, mul_smul]
  · rw [cutFun_neg m' h, cutFun_neg _ h, cutFun_neg _ h]

variable (M) in
/-- A factor acts on the short words. -/
def cutHom (n : ℕ) (i : ι) : M i →* Perm (Short M n) where
  toFun m :=
    { toFun := cutFun n m
      invFun := cutFun n m⁻¹
      left_inv := fun w => by rw [← cutFun_mul, inv_mul_cancel, cutFun_one]
      right_inv := fun w => by rw [← cutFun_mul, mul_inv_cancel, cutFun_one] }
  map_one' := Equiv.ext fun w => cutFun_one w
  map_mul' m m' := Equiv.ext fun w => cutFun_mul m m' w

variable (M) in
/-- The free product acts on the short words. -/
def cut (n : ℕ) : CoprodI M →* Perm (Short M n) := CoprodI.lift fun i => cutHom M n i

theorem cut_of (n : ℕ) {i : ι} (m : M i) (w : Short M n) : cut M n (CoprodI.of m) w = cutFun n m w := by
  rw [cut, CoprodI.lift_of]
  rfl

/-- A short word, applied to the empty word, gives itself. -/
theorem cut_prod (n : ℕ) (u : CoprodI.Word M) :
    u.toList.length ≤ n → (cut M n u.prod ⟨CoprodI.Word.empty, Nat.zero_le n⟩).1 = u := by
  induction u using CoprodI.Word.consRecOn with
  | empty =>
    intro _
    have h1 : cut M n (CoprodI.Word.empty : CoprodI.Word M).prod = 1 := by rw [CoprodI.Word.prod_empty, map_one]
    exact congrArg Subtype.val (DFunLike.congr_fun h1 _)
  | cons i m u h1 h2 ih =>
    intro h
    have h3 : u.toList.length < n := h
    have h4 := ih h3.le
    have h5 : (CoprodI.Word.equivPair i (cut M n u.prod ⟨CoprodI.Word.empty, Nat.zero_le n⟩).1).tail.toList.length <
        n := by
      rw [h4, tail_eq_self h1]
      exact h3
    rw [CoprodI.Word.prod_cons, map_mul, Perm.mul_apply, cut_of, cutFun_pos m h5, h4, CoprodI.Word.cons_eq_smul]

/-- An element that is not `1` acts nontrivially on the words with at most `n` letters, if `n` is large. -/
theorem notMem_ker_cut {g : CoprodI M} (hg : g ≠ 1) {n : ℕ}
    (hn : (g • (CoprodI.Word.empty : CoprodI.Word M)).toList.length ≤ n) : g ∉ (cut M n).ker := by
  intro h
  have h1 := cut_prod n (g • (CoprodI.Word.empty : CoprodI.Word M)) hn
  rw [prod_smul_empty, MonoidHom.mem_ker.1 h] at h1
  have h2 : (CoprodI.Word.empty : CoprodI.Word M) = g • (CoprodI.Word.empty : CoprodI.Word M) := h1
  have h3 := prod_smul_empty g
  rw [← h2, CoprodI.Word.prod_empty] at h3
  exact hg h3.symm

omit [∀ i, DecidableEq (M i)] [DecidableEq ι] in
theorem finite_short [Finite ι] [∀ i, Finite (M i)] (n : ℕ) : Finite (Short M n) := by
  have h : Finite {l : List (Σ i, M i) // l.length ≤ n} := (List.finite_length_le (Σ i, M i) n).to_subtype
  refine Finite.of_injective (fun w : Short M n => (⟨w.1.toList, w.2⟩ : {l : List (Σ i, M i) // l.length ≤ n})) ?_
  intro w _ h1
  exact Subtype.ext (CoprodI.Word.ext (congrArg Subtype.val h1))

theorem finiteIndex_ker_cut [Finite ι] [∀ i, Finite (M i)] (n : ℕ) : (cut M n).ker.FiniteIndex := by
  haveI := finite_short (M := M) n
  haveI : Finite (Perm (Short M n)) := inferInstance
  haveI : Finite (cut M n).range := inferInstance
  exact Subgroup.finiteIndex_ker (cut M n)

end Words

/-! ### Perfect and finitely generated -/

section Factors

variable {ι : Type} {M : ι → Type} [∀ i, Group (M i)]

/-- A free product of perfect groups is perfect. -/
theorem commutator_coprodI (h : ∀ i, commutator (M i) = ⊤) : commutator (CoprodI M) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  induction g using CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | of i m =>
    have h1 : m ∈ commutator (M i) := by
      rw [h i]
      exact Subgroup.mem_top m
    have h2 : (commutator (M i)).map (CoprodI.of : M i →* CoprodI M) ≤ commutator (CoprodI M) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h2 (Subgroup.mem_map_of_mem _ h1)
  | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy

/-- A free product of finitely many finite groups is finitely generated. -/
theorem fg_coprodI [Finite ι] [∀ i, Finite (M i)] : Group.FG (CoprodI M) := by
  refine Group.fg_def.2 ((Subgroup.fg_iff _).2 ⟨⋃ i, Set.range (CoprodI.of : M i →* CoprodI M), ?_, ?_⟩)
  · refine (Subgroup.eq_top_iff' _).2 fun g => ?_
    induction g using CoprodI.induction_on with
    | one => exact Subgroup.one_mem _
    | of i m => exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i, m, rfl⟩)
    | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  · exact Set.finite_iUnion fun i => Set.finite_range _

end Factors

/-! ### Two copies of the alternating group on five points -/

/-- The free product of two copies of `Alt5`. -/
abbrev FreeAlt : Type := CoprodI fun _ : Bool => Alt5

theorem commutator_freeAlt : commutator FreeAlt = ⊤ := commutator_coprodI fun _ => commutator_alt5

theorem fg_freeAlt : Group.FG FreeAlt := fg_coprodI

/-- The 3-cycle `0 → 1 → 2 → 0`. -/
def threeCycle : Alt5 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

theorem threeCycle_ne_one : threeCycle ≠ 1 := by decide +kernel

theorem threeCycle_ne_inv : threeCycle ≠ threeCycle⁻¹ := by decide +kernel

/-- `1` at the 3-cycle, `-1` at its inverse, and `0` elsewhere. -/
noncomputable def sign3 (s : Alt5) : ℝ := (if s = threeCycle then 1 else 0) - if s = threeCycle⁻¹ then 1 else 0

theorem sign3_one : sign3 1 = 0 := by
  have h1 : (1 : Alt5) ≠ threeCycle := fun h => threeCycle_ne_one h.symm
  have h2 : (1 : Alt5) ≠ threeCycle⁻¹ := by decide +kernel
  rw [sign3, if_neg h1, if_neg h2, sub_zero]

theorem sign3_inv (s : Alt5) : sign3 s⁻¹ = -sign3 s := by
  have h1 : (if s⁻¹ = threeCycle then (1 : ℝ) else 0) = if s = threeCycle⁻¹ then 1 else 0 :=
    if_congr inv_eq_iff_eq_inv rfl rfl
  have h2 : (if s⁻¹ = threeCycle⁻¹ then (1 : ℝ) else 0) = if s = threeCycle then 1 else 0 :=
    if_congr inv_inj rfl rfl
  rw [sign3, sign3, h1, h2]
  ring

theorem abs_sign3_le (s : Alt5) : |sign3 s| ≤ 1 := by
  rw [sign3]
  split_ifs <;> norm_num

theorem sign3_threeCycle : sign3 threeCycle = 1 := by
  rw [sign3, if_pos rfl, if_neg threeCycle_ne_inv, sub_zero]

/-- An unbounded quasimorphism on `FreeAlt`: it grows linearly on the powers of one element. -/
theorem exists_quasimorphism_freeAlt : ∃ (f : FreeAlt → ℝ) (g : FreeAlt),
    (∀ x y, |f (x * y) - f x - f y| ≤ 3) ∧ ∀ n : ℕ, f (g ^ n) = n * 2 := by
  refine ⟨letterSum fun _ => sign3, CoprodI.of (M := fun _ : Bool => Alt5) (i := false) threeCycle *
    CoprodI.of (M := fun _ : Bool => Alt5) (i := true) threeCycle, ?_, ?_⟩
  · exact abs_letterSum_le (fun _ => sign3_one) (fun _ => sign3_inv) fun _ => abs_sign3_le
  · intro n
    refine (letterSum_pow (M := fun _ : Bool => Alt5) (c := fun _ => sign3) (fun _ => sign3_one) (i := false)
      (j := true) Bool.false_ne_true threeCycle_ne_one threeCycle_ne_one n).trans ?_
    show (n : ℝ) * (sign3 threeCycle + sign3 threeCycle) = n * 2
    rw [sign3_threeCycle, one_add_one_eq_two]

/-- There are normal subgroups of finite index in `FreeAlt` such that every element other than `1` lies in only finitely
many of them. -/
theorem exists_subgroups_freeAlt : ∃ N : ℕ → Subgroup FreeAlt, (∀ n, (N n).Normal) ∧ (∀ n, (N n).FiniteIndex) ∧
    ∀ g : FreeAlt, g ≠ 1 → ∃ n₀, ∀ n, n₀ ≤ n → g ∉ N n :=
  ⟨fun n => (cut (fun _ : Bool => Alt5) n).ker, fun _ => inferInstance, fun n => finiteIndex_ker_cut n,
    fun _ hg => ⟨_, fun _ hn => notMem_ker_cut hg hn⟩⟩

end BranchGroup

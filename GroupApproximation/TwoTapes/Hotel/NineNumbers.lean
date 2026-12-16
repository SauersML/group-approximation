import GroupApproximation.TwoTapes.Hotel.NineTheorem
import GroupApproximation.TwoTapes.Hotel.Numbers

/-!
# The numbers for the six programs: `210`, `264606` and `4 · 10⁶`

**This is a second group, not the group of the paper.**  The paper `notes/short-proof/lamps.tex` (version 14) has ten
programs and thirteen moves; its group is in `PaperGroup.lean`.  Here six programs and nine moves do the same.  In
this file "the text" is a variant of the paper with these six programs, which was not published.

At the end of Detail A the text says: `u` is a product of at most `5 + 1 + 5 = 11` of the six programs, `r` of at most
`24`, and `s_∞` of at most `7 · 24 + 2 · (0 + 1 + 2 + 3 + 4 + 5 + 6) = 210`.  So `K = (210² + 1) · 6 = 264606` will do
in the lemma "Copies are free", with `n = 4 · 10⁶` rooms in the first proof and `n = 8 · 10²²` rooms in the second one.

| in the text | in Lean |
|---|---|
| `g_j`, `u`, `r`, `r_j` and `s_∞` as products of programs | `wayWord`, `firstWord`, `twoWord`, `pairWord`, `infWord` |
| each `s_∞` is a product of at most `210` elements of `S` | `nineGroup_factors` |
| "Copies are free" with `K = 264606` | `nineGroup_copies_free` |
| the first proof in its older form, carried out with `n = 4 · 10⁶` | `nineGroup_not_mf_with_numbers` |
| the second proof, carried out with `n = 8 · 10²²` | `nineGroup_away_with_numbers` |

The values of `n` stand in the proofs of the last two theorems, not in their statements.  Both proofs here have the form
of version 13 of the text.  For the first one (`Hotel.awayOp_of_free`) this means: a projection made from the check, a
switch in one more room, and `n ≥ 6 K`; the form of version 14 is `nineGroup_not_mf_as_in_text` in `NineCount.lean`.
The second one is `Hotel.away_of_free`.  It needs `n ≥ 10⁸ K` rooms only; the text takes more, since
it chooses its other numbers in a different way.
-/

namespace GroupApproximation.TwoTapes.Nine

open Equiv Lamps Lamps.SPerm Lamps.Letters Filter Hotel
open Thirteen (words)

noncomputable section

/-! ### Every `s_∞` is a product of at most 210 programs -/

section Factors

variable {T : Type*} (L : Letters T) (e : Room ≃ ℕ)

/-- `a` and `a'` in turn, `n` factors: the `g_j` of the text for `j = n + 1`. -/
def wayWord : ℕ → List Six
  | 0 => []
  | n + 1 => wayWord n ++ [if n % 2 = 0 then .a else .a']

/-- The factors of `u = g h g⁻¹`. -/
def firstWord (s : Six) : List Six := wayWord (own s) ++ Six.h :: (wayWord (own s)).reverse

/-- The factors of `r = u · f u f`. -/
def twoWord (s : Six) : List Six := firstWord s ++ Six.f :: (firstWord s ++ [Six.f])

/-- The factors of `r_j = g_j⁻¹ r g_j`, for `j = n + 1`. -/
def pairWord (s : Six) (n : ℕ) : List Six := (wayWord n).reverse ++ (twoWord s ++ wayWord n)

/-- The factors of `s_∞ = r_1 r_2 r_3 r_4 r_5 r_6 r_7`. -/
def infWord (s : Six) : List Six := pairWord s 0 ++ pairWord s 1 ++ pairWord s 2 ++ pairWord s 3 ++ pairWord s 4
  ++ pairWord s 5 ++ pairWord s 6

theorem wayWord_length (n : ℕ) : (wayWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wayWord, List.length_append, ih, List.length_singleton]

theorem own_le : ∀ s, (own s : ℕ) ≤ 5 := by decide

theorem infWord_length (s : Six) : (infWord s).length ≤ 210 := by
  have h := own_le s
  simp only [infWord, pairWord, twoWord, firstWord, List.length_append, List.length_cons, List.length_nil,
    List.length_reverse, wayWord_length]
  omega

/-- Each program undoes itself, so the same factors in the opposite order give the inverse. -/
theorem prod_reverse (w : List Six) : (w.reverse.map (six L e)).prod = ((w.map (six L e)).prod)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons s w ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_cons, List.prod_cons, mul_inv_rev, inv_eq_of_mul_eq_one_left (six_sq L e s)]

theorem wayWord_prod (n : ℕ) : ((wayWord n).map (six L e)).prod = mv L e (cor (way n)) := by
  induction n with
  | zero => exact ((congrArg (mv L e) (map_one cor)).trans (map_one (mv L e))).symm
  | succ n ih =>
    rw [wayWord, List.map_append, List.prod_append, ih, List.map_singleton, List.prod_singleton, way, map_mul, map_mul]
    refine congrArg (fun b => mv L e (cor (way n)) * b) ?_
    split_ifs <;> rfl

theorem firstWord_prod (s : Six) : ((firstWord s).map (six L e)).prod = inFirst L e s := by
  rw [inFirst_eq]
  simp only [firstWord, List.map_append, List.prod_append, List.map_cons, List.prod_cons, prod_reverse, wayWord_prod,
    mul_assoc]

theorem twoWord_prod (s : Six) : ((twoWord s).map (six L e)).prod = inTwo L e s := by
  rw [inTwo_eq]
  simp only [twoWord, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, firstWord_prod, mul_assoc]

theorem pairWord_prod (s : Six) (n : ℕ) : ((pairWord s n).map (six L e)).prod = inPair L e s n := by
  rw [inPair_eq]
  simp only [pairWord, List.map_append, List.prod_append, prod_reverse, wayWord_prod, twoWord_prod, mul_assoc]

theorem infWord_prod (s : Six) : ((infWord s).map (six L e)).prod = allRooms L e s := by
  rw [allRooms_eq]
  simp only [infWord, List.map_append, List.prod_append, pairWord_prod]

end Factors

section Group

variable {T : Type} [DecidableEq T] (L : Letters T) (e : Room ≃ ℕ)

/-- A product of programs, as a move of the states. -/
theorem coe_prod_prog (w : List Six) :
    (((w.map (prog L e)).prod : nineGroup L e) : Perm (State (Bool × T)))
      = Thirteen.run ((w.map (six L e)).prod) := by
  induction w with
  | nil => exact (map_one (Thirteen.run (T := T))).symm
  | cons q w ih =>
    refine Eq.trans ?_ (map_mul Thirteen.run (six L e q) ((w.map (six L e)).prod)).symm
    exact congrArg (fun y => Thirteen.run (six L e q) * y) ih

theorem hotel_inf_eq (s : Six) : (hotel L e).inf s = ((infWord s).map (hotel L e).s).prod :=
  Subtype.ext ((congrArg Thirteen.run (infWord_prod L e s)).symm.trans (coe_prod_prog L e (infWord s)).symm)

end Group

/-! ### The numbers for the group with nine generators -/

noncomputable local instance : DecidableEq Seqs := Classical.decEq _

/-- **The number `210`.**  Every `s_∞` with `s ∈ S` is a product of at most `210` elements of `S`. -/
theorem nineGroup_factors (s : Six) :
    ∃ w : List Six, w.length ≤ 210 ∧ nineHotel.inf s = (w.map nineHotel.s).prod :=
  ⟨infWord s, infWord_length s, hotel_inf_eq words number s⟩

/-- **The number `264606`** is `(210² + 1) |S|`, where `S` has six elements. -/
theorem number_K : (((210 : ℕ) : ℝ) ^ 2 + 1) * (Fintype.card Six : ℕ) = 264606 := by
  have h : Fintype.card Six = 6 := rfl
  rw [h]
  norm_num

theorem exists_free (n : ℕ) : ∃ q : ℕ, nineHotel.FreeLists 264606 n q ∧ nineHotel.FreeOne 264606 n q := by
  have h := nineHotel.copies_free_number ⟨.z⟩ nineGroup_factors n
  rwa [number_K] at h

/-- **Copies are free in `G`, with `K = 264606`.**  For every `n` there are averages `Λ_i`, `i < n`, of finitely many
elements of `A` such that the squares of the energies `E_i (Λ_i Z)` add up to at most `264606 E(Z) ^ 2 + ε`: for all
bounded lists `Z` in every good enough model, and with the error `ε |v| ^ 2` for all matrices `v` in every model that is
good enough in operator norm. -/
theorem nineGroup_copies_free (n : ℕ) : ∃ Λ : Fin n → MonoidAlgebra ℝ NineGroup,
    (∀ i, IsAverage nineHotel.A (Λ i)) ∧ ∀ ε : ℝ, 0 < ε →
      (∀ᶠ M in late NineGroup, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
        ∑ i : Fin n, esq (Lamps.fam M fun t => nineHotel.copy i (nineHotel.s t)) (act M.2 Z (Λ i))
          ≤ 264606 * esq (Lamps.fam M nineHotel.s) Z + ε) ∧
      ∀ᶠ M in lateOp NineGroup, ∀ v : Mat M.1,
        ∑ i : Fin n, esqOne (Lamps.fam M fun t => nineHotel.copy i (nineHotel.s t)) (avgLin M.2 (Λ i) v)
          ≤ 264606 * esqOne (Lamps.fam M nineHotel.s) v + ε * msq v := by
  obtain ⟨q, h1, h2⟩ := exists_free n
  exact ⟨fun i => nineHotel.Lam q i, fun i => nineHotel.isAverage_Lam ⟨.z⟩ q i, fun ε hε => ⟨h1 ε hε, h2 ε hε⟩⟩

/-- **`n = 4 · 10⁶` rooms will do in the first proof,** here in its older form (the number is in the proof).  So `G` is
not MF. -/
theorem nineGroup_not_mf_with_numbers : ¬ Text.MF NineGroup := by
  obtain ⟨q, _, h⟩ := exists_free 4000000
  exact Text.not_mf (nineHotel.awayOp_of_free ⟨.z⟩ (by norm_num) h (by norm_num) (by norm_num)) nineHotel_c_ne_one

/-- **`n = 8 · 10²²` rooms will do in the second proof** (the number is in the proof): in every good enough model of `G`
the matrix of `c` keeps a fixed distance from `-1`. -/
theorem nineGroup_away_with_numbers : Lamps.AwayFromMinusOne nineHotel.c := by
  obtain ⟨q, h, _⟩ := exists_free 80000000000000000000000
  exact nineHotel.away_of_free ⟨.z⟩ h (by norm_num) (by norm_num)

end

end GroupApproximation.TwoTapes.Nine

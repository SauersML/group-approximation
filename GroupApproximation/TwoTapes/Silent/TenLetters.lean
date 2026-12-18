import GroupApproximation.TwoTapes.Silent.Statement
import GroupApproximation.TwoTapes.Unseen.Ten
import GroupApproximation.TwoTapes.Unseen.Words
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Tactic.DeriveFintype

/-!
# The hotel with ten moves, and finitely many of its relations

That there are groups which are not sofic, not hyperlinear and not MF is a theorem of R. Sauer and E. Schesler, with an
appendix by F. Fournier-Facio (*Higher Brin-Thompson groups are Kazhdan*, arXiv:2610.09524, Theorem 1.4).  The finitely
presented group of this file is another example, with another proof.

The ten letters are the seven programs `f`, `f'`, `ι`, `f_+`, `f'_+`, `ι_+`, `z_+` of the hotel in `Unseen/Ten.lean`, the swap
`σ` of room `*` with all other rooms, the swap `p` of room `*` with room `0`, and the switch `x` of a lamp in room `*`.
`TenGroup n` is given by these letters and finitely many relations.  Everything that the proof uses about the rooms `1, …, n`
follows from them:

* `manyRooms`: if the relations hold for ten elements of a group that generate it, then the group has the rooms `1, …, n` of the
  structure `ManyRooms`;
* `relator_hotel`: the relations hold in the hotel, for every `n`, and there the word `c` turns the coin (`sign_hotel`);
* `tenRooms_c_ne_one`: so `c` is not `1` in `TenGroup n`.

So `TenGroup n` maps onto the group that these ten moves of the hotel generate.  We do not claim that the two groups are equal.

The words, where `g * k` means first `k`, then `g`:

* `stepOf`: the step `e = f' f`, from each room to the next one;
* `plusOf`: `s_+`, which is a letter for `s = f, f', ι`, and `(b_+)_+ = ι f b_+ f ι`;
* `along k u = e ^ k u e ^ (-k)`: what `u` does, `k` rooms further on.  So `along k s_+` is `s` in all rooms from `k` on;
* `onlyOf u = u (e u e⁻¹)`: for `u = s_+` this is `s` in room `0` alone;
* `storeOf s = σ s σ`: this is `s` in room `*`;
* `signOf`: `c = (σ z_+ σ x) ^ 2`.

The check and the switch in `c` both belong to room `*`, where the programs do nothing.  So the programs commute with `c`, and
only `p` and `σ` have to be asked.  The switched lamp lies in one of the rooms that `z_+` counts.

**Two switches.**  The letter `x` of this file is the switch of a lamp in room `*`.  The structure `ManyRooms`, like the text of
the proof, uses the switch of a lamp in room `0`: that is `p x p` here.  In the same way the check `z` of `ManyRooms` is
`p σ z_+ σ p`, the program `z_+` in room `0` alone.  Its element `c` is the word `c` of this file.

The relations, for `s` and `s'` in `S`, which are the seven programs, and `1 ≤ k ≤ n + 1`:

1. each letter has square `1`;
2. `σ s σ` commutes with `s'`;
3. `s` in room `0` alone is `p σ s σ p`;
4. `p` commutes with `along k s_+`;
5. `x` commutes with `s`;
6. `f'` commutes with `p`;
7. `c` commutes with `p` and `σ`.
-/

set_option autoImplicit false

namespace GroupApproximation.TwoTapes.Silent.Ten

open Unseen (Seven)
open Thirteen (Extra)

noncomputable section

/-- The ten letters. -/
abbrev Letter : Type := Seven ⊕ Extra

/-! ### Words and relations -/

section Words

variable {G : Type*} [Group G] (a : Letter → G)

/-- The step `e = f' f`. -/
def stepOf : G := a (.inl .f') * a (.inl .f)

/-- `ι f u f ι`. -/
def foldOf (u : G) : G := a (.inl .ι) * a (.inl .f) * u * a (.inl .f) * a (.inl .ι)

/-- The word `s_+`. -/
def plusOf : Seven → G
  | .f => a (.inl .fPlus)
  | .f' => a (.inl .f'Plus)
  | .ι => a (.inl .ιPlus)
  | .fPlus => foldOf a (a (.inl .fPlus))
  | .f'Plus => foldOf a (a (.inl .f'Plus))
  | .ιPlus => foldOf a (a (.inl .ιPlus))
  | .zPlus => foldOf a (a (.inl .zPlus))

/-- What `u` does, `k` rooms further on. -/
def along (k : ℕ) (u : G) : G := stepOf a ^ k * u * (stepOf a ^ k)⁻¹

/-- For `u = s_+` this is `s` in room `0` alone. -/
def onlyOf (u : G) : G := u * along a 1 u

/-- `σ s σ`, the program `s` in room `*`. -/
def storeOf (i : Seven) : G := a (.inr .σ) * a (.inl i) * a (.inr .σ)

/-- The word `c = (σ z_+ σ x) ^ 2`. -/
def signOf : G := storeOf a .zPlus * a (.inr .x) * (storeOf a .zPlus * a (.inr .x))

end Words

/-- The names of the relations. -/
inductive Rule (n : ℕ)
  | square (l : Letter)
  | store (i j : Seven)
  | copy (i : Seven)
  | far (k : Fin (n + 1)) (i : Seven)
  | lamp (i : Seven)
  | mirror
  | signSwap
  | signStore
  deriving Fintype

section Relators

variable {n : ℕ} {G : Type*} [Group G] (a : Letter → G)

/-- The relations: each of these words is to be `1`. -/
def relator : Rule n → G
  | .square l => a l * a l
  | .store i j => storeOf a i * a (.inl j) * (a (.inl j) * storeOf a i)⁻¹
  | .copy i => onlyOf a (plusOf a i) * (a (.inr .p) * storeOf a i * a (.inr .p))⁻¹
  | .far k i => a (.inr .p) * along a (k + 1) (plusOf a i) * (along a (k + 1) (plusOf a i) * a (.inr .p))⁻¹
  | .lamp i => a (.inr .x) * a (.inl i) * (a (.inl i) * a (.inr .x))⁻¹
  | .mirror => a (.inl .f') * a (.inr .p) * (a (.inr .p) * a (.inl .f'))⁻¹
  | .signSwap => signOf a * a (.inr .p) * (a (.inr .p) * signOf a)⁻¹
  | .signStore => signOf a * a (.inr .σ) * (a (.inr .σ) * signOf a)⁻¹

/-! A homomorphism carries each of these words to the same word in the images of the letters. -/

variable {H : Type*} [Group H] (φ : G →* H)

theorem map_stepOf : φ (stepOf a) = stepOf fun l => φ (a l) := by simp only [stepOf, map_mul]

theorem map_foldOf (u : G) : φ (foldOf a u) = foldOf (fun l => φ (a l)) (φ u) := by simp only [foldOf, map_mul]

theorem map_plusOf (i : Seven) : φ (plusOf a i) = plusOf (fun l => φ (a l)) i := by
  cases i <;> simp only [plusOf, map_foldOf]

theorem map_along (k : ℕ) (u : G) : φ (along a k u) = along (fun l => φ (a l)) k (φ u) := by
  simp only [along, map_mul, map_inv, map_pow, map_stepOf]

theorem map_onlyOf (u : G) : φ (onlyOf a u) = onlyOf (fun l => φ (a l)) (φ u) := by
  simp only [onlyOf, map_mul, map_along]

theorem map_storeOf (i : Seven) : φ (storeOf a i) = storeOf (fun l => φ (a l)) i := by simp only [storeOf, map_mul]

theorem map_signOf : φ (signOf a) = signOf fun l => φ (a l) := by simp only [signOf, map_mul, map_storeOf]

theorem map_relator (r : Rule n) : φ (relator a r) = relator (fun l => φ (a l)) r := by
  cases r <;> simp only [relator, map_mul, map_inv, map_storeOf, map_onlyOf, map_plusOf, map_along, map_signOf]

end Relators

/-! ### What follows from the relations -/

section Rooms

variable {n : ℕ} {G : Type} [Group G] {a : Letter → G}

theorem mul_cancel_of_sq {g : G} (h : g * g = 1) (b : G) : g * (g * b) = b := by rw [← mul_assoc, h, one_mul]

theorem along_succ (k : ℕ) (u : G) : along a (k + 1) u = stepOf a * along a k u * (stepOf a)⁻¹ := by
  simp only [along, pow_succ', mul_inv_rev, mul_assoc]

theorem along_zero (u : G) : along a 0 u = u := by rw [along, pow_zero, one_mul, inv_one, mul_one]

theorem along_mul (k : ℕ) (u v : G) : along a k (u * v) = along a k u * along a k v := by
  simp only [along, mul_assoc, inv_mul_cancel_left]

theorem along_sq (k : ℕ) {u : G} (h : u * u = 1) : along a k u * along a k u = 1 := by
  rw [← along_mul, h, along, mul_one, mul_inv_cancel]

theorem along_along (k m : ℕ) (u : G) : along a k (along a m u) = along a (k + m) u := by
  simp only [along, pow_add, mul_inv_rev, mul_assoc]

/-- `k` rooms back, and then `m + k` rooms on. -/
theorem along_back (m k : ℕ) (u : G) : along a (m + k) ((stepOf a ^ k)⁻¹ * u * stepOf a ^ k) = along a m u := by
  simp only [along, pow_add, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem along_comm (k : ℕ) {u v : G} (h : Commute u v) : Commute (along a k u) (along a k v) :=
  h.map (MulAut.conj (stepOf a ^ k))

theorem along_onlyOf (k : ℕ) (u : G) : along a k (onlyOf a u) = along a k u * along a (k + 1) u := by
  rw [onlyOf, along_mul, along_along]

theorem letter_mem (i : Seven) : a (.inl i) ∈ Subgroup.closure (Set.range fun i => a (.inl i)) :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem step_mem : stepOf a ∈ Subgroup.closure (Set.range fun i => a (.inl i)) := mul_mem (letter_mem .f') (letter_mem .f)

theorem fold_mem {u : G} (h : u ∈ Subgroup.closure (Set.range fun i => a (.inl i))) :
    foldOf a u ∈ Subgroup.closure (Set.range fun i => a (.inl i)) :=
  mul_mem (mul_mem (mul_mem (mul_mem (letter_mem .ι) (letter_mem .f)) h) (letter_mem .f)) (letter_mem .ι)

theorem plus_mem : ∀ i, plusOf a i ∈ Subgroup.closure (Set.range fun i => a (.inl i))
  | .f => letter_mem .fPlus
  | .f' => letter_mem .f'Plus
  | .ι => letter_mem .ιPlus
  | .fPlus => fold_mem (letter_mem .fPlus)
  | .f'Plus => fold_mem (letter_mem .f'Plus)
  | .ιPlus => fold_mem (letter_mem .ιPlus)
  | .zPlus => fold_mem (letter_mem .zPlus)

theorem along_mem (k : ℕ) {u : G} (h : u ∈ Subgroup.closure (Set.range fun i => a (.inl i))) :
    along a k u ∈ Subgroup.closure (Set.range fun i => a (.inl i)) :=
  mul_mem (mul_mem (pow_mem step_mem k) h) (inv_mem (pow_mem step_mem k))

theorem only_mem (i : Seven) : onlyOf a (plusOf a i) ∈ Subgroup.closure (Set.range fun i => a (.inl i)) :=
  mul_mem (plus_mem i) (along_mem 1 (plus_mem i))

/-- What commutes with the seven programs commutes with all their products. -/
theorem commute_of_mem {g : G} (h : ∀ i, Commute g (a (.inl i))) {u : G}
    (hu : u ∈ Subgroup.closure (Set.range fun i => a (.inl i))) : Commute g u := by
  have h1 : Subgroup.closure (Set.range fun i => a (.inl i)) ≤ Subgroup.centralizer {g} := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2 (h i).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h1 hu)).symm

variable (h : ∀ r : Rule n, relator a r = 1)
include h

theorem letter_sq (l : Letter) : a l * a l = 1 := h (.square l)

theorem letter_inv (l : Letter) : (a l)⁻¹ = a l := inv_eq_of_mul_eq_one_left (letter_sq h l)

theorem fold_sq {u : G} (hu : u * u = 1) : foldOf a u * foldOf a u = 1 := by
  simp only [foldOf, mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq hu, letter_sq h]

theorem plus_sq : ∀ i, plusOf a i * plusOf a i = 1
  | .f => letter_sq h _
  | .f' => letter_sq h _
  | .ι => letter_sq h _
  | .fPlus => fold_sq h (letter_sq h _)
  | .f'Plus => fold_sq h (letter_sq h _)
  | .ιPlus => fold_sq h (letter_sq h _)
  | .zPlus => fold_sq h (letter_sq h _)

/-! #### Room `*` -/

theorem store_sq (i : Seven) : storeOf a i * storeOf a i = 1 := by
  simp only [storeOf, mul_assoc, mul_cancel_of_sq (letter_sq h _), letter_sq h]

/-- What works in room `*` commutes with all products of the programs. -/
theorem store_comm (i : Seven) {u : G} (hu : u ∈ Subgroup.closure (Set.range fun i => a (.inl i))) :
    Commute (storeOf a i) u := commute_of_mem (fun j => mul_inv_eq_one.1 (h (.store i j))) hu

/-- The switch of a lamp in room `*` commutes with all products of the programs. -/
theorem lamp_comm {u : G} (hu : u ∈ Subgroup.closure (Set.range fun i => a (.inl i))) : Commute (a (.inr .x)) u :=
  commute_of_mem (fun i => mul_inv_eq_one.1 (h (.lamp i))) hu

/-! #### The swap `p` and the rooms -/

theorem only_eq (i : Seven) : onlyOf a (plusOf a i) = a (.inr .p) * storeOf a i * a (.inr .p) :=
  mul_inv_eq_one.1 (h (.copy i))

/-- `p` commutes with what runs in all rooms from `k` on, for `1 ≤ k ≤ n + 1`. -/
theorem swap_far {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n + 1) (i : Seven) : Commute (a (.inr .p)) (along a k (plusOf a i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact mul_inv_eq_one.1 (h (.far ⟨m, by omega⟩ i))

/-- `p` commutes with what runs in room `k` alone, for `1 ≤ k ≤ n`. -/
theorem swap_only {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) (i : Seven) :
    Commute (a (.inr .p)) (along a k (onlyOf a (plusOf a i))) := by
  rw [along_onlyOf]
  exact (swap_far h hk (by omega) i).mul_right (swap_far h (by omega) (by omega) i)

theorem mirror_swap : Commute (a (.inl .f')) (a (.inr .p)) := mul_inv_eq_one.1 (h .mirror)

/-- `f'` commutes with what runs in room `0` alone. -/
theorem mirror_only (i : Seven) : Commute (a (.inl .f')) (onlyOf a (plusOf a i)) := by
  rw [only_eq h]
  exact ((mirror_swap h).mul_right (store_comm h i (letter_mem .f')).symm).mul_right (mirror_swap h)

/-- `f'` turns the step around. -/
theorem mirror_step (k : ℕ) : SemiconjBy (a (.inl .f')) (stepOf a ^ k) (stepOf a ^ k)⁻¹ := by
  have h1 : SemiconjBy (a (.inl .f')) (stepOf a) (stepOf a)⁻¹ := by
    show a (.inl .f') * (a (.inl .f') * a (.inl .f)) = (a (.inl .f') * a (.inl .f))⁻¹ * a (.inl .f')
    rw [mul_cancel_of_sq (letter_sq h _), mul_inv_rev, letter_inv h, letter_inv h, mul_assoc, letter_sq h, mul_one]
  have h2 := h1.pow_right k
  rwa [inv_pow] at h2

/-- `p` commutes with what runs in room `-k` alone, for `1 ≤ k ≤ n`. -/
theorem swap_only_back {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) (i : Seven) :
    Commute (a (.inr .p)) ((stepOf a ^ k)⁻¹ * onlyOf a (plusOf a i) * stepOf a ^ k) := by
  have h1 := mirror_step h k
  have h2 : SemiconjBy (a (.inl .f')) (stepOf a ^ k)⁻¹ (stepOf a ^ k) := by
    have h3 := h1.inv_right
    rwa [inv_inv] at h3
  have h4 : a (.inl .f') * along a k (onlyOf a (plusOf a i))
      = (stepOf a ^ k)⁻¹ * onlyOf a (plusOf a i) * stepOf a ^ k * a (.inl .f') :=
    ((h1.mul_right (mirror_only h i)).mul_right h2).eq
  rw [eq_mul_inv_of_mul_eq h4.symm]
  exact ((mirror_swap h).symm.mul_right (swap_only h hk hk' i)).mul_right (mirror_swap h).symm.inv_right

/-- What runs in room `i` alone commutes with the swap of room `*` with another room `j`. -/
theorem only_comm_swap {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (t : Seven) :
    Commute (along a i (onlyOf a (plusOf a t))) (along a j (a (.inr .p))) := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    rw [← along_back i k]
    exact along_comm _ (swap_only_back h (by omega) (by omega) t).symm
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + k := ⟨i - j, by omega⟩
    rw [← along_along]
    exact along_comm _ (swap_only h (by omega) (by omega) t).symm

/-- The copy of a program in room `k`. -/
theorem copy_eq (k : ℕ) (i : Seven) : Unseen.copyBy (a (.inr .σ)) (along a k (a (.inr .p))) (a (.inl i))
    = along a k (onlyOf a (plusOf a i)) := by
  have h1 : along a k (storeOf a i) = storeOf a i := by
    rw [along, ← (store_comm h i (pow_mem step_mem k)).eq, mul_inv_cancel_right]
  rw [only_eq h, along_mul, along_mul, h1]
  rfl

theorem copy_comm {k : ℕ} {i : Seven} {g : G} (h1 : Commute (along a k (onlyOf a (plusOf a i))) g) :
    Commute (Unseen.copyBy (a (.inr .σ)) (along a k (a (.inr .p))) (a (.inl i))) g := by rwa [copy_eq h]

/-! #### The check `z₀ = p σ z_+ σ p` of room `0`, and the word `c` -/

theorem check_mem : a (.inr .p) * storeOf a .zPlus * a (.inr .p) ∈ Subgroup.closure (Set.range fun i => a (.inl i)) := by
  rw [← only_eq h]
  exact only_mem .zPlus

/-- The check of room `0` commutes with the swaps of the other rooms. -/
theorem check_comm_swap {j : ℕ} (hj : j ≤ n) (hj' : 0 ≠ j) :
    Commute (a (.inr .p) * storeOf a .zPlus * a (.inr .p)) (along a j (a (.inr .p))) := by
  have h1 := only_comm_swap h (Nat.zero_le n) hj hj' .zPlus
  rwa [along_zero, only_eq h] at h1

theorem sign_comm_prog (i : Seven) : Commute (signOf a) (a (.inl i)) := by
  have h1 : Commute (storeOf a .zPlus * a (.inr .x)) (a (.inl i)) :=
    (store_comm h .zPlus (letter_mem i)).mul_left (lamp_comm h (letter_mem i))
  exact h1.mul_left h1

theorem sign_comm_swap : Commute (signOf a) (a (.inr .p)) := mul_inv_eq_one.1 (h .signSwap)

theorem sign_comm_store : Commute (signOf a) (a (.inr .σ)) := mul_inv_eq_one.1 (h .signStore)

/-- `c` commutes with `m = σ z_+ σ`, and `m c m` is the inverse of `c = m x m x`.  So `c` has square `1`. -/
theorem sign_sq : signOf a * signOf a = 1 := by
  have h1 : Commute (signOf a) (storeOf a .zPlus) :=
    ((sign_comm_store h).mul_right (sign_comm_prog h .zPlus)).mul_right (sign_comm_store h)
  have h2 : signOf a * signOf a = signOf a * storeOf a .zPlus * (a (.inr .x) * (storeOf a .zPlus * a (.inr .x))) := by
    show signOf a * (storeOf a .zPlus * a (.inr .x) * (storeOf a .zPlus * a (.inr .x))) = _
    simp only [mul_assoc]
  rw [h2, h1.eq]
  simp only [signOf, mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq (store_sq h _), letter_sq h]

/-- `x c x` is the inverse of `c`, too. -/
theorem sign_comm_lamp : Commute (signOf a) (a (.inr .x)) := by
  have h1 : a (.inr .x) * signOf a * (a (.inr .x) * signOf a) = 1 := by
    simp only [signOf, mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq (store_sq h _), letter_sq h]
  calc signOf a * a (.inr .x) = signOf a * a (.inr .x) * (a (.inr .x) * signOf a * (a (.inr .x) * signOf a)) := by
        rw [h1, mul_one]
    _ = a (.inr .x) * signOf a := by
        simp only [mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq (sign_sq h)]

theorem sign_comm_letter : ∀ l, Commute (signOf a) (a l)
  | .inl i => sign_comm_prog h i
  | .inr .σ => sign_comm_store h
  | .inr .p => sign_comm_swap h
  | .inr .x => sign_comm_lamp h

/-- If the letters generate the group, then `c` commutes with everything. -/
theorem sign_comm (ha : Subgroup.closure (Set.range a) = ⊤) (g : G) : Commute (signOf a) g := by
  have h1 : (⊤ : Subgroup G) ≤ Subgroup.centralizer {signOf a} := by
    rw [← ha, Subgroup.closure_le]
    rintro _ ⟨l, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2 (sign_comm_letter h l).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h1 (Subgroup.mem_top g))).symm

/-- The check of room `0` notices the lamp `p x p` in room `0`. -/
theorem check_lamp : a (.inr .p) * storeOf a .zPlus * a (.inr .p) * (a (.inr .p) * a (.inr .x) * a (.inr .p))
    = signOf a * (a (.inr .p) * a (.inr .x) * a (.inr .p) * (a (.inr .p) * storeOf a .zPlus * a (.inr .p))) := by
  calc a (.inr .p) * storeOf a .zPlus * a (.inr .p) * (a (.inr .p) * a (.inr .x) * a (.inr .p))
      = a (.inr .p) * signOf a * (a (.inr .x) * (storeOf a .zPlus * a (.inr .p))) := by
        simp only [signOf, mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq (store_sq h _)]
    _ = signOf a * a (.inr .p) * (a (.inr .x) * (storeOf a .zPlus * a (.inr .p))) := by rw [(sign_comm_swap h).eq]
    _ = signOf a * (a (.inr .p) * a (.inr .x) * a (.inr .p) * (a (.inr .p) * storeOf a .zPlus * a (.inr .p))) := by
        simp only [mul_assoc, mul_cancel_of_sq (letter_sq h _)]

/-- **The rooms `1, …, n`.**  All that the proof uses about the group follows from the relations. -/
def manyRooms (ha : Subgroup.closure (Set.range a) = ⊤) : ManyRooms Seven G n where
  s i := a (.inl i)
  corr k i := along a k (plusOf a i)
  τ := stepOf a
  σ := a (.inr .σ)
  p i := along a ((i : ℕ) + 1) (a (.inr .p))
  z := a (.inr .p) * storeOf a .zPlus * a (.inr .p)
  x := a (.inr .p) * a (.inr .x) * a (.inr .p)
  c := signOf a
  corr_mem k i := along_mem k (plus_mem i)
  τ_mem := step_mem
  z_mem := check_mem h
  corr_sq k i := along_sq k (plus_sq h i)
  σ_sq := letter_sq h _
  p_sq _ := along_sq _ (letter_sq h _)
  z_sq := by simp only [mul_assoc, mul_cancel_of_sq (letter_sq h _), mul_cancel_of_sq (store_sq h _), letter_sq h]
  x_sq := by simp only [mul_assoc, mul_cancel_of_sq (letter_sq h _), letter_sq h]
  c_sq := sign_sq h
  corr_succ k i := along_succ k _
  corr_mul _ t := ((copy_eq h _ t).trans (along_onlyOf _ _)).symm
  room_comm i t t' := by
    have h1 : Commute (onlyOf a (plusOf a t)) (along a 1 (plusOf a t')) := by
      have h2 : Commute (a (.inr .p)) (along a 1 (plusOf a t')) := swap_far h le_rfl (by omega) t'
      rw [only_eq h]
      exact (h2.mul_left (store_comm h t (along_mem 1 (plus_mem t')))).mul_left h2
    have h3 := along_comm (a := a) ((i : ℕ) + 1) h1
    rw [along_along] at h3
    exact copy_comm h h3
  room_comm_p i j hij t := copy_comm h
    (only_comm_swap h i.isLt j.isLt (fun h1 => hij (Fin.ext (Nat.succ_injective h1))) t)
  room_comm_z i t := by
    have h1 := (check_comm_swap h i.isLt (Nat.succ_ne_zero _).symm).symm
    exact (h1.mul_left (store_comm h t (check_mem h))).mul_left h1
  room_comm_x i t := by
    have h1 := only_comm_swap h i.isLt (Nat.zero_le n) (Nat.succ_ne_zero _) t
    rw [along_zero] at h1
    exact copy_comm h ((h1.mul_right (lamp_comm h (along_mem _ (only_mem t))).symm).mul_right h1)
  z_comm_p i := check_comm_swap h i.isLt (Nat.succ_ne_zero _).symm
  notice := check_lamp h
  c_comm := sign_comm h ha

end Rooms

/-! ### The relations hold in the hotel -/

section Hotel

open Equiv Lamps Lamps.SPerm Lamps.Letters
open Thirteen (evens run run_apply run_mirror run_copy swp swp_sq swp_same swp_other swp_zero ext_rooms side_comm move_sq ne_tf
  ne_ft part_mul_part letter_mul)
open Eleven (turn shift_odd swp_letter)
open Unseen (seven seven_sq plusWord plusWord_prod)

/-- The rooms `k, k + 1, k + 2, …`; room `k ≥ 0` has the number `2 k + 1`. -/
def roomsFrom (k : ℕ) : Set ℕ := {m | m % 2 = 1 ∧ 2 * k + 1 ≤ m}

theorem roomsFrom_zero : roomsFrom 0 = evens := Set.ext fun m => by
  show m % 2 = 1 ∧ 2 * 0 + 1 ≤ m ↔ m % 2 = 1
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by omega⟩

theorem image_roomsFrom (k : ℕ) : (turn * stepEven : Perm ℕ) '' roomsFrom k = roomsFrom (k + 1) := Set.ext fun m => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 1 ∧ 2 * k + 1 ≤ m := hm
    obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
    rw [shift_odd]
    exact ⟨show (2 * i + 3) % 2 = 1 by omega, show 2 * (k + 1) + 1 ≤ 2 * i + 3 by omega⟩
  · intro hm
    have hm' : m % 2 = 1 ∧ 2 * (k + 1) + 1 ≤ m := hm
    obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 3 := ⟨(m - 3) / 2, by omega⟩
    exact ⟨2 * i + 1, ⟨show (2 * i + 1) % 2 = 1 by omega, show 2 * k + 1 ≤ 2 * i + 1 by omega⟩, shift_odd i⟩

theorem first_union : ({1} ∪ roomsFrom 1 : Set ℕ) = evens := Set.ext fun m => by
  show m = 1 ∨ (m % 2 = 1 ∧ 2 * 1 + 1 ≤ m) ↔ m % 2 = 1
  omega

theorem one_notMem_roomsFrom {k : ℕ} (hk : 1 ≤ k) : 1 ∉ roomsFrom k := fun h1 => by
  have h2 : 2 * k + 1 ≤ 1 := h1.2
  omega

theorem turn_one : turn 1 = 1 := rfl

variable {T : Type} (L : Letters T)

/-- The swap of room `*` with the room `j` does not touch what runs in other rooms. -/
theorem swp_comm_part {j : ℕ} {Q : Set ℕ} (hj : j ∉ Q) (b : SPerm T) :
    ofPerm (swp L j) * side false (L.part Q b) = side false (L.part Q b) * ofPerm (swp L j) := by
  refine ext_rooms L (fun t => ⟨?_, ?_⟩) fun i t => ?_
  · show swp L j ((side false (L.part Q b)).perm (true, t)) = (side false (L.part Q b)).perm (swp L j (true, t))
    rw [side_perm_ne ne_tf, swp_zero, side_perm_self, L.part_perm_of_notMem hj]
  · show (side false (L.part Q b)).sgn (true, t) * 1 = 1 * (side false (L.part Q b)).sgn (swp L j (true, t))
    rw [side_sgn_ne ne_tf, swp_zero, side_sgn_self, L.part_sgn_of_notMem hj]
  · by_cases hi : i = j
    · subst hi
      constructor
      · show swp L i ((side false (L.part Q b)).perm (false, L.cons (i, t)))
          = (side false (L.part Q b)).perm (swp L i (false, L.cons (i, t)))
        rw [side_perm_self, L.part_perm_of_notMem hj, swp_same, side_perm_ne ne_tf]
      · show (side false (L.part Q b)).sgn (false, L.cons (i, t)) * 1
          = 1 * (side false (L.part Q b)).sgn (swp L i (false, L.cons (i, t)))
        rw [side_sgn_self, L.part_sgn_of_notMem hj, swp_same, side_sgn_ne ne_tf]
    · constructor
      · show swp L j ((side false (L.part Q b)).perm (false, L.cons (i, t)))
          = (side false (L.part Q b)).perm (swp L j (false, L.cons (i, t)))
        rw [swp_other L hi, side_perm_self, part_apply, fan_perm, swp_other L hi]
      · show (side false (L.part Q b)).sgn (false, L.cons (i, t)) * 1
          = 1 * (side false (L.part Q b)).sgn (swp L j (false, L.cons (i, t)))
        rw [swp_other L hi, one_mul, mul_one]

variable (e : ℕ × ℕ ≃ ℕ) [DecidableEq T]

/-- **The ten moves of the hotel.**  Room `0` has the number `1`.  The switch `x` is for the lamp `* 0 o`, which is the lamp
`* 000…` if `o = 000…`. -/
def moves : Letter → Perm (State (Bool × T))
  | .inl i => run (seven L e i)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L 1))
  | .inr .x => switch (true, L.cons (1, L.o))

theorem moves_sq : ∀ l, moves L e l * moves L e l = 1
  | .inl i => Unseen.ten_sq L e (.inl i)
  | .inr .σ => Unseen.ten_sq L e (.inr .σ)
  | .inr .p => Unseen.ten_sq L e (.inr .p)
  | .inr .x => switch_mul_self _

theorem step_hotel : stepOf (moves L e) = run (ofPerm (L.letter (turn * stepEven))) := by
  have h1 : L.letter (turn * stepEven) = L.letter turn * L.letter stepEven := letter_mul L turn stepEven
  rw [h1, map_mul, map_mul]
  rfl

theorem plus_hotel (i : Seven) : plusOf (moves L e) i = run (L.part evens (seven L e i)) := by
  rw [← plusWord_prod]
  cases i <;> simp only [plusOf, foldOf, plusWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_mul, mul_assoc] <;> rfl

theorem along_hotel (k : ℕ) (b : SPerm T) :
    along (moves L e) k (run (L.part evens b)) = run (L.part (roomsFrom k) b) := by
  induction k with
  | zero => rw [along_zero, roomsFrom_zero]
  | succ k ih =>
    have h1 := L.letter_part (turn * stepEven) (roomsFrom k) b
    rw [image_roomsFrom] at h1
    rw [along_succ, ih, step_hotel, ← map_mul, h1, map_mul, mul_inv_cancel_right]

theorem only_hotel {b : SPerm T} (hb : b * b = 1) :
    onlyOf (moves L e) (run (L.part evens b)) = run (L.part {1} b) := by
  have h1 : L.part {1} b * L.part (roomsFrom 1) b = L.part ({1} ∪ roomsFrom 1) b :=
    part_mul_part (L := L) (fun k hk hk' => one_notMem_roomsFrom le_rfl (by rwa [Set.mem_singleton_iff.1 hk] at hk')) b
  rw [onlyOf, along_hotel, ← map_mul, ← first_union, ← h1, mul_assoc, ← map_mul (L.part (roomsFrom 1)), hb, map_one, mul_one]

theorem store_hotel (i : Seven) : storeOf (moves L e) i = move (side true (seven L e i)) := run_mirror (seven L e i)

/-- **The word `c` turns the coin,** because `z_+` in room `*` counts the lamp that `x` switches. -/
theorem sign_hotel : signOf (moves L e) = central (Bool × T) := by
  have h0 : 1 ∈ evens := (rfl : 1 % 2 = 1)
  have h1 : (side true (L.part evens (neg T))).sgn (true, L.cons (1, L.o)) = -1 := by
    rw [side_sgn_self, L.part_sgn_of_mem h0, neg_sgn]
  have h2 : (side true (L.part evens (neg T))).perm (true, L.cons (1, L.o)) = (true, L.cons (1, L.o)) := by
    rw [side_perm_self, L.part_perm_of_mem h0, neg_perm, Perm.one_apply]
  have h3 := move_switch_of_neg h1
  rw [h2] at h3
  have h4 : move (side true (L.part evens (neg T))) * move (side true (L.part evens (neg T))) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, neg_mul_self, map_one, map_one, map_one]
  have h5 : storeOf (moves L e) .zPlus = move (side true (L.part evens (neg T))) := store_hotel L e .zPlus
  rw [signOf, h5]
  calc move (side true (L.part evens (neg T))) * switch (true, L.cons (1, L.o))
        * (move (side true (L.part evens (neg T))) * switch (true, L.cons (1, L.o)))
      = central (Bool × T) * (switch (true, L.cons (1, L.o)) * move (side true (L.part evens (neg T))))
        * (move (side true (L.part evens (neg T))) * switch (true, L.cons (1, L.o))) :=
        congrArg (fun g => g * (move (side true (L.part evens (neg T))) * switch (true, L.cons (1, L.o)))) h3
    _ = central (Bool × T) := by
        simp only [mul_assoc, mul_cancel_of_sq h4, switch_mul_self, mul_one]

/-- **All relations hold in the hotel,** for every `n`. -/
theorem relator_hotel {n : ℕ} (r : Rule n) : relator (moves L e) r = 1 := by
  cases r with
  | square l => exact moves_sq L e l
  | store i j =>
    refine mul_inv_eq_one.2 ?_
    rw [store_hotel]
    exact ((side_comm (seven L e j) (seven L e i)).map move).symm.eq
  | copy i =>
    refine mul_inv_eq_one.2 ?_
    rw [plus_hotel, only_hotel L e (seven_sq L e i)]
    exact (run_copy L 1 (seven L e i)).symm
  | far k i =>
    refine mul_inv_eq_one.2 ?_
    rw [plus_hotel, along_hotel]
    show move (ofPerm (swp L 1)) * run (L.part (roomsFrom (k + 1)) (seven L e i))
      = run (L.part (roomsFrom (k + 1)) (seven L e i)) * move (ofPerm (swp L 1))
    rw [run_apply, ← map_mul move, ← map_mul move, swp_comm_part L (one_notMem_roomsFrom (Nat.le_add_left 1 _))]
  | lamp i =>
    refine mul_inv_eq_one.2 ?_
    have h1 : Commute (move (side false (seven L e i))) (switch (true, L.cons (1, L.o))) :=
      move_comm_switch (side_sgn_ne ne_tf _ _) (side_perm_ne ne_tf _ _)
    exact h1.symm.eq
  | mirror =>
    refine mul_inv_eq_one.2 ?_
    have h1 := swp_letter L turn 1
    rw [turn_one] at h1
    show run (ofPerm (L.letter turn)) * move (ofPerm (swp L 1)) = move (ofPerm (swp L 1)) * run (ofPerm (L.letter turn))
    rw [run_apply, ← map_mul move, ← map_mul move, h1]
  | signSwap =>
    refine mul_inv_eq_one.2 ?_
    rw [sign_hotel]
    exact (central_comm_move (ofPerm (swp L 1))).eq
  | signStore =>
    refine mul_inv_eq_one.2 ?_
    rw [sign_hotel]
    exact (central_comm_move (ofPerm (swapHalves T))).eq

end Hotel

/-! ### The group with ten letters and finitely many relations -/

section Groups

open Lamps
open Eleven (words)

attribute [local instance] Eleven.decSeq

/-- The relations, as words in the free group. -/
abbrev relations (n : ℕ) : Set (FreeGroup Letter) := Set.range (relator (n := n) FreeGroup.of)

/-- **The group with ten letters and finitely many relations.** -/
abbrev TenGroup (n : ℕ) : Type := PresentedGroup (relations n)

/-- The letters as elements of the group. -/
def letter (n : ℕ) (l : Letter) : TenGroup n := PresentedGroup.of l

theorem relator_letter {n : ℕ} (r : Rule n) : relator (letter n) r = 1 :=
  (map_relator FreeGroup.of (PresentedGroup.mk (relations n)) r).symm.trans (PresentedGroup.one_of_mem ⟨r, rfl⟩)

/-- It has the rooms `1, …, n`. -/
def tenRooms (n : ℕ) : ManyRooms Seven (TenGroup n) n :=
  manyRooms (a := letter n) relator_letter (PresentedGroup.closure_range_of (relations n))

/-- **The word `c` is not `1`,** because it turns the coin in the hotel. -/
theorem tenRooms_c_ne_one (n : ℕ) : (tenRooms n).c ≠ 1 := by
  have e1 : (fun l => FreeGroup.lift (moves words Nat.pairEquiv) (FreeGroup.of l)) = moves words Nat.pairEquiv :=
    funext fun _ => FreeGroup.lift_apply_of
  have h : ∀ r ∈ relations n, FreeGroup.lift (moves words Nat.pairEquiv) r = 1 := by
    rintro _ ⟨r, rfl⟩
    rw [map_relator, e1]
    exact relator_hotel words Nat.pairEquiv r
  have e2 : (fun l => PresentedGroup.toGroup h (letter n l)) = moves words Nat.pairEquiv :=
    funext fun _ => PresentedGroup.toGroup.of h
  intro h1
  have h2 := map_signOf (letter n) (PresentedGroup.toGroup h)
  have h3 : signOf (letter n) = 1 := h1
  rw [h3, map_one, e2, sign_hotel] at h2
  exact central_ne_one h2.symm

instance tenGroup_countable (n : ℕ) : Countable (TenGroup n) := (PresentedGroup.mk_surjective _).countable

theorem tenGroup_finitely_presented (n : ℕ) : Group.IsFinitelyPresented (TenGroup n) := inferInstance

end Groups

end

end GroupApproximation.TwoTapes.Silent.Ten

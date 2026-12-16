import GroupApproximation.TwoTapes.Hotel.Ten
import GroupApproximation.TwoTapes.Lamps.SelfRun

/-!
# Finitely many programs are enough: the six programs

**This is a second group, not the group of the paper.**  The paper `notes/short-proof/lamps.tex` (version 14) has ten
programs and thirteen moves; its group is in `PaperGroup.lean`.  Here six programs and nine moves do the same.  In
this file "the text" is a variant of the paper with these six programs, which was not published.

This is the lemma on finitely many programs with the proof of Detail A, in the form with six programs and eight
corridors.

A room is a pair `(c, k)`: its corridor `c` and its place `k`.  Both are one less than in the text, so that the
corridors are `0, ..., 7` and the places `0, 1, 2, ...`.  Everything is done for any set `T` of words with a first
letter (`Letters T`), and `e` numbers the rooms.  In the text the room `(j, m)` has the number `8 (m - 1) + j`; here it
does not matter how they are numbered.

| in the text | in Lean |
|---|---|
| the six programs, and `s² = 1` | `six`, `six_sq` |
| `h` runs all six at once | `h_eq` |
| the group `A` of all products | `progs` |
| the step `W = f f'` | `step`, `mv_step`, `step_first`, `step_zero`, `step_last`, `step_other` |
| `g_j`, by `a` and `a'` in turn, takes corridor `j` to corridor `1` | `way`, `way_self`, `way_last` |
| `W_k` carries room `1` to room `k` | `carry`, `carry_first`, `carry_mem` |
| `u = g_i h g_i⁻¹` | `inFirst`, `inFirst_eq` |
| `s_1 = u · W u W⁻¹` | `part_first_eq` |
| `r = u · f u f` | `inTwo`, `inTwo_eq` |
| `r_j = g_j⁻¹ r g_j` | `inPair`, `inPair_eq` |
| `s_∞ = r_1 r_2 r_3 r_4 r_5 r_6 r_7` | `allRooms`, `allRooms_eq` |
| `A` contains the copies `b_k` and `b_∞` of all its elements `b` | `room_mem`, `all_mem` |
-/

namespace GroupApproximation.TwoTapes.Nine

open Equiv Lamps Lamps.SPerm Lamps.Letters

/-- The names of the six programs. -/
inductive Six
  | z | a | a' | f | f' | h
  deriving Fintype, DecidableEq

/-- The eight corridors.  Corridor `j` of the text is `j - 1`. -/
abbrev Corridor : Type := Fin 8

/-- A room: its corridor and its place, both one less than in the text. -/
abbrev Room : Type := Corridor × ℕ

/-- The corridor in which `h` runs the program. -/
def own : Six → Corridor
  | .z => 0
  | .a => 1
  | .a' => 2
  | .f => 3
  | .f' => 4
  | .h => 5

/-- What `h` runs in a corridor: a program, or nothing. -/
def runs : Corridor → Option Six
  | 0 => some .z
  | 1 => some .a
  | 2 => some .a'
  | 3 => some .f
  | 4 => some .f'
  | 5 => some .h
  | 6 => none
  | 7 => none

theorem runs_own : ∀ s, runs (own s) = some s := by decide
theorem runs_last : runs 7 = none := rfl

/-! ### Permutations of the rooms -/

/-- Corridor 1 with 2, 3 with 4, and 5 with 6 (in the numbers of the text). -/
def pairs : Perm Corridor := swap 0 1 * swap 2 3 * swap 4 5

/-- Corridor 2 with 3, 4 with 5, and 6 with 7 (in the numbers of the text). -/
def pairs' : Perm Corridor := swap 1 2 * swap 3 4 * swap 5 6

/-- Corridor 1 with 8 (in the numbers of the text). -/
def across : Perm Corridor := swap 0 7

theorem pairs_sq : pairs * pairs = 1 := Equiv.ext (by decide)
theorem pairs'_sq : pairs' * pairs' = 1 := Equiv.ext (by decide)
theorem across_sq : across * across = 1 := swap_mul_self _ _

/-- A permutation of the corridors moves the rooms, place by place. -/
def cor : Perm Corridor →* Perm Room :=
  MonoidHom.mk' (fun c => prodCongr c (Equiv.refl ℕ)) fun _ _ => Equiv.ext fun _ => rfl

theorem cor_apply (c : Perm Corridor) (r : Room) : cor c r = (c r.1, r.2) := rfl

theorem cor_sq {c : Perm Corridor} (h : c * c = 1) : cor c * cor c = 1 := by rw [← map_mul, h, map_one]

/-- Corridor 1 with corridor 8, shifted by one place.  The first room of corridor 8 stays. -/
def slantFun (r : Room) : Room :=
  if r.1 = 0 then (7, r.2 + 1) else if r.1 = 7 then (match r.2 with
    | 0 => (7, 0)
    | k + 1 => (0, k)) else r

theorem slantFun_other {c : Corridor} (h0 : c ≠ 0) (h7 : c ≠ 7) (k : ℕ) : slantFun (c, k) = (c, k) :=
  (if_neg h0).trans (if_neg h7)

theorem slantFun_slantFun : Function.Involutive slantFun := by
  rintro ⟨c, k⟩
  by_cases h0 : c = 0
  · subst h0
    rfl
  by_cases h7 : c = 7
  · subst h7
    cases k <;> rfl
  · rw [slantFun_other h0 h7, slantFun_other h0 h7]

/-- The permutation of the rooms that belongs to `f'`. -/
def slant : Perm Room := slantFun_slantFun.toPerm

theorem slant_sq : slant * slant = 1 := Equiv.ext fun r => slantFun_slantFun r

/-- The step: first `f'`, then `f`. -/
def step : Perm Room := cor across * slant

theorem step_first (k : ℕ) : step (0, k) = (0, k + 1) := rfl
theorem step_zero : step (7, 0) = (0, 0) := rfl
theorem step_last (k : ℕ) : step (7, k + 1) = (7, k) := rfl

theorem step_other {c : Corridor} (h0 : c ≠ 0) (h7 : c ≠ 7) (k : ℕ) : step (c, k) = (c, k) := by
  show cor across (slantFun (c, k)) = _
  rw [slantFun_other h0 h7]
  exact congrArg (fun c' : Corridor => ((c', k) : Room)) (swap_apply_of_ne_of_ne h0 h7)

theorem step_pow (k : ℕ) : (step ^ k) (0, 0) = (0, k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, step_first]

/-- `a` and `a'` in turn, `n` factors in all.  With `n = j - 1` factors this is the `g_j` of the text, which takes
corridor `j` to corridor `1`. -/
def way : ℕ → Perm Corridor
  | 0 => 1
  | n + 1 => way n * if n % 2 = 0 then pairs else pairs'

theorem way_self : ∀ c : Corridor, c ≠ 7 → way c c = 0 := by decide
theorem way_own : ∀ s, way (own s) (own s) = 0 := by decide
theorem way_last : ∀ s, way (own s) 7 = 7 := by decide

theorem way_inv_first (s : Six) : (way (own s))⁻¹ 0 = own s := Perm.inv_eq_iff_eq.2 (way_own s).symm
theorem way_inv_last (s : Six) : (way (own s))⁻¹ 7 = 7 := Perm.inv_eq_iff_eq.2 (way_last s).symm

/-- The way from the first room to the room `r`: some steps in corridor 1, and then to the corridor of `r`. -/
def carry (r : Room) : Perm Room := (if r.1 = 7 then cor across else (cor (way r.1))⁻¹) * step ^ r.2

theorem carry_first (r : Room) : carry r (0, 0) = r := by
  obtain ⟨c, k⟩ := r
  show (if c = 7 then cor across else (cor (way c))⁻¹) ((step ^ k) (0, 0)) = _
  rw [step_pow]
  by_cases h : c = 7
  · subst h
    rfl
  · rw [if_neg h]
    exact Perm.inv_eq_iff_eq.2 (congrArg (fun c' : Corridor => ((c', k) : Room)) (way_self c h).symm)

/-! ### Programs that move rooms, and programs that run in the rooms -/

variable {T : Type*} (L : Letters T) (e : Room ≃ ℕ)

/-- The program that moves the rooms as `π` says. -/
def mv : Perm Room →* SPerm T :=
  ofPerm.comp (MonoidHom.mk' (fun π => L.letter (e.permCongr π)) fun π ρ => by
    show L.letter (e.permCongr (π * ρ)) = L.letter (e.permCongr π) * L.letter (e.permCongr ρ)
    rw [Equiv.permCongr_mul, Thirteen.letter_mul])

theorem mv_apply (π : Perm Room) : mv L e π = ofPerm (L.letter (e.permCongr π)) := rfl

theorem mv_perm (π : Perm Room) (r : Room) (t : T) :
    (mv L e π).perm (L.cons (e r, t)) = L.cons (e (π r), t) := by
  rw [mv_apply, ofPerm_perm, letter_cons, permCongr_apply, symm_apply_apply]

theorem mv_sgn (π : Perm Room) (t : T) : (mv L e π).sgn t = 1 := rfl

theorem mv_sq {π : Perm Room} (h : π * π = 1) : mv L e π * mv L e π = 1 := by rw [← map_mul, h, map_one]

/-- Run the program `φ r` in every room `r`. -/
def fam : (Room → SPerm T) →* SPerm T :=
  MonoidHom.mk' (fun φ => L.fan fun i => φ (e.symm i)) fun φ ψ =>
    map_mul L.fan (fun i => φ (e.symm i)) fun i => ψ (e.symm i)

theorem fam_apply (φ : Room → SPerm T) : fam L e φ = L.fan fun i => φ (e.symm i) := rfl

theorem fam_perm (φ : Room → SPerm T) (r : Room) (t : T) :
    (fam L e φ).perm (L.cons (e r, t)) = L.cons (e r, (φ r).perm t) := by
  rw [fam_apply, fan_perm, symm_apply_apply]

theorem fam_sgn (φ : Room → SPerm T) (r : Room) (t : T) :
    (fam L e φ).sgn (L.cons (e r, t)) = (φ r).sgn t := by
  rw [fam_apply, fan_sgn, symm_apply_apply]

/-- If rooms are moved, then what runs in them moves with them. -/
theorem mv_conj (π : Perm Room) (φ : Room → SPerm T) :
    mv L e π * fam L e φ * (mv L e π)⁻¹ = fam L e fun r => φ (π⁻¹ r) := by
  have h1 := L.letter_fan (e.permCongr π) fun i => φ (π⁻¹ (e.symm i))
  have h2 : (fun i => φ (π⁻¹ (e.symm (e.permCongr π i)))) = fun i => φ (e.symm i) := funext fun i => by
    rw [permCongr_apply, symm_apply_apply]
    exact congrArg φ (π.symm_apply_apply (e.symm i))
  have h3 : mv L e π * fam L e φ = (fam L e fun r => φ (π⁻¹ r)) * mv L e π :=
    (congrArg (fun ψ => ofPerm (L.letter (e.permCongr π)) * L.fan ψ) h2).symm.trans h1
  rw [h3, mul_inv_cancel_right]

/-- A copy, as a program that does something in some rooms only. -/
theorem part_eq_fam (P : Set ℕ) (b : SPerm T) : L.part P b = fam L e fun r => only P b (e r) := by
  rw [part_apply, fam_apply]
  exact congrArg L.fan (funext fun i => by rw [apply_symm_apply])

theorem notMem_of_ne {r r' : Room} (h : r ≠ r') : e r ∉ ({e r'} : Set ℕ) := fun h' => h (e.injective h')

/-! ### The six programs -/

/-- The programs without `h`. -/
def five : Six → SPerm T
  | .z => neg T
  | .a => mv L e (cor pairs)
  | .a' => mv L e (cor pairs')
  | .f => mv L e (cor across)
  | .f' => mv L e slant
  | .h => 1

theorem five_sq : ∀ s, five L e s * five L e s = 1
  | .z => neg_mul_self
  | .a => mv_sq L e (cor_sq pairs_sq)
  | .a' => mv_sq L e (cor_sq pairs'_sq)
  | .f => mv_sq L e (cor_sq across_sq)
  | .f' => mv_sq L e slant_sq
  | .h => one_mul 1

/-- What `h` runs in a corridor other than its own. -/
def outside (c : Corridor) : SPerm T := (runs c).elim 1 (five L e)

theorem outside_sq (c : Corridor) : outside L e c * outside L e c = 1 := by
  unfold outside
  cases runs c with
  | none => exact one_mul 1
  | some s => exact five_sq L e s

/-- The program `h`.  In its own corridor it runs itself, and in the other corridors what `outside` says. -/
noncomputable def progH : SPerm T :=
  L.selfRun {i | (e.symm i).1 = 5} (fun i => outside L e (e.symm i).1) fun i => outside_sq L e (e.symm i).1

/-- **The six programs.** -/
noncomputable def six : Six → SPerm T
  | .z => neg T
  | .a => mv L e (cor pairs)
  | .a' => mv L e (cor pairs')
  | .f => mv L e (cor across)
  | .f' => mv L e slant
  | .h => progH L e

/-- Each of the six programs undoes itself. -/
theorem six_sq : ∀ s, six L e s * six L e s = 1
  | .z => neg_mul_self
  | .a => mv_sq L e (cor_sq pairs_sq)
  | .a' => mv_sq L e (cor_sq pairs'_sq)
  | .f => mv_sq L e (cor_sq across_sq)
  | .f' => mv_sq L e slant_sq
  | .h => L.selfRun_sq fun i => outside_sq L e (e.symm i).1

/-- What `h` runs in a corridor. -/
noncomputable def inside (c : Corridor) : SPerm T := (runs c).elim 1 (six L e)

theorem inside_own (s : Six) : inside L e (own s) = six L e s := by
  exact congrArg (fun o : Option Six => o.elim 1 (six L e)) (runs_own s)

theorem inside_last : inside L e 7 = 1 := rfl

theorem inside_sq (c : Corridor) : inside L e c * inside L e c = 1 := by
  unfold inside
  cases runs c with
  | none => exact one_mul 1
  | some s => exact six_sq L e s

theorem runs_ne : ∀ c : Corridor, c ≠ 5 → runs c ≠ some .h := by decide

theorem inside_eq_outside {c : Corridor} (h : c ≠ 5) : inside L e c = outside L e c := by
  have h1 := runs_ne c h
  unfold inside outside
  revert h1
  cases runs c with
  | none => exact fun _ => rfl
  | some s =>
    intro h1
    cases s
    case h => exact absurd rfl h1
    all_goals rfl

/-- **`h` runs all six programs at once**, each in every room of its corridor. -/
theorem h_eq : six L e .h = fam L e fun r => inside L e r.1 := by
  refine L.selfRun_eq (fun i => outside_sq L e (e.symm i).1) (φ := fun i => inside L e (e.symm i).1)
    (fun i hi => ?_) fun i hi => ?_
  · have h1 : (e.symm i).1 = 5 := hi
    show inside L e (e.symm i).1 = _
    rw [h1]
    rfl
  · exact inside_eq_outside L e hi

/-! ### The group `A` -/

/-- The group `A` of all products of the six programs. -/
def progs : Subgroup (SPerm T) := Subgroup.closure (Set.range (six L e))

theorem six_mem (s : Six) : six L e s ∈ progs L e := Subgroup.subset_closure ⟨s, rfl⟩

/-- The step `W = f f'`. -/
theorem mv_step : mv L e step = six L e .f * six L e .f' := map_mul (mv L e) (cor across) slant

theorem step_mem : mv L e step ∈ progs L e := by
  rw [mv_step]
  exact mul_mem (six_mem L e .f) (six_mem L e .f')

theorem way_mem (n : ℕ) : mv L e (cor (way n)) ∈ progs L e := by
  induction n with
  | zero =>
    rw [way, map_one, map_one]
    exact one_mem _
  | succ n ih =>
    rw [way, map_mul, map_mul]
    refine mul_mem ih ?_
    split_ifs
    · exact six_mem L e .a
    · exact six_mem L e .a'

/-- `A` contains the programs `W_k`. -/
theorem carry_mem (r : Room) : mv L e (carry r) ∈ progs L e := by
  rw [carry, map_mul, map_pow]
  refine mul_mem ?_ (pow_mem (step_mem L e) _)
  split_ifs
  · exact six_mem L e .f
  · rw [map_inv]
    exact inv_mem (way_mem L e _)

/-! ### In all rooms of corridor 1 -/

/-- The program `u`.  It runs `s` in all rooms of corridor 1, nothing in corridor 8, and other programs in the other
corridors. -/
noncomputable def inFirst (s : Six) : SPerm T := fam L e fun r => inside L e ((way (own s))⁻¹ r.1)

/-- `u = g h g⁻¹`, where `g` leads from the corridor of `s` to corridor 1. -/
theorem inFirst_eq (s : Six) :
    inFirst L e s = mv L e (cor (way (own s))) * six L e .h * (mv L e (cor (way (own s))))⁻¹ := by
  rw [h_eq]
  exact (mv_conj L e (cor (way (own s))) fun r => inside L e r.1).symm

theorem inFirst_mem (s : Six) : inFirst L e s ∈ progs L e := by
  rw [inFirst_eq]
  exact mul_mem (mul_mem (way_mem L e _) (six_mem L e .h)) (inv_mem (way_mem L e _))

/-! ### In room 1 alone -/

/-- `s_1 = u · W u W⁻¹`: only in room 1 the two factors are different. -/
theorem part_first_eq (s : Six) : L.part {e (0, 0)} (six L e s)
    = inFirst L e s * (mv L e step * inFirst L e s * (mv L e step)⁻¹) := by
  rw [part_eq_fam L e, inFirst, mv_conj, ← map_mul (fam L e)]
  refine congrArg (fam L e) (funext fun r => ?_)
  show only {e (0, 0)} (six L e s) (e r)
    = inside L e ((way (own s))⁻¹ r.1) * inside L e ((way (own s))⁻¹ (step⁻¹ r).1)
  obtain ⟨c, k⟩ := r
  by_cases h0 : c = 0
  · subst h0
    cases k with
    | zero =>
      have h1 : step⁻¹ (0, 0) = (7, 0) := Perm.inv_eq_iff_eq.2 step_zero.symm
      rw [h1, only_of_mem (Set.mem_singleton _)]
      show six L e s = inside L e ((way (own s))⁻¹ 0) * inside L e ((way (own s))⁻¹ 7)
      rw [way_inv_first, way_inv_last, inside_last, inside_own, mul_one]
    | succ k =>
      have h1 : step⁻¹ (0, k + 1) = (0, k) := Perm.inv_eq_iff_eq.2 (step_first k).symm
      have h2 : ((0, k + 1) : Room) ≠ (0, 0) := fun h => Nat.succ_ne_zero k (Prod.mk.inj h).2
      rw [h1, only_of_notMem (notMem_of_ne e h2)]
      exact (inside_sq L e _).symm
  · have h2 : ((c, k) : Room) ≠ (0, 0) := fun h => h0 (Prod.mk.inj h).1
    rw [only_of_notMem (notMem_of_ne e h2)]
    by_cases h7 : c = 7
    · subst h7
      have h1 : step⁻¹ (7, k) = (7, k + 1) := Perm.inv_eq_iff_eq.2 (step_last k).symm
      rw [h1]
      exact (inside_sq L e _).symm
    · have h1 : step⁻¹ (c, k) = (c, k) := Perm.inv_eq_iff_eq.2 (step_other h0 h7 k).symm
      rw [h1]
      exact (inside_sq L e _).symm

theorem part_first_mem {b : SPerm T} (hb : b ∈ progs L e) : L.part {e (0, 0)} b ∈ progs L e := by
  have h : progs L e ≤ (progs L e).comap (L.part {e (0, 0)}) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨s, rfl⟩
    show L.part {e (0, 0)} (six L e s) ∈ progs L e
    rw [part_first_eq]
    exact mul_mem (inFirst_mem L e s)
      (mul_mem (mul_mem (step_mem L e) (inFirst_mem L e s)) (inv_mem (step_mem L e)))
  exact h hb

/-- `b_k = W_k b_1 W_k⁻¹`. -/
theorem part_eq (r : Room) (b : SPerm T) :
    L.part {e r} b = mv L e (carry r) * L.part {e (0, 0)} b * (mv L e (carry r))⁻¹ := by
  have h := L.letter_part (e.permCongr (carry r)) {e (0, 0)} b
  have h1 : e.permCongr (carry r) '' {e (0, 0)} = {e r} := by
    rw [Set.image_singleton, permCongr_apply, symm_apply_apply, carry_first]
  rw [h1] at h
  exact eq_mul_inv_iff_mul_eq.2 h.symm

/-- **With a program, `A` contains its copy in any one room.** -/
theorem room_mem (k : ℕ) {b : SPerm T} (hb : b ∈ progs L e) : L.part {k} b ∈ progs L e := by
  have h : L.part {e (e.symm k)} b ∈ progs L e := by
    rw [part_eq]
    exact mul_mem (mul_mem (carry_mem L e _) (part_first_mem L e hb)) (inv_mem (carry_mem L e _))
  rwa [apply_symm_apply] at h

/-! ### In all rooms at once -/

/-- `g` in the corridors 1 and 8, and nothing elsewhere. -/
def twice {M : Type*} [One M] (g : M) (c : Corridor) : M := if c = 0 ∨ c = 7 then g else 1

/-- The program `r`, which runs `s` in the corridors 1 and 8 and does nothing else. -/
noncomputable def inTwo (s : Six) : SPerm T := fam L e fun r => twice (six L e s) r.1

/-- `r = u · f u f`: in the other corridors the same is done twice. -/
theorem inTwo_eq (s : Six) : inTwo L e s = inFirst L e s * (six L e .f * inFirst L e s * six L e .f) := by
  have h1 : (six L e .f : SPerm T)⁻¹ = six L e .f := inv_eq_of_mul_eq_one_left (six_sq L e .f)
  have h2 : six L e .f * inFirst L e s * six L e .f = fam L e fun r => inside L e ((way (own s))⁻¹ (across r.1)) := by
    have h3 := mv_conj L e (cor across) fun r => inside L e ((way (own s))⁻¹ r.1)
    have h4 : (cor across)⁻¹ = cor across := inv_eq_of_mul_eq_one_left (cor_sq across_sq)
    rw [h4] at h3
    refine Eq.trans ?_ h3
    exact congrArg (fun b => six L e .f * inFirst L e s * b) h1.symm
  rw [h2, inFirst, inTwo, ← map_mul (fam L e)]
  refine congrArg (fam L e) (funext fun r => ?_)
  obtain ⟨c, k⟩ := r
  show twice (six L e s) c = inside L e ((way (own s))⁻¹ c) * inside L e ((way (own s))⁻¹ (across c))
  by_cases h0 : c = 0
  · subst h0
    show six L e s = inside L e ((way (own s))⁻¹ 0) * inside L e ((way (own s))⁻¹ 7)
    rw [way_inv_first, way_inv_last, inside_last, inside_own, mul_one]
  by_cases h7 : c = 7
  · subst h7
    show six L e s = inside L e ((way (own s))⁻¹ 7) * inside L e ((way (own s))⁻¹ 0)
    rw [way_inv_first, way_inv_last, inside_last, inside_own, one_mul]
  · have h3 : across c = c := swap_apply_of_ne_of_ne h0 h7
    rw [h3, inside_sq]
    exact if_neg fun h => h.elim h0 h7

theorem inTwo_mem (s : Six) : inTwo L e s ∈ progs L e := by
  rw [inTwo_eq]
  exact mul_mem (inFirst_mem L e s) (mul_mem (mul_mem (six_mem L e .f) (inFirst_mem L e s)) (six_mem L e .f))

/-- The program `r_j` with `j = n + 1`, which runs `s` in the corridors `j` and 8. -/
noncomputable def inPair (s : Six) (n : ℕ) : SPerm T := fam L e fun r => twice (six L e s) (way n r.1)

/-- `r_j = g_j⁻¹ r g_j`. -/
theorem inPair_eq (s : Six) (n : ℕ) :
    inPair L e s n = (mv L e (cor (way n)))⁻¹ * inTwo L e s * mv L e (cor (way n)) := by
  have h := mv_conj L e (cor (way n))⁻¹ fun r => twice (six L e s) r.1
  rw [map_inv, inv_inv, inv_inv] at h
  exact h.symm

theorem inPair_mem (s : Six) (n : ℕ) : inPair L e s n ∈ progs L e := by
  rw [inPair_eq]
  exact mul_mem (mul_mem (inv_mem (way_mem L e n)) (inTwo_mem L e s)) (way_mem L e n)

/-- The corridors 1 to 7 get `g` once, and corridor 8 gets it seven times, which is the same as once. -/
theorem prod_twice {g : SPerm T} (hg : g * g = 1) : ∀ c : Corridor,
    twice g (way 0 c) * twice g (way 1 c) * twice g (way 2 c) * twice g (way 3 c) * twice g (way 4 c)
      * twice g (way 5 c) * twice g (way 6 c) = g := by
  have h : ∀ (n : Fin 7) (c : Corridor), (way n c = 0 ∨ way n c = 7) ↔ (c.val = n.val ∨ c.val = 7) := by decide
  have h1 : ∀ (n : Fin 7) (c : Corridor), twice g (way n c) = if c.val = n.val ∨ c.val = 7 then g else 1 :=
    fun n c => if_congr (h n c) rfl rfl
  rintro ⟨v, hv⟩
  have e0 : twice g (way 0 ⟨v, hv⟩) = if v = 0 ∨ v = 7 then g else 1 := h1 0 ⟨v, hv⟩
  have e1 : twice g (way 1 ⟨v, hv⟩) = if v = 1 ∨ v = 7 then g else 1 := h1 1 ⟨v, hv⟩
  have e2 : twice g (way 2 ⟨v, hv⟩) = if v = 2 ∨ v = 7 then g else 1 := h1 2 ⟨v, hv⟩
  have e3 : twice g (way 3 ⟨v, hv⟩) = if v = 3 ∨ v = 7 then g else 1 := h1 3 ⟨v, hv⟩
  have e4 : twice g (way 4 ⟨v, hv⟩) = if v = 4 ∨ v = 7 then g else 1 := h1 4 ⟨v, hv⟩
  have e5 : twice g (way 5 ⟨v, hv⟩) = if v = 5 ∨ v = 7 then g else 1 := h1 5 ⟨v, hv⟩
  have e6 : twice g (way 6 ⟨v, hv⟩) = if v = 6 ∨ v = 7 then g else 1 := h1 6 ⟨v, hv⟩
  rw [e0, e1, e2, e3, e4, e5, e6]
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hg]

/-- The copy `s_∞`, which runs `s` in every room. -/
noncomputable def allRooms (s : Six) : SPerm T := L.part Set.univ (six L e s)

/-- `s_∞ = r_1 r_2 r_3 r_4 r_5 r_6 r_7`. -/
theorem allRooms_eq (s : Six) : allRooms L e s = inPair L e s 0 * inPair L e s 1 * inPair L e s 2 * inPair L e s 3
    * inPair L e s 4 * inPair L e s 5 * inPair L e s 6 := by
  simp only [inPair]
  rw [allRooms, part_eq_fam L e, ← map_mul (fam L e), ← map_mul (fam L e), ← map_mul (fam L e), ← map_mul (fam L e),
    ← map_mul (fam L e), ← map_mul (fam L e)]
  refine congrArg (fam L e) (funext fun r => ?_)
  simp only [Pi.mul_apply]
  rw [only_of_mem (Set.mem_univ _)]
  rw [prod_twice (six_sq L e s) r.1]

theorem allRooms_mem (s : Six) : allRooms L e s ∈ progs L e := by
  rw [allRooms_eq]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inPair_mem L e s 0) (inPair_mem L e s 1))
    (inPair_mem L e s 2)) (inPair_mem L e s 3)) (inPair_mem L e s 4)) (inPair_mem L e s 5)) (inPair_mem L e s 6)

/-- **With a program, `A` contains its copy in all rooms at once.** -/
theorem all_mem {b : SPerm T} (hb : b ∈ progs L e) : L.part Set.univ b ∈ progs L e := by
  have h : progs L e ≤ (progs L e).comap (L.part Set.univ) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨s, rfl⟩
    exact allRooms_mem L e s
  exact h hb

theorem allRooms_sq (s : Six) : allRooms L e s * allRooms L e s = 1 := by
  rw [allRooms, ← map_mul (L.part Set.univ), six_sq, map_one]

/-- `s_∞` does in every room what `s` does. -/
theorem allRooms_part (s : Six) (k : ℕ) (b : SPerm T) :
    allRooms L e s * L.part {k} b * allRooms L e s = L.part {k} (six L e s * b * six L e s) := by
  rw [allRooms, part_apply, part_apply, part_apply, ← map_mul L.fan, ← map_mul L.fan]
  refine congrArg L.fan (funext fun i => ?_)
  show only Set.univ (six L e s) i * only {k} b i * only Set.univ (six L e s) i
    = only {k} (six L e s * b * six L e s) i
  rw [only_of_mem (Set.mem_univ i)]
  by_cases h : i = k
  · subst h
    rw [only_of_mem (Set.mem_singleton _), only_of_mem (Set.mem_singleton _)]
  · have h1 : i ∉ ({k} : Set ℕ) := h
    rw [only_of_notMem h1, only_of_notMem h1, mul_one, six_sq]

end GroupApproximation.TwoTapes.Nine

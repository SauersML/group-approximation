import Mathlib.Data.Countable.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Many independent directions in a free group

Let `a ≠ b` be two of the free generators of a free group `H`, and let `|g|` be the length of the reduced word of `g`.

`Directions` collects what the tiles need: elements `z i`, `i ∈ ι`, and for each `i` two subsets `V i true` and
`V i false` of `H`, the directions in which `z i` and `(z i)⁻¹` lead.

* `apart`: if `g` is one of the given elements (the set `B`), then `g (V i e)` and `V j e'` have no common element,
  except if `g = 1` and both are the same direction.
* `push`, `pull`: `z i` maps everything outside of `V i false` into `V i true` and makes it longer by at least `K`.  The
  element `(z i)⁻¹` maps everything outside of `V i true` into `V i false`, and makes it longer by at least `K`.

`exists_directions`: such elements exist, for every finite set `B`, every `K` and every countable `ι`.

The proof.  For a number `n` let `V_n` be the set of all elements whose reduced word begins with `a ^ n b`.  Take a
different number for each of the directions, such that these numbers are large and far apart.  Let
`z i = a ^ n b a ^ k b⁻¹ a ^ (-n')` with a large number `k`, where `n` belongs to the direction of `z i` and `n'` to the
direction of `(z i)⁻¹`.

* If `g` is not in `V_n'`, then the middle part `b a ^ k b⁻¹` of `z i` does not cancel in `z i * g`.  So the product lies
  in `V_n`, and it is longer than `g`.
* A short element `g ≠ 1` cannot move one of the sets `V_n` to a place where it meets another one or itself.  If `g` is a
  power of `a`, then it only changes `n` a little.  If the reduced word of `g` contains another letter, then the elements
  of `g V_n` begin with a short power of `a` and another letter (`shape`).
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

/-- Elements `z i` that lead in independent directions.  See the explanation at the top of the file. -/
structure Directions {H : Type*} [Group H] (len : H → ℕ) (B : Set H) (K : ℕ) (ι : Type*) where
  /-- the elements -/
  z : ι → H
  /-- the directions of `z i` and of its inverse -/
  V : ι → Bool → Set H
  apart : ∀ g ∈ B, ∀ (i j : ι) (e e' : Bool), (g ≠ 1 ∨ i ≠ j ∨ e ≠ e') → ∀ x ∈ V i e, g * x ∉ V j e'
  push : ∀ i, ∀ g ∉ V i false, z i * g ∈ V i true ∧ len g + K ≤ len (z i * g)
  pull : ∀ i, ∀ g ∉ V i true, (z i)⁻¹ * g ∈ V i false ∧ len g + K ≤ len ((z i)⁻¹ * g)

theorem Directions.eq_of_mem {H : Type*} [Group H] {len : H → ℕ} {B : Set H} {K : ℕ} {ι : Type*}
    (D : Directions len B K ι) (h1 : (1 : H) ∈ B) {i j : ι} {e e' : Bool} {g : H} (hi : g ∈ D.V i e)
    (hj : g ∈ D.V j e') : i = j ∧ e = e' := by
  by_contra hne
  have h : i ≠ j ∨ e ≠ e' := by
    by_cases hij : i = j
    · exact Or.inr fun he => hne ⟨hij, he⟩
    · exact Or.inl hij
  exact D.apart 1 h1 i j e e' (Or.inr h) g hi (by rwa [one_mul])

namespace Free

open FreeGroup

variable {α : Type*} [DecidableEq α]

/-- The elements whose reduced word begins with the letter `y`. -/
def Begins (y : α × Bool) : Set (FreeGroup α) := {g | g.toWord.head? = some y}

/-- The inverse letter. -/
def bar (y : α × Bool) : α × Bool := (y.1, !y.2)

omit [DecidableEq α] in
theorem bar_ne (y : α × Bool) : bar y ≠ y := fun h =>
  (by decide : ∀ e : Bool, (!e) ≠ e) y.2 (congrArg Prod.snd h)

theorem begins_unique {y y' : α × Bool} {g : FreeGroup α} (h : g ∈ Begins y) (h' : g ∈ Begins y') : y = y' := by
  have h1 : g.toWord.head? = some y := h
  have h2 : g.toWord.head? = some y' := h'
  exact Option.some.inj (h1.symm.trans h2)

/-- If `g` does not begin with the inverse of `y`, then nothing cancels in `y * g`. -/
theorem toWord_letter_mul {y : α × Bool} {g : FreeGroup α} (h : g ∉ Begins (bar y)) :
    (mk [y] * g).toWord = y :: g.toWord := by
  have h1 : (mk [y] * g).toWord = reduce (y :: g.toWord) := by
    rw [toWord_mul, toWord_mk, reduce_singleton, List.singleton_append]
  rw [h1, reduce.cons, reduce_toWord]
  cases hw : g.toWord with
  | nil => rfl
  | cons x w =>
    show (if y.1 = x.1 ∧ y.2 = !x.2 then w else y :: x :: w) = y :: x :: w
    refine if_neg fun hc => h ?_
    show g.toWord.head? = some (bar y)
    rw [hw]
    exact congrArg some (Prod.ext hc.1.symm (by
      show x.2 = !y.2
      rw [hc.2, Bool.not_not]))

theorem letter_mul {y : α × Bool} {g : FreeGroup α} (h : g ∉ Begins (bar y)) :
    mk [y] * g ∈ Begins y ∧ (mk [y] * g).norm = g.norm + 1 :=
  ⟨congrArg List.head? (toWord_letter_mul h), congrArg List.length (toWord_letter_mul h)⟩

theorem letter_pow_mul {y : α × Bool} {g : FreeGroup α} (h : g ∉ Begins (bar y)) (n : ℕ) :
    mk [y] ^ (n + 1) * g ∈ Begins y ∧ (mk [y] ^ (n + 1) * g).norm = g.norm + (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact letter_mul h
  | succ n ih =>
    have h1 : mk [y] ^ (n + 1) * g ∉ Begins (bar y) := fun h' => bar_ne y (begins_unique h' ih.1)
    have h2 := letter_mul h1
    rw [← mul_assoc, ← pow_succ'] at h2
    exact ⟨h2.1, by rw [h2.2, ih.2, add_assoc]⟩

/-! ### Powers of one generator in front of another letter -/

omit [DecidableEq α] in
theorem mk_true (a : α) : mk [(a, true)] = of a := rfl

omit [DecidableEq α] in
theorem mk_false (a : α) : mk [(a, false)] = (of a)⁻¹ := rfl

theorem norm_zpow (a : α) (j : ℤ) : (of a ^ j).norm = j.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have h : (of a ^ (k : ℤ)).norm = k := by rw [zpow_natCast, norm_of_pow]
    omega
  · have h : (of a ^ (-(k : ℤ))).norm = k := by rw [zpow_neg, zpow_natCast, norm_inv_eq, norm_of_pow]
    omega

/-- In front of a word that begins with another letter a power of `a` stays as it is. -/
theorem zpow_mul_mem {a : α} {y : α × Bool} (hy : y.1 ≠ a) {s : FreeGroup α} (hs : s ∈ Begins y) {j : ℤ}
    (hj : j ≠ 0) : ∃ e : Bool, of a ^ j * s ∈ Begins (a, e) := by
  have hn : ∀ e : Bool, s ∉ Begins (a, e) := fun e h => hy (congrArg Prod.fst (begins_unique hs h))
  rcases lt_or_gt_of_ne hj with h | h
  · obtain ⟨n, hn'⟩ : ∃ n : ℕ, j = -((n + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
    refine ⟨false, ?_⟩
    have h1 := (letter_pow_mul (y := (a, false)) (hn true) n).1
    rwa [mk_false, inv_pow, ← zpow_natCast, ← zpow_neg, ← hn'] at h1
  · obtain ⟨n, hn'⟩ : ∃ n : ℕ, j = ((n + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    refine ⟨true, ?_⟩
    have h1 := (letter_pow_mul (y := (a, true)) (hn false) n).1
    rwa [mk_true, ← zpow_natCast, ← hn'] at h1

theorem zpow_eq_zero {a : α} {y y' : α × Bool} (hy : y.1 ≠ a) (hy' : y'.1 ≠ a) {s : FreeGroup α}
    (hs : s ∈ Begins y) {j : ℤ} (h : of a ^ j * s ∈ Begins y') : j = 0 := by
  by_contra hj
  obtain ⟨e, h'⟩ := zpow_mul_mem hy hs hj
  exact hy' (congrArg Prod.fst (begins_unique h h'))

/-- **The shape of a reduced word.**  It is a power of `a`, or it begins with `a ^ i` and another letter.  In the second
case it still does so if one multiplies it from the right by a long power of `a` in front of another letter. -/
theorem shape (a : α) {y₀ : α × Bool} (hy₀ : y₀.1 ≠ a) : ∀ L : List (α × Bool), IsReduced L →
    (∃ j : ℤ, j.natAbs ≤ L.length ∧ mk L = of a ^ j) ∨
      ∃ (i : ℤ) (y : α × Bool), i.natAbs ≤ L.length ∧ y.1 ≠ a ∧ of a ^ (-i) * mk L ∈ Begins y ∧
        ∀ n : ℤ, (L.length : ℤ) < n → ∀ s ∈ Begins y₀, of a ^ (-i) * (mk L * (of a ^ n * s)) ∈ Begins y
  | [], _ => Or.inl ⟨0, Nat.zero_le _, (zpow_zero (of a)).symm⟩
  | x :: L, hred => by
    have hL : IsReduced L := hred.infix ⟨[x], [], by simp⟩
    have hx : (mk (x :: L) : FreeGroup α) = mk [x] * mk L := rfl
    have hlen : (x :: L).length = L.length + 1 := rfl
    rw [hx, hlen]
    by_cases hxa : x.1 = a
    · -- one more letter `a` or its inverse
      obtain ⟨d, hd, hxd⟩ : ∃ d : ℤ, d.natAbs = 1 ∧ mk [x] = of a ^ d := by
        have hx' : x = (a, x.2) := Prod.ext hxa rfl
        cases hx2 : x.2 with
        | false => exact ⟨-1, rfl, by rw [hx', hx2, mk_false, zpow_neg_one]⟩
        | true => exact ⟨1, rfl, by rw [hx', hx2, mk_true, zpow_one]⟩
      rw [hxd]
      rcases shape a hy₀ L hL with ⟨j, hj, h⟩ | ⟨i, y, hi, hy, h1, h2⟩
      · exact Or.inl ⟨d + j, by omega, by rw [h, zpow_add]⟩
      · have e : ∀ g : FreeGroup α, of a ^ (-(d + i)) * (of a ^ d * g) = of a ^ (-i) * g := by
          intro g
          rw [← mul_assoc, ← zpow_add, show -(d + i) + d = -i by omega]
        refine Or.inr ⟨d + i, y, by omega, hy, ?_, fun n hn s hs => ?_⟩
        · rw [e]
          exact h1
        · rw [mul_assoc, e]
          exact h2 n (by omega) s hs
    · -- another letter
      have hbar : (bar x).1 ≠ a := hxa
      have hword : (mk (x :: L) : FreeGroup α).toWord = x :: L := by rw [toWord_mk, hred.reduce_eq]
      refine Or.inr ⟨0, x, Nat.zero_le _, hxa, ?_, fun n hn s hs => ?_⟩
      · rw [neg_zero, zpow_zero, one_mul, ← hx]
        exact congrArg List.head? hword
      · have hkey : mk L * (of a ^ n * s) ∉ Begins (bar x) := by
          intro hb
          rcases shape a hy₀ L hL with ⟨j, hj, h⟩ | ⟨i, y, -, hy, h1, h2⟩
          · rw [h, ← mul_assoc, ← zpow_add] at hb
            have h0 := zpow_eq_zero hy₀ hbar hs hb
            omega
          · have h3 := h2 n (by omega) s hs
            by_cases hi0 : i = 0
            · rw [hi0, neg_zero, zpow_zero, one_mul] at h1 h3
              have hyx : y = bar x := begins_unique h3 hb
              have h4 : (mk L).toWord.head? = some y := h1
              rw [toWord_mk, hL.reduce_eq] at h4
              cases L with
              | nil => exact Option.some_ne_none y h4.symm
              | cons x' L' =>
                have h5 : x' = bar x := (Option.some.inj h4).trans hyx
                have h6 := (isReduced_cons_cons.1 hred).1
                rw [h5] at h6
                exact (by decide : ∀ e : Bool, e ≠ !e) x.2 (h6 rfl)
            · have h4 := zpow_eq_zero hbar hy hb h3
              omega
        rw [neg_zero, zpow_zero, one_mul, mul_assoc]
        exact (letter_mul hkey).1

/-- Two sets `a ^ n (Begins b)` and `a ^ n' (Begins b)` with large `n` and `n'`, and a short element `g` that moves the
first to a place where it meets the second: then `g` is a power of `a`. -/
theorem eq_zpow_of_meet {a : α} {y₀ : α × Bool} (hy₀ : y₀.1 ≠ a) {g s s' : FreeGroup α} {n n' : ℕ}
    (hn : g.norm < n) (hn' : g.norm < n') (hs : s ∈ Begins y₀) (hs' : s' ∈ Begins y₀)
    (h : g * (of a ^ (n : ℤ) * s) = of a ^ (n' : ℤ) * s') : g = of a ^ ((n' : ℤ) - n) := by
  have hlen : g.toWord.length = g.norm := rfl
  rcases shape a hy₀ g.toWord isReduced_toWord with ⟨j, hj, e⟩ | ⟨i, y, hi, hy, -, h2⟩
  · rw [mk_toWord] at e
    have h1 : of a ^ (j + n - n') * s = s' := by
      rw [e] at h
      have h3 : of a ^ (-(n' : ℤ)) * (of a ^ j * (of a ^ (n : ℤ) * s)) = s' := by
        rw [h, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      rw [← h3, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, show -(n' : ℤ) + j + n = j + n - n' by omega]
    have h0 : j + n - n' = 0 := zpow_eq_zero hy₀ hy₀ hs (by rw [h1]; exact hs')
    rw [e, show j = (n' : ℤ) - n by omega]
  · have h3 := h2 n (by omega) s hs
    rw [mk_toWord, h, ← mul_assoc, ← zpow_add] at h3
    have h0 := zpow_eq_zero hy₀ hy hs' h3
    omega

/-! ### The elements -/

/-- The elements whose reduced word begins with `a ^ n b`. -/
def cone (a b : α) (n : ℕ) : Set (FreeGroup α) := {g | (of a ^ n)⁻¹ * g ∈ Begins (b, true)}

/-- The word `a ^ n b x ^ k b⁻¹ a ^ (-n')`, where `x` is the letter `a` or its inverse. -/
def word (a b : α) (n n' k : ℕ) (e : Bool) : FreeGroup α :=
  of a ^ n * (of b * (mk [(a, e)] ^ k * ((of b)⁻¹ * (of a ^ n')⁻¹)))

omit [DecidableEq α] in
theorem word_inv (a b : α) (n n' k : ℕ) : (word a b n n' k true)⁻¹ = word a b n' n k false := by
  unfold word
  rw [mk_true, mk_false]
  simp only [mul_inv_rev, inv_inv, inv_pow, mul_assoc]

theorem word_mul {a b : α} (hab : b ≠ a) (n n' k K : ℕ) (hk : n + n' + K < k) (e : Bool) {g : FreeGroup α}
    (hg : g ∉ cone a b n') :
    word a b n n' k e * g ∈ cone a b n ∧ g.norm + K ≤ (word a b n n' k e * g).norm := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : (of a ^ n')⁻¹ * g ∉ Begins (bar (b, false)) := hg
  have h2 := letter_mul h1
  have h3 : mk [(b, false)] * ((of a ^ n')⁻¹ * g) ∉ Begins (bar (a, e)) := fun h =>
    hab (congrArg Prod.fst (begins_unique h2.1 h))
  have h4 := letter_pow_mul h3 k'
  have h5 : mk [(a, e)] ^ (k' + 1) * (mk [(b, false)] * ((of a ^ n')⁻¹ * g)) ∉ Begins (bar (b, true)) := fun h =>
    hab (congrArg Prod.fst (begins_unique h4.1 h)).symm
  have h6 := letter_mul h5
  have e1 : (of a ^ n)⁻¹ * (word a b n n' (k' + 1) e * g) =
      mk [(b, true)] * (mk [(a, e)] ^ (k' + 1) * (mk [(b, false)] * ((of a ^ n')⁻¹ * g))) := by
    unfold word
    rw [mk_true, mk_false]
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨?_, ?_⟩
  · show (of a ^ n)⁻¹ * (word a b n n' (k' + 1) e * g) ∈ Begins (b, true)
    rw [e1]
    exact h6.1
  · have l1 : g.norm ≤ n' + ((of a ^ n')⁻¹ * g).norm := by
      have h := norm_mul_le (of a ^ n') ((of a ^ n')⁻¹ * g)
      rwa [mul_inv_cancel_left, norm_of_pow] at h
    have l2 : ((of a ^ n)⁻¹ * (word a b n n' (k' + 1) e * g)).norm ≤ n + (word a b n n' (k' + 1) e * g).norm := by
      have h := norm_mul_le (of a ^ n)⁻¹ (word a b n n' (k' + 1) e * g)
      rwa [norm_inv_eq, norm_of_pow] at h
    rw [e1, h6.2, h4.2, h2.2] at l2
    omega

/-- **Many independent directions.** -/
theorem exists_directions {a b : α} (hab : b ≠ a) {B : Set (FreeGroup α)} (hB : B.Finite) (K : ℕ) (ι : Type*)
    [Countable ι] : Nonempty (Directions (FreeGroup.norm : FreeGroup α → ℕ) B K ι) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ g ∈ B, g.norm ≤ m := by
    obtain ⟨m, hm⟩ := (hB.image FreeGroup.norm).bddAbove
    exact ⟨m, fun g hg => hm (Set.mem_image_of_mem _ hg)⟩
  -- the number that belongs to a direction
  let q : ι → Bool → ℕ := fun i e => 2 * f i + cond e 1 2
  have hq : ∀ i j e e', q i e = q j e' → i = j ∧ e = e' := by
    intro i j e e' h
    cases e with
    | false =>
      cases e' with
      | false =>
        have h' : 2 * f i + 2 = 2 * f j + 2 := h
        exact ⟨hf (by omega), rfl⟩
      | true =>
        have h' : 2 * f i + 2 = 2 * f j + 1 := h
        exfalso
        omega
    | true =>
      cases e' with
      | false =>
        have h' : 2 * f i + 1 = 2 * f j + 2 := h
        exfalso
        omega
      | true =>
        have h' : 2 * f i + 1 = 2 * f j + 1 := h
        exact ⟨hf (by omega), rfl⟩
  let n : ι → Bool → ℕ := fun i e => (m + 1) * q i e
  have hn : ∀ i e, m < n i e := by
    intro i e
    have h1 : 1 ≤ q i e := by
      cases e with
      | false => exact (by omega : 1 ≤ 2 * f i + 2)
      | true => exact (by omega : 1 ≤ 2 * f i + 1)
    calc m < (m + 1) * 1 := by omega
      _ ≤ (m + 1) * q i e := Nat.mul_le_mul_left _ h1
  have hab' : ((b, true) : α × Bool).1 ≠ a := hab
  refine ⟨{
    z := fun i => word a b (n i true) (n i false) (n i true + n i false + K + 1) true
    V := fun i e => cone a b (n i e)
    apart := ?_
    push := fun i g hg => word_mul hab _ _ _ K (by omega) true hg
    pull := fun i g hg => ?_ }⟩
  · intro g hg i j e e' hne x hx hgx
    have hx' : (of a ^ n i e)⁻¹ * x ∈ Begins (b, true) := hx
    have hgx' : (of a ^ n j e')⁻¹ * (g * x) ∈ Begins (b, true) := hgx
    have hgm := hm g hg
    have h1 := eq_zpow_of_meet hab' (lt_of_le_of_lt hgm (hn i e)) (lt_of_le_of_lt hgm (hn j e')) hx' hgx' (by
      rw [zpow_natCast, zpow_natCast, mul_inv_cancel_left, mul_inv_cancel_left])
    -- the exponent is small, and a multiple of a large number
    have h2 : ((n j e' : ℤ) - n i e).natAbs ≤ m := by
      rw [← norm_zpow a, ← h1]
      exact hgm
    have h3 : q i e = q j e' := by
      by_contra hqne
      have hn1 : n i e = (m + 1) * q i e := rfl
      have hn2 : n j e' = (m + 1) * q j e' := rfl
      rcases lt_or_gt_of_ne hqne with h | h
      · have h4 : (m + 1) * (q i e + 1) ≤ (m + 1) * q j e' := Nat.mul_le_mul_left _ h
        rw [Nat.mul_add, Nat.mul_one] at h4
        omega
      · have h4 : (m + 1) * (q j e' + 1) ≤ (m + 1) * q i e := Nat.mul_le_mul_left _ h
        rw [Nat.mul_add, Nat.mul_one] at h4
        omega
    have hnn : n i e = n j e' := congrArg (fun k => (m + 1) * k) h3
    rw [hnn, sub_self, zpow_zero] at h1
    obtain ⟨hij, he⟩ := hq i j e e' h3
    rcases hne with h | h | h
    · exact h h1
    · exact h hij
    · exact h he
  · show (word a b (n i true) (n i false) (n i true + n i false + K + 1) true)⁻¹ * g ∈ cone a b (n i false) ∧
      g.norm + K ≤ ((word a b (n i true) (n i false) (n i true + n i false + K + 1) true)⁻¹ * g).norm
    rw [word_inv]
    exact word_mul hab _ _ _ K (by omega) false hg

end Free

end GroupApproximation.Tiles

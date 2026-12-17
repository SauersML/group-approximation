import GroupApproximation.TwoTapes.Unseen.Copies
import GroupApproximation.TwoTapes.Unseen.Statement

/-!
# First consequences of the rules, in the group

These are the facts about the group that the proof for the worst case uses.

* `copyBy_sq`: a copy undoes itself;
* `copyBy_carry`: `σ p` carries what runs in a room to what runs in the whole hotel, `s σ p = σ p (p σ s σ p)`;
* `exists_word`: every element of `A` is a product of elements of `S`;
* `Rules.exists_length`: there is a number `L` such that every `s_+` is a product of at most `L` elements of `S`;
* `Rules.crew`: the rules give a crew with `n` rooms, for every `n`.  So "Copies are free" (`Crew.free`) applies;
* `Rules.c_eq`: `c = z₀ x z₀ x`;
* `Rules.c_eq_one`: if `S` is empty, then `c = 1`.
-/

namespace GroupApproximation.TwoTapes.Unseen

set_option linter.unusedSectionVars false

variable {S G : Type} [Group G]

theorem copyBy_sq {σ p b : G} (hσ : σ * σ = 1) (hp : p * p = 1) (hb : b * b = 1) :
    copyBy σ p b * copyBy σ p b = 1 := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  have h3 : ∀ g, b * (b * g) = g := fun g => by rw [← mul_assoc, hb, one_mul]
  simp only [copyBy, mul_assoc, h1, h2, h3, hp]

/-- `σ p` carries the copy to the original. -/
theorem copyBy_carry {σ p : G} (hσ : σ * σ = 1) (hp : p * p = 1) (b : G) : b * (σ * p) = σ * p * copyBy σ p b := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  simp only [copyBy, mul_assoc, h1, h2]

/-- Every element of `A` is a product of elements of `S`, as each of them undoes itself. -/
theorem exists_word {s : S → G} (hs : ∀ t, s t * s t = 1) {g : G} (hg : g ∈ Subgroup.closure (Set.range s)) :
    ∃ w : List S, g = (w.map s).prod := by
  have hinv : ∀ w : List S, ((w.map s).prod)⁻¹ = (w.reverse.map s).prod := by
    intro w
    induction w with
    | nil => exact inv_one
    | cons t w ih =>
      rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, inv_eq_of_mul_eq_one_left (hs t), List.reverse_cons,
        List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact ⟨[t], (mul_one (s t)).symm⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v ++ w, by rw [List.map_append, List.prod_append]⟩
  | inv x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨w.reverse, hinv w⟩

namespace Rules

/-- There is one bound for the lengths of the products that give the `s_+`. -/
theorem exists_length [Fintype S] (R : Rules S G) :
    ∃ L : ℕ, ∀ t, ∃ w : List S, w.length ≤ L ∧ R.plus t = (w.map R.s).prod := by
  choose w hw using fun t => exists_word R.s_sq (R.plus_mem t)
  exact ⟨Finset.univ.sup fun t => (w t).length, fun t =>
    ⟨w t, Finset.le_sup (f := fun t => (w t).length) (Finset.mem_univ t), hw t⟩⟩

/-- **The rules give a crew** with `n` rooms, for every `n`. -/
def crew (R : Rules S G) (n : ℕ) : Crew S G n where
  s := R.s
  copy i t := copyBy R.σ (R.p i) (R.s t)
  plus := R.plus
  copy_sq i t := copyBy_sq R.σ_sq (R.p_sq i) (R.s_sq t)
  plus_sq := R.plus_sq
  copy_mem i t := R.copy_mem i t
  plus_mem := R.plus_mem
  copy_comm i j h := R.copy_comm i j fun h' => h (Fin.ext h')
  copy_comm_rest i := R.copy_comm_rest i

/-- `c = z₀ x z₀ x`. -/
theorem c_eq (R : Rules S G) : R.c = R.z₀ * R.x * R.z₀ * R.x := by
  have h : ∀ g, R.z₀ * (R.z₀ * g) = g := fun g => by rw [← mul_assoc, R.z₀_sq, one_mul]
  rw [R.notice]
  simp only [mul_assoc, h, R.x_sq, mul_one]

/-- If `S` is empty, then `c = 1`: the check is trivial, and it still notices the switch. -/
theorem c_eq_one (R : Rules S G) (hS : ¬ Nonempty S) : R.c = 1 := by
  haveI := not_nonempty_iff.1 hS
  have hz := R.z₀_mem
  rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hz
  have h1 := R.notice
  rw [hz, one_mul, mul_one] at h1
  exact mul_right_cancel (b := R.x) (by rw [one_mul]; exact h1.symm)

end Rules

end GroupApproximation.TwoTapes.Unseen

import Mathlib

/-!
# Counting by remainder and quotient

Divide the numbers below `H * g * (n * c)` by `H * g`.  Every pair of a residue of the number modulo
`H` and a residue of the quotient modulo `n` is taken equally often (`card_fibre`).
-/

open Finset

namespace NoQuantitativeDye

/-- Counting numbers by their remainder and their quotient. -/
theorem card_mod_div {R c : ℕ} (hR : 0 < R) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    #{p ∈ range (R * c) | A (p % R) ∧ B (p / R)} =
      #{r ∈ range R | A r} * #{q ∈ range c | B q} := by
  have e1 : ∀ x : ℕ × ℕ, x.1 < R → (x.1 + R * x.2) % R = x.1 := fun x hx ↦ by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have e2 : ∀ x : ℕ × ℕ, x.1 < R → (x.1 + R * x.2) / R = x.2 := fun x hx ↦ by
    rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [← card_product]
  refine card_nbij' (fun p ↦ (p % R, p / R)) (fun x ↦ x.1 + R * x.2) (fun p hp ↦ ?_)
    (fun x hx ↦ ?_) (fun p _ ↦ Nat.mod_add_div p R) fun x hx ↦ ?_
  · have h := mem_filter.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.mod_lt p hR), h.2.1⟩,
      mem_filter.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (mem_range.1 h.1)), h.2.2⟩⟩)
  · have h := mem_product.1 (mem_coe.1 hx)
    have h1 := mem_filter.1 h.1
    have h2 := mem_filter.1 h.2
    have h3 := mem_range.1 h1.1
    have h4 : R * x.2 + R ≤ R * c := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left R (mem_range.1 h2.1)
    have h5 : A ((x.1 + R * x.2) % R) := by
      rw [e1 x h3]
      exact h1.2
    have h6 : B ((x.1 + R * x.2) / R) := by
      rw [e2 x h3]
      exact h2.2
    have h7 : x.1 + R * x.2 < R * c := by omega
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 h7, h5, h6⟩)
  · have h3 := mem_range.1 (mem_filter.1 (mem_product.1 (mem_coe.1 hx)).1).1
    exact Prod.ext (e1 x h3) (e2 x h3)

/-- Each remainder modulo `n` occurs `c` times below `n * c`. -/
theorem card_mod_eq {n l : ℕ} (hl : l < n) (c : ℕ) : #{q ∈ range (n * c) | q % n = l} = c := by
  have h := card_mod_div (c := c) (Nat.zero_lt_of_lt hl) (fun r ↦ r = l) fun q ↦ q = q
  have h1 : #{r ∈ range n | r = l} = 1 := by
    rw [filter_eq', if_pos (mem_range.2 hl), card_singleton]
  have h2 : #{q ∈ range c | q = q} = c := by
    rw [filter_true_of_mem fun _ _ ↦ rfl, card_range]
  rw [h1, h2, one_mul] at h
  refine (congrArg card (filter_congr fun q _ ↦ ?_)).trans h
  exact ⟨fun x ↦ ⟨x, rfl⟩, fun x ↦ x.1⟩

/-- **Equal fibres.** Every pair of a residue `p'` modulo `H` and a residue `l` of the quotient by
`H * g` modulo `n` belongs to exactly `g * c` of the numbers below `H * g * (n * c)`. -/
theorem card_fibre {H g n p' l : ℕ} (hg : 0 < g) (hp : p' < H) (hl : l < n) (c : ℕ) :
    #{p ∈ range (H * g * (n * c)) | p % H = p' ∧ p / (H * g) % n = l} = g * c := by
  have hH : 0 < H := Nat.zero_lt_of_lt hp
  have h := card_mod_div (c := n * c) (Nat.mul_pos hH hg) (fun r ↦ r % H = p') fun q ↦ q % n = l
  rw [card_mod_eq hp, card_mod_eq hl] at h
  refine (congrArg card (filter_congr fun p _ ↦ ?_)).trans h
  have e := Nat.mod_mod_of_dvd p (Nat.dvd_mul_right H g)
  exact and_congr ⟨fun x ↦ e.trans x, fun x ↦ e.symm.trans x⟩ Iff.rfl

end NoQuantitativeDye

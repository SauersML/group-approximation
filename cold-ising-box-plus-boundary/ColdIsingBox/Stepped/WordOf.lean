/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Coding

/-!
# The word of a list of blocks
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

namespace Par

variable {P : Par} {l : ℕ}

/-- The parity of a block: its displacement and its duration agree. -/
theorem block_parity (p : P.DBlock) : (p.1.v - p.1.u + p.1.n) % 2 = 0 := by
  have a := p.1.at_start.1
  have b := p.1.at_end.1
  omega

/-- Every list of codable blocks has a word, which keeps its duration, displacement, weight
and decorations. -/
theorem exists_word (hs : P.s % 2 = 0) (big : 4 * Real.sqrt P.N₀ + 10 < P.r)
    (wide : 2 * P.rm + 8 ≤ P.r) (bs : List P.DBlock) (h : ∀ p ∈ bs, Codable P l p) :
    ∃ w : List (P.Alpha l),
      (((P.strips l).expand 1 l w).length : ℤ) = chainTime (bs.map Prod.fst) ∧
      (P.strips l).bdisp ((P.strips l).expand 1 l w) = chainDisp (bs.map Prod.fst) ∧
      (P.strips l).W ((P.strips l).expand 1 l w) =
        (bs.map fun p ↦ p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c).prod ∧
      (∀ T Y : ℤ, (Y + T + P.s) % 2 = 0 →
        wordSet T Y (w.map (dec hs)) = wordSet T Y bs) ∧
      ∀ (T Y : ℤ) (a a' : Cell 2 → Col), (∀ x, tm P.s x ≤ T → a x = a' x) →
        ∀ x, tm P.s x ≤ T + chainTime (bs.map Prod.fst) →
          chain T Y a ((w.map (dec hs)).map Prod.fst) x = chain T Y a' (bs.map Prod.fst) x := by
  induction bs with
  | nil =>
    refine ⟨[], ?_, ?_, ?_, fun T Y _ ↦ rfl, fun T Y a a' h x hx ↦ h x ?_⟩
    · simp [Strips.expand, chainTime]
    · simp [Strips.expand, Strips.bdisp, chainDisp]
    · simp [Strips.expand, Strips.W]
    · simpa [chainTime] using hx
  | cons p bs ih =>
    obtain ⟨w, len, disp, weight, deco, field⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    obtain ⟨a, codes⟩ : ∃ a : P.Alpha l, Codes P l hs p a := by
      rcases (show p.1.n = 1 ∨ 2 ≤ p.1.n by have := hp.nc.1; omega) with one | long
      · exact codes_sign hs big wide hp one
      · exact codes_defect hs big wide hp long
    refine ⟨a :: w, ?_, ?_, ?_, fun T Y par ↦ ?_, fun T Y b b' agree x hx ↦ ?_⟩
    · rw [Strips.expand_cons, List.length_append, Nat.cast_add, len, codes.len, List.map_cons,
        chainTime_cons]
    · have add : ∀ x y : List (Bool ⊕ P.Tau l), (P.strips l).bdisp (x ++ y) =
          (P.strips l).bdisp x + (P.strips l).bdisp y := by
        intro x y
        unfold Strips.bdisp
        rw [List.map_append, List.sum_append]
      rw [Strips.expand_cons, add, disp, codes.disp, List.map_cons]
      unfold chainDisp
      rw [List.map_cons, List.sum_cons]
    · have mul : ∀ x y : List (Bool ⊕ P.Tau l), (P.strips l).W (x ++ y) =
          (P.strips l).W x * (P.strips l).W y := by
        intro x y
        unfold Strips.W
        rw [List.map_append, List.prod_append]
      rw [Strips.expand_cons, mul, weight, codes.weight, List.map_cons, List.prod_cons]
    · rw [List.map_cons]
      change (dec hs a).2.image (fun R ↦ R.image fun x ↦ x + place T Y (dec hs a).1.u) ∪
          wordSet (T + (dec hs a).1.n) (Y - (dec hs a).1.u + (dec hs a).1.v) (w.map (dec hs)) =
        p.2.image (fun R ↦ R.image fun x ↦ x + place T Y p.1.u) ∪
          wordSet (T + p.1.n) (Y - p.1.u + p.1.v) bs
      have next : Y - (dec hs a).1.u + (dec hs a).1.v = Y - p.1.u + p.1.v := by
        rw [codes.u, codes.v]
        ring
      have even := block_parity p
      rw [next, codes.n, deco _ _ (by omega), codes.u]
      congr 1
      obtain ⟨d, half, e, -⟩ := codes.deco
      have u : p.1.u % 2 = 0 := by
        have := p.1.at_start.1
        omega
      have shift : ![d, d] + place T Y 0 = place T Y p.1.u := by
        funext i
        unfold place
        fin_cases i <;> simp <;> omega
      rw [e, image_image]
      refine image_congr fun R _ ↦ ?_
      change (R.image fun x ↦ x + ![d, d]).image (fun x ↦ x + place T Y 0) = _
      rw [image_image]
      refine image_congr fun x _ ↦ ?_
      change x + ![d, d] + place T Y 0 = x + place T Y p.1.u
      rw [add_assoc, shift]
    · rw [List.map_cons, List.map_cons, List.map_cons]
      change chain (T + (dec hs a).1.n) (Y - (dec hs a).1.u + (dec hs a).1.v)
          (attach T Y b (dec hs a).1) ((w.map (dec hs)).map Prod.fst) x =
        chain (T + p.1.n) (Y - p.1.u + p.1.v) (attach T Y b' p.1) (bs.map Prod.fst) x
      have next : Y - (dec hs a).1.u + (dec hs a).1.v = Y - p.1.u + p.1.v := by
        rw [codes.u, codes.v]
        ring
      rw [next, codes.n]
      obtain ⟨d, half, -, same⟩ := codes.deco
      refine field _ _ _ _ (fun y hy ↦ ?_) x ?_
      · change (if tm P.s y < T then b y else
            (tr (place T Y (dec hs a).1.u)).map (dec hs a).1.b y) =
          if tm P.s y < T then b' y else (tr (place T Y p.1.u)).map p.1.b y
        split_ifs with before
        · exact agree y before.le
        have moved : place T Y p.1.u = place T Y 0 + ![d, d] := by
          funext i
          unfold place
          fin_cases i <;> simp <;> omega
        have time : tm P.s (y - place T Y 0) = tm P.s y - T := by
          unfold tm place
          simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        rw [codes.u, tr_apply, tr_apply, ← same _ (by omega) (by omega), moved,
          show y - (place T Y 0 + ![d, d]) = y - place T Y 0 - ![d, d] by abel]
        exact tr_apply _ _ _
      · rw [List.map_cons, chainTime_cons] at hx
        omega

end Par

end ColdIsing.Stepped

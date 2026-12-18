/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoMain
public import SlowWalksOnTriangulations.Power
public import SlowWalksOnTriangulations.ShapeSums

/-!
# A larger power of `n` for the branch-rotation chain on cladograms

If there are profiles (`ProfilesExist`), then the relaxation time of the branch-rotation chain on the
cladograms with `n` leaves is at least of order `n ^ (3/2 + β/4)` (`rotationSlowerByAPower_of_profiles`).

The test function is `lenOf ψ x`, the sum of `ψ` over the branches at the path from the root to a fixed
leaf `x`. Its values are distributed as `path ψ` at a uniform leaf of a uniform plane tree
(`sum_lenOf`). For its energy, let an exchange count twice if it gives one more branch at the path, once
if the number of branches stays the same, and not at all if there is one branch less. With these
weights the exchanges of every single cladogram give the sum of `turns ψ + 4 * join ψ` over the branches
at the path (`sum_tilt`), by induction along the path. Reading every exchange in both directions
removes the weights (`sum_lenOf_exchange`). So the energy is the same sum over plane trees as for the
triangulations.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter
open scoped BinaryTree

section Path

variable {α : Type*} [DecidableEq α]

/-- The sum of `ψ` over the branches at the path from the root to `x`. -/
noncomputable def lenOf (ψ : BinaryTree Unit → ℝ) (x : α) (T : Finset (Finset α)) : ℝ :=
  ∑ D ∈ side x T, ψ (shape D T)

variable {S A D F : Finset α} {T T₁ T₂ : Finset (Finset α)} {x : α}

theorem lenOf_join (ψ : BinaryTree Unit → ℝ) (hA : A ⊆ S) (hx : x ∈ S) (hxA : x ∉ A)
    (n₁ : A.Nonempty) (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) :
    lenOf ψ x (insert S (T₁ ∪ T₂)) = ψ (shape A T₁) + lenOf ψ x T₂ := by
  have n₂ : (S \ A).Nonempty := ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩
  have e1 : shape A (insert S (T₁ ∪ T₂)) = shape A T₁ := by
    rw [← shape_low A (insert S (T₁ ∪ T₂)), low_join_left h₁ h₂ n₂]
  have e2 : ∀ D ∈ side x T₂, ψ (shape D (insert S (T₁ ∪ T₂))) = ψ (shape D T₂) := by
    intro D hD
    rw [← shape_low D (insert S (T₁ ∪ T₂)),
      low_join_right h₁ hA n₁ (h₂.subset D (mem_side.1 hD).1), shape_low]
  rw [lenOf, side_join hx hxA n₁ h₁ h₂, sum_insert (notMem_side n₁ h₂), e1, sum_congr rfl e2, lenOf]

theorem card_side_join (hx : x ∈ S) (hxA : x ∉ A) (n₁ : A.Nonempty) (h₁ : IsCladogram A T₁)
    (h₂ : IsCladogram (S \ A) T₂) :
    (side x (insert S (T₁ ∪ T₂))).card = (side x T₂).card + 1 := by
  rw [side_join hx hxA n₁ h₁ h₂, card_insert_of_notMem (notMem_side n₁ h₂)]

theorem lenOf_split (ψ : BinaryTree Unit → ℝ) (h : IsCladogram S T) (hA : A ∈ T) (hB : S \ A ∈ T)
    (hx : x ∈ S) (hxA : x ∉ A) :
    lenOf ψ x T = ψ (shape A T) + lenOf ψ x (low (S \ A) T) := by
  have e := lenOf_join ψ (h.subset A hA) hx hxA (h.nonempty A hA) (h.isCladogram_low hA)
    (h.isCladogram_low hB)
  rwa [h.join_low hA hB, shape_low] at e

theorem card_side_split (h : IsCladogram S T) (hA : A ∈ T) (hB : S \ A ∈ T) (hx : x ∈ S)
    (hxA : x ∉ A) : (side x T).card = (side x (low (S \ A) T)).card + 1 := by
  have e := card_side_join hx hxA (h.nonempty A hA) (h.isCladogram_low hA) (h.isCladogram_low hB)
  rwa [h.join_low hA hB] at e

/-- When the branch `D` next to the root goes, its two halves become branches at the path. -/
theorem lenOf_turned (ψ : BinaryTree Unit → ℝ) (h : TwoSplits S D F T) (hx : x ∈ S) (hxD : x ∉ D) :
    lenOf ψ x (turned S D F T) =
      ψ (shape F T) + (ψ (shape (D \ F) T) + lenOf ψ x (low (S \ D) T)) := by
  have hxF : x ∉ F := fun h' => hxD (h.hFD h')
  have hxE : x ∉ D \ F := fun h' => hxD (mem_sdiff.1 h').1
  have e1 : lenOf ψ x (turned S D F T) = ψ (shape F (low F T)) +
      lenOf ψ x (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T)) :=
    lenOf_join ψ h.hFS hx hxF (h.clad.nonempty _ h.hF) (h.clad.isCladogram_low h.hF) h.clad_new
  have e2 : lenOf ψ x (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T)) =
      ψ (shape (D \ F) (low (D \ F) T)) + lenOf ψ x (low (S \ D) T) :=
    lenOf_join ψ h.half_subset (mem_sdiff.2 ⟨hx, hxF⟩) hxE (h.clad.nonempty _ h.hE)
      (h.clad.isCladogram_low h.hE) h.clad_rest
  rw [e1, e2, shape_low, shape_low]

theorem card_side_turned (h : TwoSplits S D F T) (hx : x ∈ S) (hxD : x ∉ D) :
    (side x (turned S D F T)).card = (side x (low (S \ D) T)).card + 1 + 1 := by
  have hxF : x ∉ F := fun h' => hxD (h.hFD h')
  have hxE : x ∉ D \ F := fun h' => hxD (mem_sdiff.1 h').1
  have e1 : (side x (turned S D F T)).card =
      (side x (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T))).card + 1 :=
    card_side_join hx hxF (h.clad.nonempty _ h.hF) (h.clad.isCladogram_low h.hF) h.clad_new
  have e2 : (side x (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T))).card =
      (side x (low (S \ D) T)).card + 1 :=
    card_side_join (mem_sdiff.2 ⟨hx, hxF⟩) hxE (h.clad.nonempty _ h.hE)
      (h.clad.isCladogram_low h.hE) h.clad_rest
  rw [e1, e2]

end Path

section Tilt

/-- The weight of an exchange that changes the number of branches at the path from `i` to `j`. -/
noncomputable def tilt (i j : ℕ) : ℝ := if i < j then 2 else if i = j then 1 else 0

theorem tilt_of_lt {i j : ℕ} (h : i < j) : tilt i j = 2 := by
  rw [tilt, if_pos h]

theorem tilt_self (i : ℕ) : tilt i i = 1 := by
  rw [tilt, if_neg (lt_irrefl i), if_pos rfl]

theorem tilt_of_gt {i j : ℕ} (h : j < i) : tilt i j = 0 := by
  rw [tilt, if_neg (Nat.not_lt.2 h.le), if_neg h.ne']

theorem tilt_succ (i j : ℕ) : tilt (i + 1) (j + 1) = tilt i j := by
  rcases lt_trichotomy i j with h | h | h
  · rw [tilt_of_lt h, tilt_of_lt (Nat.add_lt_add_right h 1)]
  · rw [h, tilt_self, tilt_self]
  · rw [tilt_of_gt h, tilt_of_gt (Nat.add_lt_add_right h 1)]

theorem tilt_add (i j : ℕ) : tilt i j + tilt j i = 2 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [tilt_of_lt h, tilt_of_gt h, add_zero]
  · rw [h, tilt_self]
    norm_num
  · rw [tilt_of_gt h, tilt_of_lt h, zero_add]

/-- What one branch contributes to the energy. -/
noncomputable def loads (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ℝ :=
  turns ψ t + 4 * join ψ t

variable {α : Type*} [DecidableEq α] {ψ : BinaryTree Unit → ℝ}

/-- **The weighted exchanges of one cladogram,** by induction along the path to `x`. -/
theorem sum_tilt (hψ : SwapInvariant ψ) (m : ℕ) : ∀ (S : Finset α) (T : Finset (Finset α)) (x : α),
    IsCladogram S T → x ∈ S → S.card = m + 1 →
      ∑ T' ∈ exchanges S T,
          tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2 =
        lenOf (loads ψ) x T := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S T x h hx hS
  by_cases hne : S = {x}
  · have key : ∀ (φ : BinaryTree Unit → ℝ) (U : Finset (Finset α)), IsCladogram S U →
        lenOf φ x U = 0 := by
      intro φ U hU
      have h1 := mem_clads.2 hU
      rw [hne, clads_singleton, mem_singleton] at h1
      rw [lenOf, h1, side_singleton, sum_empty]
    rw [key (loads ψ) T h]
    refine sum_eq_zero fun T' hT' => ?_
    rw [key ψ T h, key ψ T' (mem_exchanges.1 hT').1, sub_self, sq, mul_zero, mul_zero]
  · obtain ⟨A, hxA, hA, hB⟩ := h.exists_split hx hne
    obtain ⟨G, hG⟩ : ∃ G : Finset (Finset α) → ℝ, ∀ T', G T' =
        tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2 :=
      ⟨_, fun _ => rfl⟩
    have n₁ := h.nonempty A hA
    have hAS := h.subset A hA
    have hxB : x ∈ S \ A := mem_sdiff.2 ⟨hx, hxA⟩
    have cA := h.isCladogram_low hA
    have cB := h.isCladogram_low hB
    have k1 := card_pos.2 n₁
    have k2 := card_pos.2 (h.nonempty _ hB)
    have k3 := card_sdiff_add_card_eq_card hAS
    have pT := lenOf_split ψ h hA hB hx hxA
    have qT := card_side_split h hA hB hx hxA
    -- the exchange happens inside the branch `A`
    have b1 : ∑ U ∈ exchanges A (low A T), G (insert S (U ∪ low (S \ A) T)) =
        turns ψ (shape A T) := by
      have h1 := sum_exchanges_eq_turns (A.card - 1) ψ hψ A (low A T) cA (by omega)
      rw [shape_low] at h1
      rw [← h1]
      refine sum_congr rfl fun U hU => ?_
      have cU := (mem_exchanges.1 hU).1
      rw [hG, card_side_join hx hxA n₁ cU cB, lenOf_join ψ hAS hx hxA n₁ cU cB, pT, qT, tilt_self,
        one_mul, add_sub_add_right_eq_sub]
    -- it happens further along the path
    have b2 : ∑ V ∈ exchanges (S \ A) (low (S \ A) T), G (insert S (low A T ∪ V)) =
        lenOf (loads ψ) x (low (S \ A) T) := by
      have h1 := ih ((S \ A).card - 1) (by omega) (S \ A) (low (S \ A) T) x cB hxB (by omega)
      rw [← h1]
      refine sum_congr rfl fun V hV => ?_
      have cV := (mem_exchanges.1 hV).1
      rw [hG, card_side_join hx hxA n₁ cA cV, lenOf_join ψ hAS hx hxA n₁ cA cV, shape_low, pT, qT,
        tilt_succ, add_sub_add_left_eq_sub]
    -- the branch `A` is taken apart
    have b3 : ∑ T' ∈ (exchanges S T).filter fun T' => A ∉ T', G T' = 4 * join ψ (shape A T) := by
      obtain ⟨y, hy⟩ := n₁
      by_cases hAy : A = {y}
      · have hcard : A.card = 1 := by rw [hAy, card_singleton]
        rw [shape_of_card h.nonempty hcard.le, join, mul_zero]
        refine sum_eq_zero fun T' hT' => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hT'
        refine absurd ?_ h2
        rw [hAy]
        exact (mem_exchanges.1 h1).1.singleton_mem (hAS hy)
      · obtain ⟨F, -, hF, hE⟩ := cA.exists_split hy hAy
        have t : TwoSplits S A F T :=
          { clad := h
            hD := hA
            hs := hB
            hF := (mem_low.1 hF).1
            hFD := (mem_low.1 hF).2
            hE := (mem_low.1 hE).1 }
        have t1 := lenOf_turned ψ t hx hxA
        have t2 := lenOf_turned ψ t.flip hx hxA
        rw [t.sdiff_half] at t2
        have c1 := card_side_turned t hx hxA
        have c2 := card_side_turned t.flip hx hxA
        have w1 : tilt (side x T).card (side x (turned S A F T)).card = 2 :=
          tilt_of_lt (by omega)
        have w2 : tilt (side x T).card (side x (turned S A (A \ F) T)).card = 2 :=
          tilt_of_lt (by omega)
        have e := shape_split cA hF hE
        rw [shape_low, shape_low_of_subset t.hFD, shape_low_of_subset sdiff_subset] at e
        have e' : join ψ (shape A T) =
            (ψ (shape F T) + ψ (shape (A \ F) T) - ψ (shape A T)) ^ 2 := by
          rcases e with e | e
          · rw [e, join_node]
          · rw [e, join_node, add_comm (ψ (shape (A \ F) T))]
        rw [t.sum_gone G, hG, hG, w1, w2, t1, t2, pT, e']
        ring
    -- the rest of the path goes, or two neighbouring branches are joined
    have b4 : ∑ T' ∈ (exchanges S T).filter fun T' => S \ A ∉ T', G T' = 0 := by
      refine sum_eq_zero fun T' hT' => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hT'
      obtain ⟨h3, h4⟩ := mem_exchanges.1 h1
      obtain ⟨a, b, c, sw⟩ := exists_switch h h3 h4
      have e : a ∪ b = S \ A := by
        by_contra hcon
        refine h2 ((sw.same (S \ A) (Ne.symm hcon) fun e' => sw.hN' ?_).1 hB)
        rw [← e']
        exact hB
      have hxab : x ∈ a ∪ b := by
        rw [e]
        exact hxB
      rcases mem_union.1 hxab with hxa | hxb
      · have e1 : side x T = side x T' := sw.side_eq (Or.inl hxa)
        have e2 : lenOf ψ x T = lenOf ψ x T' := by
          rw [lenOf, lenOf, ← e1]
          refine sum_congr rfl fun D hD => congrArg ψ (shape_congr fun C hC => sw.same C ?_ ?_)
          · intro e3
            refine (mem_side.1 hD).2.1 (hC ?_)
            rw [e3]
            exact mem_union_left b hxa
          · intro e3
            refine (mem_side.1 hD).2.1 (hC ?_)
            rw [e3]
            exact mem_union_left c hxa
        rw [hG, e2, sub_self, sq, mul_zero, mul_zero]
      · have c1 := sw.card_side_b hxb
        rw [hG, tilt_of_gt (show (side x T').card < (side x T).card by omega), zero_mul]
    calc ∑ T' ∈ exchanges S T,
          tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2
        = ∑ T' ∈ exchanges S T, G T' := sum_congr rfl fun T' _ => (hG T').symm
      _ = turns ψ (shape A T) + lenOf (loads ψ) x (low (S \ A) T) +
            4 * join ψ (shape A T) + 0 := by
          rw [sum_exchanges_split h hA hB G, b1, b2, b3, b4]
      _ = loads ψ (shape A T) + lenOf (loads ψ) x (low (S \ A) T) := by
          rw [loads]
          ring
      _ = lenOf (loads ψ) x T := (lenOf_split (loads ψ) h hA hB hx hxA).symm

/-- **The energy of `lenOf ψ x`.** Every exchange is read in both directions. -/
theorem sum_lenOf_exchange (hψ : SwapInvariant ψ) {m : ℕ} {S : Finset α} {x : α} (hx : x ∈ S)
    (hS : S.card = m + 1) :
    ∑ T ∈ clads S, ∑ T' ∈ exchanges S T, (lenOf ψ x T - lenOf ψ x T') ^ 2 =
      ∑ T ∈ clads S, lenOf (loads ψ) x T := by
  have h1 : ∀ T ∈ clads S, ∑ T' ∈ exchanges S T,
        tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2 =
      lenOf (loads ψ) x T := fun T hT => sum_tilt hψ m S T x (mem_clads.1 hT) hx hS
  have h2 : ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
        tilt (side x T').card (side x T).card * (lenOf ψ x T' - lenOf ψ x T) ^ 2 =
      ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
        tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2 := by
    refine sum_comm' fun T T' => ?_
    rw [mem_exchanges, mem_exchanges, mem_clads, mem_clads]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩
  have h3 : 2 * ∑ T ∈ clads S, ∑ T' ∈ exchanges S T, (lenOf ψ x T - lenOf ψ x T') ^ 2 =
      ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
          tilt (side x T).card (side x T').card * (lenOf ψ x T - lenOf ψ x T') ^ 2 +
        ∑ T ∈ clads S, ∑ T' ∈ exchanges S T,
          tilt (side x T').card (side x T).card * (lenOf ψ x T' - lenOf ψ x T) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T' _ => ?_
    have h5 := tilt_add (side x T).card (side x T').card
    linear_combination (-(lenOf ψ x T - lenOf ψ x T') ^ 2) * h5
  rw [h2, sum_congr rfl h1] at h3
  linarith

end Tilt

section Transfer

variable {α : Type*} [DecidableEq α] {ψ : BinaryTree Unit → ℝ}

theorem swapInvariant_join (hψ : SwapInvariant ψ) : SwapInvariant (join ψ) := by
  intro t t' h
  cases h with
  | root l r => rw [join_node, join_node, hψ _ _ (Swap.root l r), add_comm (ψ l)]
  | left r h => rw [join_node, join_node, hψ _ _ (Swap.left r h), hψ _ _ h]
  | right l h => rw [join_node, join_node, hψ _ _ (Swap.right l h), hψ _ _ h]

theorem swapInvariant_loads (hψ : SwapInvariant ψ) : SwapInvariant (loads ψ) := by
  intro t t' h
  rw [loads, loads, swapInvariant_turns hψ _ _ h, swapInvariant_join hψ _ _ h]

theorem sum_loads (hψ : SwapInvariant ψ) (a : ℕ) :
    ∑ t ∈ trees a, loads ψ t = ∑ t ∈ trees a, 2 * (inside ψ t + 2 * join ψ t) := by
  have h1 : ∑ t ∈ trees a, loads ψ t = 2 * ∑ t ∈ trees a, inside ψ t +
      4 * ∑ t ∈ trees a, join ψ t := by
    simp only [loads]
    rw [sum_add_distrib, sum_turns a ψ hψ, ← mul_sum]
  have h2 : ∑ t ∈ trees a, 2 * (inside ψ t + 2 * join ψ t) =
      2 * (∑ t ∈ trees a, inside ψ t + 2 * ∑ t ∈ trees a, join ψ t) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
  rw [h1, h2]
  ring

/-- The energy as a sum over plane trees with a marked leaf. -/
theorem sum_lenOf_loads (hψ : SwapInvariant ψ) (m : ℕ) {S : Finset α} {x : α} (hx : x ∈ S)
    (hS : S.card = m + 1) :
    ∑ T ∈ clads S, lenOf (loads ψ) x T = (m.factorial : ℝ) / 2 ^ m *
      ∑ t ∈ trees m, ∑ h ∈ range (m + 1), path (fun s => 2 * (inside ψ s + 2 * join ψ s)) t h :=
  sum_side (fun A T => loads ψ (shape A T)) (fun s => 2 * (inside ψ s + 2 * join ψ s))
    (fun A T => congrArg (loads ψ) (shape_low A T).symm)
    (fun a A hA => (sum_shape a (loads ψ) (swapInvariant_loads hψ) A hA).trans
      (congrArg (fun y : ℝ => ((a + 1).factorial : ℝ) / 2 ^ a * y) (sum_loads hψ a))) m S x hx hS

/-- **The values of `lenOf ψ x` in a uniform cladogram are those of `path ψ` at a uniform leaf of a
uniform plane tree.** -/
theorem sum_lenOf (hψ : SwapInvariant ψ) (m : ℕ) : ∀ (S : Finset α) (x : α) (Φ : ℝ → ℝ), x ∈ S →
    S.card = m + 1 → ∑ T ∈ clads S, Φ (lenOf ψ x T) = (m.factorial : ℝ) / 2 ^ m *
      ∑ t ∈ trees m, ∑ h ∈ range (m + 1), Φ (path ψ t h) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S x Φ hx hS
  rcases m with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hS
    have e : ∀ z : α, lenOf ψ z {({z} : Finset α)} = 0 := fun z => by
      rw [lenOf, side_singleton, sum_empty]
    rw [mem_singleton.1 hx, clads_singleton, sum_singleton, e, trees,
      BinaryTree.treesOfNumNodesEq_zero, sum_singleton, zero_add, sum_range_one, path_nil,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul]
  · have hne : S ≠ {x} := by
      intro e
      rw [e, card_singleton] at hS
      omega
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → BinaryTree Unit → ℝ, ∀ j l, φ j l = (j.factorial : ℝ) / 2 ^ j *
        ∑ t ∈ trees j, ∑ h ∈ range (j + 1), Φ (ψ l + path ψ t h) := ⟨_, fun _ _ => rfl⟩
    have hφs : ∀ j, SwapInvariant (φ j) := by
      intro j l l' h
      rw [hφ, hφ, hψ _ _ h]
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ a, F a = ((a - 1 + 1).factorial : ℝ) / 2 ^ (a - 1) *
        ∑ l ∈ trees (a - 1), φ (m + 1 - a) l := ⟨_, fun _ => rfl⟩
    have step : ∀ A ∈ (S.erase x).powerset.erase ∅,
        ∑ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A), Φ (lenOf ψ x (insert S (T₁ ∪ T₂))) = F A.card := by
      intro A hA
      obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
      obtain ⟨c0, c1, c2⟩ := card_halves hx hS hA
      have h3 : ∀ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A), Φ (lenOf ψ x (insert S (T₁ ∪ T₂))) =
          φ (m + 1 - A.card) (shape A T₁) := by
        intro T₁ hT₁
        have h4 := ih (m + 1 - A.card) (by omega) (S \ A) x (fun y => Φ (ψ (shape A T₁) + y))
          (mem_sdiff.2 ⟨hx, hxA⟩) c2
        rw [hφ]
        refine Eq.trans (sum_congr rfl fun T₂ hT₂ => ?_) h4
        rw [lenOf_join ψ hAS hx hxA n₁ (mem_clads.1 hT₁) (mem_clads.1 hT₂)]
      rw [sum_congr rfl h3, sum_shape (A.card - 1) (φ (m + 1 - A.card)) (hφs _) A (by omega), hF]
    rw [sum_clads hx hne, sum_congr rfl step, sum_parts hx hS F,
      sum_leaves_succ m (fun t h => Φ (path ψ t h)) (fun s b h => Φ (ψ s + path ψ b h))
        (fun _ _ _ hh => congrArg Φ (path_left _ _ _ hh))
        (fun _ _ _ => congrArg Φ (path_right _ _ _ _)),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have h5 : ∑ l ∈ trees i, φ j l = (j.factorial : ℝ) / 2 ^ j *
        ∑ s ∈ trees i, ∑ b ∈ trees j, ∑ h ∈ range (j + 1), Φ (ψ s + path ψ b h) := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => hφ j l
    have h7 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ i * 2 ^ j := by
      rw [← hij]
      ring
    rw [hF, Nat.add_sub_cancel, show m + 1 - (i + 1) = j by omega, h5, ← choose_mul hij, h7]
    ring

end Transfer

section Bound

variable {ψ : BinaryTree Unit → ℝ}

/-- The variational bound for `lenOf ψ x`, written with plane trees. The right side is the one of
`gap_mul_sum_variance_le_path`. -/
theorem rotation_gap_mul_le_path (hψ : SwapInvariant ψ) {m : ℕ} (hm : 1 ≤ m) :
    (1 - secondEigenvalue (rotation (m + 2))) *
      ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2 ≤
      (∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2) *
        (1 / (m : ℝ)) / 2 := by
  have h2m : 2 ≤ m + 2 := Nat.le_add_left 2 m
  have hcard : (univ : Finset (Fin (m + 2))).card = m + 1 + 1 :=
    card_univ.trans (Fintype.card_fin _)
  have hx : (0 : Fin (m + 2)) ∈ (univ : Finset (Fin (m + 2))) := mem_univ 0
  have hg : 0 ≤ 1 - secondEigenvalue (rotation (m + 2)) :=
    (sub_pos.2 (secondEigenvalue_lt_one (isWalk_rotation h2m) rotation_connected)).le
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 1 - secondEigenvalue (rotation (m + 2)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((m + 1).factorial : ℝ) / 2 ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
      (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ ij ∈ antidiagonal m,
      2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    rw [hK]
    exact div_pos hf (by positivity)
  -- the mean
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (lenOf ψ (0 : Fin (m + 2)) T - c) = 0 := by
    have hpos : (0 : ℝ) < ((clads (univ : Finset (Fin (m + 2)))).card : ℝ) := by
      exact_mod_cast card_pos.2 (clads_nonempty ⟨0, hx⟩)
    refine ⟨(∑ T ∈ clads (univ : Finset (Fin (m + 2))), lenOf ψ (0 : Fin (m + 2)) T) /
      ((clads (univ : Finset (Fin (m + 2)))).card : ℝ), ?_⟩
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_same_eq _ hpos.ne', sub_self]
  -- the variance from below
  have hvar : K * V ≤
      ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (lenOf ψ (0 : Fin (m + 2)) T - c) ^ 2 := by
    have h1 : ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (lenOf ψ (0 : Fin (m + 2)) T - c) ^ 2 =
        ((m + 1).factorial : ℝ) / 2 ^ (m + 1) *
          ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), (path ψ t h - c) ^ 2 :=
      sum_lenOf hψ (m + 1) univ 0 (fun y => (y - c) ^ 2) hx hcard
    have h2 : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), (path ψ t h - c) ^ 2 =
        ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1), (path ψ t h - c) ^ 2 := sum_comm
    rw [h1, ← hK, h2, hV]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun h _ =>
      sum_sq_sub_le (trees (m + 1)) (fun t => path ψ t h) _ c
        (sum_sub_treeMean (path ψ) (m + 1) h)) hK0.le
  -- the energy
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ T ∈ clads (univ : Finset (Fin (m + 2))),
      ∑ T' ∈ exchanges univ T, (lenOf ψ (0 : Fin (m + 2)) T - lenOf ψ 0 T') ^ 2 := ⟨_, rfl⟩
  have hen : g * ∑ T ∈ clads (univ : Finset (Fin (m + 2))),
      (lenOf ψ (0 : Fin (m + 2)) T - c) ^ 2 ≤ rate (m + 2) * E / 2 := by
    rw [hE, hgdef, ← energy_rotation (lenOf ψ (0 : Fin (m + 2))),
      ← sum_cladogram fun T => (lenOf ψ (0 : Fin (m + 2)) T - c) ^ 2]
    exact gap_mul_variance_le (isWalk_rotation h2m) rotation_connected
      (fun T => lenOf ψ (0 : Fin (m + 2)) T.1) c
      ((sum_cladogram fun T => lenOf ψ (0 : Fin (m + 2)) T - c).trans hc)
  have hE1 : E = 2 * (K * X) := by
    have h2 : E = ∑ T ∈ clads (univ : Finset (Fin (m + 2))), lenOf (loads ψ) 0 T :=
      hE.trans (sum_lenOf_exchange hψ hx hcard)
    have h3 := sum_lenOf_loads hψ (m + 1) hx hcard
    have h4 : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1),
        path (fun s => 2 * (inside ψ s + 2 * join ψ s)) t h = 2 * X := by
      rw [sum_path, hX, mul_sum]
      refine sum_congr rfl fun ij _ => ?_
      rw [← mul_sum]
      ring
    rw [h2, h3, h4, ← hK]
    ring
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact sum_nonneg fun T _ => sum_nonneg fun T' _ => sq_nonneg _
  have hQ : 0 ≤ K * X := by linarith
  rw [← hgdef] at hg
  rw [← hgdef, ← hV, ← hX]
  refine le_of_mul_le_mul_left ?_ hK0
  calc K * (g * V) = g * (K * V) := by ring
    _ ≤ g * ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (lenOf ψ (0 : Fin (m + 2)) T - c) ^ 2 :=
        mul_le_mul_of_nonneg_left hvar hg
    _ ≤ rate (m + 2) * E / 2 := hen
    _ = K * X * rate (m + 2) := by
        rw [hE1]
        ring
    _ ≤ K * X * (1 / (m : ℝ) / 2) := mul_le_mul_of_nonneg_left (rate_le hm) hQ
    _ = K * (X * (1 / (m : ℝ)) / 2) := by ring

end Bound

/-- **Profiles give a relaxation time of order at least `n ^ (3/2 + β/4)` for the branch-rotation
chain.** -/
theorem rotationSlowerByAPower_of_profiles (h : ProfilesExist) : RotationSlowerByAPower := by
  obtain ⟨β, C, hβ, hP⟩ := h
  have hK : 0 < 49152 * |C| + 1 := by positivity
  refine ⟨1 / (49152 * |C| + 1), β / 4, by positivity, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 53248, eventually_ge_atTop 154] with n hRn hn
  obtain ⟨m, hm, rfl⟩ : ∃ m, 152 ≤ m ∧ n = m + 2 := ⟨n - 2, by omega, by omega⟩
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by norm_num
  rw [hcast] at hRn ⊢
  have hp : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((m : ℝ) + 3) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hR : 53248 ≤ R := by
    rw [hRdef]
    exact hRn.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  have hR4 : R ^ 4 = (m : ℝ) + 3 := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  obtain ⟨ψ, hψ⟩ := hP R (by linarith)
  have hm1 : 1 ≤ m := by omega
  have h6 : 0 < 1 - secondEigenvalue (rotation (m + 2)) :=
    sub_pos.2 (secondEigenvalue_lt_one (isWalk_rotation (Nat.le_add_left 2 m)) rotation_connected)
  have h1 := gap_le_of_variance hψ hm hR hR4 h6.le (rotation_gap_mul_le_path hψ.swap hm1)
  have hRβ : R ^ (-β) * ((m : ℝ) + 3) ^ (β / 4) = 1 := by
    rw [hRdef, ← Real.rpow_mul hp.le, ← Real.rpow_add hp,
      show (1 / 4 * -β + β / 4 : ℝ) = 0 by ring, Real.rpow_zero]
  have hpow : ((m : ℝ) + 2) ^ (3 / 2 + β / 4 : ℝ) ≤
      ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) := by
    rw [← rpow_three_halves hp, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h9 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le (β / 4))
  have h10 : 49152 * (C * R ^ (-β)) * ((m : ℝ) + 3) ^ (β / 4) = 49152 * C := by
    linear_combination 49152 * C * hRβ
  have h11 : ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) *
      (1 - secondEigenvalue (rotation (m + 2))) ≤ 49152 * |C| + 1 := by
    have h12 := le_abs_self C
    rw [h10] at h9
    linarith
  rw [relaxationTime, le_div_iff₀ h6]
  calc 1 / (49152 * |C| + 1) * ((m : ℝ) + 2) ^ (3 / 2 + β / 4 : ℝ) *
        (1 - secondEigenvalue (rotation (m + 2)))
      ≤ 1 / (49152 * |C| + 1) *
        (((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4)) *
          (1 - secondEigenvalue (rotation (m + 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) h6.le
    _ = ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) *
          (1 - secondEigenvalue (rotation (m + 2))) / (49152 * |C| + 1) := by ring
    _ ≤ 1 := (div_le_one hK).2 h11

end SlowWalksOnTriangulations

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Few places see two far points of a finite set

Let `X` be a finite set of points in a finite-dimensional space. A place is a pair `(j, q)` of a
scale `2 ^ j` and a point `q`. It *sees* two points of `X` if both have distance at most `R * 2 ^ j`
from `q` and at least `2 ^ j` from each other. If different places of the same scale have distance
at least `2 ^ j`, then at most `C * #X` places see two points, with `C` depending on the space and
on `R` only (`exists_card_places_le`). The number of scales does not matter.

Proof: let `pack X r` be the largest number of points of `X` with mutual distances at least `r`.
Take places of one scale `D` that are far from each other, and a largest set of points with
distances at least `2 ^ b * D`. It has at most one point near each place. Replace this point by the
two points that the place sees. So `pack X D` is larger than `pack X (2 ^ b * D)` by the number of
these places, and the differences add up to at most `b * #X`.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

section Pack

variable {E : Type*} [MetricSpace E]

/-- Different points of `S` have distance at least `r`. -/
def Sep (S : Finset E) (r : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y

open Classical in
/-- The largest number of points of `X` with mutual distances at least `r`. -/
noncomputable def pack (X : Finset E) (r : ℝ) : ℕ :=
  (X.powerset.filter fun S => Sep S r).sup Finset.card

theorem card_le_pack {X S : Finset E} {r : ℝ} (h : S ⊆ X) (hS : Sep S r) :
    S.card ≤ pack X r := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h, hS⟩)

theorem pack_le_card (X : Finset E) (r : ℝ) : pack X r ≤ X.card := by
  classical
  exact Finset.sup_le fun S hS =>
    Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)

theorem exists_pack (X : Finset E) (r : ℝ) : ∃ S ⊆ X, Sep S r ∧ S.card = pack X r := by
  classical
  have h : (X.powerset.filter fun S => Sep S r).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset X,
      fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨S, hS, h1⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 h2, h3, h1.symm⟩

/-- The places `q ∈ G` of one scale `D` are far from each other, and each sees two points `p q i` of
`X`. Then there are more points with distances `D` than with distances `L * D`, by the number of
places. -/
theorem card_add_pack_le {X G : Finset E} {R D L : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    (hL : 2 * R + 2 < L) (hG : Sep G ((2 * R + 1) * D)) (p : E → Bool → E)
    (hX : ∀ q ∈ G, ∀ i, p q i ∈ X) (hp : ∀ q ∈ G, ∀ i, dist (p q i) q ≤ R * D)
    (hpp : ∀ q ∈ G, D ≤ dist (p q false) (p q true)) :
    G.card + pack X (L * D) ≤ pack X D := by
  classical
  obtain ⟨S, hSX, hS, hcard⟩ := exists_pack X (L * D)
  -- the new points are far from each other
  have h1 : ∀ q ∈ G, ∀ i, ∀ q' ∈ G, ∀ i', (q, i) ≠ (q', i') → D ≤ dist (p q i) (p q' i') := by
    intro q hq i q' hq' i' hne
    by_cases h : q = q'
    · subst h
      have h2 : i ≠ i' := fun e => hne (by rw [e])
      cases i <;> cases i'
      · exact absurd rfl h2
      · exact hpp q hq
      · rw [dist_comm]
        exact hpp q hq
      · exact absurd rfl h2
    · have h2 := hG q hq q' hq' h
      have h3 := hp q hq i
      have h4 := hp q' hq' i'
      have h5 := dist_triangle4 q (p q i) (p q' i') q'
      rw [dist_comm q (p q i)] at h5
      linarith
  let S₁ : Finset E := S.filter fun x => ∀ q ∈ G, (R + 1) * D < dist x q
  let T : Finset E := (G ×ˢ (Finset.univ : Finset Bool)).image fun z => p z.1 z.2
  have hTmem : ∀ x ∈ T, ∃ q ∈ G, ∃ i, p q i = x := by
    intro x hx
    obtain ⟨z, hz, h2⟩ := Finset.mem_image.1 hx
    exact ⟨z.1, (Finset.mem_product.1 hz).1, z.2, h2⟩
  have hTcard : T.card = G.card * 2 := by
    have h2 : Set.InjOn (fun z : E × Bool => p z.1 z.2)
        (G ×ˢ (Finset.univ : Finset Bool) : Finset (E × Bool)) := by
      intro z hz w hw hzw
      by_contra hne
      have h3 := h1 z.1 (Finset.mem_product.1 (Finset.mem_coe.1 hz)).1 z.2 w.1
        (Finset.mem_product.1 (Finset.mem_coe.1 hw)).1 w.2 hne
      have h4 : p z.1 z.2 = p w.1 w.2 := hzw
      rw [h4, dist_self] at h3
      linarith
    have h3 : T.card = (G ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_of_injOn h2
    rw [h3, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  -- at most one old point is near each place
  have hS₁S : S₁ ⊆ S := Finset.filter_subset _ _
  have h6 : (S \ S₁).card ≤ G.card := by
    have h7 : ∀ x ∈ S \ S₁, ∃ q ∈ G, dist x q ≤ (R + 1) * D := by
      intro x hx
      obtain ⟨h8, h9⟩ := Finset.mem_sdiff.1 hx
      by_contra! h10
      exact h9 (Finset.mem_filter.2 ⟨h8, h10⟩)
    choose! f hf hfd using h7
    refine Finset.card_le_card_of_injOn f hf ?_
    intro x hx y hy hxy
    by_contra hne
    have hx' := Finset.mem_coe.1 hx
    have hy' := Finset.mem_coe.1 hy
    have h8 := hS x (Finset.mem_sdiff.1 hx').1 y (Finset.mem_sdiff.1 hy').1 hne
    have h9 := hfd x hx'
    have h10 := hfd y hy'
    rw [← hxy] at h10
    have h11 := dist_triangle_right x y (f x)
    have h12 : (2 * R + 2) * D < L * D := mul_lt_mul_of_pos_right hL hD
    linarith
  -- the other old points are far from the new ones
  have h13 : ∀ x ∈ S₁, ∀ q ∈ G, ∀ i, D < dist x (p q i) := by
    intro x hx q hq i
    have h14 := (Finset.mem_filter.1 hx).2 q hq
    have h15 := dist_triangle x (p q i) q
    have h16 := hp q hq i
    linarith
  have hdisj : Disjoint S₁ T := by
    refine Finset.disjoint_left.2 fun x hx hxT => ?_
    obtain ⟨q, hq, i, h2⟩ := hTmem x hxT
    have h3 := h13 x hx q hq i
    rw [h2, dist_self] at h3
    linarith
  have hsep : Sep (S₁ ∪ T) D := by
    intro x hx y hy hne
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact (le_mul_of_one_le_left hD.le (by linarith)).trans (hS x (hS₁S hx) y (hS₁S hy) hne)
    · obtain ⟨q, hq, i, h2⟩ := hTmem y hy
      rw [← h2]
      exact (h13 x hx q hq i).le
    · obtain ⟨q, hq, i, h2⟩ := hTmem x hx
      rw [← h2, dist_comm]
      exact (h13 y hy q hq i).le
    · obtain ⟨q, hq, i, h2⟩ := hTmem x hx
      obtain ⟨q', hq', i', h3⟩ := hTmem y hy
      rw [← h2, ← h3]
      refine h1 q hq i q' hq' i' fun e => hne ?_
      rw [← h2, ← h3, congrArg Prod.fst e, congrArg Prod.snd e]
  have hsub : S₁ ∪ T ⊆ X := by
    refine Finset.union_subset (hS₁S.trans hSX) fun x hx => ?_
    obtain ⟨q, hq, i, h2⟩ := hTmem x hx
    rw [← h2]
    exact hX q hq i
  have h17 := card_le_pack hsub hsep
  rw [Finset.card_union_of_disjoint hdisj, hTcard] at h17
  have h18 := Finset.card_sdiff_add_card_eq_card hS₁S
  omega

end Pack

/-- A sum that telescopes: the values of `f` are at most `N`. -/
theorem sum_range_le_add (f : ℕ → ℕ) (N : ℕ) (hf : ∀ k, f k ≤ N) (n b : ℕ) :
    ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range n, f (k + b) + b * N := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := Finset.sum_range_succ (fun k => f (k + b)) n
    have h2 := Finset.sum_range_succ' (fun k => f (k + b)) n
    have h3 : ∑ k ∈ Finset.range n, f (k + 1 + b) = ∑ k ∈ Finset.range n, f (k + (b + 1)) :=
      Finset.sum_congr rfl fun k _ => congrArg f (by omega)
    have h4 := hf (0 + b)
    have h5 : (b + 1) * N = b * N + N := by ring
    simp only at h1 h2
    rw [h3] at h2
    omega

section Places

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A ball of radius `K * D` has at most `C` points with mutual distances at least `D`, where `C`
does not depend on `D`. -/
theorem exists_card_le_of_sep (K : ℝ) :
    ∃ C : ℕ, ∀ D : ℝ, 0 < D → ∀ (q : E) (S : Finset E), (∀ x ∈ S, dist x q ≤ K * D) → Sep S D →
      S.card ≤ C := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : E) K).finite_cover_balls
    (e := 1 / 2) (by norm_num)
  refine ⟨ht.toFinset.card, fun D hD q S h1 h2 => ?_⟩
  have key : ∀ x ∈ S, ∃ c ∈ ht.toFinset, dist (D⁻¹ • (x - q)) c < 1 / 2 := by
    intro x hx
    have h3 : D⁻¹ • (x - q) ∈ closedBall (0 : E) K := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hD.le, ← dist_eq_norm]
      refine (inv_mul_le_iff₀ hD).2 ?_
      rw [mul_comm]
      exact h1 x hx
    obtain ⟨c, hc, h4⟩ := mem_iUnion₂.1 (hcov h3)
    exact ⟨c, ht.mem_toFinset.2 hc, mem_ball.1 h4⟩
  choose! c hc hd using key
  refine Finset.card_le_card_of_injOn c hc ?_
  intro x hx y hy hxy
  by_contra hne
  have hx' := Finset.mem_coe.1 hx
  have hy' := Finset.mem_coe.1 hy
  have h5 : dist (D⁻¹ • (x - q)) (D⁻¹ • (y - q)) < 1 := by
    have h6 := hd x hx'
    have h7 := hd y hy'
    rw [← hxy] at h7
    have h8 := dist_triangle_right (D⁻¹ • (x - q)) (D⁻¹ • (y - q)) (c x)
    linarith
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hD.le, dist_sub_right] at h5
  have h9 := (inv_mul_lt_iff₀ hD).1 h5
  rw [mul_one] at h9
  exact absurd (h2 x hx' y hy' hne) (not_le.2 h9)

/-- **Few places see two far points.** Let different places of `F` with the same scale `2 ^ j` have
distance at least `2 ^ j`. If each place `(j, q)` of `F` has two points of `X` within `R * 2 ^ j` of
`q` and with distance at least `2 ^ j` from each other, then `F` has at most `C * #X` places. -/
theorem exists_card_places_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℕ, ∀ (X : Finset E) (F : Finset (ℤ × E)),
      (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2) →
      (∀ x ∈ F, ∃ p ∈ X, ∃ p' ∈ X, dist p x.2 ≤ R * 2 ^ x.1 ∧ dist p' x.2 ≤ R * 2 ^ x.1 ∧
        (2 : ℝ) ^ x.1 ≤ dist p p') →
      F.card ≤ C * X.card := by
  classical
  obtain ⟨C, hC⟩ := exists_card_le_of_sep E (2 * R + 1)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (2 * R + 2) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨C * b, fun X F hF hsee => ?_⟩
  -- one scale
  have one : ∀ j : ℤ, (F.filter fun x => x.1 = j).card + C * pack X ((2 : ℝ) ^ (j + (b : ℤ))) ≤
      C * pack X ((2 : ℝ) ^ j) := by
    intro j
    have hD : (0 : ℝ) < 2 ^ j := by positivity
    let Q : Finset E := (F.filter fun x => x.1 = j).image Prod.snd
    have hQF : ∀ q ∈ Q, (j, q) ∈ F := by
      intro q hq
      obtain ⟨x, hx, h0⟩ := Finset.mem_image.1 hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      have h3 : x = (j, q) := Prod.ext h2 h0
      rw [← h3]
      exact h1
    have hcard : Q.card = (F.filter fun x => x.1 = j).card := by
      refine Finset.card_image_of_injOn ?_
      intro x hx y hy hxy
      exact Prod.ext ((Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm) hxy
    have hQs : Sep Q ((2 : ℝ) ^ j) := fun x hx y hy hne =>
      hF (j, x) (hQF x hx) (j, y) (hQF y hy) rfl fun e => hne (congrArg Prod.snd e)
    -- places far from each other, and all others near them
    obtain ⟨G, hGQ, hG, hGc⟩ := exists_pack Q ((2 * R + 1) * (2 : ℝ) ^ j)
    have hr : 0 < (2 * R + 1) * (2 : ℝ) ^ j := by positivity
    have hcov : ∀ x ∈ Q, ∃ q ∈ G, dist x q ≤ (2 * R + 1) * (2 : ℝ) ^ j := by
      by_contra! h
      obtain ⟨x, hx, h⟩ := h
      have hxG : x ∉ G := by
        intro hxG
        have h1 := h x hxG
        rw [dist_self] at h1
        linarith
      have h1 : Sep (insert x G) ((2 * R + 1) * (2 : ℝ) ^ j) := by
        intro y hy z hz hne
        rcases Finset.mem_insert.1 hy with hy | hy <;> rcases Finset.mem_insert.1 hz with hz | hz
        · exact absurd (hy.trans hz.symm) hne
        · rw [hy]
          exact (h z hz).le
        · rw [hz, dist_comm]
          exact (h y hy).le
        · exact hG y hy z hz hne
      have h2 := card_le_pack (Finset.insert_subset hx hGQ) h1
      rw [Finset.card_insert_of_notMem hxG] at h2
      omega
    have hQG : Q.card ≤ G.card * C := by
      calc Q.card
          ≤ (G.biUnion fun q => Q.filter fun x => dist x q ≤ (2 * R + 1) * (2 : ℝ) ^ j).card :=
            Finset.card_le_card fun x hx => by
              obtain ⟨q, hq, h1⟩ := hcov x hx
              exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hx, h1⟩⟩
        _ ≤ G.card * C := Finset.card_biUnion_le_card_mul _ _ _ fun q _ =>
            hC _ hD q _ (fun x hx => (Finset.mem_filter.1 hx).2) fun x hx y hy =>
              hQs x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
    -- the two points that each place sees
    have h2 : ∀ q ∈ G, ∃ p : Bool → E, (∀ i, p i ∈ X) ∧ (∀ i, dist (p i) q ≤ R * (2 : ℝ) ^ j) ∧
        (2 : ℝ) ^ j ≤ dist (p false) (p true) := by
      intro q hq
      obtain ⟨p, hp, p', hp', h3, h4, h5⟩ := hsee (j, q) (hQF q (hGQ hq))
      refine ⟨fun i => cond i p' p, fun i => ?_, fun i => ?_, h5⟩
      · cases i
        · exact hp
        · exact hp'
      · cases i
        · exact h3
        · exact h4
    choose! p hpX hpd hpp using h2
    have h3 := card_add_pack_le hD hR hb hG p hpX hpd hpp
    have h4 : (2 : ℝ) ^ b * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + (b : ℤ)) := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
    rw [h4] at h3
    rw [← hcard]
    calc Q.card + C * pack X ((2 : ℝ) ^ (j + (b : ℤ)))
        ≤ G.card * C + C * pack X ((2 : ℝ) ^ (j + (b : ℤ))) := Nat.add_le_add_right hQG _
      _ = C * (G.card + pack X ((2 : ℝ) ^ (j + (b : ℤ)))) := by ring
      _ ≤ C * pack X ((2 : ℝ) ^ j) := Nat.mul_le_mul_left C h3
  -- all scales lie between `-m` and `m`
  let m : ℕ := F.sup fun x => x.1.natAbs
  let f : ℕ → ℕ := fun k => C * pack X ((2 : ℝ) ^ (-(m : ℤ) + (k : ℤ)))
  have hf : ∀ k, f k ≤ C * X.card := fun k => Nat.mul_le_mul_left C (pack_le_card X _)
  have h1 : F.card ≤ ∑ k ∈ Finset.range (2 * m + 1),
      (F.filter fun x => x.1 = -(m : ℤ) + (k : ℤ)).card := by
    refine (Finset.card_le_card fun x hx => ?_).trans Finset.card_biUnion_le
    have h2 : x.1.natAbs ≤ m := Finset.le_sup (f := fun x : ℤ × E => x.1.natAbs) hx
    refine Finset.mem_biUnion.2 ⟨(x.1 + m).toNat, Finset.mem_range.2 (by omega),
      Finset.mem_filter.2 ⟨hx, by omega⟩⟩
  have h2 : ∑ k ∈ Finset.range (2 * m + 1), (F.filter fun x => x.1 = -(m : ℤ) + (k : ℤ)).card +
      ∑ k ∈ Finset.range (2 * m + 1), f (k + b) ≤ ∑ k ∈ Finset.range (2 * m + 1), f k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 := one (-(m : ℤ) + (k : ℤ))
    have h4 : -(m : ℤ) + (k : ℤ) + (b : ℤ) = -(m : ℤ) + ((k + b : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h4] at h3
    exact h3
  have h3 := sum_range_le_add f (C * X.card) hf (2 * m + 1) b
  have h4 : C * b * X.card = b * (C * X.card) := by ring
  rw [h4]
  omega

end Places

end LightRoadNetworks

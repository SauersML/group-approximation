/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Grid
public import ColdIsingPlusStart.Ising.GroupsOfWalls

/-!
# Groups around a cell

The boundary condition is flat, and the base is `ℤ^k` with `k ≥ 2`.  A group is *around* the cell
`u` if one of its walls is near `u` or changes the column over `u` (`GroupAround`).

* `flat_outside_of_escapes`, `flat_outside_of_connected`: if an interface is flat outside a base `Q`
  without holes, so is each of its walls.
* `card_groupsIn_le`: over a base in a box of side `L` an interface has at most `(L + 2) ^ k`
  groups.
* `exists_on_line`: a group around `u` has a cell near it on each half-line from `u` in the
  direction of a coordinate, at distance less than three halves of its excess.
* `exists_sum_around_le`: for large `μ` the sum of `exp (-(μ * excess))` over the groups around a
  cell is small.
* `exists_box`: all cells around which a group is lie in a box whose side is at most a constant
  times the excess of the group.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Groups

open scoped Classical
open Relation ColdIsing.Walls ColdIsing.Walls.Compose

variable {k : ℕ} {F G : Finset (Cell k → Col)}

/-! ## The excess of a wall is positive -/

theorem excess_nonneg {b : Cell k → Col} (hb : IsConfig 0 b) : 0 ≤ excess b := by
  have h := two_mul_size_le hb
  omega

theorem one_le_size_wall (hk : 2 ≤ k) {b : Cell k → Col} (hb : IsStandard b) : 1 ≤ size b :=
  le_trans ((Set.ncard_pos (finite_bad hb.config)).2 ((facts_of_two_le hk).nonempty hb.wall))
    (ncard_bad_le_size hb.config)

theorem one_le_excess (hk : 2 ≤ k) {b : Cell k → Col} (hb : IsStandard b) : 1 ≤ excess b := by
  have h₁ := two_mul_size_le hb.config
  have h₂ := one_le_size_wall hk hb
  omega

/-! ## The base -/

/-- Let `Q` be a finite set of cells such that from each cell outside `Q` a straight line leads to
infinity outside `Q`.  If the interface is flat outside `Q`, so is each of its walls. -/
theorem flat_outside_of_escapes (hk : 2 ≤ k) (hF : Separate F) {Q : Finset (Cell k)}
    (hQ : Contours.Escapes (0 : Cell k → ZMod 2) Q) (h : ∀ x, x ∉ Q → conf F x = flat 0) :
    ∀ b ∈ F, ∀ x, x ∉ Q → b x = flat 0 := by
  intro b hb x hx
  have P : Facts k := facts_of_two_le hk
  have hfin := (hF.1 b hb).config.finite
  have h₁ : b x - flat 0 = 0 := by
    refine Contours.zero_outside (p := fun y ↦ b y - flat 0) (S := hfin.toFinset) hQ
      (fun y hy ↦ ?_) (fun y i hy hy' _ ↦ ?_) hx
    · have h₂ : b y = flat 0 := by
        by_contra hne
        exact hy (hfin.mem_toFinset.2 hne)
      have h₃ : b y - flat 0 = 0 := by rw [h₂, sub_self]
      exact h₃
    · have h₂ : b y = b (y + dir i) := by
        by_contra hne
        have h₃ : Piece.face y i ∈ bad b := hne
        have h₄ : conf F y ≠ conf F (y + dir i) :=
          bad_subset_compose P hF.isFamily (Finset.mem_insert_of_mem hb) h₃
        exact h₄ ((h y hy).trans (h (y + dir i) hy').symm)
      have h₃ : b y - flat 0 = b (y + dir i) - flat 0 := by rw [h₂]
      exact h₃
  exact sub_eq_zero.1 h₁

/-- The same if the complement of `Q` is connected through common faces. -/
theorem flat_outside_of_connected (hk : 2 ≤ k) (hF : Separate F) {Q : Finset (Cell k)}
    (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → Relation.ReflTransGen
      (fun p q ↦ p ∉ Q ∧ q ∉ Q ∧ ∃ i, q = p + dir i ∨ p = q + dir i) x y)
    (h : ∀ x, x ∉ Q → conf F x = flat 0) :
    ∀ b ∈ F, ∀ x, x ∉ Q → b x = flat 0 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact (compose_eq_flat_iff (facts_of_two_le hk) hF.isFamily (Λ := (Q : Set (Cell k)))
    Q.finite_toSet hQ).1 h

/-! ## The number of groups -/

/-- The cells near a wall over a base in a box lie in a box that is larger by one on each side. -/
theorem near_in_box (hk : 2 ≤ k) {L : ℕ} {Q : Finset (Cell k)}
    (hQ : ∀ x ∈ Q, ∀ i, 1 ≤ x i ∧ x i ≤ (L : ℤ)) {b : Cell k → Col}
    (hb : ∀ x, x ∉ Q → b x = flat 0) {u : Cell k} (hu : u ∈ near (bad b)) (i : Fin k) :
    0 ≤ u i ∧ u i ≤ (L : ℤ) + 1 := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨v, ⟨p, hp, hvp⟩, hvu⟩ := hu
  have h₁ : ∃ x ∈ Q, v ∈ (Piece.cell x).verts := by
    cases p with
    | cell x =>
      have hp' : ¬ Regular (b x) := hp
      refine ⟨x, ?_, hvp⟩
      by_contra hx
      exact hp' ⟨0, hb x hx⟩
    | face x j =>
      have hp' : b x ≠ b (x + dir j) := hp
      have h₂ := P.mem_face.1 hvp
      by_cases hx : x ∈ Q
      · exact ⟨x, hx, h₂.1⟩
      · refine ⟨x + dir j, ?_, h₂.2⟩
        by_contra hx'
        exact hp' ((hb x hx).trans (hb _ hx').symm)
  obtain ⟨x, hx, hvx⟩ := h₁
  have h₂ := hQ x hx i
  have h₃ : x i ≤ v i ∧ v i ≤ x i + 1 := hvx i
  have h₄ : u i ≤ v i ∧ v i ≤ u i + 1 := hvu i
  omega

/-- **The number of groups of one interface** over a base in a box of side `L` is at most
`(L + 2) ^ k`, since different groups have no cell near them in common. -/
theorem card_groupsIn_le (hk : 2 ≤ k) (hF : Separate F) {L : ℕ} {Q : Finset (Cell k)}
    (hQ : ∀ x ∈ Q, ∀ i, 1 ≤ x i ∧ x i ≤ (L : ℤ)) (h : ∀ b ∈ F, ∀ x, x ∉ Q → b x = flat 0) :
    (groupsIn F).card ≤ (L + 2) ^ k := by
  have P : Facts k := facts_of_two_le hk
  have hr := one_le_root hk
  have h₁ : ∀ G : Finset (Cell k → Col), ∃ x : Cell k,
      G ∈ groupsIn F → ∃ b ∈ G, x ∈ near (bad b) := by
    intro G
    by_cases hG : G ∈ groupsIn F
    · have hG' := mem_groupsIn.1 hG
      obtain ⟨b, hb⟩ := hG'.nonempty
      obtain ⟨p, hp⟩ := P.nonempty (hF.1 b (hG'.subset hb)).wall
      obtain ⟨x, hx⟩ := exists_near P hp
      exact ⟨x, fun _ ↦ ⟨b, hb, hx⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hG⟩
  choose f hf using h₁
  have h₂ : (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).card =
      (L + 2) ^ k := by
    have h₃ : (Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).card = L + 2 := by
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_const, h₃, Finset.card_univ, Fintype.card_fin]
  rw [← h₂]
  refine Finset.card_le_card_of_injOn f (fun G hG ↦ ?_) fun G hG G' hG' e ↦ ?_
  · have hG₁ : G ∈ groupsIn F := Finset.mem_coe.1 hG
    obtain ⟨b, hb, hx⟩ := hf G hG₁
    have hbF := (mem_groupsIn.1 hG₁).subset hb
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦
      Finset.mem_Icc.2 (near_in_box hk hQ (h b hbF) hx i))
  · have hG₁ : G ∈ groupsIn F := Finset.mem_coe.1 hG
    have hG₂ : G' ∈ groupsIn F := Finset.mem_coe.1 hG'
    obtain ⟨b, hb, hx⟩ := hf G hG₁
    obtain ⟨b', hb', hx'⟩ := hf G' hG₂
    rw [← e] at hx'
    have hI := mem_groupsIn.1 hG₁
    have hI' := mem_groupsIn.1 hG₂
    have hn := (plaqs_ne_zero (hF.1 b (hI.subset hb)).config).2 hx
    have hn' := (plaqs_ne_zero (hF.1 b' (hI'.subset hb')).config).2 hx'
    by_contra hne
    have h₃ := hI.farApart hr hI' hne b hb b' hb' (f G) (f G) hn hn'
    have h₄ := hr _ (one_le_load hb hn)
    have h₅ := hr _ (one_le_load hb' hn')
    rw [dist_self] at h₃
    linarith

/-! ## Lines -/

/-- A sequence that is not constant changes at a first place. -/
theorem exists_first_change {α : Type*} {f : ℕ → α} {m : ℕ} (h : f 0 ≠ f m) :
    ∃ n, (∀ i, i ≤ n → f i = f 0) ∧ f n ≠ f (n + 1) := by
  have hex : ∃ n, f n ≠ f 0 := ⟨m, h.symm⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have h₁ : f n ≠ f 0 := by
    rw [hn]
    exact Nat.find_spec hex
  have h₂ : ∀ i, i < n → f i = f 0 := by
    intro i hi
    rw [hn] at hi
    exact not_not.1 (Nat.find_min hex hi)
  clear hn
  cases n with
  | zero => exact absurd rfl h₁
  | succ n =>
    exact ⟨n, fun i hi ↦ h₂ i (by omega), fun e ↦ h₁ (e.symm.trans (h₂ n (by omega)))⟩

/-- Far away on a line a configuration is flat. -/
theorem exists_flat_on_line {b : Cell k → Col} (hb : IsConfig 0 b) (u : Cell k) (i : Fin k)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ m : ℕ, b (u + (Pi.single i (s * (m : ℤ)) : Cell k)) = flat 0 := by
  obtain ⟨R, hR₀, hR⟩ := Contours.exists_bound hb.finite.toFinset
  have h₀ : 0 ≤ R + |u i| + 1 := by linarith [abs_nonneg (u i)]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = R + |u i| + 1 := ⟨_, Int.toNat_of_nonneg h₀⟩
  refine ⟨m, ?_⟩
  by_contra hne
  have hne' : u + (Pi.single i (s * (m : ℤ)) : Cell k) ∈
      {x | b x ≠ flat ((0 : Cell k → ℤ) x)} := hne
  have h₁ := hR _ (hb.finite.mem_toFinset.2 hne') i
  rw [Contours.add_single_same, hm] at h₁
  have h₂ := abs_le.1 h₁
  have h₃ := neg_abs_le (u i)
  have h₄ := le_abs_self (u i)
  rcases hs with e | e
  · rw [e] at h₂
    linarith [h₂.2]
  · rw [e] at h₂
    linarith [h₂.1]

/-- On a half-line from a cell whose column is changed by `b` there is a bad face of `b`.  Before
the first one the column stays the same. -/
theorem exists_face_on_line {b : Cell k → Col} (hb : IsConfig 0 b) {v : Cell k}
    (hv : b v ≠ flat 0) (i : Fin k) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (n : ℕ) (x : Cell k),
      (∀ j : ℕ, j ≤ n → b (v + (Pi.single i (s * (j : ℤ)) : Cell k)) = b v) ∧
        Piece.face x i ∈ bad b ∧ (v + (Pi.single i (s * (n : ℤ)) : Cell k) = x ∨
          v + (Pi.single i (s * (n : ℤ)) : Cell k) = x + dir i) := by
  obtain ⟨m, hm⟩ := exists_flat_on_line hb v i hs
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Col, ∀ n : ℕ,
      f n = b (v + (Pi.single i (s * (n : ℤ)) : Cell k)) := ⟨_, fun _ ↦ rfl⟩
  have hf₀ : f 0 = b v := by
    rw [hf, Nat.cast_zero, mul_zero, Pi.single_zero, add_zero]
  obtain ⟨n, hn, hn'⟩ := exists_first_change (f := f) (m := m) (by
    rw [hf₀, hf, hm]
    exact hv)
  have hsame : ∀ j : ℕ, j ≤ n → b (v + (Pi.single i (s * (j : ℤ)) : Cell k)) = b v :=
    fun j hj ↦ (hf j).symm.trans ((hn j hj).trans hf₀)
  rw [hf n, hf (n + 1)] at hn'
  have hstep : ∀ t : ℤ, v + (Pi.single i t : Cell k) + dir i =
      v + (Pi.single i (t + 1) : Cell k) := fun t ↦ Contours.add_single_add v i t
  rcases hs with e | e
  · have e₁ : s * ((n + 1 : ℕ) : ℤ) = s * (n : ℤ) + 1 := by
      rw [e, Nat.cast_add, Nat.cast_one]
      ring
    rw [e₁, ← hstep (s * (n : ℤ))] at hn'
    exact ⟨n, v + (Pi.single i (s * (n : ℤ)) : Cell k), hsame, hn', Or.inl rfl⟩
  · have e₁ : s * (n : ℤ) = s * ((n + 1 : ℕ) : ℤ) + 1 := by
      rw [e, Nat.cast_add, Nat.cast_one]
      ring
    have e₂ : v + (Pi.single i (s * (n : ℤ)) : Cell k) =
        v + (Pi.single i (s * ((n + 1 : ℕ) : ℤ)) : Cell k) + dir i := by
      rw [hstep, ← e₁]
    rw [e₂] at hn'
    exact ⟨n, v + (Pi.single i (s * ((n + 1 : ℕ) : ℤ)) : Cell k), hsame, hn'.symm, Or.inr e₂⟩

/-- **A wall around `u` meets each half-line from `u`**, at a distance less than its size.  For on
the way there the column is changed at each cell, so from each of these cells a line in another
direction leads to a bad face, and these faces are different. -/
theorem exists_near_on_line (hk : 2 ≤ k) {b : Cell k → Col} (hb : IsStandard b) {u : Cell k}
    (hu : Around b u) (i : Fin k) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ n : ℕ, n + 1 ≤ size b ∧ u + (Pi.single i (s * (n : ℤ)) : Cell k) ∈ near (bad b) := by
  have P : Facts k := facts_of_two_le hk
  by_cases h₀ : u ∈ near (bad b)
  · refine ⟨0, one_le_size_wall hk hb, ?_⟩
    rw [Nat.cast_zero, mul_zero, Pi.single_zero, add_zero]
    exact h₀
  have hu' : b u ≠ flat 0 := hu.resolve_left h₀
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨i', hi'⟩ := exists_ne i
  obtain ⟨n, x, hn, hx, hx'⟩ := exists_face_on_line hb.config hu' i hs
  have hnear : u + (Pi.single i (s * (n : ℤ)) : Cell k) ∈ near (bad b) := by
    have h := P.near_face hx
    rcases hx' with e | e
    · rw [e]
      exact h.1
    · rw [e]
      exact h.2
  refine ⟨n, ?_, hnear⟩
  have h₁ : ∀ j : ℕ, ∃ p : Piece k, j ≤ n → p ∈ bad b ∧ base p i = u i + s * (j : ℤ) := by
    intro j
    by_cases hj : j ≤ n
    · have hj' : b (u + (Pi.single i (s * (j : ℤ)) : Cell k)) ≠ flat 0 := by
        rw [hn j hj]
        exact hu'
      obtain ⟨t, y, -, hy, hy'⟩ := exists_face_on_line hb.config hj' i' (s := 1) (Or.inl rfl)
      refine ⟨Piece.face y i', fun _ ↦ ⟨hy, ?_⟩⟩
      have h₂ : (u + (Pi.single i (s * (j : ℤ)) : Cell k) +
          (Pi.single i' (1 * (t : ℤ)) : Cell k)) i = u i + s * (j : ℤ) := by
        rw [Contours.add_single_ne _ hi'.symm, Contours.add_single_same]
      rcases hy' with e | e
      · rw [e] at h₂
        exact h₂
      · rw [e, add_dir_of_ne y hi'.symm] at h₂
        exact h₂
    · exact ⟨Piece.cell 0, fun h ↦ absurd h hj⟩
  choose p hp using h₁
  have h₂ : Set.InjOn p ↑(Finset.range (n + 1)) := by
    intro j hj j' hj' e
    have h₃ := (hp j (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj)))).2
    have h₄ := (hp j' (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj')))).2
    rw [e] at h₃
    rcases hs with e' | e'
    · rw [e'] at h₃ h₄
      omega
    · rw [e'] at h₃ h₄
      omega
  have h₃ : (Finset.range (n + 1)).card ≤ (bad b).ncard := by
    rw [← Finset.card_image_of_injOn h₂, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun q hq ↦ ?_) (finite_bad hb.config)
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    rw [← e]
    exact (hp j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
  rw [Finset.card_range] at h₃
  exact h₃.trans (ncard_bad_le_size hb.config)

/-- **A group around `u` meets each half-line from `u`**, at a distance less than three halves of
its excess. -/
theorem exists_on_line (hk : 2 ≤ k) (hG : ∀ b ∈ G, IsStandard b) {u : Cell k}
    (hu : GroupAround G u) (i : Fin k) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ n : ℕ, 2 * ((n : ℤ) + 1) ≤ 3 * ∑ b ∈ G, excess b ∧
      load plaqs G (u + (Pi.single i (s * (n : ℤ)) : Cell k)) ≠ 0 := by
  obtain ⟨b, hb, hbu⟩ := hu
  obtain ⟨n, hn, hn'⟩ := exists_near_on_line hk (hG b hb) hbu i hs
  refine ⟨n, ?_, Nat.one_le_iff_ne_zero.1
    (one_le_load hb ((plaqs_ne_zero (hG b hb).config).2 hn'))⟩
  have h₁ := two_mul_size_le (hG b hb).config
  have h₂ : excess b ≤ ∑ c ∈ G, excess c :=
    Finset.single_le_sum (f := excess) (fun c hc ↦ excess_nonneg (hG c hc).config) hb
  omega

/-- **The total weight of the groups around a cell.**  For large `μ` the sum of
`exp (-(μ * excess))` over the groups of connected standard walls around `u` is at most
`exp (-(μ - c))`. -/
theorem exists_sum_around_le (hk : 2 ≤ k) : ∃ c : ℝ, ∀ μ : ℝ, c ≤ μ → ∀ (u : Cell k)
    (𝒢 : Finset (Finset (Cell k → Col))),
      (∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
        GroupAround G u) →
      ∑ G ∈ 𝒢, Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤ Real.exp (-(μ - c)) := by
  obtain ⟨c₁, hc₁⟩ := exists_sum_groups_le hk
  refine ⟨c₁ + 3, fun μ hμ u 𝒢 h𝒢 ↦ ?_⟩
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- the number of the cell at which the group meets the line, counted from one
  have h₁ : ∀ G : Finset (Cell k → Col), ∃ m : ℕ, G ∈ 𝒢 → 1 ≤ m ∧
      (m : ℤ) ≤ 3 * ∑ b ∈ G, excess b ∧
        load plaqs G (u + (Pi.single i (1 * ((m - 1 : ℕ) : ℤ)) : Cell k)) ≠ 0 := by
    intro G
    by_cases hG : G ∈ 𝒢
    · obtain ⟨n, hn, hn'⟩ := exists_on_line hk (fun b hb ↦ ((h𝒢 G hG).2.1 b hb).1)
        (h𝒢 G hG).2.2 i (s := 1) (Or.inl rfl)
      refine ⟨n + 1, fun _ ↦ ⟨by omega, by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel]
      exact hn'
    · exact ⟨0, fun h ↦ absurd h hG⟩
  choose idx hidx using h₁
  -- the groups that meet the line at one cell
  have h₂ : ∀ m ∈ 𝒢.image idx, ∑ G ∈ 𝒢.filter (fun G ↦ idx G = m),
      Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤
        Real.exp (-(μ - (c₁ + 3))) * Real.exp (-(m : ℝ)) := by
    intro m _
    have h₃ : ∑ G ∈ 𝒢.filter (fun G ↦ idx G = m),
        Real.exp (-((μ - 3) * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤ Real.exp (-(μ - 3 - c₁)) := by
      refine hc₁ (μ - 3) (by linarith)
        (u + (Pi.single i (1 * ((m - 1 : ℕ) : ℤ)) : Cell k)) _ fun G hG ↦ ?_
      obtain ⟨hG, e⟩ := Finset.mem_filter.1 hG
      obtain ⟨hstd, hb, -⟩ := h𝒢 G hG
      obtain ⟨-, -, h₄⟩ := hidx G hG
      rw [e] at h₄
      have h₅ : ∑ b ∈ G, plaqs b (u + (Pi.single i (1 * ((m - 1 : ℕ) : ℤ)) : Cell k)) ≠ 0 := h₄
      obtain ⟨b, hbG, h₆⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₅
      exact ⟨hstd, hb, subset_fat hbG ((mem_support (hb b hbG).1.config).2
        ((plaqs_ne_zero (hb b hbG).1.config).1 h₆))⟩
    have h₄ : ∀ G ∈ 𝒢.filter (fun G ↦ idx G = m),
        Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤
          Real.exp (-(m : ℝ)) * Real.exp (-((μ - 3) * ((∑ b ∈ G, excess b : ℤ) : ℝ))) := by
      intro G hG
      obtain ⟨hG, e⟩ := Finset.mem_filter.1 hG
      have h₅ := (hidx G hG).2.1
      rw [e] at h₅
      have h₆ : (m : ℝ) ≤ 3 * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by exact_mod_cast h₅
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have e : -(μ - 3 - c₁) = -(μ - (c₁ + 3)) := by ring
    rw [e] at h₃
    refine (Finset.sum_le_sum h₄).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)
  have h₃ : ∀ m ∈ 𝒢.image idx, 1 ≤ m := by
    intro m hm
    obtain ⟨G, hG, e⟩ := Finset.mem_image.1 hm
    rw [← e]
    exact (hidx G hG).1
  calc ∑ G ∈ 𝒢, Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ)))
      = ∑ m ∈ 𝒢.image idx, ∑ G ∈ 𝒢.filter (fun G ↦ idx G = m),
          Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ hG ↦ Finset.mem_image_of_mem idx hG) _).symm
    _ ≤ ∑ m ∈ 𝒢.image idx, Real.exp (-(μ - (c₁ + 3))) * Real.exp (-(m : ℝ)) :=
        Finset.sum_le_sum h₂
    _ = Real.exp (-(μ - (c₁ + 3))) * ∑ m ∈ 𝒢.image idx, Real.exp (-(m : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(μ - (c₁ + 3))) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (sum_exp_neg_le _ h₃)

/-! ## The box of a group -/

/-- Where the configuration of a group is not flat of height `0`, the group is around the cell. -/
theorem groupAround_of_ne (hk : 2 ≤ k) (hG : Separate G) {x : Cell k} (h : conf G x ≠ flat 0) :
    GroupAround G x := by
  by_contra hcon
  refine h (compose_eq_ground (facts_of_two_le hk) hG.isFamily rfl fun b hb ↦ ?_)
  by_contra hne
  exact hcon ⟨b, hb, Or.inr hne⟩

/-- Two cells of a finite set that is connected through common vertices are not farther apart than
the number of its cells. -/
theorem gap_le_card {D : Finset (Cell k)}
    (hD : ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun a b ↦ b ∈ D ∧ gap a b ≤ 1) x y) {x y : Cell k}
    (hx : x ∈ D) (hy : y ∈ D) : gap x y ≤ D.card := by
  refine gap_le_iff.2 fun i ↦ ?_
  -- each number between `x i` and `y i` is a coordinate of a cell in `D`
  have h₁ : ∀ t : ℤ, (x i ≤ t ∧ t ≤ y i ∨ y i ≤ t ∧ t ≤ x i) → ∃ w ∈ D, w i = t := by
    have h := hD x hx y hy
    clear hy
    induction h with
    | refl =>
      intro t ht
      exact ⟨x, hx, by omega⟩
    | @tail a b _ hab ih =>
      intro t ht
      by_cases hb : t = b i
      · exact ⟨b, hab.1, hb.symm⟩
      · have h₂ := natAbs_le_gap a b i
        have h₃ := hab.2
        exact ih t (by omega)
  have h₂ : Finset.Icc (min (x i) (y i)) (max (x i) (y i)) ⊆ D.image fun w ↦ w i := by
    intro t ht
    have h₃ := Finset.mem_Icc.1 ht
    obtain ⟨w, hw, e⟩ := h₁ t (by omega)
    exact Finset.mem_image.2 ⟨w, hw, e⟩
  have h₃ := (Finset.card_le_card h₂).trans Finset.card_image_le
  rw [Int.card_Icc] at h₃
  omega

/-- A box that contains the cells near a group contains all cells around which the group is. -/
theorem gap_around_le (hk : 2 ≤ k) (hG : ∀ b ∈ G, IsStandard b) {N : ℕ}
    (hN : ∀ b ∈ G, ∀ b' ∈ G, ∀ p ∈ near (bad b), ∀ q ∈ near (bad b'), gap p q ≤ N) {x y : Cell k}
    (hx : GroupAround G x) (hy : GroupAround G y) : gap x y ≤ N := by
  refine gap_le_iff.2 fun i ↦ ?_
  have h₁ : ∀ z, GroupAround G z → (∃ b ∈ G, ∃ p ∈ near (bad b), z i ≤ p i) ∧
      ∃ b ∈ G, ∃ p ∈ near (bad b), p i ≤ z i := by
    rintro z ⟨b, hb, hz⟩
    obtain ⟨n, -, hn⟩ := exists_near_on_line hk (hG b hb) hz i (s := 1) (Or.inl rfl)
    obtain ⟨m, -, hm⟩ := exists_near_on_line hk (hG b hb) hz i (s := -1) (Or.inr rfl)
    refine ⟨⟨b, hb, _, hn, ?_⟩, b, hb, _, hm, ?_⟩
    · rw [Contours.add_single_same]
      omega
    · rw [Contours.add_single_same]
      omega
  obtain ⟨⟨b₁, hb₁, p₁, hp₁, h₂⟩, b₂, hb₂, p₂, hp₂, h₃⟩ := h₁ x hx
  obtain ⟨⟨b₃, hb₃, p₃, hp₃, h₄⟩, b₄, hb₄, p₄, hp₄, h₅⟩ := h₁ y hy
  have h₆ := gap_le_iff.1 (hN b₁ hb₁ b₄ hb₄ p₁ hp₁ p₄ hp₄) i
  have h₇ := gap_le_iff.1 (hN b₂ hb₂ b₃ hb₃ p₂ hp₂ p₃ hp₃) i
  omega

/-- **The box of a group.**  Any two cells around which a group of connected standard walls is have
a distance of at most a constant times the excess of the group. -/
theorem exists_box (hk : 2 ≤ k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ G : Finset (Cell k → Col),
    IsStd plaqs (root k) G → (∀ b ∈ G, IsStandard b ∧ IsInterface b) →
      ∀ x y, GroupAround G x → GroupAround G y →
        dist x y ≤ c * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  obtain ⟨c₀, hd⟩ := exists_countData hk
  refine ⟨5 ^ k * 3 ^ k * (3 / 2), by positivity, fun G hstd hG x y hx hy ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = fat plaqs (root k) support G := ⟨_, rfl⟩
  have hsymm : ∀ u v : Cell k, v ∈ cube u 1 → u ∈ cube v 1 := by
    intro u v h
    rw [mem_cube, gap_comm]
    exact mem_cube.1 h
  have h₀ : LinkedSets.Linked (fun u ↦ cube u 1) D := by
    rw [hD]
    exact linked_fat (fun b hb ↦ hd.mem_S b (hG b hb)) (fun b hb ↦ hd.connected b (hG b hb)) hstd
  have h₁ : ∀ a ∈ D, ∀ b ∈ D, ReflTransGen (fun p q ↦ q ∈ D ∧ gap p q ≤ 1) a b := by
    intro a ha b hb
    have h := (LinkedSets.linked_iff hsymm D).1 h₀ a ha b hb
    exact gen_mono h fun _ _ h' ↦ ⟨h'.1, mem_cube.1 h'.2⟩
  have hsub : ∀ b ∈ G, ∀ p ∈ near (bad b), p ∈ D := by
    intro b hb p hp
    rw [hD]
    exact subset_fat hb ((mem_support (hG b hb).1.config).2 hp)
  have h₂ : gap x y ≤ D.card := gap_around_le hk (fun b hb ↦ (hG b hb).1)
    (fun b hb b' hb' p hp q hq ↦ gap_le_card h₁ (hsub b hb p hp) (hsub b' hb' q hq)) hx hy
  have h₃ : (D.card : ℝ) ≤ 5 ^ k * 3 ^ k * ((∑ b ∈ G, size b : ℕ) : ℝ) := by
    rw [hD]
    exact card_fat_le (size := size) (by positivity) hd.one_le_r hd.pow_r_le
      (fun b hb ↦ hd.mem_S b (hG b hb)) fun b hb ↦ hd.sum_le b (hG b hb)
  have h₄ := two_mul_sum_size_le fun b hb ↦ (hG b hb).1.config
  have h₅ : (2 : ℝ) * ((∑ b ∈ G, size b : ℕ) : ℝ) ≤ 3 * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
    exact_mod_cast h₄
  have h₆ : (gap x y : ℝ) ≤ D.card := Nat.cast_le.2 h₂
  have h₇ : (0 : ℝ) ≤ 5 ^ k * 3 ^ k := by positivity
  have h₈ := mul_le_mul_of_nonneg_left h₅ h₇
  rw [dist_eq_gap]
  linarith

end ColdIsing.Groups

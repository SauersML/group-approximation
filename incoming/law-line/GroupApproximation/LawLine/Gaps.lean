import Mathlib

/-!
# One element that moves many intervals away at once

Let `J` be a group of increasing bijections of the line, and let `(p i, q i)` be finitely many open
intervals whose ends are fixed by `J` and which contain no common fixed point of `J`.  Let
`[u i, v i]` be a compact interval in `(p i, q i)`.  Then **one** element of `J` moves all the
`[u i, v i]` off themselves (`exists_moves_all`).

For one interval this is clear, because the supremum of an orbit is a common fixed point
(`exists_gt_of_no_fixed`).  For many intervals we count, by induction on their number.  Suppose that
the statement holds for the intervals in `F`, and let `k` be one more.

* There are `h 0, ..., h (M - 1)` in `J` such that, for each `i` in `F`, the images of `[u i, v i]`
  under them are pairwise disjoint (`exists_seq`).
* Some `g` in `J` moves the hull of all images of `[u k, v k]` to the right of itself.  So
  `(h a)⁻¹ * g * h b` moves `[u k, v k]` off itself, for all `a` and `b`.
* Two families of `M` disjoint intervals meet in at most `2 M` pairs, because the left end of one of
  the two intervals lies in the other one.  So for `M > 2 |F|` there is a pair `a, b` such that
  `(h a)⁻¹ * g * h b` moves the other intervals off themselves too (`exists_pair`).
-/

namespace LawLine

variable {ι : Type*}

/-! ## One interval -/

/-- If `J` has no common fixed point in `(p, q)`, some element moves `u` beyond `v`. -/
theorem exists_gt_of_no_fixed {J : Subgroup (ℝ ≃o ℝ)} {p q u v : ℝ} (hpu : p < u) (hvq : v < q)
    (hfree : ∀ x, p < x → x < q → ∃ g ∈ J, g x ≠ x) : ∃ g ∈ J, v < g u := by
  refine Classical.byContradiction fun hno ↦ ?_
  have hle : ∀ g ∈ J, g u ≤ v := fun g hg ↦ not_lt.1 fun hlt ↦ hno ⟨g, hg, hlt⟩
  let A : Set ℝ := {x | ∃ g ∈ J, g u = x}
  have hne : A.Nonempty := ⟨u, 1, J.one_mem, rfl⟩
  have hub : ∀ x ∈ A, x ≤ v := by
    rintro _ ⟨g, hg, rfl⟩
    exact hle g hg
  have hmem : ∀ g ∈ J, g u ≤ sSup A := fun g hg ↦ le_csSup ⟨v, hub⟩ ⟨g, hg, rfl⟩
  have hu : u ≤ sSup A := hmem 1 J.one_mem
  have key : ∀ g ∈ J, sSup A ≤ g (sSup A) := by
    intro g hg
    refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    have h := g.monotone (hmem (g⁻¹ * f) (J.mul_mem (J.inv_mem hg) hf))
    have e : g ((g⁻¹ * f) u) = f u := RelIso.apply_inv_self g (f u)
    rwa [e] at h
  obtain ⟨g, hg, hgx⟩ := hfree (sSup A) (hpu.trans_le hu) ((csSup_le hne hub).trans_lt hvq)
  refine hgx (le_antisymm ?_ (key g hg))
  have h := g.monotone (key g⁻¹ (J.inv_mem hg))
  rwa [RelIso.apply_inv_self] at h

/-! ## Two families of disjoint intervals -/

/-- The map `g` moves the interval `[u, v]` off itself. -/
def Moves (g : ℝ ≃o ℝ) (u v : ℝ) : Prop := g v < u ∨ v < g u

/-- The images of the interval `[u, v]` under `g` and `h` are disjoint. -/
def Apart (g h : ℝ ≃o ℝ) (u v : ℝ) : Prop := g v < h u ∨ h v < g u

theorem Apart.symm {g h : ℝ ≃o ℝ} {u v : ℝ} (H : Apart g h u v) : Apart h g u v := Or.symm H

theorem Apart.moves {g h : ℝ ≃o ℝ} {u v : ℝ} (H : Apart g h u v) : Moves (h⁻¹ * g) u v := by
  rcases H with H | H
  · have h1 := (h⁻¹).strictMono H
    rw [RelIso.inv_apply_self] at h1
    exact Or.inl h1
  · have h1 := (h⁻¹).strictMono H
    rw [RelIso.inv_apply_self] at h1
    exact Or.inr h1

/-- Take more than `2 |F|` maps that move each interval in `F` to disjoint places, and one more map
`g`.  Then there is a pair `h a, h b` such that `g * h b` and `h a` move each interval in `F` to
disjoint places. -/
theorem exists_pair {F : Finset ι} {h : ℕ → ℝ ≃o ℝ} {u v : ι → ℝ} (g : ℝ ≃o ℝ) {M : ℕ}
    (hM : F.card * 2 < M)
    (hh : ∀ i ∈ F, ∀ a < M, ∀ b < M, a ≠ b → Apart (h a) (h b) (u i) (v i)) :
    ∃ a < M, ∃ b < M, ∀ i ∈ F, Apart (g * h b) (h a) (u i) (v i) := by
  refine Classical.byContradiction fun hno ↦ ?_
  -- a bad pair remembers the interval, which left end lies in the other image, and its index
  have key : ∀ x : Fin M × Fin M, ∃ z : (F × Bool) × Fin M,
      (z.1.2 = true ∧ z.2 = x.1 ∧ g (h x.2 (u z.1.1)) ≤ h x.1 (u z.1.1) ∧
        h x.1 (u z.1.1) ≤ g (h x.2 (v z.1.1))) ∨
      (z.1.2 = false ∧ z.2 = x.2 ∧ h x.1 (u z.1.1) ≤ g (h x.2 (u z.1.1)) ∧
        g (h x.2 (u z.1.1)) ≤ h x.1 (v z.1.1)) := by
    intro x
    have hx : ∃ i ∈ F, ¬ Apart (g * h x.2) (h x.1) (u i) (v i) :=
      Classical.byContradiction fun hc ↦ hno ⟨x.1, x.1.2, x.2, x.2.2, fun i hi ↦
        Classical.byContradiction fun hn ↦ hc ⟨i, hi, hn⟩⟩
    obtain ⟨i, hi, hn⟩ := hx
    have h1 : h x.1 (u i) ≤ g (h x.2 (v i)) := not_lt.1 fun hlt ↦ hn (Or.inl hlt)
    have h2 : g (h x.2 (u i)) ≤ h x.1 (v i) := not_lt.1 fun hlt ↦ hn (Or.inr hlt)
    rcases le_total (g (h x.2 (u i))) (h x.1 (u i)) with h3 | h3
    · exact ⟨((⟨i, hi⟩, true), x.1), Or.inl ⟨rfl, rfl, h3, h1⟩⟩
    · exact ⟨((⟨i, hi⟩, false), x.2), Or.inr ⟨rfl, rfl, h3, h2⟩⟩
  choose f hf using key
  have hcard : Fintype.card ((F × Bool) × Fin M) < Fintype.card (Fin M × Fin M) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_bool, Fintype.card_fin]
    exact mul_lt_mul_of_pos_right hM (by omega)
  -- so two bad pairs remember the same, but then they are equal
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx := hf x
  have hy := hf y
  rw [← hxy] at hy
  refine hne ?_
  rcases hx with ⟨hs, hz, h1, h2⟩ | ⟨hs, hz, h1, h2⟩ <;>
    rcases hy with ⟨ht, hw, h3, h4⟩ | ⟨ht, hw, h3, h4⟩
  · have e : x.1 = y.1 := hz.symm.trans hw
    rw [← e] at h3 h4
    refine Prod.ext e (Classical.byContradiction fun hn ↦ ?_)
    rcases hh _ (f x).1.1.2 x.2 x.2.2 y.2 y.2.2 (fun hc ↦ hn (Fin.ext hc)) with h5 | h5
    · exact absurd ((g.strictMono h5).trans_le h3) (not_lt.2 h2)
    · exact absurd ((g.strictMono h5).trans_le h1) (not_lt.2 h4)
  · exact absurd (hs.symm.trans ht) (by decide)
  · exact absurd (hs.symm.trans ht) (by decide)
  · have e : x.2 = y.2 := hz.symm.trans hw
    rw [← e] at h3 h4
    refine Prod.ext (Classical.byContradiction fun hn ↦ ?_) e
    rcases hh _ (f x).1.1.2 x.1 x.1.2 y.1 y.1.2 (fun hc ↦ hn (Fin.ext hc)) with h5 | h5
    · exact absurd (h5.trans_le h3) (not_lt.2 h2)
    · exact absurd (h5.trans_le h1) (not_lt.2 h4)

/-! ## Many intervals -/

/-- The open intervals `(p i, q i)`, for `i` in `F`, have ends that are fixed by `J` and contain no
common fixed point of `J`. -/
structure Gaps (J : Subgroup (ℝ ≃o ℝ)) (p q : ι → ℝ) (F : Finset ι) : Prop where
  left : ∀ i ∈ F, ∀ g ∈ J, g (p i) = p i
  right : ∀ i ∈ F, ∀ g ∈ J, g (q i) = q i
  free : ∀ i ∈ F, ∀ x, p i < x → x < q i → ∃ g ∈ J, g x ≠ x

theorem Gaps.mono {J : Subgroup (ℝ ≃o ℝ)} {p q : ι → ℝ} {E F : Finset ι} (H : Gaps J p q E)
    (hFE : F ⊆ E) : Gaps J p q F :=
  ⟨fun i hi ↦ H.left i (hFE hi), fun i hi ↦ H.right i (hFE hi), fun i hi ↦ H.free i (hFE hi)⟩

/-- If one element can always move all intervals in `F` off themselves, there are arbitrarily many
elements that move each of them to pairwise disjoint places.  The images of the intervals in a
larger set `E` stay in compact parts `[lo i, hi i]` of the gaps. -/
theorem exists_seq {J : Subgroup (ℝ ≃o ℝ)} {p q : ι → ℝ} {E F : Finset ι} (H : Gaps J p q E)
    (hFE : F ⊆ E)
    (hone : ∀ u v : ι → ℝ, (∀ i ∈ F, p i < u i ∧ u i ≤ v i ∧ v i < q i) →
      ∃ j ∈ J, ∀ i ∈ F, Moves j (u i) (v i))
    {u v : ι → ℝ} (huv : ∀ i ∈ E, p i < u i ∧ u i ≤ v i ∧ v i < q i) (M : ℕ) :
    ∃ (h : ℕ → ℝ ≃o ℝ) (lo hi : ι → ℝ), (∀ a < M, h a ∈ J) ∧
      (∀ i ∈ E, p i < lo i ∧ lo i ≤ u i ∧ v i ≤ hi i ∧ hi i < q i) ∧
      (∀ i ∈ E, ∀ a < M, lo i ≤ h a (u i) ∧ h a (v i) ≤ hi i) ∧
      ∀ i ∈ F, ∀ a < M, ∀ b < M, a ≠ b → Apart (h a) (h b) (u i) (v i) := by
  induction M with
  | zero =>
    exact ⟨fun _ ↦ 1, u, v, fun a ha ↦ absurd ha (Nat.not_lt_zero a),
      fun i hi ↦ ⟨(huv i hi).1, le_rfl, le_rfl, (huv i hi).2.2⟩,
      fun i _ a ha ↦ absurd ha (Nat.not_lt_zero a), fun i _ a ha ↦ absurd ha (Nat.not_lt_zero a)⟩
  | succ M ih =>
    obtain ⟨h, lo, hi, hJ, hB, hin, hap⟩ := ih
    obtain ⟨j, hj, hmove⟩ := hone lo hi fun i hiF ↦
      ⟨(hB i (hFE hiF)).1, ((hB i (hFE hiF)).2.1.trans (huv i (hFE hiF)).2.1).trans
        (hB i (hFE hiF)).2.2.1, (hB i (hFE hiF)).2.2.2⟩
    let h' : ℕ → ℝ ≃o ℝ := fun a ↦ if a = M then j else h a
    have hnew : ∀ a, a = M → h' a = j := fun a ha ↦ if_pos ha
    have hold : ∀ a, a < M → h' a = h a := fun a ha ↦ if_neg ha.ne
    have hcases : ∀ a, a < M + 1 → a < M ∨ a = M := fun a ha ↦ by omega
    -- the new image is disjoint from the old ones
    have hj' : ∀ i ∈ F, ∀ a < M, Apart j (h a) (u i) (v i) := by
      intro i hiF a ha
      have hiE := hFE hiF
      rcases hmove i hiF with h1 | h1
      · exact Or.inl (((j.monotone (hB i hiE).2.2.1).trans_lt h1).trans_le (hin i hiE a ha).1)
      · exact Or.inr (((hin i hiE a ha).2.trans_lt h1).trans_le (j.monotone (hB i hiE).2.1))
    refine ⟨h', fun i ↦ min (lo i) (j (u i)), fun i ↦ max (hi i) (j (v i)), ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases hcases a ha with ha | ha
      · rw [hold a ha]
        exact hJ a ha
      · rw [hnew a ha]
        exact hj
    · intro i hiE
      have h1 := j.strictMono (huv i hiE).1
      have h2 := j.strictMono (huv i hiE).2.2
      rw [H.left i hiE j hj] at h1
      rw [H.right i hiE j hj] at h2
      exact ⟨lt_min (hB i hiE).1 h1, (min_le_left _ _).trans (hB i hiE).2.1,
        (hB i hiE).2.2.1.trans (le_max_left _ _), max_lt (hB i hiE).2.2.2 h2⟩
    · intro i hiE a ha
      rcases hcases a ha with ha | ha
      · rw [hold a ha]
        exact ⟨(min_le_left _ _).trans (hin i hiE a ha).1,
          (hin i hiE a ha).2.trans (le_max_left _ _)⟩
      · rw [hnew a ha]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · intro i hiF a ha b hb hab
      rcases hcases a ha with ha | ha <;> rcases hcases b hb with hb | hb
      · rw [hold a ha, hold b hb]
        exact hap i hiF a ha b hb hab
      · rw [hold a ha, hnew b hb]
        exact (hj' i hiF a ha).symm
      · rw [hnew a ha, hold b hb]
        exact hj' i hiF b hb
      · exact absurd (ha.trans hb.symm) hab

/-- **One element for many gaps.**  Let `J` fix the ends of finitely many open intervals, without a
common fixed point inside.  Then one element of `J` moves given compact intervals inside them off
themselves, all at once. -/
theorem exists_moves_all {J : Subgroup (ℝ ≃o ℝ)} {p q : ι → ℝ} (F : Finset ι) :
    Gaps J p q F → ∀ u v : ι → ℝ, (∀ i ∈ F, p i < u i ∧ u i ≤ v i ∧ v i < q i) →
      ∃ j ∈ J, ∀ i ∈ F, Moves j (u i) (v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun _ _ _ _ ↦ ⟨1, J.one_mem, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert k F _ ih =>
    intro H u v huv
    have hFE : F ⊆ insert k F := Finset.subset_insert k F
    have hkE : k ∈ insert k F := Finset.mem_insert_self k F
    obtain ⟨h, lo, hi, hJ, hB, hin, hap⟩ :=
      exists_seq H hFE (ih (H.mono hFE)) huv (F.card * 2 + 1)
    obtain ⟨g, hg, hgt⟩ := exists_gt_of_no_fixed (hB k hkE).1 (hB k hkE).2.2.2 (H.free k hkE)
    obtain ⟨a, ha, b, hb, hpair⟩ :=
      exists_pair (M := F.card * 2 + 1) g (by omega) hap
    refine ⟨(h a)⁻¹ * (g * h b), J.mul_mem (J.inv_mem (hJ a ha)) (J.mul_mem hg (hJ b hb)), ?_⟩
    intro i hiE
    refine Apart.moves ?_
    rcases Finset.mem_insert.1 hiE with hik | hiF
    · rw [hik]
      exact Or.inr (((hin k hkE a ha).2.trans_lt hgt).trans_le (g.monotone (hin k hkE b hb).1))
    · exact hpair i hiF

end LawLine

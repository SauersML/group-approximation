import GroupApproximation.Aspherical.CubeSimplex

/-!
# The homotopy addition theorem

Let `W` be a singular simplex of dimension `n + 1` that takes all points on at most `n` vertices to
the base point.  Its `n + 2` faces give elements of the homotopy group in degree `n`, and for
`n ≥ 2` their alternating sum is zero (`homotopy_addition`).

The case where all faces but the last three are constant is `loop_add` in `CubeSimplex`.  The
general case follows by filling horns, and this part is purely combinatorial (`alt_eq_zero`): one
writes down a table of simplices of dimension `n`, the common faces of the faces of a simplex of
dimension `n + 2`; every entry occurs in two rows with opposite signs, so if the alternating sums of
all rows but one vanish, the last one vanishes too.
-/

namespace GroupApproximation.ZeroHomology

/-! ## Tables -/

section Tables

variable {S A : Type*} [AddCommGroup A]

/-- The row `j` of a table with entries `T p q`, `p < q`: first the `T p j`, then the `T j q`. -/
def row (T : ℕ → ℕ → S) (j p : ℕ) : S := if p < j then T p j else T j (p + 1)

/-- The alternating sum of the first `N` values. -/
def alt (r : S → A) (N : ℕ) (x : ℕ → S) : A := ∑ p ∈ Finset.range N, (-1 : ℤ) ^ p • r (x p)

theorem alt_succ (r : S → A) (N : ℕ) (x : ℕ → S) :
    alt r (N + 1) x = alt r N x + (-1 : ℤ) ^ N • r (x N) := Finset.sum_range_succ _ _

/-- In the alternating sum of all rows every entry occurs twice, with opposite signs. -/
theorem sum_alt_row (r : S → A) (T : ℕ → ℕ → S) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • alt r N (row T j) = 0 := by
  induction N with
  | zero => simp [alt]
  | succ N ih =>
    have h1 : ∀ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j • alt r (N + 1) (row T j) =
        (-1 : ℤ) ^ j • alt r N (row T j) + (-1 : ℤ) ^ (N + j) • r (T j (N + 1)) := by
      intro j hj
      have h2 := Finset.mem_range.1 hj
      have h3 : row T j N = T j (N + 1) := if_neg (by omega)
      rw [alt_succ, h3, smul_add, smul_smul, ← pow_add, add_comm j N]
    have h2 : alt r (N + 1) (row T (N + 1)) =
        ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p • r (T p (N + 1)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have h3 : row T (N + 1) p = T p (N + 1) := if_pos (Finset.mem_range.1 hp)
        rw [h3]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, zero_add, h2,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h3 : (-1 : ℤ) ^ (N + j) + (-1 : ℤ) ^ (N + 1 + j) = 0 := by ring
    rw [smul_smul, ← pow_add, ← add_smul, h3, zero_smul]

/-- If the alternating sums of all rows but one vanish, then also that of the last one. -/
theorem alt_row_eq_zero (r : S → A) (T : ℕ → ℕ → S) {N k : ℕ} (hk : k ≤ N)
    (h : ∀ j, j ≤ N → j ≠ k → alt r N (row T j) = 0) : alt r N (row T k) = 0 := by
  have h1 : (-1 : ℤ) ^ k • alt r N (row T k) = 0 := by
    refine Eq.trans (Eq.symm ?_) (sum_alt_row r T N)
    refine Finset.sum_eq_single k (fun j hj hjk ↦ ?_) fun h2 ↦ ?_
    · rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hjk, smul_zero]
    · exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h2
  have h2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc alt r N (row T k) = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) • alt r N (row T k) := by
        rw [h2, one_smul]
    _ = 0 := by rw [mul_smul, h1, smul_zero]

/-- **The combinatorial part of the homotopy addition theorem.**  `S` stands for the simplices of
dimension `m + 1` that are constant on the boundary, `e` for the constant one, and `R x` says that
`x 0, …, x (m + 2)` are the faces of a simplex.  The hypotheses say: horns can be filled, in two
dimensions; degenerate simplices exist; and the sum rule holds when only the last three faces are
not constant. -/
theorem alt_eq_zero {m : ℕ} {e : S} {r : S → A} {R : (ℕ → S) → Prop} (he : r e = 0)
    (horn : ∀ (k : ℕ) (x : ℕ → S), k ≤ m + 2 → ∃ y, R fun p ↦ if p = k then y else x p)
    (fill : ∀ (T : ℕ → ℕ → S) (k : ℕ), k ≤ m + 3 →
      (∀ j, j ≤ m + 3 → j ≠ k → R (row T j)) → R (row T k))
    (deg : ∀ (i : ℕ) (s : S), i ≤ m + 1 → R fun p ↦ if p = i ∨ p = i + 1 then s else e)
    (three : ∀ x, R x → (∀ p, p < m → x p = e) → r (x (m + 1)) = r (x m) + r (x (m + 2)))
    {x : ℕ → S} (hx : R x) : alt r (m + 3) x = 0 := by
  have hRe : R fun _ ↦ e := by simpa using deg 0 e (Nat.zero_le _)
  have alt_e : alt r (m + 3) (fun _ ↦ e) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [he, smul_zero]
  have alt_deg : ∀ (i : ℕ) (s : S), i ≤ m + 1 →
      alt r (m + 3) (fun p ↦ if p = i ∨ p = i + 1 then s else e) = 0 := by
    intro i s hi
    have h1 : alt r (m + 3) (fun p ↦ if p = i ∨ p = i + 1 then s else e) =
        (-1 : ℤ) ^ i • r (if i = i ∨ i = i + 1 then s else e) +
          (-1 : ℤ) ^ (i + 1) • r (if i + 1 = i ∨ i + 1 = i + 1 then s else e) := by
      refine Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_range.2 (by omega))
        (Finset.mem_range.2 (by omega)) (by omega) fun c _ hc ↦ ?_
      change (-1 : ℤ) ^ c • r (if c = i ∨ c = i + 1 then s else e) = 0
      rw [if_neg (by omega : ¬ (c = i ∨ c = i + 1)), he, smul_zero]
    have h2 : (-1 : ℤ) ^ i + (-1 : ℤ) ^ (i + 1) = 0 := by ring
    rw [h1, if_pos (Or.inl rfl), if_pos (Or.inr rfl), ← add_smul, h2, zero_smul]
  -- Downward induction on the number `i` of constant faces at the beginning.
  have main : ∀ d i, i + d = m → ∀ x, R x → (∀ p, p < i → x p = e) → alt r (m + 3) x = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi x hR h0
      have him : i = m := by omega
      have h1 : alt r m x = 0 := Finset.sum_eq_zero fun p hp ↦ by
        rw [h0 p (by have := Finset.mem_range.1 hp; omega), he, smul_zero]
      have h2 : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by ring
      have h3 : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by ring
      rw [alt_succ, alt_succ, alt_succ, h1, three x hR (fun p hp ↦ h0 p (by omega)), h2, h3,
        neg_smul, smul_add]
      generalize (-1 : ℤ) ^ m • r (x m) = a
      generalize (-1 : ℤ) ^ m • r (x (m + 2)) = b
      abel
    | succ d ih =>
      intro i hi x hR h0
      have P := ih (i + 1) (by omega)
      have hbar : ∀ s : S, ∃ s' : S,
          R fun p ↦ if p = i + 3 then s' else if p = i + 1 then s else e :=
        fun s ↦ horn (i + 3) (fun p ↦ if p = i + 1 then s else e) (by omega)
      choose bar hR' using hbar
      have hbar0 : ∀ s : S, ∀ p, p < i + 1 →
          (if p = i + 3 then bar s else if p = i + 1 then s else e) = e := fun s p hp ↦ by
        rw [if_neg (by omega : ¬ p = i + 3), if_neg (by omega : ¬ p = i + 1)]
      -- First the case of three faces, at `i`, `i + 1` and `i + 2`.
      have tri : ∀ a c b : S,
          R (fun p ↦ if p = i + 2 then b else if p = i then a else if p = i + 1 then c else e) →
          alt r (m + 3)
            (fun p ↦ if p = i + 2 then b else if p = i then a else if p = i + 1 then c else e) =
              0 := by
        intro a c b hT
        let T : ℕ → ℕ → S := fun p q ↦
          if p = i ∧ q = i + 2 then a else if p = i ∧ q = i + 4 then bar a else
          if p = i + 1 ∧ q = i + 2 then c else if p = i + 1 ∧ q = i + 3 then b else
          if p = i + 1 ∧ q = i + 4 then bar a else if p = i + 2 ∧ q = i + 3 then b else e
        have h1 : row T i = fun p ↦ if p = i + 3 then bar a else if p = i + 1 then a else e := by
          funext p
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have h2 : ∀ p, p < i + 1 → row T (i + 1) p = e := by
          intro p hp
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have h3 : row T (i + 2) =
            fun p ↦ if p = i + 2 then b else if p = i then a else if p = i + 1 then c else e := by
          funext p
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have h4 : row T (i + 3) = fun p ↦ if p = i + 1 ∨ p = i + 1 + 1 then b else e := by
          funext p
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have h5 : row T (i + 4) = fun p ↦ if p = i ∨ p = i + 1 then bar a else e := by
          funext p
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have h6 : ∀ j, j < i ∨ i + 4 < j → row T j = fun _ ↦ e := by
          intro j hj
          funext p
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        have hR1 : R (row T (i + 1)) := by
          refine fill T (i + 1) (by omega) fun j _ hjk ↦ ?_
          rcases (by omega : j = i ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ (j < i ∨ i + 4 < j)) with
            h | h | h | h | h
          · rw [h, h1]
            exact hR' a
          · rw [h, h3]
            exact hT
          · rw [h, h4]
            exact deg (i + 1) b (by omega)
          · rw [h, h5]
            exact deg i (bar a) (by omega)
          · rw [h6 j h]
            exact hRe
        rw [← h3]
        refine alt_row_eq_zero r T (by omega) fun j _ hjk ↦ ?_
        rcases (by omega : j = i ∨ j = i + 1 ∨ j = i + 3 ∨ j = i + 4 ∨ (j < i ∨ i + 4 < j)) with
          h | h | h | h | h
        · rw [h, h1]
          exact P _ (hR' a) (hbar0 a)
        · rw [h]
          exact P _ hR1 h2
        · rw [h, h4]
          exact alt_deg (i + 1) b (by omega)
        · rw [h, h5]
          exact alt_deg i (bar a) (by omega)
        · rw [h6 j h]
          exact alt_e
      -- Now the general case.
      obtain ⟨z, hz⟩ := horn (i + 2)
        (fun p ↦ if p = i then x i else if p = i + 1 then x (i + 1) else e) (by omega)
      let T : ℕ → ℕ → S := fun p q ↦
        if p = i ∧ q = i + 1 then x i else if p = i ∧ q = i + 2 then x i else
        if p = i + 1 ∧ i + 2 ≤ q then x (q - 1) else if p = i + 2 ∧ q = i + 3 then z else
        if p = i + 3 ∧ i + 4 ≤ q then bar (x (q - 1)) else e
      have h1 : row T i = fun p ↦ if p = i ∨ p = i + 1 then x i else e := by
        funext p
        dsimp only [row, T]
        split_ifs <;> first | rfl | (exfalso; omega)
      have h2 : row T (i + 1) = x := by
        funext p
        rcases lt_trichotomy p i with hp | hp | hp
        · rw [h0 p hp]
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [hp]
          dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only [row, T]
          split_ifs <;> first | rfl | (exfalso; omega)
      have h3 : row T (i + 2) = fun p ↦
          if p = i + 2 then z else if p = i then x i else if p = i + 1 then x (i + 1) else e := by
        funext p
        dsimp only [row, T]
        split_ifs <;> first | rfl | (exfalso; omega)
      have h4 : ∀ p, p < i + 1 → row T (i + 3) p = e := by
        intro p hp
        dsimp only [row, T]
        split_ifs <;> first | rfl | (exfalso; omega)
      have h5 : ∀ j, i + 4 ≤ j → row T j =
          fun p ↦ if p = i + 3 then bar (x (j - 1)) else if p = i + 1 then x (j - 1) else e := by
        intro j hj
        funext p
        dsimp only [row, T]
        split_ifs <;> first | rfl | (exfalso; omega)
      have h6 : ∀ j, j < i → row T j = fun _ ↦ e := by
        intro j hj
        funext p
        dsimp only [row, T]
        split_ifs <;> first | rfl | (exfalso; omega)
      have hR3 : R (row T (i + 3)) := by
        refine fill T (i + 3) (by omega) fun j _ hjk ↦ ?_
        rcases (by omega : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 4 ≤ j ∨ j < i) with
          h | h | h | h | h
        · rw [h, h1]
          exact deg i (x i) (by omega)
        · rw [h, h2]
          exact hR
        · rw [h, h3]
          exact hz
        · rw [h5 j h]
          exact hR' (x (j - 1))
        · rw [h6 j h]
          exact hRe
      rw [← h2]
      refine alt_row_eq_zero r T (by omega) fun j _ hjk ↦ ?_
      rcases (by omega : j = i ∨ j = i + 2 ∨ j = i + 3 ∨ i + 4 ≤ j ∨ j < i) with
        h | h | h | h | h
      · rw [h, h1]
        exact alt_deg i (x i) (by omega)
      · rw [h, h3]
        exact tri (x i) (x (i + 1)) z hz
      · rw [h]
        exact P _ hR3 h4
      · rw [h5 j h]
        exact P _ (hR' (x (j - 1))) (hbar0 (x (j - 1)))
      · rw [h6 j h]
        exact alt_e
  exact main m 0 (Nat.zero_add m) x hx fun p hp ↦ absurd hp (Nat.not_lt_zero p)

end Tables

/-! ## The faces of a simplex as a table -/

theorem val_succAbove {k : ℕ} (q : Fin (k + 1)) (a : Fin k) :
    ((q.succAbove a : Fin (k + 1)) : ℕ) = if (a : ℕ) < q then (a : ℕ) else a + 1 := by
  split_ifs with h
  · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt q a (Fin.lt_def.2 h))
  · exact congrArg Fin.val (Fin.succAbove_of_le_castSucc q a (Fin.le_def.2 (Nat.not_lt.1 h)))

theorem val_predAbove {k : ℕ} (p : Fin k) (j : Fin (k + 1)) :
    ((p.predAbove j : Fin k) : ℕ) = if (p : ℕ) < j then (j : ℕ) - 1 else j := by
  split_ifs with h
  · exact congrArg Fin.val (Fin.predAbove_of_castSucc_lt p j (Fin.lt_def.2 h))
  · exact congrArg Fin.val (Fin.predAbove_of_le_castSucc p j (Fin.le_def.2 (Nat.not_lt.1 h)))

/-- The two places of an entry of a table. -/
theorem row_succAbove {S : Type*} {k : ℕ} (T : ℕ → ℕ → S) (i : Fin (k + 2)) (a : Fin (k + 1)) :
    row T i a = row T (i.succAbove a : Fin (k + 2)) (a.predAbove i : Fin (k + 1)) := by
  rw [val_succAbove, val_predAbove]
  unfold row
  by_cases h : (a : ℕ) < i
  · rw [if_pos h, if_pos h, if_pos h, if_neg (by omega : ¬ (i : ℕ) - 1 < a),
      Nat.sub_add_cancel (by omega : 1 ≤ (i : ℕ))]
  · rw [if_neg h, if_neg h, if_neg h, if_pos (by omega : (i : ℕ) < a + 1)]

variable {X : Type*} [TopologicalSpace X] {k n m : ℕ} {x₀ : X}

theorem used_eq_card (z : Simp k) : used z = (Finset.univ.filter fun i ↦ z i ≠ 0).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : z i = 0
  · rw [if_pos h, if_neg (not_not.2 h)]
  · rw [if_neg h, if_pos h]

theorem used_le_top (z : Simp k) : used z ≤ k + 1 := by
  rw [used_eq_card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem map_apply {l : ℕ} (f : Fin (k + 1) → Fin (l + 1)) (z : Simp k) (c : Fin (l + 1)) :
    (stdSimplex.map f z : Simp l) c = ∑ a with f a = c, z a := by
  change FunOnFinite.linearMap ℝ ℝ f z c = _
  rw [FunOnFinite.linearMap_apply_apply]

/-- A map of the vertices does not increase the number of vertices that are used. -/
theorem used_map_le {l : ℕ} (f : Fin (k + 1) → Fin (l + 1)) (z : Simp k) :
    used (stdSimplex.map f z : Simp l) ≤ used z := by
  classical
  rw [used_eq_card, used_eq_card]
  refine Finset.card_le_card_of_surjOn f fun c hc ↦ ?_
  have h1 : (stdSimplex.map f z : Simp l) c ≠ 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
  rw [map_apply] at h1
  obtain ⟨a, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨a, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩),
    (Finset.mem_filter.1 ha).2⟩

/-- Horns of simplices that are constant on the boundary. -/
theorem exists_good_horn (q : Fin (m + 3)) (w : Fin (m + 3) → C(Simp (m + 1), X))
    (hw : ∀ j, j ≠ q → Good (m + 1) x₀ (w j)) :
    ∃ W : C(Simp (m + 2), X), Good (m + 1) x₀ W ∧ ∀ j, j ≠ q → face j W = w j := by
  obtain ⟨W, hW⟩ := exists_horn q w (fun i j hi hj z hzi hzj ↦ by
    by_cases hij : i = j
    · rw [hij]
    · have h := used_le_of_two hij hzi hzj
      rw [hw i hi _ ((used_del hzi).trans_le h), hw j hj _ ((used_del hzj).trans_le h)])
  refine ⟨W, fun z hz ↦ ?_, hW⟩
  obtain ⟨j, hj, hzj⟩ := exists_zero_ne hz q
  have h : face j W (del j z) = x₀ := by
    rw [hW j hj]
    exact hw j hj _ ((used_del hzj).trans_le hz)
  rwa [face_apply, δ_del hzj] at h

/-- Horns of simplices whose faces are constant on the boundary: the missing face. -/
theorem exists_good_face (q : Fin (m + 4)) (w : Fin (m + 4) → C(Simp (m + 2), X))
    (hw : ∀ j, j ≠ q → Good (m + 1) x₀ (w j))
    (h : ∀ i j a, i ≠ q → j ≠ q → i.succAbove a = j →
      face a (w i) = face (a.predAbove i) (w j)) :
    ∃ W : C(Simp (m + 2), X), Good (m + 1) x₀ W ∧
      ∀ p, face p W = face (p.predAbove q) (w (q.succAbove p)) := by
  obtain ⟨V, hV⟩ := exists_horn q w (fun i j hi hj z hzi hzj ↦ by
    by_cases hij : i = j
    · rw [hij]
    · exact agree_of_face_eq hij (fun a ha ↦ h i j a hi hj ha) hzi hzj)
  refine ⟨face q V, fun z hz ↦ ?_, fun p ↦ ?_⟩
  · have h1 : used (δ q z) ≤ m + 1 := (used_δ q z).trans_le hz
    obtain ⟨j, hj, hzj⟩ := exists_zero_ne (h1.trans (Nat.le_succ _)) q
    have h2 : face j V (del j (δ q z)) = x₀ := by
      rw [hV j hj]
      exact hw j hj _ ((used_del hzj).trans_le h1)
    rwa [face_apply, δ_del hzj] at h2
  · rw [face_face, hV _ (Fin.succAbove_ne q p)]

/-- Degenerate simplices: the faces `i` and `i + 1` are `σ`, the others are constant. -/
theorem exists_degenerate {i : ℕ} (hi : i ≤ m + 1) {σ : C(Simp (m + 1), X)}
    (hσ : Good (m + 1) x₀ σ) : ∃ W : C(Simp (m + 2), X), Good (m + 1) x₀ W ∧
      ∀ (p : Fin (m + 3)), ((p : ℕ) = i ∨ (p : ℕ) = i + 1 → face p W = σ) ∧
        (¬ ((p : ℕ) = i ∨ (p : ℕ) = i + 1) → ∀ u, face p W u = x₀) := by
  let c : Fin (m + 2) := ⟨i, by omega⟩
  let W : C(Simp (m + 2), X) := σ.comp ⟨stdSimplex.map c.predAbove, stdSimplex.continuous_map _⟩
  have hf : ∀ (p : Fin (m + 3)) (u : Simp (m + 1)),
      face p W u = σ (stdSimplex.map (c.predAbove ∘ p.succAbove) u) := fun p u ↦
    congrArg σ (stdSimplex.map_comp_apply p.succAbove c.predAbove u)
  have hv : ∀ (p : Fin (m + 3)) (a : Fin (m + 2)),
      ((c.predAbove (p.succAbove a) : Fin (m + 2)) : ℕ) =
        if i < (if (a : ℕ) < p then (a : ℕ) else a + 1) then
          (if (a : ℕ) < p then (a : ℕ) else a + 1) - 1 else
            if (a : ℕ) < p then (a : ℕ) else a + 1 := fun p a ↦ by
    rw [val_predAbove, val_succAbove]
  refine ⟨W, fun z hz ↦ hσ _ ((used_map_le _ z).trans hz), fun p ↦ ⟨fun hp ↦ ?_, fun hp u ↦ ?_⟩⟩
  · refine ContinuousMap.ext fun u ↦ ?_
    have h1 : c.predAbove ∘ p.succAbove = id := by
      funext a
      refine Fin.ext ((hv p a).trans ?_)
      change _ = (a : ℕ)
      split_ifs <;> omega
    rw [hf, h1, stdSimplex.map_id_apply]
  · rw [hf]
    have hp2 := p.2
    -- The vertex that is not reached.
    have h1 : ∃ b : Fin (m + 2), ∀ a, c.predAbove (p.succAbove a) ≠ b := by
      rcases Nat.lt_or_ge p i with hpi | hpi
      · refine ⟨⟨(p : ℕ), by omega⟩, fun a ha ↦ ?_⟩
        have h2 := (hv p a).symm.trans (congrArg Fin.val ha)
        change _ = (p : ℕ) at h2
        split_ifs at h2 <;> omega
      · refine ⟨⟨(p : ℕ) - 1, by omega⟩, fun a ha ↦ ?_⟩
        have h2 := (hv p a).symm.trans (congrArg Fin.val ha)
        change _ = (p : ℕ) - 1 at h2
        split_ifs at h2 <;> omega
    obtain ⟨b, hb⟩ := h1
    refine hσ _ (used_le (p := b) ?_)
    rw [map_apply]
    exact Finset.sum_eq_zero fun a ha ↦ absurd (Finset.mem_filter.1 ha).2 (hb a)

/-! ## The theorem -/

/-- The class of a simplex that is constant on the boundary, in additive notation. -/
noncomputable def cls (s : {σ : C(Simp n, X) // Good n x₀ σ}) :
    Additive (HomotopyGroup.Pi n X x₀) :=
  Additive.ofMul (α := HomotopyGroup.Pi n X x₀) ⟦loopOf s.1 s.2⟧

/-- The simplices `x 0, …, x (n + 1)` are the faces of one simplex. -/
abbrev IsFaces (x : ℕ → {σ : C(Simp n, X) // Good n x₀ σ}) : Prop :=
  ∃ W : C(Simp (n + 1), X), Good n x₀ W ∧ ∀ p : Fin (n + 2), face p W = (x p).1

/-- **The homotopy addition theorem.**  If all points on at most `m + 2` vertices of a simplex of
dimension `m + 3` go to the base point, the alternating sum of its faces is zero in the homotopy
group of degree `m + 2`. -/
theorem homotopy_addition {W : C(Simp (m + 3), X)} (hW : Good (m + 2) x₀ W) :
    ∑ p : Fin (m + 4), (-1 : ℤ) ^ (p : ℕ) • cls ⟨face p W, hW.face p⟩ = 0 := by
  let e : {σ : C(Simp (m + 2), X) // Good (m + 2) x₀ σ} :=
    ⟨ContinuousMap.const _ x₀, fun _ _ ↦ rfl⟩
  let x : ℕ → {σ : C(Simp (m + 2), X) // Good (m + 2) x₀ σ} := fun p ↦
    if h : p < m + 4 then ⟨face ⟨p, h⟩ W, hW.face _⟩ else e
  have hx : ∀ p : Fin (m + 4), x p = ⟨face p W, hW.face p⟩ := fun p ↦ dif_pos p.2
  have hR : IsFaces x := ⟨W, hW, fun p ↦ (congrArg Subtype.val (hx p)).symm⟩
  have key : alt cls (m + 1 + 3) x = 0 := by
    refine alt_eq_zero (m := m + 1) (e := e) (R := IsFaces) ?_ ?_ ?_ ?_ ?_ hR
    · have h : loopOf e.1 e.2 = GenLoop.const := GenLoop.ext _ _ fun _ ↦ rfl
      exact congrArg (fun f ↦ Additive.ofMul (α := HomotopyGroup.Pi (m + 2) X x₀) ⟦f⟧) h
    · intro k y hk
      obtain ⟨W', h1, h2⟩ := exists_good_horn (m := m + 1) (x₀ := x₀) ⟨k, by omega⟩
        (fun j ↦ (y j).1) (fun j _ ↦ (y j).2)
      refine ⟨⟨face ⟨k, by omega⟩ W', h1.face _⟩, W', h1, fun p ↦ ?_⟩
      by_cases hp : (p : ℕ) = k
      · refine Eq.trans ?_ (congrArg Subtype.val (if_pos hp)).symm
        exact congrArg (fun q ↦ face q W') (Fin.ext hp)
      · refine Eq.trans ?_ (congrArg Subtype.val (if_neg hp)).symm
        exact h2 p fun h3 ↦ hp (congrArg Fin.val h3)
    · intro T k hk hT
      have h1 : ∀ j : Fin (m + 5), ∃ W' : C(Simp (m + 3), X), (j : ℕ) ≠ k →
          Good (m + 2) x₀ W' ∧ ∀ p : Fin (m + 4), face p W' = (row T j p).1 := by
        intro j
        by_cases hj : (j : ℕ) = k
        · exact ⟨ContinuousMap.const _ x₀, fun h ↦ absurd hj h⟩
        · obtain ⟨W', h2⟩ := hT j (by have := j.2; omega) hj
          exact ⟨W', fun _ ↦ h2⟩
      choose w hw using h1
      have hne : ∀ j : Fin (m + 5), j ≠ ⟨k, by omega⟩ → (j : ℕ) ≠ k := fun j hj h ↦ hj (Fin.ext h)
      obtain ⟨W', h2, h3⟩ := exists_good_face (m := m + 1) (x₀ := x₀) ⟨k, by omega⟩ w
        (fun j hj ↦ (hw j (hne j hj)).1) (fun i j a hi hj ha ↦ by
          rw [(hw i (hne i hi)).2 a, (hw j (hne j hj)).2, ← ha, ← row_succAbove])
      refine ⟨W', h2, fun p ↦ ?_⟩
      rw [h3 p, (hw _ (hne _ (Fin.succAbove_ne _ p))).2, ← row_succAbove]
    · intro i s hi
      obtain ⟨W', h1, h2⟩ := exists_degenerate (m := m + 1) hi s.2
      refine ⟨W', h1, fun p ↦ ?_⟩
      by_cases hp : (p : ℕ) = i ∨ (p : ℕ) = i + 1
      · refine Eq.trans ?_ (congrArg Subtype.val (if_pos hp)).symm
        exact (h2 p).1 hp
      · refine Eq.trans ?_ (congrArg Subtype.val (if_neg hp)).symm
        exact ContinuousMap.ext fun u ↦ (h2 p).2 hp u
    · rintro y ⟨W', h1, h2⟩ hy
      have h3 : ∀ p : Fin (m + 4), (p : ℕ) < m + 1 → ∀ u, face p W' u = x₀ := by
        intro p hp u
        exact DFunLike.congr_fun ((h2 p).trans (congrArg Subtype.val (hy p hp))) u
      have h4 : ∀ p : Fin (m + 4), y p = ⟨face p W', h1.face p⟩ := fun p ↦
        Subtype.ext (h2 p).symm
      have h5 := loop_add (m := m + 1) h1 h3
      have h6 := (HomotopyGroup.mul_spec (i := Fin.last (m + 1))
        (p := loopOf (face ⟨m + 1, by omega⟩ W') (h1.face _))
        (q := loopOf (face (Fin.last (m + 1 + 2)) W') (h1.face _))).trans (Quotient.sound h5)
      have e1 : y (m + 1) = ⟨face ⟨m + 1, by omega⟩ W', h1.face _⟩ := h4 ⟨m + 1, by omega⟩
      have e2 : y (m + 1 + 1) = ⟨face ⟨m + 1 + 1, by omega⟩ W', h1.face _⟩ :=
        h4 ⟨m + 1 + 1, by omega⟩
      have e3 : y (m + 1 + 2) = ⟨face (Fin.last (m + 1 + 2)) W', h1.face _⟩ :=
        h4 (Fin.last (m + 1 + 2))
      rw [e1, e2, e3]
      exact congrArg Additive.ofMul h6.symm
  have h1 : alt cls (m + 1 + 3) x = ∑ p : Fin (m + 4), (-1 : ℤ) ^ (p : ℕ) • cls (x p) :=
    Finset.sum_range fun p ↦ (-1 : ℤ) ^ p • cls (x p)
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) (h1.symm.trans key)
  rw [hx p]

end GroupApproximation.ZeroHomology

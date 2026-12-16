import GroupApproximation.HopfDegreeOne.Complex

/-!
# Polygons in complexes, and the wedge of circles as a complex

Points of a complex are functions on the vertices with largest value `1`.

* `Triang.seg a b τ`: the point at time `τ` on the edge from `a` to `b`.
* `Triang.poly N a T`: the path that is at the vertex `a j` at time `j`.  If `a 0, …, a (M - 1)` are
  different, `3 ≤ M` and `a M = a 0`, it is injective on `[0, M]` up to the ends
  (`Triang.IsCycle.poly_inj`).
* `Triang.pushLabel f`: the map of points that belongs to a map `f` of vertices; the value at `v` is
  the largest value at the vertices over `v`.  It takes `poly N a` to `poly N (f ∘ a)`.
* `Triang.lab w`: the vertices that a word passes, three steps for every letter.
* `Triang.wordPath_val`: the loop of a word is `poly N (lab w)`, run through at the times `time w`.
* `Triang.wedgeHomeo`: the wedge of circles is homeomorphic to the complex with a triangle, without
  its inside, for every letter.
-/


namespace GroupApproximation.HopfDegreeOne

open Topology
open scoped unitInterval Classical

noncomputable section

namespace Triang

/-! ## Points on an edge -/

section Edge

variable {X Y : Type}

/-- A vertex as a point. -/
def vert (a v : X) : ℝ := if v = a then 1 else 0

/-- The point at time `τ` on the edge from `a` to `b`. -/
def seg (a b : X) (τ : ℝ) (v : X) : ℝ :=
  max (if v = a then min 1 (2 - 2 * τ) else 0) (if v = b then min 1 (2 * τ) else 0)

theorem seg_left {a b : X} (h : a ≠ b) {τ : ℝ} (hτ : τ ≤ 1) :
    seg a b τ a = min 1 (2 - 2 * τ) := by
  unfold seg
  rw [if_pos (rfl : a = a), if_neg h]
  exact max_eq_left (le_min zero_le_one (by linarith))

theorem seg_right {a b : X} (h : a ≠ b) {τ : ℝ} (hτ : 0 ≤ τ) : seg a b τ b = min 1 (2 * τ) := by
  unfold seg
  rw [if_neg (Ne.symm h), if_pos (rfl : b = b)]
  exact max_eq_right (le_min zero_le_one (by linarith))

theorem seg_of_ne {a b v : X} (ha : v ≠ a) (hb : v ≠ b) (τ : ℝ) : seg a b τ v = 0 := by
  unfold seg
  rw [if_neg ha, if_neg hb]
  exact max_self 0

theorem seg_self (a : X) (τ : ℝ) : seg a a τ = vert a := by
  funext v
  unfold seg vert
  by_cases h : v = a
  · rw [if_pos h, if_pos h, if_pos h]
    rcases le_total τ (1 / 2) with h1 | h1
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * τ)]
      exact max_eq_left (min_le_left _ _)
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * τ)]
      exact max_eq_right (min_le_left _ _)
  · rw [if_neg h, if_neg h, if_neg h]
    exact max_self 0

theorem seg_symm (a b : X) (τ : ℝ) : seg a b (1 - τ) = seg b a τ := by
  funext v
  have h1 : 2 - 2 * (1 - τ) = 2 * τ := by ring
  have h2 : 2 * (1 - τ) = 2 - 2 * τ := by ring
  unfold seg
  rw [h1, h2]
  exact max_comm _ _

theorem seg_zero (a b : X) : seg a b 0 = vert a := by
  funext v
  unfold seg vert
  have e1 : min (1 : ℝ) (2 - 2 * 0) = 1 := min_eq_left (by norm_num)
  have e2 : min (1 : ℝ) (2 * 0) = 0 := (min_eq_right (by norm_num)).trans (mul_zero 2)
  rw [e1, e2, ite_self]
  refine max_eq_left ?_
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem seg_one (a b : X) : seg a b 1 = vert b := by
  have h := seg_symm a b 0
  rw [sub_zero, seg_zero] at h
  exact h

theorem seg_mem_Icc (a b : X) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (v : X) :
    0 ≤ seg a b τ v ∧ seg a b τ v ≤ 1 := by
  have e1 : (0 : ℝ) ≤ min 1 (2 - 2 * τ) := le_min zero_le_one (by linarith)
  have e3 : min 1 (2 - 2 * τ) ≤ 1 := min_le_left _ _
  have e4 : min 1 (2 * τ) ≤ 1 := min_le_left _ _
  unfold seg
  constructor
  · refine le_max_of_le_left ?_
    split_ifs
    · exact e1
    · exact le_rfl
  · refine max_le ?_ ?_
    · split_ifs
      · exact e3
      · exact zero_le_one
    · split_ifs
      · exact e4
      · exact zero_le_one

theorem le_seg_left (a b : X) (τ : ℝ) : min 1 (2 - 2 * τ) ≤ seg a b τ a := by
  unfold seg
  rw [if_pos (rfl : a = a)]
  exact le_max_left _ _

theorem le_seg_right (a b : X) (τ : ℝ) : min 1 (2 * τ) ≤ seg a b τ b := by
  unfold seg
  rw [if_pos (rfl : b = b)]
  exact le_max_right _ _

theorem exists_seg_eq_one (a b : X) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ v, seg a b τ v = 1 := by
  rcases le_total τ (1 / 2) with h | h
  · refine ⟨a, le_antisymm (seg_mem_Icc a b h0 h1 a).2 ?_⟩
    have h2 := le_seg_left a b τ
    rwa [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * τ)] at h2
  · refine ⟨b, le_antisymm (seg_mem_Icc a b h0 h1 b).2 ?_⟩
    have h2 := le_seg_right a b τ
    rwa [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * τ)] at h2

theorem eq_or_eq_of_seg_pos {a b v : X} {τ : ℝ} (h : 0 < seg a b τ v) : v = a ∨ v = b := by
  by_contra hn
  rw [not_or] at hn
  rw [seg_of_ne hn.1 hn.2] at h
  exact lt_irrefl _ h

/-- A normalized function that is positive on one edge only is a point of this edge. -/
theorem exists_eq_seg {x : X → ℝ} {a b : X} (h0 : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (h1 : ∃ v, x v = 1)
    (hs : ∀ v, 0 < x v → v = a ∨ v = b) : ∃ τ, 0 ≤ τ ∧ τ ≤ 1 ∧ x = seg a b τ := by
  have hz : ∀ v, v ≠ a → v ≠ b → x v = 0 := fun v ha hb ↦
    le_antisymm (not_lt.1 fun h ↦ (hs v h).elim ha hb) (h0 v).1
  have h2 : x a = 1 ∨ x b = 1 := by
    obtain ⟨v, hv⟩ := h1
    rcases hs v (by rw [hv]; exact zero_lt_one) with h | h
    · left
      rw [← h]
      exact hv
    · right
      rw [← h]
      exact hv
  by_cases hab : a = b
  · subst hab
    refine ⟨0, le_rfl, zero_le_one, funext fun v ↦ ?_⟩
    rw [seg_self]
    unfold vert
    split_ifs with h
    · rw [h]
      exact h2.elim id id
    · exact hz v h h
  · have ha := h0 a
    have hb := h0 b
    refine ⟨(1 + x b - x a) / 2, by linarith [ha.2, hb.1], by linarith [ha.1, hb.2],
      funext fun v ↦ ?_⟩
    by_cases hva : v = a
    · rw [hva, seg_left hab (by linarith [ha.1, hb.2])]
      rcases h2 with h | h
      · rw [min_eq_left (by linarith [hb.2])]
        exact h
      · rw [min_eq_right (by linarith [ha.2])]
        linarith
    · by_cases hvb : v = b
      · rw [hvb, seg_right hab (by linarith [ha.2, hb.1])]
        rcases h2 with h | h
        · rw [min_eq_right (by linarith [hb.2])]
          linarith
        · rw [min_eq_left (by linarith [ha.2])]
          exact h
      · rw [hz v hva hvb, seg_of_ne hva hvb]

end Edge

/-! ## Maps of vertices -/

section Push

variable {X Y : Type} [Fintype X]

/-- The largest value of `x` at the vertices over `v`. -/
def pushLabel (f : X → Y) (x : X → ℝ) (v : Y) : ℝ := ‖fun u ↦ if f u = v then x u else 0‖

theorem continuous_pushLabel (f : X → Y) : Continuous (pushLabel f) := by
  refine continuous_pi fun v ↦ ?_
  have h : Continuous fun x : X → ℝ ↦ fun u ↦ if f u = v then x u else 0 := by
    refine continuous_pi fun u ↦ ?_
    by_cases hu : f u = v
    · simp only [if_pos hu]
      exact continuous_apply u
    · simp only [if_neg hu]
      exact continuous_const
  exact h.norm

theorem pushLabel_nonneg (f : X → Y) (x : X → ℝ) (v : Y) : 0 ≤ pushLabel f x v := norm_nonneg _

theorem le_pushLabel (f : X → Y) (x : X → ℝ) (u : X) : x u ≤ pushLabel f x (f u) := by
  have h : ‖if f u = f u then x u else 0‖ ≤ pushLabel f x (f u) :=
    norm_le_pi_norm (fun u' ↦ if f u' = f u then x u' else 0) u
  rw [if_pos rfl] at h
  exact (le_abs_self _).trans h

theorem pushLabel_le {f : X → Y} {x : X → ℝ} {v : Y} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ u, 0 ≤ x u)
    (h : ∀ u, f u = v → x u ≤ c) : pushLabel f x v ≤ c := by
  unfold pushLabel
  refine (pi_norm_le_iff_of_nonneg hc).2 fun u ↦ ?_
  split_ifs with hu
  · rw [Real.norm_of_nonneg (hx u)]
    exact h u hu
  · rw [norm_zero]
    exact hc

theorem exists_of_pushLabel_pos {f : X → Y} {x : X → ℝ} {v : Y} (hx : ∀ u, 0 ≤ x u)
    (h : 0 < pushLabel f x v) : ∃ u, f u = v ∧ 0 < x u := by
  by_contra hn
  refine absurd h (not_lt.2 (pushLabel_le le_rfl hx fun u hu ↦ ?_))
  exact not_lt.1 fun h2 ↦ hn ⟨u, hu, h2⟩

theorem pushLabel_seg (f : X → Y) (a b : X) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    pushLabel f (seg a b τ) = seg (f a) (f b) τ := by
  funext v
  have e1 : (0 : ℝ) ≤ min 1 (2 - 2 * τ) := le_min zero_le_one (by linarith)
  have e2 : (0 : ℝ) ≤ min 1 (2 * τ) := le_min zero_le_one (by linarith)
  have hv := seg_mem_Icc (f a) (f b) h0 h1 v
  refine le_antisymm ?_ ?_
  · refine pushLabel_le hv.1 (fun u ↦ (seg_mem_Icc a b h0 h1 u).1) fun u hu ↦ ?_
    subst hu
    unfold seg
    refine max_le_max ?_ ?_
    · by_cases h : u = a
      · rw [if_pos h, if_pos (congrArg f h)]
      · rw [if_neg h]
        split_ifs
        · exact e1
        · exact le_rfl
    · by_cases h : u = b
      · rw [if_pos h, if_pos (congrArg f h)]
      · rw [if_neg h]
        split_ifs
        · exact e2
        · exact le_rfl
  · have hn := pushLabel_nonneg f (seg a b τ) v
    change max _ _ ≤ _
    refine max_le ?_ ?_
    · split_ifs with h
      · rw [h]
        exact (le_seg_left a b τ).trans (le_pushLabel f _ a)
      · exact hn
    · split_ifs with h
      · rw [h]
        exact (le_seg_right a b τ).trans (le_pushLabel f _ b)
      · exact hn

end Push

/-! ## Polygons -/

section Polygon

variable {X Y : Type}

/-- `1` near `0`, and `0` outside of `[-1, 1]`. -/
def hat (y : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |y|))

/-- The path that is at the vertex `a j` at time `j`, for `j ≤ N`. -/
def poly (N : ℕ) (a : ℕ → X) (T : ℝ) : X → ℝ :=
  pushLabel (fun j : Fin (N + 1) ↦ a (j : ℕ)) fun j ↦ hat (T - ((j : ℕ) : ℝ))

theorem continuous_poly (N : ℕ) (a : ℕ → X) : Continuous (poly N a) := by
  have h : Continuous fun T : ℝ ↦ fun j : Fin (N + 1) ↦ hat (T - ((j : ℕ) : ℝ)) := by
    refine continuous_pi fun j ↦ ?_
    unfold hat
    fun_prop
  exact (continuous_pushLabel _).comp h

theorem hat_eq_seg {N j : ℕ} (hj : j < N) {T : ℝ} (h0 : (j : ℝ) ≤ T) (h1 : T ≤ j + 1) :
    (fun i : Fin (N + 1) ↦ hat (T - ((i : ℕ) : ℝ))) =
      seg (⟨j, by omega⟩ : Fin (N + 1)) ⟨j + 1, by omega⟩ (T - j) := by
  funext i
  obtain ⟨i, hi⟩ := i
  have hne : (⟨j, by omega⟩ : Fin (N + 1)) ≠ ⟨j + 1, by omega⟩ := by
    intro h
    have h2 : j = j + 1 := congrArg Fin.val h
    omega
  change hat (T - (i : ℝ)) = _
  by_cases hij : i = j
  · subst hij
    rw [seg_left hne (by linarith)]
    unfold hat
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_right (le_min zero_le_one (by linarith))
  · by_cases hij' : i = j + 1
    · subst hij'
      rw [seg_right hne (by linarith)]
      unfold hat
      have e : 2 - 2 * |T - ((j + 1 : ℕ) : ℝ)| = 2 * (T - j) := by
        rw [abs_of_nonpos (by push_cast; linarith)]
        push_cast
        ring
      rw [e]
      exact max_eq_right (le_min zero_le_one (by linarith))
    · have n1 : (⟨i, hi⟩ : Fin (N + 1)) ≠ ⟨j, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
      have n2 : (⟨i, hi⟩ : Fin (N + 1)) ≠ ⟨j + 1, by omega⟩ := fun h ↦
        hij' (congrArg Fin.val h)
      rw [seg_of_ne n1 n2]
      have e : 1 ≤ |T - (i : ℝ)| := by
        rcases Nat.lt_or_ge i j with h | h
        · have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          exact le_abs.2 (Or.inl (by linarith))
        · have h3 : j + 2 ≤ i := by omega
          have h2 : (j : ℝ) + 2 ≤ i := by exact_mod_cast h3
          exact le_abs.2 (Or.inr (by linarith))
      exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Between two times the polygon runs along an edge. -/
theorem poly_eq_seg {N j : ℕ} (hj : j < N) (a : ℕ → X) {T : ℝ} (h0 : (j : ℝ) ≤ T)
    (h1 : T ≤ j + 1) : poly N a T = seg (a j) (a (j + 1)) (T - j) :=
  (congrArg (pushLabel fun j : Fin (N + 1) ↦ a (j : ℕ)) (hat_eq_seg hj h0 h1)).trans
    (pushLabel_seg _ _ _ (by linarith) (by linarith))

theorem exists_step {N : ℕ} (hN : 0 < N) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ N) :
    ∃ j : ℕ, j < N ∧ (j : ℝ) ≤ T ∧ T ≤ j + 1 := by
  rcases h1.lt_or_eq with h | h
  · exact ⟨⌊T⌋₊, (Nat.floor_lt h0).2 h, Nat.floor_le h0, (Nat.lt_floor_add_one T).le⟩
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Nat.cast_add, Nat.cast_one] at h
    exact ⟨k, Nat.lt_succ_self k, by linarith, h.le⟩

theorem poly_natCast {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) (a : ℕ → X) :
    poly N a j = vert (a j) := by
  rcases hj.lt_or_eq with h | h
  · rw [poly_eq_seg h a le_rfl (by linarith), sub_self, seg_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    subst h
    have c : ((k + 1 : ℕ) : ℝ) = k + 1 := Nat.cast_succ k
    have e : ((k + 1 : ℕ) : ℝ) - k = 1 := by
      rw [c]
      ring
    rw [poly_eq_seg (Nat.lt_succ_self k) a (by linarith) (by linarith), e, seg_one]

theorem poly_zero {N : ℕ} (hN : 0 < N) (a : ℕ → X) : poly N a 0 = vert (a 0) := by
  have h := poly_natCast hN (Nat.zero_le N) a
  rwa [Nat.cast_zero] at h

/-- A map of vertices takes polygons to polygons. -/
theorem pushLabel_poly [Fintype X] (f : X → Y) {N : ℕ} (hN : 0 < N) {a : ℕ → X} {b : ℕ → Y}
    (hab : ∀ j, j ≤ N → f (a j) = b j) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ N) :
    pushLabel f (poly N a T) = poly N b T := by
  obtain ⟨j, hj, h2, h3⟩ := exists_step hN h0 h1
  rw [poly_eq_seg hj a h2 h3, poly_eq_seg hj b h2 h3,
    pushLabel_seg _ _ _ (by linarith) (by linarith), hab j hj.le, hab (j + 1) hj]

/-- The vertices `a 0, …, a (M - 1)` are different, `M` is at least `3`, and `a M = a 0`. -/
structure IsCycle (M : ℕ) (a : ℕ → X) : Prop where
  three_le : 3 ≤ M
  closed : a M = a 0
  inj : ∀ i j, i < M → j < M → a i = a j → i = j

namespace IsCycle

variable {M : ℕ} {a : ℕ → X} (h : IsCycle M a)

include h

theorem eq_succ {k l : ℕ} (hk : k < M) (hl : l < M) (hkl : a k = a (l + 1)) :
    k = l + 1 ∨ (k = 0 ∧ l + 1 = M) := by
  have h3 := h.three_le
  rcases Nat.lt_or_ge (l + 1) M with h2 | h2
  · exact Or.inl (h.inj k (l + 1) hk h2 hkl)
  · have h4 : l + 1 = M := by omega
    rw [h4, h.closed] at hkl
    exact Or.inr ⟨h.inj k 0 hk (by omega) hkl, h4⟩

theorem ne_succ {k : ℕ} (hk : k < M) : a k ≠ a (k + 1) := by
  intro h2
  have h3 := h.three_le
  have h4 := h.eq_succ hk hk h2
  omega

theorem seg_inj {i j : ℕ} (hi : i < M) (hj : j < M) {τ τ' : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1)
    (h0' : 0 ≤ τ') (h1' : τ' < 1)
    (he : seg (a i) (a (i + 1)) τ = seg (a j) (a (j + 1)) τ') : i = j ∧ τ = τ' := by
  have hp : ∀ {k : ℕ} {σ : ℝ}, k < M → σ < 1 → 0 < seg (a k) (a (k + 1)) σ (a k) := by
    intro k σ hk hσ
    rw [seg_left (h.ne_succ hk) hσ.le]
    exact lt_min zero_lt_one (by linarith)
  have e1 : a i = a j ∨ a i = a (j + 1) :=
    eq_or_eq_of_seg_pos (τ := τ') (by rw [← he]; exact hp hi h1)
  have e2 : a j = a i ∨ a j = a (i + 1) :=
    eq_or_eq_of_seg_pos (τ := τ) (by rw [he]; exact hp hj h1')
  have hij : i = j := by
    by_contra hne
    have h3 := h.three_le
    have m1 := h.eq_succ hi hj (e1.resolve_left fun h' ↦ hne (h.inj i j hi hj h'))
    have m2 := h.eq_succ hj hi (e2.resolve_left fun h' ↦ hne (h.inj j i hj hi h').symm)
    omega
  subst hij
  refine ⟨rfl, ?_⟩
  have v1 := congrFun he (a i)
  have v2 := congrFun he (a (i + 1))
  rw [seg_left (h.ne_succ hi) h1.le, seg_left (h.ne_succ hi) h1'.le] at v1
  rw [seg_right (h.ne_succ hi) h0, seg_right (h.ne_succ hi) h0'] at v2
  rcases le_total τ (1 / 2) with k | k <;> rcases le_total τ' (1 / 2) with k' | k'
  · rw [min_eq_right (by linarith : 2 * τ ≤ 1), min_eq_right (by linarith : 2 * τ' ≤ 1)] at v2
    linarith
  · rw [min_eq_left (by linarith : 1 ≤ 2 - 2 * τ),
      min_eq_right (by linarith : 2 - 2 * τ' ≤ 1)] at v1
    rw [min_eq_right (by linarith : 2 * τ ≤ 1), min_eq_left (by linarith : 1 ≤ 2 * τ')] at v2
    linarith
  · rw [min_eq_right (by linarith : 2 - 2 * τ ≤ 1),
      min_eq_left (by linarith : 1 ≤ 2 - 2 * τ')] at v1
    rw [min_eq_left (by linarith : 1 ≤ 2 * τ), min_eq_right (by linarith : 2 * τ' ≤ 1)] at v2
    linarith
  · rw [min_eq_right (by linarith : 2 - 2 * τ ≤ 1),
      min_eq_right (by linarith : 2 - 2 * τ' ≤ 1)] at v1
    linarith

/-- A closed polygon is injective up to its ends. -/
theorem poly_inj {N : ℕ} (hMN : M ≤ N) {T T' : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ M) (h0' : 0 ≤ T')
    (h1' : T' ≤ M) (he : poly N a T = poly N a T') :
    T = T' ∨ (T = 0 ∧ T' = M) ∨ (T = M ∧ T' = 0) := by
  have h3 := h.three_le
  have hN : 0 < N := by omega
  have hM : (0 : ℝ) < M := by
    have h4 : 0 < M := by omega
    exact_mod_cast h4
  have hc : poly N a M = poly N a 0 := by rw [poly_natCast hN hMN, poly_zero hN, h.closed]
  have key : ∀ {T T' : ℝ}, 0 ≤ T → T < M → 0 ≤ T' → T' < M → poly N a T = poly N a T' → T = T' := by
    intro T T' h0 h1 h0' h1' he
    have hi := (Nat.floor_lt h0).2 h1
    have hj := (Nat.floor_lt h0').2 h1'
    have hi0 := Nat.floor_le h0
    have hj0 := Nat.floor_le h0'
    have hi1 := Nat.lt_floor_add_one T
    have hj1 := Nat.lt_floor_add_one T'
    rw [poly_eq_seg (by omega) a hi0 hi1.le, poly_eq_seg (by omega) a hj0 hj1.le] at he
    obtain ⟨h5, h6⟩ := h.seg_inj hi hj (by linarith) (by linarith) (by linarith) (by linarith) he
    rw [h5] at h6
    linarith
  rcases h1.lt_or_eq with k | k <;> rcases h1'.lt_or_eq with k' | k'
  · exact Or.inl (key h0 k h0' k' he)
  · rw [k', hc] at he
    exact Or.inr (Or.inl ⟨key h0 k le_rfl hM he, k'⟩)
  · rw [k, hc] at he
    exact Or.inr (Or.inr ⟨k, (key le_rfl hM h0' k' he).symm⟩)
  · exact Or.inl (k.trans k'.symm)

end IsCycle

/-! ## Points of a complex -/

theorem seg_mem {V : Type} [Fintype V] {L : FinComplex V} {a b : V}
    (h : ∃ s ∈ L.faces, a ∈ s ∧ b ∈ s) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    seg a b τ ∈ L.space := by
  obtain ⟨s, hs, ha, hb⟩ := h
  refine ⟨seg_mem_Icc a b h0 h1, exists_seg_eq_one a b h0 h1, s, hs, fun v hv ↦ ?_⟩
  rcases eq_or_eq_of_seg_pos hv with rfl | rfl
  · exact ha
  · exact hb

theorem poly_mem {V : Type} [Fintype V] {L : FinComplex V} {N : ℕ} (hN : 0 < N) {a : ℕ → V}
    (h : ∀ j, j < N → ∃ s ∈ L.faces, a j ∈ s ∧ a (j + 1) ∈ s) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ N) :
    poly N a T ∈ L.space := by
  obtain ⟨j, hj, h2, h3⟩ := exists_step hN h0 h1
  rw [poly_eq_seg hj a h2 h3]
  exact seg_mem (h j hj) (by linarith) (by linarith)

end Polygon

/-! ## Words -/

section Word

variable {S : Type}

/-- The vertices that a word passes: three steps for every letter, and then it stays at the base
point `none`.  The loop of `s` is the triangle `none`, `(s, false)`, `(s, true)`. -/
def lab : List (S × Bool) → ℕ → Option (S × Bool)
  | [], _ => none
  | _ :: _, 0 => none
  | a :: _, 1 => some (a.1, !a.2)
  | a :: _, 2 => some (a.1, a.2)
  | _ :: w, j + 3 => lab w j

theorem lab_zero (w : List (S × Bool)) : lab w 0 = none := by
  cases w <;> rfl

theorem lab_of_le (w : List (S × Bool)) : ∀ j, 3 * w.length ≤ j → lab w j = none := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons a w ih =>
    intro j hj
    rw [List.length_cons] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    exact ih k (by omega)

/-- The first letter of a word. -/
theorem lab_head (a : S × Bool) (w : List (S × Bool)) {j : ℕ} (hj : j ≤ 3) :
    lab (a :: w) j = lab [a] j := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rfl
  · rfl
  · rfl
  · exact lab_zero w

/-- An inverse letter passes the vertices in the other order. -/
theorem lab_inv (s : S) {j : ℕ} (hj : j ≤ 3) : lab [(s, false)] j = lab [(s, true)] (3 - j) := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rfl

/-- Two vertices that follow each other on the loop of a letter, in one of the two orders, or the
base point twice. -/
def IsEdge (a b : Option (S × Bool)) : Prop :=
  (a = none ∧ b = none) ∨ ∃ (s : S) (ε : Bool) (j : ℕ), j < 3 ∧ a = lab [(s, ε)] j ∧
    b = lab [(s, ε)] (j + 1)

theorem isEdge_lab (w : List (S × Bool)) : ∀ j, IsEdge (lab w j) (lab w (j + 1)) := by
  induction w with
  | nil => exact fun _ ↦ Or.inl ⟨rfl, rfl⟩
  | cons a w ih =>
    intro j
    rcases Nat.lt_or_ge j 3 with h | h
    · exact Or.inr ⟨a.1, a.2, j, h, lab_head a w h.le, lab_head a w h⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      exact ih k

theorem isCycle_lab (s : S) : IsCycle 3 (lab [(s, true)]) where
  three_le := le_rfl
  closed := rfl
  inj := by
    intro i j hi hj h
    have h01 : lab [(s, true)] 0 ≠ lab [(s, true)] 1 := fun h ↦
      Option.some_ne_none (s, false) h.symm
    have h02 : lab [(s, true)] 0 ≠ lab [(s, true)] 2 := fun h ↦
      Option.some_ne_none (s, true) h.symm
    have h12 : lab [(s, true)] 1 ≠ lab [(s, true)] 2 := by
      intro h
      have h2 : (some (s, false) : Option (S × Bool)) = some (s, true) := h
      have h3 : false = true := congrArg Prod.snd (Option.some.inj h2)
      exact Bool.false_ne_true h3
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rfl
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h.symm h01
    · rfl
    · exact absurd h h12
    · exact absurd h.symm h02
    · exact absurd h.symm h12
    · rfl

/-- The path `t ↦ L * t`. -/
def line (L : ℝ) : Path (0 : ℝ) L where
  toFun t := L * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := mul_zero L
  target' := mul_one L

/-- The times at which the loop of a word is on its polygon: every letter takes three steps, in half
of the time that is left. -/
def time : List (S × Bool) → ∀ L : ℝ, Path (0 : ℝ) L
  | [], L => line L
  | _ :: w, L => (line 3).trans
      (((time w (L - 3)).map (f := fun x : ℝ ↦ 3 + x) (by fun_prop)).cast
        (by change (3 : ℝ) = 3 + 0; ring) (by change L = 3 + (L - 3); ring))

theorem time_nil (L : ℝ) (t : I) : time ([] : List (S × Bool)) L t = L * t := rfl

theorem time_cons_of_le (a : S × Bool) (w : List (S × Bool)) (L : ℝ) {t : I}
    (h : (t : ℝ) ≤ 1 / 2) : time (a :: w) L t = 3 * (2 * t) := by
  change ((line 3).trans _) t = _
  rw [Path.trans_apply, dif_pos h]
  rfl

theorem time_cons_of_gt (a : S × Bool) (w : List (S × Bool)) (L : ℝ) {t : I}
    (h : ¬ (t : ℝ) ≤ 1 / 2) : time (a :: w) L t = 3 + time w (L - 3)
      ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ := by
  change ((line 3).trans _) t = _
  rw [Path.trans_apply, dif_neg h]
  rfl

theorem strictMono_time (w : List (S × Bool)) :
    ∀ L : ℝ, 3 * (w.length : ℝ) < L → StrictMono (time w L) := by
  induction w with
  | nil =>
    intro L hL s t hst
    have hL' : 0 < L := by
      rw [List.length_nil, Nat.cast_zero, mul_zero] at hL
      exact hL
    have hst' : (s : ℝ) < t := hst
    change L * (s : ℝ) < L * (t : ℝ)
    exact mul_lt_mul_of_pos_left hst' hL'
  | cons a w ih =>
    intro L hL s t hst
    have hst' : (s : ℝ) < t := hst
    have hm := ih (L - 3) (by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hL
      linarith)
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [time_cons_of_le a w L h, time_cons_of_le a w L (hst'.le.trans h)]
      linarith
    · have h2 := not_le.1 h
      rw [time_cons_of_gt a w L h]
      by_cases k : (s : ℝ) ≤ 1 / 2
      · rw [time_cons_of_le a w L k]
        have h3 : (0 : I) < ⟨2 * t - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨h2.le, t.2.2⟩⟩ := by
          change (0 : ℝ) < 2 * t - 1
          linarith
        have h4 := hm h3
        rw [(time w (L - 3)).source] at h4
        linarith
      · have k2 := not_le.1 k
        rw [time_cons_of_gt a w L k]
        have h3 : (⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨k2.le, s.2.2⟩⟩ : I) <
            ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨h2.le, t.2.2⟩⟩ := by
          change 2 * (s : ℝ) - 1 < 2 * t - 1
          linarith
        have h4 := hm h3
        linarith

theorem time_mem {w : List (S × Bool)} {L : ℝ} (hL : 3 * (w.length : ℝ) < L) (t : I) :
    0 ≤ time w L t ∧ time w L t ≤ L := by
  have hm := (strictMono_time w L hL).monotone
  constructor
  · have h2 : time w L 0 ≤ time w L t := hm (show (0 : I) ≤ t from t.2.1)
    rwa [(time w L).source] at h2
  · have h2 : time w L t ≤ time w L 1 := hm (show t ≤ (1 : I) from t.2.2)
    rwa [(time w L).target] at h2

theorem exists_time_eq (w : List (S × Bool)) {L T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ L) :
    ∃ t, time w L t = T := by
  have h : T ∈ Set.range (time w L) := by
    refine mem_range_of_exists_le_of_exists_ge (time w L).continuous ⟨0, ?_⟩ ⟨1, ?_⟩
    · rw [(time w L).source]
      exact h0
    · rw [(time w L).target]
      exact h1
  exact h

end Word

/-! ## The wedge of circles as a complex -/

section Wedge

variable {S : Type} [Fintype S]

/-- One triangle, without its inside, for every letter; all have the vertex `none` in common. -/
def wedgeComplex (S : Type) : FinComplex (Option (S × Bool)) where
  faces := {A | ∃ a b, IsEdge a b ∧ ∀ v ∈ A, v = a ∨ v = b}
  down_closed := by
    rintro A B ⟨a, b, hab, hA⟩ hBA
    exact ⟨a, b, hab, fun v hv ↦ hA v (hBA hv)⟩
  singleton_mem := by
    intro v
    match v with
    | none => exact ⟨none, none, Or.inl ⟨rfl, rfl⟩, fun u hu ↦ Or.inl (Finset.mem_singleton.1 hu)⟩
    | some (s, false) =>
      exact ⟨_, _, isEdge_lab [(s, true)] 1, fun u hu ↦ Or.inl (Finset.mem_singleton.1 hu)⟩
    | some (s, true) =>
      exact ⟨_, _, isEdge_lab [(s, true)] 1, fun u hu ↦ Or.inr (Finset.mem_singleton.1 hu)⟩

theorem exists_face_of_isEdge {a b : Option (S × Bool)} (h : IsEdge a b) :
    ∃ A ∈ (wedgeComplex S).faces, a ∈ A ∧ b ∈ A := by
  refine ⟨{a, b}, ⟨a, b, h, fun v hv ↦ ?_⟩, by simp, by simp⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hv
  exact hv

theorem lab_mem {N : ℕ} (hN : 0 < N) (w : List (S × Bool)) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ N) :
    poly N (lab w) T ∈ (wedgeComplex S).space :=
  poly_mem hN (fun j _ ↦ exists_face_of_isEdge (isEdge_lab w j)) h0 h1

theorem vert_none_mem : vert none ∈ (wedgeComplex S).space := by
  have h := seg_mem (L := wedgeComplex S) (a := none) (b := none) (τ := 0)
    (exists_face_of_isEdge (Or.inl ⟨rfl, rfl⟩)) le_rfl zero_le_one
  rwa [seg_self] at h

/-- The base point. -/
def basePt (S : Type) [Fintype S] : (wedgeComplex S).space := ⟨vert none, vert_none_mem⟩

variable {N : ℕ} (hN : 3 ≤ N)

include hN

theorem three_mul_mem (t : I) : 0 ≤ 3 * (t : ℝ) ∧ 3 * (t : ℝ) ≤ N := by
  have h1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · linarith [t.2.1]
  · linarith [t.2.2]

/-- The loop of a letter in the complex. -/
def loopK (s : S) : Path (basePt S) (basePt S) where
  toFun t := ⟨poly N (lab [(s, true)]) (3 * (t : ℝ)),
    lab_mem (by omega) _ (three_mul_mem hN t).1 (three_mul_mem hN t).2⟩
  continuous_toFun :=
    ((continuous_poly N _).comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
  source' := Subtype.ext (by
    change poly N (lab [(s, true)]) (3 * 0) = vert none
    rw [mul_zero, poly_zero (by omega)]
    rfl)
  target' := Subtype.ext (by
    change poly N (lab [(s, true)]) (3 * 1) = vert none
    have h := poly_natCast (by omega) hN (lab [(s, true)])
    rw [Nat.cast_ofNat] at h
    rw [mul_one, h]
    rfl)

theorem letterPath_val (a : S × Bool) (w : List (S × Bool)) (t : I) :
    (letterPath (loopK hN) a t).1 = poly N (lab (a :: w)) (3 * (t : ℝ)) := by
  have h0 : (0 : ℝ) ≤ 3 * (t : ℝ) := by linarith [t.2.1]
  have h1 : 3 * (t : ℝ) ≤ ((3 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat]
    linarith [t.2.2]
  obtain ⟨j, hj, h2, h3⟩ := exists_step (by norm_num) h0 h1
  rw [poly_eq_seg (by omega) _ h2 h3, lab_head a w hj.le, lab_head a w hj]
  obtain ⟨s, _ | _⟩ := a
  · change poly N (lab [(s, true)]) (3 * (1 - (t : ℝ))) = _
    have e : ((2 - j : ℕ) : ℝ) = 2 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have e1 : 3 - j = (2 - j) + 1 := by omega
    have e2 : 3 - (j + 1) = 2 - j := by omega
    have e3 : 3 * (1 - (t : ℝ)) - ((2 - j : ℕ) : ℝ) = 1 - (3 * (t : ℝ) - j) := by
      rw [e]
      ring
    rw [poly_eq_seg (j := 2 - j) (by omega) _ (by rw [e]; linarith) (by rw [e]; linarith), e3,
      seg_symm, lab_inv s hj.le, lab_inv s hj, e1, e2]
  · change poly N (lab [(s, true)]) (3 * (t : ℝ)) = _
    rw [poly_eq_seg (by omega) _ h2 h3]

/-- The loop of a word is its polygon, run through at the times `time w L`. -/
theorem wordPath_val (w : List (S × Bool)) : ∀ L : ℝ, 3 * (w.length : ℝ) < L → L ≤ N → ∀ t : I,
    (wordPath (loopK hN) w t).1 = poly N (lab w) (time w L t) := by
  induction w with
  | nil =>
    intro L hL hLN t
    have h1 := time_mem hL t
    obtain ⟨j, hj, h2, h3⟩ := exists_step (by omega) h1.1 (h1.2.trans hLN)
    rw [poly_eq_seg hj _ h2 h3]
    exact (seg_self none _).symm
  | cons a w ih =>
    intro L hL hLN t
    have hL' : 3 * (w.length : ℝ) < L - 3 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hL
      linarith
    rw [wordPath_cons, Path.trans_apply]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h, time_cons_of_le a w L h]
      exact letterPath_val hN a w _
    · rw [dif_neg h, time_cons_of_gt a w L h, ih (L - 3) hL' (by linarith)]
      have key : ∀ t' : I, poly N (lab w) (time w (L - 3) t') =
          poly N (lab (a :: w)) (3 + time w (L - 3) t') := by
        intro t'
        have h1 := time_mem hL' t'
        have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
        have hN3 : 3 < N := by
          have h4 : (3 : ℝ) < N := by linarith
          exact_mod_cast h4
        have h5 : ((N - 3 : ℕ) : ℝ) = N - 3 := by
          rw [Nat.cast_sub hN, Nat.cast_ofNat]
        obtain ⟨j, hj, h2, h3⟩ := exists_step (N := N - 3) (by omega) h1.1
          (by rw [h5]; linarith)
        have e : ((j + 3 : ℕ) : ℝ) = j + 3 := by
          rw [Nat.cast_add, Nat.cast_ofNat]
        have e2 : 3 + time w (L - 3) t' - ((j + 3 : ℕ) : ℝ) = time w (L - 3) t' - j := by
          rw [e]
          ring
        rw [poly_eq_seg (by omega) _ h2 h3,
          poly_eq_seg (j := j + 3) (by omega) (lab (a :: w)) (by rw [e]; linarith)
            (by rw [e]; linarith), e2]
        rfl
      exact key _

theorem loopK_eq_base {s : S} {t : I} (h : loopK hN s t = basePt S) : t = 0 ∨ t = 1 := by
  have h1 : poly N (lab [(s, true)]) (3 * (t : ℝ)) = poly N (lab [(s, true)]) 0 := by
    rw [poly_zero (by omega)]
    exact congrArg Subtype.val h
  have h3 : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  rcases (isCycle_lab s).poly_inj hN (by linarith [t.2.1]) (by rw [h3]; linarith [t.2.2]) le_rfl
    (by rw [h3]; norm_num) h1 with h2 | ⟨h2, h4⟩ | ⟨h2, h4⟩
  · exact Or.inl (Subtype.ext (by change (t : ℝ) = 0; linarith))
  · rw [h3] at h4
    norm_num at h4
  · rw [h3] at h2
    exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))

theorem loopK_val_of_ne {s s' : S} (h : s' ≠ s) (ε : Bool) (t : I) :
    (loopK hN s t).1 (some (s', ε)) = 0 := by
  have h3 : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  obtain ⟨j, hj, h1, h2⟩ := exists_step (N := 3) (T := 3 * (t : ℝ)) (by norm_num)
    (by linarith [t.2.1]) (by rw [h3]; linarith [t.2.2])
  have hl : ∀ i, i ≤ 3 → some (s', ε) ≠ lab [(s, true)] i := by
    intro i hi hi'
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact Option.some_ne_none (s', ε) hi'
    · have h4 : (some (s', ε) : Option (S × Bool)) = some (s, false) := hi'
      exact h (congrArg Prod.fst (Option.some.inj h4))
    · have h4 : (some (s', ε) : Option (S × Bool)) = some (s, true) := hi'
      exact h (congrArg Prod.fst (Option.some.inj h4))
    · exact Option.some_ne_none (s', ε) hi'
  change poly N (lab [(s, true)]) (3 * (t : ℝ)) (some (s', ε)) = 0
  rw [poly_eq_seg (by omega) _ h1 h2]
  exact seg_of_ne (hl j hj.le) (hl (j + 1) hj) _

/-- Two loops meet in the base point only. -/
theorem loopK_eq_loopK {s s' : S} {t t' : I} (h : loopK hN s t = loopK hN s' t') :
    (s = s' ∧ t = t') ∨ (loopK hN s t = basePt S ∧ loopK hN s' t' = basePt S) := by
  by_cases hs : s = s'
  · subst hs
    have h3 : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
    have h1 : poly N (lab [(s, true)]) (3 * (t : ℝ)) = poly N (lab [(s, true)]) (3 * (t' : ℝ)) :=
      congrArg Subtype.val h
    rcases (isCycle_lab s).poly_inj hN (by linarith [t.2.1]) (by rw [h3]; linarith [t.2.2])
      (by linarith [t'.2.1]) (by rw [h3]; linarith [t'.2.2]) h1 with h2 | ⟨h2, h4⟩ | ⟨h2, h4⟩
    · exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
    · have h5 : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
      right
      rw [← h, h5]
      exact ⟨(loopK hN s).source, (loopK hN s).source⟩
    · have h5 : t' = 0 := Subtype.ext (by change (t' : ℝ) = 0; linarith)
      right
      rw [h, h5]
      exact ⟨(loopK hN s).source, (loopK hN s).source⟩
  · have h1 : loopK hN s t = basePt S := by
      have h2 : ∀ v, v ≠ none → (loopK hN s t).1 v = 0 := by
        intro v hv
        match v with
        | none => exact absurd rfl hv
        | some (s'', ε) =>
          by_cases h3 : s'' = s
          · rw [h]
            exact loopK_val_of_ne hN (fun h4 ↦ hs (h3.symm.trans h4)) ε t'
          · exact loopK_val_of_ne hN h3 ε t
      obtain ⟨-, ⟨v, hv⟩, -⟩ := (loopK hN s t).2
      refine Subtype.ext (funext fun u ↦ ?_)
      change (loopK hN s t).1 u = vert none u
      unfold vert
      split_ifs with hu
      · have h4 : v = none := by
          by_contra h5
          rw [h2 v h5] at hv
          exact zero_ne_one hv
        rw [hu, ← h4]
        exact hv
      · exact h2 u hu
    exact Or.inr ⟨h1, h.symm.trans h1⟩

/-- The map from the wedge of circles to the complex. -/
def wedgeMap : C(Wedge S, (wedgeComplex S).space) := Wedge.out (loopK hN)

theorem wedgeMap_pt : wedgeMap hN (Wedge.pt S) = basePt S := rfl

theorem wedgeMap_loop (s : S) (t : I) : wedgeMap hN (Wedge.loop s t) = loopK hN s t := rfl

omit hN in
theorem wedge_cases (x : Wedge S) : x = Wedge.pt S ∨ ∃ s t, x = Wedge.loop s t := by
  obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := x
  · exact Or.inl rfl
  · exact Or.inr ⟨s, t, rfl⟩

omit hN in
theorem loop_of_end {s : S} {t : I} (h : t = 0 ∨ t = 1) : Wedge.loop s t = Wedge.pt S := by
  rcases h with rfl | rfl
  · exact (Wedge.loop s).source
  · exact (Wedge.loop s).target

theorem wedgeMap_injective : Function.Injective (wedgeMap (S := S) hN) := by
  intro x x' h
  rcases wedge_cases x with rfl | ⟨s, t, rfl⟩ <;> rcases wedge_cases x' with rfl | ⟨s', t', rfl⟩
  · rfl
  · exact (loop_of_end (loopK_eq_base hN h.symm)).symm
  · exact loop_of_end (loopK_eq_base hN h)
  · rcases loopK_eq_loopK hN h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exact (loop_of_end (loopK_eq_base hN h1)).trans (loop_of_end (loopK_eq_base hN h2)).symm

theorem wedgeMap_surjective : Function.Surjective (wedgeMap (S := S) hN) := by
  rintro ⟨x, h0, h1, A, ⟨a, b, hab, hA⟩, hx⟩
  obtain ⟨τ, t0, t1, rfl⟩ := exists_eq_seg h0 h1 fun v hv ↦ hA v (hx v hv)
  rcases hab with ⟨rfl, rfl⟩ | ⟨s, ε, j, hj, rfl, rfl⟩
  · exact ⟨Wedge.pt S, Subtype.ext (seg_self none τ).symm⟩
  · have hj3 : (j : ℝ) + 1 ≤ 3 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    let t : I := ⟨(j + τ) / 3, by linarith, by linarith⟩
    have ht : 3 * (t : ℝ) = j + τ := by
      change 3 * (((j : ℝ) + τ) / 3) = j + τ
      ring
    have h2 : (letterPath (loopK hN) (s, ε) t).1 =
        seg (lab [(s, ε)] j) (lab [(s, ε)] (j + 1)) τ := by
      rw [letterPath_val hN (s, ε) [] t, ht,
        poly_eq_seg (j := j) (by omega) _ (by linarith) (by linarith),
        add_sub_cancel_left]
    obtain _ | _ := ε
    · exact ⟨Wedge.loop s (σ t), Subtype.ext h2⟩
    · exact ⟨Wedge.loop s t, Subtype.ext h2⟩

/-- The wedge of circles is homeomorphic to the complex of triangles. -/
def wedgeHomeo : Wedge S ≃ₜ (wedgeComplex S).space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (wedgeMap hN) ⟨wedgeMap_injective hN, wedgeMap_surjective hN⟩)
    (wedgeMap hN).continuous

theorem wedgeHomeo_apply (x : Wedge S) : wedgeHomeo hN x = wedgeMap hN x := rfl

theorem wedgeHomeo_wordPath (w : List (S × Bool)) (t : I) :
    wedgeHomeo hN (wordPath Wedge.loop w t) = wordPath (loopK hN) w t :=
  wordPath_map (f := wedgeHomeo hN) rfl (fun _ _ ↦ rfl) w t

end Wedge

end Triang

end

end GroupApproximation.HopfDegreeOne

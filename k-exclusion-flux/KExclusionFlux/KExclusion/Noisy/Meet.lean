/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Fare

/-!
# Where two families of ways meet, there is a gain, or both come almost as fast as possible

Two families of ways start with the prices `A` and `B`.  Rings follow, and then both families have a
best way to the same place `y`.

* `exists_firstMeeting`: if their best ways to `y` do not meet at the start, then there is a first
  ring after which they do (`FirstMeeting`), at a place `z`.
* `Families`: all differences of prices are whole numbers, up to a constant (`a + b` is a whole
  number).  So `A - B` jumps at least by one on both sides of `z` (`FirstMeeting.right`,
  `FirstMeeting.left`), and before the meeting the best ways of the two families to `z` are on
  different sides of the border, for all handicaps that are near to the difference at `y`
  (`FirstMeeting.first_le`, `FirstMeeting.le_second`).
* `FirstMeeting.gain_first`, `FirstMeeting.gain_second`: let the second family have a handicap `c`
  that is a little larger (smaller) than the difference of the prices at `y`.  Let no fresh clock
  ring during the rings `r` before the meeting.  Then the price at `y` in the new picture is smaller
  by `G`, unless the second (first) family comes to `z` during this time at a price that is almost
  the price of its steps.

*Credits.*  See `KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

open Growth Growth.Rings

variable {a b : ℝ} {s : Finset ℤ} {m : ℕ} {A B : ℤ → ℝ} {y z q : ℤ}

/-! ### The first meeting -/

/-- The best ways of both families to `y` meet at `z` right after the ring `k`, but nowhere at an
earlier time.  The rings before `k` are `l₁`, and those after it are `l₂`. -/
structure FirstMeeting (a b : ℝ) (A B : ℤ → ℝ) (l₁ : List (↥s ⊕ Fin m)) (k : ↥s ⊕ Fin m)
    (l₂ : List (↥s ⊕ Fin m)) (z y : ℤ) : Prop where
  meets : Meets a b (oldRun a b (l₁ ++ [k]) A) (oldRun a b (l₁ ++ [k]) B) l₂ z y
  first : ∀ p r, l₁ = p ++ r → ∀ q,
    ¬ Meets a b (oldRun a b p A) (oldRun a b p B) (r ++ k :: l₂) q y

theorem oldRun_concat (a b : ℝ) (l : List (↥s ⊕ Fin m)) (k : ↥s ⊕ Fin m) (A : ℤ → ℝ) :
    oldRun a b (l ++ [k]) A = oldMove a b k (oldRun a b l A) :=
  oldRun_append a b l [k] A

theorem append_ring {α : Type*} (l : List α) (k : α) (l₂ : List α) :
    l ++ k :: l₂ = l ++ [k] ++ l₂ :=
  (List.append_assoc l [k] l₂).symm

theorem oldRun_middle (a b : ℝ) (l : List (↥s ⊕ Fin m)) (k : ↥s ⊕ Fin m)
    (l₂ : List (↥s ⊕ Fin m)) (A : ℤ → ℝ) :
    oldRun a b (l ++ k :: l₂) A = oldRun a b l₂ (oldRun a b (l ++ [k]) A) := by
  rw [append_ring l k l₂, oldRun_append a b (l ++ [k]) l₂]

theorem meets_end (a b : ℝ) (A B : ℤ → ℝ) (s : Finset ℤ) (m : ℕ) (y : ℤ) :
    Meets a b A B ([] : List (↥s ⊕ Fin m)) y y := by
  have h : ∀ C : ℤ → ℝ, C y + fare a b ([] : List (↥s ⊕ Fin m)) y y = C y := fun C ↦ by
    rw [fare_nil_self, add_zero]
  exact ⟨h A, h B⟩

/-- **There is a first meeting**, unless the best ways meet already at the start. -/
theorem exists_firstMeeting (a b : ℝ) (y : ℤ) (l : List (↥s ⊕ Fin m)) : ∀ A B : ℤ → ℝ,
    (∃ z, Meets a b A B l z y) ∨
      ∃ l₁ k l₂ z, l = l₁ ++ k :: l₂ ∧ FirstMeeting a b A B l₁ k l₂ z y := by
  induction l with
  | nil => exact fun A B ↦ Or.inl ⟨y, meets_end a b A B s m y⟩
  | cons k l ih =>
    intro A B
    by_cases h : ∃ z, Meets a b A B (k :: l) z y
    · exact Or.inl h
    refine Or.inr ?_
    rcases ih (oldMove a b k A) (oldMove a b k B) with ⟨z, hz⟩ | ⟨l₁, k', l₂, z, e, hz⟩
    · refine ⟨[], k, l, z, rfl, hz, fun p r e q hq ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
      exact h ⟨q, hq⟩
    · refine ⟨k :: l₁, k', l₂, z, by rw [e, List.cons_append], hz.meets, fun p r e' q hq ↦ ?_⟩
      rcases p with _ | ⟨k₀, p⟩
      · rw [List.nil_append] at e'
        rw [← e', List.cons_append, ← e] at hq
        exact h ⟨q, hq⟩
      · rw [List.cons_append] at e'
        obtain ⟨rfl, e''⟩ := List.cons_eq_cons.1 e'
        exact hz.first p r e'' q hq

/-! ### Differences are whole numbers -/

/-- Up to a line with the slope `a`, all prices are `r` plus a whole number. -/
def OnGrid (a r : ℝ) (A : ℤ → ℝ) : Prop :=
  ∀ z : ℤ, ∃ n : ℤ, A z = r + a * (z : ℝ) + (n : ℝ)

theorem OnGrid.oldMove {r : ℝ} (hK : ∃ n : ℤ, a + b = (n : ℝ)) (h : OnGrid a r A)
    (k : ↥s ⊕ Fin m) : OnGrid a r (oldMove a b k A) := by
  rcases k with i | j
  · intro z
    change ∃ n : ℤ, pay a b i A z = r + a * (z : ℝ) + (n : ℝ)
    rcases eq_or_ne z i with hz | hz
    · rw [hz, pay_same]
      rcases paid_cases a b i A with e | e | e
      · obtain ⟨n, hn⟩ := h i
        refine ⟨n + 1, ?_⟩
        rw [e, hn]
        push_cast
        ring
      · obtain ⟨n, hn⟩ := h ((i : ℤ) - 1)
        refine ⟨n, ?_⟩
        rw [e, hn]
        push_cast
        ring
      · obtain ⟨n, hn⟩ := h ((i : ℤ) + 1)
        obtain ⟨k, hk⟩ := hK
        refine ⟨n + k, ?_⟩
        rw [e, hn]
        push_cast
        linarith
    · rw [pay_of_ne a b hz]
      exact h z
  · exact h

theorem OnGrid.oldRun {r : ℝ} (hK : ∃ n : ℤ, a + b = (n : ℝ)) (h : OnGrid a r A)
    (l : List (↥s ⊕ Fin m)) : OnGrid a r (oldRun a b l A) := by
  induction l generalizing A with
  | nil => exact h
  | cons k l ih => exact ih (OnGrid.oldMove hK h k)

theorem onGrid_startAt (hK : ∃ n : ℤ, a + b = (n : ℝ)) (z₀ : ℤ) (p : ℝ) :
    OnGrid a (p - a * (z₀ : ℝ)) (startAt a b z₀ p) := by
  intro z
  unfold startAt
  rcases max_choice (a * ((z : ℝ) - z₀)) (b * ((z₀ : ℝ) - z)) with e | e
  · refine ⟨0, ?_⟩
    rw [e, Int.cast_zero]
    ring
  · obtain ⟨k, hk⟩ := hK
    refine ⟨k * (z₀ - z), ?_⟩
    rw [e, Int.cast_mul, Int.cast_sub, ← hk]
    ring

/-- If two numbers differ by a whole number, and one is larger, then it is larger by one. -/
theorem add_one_le_of_lt {u v : ℝ} (h : ∃ n : ℤ, v = u + (n : ℝ)) (huv : u < v) : u + 1 ≤ v := by
  obtain ⟨n, hn⟩ := h
  have h1 : (0 : ℝ) < n := by linarith
  have h2 : (0 : ℤ) < n := Int.cast_pos.1 h1
  have h3 : ((1 : ℤ) : ℝ) ≤ n := Int.cast_le.2 (by omega)
  rw [Int.cast_one] at h3
  linarith

/-- The prices of two families: they are fair, best ways do not cross, and the differences are whole
numbers up to a constant. -/
structure Families (a b : ℝ) (A B : ℤ → ℝ) : Prop where
  whole : ∃ n : ℤ, a + b = (n : ℝ)
  fair₁ : Fair a b A
  fair₂ : Fair a b B
  mono : Monotone fun z ↦ A z - B z
  grid₁ : ∃ r, OnGrid a r A
  grid₂ : ∃ r, OnGrid a r B

/-- After more rings the prices of the two families differ by the same amount as at any other place
at the start, up to a whole number. -/
theorem Families.sub_whole (hF : Families a b A B) (l l' : List (↥s ⊕ Fin m)) (z z' : ℤ) :
    ∃ n : ℤ, oldRun a b l A z - oldRun a b l B z =
      oldRun a b l' A z' - oldRun a b l' B z' + (n : ℝ) := by
  obtain ⟨r, hr⟩ := hF.grid₁
  obtain ⟨r', hr'⟩ := hF.grid₂
  obtain ⟨n₁, h1⟩ := OnGrid.oldRun hF.whole hr l z
  obtain ⟨n₂, h2⟩ := OnGrid.oldRun hF.whole hr' l z
  obtain ⟨n₃, h3⟩ := OnGrid.oldRun hF.whole hr l' z'
  obtain ⟨n₄, h4⟩ := OnGrid.oldRun hF.whole hr' l' z'
  refine ⟨n₁ - n₂ - n₃ + n₄, ?_⟩
  rw [h1, h2, h3, h4]
  push_cast
  ring

theorem monotone_oldRun_sub (h : Monotone fun z ↦ A z - B z) (a b : ℝ)
    (l : List (↥s ⊕ Fin m)) : Monotone fun z ↦ oldRun a b l A z - oldRun a b l B z := by
  induction l generalizing A B with
  | nil => exact h
  | cons k l ih =>
    have h1 : Monotone fun z ↦ oldMove a b k A z - oldMove a b k B z := by
      rcases k with i | j
      · exact pay_sub_mono h a b i
      · exact h
    exact ih h1

/-- Two families that start at the places `0` and `l`. -/
theorem families_startAt (hK : ∃ n : ℤ, a + b = (n : ℝ)) (hab : 0 ≤ a + b) {l : ℤ} (hl : 0 ≤ l)
    (h : 0 < (a + b) * (l : ℝ)) : Families a b (startAt a b 0 0) (startAt a b l 0) := by
  have h1 : Monotone fun z ↦ startAt a b 0 0 z - startAt a b l (a * (l : ℝ)) z :=
    (good_start (lo := 0) (hi := l) hab hl le_rfl le_rfl (c := a * (l : ℝ)) (by linarith) le_rfl
      0).mono
  have h2 : Monotone fun z ↦ startAt a b 0 0 z - startAt a b l 0 z := by
    intro z z' hz
    have h3 : startAt a b 0 0 z - startAt a b l (a * (l : ℝ)) z ≤
        startAt a b 0 0 z' - startAt a b l (a * (l : ℝ)) z' := h1 hz
    simp only [startAt_add a b l (a * (l : ℝ))] at h3
    have h4 : startAt a b 0 0 z - startAt a b l 0 z ≤ startAt a b 0 0 z' - startAt a b l 0 z' := by
      linarith
    exact h4
  exact ⟨hK, fair_startAt hab 0 0, fair_startAt hab l 0, h2, ⟨_, onGrid_startAt hK 0 0⟩,
    ⟨_, onGrid_startAt hK l 0⟩⟩

/-! ### Around the meeting -/

section Around

variable {p r l₂ : List (↥s ⊕ Fin m)} {k : ↥s ⊕ Fin m}

theorem oldRun_split (a b : ℝ) (p r : List (↥s ⊕ Fin m)) (k : ↥s ⊕ Fin m) (A : ℤ → ℝ) :
    oldRun a b (r ++ [k]) (oldRun a b p A) = oldRun a b (p ++ r ++ [k]) A := by
  rw [List.append_assoc, oldRun_append a b p]

theorem FirstMeeting.meets' (h : FirstMeeting a b A B (p ++ r) k l₂ z y) :
    Meets a b (oldRun a b (r ++ [k]) (oldRun a b p A)) (oldRun a b (r ++ [k]) (oldRun a b p B))
      l₂ z y := by
  rw [oldRun_split, oldRun_split]
  exact h.meets

theorem FirstMeeting.first' (h : FirstMeeting a b A B (p ++ r) k l₂ z y) (q : ℤ) :
    ¬ Meets a b (oldRun a b p A) (oldRun a b p B) (r ++ [k] ++ l₂) q y := by
  rw [List.append_assoc]
  exact h.first p r rfl q

/-- The difference of the prices where the families meet is that at the end. -/
theorem FirstMeeting.sub_eq (h : FirstMeeting a b A B (p ++ r) k l₂ z y) :
    oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z =
      oldRun a b (p ++ r ++ k :: l₂) A y - oldRun a b (p ++ r ++ k :: l₂) B y := by
  rw [oldRun_middle a b (p ++ r) k l₂ A, oldRun_middle a b (p ++ r) k l₂ B]
  exact h.meets.sub_eq

/-- **Before the meeting the second family is at places where the difference is larger.** -/
theorem FirstMeeting.le_second (h : FirstMeeting a b A B (p ++ r) k l₂ z y)
    (hF : Families a b A B) (hab : 0 ≤ a + b)
    (hq : oldRun a b p B q + fare a b (r ++ [k]) q z = oldRun a b (p ++ r ++ [k]) B z) :
    oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z + 1 ≤
      oldRun a b p A q - oldRun a b p B q := by
  refine add_one_le_of_lt (hF.sub_whole _ _ _ _) ?_
  have h1 := h.meets'.second_lt hab (Fair.oldRun hF.fair₁ p) (Fair.oldRun hF.fair₂ p) h.first'
    (q := q) (by rw [oldRun_split]; exact hq)
  rwa [oldRun_split, oldRun_split] at h1

/-- **Before the meeting the first family is at places where the difference is smaller.** -/
theorem FirstMeeting.first_le (h : FirstMeeting a b A B (p ++ r) k l₂ z y)
    (hF : Families a b A B) (hab : 0 ≤ a + b)
    (hq : oldRun a b p A q + fare a b (r ++ [k]) q z = oldRun a b (p ++ r ++ [k]) A z) :
    oldRun a b p A q - oldRun a b p B q + 1 ≤
      oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z := by
  refine add_one_le_of_lt (hF.sub_whole _ _ _ _) ?_
  have h1 := h.meets'.first_lt hab (Fair.oldRun hF.fair₁ p) (Fair.oldRun hF.fair₂ p) h.first'
    (q := q) (by rw [oldRun_split]; exact hq)
  rwa [oldRun_split, oldRun_split] at h1

theorem FirstMeeting.last_ring (h : FirstMeeting a b A B (p ++ r) k l₂ z y)
    (hF : Families a b A B) (hab : 0 ≤ a + b) :
    (∃ i : ↥s, k = Sum.inl i ∧ (i : ℤ) = z) ∧
      oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z <
        oldRun a b (p ++ r ++ [k]) A (z + 1) - oldRun a b (p ++ r ++ [k]) B (z + 1) ∧
      oldRun a b (p ++ r ++ [k]) A (z - 1) - oldRun a b (p ++ r ++ [k]) B (z - 1) <
        oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z := by
  have h1 := h.meets
  rw [oldRun_concat, oldRun_concat] at h1
  rw [oldRun_concat, oldRun_concat]
  exact h1.last_ring hab (Fair.oldRun hF.fair₁ (p ++ r)) (Fair.oldRun hF.fair₂ (p ++ r))
    (monotone_oldRun_sub hF.mono a b (p ++ r)) (h.first (p ++ r) [] (List.append_nil _).symm)

/-- To the right of the meeting the difference is larger, by one at least. -/
theorem FirstMeeting.right (h : FirstMeeting a b A B (p ++ r) k l₂ z y) (hF : Families a b A B)
    (hab : 0 ≤ a + b) :
    oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z + 1 ≤
      oldRun a b (p ++ r ++ [k]) A (z + 1) - oldRun a b (p ++ r ++ [k]) B (z + 1) :=
  add_one_le_of_lt (hF.sub_whole _ _ _ _) (h.last_ring hF hab).2.1

/-- To the left of the meeting the difference is smaller, by one at least. -/
theorem FirstMeeting.left (h : FirstMeeting a b A B (p ++ r) k l₂ z y) (hF : Families a b A B)
    (hab : 0 ≤ a + b) :
    oldRun a b (p ++ r ++ [k]) A (z - 1) - oldRun a b (p ++ r ++ [k]) B (z - 1) + 1 ≤
      oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z :=
  add_one_le_of_lt (hF.sub_whole _ _ _ _) (h.last_ring hF hab).2.2

end Around

/-! ### The gain during a list of rings without fresh ones -/

section Gains

variable {lo hi : ℤ} {c G : ℝ} {x : Picture} {C : ℤ → ℝ}
  {w p r l₂ : List (↥(Finset.Icc lo hi) ⊕ Fin m)} {k : ↥(Finset.Icc lo hi) ⊕ Fin m}

theorem run_append_fresh (x : Picture) (l l' : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    (fresh a b lo hi m).run x (l ++ l') =
      (fresh a b lo hi m).run ((fresh a b lo hi m).run x l) l' :=
  List.foldl_append

/-- A list of rings of old clocks. -/
theorem silent_run (a b : ℝ) (x : Picture) (hw : ∀ k ∈ w, ∃ i, k = Sum.inl i) :
    Silent a b lo hi m w.length fun j ↦ (fresh a b lo hi m).run x (w.take j) := by
  intro j hj
  obtain ⟨i, hi'⟩ := hw w[j] (List.getElem_mem hj)
  refine ⟨i, ?_⟩
  have h1 : (fresh a b lo hi m).run x (w.take (j + 1)) =
      (fresh a b lo hi m).move w[j] ((fresh a b lo hi m).run x (w.take j)) := by
    rw [List.take_succ_eq_append_getElem hj, run_append_fresh]
    rfl
  rw [hi'] at h1
  exact h1

theorem SavesFirst.mono {G' : ℝ} (h : SavesFirst G C x) (hG : G' ≤ G) : SavesFirst G' C x :=
  ⟨h.1, fun z h1 h2 ↦ by linarith [h.2 z h1 h2]⟩

theorem SavesSecond.mono {G' : ℝ} (h : SavesSecond m G C x) (hG : G' ≤ G) :
    SavesSecond m G' C x :=
  ⟨h.1, fun z h1 h2 ↦ by linarith [h.2 z h1 h2]⟩

/-- **The gain of the first family**, whether the border climbs or not. -/
theorem Good.saves_first_of_rings (hx : Good a b lo hi x) (hn : NoLoss m x) (hab : 0 ≤ a + b)
    (hm : 1 ≤ m) (hw : ∀ k ∈ w, ∃ i, k = Sum.inl i) (hG : G ≤ a * m - 3 * (a + b))
    (hf : x.first (x.border lo hi) + (a + b) * m +
      b * ((x.border lo hi : ℝ) - ((fresh a b lo hi m).run x w).border lo hi) + G ≤
        ((fresh a b lo hi m).run x w).first (((fresh a b lo hi m).run x w).border lo hi))
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesFirst G (oldRun a b l (startAt a b (((fresh a b lo hi m).run x w).border lo hi)
      (((fresh a b lo hi m).run x w).first (((fresh a b lo hi m).run x w).border lo hi))))
      ((fresh a b lo hi m).run ((fresh a b lo hi m).run x w) l) := by
  have hs := silent_run a b x hw
  by_cases h1 : ∃ i j, i ≤ j ∧ j ≤ w.length ∧
      ((fresh a b lo hi m).run x (w.take i)).border lo hi + m ≤
        ((fresh a b lo hi m).run x (w.take j)).border lo hi
  · have h2 := hs.gain_first hab hx hn hm h1 l
    simp only [List.take_length] at h2
    exact h2.mono hG
  · have h2 := hs.gain_first_of_calm (G := G) hab hx hn
      (fun i j h3 h4 ↦ not_le.1 fun h5 ↦ h1 ⟨i, j, h3, h4, h5⟩)
      (by simp only [List.take_length]; exact hf) l
    simp only [List.take_length] at h2
    exact h2

/-- **The gain of the second family**, whether the border falls or not. -/
theorem Good.saves_second_of_rings (hx : Good a b lo hi x) (hn : NoLoss m x) (hab : 0 ≤ a + b)
    (hm : 1 ≤ m) (hw : ∀ k ∈ w, ∃ i, k = Sum.inl i) (hG : G ≤ b * m - 3 * (a + b))
    (hf : x.second (x.border lo hi + 1) + (a + b) * m +
      a * ((((fresh a b lo hi m).run x w).border lo hi : ℝ) - x.border lo hi) + G ≤
        ((fresh a b lo hi m).run x w).second (((fresh a b lo hi m).run x w).border lo hi + 1))
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesSecond m G (oldRun a b l (startAt a b (((fresh a b lo hi m).run x w).border lo hi + 1)
      (((fresh a b lo hi m).run x w).second (((fresh a b lo hi m).run x w).border lo hi + 1))))
      ((fresh a b lo hi m).run ((fresh a b lo hi m).run x w) l) := by
  have hs := silent_run a b x hw
  by_cases h1 : ∃ i j, i ≤ j ∧ j ≤ w.length ∧
      ((fresh a b lo hi m).run x (w.take j)).border lo hi + m ≤
        ((fresh a b lo hi m).run x (w.take i)).border lo hi
  · have h2 := hs.gain_second hab hx hn hm h1 l
    simp only [List.take_length] at h2
    exact h2.mono hG
  · have h2 := hs.gain_second_of_calm (G := G) hab hx hn
      (fun i j h3 h4 ↦ not_le.1 fun h5 ↦ h1 ⟨i, j, h3, h4, h5⟩)
      (by simp only [List.take_length]; exact hf) l
    simp only [List.take_length] at h2
    exact h2

/-! ### The gain where the families meet -/

theorem second_run_handicap (hB : x.second = fun z ↦ B z + c)
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) (z : ℤ) :
    ((fresh a b lo hi m).run x l).second z = oldRun a b l B z + c := by
  rw [second_run, hB, oldRun_add_const]

/-- With a handicap `c` of the second family, the places of the first type are those where the
difference of the prices is less than `c`. -/
theorem Good.handicap_type (hx : Good a b lo hi x) (hA : x.first = A)
    (hB : x.second = fun z ↦ B z + c) (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) (z : ℤ) :
    oldRun a b l A z - oldRun a b l B z < c ↔ z ≤ ((fresh a b lo hi m).run x l).border lo hi := by
  rw [← (hx.run l).type z, second_run_handicap hB, first_run, hA]
  exact sub_lt_iff_lt_add'

/-- **For handicaps a little above the difference at the end**, the end has the first type, and it
becomes cheaper by `G`, unless the second family comes to the meeting almost at the price of its
steps. -/
theorem FirstMeeting.gain_first (h : FirstMeeting a b A B (p ++ r) k l₂ z y)
    (hF : Families a b A B) (hx : Good a b lo hi x) (hn : NoLoss m x) (hA : x.first = A)
    (hB : x.second = fun z ↦ B z + c) (hab : 0 ≤ a + b) (hm : 1 ≤ m)
    (hr : ∀ k ∈ r, ∃ i, k = Sum.inl i) (hG : G ≤ a * m - 3 * (a + b))
    (hq : oldRun a b p B q + fare a b (r ++ [k]) q z = oldRun a b (p ++ r ++ [k]) B z)
    (hf : b * ((q : ℝ) - z) + (a + b) * m + G ≤ fare a b (r ++ [k]) q z)
    (hc : oldRun a b (p ++ r ++ k :: l₂) A y - oldRun a b (p ++ r ++ k :: l₂) B y < c)
    (hc' : c < oldRun a b (p ++ r ++ k :: l₂) A y - oldRun a b (p ++ r ++ k :: l₂) B y + 1) :
    ((fresh a b lo hi m).run x (p ++ r ++ k :: l₂)).new y ≤
      oldRun a b (p ++ r ++ k :: l₂) A y - G := by
  have hc0 := hc
  rw [← h.sub_eq] at hc hc'
  obtain ⟨⟨i, hk, _⟩, -⟩ := h.last_ring hF hab
  have hw : ∀ k' ∈ r ++ [k], ∃ i, k' = Sum.inl i := fun k' hk' ↦ by
    rcases List.mem_append.1 hk' with h1 | h1
    · exact hr k' h1
    · exact ⟨i, (List.mem_singleton.1 h1).trans hk⟩
  -- the pictures before and after the rings `r ++ [k]`
  have e1 : (fresh a b lo hi m).run ((fresh a b lo hi m).run x p) (r ++ [k]) =
      (fresh a b lo hi m).run x (p ++ r ++ [k]) := by
    rw [List.append_assoc, run_append_fresh x p]
  have e2 : (fresh a b lo hi m).run x (p ++ r ++ k :: l₂) =
      (fresh a b lo hi m).run ((fresh a b lo hi m).run x (p ++ r ++ [k])) l₂ := by
    rw [append_ring (p ++ r) k l₂]
    exact run_append_fresh _ _ _
  have ht := hx.handicap_type (m := m) hA hB
  -- the border is at `z` at the end
  have hβ : ((fresh a b lo hi m).run x (p ++ r ++ [k])).border lo hi = z := by
    have h1 := (ht (p ++ r ++ [k]) z).1 hc
    have h2 : ¬ z + 1 ≤ ((fresh a b lo hi m).run x (p ++ r ++ [k])).border lo hi := fun h3 ↦ by
      have h4 := (ht (p ++ r ++ [k]) (z + 1)).2 h3
      have h5 := h.right hF hab
      linarith
    omega
  -- at the start of these rings it is to the left of the second family
  have hq1 : ((fresh a b lo hi m).run x p).border lo hi ≤ q := by
    have h1 : ¬ q ≤ ((fresh a b lo hi m).run x p).border lo hi := fun h3 ↦ by
      have h4 := (ht p q).2 h3
      have h5 := h.le_second hF hab hq
      linarith
    omega
  have hg := (hx.run p).saves_first_of_rings (w := r ++ [k]) (G := G) (hx.run_new_le hn p) hab hm
    hw hG (by
      rw [e1, hβ, first_run, first_run, hA]
      -- the border at the start
      have h1 := (ht p (((fresh a b lo hi m).run x p).border lo hi)).2 le_rfl
      have h2 : oldRun a b p A (((fresh a b lo hi m).run x p).border lo hi) -
          oldRun a b p B (((fresh a b lo hi m).run x p).border lo hi) ≤
            oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z := by
        by_contra h3
        have h4 := add_one_le_of_lt (hF.sub_whole p (p ++ r ++ [k])
          (((fresh a b lo hi m).run x p).border lo hi) z) (not_le.1 h3)
        linarith
      have h3 := (Fair.oldRun hF.fair₂ p).le_left hq1
      linarith) l₂
  rw [e1, hβ, ← e2, first_run, hA] at hg
  have h1 := hg.2 y (by
    rw [second_run_handicap hB, first_run, hA]
    linarith) (by
    have h2 := h.meets.1
    rw [first_run, hA, oldRun_startAt, oldRun_middle a b (p ++ r) k l₂]
    linarith)
  rwa [first_run, hA] at h1

/-- **For handicaps a little below the difference at the end**, the end has the second type, and it
becomes cheaper by `G`, unless the first family comes to the meeting almost at the price of its
steps. -/
theorem FirstMeeting.gain_second (h : FirstMeeting a b A B (p ++ r) k l₂ z y)
    (hF : Families a b A B) (hx : Good a b lo hi x) (hn : NoLoss m x) (hA : x.first = A)
    (hB : x.second = fun z ↦ B z + c) (hab : 0 ≤ a + b) (hm : 1 ≤ m)
    (hr : ∀ k ∈ r, ∃ i, k = Sum.inl i) (hG : G ≤ b * m - 3 * (a + b))
    (hq : oldRun a b p A q + fare a b (r ++ [k]) q z = oldRun a b (p ++ r ++ [k]) A z)
    (hf : a * ((z : ℝ) - q) + (a + b) * m + G ≤ fare a b (r ++ [k]) q z)
    (hc : oldRun a b (p ++ r ++ k :: l₂) A y - oldRun a b (p ++ r ++ k :: l₂) B y - 1 < c)
    (hc' : c < oldRun a b (p ++ r ++ k :: l₂) A y - oldRun a b (p ++ r ++ k :: l₂) B y) :
    ((fresh a b lo hi m).run x (p ++ r ++ k :: l₂)).new (y + m) ≤
      oldRun a b (p ++ r ++ k :: l₂) B y + c - G := by
  have hc0 := hc'
  rw [← h.sub_eq] at hc hc'
  obtain ⟨⟨i, hk, _⟩, -⟩ := h.last_ring hF hab
  have hw : ∀ k' ∈ r ++ [k], ∃ i, k' = Sum.inl i := fun k' hk' ↦ by
    rcases List.mem_append.1 hk' with h1 | h1
    · exact hr k' h1
    · exact ⟨i, (List.mem_singleton.1 h1).trans hk⟩
  have e1 : (fresh a b lo hi m).run ((fresh a b lo hi m).run x p) (r ++ [k]) =
      (fresh a b lo hi m).run x (p ++ r ++ [k]) := by
    rw [List.append_assoc, run_append_fresh x p]
  have e2 : (fresh a b lo hi m).run x (p ++ r ++ k :: l₂) =
      (fresh a b lo hi m).run ((fresh a b lo hi m).run x (p ++ r ++ [k])) l₂ := by
    rw [append_ring (p ++ r) k l₂]
    exact run_append_fresh _ _ _
  have ht := hx.handicap_type (m := m) hA hB
  -- the first place of the second type is `z` at the end
  have hβ : ((fresh a b lo hi m).run x (p ++ r ++ [k])).border lo hi + 1 = z := by
    have h1 := (ht (p ++ r ++ [k]) (z - 1)).1 (by linarith [h.left hF hab])
    have h2 : ¬ z ≤ ((fresh a b lo hi m).run x (p ++ r ++ [k])).border lo hi := fun h3 ↦ by
      have h4 := (ht (p ++ r ++ [k]) z).2 h3
      linarith
    omega
  have hβ' : (((fresh a b lo hi m).run x (p ++ r ++ [k])).border lo hi : ℝ) = (z : ℝ) - 1 := by
    rw [← hβ, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  -- at the start of these rings the border is not to the left of the first family
  have hq1 : q ≤ ((fresh a b lo hi m).run x p).border lo hi :=
    (ht p q).1 (by linarith [h.first_le hF hab hq])
  have hg := (hx.run p).saves_second_of_rings (w := r ++ [k]) (G := G) (hx.run_new_le hn p) hab hm
    hw hG (by
      rw [e1, hβ', hβ, second_run_handicap hB, second_run_handicap hB]
      have h1 : c ≤ oldRun a b p A (((fresh a b lo hi m).run x p).border lo hi + 1) -
          oldRun a b p B (((fresh a b lo hi m).run x p).border lo hi + 1) := not_lt.1 fun h3 ↦ by
        have h4 := (ht p (((fresh a b lo hi m).run x p).border lo hi + 1)).1 h3
        omega
      have h2 : oldRun a b (p ++ r ++ [k]) A z - oldRun a b (p ++ r ++ [k]) B z ≤
          oldRun a b p A (((fresh a b lo hi m).run x p).border lo hi + 1) -
            oldRun a b p B (((fresh a b lo hi m).run x p).border lo hi + 1) := by
        by_contra h3
        have h4 := add_one_le_of_lt (hF.sub_whole (p ++ r ++ [k]) p z
          (((fresh a b lo hi m).run x p).border lo hi + 1)) (not_le.1 h3)
        linarith
      have h3 := (Fair.oldRun hF.fair₁ p).le_right
        (by omega : q ≤ ((fresh a b lo hi m).run x p).border lo hi + 1)
      rw [Int.cast_add, Int.cast_one] at h3
      linarith) l₂
  rw [e1, hβ, ← e2, second_run_handicap hB] at hg
  have h1 := hg.2 y (by
    rw [second_run_handicap hB, first_run, hA]
    linarith) (by
    have h2 := h.meets.2
    rw [second_run_handicap hB, oldRun_startAt, oldRun_middle a b (p ++ r) k l₂]
    linarith)
  rwa [second_run_handicap hB] at h1

end Gains

end KExclusionFlux.KExclusion.Noisy

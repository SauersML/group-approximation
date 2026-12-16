/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeGroupThreeSteps.Words
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Finiteness

/-!
# A finitely generated semigroup `P` in a free group with `F = P P⁻¹ P`

An element of the free group is *good* if its reduced word begins with an up pair and the reduced
word of its inverse begins with a down pair; so the word itself ends with a down pair.

* Good elements form a semigroup (`good_mul`), and the inverse of a good element is not good
  (`not_good_inv`).
* A good element of length at least five is a product of two shorter good elements (`exists_split`).
  So over a finite alphabet the good elements of length at most four generate all of them.
* Every `g` is `p q⁻¹ r` with `p`, `q`, `r` good (`exists_three`).  Choose a letter `x` such that
  `g x` is reduced, a letter `y` of opposite sign over another generator, and put
  `s = x y x⁻¹`, `u = x⁻¹ y x`.  Then `s⁻¹` and `u` are good.  If `g s` begins with an up pair,
  then `g s u` is good and `g = (g s u) u⁻¹ s⁻¹`.  If it begins with a down pair, then
  `q = (g s)⁻¹` is good, so `q u` is good, and `g = q⁻¹ s⁻¹ = u (q u)⁻¹ s⁻¹`.

The rule for up pairs is the same in all ranks from two on.  The proof on paper
is the page `research/free-group-p-pinverse-p-fg-semigroup-proof.md`
of the repository SauersML/group-approximation.  In rank three and higher its
rule for up pairs, and so its semigroup, is a different one.
-/

@[expose] public section

namespace DeroinNavasRivas.ThreeSteps

open FreeGroup

variable {α : Type*} [DecidableEq α]

/-! ## Good elements -/

/-- The reduced word begins with an up pair and ends with a down pair. -/
def Good (b : α) (g : FreeGroup α) : Prop :=
  Begins (Up b) g.toWord ∧ Begins (fun x y ↦ ¬Up b x y) g⁻¹.toWord

theorem good_mk {b : α} {L : List (α × Bool)} (r : IsReduced L) (h : Begins (Up b) L)
    (k : Begins (fun x y ↦ ¬Up b x y) (invRev L)) : Good b (FreeGroup.mk L) := by
  refine ⟨?_, ?_⟩
  · rw [toWord_of_reduced r]
    exact h
  · rw [toWord_inv, toWord_of_reduced r]
    exact k

theorem good_inv_mk {b : α} {L : List (α × Bool)} (r : IsReduced L)
    (h : Begins (fun x y ↦ ¬Up b x y) L) (k : Begins (Up b) (invRev L)) :
    Good b (FreeGroup.mk L)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [toWord_inv, toWord_of_reduced r]
    exact k
  · rw [inv_inv, toWord_of_reduced r]
    exact h

/-- Good elements form a semigroup. -/
theorem good_mul {b : α} {g h : FreeGroup α} (hg : Good b g) (hh : Good b h) :
    Good b (g * h) := by
  refine ⟨begins_mul (fun _ _ ↦ up_bar.mp) hg.1 hg.2 hh.1, ?_⟩
  rw [mul_inv_rev]
  refine begins_mul (fun _ _ ↦ mt up_bar.mpr) hh.2 ?_ hg.2
  rw [inv_inv]
  exact begins_mono (fun _ _ k n ↦ n k) hh.1

/-- The inverse of a good element is not good. -/
theorem not_good_inv {b : α} {g : FreeGroup α} (hg : Good b g) : ¬Good b g⁻¹ :=
  fun h ↦ not_begins_both h.1 hg.2

theorem not_good_one (b : α) : ¬Good b (1 : FreeGroup α) := by
  intro h
  have k := h.1
  rw [toWord_one] at k
  exact k

/-! ## Long good elements are products of shorter ones -/

theorem exists_five {β : Type*} {L : List β} (h : 5 ≤ L.length) :
    ∃ w₁ w₂ w₃ w₄ w₅ M, L = w₁ :: w₂ :: w₃ :: w₄ :: w₅ :: M := by
  rcases L with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨w₄, _ | ⟨w₅, M⟩⟩⟩⟩⟩
  · exact absurd (show 5 ≤ 0 from h) (by decide)
  · exact absurd (show 5 ≤ 1 from h) (by decide)
  · exact absurd (show 5 ≤ 2 from h) (by decide)
  · exact absurd (show 5 ≤ 3 from h) (by decide)
  · exact absurd (show 5 ≤ 4 from h) (by decide)
  · exact ⟨w₁, w₂, w₃, w₄, w₅, M, rfl⟩

/-- Cut a good element between `x` and `z`, with `c c⁻¹` inserted. -/
theorem cut_at {b : α} {g : FreeGroup α} (hg : Good b g) {n x z c : α × Bool}
    {A B : List (α × Bool)} (hB : B ≠ []) (e : g.toWord = n :: A ++ x :: z :: B)
    (h1 : x.1 = c.1 → x.2 = c.2) (h2 : ¬Up b x c) (h3 : Up b (bar c) z) :
    ∃ p q, Good b p ∧ Good b q ∧ g = p * q ∧
      p.toWord.length = A.length + 3 ∧ q.toWord.length = B.length + 2 := by
  have rg : IsReduced (n :: A ++ x :: z :: B) := by
    rw [← e]
    exact isReduced_toWord
  have r := List.isChain_append_cons_cons.mp rg
  have rp : IsReduced (n :: A ++ [x, c]) :=
    List.isChain_append_cons_cons.mpr ⟨r.1, h1, List.isChain_singleton c⟩
  have rq : IsReduced (bar c :: z :: B) := isReduced_cons_cons.mpr ⟨fun _ ↦ h3.1, r.2.2⟩
  have eg : g = FreeGroup.mk (n :: A ++ [x, c]) * FreeGroup.mk (bar c :: z :: B) := by
    have k1 : n :: A ++ [x] ++ z :: B = n :: A ++ x :: z :: B :=
      List.append_assoc (n :: A) [x] (z :: B)
    have k2 : n :: A ++ [x] ++ c :: bar c :: z :: B = n :: A ++ [x, c] ++ bar c :: z :: B :=
      (List.append_assoc (n :: A) [x] (c :: bar c :: z :: B)).trans
        (List.append_assoc (n :: A) [x, c] (bar c :: z :: B)).symm
    rw [mul_mk, ← k2, mk_cancel, k1, ← e, mk_toWord]
  have b1 : Begins (Up b) (n :: A ++ x :: z :: B) := by
    rw [← e]
    exact hg.1
  have b2 : Begins (fun u v ↦ ¬Up b u v) (invRev (n :: A ++ x :: z :: B)) := by
    rw [← e, ← toWord_inv]
    exact hg.2
  have hB' : invRev B ≠ [] := fun h ↦ hB (invRev_injective (h.trans invRev_empty.symm))
  obtain ⟨m, B', eB⟩ := List.exists_cons_of_ne_nil hB'
  rw [invRev_append_two, eB] at b2
  have gp : Good b (FreeGroup.mk (n :: A ++ [x, c])) := by
    refine good_mk rp (begins_append b1) ?_
    rw [invRev_append_two]
    change ¬Up b (bar c) (bar x)
    exact fun h ↦ h2 (up_bar.mp h)
  have gq : Good b (FreeGroup.mk (bar c :: z :: B)) := by
    refine good_mk rq h3 ?_
    rw [invRev_two, eB]
    exact begins_append b2
  exact ⟨_, _, gp, gq, eg,
    (congrArg List.length (toWord_of_reduced rp)).trans (length_two x c (n :: A)),
    congrArg List.length (toWord_of_reduced rq)⟩

/-- A good element of length at least five is a product of two shorter good elements. -/
theorem exists_split {a b : α} (hab : a ≠ b) {g : FreeGroup α} (hg : Good b g)
    (hl : 5 ≤ g.toWord.length) :
    ∃ p q, Good b p ∧ Good b q ∧ g = p * q ∧
      p.toWord.length < g.toWord.length ∧ q.toWord.length < g.toWord.length := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, M, e⟩ := exists_five hl
  have rg : IsReduced (w₁ :: w₂ :: w₃ :: w₄ :: w₅ :: M) := by
    rw [← e]
    exact isReduced_toWord
  have r2 := isReduced_cons_cons.mp (isReduced_cons_cons.mp rg).2
  have r3 := isReduced_cons_cons.mp r2.2
  have lg : g.toWord.length = M.length + 5 := congrArg List.length e
  by_cases h : w₂.1 ≠ b ∨ w₃.1 = b
  · -- cut after the second letter
    obtain ⟨c, h1, h2, h3⟩ := exists_cut hab r2.1 h
    obtain ⟨p, q, gp, gq, epq, lp, lq⟩ :=
      cut_at (n := w₁) (x := w₂) (z := w₃) (c := c) (A := []) (B := w₄ :: w₅ :: M) hg
        (List.cons_ne_nil _ _) e h1 h2 h3
    have lp' : p.toWord.length = 3 := lp
    have lq' : q.toWord.length = M.length + 4 := lq
    exact ⟨p, q, gp, gq, epq, by omega, by omega⟩
  · -- cut after the third letter
    have h' : w₃.1 ≠ b := fun k ↦ h (Or.inr k)
    obtain ⟨c, h1, h2, h3⟩ := exists_cut hab r3.1 (Or.inl h')
    obtain ⟨p, q, gp, gq, epq, lp, lq⟩ :=
      cut_at (n := w₁) (x := w₃) (z := w₄) (c := c) (A := [w₂]) (B := w₅ :: M) hg
        (List.cons_ne_nil _ _) e h1 h2 h3
    have lp' : p.toWord.length = 4 := lp
    have lq' : q.toWord.length = M.length + 3 := lq
    exact ⟨p, q, gp, gq, epq, by omega, by omega⟩

/-- A subsemigroup that contains the good elements of length at most four contains all good
elements. -/
theorem good_mem {a b : α} (hab : a ≠ b) {H : Subsemigroup (FreeGroup α)}
    (hH : ∀ g, Good b g → g.toWord.length ≤ 4 → g ∈ H) (n : ℕ) :
    ∀ g : FreeGroup α, Good b g → g.toWord.length ≤ n → g ∈ H := by
  induction n with
  | zero => exact fun g hg hl ↦ hH g hg (hl.trans (Nat.zero_le 4))
  | succ n ih =>
    intro g hg hl
    by_cases h4 : g.toWord.length ≤ 4
    · exact hH g hg h4
    · obtain ⟨p, q, hp, hq, e, lp, lq⟩ := exists_split hab hg (by omega)
      rw [e]
      exact H.mul_mem (ih p hp (by omega)) (ih q hq (by omega))

/-! ## Three factors -/

/-- Every element of the free group is `p q⁻¹ r` with `p`, `q`, `r` good. -/
theorem exists_three {a b : α} (hab : a ≠ b) (g : FreeGroup α) :
    ∃ p q r : FreeGroup α, Good b p ∧ Good b q ∧ Good b r ∧ g = p * q⁻¹ * r := by
  obtain ⟨x, hx⟩ := exists_next b (isReduced_toWord (x := g))
  obtain ⟨d, hd⟩ : ∃ d, d ≠ x.1 := by
    by_cases h : x.1 = b
    · exact ⟨a, fun k ↦ hab (k.trans h)⟩
    · exact ⟨b, fun k ↦ h k.symm⟩
  obtain ⟨y, hy1, hy2⟩ : ∃ y : α × Bool, y.1 ≠ x.1 ∧ y.2 = !x.2 := ⟨(d, !x.2), hd, rfl⟩
  -- the pairs that occur
  have n1 : ¬Up b x y := fun k ↦ bool_ne (k.1.trans hy2)
  have n2 : ¬Up b (bar x) (bar y) := fun k ↦
    bool_ne ((bool_inj (p := x.2) (q := y.2) k.1).trans hy2)
  have u1 : Up b (bar (bar x)) (bar y) := ⟨congrArg not hy2.symm, Or.inl (fun k ↦ hy1 k.symm)⟩
  have u2 : Up b (bar x) y := ⟨hy2.symm, Or.inl (fun k ↦ hy1 k.symm)⟩
  -- the words that occur are reduced
  have r1 : x.1 = y.1 → x.2 = y.2 := fun k ↦ absurd k.symm hy1
  have r2 : y.1 = (bar x).1 → y.2 = (bar x).2 := fun k ↦ absurd k hy1
  have r3 : (bar x).1 = y.1 → (bar x).2 = y.2 := fun k ↦ absurd k.symm hy1
  have r4 : y.1 = x.1 → y.2 = x.2 := fun k ↦ absurd k hy1
  have rs : IsReduced [x, y, bar x] :=
    isReduced_cons_cons.mpr ⟨r1, isReduced_cons_cons.mpr ⟨r2, IsReduced.singleton⟩⟩
  have ru : IsReduced [bar x, y, x] :=
    isReduced_cons_cons.mpr ⟨r3, isReduced_cons_cons.mpr ⟨r4, IsReduced.singleton⟩⟩
  have rl : IsReduced [x, y, bar x, bar x, y, x] :=
    isReduced_cons_cons.mpr ⟨r1, isReduced_cons_cons.mpr ⟨r2,
      isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, ru⟩⟩⟩
  have R1 : IsReduced (g.toWord ++ [x, y, bar x]) := List.isChain_split.mpr ⟨hx, rs⟩
  have R2 : IsReduced (g.toWord ++ [x, y, bar x, bar x, y, x]) :=
    List.isChain_split.mpr ⟨hx, rl⟩
  have e1 : g * FreeGroup.mk [x, y, bar x] = FreeGroup.mk (g.toWord ++ [x, y, bar x]) := by
    rw [← mul_mk, mk_toWord]
  have e2 : g * FreeGroup.mk [x, y, bar x] * FreeGroup.mk [bar x, y, x] =
      FreeGroup.mk (g.toWord ++ [x, y, bar x, bar x, y, x]) := by
    rw [e1, mul_mk]
    exact congrArg FreeGroup.mk (List.append_assoc g.toWord [x, y, bar x] [bar x, y, x])
  have gs : Good b (FreeGroup.mk [x, y, bar x])⁻¹ := good_inv_mk rs n1 u1
  have gu : Good b (FreeGroup.mk [bar x, y, x]) := good_mk ru u2 n2
  rcases begins_or (Up b) g.toWord [bar x] x y with h | h
  · have h' : Good b (g * FreeGroup.mk [x, y, bar x] * FreeGroup.mk [bar x, y, x]) := by
      rw [e2]
      refine good_mk R2 (begins_append_two h) ?_
      rw [invRev_append_two]
      exact n2
    refine ⟨g * FreeGroup.mk [x, y, bar x] * FreeGroup.mk [bar x, y, x],
      FreeGroup.mk [bar x, y, x], (FreeGroup.mk [x, y, bar x])⁻¹,
      h', gu, gs, ?_⟩
    rw [mul_inv_cancel_right, mul_inv_cancel_right]
  · have h' : Good b (g * FreeGroup.mk [x, y, bar x])⁻¹ := by
      rw [e1]
      refine good_inv_mk R1 h ?_
      rw [invRev_append_two]
      exact u1
    refine ⟨FreeGroup.mk [bar x, y, x],
      (g * FreeGroup.mk [x, y, bar x])⁻¹ * FreeGroup.mk [bar x, y, x],
      (FreeGroup.mk [x, y, bar x])⁻¹, gu, good_mul h' gu, gs, ?_⟩
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_inv_cancel_right]

/-! ## The semigroup, without and with `1` -/

/-- The good elements of length at most four. -/
def short (b : α) : Set (FreeGroup α) := {g | Good b g ∧ g.toWord.length ≤ 4}

theorem mem_short {b : α} {g : FreeGroup α} :
    g ∈ short b ↔ Good b g ∧ g.toWord.length ≤ 4 := Iff.rfl

theorem short_finite [Finite α] (b : α) : (short b).Finite :=
  ((List.finite_length_le (α × Bool) 4).preimage toWord_injective.injOn).subset
    fun _ hg ↦ (mem_short.mp hg).2

/-- The semigroup of all good elements.  It does not contain `1`. -/
def goodSemigroup (b : α) : Subsemigroup (FreeGroup α) where
  carrier := {g | Good b g}
  mul_mem' := fun hg hh ↦ good_mul hg hh

theorem mem_goodSemigroup {b : α} {g : FreeGroup α} : g ∈ goodSemigroup b ↔ Good b g := Iff.rfl

theorem closure_short {a b : α} (hab : a ≠ b) :
    Subsemigroup.closure (short b) = goodSemigroup b := by
  apply le_antisymm
  · exact Subsemigroup.closure_le.mpr fun g hg ↦ mem_goodSemigroup.mpr (mem_short.mp hg).1
  · intro g hg
    exact good_mem (H := Subsemigroup.closure (short b)) hab
      (fun k h1 h2 ↦ Subsemigroup.subset_closure (mem_short.mpr ⟨h1, h2⟩)) _ g
      (mem_goodSemigroup.mp hg) le_rfl

/-- The same semigroup together with `1`. -/
def goodMonoid (b : α) : Submonoid (FreeGroup α) where
  carrier := {g | g = 1 ∨ Good b g}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g h (rfl | hg) (rfl | hh)
    · exact Or.inl (mul_one 1)
    · rw [one_mul]
      exact Or.inr hh
    · rw [mul_one]
      exact Or.inr hg
    · exact Or.inr (good_mul hg hh)

theorem mem_goodMonoid {b : α} {g : FreeGroup α} : g ∈ goodMonoid b ↔ g = 1 ∨ Good b g := Iff.rfl

theorem goodMonoid_fg [Finite α] {a b : α} (hab : a ≠ b) : (goodMonoid b).FG := by
  rw [Submonoid.fg_iff]
  refine ⟨short b, le_antisymm ?_ ?_, short_finite b⟩
  · exact Submonoid.closure_le.mpr fun g hg ↦ mem_goodMonoid.mpr (Or.inr (mem_short.mp hg).1)
  · intro g hg
    rcases mem_goodMonoid.mp hg with h | h
    · rw [h]
      exact one_mem _
    · have k := good_mem (H := (Submonoid.closure (short b)).toSubsemigroup) hab
        (fun k h1 h2 ↦ Submonoid.mem_toSubsemigroup.mpr
          (Submonoid.subset_closure (mem_short.mpr ⟨h1, h2⟩))) _ g h le_rfl
      exact Submonoid.mem_toSubsemigroup.mp k

/-- The semigroup with `1` is generated, as a semigroup, by `1` and the short good elements. -/
theorem closure_insert_one {a b : α} (hab : a ≠ b) :
    Subsemigroup.closure (insert (1 : FreeGroup α) (short b)) = (goodMonoid b).toSubsemigroup := by
  apply le_antisymm
  · refine Subsemigroup.closure_le.mpr fun g hg ↦
      Submonoid.mem_toSubsemigroup.mpr (mem_goodMonoid.mpr ?_)
    rcases Set.mem_insert_iff.mp hg with h | h
    · exact Or.inl h
    · exact Or.inr (mem_short.mp h).1
  · intro g hg
    rcases mem_goodMonoid.mp (Submonoid.mem_toSubsemigroup.mp hg) with h | h
    · rw [h]
      exact Subsemigroup.subset_closure (Set.mem_insert _ _)
    · exact good_mem (H := Subsemigroup.closure (insert (1 : FreeGroup α) (short b))) hab
        (fun k h1 h2 ↦ Subsemigroup.subset_closure
          (Set.mem_insert_of_mem _ (mem_short.mpr ⟨h1, h2⟩))) _ g h le_rfl

/-- The semigroup meets its inverse only in `1`. -/
theorem goodMonoid_pointed {b : α} {g : FreeGroup α} (h : g ∈ goodMonoid b)
    (k : g⁻¹ ∈ goodMonoid b) : g = 1 := by
  rcases mem_goodMonoid.mp h with h | h
  · exact h
  · rcases mem_goodMonoid.mp k with k | k
    · exact inv_eq_one.mp k
    · exact absurd k (not_good_inv h)

/-- The semigroup is not the whole group: it does not contain the generator `b`. -/
theorem goodMonoid_ne_top (b : α) : goodMonoid b ≠ ⊤ := by
  intro h
  have k : FreeGroup.of b ∈ goodMonoid b := by
    rw [h]
    exact Submonoid.mem_top _
  rcases mem_goodMonoid.mp k with k | k
  · exact of_ne_one b k
  · have l := k.1
    rw [toWord_of] at l
    exact l

/-- In a free group on a finite set with at least two elements there is a finitely generated
semigroup `P` with `1`, not the whole group and without other inverse pairs, such that every element
is `p q⁻¹ r` with `p`, `q`, `r` in `P`. -/
theorem exists_submonoid (α : Type*) [Finite α] [Nontrivial α] :
    ∃ P : Submonoid (FreeGroup α), P.FG ∧ P ≠ ⊤ ∧ (∀ g ∈ P, g⁻¹ ∈ P → g = 1) ∧
      ∀ g, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨goodMonoid b, goodMonoid_fg hab, goodMonoid_ne_top b,
    fun _ h k ↦ goodMonoid_pointed h k, fun g ↦ ?_⟩
  obtain ⟨p, q, r, hp, hq, hr, e⟩ := exists_three hab g
  exact ⟨p, mem_goodMonoid.mpr (Or.inr hp), q, mem_goodMonoid.mpr (Or.inr hq), r,
    mem_goodMonoid.mpr (Or.inr hr), e⟩

/-- The same semigroup as a `Subsemigroup` that is generated by a finite set. -/
theorem exists_pointed (α : Type*) [Finite α] [Nontrivial α] :
    ∃ P : Subsemigroup (FreeGroup α),
      (∃ S : Finset (FreeGroup α), Subsemigroup.closure (S : Set (FreeGroup α)) = P) ∧
      (1 : FreeGroup α) ∈ P ∧ (∀ g, g ∈ P → g⁻¹ ∈ P → g = 1) ∧
      ∀ g : FreeGroup α, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hf : (insert (1 : FreeGroup α) (short b)).Finite := (short_finite b).insert 1
  have hP : ∀ {x : FreeGroup α}, Good b x → x ∈ (goodMonoid b).toSubsemigroup := fun h ↦
    Submonoid.mem_toSubsemigroup.mpr (mem_goodMonoid.mpr (Or.inr h))
  refine ⟨(goodMonoid b).toSubsemigroup, ⟨hf.toFinset, ?_⟩,
    Submonoid.mem_toSubsemigroup.mpr (one_mem (goodMonoid b)),
    fun _ h k ↦ goodMonoid_pointed (b := b) (Submonoid.mem_toSubsemigroup.mp h)
      (Submonoid.mem_toSubsemigroup.mp k), fun g ↦ ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact closure_insert_one hab
  · obtain ⟨p, q, r, hp, hq, hr, e⟩ := exists_three hab g
    exact ⟨p, hP hp, q, hP hq, r, hP hr, e⟩

/-- The same without `1`: a finitely generated semigroup `P` that does not contain `1`, such that
every element is `p q⁻¹ r` with `p`, `q`, `r` in `P`. -/
theorem exists_subsemigroup (α : Type*) [Finite α] [Nontrivial α] :
    ∃ P : Subsemigroup (FreeGroup α),
      (∃ S : Set (FreeGroup α), S.Finite ∧ Subsemigroup.closure S = P) ∧ (1 : FreeGroup α) ∉ P ∧
      ∀ g, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨goodSemigroup b, ⟨short b, short_finite b, closure_short hab⟩,
    fun h ↦ not_good_one b (mem_goodSemigroup.mp h), fun g ↦ ?_⟩
  obtain ⟨p, q, r, hp, hq, hr, e⟩ := exists_three hab g
  exact ⟨p, mem_goodSemigroup.mpr hp, q, mem_goodSemigroup.mpr hq, r,
    mem_goodSemigroup.mpr hr, e⟩

end DeroinNavasRivas.ThreeSteps

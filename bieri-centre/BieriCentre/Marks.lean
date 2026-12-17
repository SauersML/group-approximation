/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic

/-!
# Marked partitions, as a list of properties

A marked partition `h` has a finite set `B h` of breakpoints and a finite set `M h` of midpoints.
At a midpoint `m` it can be split; the result is `s m h`, and `m` becomes a breakpoint. The group
`F` acts freely, and it is transitive on the marked partitions with a given number of breakpoints.
Every breakpoint can be removed again in exactly one way. The example comes from Thompson's group.

* `Marks F Ω H`: these properties.
* `Marks.Le`: `h` can be turned into `h₀` by splitting.
* `Marks.unmerge`: a set of breakpoints without two neighbours can be removed at once.
* `Marks.exists_B_eq`: every finite subset of `Ω` is the set of breakpoints of a marked partition.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-- A set of marked partitions with an action of `F`. -/
structure Marks {ι : Type} [LinearOrder ι] (F : Subgroup (ι ≃o ι)) (Ω : Set ι) (H : Type) where
  /-- the action of `F` -/
  act : F →* Equiv.Perm H
  /-- the breakpoints -/
  B : H → Finset ι
  /-- the midpoints -/
  M : H → Finset ι
  /-- splitting at a midpoint -/
  s : ι → H → H
  free : ∀ b h, act b h = h → b = 1
  orbit : ∀ h h', (B h).card = (B h').card → ∃ b, act b h = h'
  B_mem : ∀ h, ∀ x ∈ B h, x ∈ Ω
  B_act : ∀ (b : F) h x, (b : ι ≃o ι) x ∈ B (act b h) ↔ x ∈ B h
  M_act : ∀ (b : F) h x, (b : ι ≃o ι) x ∈ M (act b h) ↔ x ∈ M h
  s_act : ∀ (b : F) h, ∀ m ∈ M h, act b (s m h) = s ((b : ι ≃o ι) m) (act b h)
  notMem : ∀ h, ∀ m ∈ M h, m ∉ B h
  B_s : ∀ h, ∀ m ∈ M h, B (s m h) = insert m (B h)
  M_s : ∀ h, ∀ m ∈ M h, ∀ k ∈ M h, k ≠ m → k ∈ M (s m h)
  comm : ∀ h, ∀ m ∈ M h, ∀ k ∈ M h, m ≠ k → s m (s k h) = s k (s m h)
  /-- between two midpoints there is a breakpoint -/
  between : ∀ h, ∀ m ∈ M h, ∀ k ∈ M h, m < k → ∃ x ∈ B h, m < x ∧ x < k
  /-- a breakpoint can be removed -/
  merge : ∀ h, ∀ k ∈ B h, ∃ h', k ∈ M h' ∧ s k h' = h
  /-- in one way only -/
  merge_inj : ∀ k h h', k ∈ M h → k ∈ M h' → s k h = s k h' → h = h'
  /-- removing `k` does not change the midpoints that are separated from `k` by a breakpoint -/
  merge_M : ∀ h, ∀ k ∈ M h, ∀ m ∈ M (s k h), (∃ x ∈ B h, (m < x ∧ x < k) ∨ (k < x ∧ x < m)) →
    m ∈ M h
  /-- two marked partitions have a common refinement -/
  directed : ∀ h h', ∃ h₀, Relation.ReflTransGen (fun a b => ∃ m ∈ M a, b = s m a) h h₀ ∧
    Relation.ReflTransGen (fun a b => ∃ m ∈ M a, b = s m a) h' h₀
  /-- every finite subset of `Ω` consists of breakpoints of one marked partition -/
  cover : ∀ E : Finset ι, (∀ x ∈ E, x ∈ Ω) → ∃ h, E ⊆ B h

namespace Marks

variable {ι : Type} [LinearOrder ι] {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {H : Type}
  (K : Marks F Ω H)

/-- `h₀` arises from `h` by splitting. -/
def Le (h h₀ : H) : Prop := Relation.ReflTransGen (fun a b => ∃ m ∈ K.M a, b = K.s m a) h h₀

lemma le_refl (h : H) : K.Le h h := Relation.ReflTransGen.refl

lemma le_trans {h h' h'' : H} (h1 : K.Le h h') (h2 : K.Le h' h'') : K.Le h h'' :=
  Relation.ReflTransGen.trans h1 h2

lemma le_s {h : H} {m : ι} (hm : m ∈ K.M h) : K.Le h (K.s m h) :=
  Relation.ReflTransGen.single ⟨m, hm, rfl⟩

lemma B_subset {h h₀ : H} (hl : K.Le h h₀) : K.B h ⊆ K.B h₀ := by
  induction hl with
  | refl => exact Finset.Subset.refl _
  | tail _ h2 ih =>
    obtain ⟨m, hm, rfl⟩ := h2
    rw [K.B_s _ m hm]
    exact ih.trans (Finset.subset_insert _ _)

/-- Splitting at a midpoint that is a breakpoint of `h₀` does not leave the set of all `h ≤ h₀`. -/
lemma s_le {h h₀ : H} (hl : K.Le h h₀) : ∀ m ∈ K.M h, m ∈ K.B h₀ → K.Le (K.s m h) h₀ := by
  induction hl using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun m hm hm' => absurd hm' (K.notMem _ m hm)
  | head h1 h2 ih =>
    rename_i a c
    obtain ⟨k, hk, rfl⟩ := h1
    intro m hm hm'
    by_cases hmk : m = k
    · rw [hmk]
      exact h2
    · have h3 := ih m (K.M_s _ k hk m hm hmk) hm'
      rw [K.comm _ m hm k hk hmk] at h3
      exact K.le_trans (K.le_s (K.M_s _ m hm k hk (Ne.symm hmk))) h3

/-- If `h` is not yet `h₀`, there is a split towards `h₀`. -/
lemma exists_split {h h₀ : H} (hl : K.Le h h₀) (hne : h ≠ h₀) : ∃ m ∈ K.M h, m ∈ K.B h₀ := by
  rcases Relation.ReflTransGen.cases_head hl with h1 | ⟨c, ⟨m, hm, rfl⟩, h2⟩
  · exact absurd h1 hne
  · exact ⟨m, hm, K.B_subset h2 (by rw [K.B_s _ m hm]; exact Finset.mem_insert_self _ _)⟩

lemma card_s {h : H} {m : ι} (hm : m ∈ K.M h) : (K.B (K.s m h)).card = (K.B h).card + 1 := by
  rw [K.B_s h m hm, Finset.card_insert_of_notMem (K.notMem h m hm)]

/-- An element below `h₀` with at least as many breakpoints is `h₀`. -/
lemma eq_of_card {h h₀ : H} (hl : K.Le h h₀) (hc : (K.B h₀).card ≤ (K.B h).card) : h = h₀ := by
  by_contra hne
  obtain ⟨m, hm, hm'⟩ := K.exists_split hl hne
  have h1 := Finset.card_le_card (K.B_subset (K.s_le hl m hm hm'))
  rw [K.card_s hm] at h1
  omega

/-- Finitely many marked partitions have a common refinement. -/
lemma exists_ub (E : Finset H) (E' : Finset ι) (hE' : ∀ x ∈ E', x ∈ Ω) :
    ∃ h₀, (∀ h ∈ E, K.Le h h₀) ∧ E' ⊆ K.B h₀ := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨h, hh⟩ := K.cover E' hE'
    exact ⟨h, by simp, hh⟩
  | insert a E _ ih =>
    obtain ⟨h₀, h1, h2⟩ := ih
    obtain ⟨h₁, h3, h4⟩ := K.directed a h₀
    refine ⟨h₁, fun h hh => ?_, h2.trans (K.B_subset h4)⟩
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact h3
    · exact K.le_trans (h1 h hh) h4

/-- Every finite subset of `Ω` is the set of breakpoints of a marked partition. -/
lemma exists_B_eq (S : Finset ι) (hS : ∀ x ∈ S, x ∈ Ω) : ∃ h, K.B h = S := by
  classical
  obtain ⟨h, hh⟩ := K.cover S hS
  induction hn : (K.B h \ S).card generalizing h with
  | zero =>
    exact ⟨h, (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)).antisymm hh⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (show 0 < (K.B h \ S).card by omega)
    obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
    obtain ⟨h', h1, h2⟩ := K.merge h k hk1
    have h3 : K.B h = insert k (K.B h') := by rw [← h2, K.B_s h' k h1]
    have h4 : k ∉ K.B h' := K.notMem h' k h1
    refine ih h' (fun x hx => ?_) ?_
    · have h5 := hh hx
      rw [h3] at h5
      rcases Finset.mem_insert.1 h5 with rfl | h5
      · exact absurd hx hk2
      · exact h5
    · rw [h3, Finset.insert_sdiff_of_notMem _ hk2, Finset.card_insert_of_notMem fun h =>
        h4 (Finset.mem_sdiff.1 h).1] at hn
      omega

/-! ## Several splits -/

/-- Split at all members of a list. -/
def splits : List ι → H → H
  | [], h => h
  | m :: L, h => splits L (K.s m h)

/-- A list of different midpoints. -/
def Mid (h : H) (L : List ι) : Prop := (∀ m ∈ L, m ∈ K.M h) ∧ L.Nodup

variable {K}

lemma Mid.tail {h : H} {m : ι} {L : List ι} (hL : K.Mid h (m :: L)) :
    m ∈ K.M h ∧ m ∉ L ∧ K.Mid h L ∧ K.Mid (K.s m h) L := by
  obtain ⟨h1, h2⟩ := hL
  obtain ⟨h3, h4⟩ := List.nodup_cons.1 h2
  have h5 := h1 m List.mem_cons_self
  have h6 : ∀ k ∈ L, k ∈ K.M h := fun k hk => h1 k (List.mem_cons_of_mem _ hk)
  exact ⟨h5, h3, ⟨h6, h4⟩, fun k hk => K.M_s h m h5 k (h6 k hk) fun h => h3 (h ▸ hk), h4⟩

lemma Mid.s {h : H} {m : ι} {L : List ι} (hL : K.Mid h L) (hm : m ∈ K.M h) (hmL : m ∉ L) :
    K.Mid (K.s m h) L :=
  ⟨fun k hk => K.M_s h m hm k (hL.1 k hk) fun h => hmL (h ▸ hk), hL.2⟩

lemma B_splits (L : List ι) : ∀ h, K.Mid h L →
    ∀ x, x ∈ K.B (K.splits L h) ↔ x ∈ K.B h ∨ x ∈ L := by
  induction L with
  | nil => intro h _ x; simp [splits]
  | cons m L ih =>
    intro h hL x
    obtain ⟨h1, _, _, h2⟩ := hL.tail
    rw [splits, ih _ h2, K.B_s h m h1, Finset.mem_insert, List.mem_cons]
    tauto

lemma card_splits (L : List ι) : ∀ h, K.Mid h L →
    (K.B (K.splits L h)).card = (K.B h).card + L.length := by
  induction L with
  | nil => intro h _; simp [splits]
  | cons m L ih =>
    intro h hL
    obtain ⟨h1, _, _, h2⟩ := hL.tail
    rw [splits, ih _ h2, K.card_s h1, List.length_cons]
    omega

lemma splits_s (L : List ι) : ∀ h m, K.Mid h L → m ∈ K.M h → m ∉ L →
    K.splits L (K.s m h) = K.s m (K.splits L h) ∧ m ∈ K.M (K.splits L h) := by
  induction L with
  | nil => exact fun h m _ hm _ => ⟨rfl, hm⟩
  | cons k L ih =>
    intro h m hL hm hmL
    obtain ⟨h1, h2, _, h3⟩ := hL.tail
    have hmk : m ≠ k := fun h => hmL (h ▸ List.mem_cons_self)
    have h4 := ih (K.s k h) m h3 (K.M_s h k h1 m hm hmk) fun h => hmL (List.mem_cons_of_mem _ h)
    rw [splits, splits, ← K.comm h m hm k h1 hmk]
    exact h4

/-- The order of the splits does not matter. -/
lemma splits_erase (L : List ι) : ∀ h m, K.Mid h L → m ∈ L →
    K.splits (L.erase m) (K.s m h) = K.splits L h := by
  induction L with
  | nil => exact fun h m _ hm => absurd hm List.not_mem_nil
  | cons k L ih =>
    intro h m hL hm
    obtain ⟨h1, h2, h3, h4⟩ := hL.tail
    by_cases hmk : m = k
    · rw [hmk, List.erase_cons_head, splits]
    · have hmL : m ∈ L := (List.mem_cons.1 hm).resolve_left hmk
      have hmM : m ∈ K.M h := h3.1 m hmL
      rw [List.erase_cons_tail (by simpa using Ne.symm hmk), splits, splits,
        ← K.comm h m hmM k h1 hmk]
      exact ih (K.s k h) m h4 hmL

/-- After the splits there are breakpoints between any two members of the list. -/
lemma separated {h : H} {L : List ι} (hL : K.Mid h L) {m k : ι} (hm : m ∈ L) (hk : k ∈ L)
    (hmk : m < k) : ∃ x ∈ K.B (K.splits L h), m < x ∧ x < k := by
  obtain ⟨x, hx, h1⟩ := K.between h m (hL.1 m hm) k (hL.1 k hk) hmk
  exact ⟨x, (B_splits L h hL x).2 (Or.inl hx), h1⟩

/-- **Removing several breakpoints.** -/
lemma unmerge (L : List ι) (hn : L.Nodup) : ∀ h, (∀ k ∈ L, k ∈ K.B h) →
    (∀ m ∈ L, ∀ k ∈ L, m < k → ∃ x ∈ K.B h, x ∉ L ∧ m < x ∧ x < k) →
      ∃ h', K.Mid h' L ∧ K.splits L h' = h := by
  induction L with
  | nil => exact fun h _ _ => ⟨h, ⟨by simp, List.nodup_nil⟩, rfl⟩
  | cons k L ih =>
    intro h h1 h2
    obtain ⟨hkL, hnL⟩ := List.nodup_cons.1 hn
    -- first remove `L`, then `k`
    obtain ⟨h', h3, h4⟩ := ih hnL h (fun m hm => h1 m (List.mem_cons_of_mem _ hm))
      (fun m hm m' hm' hmm => by
        obtain ⟨x, hx, hxL, hx'⟩ := h2 m (List.mem_cons_of_mem _ hm) m'
          (List.mem_cons_of_mem _ hm') hmm
        exact ⟨x, hx, fun h => hxL (List.mem_cons_of_mem _ h), hx'⟩)
    have h5 : k ∈ K.B h' := by
      have h6 := h1 k List.mem_cons_self
      rw [← h4, B_splits L h' h3] at h6
      exact h6.resolve_right hkL
    obtain ⟨h'', h6, h7⟩ := K.merge h' k h5
    have h8 : ∀ m ∈ L, m ∈ K.M h'' := by
      intro m hm
      have hmk : m ≠ k := fun h => hkL (h ▸ hm)
      refine K.merge_M h'' k h6 m (by rw [h7]; exact h3.1 m hm) ?_
      have h9 : ∀ x, x ∈ K.B h → x ∉ k :: L → x ∈ K.B h'' := by
        intro x hx hxL
        rw [← h4, B_splits L h' h3] at hx
        have h10 := hx.resolve_right fun h => hxL (List.mem_cons_of_mem _ h)
        rw [← h7, K.B_s h'' k h6] at h10
        exact (Finset.mem_insert.1 h10).resolve_left fun h => hxL (h ▸ List.mem_cons_self)
      rcases lt_or_gt_of_ne hmk with h10 | h10
      · obtain ⟨x, hx, hxL, h11⟩ := h2 m (List.mem_cons_of_mem _ hm) k List.mem_cons_self h10
        exact ⟨x, h9 x hx hxL, Or.inl h11⟩
      · obtain ⟨x, hx, hxL, h11⟩ := h2 k List.mem_cons_self m (List.mem_cons_of_mem _ hm) h10
        exact ⟨x, h9 x hx hxL, Or.inr h11⟩
    refine ⟨h'', ⟨fun m hm => ?_, hn⟩, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact h6
      · exact h8 m hm
    · rw [splits, h7, h4]

lemma splits_inj (L : List ι) : ∀ h h', K.Mid h L → K.Mid h' L →
    K.splits L h = K.splits L h' → h = h' := by
  induction L with
  | nil => exact fun _ _ _ _ h => h
  | cons k L ih =>
    intro h h' h1 h2 h3
    obtain ⟨h4, _, _, h5⟩ := h1.tail
    obtain ⟨h4', _, _, h5'⟩ := h2.tail
    exact K.merge_inj k h h' h4 h4' (ih _ _ h5 h5' h3)

end Marks

/-- An order automorphism that maps a finite set into itself fixes its members. -/
lemma fix_of_maps {ι : Type} [LinearOrder ι] (b : ι ≃o ι) (S : Finset ι)
    (h : ∀ x ∈ S, b x ∈ S) : ∀ x ∈ S, b x = x := by
  classical
  let f : {x // x ∈ S} → {x // x ∈ S} := fun x => ⟨b x.1, h x.1 x.2⟩
  have hf : StrictMono f := fun x y hxy => b.lt_iff_lt.2 hxy
  have hs : Function.Surjective f := Finite.surjective_of_injective hf.injective
  have h1 : Set.range f = Set.range (id : {x // x ∈ S} → {x // x ∈ S}) := by
    rw [hs.range_eq, Set.range_id]
  have h2 : f = id := (hf.range_inj strictMono_id).1 h1
  intro x hx
  exact congrArg Subtype.val (congrFun h2 ⟨x, hx⟩)

end BieriCentre

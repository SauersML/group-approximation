/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Brick

/-!
# Brin's definition of `nV` by pairs of patterns

M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004) 163-192, Section 4.1 (for `2V`
Section 2), starts from **patterns**: the cube alone is a pattern, and halving one brick of a pattern across one of
the `n` directions gives a pattern. Two patterns with equally many bricks, numbered in any way, define a map: it
carries the brick with a given number in the first pattern to the brick with the same number in the second one,
replacing one address by the other. The group `nV` consists of the maps obtained in this way.

`mem_brinV_iff_patterns` says that these are exactly the elements of `brinV n`. A pair of numbered patterns is given
as a multiset of pairs of addresses, whose first members form a pattern and whose second members form a pattern.

For `n ≥ 3` some partitions of the cube into bricks are not patterns. The images of the bricks of a pattern under an
element of `nV` may be such a partition, so the pattern must be chosen with care: the second pattern in the proof is a
grid.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

variable {n : ℕ}

/-- **Patterns.** The cube alone is a pattern; replacing one brick of a pattern by its two halves on some tape `i`
gives a pattern. A pattern is given by the addresses of its bricks. -/
inductive IsPattern : Multiset (Address n) → Prop
  | whole : IsPattern {fun _ ↦ []}
  | halve (i : Fin n) (p : Address n) (s : Multiset (Address n)) :
      IsPattern (p ::ₘ s) → IsPattern ((p ++ one i [false]) ::ₘ (p ++ one i [true]) ::ₘ s)

/-- The bricks of a pattern cover the cube. -/
theorem IsPattern.exists_mem {s : Multiset (Address n)} (h : IsPattern s) (x : Cube n) :
    ∃ p ∈ s, x ∈ brick p := by
  induction h with
  | whole =>
    exact ⟨_, Multiset.mem_singleton_self _, ⟨x, funext fun i ↦ prepend_nil (x i)⟩⟩
  | halve i p s _ ih =>
    obtain ⟨q, hq, hx⟩ := ih
    rcases Multiset.mem_cons.1 hq with hqp | hq
    · rw [hqp] at hx
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨w, v, hw, rfl⟩ := exists_fill_one i 1 u
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
      refine ⟨p ++ one i [c], ?_, ⟨v, fill_append p (one i [c]) v⟩⟩
      cases c with
      | false => exact Multiset.mem_cons_self _ _
      | true => exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    · exact ⟨q, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq), hx⟩

/-! ### Halving all bricks of a part of a pattern -/

theorem IsPattern.halve_all (i : Fin n) (s : Multiset (Address n)) :
    ∀ t, IsPattern (s + t) → IsPattern
      (s.map (fun q ↦ q ++ one i [false]) + s.map (fun q ↦ q ++ one i [true]) + t) := by
  refine Multiset.induction_on s ?_ ?_
  · intro t h
    rw [Multiset.map_zero, Multiset.map_zero, add_zero]
    exact h
  · intro q s ih t h
    rw [Multiset.cons_add] at h
    have h1 := IsPattern.halve i q (s + t) h
    rw [← Multiset.add_cons, ← Multiset.add_cons] at h1
    have h2 := ih _ h1
    have e : (q ::ₘ s).map (fun q ↦ q ++ one i [false]) + (q ::ₘ s).map (fun q ↦ q ++ one i [true]) + t =
        s.map (fun q ↦ q ++ one i [false]) + s.map (fun q ↦ q ++ one i [true]) +
          ((q ++ one i [false]) ::ₘ (q ++ one i [true]) ::ₘ t) := by
      rw [Multiset.map_cons, Multiset.map_cons]
      simp only [← Multiset.singleton_add]
      abel
    rw [e]
    exact h2

theorem append_one_injective (i : Fin n) (c : Bool) :
    Function.Injective fun q : Address n ↦ q ++ one i [c] := by
  intro q q' h
  funext j
  have h1 : q j ++ one i [c] j = q' j ++ one i [c] j := congrFun h j
  exact List.append_cancel_right h1

/-- A grid is obtained by halving all bricks of a coarser one. -/
theorem cells_halve {M M' : Fin n → ℕ} (i : Fin n) (hi : M i = M' i + 1)
    (hne : ∀ j, j ≠ i → M j = M' j) : (cells M).val =
      (cells M').val.map (fun q ↦ q ++ one i [false]) +
        (cells M').val.map (fun q ↦ q ++ one i [true]) := by
  have hmem : ∀ (c : Bool) (r : Address n), r ∈ cells M' → r ++ one i [c] ∈ cells M := by
    intro c r hr
    refine mem_cells.2 fun j ↦ ?_
    rw [append_apply, List.length_append, length_one, mem_cells.1 hr j]
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj, hi, List.length_singleton]
    · rw [ite_eq_right hj, hne j hj, Nat.add_zero]
  refine (Multiset.Nodup.ext (cells M).nodup (Multiset.nodup_add.2
    ⟨(cells M').nodup.map (append_one_injective i false),
      (cells M').nodup.map (append_one_injective i true), ?_⟩)).2 fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · refine Multiset.disjoint_left.2 fun h1 h2 ↦ ?_
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.1 h1
    obtain ⟨r', _, hr'⟩ := Multiset.mem_map.1 h2
    have h3 : (r ++ one i [false] : Address n) i = (r' ++ one i [true] : Address n) i :=
      congrFun (hr.trans hr'.symm) i
    rw [append_apply, append_apply, one_self, one_self] at h3
    exact absurd (List.append_inj_right' h3 rfl) (by decide)
  · have hq' : ∀ j, (q j).length = M j := mem_cells.1 hq
    have h0 : q i ≠ [] := by
      intro h0
      have h1 := hq' i
      rw [h0, List.length_nil] at h1
      omega
    obtain ⟨r, c, hr, e⟩ : ∃ (r : Address n) (c : Bool), r ∈ cells M' ∧ r ++ one i [c] = q := by
      refine ⟨fun j ↦ if j = i then (q i).dropLast else q j, (q i).getLast h0,
        mem_cells.2 fun j ↦ ?_, funext fun j ↦ ?_⟩
      · by_cases hj : j = i
        · rw [ite_eq_left hj, List.length_dropLast, hq' i, hj, hi, Nat.add_sub_cancel]
        · rw [ite_eq_right hj, hq' j, hne j hj]
      · rw [append_apply]
        by_cases hj : j = i
        · rw [ite_eq_left hj, hj, one_self]
          exact List.dropLast_concat_getLast h0
        · rw [ite_eq_right hj, one_of_ne hj, List.append_nil]
    refine Multiset.mem_add.2 ?_
    cases c with
    | false => exact Or.inl (Multiset.mem_map.2 ⟨r, hr, e⟩)
    | true => exact Or.inr (Multiset.mem_map.2 ⟨r, hr, e⟩)
  · rcases Multiset.mem_add.1 hq with h | h
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
      exact hmem false r hr
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
      exact hmem true r hr

/-- Cutting one brick of a pattern into a grid gives a pattern. -/
theorem IsPattern.refine_grid {p : Address n} {t : Multiset (Address n)} (h : IsPattern (p ::ₘ t))
    (k : ℕ) : ∀ M : Fin n → ℕ, ∑ i, M i = k → IsPattern ((cells M).val.map (fun q ↦ p ++ q) + t) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hM
    by_cases h0 : ∀ i, M i = 0
    · have e : (cells M).val = {fun _ ↦ []} := by
        refine (Multiset.Nodup.ext (cells M).nodup (Multiset.nodup_singleton _)).2 fun q ↦ ?_
        rw [Multiset.mem_singleton]
        constructor
        · intro hq
          exact funext fun i ↦ List.eq_nil_of_length_eq_zero ((mem_cells.1 hq i).trans (h0 i))
        · intro hq
          rw [hq]
          exact mem_cells.2 fun i ↦ (h0 i).symm
      rw [e, Multiset.map_singleton, address_append_nil, Multiset.singleton_add]
      exact h
    · obtain ⟨i, hi⟩ := not_forall.1 h0
      obtain ⟨M', h1, h2⟩ : ∃ M' : Fin n → ℕ, M i = M' i + 1 ∧ ∀ j, j ≠ i → M j = M' j := by
        refine ⟨fun j ↦ if j = i then M i - 1 else M j, ?_, fun j hj ↦ (ite_eq_right hj).symm⟩
        show M i = (if i = i then M i - 1 else M i) + 1
        rw [ite_eq_left rfl]
        omega
      have hlt : ∑ j, M' j < k := by
        rw [← hM]
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hj : j = i
          · rw [hj, h1]
            exact Nat.le_succ _
          · exact (h2 j hj).ge
        · rw [h1]
          exact Nat.lt_succ_self _
      have h3 := IsPattern.halve_all i _ _ (ih _ hlt M' rfl)
      have e : ∀ c : Bool,
          ((cells M').val.map (fun q ↦ p ++ q)).map (fun q ↦ q ++ one i [c]) =
            ((cells M').val.map (fun q ↦ q ++ one i [c])).map (fun q ↦ p ++ q) := by
        intro c
        rw [Multiset.map_map, Multiset.map_map]
        exact Multiset.map_congr rfl fun q _ ↦ address_append_assoc p q (one i [c])
      rw [e false, e true, ← Multiset.map_add, ← cells_halve i h1 h2] at h3
      exact h3

/-- Every grid is a pattern. -/
theorem isPattern_cells (M : Fin n → ℕ) : IsPattern (cells M).val := by
  have h : IsPattern ((fun _ ↦ [] : Address n) ::ₘ 0) := IsPattern.whole
  have h1 := h.refine_grid _ M rfl
  have e : (fun q : Address n ↦ (fun _ ↦ [] : Address n) ++ q) = id := rfl
  rw [e, Multiset.map_id, add_zero] at h1
  exact h1

/-- Cutting each brick `p` of a part of a pattern into a grid of its own gives a pattern. -/
theorem IsPattern.refine_all (K : Address n → Fin n → ℕ) (s : Multiset (Address n)) :
    ∀ t, IsPattern (s + t) →
      IsPattern ((s.bind fun p ↦ (cells (K p)).val.map (fun q ↦ p ++ q)) + t) := by
  refine Multiset.induction_on s ?_ ?_
  · intro t h
    rw [Multiset.zero_bind]
    exact h
  · intro p s ih t h
    rw [Multiset.cons_add] at h
    have h1 := h.refine_grid _ (K p) rfl
    rw [add_left_comm] at h1
    have h2 := ih _ h1
    rw [Multiset.cons_bind, add_assoc, add_left_comm]
    exact h2

/-! ### The comparison -/

/-- **`brinV n` is Brin's group `nV`**: a permutation of the cube belongs to it exactly when two numbered patterns
define it. Numbers are not recorded, since only the pairing matters. -/
theorem mem_brinV_iff_patterns (f : Equiv.Perm (Cube n)) : f ∈ brinV n ↔
    ∃ s : Multiset (Address n × Address n), IsPattern (s.map Prod.fst) ∧ IsPattern (s.map Prod.snd) ∧
      ∀ x ∈ s, ReplacesPrefixes f x.1 x.2 := by
  constructor
  swap
  · rintro ⟨s, h1, -, h3⟩
    refine mem_brinV_of_local fun x ↦ ?_
    obtain ⟨p, hp, hx⟩ := h1.exists_mem x
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨y.1, y.2, hx, h3 y hy⟩
  intro hf
  obtain ⟨N, hN⟩ := exists_depth ⟨f, hf⟩
  have hN' : ∀ p : Address n, ∃ a, (∀ i, (p i).length = N) → ReplacesPrefixes f p a := by
    intro p
    by_cases hp : ∀ i, (p i).length = N
    · obtain ⟨a, ha⟩ := hN p fun i ↦ (hp i).ge
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨p, fun h ↦ (hp h).elim⟩
  choose a ha using hN'
  -- the second pattern will be the grid with words of length `M`
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ cells fun _ : Fin n ↦ N, ∀ i, (a p i).length ≤ M :=
    ⟨(cells fun _ : Fin n ↦ N).sup fun p ↦ Finset.univ.sup fun i ↦ (a p i).length, fun p hp i ↦
      (Finset.le_sup (f := fun i ↦ (a p i).length) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun p ↦ Finset.univ.sup fun i ↦ (a p i).length) hp)⟩
  let K : Address n → Fin n → ℕ := fun p i ↦ M - (a p i).length
  let I : Finset (Σ _ : Address n, Address n) := (cells fun _ ↦ N).sigma fun p ↦ cells (K p)
  have hI : ∀ x ∈ I, (∀ i, (x.1 i).length = N) ∧ ∀ i, (x.2 i).length = M - (a x.1 i).length :=
    fun x hx ↦ ⟨mem_cells.1 (Finset.mem_sigma.1 hx).1, mem_cells.1 (Finset.mem_sigma.1 hx).2⟩
  refine ⟨I.val.map fun x ↦ (x.1 ++ x.2, a x.1 ++ x.2), ?_, ?_, fun y hy ↦ ?_⟩
  · -- the sources: each brick `p` of the first grid is cut into a grid of its own
    have e : (I.val.map fun x ↦ (x.1 ++ x.2, a x.1 ++ x.2)).map Prod.fst =
        (cells fun _ ↦ N).val.bind fun p ↦ (cells (K p)).val.map (fun q ↦ p ++ q) := by
      rw [Multiset.map_map]
      show ((cells fun _ ↦ N).val.bind fun p ↦ (cells (K p)).val.map (Sigma.mk p)).map _ = _
      rw [Multiset.map_bind]
      refine congrArg (Multiset.bind _) (funext fun p ↦ ?_)
      rw [Multiset.map_map]
      rfl
    have h1 : IsPattern ((cells fun _ : Fin n ↦ N).val + 0) := by
      rw [add_zero]
      exact isPattern_cells _
    have h2 := IsPattern.refine_all K _ _ h1
    rw [add_zero] at h2
    rw [e]
    exact h2
  · -- the targets: the whole grid with words of length `M`
    have e : (I.val.map fun x ↦ (x.1 ++ x.2, a x.1 ++ x.2)).map Prod.snd = (cells fun _ ↦ M).val := by
      rw [Multiset.map_map]
      refine (Multiset.Nodup.ext (Multiset.Nodup.map_on (fun x hx y hy h ↦ ?_) I.nodup)
        (cells fun _ : Fin n ↦ M).nodup).2 fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨p, c⟩ := x
        obtain ⟨p', c'⟩ := y
        have hp : ∀ i, (p i).length = N := (hI _ hx).1
        have hp' : ∀ i, (p' i).length = N := (hI _ hy).1
        have h' : a p ++ c = a p' ++ c' := h
        have h1 : fill p (fill c fun _ _ ↦ false) = fill p' (fill c' fun _ _ ↦ false) := by
          refine f.injective ?_
          rw [ha p hp _, ha p' hp' _, ← fill_append, ← fill_append, h']
        have h2 := congrArg (firsts fun _ ↦ N) h1
        rw [firsts_fill hp, firsts_fill hp'] at h2
        subst h2
        have h3 : ∀ i, a p i ++ c i = a p i ++ c' i := congrFun h'
        rw [show c = c' from funext fun i ↦ List.append_cancel_left (h3 i)]
      · obtain ⟨⟨p, c⟩, hx, rfl⟩ := Multiset.mem_map.1 hq
        have hc : ∀ i, (c i).length = M - (a p i).length := (hI _ hx).2
        refine mem_cells.2 fun i ↦ ?_
        show (a p i ++ c i).length = M
        rw [List.length_append, hc i]
        exact Nat.add_sub_of_le (hM p (mem_cells.2 (hI _ hx).1) i)
      · have hq' : ∀ i, (q i).length = M := mem_cells.1 hq
        obtain ⟨p, v, hp, hv⟩ := exists_fill (fun _ ↦ N) (f⁻¹ (fill q fun _ _ ↦ false))
        have h1 : fill (a p) v = fill q fun _ _ ↦ false := by
          rw [← ha p hp v, ← hv]
          exact f.apply_symm_apply _
        obtain ⟨c, hc⟩ := exists_append_of_fill_eq h1 fun i ↦
          (hM p (mem_cells.2 hp) i).trans (hq' i).ge
        have hcl : ∀ i, (c i).length = M - (a p i).length := by
          intro i
          have h2 := hq' i
          rw [← hc, append_apply, List.length_append] at h2
          omega
        have hx : (⟨p, c⟩ : Σ _ : Address n, Address n) ∈ I :=
          Finset.mem_sigma.2 ⟨mem_cells.2 hp, mem_cells.2 hcl⟩
        exact Multiset.mem_map.2 ⟨⟨p, c⟩, hx, hc⟩
    rw [e]
    exact isPattern_cells _
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact (ha x.1 (hI x hx).1).append x.2

end BrinNvKazhdan

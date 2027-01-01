/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Cube

/-!
# A random open path, on a network of degree at most three

From the current vertex choose uniformly among the open neighbours from which
`A` is still reachable. The probability of a path is, up to a power of two,
the number of legal colourings of the network without the edges of the path.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (ends : E → V × V)

/-- There is an edge from `a` to `b`. -/
def SAdj (a b : V) : Prop := ∃ e, ends e = (a, b) ∨ ends e = (b, a)

/-- Close all edges at the vertices of `U`. -/
def avoid (U : Finset V) (ω : E → Bool) : E → Bool :=
  fun e => if (ends e).1 ∈ U ∨ (ends e).2 ∈ U then false else ω e

/-- The neighbours of `x` from which `A` is reachable off the visited set. -/
noncomputable def cands (A : Set V) (U : Finset V) (x : V) (ω : E → Bool) : Finset V :=
  univ.filter fun y => Adj ends ω x y ∧ y ∉ insert x U ∧
    ∃ a ∈ A, Conn ends (avoid ends (insert x U) ω) y a

/-- The product of the numbers of choices along a path. -/
noncomputable def prodC (A : Set V) (ω : E → Bool) : Finset V → V → List V → ℝ
  | _, _, [] => 1
  | U, x, y :: r => ((cands ends A U x ω).card : ℝ) * prodC A ω (insert x U) y r

/-- Paths from `x` that avoid `U` and stop at their first vertex in `A`. -/
def IsPath (A : Set V) (U : Finset V) (x : V) (l : List V) : Prop :=
  l.head? = some x ∧ l.IsChain (SAdj ends) ∧ (∀ v ∈ l, v ∉ U) ∧
    (∃ a ∈ A, l.getLast? = some a) ∧ ∀ v ∈ l.dropLast, v ∉ A

noncomputable def paths (A : Set V) (U : Finset V) (x : V) :
    Finset {l : List V // l.Nodup} :=
  univ.filter fun l => IsPath ends A U x l.1

variable {ends} {ω : E → Bool} {A T : Set V} {U : Finset V} {x y : V}

theorem Adj.sadj {a b : V} (h : Adj ends ω a b) : SAdj ends a b := by
  obtain ⟨e, _, h⟩ := h
  exact ⟨e, h⟩

theorem adj_avoid {a b : V} :
    Adj ends (avoid ends U ω) a b ↔ Adj ends ω a b ∧ a ∉ U ∧ b ∉ U := by
  constructor
  · rintro ⟨e, he, h⟩
    unfold avoid at he
    split_ifs at he with hc
    push Not at hc
    refine ⟨⟨e, he, h⟩, ?_⟩
    rcases h with h | h <;> rw [h] at hc
    · exact hc
    · exact ⟨hc.2, hc.1⟩
  · rintro ⟨⟨e, he, h⟩, ha, hb⟩
    refine ⟨e, ?_, h⟩
    unfold avoid
    rw [if_neg, he]
    rcases h with h | h <;> rw [h] <;> simp [ha, hb]

theorem first_step {b : V} (h : Conn ends (avoid ends U ω) x b) :
    b = x ∨ ∃ y, y ≠ x ∧ Adj ends (avoid ends U ω) x y ∧
      Conn ends (avoid ends (insert x U) ω) y b := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ s ih =>
    by_cases hc : c = x
    · exact Or.inl hc
    right
    rcases ih with rfl | ⟨y, hy, hxy, hyb⟩
    · exact ⟨c, hc, s, .refl _ _ _⟩
    by_cases hb : b = x
    · exact ⟨c, hc, hb ▸ s, .refl _ _ _⟩
    refine ⟨y, hy, hxy, hyb.tail ?_⟩
    rw [adj_avoid] at s ⊢
    refine ⟨s.1, ?_, ?_⟩ <;> rw [mem_insert, not_or]
    · exact ⟨hb, s.2.1⟩
    · exact ⟨hc, s.2.2⟩

theorem cands_nonempty (hxA : x ∉ A) (hxU : x ∉ U) :
    (cands ends A U x ω).Nonempty ↔ ∃ a ∈ A, Conn ends (avoid ends U ω) x a := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hxy, hyU, a, ha, c⟩ := (mem_filter.1 hy).2
    rw [mem_insert, not_or] at hyU
    have s : Adj ends (avoid ends U ω) x y := adj_avoid.2 ⟨hxy, hxU, hyU.2⟩
    refine ⟨a, ha, ((Conn.refl _ _ _).tail s).trans (c.mono fun e he => ?_)⟩
    unfold avoid at he ⊢
    split_ifs at he with hc
    rw [if_neg, he]
    exact fun h => hc (h.imp (mem_insert_of_mem) (mem_insert_of_mem))
  · rintro ⟨a, ha, c⟩
    rcases first_step c with rfl | ⟨y, hy, hxy, hya⟩
    · exact (hxA ha).elim
    rw [adj_avoid] at hxy
    refine ⟨y, mem_filter.2 ⟨mem_univ _, hxy.1, ?_, a, ha, hya⟩⟩
    rw [mem_insert, not_or]
    exact ⟨hy, hxy.2.2⟩

theorem paths_of_mem (hx : x ∈ A) (hxU : x ∉ U) :
    paths ends A U x = {⟨[x], List.nodup_singleton x⟩} := by
  ext l
  rw [paths, mem_filter, mem_singleton]
  constructor
  · rintro ⟨-, h1, -, -, -, h5⟩
    obtain ⟨l, hl⟩ := l
    cases l with
    | nil => simp at h1
    | cons a r =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      cases r with
      | nil => rfl
      | cons b r => exact (h5 a (by simp) hx).elim
  · rintro rfl
    refine ⟨mem_univ _, rfl, List.isChain_singleton _, ?_, ⟨x, hx, rfl⟩, by simp⟩
    simpa using hxU

theorem isPath_cons (hxA : x ∉ A) (hxU : x ∉ U) (l : List V) (hl : l.Nodup) :
    IsPath ends A U x l ↔ ∃ y r, l = x :: y :: r ∧ SAdj ends x y ∧
      IsPath ends A (insert x U) y (y :: r) := by
  constructor
  · rintro ⟨h1, h2, h3, ⟨a, ha, h4⟩, h5⟩
    cases l with
    | nil => simp at h1
    | cons b r =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      cases r with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h4
        exact (hxA (h4 ▸ ha)).elim
      | cons y r =>
        rw [List.isChain_cons_cons] at h2
        have hb : b ∉ y :: r := (List.nodup_cons.1 hl).1
        refine ⟨y, r, rfl, h2.1, rfl, h2.2, fun v hv => ?_, ⟨a, ha, ?_⟩, fun v hv => ?_⟩
        · rw [mem_insert, not_or]
          exact ⟨fun h => hb (h ▸ hv), h3 v (List.mem_cons_of_mem _ hv)⟩
        · rwa [List.getLast?_cons_cons] at h4
        · exact h5 v (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hv)
  · rintro ⟨y, r, rfl, hxy, -, h2, h3, ⟨a, ha, h4⟩, h5⟩
    refine ⟨rfl, List.isChain_cons_cons.2 ⟨hxy, h2⟩, fun v hv => ?_, ⟨a, ha, ?_⟩,
      fun v hv => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hxU
      · exact fun h => h3 v hv (mem_insert_of_mem h)
    · rwa [List.getLast?_cons_cons]
    · rw [List.dropLast_cons_cons] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hxA
      · exact h5 v hv

/-- The path is open. -/
def Opn (ends : E → V × V) (ω : E → Bool) (l : List V) : Prop := l.IsChain (Adj ends ω)

theorem IsPath.head_eq {l : List V} (h : IsPath ends A U x l) : ∃ r, l = x :: r := by
  obtain ⟨h1, -⟩ := h
  cases l with
  | nil => simp at h1
  | cons a r =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    exact ⟨r, by rw [h1]⟩

/-- The probabilities of the paths add up to the probability of reaching `A`. -/
theorem sum_paths (ω : E → Bool) (hxU : x ∉ U) :
    ∑ l ∈ paths ends A U x, ind (Opn ends ω l.1) / prodC ends A ω U x l.1.tail
      = ind (∃ a ∈ A, Conn ends (avoid ends U ω) x a) := by
  induction hn : (univ \ U).card using Nat.strong_induction_on generalizing U x with
  | _ n ih =>
    by_cases hx : x ∈ A
    · rw [paths_of_mem hx hxU, sum_singleton,
        ind_true (show ∃ a ∈ A, Conn ends (avoid ends U ω) x a from ⟨x, hx, .refl _ _ _⟩),
        ind_true (show Opn ends ω [x] from List.isChain_singleton _)]
      simp [prodC]
    set C := cands ends A U x ω with hC
    have hlt : (univ \ insert x U).card < n := by
      rw [← hn]
      refine card_lt_card ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _),
        fun h => ?_⟩
      have := h (mem_sdiff.2 ⟨mem_univ x, hxU⟩)
      exact (mem_sdiff.1 this).2 (mem_insert_self _ _)
    let N : Finset V := univ.filter fun y => SAdj ends x y ∧ y ∉ insert x U
    let cons : V → {l : List V // l.Nodup} → {l : List V // l.Nodup} := fun _ l =>
      if h : x ∉ l.1 then ⟨x :: l.1, List.nodup_cons.2 ⟨h, l.2⟩⟩ else l
    have notin : ∀ y, ∀ l ∈ paths ends A (insert x U) y, x ∉ l.1 := by
      intro y l hl h
      exact (mem_filter.1 hl).2.2.2.1 x h (mem_insert_self _ _)
    have val : ∀ y, ∀ l ∈ paths ends A (insert x U) y, (cons y l).1 = x :: l.1 := by
      intro y l hl
      simp only [cons, dif_pos (notin y l hl)]
    have split : paths ends A U x
        = N.biUnion fun y => (paths ends A (insert x U) y).image (cons y) := by
      ext l
      rw [mem_biUnion]
      constructor
      · intro hl
        obtain ⟨y, r, e, hxy, hp⟩ :=
          (isPath_cons hx hxU l.1 l.2).1 (mem_filter.1 hl).2
        have hnd : (y :: r).Nodup := by
          have := l.2
          rw [e] at this
          exact (List.nodup_cons.1 this).2
        have hm : ⟨y :: r, hnd⟩ ∈ paths ends A (insert x U) y :=
          mem_filter.2 ⟨mem_univ _, hp⟩
        refine ⟨y, mem_filter.2 ⟨mem_univ _, hxy, hp.2.2.1 y List.mem_cons_self⟩,
          mem_image.2 ⟨_, hm, Subtype.ext ?_⟩⟩
        rw [val y _ hm, e]
      · rintro ⟨y, hy, hl⟩
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hl
        have hp := (mem_filter.1 hm).2
        obtain ⟨r, e⟩ := hp.head_eq
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        refine (isPath_cons hx hxU _ (cons y m).2).2
          ⟨y, r, by rw [val y m hm, e], (mem_filter.1 hy).2.1, e ▸ hp⟩
    rw [split, sum_biUnion]
    swap
    · intro y _ z _ hyz
      rw [Function.onFun, disjoint_left]
      intro l h1 h2
      obtain ⟨m, hm, rfl⟩ := mem_image.1 h1
      obtain ⟨m', hm', e⟩ := mem_image.1 h2
      have e' : m'.1 = m.1 := by
        have := congrArg Subtype.val e
        rw [val y m hm, val z m' hm'] at this
        exact (List.cons.inj this).2
      have a := (mem_filter.1 hm).2.1
      have b := (mem_filter.1 hm').2.1
      rw [e', a] at b
      exact hyz (Option.some.inj b)
    have step : ∀ y ∈ N,
        ∑ l ∈ (paths ends A (insert x U) y).image (cons y),
            ind (Opn ends ω l.1) / prodC ends A ω U x l.1.tail
          = if y ∈ C then 1 / (C.card : ℝ) else 0 := by
      intro y hy
      have hyU : y ∉ insert x U := (mem_filter.1 hy).2.2
      rw [sum_image]
      swap
      · intro a ha b hb hab
        apply Subtype.ext
        have := congrArg Subtype.val hab
        rw [val y a ha, val y b hb] at this
        exact (List.cons.inj this).2
      have term : ∀ l ∈ paths ends A (insert x U) y,
          ind (Opn ends ω (cons y l).1) / prodC ends A ω U x (cons y l).1.tail
            = (ind (Adj ends ω x y) / C.card)
              * (ind (Opn ends ω l.1) / prodC ends A ω (insert x U) y l.1.tail) := by
        intro l hl
        obtain ⟨r, e⟩ := (mem_filter.1 hl).2.head_eq
        rw [val y l hl, e]
        have o : Opn ends ω (x :: y :: r) ↔ Adj ends ω x y ∧ Opn ends ω (y :: r) :=
          List.isChain_cons_cons
        rw [show ind (Opn ends ω (x :: y :: r))
            = ind (Adj ends ω x y ∧ Opn ends ω (y :: r)) from congrArg ind (propext o),
          ind_and]
        simp only [List.tail_cons, prodC, ← hC]
        rw [div_mul_div_comm]
      rw [sum_congr rfl term, ← mul_sum, ih _ hlt hyU rfl]
      by_cases hc : y ∈ C
      · obtain ⟨hxy, _, hr⟩ := (mem_filter.1 hc).2
        rw [if_pos hc, ind_true hxy, ind_true hr, mul_one]
      · rw [if_neg hc]
        by_cases hxy : Adj ends ω x y
        · rw [ind_false (P := ∃ a ∈ A, Conn ends (avoid ends (insert x U) ω) y a),
            mul_zero]
          exact fun h => hc (mem_filter.2 ⟨mem_univ _, hxy, hyU, h⟩)
        · rw [ind_false hxy, zero_div, zero_mul]
    have CN : C ⊆ N := by
      intro y hy
      obtain ⟨hxy, hyU, _⟩ := (mem_filter.1 hy).2
      exact mem_filter.2 ⟨mem_univ _, hxy.sadj, hyU⟩
    rw [sum_congr rfl step, sum_ite_mem, inter_eq_right.2 CN, sum_const, nsmul_eq_mul]
    by_cases h : C.Nonempty
    · rw [ind_true ((cands_nonempty hx hxU).1 h), mul_one_div_cancel]
      exact_mod_cast (card_pos.2 h).ne'
    · rw [ind_false (fun c => h ((cands_nonempty hx hxU).2 c)),
        not_nonempty_iff_eq_empty.1 h]
      simp

/-- Adding a vertex to `S` doubles the number of colourings if its cluster
is new, and keeps it otherwise. -/
theorem count_insert {S : Finset V} (hxS : x ∉ S) (hxA : x ∉ A) :
    count ends ↑(insert x S) A ω = count ends ↑S A ω *
      (if ∃ z, (z ∈ S ∨ z ∈ A) ∧ Conn ends ω x z then 1 else 2) := by
  let ext : (V → Bool) × Bool → (V → Bool) := fun q => Function.update q.1 x q.2
  have key : ∀ τ : V → Bool, Legal ends ↑S A ω τ →
      ∑ b : Bool, ind (Legal ends ↑(insert x S) A ω (ext (τ, b)))
        = if ∃ z, (z ∈ S ∨ z ∈ A) ∧ Conn ends ω x z then 1 else 2 := by
    intro τ hτ
    have τx : τ x = false := by
      by_contra h
      exact hxS (hτ.1 x (by simpa using h))
    have hne : ∀ b v, v ≠ x → ext (τ, b) v = τ v := fun b v h =>
      Function.update_of_ne h _ _
    have hx' : ∀ b, ext (τ, b) x = b := fun b => Function.update_self _ _ _
    -- a legal extension is given by the value at `x`
    have char : ∀ b, Legal ends ↑(insert x S) A ω (ext (τ, b)) ↔
        (b = true → ∀ a, Conn ends ω a x → a ∉ A) ∧
        (∀ s ∈ S, Conn ends ω s x → τ s = b) := by
      intro b
      constructor
      · intro h
        refine ⟨fun hb a c => h.2.1 x a (by rw [hx', hb]) c, fun s hs c => ?_⟩
        have hsx : s ≠ x := fun e => hxS (e ▸ hs)
        rcases hb : b
        · by_contra hts
          rw [Bool.not_eq_false] at hts
          have := h.2.2 s x (by rw [hne _ _ hsx]; exact hts) c.symm
            (by simp)
          rw [hx', hb] at this
          exact Bool.false_ne_true this
        · have := h.2.2 x s (by rw [hx', hb]) c (by simp [hs])
          rwa [hne _ _ hsx] at this
      · rintro ⟨h1, h2⟩
        refine ⟨fun v hv => ?_, fun v u hv c => ?_, fun v u hv c hu => ?_⟩
        · by_cases hvx : v = x
          · simp [hvx]
          · rw [hne _ _ hvx] at hv
            exact coe_insert x S ▸ Set.mem_insert_of_mem _ (hτ.1 v hv)
        · by_cases hvx : v = x
          · subst hvx
            rw [hx'] at hv
            exact h1 hv u c
          · rw [hne _ _ hvx] at hv
            exact hτ.2.1 v u hv c
        · by_cases hvx : v = x
          · subst hvx
            rw [hx'] at hv
            by_cases hux : u = v
            · rw [hux, hx', hv]
            · have hu' : u ∈ S := by
                rw [coe_insert, Set.mem_insert_iff] at hu
                exact mem_coe.1 (hu.resolve_left hux)
              rw [hne _ _ hux, h2 u hu' c, hv]
          · rw [hne _ _ hvx] at hv
            by_cases hux : u = x
            · rw [hux, hx']
              have hvS : v ∈ S := mem_coe.1 (hτ.1 v hv)
              rw [← h2 v hvS (hux ▸ c.symm)]
              exact hv
            · rw [hne _ _ hux]
              refine hτ.2.2 v u hv c ?_
              rw [coe_insert, Set.mem_insert_iff] at hu
              exact hu.resolve_left hux
    have val : ∀ b, ind (Legal ends ↑(insert x S) A ω (ext (τ, b)))
      = ind ((b = true → ∀ a, Conn ends ω a x → a ∉ A) ∧
          (∀ s ∈ S, Conn ends ω s x → τ s = b)) :=
      fun b => congrArg ind (propext (char b))
    rw [Fintype.sum_bool, val true, val false]
    by_cases hA : ∃ a ∈ A, Conn ends ω x a
    · obtain ⟨a, ha, ca⟩ := hA
      have red : ∀ s ∈ S, Conn ends ω s x → τ s = false := by
        intro s _ c
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hτ.2.1 s a h (ca.symm.trans c.symm) ha
      rw [if_pos ⟨a, Or.inr ha, ca⟩, ind_false, ind_true, zero_add]
      · exact ⟨fun h => (Bool.false_ne_true h).elim, red⟩
      · exact fun h => h.1 rfl a ca.symm ha
    by_cases hS : ∃ s ∈ S, Conn ends ω x s
    · obtain ⟨s, hs, cs⟩ := hS
      have same : ∀ s' ∈ S, Conn ends ω s' x → τ s' = τ s := by
        intro s' hs' c
        have cc : Conn ends ω s' s := c.trans cs
        rcases hb : τ s
        · by_contra h
          rw [Bool.not_eq_false] at h
          have := hτ.2.2 s' s h cc.symm (mem_coe.2 hs)
          rw [hb] at this
          exact Bool.false_ne_true this
        · exact hτ.2.2 s s' hb cc (mem_coe.2 hs')
      have iff : ∀ b, ((b = true → ∀ a, Conn ends ω a x → a ∉ A) ∧
          (∀ s ∈ S, Conn ends ω s x → τ s = b)) ↔ b = τ s := by
        intro b
        constructor
        · exact fun h => (h.2 s hs cs.symm).symm
        · rintro rfl
          exact ⟨fun _ a c ha => hA ⟨a, ha, c.symm⟩, same⟩
      rw [if_pos ⟨s, Or.inl hs, cs⟩,
        show ind _ = ind (true = τ s) from congrArg ind (propext (iff true)),
        show ind _ = ind (false = τ s) from congrArg ind (propext (iff false))]
      cases τ s <;> simp [ind]
    have free : ∀ b : Bool, (b = true → ∀ a, Conn ends ω a x → a ∉ A) ∧
        (∀ s ∈ S, Conn ends ω s x → τ s = b) :=
      fun b => ⟨fun _ a c ha => hA ⟨a, ha, c.symm⟩,
        fun s hs c => (hS ⟨s, hs, c.symm⟩).elim⟩
    rw [if_neg, ind_true (free true), ind_true (free false)]
    · norm_num
    · rintro ⟨z, hz | hz, c⟩
      · exact hS ⟨z, hz, c⟩
      · exact hA ⟨z, hz, c⟩
  -- restrict a colouring of `insert x S` to `S`
  have restrict : ∀ σ, Legal ends ↑(insert x S) A ω σ →
      Legal ends ↑S A ω (Function.update σ x false) := by
    intro σ h
    have hne : ∀ v, Function.update σ x false v = true → v ≠ x ∧ σ v = true := by
      intro v hv
      by_cases hvx : v = x
      · rw [hvx, Function.update_self] at hv
        exact (Bool.false_ne_true hv).elim
      · rw [Function.update_of_ne hvx] at hv
        exact ⟨hvx, hv⟩
    refine ⟨fun v hv => ?_, fun v u hv c => h.2.1 v u (hne v hv).2 c,
      fun v u hv c hu => ?_⟩
    · have := h.1 v (hne v hv).2
      rw [coe_insert, Set.mem_insert_iff] at this
      exact this.resolve_left (hne v hv).1
    · have hux : u ≠ x := fun e => hxS (mem_coe.1 (e ▸ hu))
      rw [Function.update_of_ne hux]
      exact h.2.2 v u (hne v hv).2 c (coe_insert x S ▸ Set.mem_insert_of_mem _ hu)
  have total : count ends ↑(insert x S) A ω
      = ∑ τ ∈ univ.filter (fun τ => Legal ends ↑S A ω τ),
          ∑ b : Bool, ind (Legal ends ↑(insert x S) A ω (ext (τ, b))) := by
    let s : Finset (V → Bool) := univ.filter fun τ => Legal ends ↑S A ω τ
    have fx : ∀ τ ∈ s, τ x = false := by
      intro τ hτ
      by_contra h
      exact hxS (mem_coe.1 ((mem_filter.1 hτ).2.1 x (by simpa using h)))
    have lhs : count ends ↑(insert x S) A ω
        = ∑ σ ∈ (s ×ˢ univ).image ext,
            ind (Legal ends ↑(insert x S) A ω σ) := by
      refine (sum_subset (subset_univ _) fun σ _ hσ => ind_false fun h => hσ ?_).symm
      refine mem_image.2 ⟨(Function.update σ x false, σ x), mem_product.2
        ⟨mem_filter.2 ⟨mem_univ _, restrict σ h⟩, mem_univ _⟩, ?_⟩
      simp [ext]
    rw [lhs, sum_image, sum_product]
    rintro ⟨τ, b⟩ h1 ⟨τ', b'⟩ h2 h
    have e1 := fx τ (mem_product.1 h1).1
    have e2 := fx τ' (mem_product.1 h2).1
    have hb : b = b' := by
      have := congrFun h x
      simpa [ext] using this
    have ht : τ = τ' := by
      funext v
      by_cases hv : v = x
      · rw [hv, e1, e2]
      · have := congrFun h v
        simpa [ext, Function.update_of_ne hv] using this
    rw [ht, hb]
  have cnt : count ends ↑S A ω = (univ.filter fun τ => Legal ends ↑S A ω τ).card := by
    rw [card_filter, Nat.cast_sum, count]
    exact sum_congr rfl fun τ _ => by simp only [ind, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  rw [total, sum_congr rfl fun τ hτ => key τ (mem_filter.1 hτ).2, sum_const,
    nsmul_eq_mul, ← cnt]

theorem count_singleton_mem (hx : x ∈ A) : count ends ↑({x} : Finset V) A ω = 1 := by
  rw [count, sum_eq_single (fun _ => false)]
  · exact ind_true ⟨fun v h => by simp at h, fun v u h => by simp at h,
      fun v u h => by simp at h⟩
  · intro σ _ hσ
    refine ind_false fun h => hσ (funext fun v => ?_)
    by_contra hv
    rw [Bool.not_eq_false] at hv
    have hvx : v = x := by simpa using h.1 v hv
    exact h.2.1 v v hv (.refl _ _ _) (hvx ▸ hx)
  · simp

end PercolationDecay.Net

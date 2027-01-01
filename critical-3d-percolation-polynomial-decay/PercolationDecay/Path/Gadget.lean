/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Comparison

/-!
# The path comparison on any finite network

Replace each vertex by a path of always open edges, and attach the old edges to
different vertices of that path. All degrees become at most three.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (ends : E → V × V)

/-- One slot for each edge, and one more. -/
abbrev Slot (E : Type*) [Fintype E] := Fin (Fintype.card E + 1)

noncomputable def slot (e : E) : Slot E := (Fintype.equivFin E e).castSucc

noncomputable def gEnds :
    E ⊕ V × Fin (Fintype.card E) → (V × Slot E) × (V × Slot E) :=
  Sum.elim (fun e => (((ends e).1, slot e), ((ends e).2, slot e)))
    (fun q => ((q.1, q.2.castSucc), (q.1, q.2.succ)))

variable {ends}

theorem gEnds_simple (e e' : E ⊕ V × Fin (Fintype.card E))
    (h : gEnds ends e = gEnds ends e' ∨ gEnds ends e = (gEnds ends e').swap) :
    e = e' := by
  have inj : ∀ a b : E, slot a = slot b → a = b := fun a b h =>
    (Fintype.equivFin E).injective (Fin.castSucc_injective _ h)
  have ne : ∀ k : Fin (Fintype.card E), k.castSucc ≠ k.succ :=
    fun k => (Fin.castSucc_lt_succ).ne
  rcases e with a | ⟨v, k⟩ <;> rcases e' with b | ⟨w, j⟩ <;>
    simp only [gEnds, Sum.elim_inl, Sum.elim_inr, Prod.swap_prod_mk, Prod.mk.injEq]
      at h
  · rcases h with h | h
    · exact congrArg _ (inj _ _ h.1.2)
    · exact congrArg _ (inj _ _ h.1.2)
  · rcases h with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · exact (ne j (h1.symm.trans h2)).elim
    · exact (ne j (h2.symm.trans h1)).elim
  · rcases h with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · exact (ne k (h1.trans h2.symm)).elim
    · exact (ne k (h1.trans h2.symm)).elim
  · rcases h with ⟨⟨rfl, h1⟩, -, -⟩ | ⟨⟨rfl, h1⟩, -, h2⟩
    · rw [Fin.castSucc_injective _ h1]
    · have a : (k : ℕ) = j + 1 := by simpa using congrArg Fin.val h1
      have b : (k : ℕ) + 1 = j := by simpa using congrArg Fin.val h2
      omega

/-- The neighbours in the expanded network. -/
theorem gadget_nbr {v w : V} {i j : Slot E} (h : SAdj (gEnds ends) (v, i) (w, j))
    (hne : (w, j) ≠ (v, i)) :
    (w = v ∧ (j.val = i.val + 1 ∨ j.val + 1 = i.val)) ∨
    (j = i ∧ ∃ e, slot e = i ∧ ((ends e = (v, w)) ∨ ends e = (w, v))) := by
  obtain ⟨e | ⟨u, k⟩, h⟩ := h
  · right
    rcases h with h | h <;> simp only [gEnds, Sum.elim_inl, Prod.mk.injEq] at h
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨h4.symm.trans h2, e, h2, Or.inl (Prod.ext h1 h3)⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨h2.symm.trans h4, e, h4, Or.inr (Prod.ext h1 h3)⟩
  · left
    rcases h with h | h <;> simp only [gEnds, Sum.elim_inr, Prod.mk.injEq] at h
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      refine ⟨h3.symm.trans h1, Or.inl ?_⟩
      rw [← h2, ← h4]
      simp
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      refine ⟨h1.symm.trans h3, Or.inr ?_⟩
      rw [← h2, ← h4]
      simp

theorem gadget_deg (x : V × Slot E) :
    (nbrs (gEnds ends) x).card ≤ 3 ∧ (x.2.val = 0 → (nbrs (gEnds ends) x).card ≤ 2) := by
  obtain ⟨v, i⟩ := x
  set up := (nbrs (gEnds ends) (v, i)).filter
    (fun y => y.1 = v ∧ y.2.val = i.val + 1) with hup
  set down := (nbrs (gEnds ends) (v, i)).filter
    (fun y => y.1 = v ∧ y.2.val + 1 = i.val) with hdown
  set old := (nbrs (gEnds ends) (v, i)).filter
    (fun y => y.2 = i ∧ ∃ e, slot e = i ∧ (ends e = (v, y.1) ∨ ends e = (y.1, v)))
    with hold
  have cover : nbrs (gEnds ends) (v, i) ⊆ up ∪ down ∪ old := by
    intro y hy
    have h := (mem_filter.1 hy).2
    simp only [mem_union, hup, hdown, hold, mem_filter]
    rcases gadget_nbr h.2 h.1 with ⟨h1, h2 | h2⟩ | h1
    · exact Or.inl (Or.inl ⟨hy, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hy, h1, h2⟩)
    · exact Or.inr ⟨hy, h1⟩
  have c1 : up.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    have a' := (mem_filter.1 ha).2
    have b' := (mem_filter.1 hb).2
    exact Prod.ext (a'.1.trans b'.1.symm) (Fin.ext (a'.2.trans b'.2.symm))
  have c2 : down.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    have a' := (mem_filter.1 ha).2
    have b' := (mem_filter.1 hb).2
    have : a.2.val = b.2.val := by omega
    exact Prod.ext (a'.1.trans b'.1.symm) (Fin.ext this)
  have c3 : old.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨na, a1, e, ea, a2⟩ := mem_filter.1 ha
    obtain ⟨nb, b1, e', eb, b2⟩ := mem_filter.1 hb
    have ee : e = e' := (Fintype.equivFin E).injective
      (Fin.castSucc_injective _ (ea.trans eb.symm))
    subst ee
    have hav : a.1 ≠ v := fun h => (mem_filter.1 na).2.1 (Prod.ext h a1)
    have hbv : b.1 ≠ v := fun h => (mem_filter.1 nb).2.1 (Prod.ext h b1)
    refine Prod.ext ?_ (a1.trans b1.symm)
    rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> rw [a2, Prod.mk.injEq] at b2
    · exact b2.2
    · exact (hbv b2.1.symm).elim
    · exact (hav b2.1).elim
    · exact b2.1
  have t := card_le_card cover
  have u1 := card_union_le (up ∪ down) old
  have u2 := card_union_le up down
  refine ⟨by omega, fun h0 => ?_⟩
  have : down = ∅ := by
    refine filter_eq_empty_iff.2 fun y _ h => ?_
    have h0' : i.val = 0 := h0
    omega
  rw [this, card_empty] at u2
  rw [this] at u1 t
  omega

variable (ends)

/-- **The path comparison.** -/
theorem comparison {p : E → ℝ} (hp : IsProb p) (o : V) (A T : Set V) {c : ℝ}
    (hc : 0 ≤ c)
    (hpath : ∀ l : List V, l.head? = some o → (∃ a ∈ A, a ∈ l) →
      l.IsChain (fun a b => a = b ∨ SAdj ends a b) →
      ex p (fun ω => ind (∀ v ∈ l, ¬ ∃ t ∈ T, Conn ends ω t v)) ≤ c ^ 3) :
    ex p (fun ω => ind ((∃ a ∈ A, Conn ends ω o a) ∧ ¬ ∃ t ∈ T, Conn ends ω o t))
      ≤ c * ex p (fun ω => ind (∃ a ∈ A, Conn ends ω o a)) := by
  set q : E ⊕ V × Fin (Fintype.card E) → ℝ := Sum.elim p (fun _ => 1) with hq
  have hq' : IsProb q := by
    rintro (e | e)
    · exact hp e
    · simp [hq]
  set lift : (E → Bool) → (E ⊕ V × Fin (Fintype.card E) → Bool) :=
    fun ω => Sum.elim ω (fun _ => true) with hlift
  -- expectations in the expanded network
  have exq : ∀ f : (E ⊕ V × Fin (Fintype.card E) → Bool) → ℝ,
      ex q f = ex p (fun ω => f (lift ω)) := by
    intro f
    unfold ex
    rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow E
      (V × Fin (Fintype.card E)) Bool).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    have split : ∀ κ : V × Fin (Fintype.card E) → Bool,
        (Equiv.sumArrowEquivProdArrow E (V × Fin (Fintype.card E)) Bool).symm (ω, κ)
          = Sum.elim ω κ := by
      intro κ
      funext x
      cases x <;> rfl
    rw [sum_eq_single (fun _ => true)]
    · rw [split]
      congr 1
      unfold wt
      rw [Fintype.prod_sum_type]
      simp [hq, hlift]
    · intro κ _ hκ
      rw [split]
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hκ
      have : wt q (Sum.elim ω κ) = 0 :=
        prod_eq_zero (mem_univ (Sum.inr k)) (by simp [hq, hk])
      rw [this, zero_mul]
    · simp
  have along : ∀ (ω : E → Bool) (v : V) (i j : Slot E),
      Conn (gEnds ends) (lift ω) (v, i) (v, j) := by
    intro ω v
    have zero : ∀ i : Slot E, Conn (gEnds ends) (lift ω) (v, 0) (v, i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact .refl _ _ _
      | succ k ih =>
        exact ih.tail ⟨.inr (v, k), rfl, Or.inl rfl⟩
    exact fun i j => (zero i).symm.trans (zero j)
  have conn : ∀ (ω : E → Bool) (x y : V × Slot E),
      Conn (gEnds ends) (lift ω) x y ↔ Conn ends ω x.1 y.1 := by
    intro ω x y
    constructor
    · intro h
      induction h with
      | refl => exact .refl _ _ _
      | tail _ s ih =>
        obtain ⟨e | ⟨u, k⟩, he, h⟩ := s
        · refine ih.tail ⟨e, he, ?_⟩
          rcases h with h | h <;> simp only [gEnds, Sum.elim_inl] at h
          · left; rw [← congrArg (fun z => z.1.1) h, ← congrArg (fun z => z.2.1) h]
          · right; rw [← congrArg (fun z => z.1.1) h, ← congrArg (fun z => z.2.1) h]
        · rcases h with h | h <;> simp only [gEnds, Sum.elim_inr] at h
          · rw [← congrArg (fun z => z.2.1) h]
            rw [← congrArg (fun z => z.1.1) h] at ih
            exact ih
          · rw [← congrArg (fun z => z.1.1) h]
            rw [← congrArg (fun z => z.2.1) h] at ih
            exact ih
    · intro h
      have key : ∀ b, Conn ends ω x.1 b →
          ∀ j, Conn (gEnds ends) (lift ω) x (b, j) := by
        intro b hb
        induction hb with
        | refl => exact fun j => along ω x.1 x.2 j
        | tail _ s ih =>
          intro j
          obtain ⟨e, he, h⟩ := s
          have step : Adj (gEnds ends) (lift ω) (_, slot e) (_, slot e) := by
            refine ⟨.inl e, he, ?_⟩
            rcases h with h | h
            · left; show ((_, slot e), (_, slot e)) = _; rw [h]
            · right; show ((_, slot e), (_, slot e)) = _; rw [h]
          exact ((ih (slot e)).tail step).trans (along ω _ _ _)
      exact key y.1 h y.2
  set o' : V × Slot E := (o, 0) with ho'
  set A' : Set (V × Slot E) := {x | x.1 ∈ A} with hA'
  set T' : Set (V × Slot E) := {x | x.1 ∈ T} with hT'
  have main := comparison_of_deg (ends := gEnds ends) hq' (o := o')
    gEnds_simple (fun v => (gadget_deg v).1) ((gadget_deg o').2 rfl) A' T' hc (by
      intro l h1 h2 h3
      rw [exq]
      have := hpath (l.map Prod.fst) (by rw [List.head?_map, h1]; rfl)
        (by
          obtain ⟨a, ha, al⟩ := h2
          exact ⟨a.1, ha, List.mem_map_of_mem al⟩)
        (by
          rw [List.isChain_map]
          refine h3.imp fun a b h => ?_
          by_cases hab : b = a
          · exact Or.inl (by rw [hab])
          rcases gadget_nbr (v := a.1) (i := a.2) (w := b.1) (j := b.2) h hab with
            ⟨h', -⟩ | ⟨-, e, -, h'⟩
          · exact Or.inl h'.symm
          · exact Or.inr ⟨e, h'⟩)
      refine le_of_eq_of_le (ex_congr fun ω _ => congrArg ind (propext ?_)) this
      constructor
      · intro h v hv ⟨t, ht, c'⟩
        obtain ⟨x, xl, rfl⟩ := List.mem_map.1 hv
        exact h x xl ⟨(t, 0), ht, (conn ω (t, 0) x).2 c'⟩
      · intro h x xl ⟨t, ht, c'⟩
        exact h x.1 (List.mem_map_of_mem xl) ⟨t.1, ht, (conn ω t x).1 c'⟩)
  have reach : ∀ (ω : E → Bool) (B : Set V),
      (∃ a ∈ {x : V × Slot E | x.1 ∈ B}, Conn (gEnds ends) (lift ω) o' a)
        ↔ ∃ a ∈ B, Conn ends ω o a := by
    intro ω B
    constructor
    · rintro ⟨a, ha, c'⟩
      exact ⟨a.1, ha, (conn ω o' a).1 c'⟩
    · rintro ⟨a, ha, c'⟩
      exact ⟨(a, 0), ha, (conn ω o' (a, 0)).2 c'⟩
  rw [exq, exq] at main
  have e1 : ∀ ω, ind ((∃ a ∈ A', Conn (gEnds ends) (lift ω) o' a)
        ∧ ¬ ∃ t ∈ T', Conn (gEnds ends) (lift ω) o' t)
      = ind ((∃ a ∈ A, Conn ends ω o a) ∧ ¬ ∃ t ∈ T, Conn ends ω o t) :=
    fun ω => congrArg ind (propext (and_congr (reach ω A) (not_congr (reach ω T))))
  have e2 : ∀ ω, ind (∃ a ∈ A', Conn (gEnds ends) (lift ω) o' a)
      = ind (∃ a ∈ A, Conn ends ω o a) :=
    fun ω => congrArg ind (propext (reach ω A))
  simp only [e1, e2] at main
  exact main

end PercolationDecay.Net

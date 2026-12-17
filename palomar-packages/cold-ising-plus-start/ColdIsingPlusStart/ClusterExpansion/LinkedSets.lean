/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Counting connected sets in a graph of bounded degree

The graph is given by the finite set `nb v` of the neighbours of each vertex `v`, with at most `Δ`
elements.  A finite set `A` of vertices is `Linked` if no part of it is cut off: if `A` is divided
into two parts that are not empty, some vertex of one part is a neighbour of a vertex of the other.

* `sum_linked_le`: if `x * (1 + y) ^ Δ ≤ y`, then the sum of `x ^ #A` over the linked sets `A` that
  contain `v`, inside any finite set, is at most `y`.
* `card_linked_le`: at most `(3 * Δ) ^ n` linked sets with `n` vertices contain `v`.
* `linked_iff`: if the graph is symmetric, linked means connected by paths inside the set.

For the proof the set is explored vertex by vertex.  Let `U` be a set of *open* vertices.  Decide
for one of them, `u`, whether it belongs to `A`; if it does, its neighbours become open.  So the
sum over all sets `A` that can be reached from `U` is at most `(1 + y) ^ #U`, by induction.
-/

@[expose] public section

set_option autoImplicit false

namespace LinkedSets

variable {V : Type*} [DecidableEq V]

/-- `A` is connected: no part of `A` is cut off from the rest. -/
def Linked (nb : V → Finset V) (A : Finset V) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → ∃ a ∈ A \ B, ∃ b ∈ B, b ∈ nb a

/-- Each part of `A` contains a vertex of `U` or a neighbour of the rest of `A`. -/
def Reached (nb : V → Finset V) (U A : Finset V) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (∃ b ∈ B, b ∈ U) ∨ ∃ a ∈ A \ B, ∃ b ∈ B, b ∈ nb a

variable {nb : V → Finset V}

theorem Reached.eq_empty {U A S : Finset V} (h : Reached nb U A) (hA : A ⊆ S)
    (hU : ∀ u ∈ U, u ∉ S) : A = ∅ := by
  by_contra hne
  rcases h A (Finset.Subset.refl A) (Finset.nonempty_iff_ne_empty.2 hne) with
    ⟨b, hb, hb'⟩ | ⟨a, ha, _⟩
  · exact hU b hb' (hA hb)
  · rw [Finset.sdiff_self] at ha
    exact Finset.notMem_empty a ha

/-- The open vertex `u` does not belong to `A`. -/
theorem Reached.erase {U A : Finset V} (h : Reached nb U A) {u : V} (hu : u ∉ A) :
    Reached nb (U.erase u) A := by
  intro B hB hne
  rcases h B hB hne with ⟨b, hb, hb'⟩ | h'
  · refine Or.inl ⟨b, hb, Finset.mem_erase.2 ⟨fun e ↦ hu ?_, hb'⟩⟩
    rw [← e]
    exact hB hb
  · exact Or.inr h'

/-- The open vertex `u` belongs to the set, and its neighbours become open. -/
theorem Reached.of_insert {U A : Finset V} {u : V} (h : Reached nb U (insert u A)) (hu : u ∉ A) :
    Reached nb (U.erase u ∪ nb u) A := by
  intro B hB hne
  rcases h B (hB.trans (Finset.subset_insert u A)) hne with ⟨b, hb, hb'⟩ | ⟨a, ha, b, hb, hab⟩
  · refine Or.inl ⟨b, hb, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e ↦ hu ?_, hb'⟩)⟩
    rw [← e]
    exact hB hb
  · have ha' := Finset.mem_sdiff.1 ha
    rcases Finset.mem_insert.1 ha'.1 with e | haA
    · rw [e] at hab
      exact Or.inl ⟨b, hb, Finset.mem_union_right _ hab⟩
    · exact Or.inr ⟨a, Finset.mem_sdiff.2 ⟨haA, ha'.2⟩, b, hb, hab⟩

/-- A connected set can be explored from each of its vertices. -/
theorem Linked.reached {A : Finset V} {v : V} (h : Linked nb (insert v A)) (hv : v ∉ A) :
    Reached nb (nb v) A := by
  intro B hB hne
  have hvB : v ∉ B := fun h' ↦ hv (hB h')
  obtain ⟨a, ha, b, hb, hab⟩ := h B (hB.trans (Finset.subset_insert v A)) hne
    ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_insert_self v A, hvB⟩⟩
  have ha' := Finset.mem_sdiff.1 ha
  rcases Finset.mem_insert.1 ha'.1 with e | haA
  · rw [e] at hab
    exact Or.inl ⟨b, hb, hab⟩
  · exact Or.inr ⟨a, Finset.mem_sdiff.2 ⟨haA, ha'.2⟩, b, hb, hab⟩

section Sums

variable {x y : ℝ} {Δ : ℕ}

omit [DecidableEq V] in
/-- Sums of weights over fewer sets. -/
theorem sum_filter_le (hx : 0 ≤ x) {S : Finset (Finset V)} {p q : Finset V → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A ∈ S, p A → q A) :
    ∑ A ∈ S.filter p, x ^ A.card ≤ ∑ A ∈ S.filter q, x ^ A.card :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun A hA ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1,
      h A (Finset.mem_filter.1 hA).1 (Finset.mem_filter.1 hA).2⟩)
    fun _ _ _ ↦ pow_nonneg hx _

open scoped Classical in
/-- **Exploration.**  The sum over the sets that can be reached from the open vertices `U`. -/
theorem sum_reached_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * (1 + y) ^ Δ ≤ y)
    (hΔ : ∀ v, (nb v).card ≤ Δ) (S : Finset V) : ∀ U : Finset V,
      ∑ A ∈ S.powerset.filter (Reached nb U), x ^ A.card ≤ (1 + y) ^ U.card := by
  have h1 : 1 ≤ 1 + y := le_add_of_nonneg_right hy
  induction S using Finset.strongInduction with
  | H S ih =>
    intro U
    by_cases hU : ∀ u ∈ U, u ∉ S
    · -- nothing can be reached
      have h₁ : ∑ A ∈ S.powerset.filter (Reached nb U), x ^ A.card ≤
          ∑ A ∈ ({∅} : Finset (Finset V)), x ^ A.card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ pow_nonneg hx _
        have hA' := Finset.mem_filter.1 hA
        exact Finset.mem_singleton.2 (hA'.2.eq_empty (Finset.mem_powerset.1 hA'.1) hU)
      rw [Finset.sum_singleton, Finset.card_empty, pow_zero] at h₁
      exact h₁.trans (one_le_pow₀ h1)
    · obtain ⟨u, huU, huS⟩ : ∃ u ∈ U, u ∈ S := by
        by_contra hcon
        exact hU fun u hu hu' ↦ hcon ⟨u, hu, hu'⟩
      have hss : S.erase u ⊂ S := Finset.erase_ssubset huS
      have hu : ∀ A ∈ (S.erase u).powerset, u ∉ A := fun A hA h ↦
        Finset.notMem_erase u S (Finset.mem_powerset.1 hA h)
      -- the sets without `u` and the sets with `u`
      have h₁ : ∑ A ∈ S.powerset.filter (Reached nb U), x ^ A.card =
          ∑ A ∈ (S.erase u).powerset.filter (Reached nb U), x ^ A.card +
            x * ∑ A ∈ (S.erase u).powerset.filter (fun A ↦ Reached nb U (insert u A)),
              x ^ A.card := by
        have e : S.powerset = (insert u (S.erase u)).powerset := by rw [Finset.insert_erase huS]
        rw [Finset.sum_filter, e, Finset.sum_powerset_insert (Finset.notMem_erase u S),
          Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        rw [Finset.card_insert_of_notMem (hu A hA), pow_succ', mul_ite, mul_zero]
      have h₂ : ∑ A ∈ (S.erase u).powerset.filter (Reached nb U), x ^ A.card ≤
          (1 + y) ^ (U.erase u).card := by
        refine le_trans (sum_filter_le (q := Reached nb (U.erase u)) hx ?_) (ih _ hss (U.erase u))
        exact fun A hA h ↦ h.erase (hu A hA)
      have h₃ : ∑ A ∈ (S.erase u).powerset.filter (fun A ↦ Reached nb U (insert u A)),
          x ^ A.card ≤ (1 + y) ^ (U.erase u).card * (1 + y) ^ Δ := by
        refine le_trans (sum_filter_le (q := Reached nb (U.erase u ∪ nb u)) hx ?_)
          ((ih _ hss (U.erase u ∪ nb u)).trans ?_)
        · exact fun A hA h ↦ h.of_insert (hu A hA)
        rw [← pow_add]
        exact pow_le_pow_right₀ h1 ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hΔ u) _))
      have h₄ := mul_le_mul_of_nonneg_left h₃ hx
      have h₅ := mul_le_mul_of_nonneg_left hxy (pow_nonneg (zero_le_one.trans h1) (U.erase u).card)
      have h₆ : (1 + y) ^ U.card = (1 + y) ^ (U.erase u).card * (1 + y) := by
        rw [← pow_succ, Finset.card_erase_add_one huU]
      rw [h₁, h₆]
      calc _ ≤ (1 + y) ^ (U.erase u).card + x * ((1 + y) ^ (U.erase u).card * (1 + y) ^ Δ) :=
            add_le_add h₂ h₄
        _ = (1 + y) ^ (U.erase u).card + (1 + y) ^ (U.erase u).card * (x * (1 + y) ^ Δ) := by ring
        _ ≤ (1 + y) ^ (U.erase u).card + (1 + y) ^ (U.erase u).card * y := add_le_add le_rfl h₅
        _ = (1 + y) ^ (U.erase u).card * (1 + y) := by ring

open scoped Classical in
/-- **Sums over connected sets.**  If `x * (1 + y) ^ Δ ≤ y`, then the sum of `x ^ #A` over the
connected sets `A ⊆ S` that contain `v` is at most `y`. -/
theorem sum_linked_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * (1 + y) ^ Δ ≤ y)
    (hΔ : ∀ v, (nb v).card ≤ Δ) (S : Finset V) (v : V) :
    ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), x ^ A.card ≤ y := by
  have h1 : 1 ≤ 1 + y := le_add_of_nonneg_right hy
  have h₁ : ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), x ^ A.card ≤
      x * ∑ A ∈ (S.erase v).powerset.filter (Reached nb (nb v)), x ^ A.card := by
    have hinj : Set.InjOn (fun A : Finset V ↦ A.erase v)
        (S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A)) := by
      intro A hA B hB e
      have hA' := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2.1
      have hB' := (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).2.1
      have e' : A.erase v = B.erase v := e
      rw [← Finset.insert_erase hA', e', Finset.insert_erase hB']
    have h₂ : ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), x ^ A.card =
        x * ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), x ^ (A.erase v).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [← pow_succ', Finset.card_erase_add_one (Finset.mem_filter.1 hA).2.1]
    rw [h₂, ← Finset.sum_image (f := fun B : Finset V ↦ x ^ B.card) hinj]
    refine mul_le_mul_of_nonneg_left ?_ hx
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB ↦ ?_) fun B _ _ ↦ pow_nonneg hx _
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    have hA' := Finset.mem_filter.1 hA
    have h₃ : Linked nb (insert v (A.erase v)) := by
      rw [Finset.insert_erase hA'.2.1]
      exact hA'.2.2
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.erase_subset_erase v (Finset.mem_powerset.1 hA'.1)),
      h₃.reached (Finset.notMem_erase v A)⟩
  refine h₁.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hx) hxy)
  exact (sum_reached_le hx hy hxy hΔ _ (nb v)).trans (pow_le_pow_right₀ h1 (hΔ v))

open scoped Classical in
/-- **At most `(3 * Δ) ^ n` connected sets with `n` vertices contain `v`.** -/
theorem card_linked_le (hΔ : ∀ v, (nb v).card ≤ Δ) (hpos : 1 ≤ Δ) (S : Finset V) (v : V) (n : ℕ) :
    ((S.powerset.filter fun A ↦ (v ∈ A ∧ Linked nb A) ∧ A.card = n).card : ℝ) ≤ (3 * Δ) ^ n := by
  have hD : (1 : ℝ) ≤ Δ := by exact_mod_cast hpos
  have hD0 : (0 : ℝ) < Δ := zero_lt_one.trans_le hD
  have hxpos : (0 : ℝ) < (3 * (Δ : ℝ))⁻¹ := inv_pos.2 (by linarith)
  have hpow : (1 + (Δ : ℝ)⁻¹) ^ Δ ≤ 3 := by
    have h₁ : 1 + (Δ : ℝ)⁻¹ ≤ Real.exp ((Δ : ℝ)⁻¹) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ Δ
    rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hD0.ne'] at h₂
    exact h₂.trans Real.exp_one_lt_three.le
  have hxy : (3 * (Δ : ℝ))⁻¹ * (1 + (Δ : ℝ)⁻¹) ^ Δ ≤ (Δ : ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hpow hxpos.le).trans (le_of_eq ?_)
    rw [mul_inv]
    ring
  have h₁ := sum_linked_le hxpos.le (inv_nonneg.2 hD0.le) hxy hΔ S v
  have h₂ : ∑ A ∈ S.powerset.filter (fun A ↦ (v ∈ A ∧ Linked nb A) ∧ A.card = n),
      ((3 * (Δ : ℝ))⁻¹) ^ A.card ≤ 1 := by
    refine le_trans (sum_filter_le (q := fun A ↦ v ∈ A ∧ Linked nb A) hxpos.le ?_)
      (h₁.trans (inv_le_one_of_one_le₀ hD))
    exact fun A _ h ↦ h.1
  have h₅ : ∑ A ∈ S.powerset.filter (fun A ↦ (v ∈ A ∧ Linked nb A) ∧ A.card = n),
      ((3 * (Δ : ℝ))⁻¹) ^ A.card =
      ∑ _A ∈ S.powerset.filter (fun A ↦ (v ∈ A ∧ Linked nb A) ∧ A.card = n),
        ((3 * (Δ : ℝ))⁻¹) ^ n :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.1 hA).2.2]
  rw [h₅, Finset.sum_const, nsmul_eq_mul, inv_pow] at h₂
  have h₃ : (0 : ℝ) < (3 * Δ) ^ n := pow_pos (by linarith) n
  have h₄ := mul_le_mul_of_nonneg_right h₂ h₃.le
  rwa [one_mul, mul_assoc, inv_mul_cancel₀ h₃.ne', mul_one] at h₄

end Sums

/-! ## Paths -/

/-- **In a symmetric graph, linked means connected by paths inside the set.** -/
theorem linked_iff (hs : ∀ u v, v ∈ nb u → u ∈ nb v) (A : Finset V) : Linked nb A ↔
    ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun u v ↦ v ∈ A ∧ v ∈ nb u) a b := by
  classical
  constructor
  · intro h a ha b hb
    by_contra hcon
    -- the vertices that cannot be reached from `a`
    obtain ⟨u, hu, v, hv, huv⟩ := h
      (A.filter fun c ↦ ¬ Relation.ReflTransGen (fun u v ↦ v ∈ A ∧ v ∈ nb u) a c)
      (Finset.filter_subset _ _) ⟨b, Finset.mem_filter.2 ⟨hb, hcon⟩⟩
      ⟨a, Finset.mem_sdiff.2 ⟨ha, fun h' ↦ (Finset.mem_filter.1 h').2 Relation.ReflTransGen.refl⟩⟩
    have hu' := Finset.mem_sdiff.1 hu
    have hv' := Finset.mem_filter.1 hv
    have h₁ : Relation.ReflTransGen (fun u v ↦ v ∈ A ∧ v ∈ nb u) a u := by
      by_contra h'
      exact hu'.2 (Finset.mem_filter.2 ⟨hu'.1, h'⟩)
    exact hv'.2 (h₁.tail ⟨hv'.1, huv⟩)
  · rintro h B hB ⟨b, hb⟩ ⟨a, ha⟩
    by_contra hcon
    -- a path that starts in `B` stays there
    have h₁ : ∀ c, Relation.ReflTransGen (fun u v ↦ v ∈ A ∧ v ∈ nb u) b c → c ∈ B := by
      intro c hc
      induction hc with
      | refl => exact hb
      | tail _ hcd ih =>
        by_contra hd
        exact hcon ⟨_, Finset.mem_sdiff.2 ⟨hcd.1, hd⟩, _, ih, hs _ _ hcd.2⟩
    exact (Finset.mem_sdiff.1 ha).2 (h₁ a (h b (hB hb) a (Finset.mem_sdiff.1 ha).1))

/-! ## Components -/

/-- No vertex of `A` is a neighbour of a vertex of `B`. -/
def Apart (nb : V → Finset V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, b ∉ nb a

open scoped Classical in
/-- The connected components of a finite set. -/
noncomputable def parts (nb : V → Finset V) (B : Finset V) : Finset (Finset V) :=
  B.powerset.filter fun A ↦ A.Nonempty ∧ Linked nb A ∧ Apart nb A (B \ A)

open scoped Classical in
theorem mem_parts {A B : Finset V} : A ∈ parts nb B ↔
    A ⊆ B ∧ A.Nonempty ∧ Linked nb A ∧ Apart nb A (B \ A) := by
  unfold parts
  rw [Finset.mem_filter, Finset.mem_powerset]

omit [DecidableEq V] in
/-- A path that leaves `T` has a step that leaves `T`. -/
theorem exists_step {r : V → V → Prop} {b c : V} (h : Relation.ReflTransGen r b c) (T : V → Prop)
    (hb : T b) (hc : ¬ T c) : ∃ u v, Relation.ReflTransGen r b u ∧ r u v ∧ T u ∧ ¬ T v := by
  induction h with
  | refl => exact absurd hb hc
  | @tail u v hbu huv ih =>
    by_cases hu : T u
    · exact ⟨u, v, hbu, huv, hu, hc⟩
    · exact ih hu

/-- Each element of `B` lies in a component. -/
theorem exists_part (hs : ∀ u v, v ∈ nb u → u ∈ nb v) {B : Finset V} {b : V} (hb : b ∈ B) :
    ∃ A ∈ parts nb B, b ∈ A := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = B.filter fun c ↦
    Relation.ReflTransGen (fun u v ↦ v ∈ B ∧ v ∈ nb u) b c := ⟨_, rfl⟩
  have hmem : ∀ c, c ∈ A ↔ c ∈ B ∧ Relation.ReflTransGen (fun u v ↦ v ∈ B ∧ v ∈ nb u) b c := by
    intro c
    rw [hA, Finset.mem_filter]
  have hbA : b ∈ A := (hmem b).2 ⟨hb, Relation.ReflTransGen.refl⟩
  -- a step of a path that starts at `b` stays in `A`
  have hin : ∀ u v, u ∈ B → Relation.ReflTransGen (fun u v ↦ v ∈ B ∧ v ∈ nb u) b u →
      (v ∈ B ∧ v ∈ nb u) → u ∈ A ∧ v ∈ A := fun u v hu h h' ↦
    ⟨(hmem u).2 ⟨hu, h⟩, (hmem v).2 ⟨h'.1, h.tail h'⟩⟩
  have hB : ∀ u, Relation.ReflTransGen (fun u v ↦ v ∈ B ∧ v ∈ nb u) b u → u ∈ B := by
    intro u h
    induction h with
    | refl => exact hb
    | tail _ h _ => exact h.1
  refine ⟨A, mem_parts.2 ⟨fun c hc ↦ ((hmem c).1 hc).1, ⟨b, hbA⟩, ?_, ?_⟩, hbA⟩
  · rintro C hC ⟨c, hc⟩ ⟨a, ha⟩
    have ha' := Finset.mem_sdiff.1 ha
    by_cases hbC : b ∈ C
    · obtain ⟨u, v, hbu, huv, hu, hv⟩ := exists_step ((hmem a).1 ha'.1).2 (fun x ↦ x ∈ C) hbC ha'.2
      have h' := hin u v (hB u hbu) hbu huv
      exact ⟨v, Finset.mem_sdiff.2 ⟨h'.2, hv⟩, u, hu, hs u v huv.2⟩
    · obtain ⟨u, v, hbu, huv, hu, hv⟩ := exists_step ((hmem c).1 (hC hc)).2 (fun x ↦ x ∉ C) hbC
        fun h ↦ h hc
      have h' := hin u v (hB u hbu) hbu huv
      exact ⟨u, Finset.mem_sdiff.2 ⟨h'.1, hu⟩, v, not_not.1 hv, huv.2⟩
  · intro a ha c hc hac
    have hc' := Finset.mem_sdiff.1 hc
    have ha' := (hmem a).1 ha
    exact hc'.2 (hin a c ha'.1 ha'.2 ⟨hc'.1, hac⟩).2

/-- A component that meets another one is contained in it. -/
theorem part_subset (hs : ∀ u v, v ∈ nb u → u ∈ nb v) {A A' B : Finset V} (hA : A ∈ parts nb B)
    (hA' : A' ∈ parts nb B) {c : V} (hc : c ∈ A) (hc' : c ∈ A') : A ⊆ A' := by
  have h := mem_parts.1 hA
  have h' := mem_parts.1 hA'
  by_contra hcon
  obtain ⟨a, haA, haA'⟩ := Finset.not_subset.1 hcon
  obtain ⟨u, hu, v, hv, huv⟩ := h.2.2.1 (A ∩ A') Finset.inter_subset_left
    ⟨c, Finset.mem_inter.2 ⟨hc, hc'⟩⟩
    ⟨a, Finset.mem_sdiff.2 ⟨haA, fun hi ↦ haA' (Finset.mem_inter.1 hi).2⟩⟩
  have hu' := Finset.mem_sdiff.1 hu
  have huA' : u ∉ A' := fun hi ↦ hu'.2 (Finset.mem_inter.2 ⟨hu'.1, hi⟩)
  exact h'.2.2.2 v (Finset.mem_inter.1 hv).2 u (Finset.mem_sdiff.2 ⟨h.1 hu'.1, huA'⟩) (hs u v huv)

/-- Different components are apart. -/
theorem parts_apart (hs : ∀ u v, v ∈ nb u → u ∈ nb v) {A A' B : Finset V} (hA : A ∈ parts nb B)
    (hA' : A' ∈ parts nb B) (hne : A ≠ A') : Apart nb A A' := by
  intro a ha b hb hab
  have hbA : b ∉ A := fun hi ↦
    hne ((part_subset hs hA hA' hi hb).antisymm (part_subset hs hA' hA hb hi))
  exact (mem_parts.1 hA).2.2.2 a ha b (Finset.mem_sdiff.2 ⟨(mem_parts.1 hA').1 hb, hbA⟩) hab

/-- A finite set is the union of its components. -/
theorem biUnion_parts (hs : ∀ u v, v ∈ nb u → u ∈ nb v) (B : Finset V) :
    (parts nb B).biUnion id = B := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun A hA ↦ (mem_parts.1 hA).1)
    fun b hb ↦ ?_
  obtain ⟨A, hA, hbA⟩ := exists_part hs hb
  exact Finset.mem_biUnion.2 ⟨A, hA, hbA⟩

/-- **Connected sets that are apart are the components of their union.** -/
theorem parts_biUnion (hs : ∀ u v, v ∈ nb u → u ∈ nb v) (hr : ∀ u, u ∈ nb u)
    (F : Finset (Finset V)) (hF : ∀ A ∈ F, A.Nonempty ∧ Linked nb A)
    (hap : ∀ A ∈ F, ∀ A' ∈ F, A ≠ A' → Apart nb A A') : parts nb (F.biUnion id) = F := by
  have h₁ : ∀ A ∈ F, A ∈ parts nb (F.biUnion id) := by
    intro A hA
    refine mem_parts.2 ⟨Finset.subset_biUnion_of_mem id hA, (hF A hA).1, (hF A hA).2, ?_⟩
    intro a ha b hb
    have hb' := Finset.mem_sdiff.1 hb
    obtain ⟨A', hA', hbA'⟩ := Finset.mem_biUnion.1 hb'.1
    refine hap A hA A' hA' (fun e ↦ hb'.2 ?_) a ha b hbA'
    rw [e]
    exact hbA'
  refine Finset.Subset.antisymm (fun C hC ↦ ?_) h₁
  have hC' := mem_parts.1 hC
  obtain ⟨c, hc⟩ := hC'.2.1
  obtain ⟨A, hA, hcA⟩ := Finset.mem_biUnion.1 (hC'.1 hc)
  have e : A = C := by
    by_contra hne
    exact parts_apart hs (h₁ A hA) hC hne c hcA c hc (hr c)
  rw [← e]
  exact hA

/-- A connected subset that meets a component is contained in it. -/
theorem subset_part (hs : ∀ u v, v ∈ nb u → u ∈ nb v) {A B C : Finset V} (hA : A ∈ parts nb B)
    (hC : Linked nb C) (hCB : C ⊆ B) {c : V} (hcA : c ∈ A) (hcC : c ∈ C) : C ⊆ A := by
  have h := mem_parts.1 hA
  by_contra hcon
  obtain ⟨a, haC, haA⟩ := Finset.not_subset.1 hcon
  obtain ⟨u, hu, v, hv, huv⟩ := hC (C ∩ A) Finset.inter_subset_left
    ⟨c, Finset.mem_inter.2 ⟨hcC, hcA⟩⟩
    ⟨a, Finset.mem_sdiff.2 ⟨haC, fun hi ↦ haA (Finset.mem_inter.1 hi).2⟩⟩
  have hu' := Finset.mem_sdiff.1 hu
  have huA : u ∉ A := fun hi ↦ hu'.2 (Finset.mem_inter.2 ⟨hu'.1, hi⟩)
  exact h.2.2.2 v (Finset.mem_inter.1 hv).2 u (Finset.mem_sdiff.2 ⟨hCB hu'.1, huA⟩) (hs u v huv)

/-- The image of a connected set under a map that respects neighbours is connected. -/
theorem linked_image {W : Type*} [DecidableEq W] {nb' : W → Finset W} {f : V → W}
    (hf : ∀ a b, b ∈ nb a → f b ∈ nb' (f a)) {A : Finset V} (hA : Linked nb A) :
    Linked nb' (A.image f) := by
  rintro B hB ⟨b₀, hb₀⟩ ⟨c₀, hc₀⟩
  obtain ⟨a₀, ha₀, e₀⟩ := Finset.mem_image.1 (hB hb₀)
  have hc₁ := Finset.mem_sdiff.1 hc₀
  obtain ⟨a₁, ha₁, e₁⟩ := Finset.mem_image.1 hc₁.1
  obtain ⟨a, ha, b, hb, hab⟩ := hA (A.filter fun x ↦ f x ∈ B) (Finset.filter_subset _ _)
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, by rw [e₀]; exact hb₀⟩⟩
    ⟨a₁, Finset.mem_sdiff.2 ⟨ha₁, fun h ↦ hc₁.2 (by rw [← e₁]; exact (Finset.mem_filter.1 h).2)⟩⟩
  have ha' := Finset.mem_sdiff.1 ha
  exact ⟨f a, Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem f ha'.1, fun h ↦
    ha'.2 (Finset.mem_filter.2 ⟨ha'.1, h⟩)⟩, f b, (Finset.mem_filter.1 hb).2, hf a b hab⟩

end LinkedSets

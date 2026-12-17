/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.SphereStatement

/-!
# A flag sphere that contains the doubled complex as a full subcomplex

For every finite graph `G` and every `k` there is a finite graph `H` with a complete fan in the
space with coordinates `V × Bool` and `k` more, whose complex of cliques contains the doubled
complex of `G` as a full subcomplex, with the unit vectors as rays (`statementD`).

* Start with the octahedral sphere: a ray in the direction of each unit vector and of its negative
  (`octa_complete`).
* If two unit vectors are joined but should not be, subdivide their edge: a new ray in the direction
  of the sum of the two vectors.  The edge disappears, no other edge does, and the fan stays
  complete (`subdiv_complete`).
* After finitely many steps no such pair is left (`sphere_of_fan`).

So no general theorem on fans or on triangulated spheres is used.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-- A continuous map with a continuous inverse is a homeomorphism. -/
theorem isHomeomorph_of_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (g : Y → X) (hf : Continuous f) (hg : Continuous g) (h₁ : ∀ x, g (f x) = x)
    (h₂ : ∀ y, f (g y) = y) : IsHomeomorph f :=
  isHomeomorph_iff_exists_inverse.2 ⟨hf, g, h₁, h₂, hg⟩

theorem continuous_fan {U I : Type} [Fintype U] (H : SimpleGraph U) (w : U → I → ℝ) :
    Continuous fun x : CliqueCone H ↦ ∑ v, x.1 v • w v :=
  continuous_finsetSum _ fun v _ ↦
    ((continuous_apply v).comp continuous_subtypeVal).smul continuous_const

/-! ## The octahedral sphere -/

section Octahedron

variable {I : Type}

/-- The graph of the octahedral sphere: all pairs are joined except a vector and its negative. -/
def octa (I : Type) : SimpleGraph (I × Bool) := SimpleGraph.fromRel fun a b ↦ a.1 ≠ b.1

theorem octa_adj {a b : I × Bool} : (octa I).Adj a b ↔ a.1 ≠ b.1 := by
  rw [octa, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · exact fun h ↦ ⟨fun h' ↦ h (congrArg Prod.fst h'), Or.inl h⟩

/-- The coordinates of a vector: the positive and the negative part of each entry. -/
def octaInv (z : I → ℝ) (a : I × Bool) : ℝ := if a.2 then max (z a.1) 0 else max (-z a.1) 0

theorem octaInv_true (z : I → ℝ) (i : I) : octaInv z (i, true) = max (z i) 0 := if_pos rfl

theorem octaInv_false (z : I → ℝ) (i : I) : octaInv z (i, false) = max (-z i) 0 :=
  if_neg Bool.false_ne_true

theorem octaInv_mem (z : I → ℝ) : octaInv z ∈ CliqueCone (octa I) := by
  have key : ∀ i, octaInv z (i, true) = 0 ∨ octaInv z (i, false) = 0 := by
    intro i
    rw [octaInv_true, octaInv_false]
    rcases le_total (z i) 0 with h | h
    · exact Or.inl (max_eq_right h)
    · exact Or.inr (max_eq_right (neg_nonpos.2 h))
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _ | _⟩
    · rw [octaInv_false]
      exact le_max_right _ _
    · rw [octaInv_true]
      exact le_max_right _ _
  · rintro ⟨i, b⟩ ⟨j, c⟩ hne hadj
    have hij : i = j := not_not.1 fun h ↦ hadj (octa_adj.2 h)
    subst hij
    cases b <;> cases c
    · exact absurd rfl hne
    · exact (key i).symm
    · exact key i
    · exact absurd rfl hne

variable [DecidableEq I]

/-- The rays of the octahedral fan. -/
def octaVec (a : I × Bool) : I → ℝ := Pi.single a.1 (if a.2 then 1 else -1)

theorem sum_octaVec [Fintype I] (x : I × Bool → ℝ) (i : I) :
    (∑ a, x a • octaVec a) i = x (i, true) - x (i, false) := by
  have h : ∀ j b, (x (j, b) • octaVec (j, b)) i =
      if i = j then x (j, b) * (if b then 1 else -1) else 0 := by
    intro j b
    rw [Pi.smul_apply, octaVec, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · rw [Fintype.sum_bool, if_pos rfl, if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true]
    ring
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ ↦ if_neg hj.symm
  · exact fun h' ↦ absurd (Finset.mem_univ i) h'

theorem octa_complete [Fintype I] : IsCompleteFan (octa I) (octaVec (I := I)) := by
  refine isHomeomorph_of_inverse (fun z ↦ ⟨octaInv z, octaInv_mem z⟩) (continuous_fan _ _) ?_ ?_ ?_
  · refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro ⟨i, _ | _⟩
    · simp_rw [octaInv_false]
      exact (continuous_apply i).neg.max continuous_const
    · simp_rw [octaInv_true]
      exact (continuous_apply i).max continuous_const
  · rintro ⟨x, h0, hc⟩
    refine Subtype.ext (funext ?_)
    have key : ∀ i, x (i, true) = 0 ∨ x (i, false) = 0 := fun i ↦
      hc (i, true) (i, false) (by simp) fun h ↦ octa_adj.1 h rfl
    rintro ⟨i, _ | _⟩
    · change octaInv (∑ a, x a • octaVec a) (i, false) = x (i, false)
      rw [octaInv_false, sum_octaVec, neg_sub]
      rcases key i with h | h
      · rw [h, sub_zero]
        exact max_eq_left (h0 _)
      · rw [h, zero_sub]
        exact max_eq_right (neg_nonpos.2 (h0 _))
    · change octaInv (∑ a, x a • octaVec a) (i, true) = x (i, true)
      rw [octaInv_true, sum_octaVec]
      rcases key i with h | h
      · rw [h, zero_sub]
        exact max_eq_right (neg_nonpos.2 (h0 _))
      · rw [h, sub_zero]
        exact max_eq_left (h0 _)
  · intro z
    refine funext fun i ↦ ?_
    change (∑ a, octaInv z a • octaVec a) i = z i
    rw [sum_octaVec, octaInv_true, octaInv_false]
    rcases le_total (z i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]

end Octahedron

/-! ## Subdivision of an edge -/

section Subdivision

variable {U : Type} (H : SimpleGraph U) (p q : U)

/-- One direction of the graph `subdiv`. -/
def subRel : Option U → Option U → Prop
  | none, some u => u = p ∨ u = q ∨ (H.Adj p u ∧ H.Adj q u)
  | some u, some v => H.Adj u v ∧ ¬ (u = p ∧ v = q) ∧ ¬ (u = q ∧ v = p)
  | _, none => False

/-- The graph after the subdivision of the edge between `p` and `q`.  The new vertex is `none`. -/
def subdiv : SimpleGraph (Option U) := SimpleGraph.fromRel (subRel H p q)

variable {H p q}

theorem subdiv_none_some {u : U} :
    (subdiv H p q).Adj none (some u) ↔ u = p ∨ u = q ∨ (H.Adj p u ∧ H.Adj q u) := by
  rw [subdiv, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact False.elim h
  · exact fun h ↦ ⟨(Option.some_ne_none u).symm, Or.inl h⟩

theorem subdiv_some_some {u v : U} : (subdiv H p q).Adj (some u) (some v) ↔
    H.Adj u v ∧ ¬ (u = p ∧ v = q) ∧ ¬ (u = q ∧ v = p) := by
  rw [subdiv, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : H.Adj v u ∧ ¬ (v = p ∧ u = q) ∧ ¬ (v = q ∧ u = p) := h
      exact ⟨h'.1.symm, fun e ↦ h'.2.2 ⟨e.2, e.1⟩, fun e ↦ h'.2.1 ⟨e.2, e.1⟩⟩
  · exact fun h ↦ ⟨fun e ↦ h.1.ne (Option.some.inj e), Or.inl h⟩

variable [DecidableEq U] (p q)

/-- The coordinates in the old fan: the new ray is the sum of the two old ones. -/
def down (y : Option U → ℝ) (u : U) : ℝ := y (some u) + if u = p ∨ u = q then y none else 0

/-- The coordinates in the new fan: the smaller one of the two coordinates moves to the new ray. -/
def up (x : U → ℝ) : Option U → ℝ
  | none => min (x p) (x q)
  | some u => x u - if u = p ∨ u = q then min (x p) (x q) else 0

/-- The rays of the new fan. -/
def subVec {I : Type} (w : U → I → ℝ) : Option U → I → ℝ
  | none => w p + w q
  | some u => w u

variable {p q}

theorem down_mem (hpq : H.Adj p q) {y : Option U → ℝ} (hy : y ∈ CliqueCone (subdiv H p q)) :
    down p q y ∈ CliqueCone H := by
  obtain ⟨h0, hc⟩ := hy
  have aux : ∀ u v, (u = p ∨ u = q) → u ≠ v → ¬ H.Adj u v →
      down p q y u = 0 ∨ down p q y v = 0 := by
    intro u v hu huv hadj
    have hv : ¬ (v = p ∨ v = q) := by
      rintro (rfl | rfl) <;> rcases hu with rfl | rfl
      · exact huv rfl
      · exact hadj hpq.symm
      · exact hadj hpq
      · exact huv rfl
    have h1 : y (some u) = 0 ∨ y (some v) = 0 :=
      hc (some u) (some v) (fun e ↦ huv (Option.some.inj e)) fun h ↦ hadj (subdiv_some_some.1 h).1
    have h2 : y none = 0 ∨ y (some v) = 0 := by
      refine hc none (some v) (Option.some_ne_none v).symm fun h ↦ ?_
      rcases subdiv_none_some.1 h with h | h | h
      · exact hv (Or.inl h)
      · exact hv (Or.inr h)
      · rcases hu with rfl | rfl
        · exact hadj h.1
        · exact hadj h.2
    unfold down
    rw [if_pos hu, if_neg hv, add_zero]
    rcases h2 with h2 | h2
    · rcases h1 with h1 | h1
      · left
        rw [h1, h2, add_zero]
      · exact Or.inr h1
    · exact Or.inr h2
  refine ⟨fun u ↦ add_nonneg (h0 _) ?_, fun u v huv hadj ↦ ?_⟩
  · split_ifs
    · exact h0 _
    · exact le_rfl
  · by_cases hu : u = p ∨ u = q
    · exact aux u v hu huv hadj
    · by_cases hv : v = p ∨ v = q
      · exact (aux v u hv huv.symm fun h ↦ hadj h.symm).symm
      · unfold down
        rw [if_neg hu, if_neg hv, add_zero, add_zero]
        exact hc (some u) (some v) (fun e ↦ huv (Option.some.inj e)) fun h ↦
          hadj (subdiv_some_some.1 h).1

theorem up_mem {x : U → ℝ} (hx : x ∈ CliqueCone H) : up p q x ∈ CliqueCone (subdiv H p q) := by
  obtain ⟨h0, hc⟩ := hx
  have hz : ∀ u, x u = 0 → up p q x (some u) = 0 := by
    intro u h
    change x u - (if u = p ∨ u = q then min (x p) (x q) else 0) = 0
    split_ifs with h'
    · have hm : min (x p) (x q) = 0 := by
        rcases h' with h' | h'
        · rw [← h', h]
          exact min_eq_left (h0 q)
        · rw [← h', h]
          exact min_eq_right (h0 p)
      rw [h, hm, sub_zero]
    · rw [h, sub_zero]
  have hn : ∀ v, ¬ (subdiv H p q).Adj none (some v) →
      min (x p) (x q) = 0 ∨ up p q x (some v) = 0 := by
    intro v hadj
    have hvp : p ≠ v := fun h ↦ hadj (subdiv_none_some.2 (Or.inl h.symm))
    have hvq : q ≠ v := fun h ↦ hadj (subdiv_none_some.2 (Or.inr (Or.inl h.symm)))
    by_cases hp : H.Adj p v
    · have hq : ¬ H.Adj q v := fun h ↦ hadj (subdiv_none_some.2 (Or.inr (Or.inr ⟨hp, h⟩)))
      rcases hc q v hvq hq with h | h
      · left
        rw [h]
        exact min_eq_right (h0 p)
      · exact Or.inr (hz v h)
    · rcases hc p v hvp hp with h | h
      · left
        rw [h]
        exact min_eq_left (h0 q)
      · exact Or.inr (hz v h)
  have hpq : up p q x (some p) = 0 ∨ up p q x (some q) = 0 := by
    change x p - (if p = p ∨ p = q then min (x p) (x q) else 0) = 0 ∨
      x q - (if q = p ∨ q = q then min (x p) (x q) else 0) = 0
    rw [if_pos (Or.inl rfl : p = p ∨ p = q), if_pos (Or.inr rfl : q = p ∨ q = q)]
    rcases min_choice (x p) (x q) with h | h
    · exact Or.inl (by rw [h, sub_self])
    · exact Or.inr (by rw [h, sub_self])
  refine ⟨?_, ?_⟩
  · rintro (_ | u)
    · exact le_min (h0 p) (h0 q)
    · change 0 ≤ x u - (if u = p ∨ u = q then min (x p) (x q) else 0)
      split_ifs with h
      · rcases h with h | h
        · rw [h]
          exact sub_nonneg.2 (min_le_left _ _)
        · rw [h]
          exact sub_nonneg.2 (min_le_right _ _)
      · rw [sub_zero]
        exact h0 u
  · rintro (_ | u) (_ | v) hne hadj
    · exact absurd rfl hne
    · exact hn v hadj
    · exact (hn u fun h ↦ hadj h.symm).symm
    · by_cases h : H.Adj u v
      · have h' : (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
          by_contra h'
          rw [not_or] at h'
          exact hadj (subdiv_some_some.2 ⟨h, h'.1, h'.2⟩)
        rcases h' with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e, e']
          exact hpq
        · rw [e, e']
          exact hpq.symm
      · rcases hc u v (fun e ↦ hne (congrArg some e)) h with h | h
        · exact Or.inl (hz u h)
        · exact Or.inr (hz v h)

theorem up_down (hpq : p ≠ q) {y : Option U → ℝ} (hy : y ∈ CliqueCone (subdiv H p q)) :
    up p q (down p q y) = y := by
  obtain ⟨h0, hc⟩ := hy
  have hmin : min (down p q y p) (down p q y q) = y none := by
    have h : y (some p) = 0 ∨ y (some q) = 0 :=
      hc (some p) (some q) (fun e ↦ hpq (Option.some.inj e)) fun h ↦
        (subdiv_some_some.1 h).2.1 ⟨rfl, rfl⟩
    unfold down
    rw [if_pos (Or.inl rfl : p = p ∨ p = q), if_pos (Or.inr rfl : q = p ∨ q = q)]
    rcases h with h | h
    · rw [h, zero_add]
      exact min_eq_left (le_add_of_nonneg_left (h0 _))
    · rw [h, zero_add]
      exact min_eq_right (le_add_of_nonneg_left (h0 _))
  refine funext ?_
  rintro (_ | u)
  · exact hmin
  · change down p q y u - (if u = p ∨ u = q then min (down p q y p) (down p q y q) else 0) = _
    rw [hmin]
    exact add_sub_cancel_right _ _

theorem down_up (x : U → ℝ) : down p q (up p q x) = x :=
  funext fun _ ↦ sub_add_cancel _ _

theorem continuous_down : Continuous (down p q) := by
  refine continuous_pi fun u ↦ (continuous_apply (some u)).add ?_
  split_ifs
  · exact continuous_apply none
  · exact continuous_const

theorem continuous_up : Continuous (up p q) := by
  have hmin : Continuous fun x : U → ℝ ↦ min (x p) (x q) :=
    (continuous_apply p).min (continuous_apply q)
  refine continuous_pi ?_
  rintro (_ | u)
  · exact hmin
  · refine (continuous_apply u).sub ?_
    split_ifs
    · exact hmin
    · exact continuous_const

theorem sum_subVec [Fintype U] {I : Type} (hpq : p ≠ q) (w : U → I → ℝ) (y : Option U → ℝ) :
    ∑ a, y a • subVec p q w a = ∑ u, down p q y u • w u := by
  have h : ∑ u, (if u = p ∨ u = q then y none else 0) • w u = y none • (w p + w q) := by
    rw [Fintype.sum_eq_add p q hpq fun u hu ↦ by rw [if_neg (not_or.2 hu), zero_smul],
      if_pos (Or.inl rfl : p = p ∨ p = q), if_pos (Or.inr rfl : q = p ∨ q = q), smul_add]
  calc ∑ a, y a • subVec p q w a = y none • (w p + w q) + ∑ u, y (some u) • w u :=
        Fintype.sum_option _
    _ = ∑ u, y (some u) • w u + ∑ u, (if u = p ∨ u = q then y none else 0) • w u := by
        rw [h, add_comm]
    _ = ∑ u, down p q y u • w u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (add_smul _ _ _).symm

theorem subdiv_complete [Fintype U] {I : Type} {w : U → I → ℝ} (hpq : H.Adj p q)
    (hw : IsCompleteFan H w) : IsCompleteFan (subdiv H p q) (subVec p q w) := by
  have hd : IsHomeomorph fun y : CliqueCone (subdiv H p q) ↦
      (⟨down p q y.1, down_mem hpq y.2⟩ : CliqueCone H) :=
    isHomeomorph_of_inverse (fun x ↦ ⟨up p q x.1, up_mem x.2⟩)
      ((continuous_down.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_up.comp continuous_subtypeVal).subtype_mk _)
      (fun y ↦ Subtype.ext (up_down hpq.ne y.2)) fun x ↦ Subtype.ext (down_up x.1)
  have hw' : IsHomeomorph fun x : CliqueCone H ↦ ∑ v, x.1 v • w v := hw
  have e : (fun y : CliqueCone (subdiv H p q) ↦ ∑ a, y.1 a • subVec p q w a) =
      (fun x : CliqueCone H ↦ ∑ v, x.1 v • w v) ∘ fun y ↦ ⟨down p q y.1, down_mem hpq y.2⟩ :=
    funext fun y ↦ sum_subVec hpq.ne w y.1
  change IsHomeomorph fun y : CliqueCone (subdiv H p q) ↦ ∑ a, y.1 a • subVec p q w a
  rw [e]
  exact hw'.comp hd

end Subdivision

/-! ## Induction on the number of pairs that are joined and should not be -/

section Induction

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

open Classical in
/-- The pairs that are joined in `H` but not in the doubled complex of `G`. -/
def bad (G : SimpleGraph V) {U : Type} (H : SimpleGraph U) (ι : V × Bool ↪ U) :
    Finset ((V × Bool) × (V × Bool)) :=
  Finset.univ.filter fun e ↦ H.Adj (ι e.1) (ι e.2) ∧ ¬ (e.1.1 = e.2.1 ∨ G.Adj e.1.1 e.2.1)

open Classical in
theorem mem_bad {U : Type} {H : SimpleGraph U} {ι : V × Bool ↪ U}
    {e : (V × Bool) × (V × Bool)} :
    e ∈ bad G H ι ↔ H.Adj (ι e.1) (ι e.2) ∧ ¬ (e.1.1 = e.2.1 ∨ G.Adj e.1.1 e.2.1) := by
  rw [bad, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

theorem sphere_of_fan (n : ℕ) : ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    (ι : V × Bool ↪ U) (w : U → (V × Bool) ⊕ Fin k → ℝ),
    (∀ a b, a ≠ b → (a.1 = b.1 ∨ G.Adj a.1 b.1) → H.Adj (ι a) (ι b)) →
      (∀ a, w (ι a) = Pi.single (Sum.inl a) 1) → IsCompleteFan H w →
        (bad G H ι).card ≤ n → ∃ S : Sphere G ((V × Bool) ⊕ Fin k), S.IsUnit := by
  induction n with
  | zero =>
    intro U _ _ H ι w hadj hι hw hn
    have hb : bad G H ι = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    refine ⟨{ U := U, H := H, ι := ι, full := fun a b ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
              w := w, fan := hw }, hι⟩
    · rintro rfl
      exact h.ne rfl
    · by_contra h'
      have : (a, b) ∈ bad G H ι := mem_bad.2 ⟨h, h'⟩
      rw [hb] at this
      exact absurd this (Finset.notMem_empty _)
    · exact hadj a b h.1 h.2
  | succ n ih =>
    intro U _ _ H ι w hadj hι hw hn
    by_cases hb : bad G H ι = ∅
    · refine ih U H ι w hadj hι hw ?_
      rw [hb, Finset.card_empty]
      exact Nat.zero_le n
    obtain ⟨⟨a, b⟩, he⟩ := Finset.nonempty_iff_ne_empty.2 hb
    obtain ⟨hab, hG⟩ := mem_bad.1 he
    refine ih (Option U) (subdiv H (ι a) (ι b)) (ι.trans Function.Embedding.some)
      (subVec (ι a) (ι b) w) ?_ hι (subdiv_complete hab hw) ?_
    · intro c d hcd h
      refine subdiv_some_some.2 ⟨hadj c d hcd h, ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        have h1 := ι.injective h1
        have h2 := ι.injective h2
        subst h1 h2
        exact hG h
      · rintro ⟨h1, h2⟩
        have h1 := ι.injective h1
        have h2 := ι.injective h2
        subst h1 h2
        exact hG (h.imp Eq.symm fun h ↦ h.symm)
    · have hsub : bad G (subdiv H (ι a) (ι b)) (ι.trans Function.Embedding.some) ⊆ bad G H ι :=
        fun e h ↦ mem_bad.2 ⟨(subdiv_some_some.1 (mem_bad.1 h).1).1, (mem_bad.1 h).2⟩
      have hnot : (a, b) ∉ bad G (subdiv H (ι a) (ι b)) (ι.trans Function.Embedding.some) :=
        fun h ↦ (subdiv_some_some.1 (mem_bad.1 h).1).2.1 ⟨rfl, rfl⟩
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset hsub).2 ⟨(a, b), he, hnot⟩)
      omega

end Induction

/-- **For every finite graph and every `k` the sphere exists.** -/
theorem statementD : StatementD := by
  intro V _ _ G k
  refine sphere_of_fan _ (((V × Bool) ⊕ Fin k) × Bool) (octa _)
    ⟨fun a ↦ (Sum.inl a, true), fun a b h ↦ Sum.inl.inj (congrArg Prod.fst h)⟩ octaVec
    ?_ ?_ octa_complete le_rfl
  · exact fun a b hab _ ↦ octa_adj.2 fun h ↦ hab (Sum.inl.inj h)
  · intro a
    have h : (if true = true then (1 : ℝ) else -1) = 1 := if_pos rfl
    exact congrArg (Pi.single (M := fun _ : (V × Bool) ⊕ Fin k ↦ ℝ) (Sum.inl a)) h

end

end AsphericalHopfQuestion.Aspherical

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Cliques
public import BieriCentre.Pairs

/-!
# The connectivity lemma

A vertex of type `k` is a pair `(u, f)` that can be the image of the two basis vectors at `k` under
a triangular matrix and its inverse transpose. Two vertices are joined if their types are far from
each other and `pair f u' = 0 = pair f' u`. "Far" is a symmetric relation that excludes, for every
`k`, only `k` itself and at most one index on each side.

* `verts P T Δ`: the vertices that live on `T` with type in `Δ`.
* `exists_act`: `Tri P T` is transitive on the vertices of one type.
* `mem_link_iff`: the link of a standard vertex is a complex of the same kind.
* `acyc_verts`: if `Δ` has at least `4 q + 1` members, every cycle of cliques with `q` members is a
  boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp Cliques

/-- A type with two vectors. -/
@[ext] structure Vtx (ι R : Type*) [CommRing R] where
  /-- the type -/
  k : ι
  /-- the vector -/
  u : ι →₀ R
  /-- the form -/
  f : ι →₀ R

variable {ι R : Type*} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}

/-- Pairs of automorphisms act on vertices. -/
noncomputable def act (g : Amb ι R) (v : Vtx ι R) : Vtx ι R := ⟨v.k, g.1 v.u, g.2 v.f⟩

omit [LinearOrder ι] in
lemma act_inv (g : Amb ι R) (v : Vtx ι R) : act g⁻¹ (act g v) = v := by
  obtain ⟨k, u, f⟩ := v
  simp only [act, inv_fst, inv_snd]

omit [LinearOrder ι] in
lemma inv_act (g : Amb ι R) (v : Vtx ι R) : act g (act g⁻¹ v) = v := by
  obtain ⟨k, u, f⟩ := v
  simp only [act, fst_inv, snd_inv]

/-- The standard vertex. -/
noncomputable def std (k : ι) : Vtx ι R := ⟨k, e k, e k⟩

/-- The vertices that live on `T` with type in `Δ`. -/
def verts (P : Subgroup Rˣ) (T Δ : Finset ι) : Set (Vtx ι R) :=
  {v | v.k ∈ T ∧ v.k ∈ Δ ∧ Low v.k v.u ∧ High v.k v.f ∧
    (∃ c ∈ P, v.u v.k = ((c : Rˣ) : R) ∧ v.f v.k = ((c⁻¹ : Rˣ) : R)) ∧
    ∀ x, x ∉ T → v.u x = 0 ∧ v.f x = 0}

/-- Two vertices are joined. -/
def adj (far : ι → ι → Prop) (v w : Vtx ι R) : Prop :=
  far v.k w.k ∧ pair v.f w.u = 0 ∧ pair w.f v.u = 0

variable {far : ι → ι → Prop} {T Δ D : Finset ι}

lemma std_mem {k : ι} (hT : k ∈ T) (hΔ : k ∈ Δ) : (std k : Vtx ι R) ∈ verts P T Δ := by
  refine ⟨hT, hΔ, low_e k, high_e k, ⟨1, P.one_mem, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [Units.val_one]
    exact e_same k
  · rw [inv_one, Units.val_one]
    exact e_same k
  · have h : k ≠ x := fun h => hx (h ▸ hT)
    exact ⟨e_ne h, e_ne h⟩

lemma act_mem {g : Amb ι R} (hg : g ∈ Tri P T) {v : Vtx ι R} (hv : v ∈ verts P T Δ) :
    act g v ∈ verts P T Δ := by
  obtain ⟨h1, h2, h3, h4, ⟨c, hc, h5, h6⟩, h7⟩ := hv
  refine ⟨h1, h2, low_map (upper_low hg.1) h3, high_map (upper_high hg.1) h4, ?_, fun x hx => ?_⟩
  · obtain ⟨c', hc', h8, h9⟩ := upper_diag hg.1 v.k
    refine ⟨c * c', P.mul_mem hc hc', ?_, ?_⟩
    · change g.1 v.u v.k = _
      rw [low_diag (upper_low hg.1) h3, h5, h8, Units.val_mul]
    · change g.2 v.f v.k = _
      rw [high_diag (upper_high hg.1) h4, h6, h9, mul_inv, Units.val_mul]
  · have h8 := hg.2 x hx
    constructor
    · change g.1 v.u x = 0
      rw [fst_coord hg.1.1 h8.2, (h7 x hx).1]
    · change g.2 v.f x = 0
      rw [snd_coord hg.1.1 h8.1, (h7 x hx).2]

omit [LinearOrder ι] in
lemma act_adj {g : Amb ι R} (hg : g ∈ Pres ι R) {v w : Vtx ι R} (h : adj far v w) :
    adj far (act g v) (act g w) :=
  ⟨h.1, (hg _ _).trans h.2.1, (hg _ _).trans h.2.2⟩

/-- Every vertex is the image of a standard one. -/
lemma exists_act {v : Vtx ι R} (hv : v ∈ verts P T Δ) :
    ∃ g ∈ (Tri P T : Subgroup (Amb ι R)), act g (std v.k) = v := by
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := hv
  obtain ⟨g, hg, h7, h8⟩ := exists_tri h3 h4 h5 h6 h1
  refine ⟨g, hg, ?_⟩
  obtain ⟨k, u, f⟩ := v
  simp only [act, std] at h7 h8 ⊢
  rw [h7, h8]

/-- The link of a standard vertex. -/
lemma mem_link_iff (hi : ∀ k, ¬ far k k) {k : ι} (hk : k ∈ T) {D' : Finset ι}
    (hD' : ∀ l, l ∈ D' ↔ l ∈ D ∧ far k l) (w : Vtx ι R) :
    w ∈ verts P (T.erase k) D' ↔ w ∈ verts P T D ∧ adj far (std k) w := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨h7, h8⟩ := (hD' _).1 h2
    have h9 := h6 k (Finset.notMem_erase k T)
    refine ⟨⟨Finset.mem_of_mem_erase h1, h7, h3, h4, h5, fun x hx =>
      h6 x fun hx' => hx (Finset.mem_of_mem_erase hx')⟩, h8, ?_, ?_⟩
    · exact (pair_e_left k w.u).trans h9.1
    · exact (pair_e_right k w.f).trans h9.2
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩
    have h10 : w.k ≠ k := by
      intro h
      have h7' : far k w.k := h7
      rw [h] at h7'
      exact hi k h7'
    refine ⟨Finset.mem_erase.2 ⟨h10, h1⟩, (hD' _).2 ⟨h2, h7⟩, h3, h4, h5, fun x hx => ?_⟩
    by_cases hxk : x = k
    · subst hxk
      exact ⟨(pair_e_left x w.u).symm.trans h8, (pair_e_right x w.f).symm.trans h9⟩
    · exact h6 x fun hx' => hx (Finset.mem_erase.2 ⟨hxk, hx'⟩)

/-- What is used of the relation "far". -/
structure IsFar (far : ι → ι → Prop) : Prop where
  symm : ∀ k l, far k l → far l k
  irrefl : ∀ k, ¬ far k k
  up : ∀ k, ∃ a, ∀ l, k < l → ¬ far k l → l = a
  down : ∀ k, ∃ a, ∀ l, l < k → ¬ far k l → l = a

/-- At most three indices are not far from `k`. -/
lemma IsFar.card_le (hf : IsFar far) (k : ι) {D' : Finset ι}
    (hD' : ∀ l, l ∈ D' ↔ l ∈ D ∧ far k l) : D.card ≤ D'.card + 3 := by
  obtain ⟨a, ha⟩ := hf.up k
  obtain ⟨b, hb⟩ := hf.down k
  have h : D ⊆ D' ∪ {k, a, b} := by
    intro l hl
    by_cases h1 : far k l
    · exact Finset.mem_union_left _ ((hD' l).2 ⟨hl, h1⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rcases lt_trichotomy k l with h2 | h2 | h2
      · exact Or.inr (Or.inl (ha l h2 h1))
      · exact Or.inl h2.symm
      · exact Or.inr (Or.inr (hb l h2 h1))
  calc D.card ≤ (D' ∪ {k, a, b}).card := Finset.card_le_card h
    _ ≤ D'.card + ({k, a, b} : Finset ι).card := Finset.card_union_le _ _
    _ ≤ D'.card + 3 := Nat.add_le_add_left Finset.card_le_three _

/-- The link of any vertex, from the case of standard vertices. -/
lemma acyc_link (hf : IsFar far) {q : ℕ}
    (ih : ∀ T Δ : Finset ι, Δ ⊆ T → 4 * q + 1 ≤ Δ.card →
      AcycAt (adj far) (verts P T Δ : Set (Vtx ι R)) q)
    (hD : D ⊆ T) (hc : 4 * q + 4 ≤ D.card) {v : Vtx ι R} (hv : v ∈ verts P T Δ) :
    AcycAt (adj far) {w : Vtx ι R | w ∈ verts P T D ∧ adj far v w} q := by
  classical
  obtain ⟨g, hg, hgv⟩ := exists_act hv
  have hD' : ∀ l, l ∈ D.filter (fun l => far v.k l) ↔ l ∈ D ∧ far v.k l :=
    fun l => Finset.mem_filter
  have h1 := hf.card_le v.k hD'
  have h2 : D.filter (fun l => far v.k l) ⊆ T.erase v.k := by
    intro l hl
    obtain ⟨h3, h4⟩ := (hD' l).1 hl
    refine Finset.mem_erase.2 ⟨?_, hD h3⟩
    rintro rfl
    exact hf.irrefl _ h4
  have hvT : v.k ∈ T := hv.1
  have hgv' : act g⁻¹ v = std v.k := by
    conv_lhs => rw [← hgv]
    exact act_inv g _
  refine (ih (T.erase v.k) (D.filter fun l => far v.k l) h2 (by omega)).image (act g) (act g⁻¹)
    (inv_act g) ?_ ?_ (fun _ _ h => act_adj hg.1.1 h)
    (fun _ _ h => act_adj (Subgroup.inv_mem _ hg.1.1) h)
  · intro w hw
    obtain ⟨h3, h4⟩ := (mem_link_iff hf.irrefl hvT hD' w).1 hw
    have h5 := act_adj hg.1.1 h4
    rw [hgv] at h5
    exact ⟨act_mem hg h3, h5⟩
  · rintro w ⟨h3, h4⟩
    have h5 := act_adj (Subgroup.inv_mem _ hg.1.1) h4
    rw [hgv'] at h5
    exact (mem_link_iff hf.irrefl hvT hD' _).2 ⟨act_mem (Subgroup.inv_mem _ hg) h3, h5⟩

/-- **The connectivity lemma.** -/
theorem acyc_verts (hf : IsFar far) (q : ℕ) : ∀ T Δ : Finset ι, Δ ⊆ T → 4 * q + 1 ≤ Δ.card →
    AcycAt (adj far) (verts P T Δ : Set (Vtx ι R)) q := by
  induction q with
  | zero =>
    intro T Δ hΔ hc
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (show 0 < Δ.card by omega)
    exact acycAt_zero (std_mem (hΔ hk) hk)
  | succ q ih =>
    intro T Δ hΔ hc
    have hne : Δ.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j, hj, hmin⟩ : ∃ j ∈ Δ, ∀ l ∈ Δ, j ≤ l :=
      ⟨Δ.min' hne, Δ.min'_mem hne, fun l hl => Δ.min'_le l hl⟩
    obtain ⟨j', hj'⟩ := hf.up j
    have hcard : (Δ.erase j).card + 1 = Δ.card := Finset.card_erase_add_one hj
    have hErase : ∀ v : Vtx ι R, v ∈ verts P T (Δ.erase j) ↔ v ∈ verts P T Δ ∧ v.k ≠ j := by
      intro v
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, Finset.mem_of_mem_erase h2, h3⟩, Finset.ne_of_mem_erase h2⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, Finset.mem_erase.2 ⟨h4, h2⟩, h3⟩
    refine acycAt_succ (A := verts P T Δ) (E := verts P T (Δ.erase j))
      (G := {v | v ∈ verts P T (Δ.erase j) ∧ far j v.k}) (w := std j)
      (fun u v h => ⟨hf.symm _ _ h.1, h.2.2, h.2.1⟩) (fun u h => hf.irrefl _ h.1)
      (std_mem (hΔ hj) hj) (fun v hv => ((hErase v).1 hv).1) (fun v hv => hv.1) ?_ ?_
    · -- vertices of type `j` and of the next type
      intro v hv hvG
      refine ⟨fun u hu hvu => ?_, acyc_link hf ih hΔ (by omega) hv⟩
      by_cases h1 : v.k = j
      · have h2 : far j u.k := h1 ▸ hvu.1
        refine ⟨(hErase u).2 ⟨hu, fun h3 => ?_⟩, h2⟩
        rw [h3] at h2
        exact hf.irrefl j h2
      · have h2 : ¬ far j v.k := fun h => hvG ⟨(hErase v).2 ⟨hv, h1⟩, h⟩
        have h3 : v.k = j' := hj' _ (lt_of_le_of_ne (hmin _ hv.2.1) (Ne.symm h1)) h2
        have h4 : u.k ≠ j := by
          intro h
          have h5 := hf.symm _ _ hvu.1
          rw [h] at h5
          exact h2 h5
        refine ⟨(hErase u).2 ⟨hu, h4⟩, ?_⟩
        by_contra h5
        have h6 : u.k = j' := hj' _ (lt_of_le_of_ne (hmin _ hu.2.1) (Ne.symm h4)) h5
        have h7 := hvu.1
        rw [h3, h6] at h7
        exact hf.irrefl _ h7
    · -- the exchange
      rintro v ⟨hvE, hfar⟩ _
      obtain ⟨hv, hvj⟩ := (hErase v).1 hvE
      have hjv : j < v.k := lt_of_le_of_ne (hmin _ hv.2.1) (Ne.symm hvj)
      have hcoord : ∀ x, x ≠ j → (v.u - v.u j • e j : ι →₀ R) x = v.u x := by
        intro x hx
        rw [Finsupp.sub_apply, Finsupp.smul_apply, e_ne (Ne.symm hx), smul_zero, sub_zero]
      have hcoordj : (v.u - v.u j • e j : ι →₀ R) j = 0 := by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, e_same, smul_eq_mul, mul_one, sub_self]
      obtain ⟨h1, h2, h3, h4, ⟨c, hcP, h5, h6⟩, h7⟩ := hvE
      refine ⟨⟨v.k, v.u - v.u j • e j, v.f⟩, ⟨⟨h1, h2, ?_, h4, ⟨c, hcP, ?_, h6⟩, ?_⟩, hfar⟩,
        ⟨hfar, ?_, ?_⟩, ?_, ?_⟩
      · intro s hs
        exact (hcoord s (ne_of_gt (hjv.trans hs))).trans (h3 s hs)
      · exact (hcoord v.k hvj).trans h5
      · intro x hx
        have hxj : x ≠ j := fun h => hx (h ▸ hΔ hj)
        exact ⟨(hcoord x hxj).trans (h7 x hx).1, (h7 x hx).2⟩
      · exact (pair_e_left j _).trans hcoordj
      · exact (pair_e_right j v.f).trans (h4 j hjv)
      · intro u hu hvu
        obtain ⟨huA, huj⟩ := (hErase u).1 hu
        have hju : j < u.k := lt_of_le_of_ne (hmin _ huA.2.1) (Ne.symm huj)
        refine ⟨hvu.1, hvu.2.1, ?_⟩
        change pair u.f (v.u - v.u j • e j) = 0
        rw [sub_eq_add_neg, ← neg_smul, pair_add_right, pair_smul_right, pair_e_right,
          huA.2.2.2.1 j hju, mul_zero, add_zero]
        exact hvu.2.2
      · exact acyc_link hf ih ((Finset.erase_subset j Δ).trans hΔ) (by omega) hv

end BieriCentre

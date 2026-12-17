/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.ListFP
public import BieriCentre.Matrices
public import Mathlib.Order.WellFounded

/-!
# General position: one more trivial column

`F` is a group of order automorphisms of `ι`, and `Ω` is an `F`-invariant set. Of these only the
properties in `Nice` are used. Let `c` be in `C` but not in `Q`. The group `Gam P F Ω C Q` acts on
the set of possible images of `e c`. Lists of such vectors, the newest first, are good if every
member differs from all older ones by a vector with the same leading index and a leading
coefficient in `P`, and these indices grow and are larger than all members of `C ∪ Q` below `c`.

* `gam_step`: if `Gam P F Ω C (Q + c)` is of type `FP_n`, and if `Gam P F Ω C Q'` is of type `FP_m`
  for all `m < n` and all finite subsets `Q'` of `Ω`, then `Gam P F Ω C Q` is of type `FP_n`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

/-- What is used of the group `F` and the set `Ω`. -/
structure Nice {ι : Type} [LinearOrder ι] (F : Subgroup (ι ≃o ι)) (Ω : Set ι) : Prop where
  /-- `Ω` is invariant -/
  inv : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω
  /-- directly below a point of `Ω` there are points of `Ω` -/
  left : ∀ c ∈ Ω, ∀ E : Finset ι, (∀ x ∈ E, x ∈ Ω) → ∃ y ∈ Ω, y < c ∧ ∀ x ∈ E, x < c → x < y
  /-- finite subsets of `Ω` with the same number of members can be moved to each other -/
  trans : ∀ S S' : Finset ι, (∀ x ∈ S, x ∈ Ω) → (∀ x ∈ S', x ∈ Ω) → S.card = S'.card →
    ∃ b ∈ F, S.map b.toEquiv.toEmbedding = S'

variable {ι R : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι}

/-- Two points in the same gap of a finite set can be moved to each other without moving the
set. -/
lemma Nice.gap (hN : Nice F Ω) {S : Finset ι} (hS : ∀ x ∈ S, x ∈ Ω) {y z : ι} (hy : y ∈ Ω)
    (hz : z ∈ Ω) (hyz : ∀ x ∈ S, (x < y ∧ x < z) ∨ (y < x ∧ z < x)) :
    ∃ b ∈ F, (∀ x ∈ S, b x = x) ∧ b y = z := by
  classical
  have hyS : y ∉ S := fun h => (hyz y h).elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1
  have hzS : z ∉ S := fun h => (hyz z h).elim (fun h => lt_irrefl _ h.2) fun h => lt_irrefl _ h.2
  obtain ⟨b, hb, h1⟩ := hN.trans (insert y S) (insert z S)
    (fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hy) (hS x))
    (fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hz) (hS x))
    (by rw [Finset.card_insert_of_notMem hyS, Finset.card_insert_of_notMem hzS])
  -- two increasing maps with the same image
  let f : {x // x ∈ insert y S} → ι := fun x => b x.1
  let g : {x // x ∈ insert y S} → ι := fun x => if x.1 = y then z else x.1
  have hgy : ∀ x (hx : x ∈ insert y S), x = y → g ⟨x, hx⟩ = z := fun x hx h => ite_eq_left h
  have hgS : ∀ x (hx : x ∈ insert y S), x ∈ S → g ⟨x, hx⟩ = x := fun x hx h =>
    ite_eq_right fun h' : x = y => hyS (h' ▸ h)
  have hf : StrictMono f := fun x x' h => b.lt_iff_lt.2 h
  have hg : StrictMono g := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    have h' : x < x' := h
    rcases Finset.mem_insert.1 hx with h2 | h2 <;> rcases Finset.mem_insert.1 hx' with h3 | h3
    · rw [h2, h3] at h'
      exact absurd h' (lt_irrefl _)
    · rw [hgy x hx h2, hgS x' hx' h3]
      rw [h2] at h'
      exact ((hyz x' h3).resolve_left fun h => lt_asymm h.1 h').2
    · rw [hgS x hx h2, hgy x' hx' h3]
      rw [h3] at h'
      exact ((hyz x h2).resolve_right fun h => lt_asymm h.1 h').2
    · rw [hgS x hx h2, hgS x' hx' h3]
      exact h'
  have hr : Set.range f = Set.range g := by
    ext w
    have h4 : w ∈ Set.range f ↔ w ∈ insert z S := by
      rw [← h1, Finset.mem_map]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [h4]
    constructor
    · intro hw
      rcases Finset.mem_insert.1 hw with h | h
      · exact ⟨⟨y, Finset.mem_insert_self y S⟩, (hgy y _ rfl).trans h.symm⟩
      · exact ⟨⟨w, Finset.mem_insert_of_mem h⟩, hgS w _ h⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_insert.1 hx with h | h
      · rw [hgy x hx h]
        exact Finset.mem_insert_self z S
      · rw [hgS x hx h]
        exact Finset.mem_insert_of_mem h
  have hfg : f = g := (hf.range_inj hg).1 hr
  refine ⟨b, hb, fun x hx => ?_, ?_⟩
  · exact (congrFun hfg ⟨x, Finset.mem_insert_of_mem hx⟩).trans (hgS x _ hx)
  · exact (congrFun hfg ⟨y, Finset.mem_insert_self y S⟩).trans (hgy y _ rfl)

section Step

variable (P Ω) in
/-- The possible images of `e c`. -/
def Orb (C : Finset ι) (c : ι) : Set (ι →₀ R) :=
  {y | y c = 1 ∧ Low c y ∧ (∀ x ∈ C, x ≠ c → y x = 0) ∧ ∀ x, x ∉ Ω → y x = 0}

/-- The indices in the gap directly below `c`. -/
def Btw (Ω : Set ι) (C Q : Finset ι) (c l : ι) : Prop :=
  l ∈ Ω ∧ l < c ∧ ∀ x, x ∈ C ∨ x ∈ Q → x < c → x < l

/-- Good lists of columns, the newest first. -/
def GoodCol (P : Subgroup Rˣ) (Ω : Set ι) (C Q : Finset ι) (c : ι) : List (ι →₀ R) → Prop
  | [] => True
  | y :: l => GoodCol P Ω C Q c l ∧ y ∈ Orb Ω C c ∧ ∃ i, Btw Ω C Q c i ∧
      (∀ w ∈ l, (∃ d ∈ P, y i - w i = ((d : Rˣ) : R)) ∧ ∀ s, i < s → y s = w s) ∧
      ∀ w ∈ l, ∀ w' ∈ l, ∀ s, i ≤ s → w s = w' s

variable {C Q : Finset ι} {c : ι}

lemma goodCol_sublist : ∀ (l l' : List (ι →₀ R)), l'.Sublist l → GoodCol P Ω C Q c l →
    GoodCol P Ω C Q c l'
  | [], l', h, _ => by
    rw [List.sublist_nil.1 h]
    trivial
  | v :: l, l', h, hl => by
    obtain ⟨h1, h0, i, h2, h3, h4⟩ := hl
    rcases List.sublist_cons_iff.1 h with h5 | ⟨r, rfl, h5⟩
    · exact goodCol_sublist l l' h5 h1
    · exact ⟨goodCol_sublist l r h5 h1, h0, i, h2, fun w hw => h3 w (h5.subset hw),
        fun w hw w' hw' => h4 w (h5.subset hw) w' (h5.subset hw')⟩

lemma goodCol_orb : ∀ (l : List (ι →₀ R)), GoodCol P Ω C Q c l → ∀ y ∈ l, y ∈ Orb Ω C c
  | [], _, y, hy => absurd hy List.not_mem_nil
  | v :: l, h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.2.1
    · exact goodCol_orb l h.1 y hy

lemma btw_notMem {i : ι} (h : Btw Ω C Q c i) {x : ι} (hx : x ∈ C ∨ x ∈ Q) : i ≠ x := by
  rintro rfl
  exact lt_irrefl _ (h.2.2 _ hx h.2.1)

/-- **The cone.** -/
lemma goodCol_cone (hN : Nice F Ω) (hC : ∀ x ∈ C, x ∈ Ω) (hQ : ∀ x ∈ Q, x ∈ Ω) (hc : c ∈ Ω)
    (s : Finset (List (ι →₀ R))) (hs : ∀ l ∈ s, GoodCol P Ω C Q c l) :
    ∃ v, ∀ l ∈ s, GoodCol P Ω C Q c (v :: l) := by
  classical
  let E : Finset ι := C ∪ Q ∪ s.biUnion fun l => l.toFinset.biUnion fun w => w.support
  have hE : ∀ x ∈ E, x ∈ Ω := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_union.1 hx).elim (hC x) (hQ x)
    · obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨w, hw, hx⟩ := Finset.mem_biUnion.1 hx
      by_contra h
      exact Finsupp.mem_support_iff.1 hx
        ((goodCol_orb l (hs l hl) w (List.mem_toFinset.1 hw)).2.2.2 x h)
  obtain ⟨i, hi, hic, h1⟩ := hN.left c hc E hE
  have hbtw : Btw Ω C Q c i := ⟨hi, hic, fun x hx => h1 x
    (Finset.mem_union_left _ (Finset.mem_union.2 hx))⟩
  have hci : c ≠ i := ne_of_gt hic
  have hold : ∀ l ∈ s, ∀ w ∈ l, ∀ t, i ≤ t → w t = (e c : ι →₀ R) t := by
    intro l hl w hw t ht
    have hwO := goodCol_orb l (hs l hl) w hw
    rcases lt_trichotomy t c with h | h | h
    · rw [e_ne (ne_of_gt h)]
      by_contra h2
      have h3 : t ∈ E := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hl,
        Finset.mem_biUnion.2 ⟨w, List.mem_toFinset.2 hw, Finsupp.mem_support_iff.2 h2⟩⟩)
      exact absurd (h1 t h3 h) (not_lt.2 ht)
    · rw [h, e_same, hwO.1]
    · rw [e_ne (ne_of_lt h), hwO.2.1 t h]
  refine ⟨e c + e i, fun l hl => ⟨hs l hl, ⟨?_, fun t ht => ?_, fun x hx hxc => ?_,
    fun x hx => ?_⟩, i, hbtw, fun w hw => ⟨⟨1, P.one_mem, ?_⟩, fun t ht => ?_⟩,
    fun w hw w' hw' t ht => ?_⟩⟩
  · rw [Finsupp.add_apply, e_same, e_ne (Ne.symm hci), add_zero]
  · rw [Finsupp.add_apply, e_ne (ne_of_lt ht), e_ne (ne_of_lt (hic.trans ht)), add_zero]
  · rw [Finsupp.add_apply, e_ne (Ne.symm hxc), e_ne (btw_notMem hbtw (Or.inl hx)), add_zero]
  · have hcx : c ≠ x := fun h => hx (h ▸ hc)
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    rw [Finsupp.add_apply, e_ne hcx, e_ne hix, add_zero]
  · rw [hold l hl w hw i le_rfl, Finsupp.add_apply, e_same, Units.val_one, add_sub_cancel_left]
  · rw [hold l hl w hw t ht.le, Finsupp.add_apply, e_ne (ne_of_lt ht), add_zero]
  · rw [hold l hl w hw t ht, hold l hl w' hw' t ht]

variable {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω}

lemma perm_symm_coord (b : ι ≃o ι) (v : ι →₀ R) (s : ι) :
    (perm b : Amb ι R).1 v s = v (b.symm s) := by
  conv_lhs => rw [← b.apply_symm_apply s]
  exact perm_coord b v _

/-- A triangular matrix does not enlarge a vector that vanishes from `i` on. -/
lemma upper_below {A : Amb ι R} (hA : A ∈ Upper P) {i : ι} {v : ι →₀ R}
    (hv : ∀ s, i ≤ s → v s = 0) : ∀ s, i ≤ s → A.1 v s = 0 := by
  intro s hs
  rw [map_coord]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases le_or_gt i y with h | h
  · rw [hv y h, zero_mul]
  · rw [upper_low hA y s (lt_of_lt_of_le h hs), mul_zero]

/-- The group maps good lists to good lists. -/
lemma goodCol_map [Nontrivial R] (hcC : c ∈ C) {g : Amb ι R} (hg : g ∈ Gam P F Ω hΩ C Q) :
    ∀ l : List (ι →₀ R), GoodCol P Ω C Q c l → GoodCol P Ω C Q c (l.map g.1) := by
  have hg3 := hg.2.2
  obtain ⟨T, hT, A, hA, b, hb, rfl, hb1, _, _⟩ := gam_split hg
  have hp : A * perm b ∈ Pres ι R := Subgroup.mul_mem _ hA.1.1 (perm_mem_pres b)
  have hbc : b c = c := hb1 c (Or.inl hcC)
  have hbc' : b.symm c = c := by rw [OrderIso.symm_apply_eq, hbc]
  intro l
  induction l with
  | nil => exact fun _ => trivial
  | cons y l ih =>
    rintro ⟨h1, ⟨h2, h3, h4, h5⟩, i, h6, h7, h8⟩
    rw [List.map_cons]
    refine ⟨ih h1, ⟨?_, ?_, fun x hx hxc => ?_, fun x hx => ?_⟩, b i, ⟨hΩ b hb i h6.1, ?_,
      fun x hx hxc => ?_⟩, ?_, ?_⟩
    · rw [fst_coord hp (hg3 c hcC), h2]
    · rw [mul_fst]
      refine low_map (upper_low hA.1) fun s hs => ?_
      rw [perm_symm_coord]
      refine h3 _ ?_
      rw [← hbc']
      exact b.symm.lt_iff_lt.2 hs
    · rw [fst_coord hp (hg3 x hx), h4 x hx hxc]
    · rw [mul_fst, fst_coord hA.1.1 (hA.2 x fun h => hx (hT x h)).2, perm_symm_coord]
      refine h5 _ fun h => hx ?_
      have h9 := hΩ b hb _ h
      rwa [b.apply_symm_apply] at h9
    · rw [← hbc]
      exact b.lt_iff_lt.2 h6.2.1
    · rw [← hb1 x hx]
      exact b.lt_iff_lt.2 (h6.2.2 x hx hxc)
    · intro w' hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      obtain ⟨⟨d, hd, h9⟩, h10⟩ := h7 w hw
      have h11 : Low (b i) ((perm b : Amb ι R).1 (y - w)) := by
        intro s hs
        rw [perm_symm_coord, Finsupp.sub_apply, h10 _ (by
          rw [← b.symm_apply_apply i]
          exact b.symm.lt_iff_lt.2 hs), sub_self]
      have h12 : ∀ s, (A * perm b).1 y s - (A * perm b).1 w s =
          A.1 ((perm b : Amb ι R).1 (y - w)) s := by
        intro s
        rw [← Finsupp.sub_apply, ← map_sub, mul_fst]
      constructor
      · obtain ⟨d', hd', h13, _⟩ := upper_diag hA.1 (b i)
        refine ⟨d * d', P.mul_mem hd hd', ?_⟩
        rw [h12, low_diag (upper_low hA.1) h11, h13, perm_coord, Finsupp.sub_apply, h9,
          Units.val_mul]
      · intro s hs
        have h13 := low_map (upper_low hA.1) h11 s hs
        rw [← h12] at h13
        exact sub_eq_zero.1 h13
    · intro v hv v' hv' s hs
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hv'
      have h9 := upper_below hA.1 (i := b i) (v := (perm b : Amb ι R).1 (w - w')) (fun s hs => by
        rw [perm_symm_coord, Finsupp.sub_apply, h8 w hw w' hw' _ (by
          rw [← b.symm_apply_apply i]
          exact b.symm.le_iff_le.2 hs), sub_self]) s hs
      rw [← mul_fst, map_sub, Finsupp.sub_apply] at h9
      exact sub_eq_zero.1 h9

/-- A member of the group that maps `e i` to `z` and fixes all other basis vectors. -/
lemma exists_move {i : ι} (hi : i ∈ Ω) (hiQ : i ∉ Q) {z : ι →₀ R} (hz : Low i z) {d : Rˣ}
    (hd : d ∈ P) (hzd : z i = (d : R)) (hzC : ∀ x ∈ C, z x = (e i : ι →₀ R) x)
    (hzΩ : ∀ x, x ∉ Ω → z x = 0) :
    ∃ g ∈ (Gam P F Ω hΩ C Q : Subgroup (Amb ι R)), ∀ v, g.1 v = v + v i • (z - e i) := by
  classical
  have h1 : 1 + pair (e i) (z - e i) = (d : R) := by
    rw [pair_e_left, Finsupp.sub_apply, hzd, e_same]
    ring
  have h2 : ∀ v, (one (e i) (z - e i) d h1).1 v = v + v i • (z - e i) := by
    intro v
    rw [one_fst, pair_e_left]
  refine ⟨one (e i) (z - e i) d h1, ⟨tri_mem_big (T := insert i z.support) (fun x hx => ?_)
    ⟨one_mem_upper fun x => ?_, one_mem_fix fun x hx => ?_⟩, fun q hq => ?_, fun x hx => ?_⟩, h2⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hi
    · by_contra h
      exact Finsupp.mem_support_iff.1 hx (hzΩ x h)
  · by_cases h : i = x
    · subst h
      refine Or.inr ⟨fun s hs => ?_, d, hd, ?_⟩
      · rw [Finsupp.sub_apply, hz s hs, low_e i s hs, sub_zero]
      · rw [Finsupp.sub_apply, hzd, e_same]
        ring
    · exact Or.inl (e_ne h)
  · have h3 : i ≠ x := fun h => hx (h ▸ Finset.mem_insert_self i _)
    have h4 : z x = 0 := by
      by_contra h
      exact hx (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 h))
    rw [Finsupp.sub_apply, h4, e_ne h3, sub_zero]
    exact ⟨rfl, rfl⟩
  · have hqi : q ≠ i := fun h => hiQ (h ▸ hq)
    rw [h2, e_ne hqi, zero_smul, add_zero]
  · rw [one_snd, pair_e_left, Finsupp.sub_apply, hzC x hx, sub_self, mul_zero, zero_smul,
      sub_zero]

/-- The standard list for a list of indices. -/
noncomputable def stdList (c : ι) (L : List ι) : List (ι →₀ R) :=
  L.map (fun i => e c + e i) ++ [e c]

/-- Decreasing lists of indices in the gap below `c`. -/
def Desc (Ω : Set ι) (C Q : Finset ι) (c : ι) (L : List ι) : Prop :=
  (∀ i ∈ L, Btw Ω C Q c i) ∧ L.Pairwise (fun i j => j < i)

/-- Every good list is the image of a standard one. -/
lemma exists_std [Nontrivial R] (hc : c ∈ Ω) (hcC : c ∈ C) (hcQ : c ∉ Q) :
    ∀ (l : List (ι →₀ R)), l ≠ [] → GoodCol P Ω C Q c l →
      ∃ L : List ι, Desc Ω C Q c L ∧ L.length + 1 = l.length ∧
        ∃ g ∈ (Gam P F Ω hΩ C Q : Subgroup (Amb ι R)), (stdList c L).map g.1 = l := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons y l ih =>
    intro _ hy
    by_cases hl : l = []
    · subst hl
      obtain ⟨_, ⟨h1, h2, h3, h4⟩, _⟩ := hy
      obtain ⟨g, hg, h5⟩ := exists_move (P := P) (F := F) (hΩ := hΩ) (C := C) (Q := Q) hc hcQ h2
        P.one_mem (h1.trans Units.val_one.symm) (fun x hx => by
          by_cases h : x = c
          · rw [h, h1, e_same]
          · rw [h3 x hx h, e_ne (Ne.symm h)]) h4
      refine ⟨[], ⟨by simp, List.Pairwise.nil⟩, rfl, g, hg, ?_⟩
      rw [stdList, List.map_nil, List.nil_append, List.map_cons, List.map_nil, h5, e_same,
        one_smul, add_sub_cancel]
    · obtain ⟨L, hL, h1, g, hg, h2⟩ := ih hl hy.1
      -- pull back the new member
      have hg' := Subgroup.inv_mem _ hg
      have hy' := goodCol_map hcC hg' _ hy
      have h3 : (y :: l).map (g⁻¹).1 = (g⁻¹).1 y :: stdList c L := by
        rw [List.map_cons, ← h2, List.map_map]
        congr 1
        conv_rhs => rw [← List.map_id (stdList c L)]
        exact List.map_congr_left fun v _ => inv_fst g v
      rw [h3] at hy'
      obtain ⟨_, ⟨h4, h5, h6, h7⟩, i, h8, h9, h10⟩ := hy'
      have hec : (e c : ι →₀ R) ∈ stdList c L := by simp [stdList]
      have hel : ∀ j ∈ L, (e c + e j : ι →₀ R) ∈ stdList c L := fun j hj =>
        List.mem_append_left _ (List.mem_map.2 ⟨j, hj, rfl⟩)
      obtain ⟨⟨d, hd, h11⟩, h12⟩ := h9 _ hec
      have hci : c ≠ i := ne_of_gt h8.2.1
      -- the new index is larger than the old ones
      have hlt : ∀ j ∈ L, j < i := by
        intro j hj
        by_contra h
        have h13 := h10 _ (hel j hj) _ hec j (not_lt.1 h)
        rw [Finsupp.add_apply, e_same, add_eq_left] at h13
        exact one_ne_zero h13
      obtain ⟨k, hk, h14⟩ := exists_move (P := P) (F := F) (hΩ := hΩ) (C := C) (Q := Q)
        (z := (g⁻¹).1 y - e c) h8.1 (fun h => btw_notMem h8 (Or.inr h) rfl)
        (fun s hs => by rw [Finsupp.sub_apply, h12 s hs, sub_self]) hd
        (by rw [Finsupp.sub_apply, h11]) (fun x hx => by
          rw [e_ne (btw_notMem h8 (Or.inl hx)), Finsupp.sub_apply]
          by_cases h : x = c
          · rw [h, h4, e_same, sub_self]
          · rw [h6 x hx h, e_ne (Ne.symm h), sub_zero])
        (fun x hx => by
          have hcx : c ≠ x := fun h => hx (h ▸ hc)
          rw [Finsupp.sub_apply, h7 x hx, e_ne hcx, sub_zero])
      refine ⟨i :: L, ⟨fun j hj => ?_, List.pairwise_cons.2 ⟨hlt, hL.2⟩⟩, by
        rw [List.length_cons, List.length_cons, h1], g * k, Subgroup.mul_mem _ hg hk, ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h8
        · exact hL.1 j hj
      · have h15 : stdList c (i :: L) = (e c + e i : ι →₀ R) :: stdList c L := rfl
        have h16 : k.1 (e c + e i) = (g⁻¹).1 y := by
          rw [h14, Finsupp.add_apply, e_ne hci, e_same, zero_add, one_smul]
          abel
        have h17 : ∀ v ∈ (stdList c L : List (ι →₀ R)), k.1 v = v := by
          intro v hv
          have h18 : v i = 0 := by
            rcases List.mem_append.1 hv with hv | hv
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
              rw [Finsupp.add_apply, e_ne hci, e_ne (ne_of_lt (hlt j hj)), add_zero]
            · rw [List.mem_singleton.1 hv, e_ne hci]
          rw [h14, h18, zero_smul, add_zero]
        rw [h15, List.map_cons, mul_fst, h16, fst_inv]
        congr 1
        rw [← h2]
        exact List.map_congr_left fun v hv => by rw [mul_fst, h17 v hv]

/-- Two standard lists of the same length are images of each other. -/
lemma exists_perm (hN : Nice F Ω) (hC : ∀ x ∈ C, x ∈ Ω) (hQ : ∀ x ∈ Q, x ∈ Ω) :
    ∀ L L' : List ι, L.length = L'.length → Desc Ω C Q c L → Desc Ω C Q c L' →
      ∃ b ∈ F, (∀ x, x ∈ C ∨ x ∈ Q → b x = x) ∧ L.map b = L' := by
  classical
  intro L
  induction L with
  | nil =>
    intro L' h _ _
    refine ⟨1, F.one_mem, fun _ _ => rfl, ?_⟩
    rw [List.map_nil]
    exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons i L ih =>
    intro L' h h1 h2
    cases L' with
    | nil => simp at h
    | cons i' L' =>
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h1.2
      obtain ⟨h3', h4'⟩ := List.pairwise_cons.1 h2.2
      obtain ⟨b, hb, h5, h6⟩ := ih L' (by simpa using h)
        ⟨fun j hj => h1.1 j (List.mem_cons_of_mem _ hj), h4⟩
        ⟨fun j hj => h2.1 j (List.mem_cons_of_mem _ hj), h4'⟩
      have hi := h1.1 i List.mem_cons_self
      have hi' := h2.1 i' List.mem_cons_self
      obtain ⟨b', hb', h7, h8⟩ := hN.gap (S := C ∪ Q ∪ L'.toFinset) (y := b i) (z := i')
        (fun x hx => by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact (Finset.mem_union.1 hx).elim (hC x) (hQ x)
          · exact (h2.1 x (List.mem_cons_of_mem _ (List.mem_toFinset.1 hx))).1)
        (hN.inv b hb i hi.1) hi'.1 (fun x hx => by
          rcases Finset.mem_union.1 hx with hx | hx
          · have hx' := Finset.mem_union.1 hx
            rcases lt_or_ge i x with h9 | h9
            · right
              refine ⟨by rw [← h5 x hx']; exact b.lt_iff_lt.2 h9, ?_⟩
              by_contra h10
              have h11 : ¬ x < c := fun h => lt_asymm h9 (hi.2.2 x hx' h)
              exact h11 (lt_of_le_of_lt (not_lt.1 h10) hi'.2.1)
            · left
              have h10 : x < c := lt_of_le_of_lt h9 hi.2.1
              exact ⟨by rw [← h5 x hx']; exact b.lt_iff_lt.2 (hi.2.2 x hx' h10),
                hi'.2.2 x hx' h10⟩
          · left
            have hx' := List.mem_toFinset.1 hx
            refine ⟨?_, h3' x hx'⟩
            rw [← h6] at hx'
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx'
            exact b.lt_iff_lt.2 (h3 j hj))
      refine ⟨b' * b, F.mul_mem hb' hb, fun x hx => ?_, ?_⟩
      · change b' (b x) = x
        rw [h5 x hx, h7 x (Finset.mem_union_left _ (Finset.mem_union.2 hx))]
      · rw [List.map_cons]
        refine congrArg₂ List.cons h8 ?_
        rw [← h6]
        refine List.map_congr_left fun j hj => ?_
        change b' (b j) = b j
        refine h7 _ (Finset.mem_union_right _ (List.mem_toFinset.2 ?_))
        rw [← h6]
        exact List.mem_map.2 ⟨j, hj, rfl⟩

/-- There are standard lists of any length. -/
lemma exists_desc (hN : Nice F Ω) (hC : ∀ x ∈ C, x ∈ Ω) (hQ : ∀ x ∈ Q, x ∈ Ω) (hc : c ∈ Ω)
    (m : ℕ) : ∃ L : List ι, L.length = m ∧ Desc Ω C Q c L := by
  classical
  induction m with
  | zero => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ m ih =>
    obtain ⟨L, h1, h2⟩ := ih
    obtain ⟨i, hi, h3, h4⟩ := hN.left c hc (C ∪ Q ∪ L.toFinset) (fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (Finset.mem_union.1 hx).elim (hC x) (hQ x)
      · exact (h2.1 x (List.mem_toFinset.1 hx)).1)
    refine ⟨i :: L, by rw [List.length_cons, h1], fun j hj => ?_, List.pairwise_cons.2
      ⟨fun j hj => h4 j (Finset.mem_union_right _ (List.mem_toFinset.2 hj)) (h2.1 j hj).2.1,
        h2.2⟩⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨hi, h3, fun x hx => h4 x (Finset.mem_union_left _ (Finset.mem_union.2 hx))⟩
    · exact h2.1 j hj

/-- The action on vectors. -/
noncomputable def actVec (H : Subgroup (Amb ι R)) : H →* Equiv.Perm (ι →₀ R) where
  toFun g := (g : Amb ι R).1.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

omit [LinearOrder ι] in
lemma actVec_apply (H : Subgroup (Amb ι R)) (g : H) (v : ι →₀ R) :
    actVec H g v = (g : Amb ι R).1 v := rfl

lemma gam_anti {C' Q' : Finset ι} (hC : C ⊆ C') (hQ : Q ⊆ Q') :
    (Gam P F Ω hΩ C' Q' : Subgroup (Amb ι R)) ≤ Gam P F Ω hΩ C Q :=
  fun _ hg => ⟨hg.1, fun q hq => hg.2.1 q (hQ hq), fun x hx => hg.2.2 x (hC hx)⟩

/-- The pointwise stabilizer of a standard list. -/
lemma fixList_std (L : List ι) :
    fixList (actVec (Gam P F Ω hΩ C Q : Subgroup (Amb ι R))) (stdList c L) =
      (Gam P F Ω hΩ C (insert c (Q ∪ L.toFinset))).subgroupOf (Gam P F Ω hΩ C Q) := by
  classical
  ext g
  rw [Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have h1 : (g : Amb ι R).1 (e c) = e c := h (e c) (by simp [stdList])
    refine ⟨g.2.1, fun q hq => ?_, g.2.2.2⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact h1
    rcases Finset.mem_union.1 hq with hq | hq
    · exact g.2.2.1 q hq
    · have h2 : (g : Amb ι R).1 (e c + e q) = e c + e q :=
        h (e c + e q) (List.mem_append_left _
          (List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, rfl⟩))
      rw [map_add, h1] at h2
      exact add_left_cancel h2
  · intro h v hv
    have h1 := h.2.1 c (Finset.mem_insert_self _ _)
    rw [actVec_apply]
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      rw [map_add, h1, h.2.1 j (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (List.mem_toFinset.2 hj)))]
    · rw [List.mem_singleton.1 hv]
      exact h1

/-- **One more trivial column.** -/
theorem gam_step [Nontrivial R] (hN : Nice F Ω) (hC : ∀ x ∈ C, x ∈ Ω) (hQ : ∀ x ∈ Q, x ∈ Ω)
    (hcC : c ∈ C) (hcQ : c ∉ Q) (n : ℕ)
    (h0 : GroupFP n (Gam P F Ω hN.inv C (insert c Q) : Subgroup (Amb ι R)))
    (h1 : ∀ m < n, ∀ Q' : Finset ι, (∀ x ∈ Q', x ∈ Ω) →
      GroupFP m (Gam P F Ω hN.inv C Q' : Subgroup (Amb ι R))) :
    GroupFP n (Gam P F Ω hN.inv C Q : Subgroup (Amb ι R)) := by
  classical
  have hc : c ∈ Ω := hC c hcC
  refine GroupFP.of_good_lists (Good := GoodCol P Ω C Q c) (actVec _) goodCol_sublist
    (goodCol_cone hN hC hQ hc) (fun g l hl => goodCol_map hcC g.2 l hl) n fun i hi => ?_
  obtain ⟨L, hL, hLd⟩ := exists_desc hN hC hQ hc i
  -- a standard list is good: it is the image of a good list
  have hmove : ∀ L' : List ι, L'.length = i → Desc Ω C Q c L' →
      ∃ g : (Gam P F Ω hN.inv C Q : Subgroup (Amb ι R)),
        (stdList c L).map (actVec _ g) = (stdList c L' : List (ι →₀ R)) := by
    intro L' hL' hLd'
    obtain ⟨b, hb, h2, h3⟩ := exists_perm hN hC hQ L L' (hL.trans hL'.symm) hLd hLd'
    refine ⟨⟨perm b, perm_mem_big hb, fun q hq => by rw [perm_e, h2 q (Or.inr hq)],
      fun x hx => by rw [perm_e', h2 x (Or.inl hx)]⟩, ?_⟩
    rw [stdList, stdList, List.map_append, List.map_map, ← h3, List.map_map]
    congr 1
    · refine List.map_congr_left fun j _ => ?_
      change (perm b : Amb ι R).1 (e c + e j) = e c + e (b j)
      rw [map_add, perm_e, perm_e, h2 c (Or.inl hcC)]
    · change [(perm b : Amb ι R).1 (e c)] = [e c]
      rw [perm_e, h2 c (Or.inl hcC)]
  have hgood : GoodCol P Ω C Q c (stdList c L : List (ι →₀ R)) := by
    -- take cones, starting from the empty list
    have hex : ∀ j : ℕ, ∃ l : List (ι →₀ R), l.length = j ∧ GoodCol P Ω C Q c l := by
      intro j
      induction j with
      | zero => exact ⟨[], rfl, trivial⟩
      | succ j ih =>
        obtain ⟨l, h2, h3⟩ := ih
        obtain ⟨v, hv⟩ := goodCol_cone (P := P) hN hC hQ hc {l} (fun l' hl' => by
          rw [Finset.mem_singleton.1 hl']
          exact h3)
        exact ⟨v :: l, by rw [List.length_cons, h2], hv l (Finset.mem_singleton_self l)⟩
    obtain ⟨l, hl, hl'⟩ := hex (i + 1)
    obtain ⟨L', h2, h3, g, hg, h4⟩ := exists_std (F := F) (hΩ := hN.inv) hc hcC hcQ l
      (by rintro rfl; simp at hl) hl'
    obtain ⟨k, hk⟩ := hmove L' (by omega) h2
    have h5 := goodCol_map hcC (Subgroup.inv_mem _ (Subgroup.mul_mem _ hg k.2)) l hl'
    have h6 : l.map ((g * (k : Amb ι R))⁻¹).1 = stdList c L := by
      rw [← h4, ← hk, List.map_map, List.map_map]
      conv_rhs => rw [← List.map_id (stdList c L)]
      exact List.map_congr_left fun v _ => inv_fst (g * (k : Amb ι R)) v
    rwa [h6] at h5
  refine ⟨stdList c L, hgood, by simp [stdList, hL], fun l hl hlen => ?_, ?_⟩
  · obtain ⟨L', h2, h3, g, hg, h4⟩ := exists_std (F := F) (hΩ := hN.inv) hc hcC hcQ l
      (by rintro rfl; simp at hlen) hl
    obtain ⟨k, hk⟩ := hmove L' (by omega) h2
    refine ⟨⟨g, hg⟩ * k, ?_⟩
    rw [← h4, ← hk, List.map_map, map_mul]
    rfl
  · rw [fixList_std]
    refine GroupFP.of_mulEquiv (Subgroup.subgroupOfEquivOfLe (gam_anti (Finset.Subset.refl C)
      (Finset.subset_union_left.trans (Finset.subset_insert _ _)))) ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h2 : L = [] := List.length_eq_zero_iff.1 hL
      rw [h2, List.toFinset_nil, Finset.union_empty, Nat.sub_zero]
      exact h0
    · refine h1 _ (by omega) _ fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hc
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hQ x hx
      · exact (hLd.1 x (List.mem_toFinset.1 hx)).1

end Step

end BieriCentre

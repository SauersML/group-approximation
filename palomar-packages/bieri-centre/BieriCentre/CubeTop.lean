/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.CubeChains
public import BieriCentre.Links
public import BieriCentre.Sorted

/-!
# Cubes with a bounded number of breakpoints

The top of a cell `(y, L)` is the point that arises from `y` by splitting at all members of `L`. The
first part `D1` of the boundary keeps the top. The cells with a given top `(h, D)` correspond to the
cliques of the connectivity lemma: `(y, L)` goes to the list of all `u • std m`, `m` in `L`, where
`u` is any member of the coset of `y`. "Far" means: not neighbours in the set of breakpoints of `h`.

* `fill`: cycles of `D1` are boundaries of `D1`, if the tops have enough breakpoints.
* `exact_le`: so the cells whose tops have at most `r` breakpoints form a complex that is exact in
  degree `q`, if `4 q + 4 + |S| ≤ r`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp Cliques

/-! ## Not neighbours -/

section Far

variable {ι : Type} [LinearOrder ι]

/-- Two different points that are not neighbours in `E`. -/
def farIn (E : Finset ι) (k l : ι) : Prop :=
  k ≠ l ∧ (k ∈ E → l ∈ E → ∃ x ∈ E, (k < x ∧ x < l) ∨ (l < x ∧ x < k))

lemma isFar_farIn (E : Finset ι) : IsFar (farIn E) where
  symm := fun k l h => ⟨h.1.symm, fun hl hk => by
    obtain ⟨x, hx, h1⟩ := h.2 hk hl
    exact ⟨x, hx, h1.symm⟩⟩
  irrefl := fun k h => h.1 rfl
  up := by
    classical
    intro k
    by_cases hne : (E.filter fun x => k < x).Nonempty
    · refine ⟨(E.filter fun x => k < x).min' hne, fun l hkl hfar => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((E.filter fun x => k < x).min'_mem hne)
      have hl : l ∈ E := by
        by_contra h3
        exact hfar ⟨ne_of_lt hkl, fun _ h5 => absurd h5 h3⟩
      have h4 := (E.filter fun x => k < x).min'_le l (Finset.mem_filter.2 ⟨hl, hkl⟩)
      rcases lt_or_eq_of_le h4 with h5 | h5
      · exact (hfar ⟨ne_of_lt hkl, fun _ _ => ⟨_, h1, Or.inl ⟨h2, h5⟩⟩⟩).elim
      · exact h5.symm
    · exact ⟨k, fun l hkl hfar => (hfar ⟨ne_of_lt hkl, fun _ h5 =>
        absurd ⟨l, Finset.mem_filter.2 ⟨h5, hkl⟩⟩ hne⟩).elim⟩
  down := by
    classical
    intro k
    by_cases hne : (E.filter fun x => x < k).Nonempty
    · refine ⟨(E.filter fun x => x < k).max' hne, fun l hkl hfar => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((E.filter fun x => x < k).max'_mem hne)
      have hl : l ∈ E := by
        by_contra h3
        exact hfar ⟨ne_of_gt hkl, fun _ h5 => absurd h5 h3⟩
      have h4 := (E.filter fun x => x < k).le_max' l (Finset.mem_filter.2 ⟨hl, hkl⟩)
      rcases lt_or_eq_of_le h4 with h5 | h5
      · exact (hfar ⟨ne_of_gt hkl, fun _ _ => ⟨_, h1, Or.inr ⟨h5, h2⟩⟩⟩).elim
      · exact h5
    · exact ⟨k, fun l hkl hfar => (hfar ⟨ne_of_gt hkl, fun _ h5 =>
        absurd ⟨l, Finset.mem_filter.2 ⟨h5, hkl⟩⟩ hne⟩).elim⟩

lemma pairwise_of_lt {Q : ι → ι → Prop} : ∀ {L : List ι},
    L.Pairwise (fun m k => m < k ∧ Q m k) → ∀ m ∈ L, ∀ k ∈ L, m < k → Q m k
  | [], _, m, hm, _, _, _ => absurd hm List.not_mem_nil
  | a :: L, h, m, hm, k, hk, hmk => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hm with h3 | h3
    · rcases List.mem_cons.1 hk with h4 | h4
      · rw [h3, h4] at hmk
        exact absurd hmk (lt_irrefl _)
      · rw [h3]
        exact (h1 k h4).2
    · rcases List.mem_cons.1 hk with h4 | h4
      · rw [h4] at hmk
        exact absurd (h1 m h3).1 (lt_asymm hmk)
      · exact pairwise_of_lt h2 m h3 k h4 hmk

/-- Between two members of a list without neighbours lies a point of `E` outside the list. -/
lemma exists_between {E : Finset ι} {L : List ι} (hLE : ∀ m ∈ L, m ∈ E)
    (hL : ∀ m ∈ L, ∀ k ∈ L, m < k → farIn E m k) {m k : ι} (hm : m ∈ L) (hk : k ∈ L)
    (hmk : m < k) : ∃ x ∈ E, x ∉ L ∧ m < x ∧ x < k := by
  classical
  have h1 : ∀ k ∈ L, m < k → ∃ x ∈ E, m < x ∧ x < k := by
    intro k hk hmk
    obtain ⟨x, hx, h2 | h2⟩ := (hL m hm k hk hmk).2 (hLE m hm) (hLE k hk)
    · exact ⟨x, hx, h2⟩
    · exact absurd (h2.1.trans h2.2) (lt_asymm hmk)
  obtain ⟨x, hx, h2, h3⟩ := h1 k hk hmk
  have hne : (E.filter fun x => m < x).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, h2⟩⟩
  obtain ⟨h4, h5⟩ := Finset.mem_filter.1 ((E.filter fun x => m < x).min'_mem hne)
  refine ⟨(E.filter fun x => m < x).min' hne, h4, fun h6 => ?_, h5,
    lt_of_le_of_lt (Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, h2⟩)) h3⟩
  obtain ⟨x', hx', h7, h8⟩ := h1 _ h6 h5
  exact absurd (Finset.min'_le _ x' (Finset.mem_filter.2 ⟨hx', h7⟩)) (not_le.2 h8)

end Far

/-! ## Common matrices for cliques -/

section Common

variable {ι R : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}

omit [LinearOrder ι] in
lemma act_mul (g h : Amb ι R) (v : Vtx ι R) : act (g * h) v = act g (act h v) := rfl

lemma act_std_fix {T : Finset ι} {g : Amb ι R} (h : g ∈ Tri P T) {m : ι} (hm : m ∉ T) :
    act g (std m : Vtx ι R) = std m := by
  have h1 := h.2 m hm
  change (⟨m, g.1 (e m), g.2 (e m)⟩ : Vtx ι R) = ⟨m, e m, e m⟩
  rw [h1.1, h1.2]

lemma act_std_eq {T : Finset ι} {u v : Amb ι R} (h : u⁻¹ * v ∈ Tri P T) {m : ι} (hm : m ∉ T) :
    act u (std m : Vtx ι R) = act v (std m) := by
  calc act u (std m : Vtx ι R) = act u (act (u⁻¹ * v) (std m)) := by rw [act_std_fix h hm]
    _ = act (u * (u⁻¹ * v)) (std m) := rfl
    _ = act v (std m) := by rw [mul_inv_cancel_left]

/-- The vertices of a clique are the images of the standard vertices under one matrix. -/
lemma exists_common_matrix {far : ι → ι → Prop} (hi : ∀ k, ¬ far k k) (l : List (Vtx ι R)) :
    ∀ (T D : Finset ι) (g₀ : Amb ι R), g₀ ∈ Pres ι R → (∀ v ∈ l, act g₀ v ∈ verts P T D) →
      l.Pairwise (adj far) →
        ∃ g ∈ (Tri P T : Subgroup (Amb ι R)), ∀ v ∈ l, act g (std v.k) = act g₀ v := by
  classical
  induction l with
  | nil => exact fun T _ _ _ _ _ => ⟨1, Subgroup.one_mem _, fun v hv => absurd hv List.not_mem_nil⟩
  | cons v l ih =>
    intro T D g₀ hg₀ h1 h2
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h2
    have hv := h1 v List.mem_cons_self
    obtain ⟨g₁, hg₁, h5⟩ := exists_act hv
    replace h5 : act g₁ (std v.k) = act g₀ v := h5
    have h5' : act g₁⁻¹ (act g₀ v) = std v.k := by
      rw [← h5]
      exact act_inv g₁ _
    have hvT : v.k ∈ T := hv.1
    have hD' : ∀ l, l ∈ D.filter (fun l => far v.k l) ↔ l ∈ D ∧ far v.k l :=
      fun l => Finset.mem_filter
    have hg₁' : g₁⁻¹ ∈ Pres ι R := Subgroup.inv_mem _ hg₁.1.1
    obtain ⟨g₂, hg₂, h6⟩ := ih (T.erase v.k) (D.filter fun l => far v.k l) (g₁⁻¹ * g₀)
      (Subgroup.mul_mem _ hg₁' hg₀) (fun w hw => by
        rw [act_mul]
        refine (mem_link_iff hi hvT hD' _).2
          ⟨act_mem (Subgroup.inv_mem _ hg₁) (h1 w (List.mem_cons_of_mem _ hw)), ?_⟩
        have h7 := act_adj hg₁' (act_adj hg₀ (h3 w hw))
        rw [h5'] at h7
        exact h7) h4
    refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ (tri_mono (Finset.erase_subset _ _) hg₂),
      fun w hw => ?_⟩
    rw [act_mul]
    rcases List.mem_cons.1 hw with h7 | h7
    · rw [h7, act_std_fix hg₂ (Finset.notMem_erase _ _), h5]
    · rw [h6 w h7, act_mul, inv_act]

lemma eq_of_map_eq {α β : Type} {f g : α → β} : ∀ {L : List α}, L.map f = L.map g →
    ∀ m ∈ L, f m = g m
  | [], _, m, hm => absurd hm List.not_mem_nil
  | a :: L, h, m, hm => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rcases List.mem_cons.1 hm with h3 | h3
    · rw [h3]
      exact h1
    · exact eq_of_map_eq h2 m h3

end Common

section Top

variable {ι R H : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {K : Marks F Ω H} {S : Finset ι}

/-! ## Good points and tops -/

lemma GoodPt.nonempty {y : Pt ι R H} (hy : GoodPt P K S y) : y.2.Nonempty := by
  obtain ⟨_, _, _, u, _, h⟩ := hy
  exact ⟨u, by rw [h]; exact self_mem_co u _⟩

lemma GoodPt.eq_co {y : Pt ι R H} (hy : GoodPt P K S y) {u : Amb ι R} (hu : u ∈ y.2) :
    y.2 = co P u (Tt K S y.1) := by
  obtain ⟨_, _, _, w, _, h⟩ := hy
  have h1 : u ∈ co P w (Tt K S y.1) := by rw [← h]; exact hu
  rw [h]
  exact co_eq h1

lemma GoodPt.inv_mul {y : Pt ι R H} (hy : GoodPt P K S y) {u v : Amb ι R} (hu : u ∈ y.2)
    (hv : v ∈ y.2) : u⁻¹ * v ∈ (Tri P (Tt K S y.1) : Subgroup (Amb ι R)) := by
  have h1 : v ∈ co P u (Tt K S y.1) := by rw [← hy.eq_co hu]; exact hv
  exact h1

lemma Tt_mem {h : H} {x : ι} (hx : x ∈ Tt K S h) : x ∈ Ω ∧ x ∉ S :=
  ⟨K.B_mem h x (Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx).2⟩

lemma GoodPt.mem_tri {y : Pt ι R H} (hy : GoodPt P K S y) {u : Amb ι R} (hu : u ∈ y.2) :
    ∃ T₀ : Finset ι, (∀ x ∈ T₀, x ∈ Ω ∧ x ∉ S) ∧ u ∈ (Tri P T₀ : Subgroup (Amb ι R)) := by
  classical
  obtain ⟨_, T₀, h1, w, hw, h⟩ := hy
  have h2 : w⁻¹ * u ∈ (Tri P (Tt K S y.1) : Subgroup (Amb ι R)) := by
    have h3 : u ∈ co P w (Tt K S y.1) := by rw [← h]; exact hu
    exact h3
  refine ⟨T₀ ∪ Tt K S y.1, fun x hx => (Finset.mem_union.1 hx).elim (h1 x) Tt_mem, ?_⟩
  rw [← mul_inv_cancel_left w u]
  exact Subgroup.mul_mem _ (tri_mono Finset.subset_union_left hw)
    (tri_mono Finset.subset_union_right h2)

lemma GoodPt.pres {y : Pt ι R H} (hy : GoodPt P K S y) {u : Amb ι R} (hu : u ∈ y.2) :
    u ∈ Pres ι R := by
  obtain ⟨_, _, h⟩ := hy.mem_tri hu
  exact h.1.1

variable (P K S) in
/-- The top of a cell. -/
def top (c : Cell ι R H) : Pt ι R H :=
  (K.splits c.2 c.1.1, grow P c.1.2 (Tt K S (K.splits c.2 c.1.1)))

variable (K) in
/-- The number of breakpoints of the top. -/
def tc (c : Cell ι R H) : ℕ := lev K c + c.2.length

lemma card_top {c : Cell ι R H} (hc : GoodCell P K S c) : (K.B (top P K S c).1).card = tc K c :=
  Marks.card_splits c.2 c.1.1 hc.2.1

lemma subset_top {c : Cell ι R H} (hc : GoodCell P K S c) : K.B c.1.1 ⊆ K.B (top P K S c).1 :=
  K.B_subset (le_splits _ _ hc.2.1)

lemma mem_grow {D : Set (Amb ι R)} {u : Amb ι R} (hu : u ∈ D) (T : Finset ι) : u ∈ grow P D T :=
  ⟨u, hu, by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩

lemma top_good {c : Cell ι R H} (hc : GoodCell P K S c) : GoodPt P K S (top P K S c) := by
  have h5 := subset_top hc
  obtain ⟨⟨h1, T₀, h2, u, h3, h4⟩, _⟩ := hc
  refine ⟨h1.trans h5, T₀, h2, u, h3, ?_⟩
  change grow P c.1.2 _ = _
  rw [h4]
  exact grow_co u (Tt_mono h5)

lemma top_d1 {c : Cell ι R H} (hc : GoodCell P K S c) {m : ι} (hm : m ∈ c.2) :
    top P K S (sh P K S m c.1, c.2.erase m) = top P K S c := by
  obtain ⟨y, L⟩ := c
  replace hm : m ∈ L := hm
  have h1 : K.splits (L.erase m) (K.s m y.1) = K.splits L y.1 :=
    Marks.splits_erase L y.1 m hc.2.1 hm
  have hmM : m ∈ K.M y.1 := hc.2.1.1 m hm
  have h2 : K.B y.1 ⊆ K.B (K.s m y.1) := K.B_subset (K.le_s hmM)
  have h3 : K.B (K.s m y.1) ⊆ K.B (K.splits L y.1) := by
    rw [← h1]
    exact K.B_subset (le_splits _ _ (hc.d1 hm).2.1)
  refine Prod.ext h1 ?_
  change grow P (grow P y.2 (Tt K S (K.s m y.1))) (Tt K S (K.splits (L.erase m) (K.s m y.1))) =
    grow P y.2 (Tt K S (K.splits L y.1))
  rw [h1]
  exact hc.1.grow_grow h2 h3

lemma tc_d1 {c : Cell ι R H} (hc : GoodCell P K S c) {m : ι} (hm : m ∈ c.2) :
    tc K (sh P K S m c.1, c.2.erase m) = tc K c := by
  have h1 := List.length_erase_of_mem hm
  have h2 := List.length_pos_of_mem hm
  have h3 : (K.B (K.s m c.1.1)).card = (K.B c.1.1).card + 1 := K.card_s (hc.2.1.1 m hm)
  change (K.B (K.s m c.1.1)).card + (c.2.erase m).length = (K.B c.1.1).card + c.2.length
  omega

lemma tc_d2 {c : Cell ι R H} {m : ι} (hm : m ∈ c.2) :
    tc K (c.1, c.2.erase m) + 1 = tc K c := by
  have h1 := List.length_erase_of_mem hm
  have h2 := List.length_pos_of_mem hm
  change (K.B c.1.1).card + (c.2.erase m).length + 1 = (K.B c.1.1).card + c.2.length
  omega

/-! ## From cells to lists of vertices -/

/-- The images of the standard vertices. -/
noncomputable def vl (u : Amb ι R) (L : List ι) : List (Vtx ι R) := L.map fun m => act u (std m)

omit [LinearOrder ι] in
lemma vl_k (u : Amb ι R) (L : List ι) : (vl u L).map Vtx.k = L := by
  have h : (Vtx.k ∘ fun m : ι => act u (std m : Vtx ι R)) = id := rfl
  rw [vl, List.map_map, h, List.map_id]

open Classical in
/-- A member of a nonempty set. -/
noncomputable def rep (D : Set (Amb ι R)) : Amb ι R := if h : D.Nonempty then h.some else 1

omit [LinearOrder ι] in
lemma rep_mem {D : Set (Amb ι R)} (h : D.Nonempty) : rep D ∈ D := by
  rw [rep, dite_eq_left h]
  exact h.some_mem

/-- The list of vertices of a cell. -/
noncomputable def Phi (c : Cell ι R H) : List (Vtx ι R) := vl (rep c.1.2) c.2

lemma Phi_eq {c : Cell ι R H} (hc : GoodCell P K S c) {u : Amb ι R} (hu : u ∈ c.1.2) :
    Phi c = vl u c.2 :=
  List.map_congr_left fun m hm => act_std_eq (hc.1.inv_mul (rep_mem ⟨u, hu⟩) hu) fun h =>
    K.notMem _ m (hc.2.1.1 m hm) (Finset.mem_sdiff.1 h).1

/-- The map of chains for a fixed matrix. -/
noncomputable def Mu (u : Amb ι R) : Ch ι R H →ₗ[ℤ] (List (Vtx ι R) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun c => vl u c.2

omit [LinearOrder ι] in
lemma Mu_single (u : Amb ι R) (c : Cell ι R H) (n : ℤ) :
    Mu u (single c n) = single (vl u c.2) n := by
  rw [Mu, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [LinearOrder ι] in
lemma Mu_pc (u : Amb ι R) (m : ι) (z : Ch ι R H) :
    Mu u (pc m z) = ListComplex.push (act u (std m)) (Mu u z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c n =>
    rw [pc_single, Mu_single, Mu_single, ListComplex.push_single]
    rfl

lemma Mu_d1 (u : Amb ι R) (y : Pt ι R H) (L : List ι) :
    Mu u (d1 P K S y L) = ListComplex.bdList (vl u L) := by
  induction L with
  | nil =>
    change Mu u (0 : Ch ι R H) = 0
    exact map_zero _
  | cons m L ih =>
    change Mu u (single (sh P K S m y, L) 1 - pc m (d1 P K S y L)) =
      single (vl u L) 1 - ListComplex.push (act u (std m)) (ListComplex.bdList (vl u L))
    have h1 : Mu u (single (sh P K S m y, L) 1 : Ch ι R H) = single (vl u L) 1 :=
      Mu_single u _ 1
    rw [map_sub, h1, Mu_pc, ih]

/-- The map of chains. -/
noncomputable def PhiC : Ch ι R H →ₗ[ℤ] (List (Vtx ι R) →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ Phi

omit [LinearOrder ι] in
lemma PhiC_apply (z : Ch ι R H) : PhiC z = Finsupp.mapDomain Phi z := rfl

/-- The first part of the boundary becomes the boundary of cliques. -/
lemma PhiC_D1 {z : Ch ι R H} (hz : All (GoodCell P K S) z) :
    PhiC (D1 P K S z) = ListComplex.bd (PhiC z) := by
  have h := hz.congr (f := (PhiC : Ch ι R H →ₗ[ℤ] (List (Vtx ι R) →₀ ℤ)).comp (D1 P K S))
      (g := ListComplex.bd.comp (PhiC : Ch ι R H →ₗ[ℤ] (List (Vtx ι R) →₀ ℤ))) fun c hc => by
    obtain ⟨u, hu⟩ := hc.1.nonempty
    have h1 : PhiC (single c (1 : ℤ)) = single (vl u c.2) 1 := by
      rw [PhiC_apply, Finsupp.mapDomain_single, Phi_eq hc hu]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, D1_single, one_smul, h1,
      ListComplex.bd_single, one_smul, ← Mu_d1 (P := P) (K := K) (S := S) u c.1 c.2]
    have h2 := d1_all (P := P) (K := K) (S := S) c.1 c.2 hc.2.1.2
      (fun c' => GoodCell P K S c' ∧ u ∈ c'.1.2) fun m hm => ⟨hc.d1 hm, mem_grow hu _⟩
    change Finsupp.mapDomain Phi _ = Finsupp.mapDomain (fun c' : Cell ι R H => vl u c'.2) _
    exact Finsupp.mapDomain_congr rfl fun c' hc' => Phi_eq (h2 c' hc').1 (h2 c' hc').2
  exact h

/-- The vertices that belong to a top. -/
def topVerts (P : Subgroup Rˣ) (T : Finset ι) (u₀ : Amb ι R) : Set (Vtx ι R) :=
  {v | act u₀⁻¹ v ∈ verts P T T}

lemma mem_topVerts {T : Finset ι} {u₀ : Amb ι R} {v : Vtx ι R} :
    v ∈ topVerts P T u₀ ↔ act u₀⁻¹ v ∈ verts P T T := Iff.rfl

lemma acyc_top {E T : Finset ι} {u₀ : Amb ι R} (hu₀ : u₀ ∈ Pres ι R) {q : ℕ}
    (hT : 4 * q + 1 ≤ T.card) : AcycAt (adj (farIn E)) (topVerts P T u₀) q := by
  refine (acyc_verts (P := P) (R := R) (isFar_farIn E) q T T (Finset.Subset.refl T) hT).image
    (act u₀) (act u₀⁻¹) (inv_act u₀) (fun v hv => ?_) (fun _ hv => mem_topVerts.1 hv)
    (fun _ _ h => act_adj hu₀ h) (fun _ _ h => act_adj (Subgroup.inv_mem _ hu₀) h)
  rw [mem_topVerts, act_inv]
  exact hv

/-- A cell gives a sorted clique. -/
lemma Phi_sorted {c : Cell ι R H} (hc : GoodCell P K S c) {u₀ : Amb ι R}
    (hu₀ : u₀ ∈ (top P K S c).2) :
    SortedClique (adj (farIn (K.B (top P K S c).1))) Vtx.k
      (topVerts P (Tt K S (top P K S c).1) u₀) (Phi c) := by
  obtain ⟨u, hu⟩ := hc.1.nonempty
  have h1 : u₀⁻¹ * u ∈ (Tri P (Tt K S (top P K S c).1) : Subgroup (Amb ι R)) :=
    (top_good hc).inv_mul hu₀ (mem_grow hu _)
  have hmT : ∀ m ∈ c.2, m ∈ Tt K S (top P K S c).1 := fun m hm => Finset.mem_sdiff.2
    ⟨(Marks.B_splits c.2 c.1.1 hc.2.1 m).2 (Or.inr hm), fun h =>
      K.notMem _ m (hc.2.1.1 m hm) (hc.1.1 h)⟩
  rw [Phi_eq hc hu]
  refine ⟨fun v hv => ?_, List.pairwise_map.2 (hc.2.2.imp_of_mem fun {m k} hm hk hmk => ?_),
    List.pairwise_map.2 hc.2.2⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
    have h2 := act_mem h1 (std_mem (hmT m hm) (hmT m hm))
    rw [act_mul] at h2
    exact mem_topVerts.2 h2
  · refine act_adj (hc.1.pres hu) ⟨⟨ne_of_lt hmk, fun _ _ => ?_⟩, ?_, ?_⟩
    · obtain ⟨x, hx, h2⟩ := Marks.separated hc.2.1 hm hk hmk
      exact ⟨x, hx, Or.inl h2⟩
    · exact (pair_e_left m _).trans (e_ne (ne_of_gt hmk))
    · exact (pair_e_left k _).trans (e_ne (ne_of_lt hmk))

/-- Every sorted clique comes from a cell. -/
lemma exists_cell {x : Pt ι R H} (hx : GoodPt P K S x) {u₀ : Amb ι R} (hu₀ : u₀ ∈ x.2)
    {l : List (Vtx ι R)}
    (hl : SortedClique (adj (farIn (K.B x.1))) Vtx.k (topVerts P (Tt K S x.1) u₀) l) :
    ∃ c : Cell ι R H, GoodCell P K S c ∧ top P K S c = x ∧ Phi c = l := by
  classical
  obtain ⟨h1, h2, h3⟩ := hl
  obtain ⟨g, hg, h4⟩ := exists_common_matrix (P := P) (isFar_farIn (K.B x.1)).irrefl l (Tt K S x.1)
    (Tt K S x.1) u₀⁻¹ (Subgroup.inv_mem _ (hx.pres hu₀)) (fun v hv => mem_topVerts.1 (h1 v hv)) h2
  -- the list of types
  obtain ⟨L, hL⟩ : ∃ L, l.map Vtx.k = L := ⟨_, rfl⟩
  have hLT : ∀ m ∈ L, m ∈ Tt K S x.1 := by
    intro m hm
    rw [← hL] at hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
    exact (mem_topVerts.1 (h1 v hv)).1
  have hLB : ∀ m ∈ L, m ∈ K.B x.1 := fun m hm => (Finset.mem_sdiff.1 (hLT m hm)).1
  have hLs : L.Pairwise (· < ·) := by
    rw [← hL]
    exact List.pairwise_map.2 h3
  have hLn : L.Nodup := hLs.imp fun h => ne_of_lt h
  have hLf : ∀ m ∈ L, ∀ k ∈ L, m < k → farIn (K.B x.1) m k := by
    refine pairwise_of_lt ?_
    rw [← hL]
    have h5 : l.Pairwise fun v w => v.k < w.k ∧ farIn (K.B x.1) v.k w.k :=
      h3.and (h2.imp fun h => h.1)
    exact List.pairwise_map.2 h5
  obtain ⟨h, hM, hs⟩ := Marks.unmerge (K := K) L hLn x.1 hLB fun m hm k hk hmk =>
    exists_between hLB hLf hm hk hmk
  have hB : ∀ y, y ∈ K.B x.1 ↔ y ∈ K.B h ∨ y ∈ L := by
    rw [← hs]
    exact Marks.B_splits L h hM
  have hBh : K.B h ⊆ K.B x.1 := fun y hy => (hB y).2 (Or.inl hy)
  obtain ⟨T₁, hT₁, hu₁⟩ := hx.mem_tri hu₀
  have hc : GoodCell P K S (((h, co P (u₀ * g) (Tt K S h)), L) : Cell ι R H) := by
    refine ⟨⟨fun y hy => ?_, T₁ ∪ Tt K S x.1, fun y hy => ?_, u₀ * g, ?_, rfl⟩, hM, hLs⟩
    · exact ((hB y).1 (hx.1 hy)).resolve_right fun h => (Tt_mem (hLT y h)).2 hy
    · exact (Finset.mem_union.1 hy).elim (hT₁ y) Tt_mem
    · exact Subgroup.mul_mem _ (tri_mono Finset.subset_union_left hu₁)
        (tri_mono Finset.subset_union_right hg)
  refine ⟨_, hc, Prod.ext hs ?_, ?_⟩
  · change grow P (co P (u₀ * g) (Tt K S h)) (Tt K S (K.splits L h)) = x.2
    rw [hs, grow_co _ (Tt_mono hBh), hx.eq_co hu₀]
    refine (co_eq ?_).symm
    change u₀⁻¹ * (u₀ * g) ∈ Tri P _
    rw [inv_mul_cancel_left]
    exact hg
  · rw [Phi_eq hc (self_mem_co _ _)]
    change vl (u₀ * g) L = l
    rw [← hL, vl, List.map_map]
    have h6 : ∀ v ∈ l, ((fun m => act (u₀ * g) (std m)) ∘ Vtx.k) v = id v := by
      intro v hv
      change act (u₀ * g) (std v.k) = v
      rw [act_mul, h4 v hv, inv_act]
    exact (List.map_congr_left h6).trans (List.map_id l)

/-- A cell is determined by its top and its vertices. -/
lemma Phi_inj {c c' : Cell ι R H} (hc : GoodCell P K S c) (hc' : GoodCell P K S c')
    (ht : top P K S c = top P K S c') (hP : Phi c = Phi c') : c = c' := by
  obtain ⟨⟨h, D⟩, L⟩ := c
  obtain ⟨⟨h', D'⟩, L'⟩ := c'
  have hL : L = L' := by
    have h1 := congrArg (List.map Vtx.k) hP
    change (vl _ L).map Vtx.k = (vl _ L').map Vtx.k at h1
    rwa [vl_k, vl_k] at h1
  subst hL
  have hh : h = h' := Marks.splits_inj L h h' hc.2.1 hc'.2.1 (congrArg Prod.fst ht)
  subst hh
  obtain ⟨u, hu⟩ := hc.1.nonempty
  obtain ⟨v, hv⟩ := hc'.1.nonempty
  have h1 : vl u L = vl v L := (Phi_eq hc hu).symm.trans (hP.trans (Phi_eq hc' hv))
  have h2 : ∀ m ∈ L, act u (std m : Vtx ι R) = act v (std m) := eq_of_map_eq h1
  have h3 : u⁻¹ * v ∈ (Tri P (Tt K S (K.splits L h)) : Subgroup (Amb ι R)) := by
    refine (top_good hc).inv_mul (mem_grow hu _) ?_
    rw [ht]
    exact mem_grow hv _
  have h4 : u⁻¹ * v ∈ (Tri P (Tt K S h) : Subgroup (Amb ι R)) := by
    refine ⟨h3.1, fun x hx => ?_⟩
    by_cases hx' : x ∈ Tt K S (K.splits L h)
    · obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hx'
      have hxL : x ∈ L := ((Marks.B_splits L h hc.2.1 x).1 h5).resolve_left fun h7 =>
        hx (Finset.mem_sdiff.2 ⟨h7, h6⟩)
      have h8 := h2 x hxL
      have h9 : u.1 (e x) = v.1 (e x) := congrArg Vtx.u h8
      have h10 : u.2 (e x) = v.2 (e x) := congrArg Vtx.f h8
      constructor
      · rw [mul_fst, ← h9, inv_fst]
      · rw [mul_snd, ← h10, inv_snd]
    · exact h3.2 x hx'
  have h5 : D = D' := by
    have h6 : D = co P u (Tt K S h) := hc.1.eq_co hu
    have h7 : D' = co P v (Tt K S h) := hc'.1.eq_co hv
    rw [h6, h7]
    exact co_eq h4
  rw [h5]

/-! ## Cycles of the first part of the boundary -/

/-- Cycles with one top are boundaries. -/
lemma fill_top {x : Pt ι R H} (hx : GoodPt P K S x) {q : ℕ}
    (hq : 4 * q + 1 + S.card ≤ (K.B x.1).card) {A : Ch ι R H}
    (hA : All (fun c => GoodCell P K S c ∧ c.2.length = q ∧ top P K S c = x) A)
    (h0 : D1 P K S A = 0) :
    ∃ w : Ch ι R H, All (fun c => GoodCell P K S c ∧ c.2.length = q + 1 ∧ top P K S c = x) w ∧
      D1 P K S w = A := by
  classical
  obtain ⟨u₀, hu₀⟩ := hx.nonempty
  have hT : 4 * q + 1 ≤ (Tt K S x.1).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hx.1
    change _ ≤ (K.B x.1 \ S).card
    omega
  have hz : SortedChain (adj (farIn (K.B x.1))) Vtx.k (topVerts P (Tt K S x.1) u₀) q
      (PhiC A) := by
    intro l hl
    rw [PhiC_apply] at hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    obtain ⟨h1, h2, h3⟩ := hA c hc
    subst h3
    exact ⟨Phi_sorted h1 hu₀, (List.length_map _).trans h2⟩
  have hA' : All (GoodCell P K S) A := hA.mono fun c hc => hc.1
  obtain ⟨w, hw, hwz⟩ := exists_sorted_bd (r := adj (farIn (K.B x.1))) (ty := Vtx.k)
    (fun _ _ h => ⟨(isFar_farIn _).symm _ _ h.1, h.2.2, h.2.1⟩) (fun _ _ h => h.1.1)
    (acyc_top (hx.pres hu₀) hT) hz (by rw [← PhiC_D1 hA', h0, map_zero])
  -- go back to cells
  have hps : ∀ l : List (Vtx ι R), ∃ c : Cell ι R H, l ∈ w.support →
      GoodCell P K S c ∧ top P K S c = x ∧ Phi c = l := by
    intro l
    by_cases hl : l ∈ w.support
    · obtain ⟨c, h1⟩ := exists_cell hx hu₀ (hw l hl).1
      exact ⟨c, fun _ => h1⟩
    · exact ⟨((x.1, ∅), []), fun h => absurd h hl⟩
  choose ps hps using hps
  have hE : All (fun c => GoodCell P K S c ∧ c.2.length = q + 1 ∧ top P K S c = x)
      (Finsupp.mapDomain ps w) := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨h1, h2, h3⟩ := hps l hl
    refine ⟨h1, ?_, h2⟩
    have h4 := (hw l hl).2
    rw [← h3] at h4
    exact (List.length_map _).symm.trans h4
  have hE' : PhiC (Finsupp.mapDomain ps w) = w := by
    rw [PhiC_apply, ← Finsupp.mapDomain_comp]
    exact (Finsupp.mapDomain_congr rfl (g := id) fun l hl => (hps l hl).2.2).trans
      Finsupp.mapDomain_id
  refine ⟨Finsupp.mapDomain ps w, hE, ?_⟩
  have hinj : Set.InjOn Phi {c : Cell ι R H | GoodCell P K S c ∧ top P K S c = x} :=
    fun c hc c' hc' h => Phi_inj hc.1 hc'.1 (hc.2.trans hc'.2.symm) h
  have h1 : All (fun c => GoodCell P K S c ∧ top P K S c = x)
      (D1 P K S (Finsupp.mapDomain ps w)) :=
    D1_all hE (fun c hc => hc.1.2.1.2) fun c hc m hm =>
      ⟨hc.1.d1 hm, (top_d1 hc.1 hm).trans hc.2.2⟩
  refine Finsupp.mapDomain_injOn _ hinj (fun c hc => h1 c (Finset.mem_coe.1 hc))
    (fun c hc => ⟨(hA c (Finset.mem_coe.1 hc)).1, (hA c (Finset.mem_coe.1 hc)).2.2⟩) ?_
  change PhiC (D1 P K S (Finsupp.mapDomain ps w)) = PhiC A
  rw [PhiC_D1 (hE.mono fun c hc => hc.1), hE', hwz]

/-- **Cycles of the first part of the boundary are boundaries.** -/
lemma fill {q N : ℕ} (hq : 4 * q + 1 + S.card ≤ N) (E : Finset (Pt ι R H)) :
    ∀ A : Ch ι R H, All (fun c => GoodCell P K S c ∧ c.2.length = q ∧ tc K c = N) A →
      (∀ c ∈ A.support, top P K S c ∈ E) → D1 P K S A = 0 →
        ∃ w : Ch ι R H, All (fun c => GoodCell P K S c ∧ c.2.length = q + 1 ∧ tc K c = N) w ∧
          D1 P K S w = A := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro A _ hE _
    refine ⟨0, All.zero, ?_⟩
    rw [map_zero]
    by_contra hne
    obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hne)
    exact absurd (hE c hc) (Finset.notMem_empty _)
  | insert x E _ ih =>
    intro A hA hE h0
    obtain ⟨A₁, A₂, hsum', hA₁, hA₂⟩ := exists_split_chain A fun c => top P K S c = x
    have hsum : A₁ + A₂ = A := hsum'.symm
    have h1 : All (fun c => top P K S c = x) (D1 P K S A₁) :=
      D1_all (Q := fun c => GoodCell P K S c ∧ top P K S c = x)
        (fun c hc => ⟨(hA c (hA₁ c hc).1).1, (hA₁ c hc).2⟩) (fun c hc => hc.1.2.1.2)
        fun c hc m hm => (top_d1 hc.1 hm).trans hc.2
    have h2 : All (fun c => ¬ top P K S c = x) (D1 P K S A₂) :=
      D1_all (Q := fun c => GoodCell P K S c ∧ ¬ top P K S c = x)
        (fun c hc => ⟨(hA c (hA₂ c hc).1).1, (hA₂ c hc).2⟩) (fun c hc => hc.1.2.1.2)
        fun c hc m hm h => hc.2 ((top_d1 hc.1 hm).symm.trans h)
    have h3 : D1 P K S A₁ + D1 P K S A₂ = 0 := by rw [← map_add, hsum, h0]
    have h4 : D1 P K S A₁ = 0 := by
      have h5 : D1 P K S A₁ = 0 - D1 P K S A₂ := by rw [← h3, add_sub_cancel_right]
      have h6 : All (fun c => ¬ top P K S c = x) (D1 P K S A₁) := by
        rw [h5]
        exact All.zero.sub h2
      by_contra hne
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
      exact h6 c hc (h1 c hc)
    have h5 : D1 P K S A₂ = 0 := by rw [h4, zero_add] at h3; exact h3
    obtain ⟨w₂, hw₂, h6⟩ := ih A₂ (fun c hc => hA c (hA₂ c hc).1) (fun c hc =>
      (Finset.mem_insert.1 (hE c (hA₂ c hc).1)).resolve_left (hA₂ c hc).2) h5
    obtain ⟨w₁, hw₁, h7⟩ : ∃ w : Ch ι R H,
        All (fun c => GoodCell P K S c ∧ c.2.length = q + 1 ∧ tc K c = N) w ∧
          D1 P K S w = A₁ := by
      by_cases hne : A₁ = 0
      · exact ⟨0, All.zero, by rw [map_zero, hne]⟩
      · obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
        obtain ⟨h8, h9, h10⟩ := hA c (hA₁ c hc).1
        have h11 : top P K S c = x := (hA₁ c hc).2
        have h12 : (K.B x.1).card = N := by rw [← h11, card_top h8, h10]
        have h13 : GoodPt P K S x := by
          rw [← h11]
          exact top_good h8
        obtain ⟨w, hw, h14⟩ := fill_top h13 (q := q) (by rw [h12]; exact hq) (A := A₁)
          (fun c hc => ⟨(hA c (hA₁ c hc).1).1, (hA c (hA₁ c hc).1).2.1, (hA₁ c hc).2⟩) h4
        exact ⟨w, hw.mono fun c hc => ⟨hc.1, hc.2.1, by rw [← card_top hc.1, hc.2.2, h12]⟩, h14⟩
    exact ⟨w₁ + w₂, hw₁.add hw₂, by rw [map_add, h6, h7, hsum]⟩

/-! ## The cells with bounded tops -/

variable (P K S) in
/-- The good cells of dimension `q` whose tops have at most `r` breakpoints. -/
def Low' (r q : ℕ) (c : Cell ι R H) : Prop :=
  GoodCell P K S c ∧ c.2.length = q ∧ tc K c ≤ r

/-- The tops of a filling can be lowered. -/
lemma lower_tops {r q : ℕ} (hr : 4 * q + 4 + S.card ≤ r) {z : Ch ι R H}
    (hz : All (Low' P K S r q) z) (t : ℕ) :
    ∀ w : Ch ι R H, All (Low' P K S (r + t) (q + 1)) w → dd P K S w = z →
      ∃ w' : Ch ι R H, All (Low' P K S r (q + 1)) w' ∧ dd P K S w' = z := by
  classical
  induction t with
  | zero => exact fun w hw h => ⟨w, hw, h⟩
  | succ t ih =>
    intro w hw hwz
    obtain ⟨A, A', hsum', hAs, hAs'⟩ := exists_split_chain w fun c => tc K c = r + (t + 1)
    have hsum : A + A' = w := hsum'.symm
    have hA : All (fun c => GoodCell P K S c ∧ c.2.length = q + 1 ∧ tc K c = r + (t + 1)) A :=
      fun c hc => ⟨(hw c (hAs c hc).1).1, (hw c (hAs c hc).1).2.1, (hAs c hc).2⟩
    have hA' : All (Low' P K S (r + t) (q + 1)) A' := by
      intro c hc
      obtain ⟨h1, h2, h3⟩ := hw c (hAs' c hc).1
      have h4 : ¬ tc K c = r + (t + 1) := (hAs' c hc).2
      exact ⟨h1, h2, by omega⟩
    have h0 : D1 P K S A = 0 := by
      have h1 : D1 P K S A = z + D2 w - D1 P K S A' := by
        rw [← hwz, dd_apply, sub_add_cancel, ← map_sub, ← hsum, add_sub_cancel_right]
      have h2 : All (fun c => tc K c = r + (t + 1)) (D1 P K S A) :=
        D1_all hA (fun c hc => hc.1.2.1.2) fun c hc m hm => (tc_d1 hc.1 hm).trans hc.2.2
      have h3 : All (fun c => tc K c ≤ r + t) (D1 P K S A) := by
        rw [h1]
        refine ((hz.mono fun c hc => ?_).add (D2_all hw (fun c hc => hc.1.2.1.2)
          fun c hc m hm => ?_)).sub (D1_all hA' (fun c hc => hc.1.2.1.2) fun c hc m hm => ?_)
        · have h4 := hc.2.2
          omega
        · have h4 := hc.2.2
          have h5 := tc_d2 (K := K) hm
          omega
        · rw [tc_d1 hc.1 hm]
          exact hc.2.2
      by_contra hne
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
      have h4 : tc K c = r + (t + 1) := h2 c hc
      have h5 : tc K c ≤ r + t := h3 c hc
      omega
    obtain ⟨v, hv, hvA⟩ := fill (q := q + 1) (N := r + (t + 1)) (by omega)
      (A.support.image (top P K S)) A hA (fun c hc => Finset.mem_image_of_mem _ hc) h0
    have h1 : w - dd P K S v = A' + D2 v := by
      rw [dd_apply, hvA, ← hsum]
      abel
    refine ih (w - dd P K S v) ?_ ?_
    · rw [h1]
      refine hA'.add (D2_all hv (fun c hc => hc.1.2.1.2) fun c hc m hm => ?_)
      have h2 := List.length_erase_of_mem hm
      have h3 := hc.2.1
      have h4 := hc.2.2
      have h5 := tc_d2 (K := K) hm
      refine ⟨hc.1.d2 m, ?_, by omega⟩
      change (c.2.erase m).length = q + 1
      omega
    · rw [map_sub, hwz, dd_dd (hv.mono fun c hc => hc.1), sub_zero]

/-- **The complex of the cells with bounded tops is exact in low degrees.** -/
theorem exact_le {r q : ℕ} (hr : 4 * q + 4 + S.card ≤ r) (z : Ch ι R H)
    (hz : All (Low' P K S r q) z) (hdz : dd P K S z = 0) (h0 : q = 0 → augc z = 0) :
    ∃ w : Ch ι R H, All (Low' P K S r (q + 1)) w ∧ dd P K S w = z := by
  obtain ⟨w, hw, h1⟩ := exact_all q z (hz.mono fun c hc => ⟨hc.1, hc.2.1⟩) hdz h0
  refine lower_tops hr hz (w.support.sup (tc K)) w (fun c hc => ?_) h1
  exact ⟨(hw c hc).1, (hw c hc).2, le_trans (Finset.le_sup (f := tc K) hc) (Nat.le_add_left _ _)⟩

end Top

end BieriCentre

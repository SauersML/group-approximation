/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import BieriCentre.ListComplex
public import BieriCentre.Marks
public import BieriCentre.Pairs

/-!
# The complex of cubes

A point is a pair `(h, D)` of a marked partition `h` and a coset `D = u * Tri P (B h - S)`. A cell
`(y, L)` is a point `y` with a list `L` of midpoints of `h`, in increasing order: a cube with bottom
`y`, whose other corners arise by splitting at members of `L`. The boundary has two parts,
`dd = D1 - D2`: `D1` splits at one member of `L`, `D2` leaves one member out. So `D1` raises the
bottom and keeps the top, and `D2` keeps the bottom and lowers the top.

* `dd_dd`: `dd (dd z) = 0`.
* `exact_all`: in the complex of all good cells every cycle is a boundary. In degree `0` a cycle is
  a chain whose coefficients have the sum `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

section Cosets

variable {ι R : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}

/-- The coset `u * Tri P T`. -/
def co (P : Subgroup Rˣ) (u : Amb ι R) (T : Finset ι) : Set (Amb ι R) := {g | u⁻¹ * g ∈ Tri P T}

/-- The smallest union of cosets of `Tri P T` that contains `D`. -/
def grow (P : Subgroup Rˣ) (D : Set (Amb ι R)) (T : Finset ι) : Set (Amb ι R) :=
  {g | ∃ u ∈ D, u⁻¹ * g ∈ Tri P T}

lemma self_mem_co (u : Amb ι R) (T : Finset ι) : u ∈ co P u T := by
  change u⁻¹ * u ∈ Tri P T
  rw [inv_mul_cancel]
  exact Subgroup.one_mem _

lemma co_eq {u u' : Amb ι R} {T : Finset ι} (h : u' ∈ co P u T) : co P u T = co P u' T := by
  have h' : u⁻¹ * u' ∈ Tri P T := h
  ext g
  constructor
  · intro hg
    change u'⁻¹ * g ∈ Tri P T
    have h1 : u'⁻¹ * g = (u⁻¹ * u')⁻¹ * (u⁻¹ * g) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h') hg
  · intro hg
    change u⁻¹ * g ∈ Tri P T
    have h1 : u⁻¹ * g = u⁻¹ * u' * (u'⁻¹ * g) := by group
    rw [h1]
    exact Subgroup.mul_mem _ h' hg

lemma grow_co (u : Amb ι R) {T T' : Finset ι} (hT : T ⊆ T') :
    grow P (co P u T) T' = co P u T' := by
  ext g
  constructor
  · rintro ⟨u', h1, h2⟩
    change u⁻¹ * g ∈ Tri P T'
    have h3 : u⁻¹ * g = u⁻¹ * u' * (u'⁻¹ * g) := by group
    rw [h3]
    exact Subgroup.mul_mem _ (tri_mono hT h1) h2
  · exact fun hg => ⟨u, self_mem_co u T, hg⟩

end Cosets

section Cells

variable {ι R H : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι}

variable (ι R H) in
/-- A marked partition with a coset. -/
abbrev Pt := H × Set (Amb ι R)

variable (ι R H) in
/-- A point with a list of midpoints. -/
abbrev Cell := Pt ι R H × List ι

variable (K : Marks F Ω H) (S : Finset ι)

/-- The breakpoints outside `S`. -/
def Tt (h : H) : Finset ι := K.B h \ S

variable (P) in
/-- Splitting a point. -/
def sh (m : ι) (y : Pt ι R H) : Pt ι R H := (K.s m y.1, grow P y.2 (Tt K S (K.s m y.1)))

variable (P) in
/-- Good points. -/
def GoodPt (y : Pt ι R H) : Prop :=
  S ⊆ K.B y.1 ∧ ∃ T₀ : Finset ι, (∀ x ∈ T₀, x ∈ Ω ∧ x ∉ S) ∧
    ∃ u ∈ (Tri P T₀ : Subgroup (Amb ι R)), y.2 = co P u (Tt K S y.1)

variable (P) in
/-- Good cells. -/
def GoodCell (c : Cell ι R H) : Prop :=
  GoodPt P K S c.1 ∧ K.Mid c.1.1 c.2 ∧ c.2.Pairwise (· < ·)

variable {K S}

lemma Tt_mono {h h' : H} (hB : K.B h ⊆ K.B h') : Tt K S h ⊆ Tt K S h' :=
  Finset.sdiff_subset_sdiff hB (Finset.Subset.refl S)

lemma GoodPt.sh {y : Pt ι R H} (hy : GoodPt P K S y) {m : ι} (hm : m ∈ K.M y.1) :
    GoodPt P K S (sh P K S m y) := by
  obtain ⟨h1, T₀, h2, u, h3, h4⟩ := hy
  have h5 : K.B y.1 ⊆ K.B (K.s m y.1) := K.B_subset (K.le_s hm)
  refine ⟨h1.trans h5, T₀, h2, u, h3, ?_⟩
  change grow P y.2 _ = _
  rw [h4, grow_co u (Tt_mono h5)]
  rfl

/-- Growing twice is growing once. -/
lemma GoodPt.grow_grow {y : Pt ι R H} (hy : GoodPt P K S y) {h' h'' : H}
    (h1 : K.B y.1 ⊆ K.B h') (h2 : K.B h' ⊆ K.B h'') :
    grow P (grow P y.2 (Tt K S h')) (Tt K S h'') = grow P y.2 (Tt K S h'') := by
  obtain ⟨_, _, _, u, _, h4⟩ := hy
  rw [h4, grow_co u (Tt_mono h1), grow_co u (Tt_mono h2), grow_co u (Tt_mono (h1.trans h2))]

lemma sh_comm {y : Pt ι R H} (hy : GoodPt P K S y) {m k : ι} (hm : m ∈ K.M y.1)
    (hk : k ∈ K.M y.1) (hmk : m ≠ k) :
    sh P K S m (sh P K S k y) = sh P K S k (sh P K S m y) := by
  have h1 := K.B_subset (K.le_s hm)
  have h2 := K.B_subset (K.le_s hk)
  have h3 := K.B_subset (K.le_s (K.M_s _ k hk m hm hmk))
  have h4 := K.B_subset (K.le_s (K.M_s _ m hm k hk (Ne.symm hmk)))
  refine Prod.ext (K.comm _ m hm k hk hmk) ?_
  change grow P (grow P y.2 (Tt K S (K.s k y.1))) (Tt K S (K.s m (K.s k y.1))) =
    grow P (grow P y.2 (Tt K S (K.s m y.1))) (Tt K S (K.s k (K.s m y.1)))
  rw [hy.grow_grow h2 h3, hy.grow_grow h1 h4, K.comm _ m hm k hk hmk]

/-! ## The boundary -/

variable (ι R H) in
/-- Chains of cells. -/
abbrev Ch := Cell ι R H →₀ ℤ

/-- Put `m` in front of the lists. -/
noncomputable def pc (m : ι) : Ch ι R H →ₗ[ℤ] Ch ι R H :=
  Finsupp.lmapDomain ℤ ℤ fun c => (c.1, m :: c.2)

variable (P K S) in
/-- Split all points at `m`. -/
noncomputable def shc (m : ι) : Ch ι R H →ₗ[ℤ] Ch ι R H :=
  Finsupp.lmapDomain ℤ ℤ fun c => (sh P K S m c.1, c.2)

/-- Lists over one point. -/
noncomputable def ib (y : Pt ι R H) : (List ι →₀ ℤ) →ₗ[ℤ] Ch ι R H :=
  Finsupp.lmapDomain ℤ ℤ fun L => (y, L)

omit [LinearOrder ι] in
lemma pc_single (m : ι) (c : Cell ι R H) (n : ℤ) :
    pc m (single c n) = single (c.1, m :: c.2) n := by
  rw [pc, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma shc_single (m : ι) (c : Cell ι R H) (n : ℤ) :
    shc P K S m (single c n) = single (sh P K S m c.1, c.2) n := by
  rw [shc, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [LinearOrder ι] in
lemma ib_single (y : Pt ι R H) (L : List ι) (n : ℤ) : ib y (single L n) = single (y, L) n := by
  rw [ib, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [LinearOrder ι] in
lemma ib_push (y : Pt ι R H) (m : ι) (z : List ι →₀ ℤ) :
    ib y (ListComplex.push m z) = pc m (ib y z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single L n =>
    rw [ListComplex.push_single, ib_single, ib_single]
    exact (pc_single m (y, L) n).symm

lemma shc_pc (m k : ι) (z : Ch ι R H) : shc P K S m (pc k z) = pc k (shc P K S m z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c n =>
    rw [pc_single, shc_single, shc_single]
    exact (pc_single k (sh P K S m c.1, c.2) n).symm

variable (P K S) in
/-- The first part of the boundary of a cell: split at one member of the list. -/
noncomputable def d1 (y : Pt ι R H) : List ι → Ch ι R H
  | [] => 0
  | m :: L => single (sh P K S m y, L) 1 - pc m (d1 y L)

variable (P K S) in
/-- The first part of the boundary. -/
noncomputable def D1 : Ch ι R H →ₗ[ℤ] Ch ι R H :=
  Finsupp.linearCombination ℤ fun c => d1 P K S c.1 c.2

/-- The second part of the boundary: leave out one member of the list. -/
noncomputable def D2 : Ch ι R H →ₗ[ℤ] Ch ι R H :=
  Finsupp.linearCombination ℤ fun c => ib c.1 (ListComplex.bdList c.2)

variable (P K S) in
/-- The boundary. -/
noncomputable def dd : Ch ι R H →ₗ[ℤ] Ch ι R H := D1 P K S - D2

lemma D1_single (c : Cell ι R H) (n : ℤ) : D1 P K S (single c n) = n • d1 P K S c.1 c.2 := by
  simp [D1]

omit [LinearOrder ι] in
lemma D2_single (c : Cell ι R H) (n : ℤ) :
    D2 (single c n) = n • ib c.1 (ListComplex.bdList c.2) := by
  simp [D2]

lemma dd_apply (z : Ch ι R H) : dd P K S z = D1 P K S z - D2 z := rfl

omit [LinearOrder ι] in
lemma smul_one_single (c : Cell ι R H) (n : ℤ) : n • (single c (1 : ℤ)) = single c n := by
  simp

lemma D1_pc (m : ι) (z : Ch ι R H) :
    D1 P K S (pc m z) = shc P K S m z - pc m (D1 P K S z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero, sub_zero]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [pc_single, D1_single, D1_single, shc_single, map_zsmul]
    change n • (single (sh P K S m c.1, c.2) 1 - pc m (d1 P K S c.1 c.2)) = _
    rw [smul_sub, smul_one_single]

omit [LinearOrder ι] in
lemma D2_pc (m : ι) (z : Ch ι R H) : D2 (pc m z) = z - pc m (D2 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero, sub_zero]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    have h : n • (single (c.1, c.2) (1 : ℤ) : Ch ι R H) = single c n := smul_one_single c n
    rw [pc_single, D2_single, D2_single, map_zsmul]
    change n • ib c.1 (single c.2 1 - ListComplex.push m (ListComplex.bdList c.2)) = _
    rw [map_sub, ib_push, ib_single, smul_sub, h]

lemma dd_pc (m : ι) (z : Ch ι R H) :
    dd P K S (pc m z) = shc P K S m z - z - pc m (dd P K S z) := by
  rw [dd_apply, D1_pc, D2_pc, dd_apply, map_sub]
  abel

lemma dd_nil (y : Pt ι R H) (n : ℤ) : dd P K S (single (y, []) n) = 0 := by
  rw [dd_apply, D1_single, D2_single]
  change n • (0 : Ch ι R H) - n • ib y (0 : List ι →₀ ℤ) = 0
  rw [map_zero, sub_self]

/-- The boundary commutes with splitting. -/
lemma dd_shc {y : Pt ι R H} (hy : GoodPt P K S y) {m : ι} (hm : m ∈ K.M y.1) (L : List ι)
    (hL : K.Mid y.1 L) (hmL : m ∉ L) :
    dd P K S (shc P K S m (single (y, L) 1)) = shc P K S m (dd P K S (single (y, L) 1)) := by
  induction L with
  | nil => rw [shc_single, dd_nil, dd_nil, map_zero]
  | cons k L ih =>
    obtain ⟨h1, _, h2, _⟩ := hL.tail
    have h3 : (single (y, k :: L) 1 : Ch ι R H) = pc k (single (y, L) 1) :=
      (pc_single k (y, L) 1).symm
    have h4 := ih h2 fun h => hmL (List.mem_cons_of_mem _ h)
    have hmk : m ≠ k := fun h => hmL (h ▸ List.mem_cons_self)
    have h5 : shc P K S k (shc P K S m (single (y, L) 1 : Ch ι R H)) =
        shc P K S m (shc P K S k (single (y, L) 1)) := by
      rw [shc_single, shc_single, shc_single, shc_single]
      exact congrArg (fun p : Pt ι R H => (single (p, L) 1 : Ch ι R H)) (sh_comm hy hm h1 hmk).symm
    rw [h3, shc_pc, dd_pc, dd_pc, map_sub, map_sub, shc_pc, h4, h5]

lemma dd_dd_single {c : Cell ι R H} (hc : GoodCell P K S c) :
    dd P K S (dd P K S (single c 1)) = 0 := by
  obtain ⟨y, L⟩ := c
  obtain ⟨hy, hL, -⟩ := hc
  replace hy : GoodPt P K S y := hy
  replace hL : K.Mid y.1 L := hL
  induction L with
  | nil => rw [dd_nil, map_zero]
  | cons m L ih =>
    obtain ⟨h1, h2, h3, _⟩ := hL.tail
    have h4 : (single (y, m :: L) 1 : Ch ι R H) = pc m (single (y, L) 1) :=
      (pc_single m (y, L) 1).symm
    rw [h4, dd_pc, map_sub, map_sub, dd_shc hy h1 L h3 h2, dd_pc, ih h3, map_zero]
    abel

/-! ## Supports -/

/-- All cells of a chain have a property. -/
def All (Q : Cell ι R H → Prop) (z : Ch ι R H) : Prop := ∀ c ∈ z.support, Q c

variable {Q Q' : Cell ι R H → Prop}

omit [LinearOrder ι] in
lemma All.mono (h : ∀ c, Q c → Q' c) {z : Ch ι R H} (hz : All Q z) : All Q' z :=
  fun c hc => h c (hz c hc)

omit [LinearOrder ι] in
lemma All.zero : All Q (0 : Ch ι R H) := fun c hc => by simp at hc

omit [LinearOrder ι] in
lemma All.single {c : Cell ι R H} (h : Q c) (n : ℤ) : All Q (Finsupp.single c n) := fun c' hc' => by
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact h

omit [LinearOrder ι] in
lemma All.add {z w : Ch ι R H} (hz : All Q z) (hw : All Q w) : All Q (z + w) := by
  classical
  exact fun c hc => (Finset.mem_union.1 (Finsupp.support_add hc)).elim (hz c) (hw c)

omit [LinearOrder ι] in
lemma All.sub {z w : Ch ι R H} (hz : All Q z) (hw : All Q w) : All Q (z - w) := by
  classical
  exact fun c hc => (Finset.mem_union.1 (Finsupp.support_sub hc)).elim (hz c) (hw c)

omit [LinearOrder ι] in
lemma All.smul {z : Ch ι R H} (hz : All Q z) (n : ℤ) : All Q (n • z) :=
  fun c hc => hz c (Finsupp.support_smul hc)

omit [LinearOrder ι] in
lemma All.sum {α : Type*} {s : Finset α} {f : α → Ch ι R H} (h : ∀ a ∈ s, All Q (f a)) :
    All Q (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact All.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

omit [LinearOrder ι] in
/-- A linear map that is given on cells. -/
lemma All.linear {f : Cell ι R H → Ch ι R H} {z : Ch ι R H} (hz : All Q z)
    (h : ∀ c, Q c → All Q' (f c)) : All Q' (Finsupp.linearCombination ℤ f z) := by
  rw [Finsupp.linearCombination_apply]
  exact All.sum fun c hc => (h c (hz c hc)).smul _

omit [LinearOrder ι] in
/-- Linear maps that agree on the cells of a chain agree on the chain. -/
lemma All.congr {A : Type*} [AddCommGroup A] [Module ℤ A] {f g : Ch ι R H →ₗ[ℤ] A}
    {z : Ch ι R H} (hz : All Q z)
    (h : ∀ c, Q c → f (Finsupp.single c 1) = g (Finsupp.single c 1)) : f z = g z := by
  have h1 : z = ∑ c ∈ z.support, z c • Finsupp.single c (1 : ℤ) := by
    have h2 : ∑ c ∈ z.support, Finsupp.single c (z c) = z := Finsupp.sum_single z
    conv_lhs => rw [← h2]
    exact Finset.sum_congr rfl fun c _ => (smul_one_single c _).symm
  rw [h1, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [map_zsmul, map_zsmul, h c (hz c hc)]

omit [LinearOrder ι] in
/-- A chain is the sum of the part with a property and the part without it. -/
lemma exists_split_chain (z : Ch ι R H) (p : Cell ι R H → Prop) :
    ∃ A A' : Ch ι R H, z = A + A' ∧ (∀ c ∈ A.support, c ∈ z.support ∧ p c) ∧
      ∀ c ∈ A'.support, c ∈ z.support ∧ ¬ p c := by
  classical
  refine ⟨z.filter p, _, (Finsupp.filter_add_filter_not z p).symm, fun c hc => ?_, fun c hc => ?_⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hc
    exact hc
  · rw [Finsupp.support_filter, Finset.mem_filter] at hc
    exact hc

omit [LinearOrder ι] in
lemma All.pc {m : ι} {z : Ch ι R H} (hz : All (fun c => Q (c.1, m :: c.2)) z) :
    All Q (pc m z) := by
  classical
  intro c hc
  rw [BieriCentre.pc, Finsupp.lmapDomain_apply] at hc
  obtain ⟨c', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  exact hz c' h1

lemma d1_all (y : Pt ι R H) (L : List ι) (hL : L.Nodup) :
    ∀ Q : Cell ι R H → Prop, (∀ m ∈ L, Q (sh P K S m y, L.erase m)) → All Q (d1 P K S y L) := by
  induction L with
  | nil => exact fun Q _ => All.zero
  | cons m L ih =>
    intro Q h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hL
    change All Q (single (sh P K S m y, L) 1 - pc m (d1 P K S y L))
    refine All.sub (All.single ?_ 1) (All.pc (ih h2 _ fun k hk => ?_))
    · have h3 := h m List.mem_cons_self
      rwa [List.erase_cons_head] at h3
    · have h3 := h k (List.mem_cons_of_mem _ hk)
      have hmk : m ≠ k := fun h => h1 (h ▸ hk)
      rwa [List.erase_cons_tail (by simpa using hmk)] at h3

lemma d2_all (y : Pt ι R H) (L : List ι) (hL : L.Nodup) :
    ∀ Q : Cell ι R H → Prop, (∀ m ∈ L, Q (y, L.erase m)) →
      All Q (ib y (ListComplex.bdList L)) := by
  induction L with
  | nil =>
    intro Q _
    change All Q (ib y (0 : List ι →₀ ℤ))
    rw [map_zero]
    exact All.zero
  | cons m L ih =>
    intro Q h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hL
    change All Q (ib y (single L 1 - ListComplex.push m (ListComplex.bdList L)))
    rw [map_sub, ib_single, ib_push]
    refine All.sub (All.single ?_ 1) (All.pc (ih h2 _ fun k hk => ?_))
    · have h3 := h m List.mem_cons_self
      rwa [List.erase_cons_head] at h3
    · have h3 := h k (List.mem_cons_of_mem _ hk)
      have hmk : m ≠ k := fun h => h1 (h ▸ hk)
      rwa [List.erase_cons_tail (by simpa using hmk)] at h3

/-- The first part of the boundary, with a property of the cells. -/
lemma D1_all {z : Ch ι R H} (hz : All Q z) (hQ : ∀ c, Q c → c.2.Nodup)
    (h : ∀ c, Q c → ∀ m ∈ c.2, Q' (sh P K S m c.1, c.2.erase m)) : All Q' (D1 P K S z) :=
  hz.linear fun c hc => d1_all c.1 c.2 (hQ c hc) Q' (h c hc)

/-- The second part of the boundary, with a property of the cells. -/
lemma D2_all {z : Ch ι R H} (hz : All Q z) (hQ : ∀ c, Q c → c.2.Nodup)
    (h : ∀ c, Q c → ∀ m ∈ c.2, Q' (c.1, c.2.erase m)) : All Q' (D2 z) :=
  hz.linear fun c hc => d2_all c.1 c.2 (hQ c hc) Q' (h c hc)

lemma GoodCell.d1 {c : Cell ι R H} (hc : GoodCell P K S c) {m : ι} (hm : m ∈ c.2) :
    GoodCell P K S (sh P K S m c.1, c.2.erase m) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hmM := h2.1 m hm
  refine ⟨h1.sh hmM, Marks.Mid.s ⟨fun k hk => h2.1 k (List.mem_of_mem_erase hk), h2.2.erase m⟩
    hmM fun h => ?_, h3.sublist (List.erase_sublist ..)⟩
  exact (List.Nodup.mem_erase_iff h2.2).1 h |>.1 rfl

lemma GoodCell.d2 {c : Cell ι R H} (hc : GoodCell P K S c) (m : ι) :
    GoodCell P K S (c.1, c.2.erase m) :=
  ⟨hc.1, ⟨fun k hk => hc.2.1.1 k (List.mem_of_mem_erase hk), hc.2.1.2.erase m⟩,
    hc.2.2.sublist (List.erase_sublist ..)⟩

/-- **The boundary of a boundary is zero.** -/
lemma dd_dd {z : Ch ι R H} (hz : All (GoodCell P K S) z) : dd P K S (dd P K S z) = 0 := by
  have h := hz.congr (f := (dd P K S).comp (dd P K S)) (g := 0) fun c hc => by
    rw [LinearMap.comp_apply, dd_dd_single hc, LinearMap.zero_apply]
  exact h

/-! ## The whole complex is exact -/

variable (K) in
/-- The number of breakpoints of the bottom. -/
def lev (c : Cell ι R H) : ℕ := (K.B c.1.1).card

/-- The sum of the coefficients. -/
noncomputable def augc : Ch ι R H →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

omit [LinearOrder ι] in
lemma augc_single (c : Cell ι R H) (n : ℤ) : augc (single c n) = n := by
  simp [augc]

lemma augc_dd {z : Ch ι R H} (hz : All (fun c => c.2.length = 1) z) : augc (dd P K S z) = 0 := by
  have h := hz.congr (f := (augc : Ch ι R H →ₗ[ℤ] ℤ).comp (dd P K S)) (g := 0) fun c hc => by
    obtain ⟨y, L⟩ := c
    replace hc : L.length = 1 := hc
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 hc
    have h1 : (single (y, [m]) 1 : Ch ι R H) = pc m (single (y, []) 1) :=
      (pc_single m (y, []) 1).symm
    rw [LinearMap.comp_apply, h1, dd_pc, dd_nil, map_zero, sub_zero, shc_single, map_sub,
      augc_single, augc_single, sub_self, LinearMap.zero_apply]
  exact h

open Classical in
variable (K) in
/-- The contraction towards `h₀` on one cell: put the first possible split in front. -/
noncomputable def e1 (h₀ : H) (c : Cell ι R H) : Ch ι R H :=
  if h : (K.M c.1.1 ∩ K.B h₀).Nonempty then
    (if (K.M c.1.1 ∩ K.B h₀).min' h ∈ c.2 then 0
      else single (c.1, (K.M c.1.1 ∩ K.B h₀).min' h :: c.2) 1)
  else 0

variable (K) in
/-- The contraction towards `h₀`. -/
noncomputable def E1 (h₀ : H) : Ch ι R H →ₗ[ℤ] Ch ι R H := Finsupp.linearCombination ℤ (e1 K h₀)

lemma E1_single (h₀ : H) (c : Cell ι R H) (n : ℤ) : E1 K h₀ (single c n) = n • e1 K h₀ c := by
  rw [E1, Finsupp.linearCombination_single]

/-- The contraction is a homotopy for the second part of the boundary. -/
lemma homotopy {h₀ : H} {c : Cell ι R H} (hc : GoodCell P K S c)
    (hc₀ : ∀ m ∈ c.2, m ∈ K.B h₀) (hne : (K.M c.1.1 ∩ K.B h₀).Nonempty) :
    D2 (E1 K h₀ (single c 1)) + E1 K h₀ (D2 (single c 1)) = single c 1 := by
  classical
  obtain ⟨y, L⟩ := c
  obtain ⟨_, ⟨hM, hn⟩, hs⟩ := hc
  replace hM : ∀ m ∈ L, m ∈ K.M y.1 := hM
  replace hs : L.Pairwise (· < ·) := hs
  replace hn : L.Nodup := hn
  replace hc₀ : ∀ m ∈ L, m ∈ K.B h₀ := hc₀
  replace hne : (K.M y.1 ∩ K.B h₀).Nonempty := hne
  obtain ⟨m, hm⟩ : ∃ m, (K.M y.1 ∩ K.B h₀).min' hne = m := ⟨_, rfl⟩
  have he : ∀ L' : List ι, e1 K h₀ (y, L') = if (K.M y.1 ∩ K.B h₀).min' hne ∈ L' then
      (0 : Ch ι R H) else single (y, (K.M y.1 ∩ K.B h₀).min' hne :: L') 1 := fun _ => dite_eq_left hne
  have hin : ∀ L' : List ι, m ∈ L' → e1 K h₀ (y, L') = (0 : Ch ι R H) := by
    intro L' h
    rw [he, hm, ite_eq_left h]
  have hout : ∀ L' : List ι, m ∉ L' → e1 K h₀ (y, L') = (single (y, m :: L') 1 : Ch ι R H) := by
    intro L' h
    rw [he, hm, ite_eq_right h]
  have hle : ∀ k ∈ L, m ≤ k := fun k hk => by
    rw [← hm]
    exact Finset.min'_le _ _ (Finset.mem_inter.2 ⟨hM k hk, hc₀ k hk⟩)
  -- the contraction on lists over `y`
  have hE : ∀ z : Ch ι R H, All (fun c => c.1 = y ∧ m ∉ c.2) z → E1 K h₀ z = pc m z := by
    intro z hz
    refine hz.congr fun c hc => ?_
    obtain ⟨y', L'⟩ := c
    obtain ⟨h1, h2⟩ := hc
    replace h1 : y' = y := h1
    subst h1
    rw [E1_single, one_smul]
    exact (hout L' h2).trans (pc_single m (y', L') 1).symm
  have hE' : ∀ z : Ch ι R H, All (fun c => c.1 = y ∧ m ∈ c.2) z → E1 K h₀ z = 0 := by
    intro z hz
    have h := hz.congr (f := E1 K h₀) (g := (0 : Ch ι R H →ₗ[ℤ] Ch ι R H)) fun c hc => by
      obtain ⟨y', L'⟩ := c
      obtain ⟨h1, h2⟩ := hc
      replace h1 : y' = y := h1
      subst h1
      rw [E1_single, one_smul, LinearMap.zero_apply]
      exact hin L' h2
    exact h
  by_cases hmL : m ∈ L
  · -- then `m` is the first member
    cases L with
    | nil => exact absurd hmL List.not_mem_nil
    | cons k L =>
      obtain ⟨h1, _⟩ := List.pairwise_cons.1 hs
      obtain ⟨h3, h4⟩ := List.nodup_cons.1 hn
      have hmk : m = k := by
        rcases List.mem_cons.1 hmL with h5 | h5
        · exact h5
        · exact absurd (h1 m h5) (not_lt.2 (hle k List.mem_cons_self))
      subst hmk
      have h5 : (single (y, m :: L) 1 : Ch ι R H) = pc m (single (y, L) 1) :=
        (pc_single m (y, L) 1).symm
      have h6 : All (fun c => c.1 = y ∧ m ∈ c.2) (pc m (D2 (single (y, L) 1 : Ch ι R H))) := by
        refine All.pc ?_
        rw [D2_single, one_smul]
        exact d2_all y L h4 _ fun _ _ => ⟨rfl, List.mem_cons_self⟩
      rw [E1_single, hin _ hmL, smul_zero, map_zero, zero_add]
      conv_lhs => rw [h5]
      rw [D2_pc, map_sub, E1_single, one_smul, hout L h3, hE' _ h6, sub_zero]
  · have h5 : (single (y, m :: L) 1 : Ch ι R H) = pc m (single (y, L) 1) :=
      (pc_single m (y, L) 1).symm
    have h6 : All (fun c => c.1 = y ∧ m ∉ c.2) (D2 (single (y, L) 1 : Ch ι R H)) := by
      rw [D2_single, one_smul]
      exact d2_all y L hn _ fun k _ => ⟨rfl, fun h => hmL (List.mem_of_mem_erase h)⟩
    rw [E1_single, one_smul, hout L hmL, h5, D2_pc, hE _ h6, sub_add_cancel]

variable (P K S) in
/-- The good cells below the point `(h₀, D₀)`. -/
def Below (h₀ : H) (D₀ : Set (Amb ι R)) (q : ℕ) (c : Cell ι R H) : Prop :=
  GoodCell P K S c ∧ c.2.length = q ∧ K.Le c.1.1 h₀ ∧ (∀ m ∈ c.2, m ∈ K.B h₀) ∧
    grow P c.1.2 (Tt K S h₀) = D₀

lemma Below.nodup {h₀ : H} {D₀ : Set (Amb ι R)} {q : ℕ} {c : Cell ι R H}
    (h : Below P K S h₀ D₀ q c) : c.2.Nodup := h.1.2.1.2

lemma Below.d1 {h₀ : H} {D₀ : Set (Amb ι R)} {q : ℕ} {c : Cell ι R H}
    (h : Below P K S h₀ D₀ (q + 1) c) {m : ι} (hm : m ∈ c.2) :
    Below P K S h₀ D₀ q (sh P K S m c.1, c.2.erase m) ∧
      lev K (sh P K S m c.1, c.2.erase m) = lev K c + 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hmM := h1.2.1.1 m hm
  have h6 := K.s_le h3 m hmM (h4 m hm)
  refine ⟨⟨h1.d1 hm, ?_, h6, fun k hk => h4 k (List.mem_of_mem_erase hk), ?_⟩, K.card_s hmM⟩
  · have h7 := List.length_erase_of_mem hm
    change (c.2.erase m).length = q
    omega
  · rw [← h5]
    exact h1.1.grow_grow (K.B_subset (K.le_s hmM)) (K.B_subset h6)

/-- Every cycle below a point is a boundary. -/
lemma exact_below (h₀ : H) (D₀ : Set (Amb ι R)) (q : ℕ) (j : ℕ) :
    ∀ z : Ch ι R H, All (fun c => Below P K S h₀ D₀ q c ∧ (K.B h₀).card ≤ lev K c + j) z →
      dd P K S z = 0 → (q = 0 → augc z = 0) →
        ∃ w : Ch ι R H, All (fun c => GoodCell P K S c ∧ c.2.length = q + 1) w ∧
          dd P K S w = z := by
  classical
  induction j with
  | zero =>
    intro z hz _ h0
    -- only one cell is left
    have h1 : ∀ c ∈ z.support, c = ((h₀, D₀), []) := by
      intro c hc
      obtain ⟨⟨h2, _, h4, h5, h6⟩, h7⟩ := hz c hc
      have h8 : c.1.1 = h₀ := K.eq_of_card h4 (show (K.B h₀).card ≤ (K.B c.1.1).card from h7)
      obtain ⟨⟨h, D⟩, L⟩ := c
      replace h8 : h = h₀ := h8
      subst h8
      have h9 : L = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        exact fun m hm => K.notMem h m (h2.2.1.1 m hm) (h5 m hm)
      obtain ⟨_, _, _, u, _, h10⟩ := h2.1
      replace h10 : D = co P u (Tt K S h) := h10
      have h11 : D = D₀ := by
        rw [← h6]
        change D = grow P D (Tt K S h)
        rw [h10, grow_co u (Finset.Subset.refl _)]
      rw [h9, h11]
    have h2 : z = single ((h₀, D₀), []) (z ((h₀, D₀), [])) := by
      refine Finsupp.ext fun c => ?_
      rw [single_apply_ite]
      split_ifs with h
      · rw [h]
      · by_contra h3
        exact h (h1 c (Finsupp.mem_support_iff.2 h3)).symm
    have h3 : z = 0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
      have h4 := h1 c hc
      have h5 := (hz c hc).1.2.1
      rw [h4] at h5
      have h6 := h0 h5.symm
      rw [h2, augc_single] at h6
      exact Finsupp.mem_support_iff.1 hc (by rw [h4, h6])
    exact ⟨0, All.zero, by rw [map_zero, h3]⟩
  | succ j ih =>
    intro z hz hdz h0
    -- the part of `z` with the smallest bottoms
    obtain ⟨A, A', hzA, hAs, hAs'⟩ := exists_split_chain z
      fun c => (K.B h₀).card = lev K c + (j + 1)
    have hA : All (fun c => Below P K S h₀ D₀ q c ∧ (K.B h₀).card = lev K c + (j + 1)) A :=
      fun c hc => ⟨(hz c (hAs c hc).1).1, (hAs c hc).2⟩
    have hA' : All (fun c => Below P K S h₀ D₀ q c ∧ (K.B h₀).card ≤ lev K c + j) A' := by
      intro c hc
      have h1 : (K.B h₀).card ≤ lev K c + (j + 1) := (hz c (hAs' c hc).1).2
      have h2 : ¬ (K.B h₀).card = lev K c + (j + 1) := (hAs' c hc).2
      exact ⟨(hz c (hAs' c hc).1).1, by omega⟩
    have hD1 : ∀ (i : ℕ) (w : Ch ι R H), All (fun c => Below P K S h₀ D₀ q c ∧
        (K.B h₀).card ≤ lev K c + (i + 1)) w →
          All (fun c => (K.B h₀).card ≤ lev K c + i) (D1 P K S w) := by
      intro i w hw
      refine D1_all hw (fun c hc => hc.1.nodup) fun c hc m hm => ?_
      cases q with
      | zero =>
        have h1 : c.2 = [] := List.length_eq_zero_iff.1 hc.1.2.1
        rw [h1] at hm
        exact absurd hm List.not_mem_nil
      | succ q =>
        have h1 := (hc.1.d1 hm).2
        have h2 : (K.B h₀).card ≤ lev K c + (i + 1) := hc.2
        change (K.B h₀).card ≤ lev K (sh P K S m c.1, c.2.erase m) + i
        omega
    -- its second boundary vanishes
    have hA2 : D2 A = 0 := by
      have h1 : D2 A = D1 P K S A + D1 P K S A' - D2 A' := by
        have h2 := hdz
        rw [hzA, map_add, dd_apply, dd_apply] at h2
        have h3 : D2 A = D1 P K S A + D1 P K S A' - D2 A' -
          (D1 P K S A - D2 A + (D1 P K S A' - D2 A')) := by abel
        rw [h3, h2, sub_zero]
      have h2 : All (fun c => (K.B h₀).card = lev K c + (j + 1)) (D2 A) :=
        D2_all hA (fun c hc => hc.1.nodup) fun c hc m _ => hc.2
      have h3 : All (fun c => (K.B h₀).card ≤ lev K c + j) (D2 A) := by
        rw [h1]
        refine ((hD1 j A (hA.mono fun c hc => ⟨hc.1, hc.2.le⟩)).add
          ((hD1 j A' (hA'.mono fun c hc => ⟨hc.1, by have := hc.2; omega⟩)))).sub ?_
        exact D2_all hA' (fun c hc => hc.1.nodup) fun c hc m _ => hc.2
      by_contra hne
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
      have h4 : (K.B h₀).card = lev K c + (j + 1) := h2 c hc
      have h5 : (K.B h₀).card ≤ lev K c + j := h3 c hc
      omega
    -- there is a split below `h₀`
    have hsplit : ∀ c, (Below P K S h₀ D₀ q c ∧ (K.B h₀).card = lev K c + (j + 1)) →
        (K.M c.1.1 ∩ K.B h₀).Nonempty := by
      intro c hc
      have h1 : c.1.1 ≠ h₀ := by
        intro h
        have h2 : (K.B h₀).card = (K.B c.1.1).card + (j + 1) := hc.2
        rw [h] at h2
        omega
      obtain ⟨m, hm, hm'⟩ := K.exists_split hc.1.2.2.1 h1
      exact ⟨m, Finset.mem_inter.2 ⟨hm, hm'⟩⟩
    obtain ⟨W, hWE⟩ : ∃ W : Ch ι R H, W = E1 K h₀ A := ⟨_, rfl⟩
    have hW : All (fun c => Below P K S h₀ D₀ (q + 1) c ∧
        (K.B h₀).card = lev K c + (j + 1)) W := by
      rw [hWE]
      refine hA.linear fun c hc => ?_
      have h1 := hsplit c hc
      rw [e1, dite_eq_left h1]
      split_ifs with h2
      · exact All.zero
      · refine All.single ?_ 1
        obtain ⟨h3, h4⟩ := Finset.mem_inter.1 ((K.M c.1.1 ∩ K.B h₀).min'_mem h1)
        obtain ⟨⟨⟨h5, h6, h7⟩, h8, h9, h10, h11⟩, h12⟩ := hc
        refine ⟨⟨⟨h5, ⟨fun k hk => ?_, List.nodup_cons.2 ⟨h2, h6.2⟩⟩,
          List.pairwise_cons.2 ⟨fun k hk => ?_, h7⟩⟩,
            (List.length_cons ..).trans (congrArg (fun n => n + 1) h8), h9,
            fun k hk => ?_, h11⟩, h12⟩
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact h3
          · exact h6.1 k hk
        · refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_inter.2 ⟨h6.1 k hk, h10 k hk⟩))
            fun h => h2 ?_
          rw [h]
          exact hk
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact h4
          · exact h10 k hk
    have hW2 : D2 W = A := by
      have h1 := hA.congr (f := (D2 : Ch ι R H →ₗ[ℤ] Ch ι R H).comp (E1 K h₀) +
        (E1 K h₀).comp (D2 : Ch ι R H →ₗ[ℤ] Ch ι R H)) (g := LinearMap.id) fun c hc => by
          rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
          exact homotopy hc.1.1 hc.1.2.2.2.1 (hsplit c hc)
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, hA2,
        map_zero, add_zero] at h1
      rw [hWE]
      exact h1
    have hWg : All (GoodCell P K S) W := hW.mono fun c hc => hc.1.1
    have h1 : z + dd P K S W = A' + D1 P K S W := by
      rw [dd_apply, hW2, hzA]
      abel
    obtain ⟨w, hw, hw'⟩ := ih (z + dd P K S W) (by
      rw [h1]
      refine hA'.add (D1_all hW (fun c hc => hc.1.nodup) fun c hc m hm => ?_)
      have h2 := hc.1.d1 hm
      exact ⟨h2.1, by have h3 := h2.2; have h4 := hc.2; omega⟩)
      (by rw [map_add, hdz, dd_dd hWg, add_zero])
      (fun hq => by
        rw [map_add, h0 hq, augc_dd (hW.mono fun c hc => hc.1.2.1.trans (by omega)), add_zero])
    refine ⟨w - W, hw.sub (hW.mono fun c hc => ⟨hc.1.1, hc.1.2.1⟩), ?_⟩
    rw [map_sub, hw', add_sub_cancel_right]

lemma le_splits (L : List ι) : ∀ h, K.Mid h L → K.Le h (K.splits L h) := by
  induction L with
  | nil => exact fun h _ => K.le_refl h
  | cons m L ih =>
    intro h hL
    obtain ⟨h1, _, _, h2⟩ := hL.tail
    exact K.le_trans (K.le_s h1) (ih _ h2)

/-- **The complex of all good cells is exact**, in degree `0` for chains with coefficient sum
`0`. -/
theorem exact_all (q : ℕ) (z : Ch ι R H)
    (hz : All (fun c => GoodCell P K S c ∧ c.2.length = q) z) (hdz : dd P K S z = 0)
    (h0 : q = 0 → augc z = 0) :
    ∃ w : Ch ι R H, All (fun c => GoodCell P K S c ∧ c.2.length = q + 1) w ∧
      dd P K S w = z := by
  classical
  -- sets that contain the indices of all cosets
  have hT : ∀ c : Cell ι R H, ∃ T₀ : Finset ι, (∀ x ∈ T₀, x ∈ Ω ∧ x ∉ S) ∧ (GoodPt P K S c.1 →
      ∃ u ∈ (Tri P T₀ : Subgroup (Amb ι R)), c.1.2 = co P u (Tt K S c.1.1)) := by
    intro c
    by_cases h : GoodPt P K S c.1
    · obtain ⟨_, T₀, h1, h2⟩ := h
      exact ⟨T₀, h1, fun _ => h2⟩
    · exact ⟨∅, by simp, fun h' => absurd h' h⟩
  choose T₀ hT₀ hT₀' using hT
  obtain ⟨h₀, h1, h2⟩ := K.exists_ub (z.support.image fun c => K.splits c.2 c.1.1)
    (z.support.biUnion T₀) (fun x hx => by
      obtain ⟨c, _, hx⟩ := Finset.mem_biUnion.1 hx
      exact (hT₀ c x hx).1)
  refine exact_below h₀ (co P 1 (Tt K S h₀)) q (K.B h₀).card z (fun c hc => ?_) hdz h0
  obtain ⟨h3, h4⟩ := hz c hc
  have h5 : K.Le (K.splits c.2 c.1.1) h₀ := h1 _ (Finset.mem_image_of_mem _ hc)
  have h6 : K.Le c.1.1 h₀ := K.le_trans (le_splits c.2 _ h3.2.1) h5
  refine ⟨⟨h3, h4, h6, fun m hm => K.B_subset h5
    ((Marks.B_splits c.2 c.1.1 h3.2.1 m).2 (Or.inr hm)), ?_⟩, by omega⟩
  obtain ⟨u, hu, h7⟩ := hT₀' c h3.1
  rw [h7, grow_co u (Tt_mono (K.B_subset h6))]
  refine (co_eq ?_).symm
  change 1⁻¹ * u ∈ Tri P _
  rw [inv_one, one_mul]
  exact tri_mono (fun x hx => Finset.mem_sdiff.2
    ⟨h2 (Finset.mem_biUnion.2 ⟨c, hc, hx⟩), (hT₀ c x hx).2⟩) hu

end Cells

end BieriCentre

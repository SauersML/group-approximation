/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.CubeChains
public import BieriCentre.Matrices

/-!
# The group `Gam P F Ω S S` acts on the cubes

A member of `Gam P F Ω S S` is `g = A * perm b` with exactly one `b` in `F`, and `b` fixes `S`. It
sends the cell `((h, D), L)` to `((b h, g D (perm b)⁻¹), b L)`.

* `Act S g b`: `g = A * perm b`, where `A` is triangular and lives outside `S`, and `b` fixes `S`.
* `prj`: the homomorphism `g ↦ b`.
* `good_mv`, `Sm_dd`: good cells go to good cells, and the boundary is equivariant.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

section Moves

variable {ι R : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}

lemma perm_conj_iff (b : ι ≃o ι) {T : Finset ι} {A : Amb ι R} :
    perm b * A * (perm b)⁻¹ ∈ (Tri P (T.map b.toEquiv.toEmbedding) : Subgroup (Amb ι R)) ↔
      A ∈ Tri P T := by
  refine ⟨fun h => ?_, perm_conj b⟩
  have h1 := perm_conj b.symm h
  have h2 : (T.map b.toEquiv.toEmbedding).map b.symm.toEquiv.toEmbedding = T := by
    ext x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    change b.symm (b x) ∈ T ↔ _
    rw [b.symm_apply_apply]
  have h3 : perm b.symm * (perm b * A * (perm b)⁻¹) * (perm b.symm)⁻¹ = A := by
    rw [← perm_inv]
    group
  rwa [h2, h3] at h1

/-- The set `g D (perm b)⁻¹`. -/
def mv (g : Amb ι R) (b : ι ≃o ι) (D : Set (Amb ι R)) : Set (Amb ι R) :=
  {w | g⁻¹ * w * perm b ∈ D}

lemma mv_grow (g : Amb ι R) (b : ι ≃o ι) (D : Set (Amb ι R)) (T : Finset ι) :
    mv g b (grow P D T) = grow P (mv g b D) (T.map b.toEquiv.toEmbedding) := by
  ext w
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨g * u * (perm b)⁻¹, ?_, ?_⟩
    · change g⁻¹ * (g * u * (perm b)⁻¹) * perm b ∈ D
      have h1 : g⁻¹ * (g * u * (perm b)⁻¹) * perm b = u := by group
      rw [h1]
      exact hu
    · have h2 : (g * u * (perm b)⁻¹)⁻¹ * w =
          perm b * (u⁻¹ * (g⁻¹ * w * perm b)) * (perm b)⁻¹ := by group
      change (g * u * (perm b)⁻¹)⁻¹ * w ∈ Tri P _
      rw [h2]
      exact perm_conj b h
  · rintro ⟨u', hu', h⟩
    refine ⟨g⁻¹ * u' * perm b, hu', (perm_conj_iff b).1 ?_⟩
    have h2 : perm b * ((g⁻¹ * u' * perm b)⁻¹ * (g⁻¹ * w * perm b)) * (perm b)⁻¹ =
        u'⁻¹ * w := by group
    change perm b * ((g⁻¹ * u' * perm b)⁻¹ * (g⁻¹ * w * perm b)) * (perm b)⁻¹ ∈ Tri P _
    rw [h2]
    exact h

lemma mv_co (g : Amb ι R) (b : ι ≃o ι) (u : Amb ι R) (T : Finset ι) :
    mv g b (co P u T) = co P (g * u * (perm b)⁻¹) (T.map b.toEquiv.toEmbedding) := by
  ext w
  change u⁻¹ * (g⁻¹ * w * perm b) ∈ Tri P T ↔ (g * u * (perm b)⁻¹)⁻¹ * w ∈ Tri P _
  have h2 : (g * u * (perm b)⁻¹)⁻¹ * w =
      perm b * (u⁻¹ * (g⁻¹ * w * perm b)) * (perm b)⁻¹ := by group
  rw [h2]
  exact (perm_conj_iff b).symm

/-- A permutation matrix that is triangular is the identity. -/
lemma perm_upper [Nontrivial R] {b : ι ≃o ι} (h : (perm b : Amb ι R) ∈ Upper P) (x : ι) :
    b x = x := by
  by_contra hne
  obtain ⟨d, _, h1⟩ := (h.2 x).2
  rw [perm_e, e_ne hne] at h1
  exact d.ne_zero h1.symm

end Moves

section Group

variable {ι R H : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω}

/-! ## The second factor -/

variable (P Ω) in
/-- `g` is the product of a triangular matrix that lives outside `S` and the matrix of `b`, which
fixes `S`. -/
def Act (S : Finset ι) (g : Amb ι R) (b : F) : Prop :=
  (∀ x ∈ S, b.1 x = x) ∧ ∃ T : Finset ι, (∀ x ∈ T, x ∈ Ω ∧ x ∉ S) ∧
    ∃ A ∈ (Tri P T : Subgroup (Amb ι R)), g = A * perm b.1

variable {S : Finset ι}

lemma exists_Act [Nontrivial R] {g : Amb ι R} (hg : g ∈ Gam P F Ω hΩ S S) :
    ∃ b : F, Act P Ω S g b := by
  classical
  obtain ⟨T, hT, A, hA, b, hb, h1, h2, h3, h4⟩ := gam_split hg
  refine ⟨⟨b, hb⟩, fun x hx => h2 x (Or.inl hx), T \ S, fun x hx => ?_, A, ⟨hA.1, fun x hx => ?_⟩,
    h1⟩
  · exact ⟨hT x (Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx).2⟩
  · by_cases hxS : x ∈ S
    · exact ⟨h3 x hxS, h4 x hxS⟩
    · exact hA.2 x fun h => hx (Finset.mem_sdiff.2 ⟨h, hxS⟩)

lemma Act.mem {g : Amb ι R} {b : F} (h : Act P Ω S g b) : g ∈ Gam P F Ω hΩ S S := by
  obtain ⟨h1, T, h2, A, hA, rfl⟩ := h
  refine ⟨⟨T, fun x hx => (h2 x hx).1, A, hA, b.1, b.2, rfl⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [mul_fst, perm_e, h1 q hq]
    exact (hA.2 q fun h => (h2 q h).2 hq).1
  · rw [mul_snd, perm_e', h1 q hq]
    exact (hA.2 q fun h => (h2 q h).2 hq).2

lemma Act.unique [Nontrivial R] {g : Amb ι R} {b b' : F} (h : Act P Ω S g b)
    (h' : Act P Ω S g b') : b = b' := by
  obtain ⟨_, T, _, A, hA, h1⟩ := h
  obtain ⟨_, T', _, A', hA', h1'⟩ := h'
  have h2 : (perm (b.1 * b'.1.symm) : Amb ι R) ∈ Upper P := by
    have h3 : (perm (b.1 * b'.1.symm) : Amb ι R) = A⁻¹ * A' := by
      have h4 : (perm b.1 : Amb ι R) = A⁻¹ * (A' * perm b'.1) := by rw [← h1', h1]; group
      rw [perm_mul, ← perm_inv, h4]
      group
    rw [h3]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hA.1) hA'.1
  refine Subtype.ext (RelIso.ext fun x => ?_)
  have h3 : b.1 (b'.1.symm (b'.1 x)) = b'.1 x := perm_upper h2 (b'.1 x)
  rw [b'.1.symm_apply_apply] at h3
  exact h3

lemma map_out {b : F} (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) (hb : ∀ x ∈ S, b.1 x = x) {T : Finset ι}
    (hT : ∀ x ∈ T, x ∈ Ω ∧ x ∉ S) :
    ∀ x ∈ T.map b.1.toEquiv.toEmbedding, x ∈ Ω ∧ x ∉ S := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  refine ⟨hΩ b.1 b.2 y (hT y hy).1, fun h => (hT y hy).2 ?_⟩
  have h1 : b.1 y ∈ S := h
  have h2 : b.1 y = y := b.1.injective (hb _ h1)
  rwa [h2] at h1

lemma Act.mul (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) {g g' : Amb ι R} {b b' : F}
    (h : Act P Ω S g b) (h' : Act P Ω S g' b') : Act P Ω S (g * g') (b * b') := by
  classical
  obtain ⟨h1, T, h2, A, hA, rfl⟩ := h
  obtain ⟨h1', T', h2', A', hA', rfl⟩ := h'
  refine ⟨fun x hx => ?_, T ∪ T'.map b.1.toEquiv.toEmbedding, fun x hx =>
    (Finset.mem_union.1 hx).elim (h2 x) (map_out hΩ h1 h2' x),
    A * (perm b.1 * A' * (perm b.1)⁻¹), Subgroup.mul_mem _ (tri_mono Finset.subset_union_left hA)
      (tri_mono Finset.subset_union_right (perm_conj b.1 hA')), ?_⟩
  · change b.1 (b'.1 x) = x
    rw [h1' x hx, h1 x hx]
  · have h3 : (perm (b * b').1 : Amb ι R) = perm b.1 * perm b'.1 := perm_mul _ _
    rw [h3]
    group

variable (P F Ω hΩ S) in
/-- The second factor. -/
noncomputable def prj [Nontrivial R] : (Gam P F Ω hΩ S S : Subgroup (Amb ι R)) →* F :=
  MonoidHom.mk' (fun g => Classical.choose (exists_Act g.2)) fun g g' =>
    (Classical.choose_spec (exists_Act (g * g').2)).unique
      ((Classical.choose_spec (exists_Act g.2)).mul hΩ (Classical.choose_spec (exists_Act g'.2)))

lemma prj_spec [Nontrivial R] (g : (Gam P F Ω hΩ S S : Subgroup (Amb ι R))) :
    Act P Ω S g.1 (prj P F Ω hΩ S g) := Classical.choose_spec (exists_Act g.2)

/-! ## The action on cells -/

variable (K : Marks F Ω H)

/-- The image of a point. -/
def mvP (g : Amb ι R) (b : F) (y : Pt ι R H) : Pt ι R H := (K.act b y.1, mv g b.1 y.2)

/-- The image of a cell. -/
def mvC (g : Amb ι R) (b : F) (c : Cell ι R H) : Cell ι R H := (mvP K g b c.1, c.2.map b.1)

lemma mvC_one (c : Cell ι R H) : mvC K 1 1 c = c := by
  obtain ⟨⟨h, D⟩, L⟩ := c
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact congrArg (fun p : Equiv.Perm H => p h) (map_one K.act)
  · ext w
    change 1⁻¹ * w * perm (1 : ι ≃o ι) ∈ D ↔ w ∈ D
    rw [perm_one, inv_one, one_mul, mul_one]
  · exact List.map_id L

lemma mvC_mul (g g' : Amb ι R) (b b' : F) (c : Cell ι R H) :
    mvC K (g * g') (b * b') c = mvC K g b (mvC K g' b' c) := by
  obtain ⟨⟨h, D⟩, L⟩ := c
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact congrArg (fun p : Equiv.Perm H => p h) (map_mul K.act b b')
  · ext w
    change (g * g')⁻¹ * w * perm (b.1 * b'.1) ∈ D ↔ g'⁻¹ * (g⁻¹ * w * perm b.1) * perm b'.1 ∈ D
    have h1 : (g * g')⁻¹ * w * perm (b.1 * b'.1) =
        g'⁻¹ * (g⁻¹ * w * perm b.1) * perm b'.1 := by
      rw [perm_mul]
      group
    rw [h1]
  · change L.map (b * b').1 = (L.map b'.1).map b.1
    exact Eq.trans (b := L.map (⇑b.1 ∘ ⇑b'.1)) (List.map_congr_left fun _ _ => rfl)
      List.map_map.symm

variable {K}

lemma B_act_eq (b : F) (h : H) : K.B (K.act b h) = (K.B h).map b.1.toEquiv.toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv]
  have h1 := K.B_act b h (b.1.symm x)
  rw [b.1.apply_symm_apply] at h1
  exact h1

lemma Tt_act {b : F} (hb : ∀ x ∈ S, b.1 x = x) (h : H) :
    Tt K S (K.act b h) = (Tt K S h).map b.1.toEquiv.toEmbedding := by
  ext x
  have h1 : b.1 (b.1.symm x) = x := b.1.apply_symm_apply x
  have h2 := K.B_act b h (b.1.symm x)
  rw [h1] at h2
  have h3 : x ∈ S ↔ b.1.symm x ∈ S := by
    constructor
    · intro hx
      have h4 : b.1.symm x = x := b.1.injective (h1.trans (hb x hx).symm)
      rwa [h4]
    · intro hx
      have h4 := hb _ hx
      rw [h1] at h4
      rw [h4]
      exact hx
  rw [Finset.mem_map_equiv]
  change x ∈ K.B (K.act b h) \ S ↔ b.1.symm x ∈ K.B h \ S
  rw [Finset.mem_sdiff, Finset.mem_sdiff, h2, h3]

lemma mvP_sh {b : F} (hb : ∀ x ∈ S, b.1 x = x) (g : Amb ι R) (y : Pt ι R H) {m : ι}
    (hm : m ∈ K.M y.1) : mvP K g b (sh P K S m y) = sh P K S (b.1 m) (mvP K g b y) := by
  have h1 := K.s_act b y.1 m hm
  refine Prod.ext h1 ?_
  change mv g b.1 (grow P y.2 (Tt K S (K.s m y.1))) =
    grow P (mv g b.1 y.2) (Tt K S (K.s (b.1 m) (K.act b y.1)))
  rw [mv_grow, ← Tt_act hb, h1]

variable (K) in
/-- The map of chains. -/
noncomputable def Sm (g : Amb ι R) (b : F) : Ch ι R H →ₗ[ℤ] Ch ι R H :=
  Finsupp.lmapDomain ℤ ℤ (mvC K g b)

lemma Sm_single (g : Amb ι R) (b : F) (c : Cell ι R H) (n : ℤ) :
    Sm K g b (single c n) = single (mvC K g b c) n := by
  rw [Sm, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma Sm_pc (g : Amb ι R) (b : F) (m : ι) (z : Ch ι R H) :
    Sm K g b (pc m z) = pc (b.1 m) (Sm K g b z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c n =>
    rw [pc_single, Sm_single, Sm_single, pc_single]
    rfl

lemma Sm_d1 {b : F} (hb : ∀ x ∈ S, b.1 x = x) (g : Amb ι R) (y : Pt ι R H) (L : List ι) :
    (∀ m ∈ L, m ∈ K.M y.1) →
      Sm K g b (d1 P K S y L) = d1 P K S (mvP K g b y) (L.map b.1) := by
  induction L with
  | nil =>
    intro _
    change Sm K g b (0 : Ch ι R H) = 0
    exact map_zero _
  | cons m L ih =>
    intro hL
    change Sm K g b (single (sh P K S m y, L) 1 - pc m (d1 P K S y L)) =
      single (sh P K S (b.1 m) (mvP K g b y), L.map b.1) 1 -
        pc (b.1 m) (d1 P K S (mvP K g b y) (L.map b.1))
    rw [map_sub, Sm_single, Sm_pc, ih fun k hk => hL k (List.mem_cons_of_mem _ hk),
      ← mvP_sh hb g y (hL m List.mem_cons_self)]
    rfl

lemma Sm_ib (g : Amb ι R) (b : F) (y : Pt ι R H) (L : List ι) :
    Sm K g b (ib y (ListComplex.bdList L)) =
      ib (mvP K g b y) (ListComplex.bdList (L.map b.1)) := by
  induction L with
  | nil =>
    change Sm K g b (ib y (0 : List ι →₀ ℤ)) = ib (mvP K g b y) (0 : List ι →₀ ℤ)
    rw [map_zero, map_zero, map_zero]
  | cons m L ih =>
    change Sm K g b (ib y (single L 1 - ListComplex.push m (ListComplex.bdList L))) =
      ib (mvP K g b y) (single (L.map b.1) 1 -
        ListComplex.push (b.1 m) (ListComplex.bdList (L.map b.1)))
    rw [map_sub, map_sub, map_sub, ib_single, ib_single, ib_push, ib_push, Sm_single, Sm_pc, ih]
    rfl

/-- The boundary is equivariant. -/
lemma Sm_dd {b : F} (hb : ∀ x ∈ S, b.1 x = x) (g : Amb ι R) {c : Cell ι R H}
    (hc : GoodCell P K S c) :
    dd P K S (single (mvC K g b c) 1) = Sm K g b (dd P K S (single c 1)) := by
  rw [dd_apply, dd_apply, map_sub, D1_single, D1_single, D2_single, D2_single, one_smul, one_smul,
    one_smul, one_smul, Sm_d1 hb g c.1 c.2 hc.2.1.1, Sm_ib]
  rfl

lemma good_mv (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) {g : Amb ι R} {b : F} (h : Act P Ω S g b)
    {c : Cell ι R H} (hc : GoodCell P K S c) : GoodCell P K S (mvC K g b c) := by
  classical
  obtain ⟨hb, T, hT, A, hA, rfl⟩ := h
  obtain ⟨⟨h1, T₀, h2, u, hu, h3⟩, ⟨h4, h5⟩, h6⟩ := hc
  refine ⟨⟨fun x hx => ?_, T ∪ T₀.map b.1.toEquiv.toEmbedding, fun x hx =>
    (Finset.mem_union.1 hx).elim (hT x) (map_out hΩ hb h2 x), A * (perm b.1 * u * (perm b.1)⁻¹),
    Subgroup.mul_mem _ (tri_mono Finset.subset_union_left hA)
      (tri_mono Finset.subset_union_right (perm_conj b.1 hu)), ?_⟩, ⟨fun m hm => ?_, ?_⟩, ?_⟩
  · have h7 := (K.B_act b c.1.1 x).2 (h1 hx)
    rw [hb x hx] at h7
    exact h7
  · change mv (A * perm b.1) b.1 c.1.2 = co P _ (Tt K S (K.act b c.1.1))
    rw [h3, mv_co, Tt_act hb]
    have h7 : A * perm b.1 * u * (perm b.1)⁻¹ = A * (perm b.1 * u * (perm b.1)⁻¹) := by group
    rw [h7]
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    exact (K.M_act b c.1.1 k).2 (h4 k hk)
  · exact h5.map b.1.injective
  · exact List.pairwise_map.2 (h6.imp fun h => b.1.lt_iff_lt.2 h)

lemma lev_mv (g : Amb ι R) (b : F) (c : Cell ι R H) : lev K (mvC K g b c) = lev K c := by
  change (K.B (K.act b c.1.1)).card = (K.B c.1.1).card
  rw [B_act_eq, Finset.card_map]

end Group

end BieriCentre

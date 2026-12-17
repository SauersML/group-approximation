/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Tactic

/-!
# Chains of cliques, and a criterion for a clique complex to be acyclic

Let `r` be a symmetric and irreflexive relation on a set `V` of vertices. The product
`v₁ ∧ … ∧ v_q` in the exterior algebra of the free abelian group on `V` stands for the clique
`{v₁, …, v_q}` with an orientation. For a set `A` of vertices, `chains r A q` is the span of these
products for all cliques with `q` members in `A`. The boundary `bd` is the contraction with the
functional that is `1` on every vertex, so `bd (v ∧ x) = x - v ∧ bd x`. The empty clique counts, so
this is the augmented chain complex of the clique complex, shifted by one.

`AcycAt r A q` says that every cycle in `chains r A q` is a boundary.

* `acycAt_zero`: this holds for `q = 0` if `A` is not empty.
* `acycAt_succ`: the step from `q` to `q + 1`. One vertex `w` is given; all vertices of a cycle are
  replaced, one after the other, by vertices joined to `w`; then the cycle is the boundary of its
  cone with top `w`.
* `AcycAt.image`: the property is invariant under isomorphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre.Cliques

open Finsupp

variable {V V' : Type*}

/-- The exterior algebra of the free abelian group on the vertices. -/
abbrev Ext (V : Type*) := ExteriorAlgebra ℤ (V →₀ ℤ)

/-- A vertex as an element of the exterior algebra. -/
noncomputable def vx (v : V) : Ext V := ExteriorAlgebra.ι ℤ (single v (1 : ℤ))

/-- The product of a list of vertices. -/
noncomputable def wedge (l : List V) : Ext V := (l.map vx).prod

@[simp] lemma wedge_nil : wedge ([] : List V) = 1 := by simp [wedge]

lemma wedge_cons (v : V) (l : List V) : wedge (v :: l) = vx v * wedge l := by simp [wedge]

lemma vx_mul_vx (v w : V) : vx v * vx w = -(vx w * vx v) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-! ## Contractions and the boundary -/

/-- Contraction with a functional. -/
noncomputable def con (d : (V →₀ ℤ) →ₗ[ℤ] ℤ) : Ext V →ₗ[ℤ] Ext V :=
  CliffordAlgebra.contractLeft d

lemma con_vx_mul (d : (V →₀ ℤ) →ₗ[ℤ] ℤ) (v : V) (x : Ext V) :
    con d (vx v * x) = d (single v 1) • x - vx v * con d x :=
  CliffordAlgebra.contractLeft_ι_mul ..

lemma con_one (d : (V →₀ ℤ) →ₗ[ℤ] ℤ) : con d (1 : Ext V) = 0 :=
  CliffordAlgebra.contractLeft_one ..

lemma con_con (d : (V →₀ ℤ) →ₗ[ℤ] ℤ) (x : Ext V) : con d (con d x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft ..

lemma con_comm (d d' : (V →₀ ℤ) →ₗ[ℤ] ℤ) (x : Ext V) : con d (con d' x) = -con d' (con d x) :=
  CliffordAlgebra.contractLeft_comm ..

/-- The functional that is `1` on every vertex. -/
noncomputable def aug : (V →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

lemma aug_single (v : V) : aug (single v (1 : ℤ)) = 1 := by simp [aug]

/-- The boundary. -/
noncomputable def bd : Ext V →ₗ[ℤ] Ext V := con aug

lemma bd_vx_mul (v : V) (x : Ext V) : bd (vx v * x) = x - vx v * bd x := by
  rw [bd, con_vx_mul, aug_single, one_smul]

lemma bd_one : bd (1 : Ext V) = 0 := con_one _

lemma bd_bd (x : Ext V) : bd (bd x) = 0 := con_con _ x

/-! ## Chains of cliques -/

/-- The span of the products of all cliques with `q` members in `A`. -/
noncomputable def chains (r : V → V → Prop) (A : Set V) (q : ℕ) : Submodule ℤ (Ext V) :=
  Submodule.span ℤ
    {x | ∃ l : List V, l.length = q ∧ (∀ v ∈ l, v ∈ A) ∧ l.Pairwise r ∧ wedge l = x}

variable {r : V → V → Prop} {A B : Set V} {q : ℕ}

lemma wedge_mem {l : List V} (h1 : l.length = q) (h2 : ∀ v ∈ l, v ∈ A) (h3 : l.Pairwise r) :
    wedge l ∈ chains r A q :=
  Submodule.subset_span ⟨l, h1, h2, h3, rfl⟩

lemma chains_induction {p : Ext V → Prop}
    (mem : ∀ l : List V, l.length = q → (∀ v ∈ l, v ∈ A) → l.Pairwise r → p (wedge l))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (n : ℤ) x, p x → p (n • x))
    {x : Ext V} (hx : x ∈ chains r A q) : p x := by
  refine Submodule.span_induction (p := fun x _ => p x) ?_ zero (fun x y _ _ => add x y)
    (fun n x _ => smul n x) hx
  rintro _ ⟨l, h1, h2, h3, rfl⟩
  exact mem l h1 h2 h3

lemma chains_mono {x : Ext V} (h : A ⊆ B) (hx : x ∈ chains r A q) : x ∈ chains r B q := by
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨l, h1, h2, h3, rfl⟩
  exact ⟨l, h1, fun v hv => h (h2 v hv), h3, rfl⟩

/-- A vertex joined to all members of `A` can be put before a chain. -/
lemma vx_mul_mem {v : V} {x : Ext V} (hv : v ∈ B) (hAB : ∀ u ∈ A, u ∈ B ∧ r v u)
    (hx : x ∈ chains r A q) : vx v * x ∈ chains r B (q + 1) := by
  refine chains_induction (p := fun x => vx v * x ∈ chains r B (q + 1)) ?_ ?_ ?_ ?_ hx
  · intro l h1 h2 h3
    rw [← wedge_cons]
    refine wedge_mem (by simp [h1]) ?_
      (List.pairwise_cons.2 ⟨fun u hu => (hAB u (h2 u hu)).2, h3⟩)
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv
    · exact (hAB u (h2 u hu)).1
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro n x hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ n hx

/-- A chain has only finitely many vertices. -/
lemma exists_finset {x : Ext V} (hx : x ∈ chains r A q) :
    ∃ W : Finset V, (W : Set V) ⊆ A ∧ x ∈ chains r (W : Set V) q := by
  classical
  refine chains_induction
    (p := fun x => ∃ W : Finset V, (W : Set V) ⊆ A ∧ x ∈ chains r (W : Set V) q) ?_ ?_ ?_ ?_ hx
  · intro l h1 h2 h3
    refine ⟨l.toFinset, fun v hv => h2 v (List.mem_toFinset.1 (Finset.mem_coe.1 hv)),
      wedge_mem h1 (fun v hv => Finset.mem_coe.2 (List.mem_toFinset.2 hv)) h3⟩
  · exact ⟨∅, by simp, Submodule.zero_mem _⟩
  · rintro x y ⟨W, h1, h2⟩ ⟨W', h1', h2'⟩
    refine ⟨W ∪ W', ?_, Submodule.add_mem _ (chains_mono ?_ h2) (chains_mono ?_ h2')⟩
    · rw [Finset.coe_union]
      exact Set.union_subset h1 h1'
    · rw [Finset.coe_union]
      exact Set.subset_union_left
    · rw [Finset.coe_union]
      exact Set.subset_union_right
  · rintro n x ⟨W, h1, h2⟩
    exact ⟨W, h1, Submodule.smul_mem _ n h2⟩

/-! ## Taking out one vertex -/

lemma wedge_split (hs : ∀ u v, r u v → r v u) (v : V) (l : List V) (hl : l.Pairwise r)
    (hv : v ∈ l) : ∃ (n : ℤ) (l' : List V), l'.length + 1 = l.length ∧ l'.Pairwise r ∧
      (∀ u ∈ l', u ∈ l ∧ r v u) ∧ wedge l = n • (vx v * wedge l') := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hv with rfl | hvl
    · exact ⟨1, l, by simp, h2, fun u hu => ⟨List.mem_cons_of_mem _ hu, h1 u hu⟩, by
        rw [wedge_cons, one_smul]⟩
    · obtain ⟨n, l', h3, h4, h5, h6⟩ := ih h2 hvl
      refine ⟨-n, a :: l', by simp [← h3],
        List.pairwise_cons.2 ⟨fun u hu => h1 u (h5 u hu).1, h4⟩, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨List.mem_cons_self, hs _ _ (h1 v hvl)⟩
        · exact ⟨List.mem_cons_of_mem _ (h5 u hu).1, (h5 u hu).2⟩
      · rw [wedge_cons, h6, wedge_cons, mul_smul_comm, ← mul_assoc (vx a) (vx v) (wedge l'),
          vx_mul_vx a v, neg_mul, mul_assoc (vx v) (vx a) (wedge l'), smul_neg, neg_smul]

/-- Every chain is `v ∧ a + b`, with `a` in the link of `v` and `b` without `v`. -/
lemma decomp (hs : ∀ u v, r u v → r v u) (v : V) {z : Ext V} (hz : z ∈ chains r A (q + 1)) :
    ∃ a ∈ chains r {u | u ∈ A ∧ r v u} q, ∃ b ∈ chains r {u | u ∈ A ∧ u ≠ v} (q + 1),
      z = vx v * a + b := by
  refine chains_induction (p := fun z => ∃ a ∈ chains r {u | u ∈ A ∧ r v u} q,
    ∃ b ∈ chains r {u | u ∈ A ∧ u ≠ v} (q + 1), z = vx v * a + b) ?_ ?_ ?_ ?_ hz
  · intro l h1 h2 h3
    by_cases hv : v ∈ l
    · obtain ⟨n, l', h4, h5, h6, h7⟩ := wedge_split hs v l h3 hv
      refine ⟨n • wedge l', Submodule.smul_mem _ n (wedge_mem (by omega)
        (fun u hu => ⟨h2 u (h6 u hu).1, (h6 u hu).2⟩) h5), 0, Submodule.zero_mem _, ?_⟩
      rw [h7, mul_smul_comm, add_zero]
    · refine ⟨0, Submodule.zero_mem _, wedge l, wedge_mem h1 (fun u hu => ⟨h2 u hu, ?_⟩) h3, ?_⟩
      · rintro rfl
        exact hv hu
      · rw [mul_zero, zero_add]
  · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
  · rintro x y ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    refine ⟨a + a', Submodule.add_mem _ ha ha', b + b', Submodule.add_mem _ hb hb', ?_⟩
    rw [mul_add]
    abel
  · rintro n x ⟨a, ha, b, hb, rfl⟩
    exact ⟨n • a, Submodule.smul_mem _ n ha, n • b, Submodule.smul_mem _ n hb, by
      rw [smul_add, mul_smul_comm]⟩

/-- Contraction with the coordinate of `v` kills all chains without `v`. -/
lemma con_lapply_eq_zero {v : V} (hv : v ∉ A) {x : Ext V} (hx : x ∈ chains r A q) :
    con (Finsupp.lapply v) x = 0 := by
  refine chains_induction (p := fun x => con (Finsupp.lapply v) x = 0) ?_ ?_ ?_ ?_ hx
  · rintro l - h2 -
    induction l with
    | nil => rw [wedge_nil, con_one]
    | cons a l ih =>
      have h3 : a ≠ v := by
        rintro rfl
        exact hv (h2 a List.mem_cons_self)
      have h4 : (Finsupp.lapply v : (V →₀ ℤ) →ₗ[ℤ] ℤ) (single a 1) = 0 := by
        classical
        rw [Finsupp.lapply_apply, single_apply_ite, ite_eq_right h3]
      rw [wedge_cons, con_vx_mul, h4, zero_smul,
        ih fun u hu => h2 u (List.mem_cons_of_mem _ hu), mul_zero, sub_zero]
  · exact map_zero _
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]
  · intro n x hx
    rw [map_smul, hx, smul_zero]

/-- In a cycle `v ∧ a + b` the chain `a` is a cycle. -/
lemma decomp_cycle (hi : ∀ u, ¬ r u u) {v : V} {p : ℕ} {a b : Ext V}
    (ha : a ∈ chains r {u | u ∈ A ∧ r v u} p) (hb : b ∈ chains r {u | u ∈ A ∧ u ≠ v} q)
    (h0 : bd (vx v * a + b) = 0) : bd a = 0 := by
  have h1 : (Finsupp.lapply v : (V →₀ ℤ) →ₗ[ℤ] ℤ) (single v 1) = 1 := by
    rw [Finsupp.lapply_apply, Finsupp.single_eq_same]
  have h2 : con (Finsupp.lapply v) (vx v * a + b) = a := by
    rw [map_add, con_vx_mul, h1, one_smul,
      con_lapply_eq_zero (A := {u | u ∈ A ∧ r v u}) (fun h => hi v h.2) ha,
      con_lapply_eq_zero (A := {u | u ∈ A ∧ u ≠ v}) (fun h => h.2 rfl) hb, mul_zero, sub_zero,
      add_zero]
  have h3 := con_comm aug (Finsupp.lapply v) (vx v * a + b)
  rw [h2] at h3
  rw [bd] at h0 ⊢
  rw [h3, h0, map_zero, neg_zero]

/-! ## Acyclic sets of vertices -/

/-- Every cycle of cliques with `q` members in `A` is a boundary. -/
def AcycAt (r : V → V → Prop) (A : Set V) (q : ℕ) : Prop :=
  ∀ z ∈ chains r A q, bd z = 0 → ∃ c ∈ chains r A (q + 1), bd c = z

theorem acycAt_zero {w : V} (hw : w ∈ A) : AcycAt r A 0 := by
  intro z hz h0
  have h1 : z ∈ chains r (∅ : Set V) 0 := by
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨l, h1, _, h3, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 h1
    exact ⟨[], rfl, by simp, h3, rfl⟩
  refine ⟨vx w * z, vx_mul_mem hw (fun u hu => absurd hu (Set.notMem_empty u)) h1, ?_⟩
  rw [bd_vx_mul, h0, mul_zero, sub_zero]

/-- First step: vertices outside `G` are taken away, if their links lie in `G`. -/
lemma clear_outside (hs : ∀ u v, r u v → r v u) (hi : ∀ u, ¬ r u u) {G : Set V} (hG : G ⊆ A)
    (h : ∀ v ∈ A, v ∉ G → (∀ u ∈ A, r v u → u ∈ G) ∧ AcycAt r {u | u ∈ A ∧ r v u} q)
    {z : Ext V} (hz : z ∈ chains r A (q + 1)) (h0 : bd z = 0) :
    ∃ c ∈ chains r A (q + 2), z + bd c ∈ chains r G (q + 1) := by
  classical
  suffices key : ∀ W : Finset V, (W : Set V) ⊆ A → ∀ z ∈ chains r ((W : Set V) ∪ G) (q + 1),
      bd z = 0 → ∃ c ∈ chains r A (q + 2), z + bd c ∈ chains r G (q + 1) by
    obtain ⟨W, h1, h2⟩ := exists_finset hz
    exact key W h1 z (chains_mono Set.subset_union_left h2) h0
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _ z hz _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, add_zero]
    exact chains_mono (by simp) hz
  | insert v W _ ih =>
    intro hW z hz h0
    have hW' : (W : Set V) ⊆ A := fun u hu => hW (by simp [Finset.mem_coe.1 hu])
    have hv : v ∈ A := hW (by simp)
    by_cases hvG : v ∈ G
    · refine ih hW' z (chains_mono ?_ hz) h0
      rintro u (hu | hu)
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu
        · exact Or.inr hvG
        · exact Or.inl (Finset.mem_coe.2 hu)
      · exact Or.inr hu
    · obtain ⟨h1, h2⟩ := h v hv hvG
      obtain ⟨a, ha, b, hb, rfl⟩ := decomp hs v hz
      have ha0 : bd a = 0 := decomp_cycle hi ha hb h0
      obtain ⟨c, hc, hca⟩ := h2 a (chains_mono (by exact fun u hu => ⟨Or.elim hu.1 (fun h => hW h)
        (fun h => hG h), hu.2⟩) ha) ha0
      have h3 : vx v * c ∈ chains r A (q + 2) := vx_mul_mem hv (fun u hu => hu) hc
      have h4 : vx v * a + b + bd (vx v * c) = c + b := by
        rw [bd_vx_mul, hca]
        abel
      have h5 : c + b ∈ chains r ((W : Set V) ∪ G) (q + 1) := by
        refine Submodule.add_mem _ (chains_mono (by exact fun u hu => Or.inr (h1 u hu.1 hu.2)) hc)
          (chains_mono ?_ hb)
        rintro u ⟨hu | hu, hne⟩
        · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with h | h
          · exact absurd h hne
          · exact Or.inl (Finset.mem_coe.2 h)
        · exact Or.inr hu
      obtain ⟨c', hc', h6⟩ := ih hW' (c + b) h5 (by rw [← h4, map_add, h0, bd_bd, add_zero])
      refine ⟨vx v * c + c', Submodule.add_mem _ h3 hc', ?_⟩
      rw [map_add, ← add_assoc, h4]
      exact h6

/-- Second step: a vertex outside `H` is replaced by one in `H` that has at least the same
neighbours in `E`. -/
lemma replace_outside (hs : ∀ u v, r u v → r v u) (hi : ∀ u, ¬ r u u) {E G H : Set V}
    (hEA : E ⊆ A) (hGE : G ⊆ E) (hHG : H ⊆ G)
    (h : ∀ v ∈ G, v ∉ H → ∃ v' ∈ H, (∀ u ∈ E, r v u → r v' u) ∧
      AcycAt r {u | u ∈ E ∧ r v u} q)
    {z : Ext V} (hz : z ∈ chains r G (q + 1)) (h0 : bd z = 0) :
    ∃ c ∈ chains r A (q + 2), z + bd c ∈ chains r H (q + 1) := by
  classical
  suffices key : ∀ W : Finset V, (W : Set V) ⊆ G → ∀ z ∈ chains r ((W : Set V) ∪ H) (q + 1),
      bd z = 0 → ∃ c ∈ chains r A (q + 2), z + bd c ∈ chains r H (q + 1) by
    obtain ⟨W, h1, h2⟩ := exists_finset hz
    exact key W h1 z (chains_mono Set.subset_union_left h2) h0
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _ z hz _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, add_zero]
    exact chains_mono (by simp) hz
  | insert v W _ ih =>
    intro hW z hz h0
    have hW' : (W : Set V) ⊆ G := fun u hu => hW (by simp [Finset.mem_coe.1 hu])
    have hv : v ∈ G := hW (by simp)
    by_cases hvH : v ∈ H
    · refine ih hW' z (chains_mono ?_ hz) h0
      rintro u (hu | hu)
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu
        · exact Or.inr hvH
        · exact Or.inl (Finset.mem_coe.2 hu)
      · exact Or.inr hu
    · obtain ⟨v', hv', h1, h2⟩ := h v hv hvH
      obtain ⟨a, ha, b, hb, rfl⟩ := decomp hs v hz
      have ha0 : bd a = 0 := decomp_cycle hi ha hb h0
      have hE : ∀ u, u ∈ ((insert v W : Finset V) : Set V) ∪ H → u ∈ E := fun u hu =>
        hGE (Or.elim hu (fun h => hW h) fun h => hHG h)
      have hdrop : ∀ u, u ∈ ((insert v W : Finset V) : Set V) ∪ H → u ≠ v →
          u ∈ (W : Set V) ∪ H := by
        rintro u (hu | hu) hne
        · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with h | h
          · exact absurd h hne
          · exact Or.inl (Finset.mem_coe.2 h)
        · exact Or.inr hu
      obtain ⟨c, hc, hca⟩ := h2 a (chains_mono (by exact fun u hu => ⟨hE u hu.1, hu.2⟩) ha) ha0
      have h3 : vx v * c - vx v' * c ∈ chains r A (q + 2) :=
        Submodule.sub_mem _
          (vx_mul_mem (A := {u | u ∈ E ∧ r v u}) (hEA (hGE hv)) (fun u hu => ⟨hEA hu.1, hu.2⟩) hc)
          (vx_mul_mem (A := {u | u ∈ E ∧ r v u}) (hEA (hGE (hHG hv')))
            (fun u hu => ⟨hEA hu.1, h1 u hu.1 hu.2⟩) hc)
      have h4 : vx v * a + b + bd (vx v * c - vx v' * c) = vx v' * a + b := by
        rw [map_sub, bd_vx_mul, bd_vx_mul, hca]
        abel
      have h5 : vx v' * a + b ∈ chains r ((W : Set V) ∪ H) (q + 1) := by
        refine Submodule.add_mem _ (vx_mul_mem (Or.inr hv') ?_ ha)
          (chains_mono (by exact fun u hu => hdrop u hu.1 hu.2) hb)
        rintro u ⟨hu, hvu⟩
        refine ⟨hdrop u hu ?_, h1 u (hE u hu) hvu⟩
        rintro rfl
        exact hi _ hvu
      obtain ⟨c', hc', h6⟩ := ih hW' (vx v' * a + b) h5
        (by rw [← h4, map_add, h0, bd_bd, add_zero])
      refine ⟨vx v * c - vx v' * c + c', Submodule.add_mem _ h3 hc', ?_⟩
      rw [map_add, ← add_assoc, h4]
      exact h6

/-- **The step.** Let `w` be a vertex in `A` and `G ⊆ E ⊆ A`. Suppose
* the link of a vertex outside `G` lies in `G` and is acyclic in degree `q`;
* for a vertex `v` in `G` that is not joined to `w` there is one in `G` that is joined to `w` and
  to all vertices of `E` to which `v` is joined, and the link of `v` in `E` is acyclic in
  degree `q`.
Then `A` is acyclic in degree `q + 1`. -/
theorem acycAt_succ (hs : ∀ u v, r u v → r v u) (hi : ∀ u, ¬ r u u) {E G : Set V} {w : V}
    (hw : w ∈ A) (hEA : E ⊆ A) (hGE : G ⊆ E)
    (h1 : ∀ v ∈ A, v ∉ G → (∀ u ∈ A, r v u → u ∈ G) ∧ AcycAt r {u | u ∈ A ∧ r v u} q)
    (h2 : ∀ v ∈ G, ¬ r w v → ∃ v' ∈ G, r w v' ∧ (∀ u ∈ E, r v u → r v' u) ∧
      AcycAt r {u | u ∈ E ∧ r v u} q) : AcycAt r A (q + 1) := by
  intro z hz h0
  obtain ⟨c₁, hc₁, h3⟩ := clear_outside hs hi (hGE.trans hEA) h1 hz h0
  have h4 : bd (z + bd c₁) = 0 := by rw [map_add, h0, bd_bd, add_zero]
  obtain ⟨c₂, hc₂, h5⟩ := replace_outside (A := A) (H := {v | v ∈ G ∧ r w v}) hs hi hEA hGE
    (fun v hv => hv.1) (fun v hv hv' => by
      obtain ⟨v', h6, h7, h8, h9⟩ := h2 v hv fun h => hv' ⟨hv, h⟩
      exact ⟨v', ⟨h6, h7⟩, h8, h9⟩) h3 h4
  have h6 : bd (z + bd c₁ + bd c₂) = 0 := by rw [map_add, h4, bd_bd, add_zero]
  refine ⟨vx w * (z + bd c₁ + bd c₂) - c₁ - c₂, Submodule.sub_mem _ (Submodule.sub_mem _
    (vx_mul_mem hw (by exact fun u hu => ⟨hEA (hGE hu.1), hu.2⟩) h5) hc₁) hc₂, ?_⟩
  rw [map_sub, map_sub, bd_vx_mul, h6, mul_zero, sub_zero]
  abel

/-! ## Isomorphisms -/

/-- A map of the vertices acts on the exterior algebra. -/
noncomputable def mp (f : V → V') : Ext V →ₐ[ℤ] Ext V' :=
  ExteriorAlgebra.map (Finsupp.lmapDomain ℤ ℤ f)

lemma mp_vx (f : V → V') (v : V) : mp f (vx v) = vx (f v) := by
  rw [mp, vx, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vx]

lemma mp_wedge (f : V → V') (l : List V) : mp f (wedge l) = wedge (l.map f) := by
  induction l with
  | nil => rw [List.map_nil, wedge_nil, wedge_nil, map_one]
  | cons a l ih => rw [wedge_cons, map_mul, mp_vx, ih, List.map_cons, wedge_cons]

lemma mp_mem {r' : V' → V' → Prop} {A' : Set V'} (f : V → V') (hA : ∀ v ∈ A, f v ∈ A')
    (hr : ∀ u v, r u v → r' (f u) (f v)) {x : Ext V} (hx : x ∈ chains r A q) :
    mp f x ∈ chains r' A' q := by
  refine chains_induction (p := fun x => mp f x ∈ chains r' A' q) ?_ ?_ ?_ ?_ hx
  · intro l h1 h2 h3
    rw [mp_wedge]
    refine wedge_mem (by simp [h1]) ?_ (List.pairwise_map.2 (h3.imp fun h => hr _ _ h))
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hA u (h2 u hu)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

lemma bd_mp (f : V → V') {x : Ext V} (hx : x ∈ chains r A q) : bd (mp f x) = mp f (bd x) := by
  refine chains_induction (p := fun x => bd (mp f x) = mp f (bd x)) ?_ ?_ ?_ ?_ hx
  · rintro l - - -
    induction l with
    | nil => rw [wedge_nil, map_one, bd_one, bd_one, map_zero]
    | cons a l ih => rw [wedge_cons, map_mul, mp_vx, bd_vx_mul, bd_vx_mul, ih, map_sub, map_mul,
        mp_vx]
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro n x hx
    simp only [map_zsmul, hx]

lemma mp_mp (f : V → V') (g : V' → V) (hfg : ∀ v, g (f v) = v) {x : Ext V}
    (hx : x ∈ chains r A q) : mp g (mp f x) = x := by
  refine chains_induction (p := fun x => mp g (mp f x) = x) ?_ ?_ ?_ ?_ hx
  · intro l _ _ _
    rw [mp_wedge, mp_wedge, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun v _ => hfg v
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro n x hx
    simp only [map_zsmul, hx]

/-- The property is invariant under isomorphisms. -/
theorem AcycAt.image {r' : V' → V' → Prop} {A' : Set V'} (h : AcycAt r A q) (f : V → V')
    (g : V' → V) (hgf : ∀ v, f (g v) = v) (hf : ∀ v ∈ A, f v ∈ A') (hg : ∀ v ∈ A', g v ∈ A)
    (hrf : ∀ u v, r u v → r' (f u) (f v)) (hrg : ∀ u v, r' u v → r (g u) (g v)) :
    AcycAt r' A' q := by
  intro z hz h0
  obtain ⟨c, hc, h1⟩ := h (mp g z) (mp_mem g hg hrg hz) (by rw [bd_mp g hz, h0, map_zero])
  exact ⟨mp f c, mp_mem f hf hrf hc, by rw [bd_mp f hc, h1, mp_mp g f hgf hz]⟩

end BieriCentre.Cliques

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Tactic
public import FreeActionsGeometricDimension.FixedPrice.Graph

/-!
# The rank of the group of a row system

Theorem 7.1 of *A group without fixed price* (OpenAI, 5 October 2026), `RankBound` in `Statement.lean`:
a row system with as many rows as columns that expands and has few bad rows gives a group that needs more than
`α |V| / 100` generators.

The proof follows the plan of the one in that paper, with another choice of the set `S`, another end and another
form of the Greendlinger lemma.  The subgroup that the columns in `S` generate does not occur; the letters outside
`S` are read as edges of the Cayley graph instead (`Exterior.lean`).

The proof takes a labelled graph with the least number of edges
(`Graph.lean`) for a supposed small set of generators, and a set `S` of less than `28 α |V|` columns that contains
the columns of all bad rows, the labels near the branching vertices, and enough rows, such that each other
row has at least 91 columns outside `S`.  For a column `j` outside `S` one looks at a shortest closed path
whose value is the generator `j`.  By `exists_shortcut`, which rests on the Greendlinger lemma, either the path
has a long part that can be replaced by at most twelve edges, and the graph was not the smallest one, or `j` is
the label of an edge that is not needed for the connection of the graph.  There are too few such edges.

`rankBound_union` is the same bound for the disjoint union of several row systems with `|V|` columns each: the
group needs more than `α |κ| |V| / 100` generators, if there are `|κ|` systems.  This group is the free product of
the groups of the single systems, so this could also be deduced from the theorem of Grushko and Neumann.  Here it
comes from the same proof, because the set `S` can be chosen for each system by itself.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

/-! ### Colours of the vertices of a graph -/

section Colours

variable {V : Type}

/-- Each edge joins at most two of the parts of a graph. -/
theorem exists_colour (E : Finset (ℕ × V × ℕ)) (P : Finset ℕ) :
    ∃ κ : ℕ → ℕ, (∀ e ∈ E, κ e.1 = κ e.2.2) ∧ P.card ≤ (P.image κ).card + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨id, fun e he => absurd he (Finset.notMem_empty e), ?_⟩
    rw [Finset.image_id]
    exact Nat.le_add_right _ _
  | insert e E he ih =>
    obtain ⟨κ, h1, h2⟩ := ih
    obtain ⟨κ', h3, h4⟩ : ∃ κ' : ℕ → ℕ, (∀ u, κ u = κ e.2.2 → κ' u = κ e.1) ∧
        ∀ u, κ u ≠ κ e.2.2 → κ' u = κ u :=
      ⟨fun u => if κ u = κ e.2.2 then κ e.1 else κ u, fun u h => ite_eq_left h, fun u h => ite_eq_right h⟩
    refine ⟨κ', fun e' he' => ?_, ?_⟩
    · rcases Finset.mem_insert.1 he' with h | h
      · rw [h, h3 e.2.2 rfl]
        by_cases h5 : κ e.1 = κ e.2.2
        · exact h3 _ h5
        · exact h4 _ h5
      · have h5 := h1 e' h
        by_cases h6 : κ e'.2.2 = κ e.2.2
        · rw [h3 _ h6, h3 _ (h5.trans h6)]
        · rw [h4 _ h6, h4 _ fun h7 => h6 (h5.symm.trans h7), h5]
    · have h5 : P.image κ ⊆ insert (κ e.2.2) (P.image κ') := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
        by_cases h6 : κ u = κ e.2.2
        · exact Finset.mem_insert.2 (Or.inl h6)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨u, hu, h4 u h6⟩))
      have h6 := (Finset.card_le_card h5).trans (Finset.card_insert_le _ _)
      rw [Finset.card_insert_of_notMem he]
      omega

theorem colour_path {E : Finset (ℕ × V × ℕ)} {κ : ℕ → ℕ} (h : ∀ e ∈ E, κ e.1 = κ e.2.2) :
    ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ), IsPath E p l q → κ p = κ q
  | [], _, _, hp => congrArg κ hp
  | d :: l, p, q, hp => by
    obtain ⟨h1, h2, h3⟩ := isPath_cons.1 hp
    rw [← colour_path h l _ _ h3, ← h2]
    obtain ⟨e, s⟩ := d
    cases s
    · exact (h e h1).symm
    · exact h e h1

end Colours

/-! ### Shortest paths -/

section Shortest

variable {V G : Type} [Group G] {x : V → G} {E : Finset (ℕ × V × ℕ)} {p q : ℕ} {g : G}

theorem Reach.exists_shortest (h : Reach x E p g q) : ∃ l, IsPath E p l q ∧
    val x (l.map lb) = g ∧
      ∀ l', IsPath E p l' q → val x (l'.map lb) = g → l.length ≤ l'.length := by
  classical
  have hex : ∃ n : ℕ, ∃ l, IsPath E p l q ∧ val x (l.map lb) = g ∧ l.length = n := by
    obtain ⟨l, h1, h2⟩ := h
    exact ⟨_, l, h1, h2, rfl⟩
  obtain ⟨l, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨l, h1, h2, fun l' h4 h5 => ?_⟩
  rw [h3]
  exact Nat.find_min' hex ⟨l', h4, h5, rfl⟩

/-- A shortest path has no closed part with the value `1`. -/
theorem no_loop {l u m u' : List ((ℕ × V × ℕ) × Bool)}
    (hmin : ∀ l', IsPath E p l' q → val x (l'.map lb) = val x (l.map lb) → l.length ≤ l'.length)
    (hp : IsPath E p l q) (hl : l = u ++ (m ++ u')) (hv : val x (m.map lb) = 1)
    (hc : ∀ r r', IsPath E r m r' → r = r') : m = [] := by
  rw [hl] at hp
  obtain ⟨r, h1, h2⟩ := (isPath_append _ _ _ _).1 hp
  obtain ⟨r', h3, h4⟩ := (isPath_append _ _ _ _).1 h2
  rw [← hc r r' h3] at h4
  have h5 := hmin (u ++ u') ((isPath_append _ _ _ _).2 ⟨r, h1, h4⟩) (by
    rw [hl]
    simp only [List.map_append, val_append, hv, one_mul])
  rw [hl] at h5
  simp only [List.length_append] at h5
  exact List.length_eq_zero_iff.1 (by omega)

theorem chain_of_forall {β : Type*} (R : β → β → Prop) : ∀ l : List β,
    (∀ u a a' u', l = u ++ a :: a' :: u' → R a a') → l.IsChain R
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: a' :: l, h => List.isChain_cons_cons.2 ⟨h [] a a' l rfl,
      chain_of_forall R (a' :: l) fun u y y' u' e => h (a :: u) y y' u' (by
        rw [e, List.cons_append])⟩

/-- A list of edges whose word has a given letter at a given place. -/
theorem split_map_lb {l : List ((ℕ × V × ℕ) × Bool)} {u u' : List (V × Bool)} {a : V × Bool}
    (h : l.map lb = u ++ a :: u') :
    ∃ (L : List ((ℕ × V × ℕ) × Bool)) (d : (ℕ × V × ℕ) × Bool) (L' : List ((ℕ × V × ℕ) × Bool)),
      l = L ++ d :: L' ∧ L.map lb = u ∧ lb d = a ∧ L'.map lb = u' := by
  obtain ⟨L, r, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
  obtain ⟨d, L', h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
  exact ⟨L, d, L', by rw [h1, h4], h2, h5, h6⟩

end Shortest

/-! ### The columns outside `S` -/

section Columns

variable {V T : Type} [DecidableEq V] {c : T → Fin 100 → V} {E : Finset (ℕ × V × ℕ)} {P : Finset ℕ}
  {b : ℕ} {S : Set V}

/-- The property of the labels near the branching vertices, see `Least.exists_near`. -/
def NearIn (E : Finset (ℕ × V × ℕ)) (S : Set V) : Prop :=
  ∀ (d : (ℕ × V × ℕ) × Bool) (A : List ((ℕ × V × ℕ) × Bool)) (q : ℕ), d.1 ∈ E →
    (lb d).1 ∉ S → A.length ≤ 12 → IsPath E (den d) A q →
    (d :: A).IsChain (fun a a' => a' ≠ rv a) → Thin E d A

/-- For each `j` outside `S` there is an edge with the label `j` whose ends are joined with a given vertex by
paths with labels in `S`. -/
theorem Least.exists_edge (M : Least (gen c) b P E) (hS : Saturated c S) (hN : NearIn E S) {p₀ : ℕ}
    (hp₀ : p₀ ∈ P) {j : V} (hj : j ∉ S) : ∃ e ∈ E, e.2.1 = j ∧ ∃ L L', IsPath E p₀ L e.1 ∧
      IsPath E e.2.2 L' p₀ ∧ (∀ y ∈ L, (lb y).1 ∈ S) ∧ ∀ y ∈ L', (lb y).1 ∈ S := by
  obtain ⟨l, hp, hv, hmin⟩ := (M.ok.conn p₀ hp₀ p₀ hp₀ (gen c j)).exists_shortest
  rw [← hv] at hmin
  have hedge : ∀ y ∈ l, y.1 ∈ E := IsPath.mem_edges _ _ _ hp
  -- the word is reduced outside `S`
  have hred : FreeGroup.IsReduced (Lam (gen c) S 1 (l.map lb)) := by
    refine Lam_reduced (gen c) _ 1 fun u a R u' h1 hR ha hRv => ?_
    obtain ⟨L, d, r, e1, -, e2, e3⟩ := split_map_lb h1
    obtain ⟨LR, d', L', e4, e5, e6, -⟩ := split_map_lb e3
    have hl : l = L ++ ((d :: (LR ++ [d'])) ++ L') := by
      rw [e1, e4]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hval : val (gen c) ((d :: (LR ++ [d'])).map lb) = 1 := by
      rw [List.map_cons, List.map_append, List.map_cons, List.map_nil, val_cons, val_append,
        val_cons, val_nil, e5, e2, e6, hRv, stp_bar, one_mul, mul_one, mul_inv_cancel]
    by_cases hdd : d'.1 = d.1
    · have h2 : d' = rv d := eq_rv hdd (by rw [e6, e2])
      refine List.cons_ne_nil _ _ (no_loop hmin hp hl hval fun r r' h3 => ?_)
      obtain ⟨-, h4, h5⟩ := isPath_cons.1 h3
      obtain ⟨m, -, h6⟩ := (isPath_append _ _ _ _).1 h5
      have h7 : den d' = r' := h6.2.2
      rw [← h4, ← h7, h2, den_rv]
    · rw [hl] at hp
      obtain ⟨r₀, -, h3⟩ := (isPath_append _ _ _ _).1 hp
      obtain ⟨r₁, h4, -⟩ := (isPath_append _ _ _ _).1 h3
      have h5 := isPath_cons.1 h4
      have h6 : r₀ ∈ P := by
        rw [← h5.2.1]
        exact M.ok.dst_mem h5.1
      refine M.once (l₁ := []) h6 h4 hval (fun y hy => absurd hy List.not_mem_nil) ?_
      intro y hy h7
      rcases List.mem_append.1 hy with h8 | h8
      · refine ha ?_
        have h9 : (lb y).1 = a.1 := by
          rw [← e2]
          exact congrArg (fun e : ℕ × V × ℕ => e.2.1) h7
        rw [← h9]
        refine hR (lb y) ?_
        rw [← e5]
        exact List.mem_map_of_mem h8
      · rw [List.mem_singleton.1 h8] at h7
        exact hdd h7
  rcases exists_shortcut hS hj hv hred with hL | ⟨w₁, l₁, w₂, l₂, w₃, ζ, hw, n1, n2, m1, m2, hlen,
      hζ, hζv⟩
  · -- the path has only one edge outside `S`
    obtain ⟨u, a, u', h1, h2, h3, h4, h5⟩ := Lam_split (gen c) (l.map lb) 1 [] [] _ hL
    obtain ⟨-, -, h6, h7⟩ := eLet_spec (gen c) h3 h4
    obtain ⟨L, d, L', e1, e2, e3, e4⟩ := split_map_lb h1
    obtain ⟨e, s⟩ := d
    have hs : s = true := by
      have h8 : (lb (e, s) : V × Bool).2 = a.2 := by rw [e3]
      exact h8.trans h7.symm
    have hj' : e.2.1 = j := by
      have h8 : (lb (e, s) : V × Bool).1 = a.1 := by rw [e3]
      exact h8.trans (Option.some.inj h6).symm
    subst hs
    rw [e1] at hp
    obtain ⟨m, k1, k2⟩ := (isPath_append _ _ _ _).1 hp
    obtain ⟨k3, k4, k5⟩ := isPath_cons.1 k2
    rw [← k4] at k1
    refine ⟨e, k3, hj', L, L', k1, k5, fun y hy => ?_, fun y hy => ?_⟩
    · refine forall_of_ext (ext_of_Lam (gen c) h2) (lb y) ?_
      rw [← e2]
      exact List.mem_map_of_mem hy
    · refine forall_of_ext (ext_of_Lam (gen c) h5) (lb y) ?_
      rw [← e4]
      exact List.mem_map_of_mem hy
  · -- the path has a long part that can be replaced
    exfalso
    obtain ⟨L, d, r, e1, -, e2, e3⟩ := split_map_lb hw
    obtain ⟨L₂, d', L₃, e4, e5, e6, -⟩ := split_map_lb e3
    have hl : l = L ++ ((d :: (L₂ ++ [d'])) ++ L₃) := by
      rw [e1, e4]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨A, hA⟩ : ∃ A, A = L₂.take 12 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = L₂.drop 12 ++ [d'] := ⟨_, rfl⟩
    have hAB : L₂ ++ [d'] = A ++ B := by
      rw [hA, hB, ← List.append_assoc, List.take_append_drop]
    have hAlen : A.length = 12 := by
      have h1 := congrArg List.length e5
      rw [List.length_map] at h1
      rw [hA, List.length_take]
      omega
    have hAL : ∀ y ∈ A, y ∈ L₂ := by
      intro y hy
      rw [hA] at hy
      exact List.mem_of_mem_take hy
    have hpath : IsPath E (dst d) (d :: (A ++ B)) (den d') := by
      have h1 := hp
      rw [hl] at h1
      obtain ⟨r₀, -, h3⟩ := (isPath_append _ _ _ _).1 h1
      obtain ⟨r₁, h4, -⟩ := (isPath_append _ _ _ _).1 h3
      have h5 := isPath_cons.1 h4
      obtain ⟨m, -, h6⟩ := (isPath_append _ _ _ _).1 h5.2.2
      have h7 : den d' = r₁ := h6.2.2
      rw [← hAB, h7, h5.2.1]
      exact h4
    have hd : d.1 ∈ E := (isPath_cons.1 hpath).1
    have hd' : d'.1 ∈ E := hedge d' (by
      rw [hl]
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
    have hlab : ∀ {y z : (ℕ × V × ℕ) × Bool}, y.1 = z.1 → (lb y).1 = (lb z).1 :=
      fun h => congrArg (fun e : ℕ × V × ℕ => e.2.1) h
    have h1 : ∀ y ∈ A ++ B, y.1 ≠ d.1 := by
      intro y hy h2
      rw [← hAB] at hy
      refine m1 (lb y) ?_ (by rw [← e2]; exact hlab h2)
      have h3 := List.mem_map_of_mem (f := lb) hy
      rwa [List.map_append, e5, List.map_cons, List.map_nil, e6] at h3
    have h2 : ∀ y ∈ d :: A, y.1 ≠ d'.1 := by
      intro y hy h3
      refine m2 (lb y) ?_ (by rw [← e6]; exact hlab h3)
      rcases List.mem_cons.1 hy with h4 | h4
      · rw [h4, e2]
        exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        rw [← e5]
        exact List.mem_map_of_mem (hAL y h4)
    have hchain : (d :: A).IsChain (fun a a' => a' ≠ rv a) := by
      refine chain_of_forall _ _ fun u a a' u' h3 h4 => ?_
      have hl' : l = (L ++ u) ++ ([a, a'] ++ (u' ++ (B ++ L₃))) := by
        rw [hl, hAB]
        have h5 : (d :: (A ++ B)) ++ L₃ = (d :: A) ++ (B ++ L₃) := by
          rw [List.cons_append, List.append_assoc, List.cons_append]
        rw [h5, h3]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine List.cons_ne_nil a [a'] (no_loop hmin hp hl' ?_ fun r₀ r₁ h5 => ?_)
      · have h6 : lb a' = bar (lb a) := congrArg lb h4
        rw [List.map_cons, List.map_cons, List.map_nil, val_cons, val_cons, val_nil, h6, stp_bar,
          mul_one, mul_inv_cancel]
      · obtain ⟨-, h6, -, -, h7⟩ := h5
        have h8 : den a' = r₁ := h7
        rw [← h6, ← h8, h4, den_rv]
    obtain ⟨-, -, hpA⟩ := isPath_cons.1 hpath
    obtain ⟨m, hpA, -⟩ := (isPath_append _ _ _ _).1 hpA
    have hT : Thin E d A := hN d A m hd (by rw [e2]; exact n1) hAlen.le hpA hchain
    refine M.cut (ζ := ζ) hpath (by omega) ?_ h1 hT ?_
    · rw [hζv, ← hAB, List.map_cons, List.map_append, List.map_cons, List.map_nil, e5, e2, e6]
    · intro y hy
      rw [← dst_rv]
      exact Thin.avoid (z := rv d') hd' A d hT (h2 d List.mem_cons_self).symm
        (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) y hy

/-- There are at most `b` columns outside `S`. -/
theorem Least.card_outside_le (M : Least (gen c) b P E) (hS : Saturated c S) (hN : NearIn E S)
    (U : Finset V) (hU : ∀ v ∈ U, v ∉ S) : U.card ≤ b := by
  obtain ⟨p₀, hp₀⟩ := M.ok.ne
  have h : ∀ j : V, ∃ e : ℕ × V × ℕ, j ∈ U → e ∈ E ∧ e.2.1 = j ∧ ∃ L L', IsPath E p₀ L e.1 ∧
      IsPath E e.2.2 L' p₀ ∧ (∀ y ∈ L, (lb y).1 ∈ S) ∧ ∀ y ∈ L', (lb y).1 ∈ S := by
    intro j
    by_cases hj : j ∈ U
    · obtain ⟨e, h1, h2⟩ := M.exists_edge hS hN hp₀ (hU j hj)
      exact ⟨e, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, j, 0), fun h1 => absurd h1 hj⟩
  choose f hf using h
  have hsub : U.image f ⊆ E := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    exact (hf j hj).1
  have hinj : (U.image f).card = U.card := by
    refine Finset.card_image_of_injOn fun j hj j' hj' h1 => ?_
    exact (hf j (Finset.mem_coe.1 hj)).2.1.symm.trans
      ((congrArg (fun e : ℕ × V × ℕ => e.2.1) h1).trans (hf j' (Finset.mem_coe.1 hj')).2.1)
  obtain ⟨κ, h1, h2⟩ := exists_colour (E \ U.image f) P
  have hpath : ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ), IsPath E p l q →
      (∀ y ∈ l, (lb y).1 ∈ S) → κ p = κ q := by
    intro l p q hp hl
    refine colour_path h1 l p q (IsPath.mono l p q hp fun y hy => ?_)
    refine Finset.mem_sdiff.2 ⟨IsPath.mem_edges l p q hp y hy, fun h3 => ?_⟩
    obtain ⟨j, hj, h4⟩ := Finset.mem_image.1 h3
    refine hU j hj ?_
    have h5 : (lb y).1 = j :=
      (congrArg (fun e : ℕ × V × ℕ => e.2.1) h4).symm.trans (hf j hj).2.1
    rw [← h5]
    exact hl y hy
  have hall : ∀ e ∈ E, κ e.1 = κ e.2.2 := by
    intro e he
    by_cases h3 : e ∈ U.image f
    · obtain ⟨j, hj, h4⟩ := Finset.mem_image.1 h3
      obtain ⟨-, -, L, L', k1, k2, k3, k4⟩ := hf j hj
      rw [h4] at k1 k2
      rw [← hpath L _ _ k1 k3, hpath L' _ _ k2 k4]
    · exact h1 e (Finset.mem_sdiff.2 ⟨he, h3⟩)
  have hone : (P.image κ).card ≤ 1 := by
    have h3 : P.image κ ⊆ {κ p₀} := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨l, h4, -⟩ := M.ok.conn p hp p₀ hp₀ 1
      exact Finset.mem_singleton.2 (colour_path hall l _ _ h4)
    have h4 := Finset.card_le_card h3
    rwa [Finset.card_singleton] at h4
  have h3 := Finset.card_sdiff_add_card_eq_card hsub
  have h4 := M.ok.card
  omega

end Columns

/-! ### What the graph gives -/

section Core

variable {V T : Type}

/-- For a generating set `S` there is a small set `S₁` of columns such that a saturated set that contains `S₁` has
at least `|V| - |S|` elements. -/
theorem exists_core [Finite V] (c : T → Fin 100 → V) (S : Finset (RowGroup c))
    (hgen : Subgroup.closure (S : Set (RowGroup c)) = ⊤) :
    ∃ S₁ : Finset V, S₁.card ≤ 72 * S.card ∧ ∀ Z : Finset V, S₁ ⊆ Z →
      Saturated c (Z : Set V) → Nat.card V ≤ Z.card + S.card := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  have hx : ∀ g : RowGroup c, ∃ w, val (gen c) w = g := by
    intro g
    obtain ⟨F, hF⟩ := PresentedGroup.mk_surjective (Set.range (rowWord c)) g
    obtain ⟨w, hw⟩ := exists_mk_eq F
    refine ⟨w, ?_⟩
    rw [val_gen, hw]
    exact hF
  obtain ⟨P₀, E₀, hok⟩ := exists_ok hx S hgen
  obtain ⟨P, E, M⟩ := hok.exists_least
  obtain ⟨S₁, hS₁, hnear⟩ := M.exists_near
  refine ⟨S₁, hS₁, fun Z hZ hsat => ?_⟩
  have hN : NearIn E (Z : Set V) := by
    intro d A q hd hl
    refine hnear d A q hd fun h3 => hl ?_
    exact Finset.mem_coe.2 (hZ h3)
  have h3 := M.card_outside_le hsat hN Zᶜ fun v hv => by
    rw [Finset.mem_coe]
    exact Finset.mem_compl.1 hv
  have h4 := Finset.card_add_card_compl Z
  rw [← Nat.card_eq_fintype_card] at h4
  omega

/-- The same as `Saturated`, with the columns outside `Z` counted by their places in the row. -/
def GoodSet (c : T → Fin 100 → V) (Z : Finset V) : Prop :=
  ∀ t, (∃ i, c t i ∉ Z) → ¬ IsBad c t ∧ 91 ≤ {i | c t i ∉ Z}.ncard

theorem GoodSet.saturated {c : T → Fin 100 → V} {Z : Finset V} (h : GoodSet c Z) :
    Saturated c (Z : Set V) := by
  classical
  rintro t ⟨i, hi⟩
  obtain ⟨h1, h2⟩ := h t ⟨i, fun h3 => hi (Finset.mem_coe.2 h3)⟩
  have hinj : Function.Injective (c t) := by
    by_contra h3
    exact h1 (Or.inl h3)
  refine ⟨h1, h2.trans ?_⟩
  have h3 : c t '' {i | c t i ∉ Z} ⊆ ((ext (Z : Set V) (rowL c t)).toFinset : Set V) := by
    rintro v ⟨i, hi, rfl⟩
    refine Finset.mem_coe.2 (List.mem_toFinset.2 ?_)
    have h4 : (c t i, true) ∈ rowL c t :=
      List.mem_map_of_mem (f := fun v => (v, true)) (List.mem_ofFn.2 ⟨i, rfl⟩)
    exact mem_ext (S := (Z : Set V)) h4 fun h5 => hi (Finset.mem_coe.1 h5)
  have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ hinj] at h4
  exact h4.trans (List.toFinset_card_le _)

/-- The columns of the bad rows. -/
theorem exists_bad_columns [Finite V] [Finite T] (c : T → Fin 100 → V) :
    ∃ B : Finset V, (∀ t i, IsBad c t → c t i ∈ B) ∧ B.card ≤ 100 * badCount c := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  obtain ⟨R, hR⟩ : ∃ R : Finset T, (R : Set T) = {t | IsBad c t} :=
    ⟨(Set.toFinite {t | IsBad c t}).toFinset, Set.Finite.coe_toFinset _⟩
  have hR' : ∀ t, t ∈ R ↔ IsBad c t := fun t => Finset.mem_coe.symm.trans (Set.ext_iff.1 hR t)
  refine ⟨R.biUnion fun t => Finset.univ.image (c t), fun t i ht => ?_, ?_⟩
  · exact Finset.mem_biUnion.2 ⟨t, (hR' t).2 ht, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ 100 fun t _ => ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      simp
    · rw [badCount, ← hR, Set.ncard_coe_finset]
      omega

/-- In a row system that expands, a small set that contains the columns of all bad rows lies in a good set that
is at most 16 times as large. -/
theorem exists_goodSet [Finite V] [Finite T] {c : T → Fin 100 → V} {α : ℝ}
    (hn : 1 ≤ α * Nat.card V) (hexp : Expands α c) (S₀ : Finset V)
    (hbad : ∀ t i, IsBad c t → c t i ∈ S₀) (hc : (S₀.card : ℝ) ≤ 3 * (α * Nat.card V)) :
    ∃ Z, S₀ ⊆ Z ∧ Z.card ≤ 16 * S₀.card ∧ GoodSet c Z := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  obtain ⟨cols, hcols⟩ : ∃ cols : T → Finset V, ∀ t, cols t = Finset.univ.image (c t) :=
    ⟨_, fun _ => rfl⟩
  have hmem : ∀ t v, v ∈ cols t ↔ ∃ i, c t i = v := by
    intro t v
    rw [hcols, Finset.mem_image]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩⟩
  have hexp' : ∀ F : Finset T, F.Nonempty → (F.card : ℝ) ≤ α * Nat.card V →
      96 * F.card < (F.biUnion cols).card := by
    intro F hF hFc
    have h3 : columns c (F : Set T) = ((F.biUnion cols : Finset V) : Set V) := by
      ext v
      rw [Finset.mem_coe, Finset.mem_biUnion]
      constructor
      · rintro ⟨t, ht, hv⟩
        exact ⟨t, ht, (hmem t v).2 hv⟩
      · rintro ⟨t, ht, hv⟩
        exact ⟨t, ht, (hmem t v).1 hv⟩
    have h4 := hexp (F : Set T) F.finite_toSet (Finset.coe_nonempty.2 hF) (by rw [Set.ncard_coe_finset]; exact hFc)
    rwa [h3, Set.ncard_coe_finset, Set.ncard_coe_finset] at h4
  -- a largest set of rows with few new columns
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun F : Finset T => (F.card : ℝ) ≤ α * Nat.card V ∧
      (S₀ ∪ F.biUnion cols).card ≤ S₀.card + 90 * F.card) Finset.card ⟨∅, by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Finset.card_empty, Nat.cast_zero]
          linarith
        · rw [Finset.biUnion_empty, Finset.union_empty]
          exact Nat.le_add_right _ _⟩
  obtain ⟨-, hF1, hF2⟩ := Finset.mem_filter.1 hF
  have hF3 : 6 * F.card ≤ S₀.card := by
    rcases Finset.eq_empty_or_nonempty F with h3 | h3
    · rw [h3, Finset.card_empty]
      exact Nat.zero_le _
    · have h4 := hexp' F h3 hF1
      have h5 := Finset.card_le_card (Finset.subset_union_right (s₁ := S₀) (s₂ := F.biUnion cols))
      omega
  have hF4 : ((F.card + 1 : ℕ) : ℝ) ≤ α * Nat.card V := by
    rcases Nat.eq_zero_or_pos F.card with h7 | h7
    · rw [h7, zero_add, Nat.cast_one]
      exact hn
    · have h8 : (1 : ℝ) ≤ F.card := by exact_mod_cast h7
      have h9 : 6 * (F.card : ℝ) ≤ S₀.card := by exact_mod_cast hF3
      push_cast
      linarith
  refine ⟨S₀ ∪ F.biUnion cols, Finset.subset_union_left, by omega, ?_⟩
  rintro t ⟨i, hi⟩
  constructor
  · exact fun hbt => hi (Finset.mem_union_left _ (hbad t i hbt))
  · by_contra hlt
    have htF : t ∉ F := fun ht => hi (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨t, ht, (hmem t _).2 ⟨i, rfl⟩⟩))
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 100), (I : Set (Fin 100)) =
        {i | c t i ∉ S₀ ∪ F.biUnion cols} :=
      ⟨(Set.toFinite {i | c t i ∉ S₀ ∪ F.biUnion cols}).toFinset, Set.Finite.coe_toFinset _⟩
    rw [← hI, Set.ncard_coe_finset] at hlt
    have h3 : S₀ ∪ (insert t F).biUnion cols ⊆ (S₀ ∪ F.biUnion cols) ∪ I.image (c t) := by
      intro v hv
      by_cases hvZ : v ∈ S₀ ∪ F.biUnion cols
      · exact Finset.mem_union_left _ hvZ
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.1 hv with h4 | h4
        · exact absurd (Finset.mem_union_left _ h4) hvZ
        · obtain ⟨t', ht', hv'⟩ := Finset.mem_biUnion.1 h4
          rcases Finset.mem_insert.1 ht' with h5 | h5
          · rw [h5] at hv'
            obtain ⟨i', hi'⟩ := (hmem t v).1 hv'
            refine Finset.mem_image.2 ⟨i', ?_, hi'⟩
            rw [← Finset.mem_coe, hI]
            change c t i' ∉ S₀ ∪ F.biUnion cols
            rw [hi']
            exact hvZ
          · exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t', h5, hv'⟩)) hvZ
    have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 : (I.image (c t)).card ≤ I.card := Finset.card_image_le
    have h6 := hmax (insert t F) (by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem htF]
        exact hF4
      · rw [Finset.card_insert_of_notMem htF]
        omega)
    rw [Finset.card_insert_of_notMem htF] at h6
    omega

end Core

/-! ### One row system -/

/-- **Theorem 7.1** of *A group without fixed price*. -/
theorem rankBound : RankBound := by
  intro V T _ _ c α _ _ h1 h2 hbad hexp S hgen
  classical
  by_contra hcon
  have hSc : (S.card : ℝ) ≤ α * Nat.card V / 100 := not_lt.1 hcon
  obtain ⟨S₁, hS₁, hcore⟩ := exists_core c S hgen
  obtain ⟨B, hB, hBc⟩ := exists_bad_columns c
  have r1 : ((S₁ ∪ B).card : ℝ) ≤ 72 * S.card + 100 * badCount c := by
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add hS₁ hBc)
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := exists_goodSet h2 hexp (S₁ ∪ B)
    (fun t i ht => Finset.mem_union_right _ (hB t i ht)) (by linarith)
  have r2 : (Z.card : ℝ) ≤ 16 * (S₁ ∪ B).card := by exact_mod_cast hZ2
  have r3 : (Nat.card V : ℝ) ≤ Z.card + S.card := by
    exact_mod_cast hcore Z (Finset.subset_union_left.trans hZ1) hZ3.saturated
  have r4 : (0 : ℝ) ≤ Nat.card V := Nat.cast_nonneg _
  have r5 : α * Nat.card V ≤ 1 / 200 * Nat.card V := mul_le_mul_of_nonneg_right h1.le r4
  linarith

/-! ### Several row systems at once -/

section Union

variable {κ V T : Type}

/-- The disjoint union of the row systems `c k`. -/
def unionRows (c : κ → T → Fin 100 → V) (q : κ × T) (i : Fin 100) : κ × V :=
  (q.1, c q.1 q.2 i)

theorem IsBad.of_union {c : κ → T → Fin 100 → V} {k : κ} {t : T}
    (h : IsBad (unionRows c) (k, t)) : IsBad (c k) t := by
  rcases h with h | ⟨⟨k', t'⟩, hne, x, y, hxy, ⟨i, hi⟩, ⟨j, hj⟩, ⟨i', hi'⟩, ⟨j', hj'⟩⟩
  · exact Or.inl fun h1 => h fun i j h2 => h1 (congrArg Prod.snd h2)
  · have e1 : k' = k := (congrArg Prod.fst hi').trans (congrArg Prod.fst hi).symm
    subst e1
    refine Or.inr ⟨t', fun h1 => hne (by rw [h1]), x.2, y.2, fun h1 => hxy (Prod.ext ?_ h1),
      ⟨i, congrArg Prod.snd hi⟩, ⟨j, congrArg Prod.snd hj⟩, ⟨i', congrArg Prod.snd hi'⟩,
      ⟨j', congrArg Prod.snd hj'⟩⟩
    have e2 : k' = x.1 := congrArg Prod.fst hi
    have e3 : k' = y.1 := congrArg Prod.fst hj
    exact e2.symm.trans e3

theorem GoodSet.union {c : κ → T → Fin 100 → V} {Z : κ → Finset V} (h : ∀ k, GoodSet (c k) (Z k))
    {Z' : Finset (κ × V)} (hZ : ∀ k v, (k, v) ∈ Z' ↔ v ∈ Z k) : GoodSet (unionRows c) Z' := by
  rintro ⟨k, t⟩ ⟨i, hi⟩
  obtain ⟨h1, h2⟩ := h k t ⟨i, fun h3 => hi ((hZ k _).2 h3)⟩
  refine ⟨fun h3 => h1 h3.of_union, h2.trans (le_of_eq ?_)⟩
  refine congrArg Set.ncard (Set.ext fun i' => ?_)
  exact not_congr (hZ k (c k t i')).symm

theorem card_eq_sum_fibres [Fintype κ] [Fintype V] [DecidableEq κ] [DecidableEq V]
    (Z : Finset (κ × V)) : Z.card = ∑ k, (Finset.univ.filter fun v => (k, v) ∈ Z).card := by
  have h : (Finset.univ.filter fun q : κ × V => q ∈ Z) = Z := by
    ext q
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ q)
  have h1 : Z.card = ∑ q : κ × V, if q ∈ Z then 1 else 0 := by
    rw [← Finset.card_filter, h]
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => (Finset.card_filter _ _).symm

end Union

/-- The rank bound for several row systems with the same number of columns: the group of their disjoint union
needs more than `α |κ| |V| / 100` generators. -/
theorem rankBound_union {κ V T : Type} [Finite κ] [Nonempty κ] [Finite V] [Finite T]
    (c : κ → T → Fin 100 → V) {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 200)
    (h2 : 1 ≤ α * Nat.card V) (hbad : ∀ k, 100 * (badCount (c k) : ℝ) ≤ α * Nat.card V)
    (hexp : ∀ k, Expands α (c k)) (S : Finset (RowGroup (unionRows c)))
    (hgen : Subgroup.closure (S : Set (RowGroup (unionRows c))) = ⊤) :
    α * (Nat.card κ * Nat.card V) / 100 < S.card := by
  classical
  letI : Fintype κ := Fintype.ofFinite κ
  letI : Fintype V := Fintype.ofFinite V
  by_contra hcon
  have hSc : (S.card : ℝ) ≤ α * (Nat.card κ * Nat.card V) / 100 := not_lt.1 hcon
  obtain ⟨S₁, hS₁, hcore⟩ := exists_core (unionRows c) S hgen
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Nat.card V := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Nat.card κ := ⟨_, rfl⟩
  rw [← hn] at h2 hSc
  rw [← hm] at hSc
  have hn0 : 0 < n := by
    by_contra h3
    have h4 : 0 ≤ α * -n := mul_nonneg h0.le (by linarith)
    have h5 : α * -n = -(α * n) := by ring
    linarith
  have hm0 : 0 < m := by
    rw [hm]
    exact Nat.cast_pos.2 Nat.card_pos
  obtain ⟨p, hp⟩ : ∃ p : κ → Finset V, ∀ k, p k = Finset.univ.filter fun v => (k, v) ∈ S₁ :=
    ⟨_, fun _ => rfl⟩
  -- the good set of one system; if it has too many special columns, take all of them
  have key : ∀ k, ∃ Z : Finset V, p k ⊆ Z ∧ GoodSet (c k) Z ∧
      α * Z.card ≤ 32 / 200 * (α * n) + (p k).card := by
    intro k
    by_cases hk : ((p k).card : ℝ) ≤ α * n
    · obtain ⟨B, hB, hBc⟩ := exists_bad_columns (c k)
      have r1 : ((p k ∪ B).card : ℝ) ≤ (p k).card + 100 * badCount (c k) := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left hBc _)
      have r2 := hbad k
      rw [← hn] at r2
      obtain ⟨Z, hZ1, hZ2, hZ3⟩ := exists_goodSet (by rw [← hn]; exact h2) (hexp k) (p k ∪ B)
        (fun t i ht => Finset.mem_union_right _ (hB t i ht)) (by rw [← hn]; linarith)
      refine ⟨Z, Finset.subset_union_left.trans hZ1, hZ3, ?_⟩
      have r3 : (Z.card : ℝ) ≤ 16 * (p k ∪ B).card := by exact_mod_cast hZ2
      have r4 : (Z.card : ℝ) ≤ 32 * (α * n) := by linarith
      have r5 : α * Z.card ≤ 1 / 200 * (32 * (α * n)) :=
        mul_le_mul h1.le r4 (Nat.cast_nonneg _) (by norm_num)
      have r6 : (0 : ℝ) ≤ (p k).card := Nat.cast_nonneg _
      linarith
    · refine ⟨Finset.univ, Finset.subset_univ _, fun t ht => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := ht
        exact absurd (Finset.mem_univ _) hi
      · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hn]
        have r1 := not_le.1 hk
        have r2 : 0 < α * n := mul_pos h0 hn0
        linarith
  choose Z hZ1 hZ2 hZ3 using key
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset (κ × V), ∀ k v, (k, v) ∈ Z' ↔ v ∈ Z k :=
    ⟨Finset.univ.filter fun q : κ × V => q.2 ∈ Z q.1, fun k v => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)⟩
  have hsub : S₁ ⊆ Z' := by
    rintro ⟨k, v⟩ hv
    refine (hZ' k v).2 (hZ1 k ?_)
    rw [hp, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, hv⟩
  have h3 := hcore Z' hsub (GoodSet.union hZ2 hZ').saturated
  rw [Nat.card_prod] at h3
  have r1 : m * n ≤ Z'.card + S.card := by
    rw [hm, hn]
    exact_mod_cast h3
  have r2 : (Z'.card : ℝ) = ∑ k, ((Z k).card : ℝ) := by
    rw [card_eq_sum_fibres, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (fun s : Finset V => (s.card : ℝ)) (Finset.ext fun v => ?_)
    rw [Finset.mem_filter, hZ']
    exact and_iff_right (Finset.mem_univ v)
  have r3 : (S₁.card : ℝ) = ∑ k, ((p k).card : ℝ) := by
    rw [card_eq_sum_fibres, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (fun s : Finset V => (s.card : ℝ)) (Finset.ext fun v => ?_)
    simp only [hp, Finset.mem_filter]
  have r4 : (S₁.card : ℝ) ≤ 72 * S.card := by exact_mod_cast hS₁
  have r5 : α * Z'.card ≤ m * (32 / 200 * (α * n)) + S₁.card := by
    rw [r2, r3, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => hZ3 k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← hm]
  have r6 : α * (m * n) ≤ α * (Z'.card + S.card) := mul_le_mul_of_nonneg_left r1 h0.le
  have r7 : α * (S.card : ℝ) ≤ 1 / 200 * S.card :=
    mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg _)
  have r8 : 0 < α * (m * n) := mul_pos h0 (mul_pos hm0 hn0)
  have r9 : m * (32 / 200 * (α * n)) = 32 / 200 * (α * (m * n)) := by ring
  have r10 : α * ((Z'.card : ℝ) + S.card) = α * Z'.card + α * S.card := mul_add _ _ _
  rw [r9] at r5
  rw [r10] at r6
  linarith

end FreeActionsGeometricDimension.FixedPrice

import GroupApproximation.NetworkMemory.Statement

/-!
# A graph that cannot be cut into small pieces has a large piece that cannot be split

`exists_large_piece`: if removing `δ |V|` vertices never leaves only components with at most `η |V|`
vertices, then there is a set `U` with more than `η |V|` vertices such that each splitting of `U` into
two parts of at least `β |V|` vertices cuts at least `δ β |V|` edges.

Split `V` as long as possible.  All parts have at least `β |V|` vertices, so all splittings together cut
fewer than `δ |V|` edges.  If all parts were small at the end, one could remove one end of each edge that
was cut.
-/

namespace GroupApproximation.NetworkMemory

open Finset

variable {V : Type*}

open scoped Classical in
/-- The edges from `S` to `T`, each as a pair with its first end in `S`. -/
noncomputable def edges (G : SimpleGraph V) (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun p => G.Adj p.1 p.2

theorem mem_edges {G : SimpleGraph V} {S T : Finset V} {p : V × V} :
    p ∈ edges G S T ↔ (p.1 ∈ S ∧ p.2 ∈ T) ∧ G.Adj p.1 p.2 := by
  classical
  simp [edges]

/-- A set of vertices that has an edge across each splitting into two nonempty parts. -/
def Linked (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → S ≠ A → ∃ x ∈ S, ∃ y ∈ A, y ∉ S ∧ G.Adj x y

/-- A walk that starts in `S` stays in `S`, if no edge leaves `S`. -/
theorem mem_of_walk {H : SimpleGraph V} {S : Set V} (h : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) :
    ∀ {v w : V}, H.Walk v w → v ∈ S → w ∈ S
  | _, _, .nil, hv => hv
  | _, _, .cons e q, hv => mem_of_walk h q (h _ hv _ e)

/-- If all linked sets that miss `W` are small, then all components of the complement of `W` are. -/
theorem cuttable_of_linked [Fintype V] {G : SimpleGraph V} {η δ : ℝ} (W : Finset V)
    (hW : (#W : ℝ) ≤ δ * Fintype.card V)
    (h : ∀ A : Finset V, (∀ v ∈ A, v ∉ W) → Linked G A → (#A : ℝ) ≤ η * Fintype.card V) :
    Cuttable G η δ := by
  classical
  refine ⟨(W : Set V), by rwa [Set.ncard_coe_finset], fun C => ?_⟩
  -- the vertices of the component `C`
  let A : Finset V := univ.filter fun v => ∃ hv : v ∈ ((W : Set V)ᶜ : Set V), (⟨v, hv⟩ :
    ((W : Set V)ᶜ : Set V)) ∈ C.supp
  have hA : ∀ v, v ∈ A ↔ ∃ hv : v ∈ ((W : Set V)ᶜ : Set V), (⟨v, hv⟩ :
      ((W : Set V)ᶜ : Set V)) ∈ C.supp := fun v => by simp only [A, mem_filter, mem_univ, true_and]
  have hcard : C.supp.ncard = #A := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective C.supp Subtype.val_injective]
    congr 1
    ext v
    rw [mem_coe, hA]
    constructor
    · rintro ⟨⟨u, hu⟩, huC, rfl⟩
      exact ⟨hu, huC⟩
    · rintro ⟨hv, hvC⟩
      exact ⟨⟨v, hv⟩, hvC, rfl⟩
  rw [hcard]
  refine h A (fun v hv hvW => ?_) ?_
  · obtain ⟨hv', -⟩ := (hA v).mp hv
    exact hv' (mem_coe.mpr hvW)
  intro S hS hne hSA
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hyA, hyS⟩ := exists_of_ssubset (hS.ssubset_of_ne hSA)
  obtain ⟨hx', hxC⟩ := (hA x).mp (hS hx)
  obtain ⟨hy', hyC⟩ := (hA y).mp hyA
  have hreach : (G.induce ((W : Set V)ᶜ : Set V)).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ :=
    SimpleGraph.ConnectedComponent.exact
      (((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hxC).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hyC).symm)
  obtain ⟨p⟩ := hreach
  -- the walk from `x` to `y` cannot leave `S`
  have hyS' := mem_of_walk
    (S := {u : ((W : Set V)ᶜ : Set V) | (u : V) ∈ S}) (fun a ha b hab => by
      by_contra hbS
      have haS : (a : V) ∈ S := ha
      have hbS' : (b : V) ∉ S := hbS
      have hab' : G.Adj (a : V) (b : V) := hab
      obtain ⟨ha', haC⟩ := (hA a).mp (hS haS)
      have hbC : b ∈ C.supp := (C.mem_supp_congr_adj hab).mp haC
      have hbA : (b : V) ∈ A := (hA b).mpr ⟨b.2, hbC⟩
      exact hno a haS b hbA hbS' hab') p hx
  exact hyS hyS'

/-- **The large piece.**  Suppose that `G` cannot be cut into pieces of at most `η |V|` vertices by
removing at most `δ |V|` vertices, and let `0 < β ≤ η`.  Then there is a set `U` of more than `η |V|`
vertices such that each splitting of `U` into two parts of at least `β |V|` vertices cuts at least
`δ β |V|` edges. -/
theorem exists_large_piece [Fintype V] [DecidableEq V] {G : SimpleGraph V} {η δ β : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hβη : β ≤ η) (hG : ¬ Cuttable G η δ) :
    ∃ U : Finset V, η * Fintype.card V < #U ∧ ∀ S ⊆ U, β * Fintype.card V ≤ #S →
      β * Fintype.card V ≤ #(U \ S) → δ * β * Fintype.card V ≤ #(edges G S (U \ S)) := by
  by_contra hno
  push Not at hno
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  -- a graph without vertices can be cut
  have hn0 : (0 : ℝ) < Fintype.card V := by
    refine lt_of_le_of_ne hn fun h0 => hG ?_
    have h0' : Fintype.card V = 0 := by exact_mod_cast h0.symm
    refine cuttable_of_linked ∅ (by simp [h0']) fun A _ _ => ?_
    have h1 : #A ≤ Fintype.card V := card_le_univ A
    rw [h0'] at h1 ⊢
    simp [Nat.le_zero.mp h1]
  -- each set `U` that is not too small is cut into small pieces by few vertices
  have key : ∀ (m : ℕ) (U : Finset V), #U = m → β * Fintype.card V ≤ #U →
      ∃ W : Finset V, (#W : ℝ) ≤ δ * (#U - β * Fintype.card V) ∧
        ∀ A ⊆ U, (∀ v ∈ A, v ∉ W) → Linked G A → (#A : ℝ) ≤ η * Fintype.card V := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro U hUm hU
      by_cases hsmall : (#U : ℝ) ≤ η * Fintype.card V
      · refine ⟨∅, ?_, fun A hA _ _ => ?_⟩
        · rw [card_empty, Nat.cast_zero]
          exact mul_nonneg hδ.le (by linarith)
        · exact le_trans (by exact_mod_cast card_le_card hA) hsmall
      rw [not_le] at hsmall
      obtain ⟨S, hSU, hS, hS', hcut⟩ := hno U hsmall
      have hsum : #(U \ S) + #S = #U := card_sdiff_add_card_eq_card hSU
      have hsumR : (#(U \ S) : ℝ) + #S = #U := by exact_mod_cast hsum
      have hβn : 0 < β * Fintype.card V := mul_pos hβ hn0
      have hS0 : 0 < #S := by exact_mod_cast hβn.trans_le hS
      have hS0' : 0 < #(U \ S) := by exact_mod_cast hβn.trans_le hS'
      obtain ⟨W₁, hW₁, h₁⟩ := ih #S (by omega) S rfl hS
      obtain ⟨W₂, hW₂, h₂⟩ := ih #(U \ S) (by omega) (U \ S) rfl hS'
      -- remove also the first end of each edge between the two parts
      refine ⟨W₁ ∪ W₂ ∪ (edges G S (U \ S)).image Prod.fst, ?_, fun A hA hAW hlink => ?_⟩
      · have h1 : (#(W₁ ∪ W₂ ∪ (edges G S (U \ S)).image Prod.fst) : ℝ) ≤
            #W₁ + #W₂ + #(edges G S (U \ S)) := by
          have h2 := card_union_le (W₁ ∪ W₂) ((edges G S (U \ S)).image Prod.fst)
          have h3 := card_union_le W₁ W₂
          have h4 : #((edges G S (U \ S)).image Prod.fst) ≤ #(edges G S (U \ S)) := card_image_le
          have h5 : #(W₁ ∪ W₂ ∪ (edges G S (U \ S)).image Prod.fst) ≤
              #W₁ + #W₂ + #(edges G S (U \ S)) := by omega
          exact_mod_cast h5
        rw [← hsumR]
        linarith
      · have hAW₁ : ∀ v ∈ A, v ∉ W₁ := fun v hv h =>
          hAW v hv (mem_union_left _ (mem_union_left _ h))
        have hAW₂ : ∀ v ∈ A, v ∉ W₂ := fun v hv h =>
          hAW v hv (mem_union_left _ (mem_union_right _ h))
        rcases (A ∩ S).eq_empty_or_nonempty with he | hne
        · refine h₂ A (fun v hv => mem_sdiff.mpr ⟨hA hv, fun hvS => ?_⟩) hAW₂ hlink
          have := mem_inter.mpr ⟨hv, hvS⟩
          rw [he] at this
          exact notMem_empty v this
        by_cases he : A ∩ S = A
        · refine h₁ A (fun v hv => ?_) hAW₁ hlink
          have hv' : v ∈ A ∩ S := by rw [he]; exact hv
          exact (mem_inter.mp hv').2
        obtain ⟨x, hx, y, hyA, hyS, hxy⟩ := hlink (A ∩ S) inter_subset_left hne he
        obtain ⟨hxA, hxS⟩ := mem_inter.mp hx
        have hyU : y ∈ U \ S := mem_sdiff.mpr ⟨hA hyA, fun h => hyS (mem_inter.mpr ⟨hyA, h⟩)⟩
        exact (hAW x hxA (mem_union_right _ (mem_image.mpr
          ⟨(x, y), mem_edges.mpr ⟨⟨hxS, hyU⟩, hxy⟩, rfl⟩))).elim
  -- applied to all vertices, this cuts the graph
  have hcu : (#(univ : Finset V) : ℝ) = Fintype.card V := by rw [card_univ]
  by_cases hη : (#(univ : Finset V) : ℝ) ≤ η * Fintype.card V
  · refine hG (cuttable_of_linked ∅ ?_ fun A _ _ => ?_)
    · rw [card_empty, Nat.cast_zero]
      positivity
    · exact le_trans (by exact_mod_cast card_le_card (subset_univ A)) hη
  · rw [not_le] at hη
    have hβu : β * Fintype.card V ≤ #(univ : Finset V) :=
      (mul_le_mul_of_nonneg_right hβη hn).trans hη.le
    obtain ⟨W, hW, h⟩ := key _ univ rfl hβu
    refine hG (cuttable_of_linked W (hW.trans ?_) fun A hA hlink => h A (subset_univ A) hA hlink)
    rw [hcu]
    have := mul_pos hβ hn0
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

end GroupApproximation.NetworkMemory

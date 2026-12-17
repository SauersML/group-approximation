import GroupApproximation.PrimeGroups.Chains

/-!
# Sorting a list, with sign

Let the set `V` be totally ordered.  The operator `sort` on chains of lists puts the entries of a
list in increasing order and multiplies by the sign of the permutation; a list with a repeated entry
goes to `0`.  It is defined without permutations: `ins x` puts `x` into a list at its place, with a
change of sign for each entry that it passes, and `sort (x :: l) = ins x (sort l)`.

* `bd_sort`: `sort` commutes with the boundary.
* `sort_mem`: `sort l` contains only increasing lists of points of `l`, of the same length.  So it
  is `0` if `l` is longer than the number of its points (`sort_eq_zero`).
* `exists_bd_eq_sort_sub`: a cycle is homologous to the sorted cycle, through lists with the same
  points.

So in a simplicial complex of dimension `n` two chains of dimension `n` with the same boundary
become equal when they are sorted, if the complex has no homology in dimension `n`.  This is what
the chains of oriented simplices are used for, but here no orientation is chosen, and a group that
acts on `V` does not have to respect the order.

No human expert has reviewed this.
-/

universe u v

namespace GroupApproximation.PrimeGroups

noncomputable section

section Sorting

variable {R : Type u} [CommRing R] {V : Type v} [LinearOrder V]

/-! ## 1. Putting a point at its place -/

/-- Put `x` into a list at its place. -/
def insList (x : V) : List V → Chain R V
  | [] => simplex [x]
  | y :: l => if x < y then simplex (x :: y :: l) else if x = y then 0 else -cone y (insList x l)

/-- Put `x` into the lists of a chain. -/
def ins (x : V) : Chain R V →ₗ[R] Chain R V := Finsupp.linearCombination R (insList x)

theorem ins_simplex (x : V) (l : List V) : ins x (simplex l : Chain R V) = insList x l :=
  linearCombination_simplex _ _

theorem ins_nil (x : V) : ins x (simplex [] : Chain R V) = simplex [x] := by
  rw [ins_simplex, insList]

theorem ins_lt {x y : V} (h : x < y) (l : List V) :
    ins x (simplex (y :: l) : Chain R V) = simplex (x :: y :: l) := by
  rw [ins_simplex, insList, if_pos h]

theorem ins_self (x : V) (l : List V) : ins x (simplex (x :: l) : Chain R V) = 0 := by
  rw [ins_simplex, insList, if_neg (lt_irrefl x), if_pos rfl]

theorem ins_gt {x y : V} (h : y < x) (l : List V) :
    ins x (simplex (y :: l) : Chain R V) = -cone y (ins x (simplex l)) := by
  rw [ins_simplex, insList, if_neg (lt_asymm h), if_neg h.ne', ins_simplex]

theorem ins_cone_lt {x y : V} (h : x < y) (c : Chain R V) :
    ins x (cone y c) = cone x (cone y c) := by
  have e : (ins x ∘ₗ cone y : Chain R V →ₗ[R] Chain R V) = cone x ∘ₗ cone y :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_simplex, ins_lt h, cone_simplex]
  exact LinearMap.congr_fun e c

theorem ins_cone_self (x : V) (c : Chain R V) : ins x (cone x c) = 0 := by
  have e : (ins x ∘ₗ cone x : Chain R V →ₗ[R] Chain R V) = 0 :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, cone_simplex, ins_self, LinearMap.zero_apply]
  exact LinearMap.congr_fun e c

theorem ins_cone_gt {x y : V} (h : y < x) (c : Chain R V) :
    ins x (cone y c) = -cone y (ins x c) := by
  have e : (ins x ∘ₗ cone y : Chain R V →ₗ[R] Chain R V)
      = -(cone y ∘ₗ ins x : Chain R V →ₗ[R] Chain R V) :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, cone_simplex, ins_gt h, LinearMap.neg_apply, LinearMap.comp_apply]
  exact LinearMap.congr_fun e c

/-- A point that is smaller than all others is put in front. -/
theorem ins_eq_cone {x : V} {l : List V} (h : ∀ y ∈ l, x < y) :
    ins x (simplex l : Chain R V) = cone x (simplex l) := by
  cases l with
  | nil => rw [ins_nil, cone_simplex]
  | cons y l => rw [ins_lt (h y List.mem_cons_self), cone_simplex]

/-- The boundary of the new list, if the old one was increasing. -/
theorem bd_ins_simplex {l : List V} (h : l.Pairwise (· < ·)) (x : V) :
    bd (ins x (simplex l : Chain R V)) = simplex l - ins x (bd (simplex l)) := by
  induction l with
  | nil => rw [ins_nil, bd_cons, bd_nil, map_zero, map_zero]
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.pairwise_cons.1 h
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · rw [ins_lt hxy, bd_cons x (y :: l), bd_cons y l, map_sub, map_sub,
        ins_eq_cone fun z hz ↦ hxy.trans (hy z hz), ins_cone_lt hxy]
    · rw [← hxy] at hy ⊢
      rw [ins_self, map_zero, bd_cons x l, map_sub, ins_cone_self, sub_zero, ins_eq_cone hy,
        cone_simplex, sub_self]
    · rw [ins_gt hxy, map_neg, bd_cone, ih hl, bd_cons y l, map_sub, map_sub, ins_cone_gt hxy,
        cone_simplex]
      abel

/-! ## 2. Increasing lists -/

/-- The increasing lists of `n` points of `A`. -/
def incr (n : ℕ) (A : Set V) : Set (List V) :=
  {l | l.Pairwise (· < ·) ∧ l.length = n ∧ ∀ y ∈ l, y ∈ A}

theorem incr_mono (n : ℕ) {A B : Set V} (h : A ⊆ B) : incr n A ⊆ incr n B :=
  fun _ hl ↦ ⟨hl.1, hl.2.1, fun y hy ↦ h (hl.2.2 y hy)⟩

theorem cone_mem_incr {n : ℕ} {A : Set V} {y : V} (hy : y ∈ A) {c : Chain R V}
    (hc : c ∈ Finsupp.supported R R (incr n {z | z ∈ A ∧ y < z})) :
    cone y c ∈ Finsupp.supported R R (incr (n + 1) A) := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [cone_simplex]
  refine simplex_mem ⟨List.pairwise_cons.2 ⟨fun z hz ↦ (hl.2.2 z hz).2, hl.1⟩, ?_, fun z hz ↦ ?_⟩
  · rw [List.length_cons, hl.2.1]
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact (hl.2.2 z hz).1

theorem ins_simplex_mem (x : V) (l : List V) : ∀ (n : ℕ) (A : Set V), x ∈ A → l ∈ incr n A →
    ins x (simplex l : Chain R V) ∈ Finsupp.supported R R (incr (n + 1) A) := by
  induction l with
  | nil =>
    intro n A hx hl
    rw [ins_nil]
    refine simplex_mem ⟨List.pairwise_singleton _ _, ?_, fun y hy ↦ ?_⟩
    · rw [← hl.2.1, List.length_cons]
    · rw [List.mem_singleton.1 hy]
      exact hx
  | cons y l ih =>
    intro n A hx hl
    obtain ⟨hy, hl'⟩ := List.pairwise_cons.1 hl.1
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · rw [ins_lt hxy]
      refine simplex_mem ⟨List.pairwise_cons.2 ⟨fun z hz ↦ ?_, hl.1⟩, ?_, fun z hz ↦ ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact hxy.trans (hy z hz)
      · rw [List.length_cons, hl.2.1]
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hx
        · exact hl.2.2 z hz
    · rw [hxy, ins_self]
      exact Submodule.zero_mem _
    · have hn : n = l.length + 1 := by rw [← hl.2.1, List.length_cons]
      rw [ins_gt hxy, hn]
      refine Submodule.neg_mem _ (cone_mem_incr (hl.2.2 y List.mem_cons_self) ?_)
      exact ih l.length _ ⟨hx, hxy⟩
        ⟨hl', rfl, fun z hz ↦ ⟨hl.2.2 z (List.mem_cons_of_mem y hz), hy z hz⟩⟩

theorem ins_mem {x : V} {n : ℕ} {A : Set V} (hx : x ∈ A) {c : Chain R V}
    (hc : c ∈ Finsupp.supported R R (incr n A)) :
    ins x c ∈ Finsupp.supported R R (incr (n + 1) A) :=
  map_mem (fun l hl ↦ ins_simplex_mem x l n A hx hl) hc

theorem bd_ins {x : V} {n : ℕ} {A : Set V} {c : Chain R V}
    (hc : c ∈ Finsupp.supported R R (incr n A)) : bd (ins x c) = c - ins x (bd c) :=
  eq_on (f := (bd ∘ₗ ins x : Chain R V →ₗ[R] Chain R V))
    (g := (LinearMap.id - ins x ∘ₗ bd : Chain R V →ₗ[R] Chain R V))
    (fun _ hl ↦ bd_ins_simplex hl.1 x) hc

/-! ## 3. Sorting -/

/-- Sort a list, with sign. -/
def sortList : List V → Chain R V
  | [] => simplex []
  | x :: l => ins x (sortList l)

/-- Sort the lists of a chain, with sign. -/
def sort : Chain R V →ₗ[R] Chain R V := Finsupp.linearCombination R sortList

theorem sort_simplex (l : List V) : sort (simplex l : Chain R V) = sortList l :=
  linearCombination_simplex _ _

theorem sort_nil : sort (simplex [] : Chain R V) = simplex [] := by
  rw [sort_simplex, sortList]

theorem sort_cons (x : V) (l : List V) :
    sort (simplex (x :: l) : Chain R V) = ins x (sort (simplex l)) := by
  rw [sort_simplex, sortList, sort_simplex]

theorem sort_cone (x : V) (c : Chain R V) : sort (cone x c) = ins x (sort c) := by
  have e : (sort ∘ₗ cone x : Chain R V →ₗ[R] Chain R V) = ins x ∘ₗ sort :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_simplex, sort_cons]
  exact LinearMap.congr_fun e c

/-- `sort l` contains only increasing lists of points of `l`, of the same length. -/
theorem sort_mem (l : List V) :
    sort (simplex l : Chain R V) ∈ Finsupp.supported R R (incr l.length (pts l)) := by
  induction l with
  | nil =>
    rw [sort_nil]
    exact simplex_mem ⟨List.Pairwise.nil, rfl, fun _ h ↦ h⟩
  | cons x l ih =>
    rw [sort_cons, List.length_cons]
    exact ins_mem (A := pts (x :: l)) List.mem_cons_self
      (supported_le (incr_mono (A := pts l) _ fun y hy ↦ List.mem_cons_of_mem x hy) ih)

/-- **Sorting commutes with the boundary.** -/
theorem bd_sort (c : Chain R V) : bd (sort c) = sort (bd c) := by
  have e : (bd ∘ₗ sort : Chain R V →ₗ[R] Chain R V) = sort ∘ₗ bd := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    induction l with
    | nil => rw [sort_nil, bd_nil, map_zero]
    | cons x l ih => rw [sort_cons, bd_ins (sort_mem l), ih, bd_cons, map_sub, sort_cone]
  exact LinearMap.congr_fun e c

/-- A list that is longer than the number of its points goes to `0`. -/
theorem sort_eq_zero {l : List V} {σ : Finset V} (h : ∀ x ∈ l, x ∈ σ) (hσ : σ.card < l.length) :
    sort (simplex l : Chain R V) = 0 := by
  have h₁ : (incr l.length (pts l) : Set (List V)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m hm ↦ ?_
    have hnd : m.Nodup := hm.1.imp fun h ↦ h.ne
    have h₂ : m.toFinset ⊆ σ := fun x hx ↦ h x (hm.2.2 x (List.mem_toFinset.1 hx))
    have h₃ := Finset.card_le_card h₂
    rw [List.toFinset_card_of_nodup hnd, hm.2.1] at h₃
    omega
  have h₂ := sort_mem (R := R) l
  rwa [h₁, Finsupp.supported_empty, Submodule.mem_bot] at h₂

/-! ## 4. A cycle is homologous to the sorted cycle -/

/-- The lists of `n` points whose set of points has the property `Q`. -/
def listsOf (Q : Set V → Prop) (n : ℕ) : Set (List V) := {l | l.length = n ∧ Q (pts l)}

omit [LinearOrder V] in
theorem within_le_listsOf {Q : Set V → Prop} (hQ : ∀ A B : Set V, A ⊆ B → Q B → Q A) {A : Set V}
    (hA : Q A) (n : ℕ) : within n A ⊆ listsOf Q n :=
  fun _ hl ↦ ⟨hl.1, hQ _ A hl.2 hA⟩

theorem sort_mem_listsOf {Q : Set V → Prop} (hQ : ∀ A B : Set V, A ⊆ B → Q B → Q A) {n : ℕ}
    {c : Chain R V} (hc : c ∈ Finsupp.supported R R (listsOf Q n)) :
    sort c ∈ Finsupp.supported R R (listsOf Q n) := by
  refine map_mem (fun l hl ↦ ?_) hc
  refine supported_le (fun m hm ↦ ?_) (sort_mem l)
  exact ⟨hm.2.1.trans hl.1, hQ _ _ hm.2.2 hl.2⟩

theorem exists_bd_eq_sort_sub {Q : Set V → Prop} (hQ : ∀ A B : Set V, A ⊆ B → Q B → Q A) {n : ℕ}
    {c : Chain R V} (hc : c ∈ Finsupp.supported R R (listsOf Q (n + 1))) (hz : bd c = 0) :
    ∃ b ∈ Finsupp.supported R R (listsOf Q (n + 2)), bd b = sort c - c := by
  obtain ⟨D, hD⟩ : ∃ D : Chain R V →ₗ[R] Chain R V, D = sort - LinearMap.id := ⟨_, rfl⟩
  have hD' : ∀ c, D c = sort c - c := fun c ↦ by
    rw [hD, LinearMap.sub_apply, LinearMap.id_apply]
  have h0 : D (simplex []) = 0 := by rw [hD', sort_nil, sub_self]
  have hbd : ∀ c, bd (D c) = D (bd c) := fun c ↦ by rw [hD', hD', map_sub, bd_sort]
  have hDS : ∀ l : List V,
      D (simplex l) ∈ Finsupp.supported R R (within l.length (id (pts l))) := fun l ↦ by
    rw [hD']
    refine Submodule.sub_mem _ (supported_le (fun m hm ↦ ?_) (sort_mem l)) (simplex_mem ?_)
    · exact ⟨hm.2.1, hm.2.2⟩
    · exact mem_within_pts l
  refine ⟨fill D id (n + 1) c, ?_, ?_⟩
  · refine map_mem (fun l hl ↦ ?_) hc
    have h := fill_mem (D := D) (v := id) monotone_id (fun _ _ hx ↦ hx) hDS (n + 1) (pts l)
      (simplex l) (simplex_mem ⟨hl.1, fun _ h ↦ h⟩)
    exact supported_le (within_le_listsOf hQ hl.2 (n + 2)) h
  · have hc' : c ∈ Finsupp.supported R R {l : List V | l.length = n + 1} := by
      refine supported_le ?_ hc
      exact fun _ hl ↦ hl.1
    rw [bd_fill h0 hbd n c hc', hz, map_zero, sub_zero, hD']

end Sorting

end

end GroupApproximation.PrimeGroups

import GroupApproximation.DeepDeadEnds.Defs

/-!
# Word length and retreat depth

The distance in the Cayley graph is the length of a shortest word in the generators and their
inverses. The main result is `lt_retreatDepth_iff`: the retreat depth of `x` is greater than `d` if
and only if `x` lies in a finite set of elements whose exits are all shorter than `x` by more than
`d`.
-/

namespace DeadEnds

open SimpleGraph

variable {G : Type*} [Group G] {S : Set G}

/-- `s` is a generator or the inverse of one. -/
def IsLetter (S : Set G) (s : G) : Prop := s ∈ S ∨ s⁻¹ ∈ S

lemma IsLetter.inv {s : G} (h : IsLetter S s) : IsLetter S s⁻¹ := by
  rcases h with h | h
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl h

lemma isLetter_of_adj {u v : G} (h : (mulCayley S).Adj u v) : IsLetter S (u⁻¹ * v) := by
  rw [mulCayley_adj] at h
  rcases h.2 with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rwa [mul_inv_rev, inv_inv]

lemma adj_mul {u s : G} (h : IsLetter S s) (hs : s ≠ 1) : (mulCayley S).Adj u (u * s) := by
  rw [mulCayley_adj]
  refine ⟨fun e => hs (left_eq_mul.1 e), ?_⟩
  rcases h with h | h
  · refine Or.inl ?_
    rwa [inv_mul_cancel_left]
  · refine Or.inr ?_
    rwa [mul_inv_rev, inv_mul_cancel_right]

/-- A walk gives a word. -/
lemma exists_word_of_walk {u v : G} (p : (mulCayley S).Walk u v) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ u * l.prod = v ∧ l.length = p.length := by
  induction p with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | @cons a b c h p ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨(a⁻¹ * b) :: l, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact isLetter_of_adj h
      · exact h1 s hs
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left, h2]
    · rw [List.length_cons, h3, Walk.length_cons]

/-- A word gives a walk that is not longer. -/
lemma exists_walk_of_word : ∀ l : List G, (∀ s ∈ l, IsLetter S s) → ∀ u v : G, u * l.prod = v →
    ∃ p : (mulCayley S).Walk u v, p.length ≤ l.length
  | [], _, u, v, h => by
    have e : u = v := by simpa using h
    subst e
    exact ⟨Walk.nil, le_rfl⟩
  | s :: l, hl, u, v, h => by
    have hl' : ∀ s ∈ l, IsLetter S s := fun t ht => hl t (List.mem_cons_of_mem s ht)
    rw [List.prod_cons, ← mul_assoc] at h
    by_cases hs : s = 1
    · rw [hs, mul_one] at h
      obtain ⟨p, hp⟩ := exists_walk_of_word l hl' u v h
      exact ⟨p, hp.trans (Nat.le_succ _)⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_word l hl' (u * s) v h
      exact ⟨Walk.cons (adj_mul (hl s List.mem_cons_self) hs) p, Nat.succ_le_succ hp⟩

lemma wordLength_prod_le {l : List G} (hl : ∀ s ∈ l, IsLetter S s) :
    wordLength S l.prod ≤ l.length := by
  obtain ⟨p, hp⟩ := exists_walk_of_word l hl 1 l.prod (one_mul _)
  exact (dist_le p).trans hp

lemma exists_word (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ l.prod = g := by
  have hg : g ∈ Subgroup.closure S := by
    rw [hS]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨[x], fun s hs => ?_, by simp⟩
    rw [List.mem_singleton.1 hs]
    exact Or.inl hx
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, h1, h2⟩ := hx
    obtain ⟨m, h3, h4⟩ := hy
    refine ⟨l ++ m, fun s hs => ?_, by rw [List.prod_append, h2, h4]⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact h1 s hs
    · exact h3 s hs
  | inv x _ hx =>
    obtain ⟨l, h1, h2⟩ := hx
    refine ⟨(l.map fun x => x⁻¹).reverse, fun s hs => ?_, by rw [← List.prod_inv_reverse, h2]⟩
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact (h1 t ht).inv

lemma reachable_mulCayley (hS : Subgroup.closure S = ⊤) (u v : G) :
    (mulCayley S).Reachable u v := by
  obtain ⟨l, h1, h2⟩ := exists_word hS (u⁻¹ * v)
  obtain ⟨p, -⟩ := exists_walk_of_word l h1 u v (by rw [h2, mul_inv_cancel_left])
  exact ⟨p⟩

/-- Each element is the product of a word of length `|g|`. -/
lemma exists_geodesic (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ l.prod = g ∧ l.length = wordLength S g := by
  obtain ⟨p, hp⟩ := (reachable_mulCayley hS 1 g).exists_walk_length_eq_dist
  obtain ⟨l, h1, h2, h3⟩ := exists_word_of_walk p
  exact ⟨l, h1, by rwa [one_mul] at h2, h3.trans hp⟩

lemma wordLength_one : wordLength S (1 : G) = 0 := SimpleGraph.dist_self

lemma wordLength_letter_le {s : G} (h : IsLetter S s) : wordLength S s ≤ 1 := by
  have h1 := wordLength_prod_le (S := S) (l := [s]) (by simpa using h)
  simpa using h1

lemma wordLength_mul_le (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hS g
  obtain ⟨m, h4, h5, h6⟩ := exists_geodesic hS h
  have h7 : ∀ s ∈ l ++ m, IsLetter S s := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact h1 s hs
    · exact h4 s hs
  have h8 := wordLength_prod_le h7
  rwa [List.prod_append, h2, h5, List.length_append, h3, h6] at h8

lemma wordLength_inv_le (hS : Subgroup.closure S = ⊤) (g : G) :
    wordLength S g⁻¹ ≤ wordLength S g := by
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hS g
  have h4 : ∀ s ∈ (l.map fun x => x⁻¹).reverse, IsLetter S s := by
    intro s hs
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact (h1 t ht).inv
  have h5 := wordLength_prod_le h4
  rwa [← List.prod_inv_reverse, h2, List.length_reverse, List.length_map, h3] at h5

lemma finite_isLetter (hfin : S.Finite) : {s | IsLetter S s}.Finite := by
  have h : (S ∪ (fun s : G => s⁻¹) ⁻¹' S).Finite :=
    hfin.union (Set.Finite.preimage (f := fun s : G => s⁻¹) inv_injective.injOn hfin)
  exact h

/-- Balls are finite. -/
lemma finite_wordLength_le (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) (n : ℕ) :
    {g : G | wordLength S g ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset fun g hg => ?_
    have h1 : wordLength S g ≤ 0 := hg
    obtain ⟨l, -, h2, h3⟩ := exists_geodesic hS g
    have h4 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h4, List.prod_nil] at h2
    exact Set.mem_singleton_iff.2 h2.symm
  | succ n ih =>
    refine (ih.union (Set.Finite.image2 (fun s g : G => s * g) (finite_isLetter hfin) ih)).subset
      fun g hg => ?_
    have h1 : wordLength S g ≤ n + 1 := hg
    obtain ⟨l, h2, h3, h4⟩ := exists_geodesic hS g
    cases l with
    | nil =>
      refine Set.mem_union_left _ ?_
      change wordLength S g ≤ n
      rw [← h4]
      exact Nat.zero_le n
    | cons s l =>
      refine Set.mem_union_right _ (Set.mem_image2.2 ⟨s, h2 s List.mem_cons_self, l.prod, ?_, ?_⟩)
      · change wordLength S l.prod ≤ n
        have h5 := wordLength_prod_le (S := S) (l := l) fun t ht => h2 t (List.mem_cons_of_mem s ht)
        rw [List.length_cons] at h4
        omega
      · exact List.prod_cons.symm.trans h3

/-- In an infinite group there are elements of each length. -/
lemma exists_wordLength_eq [Infinite G] (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) (R : ℕ) :
    ∃ w : G, wordLength S w = R := by
  obtain ⟨h, h1⟩ : ∃ h : G, R < wordLength S h := by
    by_contra hcon
    refine Set.not_infinite.2 ((finite_wordLength_le hfin hS R).subset fun g _ => ?_)
      (Set.infinite_univ (α := G))
    change wordLength S g ≤ R
    exact not_lt.1 fun hg => hcon ⟨g, hg⟩
  obtain ⟨l, h2, h3, h4⟩ := exists_geodesic hS h
  refine ⟨(l.take R).prod, ?_⟩
  have h5 := wordLength_prod_le (S := S) (l := l.take R) fun s hs => h2 s (List.mem_of_mem_take hs)
  have h6 := wordLength_prod_le (S := S) (l := l.drop R) fun s hs => h2 s (List.mem_of_mem_drop hs)
  have h7 := wordLength_mul_le hS (l.take R).prod (l.drop R).prod
  rw [List.prod_take_mul_prod_drop, h3] at h7
  rw [List.length_take] at h5
  rw [List.length_drop] at h6
  omega

/-! ## Images under a homomorphism -/

section Hom

variable {Q : Type*} [Group Q] {f : G →* Q}

lemma closure_image (hf : Function.Surjective f) (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (f '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]

lemma IsLetter.image (f : G →* Q) {s : G} (h : IsLetter S s) : IsLetter (f '' S) (f s) := by
  rcases h with h | h
  · exact Or.inl ⟨s, h, rfl⟩
  · exact Or.inr ⟨s⁻¹, h, map_inv f s⟩

lemma exists_lift_letter {t : Q} (h : IsLetter (f '' S) t) : ∃ s, IsLetter S s ∧ f s = t := by
  rcases h with ⟨s, h, hs⟩ | ⟨s, h, hs⟩
  · exact ⟨s, Or.inl h, hs⟩
  · exact ⟨s⁻¹, IsLetter.inv (Or.inl h), by rw [map_inv, hs, inv_inv]⟩

/-- A word in the images of the generators is the image of a word of the same length. -/
lemma exists_lift_word : ∀ l : List Q, (∀ t ∈ l, IsLetter (f '' S) t) →
    ∃ m : List G, (∀ s ∈ m, IsLetter S s) ∧ f m.prod = l.prod ∧ m.length = l.length
  | [], _ => ⟨[], by simp, by simp, rfl⟩
  | t :: l, hl => by
    obtain ⟨m, h1, h2, h3⟩ := exists_lift_word l fun s hs => hl s (List.mem_cons_of_mem t hs)
    obtain ⟨s, h4, h5⟩ := exists_lift_letter (hl t List.mem_cons_self)
    refine ⟨s :: m, fun r hr => ?_, ?_, by rw [List.length_cons, List.length_cons, h3]⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact h4
      · exact h1 r hr
    · rw [List.prod_cons, List.prod_cons, map_mul, h5, h2]

lemma wordLength_map_le {l : List G} (hl : ∀ s ∈ l, IsLetter S s) :
    wordLength (f '' S) (f l.prod) ≤ l.length := by
  have h1 : ∀ t ∈ l.map f, IsLetter (f '' S) t := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact (hl s hs).image f
  have h2 := wordLength_prod_le h1
  rwa [← map_list_prod, List.length_map] at h2

end Hom

/-! ## Components -/

/-- If all edges that leave the finite set `X` end outside `A`, then the component in `A` of an
element of `X` is finite. -/
lemma not_inInfiniteComponent {A X : Set G} (hX : X.Finite) {x : G} (hx : x ∈ X)
    (h : ∀ y ∈ X, ∀ s, IsLetter S s → y * s ∉ X → y * s ∉ A) : ¬ InInfiniteComponent S A x := by
  rintro ⟨hxA, hinf⟩
  have hwalk : ∀ (a b : A), ((mulCayley S).induce A).Walk a b → a.1 ∈ X → b.1 ∈ X := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      by_contra hb
      have h1 : (mulCayley S).Adj a.1 b.1 := induce_adj.1 hab
      have h2 := h a.1 ha (a.1⁻¹ * b.1) (isLetter_of_adj h1)
      rw [mul_inv_cancel_left] at h2
      exact h2 hb b.2
  refine hinf ((Set.Finite.preimage (f := fun a : A => a.1)
    Subtype.val_injective.injOn hX).subset ?_)
  intro b hb
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hb
  obtain ⟨p⟩ := hb.symm
  exact hwalk _ _ p hx

/-- The set in the definition of the retreat depth contains `|g|`. -/
lemma inInfiniteComponent_wordLength [Infinite G] (hS : Subgroup.closure S = ⊤) (g : G) :
    InInfiniteComponent S (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ g := by
  have hA : ∀ y : G, y ∈ (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ := by
    refine fun y => (Set.mem_compl_iff _ _).2 fun hy => ?_
    have h1 : (wordLength S y : ℤ) ≤ (wordLength S g : ℤ) - (wordLength S g : ℕ) - 1 := hy
    omega
  generalize (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ = A at hA ⊢
  have hwalk : ∀ u v : G, (mulCayley S).Walk u v →
      ((mulCayley S).induce A).Reachable ⟨u, hA u⟩ ⟨v, hA v⟩ := by
    intro u v p
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab p ih =>
      have h1 : ((mulCayley S).induce A).Adj ⟨a, hA a⟩ ⟨b, hA b⟩ := induce_adj.2 hab
      exact h1.reachable.trans ih
  refine ⟨hA g, Set.infinite_of_injective_forall_mem (f := fun y : G => (⟨y, hA y⟩ : A)) ?_ ?_⟩
  · intro y z hyz
    exact congrArg Subtype.val hyz
  · intro y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    obtain ⟨p⟩ := reachable_mulCayley hS y g
    exact hwalk y g p

/-- The retreat depth is attained. -/
lemma inInfiniteComponent_retreatDepth [Infinite G] (hS : Subgroup.closure S = ⊤) (g : G) :
    InInfiniteComponent S (ball S ((wordLength S g : ℤ) - (retreatDepth S g : ℕ) - 1))ᶜ g :=
  Nat.sInf_mem
    (s := {d : ℕ | InInfiniteComponent S (ball S ((wordLength S g : ℤ) - d - 1))ᶜ g})
    ⟨wordLength S g, inInfiniteComponent_wordLength hS g⟩

/-- **The trap criterion.** Let `S` generate the infinite group `G`. The retreat depth of `x` is
greater than `d` if and only if `x` lies in a finite set `X` such that each edge of the Cayley graph
that leaves `X` ends at an element `z` with `|z| + d < |x|`. -/
theorem lt_retreatDepth_iff [Infinite G] (hS : Subgroup.closure S = ⊤) {x : G} {d : ℕ} :
    d < retreatDepth S x ↔ ∃ X : Set G, X.Finite ∧ x ∈ X ∧
      ∀ y ∈ X, ∀ z, z ∉ X → (mulCayley S).Adj y z → wordLength S z + d < wordLength S x := by
  constructor
  · intro hd
    have h1 : d ∉ {d : ℕ | InInfiniteComponent S (ball S ((wordLength S x : ℤ) - d - 1))ᶜ x} :=
      Nat.notMem_of_lt_sInf hd
    have h2 : ¬ InInfiniteComponent S (ball S ((wordLength S x : ℤ) - d - 1))ᶜ x := h1
    obtain ⟨A, hA⟩ : ∃ A, A = (ball S ((wordLength S x : ℤ) - d - 1))ᶜ := ⟨_, rfl⟩
    rw [← hA] at h2
    have hxA : x ∈ A := by
      rw [hA]
      refine (Set.mem_compl_iff _ _).2 fun h => ?_
      have h3 : (wordLength S x : ℤ) ≤ (wordLength S x : ℤ) - d - 1 := h
      omega
    have h3 : (((mulCayley S).induce A).connectedComponentMk ⟨x, hxA⟩).supp.Finite :=
      Set.not_infinite.1 fun h => h2 ⟨hxA, h⟩
    refine ⟨(fun a : A => a.1) '' (((mulCayley S).induce A).connectedComponentMk ⟨x, hxA⟩).supp,
      h3.image _, ⟨⟨x, hxA⟩, (ConnectedComponent.mem_supp_iff _ _).2 rfl, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ z hz hyz
    have h4 : z ∉ A := by
      intro hzA
      refine hz ⟨⟨z, hzA⟩, (ConnectedComponent.mem_supp_iff _ _).2 ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hy
      rw [← hy, ConnectedComponent.eq]
      have h5 : ((mulCayley S).induce A).Adj ⟨z, hzA⟩ y := induce_adj.2 hyz.symm
      exact h5.reachable
    rw [hA, Set.mem_compl_iff, not_not] at h4
    have h5 : (wordLength S z : ℤ) ≤ (wordLength S x : ℤ) - d - 1 := h4
    omega
  · rintro ⟨X, hX, hx, hout⟩
    by_contra hd
    refine not_inInfiniteComponent hX hx (fun y hy s hs hys hA => ?_)
      (inInfiniteComponent_retreatDepth hS x)
    have h1 : s ≠ 1 := by
      intro h
      rw [h, mul_one] at hys
      exact hys hy
    have h2 := hout y hy (y * s) hys (adj_mul hs h1)
    refine (Set.mem_compl_iff _ _).1 hA ?_
    change (wordLength S (y * s) : ℤ) ≤ (wordLength S x : ℤ) - (retreatDepth S x : ℕ) - 1
    omega

end DeadEnds

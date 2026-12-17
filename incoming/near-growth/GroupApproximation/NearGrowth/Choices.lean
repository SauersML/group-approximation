import GroupApproximation.NearGrowth.Defs

/-!
# The growth of a near action does not depend on the choices

A near Schreier graph depends on a generating set and on representatives, its key fob completion on
the added edges, and the growth function on a base vertex. This file proves what the paper says in
4.E and 8.B: these choices change distances at most by a factor and a constant.

* `IsFiniteType.finite_component`: if one near Schreier graph has finitely many components, so has
  each of them.
* `exists_isGrowthFunction`: a near action of finite type on a nonempty set has a growth function.
* `IsGrowthFunction.exists_le`, `IsGrowthFunction.asympLE`: two growth functions of the same near
  action bound each other.
* `isGrowthFunction_wordBall`: the growth of a group, counted by words, is the growth of its action
  on itself by left multiplication.
-/

open Filter

namespace NearGrowth

variable {Γ X : Type*} [Group Γ]

/-! ## Short walks -/

/-- The vertices `x` and `y` are joined by a walk with at most `k` edges. -/
def Within (G : SimpleGraph X) (k : ℕ) (x y : X) : Prop := ∃ p : G.Walk x y, p.length ≤ k

namespace Within

variable {G H : SimpleGraph X} {k l : ℕ} {x y z : X}

theorem refl (G : SimpleGraph X) (k : ℕ) (x : X) : Within G k x x := ⟨.nil, Nat.zero_le k⟩

theorem of_adj (h : G.Adj x y) : Within G 1 x y := ⟨.cons h .nil, le_refl 1⟩

theorem symm (h : Within G k x y) : Within G k y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

theorem trans (h : Within G k x y) (h' : Within G l y z) : Within G (k + l) x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; exact Nat.add_le_add hp hq⟩

theorem mono (h : Within G k x y) (hkl : k ≤ l) : Within G l x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.trans hkl⟩

theorem of_le (h : Within G k x y) (hGH : G ≤ H) : Within H k x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.map (.ofLE hGH), (SimpleGraph.Walk.length_map (.ofLE hGH) p).trans_le hp⟩

theorem reachable (h : Within G k x y) : G.Reachable x y := by
  obtain ⟨p, -⟩ := h
  exact p.reachable

theorem dist_le (h : Within G k x y) : G.dist x y ≤ k := by
  obtain ⟨p, hp⟩ := h
  exact (SimpleGraph.dist_le p).trans hp

end Within

/-! ## Two near Schreier graphs of the same near action -/

/-- Let `f` represent the near permutation of `γ`. In a near Schreier graph all but finitely many
points `x` are at bounded distance from `f x`. -/
theorem exists_within {α : NearAction Γ X} {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {u : Γ → CofiniteBijection X} (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s) (γ : Γ) :
    ∀ f : CofiniteBijection X, NearPerm.mk f = α γ →
      ∃ k, ∀ᶠ x in cofinite, Within (schreierGraph S u) k x (f x) := by
  have hγ : γ ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem s hs =>
    intro f hf
    have h : (u s).Near f := NearPerm.mk_eq_mk.1 ((hu s hs).trans hf.symm)
    refine ⟨1, Eventually.mono h fun x hx ↦ ?_⟩
    rw [← hx.2.2]
    by_cases hxy : x = u s x
    · have e : Within (schreierGraph S u) 1 x x := .refl _ _ _
      exact (congrArg (Within (schreierGraph S u) 1 x) hxy).mp e
    · exact .of_adj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, Or.inl ⟨s, hs, hx.1, rfl⟩⟩)
  | one =>
    intro f hf
    have h : f.Near (.one X) := NearPerm.mk_eq_mk.1 (hf.trans (map_one α))
    refine ⟨0, Eventually.mono h fun x hx ↦ ?_⟩
    have e : f x = x := hx.2.2
    rw [e]
    exact .refl _ _ _
  | mul γ δ _ _ ih ih' =>
    intro f hf
    obtain ⟨g, hg⟩ := NearPerm.exists_mk (α γ)
    obtain ⟨g', hg'⟩ := NearPerm.exists_mk (α δ)
    obtain ⟨k, hk⟩ := ih g hg
    obtain ⟨k', hk'⟩ := ih' g' hg'
    have h : f.Near (g.comp g') := NearPerm.mk_eq_mk.1
      ((hf.trans (map_mul α γ δ)).trans (congrArg₂ (· * ·) hg.symm hg'.symm))
    refine ⟨k' + k, ?_⟩
    filter_upwards [h, hk', g'.tendsto.eventually hk] with x h1 h2 h3
    have e : f x = g (g' x) := h1.2.2
    rw [e]
    exact h2.trans h3
  | inv γ _ ih =>
    intro f hf
    obtain ⟨g, hg⟩ := NearPerm.exists_mk (α γ)
    obtain ⟨k, hk⟩ := ih g hg
    have h : f.Near g.symm :=
      NearPerm.mk_eq_mk.1 ((hf.trans (map_inv α γ)).trans (congrArg (·⁻¹) hg.symm))
    refine ⟨k, ?_⟩
    filter_upwards [h, g.symm.eventually_mem_source, g.symm.tendsto.eventually hk] with x h1 h2 h3
    have e : g (g.symm x) = x := g.toPartialEquiv.right_inv h2
    rw [e] at h3
    rw [h1.2.2]
    exact h3.symm

/-- Each edge of a near Schreier graph joins points that are at bounded distance in any other near
Schreier graph of the same near action, with finitely many exceptions. -/
theorem exists_edges {α : NearAction Γ X} {S S' : Set Γ} {u u' : Γ → CofiniteBijection X}
    (hS : S.Finite) (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s)
    (hS' : Subgroup.closure S' = ⊤) (hu' : ∀ s ∈ S', NearPerm.mk (u' s) = α s) :
    ∃ (k : ℕ) (E : Set (X × X)), E.Finite ∧ ∀ x y, (schreierGraph S u).Adj x y →
      (x, y) ∈ E ∨ (y, x) ∈ E ∨ Within (schreierGraph S' u') k x y := by
  have h : ∀ s, ∃ k, s ∈ S → ∀ᶠ x in cofinite, Within (schreierGraph S' u') k x (u s x) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨k, hk⟩ := exists_within hS' hu' s (u s) (hu s hs)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose k hk using h
  let E : Set (X × X) := ⋃ s ∈ S,
    (fun x ↦ (x, u s x)) '' {x | ¬ Within (schreierGraph S' u') (k s) x (u s x)}
  have hE : E.Finite :=
    hS.biUnion fun s hs ↦ Set.Finite.image _ (eventually_cofinite.1 (hk s hs))
  have key : ∀ x y, (∃ s ∈ S, x ∈ (u s).source ∧ u s x = y) →
      (x, y) ∈ E ∨ Within (schreierGraph S' u') (hS.toFinset.sup k) x y := by
    rintro x _ ⟨s, hs, -, rfl⟩
    by_cases h : Within (schreierGraph S' u') (k s) x (u s x)
    · exact Or.inr (h.mono (Finset.le_sup (hS.mem_toFinset.2 hs)))
    · exact Or.inl (Set.mem_biUnion hs ⟨x, h, rfl⟩)
  refine ⟨hS.toFinset.sup k, E, hE, fun x y hxy ↦ ?_⟩
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with h | h
  · rcases key x y h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases key y x h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)

/-- "Some" and "each" are the same in the definition of finite type: if one near Schreier graph has
finitely many components, so has each near Schreier graph of the same near action. -/
theorem IsFiniteType.finite_component {α : NearAction Γ X} (h : IsFiniteType α)
    {G' : SimpleGraph X} (hG' : IsNearSchreierGraph α G') : Finite G'.ConnectedComponent := by
  obtain ⟨_, ⟨S, hS, -, u, hu, rfl⟩, hfin⟩ := h
  obtain ⟨S', -, hS', u', hu', rfl⟩ := hG'
  obtain ⟨k, E, hE, hadj⟩ := exists_edges hS hu hS' hu'
  choose out hout using fun c : (schreierGraph S u).ConnectedComponent ↦ Quot.exists_rep c
  let A : Set X := Set.range out ∪ Prod.fst '' E ∪ Prod.snd '' E
  have hA : A.Finite := ((Set.finite_range out).union (hE.image _)).union (hE.image _)
  have key : ∀ {x a : X} (_ : (schreierGraph S u).Walk x a), a ∈ A →
      ∃ b ∈ A, (schreierGraph S' u').Reachable x b := by
    intro x a p ha
    induction p with
    | nil => exact ⟨_, ha, SimpleGraph.Reachable.refl _⟩
    | @cons x y a hxy q ih =>
      obtain ⟨b, hb, hyb⟩ := ih ha
      rcases hadj x y hxy with h | h | h
      · exact ⟨x, Or.inl (Or.inr ⟨(x, y), h, rfl⟩), SimpleGraph.Reachable.refl _⟩
      · exact ⟨x, Or.inr ⟨(y, x), h, rfl⟩, SimpleGraph.Reachable.refl _⟩
      · exact ⟨b, hb, h.reachable.trans hyb⟩
  have := hA.to_subtype
  refine Finite.of_surjective
    (fun a : A ↦ (schreierGraph S' u').connectedComponentMk (a : X)) fun c ↦ ?_
  refine SimpleGraph.ConnectedComponent.ind (fun x ↦ ?_) c
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
    (hout ((schreierGraph S u).connectedComponentMk x))
  obtain ⟨b, hb, hxb⟩ := key p.reverse (Or.inl (Or.inl ⟨_, rfl⟩))
  exact ⟨⟨b, hb⟩, SimpleGraph.ConnectedComponent.sound hxb.symm⟩

/-! ## Balls are finite -/

omit [Group Γ] in
theorem finite_neighbors {S : Set Γ} {u : Γ → CofiniteBijection X} (hS : S.Finite)
    {H : SimpleGraph X} (hH : (H.edgeSet \ (schreierGraph S u).edgeSet).Finite) (x : X) :
    {y | H.Adj x y}.Finite := by
  have h1 : (⋃ s ∈ S, ({u s x} ∪ {(u s).symm x} : Set X)).Finite :=
    hS.biUnion fun s _ ↦ (Set.finite_singleton _).union (Set.finite_singleton _)
  have h2 : ((fun y ↦ s(x, y)) ⁻¹' (H.edgeSet \ (schreierGraph S u).edgeSet)).Finite :=
    Set.Finite.preimage (fun _ _ _ _ h ↦ Sym2.congr_right.1 h) hH
  refine (h1.union h2).subset fun y hy ↦ ?_
  by_cases h : (schreierGraph S u).Adj x y
  · refine Or.inl ?_
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨s, hs, -, e⟩ | ⟨s, hs, hys, e⟩
    · exact Set.mem_biUnion hs (Or.inl e.symm)
    · refine Set.mem_biUnion hs (Or.inr ?_)
      have e' : (u s).symm (u s y) = y := (u s).toPartialEquiv.left_inv hys
      rw [e] at e'
      exact e'.symm
  · exact Or.inr ⟨hy, h⟩

theorem finite_ball_of_finite_neighbors {H : SimpleGraph X} (hH : H.Connected)
    (hfin : ∀ x, {y | H.Adj x y}.Finite) (x₀ : X) (n : ℕ) : {y | H.dist x₀ y ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton x₀).subset fun y hy ↦ ?_
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist x₀ y
    have hp' : p.length = 0 := hp.trans (Nat.le_zero.1 hy)
    exact (SimpleGraph.Walk.eq_of_length_eq_zero hp').symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun x _ ↦ hfin x)).subset fun y hy ↦ ?_
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist y x₀
    have hy' : p.length ≤ n + 1 := by
      rw [hp, SimpleGraph.dist_comm]
      exact hy
    cases p with
    | nil =>
      refine Or.inl ?_
      change H.dist _ _ ≤ n
      rw [SimpleGraph.dist_self]
      exact Nat.zero_le n
    | @cons _ z _ h q =>
      refine Or.inr (Set.mem_biUnion (x := z) ?_ h.symm)
      change H.dist x₀ z ≤ n
      rw [SimpleGraph.Walk.length_cons] at hy'
      rw [SimpleGraph.dist_comm]
      exact (SimpleGraph.dist_le q).trans (Nat.le_of_succ_le_succ hy')

/-- The balls that are counted by a growth function are finite. -/
theorem IsKeyFobCompletion.finite_ball {α : NearAction Γ X} {G H : SimpleGraph X}
    (hH : IsKeyFobCompletion G H) (hG : IsNearSchreierGraph α G) (x₀ : X) (n : ℕ) :
    {y | H.dist x₀ y ≤ n}.Finite := by
  obtain ⟨S, hS, -, u, -, rfl⟩ := hG
  exact finite_ball_of_finite_neighbors hH.2.2 (finite_neighbors hS hH.2.1) x₀ n

/-! ## Two growth functions of the same near action -/

theorem exists_dist_le {α : NearAction Γ X} {G H G' H' : SimpleGraph X}
    (hG : IsNearSchreierGraph α G) (hH : IsKeyFobCompletion G H)
    (hG' : IsNearSchreierGraph α G') (hH' : IsKeyFobCompletion G' H') :
    ∃ K, ∀ x y, H'.dist x y ≤ K * H.dist x y := by
  obtain ⟨S, hS, -, u, hu, rfl⟩ := hG
  obtain ⟨S', -, hS', u', hu', rfl⟩ := hG'
  obtain ⟨k, E, hE, hadj⟩ := exists_edges hS hu hS' hu'
  obtain ⟨a, ha⟩ := (hE.image fun p ↦ H'.dist p.1 p.2).bddAbove
  obtain ⟨b, hb⟩ :=
    (hH.2.1.image (Sym2.lift ⟨fun x y ↦ H'.dist x y, fun _ _ ↦ SimpleGraph.dist_comm⟩)).bddAbove
  have h : ∃ K, ∀ x y, H.Adj x y → H'.dist x y ≤ K := by
    refine ⟨k + a + b, fun x y hxy ↦ ?_⟩
    by_cases h : (schreierGraph S u).Adj x y
    · rcases hadj x y h with h | h | h
      · have h1 : H'.dist x y ≤ a := ha ⟨(x, y), h, rfl⟩
        omega
      · have h1 : H'.dist y x ≤ a := ha ⟨(y, x), h, rfl⟩
        rw [SimpleGraph.dist_comm]
        omega
      · have h1 : H'.dist x y ≤ k := (h.of_le hH'.1).dist_le
        omega
    · have h1 : H'.dist x y ≤ b := hb ⟨s(x, y), ⟨hxy, h⟩, rfl⟩
      omega
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hH.2.2.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil =>
    rw [SimpleGraph.dist_self]
    exact Nat.zero_le _
  | @cons x y z hxy q ih =>
    have h1 := hK x y hxy
    have h2 : H'.dist x z ≤ H'.dist x y + H'.dist y z := hH'.2.2.dist_triangle
    rw [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one]
    exact h2.trans (by linarith)

/-- Two growth functions `f`, `g` of the same near action: `f n ≤ g (K n + c)` for all `n`, with two
constants. -/
theorem IsGrowthFunction.exists_le {α : NearAction Γ X} {f g : ℕ → ℝ}
    (hf : IsGrowthFunction α f) (hg : IsGrowthFunction α g) :
    ∃ K c : ℕ, ∀ n, f n ≤ g (K * n + c) := by
  obtain ⟨G, H, hG, hH, x, rfl⟩ := hf
  obtain ⟨G', H', hG', hH', x', rfl⟩ := hg
  obtain ⟨K, hK⟩ := exists_dist_le hG hH hG' hH'
  refine ⟨K, H'.dist x' x, fun n ↦ ?_⟩
  unfold graphGrowth
  refine Nat.cast_le.2 (Set.ncard_le_ncard (fun y hy ↦ ?_) (hH'.finite_ball hG' x' _))
  change H'.dist x' y ≤ _
  have h1 : H'.dist x' y ≤ H'.dist x' x + H'.dist x y := hH'.2.2.dist_triangle
  have h2 := hK x y
  have h3 : K * H.dist x y ≤ K * n := Nat.mul_le_mul_left K hy
  exact h1.trans (by linarith)

theorem IsGrowthFunction.monotone {α : NearAction Γ X} {f : ℕ → ℝ} (hf : IsGrowthFunction α f) :
    Monotone f := by
  obtain ⟨G, H, hG, hH, x, rfl⟩ := hf
  intro m n hmn
  unfold graphGrowth
  refine Nat.cast_le.2 (Set.ncard_le_ncard (fun y hy ↦ ?_) (hH.finite_ball hG x n))
  exact le_trans hy hmn

theorem IsGrowthFunction.nonneg {α : NearAction Γ X} {f : ℕ → ℝ} (hf : IsGrowthFunction α f)
    (n : ℕ) : 0 ≤ f n := by
  obtain ⟨G, H, hG, hH, x, rfl⟩ := hf
  unfold graphGrowth
  exact Nat.cast_nonneg _

theorem AsympLE.of_le {f g : ℕ → ℝ} (hg : Monotone g) (h0 : ∀ n, 0 ≤ g n) (K c : ℕ)
    (h : ∀ n, f n ≤ g (K * n + c)) : AsympLE f g := by
  refine ⟨K + c + 1 + ⌈g c⌉₊, by omega, fun n ↦ ?_⟩
  set C : ℕ := K + c + 1 + ⌈g c⌉₊ with hC
  have hC1 : (1 : ℝ) ≤ C := by
    have : 1 ≤ C := by omega
    exact_mod_cast this
  have h1 : 0 ≤ (C : ℝ) * g (C * n) := mul_nonneg (by linarith) (h0 _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 : f 0 ≤ g c := by simpa using h 0
    have h3 : g c ≤ (C : ℝ) := by
      refine (Nat.le_ceil (g c)).trans ?_
      have : ⌈g c⌉₊ ≤ C := by omega
      exact_mod_cast this
    linarith
  · have h2 : K * n + c ≤ C * n := by
      have h3 : c ≤ c * n := Nat.le_mul_of_pos_right c hn
      have h4 : (K + c) * n ≤ C * n := Nat.mul_le_mul_right n (by omega)
      have h5 : (K + c) * n = K * n + c * n := Nat.add_mul K c n
      omega
    have h3 : f n ≤ g (C * n) := (h n).trans (hg h2)
    have h4 : g (C * n) ≤ C * g (C * n) := le_mul_of_one_le_left (h0 _) hC1
    linarith

/-- The growth of a near action does not depend on the choices. -/
theorem IsGrowthFunction.asympLE {α : NearAction Γ X} {f g : ℕ → ℝ}
    (hf : IsGrowthFunction α f) (hg : IsGrowthFunction α g) : AsympLE f g := by
  obtain ⟨K, c, h⟩ := hf.exists_le hg
  exact .of_le hg.monotone hg.nonneg K c h

/-- A near action of finite type on a nonempty set has a growth function. -/
theorem exists_isGrowthFunction [Nonempty X] {α : NearAction Γ X} (h : IsFiniteType α) :
    ∃ f, IsGrowthFunction α f := by
  obtain ⟨G, hG, hfin⟩ := h
  choose out hout using fun c : G.ConnectedComponent ↦ Quot.exists_rep c
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let E : Set (Sym2 X) := Set.range fun c ↦ s(x₀, out c)
  have hconn : (G ⊔ SimpleGraph.fromEdgeSet E).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨x₀, fun x ↦ ?_⟩
    have h1 : G.Reachable (out (G.connectedComponentMk x)) x :=
      SimpleGraph.ConnectedComponent.exact (hout _)
    have h2 : (G ⊔ SimpleGraph.fromEdgeSet E).Reachable x₀ (out (G.connectedComponentMk x)) := by
      by_cases h : x₀ = out (G.connectedComponentMk x)
      · exact (congrArg ((G ⊔ SimpleGraph.fromEdgeSet E).Reachable x₀) h).mp
          (SimpleGraph.Reachable.refl x₀)
      · refine SimpleGraph.Adj.reachable ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ?_))
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨_, rfl⟩, h⟩
    exact h2.trans (h1.mono le_sup_left)
  refine ⟨_, G, G ⊔ SimpleGraph.fromEdgeSet E, hG, ⟨le_sup_left, ?_, hconn⟩, x₀, rfl⟩
  refine (Set.finite_range fun c ↦ s(x₀, out c)).subset fun e he ↦ ?_
  rw [SimpleGraph.edgeSet_sup] at he
  have he' : e ∈ (SimpleGraph.fromEdgeSet E).edgeSet := Or.resolve_left he.1 he.2
  rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
  exact he'.1

/-! ## The action of a group on itself -/

/-- Each permutation is a near permutation. -/
def ofPermHom (X : Type*) : Equiv.Perm X →* NearPerm X where
  toFun σ := NearPerm.mk (.ofPerm σ)
  map_one' := (NearPerm.mk_eq_mk (f := .ofPerm 1) (g := .one X)).2
    (Eventually.of_forall fun x ↦ ⟨Set.mem_univ x, Set.mem_univ x, rfl⟩)
  map_mul' σ τ := (NearPerm.mk_eq_mk (f := .ofPerm (σ * τ))
    (g := (CofiniteBijection.ofPerm σ).comp (.ofPerm τ))).2
    (Eventually.of_forall fun x ↦ ⟨Set.mem_univ x,
      CofiniteBijection.mem_comp_source.2 ⟨Set.mem_univ x, Set.mem_univ _⟩, rfl⟩)

/-- A permutation is trivial as a near permutation if it moves only finitely many points. -/
theorem ofPermHom_eq_one {σ : Equiv.Perm X} : ofPermHom X σ = 1 ↔ {x | σ x ≠ x}.Finite := by
  have h : ofPermHom X σ = 1 ↔ (CofiniteBijection.ofPerm σ).Near (.one X) :=
    NearPerm.mk_eq_mk (f := .ofPerm σ) (g := .one X)
  rw [h]
  constructor
  · intro h
    have h' : ∀ᶠ x in cofinite, σ x = x := Eventually.mono h fun x hx ↦ hx.2.2
    exact eventually_cofinite.1 h'
  · intro h
    have h' : ∀ᶠ x in cofinite, σ x = x := eventually_cofinite.2 h
    exact Eventually.mono h' fun x hx ↦ ⟨Set.mem_univ x, Set.mem_univ x, hx⟩

/-- Left multiplication by `s`. -/
def leftMul (s : Γ) : CofiniteBijection Γ := .ofPerm (MulAction.toPerm s)

/-- The action of `Γ` on itself by left multiplication, as a near action. -/
def leftNearAction (Γ : Type*) [Group Γ] : NearAction Γ Γ :=
  (ofPermHom Γ).comp (MulAction.toPermHom Γ Γ)

theorem within_leftMul {S : Set Γ} {s : Γ} (hs : s ∈ S ∨ s⁻¹ ∈ S) (x : Γ) :
    Within (schreierGraph S leftMul) 1 (s * x) x := by
  by_cases hx : s * x = x
  · rw [hx]
    exact .refl _ _ _
  · refine .of_adj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hx, ?_⟩)
    rcases hs with h | h
    · exact Or.inr ⟨s, h, Set.mem_univ _, rfl⟩
    · exact Or.inl ⟨s⁻¹, h, Set.mem_univ _, inv_mul_cancel_left s x⟩

theorem within_prod {S : Set Γ} (w : List Γ) (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) :
    Within (schreierGraph S leftMul) w.length w.prod 1 := by
  induction w with
  | nil =>
    rw [List.prod_nil]
    exact .refl _ _ _
  | cons s w ih =>
    have h1 := within_leftMul (hw s List.mem_cons_self) w.prod
    have h2 := ih fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact h1.trans h2

theorem exists_word_of_walk {S : Set Γ} {x y : Γ} (p : (schreierGraph S leftMul).Walk x y) :
    ∃ w : List Γ, w.length ≤ p.length ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod * y = x := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons x y z h q ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨s, hs, -, e⟩ | ⟨s, hs, -, e⟩
    · have e' : s * x = y := e
      refine ⟨s⁻¹ :: w, Nat.succ_le_succ h1, fun t ht ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact Or.inr (by rwa [inv_inv])
        · exact h2 t ht
      · rw [List.prod_cons, mul_assoc, h3, ← e', inv_mul_cancel_left]
    · have e' : s * y = x := e
      refine ⟨s :: w, Nat.succ_le_succ h1, fun t ht ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact Or.inl hs
        · exact h2 t ht
      · rw [List.prod_cons, mul_assoc, h3, e']

theorem connected_leftMul {S : Set Γ} (hS : Subgroup.closure S = ⊤) :
    (schreierGraph S leftMul).Connected := by
  have key : ∀ g x : Γ, (schreierGraph S leftMul).Reachable (g * x) x := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact fun x ↦ (within_leftMul (Or.inl hs) x).reachable
    | one =>
      intro x
      exact (congrArg (fun y ↦ (schreierGraph S leftMul).Reachable y x) (one_mul x)).mpr
        (SimpleGraph.Reachable.refl x)
    | mul a b _ _ iha ihb =>
      intro x
      rw [mul_assoc]
      exact (iha (b * x)).trans (ihb x)
    | inv a _ ih =>
      intro x
      have h := ih (a⁻¹ * x)
      rw [mul_inv_cancel_left] at h
      exact h.symm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun g ↦ ?_⟩
  have h := key g 1
  rw [mul_one] at h
  exact h.symm

/-- The growth function of a group, counted by words, is a growth function of the action of the
group on itself by left multiplication. -/
theorem isGrowthFunction_wordBall {S : Set Γ} (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) :
    IsGrowthFunction (leftNearAction Γ) fun n ↦ ((wordBall S n).ncard : ℝ) := by
  have hconn := connected_leftMul hS'
  refine ⟨schreierGraph S leftMul, schreierGraph S leftMul,
    ⟨S, hS, hS', leftMul, fun _ _ ↦ rfl, rfl⟩, ⟨le_rfl, by simp, hconn⟩, 1, ?_⟩
  funext n
  have h : {x | (schreierGraph S leftMul).dist 1 x ≤ n} = wordBall S n := by
    ext g
    constructor
    · intro hg
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist g 1
      obtain ⟨w, h1, h2, h3⟩ := exists_word_of_walk p
      rw [mul_one] at h3
      refine ⟨w, h1.trans ?_, h2, h3⟩
      rw [hp, SimpleGraph.dist_comm]
      exact hg
    · rintro ⟨w, h1, h2, rfl⟩
      change (schreierGraph S leftMul).dist 1 w.prod ≤ n
      rw [SimpleGraph.dist_comm]
      exact (within_prod w h2).dist_le.trans h1
  rw [graphGrowth, h]

end NearGrowth

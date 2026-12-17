import GroupApproximation.PrimeGroups.Groups
import GroupApproximation.PrimeGroups.Sort

/-!
# Addresses in the top dimension

Let `G` be a group with a left invariant metric whose balls are finite, for example a word metric of
a finitely generated group.  Let `G` act on a simplicial complex `B` of dimension at most `k + 1`
that is acyclic over `R`, with finite stabilizers, where `k ≥ 1`.
If cycles of dimension less than `k` can be filled in `G` at a bounded scale,
but those of dimension `k` cannot, then the holes of `G` have addresses in dimension `k`
(`hasAddresses_of_top`).  For a finitely generated group the two conditions say that `G` is of type
`FP_k` but not of type `FP_(k + 1)` over `R`, by Brown's criterion.  This is not used here.

**The complex** is given by a family `faces` of finite sets of vertices.  A list of vertices is a
simplex if all its entries lie in one member of the family (`simplices`); repetitions are allowed,
and the order matters.  `ActsOn` collects the conditions.

**The proof.**  There is an equivariant chain map `Φ` from the lists of elements of `G` to the lists
of vertices (`exists_equivariant`).  The boundary of `Φ (1 * w)` is `Φ w`, for a cycle `w`; and
since there are no simplices of dimension `k + 2`, the chain `Φ (1 * w)` is determined by `Φ w`, up
to the order of the entries.  So `sort (Φ (1 * w))` depends only on `Φ w`.  If `w` can be filled at
scale `s`, then it contains only simplices of the part `B(s)` of `B`, which has finitely many orbits
(`Near`).  On the other hand, if it contained only such simplices for every cycle `w` of scale `s₀`,
then one could go back to `G` by a map of vertices, and fill all these cycles at one scale.  So for
some cycle `z` there is a simplex `β` outside of `B(s)` with a coefficient that is not `0`.  The
counter is the coefficient of `β`.  It is `0` for a cycle of bounded size that is far from the point
`1`, because the filling is near the cycle, and the stabilizers are finite.

This is part 6 of the page `research/holes-with-addresses-make-a-group-prime.md`.

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. The complex -/

/-- All points of `A` are vertices of one simplex. -/
def InFace {V : Type w} (faces : Set (Finset V)) (A : Set V) : Prop :=
  ∃ σ ∈ faces, ∀ v ∈ A, v ∈ σ

/-- The simplices with `n` entries, as lists: repetitions are allowed. -/
def simplices {V : Type w} (faces : Set (Finset V)) (n : ℕ) : Set (List V) :=
  listsOf (InFace faces) n

/-- `G` acts on the simplicial complex given by `faces`.  The complex has dimension at most `d`, the
stabilizers of the vertices are finite, and the augmented complex of all lists has no homology. -/
structure ActsOn (R : Type u) [CommRing R] (G : Type v) [Group G] {V : Type w} [MulAction G V]
    (faces : Set (Finset V)) (d : ℕ) : Prop where
  nonempty : faces.Nonempty
  invariant : ∀ (g : G), ∀ σ ∈ faces, ∃ τ ∈ faces, ∀ v ∈ σ, g • v ∈ τ
  card_le : ∀ σ ∈ faces, σ.card ≤ d + 1
  finite_stabilizer : ∀ v : V, (MulAction.stabilizer G v : Set G).Finite
  acyclic : ∀ (n : ℕ), ∀ c ∈ Finsupp.supported R R (simplices faces n), bd c = 0 →
    ∃ b ∈ Finsupp.supported R R (simplices faces (n + 1)), bd b = c

theorem inFace_anti {V : Type w} {faces : Set (Finset V)} (A B : Set V) (h : A ⊆ B)
    (hB : InFace faces B) : InFace faces A := by
  obtain ⟨σ, hσ, hB⟩ := hB
  exact ⟨σ, hσ, fun v hv ↦ hB v (h hv)⟩

theorem cone_mem_len {R : Type u} [CommRing R] {X : Type v} (x : X) {n : ℕ} {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (len n)) :
    cone x c ∈ Finsupp.supported R R (len (n + 1)) := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [cone_simplex]
  exact simplex_mem (congrArg Nat.succ hl)

section Map

variable {R : Type u} [CommRing R] {G : Type v} [Group G] {V : Type w} [MulAction G V]
  {faces : Set (Finset V)} {d : ℕ}

theorem push_smul_mem (hB : ActsOn R G faces d) (g : G) {n : ℕ} {c : Chain R V}
    (hc : c ∈ Finsupp.supported R R (simplices faces n)) :
    push (fun v ↦ g • v) c ∈ Finsupp.supported R R (simplices faces n) := by
  refine map_mem (fun l hl ↦ ?_) hc
  obtain ⟨hn, σ, hσ, hl⟩ := hl
  obtain ⟨τ, hτ, hστ⟩ := hB.invariant g σ hσ
  rw [push_simplex]
  refine simplex_mem ⟨by rw [List.length_map, hn], τ, hτ, fun v hv ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact hστ x (hl x hx)

theorem push_smul_push (g h : G) (c : Chain R V) :
    push (fun v ↦ g • v) (push (fun v ↦ h • v) c) = push (fun v ↦ (g * h) • v) c := by
  have e : (fun v : V ↦ g • v) ∘ (fun v ↦ h • v) = fun v ↦ (g * h) • v :=
    funext fun v ↦ (mul_smul g h v).symm
  rw [push_push, e]

theorem push_mul_mem_len (g : G) {n : ℕ} {c : Chain R G}
    (hc : c ∈ Finsupp.supported R R (len n)) :
    push (fun x ↦ g * x) c ∈ Finsupp.supported R R (len n) := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [push_simplex]
  exact simplex_mem ((List.length_map _).trans hl)

/-! ## 2. An equivariant chain map -/

open Classical in
/-- A chain with boundary `c`, if there is one. -/
def filler (faces : Set (Finset V)) (n : ℕ) (c : Chain R V) : Chain R V :=
  if h : ∃ b ∈ Finsupp.supported R R (simplices faces (n + 1)), bd b = c then h.choose else 0

theorem filler_spec (hB : ActsOn R G faces d) {n : ℕ} {c : Chain R V}
    (hc : c ∈ Finsupp.supported R R (simplices faces n)) (hz : bd c = 0) :
    filler faces n c ∈ Finsupp.supported R R (simplices faces (n + 1)) ∧
      bd (filler faces n c) = c := by
  have h := hB.acyclic n c hc hz
  unfold filler
  rw [dif_pos h]
  exact h.choose_spec

/-- One step of the chain map: a list that begins with `1` goes to a filling of the image of its
boundary, and the other lists are translates. -/
def phiList (faces : Set (Finset V)) (n : ℕ) (K : Chain R G →ₗ[R] Chain R V) :
    List G → Chain R V
  | [] => 0
  | g :: l =>
    push (fun v ↦ g • v) (filler faces n (K (bd (simplex (1 :: l.map fun x ↦ g⁻¹ * x)))))

/-- The chain map on lists of length `n`. -/
def phi (R : Type u) [CommRing R] (G : Type v) [Group G] {V : Type w} [MulAction G V]
    (faces : Set (Finset V)) : ℕ → (Chain R G →ₗ[R] Chain R V)
  | 0 => Finsupp.linearCombination R fun _ ↦ simplex []
  | n + 1 => Finsupp.linearCombination R (phiList faces n (phi R G faces n))

theorem phi_zero (l : List G) :
    phi R G faces 0 (simplex l) = (simplex [] : Chain R V) := by
  rw [phi, linearCombination_simplex]

theorem phi_cons (n : ℕ) (g : G) (l : List G) : phi R G faces (n + 1) (simplex (g :: l))
    = push (fun v ↦ g • v)
      (filler faces n (phi R G faces n (bd (simplex (1 :: l.map fun x ↦ g⁻¹ * x))))) := by
  rw [phi, linearCombination_simplex, phiList]

/-- The translate of the list that begins with `1`. -/
theorem push_mul_normal (g : G) (l : List G) :
    push (fun x ↦ g * x) (simplex (1 :: l.map fun x ↦ g⁻¹ * x) : Chain R G)
      = simplex (g :: l) := by
  have e : (fun x : G ↦ g * x) ∘ (fun x ↦ g⁻¹ * x) = id :=
    funext fun x ↦ mul_inv_cancel_left g x
  rw [push_simplex, List.map_cons, List.map_map, e, List.map_id, mul_one]

/-- What is needed of the chain map on lists of length `n`. -/
structure Good (R : Type u) [CommRing R] (G : Type v) [Group G] {V : Type w} [MulAction G V]
    (faces : Set (Finset V)) (n : ℕ) : Prop where
  mem : ∀ c ∈ Finsupp.supported R R (len n),
    phi R G faces n c ∈ Finsupp.supported R R (simplices faces n)
  equi : ∀ (g : G), ∀ c ∈ Finsupp.supported R R (len n),
    phi R G faces n (push (fun x ↦ g * x) c) = push (fun v ↦ g • v) (phi R G faces n c)
  cyc : ∀ c ∈ Finsupp.supported R R (len n), bd c = 0 → bd (phi R G faces n c) = 0

theorem good_zero (hB : ActsOn R G faces d) : Good R G faces 0 := by
  obtain ⟨σ, hσ⟩ := hB.nonempty
  refine ⟨fun c hc ↦ map_mem (fun l _ ↦ ?_) hc, fun g c hc ↦ ?_, fun c hc _ ↦ ?_⟩
  · rw [phi_zero]
    exact simplex_mem ⟨rfl, σ, hσ, fun v hv ↦ absurd hv List.not_mem_nil⟩
  · refine eq_on (f := phi R G faces 0 ∘ₗ push fun x : G ↦ g * x)
      (g := (push fun v : V ↦ g • v) ∘ₗ phi R G faces 0) (fun l _ ↦ ?_) hc
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_simplex, phi_zero, phi_zero, push_simplex,
      List.map_nil]
  · refine eq_on (f := bd ∘ₗ phi R G faces 0) (g := 0) (fun l _ ↦ ?_) hc
    rw [LinearMap.comp_apply, phi_zero, bd_nil, LinearMap.zero_apply]

theorem good_succ (hB : ActsOn R G faces d) {n : ℕ} (hP : Good R G faces n) :
    Good R G faces (n + 1) ∧ ∀ c ∈ Finsupp.supported R R (len (n + 1)),
      bd (phi R G faces (n + 1) c) = phi R G faces n (bd c) := by
  -- the boundary of the list that begins with `1`
  have hy : ∀ (g : G) (l : List G), l.length = n →
      bd (simplex (1 :: l.map fun x ↦ g⁻¹ * x) : Chain R G) ∈ Finsupp.supported R R (len n) :=
    fun g l hl ↦ bd_mem_len (simplex_mem (congrArg Nat.succ ((List.length_map _).trans hl)))
  have hf := fun (g : G) (l : List G) (hl : l.length = n) ↦
    filler_spec hB (hP.mem _ (hy g l hl)) (hP.cyc _ (hy g l hl) (bd_bd _))
  have hC : ∀ c ∈ Finsupp.supported R R (len (n + 1)),
      bd (phi R G faces (n + 1) c) = phi R G faces n (bd c) := by
    refine fun c hc ↦ eq_on (f := bd ∘ₗ phi R G faces (n + 1)) (g := phi R G faces n ∘ₗ bd)
      (fun l hl ↦ ?_) hc
    cases l with
    | nil => exact absurd hl (Nat.succ_ne_zero n).symm
    | cons g l =>
      have hl' : l.length = n := Nat.succ.inj hl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, phi_cons, bd_push, (hf g l hl').2,
        ← hP.equi g _ (hy g l hl'), ← bd_push, push_mul_normal]
  refine ⟨⟨fun c hc ↦ map_mem (fun l hl ↦ ?_) hc, fun h c hc ↦ ?_, fun c hc hz ↦ ?_⟩, hC⟩
  · cases l with
    | nil => exact absurd hl (Nat.succ_ne_zero n).symm
    | cons g l =>
      rw [phi_cons]
      exact push_smul_mem hB g (hf g l (Nat.succ.inj hl)).1
  · refine eq_on (f := phi R G faces (n + 1) ∘ₗ push fun x : G ↦ h * x)
      (g := (push fun v : V ↦ h • v) ∘ₗ phi R G faces (n + 1)) (fun l hl ↦ ?_) hc
    cases l with
    | nil => exact absurd hl (Nat.succ_ne_zero n).symm
    | cons g l =>
      have e : (fun x : G ↦ (h * g)⁻¹ * x) ∘ (fun x ↦ h * x) = fun x ↦ g⁻¹ * x :=
        funext fun x ↦ by
          change (h * g)⁻¹ * (h * x) = g⁻¹ * x
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, push_simplex, List.map_cons, phi_cons,
        phi_cons, push_smul_push, List.map_map, e]
  · rw [hC c hc, hz, map_zero]

theorem good (hB : ActsOn R G faces d) (n : ℕ) : Good R G faces n := by
  induction n with
  | zero => exact good_zero hB
  | succ n ih => exact (good_succ hB ih).1

/-- **There is an equivariant chain map** from the lists of elements of `G` to the simplices. -/
theorem exists_equivariant (hB : ActsOn R G faces d) : ∃ Φ : Chain R G →ₗ[R] Chain R V,
    Φ (simplex []) = simplex [] ∧ (∀ c, bd (Φ c) = Φ (bd c)) ∧
      (∀ n, ∀ c ∈ Finsupp.supported R R (len n),
        Φ c ∈ Finsupp.supported R R (simplices faces n)) ∧
        ∀ (g : G) (c : Chain R G), Φ (push (fun x ↦ g * x) c) = push (fun v ↦ g • v) (Φ c) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Chain R G →ₗ[R] Chain R V, Φ = Finsupp.linearCombination R
    fun l ↦ phi R G faces l.length (simplex l) := ⟨_, rfl⟩
  have key : ∀ n, ∀ c ∈ Finsupp.supported R R (len n), Φ c = phi R G faces n c := by
    refine fun n c hc ↦ eq_on (fun l hl ↦ ?_) hc
    have hl' : l.length = n := hl
    rw [hΦ, linearCombination_simplex, hl']
  refine ⟨Φ, ?_, fun c ↦ ?_, fun n c hc ↦ ?_, fun g c ↦ ?_⟩
  · rw [key 0 (simplex []) (simplex_mem rfl), phi_zero]
  · have e : (bd ∘ₗ Φ : Chain R G →ₗ[R] Chain R V) = Φ ∘ₗ bd := chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      cases l with
      | nil => rw [key 0 (simplex []) (simplex_mem rfl), phi_zero, bd_nil, bd_nil, map_zero]
      | cons g l =>
        have hl : (simplex (g :: l) : Chain R G) ∈ Finsupp.supported R R (len (l.length + 1)) :=
          simplex_mem rfl
        rw [key _ _ hl, (good_succ hB (good hB l.length)).2 _ hl, key _ _ (bd_mem_len hl)]
    exact LinearMap.congr_fun e c
  · rw [key n c hc]
    exact (good hB n).mem c hc
  · have e : (Φ ∘ₗ push fun x : G ↦ g * x : Chain R G →ₗ[R] Chain R V)
        = (push fun v : V ↦ g • v) ∘ₗ Φ := chain_hom_ext fun l ↦ by
      have hl : (simplex l : Chain R G) ∈ Finsupp.supported R R (len l.length) := simplex_mem rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, key _ _ (push_mul_mem_len g hl), key _ _ hl,
        (good hB l.length).equi g _ hl]
    exact LinearMap.congr_fun e c

/-! ## 3. Finite stabilizers -/

theorem finite_transporter (hB : ActsOn R G faces d) (x y : V) : {h : G | h • x = y}.Finite := by
  rcases Set.eq_empty_or_nonempty {h : G | h • x = y} with e | ⟨h₀, hh₀⟩
  · rw [e]
    exact Set.finite_empty
  · refine ((hB.finite_stabilizer x).image fun h ↦ h₀ * h).subset fun h hh ↦
      ⟨h₀⁻¹ * h, MulAction.mem_stabilizer_iff.2 ?_, mul_inv_cancel_left h₀ h⟩
    have e₁ : h • x = y := hh
    have e₂ : h₀ • x = y := hh₀
    rw [mul_smul, e₁, ← e₂, inv_smul_smul]

end Map

theorem finite_within {X : Type v} {A : Set X} (hA : A.Finite) (n : ℕ) : (within n A).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton []).subset fun l hl ↦ List.eq_nil_of_length_eq_zero hl.1
  | succ n ih =>
    refine (Set.Finite.image2 List.cons hA ih).subset fun l hl ↦ ?_
    cases l with
    | nil => exact absurd hl.1 (Nat.succ_ne_zero n).symm
    | cons x l =>
      exact ⟨x, hl.2 x List.mem_cons_self, l, ⟨Nat.succ.inj hl.1,
        fun y hy ↦ hl.2 y (List.mem_cons_of_mem x hy)⟩, rfl⟩

theorem finite_verts {R : Type u} [CommRing R] {X : Type v} (c : Chain R X) :
    (verts c).Finite := by
  have e : verts c ⊆ ⋃ l ∈ (↑c.support : Set (List X)), {x | x ∈ l} := by
    rintro x ⟨l, hl, hx⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 hl) hx
  exact (c.support.finite_toSet.biUnion fun l _ ↦ l.finite_toSet).subset e

section Metric

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [PseudoMetricSpace G]
  [IsIsometricSMul G G] {V : Type w} [MulAction G V] {faces : Set (Finset V)} {d : ℕ}

/-- **The image of a set of bounded size is a translate of a part of a finite set.** -/
theorem exists_supports (hball : ∀ r : ℝ, (Metric.closedBall (1 : G) r).Finite)
    {Φ : Chain R G →ₗ[R] Chain R V}
    (hmem : ∀ n, ∀ c ∈ Finsupp.supported R R (len n),
      Φ c ∈ Finsupp.supported R R (simplices faces n))
    (hequi : ∀ (g : G) (c : Chain R G), Φ (push (fun x ↦ g * x) c) = push (fun v ↦ g • v) (Φ c))
    (N : ℕ) : ∃ K : ℝ → Set V, (∀ r, (K r).Finite) ∧ ∀ (r : ℝ) (g : G) (n : ℕ), n ≤ N →
      ∀ c ∈ Finsupp.supported R R (within n (Metric.closedBall g r)),
        Φ c ∈ Finsupp.supported R R (within n {v | g⁻¹ • v ∈ K r}) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → Set V, ∀ r, K r = ⋃ n ∈ Set.Iic N,
    ⋃ l ∈ within n (Metric.closedBall (1 : G) r), verts (Φ (simplex l)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨K, fun r ↦ ?_, fun r g n hn c hc ↦ map_mem (fun l hl ↦ ?_) hc⟩
  · rw [hK]
    exact (Set.finite_Iic N).biUnion fun n _ ↦
      (finite_within (hball r) n).biUnion fun l _ ↦ finite_verts _
  -- translate the list to the point `1`
  obtain ⟨m, hm⟩ : ∃ m : List G, m = l.map fun x ↦ g⁻¹ * x := ⟨_, rfl⟩
  have hml : push (fun x ↦ g * x) (simplex m : Chain R G) = simplex l := by
    have e : (fun x : G ↦ g * x) ∘ (fun x ↦ g⁻¹ * x) = id :=
      funext fun x ↦ mul_inv_cancel_left g x
    rw [push_simplex, hm, List.map_map, e, List.map_id]
  have hm' : m ∈ within n (Metric.closedBall (1 : G) r) := by
    rw [hm]
    refine ⟨(List.length_map _).trans hl.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h : dist (g⁻¹ * x) 1 = dist x g := by
      rw [← dist_mul_left g (g⁻¹ * x) 1, mul_inv_cancel_left, mul_one]
    exact Metric.mem_closedBall.2 (h.le.trans (Metric.mem_closedBall.1 (hl.2 x hx)))
  have hΦ := (Finsupp.mem_supported R _).1 (hmem n (simplex m) (simplex_mem hm'.1))
  rw [← hml, hequi]
  refine map_mem (S := (↑(Φ (simplex m)).support : Set (List V))) (fun p hp ↦ ?_)
    ((Finsupp.mem_supported R _).2 subset_rfl)
  rw [push_simplex]
  refine simplex_mem ⟨(List.length_map _).trans (hΦ hp).1, fun v hv ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  change g⁻¹ • g • x ∈ K r
  rw [inv_smul_smul, hK]
  exact Set.mem_biUnion (Set.mem_Iic.2 hn) (Set.mem_biUnion hm' ⟨p, hp, hx⟩)

/-! ## 4. The way back -/

/-- **From the vertices to the group.**  The vertices near `g` go to elements near `g`. -/
theorem exists_gamma (hB : ActsOn R G faces d) {K : Set V} (hK : K.Finite) :
    ∃ (γ : V → G) (ρ : ℝ), 0 ≤ ρ ∧ ∀ (g : G) (v : V), g⁻¹ • v ∈ K → dist (γ v) g ≤ ρ := by
  have hF : {h : G | ∃ x ∈ K, h • x ∈ K}.Finite := by
    refine (hK.biUnion fun x _ ↦ hK.biUnion fun y _ ↦ finite_transporter hB x y).subset ?_
    rintro h ⟨x, hx, hy⟩
    exact Set.mem_biUnion hx (Set.mem_biUnion hy rfl)
  obtain ⟨ρ, hρ⟩ := (hF.image fun h ↦ dist (1 : G) h).bddAbove
  have hex : ∀ v : V, ∃ γ : G, (∃ g : G, g⁻¹ • v ∈ K) → γ⁻¹ • v ∈ K := by
    intro v
    by_cases h : ∃ g : G, g⁻¹ • v ∈ K
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  choose γ hγ using hex
  refine ⟨γ, max ρ 0, le_max_right _ _, fun g v hg ↦ ?_⟩
  have h₁ : ((γ v)⁻¹ * g) • g⁻¹ • v ∈ K := by
    rw [mul_smul, smul_inv_smul]
    exact hγ v ⟨g, hg⟩
  have h₂ : dist (1 : G) ((γ v)⁻¹ * g) ≤ ρ := hρ ⟨_, ⟨g⁻¹ • v, hg, h₁⟩, rfl⟩
  have h₃ : dist (γ v) g = dist (1 : G) ((γ v)⁻¹ * g) := by
    rw [← dist_mul_left (γ v) 1 ((γ v)⁻¹ * g), mul_one, mul_inv_cancel_left]
  exact h₃.le.trans (h₂.trans (le_max_left _ _))

end Metric

section Models

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w} [PseudoMetricSpace X]
  [PseudoMetricSpace Y]

omit [PseudoMetricSpace Y] in
/-- The filling by cones, if the control is known only for short lists of small diameter. -/
theorem fill_mem_of_small {D : Chain R X →ₗ[R] Chain R Y} {v : X → Y} {S : Set X → Set Y}
    (hS : Monotone S) (hv : ∀ A : Set X, ∀ x ∈ A, v x ∈ S A) {N : ℕ} {s : ℝ}
    (hDS : ∀ l : List X, l.length ≤ N → Small s l →
      D (simplex l) ∈ Finsupp.supported R R (within l.length (S (pts l)))) (n : ℕ) :
    n ≤ N → ∀ A : Set X, (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ s) →
      ∀ c ∈ Finsupp.supported R R (within n A),
        fill D v n c ∈ Finsupp.supported R R (within (n + 1) (S A)) := by
  induction n with
  | zero =>
    intro _ A _ c _
    rw [fill_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro hn A hA c hc
    refine map_mem (fun l hl ↦ ?_) hc
    cases l with
    | nil => exact absurd hl.1 (Nat.succ_ne_zero _).symm
    | cons x l =>
      rw [fill_cons]
      refine cone_mem (hv A x (hl.2 x List.mem_cons_self))
        (Submodule.sub_mem _ ?_ (ih (Nat.le_of_succ_le hn) A hA _ (bd_simplex_mem _ n hl)))
      have h := hDS (x :: l) (hl.1.le.trans hn) fun a ha b hb ↦ hA a (hl.2 a ha) b (hl.2 b hb)
      rw [hl.1] at h
      exact supported_le (within_mono _ (hS fun y hy ↦ hl.2 y hy)) h

/-- **Acyclic models**, if the control is known only for short lists of small diameter. -/
theorem chainMap_mem_bounds_of_small {D : Chain R X →ₗ[R] Chain R Y} (h0 : D (simplex []) = 0)
    (hD : ∀ c, bd (D c) = D (bd c)) {S : Set X → Set Y} (hS : Monotone S) (v : X → Y)
    (hv : ∀ A : Set X, ∀ x ∈ A, v x ∈ S A) {k : ℕ} {s t : ℝ}
    (hDS : ∀ l : List X, l.length ≤ k + 1 → Small s l →
      D (simplex l) ∈ Finsupp.supported R R (within l.length (S (pts l))))
    (hst : ∀ A : Set X, (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ s) → ∀ x ∈ S A, ∀ y ∈ S A, dist x y ≤ t)
    {z : Chain R X} (hz : z ∈ cycles R X s k) : D z ∈ bounds R Y t k := by
  refine mem_bounds.2 ⟨fill D v (k + 1) z, ?_, ?_⟩
  · refine map_mem (fun l hl ↦ ?_) (mem_rips hz)
    exact mem_rips_of_within (hst (pts l) hl.2)
      (fill_mem_of_small hS hv hDS (k + 1) le_rfl (pts l) hl.2 _
        (simplex_mem ⟨hl.1, fun _ h ↦ h⟩))
  · have hc : z ∈ Finsupp.supported R R {l : List X | l.length = k + 1} := by
      refine supported_le ?_ (mem_rips hz)
      exact fun _ hl ↦ hl.1
    rw [bd_fill h0 hD k z hc, bd_eq_zero hz, map_zero, sub_zero]

end Models

section Top

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [PseudoMetricSpace G] {V : Type w}
  [MulAction G V] {faces : Set (Finset V)} {d : ℕ}

/-- **There and back.**  A cycle is homologous to its image under `Φ` and `γ`. -/
theorem there_and_back {Φ : Chain R G →ₗ[R] Chain R V} (h0 : Φ (simplex []) = simplex [])
    (hbd : ∀ c, bd (Φ c) = Φ (bd c)) {k : ℕ} {s : ℝ} {K : Set V}
    (hK : ∀ (g : G) (n : ℕ), n ≤ k + 1 →
      ∀ c ∈ Finsupp.supported R R (within n (Metric.closedBall g s)),
        Φ c ∈ Finsupp.supported R R (within n {v | g⁻¹ • v ∈ K}))
    {γ : V → G} {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : ∀ (g : G) (v : V), g⁻¹ • v ∈ K → dist (γ v) g ≤ ρ)
    {z : Chain R G} (hz : z ∈ cycles R G s k) :
    push γ (Φ z) - z ∈ bounds R G (2 * ρ + s) k := by
  have hself : ∀ (A : Set G), ∀ x ∈ A, x ∈ {x : G | ∃ g ∈ A, dist x g ≤ ρ} :=
    fun A x hx ↦ ⟨x, hx, (dist_self x).le.trans hρ⟩
  refine chainMap_mem_bounds_of_small (D := push γ ∘ₗ Φ - LinearMap.id)
    (S := fun A ↦ {x : G | ∃ g ∈ A, dist x g ≤ ρ}) ?_ ?_ ?_ id hself ?_ ?_ hz
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, h0, push_simplex,
      List.map_nil, sub_self]
  · intro c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.id_apply, map_sub, bd_push, hbd]
  · rintro A B h x ⟨g, hg, hx⟩
    exact ⟨g, h hg, hx⟩
  · intro l hl hls
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    cases l with
    | nil =>
      rw [h0, push_simplex, List.map_nil, sub_self]
      exact Submodule.zero_mem _
    | cons g l =>
      refine Submodule.sub_mem _ ?_ (simplex_mem ⟨rfl, fun x hx ↦ hself _ x hx⟩)
      have h : (simplex (g :: l) : Chain R G)
          ∈ Finsupp.supported R R (within (g :: l).length (Metric.closedBall g s)) :=
        simplex_mem ⟨rfl, fun x hx ↦ Metric.mem_closedBall.2 (hls x hx g List.mem_cons_self)⟩
      refine map_mem (fun m hm ↦ ?_) (hK g _ hl _ h)
      rw [push_simplex]
      refine simplex_mem ⟨(List.length_map _).trans hm.1, fun x hx ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact ⟨g, List.mem_cons_self, hγ g v (hm.2 v hv)⟩
  · rintro A hA x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩
    have h₁ := dist_triangle4 x g g' y
    have h₂ := hA g hg g' hg'
    rw [dist_comm g' y] at h₁
    linarith

/-- The points of `A` lie in one simplex, and in one translate of `K`. -/
def Near (G : Type v) [Group G] {V : Type w} [MulAction G V] (faces : Set (Finset V)) (K : Set V)
    (A : Set V) : Prop :=
  InFace faces A ∧ ∃ g : G, ∀ v ∈ A, g⁻¹ • v ∈ K

omit [PseudoMetricSpace G] in
theorem near_anti {K : Set V} (A B : Set V) (h : A ⊆ B) (hB : Near G faces K B) :
    Near G faces K A := by
  obtain ⟨h₁, g, hg⟩ := hB
  exact ⟨inFace_anti A B h h₁, g, fun v hv ↦ hg v (h hv)⟩

omit [PseudoMetricSpace G] in
/-- **Two chains of the top dimension with the same boundary** become equal when they are sorted. -/
theorem sort_eq_of_bd_eq [LinearOrder V] (hB : ActsOn R G faces d) {c c' : Chain R V}
    (hc : c ∈ Finsupp.supported R R (simplices faces (d + 1)))
    (hc' : c' ∈ Finsupp.supported R R (simplices faces (d + 1))) (h : bd c = bd c') :
    sort c = sort c' := by
  obtain ⟨b, hb, e⟩ := hB.acyclic (d + 1) (c - c') (Submodule.sub_mem _ hc hc') (by
    rw [map_sub, h, sub_self])
  have h₀ : sort b = 0 := by
    refine eq_on (f := (sort : Chain R V →ₗ[R] Chain R V)) (g := 0) (fun l hl ↦ ?_) hb
    obtain ⟨hn, σ, hσ, hl⟩ := hl
    rw [LinearMap.zero_apply]
    refine sort_eq_zero hl ?_
    have := hB.card_le σ hσ
    omega
  have h₁ := bd_sort b
  rw [h₀, map_zero, e, map_sub] at h₁
  exact sub_eq_zero.1 h₁.symm

/-! ## 5. The theorem -/

/-- **Addresses in the top dimension**, at the point `1`. -/
theorem groupHasAddresses_of_top [IsIsometricSMul G G] {k : ℕ} (hk1 : 1 ≤ k)
    (hball : ∀ r : ℝ, (Metric.closedBall (1 : G) r).Finite) (hB : ActsOn R G faces (k + 1))
    (hk : CoarselyAcyclic R G k) (hk' : ¬ CoarselyAcyclic R G (k + 1)) :
    GroupHasAddresses R G k := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨Φ, h0, hbd, hmem, hequi⟩ := exists_equivariant hB
  obtain ⟨K, hKfin, hK⟩ := exists_supports hball hmem hequi (k + 2)
  -- the scale of the holes
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ t, ∃ z ∈ cycles R G s₀ k, z ∉ bounds R G t k := by
    by_contra hcon
    refine hk' fun s ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t, cycles R G s k ≤ bounds R G t k := by
      by_contra ht
      exact hcon ⟨s, fun t ↦ by_contra fun hz ↦ ht ⟨t, fun z hz' ↦ by_contra fun hn ↦
        hz ⟨z, hz', hn⟩⟩⟩
    obtain ⟨t', ht'⟩ := hk s
    refine ⟨max t' t, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact (ht' j hj).trans (bounds_mono (le_max_left _ _) j)
    · rw [hj]
      exact ht.trans (bounds_mono (le_max_right _ _) k)
  refine ⟨hk1, hk, s₀, fun s hs ↦ ?_⟩
  obtain ⟨γ, ρ, hρ, hγ⟩ := exists_gamma hB (hKfin s)
  obtain ⟨z, hz, hzn⟩ := hs₀ (2 * ρ + max s 0)
  have hzs : z ∈ cycles R G s k := cycles_mono hs k hz
  -- the images of the lists of scale `s` lie in a part of the complex with finitely many orbits
  have hsmall : ∀ n, n + 1 ≤ k + 2 → ∀ c ∈ rips R G s (n + 1),
      Φ c ∈ Finsupp.supported R R (listsOf (Near G faces (K s)) (n + 1)) := by
    refine fun n hn c hc ↦ mem_of_rips (fun l hl hls ↦ ?_) hc
    cases l with
    | nil => exact absurd hl (Nat.succ_ne_zero n).symm
    | cons g l =>
      have h₁ := (Finsupp.mem_supported R _).1 (hmem (n + 1) (simplex (g :: l)) (simplex_mem hl))
      have h₂ := (Finsupp.mem_supported R _).1 (hK s g (n + 1) hn (simplex (g :: l))
        (simplex_mem ⟨hl, fun x hx ↦ Metric.mem_closedBall.2 (hls x hx g List.mem_cons_self)⟩))
      exact (Finsupp.mem_supported R _).2 fun m hm ↦ ⟨(h₁ hm).1, (h₁ hm).2, g, (h₂ hm).2⟩
  -- that part goes back to `G` at one scale
  have hback : ∀ n, ∀ c ∈ Finsupp.supported R R (listsOf (Near G faces (K s)) n),
      push γ c ∈ rips R G (2 * ρ + max s 0) n := by
    refine fun n c hc ↦ map_mem (fun m hm ↦ ?_) hc
    obtain ⟨hn, _, g, hg⟩ := hm
    rw [push_simplex]
    refine simplex_mem_rips ((List.length_map _).trans hn) fun x hx y hy ↦ ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hy
    have h₁ := dist_triangle_right (γ v) (γ v') g
    have h₂ := hγ g v (hg v hv)
    have h₃ := hγ g v' (hg v' hv')
    have h₄ := le_max_right s 0
    linarith
  -- the image of the cone is a filling
  have hcone : ∀ (r : ℝ), ∀ w ∈ cycles R G r k, ∀ g : G, bd (Φ (cone g w)) = Φ w := by
    intro r w hw g
    rw [hbd, bd_cone, bd_eq_zero hw, map_zero, sub_zero]
  have hconemem : ∀ (r : ℝ), ∀ w ∈ cycles R G r k, ∀ g : G,
      Φ (cone g w) ∈ Finsupp.supported R R (simplices faces (k + 1 + 1)) := fun r w hw g ↦
    hmem _ _ (cone_mem_len g (rips_le_len r _ (mem_rips hw)))
  -- the filling of some cycle leaves that part
  obtain ⟨β, hβ, hβK⟩ : ∃ β ∈ (sort (Φ (cone 1 z))).support,
      β ∉ listsOf (Near G faces (K s)) (k + 2) := by
    by_contra hcon
    have hE : sort (Φ (cone 1 z))
        ∈ Finsupp.supported R R (listsOf (Near G faces (K s)) (k + 2)) :=
      (Finsupp.mem_supported R _).2 fun β hβ ↦ by_contra fun h ↦ hcon ⟨β, hβ, h⟩
    refine hzn ?_
    have hΦz := hsmall k (Nat.le_succ _) z (mem_rips hzs)
    have hΦz' : bd (Φ z) = 0 := by rw [hbd, bd_eq_zero hz, map_zero]
    obtain ⟨F, hF, hFz⟩ := exists_bd_eq_sort_sub near_anti hΦz hΦz'
    have c₁ : push γ (sort (Φ z)) ∈ bounds R G (2 * ρ + max s 0) k :=
      mem_bounds.2 ⟨push γ (sort (Φ (cone 1 z))), hback _ _ hE, by
        rw [bd_push, bd_sort, hcone s₀ z hz]⟩
    have c₂ : push γ (sort (Φ z) - Φ z) ∈ bounds R G (2 * ρ + max s 0) k :=
      mem_bounds.2 ⟨push γ F, hback _ _ hF, by rw [bd_push, hFz]⟩
    have c₃ : push γ (Φ z) - z ∈ bounds R G (2 * ρ + max s 0) k :=
      bounds_mono (s := 2 * ρ + s) (by linarith [le_max_left s 0]) k
        (there_and_back h0 hbd (fun g n hn ↦ hK s g n (hn.trans (Nat.le_succ _))) hρ hγ hzs)
    have h := Submodule.sub_mem _ (Submodule.sub_mem _ c₁ c₂) c₃
    have e : push γ (sort (Φ z)) - push γ (sort (Φ z) - Φ z) - (push γ (Φ z) - z) = z := by
      rw [map_sub]
      abel
    rwa [e] at h
  -- the simplex `β` has a vertex, and it is near only finitely many elements
  have hβlen : β.length = k + 2 := by
    have h := sort_mem_listsOf (Q := InFace faces) inFace_anti (hconemem s₀ z hz 1)
    exact ((Finsupp.mem_supported R _).1 h hβ).1
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (by omega : 0 < β.length)
  have hD : ∀ r, ∃ D : ℝ, ∀ g : G, g⁻¹ • b ∈ K r → dist g 1 ≤ D := by
    intro r
    have hfin : {g : G | g⁻¹ • b ∈ K r}.Finite := by
      refine ((hKfin r).biUnion fun y _ ↦
        (finite_transporter hB b y).preimage inv_injective.injOn).subset ?_
      exact fun g hg ↦ Set.mem_biUnion hg rfl
    obtain ⟨D, hD⟩ := (hfin.image fun g ↦ dist g 1).bddAbove
    exact ⟨D, fun g hg ↦ hD ⟨g, hg, rfl⟩⟩
  choose D hD using hD
  -- the counter
  let ψ : Chain R G →ₗ[R] R := Finsupp.lapply β ∘ₗ sort ∘ₗ Φ ∘ₗ cone 1
  have hψ : ∀ w, ψ w = sort (Φ (cone 1 w)) β := fun _ ↦ rfl
  refine ⟨ULift.{v} R, inferInstance, (AddEquiv.ulift.symm : R ≃+ ULift.{v} R).toAddMonoidHom.comp
    (ψ ∘ₗ (cycles R G s k).subtype).toAddMonoidHom, D, ⟨z, hzs⟩,
    ⟨fun w hw ↦ ?_, fun r w hr hw ↦ ?_⟩, hz, fun h ↦ ?_⟩
  · -- it is `0` on boundaries
    have h : ψ (w : Chain R G) = 0 := by
      obtain ⟨y, hy, e⟩ := mem_bounds.1 hw
      have h₁ : sort (Φ (cone 1 (w : Chain R G))) = sort (Φ y) :=
        sort_eq_of_bd_eq hB (hconemem s _ w.2 1) (hmem _ y (rips_le_len s _ hy)) (by
          rw [hcone s _ w.2, hbd, e])
      have h₂ := sort_mem_listsOf near_anti (hsmall (k + 1) le_rfl y hy)
      rw [hψ, h₁]
      exact Finsupp.notMem_support_iff.1 fun h ↦ hβK ((Finsupp.mem_supported R _).1 h₂ h)
    change (AddEquiv.ulift.symm : R ≃+ ULift.{v} R) (ψ (w : Chain R G)) = 0
    rw [h, map_zero]
  · -- it is `0` far from the point `1`
    have h : ψ (w : Chain R G) = 0 := by
      by_contra hne
      have hw0 : (w : Chain R G) ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hw0
      have hw₁ := (Finsupp.mem_supported R _).1 (mem_rips w.2)
      have hlen : l.length = k + 1 := (hw₁ hl).1
      obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
      have hgw : g ∈ verts (w : Chain R G) := ⟨l, hl, hg⟩
      -- the cone with top `g` lies in a ball around `g`
      have h₁ : cone g (w : Chain R G)
          ∈ Finsupp.supported R R (within (k + 1 + 1) (Metric.closedBall g r)) := by
        refine cone_mem (Metric.mem_closedBall.2 (hr g hgw g hgw))
          ((Finsupp.mem_supported R _).2 fun m hm ↦ ⟨(hw₁ hm).1, fun x hx ↦ ?_⟩)
        exact Metric.mem_closedBall.2 (hr x ⟨m, hm, hx⟩ g hgw)
      have h₂ : sort (Φ (cone g (w : Chain R G)))
          ∈ Finsupp.supported R R (listsOf (fun A ↦ A ⊆ {v | g⁻¹ • v ∈ K r}) (k + 1 + 1)) :=
        sort_mem_listsOf (fun _ _ h h' ↦ h.trans h')
          (supported_le (within_le_listsOf (fun _ _ h h' ↦ h.trans h') subset_rfl _)
            (hK r g _ le_rfl _ h₁))
      have h₃ : sort (Φ (cone 1 (w : Chain R G))) = sort (Φ (cone g (w : Chain R G))) :=
        sort_eq_of_bd_eq hB (hconemem s _ w.2 1) (hconemem s _ w.2 g) (by
          rw [hcone s _ w.2, hcone s _ w.2])
      rw [hψ, h₃] at hne
      have h₄ := ((Finsupp.mem_supported R _).1 h₂ (Finsupp.mem_support_iff.2 hne)).2
      exact absurd (hD r g (h₄ hb)) (not_le.2 (hw g hgw))
    change (AddEquiv.ulift.symm : R ≃+ ULift.{v} R) (ψ (w : Chain R G)) = 0
    rw [h, map_zero]
  · -- it is not `0` on `z`
    have h' : ψ z = 0 := (AddEquiv.ulift.symm : R ≃+ ULift.{v} R).map_eq_zero_iff.1 h
    rw [hψ] at h'
    exact Finsupp.mem_support_iff.1 hβ h'

/-- **Addresses in the top dimension**, at all points. -/
theorem hasAddresses_of_top [IsIsometricSMul G G] {k : ℕ} (hk1 : 1 ≤ k)
    (hball : ∀ r : ℝ, (Metric.closedBall (1 : G) r).Finite) (hB : ActsOn R G faces (k + 1))
    (hk : CoarselyAcyclic R G k) (hk' : ¬ CoarselyAcyclic R G (k + 1)) : HasAddresses R G k :=
  hasAddresses_of_group (groupHasAddresses_of_top hk1 hball hB hk hk')

end Top

end

end GroupApproximation.PrimeGroups

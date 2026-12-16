import GroupApproximation.HopfDegreeOne.LoopSpace
import GroupApproximation.Aspherical.DoubleCone
import GroupApproximation.Aspherical.SphereComplement

/-!
# Maps from the complex of a balanced presentation to spaces of paths

**Theorem** (`nullToPaths_complex`).  Let `rel` be a finite or infinite family of words with a
bijection `τ` from the words to the letters, such that the word `rel r` has exponent sum `1` in the
letter `τ r` and `0` in all other letters.  Then the complex `PC rel` has the property
`NullToPaths`.

**Corollary** (`compl_complex_sphere`).  If such a complex lies in a sphere, in codimension at least
two, then its complement is simply connected and has no homology in positive degrees.

An example is Higman's group with the words `x_{i+1}² x_i x_{i+1}⁻¹ x_i⁻¹` and `τ i = i + 1`.  The
complex is acyclic and in general not contractible.

The proof: a space of paths is homotopy equivalent to a space of loops, so its fundamental group is
commutative.  Hence the loop of a letter, which is the value of a word whose disc is given, is
contractible.  After a homotopy all loops are constant and the discs are spheres.  A second homotopy
moves the loops around spheres `e s`; it changes the sphere of `r` by the word `rel r` in the
spheres `e s`, which is `e (τ r)`.  So all spheres can be removed at once.  No homology and no
theorem of Hurewicz or Whitehead is used.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory CategoryTheory.Limits Topology ContinuousMap
open GroupApproximation.HopfDegreeOne
open GroupApproximation.HopfDegreeOne.CommSphere
open scoped unitInterval

noncomputable section

/-! ## 1. The fundamental group of a space of loops -/

theorem mul_comm_loops {Z : Type} [TopologicalSpace Z] {z : Z}
    (u v : FundamentalGroup (Path z z) (Path.refl z)) : u * v = v * u :=
  congrArg MulOpposite.unop
    (LoopSpace.class_mul_comm (MulOpposite.op v) (MulOpposite.op u))

/-- The same at every loop that is joined to the constant one. -/
theorem mul_comm_loops_of_path {Z : Type} [TopologicalSpace Z] {z : Z} {p : Path z z}
    (c : Path (Path.refl z) p) (u v : FundamentalGroup (Path z z) p) : u * v = v * u := by
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
  apply φ.injective
  rw [map_mul, map_mul]
  exact mul_comm_loops _ _

/-! ## 2. Maps to a space with commutative fundamental group -/

theorem homotopic_there_and_back {Z : Type} [TopologicalSpace Z] {a b c : Z} (W : Path a b)
    (D : Path a c) : D.Homotopic (W.trans (W.symm.trans D)) := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The words `rel r` have exponent sum `1` in the letter `τ r` and `0` in the others. -/
def IsBalancedBy {S R : Type} (rel : R → List (S × Bool)) (τ : R ≃ S) : Prop :=
  ∀ (r : R) (M : Type) [CommGroup M] (c : S → M),
    ((rel r).map fun a ↦ cond a.2 (c a.1) (c a.1)⁻¹).prod = c (τ r)

section Null

variable {S R : Type} {rel : R → List (S × Bool)} {τ : R ≃ S} {Y : Type} [TopologicalSpace Y]
  {y : Y}

/-- The loops of the letters are contractible. -/
theorem homotopic_refl_of_balanced (hrel : IsBalancedBy rel τ)
    (hcomm : ∀ u v : FundamentalGroup Y y, u * v = v * u) (g : S → Path y y)
    (d : ∀ r, Path (wordPath g (rel r)) (Path.refl y)) (s : S) :
    (g s).Homotopic (Path.refl y) := by
  let G : CommGroup (FundamentalGroup Y y)ᵐᵒᵖ :=
    { (inferInstance : Group (FundamentalGroup Y y)ᵐᵒᵖ) with
      mul_comm := fun a b ↦ MulOpposite.unop_injective (hcomm b.unop a.unop) }
  obtain ⟨r, rfl⟩ := τ.surjective s
  refine homotopic_of_loopClass_eq ?_
  have h₁ : (((rel r).map fun a ↦ cond a.2 (loopClass (g a.1)) (loopClass (g a.1))⁻¹).prod) =
      loopClass (wordPath g (rel r)) := by
    rw [← lift_loopClass, FreeGroup.lift_mk]
  have h₂ : loopClass (wordPath g (rel r)) = loopClass (Path.refl y) :=
    loopClass_eq_of_homotopic (homotopic_of_path (d r))
  exact (@hrel r _ G fun s ↦ loopClass (g s)).symm.trans (h₁.trans h₂)

/-- The discs of constant loops are spheres, and they can all be removed. -/
theorem homotopic_const_of_balanced (hrel : IsBalancedBy rel τ)
    (d : ∀ r, Path (wordPath (fun _ : S ↦ Path.refl y) (rel r)) (Path.refl y)) :
    (PC.out (fun _ : S ↦ Path.refl y) d).Homotopic (ContinuousMap.const (PC rel) y) := by
  let D : R → Path (Path.refl y) (Path.refl y) := fun r ↦
    (d r).cast (wordPath_const (rel r)).symm rfl
  let e : S → Path (Path.refl y) (Path.refl y) := fun s ↦ D (τ.symm s)
  have he : ∀ r, e (τ r) = D r := fun r ↦ congrArg D (τ.symm_apply_apply r)
  have h : (PC.out (fun _ : S ↦ Path.refl y) d).Homotopic
      (PC.out (fun _ : S ↦ Path.refl y) fun r ↦ constDisc y (rel r)) := by
    refine PC.homotopic_out (g := fun _ : S ↦ Path.refl y) (g' := fun _ : S ↦ Path.refl y) e
      fun r ↦ ?_
    have h₁ := wordHomotopy_homotopic_letter e (rel r) (τ r) fun M _ c ↦ hrel r M c
    rw [he r] at h₁
    refine homotopic_congr (h₁.symm.trans (Path.Homotopic.trans_refl _).symm) (fun _ ↦ rfl)
      fun u ↦ ?_
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · rfl
  have h' : PC.out (rel := rel) (fun _ : S ↦ Path.refl y) (fun r ↦ constDisc y (rel r)) =
      ContinuousMap.const (PC rel) y :=
    PC.hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  rwa [h'] at h

/-- A map from the complex of a balanced presentation to a space whose fundamental group is
commutative is homotopic to a constant map. -/
theorem nullhomotopic_of_balanced (hrel : IsBalancedBy rel τ) (F : C(PC rel, Y))
    (hcomm : ∀ u v : FundamentalGroup Y (F (PC.pt rel)), u * v = v * u) : F.Nullhomotopic := by
  let g : S → Path (F (PC.pt rel)) (F (PC.pt rel)) := fun s ↦ (PC.loop rel s).map F.continuous
  let d : ∀ r, Path (wordPath g (rel r)) (Path.refl (F (PC.pt rel))) := fun r ↦
    PC.mapDisc F (PC.disc rel r)
  have hF : F = PC.out g d := PC.eq_out F
  let κ : ∀ s, Path (g s) (Path.refl (F (PC.pt rel))) := fun s ↦
    pathOfHomotopy (Classical.choice (homotopic_refl_of_balanced hrel hcomm g d s))
  let W : ∀ r, Path (wordPath g (rel r))
      (wordPath (fun _ : S ↦ Path.refl (F (PC.pt rel))) (rel r)) := fun r ↦
    wordHomotopy (g' := fun _ : S ↦ Path.refl (F (PC.pt rel))) κ (rel r)
  have h : (PC.out g d).Homotopic
      (PC.out (fun _ : S ↦ Path.refl (F (PC.pt rel))) fun r ↦ (W r).symm.trans (d r)) :=
    PC.homotopic_out (g' := fun _ : S ↦ Path.refl (F (PC.pt rel))) κ fun r ↦
      homotopic_there_and_back (W r) (d r)
  exact ⟨F (PC.pt rel), (homotopic_of_eq hF).trans
    (h.trans (homotopic_const_of_balanced hrel _))⟩

/-- **Every map from the complex of a balanced presentation to a space of paths is homotopic to a
constant map.** -/
theorem nullToPaths_complex (hrel : IsBalancedBy rel τ) : NullToPaths (PC rel) := by
  intro Z _ x y f
  let c : Path y x := (f (PC.pt rel)).symm
  let F : C(PC rel, Path x x) := (mulRight c).comp f
  let k : Path (Path.refl x) (F (PC.pt rel)) :=
    pathOfHomotopy (Path.Homotopy.reflTransSymm (f (PC.pt rel)))
  obtain ⟨p, hp⟩ := nullhomotopic_of_balanced hrel F (mul_comm_loops_of_path k)
  have h₁ : (((mulRight c.symm).comp (mulRight c)).comp f).Homotopic
      ((ContinuousMap.id (Path x y)).comp f) :=
    (mulRight_symm_comp c).comp (ContinuousMap.Homotopic.refl f)
  have h₂ : ((mulRight c.symm).comp F).Homotopic
      ((mulRight (x := x) c.symm).comp (ContinuousMap.const (PC rel) p)) :=
    (ContinuousMap.Homotopic.refl (mulRight c.symm)).comp hp
  exact ⟨mulRight c.symm p, h₁.symm.trans h₂⟩

end Null

/-! ## 3. The complement in a sphere -/

/-- **The complement of an acyclic complex in a sphere of large dimension.**  Let `K` be a closed
subset of the unit sphere of `V` that is homotopy equivalent to the complex of a presentation in
which the word of `r` has exponent sum `1` in the letter `τ r` and `0` in all other letters.
Suppose that `K` lies in the common kernel of two independent linear functionals and does not
contain all unit vectors of this kernel.  Then the complement of `K` in the sphere is simply
connected and has no homology in positive degrees. -/
theorem compl_complex_sphere {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S R : Type} {rel : R → List (S × Bool)} {τ : R ≃ S}
    (hrel : IsBalancedBy rel τ) {K : Set (Metric.sphere (0 : V) 1)} (hK : IsClosed K)
    (e : ContinuousMap.HomotopyEquiv K (PC rel)) (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1)
    (hfv : f v = 0) (hgu : g u = 0) (hgv : g v = 1) (hKf : ∀ x ∈ K, f (x : V) = 0)
    (hKg : ∀ x ∈ K, g (x : V) = 0) {y : Metric.sphere (0 : V) 1} (hyf : f (y : V) = 0)
    (hyg : g (y : V) = 0) (hy : y ∉ K) :
    IsSimplyConnected Kᶜ ∧ ∀ j : ℕ, 1 ≤ j → IsZero (Homology j ↥(Kᶜ)) := by
  have x := e.invFun (PC.pt rel)
  exact ⟨isSimplyConnected_compl_sphere hK f g u v hfu hfv hgu hgv hKf hKg hyf hyg hy,
    fun j hj => isZero_homology_compl_sphere hK ⟨x, x.2⟩ ⟨y, hy⟩
      (IsSplit.of_nullToPaths IsEmbedding.subtypeVal hK.isCompact ⟨x, x.2⟩
        ((nullToPaths_complex hrel).of_homotopyEquiv e)) hj⟩

end

end GroupApproximation.Aspherical

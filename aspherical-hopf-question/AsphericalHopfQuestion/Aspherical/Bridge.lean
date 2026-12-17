/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.PermHomology
public import AsphericalHopfQuestion.Aspherical.SingularChains

/-!
# The quotient of an acyclic space by an acyclic group

Let `Q` act on `E` such that `p : E → X` is the covering map to the quotient, and let `E` be path
connected with `H_i(E; ℤ) = 0` for `i > 0`.

* `isZero_homology_quotient_of_isZero`: if `H_i(Q; ℤ) = 0` for one `i > 0`, then `H_i(X; ℤ) = 0` for
  the same `i`.
* `isZero_homology_quotient`: if `H_i(Q; ℤ) = 0` for all `i > 0`, then `H_i(X; ℤ) = 0` for all `i > 0`.

The proof is a shift of dimension and needs no spectral sequence.  The chains of `E` are permutation
modules of free `Q`-sets, so they have no homology in positive degree, and
`… → C₁(E) → C₀(E) → ℤ → 0` is exact.  So if the homology of `Q` vanishes in degree `i + n + 1`, that of
the module of cycles of degree `n` vanishes in degree `i`, for `i > 0` (`ker_shift`).  And if
`H_(n+1)(Q; ℤ) = 0`, then a cycle of degree `n` in `E` that becomes zero in `X` is a sum of differences
`q z - z`, where the `z` are cycles and not only chains.

Now let `c` be a cycle in `X`.  Lift it to a chain `c'` of `E`.  The boundary of `c'` becomes zero
in `X`, so it is a sum of differences `q z - z` of cycles `z = ∂ b`.  Subtract the `q b - b` from
`c'`: the result is a cycle of `E`, so a boundary, and it is still a lift of `c`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits groupHomology Representation
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ZeroHomology PermHomology

noncomputable section

/-! ## 1. Shift of dimension -/

/-! Over any commutative ring, so that there is only one module structure in sight. -/

section Algebra

variable {k G : Type} [CommRing k] [Group G]

/-- No homology in positive degree. -/
def IsAcyclicRep (M : Rep.{0} k G) : Prop := ∀ n : ℕ, IsZero (groupHomology M (n + 1))

theorem le_comap_ker {A B : Rep.{0} k G} (f : A ⟶ B) (g : G) :
    LinearMap.ker f.hom.toLinearMap ≤ (LinearMap.ker f.hom.toLinearMap).comap (A.ρ g) := by
  intro x hx
  have hx' : f.hom x = 0 := hx
  change f.hom (A.ρ g x) = 0
  rw [Rep.hom_comm_apply, hx', map_zero]

/-- The kernel of a map of representations. -/
abbrev kerRep {A B : Rep.{0} k G} (f : A ⟶ B) : Rep.{0} k G :=
  Rep.subrepresentation A (LinearMap.ker f.hom.toLinearMap) (le_comap_ker f)

/-- The sums of differences `g z - z` with `f z = 0`. -/
def diffs {A B : Rep.{0} k G} (f : A ⟶ B) : Submodule k A :=
  Submodule.span k {y | ∃ (g : G) (z : A), f.hom z = 0 ∧ y = A.ρ g z - z}

/-- **Shift of dimension.**  Let `q : A → M` be onto, with the same kernel as `f`, and let `A` have no
homology in positive degree.  If the homology of `M` vanishes in degree `n + 2`, then that of the kernel
vanishes in degree `n + 1`.  If it vanishes in degree `1`, then an element of the kernel that is a sum
of differences in `A` is a sum of differences of elements of the kernel. -/
theorem ker_shift {A B M : Rep.{0} k G} (f : A ⟶ B) (q : A ⟶ M) (hq : Function.Surjective q.hom)
    (hfq : ∀ a, q.hom a = 0 ↔ f.hom a = 0) (hA : IsAcyclicRep A) :
    (∀ n, IsZero (groupHomology M (n + 2)) → IsZero (groupHomology (kerRep f) (n + 1))) ∧
      (IsZero (groupHomology M 1) →
        ∀ x : A, f.hom x = 0 → x ∈ Coinvariants.ker A.ρ → x ∈ diffs f) := by
  let i : kerRep f ⟶ A := Rep.subtype A (LinearMap.ker f.hom.toLinearMap) (le_comap_ker f)
  let S : ShortComplex (Rep.{0} k G) := ShortComplex.mk i q
    (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ (hfq x.1).2 x.2)))
  have hS : S.ShortExact := shortExact_of_elements (S := S) (fun _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (hfq b).1 hb⟩, rfl⟩) hq
  refine ⟨fun n hM ↦ ?_, fun hM x hx hxA ↦ ?_⟩
  · haveI := epi_δ_of_isZero hS (n + 1) (hA n)
    exact IsZero.of_epi (groupHomology.δ hS (n + 1 + 1) (n + 1) rfl) hM
  · -- the coinvariants of the kernel inject
    have hM' : IsZero (groupHomology M (0 + 1)) := hM
    haveI h1 : Mono (groupHomology.map (MonoidHom.id G) i 0) :=
      (mapShortComplex₁_exact hS (rfl : 0 + 1 = 1)).mono_g (hM'.eq_of_src _ _)
    have h2 : (Rep.coinvariantsFunctor k G).map i =
        (H0Iso (kerRep f)).inv ≫ groupHomology.map (MonoidHom.id G) i 0 ≫ (H0Iso A).hom := by
      rw [map_id_comp_H0Iso_hom, Iso.inv_hom_id_assoc]
    have h3 : Mono ((Rep.coinvariantsFunctor k G).map i) := by
      rw [h2]
      infer_instance
    have h4 := (ModuleCat.mono_iff_injective _).1 h3
    let x' : kerRep f := ⟨x, hx⟩
    have h5 : Coinvariants.mk (kerRep f).ρ x' = 0 := by
      refine h4 ?_
      have h6 : Coinvariants.mk A.ρ x = 0 := (Coinvariants.mk_eq_zero A.ρ).2 hxA
      exact h6.trans (map_zero _).symm
    have h7 : Coinvariants.ker (kerRep f).ρ ≤
        (diffs f).comap (LinearMap.ker f.hom.toLinearMap).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨g, z⟩, rfl⟩
      exact Submodule.subset_span ⟨g, z.1, z.2, rfl⟩
    exact h7 ((Coinvariants.mk_eq_zero _).1 h5)

/-- The case of an exact sequence `A → B → C`. -/
theorem ker_shift_of_exact {A B C : Rep.{0} k G} (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ b, g.hom b = 0 ↔ ∃ a, f.hom a = b) (hA : IsAcyclicRep A) :
    (∀ n, IsZero (groupHomology (kerRep g) (n + 2)) → IsZero (groupHomology (kerRep f) (n + 1))) ∧
      (IsZero (groupHomology (kerRep g) 1) →
        ∀ x : A, f.hom x = 0 → x ∈ Coinvariants.ker A.ρ → x ∈ diffs f) := by
  let q : A ⟶ kerRep g := Rep.ofHom
    ⟨f.hom.toLinearMap.codRestrict (LinearMap.ker g.hom.toLinearMap) fun a ↦ (h _).2 ⟨a, rfl⟩,
      fun γ ↦ LinearMap.ext fun a ↦ Subtype.ext (Rep.hom_comm_apply f γ a)⟩
  refine ker_shift f q (fun b ↦ ?_) (fun a ↦ ?_) hA
  · obtain ⟨a, ha⟩ := (h b.1).1 b.2
    exact ⟨a, Subtype.ext ha⟩
  · exact ⟨fun h1 ↦ congrArg Subtype.val h1, fun h1 ↦ Subtype.ext h1⟩

end Algebra

/-! ## 2. The chains of a space with a free action -/

section Space

variable {Q E : Type} [Group Q] [TopologicalSpace E] [MulAction Q E] [ContinuousConstSMul Q E]

variable (Q E) in
/-- The boundary as a map of representations. -/
def bdryRep (n : ℕ) : perm Q C(Simp (n + 1), E) ⟶ perm Q C(Simp n, E) :=
  permLin (fun w ↦ (bdryOne w : Chain n E)) fun q w ↦ by
    change bdryOne (q • w) = permRho Q C(Simp n, E) q (bdryOne w)
    rw [bdryOne, bdryOne, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (permRho_single q (face i w) _).symm

theorem isAcyclicRep_perm (hfree : ∀ (q : Q) (e : E), q • e = e → q = 1) (n : ℕ) :
    IsAcyclicRep (perm Q C(Simp n, E)) := by
  intro k
  refine isZero_perm (k + 1) fun σ ↦ ?_
  have h : ∀ a : MulAction.stabilizer Q σ, (a : Q) = 1 := fun a ↦
    hfree a (σ ⟨_, single_mem_stdSimplex ℝ 0⟩)
      (DFunLike.congr_fun (MulAction.mem_stabilizer_iff.1 a.2) _)
  haveI : Subsingleton (MulAction.stabilizer Q σ) :=
    ⟨fun a b ↦ Subtype.ext ((h a).trans (h b).symm)⟩
  exact isZero_groupHomology_succ_of_subsingleton _ k

theorem bdryRep_eq_zero_iff (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (n : ℕ)
    (c : Chain (n + 1) E) :
    (bdryRep Q E n).hom c = 0 ↔ ∃ b, (bdryRep Q E (n + 1)).hom b = c := by
  constructor
  · exact fun h ↦ (isZero_homology_iff n).1 (hE (n + 1) n.succ_pos) c h
  · rintro ⟨b, rfl⟩
    exact bdry_bdry b

variable [PathConnectedSpace E]

theorem augment_eq_zero_iff (c : Chain 0 E) :
    (augment Q C(Simp 0, E)).hom c = 0 ↔ ∃ b, (bdryRep Q E 0).hom b = c := by
  constructor
  · exact fun h ↦ exists_bdry_of_total_eq_zero c h
  · rintro ⟨b, rfl⟩
    exact total_bdry b

theorem augment_shift (hfree : ∀ (q : Q) (e : E), q • e = e → q = 1) :
    (∀ i, IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (i + 2)) →
      IsZero (groupHomology (kerRep (augment Q C(Simp 0, E))) (i + 1))) ∧
      (IsZero (groupHomology (Rep.trivial ℤ Q ℤ) 1) →
        ∀ x : Chain 0 E, (augment Q C(Simp 0, E)).hom x = 0 →
          x ∈ Coinvariants.ker (perm Q C(Simp 0, E)).ρ → x ∈ diffs (augment Q C(Simp 0, E))) := by
  refine ker_shift _ (augment Q C(Simp 0, E)) (fun m ↦ ?_) (fun _ ↦ Iff.rfl)
    (isAcyclicRep_perm hfree 0)
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  refine ⟨(Finsupp.single (ContinuousMap.const _ x) m : Chain 0 E), ?_⟩
  change Finsupp.linearCombination ℤ (fun _ : C(Simp 0, E) ↦ (1 : ℤ)) (Finsupp.single _ m) = m
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem bdryRep_shift (hfree : ∀ (q : Q) (e : E), q • e = e → q = 1)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (n : ℕ) :
    (∀ i, IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (i + n + 3)) →
      IsZero (groupHomology (kerRep (bdryRep Q E n)) (i + 1))) ∧
      (IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 2)) →
        ∀ x : Chain (n + 1) E, (bdryRep Q E n).hom x = 0 →
          x ∈ Coinvariants.ker (perm Q C(Simp (n + 1), E)).ρ → x ∈ diffs (bdryRep Q E n)) := by
  induction n with
  | zero =>
    have h := ker_shift_of_exact (bdryRep Q E 0) (augment Q C(Simp 0, E)) augment_eq_zero_iff
      (isAcyclicRep_perm hfree 1)
    exact ⟨fun i hi ↦ h.1 i ((augment_shift hfree).1 (i + 1) hi),
      fun h2 ↦ h.2 ((augment_shift hfree).1 0 h2)⟩
  | succ n ih =>
    have h := ker_shift_of_exact (bdryRep Q E (n + 1)) (bdryRep Q E n) (bdryRep_eq_zero_iff hE n)
      (isAcyclicRep_perm hfree (n + 2))
    refine ⟨fun i hi ↦ h.1 i (ih.1 (i + 1) ?_), fun h2 ↦ h.2 (ih.1 0 ?_)⟩
    · rwa [show i + 1 + n + 3 = i + (n + 1) + 3 by omega]
    · rwa [show 0 + n + 3 = n + 1 + 2 by omega]

/-- **A boundary that is a sum of differences of chains is a sum of differences of boundaries**, if the
homology of the group vanishes one degree higher. -/
theorem mem_span_of_mem_ker (hfree : ∀ (q : Q) (e : E), q • e = e → q = 1)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (n : ℕ)
    (hQ : IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 1))) (c : Chain (n + 1) E)
    (h : bdry n c ∈ Coinvariants.ker (perm Q C(Simp n, E)).ρ) :
    bdry n c ∈ Submodule.span ℤ {y : Chain n E | ∃ (q : Q) (b : Chain (n + 1) E),
      y = permRho Q C(Simp n, E) q (bdry n b) - bdry n b} := by
  cases n with
  | zero =>
    refine Submodule.span_mono ?_ ((augment_shift hfree).2 hQ (bdry 0 c) (total_bdry c) h)
    rintro _ ⟨q, z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := exists_bdry_of_total_eq_zero z hz
    exact ⟨q, b, rfl⟩
  | succ n =>
    refine Submodule.span_mono ?_
      ((bdryRep_shift hfree hE n).2 hQ (bdry (n + 1) c) (bdry_bdry c) h)
    rintro _ ⟨q, z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := (isZero_homology_iff n).1 (hE (n + 1) n.succ_pos) z hz
    exact ⟨q, b, rfl⟩

end Space

/-! ## 3. Lifts of simplices -/

section Lifts

variable {Q E X : Type} [Group Q] [TopologicalSpace E] [TopologicalSpace X] [MulAction Q E]
  {p : E → X} {n : ℕ}

/-- A singular simplex lifts to a covering space. -/
theorem exists_lift_simplex (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (τ : C(Simp n, X)) : ∃ σ : C(Simp n, E), ∀ u, p (σ u) = τ u := by
  let v : Simp n := ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨e₀, he₀⟩ := hps (τ v)
  have hmem : ∀ q : unitInterval × Simp n, (1 - (q.1 : ℝ)) • v.1 + (q.1 : ℝ) • q.2.1 ∈
      stdSimplex ℝ (Fin (n + 1)) := fun q ↦
    convex_stdSimplex ℝ (Fin (n + 1)) v.2 q.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  have h1 : Continuous fun q : unitInterval × Simp n ↦ (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have h2 : Continuous fun q : unitInterval × Simp n ↦ q.2.1 :=
    continuous_subtypeVal.comp continuous_snd
  have hc : Continuous fun q : unitInterval × Simp n ↦ (1 - (q.1 : ℝ)) • v.1 + (q.1 : ℝ) • q.2.1 :=
    ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)
  let H : C(unitInterval × Simp n, X) := τ.comp ⟨fun q ↦ ⟨_, hmem q⟩, hc.subtype_mk _⟩
  have H0 : ∀ u, H (0, u) = p (ContinuousMap.const (Simp n) e₀ u) := fun u ↦ by
    refine Eq.trans (congrArg τ (Subtype.ext ?_)) he₀.symm
    change (1 - (0 : ℝ)) • v.1 + (0 : ℝ) • u.1 = v.1
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have H1 : ∀ u, H (1, u) = τ u := fun u ↦ by
    refine congrArg τ (Subtype.ext ?_)
    change (1 - (1 : ℝ)) • v.1 + (1 : ℝ) • u.1 = u.1
    rw [sub_self, one_smul, zero_smul, zero_add]
  refine ⟨(hp.liftHomotopy H (ContinuousMap.const _ e₀) H0).comp
    ⟨fun u ↦ (1, u), continuous_const.prodMk continuous_id⟩, fun u ↦ ?_⟩
  exact (congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e₀) H0) (1, u)).trans (H1 u)

/-- Two lifts of a simplex differ by an element of the group. -/
theorem exists_smul_eq_of_lifts [ContinuousConstSMul Q E] (hp : IsQuotientCoveringMap p Q)
    {σ σ' : C(Simp n, E)} (h : ∀ u, p (σ u) = p (σ' u)) : ∃ q : Q, q • σ' = σ := by
  let v : Simp n := ⟨_, single_mem_stdSimplex ℝ 0⟩
  haveI : PreconnectedSpace (Simp n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  obtain ⟨q, hq⟩ := hp.apply_eq_iff_mem_orbit.1 (h v)
  refine ⟨q, DFunLike.coe_injective ?_⟩
  refine hp.isCoveringMap.eq_of_comp_eq (q • σ').continuous σ.continuous (funext fun u ↦ ?_) v hq
  exact (hp.map_smul q).trans (h u).symm

/-- A chain of `E` that becomes zero in the quotient is a sum of differences. -/
theorem mem_ker_of_pushChain_eq_zero [ContinuousConstSMul Q E] (hp : IsQuotientCoveringMap p Q)
    (P : C(E, X)) (hP : ∀ e, P e = p e) (c : Chain n E) (hc : pushChain n P c = 0) :
    c ∈ Coinvariants.ker (perm Q C(Simp n, E)).ρ := by
  choose s hs using fun τ : C(Simp n, X) ↦ exists_lift_simplex hp.isCoveringMap hp.surjective τ
  let R : Chain n X →+ Chain n E := Finsupp.mapDomain.addMonoidHom s
  let mk := (Coinvariants.mk (perm Q C(Simp n, E)).ρ).toAddMonoidHom
  have h : mk = (mk.comp R).comp (pushChain n P).toAddMonoidHom := by
    refine Chain.addHom_ext fun σ ↦ ?_
    obtain ⟨q, hq⟩ := exists_smul_eq_of_lifts hp (σ := σ) (σ' := s (P.comp σ)) fun u ↦ by
      rw [hs]
      exact (hP _).symm
    have h1 : R (pushChain n P (Finsupp.single σ 1)) = Finsupp.single (s (P.comp σ)) 1 := by
      rw [pushChain_single]
      exact Finsupp.mapDomain_single
    change Coinvariants.mk (perm Q C(Simp n, E)).ρ (Finsupp.single σ 1 : Chain n E) =
      Coinvariants.mk (perm Q C(Simp n, E)).ρ (R (pushChain n P (Finsupp.single σ 1)))
    rw [h1]
    have h2 : (Finsupp.single σ 1 : Chain n E) =
        permRho Q C(Simp n, E) q (Finsupp.single (s (P.comp σ)) 1) := by
      rw [permRho_single, hq]
    rw [h2]
    exact Coinvariants.mk_self_apply (perm Q C(Simp n, E)).ρ q _
  refine (Coinvariants.mk_eq_zero _).1 ?_
  have h1 : Coinvariants.mk (perm Q C(Simp n, E)).ρ c = mk (R (pushChain n P c)) :=
    DFunLike.congr_fun h c
  rw [h1, hc, map_zero, map_zero]

/-- The group does not change the image of a chain. -/
theorem pushChain_permRho [ContinuousConstSMul Q E] (P : C(E, X))
    (hP : ∀ (q : Q) e, P (q • e) = P e) (q : Q) (c : Chain n E) :
    pushChain n P (permRho Q C(Simp n, E) q c) = pushChain n P c := by
  have h : ((pushChain n P).comp (permRho Q C(Simp n, E) q)).toAddMonoidHom =
      (pushChain n P).toAddMonoidHom := by
    refine Chain.addHom_ext fun σ ↦ ?_
    change pushChain n P (permRho Q C(Simp n, E) q (Finsupp.single σ 1)) =
      pushChain n P (Finsupp.single σ 1)
    rw [permRho_single, pushChain_single, pushChain_single]
    exact congrArg (fun τ ↦ (Finsupp.single τ 1 : Chain n X))
      (ContinuousMap.ext fun u ↦ hP q (σ u))
  exact DFunLike.congr_fun h c

theorem pushChain_surjective (hp : IsCoveringMap p) (hps : Function.Surjective p) (P : C(E, X))
    (hP : ∀ e, P e = p e) : Function.Surjective (pushChain n P) := by
  choose s hs using fun τ : C(Simp n, X) ↦ exists_lift_simplex hp hps τ
  intro c
  refine ⟨Finsupp.mapDomain s c, ?_⟩
  have h : (pushChain n P).toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom s) =
      AddMonoidHom.id (Chain n X) := by
    refine Chain.addHom_ext fun τ ↦ ?_
    change pushChain n P (Finsupp.mapDomain s (Finsupp.single τ 1)) = Finsupp.single τ 1
    rw [Finsupp.mapDomain_single, pushChain_single]
    exact congrArg (fun τ ↦ (Finsupp.single τ 1 : Chain n X))
      (ContinuousMap.ext fun u ↦ (hP _).trans (hs τ u))
  exact DFunLike.congr_fun h c

end Lifts

/-! ## 4. The theorem -/

/-- **Quotients of acyclic spaces, one degree at a time.**  Let `Q` act on a path connected space `E`
without homology in positive degrees, such that `p : E → X` is a quotient covering with group `Q`.  If
the homology of `Q` vanishes in one positive degree, then so does that of `X`. -/
theorem isZero_homology_quotient_of_isZero {Q E X : Type} [Group Q] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction Q E] {p : E → X} (hp : IsQuotientCoveringMap p Q) (hc : PathConnectedSpace E)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (i : ℕ) (hi : 0 < i)
    (hQ : IsZero (groupHomology (Rep.trivial ℤ Q ℤ) i)) : IsZero (Homology i X) := by
  haveI := hp.toContinuousConstSMul
  have hfree : ∀ (q : Q) (e : E), q • e = e → q = 1 := fun q e h ↦ by
    obtain ⟨U, hU, h1⟩ := hp.disjoint e
    exact h1 q ⟨e, ⟨e, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  let P : C(E, X) := ⟨p, hp.continuous⟩
  have hP : ∀ (q : Q) e, P (q • e) = P e := fun q _ ↦ hp.map_smul q
  rw [isZero_homology_iff]
  intro z hz
  obtain ⟨c, rfl⟩ := pushChain_surjective hp.isCoveringMap hp.surjective P (fun _ ↦ rfl) z
  -- the boundary of the lift is a sum of differences of boundaries
  have h1 : pushChain n P (bdry n c) = 0 := by rw [pushChain_bdry, hz]
  have h2 := mem_span_of_mem_ker hfree hE n hQ c
    (mem_ker_of_pushChain_eq_zero hp P (fun _ ↦ rfl) (bdry n c) h1)
  -- so it is the boundary of a chain that becomes zero
  let T : Submodule ℤ (Chain n E) := (LinearMap.ker (pushChain (n + 1) P)).map (bdry n)
  have h3 : bdry n c ∈ T := by
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨q, b, rfl⟩
    refine ⟨permRho Q C(Simp (n + 1), E) q b - b, ?_, ?_⟩
    · change pushChain (n + 1) P (permRho Q C(Simp (n + 1), E) q b - b) = 0
      rw [map_sub, pushChain_permRho P hP, sub_self]
    · have h4 : bdry n (permRho Q C(Simp (n + 1), E) q b) =
          permRho Q C(Simp n, E) q (bdry n b) := Rep.hom_comm_apply (bdryRep Q E n) q b
      rw [map_sub, h4]
  obtain ⟨b, hb, hbc⟩ := h3
  have hb' : pushChain (n + 1) P b = 0 := hb
  -- subtract it
  have h5 : bdry n (c - b) = 0 := by rw [map_sub, hbc, sub_self]
  obtain ⟨w, hw⟩ := (isZero_homology_iff n).1 (hE (n + 1) n.succ_pos) (c - b) h5
  exact ⟨pushChain (n + 2) P w, by rw [← pushChain_bdry, hw, map_sub, hb', sub_zero]⟩

/-- **Quotients of acyclic spaces.**  Let `Q` act on a path connected space `E` without homology in
positive degrees, such that `p : E → X` is a quotient covering with group `Q`.  If `Q` has no homology
in positive degrees, then `X` has none. -/
theorem isZero_homology_quotient {Q E X : Type} [Group Q] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction Q E] {p : E → X} (hp : IsQuotientCoveringMap p Q) (hc : PathConnectedSpace E)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E))
    (hQ : IsAcyclicRep (Rep.trivial ℤ Q ℤ)) (i : ℕ) (hi : 0 < i) :
    IsZero (Homology i X) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  exact isZero_homology_quotient_of_isZero hp hc hE (n + 1) hi (hQ n)

end

end AsphericalHopfQuestion.Aspherical

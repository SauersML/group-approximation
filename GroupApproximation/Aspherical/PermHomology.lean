import Mathlib

/-!
# Homology of a group that acts on a tree

Let `G` act on a set `X`.  If the homology of all stabilizers vanishes in degree `n`, then so does the
homology of `G` with coefficients in `ℤ[X]` (`isZero_perm`).  This is Shapiro's lemma for one orbit,
and a cycle meets only finitely many orbits.

If `G` acts on the vertices `V` and the edges `E` of a tree, then `0 → ℤ[E] → ℤ[V] → ℤ → 0` is exact.
So the homology of `G` is known when that of the stabilizers is (`isZero_of_tree`,
`isZero_of_perfect_of_tree`).

"Tree" is used here only through a contraction, `IsTree`: a base vertex and for each vertex a chain
of edges that leads from the base to it.  No graph theory is needed.
-/

namespace GroupApproximation.Aspherical.PermHomology

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology MulAction

noncomputable section

/-! ## 1. Maps out of a representation on `k[X]`

Over an arbitrary commutative ring, so that there is only one module structure in sight. -/

section Ring

variable {k G : Type} [CommRing k] [Group G]

section

variable {X : Type} {ρ : Representation k G (X →₀ k)} {M : Rep.{0} k G}

/-- A map out of a representation on `k[X]` that permutes the points: an equivariant function. -/
def linHom (v : X → M)
    (hv : ∀ (g : G) (x : X), ∃ y, ρ g (single x 1) = single y 1 ∧ v y = M.ρ g (v x)) :
    Rep.of ρ ⟶ M :=
  Rep.ofHom (ρ := ρ) (σ := M.ρ) ⟨Finsupp.linearCombination k v, fun g ↦
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
      obtain ⟨y, h1, h2⟩ := hv g x
      change Finsupp.linearCombination k v (ρ g (single x 1)) =
        M.ρ g (Finsupp.linearCombination k v (single x 1))
      rw [h1, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, h2])⟩

theorem linHom_single (v : X → M)
    (hv : ∀ (g : G) (x : X), ∃ y, ρ g (single x 1) = single y 1 ∧ v y = M.ρ g (v x)) (x : X) :
    (linHom v hv).hom (single x 1 : X →₀ k) = v x := by
  change Finsupp.linearCombination k v (single x 1) = v x
  rw [Finsupp.linearCombination_single, one_smul]

/-- Two maps that agree on the points are equal. -/
theorem hom_ext_single {f g : Rep.of ρ ⟶ M}
    (h : ∀ x, f.hom (single x 1 : X →₀ k) = g.hom (single x 1 : X →₀ k)) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x)))

end

/-! ## 2. Homology is additive; classes, retracts, exactness -/

instance functor_additive (n : ℕ) : (groupHomology.functor k G n).Additive where
  map_add {A B f g} := by
    have h : (chainsFunctor k G).map (f + g) =
        (chainsFunctor k G).map f + (chainsFunctor k G).map g := by
      refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext ?_
      rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add]
      change ((chainsMap (MonoidHom.id G) (f + g)).f i).hom =
        ((chainsMap (MonoidHom.id G) f).f i).hom + ((chainsMap (MonoidHom.id G) g).f i).hom
      rw [chainsMap_id_f_hom_eq_mapRange, chainsMap_id_f_hom_eq_mapRange,
        chainsMap_id_f_hom_eq_mapRange]
      have e : ∀ b : (Fin i → G) →₀ A, mapRange.linearMap (f + g).hom.toLinearMap b =
          mapRange.linearMap f.hom.toLinearMap b + mapRange.linearMap g.hom.toLinearMap b :=
        fun b ↦ Finsupp.ext fun x ↦ rfl
      exact LinearMap.ext e
    change (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).map
      ((chainsFunctor k G).map (f + g)) = _
    rw [h, Functor.map_add]
    rfl

/-- A map of coefficients that fixes the coefficients of a cycle fixes the class of the cycle. -/
theorem map_π_eq {A : Rep.{0} k G} (e : A ⟶ A) (n : ℕ) (c : cycles A n) (a : (Fin n → G) →₀ A)
    (ha : iCycles A n c = a) (h : ∀ t, e.hom (a t) = a t) :
    (groupHomology.functor k G n).map e (π A n c) = π A n c := by
  have h0 : mapRange.linearMap e.hom.toLinearMap a = a := Finsupp.ext fun t ↦ h t
  have h1 : (chainsMap (MonoidHom.id G) e).f n (iCycles A n c) = iCycles A n c := by
    rw [ha]
    exact (LinearMap.congr_fun (chainsMap_id_f_hom_eq_mapRange n e) a).trans h0
  have h2 : iCycles A n (cyclesMap (MonoidHom.id G) e n c) =
      (chainsMap (MonoidHom.id G) e).f n (iCycles A n c) :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (chainsMap (MonoidHom.id G) e) n) c
  have h3 : cyclesMap (MonoidHom.id G) e n c = c :=
    (ModuleCat.mono_iff_injective (iCycles A n)).1 inferInstance (h2.trans h1)
  have h4 : (groupHomology.functor k G n).map e (π A n c) =
      π A n (cyclesMap (MonoidHom.id G) e n c) :=
    ConcreteCategory.congr_hom (π_map (MonoidHom.id G) e n) c
  exact h4.trans (by rw [h3])

theorem isZero_of_retract {A B : Rep.{0} k G} (n : ℕ) (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A)
    (hB : IsZero (groupHomology B n)) : IsZero (groupHomology A n) := by
  have h1 : (groupHomology.functor k G n).map i ≫ (groupHomology.functor k G n).map r =
      𝟙 ((groupHomology.functor k G n).obj A) := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  have h2 : (groupHomology.functor k G n).map i = 0 := IsZero.eq_zero_of_tgt hB _
  rw [h2, zero_comp] at h1
  exact (IsZero.iff_id_eq_zero _).2 h1.symm

/-- Short exactness of coefficients, read off from elements. -/
theorem shortExact_of_elements {S : ShortComplex (Rep.{0} k G)} (h1 : Function.Injective S.f.hom)
    (h2 : ∀ b : S.X₂, S.g.hom b = 0 → ∃ a : S.X₁, S.f.hom a = b)
    (h3 : Function.Surjective S.g.hom) : S.ShortExact where
  exact := (forget₂ (Rep.{0} k G) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 h2
  mono_f := (Rep.mono_iff_injective _).2 h1
  epi_g := (Rep.epi_iff_surjective _).2 h3

/-- In a short exact sequence of coefficients the third homology vanishes when the second does and
the first injects one degree lower. -/
theorem isZero_third {S : ShortComplex (Rep.{0} k G)} (hS : S.ShortExact) (n : ℕ)
    (h2 : IsZero (groupHomology S.X₂ (n + 1)))
    (h1 : Mono ((groupHomology.functor k G n).map S.f)) :
    IsZero (groupHomology S.X₃ (n + 1)) := by
  haveI := mono_δ_of_isZero hS n h2
  have hz : δ hS (n + 1) n rfl ≫ (groupHomology.functor k G n).map S.f = 0 :=
    (map_chainsFunctor_shortExact hS).δ_comp (n + 1) n rfl
  have h0 : δ hS (n + 1) n rfl = 0 :=
    h1.right_cancellation (δ hS (n + 1) n rfl) 0 (hz.trans zero_comp.symm)
  exact IsZero.of_mono_eq_zero _ h0

end Ring

/-! ## 3. Permutation representations -/

/-- The permutation representation `ℤ[X]` of a group that acts on `X`. -/
def permRho (G X : Type) [Group G] [MulAction G X] : Representation ℤ G (X →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := Finsupp.lhom_ext fun x n ↦ by simp
  map_mul' g h := Finsupp.lhom_ext fun x n ↦ by simp [mul_smul]

/-- The permutation representation as an object. -/
abbrev perm (G X : Type) [Group G] [MulAction G X] : Rep.{0} ℤ G := Rep.of (permRho G X)

section

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] {M : Rep.{0} ℤ G}

@[simp]
theorem permRho_single (g : G) (x : X) (n : ℤ) :
    permRho G X g (single x n) = single (g • x) n := by
  change Finsupp.lmapDomain ℤ ℤ (g • ·) (single x n) = _
  simp

/-- A map out of `ℤ[X]` is an equivariant function on `X`. -/
def permLin (v : X → M) (hv : ∀ (g : G) (x : X), v (g • x) = M.ρ g (v x)) : perm G X ⟶ M :=
  linHom (k := ℤ) (ρ := permRho G X) v fun g x ↦ ⟨g • x, permRho_single g x 1, hv g x⟩

theorem permLin_single (v : X → M) (hv : ∀ (g : G) (x : X), v (g • x) = M.ρ g (v x)) (x : X) :
    (permLin v hv).hom (single x 1 : X →₀ ℤ) = v x :=
  linHom_single (k := ℤ) (ρ := permRho G X) v
    (fun g x ↦ ⟨g • x, permRho_single g x 1, hv g x⟩) x

theorem perm_hom_ext {f g : perm G X ⟶ M}
    (h : ∀ x, f.hom (single x 1 : X →₀ ℤ) = g.hom (single x 1 : X →₀ ℤ)) : f = g :=
  hom_ext_single (k := ℤ) (ρ := permRho G X) h

/-- A map that fixes the points in the support of `b` fixes `b`. -/
theorem hom_eq_self {f : perm G X ⟶ perm G X} (b : X →₀ ℤ)
    (h : ∀ x ∈ b.support, f.hom (single x 1 : X →₀ ℤ) = (single x 1 : X →₀ ℤ)) :
    f.hom b = b := by
  have e : b = ∑ x ∈ b.support, b x • (single x 1 : X →₀ ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  have h2 : f.hom.toLinearMap (∑ x ∈ b.support, b x • (single x 1 : X →₀ ℤ)) =
      ∑ x ∈ b.support, b x • (single x 1 : X →₀ ℤ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [map_smul]
      exact congrArg (b x • ·) (h x hx)
  rw [← e] at h2
  exact h2

/-! ## 4. One orbit: Shapiro's lemma -/

section Shapiro

variable (S : Subgroup G)

theorem indMk_mul (s : S) (h : G) :
    Representation.IndV.mk S.subtype (Rep.trivial ℤ S ℤ).ρ ((s : G) * h) (1 : ℤ) =
      Representation.IndV.mk S.subtype (Rep.trivial ℤ S ℤ).ρ h (1 : ℤ) := by
  have := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular ℤ G).comp S.subtype)
      (Rep.trivial ℤ S ℤ).ρ) s (TensorProduct.tmul ℤ (MonoidAlgebra.single h (1 : ℤ)) (1 : ℤ))
  simpa using this

/-- `ℤ[G/S]` maps to the induced representation. -/
def toInd : perm G (G ⧸ S) ⟶ Rep.ind S.subtype (Rep.trivial ℤ S ℤ) :=
  permLin (fun c ↦ Representation.IndV.mk S.subtype (Rep.trivial ℤ S ℤ).ρ
    (Quotient.out c)⁻¹ (1 : ℤ)) fun g c ↦ by
    have h2 : g • c = ((g * Quotient.out c : G) : G ⧸ S) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hs : (Quotient.out (g • c))⁻¹ * (g * Quotient.out c) ∈ S :=
      QuotientGroup.eq.1 ((QuotientGroup.out_eq' (g • c)).trans h2)
    have e : (Quotient.out (g • c))⁻¹ =
        ((⟨_, hs⟩ : S) : G) * ((Quotient.out c)⁻¹ * g⁻¹) := by
      change _ = ((Quotient.out (g • c))⁻¹ * (g * Quotient.out c)) * ((Quotient.out c)⁻¹ * g⁻¹)
      group
    change _ = Representation.ind S.subtype (Rep.trivial ℤ S ℤ).ρ g _
    rw [Representation.ind_mk, ← indMk_mul S ⟨_, hs⟩ ((Quotient.out c)⁻¹ * g⁻¹), ← e]

/-- The induced representation maps to `ℤ[G/S]`. -/
def fromInd : Rep.ind S.subtype (Rep.trivial ℤ S ℤ) ⟶ perm G (G ⧸ S) :=
  (Rep.indResHomEquiv S.subtype (Rep.trivial ℤ S ℤ) (perm G (G ⧸ S))).symm
    (Rep.ofHom ⟨Finsupp.lsingle ((1 : G) : G ⧸ S), fun s ↦ LinearMap.ext_ring (by
      have h : (s : G) • ((1 : G) : G ⧸ S) = ((1 : G) : G ⧸ S) := by
        change (((s : G) * 1 : G) : G ⧸ S) = _
        exact QuotientGroup.eq.2 (by simp)
      change (single ((1 : G) : G ⧸ S) (1 : ℤ) : (G ⧸ S) →₀ ℤ) =
        permRho G (G ⧸ S) (s : G) (single ((1 : G) : G ⧸ S) (1 : ℤ))
      rw [permRho_single, h])⟩)

theorem fromInd_mk (h : G) (a : ℤ) :
    (fromInd S).hom (Representation.IndV.mk S.subtype (Rep.trivial ℤ S ℤ).ρ h a) =
      (single ((h⁻¹ : G) : G ⧸ S) a : (G ⧸ S) →₀ ℤ) := by
  have h1 : h⁻¹ • ((1 : G) : G ⧸ S) = ((h⁻¹ : G) : G ⧸ S) := by
    change ((h⁻¹ * 1 : G) : G ⧸ S) = _
    rw [mul_one]
  have h2 : (fromInd S).hom (Representation.IndV.mk S.subtype (Rep.trivial ℤ S ℤ).ρ h a) =
      permRho G (G ⧸ S) h⁻¹ (single ((1 : G) : G ⧸ S) a) := by
    simp [fromInd]
  rw [h2, permRho_single, h1]

theorem toInd_fromInd : toInd S ≫ fromInd S = 𝟙 _ := by
  refine perm_hom_ext fun c ↦ ?_
  change (fromInd S).hom ((toInd S).hom (single c 1 : (G ⧸ S) →₀ ℤ)) = (single c 1 : (G ⧸ S) →₀ ℤ)
  rw [toInd, permLin_single, fromInd_mk, inv_inv, QuotientGroup.out_eq']

theorem isZero_perm_quotient (n : ℕ) (h : IsZero (groupHomology (Rep.trivial ℤ S ℤ) n)) :
    IsZero (groupHomology (perm G (G ⧸ S)) n) := by
  classical
  exact isZero_of_retract n (toInd S) (fromInd S) (toInd_fromInd S)
    (h.of_iso (groupHomology.indIso S (Rep.trivial ℤ S ℤ) n))

end Shapiro

/-! ## 5. All orbits -/

section Orbits

variable (G)

open Classical in
/-- On the orbit of `x`, the coset that moves `x` to `y`; zero elsewhere. -/
def orbitFun (x y : X) : (G ⧸ stabilizer G x) →₀ ℤ :=
  if h : ∃ g : G, g • x = y then single ((h.choose : G) : G ⧸ stabilizer G x) 1 else 0

variable {G}

theorem orbitFun_smul (x : X) (g : G) :
    orbitFun G x (g • x) = single ((g : G) : G ⧸ stabilizer G x) 1 := by
  have h : ∃ k : G, k • x = g • x := ⟨g, rfl⟩
  rw [orbitFun, dif_pos h]
  refine congrArg (fun c ↦ (single c (1 : ℤ) : (G ⧸ stabilizer G x) →₀ ℤ)) (QuotientGroup.eq.2 ?_)
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, h.choose_spec]

theorem orbitFun_of_not {x y : X} (h : ¬∃ g : G, g • x = y) : orbitFun G x y = 0 := dif_neg h

theorem orbitFun_equivariant (x : X) (g : G) (y : X) :
    orbitFun G x (g • y) = permRho G (G ⧸ stabilizer G x) g (orbitFun G x y) := by
  by_cases h : ∃ k : G, k • x = y
  · obtain ⟨k, rfl⟩ := h
    rw [← mul_smul, orbitFun_smul, orbitFun_smul, permRho_single]
    rfl
  · have h' : ¬∃ k : G, k • x = g • y := fun ⟨k, hk⟩ ↦
      h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
    rw [orbitFun_of_not h, orbitFun_of_not h', map_zero]

variable (G)

/-- `ℤ[X] → ℤ[G/Gₓ]`. -/
def toOrbit (x : X) : perm G X ⟶ perm G (G ⧸ stabilizer G x) :=
  permLin (orbitFun G x) (orbitFun_equivariant x)

/-- `ℤ[G/Gₓ] → ℤ[X]`. -/
def fromOrbit (x : X) : perm G (G ⧸ stabilizer G x) ⟶ perm G X :=
  permLin (fun c ↦ (single (ofQuotientStabilizer G x c) 1 : X →₀ ℤ)) fun g c ↦ by
    change _ = permRho G X g (single (ofQuotientStabilizer G x c) 1)
    rw [permRho_single, ofQuotientStabilizer_smul]

/-- The projection of `ℤ[X]` to the orbit of `x`. -/
def proj (x : X) : perm G X ⟶ perm G X := toOrbit G x ≫ fromOrbit G x

variable {G}

theorem proj_smul (x : X) (g : G) :
    (proj G x).hom (single (g • x) 1 : X →₀ ℤ) = (single (g • x) 1 : X →₀ ℤ) := by
  change (fromOrbit G x).hom ((toOrbit G x).hom (single (g • x) 1 : X →₀ ℤ)) = _
  rw [toOrbit, permLin_single, orbitFun_smul, fromOrbit, permLin_single,
    ofQuotientStabilizer_mk]

theorem proj_of_not {x y : X} (h : ¬∃ g : G, g • x = y) :
    (proj G x).hom (single y 1 : X →₀ ℤ) = 0 := by
  change (fromOrbit G x).hom ((toOrbit G x).hom (single y 1 : X →₀ ℤ)) = _
  rw [toOrbit, permLin_single, orbitFun_of_not h]
  exact map_zero _

/-- The sum of the projections to finitely many orbits fixes the points of these orbits. -/
theorem sum_proj (T : Finset (orbitRel.Quotient G X)) (y : X)
    (hy : (Quotient.mk (orbitRel G X) y : orbitRel.Quotient G X) ∈ T) :
    (∑ o ∈ T, proj G (Quotient.out o)).hom (single y 1 : X →₀ ℤ) = (single y 1 : X →₀ ℤ) := by
  have e : (∑ o ∈ T, proj G (Quotient.out o)).hom.toLinearMap =
      ∑ o ∈ T, (proj G (Quotient.out o)).hom.toLinearMap := by
    rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum]
  change (∑ o ∈ T, proj G (Quotient.out o)).hom.toLinearMap (single y 1) = _
  rw [e, LinearMap.sum_apply, Finset.sum_eq_single (Quotient.mk (orbitRel G X) y)]
  · obtain ⟨g, hg⟩ : ∃ g : G, g • y = Quotient.out (Quotient.mk (orbitRel G X) y) :=
      (orbitRel_apply (G := G)).1 (Quotient.mk_out (s := orbitRel G X) y)
    have hy' : y = g⁻¹ • Quotient.out (Quotient.mk (orbitRel G X) y) := by
      rw [← hg, inv_smul_smul]
    have := proj_smul (G := G) (Quotient.out (Quotient.mk (orbitRel G X) y)) g⁻¹
    rw [← hy'] at this
    exact this
  · intro o _ ho
    refine proj_of_not fun ⟨g, hg⟩ ↦ ho ?_
    rw [← Quotient.out_eq o]
    refine (Quotient.sound (s := orbitRel G X) ?_).symm
    exact (orbitRel_apply (G := G)).2 ⟨g, hg⟩
  · exact fun h ↦ absurd hy h

theorem map_proj_eq_zero (n : ℕ) (x : X)
    (h : IsZero (groupHomology (Rep.trivial ℤ (stabilizer G x) ℤ) n)) :
    (groupHomology.functor ℤ G n).map (proj G x) = 0 := by
  have h0 : (groupHomology.functor ℤ G n).map (toOrbit G x) = 0 :=
    IsZero.eq_zero_of_tgt (isZero_perm_quotient _ n h) _
  have h1 : (groupHomology.functor ℤ G n).map (proj G x) =
      (groupHomology.functor ℤ G n).map (toOrbit G x) ≫
        (groupHomology.functor ℤ G n).map (fromOrbit G x) := Functor.map_comp _ _ _
  exact h1.trans ((congrArg (fun f ↦ f ≫ (groupHomology.functor ℤ G n).map (fromOrbit G x))
    h0).trans zero_comp)

/-- Finitely many elements of `ℤ[X]` meet finitely many orbits, so a map that is zero in homology
fixes them all. -/
theorem exists_fix (n : ℕ)
    (h : ∀ x : X, IsZero (groupHomology (Rep.trivial ℤ (stabilizer G x) ℤ) n))
    {ι : Type} (a : ι →₀ (X →₀ ℤ)) :
    ∃ e : perm G X ⟶ perm G X, (groupHomology.functor ℤ G n).map e = 0 ∧
      ∀ t, e.hom (a t) = a t := by
  classical
  let T : Finset (orbitRel.Quotient G X) :=
    a.support.biUnion fun t ↦ (a t).support.image (Quotient.mk (orbitRel G X))
  refine ⟨∑ o ∈ T, proj G (Quotient.out o), ?_, fun t ↦ ?_⟩
  · rw [Functor.map_sum]
    exact Finset.sum_eq_zero fun o _ ↦ map_proj_eq_zero n _ (h _)
  · refine hom_eq_self (a t) fun y hy ↦ sum_proj T y (Finset.mem_biUnion.2 ⟨t, ?_, ?_⟩)
    · refine Finsupp.mem_support_iff.2 fun h0 ↦ ?_
      rw [h0] at hy
      simp at hy
    · exact Finset.mem_image_of_mem _ hy

/-- **Homology with coefficients in `ℤ[X]` vanishes when that of the stabilizers does.** -/
theorem isZero_perm (n : ℕ)
    (h : ∀ x : X, IsZero (groupHomology (Rep.trivial ℤ (stabilizer G x) ℤ) n)) :
    IsZero (groupHomology (perm G X) n) := by
  have H : ∀ z : groupHomology (perm G X) n, z = 0 := fun z ↦ by
    refine groupHomology_induction_on z fun c ↦ ?_
    obtain ⟨e, he, hfix⟩ := exists_fix (G := G) (X := X) n h (ι := Fin n → G)
      (iCycles (perm G X) n c)
    have h1 := map_π_eq (k := ℤ) e n c (iCycles (perm G X) n c) rfl hfix
    rw [he] at h1
    exact h1.symm
  haveI : Subsingleton (groupHomology (perm G X) n) := ⟨fun a b ↦ by rw [H a, H b]⟩
  exact ModuleCat.isZero_of_subsingleton _

end Orbits

end

/-! ## 6. Trees -/

section Trees

variable {E V : Type}

/-- The boundary of a chain of edges. -/
def bd (src tgt : E → V) : (E →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e ↦ (single (tgt e) 1 - single (src e) 1 : V →₀ ℤ)

/-- A contraction: chains `D v` that lead from a base vertex to `v`, and change by one edge along
each edge. -/
def IsTree (src tgt : E → V) : Prop :=
  ∃ (v₀ : V) (D : V → E →₀ ℤ), (∀ e, D (tgt e) - D (src e) = single e 1) ∧
    ∀ v, bd src tgt (D v) = single v 1 - single v₀ 1

variable {src tgt : E → V}

theorem IsTree.injective (h : IsTree src tgt) : Function.Injective (bd src tgt) := by
  obtain ⟨v₀, D, h1, -⟩ := h
  have e : Finsupp.linearCombination ℤ D ∘ₗ bd src tgt = LinearMap.id :=
    Finsupp.lhom_ext fun e n ↦ by
      rw [LinearMap.comp_apply, bd, Finsupp.linearCombination_single, map_smul, map_sub,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        h1 e]
      simp
  exact fun a b hab ↦ by
    have := congrArg (Finsupp.linearCombination ℤ D) hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, e] at this

theorem IsTree.exact (h : IsTree src tgt) (b : V →₀ ℤ)
    (hb : Finsupp.linearCombination ℤ (fun _ : V ↦ (1 : ℤ)) b = 0) : ∃ a, bd src tgt a = b := by
  obtain ⟨v₀, D, -, h2⟩ := h
  have e : bd src tgt ∘ₗ Finsupp.linearCombination ℤ D = LinearMap.id -
      (Finsupp.lsingle v₀ : ℤ →ₗ[ℤ] V →₀ ℤ) ∘ₗ
        Finsupp.linearCombination ℤ (fun _ : V ↦ (1 : ℤ)) :=
    Finsupp.lhom_ext fun v n ↦ by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, h2 v]
      simp [smul_sub]
  refine ⟨Finsupp.linearCombination ℤ D b, ?_⟩
  have := LinearMap.congr_fun e b
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, hb, map_zero, sub_zero] at this
  exact this

variable {G : Type} [Group G] [MulAction G E] [MulAction G V]

/-- `ℤ[E] → ℤ[V]`. -/
def edgeMap (hs : ∀ (g : G) e, src (g • e) = g • src e) (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) :
    perm G E ⟶ perm G V :=
  permLin (fun e ↦ (single (tgt e) 1 - single (src e) 1 : V →₀ ℤ)) fun g e ↦ by
    change _ = permRho G V g (single (tgt e) 1 - single (src e) 1)
    rw [map_sub, permRho_single, permRho_single, hs, ht]

/-- `ℤ[V] → ℤ`. -/
def augment (G V : Type) [Group G] [MulAction G V] : perm G V ⟶ Rep.trivial ℤ G ℤ :=
  permLin (fun _ ↦ (1 : ℤ)) fun _ _ ↦ rfl

/-- `0 → ℤ[E] → ℤ[V] → ℤ → 0`. -/
def treeComplex (hs : ∀ (g : G) e, src (g • e) = g • src e)
    (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (edgeMap hs ht) (augment G V) (perm_hom_ext fun e ↦ by
    change (augment G V).hom ((edgeMap hs ht).hom (single e 1 : E →₀ ℤ)) = 0
    rw [edgeMap, permLin_single]
    change Finsupp.linearCombination ℤ (fun _ : V ↦ (1 : ℤ)) (single (tgt e) 1 - single (src e) 1) = 0
    simp)

theorem treeComplex_shortExact (h : IsTree src tgt) (hs : ∀ (g : G) e, src (g • e) = g • src e)
    (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) : (treeComplex hs ht).ShortExact :=
  shortExact_of_elements (k := ℤ) (S := treeComplex hs ht) (fun _ _ hab ↦ h.injective hab)
    (fun b hb ↦ by
      obtain ⟨a, ha⟩ := h.exact b hb
      exact ⟨a, ha⟩)
    fun (n : ℤ) ↦ by
      obtain ⟨v₀, -⟩ := h
      have e : Finsupp.linearCombination ℤ (fun _ : V ↦ (1 : ℤ)) (single v₀ n) = n := by simp
      exact ⟨(single v₀ n : V →₀ ℤ), e⟩

/-- **Homology of a group that acts on a tree**, one degree at a time. -/
theorem isZero_of_tree (h : IsTree src tgt) (hs : ∀ (g : G) e, src (g • e) = g • src e)
    (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) (n : ℕ)
    (hV : ∀ v : V, IsZero (groupHomology (Rep.trivial ℤ (stabilizer G v) ℤ) (n + 1)))
    (hE : Mono ((groupHomology.functor ℤ G n).map (edgeMap (G := G) hs ht))) :
    IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) :=
  isZero_third (treeComplex_shortExact h hs ht) n (isZero_perm (n + 1) hV) hE

/-- The same when the homology of the stabilizers of edges vanishes. -/
theorem isZero_of_tree' (h : IsTree src tgt) (hs : ∀ (g : G) e, src (g • e) = g • src e)
    (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) (n : ℕ)
    (hV : ∀ v : V, IsZero (groupHomology (Rep.trivial ℤ (stabilizer G v) ℤ) (n + 1)))
    (hE : ∀ e : E, IsZero (groupHomology (Rep.trivial ℤ (stabilizer G e) ℤ) n)) :
    IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) :=
  isZero_of_tree h hs ht n hV (IsZero.mono (isZero_perm n hE) _)

end Trees

/-! ## 7. Perfect groups -/

/-- A perfect group has no first homology. -/
theorem isZero_one_of_perfect {G : Type} [Group G] (h : commutator G = ⊤) :
    IsZero (groupHomology (Rep.trivial ℤ G ℤ) 1) := by
  have h1 : ∀ a : Additive (Abelianization G), a = 0 := fun a ↦ by
    refine Additive.toMul.injective ?_
    refine QuotientGroup.induction_on (Additive.toMul a) fun g ↦ ?_
    exact (QuotientGroup.eq_one_iff g).2 (h ▸ Subgroup.mem_top g)
  have h2 : ∀ z : TensorProduct ℤ (Additive (Abelianization G)) ℤ, z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [h1 a, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  haveI : Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1) :=
    ⟨fun a b ↦ (H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).injective ((h2 _).trans (h2 _).symm)⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- **A perfect group that acts on a tree with acyclic stabilizers is acyclic.** -/
theorem isZero_of_perfect_of_tree {G E V : Type} [Group G] [MulAction G E] [MulAction G V]
    {src tgt : E → V} (h : IsTree src tgt) (hs : ∀ (g : G) e, src (g • e) = g • src e)
    (ht : ∀ (g : G) e, tgt (g • e) = g • tgt e) (hG : commutator G = ⊤)
    (hV : ∀ (v : V) (n : ℕ), IsZero (groupHomology (Rep.trivial ℤ (stabilizer G v) ℤ) (n + 1)))
    (hE : ∀ (e : E) (n : ℕ), IsZero (groupHomology (Rep.trivial ℤ (stabilizer G e) ℤ) (n + 1)))
    (n : ℕ) : IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) := by
  cases n with
  | zero => exact isZero_one_of_perfect hG
  | succ k => exact isZero_of_tree' h hs ht (k + 1) (fun v ↦ hV v (k + 1)) fun e ↦ hE e k

end

end GroupApproximation.Aspherical.PermHomology

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.FPGroup
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.GroupTheory.Finiteness

/-!
# A group of type (FP)_∞ is finitely generated

This is used to test the definition `IsFPInfinity`: it fails for every group that is
not finitely generated.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Function CategoryTheory

/-- If `M` is a quotient of a projective module by a finitely generated submodule, the
kernel of every surjection from the ring to `M` is finitely generated. -/
theorem ker_fg {S X M : Type} [Ring S] [AddCommGroup X] [Module S X] [AddCommGroup M]
    [Module S M] [Module.Projective S X] (ε : X →ₗ[S] M) (hε : Surjective ε)
    (hK : (LinearMap.ker ε).FG) (f : S →ₗ[S] M) (hf : Surjective f) :
    (LinearMap.ker f).FG := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ε f hε
  obtain ⟨t, ht⟩ := Module.projective_lifting_property f ε hf
  have hs' : ∀ y, ε (s y) = f y := fun y => LinearMap.congr_fun hs y
  have ht' : ∀ y, f (t y) = ε y := fun y => LinearMap.congr_fun ht y
  have e : LinearMap.ker f = (LinearMap.ker ε).map t ⊔
      LinearMap.range (LinearMap.id - t ∘ₗ s) := by
    apply le_antisymm
    · intro x hx
      have h1 : t (s x) + (LinearMap.id - t ∘ₗ s : S →ₗ[S] S) x = x :=
        add_sub_cancel (t (s x)) x
      rw [← h1]
      refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_)
        (LinearMap.mem_range_self _ x)
      rw [LinearMap.mem_ker, hs']
      exact hx
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [LinearMap.mem_ker, ht']
        exact hx
      · rintro _ ⟨x, rfl⟩
        change f (x - t (s x)) = 0
        rw [map_sub, ht', hs', sub_self]
  rw [e]
  exact (hK.map t).sup (Submodule.fg_range _)

section Additive

variable {G : Type} [Group G]

/-- An additive map to `ℤ` that is `1` on the elements of the group is the sum of
the coefficients. -/
theorem hom_eq_aug (φ : MonoidAlgebra ℤ G → ℤ) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (h : ∀ g : G, φ (MonoidAlgebra.single g 1) = 1) (x : MonoidAlgebra ℤ G) :
    φ x = aug G x.coeff := by
  let Q : MonoidAlgebra ℤ G →+ ℤ := AddMonoidHom.mk' φ hadd
  change Q x = aug G x.coeff
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact (map_zero Q).trans (map_zero (aug G)).symm
  | add x y hx hy =>
    rw [map_add, hx, hy]
    exact (map_add (aug G) _ _).symm
  | single g n =>
    have h1 : Q.comp (MonoidAlgebra.singleAddHom g) = AddMonoidHom.id ℤ :=
      AddMonoidHom.ext_int (h g)
    exact (DFunLike.congr_fun h1 n).trans (aug_single g n).symm

/-- An additive map that sends the elements of the group to points is the map of
the coefficients. -/
theorem hom_eq_mapDomain {Y : Type} (u : G → Y) (φ : MonoidAlgebra ℤ G → (Y →₀ ℤ))
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (h : ∀ g : G, φ (MonoidAlgebra.single g 1) = Finsupp.single (u g) 1)
    (x : MonoidAlgebra ℤ G) : φ x = x.coeff.mapDomain u := by
  let Q : MonoidAlgebra ℤ G →+ (Y →₀ ℤ) := AddMonoidHom.mk' φ hadd
  change Q x = x.coeff.mapDomain u
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact (map_zero Q).trans Finsupp.mapDomain_zero.symm
  | add x y hx hy =>
    rw [map_add, hx, hy]
    exact Finsupp.mapDomain_add.symm
  | single g n =>
    have h1 : Q.comp (MonoidAlgebra.singleAddHom g) = Finsupp.singleAddHom (u g) :=
      AddMonoidHom.ext_int (h g)
    exact (DFunLike.congr_fun h1 n).trans Finsupp.mapDomain_single.symm

theorem mapDomain_point {X Y : Type} (y : Y) (x : X →₀ ℤ) :
    x.mapDomain (fun _ => y) = Finsupp.single y (aug X x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, Finsupp.single_zero]
  | add x z hx hz => rw [Finsupp.mapDomain_add, map_add, Finsupp.single_add, hx, hz]
  | single a m => rw [Finsupp.mapDomain_single, aug_single]

/-- The augmentation, as a linear map to the trivial module. -/
theorem exists_aug_hom : ∃ f : MonoidAlgebra ℤ G →ₗ[MonoidAlgebra ℤ G]
    (Representation.trivial ℤ G ℤ).asModule,
    ∀ g : G, f (MonoidAlgebra.single g 1) = (1 : ℤ) :=
  ⟨LinearMap.toSpanSingleton _ _ (1 : ℤ), fun g =>
    rep_smul (Representation.trivial ℤ G ℤ) g (1 : ℤ)⟩

/-- The projection to the cosets of a subgroup, as a linear map. -/
theorem exists_quot_hom (H : Subgroup G) : ∃ q : MonoidAlgebra ℤ G →ₗ[MonoidAlgebra ℤ G]
    (permRep G (G ⧸ H)).asModule,
    ∀ g : G, q (MonoidAlgebra.single g 1) = Finsupp.single (g : G ⧸ H) (1 : ℤ) := by
  refine ⟨LinearMap.toSpanSingleton _ _ (Finsupp.single ((1 : G) : G ⧸ H) (1 : ℤ)),
    fun g => ?_⟩
  refine (rep_smul (permRep G (G ⧸ H)) g _).trans ?_
  change Finsupp.mapDomain (fun c : G ⧸ H => g • c)
    (Finsupp.single ((1 : G) : G ⧸ H) (1 : ℤ)) = Finsupp.single (g : G ⧸ H) (1 : ℤ)
  rw [Finsupp.mapDomain_single]
  exact congrArg (fun x : G => Finsupp.single (x : G ⧸ H) (1 : ℤ)) (mul_one g)

end Additive

/-- **A group of type (FP)_∞ is finitely generated.** -/
theorem IsFPInfinity.fg {G : Type} [Group G] (h : IsFPInfinity G) : Group.FG G := by
  classical
  obtain ⟨P, hP⟩ := h
  -- the kernel of the augmentation is a finitely generated left ideal
  let ε : P.complex.X 0 ⟶ trivialModule G := P.π.f 0
  have hε : Surjective ε.hom :=
    (ModuleCat.epi_iff_surjective ε).1 (inferInstanceAs (Epi (P.π.f 0)))
  have hproj : Module.Projective (MonoidAlgebra ℤ G) (P.complex.X 0) :=
    (IsProjective.iff_projective (P.complex.X 0)).2 (P.projective 0)
  have hK : (LinearMap.ker ε.hom).FG := by
    have h1 : LinearMap.range (P.complex.d 1 0).hom = LinearMap.ker ε.hom :=
      P.exact₀.moduleCat_range_eq_ker
    have h2 : Module.Finite (MonoidAlgebra ℤ G) (P.complex.X 1) := hP 1
    rw [← h1]
    exact Submodule.fg_range _
  obtain ⟨f, hf1⟩ := exists_aug_hom (G := G)
  have hfa : ∀ x : MonoidAlgebra ℤ G, f x = aug G x.coeff :=
    hom_eq_aug (fun x => f x) (fun x y => map_add f x y) hf1
  have hf : Surjective f := fun m =>
    ⟨MonoidAlgebra.single (1 : G) m, (hfa _).trans (aug_single (1 : G) m)⟩
  obtain ⟨E, hE⟩ := ker_fg ε.hom hε hK f hf
  -- the subgroup generated by the supports of the generators
  obtain ⟨T, hT⟩ : ∃ T : Finset G, ∀ x ∈ E, ∀ g ∈ x.coeff.support, g ∈ T :=
    ⟨E.biUnion fun x => x.coeff.support, fun x hx g hg =>
      Finset.mem_biUnion.2 ⟨x, hx, hg⟩⟩
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, H = Subgroup.closure (T : Set G) := ⟨_, rfl⟩
  have hTH : ∀ g ∈ T, g ∈ H := by
    intro g hg
    rw [hH]
    exact Subgroup.subset_closure (Finset.mem_coe.2 hg)
  -- a generator of the kernel has its support in `H`, so it dies in `ℤ[G/H]`
  obtain ⟨q, hq1⟩ := exists_quot_hom H
  have hqm : ∀ x : MonoidAlgebra ℤ G,
      q x = x.coeff.mapDomain (fun g : G => (g : G ⧸ H)) :=
    hom_eq_mapDomain (fun g : G => (g : G ⧸ H)) (fun x => q x)
      (fun x y => map_add q x y) hq1
  have hker : LinearMap.ker f ≤ LinearMap.ker q := by
    rw [← hE, Submodule.span_le]
    intro x hx
    have hx1 : x ∈ LinearMap.ker f := by
      rw [← hE]
      exact Submodule.subset_span hx
    have hx0 : aug G x.coeff = 0 := (hfa x).symm.trans (LinearMap.mem_ker.1 hx1)
    have h1 : x.coeff.mapDomain (fun g : G => (g : G ⧸ H)) =
        x.coeff.mapDomain (fun _ : G => ((1 : G) : G ⧸ H)) := by
      refine Finsupp.mapDomain_congr rfl fun g hg => ?_
      refine QuotientGroup.eq.2 ?_
      rw [mul_one]
      exact inv_mem (hTH g (hT x (Finset.mem_coe.1 hx) g hg))
    have h2 : x.coeff.mapDomain (fun g : G => (g : G ⧸ H)) = 0 := by
      rw [h1, mapDomain_point, hx0, Finsupp.single_zero]
    exact SetLike.mem_coe.2 (LinearMap.mem_ker.2 ((hqm x).trans h2))
  -- so every element lies in `H`
  have hall : ∀ g : G, g ∈ H := by
    intro g
    have h1 : MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single 1 1 ∈
        LinearMap.ker f :=
      LinearMap.mem_ker.2 ((map_sub f _ _).trans
        (sub_eq_zero.2 ((hf1 g).trans (hf1 1).symm)))
    have h2 : q (MonoidAlgebra.single g 1) = q (MonoidAlgebra.single 1 1) :=
      sub_eq_zero.1 ((map_sub q _ _).symm.trans (LinearMap.mem_ker.1 (hker h1)))
    have h3 : Finsupp.single (g : G ⧸ H) (1 : ℤ) =
        Finsupp.single ((1 : G) : G ⧸ H) (1 : ℤ) :=
      (hq1 g).symm.trans (h2.trans (hq1 1))
    have h4 : (g : G ⧸ H) = ((1 : G) : G ⧸ H) :=
      Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h3
    have h5 := QuotientGroup.eq.1 h4
    rw [mul_one] at h5
    exact inv_mem_iff.1 h5
  exact Group.fg_iff.2 ⟨(T : Set G), hH.symm.trans ((Subgroup.eq_top_iff' H).2 hall),
    T.finite_toSet⟩

end BieriCentre

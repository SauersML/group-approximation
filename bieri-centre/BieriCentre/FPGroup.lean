/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import BieriCentre.FPModule
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.Tactic.Group

/-!
# Groups of type `FP_n`: permutation modules, extensions, ascending HNN extensions

* `GroupFP.of_exact`: the criterion with an exact sequence of permutation modules;
* `GroupFP.of_extension`: extensions;
* `GroupFP.of_ascending`: ascending HNN extensions.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Function CategoryTheory

section Transport

variable {S S' : Type} [Ring S] [Ring S']

theorem FP.self (n : ℕ) : FP S n S :=
  FP.of_equiv n (LinearEquiv.funUnique (Fin 1) S S) (FP.free n 1)

/-- `FP.of_ker` for a short exact sequence. -/
theorem FP.of_ses {n : ℕ} {A B C : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    (i : A →ₗ[S] B) (p : B →ₗ[S] C) (hi : Injective i) (hp : Surjective p)
    (hpi : ∀ a, p (i a) = 0) (hex : ∀ b, p b = 0 → ∃ a, i a = b)
    (hA : FP S n A) (hB : FP S (n + 1) B) : FP S (n + 1) C := by
  refine FP.of_ker p hp hB (FP.of_equiv n (LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.ker p) i hpi) ⟨?_, ?_⟩) hA)
  · intro x y hxy
    exact hi (congrArg Subtype.val hxy)
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hex b hb
    exact ⟨a, Subtype.ext ha⟩

/-- An exact functor that sends the ring to a module of type `FP_n` for all `n`
preserves the type `FP_n`. -/
theorem FP.transport (Φ : ModuleCat.{0} S ⥤ ModuleCat.{0} S')
    (h0 : ∀ M N : ModuleCat.{0} S, Φ.map (0 : M ⟶ N) = 0)
    (hex : ∀ {A B C : ModuleCat.{0} S} (f : A ⟶ B) (g : B ⟶ C),
      (∀ b, g.hom b = 0 → ∃ a, f.hom a = b) →
      ∀ b, (Φ.map g).hom b = 0 → ∃ a, (Φ.map f).hom a = b)
    (hS : ∀ n, FP S' n (Φ.obj (ModuleCat.of S S))) (n : ℕ) :
    ∀ M : ModuleCat.{0} S, FP S n M → FP S' n (Φ.obj M) := by
  have h0' : ∀ (M N : ModuleCat.{0} S) (x : Φ.obj M),
      (Φ.map (0 : M ⟶ N)).hom x = 0 := by
    intro M N x
    rw [h0]
    rfl
  have hsurj : ∀ {A B : ModuleCat.{0} S} (f : A ⟶ B), Surjective f.hom →
      Surjective (Φ.map f).hom := by
    intro A B f hf b
    exact hex f (0 : B ⟶ B) (fun b _ => hf b) b (h0' B B b)
  have hinj : ∀ {A B : ModuleCat.{0} S} (f : A ⟶ B), Injective f.hom →
      Injective (Φ.map f).hom := by
    intro A B f hf
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, hz⟩ := hex (0 : A ⟶ A) f
      (fun b hb => ⟨0, by
        rw [map_zero]
        exact hf (by rw [map_zero, hb])⟩) a ha
    rw [← hz, h0']
  have hcomp : ∀ {A B C : ModuleCat.{0} S} (f : A ⟶ B) (g : B ⟶ C),
      (∀ a, g.hom (f.hom a) = 0) →
      ∀ a, (Φ.map g).hom ((Φ.map f).hom a) = 0 := by
    intro A B C f g hfg a
    have h1 : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext hfg)
    have h2 := h0' A C a
    rw [← h1, Φ.map_comp] at h2
    exact h2
  have hfree : ∀ (k m : ℕ), FP S' m (Φ.obj (ModuleCat.of S (Fin k → S))) := by
    intro k
    induction k with
    | zero =>
      intro m
      have h1 : 𝟙 (ModuleCat.of S (Fin 0 → S)) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
      have h2 : ∀ x : Φ.obj (ModuleCat.of S (Fin 0 → S)), x = 0 := by
        intro x
        have h3 := h0' (ModuleCat.of S (Fin 0 → S)) (ModuleCat.of S (Fin 0 → S)) x
        rw [← h1, Φ.map_id] at h3
        exact h3
      have : Subsingleton (Φ.obj (ModuleCat.of S (Fin 0 → S))) :=
        ⟨fun x y => (h2 x).trans (h2 y).symm⟩
      exact FP.of_subsingleton m _
    | succ k ih =>
      intro m
      let i : ModuleCat.of S S ⟶ ModuleCat.of S (Fin (k + 1) → S) :=
        ModuleCat.ofHom (LinearMap.single S (fun _ : Fin (k + 1) => S) 0)
      let p : ModuleCat.of S (Fin (k + 1) → S) ⟶ ModuleCat.of S (Fin k → S) :=
        ModuleCat.ofHom (LinearMap.funLeft S S Fin.succ)
      have hi : Injective i.hom := by
        intro x y hxy
        have h1 := congrFun hxy 0
        change (Pi.single 0 x : Fin (k + 1) → S) 0 =
          (Pi.single 0 y : Fin (k + 1) → S) 0 at h1
        rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
      have hp : Surjective p.hom := by
        intro y
        exact ⟨Fin.cons 0 y, funext fun j => rfl⟩
      have hpi : ∀ x, p.hom (i.hom x) = 0 := by
        intro x
        funext j
        exact Pi.single_eq_of_ne (M := fun _ : Fin (k + 1) => S)
          (Fin.succ_ne_zero j) x
      have hexi : ∀ y, p.hom y = 0 → ∃ x, i.hom x = y := by
        intro y hy
        refine ⟨(y : Fin (k + 1) → S) 0, ?_⟩
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact Pi.single_eq_same (M := fun _ : Fin (k + 1) => S) 0 _
        · refine (Pi.single_eq_of_ne (M := fun _ : Fin (k + 1) => S)
            (Fin.succ_ne_zero j) ((y : Fin (k + 1) → S) 0)).trans ?_
          exact (congrFun hy j).symm
      exact FP.extension m (Φ.map i).hom (Φ.map p).hom (hinj i hi) (hsurj p hp)
        (hcomp i p hpi) (hex i p hexi) (hS m) (ih m)
  induction n with
  | zero =>
    intro M hM
    have hM' : Module.Finite S M := hM
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' S M
    have h1 : Module.Finite S' (Φ.obj (ModuleCat.of S (Fin k → S))) := hfree k 0
    exact Module.Finite.of_surjective _
      (hsurj (ModuleCat.ofHom f : ModuleCat.of S (Fin k → S) ⟶ M) hf)
  | succ n ih =>
    intro M hM
    obtain ⟨k, f, hf, hk⟩ := hM
    let i : ModuleCat.of S (LinearMap.ker f) ⟶ ModuleCat.of S (Fin k → S) :=
      ModuleCat.ofHom (LinearMap.ker f).subtype
    let p : ModuleCat.of S (Fin k → S) ⟶ M := ModuleCat.ofHom f
    exact FP.of_ses (Φ.map i).hom (Φ.map p).hom
      (hinj i Subtype.val_injective) (hsurj p hf)
      (hcomp i p (fun x => x.2)) (hex i p (fun y hy => ⟨⟨y, hy⟩, rfl⟩))
      (ih _ hk) (hfree k (n + 1))

theorem FP.piFin (n : ℕ) : ∀ (k : ℕ) (M : Fin k → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)], (∀ i, FP S n (M i)) → FP S n (∀ i, M i) := by
  intro k
  induction k with
  | zero => intro M _ _ _; exact FP.of_subsingleton n _
  | succ k ih =>
    intro M _ _ h
    refine FP.extension n (LinearMap.single S M 0)
      (LinearMap.pi fun i : Fin k => LinearMap.proj i.succ) ?_ ?_ ?_ ?_
      (h 0) (ih (fun i => M i.succ) fun i => h i.succ)
    · intro x y hxy
      have h1 := congrFun hxy 0
      change (Pi.single 0 x : ∀ i, M i) 0 = (Pi.single 0 y : ∀ i, M i) 0 at h1
      rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
    · intro y
      exact ⟨Fin.cons 0 y, funext fun j => rfl⟩
    · intro x
      funext j
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) x
    · intro y hy
      refine ⟨y 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact Pi.single_eq_same (M := M) 0 _
      · refine (Pi.single_eq_of_ne (M := M) (Fin.succ_ne_zero j) (y 0)).trans ?_
        exact (congrFun hy j).symm

theorem FP.pi (n : ℕ) {ι : Type} [Finite ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] (h : ∀ i, FP S n (M i)) :
    FP S n (∀ i, M i) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact FP.of_equiv n (LinearEquiv.piCongrLeft S M e.symm)
    (FP.piFin n k (fun i => M (e.symm i)) fun i => h _)

end Transport

section Equivariant

variable {G : Type} [Group G]

/-- An additive map between modules over `ℤ[G]` that commutes with the elements
of `G` is linear. -/
def mkLin {M N : Type} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N] (φ : M →+ N)
    (h : ∀ (g : G) (m : M), φ (MonoidAlgebra.single g (1 : ℤ) • m) =
      MonoidAlgebra.single g (1 : ℤ) • φ m) : M →ₗ[MonoidAlgebra ℤ G] N where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r m := by
    have hs : ∀ {P : Type} [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
        (g : G) (n : ℤ) (x : P), (MonoidAlgebra.single g n) • x =
          n • ((MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ G) • x) := by
      intro P _ _ g n x
      let ψ : ℤ →+ P :=
        { toFun := fun k => (MonoidAlgebra.single g k : MonoidAlgebra ℤ G) • x
          map_zero' := by rw [MonoidAlgebra.single_zero, zero_smul]
          map_add' := fun a b => by rw [MonoidAlgebra.single_add, add_smul] }
      have h1 : ψ (n • (1 : ℤ)) = n • ψ 1 := map_zsmul ψ n 1
      rw [smul_eq_mul, mul_one] at h1
      exact h1
    rw [RingHom.id_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, zero_smul, map_zero]
    | add x y hx hy => rw [add_smul, add_smul, map_add, hx, hy]
    | single g n => rw [hs, map_zsmul, h, ← hs]

/-- Bijective version of `mkLin`. -/
noncomputable def mkEquiv {M N : Type} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] [AddCommGroup N]
    [Module (MonoidAlgebra ℤ G) N] (φ : M ≃+ N)
    (h : ∀ (g : G) (m : M), φ (MonoidAlgebra.single g (1 : ℤ) • m) =
      MonoidAlgebra.single g (1 : ℤ) • φ m) : M ≃ₗ[MonoidAlgebra ℤ G] N :=
  LinearEquiv.ofBijective (mkLin φ.toAddMonoidHom h) φ.bijective

theorem rep_smul {V : Type} [AddCommGroup V] [Module ℤ V]
    (ρ : Representation ℤ G V) (g : G) (v : ρ.asModule) :
    MonoidAlgebra.single g (1 : ℤ) • v =
      ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv v)) := by
  apply ρ.asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]

/-- An equivariant additive map between representations, as a linear map. -/
noncomputable def repLin {V W : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (ρ : Representation ℤ G V) (τ : Representation ℤ G W) (φ : V →+ W)
    (h : ∀ g v, φ (ρ g v) = τ g (φ v)) :
    ρ.asModule →ₗ[MonoidAlgebra ℤ G] τ.asModule :=
  mkLin (M := ρ.asModule) (N := τ.asModule) φ (fun g m => by
    rw [rep_smul, rep_smul]
    exact h g m)

/-- An equivariant additive equivalence between representations. -/
noncomputable def repEquiv {V W : Type} [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] (ρ : Representation ℤ G V)
    (τ : Representation ℤ G W) (φ : V ≃+ W) (h : ∀ g v, φ (ρ g v) = τ g (φ v)) :
    ρ.asModule ≃ₗ[MonoidAlgebra ℤ G] τ.asModule :=
  LinearEquiv.ofBijective (repLin ρ τ φ.toAddMonoidHom h) φ.bijective

/-- The permutation representation on finitely supported functions. -/
noncomputable def permRep (G : Type) [Group G] (X : Type) [MulAction G X] :
    Representation ℤ G (X →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    change x.mapDomain (fun y => (1 : G) • y) = x
    simp only [one_smul]
    exact Finsupp.mapDomain_id
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    change x.mapDomain (fun y => (g * h) • y) =
      (x.mapDomain (fun y => h • y)).mapDomain (fun y => g • y)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext y
    exact mul_smul g h y

theorem permRep_apply {X : Type} [MulAction G X] (g : G) (x : X →₀ ℤ) :
    permRep G X g x = x.mapDomain (g • ·) := rfl

theorem mapDomain_smul_apply {X : Type} [MulAction G X] (g : G) (x : X →₀ ℤ)
    (y : X) : x.mapDomain (g • ·) y = x (g⁻¹ • y) := by
  have h := mapDomain_apply_of_injective (MulAction.injective g) x (g⁻¹ • y)
  rwa [smul_inv_smul] at h

/-- The sum of the coefficients. -/
noncomputable def aug (X : Type) : (X →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem aug_eq_sum {X : Type} (x : X →₀ ℤ) : aug X x = x.sum fun _ m => m := rfl

theorem aug_single {X : Type} (x : X) (m : ℤ) : aug X (Finsupp.single x m) = m :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem aug_mapDomain {X Y : Type} (f : X → Y) (x : X →₀ ℤ) :
    aug Y (x.mapDomain f) = aug X x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single a m => rw [Finsupp.mapDomain_single, aug_single, aug_single]

end Equivariant

section Induced

variable {G : Type} [Group G] (H : Subgroup G)

/-- The chosen representative of a coset. -/
noncomputable def sec (c : G ⧸ H) : G := Quotient.out c

theorem mk_sec (c : G ⧸ H) : ((sec H c : G) : G ⧸ H) = c := QuotientGroup.out_eq' c

/-- `g * sec c = sec (g • c) * coc g c`. -/
noncomputable def coc (g : G) (c : G ⧸ H) : H :=
  ⟨(sec H (g • c))⁻¹ * (g * sec H c), by
    rw [← QuotientGroup.eq, mk_sec]
    conv_lhs => rw [← mk_sec H c]
    rfl⟩

theorem sec_mul_coc (g : G) (c : G ⧸ H) :
    sec H (g • c) * (coc H g c : G) = g * sec H c := mul_inv_cancel_left _ _

theorem coc_one (c : G ⧸ H) : coc H 1 c = 1 := by
  refine Subtype.ext (mul_left_cancel (a := sec H ((1 : G) • c)) ?_)
  rw [sec_mul_coc, one_smul, one_mul, Subgroup.coe_one, mul_one]

theorem coc_mul (g g' : G) (c : G ⧸ H) :
    coc H (g * g') c = coc H g (g' • c) * coc H g' c := by
  refine Subtype.ext (mul_left_cancel (a := sec H ((g * g') • c)) ?_)
  rw [sec_mul_coc, Subgroup.coe_mul, ← mul_assoc]
  conv_rhs => rw [mul_smul, sec_mul_coc, mul_assoc, sec_mul_coc]
  rw [mul_assoc]

variable (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ H) M]

/-- The action on the induced module. -/
noncomputable def indAct (g : G) : (G ⧸ H →₀ M) →+ (G ⧸ H →₀ M) :=
  Finsupp.liftAddHom fun c => (Finsupp.singleAddHom (g • c)).comp
    (DistribSMul.toAddMonoidHom M
      (MonoidAlgebra.single (coc H g c) (1 : ℤ) : MonoidAlgebra ℤ H))

theorem indAct_single (g : G) (c : G ⧸ H) (m : M) :
    indAct H M g (Finsupp.single c m) = Finsupp.single (g • c)
      ((MonoidAlgebra.single (coc H g c) (1 : ℤ) : MonoidAlgebra ℤ H) • m) :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The induced module, as a representation. -/
noncomputable def indRep : Representation ℤ G (G ⧸ H →₀ M) where
  toFun g := (indAct H M g).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    change indAct H M 1 x = x
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy]
    | single c m =>
      rw [indAct_single, coc_one, one_smul, ← MonoidAlgebra.one_def, one_smul]
  map_mul' g g' := by
    refine LinearMap.ext fun x => ?_
    change indAct H M (g * g') x = indAct H M g (indAct H M g' x)
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single c m =>
      have h1 : ∀ a b : H, (MonoidAlgebra.single (a * b) (1 : ℤ) :
          MonoidAlgebra ℤ H) = MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 :=
        fun a b => by rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [indAct_single, indAct_single, indAct_single, coc_mul, h1, mul_smul,
        mul_smul]

theorem indRep_apply (g : G) (x : G ⧸ H →₀ M) :
    indRep H M g x = indAct H M g x := rfl

/-- Induction from `ℤ[H]`-modules to `ℤ[G]`-modules, as a functor. -/
noncomputable def indFunctor :
    ModuleCat.{0} (MonoidAlgebra ℤ H) ⥤ ModuleCat.{0} (MonoidAlgebra ℤ G) where
  obj M := ModuleCat.of _ (indRep H M).asModule
  map {M N} f := ModuleCat.ofHom (repLin (indRep H M) (indRep H N)
    (Finsupp.mapRange.addMonoidHom f.hom.toAddMonoidHom) (fun g x => by
      rw [indRep_apply, indRep_apply]
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single c m =>
        have h1 : ∀ (c : G ⧸ H) (m : M),
            (Finsupp.mapRange.addMonoidHom f.hom.toAddMonoidHom)
              (Finsupp.single c m) = Finsupp.single c (f.hom m) :=
          fun c m => Finsupp.mapRange_single (hf := map_zero _)
        rw [indAct_single, h1, h1, indAct_single, map_smul]))
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => Finsupp.ext fun c => rfl)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => Finsupp.ext fun c => rfl)

/-- The induced module of `ℤ[H]` is `ℤ[G]`: the map to `ℤ[G]`. -/
noncomputable def indTo : (G ⧸ H →₀ MonoidAlgebra ℤ H) →+ MonoidAlgebra ℤ G :=
  Finsupp.liftAddHom fun c => MonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapDomain.addMonoidHom fun h : H => sec H c * (h : G)).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

theorem indTo_single (c : G ⧸ H) (h : H) (n : ℤ) :
    indTo H (Finsupp.single c (MonoidAlgebra.single h n)) =
      MonoidAlgebra.single (sec H c * (h : G)) n := by
  refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
  change MonoidAlgebra.ofCoeff
    ((Finsupp.single h n).mapDomain fun h : H => sec H c * (h : G)) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- The part of `g` in `H`. -/
noncomputable def prt (g : G) : H :=
  ⟨(sec H (g : G ⧸ H))⁻¹ * g, by rw [← QuotientGroup.eq, mk_sec]⟩

/-- The inverse of `indTo`. -/
noncomputable def indFrom : MonoidAlgebra ℤ G →+ (G ⧸ H →₀ MonoidAlgebra ℤ H) :=
  (Finsupp.liftAddHom fun g : G => (Finsupp.singleAddHom (g : G ⧸ H)).comp
    (MonoidAlgebra.singleAddHom (prt H g))).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem indFrom_single (g : G) (n : ℤ) :
    indFrom H (MonoidAlgebra.single g n) =
      Finsupp.single (g : G ⧸ H) (MonoidAlgebra.single (prt H g) n) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem indFrom_indTo (x : G ⧸ H →₀ MonoidAlgebra ℤ H) :
    indFrom H (indTo H x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single c r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero]
    | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, hx, hy]
    | single h n =>
      have h1 : ((sec H c * (h : G) : G) : G ⧸ H) = c := by
        rw [QuotientGroup.mk_mul_of_mem _ h.2, mk_sec]
      have h2 : prt H (sec H c * (h : G)) = h := by
        refine Subtype.ext ?_
        change (sec H ((sec H c * (h : G) : G) : G ⧸ H))⁻¹ * (sec H c * (h : G)) = h
        rw [h1, inv_mul_cancel_left]
      rw [indTo_single, indFrom_single, h2, h1]

theorem indTo_indFrom (x : MonoidAlgebra ℤ G) : indTo H (indFrom H x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g n =>
    rw [indFrom_single, indTo_single]
    congr 1
    exact mul_inv_cancel_left _ _

theorem indTo_indAct (g : G) (x : G ⧸ H →₀ MonoidAlgebra ℤ H) :
    indTo H (indAct H (MonoidAlgebra ℤ H) g x) =
      MonoidAlgebra.single g (1 : ℤ) * indTo H x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy]
  | single c r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero, mul_zero]
    | add x y hx hy =>
      rw [Finsupp.single_add, map_add, map_add, map_add, mul_add, hx, hy]
    | single h n =>
      rw [indAct_single, smul_eq_mul, MonoidAlgebra.single_mul_single,
        indTo_single, indTo_single, MonoidAlgebra.single_mul_single,
        Subgroup.coe_mul, ← mul_assoc, sec_mul_coc, mul_assoc]

theorem FP.ind_self (n : ℕ) :
    FP (MonoidAlgebra ℤ G) n (indRep H (MonoidAlgebra ℤ H)).asModule := by
  let e : (G ⧸ H →₀ MonoidAlgebra ℤ H) ≃+ MonoidAlgebra ℤ G :=
    { indTo H with
      invFun := indFrom H
      left_inv := indFrom_indTo H
      right_inv := indTo_indFrom H }
  refine FP.of_equiv n (mkEquiv (M := (indRep H (MonoidAlgebra ℤ H)).asModule)
    e (fun g m => ?_)).symm (FP.self n)
  rw [rep_smul]
  exact indTo_indAct H g m

/-- The permutation module of `G/H` is of type `FP_n` if `H` is. -/
theorem FP.perm_quotient {n : ℕ} (h : GroupFP n H) :
    FP (MonoidAlgebra ℤ G) n (permRep G (G ⧸ H)).asModule := by
  have h1 := FP.transport (indFunctor H) ?_ ?_ (fun m => FP.ind_self H m) n
    (trivialModule H) h
  · refine FP.of_equiv n (repEquiv (indRep H (trivialModule H)) (permRep G (G ⧸ H))
      (AddEquiv.refl (G ⧸ H →₀ ℤ)) (fun g x => ?_)) h1
    change indAct H (trivialModule H) g x = Finsupp.mapDomain (g • ·) x
    induction x using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans Finsupp.mapDomain_zero.symm
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        Finsupp.mapDomain_add.symm)
    | single c m =>
      refine (indAct_single H (trivialModule H) g c m).trans ?_
      refine Eq.trans ?_ Finsupp.mapDomain_single.symm
      refine congrArg (Finsupp.single (g • c)) ?_
      exact (rep_smul (Representation.trivial ℤ H ℤ) _ _).trans rfl
  · intro M N
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Finsupp.ext fun c => rfl)
  · intro A B C f g hfg b hb
    classical
    let b' : G ⧸ H →₀ B := b
    have hb' : ∀ c, g.hom (b' c) = 0 := fun c =>
      DFunLike.congr_fun (F := G ⧸ H →₀ C) hb c
    choose! s hs using hfg
    let s' : B → A := fun y => if y = 0 then 0 else s y
    have hs' : ∀ y, g.hom y = 0 → f.hom (s' y) = y := by
      intro y hy
      by_cases h0 : y = 0
      · rw [h0]
        change f.hom (if (0 : B) = 0 then 0 else s 0) = 0
        rw [ite_eq_left rfl, map_zero]
      · change f.hom (if y = 0 then 0 else s y) = y
        rw [ite_eq_right h0, hs y hy]
    refine ⟨Finsupp.mapRange s' (ite_eq_left rfl) b', ?_⟩
    exact Finsupp.ext fun c => hs' _ (hb' c)

/-- A permutation module with finitely many orbits and stabilizers of type
`FP_n` is of type `FP_n`. -/
theorem FP.perm {n : ℕ} (X : Type) [MulAction G X]
    (orb : Finite (MulAction.orbitRel.Quotient G X))
    (stab : ∀ x : X, GroupFP n (MulAction.stabilizer G x)) :
    FP (MonoidAlgebra ℤ G) n (permRep G X).asModule := by
  let _ : Fintype (Quotient (MulAction.orbitRel G X)) := @Fintype.ofFinite _ orb
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X
  have he : ∀ (ω : Quotient (MulAction.orbitRel G X))
      (q : G ⧸ MulAction.stabilizer G ω.out),
      e.symm ⟨ω, q⟩ = MulAction.ofQuotientStabilizer G ω.out q := by
    intro ω q
    rfl
  let L : (X →₀ ℤ) ≃+ ∀ ω : Quotient (MulAction.orbitRel G X),
      (G ⧸ MulAction.stabilizer G ω.out →₀ ℤ) :=
    (Finsupp.domCongr e).trans (Finsupp.sigmaFinsuppLEquivPiFinsupp ℤ).toAddEquiv
  have hL : ∀ x ω q, L x ω q = x (e.symm ⟨ω, q⟩) := fun x ω q => rfl
  have h1 : FP (MonoidAlgebra ℤ G) n (∀ ω : Quotient (MulAction.orbitRel G X),
      (permRep G (G ⧸ MulAction.stabilizer G ω.out)).asModule) :=
    @FP.pi _ _ n _ orb _ _ _ fun ω => FP.perm_quotient _ (stab ω.out)
  refine FP.of_equiv n (mkEquiv (M := (permRep G X).asModule)
    (N := ∀ ω : Quotient (MulAction.orbitRel G X),
      (permRep G (G ⧸ MulAction.stabilizer G ω.out)).asModule)
    L (fun g x => ?_)).symm h1
  funext ω
  rw [Pi.smul_apply, rep_smul, rep_smul]
  refine Finsupp.ext fun q => ?_
  have key : ∀ y : X →₀ ℤ, L (Finsupp.mapDomain (g • ·) y) ω q =
      Finsupp.mapDomain (g • ·) (L y ω) q := by
    intro y
    rw [mapDomain_smul_apply, hL, hL, mapDomain_smul_apply, he, he,
      MulAction.ofQuotientStabilizer_smul]
  exact key x

end Induced

section Criterion

variable {G : Type} [Group G]

/-- The augmentation of a permutation module. -/
noncomputable def augLin (G : Type) [Group G] (X : Type) [MulAction G X] :
    (permRep G X).asModule →ₗ[MonoidAlgebra ℤ G]
      (Representation.trivial ℤ G ℤ).asModule :=
  repLin _ _ (aug X) (fun g x => aug_mapDomain (g • ·) x)

theorem augLin_surjective {X : Type} [MulAction G X] (h : Nonempty X) :
    Surjective (augLin G X) := by
  intro m
  obtain ⟨x⟩ := h
  exact ⟨Finsupp.single x m, aug_single x m⟩

/-- **The criterion.** If `ℤ[X_n] → ⋯ → ℤ[X_0] → ℤ → 0` is an exact sequence of
permutation modules, with finitely many orbits in every `X_i` and stabilizers of
type `FP_{n-i}` in `X_i`, then `G` is of type `FP_n`. -/
theorem GroupFP.of_exact (n : ℕ) (X : ℕ → Type) [∀ i, MulAction G (X i)]
    (orb : ∀ i ≤ n, Finite (MulAction.orbitRel.Quotient G (X i)))
    (stab : ∀ i ≤ n, ∀ x : X i, GroupFP (n - i) (MulAction.stabilizer G x))
    (d : ∀ i, (X (i + 1) →₀ ℤ) →+ (X i →₀ ℤ))
    (equiv : ∀ i (g : G) c, d i (c.mapDomain (g • ·)) = (d i c).mapDomain (g • ·))
    (ne : Nonempty (X 0)) (hd0 : ∀ c, aug _ (d 0 c) = 0)
    (dd : ∀ i c, d i (d (i + 1) c) = 0)
    (ex0 : 0 < n → ∀ z, aug _ z = 0 → ∃ c, d 0 c = z)
    (ex : ∀ i, i + 1 < n → ∀ z, d i z = 0 → ∃ c, d (i + 1) c = z) :
    GroupFP n G := by
  refine FP.of_exact n (fun i => (permRep G (X i)).asModule)
    (fun i => repLin _ _ (d i) (equiv i)) (augLin G (X 0))
    (augLin_surjective ne) ?_ ?_ ?_
  · intro hn z
    refine ⟨ex0 hn z, ?_⟩
    rintro ⟨c, rfl⟩
    exact hd0 c
  · intro i hi z
    refine ⟨ex i hi z, ?_⟩
    rintro ⟨c, rfl⟩
    exact dd i c
  · intro i hi
    exact FP.perm (X i) (orb i hi) (stab i hi)

end Criterion

section Extensions

variable {G Q : Type} [Group G] [Group Q]

/-- **Extensions.** If `G → Q` is surjective, `Q` is of type `FP_n` and the kernel
is of type `FP_m` for all `m`, then `G` is of type `FP_n`. -/
theorem GroupFP.of_extension {n : ℕ} (q : G →* Q) (hq : Surjective q)
    (hker : ∀ m, GroupFP m q.ker) (hQ : GroupFP n Q) : GroupFP n G := by
  let Φ := ModuleCat.restrictScalars.{0} (MonoidAlgebra.mapDomainRingHom ℤ q)
  have hΦ : ∀ (g : G), MonoidAlgebra.mapDomainRingHom ℤ q
      (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single (q g) (1 : ℤ) := by
    intro g
    simp
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  have he : ∀ (g : G) (c : G ⧸ q.ker), e (g • c) = q g * e c := by
    intro g c
    induction c using QuotientGroup.induction_on with
    | H x => exact map_mul q g x
  let E : (G ⧸ q.ker →₀ ℤ) ≃+ MonoidAlgebra ℤ Q :=
    (Finsupp.domCongr e.toEquiv).trans MonoidAlgebra.coeffAddEquiv.symm
  have hE : ∀ c m, E (Finsupp.single c m) = MonoidAlgebra.single (e c) m := by
    intro c m
    change MonoidAlgebra.ofCoeff (Finsupp.domCongr e.toEquiv (Finsupp.single c m)) = _
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    rfl
  have hS : ∀ m, FP (MonoidAlgebra ℤ G) m
      (Φ.obj (ModuleCat.of (MonoidAlgebra ℤ Q) (MonoidAlgebra ℤ Q))) := by
    intro m
    refine FP.of_equiv m (mkEquiv (M := (permRep G (G ⧸ q.ker)).asModule)
      (N := Φ.obj (ModuleCat.of (MonoidAlgebra ℤ Q) (MonoidAlgebra ℤ Q)))
      E (fun g x => ?_)) (FP.perm_quotient q.ker (hker m))
    rw [rep_smul]
    change E (Finsupp.mapDomain (g • ·) x) =
      MonoidAlgebra.mapDomainRingHom ℤ q (MonoidAlgebra.single g (1 : ℤ)) * E x
    rw [hΦ]
    induction x using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, mul_zero]
    | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, mul_add, hx, hy]
    | single c m =>
      rw [Finsupp.mapDomain_single, hE, hE, MonoidAlgebra.single_mul_single, he,
        one_mul]
  have h1 := FP.transport Φ (fun M N => rfl) (fun f g h => h) hS n (trivialModule Q) hQ
  refine FP.of_equiv n (mkEquiv (M := Φ.obj (trivialModule Q))
    (N := (Representation.trivial ℤ G ℤ).asModule) (AddEquiv.refl ℤ)
    (fun g x => ?_)) h1
  rw [rep_smul]
  change MonoidAlgebra.mapDomainRingHom ℤ q (MonoidAlgebra.single g (1 : ℤ)) •
    (show (Representation.trivial ℤ Q ℤ).asModule from x) = x
  rw [hΦ, rep_smul]
  rfl

/-- The trivial group is of type `FP_n` for all `n`. -/
theorem GroupFP.of_subsingleton [Subsingleton G] (n : ℕ) : GroupFP n G := by
  let E : MonoidAlgebra ℤ G ≃+ ℤ := MonoidAlgebra.coeffAddEquiv.trans
    (Finsupp.uniqueLinearEquiv ℤ ℤ (1 : G)).toAddEquiv
  refine FP.of_equiv n (mkEquiv (M := MonoidAlgebra ℤ G)
    (N := (Representation.trivial ℤ G ℤ).asModule) E (fun g x => ?_)) (FP.self n)
  rw [rep_smul, Subsingleton.elim g 1, ← MonoidAlgebra.one_def, one_smul]
  rfl

/-- The type `FP_n` is invariant under isomorphisms. -/
theorem GroupFP.of_mulEquiv {n : ℕ} (e : G ≃* Q) (h : GroupFP n Q) :
    GroupFP n G := by
  have : Subsingleton e.toMonoidHom.ker := ⟨fun a b => Subtype.ext
    (e.injective ((MonoidHom.mem_ker.1 a.2).trans (MonoidHom.mem_ker.1 b.2).symm))⟩
  exact GroupFP.of_extension e.toMonoidHom e.surjective
    (fun m => GroupFP.of_subsingleton m) h

end Extensions

section Ascending

variable {G : Type} [Group G]

/-- **Ascending HNN extensions.** If `t A t⁻¹ ⊆ A`, no positive power of `t` is in
`A`, every element of `G` is `t⁻ⁱ a tʲ` with `a` in `A`, and `A` is of type `FP_n`
for all `n`, then so is `G`. -/
theorem GroupFP.of_ascending_pow (A : Subgroup G) (t : G)
    (ht : ∀ a ∈ A, t * a * t⁻¹ ∈ A) (hpow : ∀ m : ℕ, t ^ (m + 1) ∉ A)
    (hgen : ∀ g : G, ∃ i j : ℕ, ∃ a ∈ A, g = t⁻¹ ^ i * a * t ^ j)
    (h : ∀ n, GroupFP n A) (n : ℕ) : GroupFP n G := by
  classical
  -- right multiplication by `t⁻¹` on the cosets
  let φ : G ⧸ A → G ⧸ A := Quotient.map' (· * t⁻¹) (fun x y hxy => by
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    have h1 := ht _ hxy
    have h2 : (x * t⁻¹)⁻¹ * (y * t⁻¹) = t * (x⁻¹ * y) * t⁻¹ := by group
    rw [h2]
    exact h1)
  have hφ : ∀ g : G, φ (g : G ⧸ A) = ((g * t⁻¹ : G) : G ⧸ A) := fun g => rfl
  have hφG : ∀ (g : G) (c : G ⧸ A), φ (g • c) = g • φ c := by
    intro g c
    induction c using QuotientGroup.induction_on with
    | H x =>
      change ((g * x * t⁻¹ : G) : G ⧸ A) = ((g * (x * t⁻¹) : G) : G ⧸ A)
      rw [mul_assoc]
  -- the boundary map
  let D : (G ⧸ A →₀ ℤ) →+ (G ⧸ A →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom φ - AddMonoidHom.id _
  have hD : ∀ x, D x = x.mapDomain φ - x := fun x => rfl
  have hDG : ∀ (g : G) (x : G ⧸ A →₀ ℤ),
      D (permRep G (G ⧸ A) g x) = permRep G (G ⧸ A) g (D x) := by
    intro g x
    rw [hD, hD, map_sub, permRep_apply, permRep_apply, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    congr 2
    funext c
    exact hφG g c
  -- all cosets are equal modulo the image of `D`
  have h1 : ∀ (c : G ⧸ A) (j : ℕ), Finsupp.single (φ^[j] c) (1 : ℤ) -
      Finsupp.single c 1 ∈ D.range := by
    intro c j
    induction j with
    | zero => rw [iterate_zero, id, sub_self]; exact zero_mem _
    | succ j ih =>
      have h2 : D (Finsupp.single (φ^[j] c) 1) =
          Finsupp.single (φ^[j + 1] c) (1 : ℤ) - Finsupp.single (φ^[j] c) 1 := by
        rw [hD, Finsupp.mapDomain_single, iterate_succ_apply']
      have h3 := add_mem (AddMonoidHom.mem_range.2 ⟨_, h2⟩) ih
      rwa [sub_add_sub_cancel] at h3
  have h2 : ∀ (g : G) (j : ℕ), φ^[j] (g : G ⧸ A) = ((g * t⁻¹ ^ j : G) : G ⧸ A) := by
    intro g j
    induction j with
    | zero => rw [iterate_zero, id, pow_zero, mul_one]
    | succ j ih => rw [iterate_succ_apply', ih, hφ, pow_succ, mul_assoc]
  -- the map `φ` has no periodic cosets, so `D` is injective
  have hper : ∀ (c : G ⧸ A) (i j : ℕ), i < j → φ^[i] c ≠ φ^[j] c := by
    intro c i j hij e
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction c using QuotientGroup.induction_on with
    | H g =>
      rw [h2, h2, QuotientGroup.eq, add_assoc, pow_add, ← mul_assoc g,
        inv_mul_cancel_left, inv_pow, inv_mem_iff] at e
      exact hpow m e
  have hDi : ∀ x, D x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hx' : x.mapDomain φ = x := sub_eq_zero.1 hx
    have hS : x.support ⊆ x.support.image φ := by
      have h5 : (x.mapDomain φ).support ⊆ x.support.image φ :=
        Finsupp.mapDomain_support
      rwa [hx'] at h5
    have hS' : x.support = x.support.image φ :=
      Finset.eq_of_subset_of_card_le hS Finset.card_image_le
    obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
    have hit : ∀ j : ℕ, φ^[j] c ∈ x.support := by
      intro j
      induction j with
      | zero => exact hc
      | succ j ih =>
        rw [iterate_succ_apply', hS']
        exact Finset.mem_image_of_mem φ ih
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun j : ℕ => (⟨φ^[j] c, hit j⟩ : x.support))
    have e' : φ^[i] c = φ^[j] c := congrArg Subtype.val e
    rcases lt_or_gt_of_ne hij with h5 | h5
    · exact hper c i j h5 e'
    · exact hper c j i h5 e'.symm
  have h3 : ∀ c : G ⧸ A, Finsupp.single c (1 : ℤ) -
      Finsupp.single ((1 : G) : G ⧸ A) 1 ∈ D.range := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨i, j, a, ha, rfl⟩ := hgen g
      have h4 : φ^[j] ((t⁻¹ ^ i * a * t ^ j : G) : G ⧸ A) =
          φ^[i] ((1 : G) : G ⧸ A) := by
        rw [h2, h2, one_mul, inv_pow t j, mul_inv_cancel_right,
          QuotientGroup.mk_mul_of_mem _ ha]
      have h5 := sub_mem (h1 ((1 : G) : G ⧸ A) i)
        (h1 ((t⁻¹ ^ i * a * t ^ j : G) : G ⧸ A) j)
      rw [h4, sub_sub_sub_cancel_left] at h5
      exact h5
  have h4 : ∀ z : G ⧸ A →₀ ℤ,
      z - Finsupp.single ((1 : G) : G ⧸ A) (aug _ z) ∈ D.range := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.single_zero, sub_zero]; exact zero_mem _
    | add x y hx hy =>
      rw [map_add, Finsupp.single_add, add_sub_add_comm]
      exact add_mem hx hy
    | single c m =>
      have h5 := zsmul_mem (h3 c) m
      rw [zsmul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        mul_one] at h5
      rw [aug_single]
      exact h5
  have hFP : ∀ m, FP (MonoidAlgebra ℤ G) m (permRep G (G ⧸ A)).asModule :=
    fun m => FP.perm_quotient A (h m)
  let i : (permRep G (G ⧸ A)).asModule →ₗ[MonoidAlgebra ℤ G]
      (permRep G (G ⧸ A)).asModule :=
    repLin (permRep G (G ⧸ A)) (permRep G (G ⧸ A)) D hDG
  have hS : FP (MonoidAlgebra ℤ G) (n + 1)
      (Representation.trivial ℤ G ℤ).asModule := by
    refine FP.of_ses (A := (permRep G (G ⧸ A)).asModule)
      (B := (permRep G (G ⧸ A)).asModule) i (augLin G (G ⧸ A)) ?_
      (augLin_surjective ⟨((1 : G) : G ⧸ A)⟩) ?_ ?_ (hFP n) (hFP (n + 1))
    · rw [injective_iff_map_eq_zero]
      exact hDi
    · have key : ∀ y : G ⧸ A →₀ ℤ, aug (G ⧸ A) (D y) = 0 := by
        intro y
        rw [hD, map_sub, aug_mapDomain, sub_self]
      exact fun x => key x
    · have key : ∀ y : G ⧸ A →₀ ℤ, aug (G ⧸ A) y = 0 → ∃ a, D a = y := by
        intro y hy
        have h5 := h4 y
        rw [hy, Finsupp.single_zero, sub_zero] at h5
        exact AddMonoidHom.mem_range.1 h5
      exact fun z hz => key z hz
  exact FP.pred n hS

/-- **Ascending HNN extensions**, with a homomorphism to the integers that vanishes
on `A` and is `1` at `t`. -/
theorem GroupFP.of_ascending (A : Subgroup G) (t : G)
    (ht : ∀ a ∈ A, t * a * t⁻¹ ∈ A) (χ : G →* Multiplicative ℤ)
    (hA : ∀ a ∈ A, χ a = 1) (hχ : χ t = Multiplicative.ofAdd 1)
    (hgen : ∀ g : G, ∃ i j : ℕ, ∃ a ∈ A, g = t⁻¹ ^ i * a * t ^ j)
    (h : ∀ n, GroupFP n A) (n : ℕ) : GroupFP n G := by
  refine GroupFP.of_ascending_pow A t ht (fun m hm => ?_) hgen h n
  have h1 := hA _ hm
  rw [map_pow, hχ, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one] at h1
  exact Nat.succ_ne_zero m (Int.natCast_eq_zero.1 h1)

end Ascending

end BieriCentre

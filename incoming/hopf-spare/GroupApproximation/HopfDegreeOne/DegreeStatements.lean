import Mathlib

/-!
# The degree of the self-map of the double: statements only

Written by hand on 16 December 2026.  NOT COMPILED, and nothing here is proved.  Every result is
a `def … : Prop`, so that no unproved theorem stands in the file.  It covers sections 5 and 6 of
`incoming/hopf/plans/SHEAR.md`.

Convention: the manifold has dimension `k + 1` with `1 ≤ k`, so that no subtraction occurs.
`H_i(S)` is Mathlib's singular homology with integer coefficients of the subspace `S`.

No relative homology is used.  Its place is taken by the boundary map of Mayer-Vietoris
`H_{k+1}(M) → H_k(V ∖ {y})`, for the cover of `M` by `M ∖ {y}` and an open `V` containing `y`.

Names on ga main that the proofs would use.  `HS` is
`GroupApproximation.ThirdParty.HamSandwich.SphereOddDegree`:
* `HS.mvShortComplex_shortExact`, `HS.mvHomology_exact_inter`, `HS.mvHomology_exact_sum`,
  `HS.mvHomology_exact_X` (Mayer-Vietoris for two open sets that cover the whole space),
* `HS.smallChains_inclusion_quasiIso` (small simplices),
* `HS.subChainCorestrict`, `HS.subspaceHomologyIso` (chains supported in `S` = chains of `S`),
* `HS.homologyIsoOfHomotopyEquivModule` (homotopy invariance),
* `HS.sphereTopHomologyIso_unconditional` (`H_n(S^n; ℤ) ≅ ℤ` for `n ≥ 1`),
* `GroupApproximation.CharClass.sphereHomologyOf_isZero_of_gt` (`H_i(S^n) = 0` for `i > n`),
* `GroupApproximation.AlgTop.puncturedHomotopyEquivSphere` (`E ∖ {0} ≃ₕ` unit sphere).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology

noncomputable section

namespace DoubleDegree

/-! ## 0. Homology of subspaces, and the definition of degree one -/

/-- `H_n( · ; ℤ)`, Mathlib's functor. -/
abbrev Hn (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

/-- `f` has degree one on the closed connected `n`-manifold `M`: `H_n(M; ℤ)` is infinite cyclic
(`M` is orientable), and `f` induces the identity on it. -/
def HasDegreeOne (n : ℕ) {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  Nonempty ((Hn n).obj (TopCat.of M) ≅ ModuleCat.of ℤ ℤ) ∧
    (Hn n).map (TopCat.ofHom f) = 𝟙 ((Hn n).obj (TopCat.of M))

section Subspaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `H_i(S; ℤ)` for a subset `S` of a space. -/
abbrev HSub (S : Set X) (i : ℕ) : ModuleCat.{0} ℤ := (Hn i).obj (TopCat.of S)

/-- The map `H_i(S) → H_i(T)` induced by `f : X → Y` with `f(S) ⊆ T`. -/
def hmap (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) (i : ℕ) :
    HSub S i ⟶ HSub T i :=
  (Hn i).map (TopCat.ofHom ⟨h.restrict f S T, f.continuous.restrict h⟩)

/-- The map `H_i(S) → H_i(T)` for `S ⊆ T`. -/
def hincl {S T : Set X} (h : S ⊆ T) (i : ℕ) : HSub S i ⟶ HSub T i :=
  hmap (ContinuousMap.id X) (fun _ hx => h hx) i

end Subspaces

/-- **1. Homotopy equivalences.**  If `f : S → T` is a homotopy equivalence, `H_i` is an
isomorphism. -/
def IsoOfHomotopyEquiv : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (S : Set X) (T : Set Y)
    (h : Set.MapsTo f S T) (e : ContinuousMap.HomotopyEquiv S T),
    (∀ x : S, ((e.toFun x : T) : Y) = f x) → ∀ i, IsIso (hmap f h i)

/-! ## 2. Mayer-Vietoris for two open sets that need not cover, with naturality

On main: exactness for a cover of the whole space, by chains supported in `U`, `V`, `U ∩ V`.
To add: the passage to the subspace `U ∪ V`, and naturality of `δ` (on main only for cohomology).
Naturality follows from `HomologicalComplex.HomologySequence.δ_naturality`. -/

/-- The boundary map of Mayer-Vietoris, exactness, and naturality. -/
structure MayerVietoris where
  δ : ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V →
    ∀ i : ℕ, HSub (U ∪ V) (i + 1) ⟶ HSub (U ∩ V) i
  /-- What `δ` kills comes from the two pieces. -/
  exact_union : ∀ {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (i : ℕ) (a : HSub (U ∪ V) (i + 1)), (δ U V hU hV i).hom a = 0 ↔
      ∃ (u : HSub U (i + 1)) (v : HSub V (i + 1)),
        a = (hincl Set.subset_union_left (i + 1)).hom u
          + (hincl Set.subset_union_right (i + 1)).hom v
  /-- What dies in both pieces is a boundary. -/
  exact_inter : ∀ {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (i : ℕ) (w : HSub (U ∩ V) i),
      ((hincl Set.inter_subset_left i).hom w = 0 ∧ (hincl Set.inter_subset_right i).hom w = 0) ↔
        ∃ a, (δ U V hU hV i).hom a = w
  /-- Two classes that agree in the union come from the intersection. -/
  exact_pieces : ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V →
    ∀ (i : ℕ) (u : HSub U i) (v : HSub V i),
      (hincl (Set.subset_union_left (t := V)) i).hom u
          = (hincl (Set.subset_union_right (s := U)) i).hom v ↔
        ∃ w : HSub (U ∩ V) i, (hincl Set.inter_subset_left i).hom w = u ∧
          (hincl Set.inter_subset_right i).hom w = v
  /-- `δ` commutes with continuous maps of covers. -/
  naturality : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (U' V' : Set Y) (hU' : IsOpen U')
    (hV' : IsOpen V') (h₁ : Set.MapsTo f U U') (h₂ : Set.MapsTo f V V') (i : ℕ),
      hmap f (h₁.union_union h₂) (i + 1) ≫ δ U' V' hU' hV' i
        = δ U V hU hV i ≫ hmap f (h₁.inter_inter h₂) i

def MayerVietorisStatement : Prop := Nonempty MayerVietoris

/-! ## 3. The complement of a finite union of compact convex sets in `ℝ^{k+1}` -/

section Euclidean

/-- **3a.** A convex set, empty or not, has no homology in positive degrees. -/
def ConvexZero : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E), Convex ℝ S →
    ∀ i, 1 ≤ i → IsZero (HSub S i)

/-- **3b.** `H_i(E ∖ {x}) = 0` for `i ≥ k + 1 = dim E`, and `H_k(E ∖ {x}) ≅ ℤ`. -/
def PuncturedSpace : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ),
    Module.finrank ℝ E = k + 1 → 1 ≤ k → ∀ x : E,
      (∀ i, k + 1 ≤ i → IsZero (HSub ({x}ᶜ : Set E) i)) ∧
        Nonempty (HSub ({x}ᶜ : Set E) k ≅ ModuleCat.of ℤ ℤ)

/-- **3c.** For `C` convex and bounded and `x ∈ C`, the inclusion `E ∖ C → E ∖ {x}` is an
isomorphism on homology.  Homotopy inverse: `y ↦ x + ρ (y - x)/|y - x|` with `C` in the open ball
of radius `ρ` about `x`.  The straight homotopy on `E ∖ C` moves along the ray from `x`: it stays
outside `C` when it moves outwards, because `C` is convex, and outside the ball when it moves
inwards.  `x` need not be an interior point. -/
def ConvexComplement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E), Convex ℝ C →
    Bornology.IsBounded C → ∀ (x : E) (hx : x ∈ C) (i : ℕ),
      IsIso (hincl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) i)

/-- **3d.** The induction over the number of sets.  It has to be stated for every finite family,
connected or not, because `(C₁ ∪ … ∪ C_{N-1}) ∩ C_N` can be disconnected or empty.
(i) `H_i(E ∖ A) = 0` for `i ≥ dim E`.
(ii) A class of `H_k(E ∖ A)` that vanishes in `H_k(E ∖ {x})` for every `x ∈ A` is zero.
Step: Mayer-Vietoris for `E ∖ A'` and `E ∖ C_N`, whose union is `E ∖ (A' ∩ C_N)`; there (i) for
`N - 1` sets gives `H_{k+1} = 0`, so `H_k(E ∖ A)` injects into the sum. -/
def ComplementOfUnion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ),
    Module.finrank ℝ E = k + 1 → 1 ≤ k → ∀ (N : ℕ) (C : Fin N → Set E),
      (∀ j, IsCompact (C j)) → (∀ j, Convex ℝ (C j)) →
        (∀ i, k + 1 ≤ i → IsZero (HSub (⋃ j, C j)ᶜ i)) ∧
          ∀ a : HSub (⋃ j, C j)ᶜ k,
            (∀ (x : E) (hx : x ∈ ⋃ j, C j),
              (hincl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) k).hom a = 0) →
              a = 0

/-- **3e.** If the union `A` is connected, `H_k(E ∖ A) → H_k(E ∖ {x})` is an isomorphism for every
`x ∈ A`.  Injective: the set of `y ∈ A` where a class vanishes is a union of some of the `C j`, and
so is its complement in `A` (3c), so it is empty or `A`; then 3d (ii).  Onto: restrict from the
complement of a big ball, by 3c. -/
def ComplementOfConnectedUnion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ),
    Module.finrank ℝ E = k + 1 → 1 ≤ k → ∀ (N : ℕ) (C : Fin N → Set E),
      (∀ j, IsCompact (C j)) → (∀ j, Convex ℝ (C j)) → IsConnected (⋃ j, C j) →
        ∀ (x : E) (hx : x ∈ ⋃ j, C j),
          IsIso (hincl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) k)

/-- **3f.** A union of `N` open convex sets has no homology in degrees `i ≥ max(N, 1)`. -/
def OpenUnionZero : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (U : Fin N → Set E),
    (∀ j, IsOpen (U j)) → (∀ j, Convex ℝ (U j)) →
      ∀ i, N ≤ i → 1 ≤ i → IsZero (HSub (⋃ j, U j) i)

/-- **3g.** The only form of excision that is needed: for `A ⊆ V ⊆ E`, `A` closed, `V` open and
`H_k(V) = 0`, the inclusion `V ∖ A → E ∖ A` is an isomorphism on `H_k`, `k ≥ 1`. -/
def ExcisionInSpace : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (V A : Set E), IsOpen V → IsClosed A →
    A ⊆ V → ∀ k, 1 ≤ k → IsZero (HSub V k) →
      IsIso (hincl (show V \ A ⊆ Aᶜ from fun _ hx => hx.2) k)

end Euclidean

/-! ## 4. From `ℝ^{k+1}` to the space `M` -/

/-- **4a.** `M` a space, `V ⊆ M` open, `p : M → E` an open embedding on `V`, `y ∈ A ⊆ V`, `A` closed
in `M`, `p(A)` a connected finite union of compact convex sets, and `V`, `M ∖ A` without homology in
degrees `k`, `k + 1`.  Then `δ : H_{k+1}(M) → H_k(V ∖ {y})` is an isomorphism, and
`H_{k+1}(M) ≅ ℤ`. -/
def BoundaryIso : Prop :=
  ∀ (mv : MayerVietoris) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ), Module.finrank ℝ E = k + 1 → 1 ≤ k →
    ∀ (M : Type) [TopologicalSpace M] [T1Space M] (V A : Set M) (hV : IsOpen V) (p : C(M, E)),
      IsOpenEmbedding (V.restrict p) → IsClosed A → A ⊆ V →
      (∃ (N : ℕ) (C : Fin N → Set E), (∀ j, IsCompact (C j)) ∧ (∀ j, Convex ℝ (C j)) ∧
        p '' A = ⋃ j, C j) → IsConnected (p '' A) →
      IsZero (HSub V k) → IsZero (HSub V (k + 1)) → IsZero (HSub Aᶜ k) → IsZero (HSub Aᶜ (k + 1)) →
      ∀ y ∈ A, IsIso (mv.δ ({y}ᶜ : Set M) V isOpen_compl_singleton hV k) ∧
        Nonempty ((Hn (k + 1)).obj (TopCat.of M) ≅ ModuleCat.of ℤ ℤ)

/-- **4b. The degree.**  `f : M → M` with `f⁻¹(y) = {y'}`, `y, y' ∈ V`, mapping an open `V' ⊆ V`
with `y' ∈ V'` homeomorphically onto `V`; the boundary maps of 4a at `y` and `y'` are
isomorphisms.  Then `f` is an isomorphism on `H_{k+1}(M)`. -/
def IsoOfOnePreimage : Prop :=
  ∀ (mv : MayerVietoris) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ), 1 ≤ k →
    ∀ (M : Type) [TopologicalSpace M] [T1Space M] (V V' : Set M) (hV : IsOpen V) (p : C(M, E)),
      IsOpenEmbedding (V.restrict p) → IsZero (HSub V k) → IsOpen V' → V' ⊆ V →
      ∀ (f : C(M, M)) (y y' : M), y ∈ V → y' ∈ V' → f ⁻¹' {y} = {y'} →
      (∃ e : V' ≃ₜ V, ∀ x : V', ((e x : V) : M) = f x) →
      IsIso (mv.δ ({y}ᶜ : Set M) V isOpen_compl_singleton hV k) →
      IsIso (mv.δ ({y'}ᶜ : Set M) V isOpen_compl_singleton hV k) →
      IsIso ((Hn (k + 1)).map (TopCat.ofHom f))

/-- **4c.** No signs: an isomorphism of `ℤ` is `±1`, so its square is the identity. -/
def SquareHasDegreeOne : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (n : ℕ) (f : C(M, M)),
    Nonempty ((Hn n).obj (TopCat.of M) ≅ ModuleCat.of ℤ ℤ) →
      IsIso ((Hn n).map (TopCat.ofHom f)) → HasDegreeOne n (f.comp f)

/-! ## 5. The double of a union of boxes -/

/-- What sections 5 and 6 use about the function `F_U` of `SHEAR.md` (called `F` here).
`push` is the lemma of the additions of 13:25. -/
structure BoxFunction (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) where
  F : C(E, ℝ)
  φ : C(E, E)
  d : ℝ
  d_pos : 0 < d
  push : ∀ (x : E) (a : ℝ), |F x| ≤ d → |a| ≤ d → F (x + a • φ x) = F x + a
  compact : IsCompact {x | F x ≤ 0}
  connected : IsConnected {x | F x ≤ 0}
  /-- The number `N` of open sets must not depend on `c`. -/
  open_boxes : ∀ c, |c| ≤ d → ∃ U : Fin N → Set E, (∀ j, IsOpen (U j)) ∧ (∀ j, Convex ℝ (U j)) ∧
    {x | F x < c} = ⋃ j, U j
  closed_boxes : ∀ c, -d ≤ c → c < 0 → ∃ (n : ℕ) (C : Fin n → Set E), (∀ j, IsCompact (C j)) ∧
    (∀ j, Convex ℝ (C j)) ∧ {x | F x ≤ c} = ⋃ j, C j

namespace BoxFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (B : BoxFunction E N)

/-- The domain `U = {F ≤ 0}`. -/
abbrev Dom : Type := {x : E // B.F x ≤ 0}

/-- The double `M = {(x, z) : |z| = -F(x)}`. -/
abbrev Dbl : Type := {q : E × ℝ // |q.2| = -B.F q.1}

/-- The lower half `x ↦ (x, F(x))`. -/
def lower : C(B.Dom, B.Dbl) where
  toFun x := ⟨(x.1, B.F x.1), abs_of_nonpos x.2⟩
  continuous_toFun := by fun_prop

/-- The fold `(x, z) ↦ x`. -/
def fold : C(B.Dbl, B.Dom) where
  toFun q := ⟨q.1.1, by have := abs_nonneg q.1.2; linarith [q.2]⟩
  continuous_toFun := by fun_prop

end BoxFunction

/-- **5a.** For `0 < c ≤ d` the part `z < c` of the double has the homology of `{F < c}`: both
shrink to `{F ≤ 0}` along `φ`. -/
def LowerPartHomology : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (B : BoxFunction E N) (c : ℝ),
    0 < c → c ≤ B.d → ∀ i, Nonempty
      (HSub {q : B.Dbl | q.1.2 < c} i ≅ HSub {x : E | B.F x < c} i)

/-- **5b.** `{F ≤ -c}` is connected for `0 < c ≤ d`: it is the image of `{F ≤ 0}` under
`x ↦ x - (F(x) + c)⁺ φ(x)`. -/
def SmallerConnected : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (B : BoxFunction E N) (c : ℝ),
    0 < c → c ≤ B.d → IsConnected {x : E | B.F x ≤ -c}

/-- **5c. The map.**  `j : U → U` injective with `F(j x) < 0`, open on `{F < 0}`, and `g : U → U`
with `g ∘ j = 1`.  Then there is `f : M → M` with `f ∘ lower = lower ∘ g` that is an isomorphism on
`H_{k+1}(M) ≅ ℤ`.  Hypothesis `N ≤ k`: the dimension is at least one more than the number of
boxes; the extra coordinates of `SHEAR.md` provide it. -/
def DoubleMap : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k N : ℕ),
    Module.finrank ℝ E = k + 1 → 1 ≤ k → N ≤ k → ∀ (B : BoxFunction E N) (j g : C(B.Dom, B.Dom)),
      Function.Injective j → (∀ x, B.F (j x).1 < 0) →
      IsOpenEmbedding (fun x : {x : E // B.F x < 0} => ((j ⟨x.1, x.2.le⟩ : B.Dom) : E)) →
      g.comp j = ContinuousMap.id B.Dom →
      ∃ f : C(B.Dbl, B.Dbl), f.comp B.lower = B.lower.comp g ∧
        Nonempty ((Hn (k + 1)).obj (TopCat.of B.Dbl) ≅ ModuleCat.of ℤ ℤ) ∧
        IsIso ((Hn (k + 1)).map (TopCat.ofHom f))

/-- **5d. The endpoint of sections 5 and 6.**  If moreover `g` is not injective on `π₁`, then `M`
has a self-map of degree one that is not injective on `π₁`. -/
def DegreeOneNotInjective : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k N : ℕ),
    Module.finrank ℝ E = k + 1 → 1 ≤ k → N ≤ k → ∀ (B : BoxFunction E N) (j g : C(B.Dom, B.Dom)),
      Function.Injective j → (∀ x, B.F (j x).1 < 0) →
      IsOpenEmbedding (fun x : {x : E // B.F x < 0} => ((j ⟨x.1, x.2.le⟩ : B.Dom) : E)) →
      g.comp j = ContinuousMap.id B.Dom →
      (∃ x : B.Dom, ¬ Function.Injective (FundamentalGroup.map g x)) →
      ∃ f : C(B.Dbl, B.Dbl), HasDegreeOne (k + 1) f ∧
        ∃ q : B.Dbl, ¬ Function.Injective (FundamentalGroup.map f q)

end DoubleDegree

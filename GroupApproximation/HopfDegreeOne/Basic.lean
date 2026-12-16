import Mathlib

/-!
# Shared definitions for the proof of `DegreeOneAnswer`

* `KillsLoop f`: some loop that is not nullhomotopic becomes nullhomotopic under `f`.  This takes
  the place of "not injective on the fundamental group": it needs no base point and does not change
  under homotopies.
* `FinComplex V`: a finite simplicial complex with vertex set `V`, and `FinComplex.space`, its
  realization in `V → ℝ`, normalized by `max x = 1`.
* `Domain ι`: a compact domain `{H ≤ 0}` in `ι → ℝ` with the few properties of `H` that the proof
  uses.  `Domain.double` is the double; `D.IsCube Q` says that `Q` is the product of `D` with a
  cube.
* `PresData`: the letters and the relators of a finite presentation.  A relator may be empty; its
  disc is then a sphere.
-/

namespace GroupApproximation.HopfDegreeOne

open Topology ContinuousMap

/-! ## Maps that kill a loop -/

section KillsLoop

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Some loop that is not nullhomotopic becomes nullhomotopic under `f`. -/
def KillsLoop (f : C(X, Y)) : Prop :=
  ∃ g : C(Circle, X), ¬ g.Nullhomotopic ∧ (f.comp g).Nullhomotopic

theorem nullhomotopic_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (hg : g.Nullhomotopic) :
    f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, h.trans hy⟩

theorem KillsLoop.of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (hf : KillsLoop f) :
    KillsLoop g := by
  obtain ⟨c, hc, hfc⟩ := hf
  exact ⟨c, hc, nullhomotopic_of_homotopic (h.symm.comp (.refl c)) hfc⟩

/-- What `f` kills, `g ∘ f` kills. -/
theorem KillsLoop.comp_left {f : C(X, Y)} (hf : KillsLoop f) (g : C(Y, Z)) :
    KillsLoop (g.comp f) := by
  obtain ⟨c, hc, hfc⟩ := hf
  exact ⟨c, hc, hfc.comp_right g⟩

/-- If `i` has a left inverse up to homotopy and `f ∘ i` is homotopic to `i ∘ R`, then `f` kills
the image of what `R` kills. -/
theorem KillsLoop.of_retract {i : C(X, Y)} {k : C(Y, X)} (hk : (k.comp i).Homotopic (.id X))
    {R : C(X, X)} {f : C(Y, Y)} (hf : (f.comp i).Homotopic (i.comp R)) (hR : KillsLoop R) :
    KillsLoop f := by
  obtain ⟨c, hc, hRc⟩ := hR
  refine ⟨i.comp c, fun h ↦ hc ?_, ?_⟩
  · exact nullhomotopic_of_homotopic (hk.symm.comp (.refl c)) (h.comp_right k)
  · exact nullhomotopic_of_homotopic (hf.comp (.refl c)) (hRc.comp_right i)

/-- A map that kills a loop has no left inverse up to homotopy. -/
theorem KillsLoop.not_leftInverse {f : C(X, Y)} (hf : KillsLoop f) (g : C(Y, X)) :
    ¬ (g.comp f).Homotopic (.id X) := by
  intro h
  obtain ⟨c, hc, hfc⟩ := hf
  exact hc (nullhomotopic_of_homotopic (h.symm.comp (.refl c)) (hfc.comp_right g))

end KillsLoop

/-! ## Finite simplicial complexes -/

/-- A finite simplicial complex with vertex set `V`: a family of finite sets of vertices that is
closed under subsets and contains every single vertex. -/
structure FinComplex (V : Type) where
  faces : Set (Finset V)
  down_closed : ∀ ⦃s t : Finset V⦄, s ∈ faces → t ⊆ s → t ∈ faces
  singleton_mem : ∀ v : V, {v} ∈ faces

/-- The realization of a complex: nonnegative functions on the vertices with largest value `1` that
are positive on a face only. -/
def FinComplex.space {V : Type} [Fintype V] (L : FinComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ (∃ v, x v = 1) ∧
    ∃ s ∈ L.faces, ∀ v, 0 < x v → v ∈ s}

/-! ## Compact domains and their doubles -/

/-- A compact domain `{H ≤ 0}` in `ι → ℝ`.

* `dir` is a Lipschitz field of directions along which `H` grows with speed one, as long as its
  value stays between `-c` and `c`.  It gives collars and retractions.
* `H_add_dir_le` is the same for an upper bound of `H`.  The product with a cube needs it.
* `shift` says more near one point `x₀`: the direction at any point near `x₀` serves for all points
  near `x₀`.  It gives the charts of the double and its smooth structure.
* `boxes` says that the sets `{H ≤ a}` for small `a` are unions of `num` closed boxes.  It gives the
  homology. -/
structure Domain (ι : Type) [Fintype ι] where
  H : C(ι → ℝ, ℝ)
  c : ℝ
  c_pos : 0 < c
  c_lt_one : c < 1
  isCompact_le : IsCompact {x | H x ≤ c}
  dir : C(ι → ℝ, ι → ℝ)
  dir_lipschitz : ∃ K, LipschitzWith K dir
  H_add_dir_le : ∀ x u s, |u| ≤ c → |u + s| ≤ c → H x ≤ u → H (x + s • dir x) ≤ u + s
  H_add_dir : ∀ x s, |H x| ≤ c → |H x + s| ≤ c → H (x + s • dir x) = H x + s
  shift : ∀ x₀, |H x₀| < c → ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
    H (q.2.1 + q.2.2 • dir q.1) = H q.2.1 + q.2.2
  num : ℕ
  boxes : ∀ a, |a| ≤ c → ∃ l u : Fin num → ι → ℝ, {x | H x ≤ a} = ⋃ j, Set.Icc (l j) (u j)

namespace Domain

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The compact domain itself. -/
def carrier (D : Domain ι) : Set (ι → ℝ) := {x | D.H x ≤ 0}

/-- The double of the domain, as the hypersurface `max (H z) (|y| - 1) = 0`: a top `y = 1`, a bottom
`y = -1`, and the side `{H = 0} × [-1, 1]`. -/
def double (D : Domain ι) : Set ((ι → ℝ) × ℝ) := {p | max (D.H p.1) (|p.2| - 1) = 0}

/-- The bottom of the double. -/
def bottom (D : Domain ι) : C(D.carrier, D.double) where
  toFun z := ⟨(z, -1), by
    have hz : D.H z ≤ 0 := z.2
    simp [double, hz]⟩
  continuous_toFun := by fun_prop

/-- The fold of the double onto the domain. -/
def fold (D : Domain ι) : C(D.double, D.carrier) where
  toFun p := ⟨p.1.1, (le_max_left _ _).trans_eq p.2⟩
  continuous_toFun := by fun_prop

theorem fold_comp_bottom (D : Domain ι) : D.fold.comp D.bottom = .id D.carrier := rfl

/-- The open top of the double. -/
def openTop (D : Domain ι) : Set D.double := {p | D.H p.1.1 < 0 ∧ p.1.2 = 1}

/-- `f` takes a part of the open top homeomorphically onto the open top, and nothing else lands
there. -/
def CoversTopOnce (D : Domain ι) (f : C(D.double, D.double)) : Prop :=
  f ⁻¹' D.openTop ⊆ D.openTop ∧
    ∃ g : C(D.openTop, D.double), (∀ p, f (g p) = p) ∧ ∀ q (hq : f q ∈ D.openTop), g ⟨f q, hq⟩ = q

/-- `Q` is the product of `D` with the cube `[-1, 1]^κ`. -/
structure IsCube (D : Domain ι) (Q : Domain (ι ⊕ κ)) : Prop where
  c_le : Q.c ≤ D.c
  le_iff : ∀ z a, 0 ≤ a → (Q.H z ≤ a ↔ D.H (fun i ↦ z (.inl i)) ≤ a ∧ ∀ j, |z (.inr j)| - 1 ≤ a)
  lt_iff : ∀ z, Q.H z < 0 ↔ D.H (fun i ↦ z (.inl i)) < 0 ∧ ∀ j, |z (.inr j)| - 1 < 0

end Domain

/-! ## Finite presentations -/

/-- The letters and relators of a finite presentation.  A relator is a list of letters with signs,
`true` for the letter and `false` for its inverse; it need not be reduced and may be empty. -/
structure PresData where
  S : Type
  R : Type
  [fintypeS : Fintype S]
  [fintypeR : Fintype R]
  rel : R → List (S × Bool)

attribute [instance] PresData.fintypeS PresData.fintypeR

namespace PresData

/-- The group of the presentation. -/
abbrev group (P : PresData) : Type := PresentedGroup (Set.range fun r ↦ FreeGroup.mk (P.rel r))

/-- The same presentation with `N` more empty relators, that is with `N` more spheres. -/
def addSpheres (P : PresData) (N : ℕ) : PresData where
  S := P.S
  R := P.R ⊕ Fin N
  rel := Sum.elim P.rel fun _ ↦ []

end PresData

end GroupApproximation.HopfDegreeOne

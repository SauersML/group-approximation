import GroupApproximation.Manuscript.NonMFNotes.Full.TWWKK.QalgStabMuAux
import GroupApproximation.Manuscript.NonMFNotes.Full.TWWKK.NonUnitalHomotopy
import GroupApproximation.Meta.AxiomGuard

/-!
# Functoriality of the stabilization: `id_𝒦 ⊗ f : 𝒦 ⊗ X → 𝒦 ⊗ Y`

For a `⋆`-homomorphism `f : X → Y` of C⋆-algebras we build `Stab.map f : 𝒦 ⊗ X → 𝒦 ⊗ Y`, the
map that applies `f` to every matrix entry.  This is known mathematics (J. Cuntz, *A new look
at KK-theory*, K-Theory 1 (1987) 31--51, §1; Blackadar, *K-Theory for Operator Algebras*, 17.8).

* `Stab.map_single`: `(id_𝒦 ⊗ f) (e_{ij} ⊗ x) = e_{ij} ⊗ f x`, and `Stab.entry_map`:
  `((id_𝒦 ⊗ f) x)_{ij} = f (x_{ij})`;
* `Stab.map_id`, `Stab.map_comp`: `𝒦 ⊗ -` is a functor;
* `Stab.map_nhomotopic`: it preserves homotopy.

## The construction

`IsMap f x y` says that `y ∈ 𝒦 ⊗ Y` has the entries `f (x_{ij})`.  There is at most one such `y`,
because an element of `𝒦 ⊗ Y` is determined by its entries.  Since `f` is contractive on
`n × n` matrices, `‖y‖ ≤ ‖x‖` (`norm_le_of_isMap`).  So the set of all `x` that have a `y` is
closed, and it contains the matrix units and is closed under addition, hence it is everything
(`exists_isMap`).  The product law holds on matrix units and extends by continuity.

Manuscript: `non_mf_group_notes.tex`, UCT hypothesis of `thm:fixed-radical-membership`.
-/

namespace GroupApproximation.Full.TWWKK

universe u

noncomputable section

open Filter Topology

namespace Stab

variable {X Y Z : Type u} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
  [NonUnitalCStarAlgebra Z]

/-! ## Elements with prescribed entries -/

/-- `y` has the entries `f (x_{ij})`. -/
def IsMap (f : X →⋆ₙₐ[ℂ] Y) (x : Stab X) (y : Stab Y) : Prop :=
  ∀ i j : ℕ, entry i j y = f (entry i j x)

theorem isMap_zero (f : X →⋆ₙₐ[ℂ] Y) : IsMap f 0 0 := fun i j => by
  rw [entry_zero, entry_zero, map_zero]

theorem isMap_add {f : X →⋆ₙₐ[ℂ] Y} {x x' : Stab X} {y y' : Stab Y} (h : IsMap f x y)
    (h' : IsMap f x' y') : IsMap f (x + x') (y + y') := fun i j => by
  rw [entry_add, entry_add, h i j, h' i j, map_add]

theorem isMap_sub {f : X →⋆ₙₐ[ℂ] Y} {x x' : Stab X} {y y' : Stab Y} (h : IsMap f x y)
    (h' : IsMap f x' y') : IsMap f (x - x') (y - y') := fun i j => by
  rw [entry_sub, entry_sub, h i j, h' i j, map_sub]

theorem isMap_smul {f : X →⋆ₙₐ[ℂ] Y} (c : ℂ) {x : Stab X} {y : Stab Y} (h : IsMap f x y) :
    IsMap f (c • x) (c • y) := fun i j => by
  rw [entry_smul, entry_smul, h i j, map_smul]

theorem isMap_star {f : X →⋆ₙₐ[ℂ] Y} {x : Stab X} {y : Stab Y} (h : IsMap f x y) :
    IsMap f (star x) (star y) := fun i j => by
  rw [entry_star, entry_star, h j i, map_star]

theorem isMap_single (f : X →⋆ₙₐ[ℂ] Y) (i j : ℕ) (b : X) :
    IsMap f (single i j b) (single i j (f b)) := fun k l => by
  rw [MuAux.entry_single, MuAux.entry_single]
  by_cases h : k = i ∧ l = j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_zero]

/-- **Applying `f` to the entries does not increase the norm.** -/
theorem norm_le_of_isMap {f : X →⋆ₙₐ[ℂ] Y} {x : Stab X} {y : Stab Y} (h : IsMap f x y) :
    ‖y‖ ≤ ‖x‖ := by
  refine le_of_tendsto (MuAux.tendsto_ofMat_entryMatrix y).norm (Eventually.of_forall fun N => ?_)
  have e : entryMatrix N y = CStarMatrix.mapₙₐ (n := Fin N) f (entryMatrix N x) :=
    CStarMatrix.ext fun i j => h i j
  calc ‖ofMat Y N (entryMatrix N y)‖ ≤ ‖entryMatrix N y‖ :=
        NonUnitalStarAlgHom.norm_apply_le (ofMat Y N) (entryMatrix N y)
    _ = ‖CStarMatrix.mapₙₐ (n := Fin N) f (entryMatrix N x)‖ := by rw [e]
    _ ≤ ‖entryMatrix N x‖ :=
        NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ (n := Fin N) f) (entryMatrix N x)
    _ ≤ ‖x‖ := norm_entryMatrix_le N x

theorem isClosed_exists_isMap (f : X →⋆ₙₐ[ℂ] Y) : IsClosed {x : Stab X | ∃ y, IsMap f x y} := by
  refine IsSeqClosed.isClosed ?_
  intro u x hu hux
  have hu' : ∀ n, ∃ y, IsMap f (u n) y := hu
  choose v hv using hu'
  have hcu : CauchySeq u := hux.cauchySeq
  have hcv : CauchySeq v := by
    rw [Metric.cauchySeq_iff'] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu ε hε
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_le_of_isMap (isMap_sub (hv n) (hv N))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcv
  show ∃ y, IsMap f x y
  refine ⟨y, fun i j => ?_⟩
  have h1 : Tendsto (fun n => entry i j (v n)) atTop (𝓝 (entry i j y)) :=
    ((continuous_entry i j).tendsto y).comp hy
  have h2 : Tendsto (fun n => f (entry i j (u n))) atTop (𝓝 (f (entry i j x))) :=
    (((MuAux.continuous_hom f).comp (continuous_entry i j)).tendsto x).comp hux
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hv n i j).symm)

/-- **Every `x ∈ 𝒦 ⊗ X` has an image** with the entries `f (x_{ij})`. -/
theorem exists_isMap (f : X →⋆ₙₐ[ℂ] Y) (x : Stab X) : ∃ y : Stab Y, IsMap f x y := by
  refine MuAux.induction_single ?_ ?_ ?_ x
  · exact isClosed_exists_isMap f
  · intro i j b
    exact ⟨single i j (f b), isMap_single f i j b⟩
  · rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', isMap_add hy hy'⟩

/-! ## The map `id_𝒦 ⊗ f` -/

/-- The element with the entries `f (x_{ij})`. -/
def mapFun (f : X →⋆ₙₐ[ℂ] Y) (x : Stab X) : Stab Y :=
  Classical.choose (exists_isMap f x)

theorem isMap_mapFun (f : X →⋆ₙₐ[ℂ] Y) (x : Stab X) : IsMap f x (mapFun f x) :=
  Classical.choose_spec (exists_isMap f x)

theorem mapFun_eq {f : X →⋆ₙₐ[ℂ] Y} {x : Stab X} {y : Stab Y} (h : IsMap f x y) :
    mapFun f x = y :=
  MuAux.ext_entry fun i j => (isMap_mapFun f x i j).trans (h i j).symm

theorem mapFun_zero (f : X →⋆ₙₐ[ℂ] Y) : mapFun f 0 = 0 :=
  mapFun_eq (isMap_zero f)

theorem mapFun_add (f : X →⋆ₙₐ[ℂ] Y) (x y : Stab X) :
    mapFun f (x + y) = mapFun f x + mapFun f y :=
  mapFun_eq (isMap_add (isMap_mapFun f x) (isMap_mapFun f y))

theorem mapFun_smul (f : X →⋆ₙₐ[ℂ] Y) (c : ℂ) (x : Stab X) :
    mapFun f (c • x) = c • mapFun f x :=
  mapFun_eq (isMap_smul c (isMap_mapFun f x))

theorem mapFun_star (f : X →⋆ₙₐ[ℂ] Y) (x : Stab X) : mapFun f (star x) = star (mapFun f x) :=
  mapFun_eq (isMap_star (isMap_mapFun f x))

theorem mapFun_single (f : X →⋆ₙₐ[ℂ] Y) (i j : ℕ) (b : X) :
    mapFun f (single i j b) = single i j (f b) :=
  mapFun_eq (isMap_single f i j b)

theorem dist_mapFun_le (f : X →⋆ₙₐ[ℂ] Y) (x y : Stab X) :
    dist (mapFun f x) (mapFun f y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_le_of_isMap (isMap_sub (isMap_mapFun f x) (isMap_mapFun f y))

theorem continuous_mapFun (f : X →⋆ₙₐ[ℂ] Y) : Continuous (mapFun f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (dist_mapFun_le f y x) hy⟩

/-- The product law, first on matrix units and then by continuity. -/
theorem mapFun_mul (f : X →⋆ₙₐ[ℂ] Y) (x y : Stab X) :
    mapFun f (x * y) = mapFun f x * mapFun f y := by
  refine MuAux.induction_single ?_ ?_ ?_ x
  · exact isClosed_eq ((continuous_mapFun f).comp (continuous_mul_const y))
      ((continuous_mapFun f).mul continuous_const)
  · intro i j a
    refine MuAux.induction_single ?_ ?_ ?_ y
    · exact isClosed_eq ((continuous_mapFun f).comp (continuous_const_mul (single i j a)))
        (continuous_const.mul (continuous_mapFun f))
    · intro k l b
      rw [single_mul_single, mapFun_single f i j a, mapFun_single f k l b, single_mul_single]
      by_cases h : j = k
      · rw [if_pos h, if_pos h, mapFun_single, map_mul]
      · rw [if_neg h, if_neg h, mapFun_zero]
    · intro z w hz hw
      rw [mul_add, mapFun_add, mapFun_add, mul_add, hz, hw]
  · intro z w hz hw
    rw [add_mul, mapFun_add, mapFun_add, add_mul, hz, hw]

/-- **The stabilization of a `⋆`-homomorphism**, `id_𝒦 ⊗ f : 𝒦 ⊗ X → 𝒦 ⊗ Y`. -/
def map (f : X →⋆ₙₐ[ℂ] Y) : Stab X →⋆ₙₐ[ℂ] Stab Y where
  toFun := mapFun f
  map_smul' c x := mapFun_smul f c x
  map_zero' := mapFun_zero f
  map_add' x y := mapFun_add f x y
  map_mul' x y := mapFun_mul f x y
  map_star' x := mapFun_star f x

/-- `(id_𝒦 ⊗ f) (e_{ij} ⊗ x) = e_{ij} ⊗ f x`. -/
theorem map_single (f : X →⋆ₙₐ[ℂ] Y) (i j : ℕ) (x : X) :
    map f (single i j x) = single i j (f x) :=
  mapFun_single f i j x

/-- `((id_𝒦 ⊗ f) x)_{ij} = f (x_{ij})`. -/
theorem entry_map (f : X →⋆ₙₐ[ℂ] Y) (i j : ℕ) (x : Stab X) :
    entry i j (map f x) = f (entry i j x) :=
  isMap_mapFun f x i j

theorem map_id : map (NonUnitalStarAlgHom.id ℂ X) = NonUnitalStarAlgHom.id ℂ (Stab X) :=
  MuAux.hom_ext_single fun i j b => map_single (NonUnitalStarAlgHom.id ℂ X) i j b

theorem map_comp (g : Y →⋆ₙₐ[ℂ] Z) (f : X →⋆ₙₐ[ℂ] Y) : map (g.comp f) = (map g).comp (map f) :=
  MuAux.hom_ext_single fun i j b => (map_single (g.comp f) i j b).trans
    ((map_single g i j (f b)).symm.trans (congrArg (map g) (map_single f i j b).symm))

/-! ## Homotopies -/

theorem continuous_single (i j : ℕ) :
    Continuous fun b : X => (single i j b : Stab X) :=
  continuous_induced_rng.2
    (continuous_const.clm_comp ((MuAux.continuous_hom (rep X)).clm_comp continuous_const) :
      Continuous fun b : X => inj X i ∘L rep X b ∘L proj X j)

/-- A pointwise continuous path `p` of `⋆`-homomorphisms gives a pointwise continuous path
`id_𝒦 ⊗ p`. -/
theorem continuous_map_path (p : ℝ → (X →⋆ₙₐ[ℂ] Y)) (hp : ∀ b : X, Continuous fun t : ℝ => p t b)
    (x : Stab X) : Continuous fun t : ℝ => map (p t) x := by
  refine MuAux.induction_single ?_ ?_ ?_ x
  · refine isClosed_of_closure_subset fun y hy => ?_
    show Continuous fun t : ℝ => map (p t) y
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by positivity)
    have hz' : Continuous fun t : ℝ => map (p t) z := hz
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hz' t (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have h1 : dist (map (p s) y) (map (p s) z) < ε / 3 :=
      lt_of_le_of_lt (dist_mapFun_le (p s) y z) hyz
    have h2 : dist (map (p s) z) (map (p t) z) < ε / 3 := h s hs
    have h3 : dist (map (p t) z) (map (p t) y) < ε / 3 := by
      rw [dist_comm]
      exact lt_of_le_of_lt (dist_mapFun_le (p t) y z) hyz
    have h4 := dist_triangle4 (map (p s) y) (map (p s) z) (map (p t) z) (map (p t) y)
    linarith
  · intro i j b
    have e : (fun t : ℝ => map (p t) (single i j b)) = fun t : ℝ => single i j (p t b) :=
      funext fun t => map_single (p t) i j b
    rw [e]
    exact (continuous_single i j).comp (hp b)
  · intro y z hy hz
    have e : (fun t : ℝ => map (p t) (y + z)) = fun t : ℝ => map (p t) y + map (p t) z :=
      funext fun t => mapFun_add (p t) y z
    rw [e]
    exact hy.add hz

/-- **`𝒦 ⊗ -` preserves homotopy**: `f ≃ g` gives `id_𝒦 ⊗ f ≃ id_𝒦 ⊗ g`. -/
theorem map_nhomotopic {f g : X →⋆ₙₐ[ℂ] Y} (h : NHomotopic f g) : NHomotopic (map f) (map g) := by
  obtain ⟨p, hp, h0, h1⟩ := h
  refine ⟨fun t => map (p t), continuous_map_path p hp, ?_, ?_⟩
  · show map (p 0) = map f
    rw [h0]
  · show map (p 1) = map g
    rw [h1]

end Stab

#audit_axioms GroupApproximation.Full.TWWKK.Stab.map_single
#audit_axioms GroupApproximation.Full.TWWKK.Stab.map_comp
#audit_axioms GroupApproximation.Full.TWWKK.Stab.map_nhomotopic

end

end GroupApproximation.Full.TWWKK

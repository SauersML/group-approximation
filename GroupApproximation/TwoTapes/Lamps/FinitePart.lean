import GroupApproximation.TwoTapes.Lamps.Main
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# A finitely presented example

"In every good enough model `c` stays away from `-1`" is a statement about finitely many products of `G`.  So it
also holds for the group with one generator for each of these finitely many elements and with the relations that
their multiplication table gives, together with the relations that `c` commutes with all generators.  This group
maps to `G`, so `c ≠ 1` in it.

* `Table`: this group;
* `AwayFromMinusOne.exists_finitely_presented`: the statement above;
* `exists_finitely_presented_not_hyperlinear`: a finitely presented group that is not sofic, not hyperlinear and
  not MF.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix Filter

noncomputable section

variable {G : Type} [Group G]

/-- The products of elements of `F` that lie in `F`, and the relations that `c` commutes with the generators. -/
def tableRels (F : Finset G) (c : F) : Set (FreeGroup F) :=
  (fun q : F × F × F => FreeGroup.of q.1 * FreeGroup.of q.2.1 * (FreeGroup.of q.2.2)⁻¹) ''
      {q | (q.1 : G) * (q.2.1 : G) = (q.2.2 : G)}
    ∪ Set.range fun x : F => FreeGroup.of c * FreeGroup.of x * (FreeGroup.of x * FreeGroup.of c)⁻¹

/-- The group with these relations. -/
abbrev Table (F : Finset G) (c : F) : Type := PresentedGroup (tableRels F c)

variable {F : Finset G} {c : F}

/-- The generator of an element of `F`. -/
def gen (F : Finset G) (c x : F) : Table F c := PresentedGroup.of x

theorem gen_mul {x y z : F} (h : (x : G) * (y : G) = (z : G)) : gen F c x * gen F c y = gen F c z :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := FreeGroup.of x * FreeGroup.of y) (Or.inl ⟨(x, y, z), h, rfl⟩)

theorem gen_comm (x : F) : gen F c c * gen F c x = gen F c x * gen F c c :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := FreeGroup.of c * FreeGroup.of x) (Or.inr ⟨x, rfl⟩)

/-- `c` is central in the new group. -/
theorem gen_center (g : Table F c) : gen F c c * g = g * gen F c c := by
  have h : g ∈ Subgroup.centralizer {gen F c c} :=
    PresentedGroup.generated_by _ _ (fun x => Subgroup.mem_centralizer_singleton_iff.2 (gen_comm x).symm) g
  exact (Subgroup.mem_centralizer_singleton_iff.1 h).symm

/-- The map to the old group. -/
def toOld (F : Finset G) (c : F) (hc : ∀ g : G, (c : G) * g = g * c) : Table F c →* G :=
  PresentedGroup.toGroup (f := fun x : F => (x : G)) (by
    rintro _ (⟨⟨x, y, z⟩, h, rfl⟩ | ⟨x, rfl⟩)
    · have h1 : (x : G) * (y : G) = (z : G) := h
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h1, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hc x, mul_inv_cancel])

theorem toOld_gen (hc : ∀ g : G, (c : G) * g = g * c) (x : F) : toOld F c hc (gen F c x) = x :=
  PresentedGroup.toGroup.of _

instance : Finite (tableRels F c) :=
  (((Set.toFinite _).image _).union (Set.finite_range _)).to_subtype

theorem finitelyPresented : Group.IsFinitelyPresented (Table F c) := inferInstance

/-- **Finitely many relations suffice.** -/
theorem AwayFromMinusOne.exists_finitely_presented {c : G} (A : AwayFromMinusOne c) (hc : c ≠ 1) :
    ∃ (T : Type) (_ : Group T) (c' : T), Group.IsFinitelyPresented T ∧ AwayFromMinusOne c' ∧ c' ≠ 1 := by
  classical
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F₀, δ, hδ, h⟩ := eventually_late.1 hev
  obtain ⟨F, hF⟩ : ∃ F, F = insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := ⟨_, rfl⟩
  have h1F : (1 : G) ∈ F := by rw [hF]; exact Finset.mem_insert_self _ _
  have hcF : c ∈ F := by rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hF₀ : ∀ g ∈ F₀, g ∈ F := fun g hg => by
    rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  have hFF : ∀ g ∈ F₀, ∀ k ∈ F₀, g * k ∈ F := fun g hg k hk => by
    rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hk)))
  obtain ⟨x, hx⟩ : ∃ x : F → Table F ⟨c, hcF⟩, x = gen F ⟨c, hcF⟩ := ⟨_, rfl⟩
  have hmul : ∀ {a b d : F}, (a : G) * (b : G) = (d : G) → x a * x b = x d := fun e => by rw [hx]; exact gen_mul e
  refine ⟨Table F ⟨c, hcF⟩, inferInstance, x ⟨c, hcF⟩, finitelyPresented, ⟨?_, ?_, ε, hε, ?_⟩, ?_⟩
  · have h1 : x ⟨1, h1F⟩ = 1 := mul_eq_left.1 (hmul (a := ⟨1, h1F⟩) (b := ⟨1, h1F⟩) (d := ⟨1, h1F⟩) (mul_one 1))
    rw [← h1]
    exact hmul A.sq
  · intro g
    rw [hx]; exact gen_center g
  · refine eventually_late.2 ⟨Finset.univ.image x, δ, hδ, fun M hM hd => ?_⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : G → UMat M.1, φ = fun g => if hg : g ∈ F then M.2 (x ⟨g, hg⟩) else 1 := ⟨_, rfl⟩
    have hφF : ∀ {g : G} (hg : g ∈ F), φ g = M.2 (x ⟨g, hg⟩) := fun hg => by rw [hφ]; exact dif_pos hg
    have h1 : AlmostHom F₀ δ φ := fun g hg k hk => by
      rw [hφF (hF₀ g hg), hφF (hF₀ k hk), hφF (hFF g hg k hk),
        ← hmul (a := ⟨g, hF₀ g hg⟩) (b := ⟨k, hF₀ k hk⟩) (d := ⟨g * k, hFF g hg k hk⟩) rfl]
      exact hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h2 := h ⟨M.1, φ⟩ h1 hd
    have h3 : (⟨M.1, φ⟩ : Model G).2 c = M.2 (x ⟨c, hcF⟩) := hφF hcF
    rwa [h3] at h2
  · intro e
    have h1 := congrArg (toOld F ⟨c, hcF⟩ A.comm) e
    rw [hx, toOld_gen, map_one] at h1
    exact hc h1

/-- **Theorem.**  There is a finitely presented group that is not sofic, not hyperlinear and not MF. -/
theorem exists_finitely_presented_not_hyperlinear : ∃ (T : Type) (_ : Group T), Group.IsFinitelyPresented T ∧
    ¬ IsSofic T ∧ ¬ IsHyperlinear T ∧ ¬ IsOperatorMF T := by
  obtain ⟨P, G, _, _, D, _, hc⟩ := exists_lampData
  obtain ⟨T, _, c', hT, A, hc'⟩ := D.away.exists_finitely_presented hc
  exact ⟨T, inferInstance, hT, A.not_isSofic hc', A.not_isHyperlinear hc', A.not_isOperatorMF hc'⟩

end

end GroupApproximation.TwoTapes.Lamps

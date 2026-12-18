import GroupApproximation.Manuscript.SimpleKazhdanSofic.Full.A2ThomT.Ext

set_option autoImplicit false

/-!
# Property (T) from the kernel and the image of a homomorphism

If the kernel and the image of a homomorphism have Kazhdan's property (T), then so has the group
(`hasKazhdanPropertyT_of_ker_of_range`). This is the extension lemma for the pair of the group and
the kernel, because a subgroup with property (T) has relative property (T) in every larger group. If
the kernel is finite, then only the image matters (`hasKazhdanPropertyT_of_finite_ker`).
-/

namespace GroupApproximation

open Full.A2ThomT

universe u u' v

/-- A subgroup with property (T) has relative property (T) in every group that contains it. -/
theorem hasRelativePropertyT_of_subgroup {G : Type u} [Group G] (H : Subgroup G)
    (hH : HasKazhdanPropertyT.{u, v} H) : HasRelativePropertyT.{u, v} G H := by
  classical
  obtain ⟨S, ε, hε, hS⟩ := hH
  refine ⟨S.image H.subtype, ε, hε, ?_⟩
  intro E _ _ _ ρ x hx hnear
  obtain ⟨y, hy0, hy⟩ := hS E (ρ.comp H.subtype) x hx fun q hq =>
    hnear (H.subtype q) (Finset.mem_image_of_mem H.subtype hq)
  exact ⟨y, hy0, fun k hk => hy ⟨k, hk⟩⟩

/-- A finite subgroup has relative property (T) in every group that contains it. -/
theorem hasRelativePropertyT_of_finite {G : Type u} [Group G] (H : Subgroup G) [Finite H] :
    HasRelativePropertyT.{u, v} G H := by
  classical
  haveI := Fintype.ofFinite H
  refine ⟨Finset.univ.image H.subtype, 1 / 2,
    isRelativeKazhdanPair_of_displacement H _ (by norm_num) ?_⟩
  intro E _ _ _ ρ x _ hnear k hk
  exact (hnear k (Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)).le

variable {G : Type u} {H : Type u'} [Group G] [Group H]

/-- **Property (T) from the kernel and the image** of a homomorphism. -/
theorem hasKazhdanPropertyT_of_ker_of_range (f : G →* H) (hK : HasKazhdanPropertyT.{u, v} f.ker)
    (hR : HasKazhdanPropertyT.{u', v} f.range) : HasKazhdanPropertyT.{u, v} G := by
  refine hasKazhdanPropertyT_of_relative_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    ?_ hR
  rw [MonoidHom.ker_rangeRestrict]
  exact hasRelativePropertyT_of_subgroup f.ker hK

/-- **A finite kernel does not matter for property (T).** -/
theorem hasKazhdanPropertyT_of_finite_ker (f : G →* H) [Finite f.ker]
    (hR : HasKazhdanPropertyT.{u', v} f.range) : HasKazhdanPropertyT.{u, v} G := by
  refine hasKazhdanPropertyT_of_relative_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    ?_ hR
  rw [MonoidHom.ker_rangeRestrict]
  exact hasRelativePropertyT_of_finite f.ker

end GroupApproximation

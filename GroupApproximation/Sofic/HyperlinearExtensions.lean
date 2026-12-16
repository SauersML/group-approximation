import GroupApproximation.Sofic.CoamenablePermanence
import GroupApproximation.Sofic.MarkedCompressionGroup
import GroupApproximation.Sofic.SoficTelescope
import GroupApproximation.Sofic.VerticalAscendingHNN
import Mathlib.Data.Finset.Order

/-!
# Extensions, finite index, directed unions and ascending HNN extensions

Closure properties of the class of hyperlinear groups, for groups of any cardinality:

* a hyperlinear normal subgroup with amenable quotient (`isHyperlinear_of_isAmenable_quotient`),
  a surjection onto an amenable group with hyperlinear kernel, and a semidirect product of a
  hyperlinear group by an amenable group;
* overgroups of finite index (`isHyperlinear_iff_of_finiteIndex`), and the same for soficity;
* directed unions (`isHyperlinear_of_directed`);
* ascending HNN extensions: `isHyperlinear_vertical_iff` for the model telescope `⋊ ℤ`, and
  `isHyperlinear_ascendingHNN_iff`, `isSofic_ascendingHNN_iff` for Mathlib's `HNNExtension`.

The first two are the two standard cases of a co-amenable subgroup.  The corresponding theorems for
sofic groups are `SoficByAmenablePermanence.isSofic_of_isSofic_of_isAmenable_quotient`,
`SoficByAmenablePermanence.isSofic_semidirectProduct`, `isSofic_iff_of_finiteIndex`,
`isSofic_of_every_finset_mem_sofic_subgroup` and `isSofic_ascendingHNN_iff`.
-/

namespace GroupApproximation

open SoficByAmenablePermanence

/-- Hyperlinearity is invariant under isomorphism. -/
theorem isHyperlinear_mulEquiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsHyperlinear G ↔ IsHyperlinear H :=
  ⟨fun hG ↦ isHyperlinear_of_injective e.symm.toMonoidHom e.symm.injective hG,
    fun hH ↦ isHyperlinear_of_injective e.toMonoidHom e.injective hH⟩

/-! ## Amenable quotients -/

/-- **Hyperlinear by amenable is hyperlinear.**  If `N` is a hyperlinear normal subgroup of `G`
and `G ⧸ N` is amenable, then `G` is hyperlinear. -/
theorem isHyperlinear_of_isAmenable_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsHyperlinear N) (hQ : Amenability.IsAmenable (G ⧸ N)) : IsHyperlinear G :=
  isHyperlinear_of_isCoamenable hN (isCoamenable_of_isAmenable_quotient N hQ)

/-- A group that maps onto an amenable group with hyperlinear kernel is hyperlinear. -/
theorem isHyperlinear_of_isHyperlinear_ker_of_isAmenable {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (hker : IsHyperlinear f.ker)
    (hQ : Amenability.IsAmenable Q) : IsHyperlinear G :=
  isHyperlinear_of_isAmenable_quotient f.ker hker
    (isAmenable_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf) hQ)

/-- A semidirect product of a hyperlinear group by an amenable group is hyperlinear. -/
theorem isHyperlinear_semidirectProduct {K L : Type*} [Group K] [Group L]
    (φ : L →* MulAut K) (hK : IsHyperlinear K) (hL : Amenability.IsAmenable L) :
    IsHyperlinear (K ⋊[φ] L) := by
  have e : K ≃* (SemidirectProduct.rightHom (φ := φ)).ker :=
    (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ))).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  exact isHyperlinear_of_isHyperlinear_ker_of_isAmenable SemidirectProduct.rightHom
    SemidirectProduct.rightHom_surjective ((isHyperlinear_mulEquiv_iff e).mp hK) hL

/-! ## Finite index -/

/-- A group is hyperlinear if and only if a given subgroup of finite index is. -/
theorem isHyperlinear_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsHyperlinear G ↔ IsHyperlinear H :=
  ⟨fun hG ↦ isHyperlinear_of_injective H.subtype Subtype.val_injective hG,
    fun hH ↦ isHyperlinear_of_isCoamenable hH (isCoamenable_of_finiteIndex H)⟩

/-- A group is sofic if and only if a given subgroup of finite index is. -/
theorem isSofic_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsSofic G ↔ IsSofic H :=
  ⟨fun hG ↦ isSofic_of_injective H.subtype Subtype.val_injective hG,
    fun hH ↦ isSofic_of_isCoamenable hH (isCoamenable_of_finiteIndex H)⟩

/-! ## Directed unions -/

/-- If every finite subset of `G` lies in a hyperlinear subgroup, then `G` is hyperlinear. -/
theorem isHyperlinear_of_every_finset_mem_hyperlinear_subgroup {G : Type*} [Group G]
    (hlocal : ∀ F : Finset G, ∃ K : Subgroup G, IsHyperlinear K ∧ ∀ g ∈ F, g ∈ K) :
    IsHyperlinear G := by
  refine isHyperlinear_of_local fun F ↦ ?_
  obtain ⟨K, hK, hFK⟩ := hlocal F
  exact ⟨K, inferInstance, K.subtype, Subtype.val_injective, hK, fun g hg ↦ ⟨⟨g, hFK g hg⟩, rfl⟩⟩

/-- **Directed unions.**  A group that is the union of a directed family of hyperlinear
subgroups is hyperlinear. -/
theorem isHyperlinear_of_directed {G ι : Type*} [Group G] [Nonempty ι] (K : ι → Subgroup G)
    (hdir : Directed (· ≤ ·) K) (hK : ∀ i, IsHyperlinear (K i)) (hcover : ∀ g, ∃ i, g ∈ K i) :
    IsHyperlinear G := by
  classical
  choose idx hidx using hcover
  refine isHyperlinear_of_every_finset_mem_hyperlinear_subgroup fun F ↦ ?_
  obtain ⟨i, hi⟩ := hdir.finset_le (F.image idx)
  exact ⟨K i, hK i, fun g hg ↦ hi (idx g) (Finset.mem_image_of_mem idx hg) (hidx g)⟩

/-! ## Ascending HNN extensions -/

section AscendingHNN

open MappingTelescope MarkedCompression VerticalAscendingHNN

variable {Γ : Type*} [Group Γ] (α : Γ →* Γ) (hα : Function.Injective α)

/-- The mapping telescope of an injective endomorphism of a hyperlinear group is hyperlinear. -/
theorem isHyperlinear_telescope (hΓ : IsHyperlinear Γ) : IsHyperlinear (Telescope α hα) := by
  classical
  refine isHyperlinear_of_every_finset_mem_hyperlinear_subgroup fun F ↦ ?_
  choose lvl elt hrepr using exists_level_repr α hα
  refine ⟨(level α hα (F.sup lvl)).range, ?_, fun g hg ↦ ?_⟩
  · exact (isHyperlinear_mulEquiv_iff
      (MonoidHom.ofInjective (level_injective α hα (F.sup lvl)))).mp hΓ
  · have h := level_mem_range_of_le α hα (Finset.le_sup (f := lvl) hg) (elt g)
    rwa [hrepr g] at h

/-- The telescope model `Telescope ⋊ ℤ` of an ascending HNN extension of `Γ` is hyperlinear if and
only if `Γ` is. -/
theorem isHyperlinear_vertical_iff : IsHyperlinear (Vertical α hα) ↔ IsHyperlinear Γ :=
  ⟨fun h ↦ isHyperlinear_of_injective (iotaVertical α hα) (iotaVertical_injective α hα) h,
    fun hΓ ↦ isHyperlinear_semidirectProduct (shiftHom α hα) (isHyperlinear_telescope α hα hΓ)
      isAmenable_int⟩

/-- **Ascending HNN extensions.**  The HNN extension `⟨Γ, t ∣ t γ t⁻¹ = α γ⟩` along an injective
endomorphism `α` is hyperlinear if and only if `Γ` is. -/
theorem isHyperlinear_ascendingHNN_iff :
    IsHyperlinear (HNNExtension Γ ⊤ α.range (ascendingIso α hα)) ↔ IsHyperlinear Γ :=
  (isHyperlinear_mulEquiv_iff (verticalEquivHNN α hα)).symm.trans (isHyperlinear_vertical_iff α hα)

/-- The HNN extension `⟨Γ, t ∣ t γ t⁻¹ = α γ⟩` along an injective endomorphism `α` is sofic if and
only if `Γ` is. -/
theorem isSofic_ascendingHNN_iff :
    IsSofic (HNNExtension Γ ⊤ α.range (ascendingIso α hα)) ↔ IsSofic Γ :=
  (isSofic_mulEquiv_iff (verticalEquivHNN α hα)).symm.trans
    ⟨fun h ↦ isSofic_of_injective (iotaVertical α hα) (iotaVertical_injective α hα) h,
      fun hΓ ↦ isSofic_semidirectProduct (shiftHom α hα) (isSofic_telescope α hα hΓ)
        isAmenable_int⟩

end AscendingHNN

end GroupApproximation

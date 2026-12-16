import GroupApproximation.Sofic.FreeGroupResiduallyFinite
import GroupApproximation.Sofic.HyperlinearReduction
import GroupApproximation.Sofic.NormalRadicals
import GroupApproximation.TwoTapes.Lamps.FinitePart

/-!
# There is no sofic radical and no hyperlinear radical

V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968, Open question 11.1
(Pierre de la Harpe): "Can one define the sofic radical or the hyperlinear radical of a group?"  The
model is the amenable radical, "a unique maximal (closed) amenable normal subgroup".  The survey
continues: "This requires proving the following permanence property: if `N₁, N₂ ⊲ G` are two normal
sofic (respectively hyperlinear) subgroups of `G`, then the group `N₁N₂` is sofic (resp.,
hyperlinear)."

Both answers are no.  In fact each radical exists for all groups if and only if all groups have the
property, and the same is true for the permanence property (`forall_isSofic_sup_iff`,
`forall_isHyperlinear_sup_iff`, `forall_exists_soficRadical_iff`,
`forall_exists_hyperlinearRadical_iff`), even for free `N₁` and `N₂`
(`forall_isSofic_sup_free_iff`, `forall_isHyperlinear_sup_free_iff`).  The reason is that every
group embeds in a product of two normal free subgroups (Hall and Hartley, 1965 or before), and free
groups are sofic and hyperlinear.  So any group that is not hyperlinear gives a counterexample.  We
take the finitely presented group of `TwoTapes.Lamps.exists_finitely_presented_not_hyperlinear`.

* `exists_product_of_normal_free_not_hyperlinear`: a finitely presented group that is the product of
  two normal free subgroups and is neither sofic nor hyperlinear.
* `exists_no_sofic_radical_no_hyperlinear_radical`: this group has no largest normal sofic subgroup
  and no largest normal hyperlinear subgroup, and at least two maximal ones of each kind.
-/

namespace GroupApproximation

namespace SoficRadicalQuestion

open NormalRadicals

theorem freeHereditary_isSofic : FreeHereditary fun (G : Type) [Group G] => IsSofic G where
  of_injective f hf h := isSofic_of_injective f hf h
  free X := isSofic_freeGroup X

theorem freeHereditary_isHyperlinear :
    FreeHereditary fun (G : Type) [Group G] => IsHyperlinear G where
  of_injective f hf h := isHyperlinear_of_injective f hf h
  free X := isHyperlinear_of_isSofic (isSofic_freeGroup X)

theorem isLocalProperty_isSofic : IsLocalProperty fun (G : Type) [Group G] => IsSofic G :=
  fun _ _ h => isSofic_of_local h

theorem isLocalProperty_isHyperlinear :
    IsLocalProperty fun (G : Type) [Group G] => IsHyperlinear G :=
  fun _ _ h => isHyperlinear_of_local h

/-- If products of two normal free subgroups were always sofic, every group would be sofic, and
conversely. -/
theorem forall_isSofic_sup_free_iff :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsFreeGroup ↥N₁ → IsFreeGroup ↥N₂ → N₁ ⊔ N₂ = ⊤ → IsSofic G) ↔
        ∀ (G : Type) [Group G], IsSofic G :=
  freeHereditary_isSofic.forall_sup_free_iff

/-- If products of two normal free subgroups were always hyperlinear, every group would be
hyperlinear, and conversely. -/
theorem forall_isHyperlinear_sup_free_iff :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsFreeGroup ↥N₁ → IsFreeGroup ↥N₂ → N₁ ⊔ N₂ = ⊤ → IsHyperlinear G) ↔
        ∀ (G : Type) [Group G], IsHyperlinear G :=
  freeHereditary_isHyperlinear.forall_sup_free_iff

/-- Products of two normal sofic subgroups are always sofic if and only if all groups are sofic. -/
theorem forall_isSofic_sup_iff :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsSofic ↥N₁ → IsSofic ↥N₂ → IsSofic ↥(N₁ ⊔ N₂)) ↔ ∀ (G : Type) [Group G], IsSofic G :=
  freeHereditary_isSofic.forall_sup_iff

/-- Products of two normal hyperlinear subgroups are always hyperlinear if and only if all groups
are hyperlinear. -/
theorem forall_isHyperlinear_sup_iff :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsHyperlinear ↥N₁ → IsHyperlinear ↥N₂ → IsHyperlinear ↥(N₁ ⊔ N₂)) ↔
        ∀ (G : Type) [Group G], IsHyperlinear G :=
  freeHereditary_isHyperlinear.forall_sup_iff

/-- All groups have a sofic radical if and only if all groups are sofic. -/
theorem forall_exists_soficRadical_iff :
    (∀ (G : Type) [Group G], ∃ R : Subgroup G,
      IsGreatest {N : Subgroup G | N.Normal ∧ IsSofic ↥N} R) ↔
        ∀ (G : Type) [Group G], IsSofic G :=
  freeHereditary_isSofic.forall_exists_isGreatest_iff

/-- All groups have a hyperlinear radical if and only if all groups are hyperlinear. -/
theorem forall_exists_hyperlinearRadical_iff :
    (∀ (G : Type) [Group G], ∃ R : Subgroup G,
      IsGreatest {N : Subgroup G | N.Normal ∧ IsHyperlinear ↥N} R) ↔
        ∀ (G : Type) [Group G], IsHyperlinear G :=
  freeHereditary_isHyperlinear.forall_exists_isGreatest_iff

/-- **The permanence property fails.**  There is a finitely presented group that is the product of
two normal free subgroups and is neither sofic nor hyperlinear. -/
theorem exists_product_of_normal_free_not_hyperlinear :
    ∃ (P : Type) (_ : Group P) (N₁ N₂ : Subgroup P), Group.IsFinitelyPresented P ∧
      N₁.Normal ∧ N₂.Normal ∧ IsFreeGroup ↥N₁ ∧ IsFreeGroup ↥N₂ ∧
      (∀ p : P, ∃ a ∈ N₁, ∃ b ∈ N₂, a * b = p) ∧ ¬ IsSofic P ∧ ¬ IsHyperlinear P := by
  obtain ⟨T, _, _, hsofic, hhyp, _⟩ := TwoTapes.Lamps.exists_finitely_presented_not_hyperlinear
  obtain ⟨P, _, N₁, N₂, i, hP, h₁, h₂, hf₁, hf₂, hsup, hi⟩ :=
    NormalFreeFactors.exists_embedding_of_isFinitelyPresented T
  refine ⟨P, inferInstance, N₁, N₂, hP, h₁, h₂, hf₁, hf₂, fun p => ?_,
    fun h => hsofic (isSofic_of_injective i hi h),
    fun h => hhyp (isHyperlinear_of_injective i hi h)⟩
  refine Subgroup.mem_sup_of_normal_right.mp ?_
  rw [hsup]
  exact Subgroup.mem_top p

/-- **There is no sofic radical and no hyperlinear radical.**  A finitely presented group need not
have a largest normal sofic subgroup or a largest normal hyperlinear subgroup.  This one has at
least two maximal ones of each kind. -/
theorem exists_no_sofic_radical_no_hyperlinear_radical :
    ∃ (P : Type) (_ : Group P), Group.IsFinitelyPresented P ∧
      (¬ ∃ R : Subgroup P, IsGreatest {N : Subgroup P | N.Normal ∧ IsSofic ↥N} R) ∧
      (¬ ∃ R : Subgroup P, IsGreatest {N : Subgroup P | N.Normal ∧ IsHyperlinear ↥N} R) ∧
      (∃ M₁ M₂ : Subgroup P, M₁ ≠ M₂ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₁ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₂) ∧
      ∃ M₁ M₂ : Subgroup P, M₁ ≠ M₂ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsHyperlinear ↥N) M₁ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsHyperlinear ↥N) M₂ := by
  obtain ⟨T, _, _, hsofic, hhyp, _⟩ := TwoTapes.Lamps.exists_finitely_presented_not_hyperlinear
  obtain ⟨P, _, N₁, N₂, i, hP, h₁, h₂, _, _, hsup, hi⟩ :=
    NormalFreeFactors.exists_embedding_of_isFinitelyPresented T
  have hPs : ¬ IsSofic P := fun h => hsofic (isSofic_of_injective i hi h)
  have hPh : ¬ IsHyperlinear P := fun h => hhyp (isHyperlinear_of_injective i hi h)
  have hs₁ : IsSofic ↥N₁ := freeHereditary_isSofic.of_isFreeGroup ↥N₁
  have hs₂ : IsSofic ↥N₂ := freeHereditary_isSofic.of_isFreeGroup ↥N₂
  have hh₁ : IsHyperlinear ↥N₁ := isHyperlinear_of_isSofic hs₁
  have hh₂ : IsHyperlinear ↥N₂ := isHyperlinear_of_isSofic hs₂
  exact ⟨P, inferInstance, hP,
    freeHereditary_isSofic.not_exists_isGreatest h₁ h₂ hs₁ hs₂ hsup hPs,
    freeHereditary_isHyperlinear.not_exists_isGreatest h₁ h₂ hh₁ hh₂ hsup hPh,
    freeHereditary_isSofic.exists_two_maximal isLocalProperty_isSofic h₁ h₂ hs₁ hs₂ hsup hPs,
    freeHereditary_isHyperlinear.exists_two_maximal isLocalProperty_isHyperlinear h₁ h₂ hh₁ hh₂
      hsup hPh⟩

end SoficRadicalQuestion

end GroupApproximation

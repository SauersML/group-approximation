import GroupApproximation.Algebra.NormalFreeFactors
import Mathlib.Order.Zorn

/-!
# When is there a largest normal subgroup with a given property?

Let `C` be a property of groups that passes to subgroups and holds for all free groups.  Since every
group embeds in a product of two normal free subgroups (a theorem of Hall and Hartley, see
`NormalFreeFactors.exists_embedding`), the following are equivalent:

* a product of two normal free subgroups always has `C`;
* a product of two normal subgroups with `C` always has `C`;
* every group has a largest normal subgroup with `C`;
* every group has `C`.

See `FreeHereditary.forall_sup_free_iff`, `FreeHereditary.forall_sup_iff` and
`FreeHereditary.forall_exists_isGreatest_iff`.  If moreover `C` can be checked on finite subsets,
then every normal subgroup with `C` lies in a maximal one, so a product of two such subgroups
without `C` has at least two maximal ones (`FreeHereditary.exists_two_maximal`).
-/

namespace GroupApproximation

namespace NormalRadicals

/-- A property of groups that passes to subgroups and holds for all free groups. -/
structure FreeHereditary (C : ∀ (G : Type) [Group G], Prop) : Prop where
  of_injective : ∀ {G H : Type} [Group G] [Group H] (f : H →* G), Function.Injective f → C G → C H
  free : ∀ X : Type, C (FreeGroup X)

/-- A property of groups that can be checked on finite subsets. -/
def IsLocalProperty (C : ∀ (G : Type) [Group G], Prop) : Prop :=
  ∀ (G : Type) [Group G], (∀ F : Finset G, ∃ (H : Type) (_ : Group H) (f : H →* G),
    Function.Injective f ∧ C H ∧ ∀ g ∈ F, g ∈ Set.range f) → C G

variable {C : ∀ (G : Type) [Group G], Prop}

namespace FreeHereditary

theorem of_isFreeGroup (hC : FreeHereditary C) (G : Type) [Group G] [IsFreeGroup G] : C G :=
  hC.of_injective (IsFreeGroup.toFreeGroup G).toMonoidHom (IsFreeGroup.toFreeGroup G).injective
    (hC.free _)

theorem of_top (hC : FreeHereditary C) {G : Type} [Group G] (h : C ↥(⊤ : Subgroup G)) : C G :=
  hC.of_injective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    (Subgroup.topEquiv (G := G)).symm.injective h

/-- **Products of two normal free subgroups.**  All groups that are the product of two normal free
subgroups have `C` if and only if every group has `C`. -/
theorem forall_sup_free_iff (hC : FreeHereditary C) :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsFreeGroup ↥N₁ → IsFreeGroup ↥N₂ → N₁ ⊔ N₂ = ⊤ → C G) ↔ ∀ (G : Type) [Group G], C G := by
  constructor
  · intro h G _
    obtain ⟨P, _, N₁, N₂, i, h₁, h₂, hf₁, hf₂, hsup, hi⟩ := NormalFreeFactors.exists_embedding G
    exact hC.of_injective i hi (h P N₁ N₂ h₁ h₂ hf₁ hf₂ hsup)
  · intro h G _ _ _ _ _ _ _ _
    exact h G

/-- **Normal products.**  Products of two normal subgroups with `C` always have `C` if and only if
every group has `C`. -/
theorem forall_sup_iff (hC : FreeHereditary C) :
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      C ↥N₁ → C ↥N₂ → C ↥(N₁ ⊔ N₂)) ↔ ∀ (G : Type) [Group G], C G := by
  constructor
  · intro h G _
    obtain ⟨P, _, N₁, N₂, i, h₁, h₂, _, _, hsup, hi⟩ := NormalFreeFactors.exists_embedding G
    have hP := h P N₁ N₂ h₁ h₂ (hC.of_isFreeGroup ↥N₁) (hC.of_isFreeGroup ↥N₂)
    rw [hsup] at hP
    exact hC.of_injective i hi (hC.of_top hP)
  · intro h G _ N₁ N₂ _ _ _ _
    exact h ↥(N₁ ⊔ N₂)

/-- **Radicals.**  Every group has a largest normal subgroup with `C` if and only if every group has
`C`. -/
theorem forall_exists_isGreatest_iff (hC : FreeHereditary C) :
    (∀ (G : Type) [Group G], ∃ R : Subgroup G,
      IsGreatest {N : Subgroup G | N.Normal ∧ C ↥N} R) ↔ ∀ (G : Type) [Group G], C G := by
  constructor
  · intro h G _
    obtain ⟨P, _, N₁, N₂, i, h₁, h₂, _, _, hsup, hi⟩ := NormalFreeFactors.exists_embedding G
    obtain ⟨R, hR, hub⟩ := h P
    have htop : R = ⊤ := top_le_iff.mp (hsup.symm.le.trans
      (sup_le (hub ⟨h₁, hC.of_isFreeGroup ↥N₁⟩) (hub ⟨h₂, hC.of_isFreeGroup ↥N₂⟩)))
    have hRC := hR.2
    rw [htop] at hRC
    exact hC.of_injective i hi (hC.of_top hRC)
  · intro h G _
    exact ⟨⊤, ⟨inferInstance, h _⟩, fun _ _ => le_top⟩

end FreeHereditary

section Maximal

variable {P : Type} [Group P]

/-- The union of a nonempty chain of subgroups with a local property has the property. -/
theorem IsLocalProperty.sSup_of_isChain (hloc : IsLocalProperty C) {c : Set (Subgroup P)}
    (hne : c.Nonempty) (hc : IsChain (· ≤ ·) c) (hs : ∀ N ∈ c, C ↥N) : C ↥(sSup c) := by
  classical
  have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
  have hcover : ∀ F : Finset ↥(sSup c), ∃ N ∈ c, ∀ g ∈ F, (g : P) ∈ N := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
        obtain ⟨N, hN⟩ := hne
        exact ⟨N, hN, by simp⟩
    | insert g F _ ih =>
        obtain ⟨N, hN, hF⟩ := ih
        obtain ⟨L, hL, hg⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp g.2
        obtain ⟨U, hU, hNU, hLU⟩ := hdir N hN L hL
        refine ⟨U, hU, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with hxg | hxF
        · rw [hxg]
          exact hLU hg
        · exact hNU (hF x hxF)
  refine hloc _ fun F => ?_
  obtain ⟨N, hN, hF⟩ := hcover F
  exact ⟨↥N, inferInstance, Subgroup.inclusion (le_sSup hN), Subgroup.inclusion_injective _,
    hs N hN, fun g hg => ⟨⟨(g : P), hF g hg⟩, rfl⟩⟩

/-- Every normal subgroup with a local property lies in a maximal one. -/
theorem IsLocalProperty.exists_maximal (hloc : IsLocalProperty C) {N : Subgroup P}
    (hN : N.Normal) (hs : C ↥N) :
    ∃ M : Subgroup P, N ≤ M ∧ Maximal (fun L : Subgroup P => L.Normal ∧ C ↥L) M := by
  refine zorn_le_nonempty₀ {L : Subgroup P | L.Normal ∧ C ↥L} ?_ N ⟨hN, hs⟩
  intro c hcs hc y hy
  have hne : c.Nonempty := ⟨y, hy⟩
  refine ⟨sSup c, ⟨⟨fun x hx g => ?_⟩, hloc.sSup_of_isChain hne hc fun L hL => (hcs hL).2⟩,
    fun _ hz => le_sSup hz⟩
  obtain ⟨L, hL, hxL⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hx
  exact (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mpr
    ⟨L, hL, (hcs hL).1.conj_mem x hxL g⟩

/-- Suppose that two normal subgroups with `C` generate a group without `C`.  Then this group has no
largest normal subgroup with `C`. -/
theorem FreeHereditary.not_exists_isGreatest (hC : FreeHereditary C) {N₁ N₂ : Subgroup P}
    (h₁ : N₁.Normal) (h₂ : N₂.Normal) (hs₁ : C ↥N₁) (hs₂ : C ↥N₂) (hsup : N₁ ⊔ N₂ = ⊤)
    (hP : ¬ C P) : ¬ ∃ R : Subgroup P, IsGreatest {N : Subgroup P | N.Normal ∧ C ↥N} R := by
  rintro ⟨R, hR, hub⟩
  have htop : R = ⊤ :=
    top_le_iff.mp (hsup.symm.le.trans (sup_le (hub ⟨h₁, hs₁⟩) (hub ⟨h₂, hs₂⟩)))
  have hRC := hR.2
  rw [htop] at hRC
  exact hP (hC.of_top hRC)

/-- If moreover `C` is a local property, then the group has two different maximal normal subgroups
with `C`. -/
theorem FreeHereditary.exists_two_maximal (hC : FreeHereditary C) (hloc : IsLocalProperty C)
    {N₁ N₂ : Subgroup P} (h₁ : N₁.Normal) (h₂ : N₂.Normal) (hs₁ : C ↥N₁) (hs₂ : C ↥N₂)
    (hsup : N₁ ⊔ N₂ = ⊤) (hP : ¬ C P) :
    ∃ M₁ M₂ : Subgroup P, M₁ ≠ M₂ ∧ Maximal (fun N : Subgroup P => N.Normal ∧ C ↥N) M₁ ∧
      Maximal (fun N : Subgroup P => N.Normal ∧ C ↥N) M₂ := by
  obtain ⟨M₁, hle₁, hmax₁⟩ := hloc.exists_maximal h₁ hs₁
  obtain ⟨M₂, hle₂, hmax₂⟩ := hloc.exists_maximal h₂ hs₂
  refine ⟨M₁, M₂, fun heq => ?_, hmax₁, hmax₂⟩
  have hle₂' : N₂ ≤ M₁ := heq.symm ▸ hle₂
  have htop : M₁ = ⊤ := top_le_iff.mp (hsup.symm.le.trans (sup_le hle₁ hle₂'))
  have hMC := hmax₁.prop.2
  rw [htop] at hMC
  exact hP (hC.of_top hMC)

end Maximal

end NormalRadicals

end GroupApproximation

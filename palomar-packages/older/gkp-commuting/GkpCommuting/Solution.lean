/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Criterion
public import GkpCommuting.Defs
public import GkpCommuting.Example

/-!
# Two commuting sofic actions whose combined action is not sofic

Let `G` be the group of `exists_example` with its subgroup `Γ`. The two factors of `G × G` act on
`X = (G × G) / {(γ, γ) | γ ∈ Γ}` by left multiplication. Each of these two actions is free, so it is
sofic, because `G` is residually finite. The combined action is the action of `G × G` on `X`. The
elements `(h i, h i)` fix the trivial coset, and `(g, g)` does not, because `g` is not in `Γ`. By
`not_isSoficAction_of_compress` the combined action is not sofic.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

section Diagonal

variable {G : Type} [Group G]

/-- The homomorphism `x ↦ (x, x)`. -/
def double (G : Type) [Group G] : G →* G × G := (MonoidHom.id G).prod (MonoidHom.id G)

/-- The diagonal copy of a subgroup. -/
def diagonal (Γ : Subgroup G) : Subgroup (G × G) := Γ.map (double G)

theorem mem_diagonal {Γ : Subgroup G} {q : G × G} : q ∈ diagonal Γ ↔ q.1 ∈ Γ ∧ q.1 = q.2 := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Subgroup.mem_map.mpr ⟨q.1, h1, Prod.ext rfl h2⟩

/-- Left multiplication of `G × G` on the cosets of the diagonal copy of `Γ`. -/
def cosetAction (Γ : Subgroup G) : G × G →* Equiv.Perm ((G × G) ⧸ diagonal Γ) :=
  MulAction.toPermHom (G × G) ((G × G) ⧸ diagonal Γ)

theorem cosetAction_mk (Γ : Subgroup G) (q u : G × G) :
    cosetAction Γ q (QuotientGroup.mk u) = QuotientGroup.mk (q * u) := rfl

theorem cosetAction_fix {Γ : Subgroup G} {q u : G × G} :
    cosetAction Γ q (QuotientGroup.mk u) = QuotientGroup.mk u ↔ (q * u)⁻¹ * u ∈ diagonal Γ := by
  rw [cosetAction_mk]
  exact QuotientGroup.eq

theorem free_left (Γ : Subgroup G) (g : G) (x : (G × G) ⧸ diagonal Γ)
    (h : (cosetAction Γ).comp (MonoidHom.inl G G) g x = x) : g = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 := (mem_diagonal.mp (cosetAction_fix.mp h)).2
  have h2 : (g * u.1)⁻¹ * u.1 = (1 * u.2)⁻¹ * u.2 := h1
  rw [one_mul, inv_mul_cancel, inv_mul_eq_one] at h2
  exact mul_eq_right.mp h2

theorem free_right (Γ : Subgroup G) (g : G) (x : (G × G) ⧸ diagonal Γ)
    (h : (cosetAction Γ).comp (MonoidHom.inr G G) g x = x) : g = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 := (mem_diagonal.mp (cosetAction_fix.mp h)).2
  have h2 : (1 * u.1)⁻¹ * u.1 = (g * u.2)⁻¹ * u.2 := h1
  rw [one_mul, inv_mul_cancel] at h2
  exact mul_eq_right.mp (inv_mul_eq_one.mp h2.symm)

theorem cosetAction_commute (Γ : Subgroup G) (g h : G) :
    Commute ((cosetAction Γ).comp (MonoidHom.inl G G) g)
      ((cosetAction Γ).comp (MonoidHom.inr G G) h) :=
  (MonoidHom.commute_inl_inr g h).map (cosetAction Γ)

theorem combined_eq (Γ : Subgroup G) (q : G × G) :
    combinedActionPair ((cosetAction Γ).comp (MonoidHom.inl G G))
      ((cosetAction Γ).comp (MonoidHom.inr G G)) (cosetAction_commute Γ) q = cosetAction Γ q := by
  obtain ⟨a, b⟩ := q
  have h : cosetAction Γ (a, b) = cosetAction Γ (a, 1) * cosetAction Γ (1, b) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [h]
  rfl

end Diagonal

/-- **Two commuting sofic actions whose combined action is not sofic.** Some countable sofic group
`G` has two commuting sofic actions `α₁, α₂` on a countable set `X` whose combined action
`(g, h) ↦ α₁(g) α₂(h)` of `G × G` is not sofic. -/
theorem exists_commuting_sofic_actions_not_sofic :
    ∃ (G X : Type) (_ : Group G) (_ : Countable G) (_ : Countable X)
      (α₁ α₂ : G →* Equiv.Perm X) (hcomm : ∀ (g h : G), Commute (α₁ g) (α₂ h)),
      IsSoficGroup G ∧ IsSoficAction α₁ ∧ IsSoficAction α₂ ∧
        ¬ IsSoficAction (combinedActionPair α₁ α₂ hcomm) := by
  obtain ⟨G, _, _, hG, h, k, t, g, ho, hc, ko, kc, htk, hkt, hth, hg, hgn⟩ := exists_example
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup G, Γ = Subgroup.closure (Set.range h) := ⟨_, rfl⟩
  have hX : Countable ((G × G) ⧸ diagonal Γ) := QuotientGroup.mk_surjective.countable
  refine ⟨G, (G × G) ⧸ diagonal Γ, inferInstance, inferInstance, hX,
    (cosetAction Γ).comp (MonoidHom.inl G G), (cosetAction Γ).comp (MonoidHom.inr G G),
    cosetAction_commute Γ, hG.isSoficGroup, hG.isSoficAction _ (free_left Γ),
    hG.isSoficAction _ (free_right Γ), ?_⟩
  have fix : ∀ x : G, combinedActionPair ((cosetAction Γ).comp (MonoidHom.inl G G))
      ((cosetAction Γ).comp (MonoidHom.inr G G)) (cosetAction_commute Γ) (double G x)
        (QuotientGroup.mk 1) = QuotientGroup.mk 1 ↔ x ∈ Γ := by
    intro x
    rw [combined_eq, cosetAction_fix, mul_one, mul_one, Subgroup.inv_mem_iff, mem_diagonal]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  refine not_isSoficAction_of_compress _ (p := 29) (m := 6) (l := 3) (s := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (h := fun i => double G (h i))
    (fun i => ?_) (fun i j hij => central_map (double G) (hc i j hij))
    (k := fun i => double G (k i)) (fun i => ?_)
    (fun i j hij => central_map (double G) (kc i j hij)) (t := fun j => double G (t j))
    (fun j => map_mem_closure (double G) (htk j)) (fun i => map_mem_closure (double G) (hkt i))
    (fun j i => ?_) (x₀ := QuotientGroup.mk 1) (fun i => (fix (h i)).mpr ?_) (j := 0)
    (g := double G g) ?_ fun e => hgn ?_
  · rw [← map_pow, ho, map_one]
  · rw [← map_pow, ko, map_one]
  · have h1 := map_mem_closure (double G) (hth j i)
    rw [map_mul, map_mul, map_inv] at h1
    exact h1
  · rw [hΓ]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  · have h1 := map_mem_closure (double G) hg
    rw [map_mul, map_mul, map_inv] at h1
    exact h1
  · rw [← hΓ]
    exact (fix g).mp e

/-- Soficity of an action is invariant under isomorphisms of the group. -/
theorem isSoficAction_of_mulEquiv {K H X : Type} [Group K] [Group H] (β : K →* Equiv.Perm X)
    (γ : H →* Equiv.Perm X) (e : K ≃* H) (hγβ : ∀ k, γ (e k) = β k) (h : IsSoficAction β) :
    IsSoficAction γ := by
  classical
  intro F E ε hε
  obtain ⟨A, φ, hunit, hmul, B, hB, S, π, hcard, hinj, hequiv⟩ := h (F.image e.symm) E ε hε
  refine ⟨A, fun g => φ (e.symm g), ?_, ?_, B, hB, S, π, hcard, hinj, ?_⟩
  · show φ (e.symm 1) = 1
    rw [map_one]
    exact hunit
  · intro g hg k hk
    show hammingDist A (φ (e.symm (g * k))) (φ (e.symm g) * φ (e.symm k)) < ε
    rw [map_mul]
    exact hmul (e.symm g) (Finset.mem_image_of_mem _ hg) (e.symm k) (Finset.mem_image_of_mem _ hk)
  · intro s hs g hg x hx hgs hgx
    have hγ : γ g⁻¹ = β (e.symm g)⁻¹ := by
      rw [← map_inv e.symm, ← hγβ, MulEquiv.apply_symm_apply]
    have hgx' : β (e.symm g)⁻¹ x ∈ E := by
      rw [← hγ]
      exact hgx
    have key := hequiv s hs (e.symm g) (Finset.mem_image_of_mem _ hg) x hx hgs hgx'
    have hsub : (⟨β (e.symm g)⁻¹ x, hgx'⟩ : E) = ⟨γ g⁻¹ x, hgx⟩ :=
      Subtype.ext (show β (e.symm g)⁻¹ x = γ g⁻¹ x by rw [hγ])
    exact key.trans (congrArg (π s) hsub)

/-- **Question 4.2 has a negative answer.** For commuting actions `α_i` of countable groups `G_i` on
a countable set `X`, with `i` in a finite index set, it is not true in general that the combined
action of `⊕_i G_i` is sofic if and only if every `α_i` is sofic. The direction that fails is from
the `α_i` to the combined action: the restriction of a sofic action to a subgroup is sofic. -/
theorem commuting_sofic_actions_need_not_combine :
    ¬ ∀ (ι : Type) [Fintype ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Countable (G i)]
      (X : Type) [Countable X] (α : ∀ i, G i →* Equiv.Perm X) (hcomm : ActionsCommute α),
      (IsSoficAction (combinedAction α hcomm) ↔ ∀ i, IsSoficAction (α i)) := by
  obtain ⟨G, X, _, hG, hX, α₁, α₂, hcomm, -, h₁, h₂, hnot⟩ :=
    exists_commuting_sofic_actions_not_sofic
  intro hall
  obtain ⟨α, hαt, hαf⟩ : ∃ α : Bool → (G →* Equiv.Perm X), α true = α₁ ∧ α false = α₂ :=
    ⟨fun b => Bool.rec α₂ α₁ b, rfl, rfl⟩
  have hcommα : ActionsCommute (G := fun _ : Bool => G) α := by
    intro i j hij g h
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [hαf, hαt]
      exact (hcomm h g).symm
    · rw [hαt, hαf]
      exact hcomm g h
    · exact absurd rfl hij
  have hiff := hall Bool (fun _ => G) X α hcommα
  obtain ⟨e, he⟩ : ∃ e : (∀ _ : Bool, G) ≃* G × G, ∀ f, e f = (f true, f false) :=
    ⟨{ toFun := fun f => (f true, f false)
       invFun := fun p b => cond b p.1 p.2
       left_inv := fun f => by
        funext b
        cases b <;> rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl }, fun _ => rfl⟩
  have h1 : ∀ f : ∀ _ : Bool, G,
      combinedAction (G := fun _ : Bool => G) α hcommα f = α₁ (f true) * α₂ (f false) := by
    intro f
    have hf : f = Pi.mulSingle true (f true) * Pi.mulSingle false (f false) := by
      funext b
      cases b <;> simp
    conv_lhs => rw [hf]
    rw [map_mul, combinedAction, MonoidHom.noncommPiCoprod_mulSingle,
      MonoidHom.noncommPiCoprod_mulSingle, hαt, hαf]
  refine hnot (isSoficAction_of_mulEquiv (combinedAction (G := fun _ : Bool => G) α hcommα) _ e
    (fun f => ?_) (hiff.mpr fun i => ?_))
  · rw [h1, he]
    rfl
  · cases i
    · rw [hαf]
      exact h₂
    · rw [hαt]
      exact h₁

end GkpCommuting

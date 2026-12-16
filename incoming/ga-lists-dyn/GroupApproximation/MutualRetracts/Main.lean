import GroupApproximation.DirectSquare.Main
import GroupApproximation.MutualRetracts.FreeProduct
import GroupApproximation.MutualRetracts.Group

/-!
# Two finitely presented groups that are retracts of each other and not isomorphic

`exists_retracts_of_each_other`: there are finitely presented groups `G` and `H`, each a retract of
the other, that are not isomorphic.  R. Komendarczyk, S. Kwasik and W. Rosicki ask for such a pair
in Question 3.1 of arXiv:1410.5465 (2014), as a step towards a question of K. Borsuk on compact
ANRs.  That step also asks for finite classifying spaces, which Question 3.1 does not.
Such a pair was found before, in a Lean proof of 8 December 2026 for MathOverflow question 282667 on
the site Left to Solve (lefttosolve2/open-math-agents, pull request 227438).  The groups here are
different.  This file is only about groups; it says nothing about spaces.

The proof.  Let `G` be a finitely presented group with an isomorphism `G ≃* G × H`, where `G` and
`H` are not abelian.  Put `U(G) = (G ∗ ℤ) ⋊ G`, as in the file `Group`.

* `U(G)` is a retract of `U(G) × H`, by the projection.  And `U(G) × H` is a retract of
  `U(G × H)`, which is isomorphic to `U(G)`.
* `U.commute_or_commute`: if two normal subgroups of `U(G)` commute with each other, then one of
  them is abelian.  So `U(G)` is not a direct product of two groups that are not abelian, and
  `U(G)` is not isomorphic to `U(G) × H`.

For `G` we take the Steinberg group of the folder `DirectSquare`, which is isomorphic to its own
direct square, and `H = G`.

Proof of the second point.  Let `C` and `D` be the two normal subgroups and `E = G ∗ ℤ`.  Then
`C ∩ E` and `D ∩ E` are normal in `E` and commute with each other, so one of them is trivial, say
`D ∩ E`.  Hence `[D, E] = 1`.  Let `d = f * top g` be in `D`, with `f` in `E`.  It commutes with `t`
and with `G`, so `f` conjugates an element `≠ 1` of `ℤ` into `ℤ` and an element `≠ 1` of `G` into
`G`.  So `f` lies in both factors and `f = 1`; then `g` is central in `G`.  So `D` is abelian.
-/

namespace GroupApproximation.MutualRetracts

open Monoid

universe u v w

namespace U

variable {G : Type u} [Group G]

/-- If `G` is not trivial, an element of `U(G)` that commutes with `G ∗ ℤ` lies in the second copy
of `G` and is central there. -/
theorem left_eq_one_of_commute {x : G} (hx : x ≠ 1) {d : U G}
    (hd : ∀ e : Coprod G (Multiplicative ℤ),
      SemidirectProduct.inl e * d = d * SemidirectProduct.inl e) :
    d.left = 1 ∧ ∀ y : G, d.right * y = y * d.right := by
  have key : ∀ e : Coprod G (Multiplicative ℤ), d.left * act G d.right e = e * d.left := by
    intro e
    have h := congrArg SemidirectProduct.left (hd e)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply] at h
    exact h.symm
  obtain ⟨n, hn⟩ : ∃ n : Multiplicative ℤ, d.left = Coprod.inr n := by
    have h := key (Coprod.inr (Multiplicative.ofAdd 1))
    rw [act_inr] at h
    exact mem_inr_of_conj (by decide) h
  obtain ⟨m, hm⟩ : ∃ m : G, d.left = Coprod.inl m := by
    have h := key (Coprod.inl x)
    rw [act_inl] at h
    exact mem_inl_of_conj hx h
  have hm1 : m = 1 := by
    have h := congrArg (Coprod.lift (MonoidHom.id G) (1 : Multiplicative ℤ →* G)) (hm.symm.trans hn)
    rw [Coprod.lift_apply_inl, Coprod.lift_apply_inr] at h
    exact h
  have h1 : d.left = 1 := by rw [hm, hm1, map_one]
  refine ⟨h1, fun y ↦ ?_⟩
  have h := key (Coprod.inl y)
  rw [act_inl, h1, one_mul, mul_one] at h
  exact mul_inv_eq_iff_eq_mul.mp (Coprod.inl_injective h)

/-- A normal subgroup of `U(G)` that meets `G ∗ ℤ` trivially is abelian. -/
theorem commute_of_disjoint {x : G} (hx : x ≠ 1) (D : Subgroup (U G)) [hD : D.Normal]
    (h0 : ∀ e : Coprod G (Multiplicative ℤ), SemidirectProduct.inl e ∈ D → e = 1) :
    ∀ d ∈ D, ∀ d' ∈ D, d * d' = d' * d := by
  have hc : ∀ d ∈ D, d.left = 1 ∧ ∀ y : G, d.right * y = y * d.right := by
    intro d hd
    refine left_eq_one_of_commute hx fun e ↦ ?_
    obtain ⟨z, hz⟩ : ∃ z : U G,
        z = SemidirectProduct.inl e * d * (SemidirectProduct.inl e)⁻¹ * d⁻¹ := ⟨_, rfl⟩
    have hzD : z ∈ D := by
      rw [hz]
      exact D.mul_mem (hD.conj_mem d hd _) (D.inv_mem hd)
    have hr : z.right = 1 := by
      have h : SemidirectProduct.rightHom z = (1 : G) := by
        rw [hz, map_mul, map_mul, map_mul, map_inv, map_inv, SemidirectProduct.rightHom_inl,
          one_mul, inv_one, mul_one, mul_inv_cancel]
      exact h
    have hl : SemidirectProduct.inl z.left = z := by
      have h := SemidirectProduct.inl_left_mul_inr_right z
      rwa [hr, map_one, mul_one] at h
    have h1 : z = 1 := by
      rw [← hl, h0 z.left (by rw [hl]; exact hzD), map_one]
    rw [h1] at hz
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hz.symm)
  intro d hd d' hd'
  obtain ⟨h1, h2⟩ := hc d hd
  obtain ⟨h1', _⟩ := hc d' hd'
  have e : ∀ {a : U G}, a.left = 1 → a = SemidirectProduct.inr a.right := by
    intro a ha
    have h := SemidirectProduct.inl_left_mul_inr_right a
    rw [ha, map_one, one_mul] at h
    exact h.symm
  rw [e h1, e h1', ← map_mul, ← map_mul, h2]

/-- If `G` has at least three elements and two normal subgroups of `U(G)` commute with each other,
then one of them is abelian. -/
theorem commute_or_commute {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y)
    (C D : Subgroup (U G)) [hC : C.Normal] [hD : D.Normal]
    (hCD : ∀ c ∈ C, ∀ d ∈ D, c * d = d * c) :
    (∀ c ∈ C, ∀ c' ∈ C, c * c' = c' * c) ∨ ∀ d ∈ D, ∀ d' ∈ D, d * d' = d' * d := by
  by_cases h : ∀ e : Coprod G (Multiplicative ℤ), SemidirectProduct.inl e ∈ D → e = 1
  · exact Or.inr (commute_of_disjoint hx D h)
  refine Or.inl (commute_of_disjoint hx C fun a ha ↦ ?_)
  by_contra ha1
  apply h
  intro b hb
  by_contra hb1
  obtain ⟨p, q, hpq⟩ := exists_conj_not_commute_coprod hx hy hxy ha1 hb1
  apply hpq
  apply SemidirectProduct.inl_injective (φ := act G)
  have h1 : (SemidirectProduct.inl (p * a * p⁻¹) : U G) ∈ C := by
    rw [map_mul, map_mul, map_inv]
    exact hC.conj_mem _ ha _
  have h2 : (SemidirectProduct.inl (q * b * q⁻¹) : U G) ∈ D := by
    rw [map_mul, map_mul, map_inv]
    exact hD.conj_mem _ hb _
  have h3 := hCD _ h1 _ h2
  rw [← map_mul, ← map_mul] at h3
  exact h3

/-- If `G`, `A` and `B` are not abelian, then `U(G)` is not isomorphic to `A × B`. -/
theorem isEmpty_mulEquiv_prod {A : Type v} [Group A] {B : Type w} [Group B]
    (hG : ∃ x y : G, x * y ≠ y * x) (hA : ∃ x y : A, x * y ≠ y * x)
    (hB : ∃ x y : B, x * y ≠ y * x) : IsEmpty (U G ≃* A × B) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := hG
  have hx : x ≠ 1 := fun h ↦ hxy (by rw [h, one_mul, mul_one])
  have hy : y ≠ 1 := fun h ↦ hxy (by rw [h, one_mul, mul_one])
  have hne : x ≠ y := fun h ↦ hxy (by rw [h])
  have hcomm : ∀ c ∈ ((MonoidHom.snd A B).comp e.toMonoidHom).ker,
      ∀ d ∈ ((MonoidHom.fst A B).comp e.toMonoidHom).ker, c * d = d * c := by
    intro c hc d hd
    have hc' : (e c).2 = 1 := MonoidHom.mem_ker.mp hc
    have hd' : (e d).1 = 1 := MonoidHom.mem_ker.mp hd
    apply e.injective
    rw [map_mul, map_mul]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, Prod.fst_mul, hd', one_mul, mul_one]
    · rw [Prod.snd_mul, Prod.snd_mul, hc', one_mul, mul_one]
  rcases commute_or_commute hx hy hne _ _ hcomm with h | h
  · obtain ⟨a, a', ha⟩ := hA
    apply ha
    have h1 : ∀ z : A, e.symm (z, 1) ∈ ((MonoidHom.snd A B).comp e.toMonoidHom).ker := fun z ↦ by
      rw [MonoidHom.mem_ker]
      change (e (e.symm (z, 1))).2 = 1
      rw [e.apply_symm_apply]
    have h2 := h _ (h1 a) _ (h1 a')
    rw [← map_mul, ← map_mul] at h2
    exact congrArg Prod.fst (e.symm.injective h2)
  · obtain ⟨b, b', hb⟩ := hB
    apply hb
    have h1 : ∀ z : B, e.symm (1, z) ∈ ((MonoidHom.fst A B).comp e.toMonoidHom).ker := fun z ↦ by
      rw [MonoidHom.mem_ker]
      change (e (e.symm (1, z))).1 = 1
      rw [e.apply_symm_apply]
    have h2 := h _ (h1 b) _ (h1 b')
    rw [← map_mul, ← map_mul] at h2
    exact congrArg Prod.snd (e.symm.injective h2)

/-- `U(G)` contains `G`, so it is not abelian if `G` is not. -/
theorem exists_not_commute (hG : ∃ x y : G, x * y ≠ y * x) : ∃ x y : U G, x * y ≠ y * x := by
  obtain ⟨x, y, hxy⟩ := hG
  refine ⟨top x, top y, fun h ↦ hxy ?_⟩
  rw [← map_mul, ← map_mul] at h
  exact SemidirectProduct.inr_injective h

end U

/-- Let `G` and `H` be groups that are not abelian, with `G ≃* G × H`.  Then `U(G)` and `U(G) × H`
are retracts of each other and not isomorphic. -/
theorem retracts_of_mulEquiv_prod {G : Type u} [Group G] {H : Type v} [Group H] (e : G ≃* G × H)
    (hG : ∃ x y : G, x * y ≠ y * x) (hH : ∃ x y : H, x * y ≠ y * x) :
    (∃ (r : U G × H →* U G) (s : U G →* U G × H), r.comp s = MonoidHom.id (U G)) ∧
      (∃ (r : U G →* U G × H) (s : U G × H →* U G), r.comp s = MonoidHom.id (U G × H)) ∧
      IsEmpty (U G ≃* U G × H) := by
  refine ⟨⟨MonoidHom.fst (U G) H, MonoidHom.inl (U G) H, MonoidHom.ext fun _ ↦ rfl⟩,
    ⟨(U.toProd G H).comp (U.congr e).toMonoidHom,
      (U.congr e).symm.toMonoidHom.comp (U.ofProd G H), ?_⟩,
    U.isEmpty_mulEquiv_prod hG (U.exists_not_commute hG) hH⟩
  refine MonoidHom.ext fun p ↦ ?_
  change U.toProd G H (U.congr e ((U.congr e).symm (U.ofProd G H p))) = p
  rw [MulEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (U.toProd_comp_ofProd G H) p

/-- **There are two finitely presented groups that are retracts of each other and not
isomorphic.** -/
theorem exists_retracts_of_each_other :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      (∃ (r : G →* H) (s : H →* G), r.comp s = MonoidHom.id H) ∧
      (∃ (r : H →* G) (s : G →* H), r.comp s = MonoidHom.id G) ∧
      IsEmpty (G ≃* H) := by
  obtain ⟨A, _, hA, _, ⟨e⟩⟩ := DirectSquare.exists_ring_iso_square
  obtain ⟨hfp, _, ⟨f⟩⟩ := DirectSquare.steinberg_iso_square hA e
  have hne : ∃ x y : SteinbergGroup (Fin 5) A, x * y ≠ y * x := by
    refine ⟨SteinbergGroup.x 0 1 (by decide) (1 : A), SteinbergGroup.x 1 2 (by decide) (1 : A),
      fun h ↦ ?_⟩
    have h1 := SteinbergGroup.x_commutator (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
      (1 : A) (1 : A)
    rw [commutatorElement_eq_one_iff_mul_comm.mpr h, mul_one] at h1
    have h2 : (1 : A) = 0 := SteinbergGroup.x_injective (0 : Fin 5) 2 (by decide)
      (h1.symm.trans (SteinbergGroup.x_zero (0 : Fin 5) 2 (by decide)).symm)
    exact one_ne_zero h2
  obtain ⟨h₁, h₂, h₃⟩ := retracts_of_mulEquiv_prod f hne hne
  have hU : Group.IsFinitelyPresented (U (SteinbergGroup (Fin 5) A)) := U.isFinitelyPresented
  exact ⟨U (SteinbergGroup (Fin 5) A), U (SteinbergGroup (Fin 5) A) × SteinbergGroup (Fin 5) A,
    inferInstance, inferInstance, hU, inferInstance, h₂, h₁, h₃⟩

#audit_axioms GroupApproximation.MutualRetracts.exists_retracts_of_each_other

end GroupApproximation.MutualRetracts

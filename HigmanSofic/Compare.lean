/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Cover

/-!
# Comparing covers of two different actions of the same group

How a word changes the second coordinate of a point `(x, β)` of a cover depends
only on the values of the functions `f` at the classes met by the orbit of `x`.
So two actions in which the orbits and their classes have the same coincidences
give covers with the same stabilizers.
-/

@[expose] public section

set_option autoImplicit false

namespace HigmanSofic

section Ratio

variable {ι X X' S S' Q : Type} [Group Q] (cl : X → S) (cl' : X' → S') (color : ι → Bool)
  (φ : FreeGroup ι →* Equiv.Perm X) (φ' : FreeGroup ι →* Equiv.Perm X')

/-- The change of the second coordinate depends only on the values along the orbit. -/
theorem ratio_eq (e : FreeGroup ι) (x : X) (x' : X') (β : (S → Q) → Q) (β' : (S' → Q) → Q)
    (f : S → Q) (h : S' → Q) (hfh : ∀ a, f (cl (φ a x)) = h (cl' (φ' a x'))) :
    (coverAct cl color φ e (x, β)).2 f * (β f)⁻¹ =
      (coverAct cl' color φ' e (x', β')).2 h * (β' h)⁻¹ := by
  -- one letter
  have letter : ∀ (b : Bool) (g : FreeGroup ι), g ∈ side color b →
      ∀ (x : X) (x' : X') (β : (S → Q) → Q) (β' : (S' → Q) → Q),
      (∀ a, f (cl (φ a x)) = h (cl' (φ' a x'))) →
      (coverAct cl color φ g (x, β)).2 f * (β f)⁻¹ =
        (coverAct cl' color φ' g (x', β')).2 h * (β' h)⁻¹ := by
    intro b g hg x x' β β' hx
    rw [coverAct_side cl color φ hg, coverAct_side cl' color φ' hg, twist_apply, twist_apply]
    change fac cl b f x (φ g x) * β f * (β f)⁻¹ =
      fac cl' b h x' (φ' g x') * β' h * (β' h)⁻¹
    rw [mul_inv_cancel_right, mul_inv_cancel_right]
    have h0 : f (cl x) = h (cl' x') := by simpa using hx 1
    cases b with
    | false => rfl
    | true =>
      change (f (cl (φ g x)))⁻¹ * f (cl x) = (h (cl' (φ' g x')))⁻¹ * h (cl' x')
      rw [hx g, h0]
  induction e using FreeGroup.induction_on generalizing x x' β β' with
  | one => simp
  | of i => exact letter (color i) _ (of_mem_side color rfl) x x' β β' hfh
  | inv_of i _ =>
    exact letter (color i) _ (Subgroup.inv_mem _ (of_mem_side color rfl)) x x' β β' hfh
  | mul a b iha ihb =>
    have hb := ihb x x' β β' hfh
    have hb₁ : (coverAct cl color φ b (x, β)).1 = φ b x := coverAct_fst cl color φ b (x, β)
    have hb₂ : (coverAct cl' color φ' b (x', β')).1 = φ' b x' :=
      coverAct_fst cl' color φ' b (x', β')
    have ha := iha (coverAct cl color φ b (x, β)).1 (coverAct cl' color φ' b (x', β')).1
      (coverAct cl color φ b (x, β)).2 (coverAct cl' color φ' b (x', β')).2 fun a => by
        rw [hb₁, hb₂, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
        exact hfh (a * b)
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    calc (coverAct cl color φ a (coverAct cl color φ b (x, β))).2 f * (β f)⁻¹
        = ((coverAct cl color φ a (coverAct cl color φ b (x, β))).2 f *
            ((coverAct cl color φ b (x, β)).2 f)⁻¹) *
          ((coverAct cl color φ b (x, β)).2 f * (β f)⁻¹) := by group
      _ = ((coverAct cl' color φ' a (coverAct cl' color φ' b (x', β'))).2 h *
            ((coverAct cl' color φ' b (x', β')).2 h)⁻¹) *
          ((coverAct cl' color φ' b (x', β')).2 h * (β' h)⁻¹) := by
          rw [hb]
          exact congrArg (· * _) ha
      _ = _ := by group

/-- One half of the comparison of stabilizers. -/
theorem fixed_of_fixed {N : Subgroup (FreeGroup ι)}
    (hcl : ∀ a x, cl (φ a x) = cl x → a ∈ N) (hN : ∀ a ∈ N, ∀ x, φ a x = x)
    (hcl' : ∀ a x, cl' (φ' a x) = cl' x → a ∈ N) (hN' : ∀ a ∈ N, ∀ x, φ' a x = x)
    {e : FreeGroup ι} {p : X × ((S → Q) → Q)} (hp : coverAct cl color φ e p = p)
    (p' : X' × ((S' → Q) → Q)) : coverAct cl' color φ' e p' = p' := by
  classical
  obtain ⟨x, β⟩ := p
  obtain ⟨x', β'⟩ := p'
  have he : e ∈ N := by
    apply hcl e x
    have h1 := congrArg Prod.fst hp
    rw [coverAct_fst] at h1
    exact congrArg cl h1
  have same : ∀ a b, cl (φ a x) = cl (φ b x) → φ' a x' = φ' b x' := by
    intro a b hab
    have h1 : a * b⁻¹ ∈ N := by
      apply hcl _ (φ b x)
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hab]
    have h2 := hN' _ h1 (φ' b x')
    rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right] at h2
  refine Prod.ext (by rw [coverAct_fst]; exact hN' e he x') (funext fun h => ?_)
  let f : S → Q := fun s =>
    if hs : ∃ a, cl (φ a x) = s then h (cl' (φ' hs.choose x')) else 1
  have hf : ∀ a, f (cl (φ a x)) = h (cl' (φ' a x')) := by
    intro a
    have hs : ∃ b, cl (φ b x) = cl (φ a x) := ⟨a, rfl⟩
    have h1 : f (cl (φ a x)) = h (cl' (φ' hs.choose x')) := dif_pos hs
    rw [h1, same _ _ hs.choose_spec]
  have h1 := ratio_eq cl cl' color φ φ' e x x' β β' f h hf
  rw [hp] at h1
  dsimp only at h1
  rw [mul_inv_cancel] at h1
  exact mul_inv_eq_one.1 h1.symm

/-- If the elements that preserve the class of a point, the elements that fix it, and the
elements of `N` are the same for every point of `X` and of `X'`, then the covers have the
same stabilizers. -/
theorem fixed_iff {N : Subgroup (FreeGroup ι)}
    (hcl : ∀ a x, cl (φ a x) = cl x → a ∈ N) (hN : ∀ a ∈ N, ∀ x, φ a x = x)
    (hcl' : ∀ a x, cl' (φ' a x) = cl' x → a ∈ N) (hN' : ∀ a ∈ N, ∀ x, φ' a x = x)
    (e : FreeGroup ι) (p : X × ((S → Q) → Q)) (p' : X' × ((S' → Q) → Q)) :
    coverAct cl color φ e p = p ↔ coverAct cl' color φ' e p' = p' :=
  ⟨fun h => fixed_of_fixed cl cl' color φ φ' hcl hN hcl' hN' h p',
    fun h => fixed_of_fixed cl' cl color φ' φ hcl' hN' hcl hN h p⟩

end Ratio

section Restrict

variable {ι κ X S Q : Type} [Group Q] (cl : X → S) (color : ι → Bool) (color' : κ → Bool)
  (φ : FreeGroup ι →* Equiv.Perm X)

/-- Restriction of a cover to a subgroup generated by words of one colour each. -/
theorem coverAct_comp (ε : FreeGroup κ →* FreeGroup ι)
    (h : ∀ i, ε (FreeGroup.of i) ∈ side color (color' i)) (e : FreeGroup κ) :
    coverAct (Q := Q) cl color φ (ε e) = coverAct cl color' (φ.comp ε) e := by
  have h1 : (coverAct (Q := Q) cl color φ).comp ε = coverAct cl color' (φ.comp ε) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, coverAct_side cl color φ (h i),
      coverAct_side cl color' (φ.comp ε) (of_mem_side color' rfl)]
    rfl
  exact DFunLike.congr_fun h1 e

end Restrict

end HigmanSofic

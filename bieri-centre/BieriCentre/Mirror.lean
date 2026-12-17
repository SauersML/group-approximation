/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import BieriCentre.Position

/-!
# From equal sets of trivial rows and columns to arbitrary ones

An order reversing involution `ρ` of `ι` that is compatible with `F` and `Ω` exchanges rows and
columns: `(g, g*) ↦ (ρ g* ρ, ρ g ρ)`. So `gam_step` can be used on both sides.

* `gam_fp`: if `Gam P F Ω S S` is of type `FP_n` for all finite `S ⊆ Ω` and all `n`, then so is
  `Gam P F Ω C Q` for all finite `C, Q ⊆ Ω`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

/-- An order reversing involution that is compatible with `F` and `Ω`. -/
structure Mirror {ι : Type} [LinearOrder ι] (F : Subgroup (ι ≃o ι)) (Ω : Set ι) (ρ : ι ≃ ι) :
    Prop where
  anti : ∀ x y, x < y → ρ y < ρ x
  invol : ∀ x, ρ (ρ x) = x
  mem : ∀ x ∈ Ω, ρ x ∈ Ω
  conj : ∀ b ∈ F, ∃ b' ∈ F, ∀ x, b' x = ρ (b (ρ x))

section Rename

variable {ι R : Type} [CommRing R] {ρ : ι ≃ ι}

/-- Renaming the basis. -/
noncomputable def rel (ρ : ι ≃ ι) : (ι →₀ R) ≃ₗ[R] (ι →₀ R) := Finsupp.domLCongr ρ

lemma rel_single (ρ : ι ≃ ι) (x : ι) (a : R) : rel ρ (single x a) = single (ρ x) a :=
  Finsupp.domLCongr_single _ _ _

lemma rel_e (ρ : ι ≃ ι) (x : ι) : rel ρ (e x : ι →₀ R) = e (ρ x) := rel_single ρ x 1

lemma rel_rel (h : ∀ x, ρ (ρ x) = x) (v : ι →₀ R) : rel ρ (rel ρ v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single x a => rw [rel_single, rel_single, h]

lemma rel_coord (h : ∀ x, ρ (ρ x) = x) (v : ι →₀ R) (x : ι) : rel ρ v x = v (ρ x) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply]
  | add v w hv hw => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hv, hw]
  | single y a =>
    rw [rel_single, single_apply_ite, single_apply_ite]
    by_cases hxy : y = ρ x
    · rw [ite_eq_left hxy, ite_eq_left (by rw [hxy, h])]
    · rw [ite_eq_right hxy, ite_eq_right fun h' => hxy (by rw [← h', h])]

lemma pair_rel (h : ∀ x, ρ (ρ x) = x) (f v : ι →₀ R) : pair (rel ρ f) (rel ρ v) = pair f v := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, pair_zero_left, pair_zero_left]
  | add f g hf hg => rw [map_add, pair_add_left, pair_add_left, hf, hg]
  | single y a => rw [rel_single, pair_single_left, pair_single_left, rel_coord h, h]

/-- The exchange of rows and columns. -/
noncomputable def mir (ρ : ι ≃ ι) (g : Amb ι R) : Amb ι R :=
  (((rel ρ).trans g.2).trans (rel ρ), ((rel ρ).trans g.1).trans (rel ρ))

lemma mir_fst (g : Amb ι R) (v : ι →₀ R) : (mir ρ g).1 v = rel ρ (g.2 (rel ρ v)) := rfl

lemma mir_snd (g : Amb ι R) (v : ι →₀ R) : (mir ρ g).2 v = rel ρ (g.1 (rel ρ v)) := rfl

lemma mir_mul (h : ∀ x, ρ (ρ x) = x) (g g' : Amb ι R) :
    mir ρ (g * g') = mir ρ g * mir ρ g' := by
  refine Prod.ext (LinearEquiv.ext fun v => ?_) (LinearEquiv.ext fun v => ?_)
  · rw [mul_fst, mir_fst, mir_fst, mir_fst, rel_rel h, mul_snd]
  · rw [mul_snd, mir_snd, mir_snd, mir_snd, rel_rel h, mul_fst]

lemma mir_mir (h : ∀ x, ρ (ρ x) = x) (g : Amb ι R) : mir ρ (mir ρ g) = g := by
  refine Prod.ext (LinearEquiv.ext fun v => ?_) (LinearEquiv.ext fun v => ?_)
  · rw [mir_fst, mir_snd, rel_rel h, rel_rel h]
  · rw [mir_snd, mir_fst, rel_rel h, rel_rel h]

lemma mir_pres (h : ∀ x, ρ (ρ x) = x) {g : Amb ι R} (hg : g ∈ Pres ι R) :
    mir ρ g ∈ Pres ι R := by
  intro f v
  rw [mir_fst, mir_snd, pair_rel h, pair_comm]
  exact (hg _ _).trans ((pair_rel h v f).trans (pair_comm v f))

lemma mem_map_mirror (h : ∀ x, ρ (ρ x) = x) (T : Finset ι) (x : ι) :
    x ∈ T.map ρ.toEmbedding ↔ ρ x ∈ T := by
  rw [Finset.mem_map_equiv, show ρ.symm x = ρ x from ρ.symm_apply_eq.2 (h x).symm]

lemma map_map_mirror (h : ∀ x, ρ (ρ x) = x) (T : Finset ι) :
    (T.map ρ.toEmbedding).map ρ.toEmbedding = T := by
  ext x
  rw [mem_map_mirror h, mem_map_mirror h, h]

end Rename

variable {ι R : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {ρ : ι ≃ ι}

lemma mir_tri (hM : Mirror F Ω ρ) {T : Finset ι} {A : Amb ι R} (hA : A ∈ Tri P T) :
    mir ρ A ∈ (Tri P (T.map ρ.toEmbedding) : Subgroup (Amb ι R)) := by
  refine ⟨⟨mir_pres hM.invol hA.1.1, fun x => ⟨fun s hs => ?_, ?_⟩⟩, fun x hx => ?_⟩
  · rw [mir_fst, rel_e, rel_coord hM.invol]
    exact upper_high hA.1 _ _ (hM.anti _ _ hs)
  · obtain ⟨d, hd, _, h1⟩ := upper_diag hA.1 (ρ x)
    exact ⟨d⁻¹, P.inv_mem hd, by rw [mir_fst, rel_e, rel_coord hM.invol, h1]⟩
  · have h1 := hA.2 (ρ x) fun h => hx ((mem_map_mirror hM.invol T x).2 h)
    constructor
    · rw [mir_fst, rel_e, h1.2, rel_e, hM.invol]
    · rw [mir_snd, rel_e, h1.1, rel_e, hM.invol]

lemma mir_gam {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω} (hM : Mirror F Ω ρ) {C Q : Finset ι} {g : Amb ι R}
    (hg : g ∈ Gam P F Ω hΩ C Q) :
    mir ρ g ∈ (Gam P F Ω hΩ (Q.map ρ.toEmbedding) (C.map ρ.toEmbedding) :
      Subgroup (Amb ι R)) := by
  obtain ⟨⟨T, hT, A, hA, b, hb, rfl⟩, h2, h3⟩ := hg
  refine ⟨?_, fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨b', hb', h4⟩ := hM.conj b hb
    refine ⟨T.map ρ.toEmbedding, fun x hx => ?_, mir ρ A, mir_tri hM hA, b', hb', ?_⟩
    · have h5 := hM.mem _ (hT _ ((mem_map_mirror hM.invol T x).1 hx))
      rwa [hM.invol] at h5
    · rw [mir_mul hM.invol]
      congr 1
      refine pres_ext (mir_pres hM.invol (perm_mem_pres b)) (perm_mem_pres b') fun x => ?_
      rw [mir_fst, rel_e, perm_e', rel_e, perm_e, h4]
  · have h4 := h3 _ ((mem_map_mirror hM.invol C q).1 hq)
    rw [mir_fst, rel_e, h4, rel_e, hM.invol]
  · have h4 := h2 _ ((mem_map_mirror hM.invol Q x).1 hx)
    rw [mir_snd, rel_e, h4, rel_e, hM.invol]

-- from here on `mir` is only used through the lemmas above
attribute [local irreducible] mir

/-- The mirror image of `Gam P F Ω C Q`. -/
noncomputable def mirEquiv {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω} (hM : Mirror F Ω ρ) (C Q : Finset ι) :
    (Gam P F Ω hΩ C Q : Subgroup (Amb ι R)) ≃*
      (Gam P F Ω hΩ (Q.map ρ.toEmbedding) (C.map ρ.toEmbedding) : Subgroup (Amb ι R)) where
  toFun g := ⟨mir ρ g.1, mir_gam hM g.2⟩
  invFun g := ⟨mir ρ g.1, by
    have h := mir_gam hM g.2
    rwa [map_map_mirror hM.invol, map_map_mirror hM.invol] at h⟩
  left_inv g := Subtype.ext (mir_mir hM.invol g.1)
  right_inv g := Subtype.ext (mir_mir hM.invol g.1)
  map_mul' g g' := Subtype.ext (mir_mul hM.invol g.1 g'.1)

/-- **General position.** -/
theorem gam_fp [Nontrivial R] (hN : Nice F Ω) (hM : Mirror F Ω ρ)
    (hS : ∀ S : Finset ι, (∀ x ∈ S, x ∈ Ω) → ∀ n,
      GroupFP n (Gam P F Ω hN.inv S S : Subgroup (Amb ι R))) (n : ℕ) :
    ∀ C Q : Finset ι, (∀ x ∈ C, x ∈ Ω) → (∀ x ∈ Q, x ∈ Ω) →
      GroupFP n (Gam P F Ω hN.inv C Q : Subgroup (Amb ι R)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    suffices key : ∀ (m : ℕ) (C Q : Finset ι), (C \ Q).card + (Q \ C).card = m →
        (∀ x ∈ C, x ∈ Ω) → (∀ x ∈ Q, x ∈ Ω) →
          GroupFP n (Gam P F Ω hN.inv C Q : Subgroup (Amb ι R)) from
      fun C Q => key _ C Q rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro C Q hm hC hQ
      -- adding a missing member makes the sets closer
      have hless : ∀ (A B : Finset ι) (c : ι), c ∈ A → c ∉ B →
          (A \ insert c B).card + (insert c B \ A).card < (A \ B).card + (B \ A).card := by
        intro A B c hcA hcB
        have h1 : (A \ insert c B).card < (A \ B).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩)
          · obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hx
            exact Finset.mem_sdiff.2 ⟨h2, fun h => h3 (Finset.mem_insert_of_mem h)⟩
          · have h2 : c ∈ A \ insert c B := h ▸ Finset.mem_sdiff.2 ⟨hcA, hcB⟩
            exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_insert_self c B)
        have h2 : (insert c B \ A).card ≤ (B \ A).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hx
          rcases Finset.mem_insert.1 h3 with rfl | h3
          · exact absurd hcA h4
          · exact Finset.mem_sdiff.2 ⟨h3, h4⟩
        omega
      by_cases h1 : ∃ c ∈ C, c ∉ Q
      · obtain ⟨c, hcC, hcQ⟩ := h1
        refine gam_step hN hC hQ hcC hcQ n ?_ fun k hk Q' hQ' => ihn k hk C Q' hC hQ'
        refine ihm _ (lt_of_lt_of_eq (hless C Q c hcC hcQ) hm) C (insert c Q) rfl hC
          fun x hx => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hC _ hcC
        · exact hQ x hx
      by_cases h2 : ∃ c ∈ Q, c ∉ C
      · obtain ⟨c, hcQ, hcC⟩ := h2
        have hmap : ∀ T : Finset ι, (∀ x ∈ T, x ∈ Ω) → ∀ x ∈ T.map ρ.toEmbedding, x ∈ Ω := by
          intro T hT x hx
          have h5 := hM.mem _ (hT _ ((mem_map_mirror hM.invol T x).1 hx))
          rwa [hM.invol] at h5
        refine GroupFP.of_mulEquiv (mirEquiv hM C Q) ?_
        refine gam_step (c := ρ c) hN (hmap Q hQ) (hmap C hC)
          ((mem_map_mirror hM.invol Q _).2 (by rwa [hM.invol]))
          (fun h => hcC (by
            have h3 := (mem_map_mirror hM.invol C _).1 h
            rwa [hM.invol] at h3)) n ?_ fun k hk Q' hQ' => ihn k hk _ Q' (hmap Q hQ) hQ'
        have h3 : insert (ρ c) (C.map ρ.toEmbedding) = (insert c C).map ρ.toEmbedding :=
          (Finset.map_insert ρ.toEmbedding c C).symm
        rw [h3]
        refine GroupFP.of_mulEquiv (mirEquiv hM (insert c C) Q).symm ?_
        refine ihm _ ?_ (insert c C) Q rfl (fun x hx => ?_) hQ
        · have h4 := hless Q C c hcQ hcC
          omega
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hQ _ hcQ
          · exact hC x hx
      have h3 : C = Q := by
        ext x
        constructor
        · intro hx
          by_contra h
          exact h1 ⟨x, hx, h⟩
        · intro hx
          by_contra h
          exact h2 ⟨x, hx, h⟩
      rw [h3]
      exact hS Q hQ n

end BieriCentre

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.CoverChain

/-!
# Nontrivial words move almost every point of a cover

If the pieces of both sides that are not in `C` move the class of almost every
point, and the nontrivial pieces move almost every point, then every nontrivial
word moves almost every point of the cover.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace HigmanSofic

variable {ι : Type} {X S : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Finite (S n)]

theorem cover_moves (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)) (cl : ∀ n, X n → S n)
    {color : ι → Bool} {C : Subgroup (FreeGroup ι)} {R : Set (FreeGroup ι)}
    (hC : C ≤ side color false)
    (hcl : ∀ n, ∀ c ∈ C, ∀ x, cl n (φ n c x) = cl n x)
    (hR : ∀ r ∈ R, r ∈ side color false ∨ r ∈ side color true ⊔ C) (h : Respects φ R)
    (ha : ∀ g, g ∈ side color false ∨ g ∈ side color true ⊔ C →
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => cl n (φ n g x) ≠ cl n x)
    (hb : ∀ g, g ∈ side color false ∨ g ∈ side color true ⊔ C →
      PresentedGroup.mk R g ≠ 1 → AE fun n x => φ n g x ≠ x)
    {w : FreeGroup ι} (hw : PresentedGroup.mk R w ≠ 1) :
    AE (X := fun n => X n × ((S n → Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 1))))
      fun n p => coverAct (cl n) color (φ n) w p ≠ p := by
  have hresp : Respects
      (X := fun n => X n × ((S n → Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 1))))
      (fun n => coverAct (cl n) color (φ n)) R :=
    respects_cover cl φ color hC hcl hR h
  have hfst : ∀ n, Lifts (fun p : X n × ((S n → Equiv.Perm (Fin (n + 1))) →
      Equiv.Perm (Fin (n + 1))) => p.1) := fun n => lifts_fst _ _
  have hT : ∀ u v, PresentedGroup.mk R u = PresentedGroup.mk R v →
      PresentedGroup.mk R u = PresentedGroup.mk R w →
      PresentedGroup.mk R v = PresentedGroup.mk R w := fun u v huv hu => huv.symm.trans hu
  obtain ⟨L, hL, hTL, hmin⟩ := exists_min_pieces (side_sup_side color C)
    (fun v => PresentedGroup.mk R v = PresentedGroup.mk R w) ⟨w, rfl⟩
  suffices hmoves : AE
      (X := fun n => X n × ((S n → Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 1))))
      fun n p => coverAct (cl n) color (φ n) L.prod p ≠ p from
    ((hresp.of_mk_eq hTL).and hmoves).mono' fun n p hp hp' => hp.2 (hp.1.trans hp')
  rcases Nat.lt_or_ge L.length 2 with hlt | two
  · match L, hlt, hL, hTL with
    | [], _, _, hTL =>
      rw [List.prod_nil, map_one] at hTL
      exact absurd hTL.symm hw
    | [g], _, hL, hTL =>
      rw [List.prod_singleton] at hTL ⊢
      refine ((hb g (hL g List.mem_cons_self) (by rwa [hTL])).comp hfst).mono'
        fun n p hp hp' => hp ?_
      rw [← coverAct_fst (cl n) color (φ n) g p, hp']
    | _ :: _ :: _, hlt, _, _ =>
      simp only [List.length_cons] at hlt
      omega
  · have halt := alternating_of_min
      (T := fun v => PresentedGroup.mk R v = PresentedGroup.mk R w) hL hTL hmin
    have hsep : AE fun n x => Sep (cl n) (φ n) L x := by
      refine ae_sep cl φ L fun g hg => ha g (hL g hg) fun c hc => ?_
      exact not_mem_of_min hC le_sup_right (PresentedGroup.mk R)
        (T := fun v => PresentedGroup.mk R v = PresentedGroup.mk R w) hT hL hTL hmin two hg hc
    refine (hsep.comp hfst).mono ?_
    filter_upwards [eventually_ge_atTop (2 * L.length)] with n hn p hp hp'
    obtain ⟨x, β⟩ := p
    have hred := (letters_reduced (cl n) (φ n) halt hp).1
    have hne : letters (cl n) (φ n) (side color true ⊔ C) L x ≠ [] := by
      obtain ⟨g, hg, hg'⟩ := exists_mem_of_alternating halt two
      exact letters_ne_nil _ _ hg hg' x
    apply hne
    refine eq_of_mk_eq hred FreeGroup.IsReduced.nil ?_
    refine mk_eq_of_lift_eq (n := n) ?_ fun f => ?_
    · have h2 := letters_length_le (cl n) (φ n) (side color true ⊔ C) L x
      simp only [List.length_nil]
      omega
    · rw [coverAct_prod (cl n) color (φ n) hC (hcl n) L hL] at hp'
      have h3 := congrFun (congrArg Prod.snd hp') f
      dsimp only at h3
      rw [mul_eq_right.1 h3]
      exact (map_one (FreeGroup.lift f)).symm

end HigmanSofic

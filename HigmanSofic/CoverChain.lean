/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Cover

/-!
# Separation in a cover

Let `C` be a common subgroup of the two sides, `s` a word on the first side and `t` a
word on the second side. If on `X` the pieces of each side that are not in `C`, in `⟨s⟩`,
or in `C⟨t⟩` move almost every point accordingly, then on the cover every word
outside `⟨s⟩⟨t⟩` moves almost every point out of its `⟨s⟩⟨t⟩`-orbit.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace HigmanSofic

section Cov

variable {ι : Type} {X : ℕ → Type} (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n))
  (color : ι → Bool) (C : Subgroup (FreeGroup ι))

/-- The cover of the `n`-th set with the group of permutations of `n + 1` points. -/
abbrev Cov (n : ℕ) : Type :=
  X n × ((Orbits (φ n) C → Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 1)))

/-- The action on the cover. -/
def cov (n : ℕ) : FreeGroup ι →* Equiv.Perm (Cov φ C n) :=
  coverAct (orb (φ n) C) color (φ n)

/-- The words on the second side. -/
abbrev upper : Subgroup (FreeGroup ι) := side color true ⊔ C

variable {φ color C}

theorem cov_fst (n : ℕ) (w : FreeGroup ι) (p : Cov φ C n) :
    (cov φ color C n w p).1 = φ n w p.1 :=
  coverAct_fst (orb (φ n) C) color (φ n) w p

theorem cov_lower {n : ℕ} {g : FreeGroup ι} (hg : g ∈ side color false) (p : Cov φ C n) :
    cov φ color C n g p = (φ n g p.1, p.2) := by
  rw [cov, coverAct_side _ color (φ n) hg, twist_apply]
  exact Prod.ext rfl (funext fun f => one_mul _)

theorem cov_upper (hC : C ≤ side color false) {n : ℕ} {g : FreeGroup ι}
    (hg : g ∈ upper color C) (p : Cov φ C n) :
    cov φ color C n g p = (φ n g p.1, fun f =>
      (f (orb (φ n) C (φ n g p.1)))⁻¹ * f (orb (φ n) C p.1) * p.2 f) := by
  rw [cov, coverAct_right _ color (φ n) hC (fun c hc x => orb_act (φ n) hc x) hg, twist_apply]
  rfl

/-- Functions to permutations of at least three points tell the orbits apart. -/
theorem eq_of_forall_perm {S : Type} {n : ℕ} (hn : 2 ≤ n) {a b : S}
    (h : ∀ f : S → Equiv.Perm (Fin (n + 1)), f a = f b) : a = b := by
  have h1 : FreeGroup.mk [(a, true)] = FreeGroup.mk [(b, true)] :=
    mk_eq_of_lift_eq (n := n) (by simpa using hn) fun f => by simpa using h f
  exact FreeGroup.of_injective h1

/-- The word of an alternating product is known as soon as its values are. -/
theorem letters_eq_pair (hC : C ≤ side color false) {L : List (FreeGroup ι)}
    (hL : Pieces (side color false) (upper color C) L) (halt : Alternating (upper color C) L)
    (two : 2 ≤ L.length) {n : ℕ} (hn : 2 * L.length + 2 ≤ n) {x : X n}
    (hsep : Sep (orb (φ n) C) (φ n) L x)
    {β : (Orbits (φ n) C → Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 1))}
    {a b : Orbits (φ n) C}
    (h : (cov φ color C n L.prod (x, β)).2 = fun f => (f a)⁻¹ * f b * β f) :
    letters (orb (φ n) C) (φ n) (upper color C) L x = [(a, false), (b, true)] := by
  have hred := (letters_reduced (orb (φ n) C) (φ n) halt hsep).1
  have hne : letters (orb (φ n) C) (φ n) (upper color C) L x ≠ [] := by
    obtain ⟨g, hg, hg'⟩ := exists_mem_of_alternating halt two
    exact letters_ne_nil _ _ hg hg' x
  have h1 : FreeGroup.mk (letters (orb (φ n) C) (φ n) (upper color C) L x) =
      FreeGroup.mk [(a, false), (b, true)] := by
    refine mk_eq_of_lift_eq (n := n) ?_ fun f => ?_
    · have h2 := letters_length_le (orb (φ n) C) (φ n) (upper color C) L x
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [cov, coverAct_prod _ color (φ n) hC (fun c hc x => orb_act (φ n) hc x) L hL] at h
      have h3 := mul_right_cancel (congrFun h f)
      rw [h3]
      simp
  by_cases hab : a = b
  · exfalso
    subst hab
    have h2 : FreeGroup.mk [(a, false), (a, true)] = FreeGroup.mk ([] : List _) := by
      have h3 : FreeGroup.mk [(a, false), (a, true)] =
          (FreeGroup.of a)⁻¹ * FreeGroup.of a := rfl
      rw [h3, inv_mul_cancel, FreeGroup.one_eq_mk]
    exact hne (eq_of_mk_eq hred FreeGroup.IsReduced.nil (h1.trans h2))
  · refine eq_of_mk_eq hred ?_ h1
    exact FreeGroup.isReduced_cons_cons.2 ⟨fun h2 => absurd h2 hab, FreeGroup.IsReduced.singleton⟩

theorem exists_last_two {α : Type} {L : List α} (two : 2 ≤ L.length) :
    ∃ M a b, L = M ++ [a, b] := by
  rcases List.eq_nil_or_concat' L with rfl | ⟨L₁, b, rfl⟩
  · simp at two
  · rcases List.eq_nil_or_concat' L₁ with rfl | ⟨M, a, rfl⟩
    · simp at two
    · exact ⟨M, a, b, by simp⟩

theorem alternating_last {F : Type} [Group F] {F₁ : Subgroup F} {M : List F} {a b : F}
    (h : Alternating F₁ (M ++ [a, b])) : a ∈ F₁ ↔ b ∉ F₁ :=
  List.isChain_iff_forall_rel_of_append_cons_cons.1 h (l₁ := M) (l₂ := []) rfl

end Cov

section Main

variable {ι : Type} {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  {φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)}
  {color : ι → Bool} {C : Subgroup (FreeGroup ι)} {R : Set (FreeGroup ι)}

theorem cov_respects (hC : C ≤ side color false)
    (hR : ∀ r ∈ R, r ∈ side color false ∨ r ∈ upper color C) (h : Respects φ R) :
    Respects (X := Cov φ C) (cov φ color C) R :=
  respects_cover (fun n => orb (φ n) C) φ color hC (fun n c hc x => orb_act (φ n) hc x) hR h

/-- Almost everywhere all pieces of a shortest product move the orbit. -/
theorem ae_sep_of_min (hC : C ≤ side color false)
    (ha : ∀ g ∈ side color false,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x)
    (hc : ∀ g ∈ upper color C,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x)
    {T : FreeGroup ι → Prop}
    (hT : ∀ u v, PresentedGroup.mk R u = PresentedGroup.mk R v → T u → T v)
    {L : List (FreeGroup ι)} (hL : Pieces (side color false) (upper color C) L)
    (hTL : T L.prod)
    (hmin : ∀ L', Pieces (side color false) (upper color C) L' → T L'.prod →
      L.length ≤ L'.length) (two : 2 ≤ L.length) :
    AE fun n x => Sep (orb (φ n) C) (φ n) L x := by
  refine ae_sep (fun n => orb (φ n) C) φ L fun g hg => ?_
  have h1 : ∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c := fun c hc' =>
    not_mem_of_min hC le_sup_right (PresentedGroup.mk R) hT hL hTL hmin two hg hc'
  exact (hL g hg).elim (fun h => ha g h h1) fun h => hc g h h1

variable {s t : FreeGroup ι}

/-- Multiplying a word by a power of `s` on the left and a power of `t` on the right does
not change the separation from `⟨s⟩⟨t⟩`. -/
theorem sep_move {Y : ℕ → Type} [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)]
    {ψ : ∀ n, FreeGroup ι →* Equiv.Perm (Y n)} (h : Respects ψ R) {u v : FreeGroup ι} {i j : ℤ}
    (huv : PresentedGroup.mk R u = PresentedGroup.mk R (s ^ i * v * t ^ j))
    (hv : AE fun n x => ∀ p r : ℤ, ψ n v x ≠ ψ n (s ^ p * t ^ r) x) :
    AE fun n x => ∀ p r : ℤ, ψ n u x ≠ ψ n (s ^ p * t ^ r) x := by
  refine ((h.of_mk_eq huv).and (hv.perm fun n => ψ n (t ^ j))).mono' fun n x hx p r hpr => ?_
  obtain ⟨h1, h2⟩ := hx
  apply h2 (p - i) (r - j)
  have h3 : ψ n (s ^ i) (ψ n v (ψ n (t ^ j) x)) =
      ψ n (s ^ i) (ψ n (s ^ (p - i) * t ^ (r - j)) (ψ n (t ^ j) x)) := by
    calc ψ n (s ^ i) (ψ n v (ψ n (t ^ j) x)) = ψ n (s ^ i * v * t ^ j) x := by
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      _ = ψ n (s ^ p * t ^ r) x := by rw [← h1, hpr]
      _ = ψ n (s ^ i * (s ^ (p - i) * t ^ (r - j)) * t ^ j) x := by
          have h4 : s ^ p * t ^ r = s ^ i * (s ^ (p - i) * t ^ (r - j)) * t ^ j := by
            rw [zpow_sub, zpow_sub]
            group
          rw [← h4]
      _ = _ := by rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact (ψ n (s ^ i)).injective h3

/-- The word `w` equals `s ^ i * v * t ^ j` in the group, for some `i` and `j`. -/
def Spans (R : Set (FreeGroup ι)) (s t w v : FreeGroup ι) : Prop :=
  ∃ i j : ℤ, PresentedGroup.mk R w = PresentedGroup.mk R (s ^ i * v * t ^ j)

theorem spans_iff {w v : FreeGroup ι} : Spans R s t w v ↔
    ∃ i j : ℤ, PresentedGroup.mk R w = PresentedGroup.mk R (s ^ i * v * t ^ j) := Iff.rfl

/-- The main statement of this file. -/
theorem cov_sep (hC : C ≤ side color false)
    (hR : ∀ r ∈ R, r ∈ side color false ∨ r ∈ upper color C) (h : Respects φ R)
    (hs : s ∈ side color false) (ht : t ∈ upper color C)
    (ha : ∀ g ∈ side color false,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x)
    (hb : ∀ g ∈ side color false,
      (∀ i : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (s ^ i)) →
      AE fun n x => ∀ i : ℤ, φ n g x ≠ φ n (s ^ i) x)
    (hc : ∀ g ∈ upper color C,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x)
    (hd : ∀ g ∈ upper color C,
      (∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * t ^ j)) →
      AE fun n x => ∀ j : ℤ, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (t ^ j) x))
    (he : ∀ (n : ℕ) (x : X n) (j : ℤ),
      orb (φ n) C (φ n (t ^ j) x) = orb (φ n) C x → φ n (t ^ j) x = x)
    (w : FreeGroup ι)
    (hw : ∀ i j : ℤ, PresentedGroup.mk R w ≠ PresentedGroup.mk R (s ^ i * t ^ j)) :
    AE (X := Cov φ C) fun n x =>
      ∀ i j : ℤ, cov φ color C n w x ≠ cov φ color C n (s ^ i * t ^ j) x := by
  have hresp := cov_respects hC hR h
  have hfst : ∀ n, Lifts (fun p : Cov φ C n => p.1) := fun n => lifts_fst _ _
  -- the action of `s ^ i * t ^ j`
  have hst : ∀ (n : ℕ) (p : Cov φ C n) (i j : ℤ), cov φ color C n (s ^ i * t ^ j) p =
      (φ n (s ^ i) (φ n (t ^ j) p.1), fun f =>
        (f (orb (φ n) C (φ n (t ^ j) p.1)))⁻¹ * f (orb (φ n) C p.1) * p.2 f) := by
    intro n p i j
    rw [map_mul, Equiv.Perm.mul_apply, cov_upper hC ((upper color C).zpow_mem ht j),
      cov_lower ((side color false).zpow_mem hs i)]
  -- one piece on the first side
  have one₀ : ∀ g ∈ side color false,
      (∀ i j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (s ^ i * t ^ j)) →
      AE (X := Cov φ C) fun n x =>
        ∀ i j : ℤ, cov φ color C n g x ≠ cov φ color C n (s ^ i * t ^ j) x := by
    intro g hg hgs
    have h1 := hb g hg fun i => by simpa using hgs i 0
    refine (h1.comp hfst).mono ?_
    filter_upwards [eventually_ge_atTop 2] with n hn p hp i j hij
    rw [hst, cov_lower hg] at hij
    have h2 : p.2 = fun f => (f (orb (φ n) C (φ n (t ^ j) p.1)))⁻¹ *
        f (orb (φ n) C p.1) * p.2 f := congrArg Prod.snd hij
    have h3 : orb (φ n) C (φ n (t ^ j) p.1) = orb (φ n) C p.1 := by
      refine eq_of_forall_perm hn fun f => ?_
      have h4 := congrFun h2 f
      dsimp only at h4
      exact inv_mul_eq_one.1 (mul_eq_right.1 h4.symm)
    have h5 : φ n g p.1 = φ n (s ^ i) (φ n (t ^ j) p.1) := congrArg Prod.fst hij
    rw [he n p.1 j h3] at h5
    exact hp i h5
  -- one piece on the second side
  have one₁ : ∀ g ∈ upper color C,
      (∀ i j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (s ^ i * t ^ j)) →
      AE (X := Cov φ C) fun n x =>
        ∀ i j : ℤ, cov φ color C n g x ≠ cov φ color C n (s ^ i * t ^ j) x := by
    intro g hg hgs
    by_cases hgc : ∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * t ^ j)
    · refine ((hd g hg hgc).comp hfst).mono ?_
      filter_upwards [eventually_ge_atTop 2] with n hn p hp i j hij
      rw [hst, cov_upper hC hg] at hij
      have h2 : (fun f : Orbits (φ n) C → Equiv.Perm (Fin (n + 1)) =>
          (f (orb (φ n) C (φ n g p.1)))⁻¹ * f (orb (φ n) C p.1) * p.2 f) =
          fun f => (f (orb (φ n) C (φ n (t ^ j) p.1)))⁻¹ *
            f (orb (φ n) C p.1) * p.2 f := congrArg Prod.snd hij
      refine hp j (eq_of_forall_perm hn fun f => ?_)
      have h4 := congrFun h2 f
      dsimp only at h4
      exact inv_injective (mul_right_cancel (mul_right_cancel h4))
    · push Not at hgc
      obtain ⟨c, hc', j, hj⟩ := hgc
      have hj' : PresentedGroup.mk R g = PresentedGroup.mk R (s ^ (0 : ℤ) * c * t ^ j) := by
        rw [zpow_zero, one_mul, hj]
      refine sep_move hresp hj' (one₀ c (hC hc') fun i j' hij => hgs i (j' + j) ?_)
      rw [hj, map_mul (PresentedGroup.mk R) c, hij, ← map_mul, mul_assoc, ← zpow_add]
  -- a shortest product
  have hT : ∀ u v, PresentedGroup.mk R u = PresentedGroup.mk R v →
      Spans R s t w u → Spans R s t w v := by
    intro u v huv hu
    obtain ⟨i, j, hij⟩ := spans_iff.1 hu
    refine spans_iff.2 ⟨i, j, ?_⟩
    rw [hij, map_mul, map_mul, huv, ← map_mul, ← map_mul]
  obtain ⟨L, hL, hTL, hmin⟩ := exists_min_pieces (side_sup_side color C) (Spans R s t w)
    ⟨w, spans_iff.2 ⟨0, 0, by simp⟩⟩
  obtain ⟨i₀, j₀, hij₀⟩ := spans_iff.1 hTL
  refine sep_move hresp hij₀ ?_
  have hv : ∀ i j : ℤ, PresentedGroup.mk R L.prod ≠ PresentedGroup.mk R (s ^ i * t ^ j) := by
    intro i j hij
    apply hw (i₀ + i) (j + j₀)
    rw [hij₀, map_mul, map_mul, hij, ← map_mul, ← map_mul, zpow_add, zpow_add]
    simp only [mul_assoc]
  rcases Nat.lt_or_ge L.length 2 with hlt | two
  · match L, hlt, hL, hv with
    | [], _, _, hv => exact absurd (by simp) (hv 0 0)
    | [g], _, hL, hv =>
      rw [List.prod_singleton] at hv ⊢
      exact (hL g List.mem_cons_self).elim (fun hg => one₀ g hg hv) fun hg => one₁ g hg hv
    | _ :: _ :: _, hlt, _, _ =>
      simp only [List.length_cons] at hlt
      omega
  · have halt := alternating_of_min hL hTL hmin
    have hsep := ae_sep_of_min hC ha hc hT hL hTL hmin two
    obtain ⟨M, g₂, g₁, rfl⟩ := exists_last_two two
    have hlast := alternating_last halt
    have hprod : (M ++ [g₂, g₁]).prod = M.prod * g₂ * g₁ := by simp [mul_assoc]
    -- if the last piece is on the second side, it is not in `C⟨t⟩`
    have hg₁ : AE fun n x => g₁ ∈ upper color C → ∀ j : ℤ,
        orb (φ n) C (φ n g₁ x) ≠ orb (φ n) C (φ n (t ^ j) x) := by
      by_cases hmem : g₁ ∈ upper color C
      · refine (hd g₁ hmem fun c hc' j hj => ?_).mono' fun n x hx _ => hx
        have h1 : Pieces (side color false) (upper color C) (M ++ [g₂ * c]) := by
          intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hL y (by simp [hy])
          · exact (hL g₂ (by simp)).imp (fun h => (side color false).mul_mem h (hC hc'))
              fun h => (upper color C).mul_mem h (Subgroup.mem_sup_right hc')
        have h2 : Spans R s t w (M ++ [g₂ * c]).prod := by
          refine spans_iff.2 ⟨i₀, j + j₀, ?_⟩
          have h3 : (M ++ [g₂ * c]).prod = M.prod * g₂ * c := by simp [mul_assoc]
          rw [hij₀, hprod, h3]
          simp only [map_mul] at hj ⊢
          rw [hj, zpow_add, map_mul]
          simp only [mul_assoc]
        have h4 := hmin _ h1 h2
        simp only [List.length_append, List.length_cons, List.length_nil] at h4
        omega
      · exact AE.of_eventually (Eventually.of_forall fun n x hx => absurd hx hmem)
    refine ((hsep.and hg₁).comp hfst).mono ?_
    filter_upwards [eventually_ge_atTop (2 * (M ++ [g₂, g₁]).length + 2)] with n hn p hp i j hij
    obtain ⟨hp₁, hp₂⟩ := hp
    obtain ⟨x, β⟩ := p
    dsimp only at hp₁ hp₂
    have h1 : (cov φ color C n (M ++ [g₂, g₁]).prod (x, β)).2 = fun f =>
        (f (orb (φ n) C (φ n (t ^ j) x)))⁻¹ * f (orb (φ n) C x) * β f := by
      rw [hij, hst]
    have h2 := letters_eq_pair hC hL halt two hn hp₁ h1
    rw [letters_append] at h2
    by_cases hmem : g₁ ∈ upper color C
    · have hmem₂ : g₂ ∉ upper color C := fun h => hlast.1 h hmem
      rw [letters_cons_neg _ _ hmem₂, letters_cons_pos _ _ hmem, letters_nil] at h2
      have h3 := (List.append_inj' (h2.trans (List.nil_append _).symm) rfl).2
      have h4 := congrArg Prod.fst (List.cons.inj h3).1
      rw [List.prod_nil, map_one, Equiv.Perm.one_apply] at h4
      exact hp₂ hmem j h4
    · have hmem₂ : g₂ ∈ upper color C := hlast.2 hmem
      rw [letters_cons_pos _ _ hmem₂, letters_cons_neg _ _ hmem, letters_nil] at h2
      have h3 := (List.append_inj' (h2.trans (List.nil_append _).symm) rfl).2
      have h6 := congrArg Prod.fst (List.cons.inj (List.cons.inj h3).2).1
      rw [List.prod_singleton] at h6
      have h4 : Sep (orb (φ n) C) (φ n) [g₁] x := by
        have h5 := hp₁
        clear * - h5
        induction M with
        | nil => exact (h5 : _ ∧ Sep (orb (φ n) C) (φ n) [g₁] x).2
        | cons g M ih => exact ih (h5 : _ ∧ Sep (orb (φ n) C) (φ n) (M ++ [g₂, g₁]) x).2
      apply h4.1
      rw [List.prod_nil, map_one, Equiv.Perm.one_apply]
      exact h6

end Main

end HigmanSofic

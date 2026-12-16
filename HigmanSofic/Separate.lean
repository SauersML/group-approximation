/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Compare
public import HigmanSofic.CoverMoves
public import HigmanSofic.Lamplighter
public import HigmanSofic.Stack

/-!
# Separating a subgroup with two generators

Let `s` be a word on the first side and `t` a word on the second side of a cover. The
main statement gives conditions under which, on the cover,

* every word that is not in `⟨s, t⟩` in the group moves almost every point out of its
  `⟨s, t⟩`-orbit;
* every nontrivial word in `s` and `t` moves almost every point;
* which words in `s` and `t` fix a point depends neither on the point nor on the model.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open FreeGroup (of)

namespace HigmanSofic

section Words

variable {S Q : Type} [Group Q]

/-- Deleting letters is the same as giving them the value `1`. -/
theorem lift_filter (keep : S → Prop) [DecidablePred keep] (f : S → Q) (L : List (S × Bool)) :
    FreeGroup.lift (fun s => if keep s then f s else 1) (FreeGroup.mk L) =
      FreeGroup.lift f (FreeGroup.mk (L.filter fun a => decide (keep a.1))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [FreeGroup.lift_mk, FreeGroup.lift_mk] at ih
    rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons, ih]
    by_cases ha : keep a.1
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.prod_cons,
        ite_eq_left ha]
    · rw [List.filter_cons_of_neg (by simpa using ha), ite_eq_right ha]
      cases a.2 <;> simp

theorem side_id_le (b : Bool) : side (fun b : Bool => b) b ≤ Subgroup.zpowers (of b) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, rfl, rfl⟩
  exact Subgroup.mem_zpowers _

end Words

section Main

variable {ι : Type} {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  {φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)}
  {color : ι → Bool} {C : Subgroup (FreeGroup ι)} {R : Set (FreeGroup ι)}
  {ε : FreeGroup Bool →* FreeGroup ι}

/-- The word `w` equals `v * ε e` in the group, for some `e`. -/
def Tail (R : Set (FreeGroup ι)) (ε : FreeGroup Bool →* FreeGroup ι) (w v : FreeGroup ι) : Prop :=
  ∃ e, PresentedGroup.mk R w = PresentedGroup.mk R (v * ε e)

theorem tail_iff {w v : FreeGroup ι} : Tail R ε w v ↔
    ∃ e, PresentedGroup.mk R w = PresentedGroup.mk R (v * ε e) := Iff.rfl

theorem tail_move {Y : ℕ → Type} [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)]
    {ψ : ∀ n, FreeGroup ι →* Equiv.Perm (Y n)} (h : Respects ψ R) {u v : FreeGroup ι}
    {a : FreeGroup Bool} (huv : PresentedGroup.mk R u = PresentedGroup.mk R (v * ε a))
    (hv : AE fun n x => ∀ e, ψ n v x ≠ ψ n (ε e) x) :
    AE fun n x => ∀ e, ψ n u x ≠ ψ n (ε e) x := by
  refine ((h.of_mk_eq huv).and (hv.perm fun n => ψ n (ε a))).mono' fun n x hx e he => ?_
  obtain ⟨h1, h2⟩ := hx
  apply h2 (e * a⁻¹)
  rw [map_mul, Equiv.Perm.mul_apply] at h1
  rw [← h1, he, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Words outside the subgroup move almost every point of the cover out of its orbit. -/
theorem cov_sep_pair (hC : C ≤ side color false)
    (hR : ∀ r ∈ R, r ∈ side color false ∨ r ∈ upper color C) (h : Respects φ R)
    (hε : ∀ b, ε (of b) ∈ side color b)
    (hE₁ : ∀ c ∈ C, PresentedGroup.mk R c ≠ 1 →
      ∀ᶠ n in atTop, ∀ (x : X n) (e : FreeGroup Bool), φ n c x ≠ φ n (ε e) x)
    (hE₂ : ∀ g ∈ side color false,
      (∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of false ^ j))) →
      AE fun n x => ∀ e, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (ε e) x))
    (hE₃ : ∀ g ∈ upper color C,
      (∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of true ^ j))) →
      AE fun n x => ∀ e, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (ε e) x))
    (hE₄ : ∀ (b : Bool) (j : ℤ), j ≠ 0 →
      ∀ᶠ n in atTop, ∀ x : X n, orb (φ n) C (φ n (ε (of b ^ j)) x) ≠ orb (φ n) C x)
    {w : FreeGroup ι} (hw : ∀ e, PresentedGroup.mk R w ≠ PresentedGroup.mk R (ε e)) :
    AE (X := Cov φ C) fun n p => ∀ e, cov φ color C n w p ≠ cov φ color C n (ε e) p := by
  classical
  have hresp := cov_respects hC hR h
  have hfst : ∀ n, Lifts (fun p : Cov φ C n => p.1) := fun n => lifts_fst _ _
  -- a piece either stays away from the orbit, or equals `c * ε a` in the group
  have far : ∀ g, g ∈ side color false ∨ g ∈ upper color C →
      (∀ c ∈ C, ∀ a, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε a)) →
      AE fun n x => ∀ e, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (ε e) x) := by
    intro g hg hga
    exact hg.elim (fun hg => hE₂ g hg fun c hc j => hga c hc _)
      fun hg => hE₃ g hg fun c hc j => hga c hc _
  -- a piece outside `C` moves the class
  have power : ∀ (g : FreeGroup ι) (b : Bool),
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      (∃ c ∈ C, ∃ j : ℤ, PresentedGroup.mk R g = PresentedGroup.mk R (c * ε (of b ^ j))) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x := by
    rintro g b hgC ⟨c, hc, j, hj⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hgC c hc
      rw [hj, zpow_zero, map_one, mul_one]
    refine (h.of_mk_eq hj).mono ?_
    filter_upwards [hE₄ b j hj0] with n hn x hx
    rw [hx, map_mul, Equiv.Perm.mul_apply, orb_act (φ n) hc]
    exact hn x
  have moves₀ : ∀ g ∈ side color false,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x := by
    intro g hg hgC
    by_cases hgs : ∀ c ∈ C, ∀ j : ℤ,
        PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of false ^ j))
    · exact (hE₂ g hg hgs).mono' fun n x hx => by simpa using hx 1
    · push Not at hgs
      exact power g false hgC hgs
  have moves₁ : ∀ g ∈ upper color C,
      (∀ c ∈ C, PresentedGroup.mk R g ≠ PresentedGroup.mk R c) →
      AE fun n x => orb (φ n) C (φ n g x) ≠ orb (φ n) C x := by
    intro g hg hgC
    by_cases hgs : ∀ c ∈ C, ∀ j : ℤ,
        PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of true ^ j))
    · exact (hE₃ g hg hgs).mono' fun n x hx => by simpa using hx 1
    · push Not at hgs
      exact power g true hgC hgs
  -- a shortest product
  have hT : ∀ u v, PresentedGroup.mk R u = PresentedGroup.mk R v →
      Tail R ε w u → Tail R ε w v := by
    intro u v huv hu
    obtain ⟨e, he⟩ := tail_iff.1 hu
    refine tail_iff.2 ⟨e, ?_⟩
    rw [he, map_mul, huv, ← map_mul]
  obtain ⟨L, hL, hTL, hmin⟩ := exists_min_pieces (side_sup_side color C) (Tail R ε w)
    ⟨w, tail_iff.2 ⟨1, by simp⟩⟩
  obtain ⟨e₀, he₀⟩ := tail_iff.1 hTL
  rcases Nat.lt_or_ge L.length 2 with hlt | two
  · match L, hlt, hL, he₀ with
    | [], _, _, he₀ => exact absurd (by simpa using he₀) (hw e₀)
    | [g], _, hL, he₀ =>
      rw [List.prod_singleton] at he₀
      by_cases hg : ∀ c ∈ C, ∀ a, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε a)
      · refine tail_move hresp he₀ (((far g (hL g List.mem_cons_self) hg).comp hfst).mono'
          fun n p hp e he => hp e ?_)
        rw [← cov_fst (color := color) n g p, ← cov_fst (color := color) n (ε e) p, he]
      · push Not at hg
        obtain ⟨c, hc, a, hca⟩ := hg
        have hwc : PresentedGroup.mk R w = PresentedGroup.mk R (c * ε (a * e₀)) := by
          rw [he₀, map_mul, hca, ← map_mul, map_mul ε, mul_assoc]
        have hc1 : PresentedGroup.mk R c ≠ 1 := by
          intro hc1
          apply hw (a * e₀)
          rw [hwc, map_mul, hc1, one_mul]
        refine tail_move hresp hwc (AE.of_eventually ?_)
        filter_upwards [hE₁ c hc hc1] with n hn p e he
        apply hn p.1 e
        rw [← cov_fst (color := color) n c p, ← cov_fst (color := color) n (ε e) p, he]
    | _ :: _ :: _, hlt, _, _ =>
      simp only [List.length_cons] at hlt
      omega
  · refine tail_move hresp he₀ ?_
    have halt := alternating_of_min hL hTL hmin
    have hsep := ae_sep_of_min hC moves₀ moves₁ hT hL hTL hmin two
    obtain ⟨M, g₂, g₁, rfl⟩ := exists_last_two two
    have hlast := alternating_last halt
    have hprod : (M ++ [g₂, g₁]).prod = M.prod * g₂ * g₁ := by simp [mul_assoc]
    -- the last piece leaves the orbit
    have hg₁ : AE fun n x => ∀ e, orb (φ n) C (φ n g₁ x) ≠ orb (φ n) C (φ n (ε e) x) := by
      refine far g₁ (hL g₁ (by simp)) fun c hc a hca => ?_
      have h1 : Pieces (side color false) (upper color C) (M ++ [g₂ * c]) := by
        intro y hy
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hL y (by simp [hy])
        · exact (hL g₂ (by simp)).imp (fun h => (side color false).mul_mem h (hC hc))
            fun h => (upper color C).mul_mem h (Subgroup.mem_sup_right hc)
      have h2 : Tail R ε w (M ++ [g₂ * c]).prod := by
        refine tail_iff.2 ⟨a * e₀, ?_⟩
        have h3 : (M ++ [g₂ * c]).prod = M.prod * g₂ * c := by simp [mul_assoc]
        rw [he₀, hprod, h3]
        simp only [map_mul] at hca ⊢
        rw [hca]
        simp only [mul_assoc]
      have h4 := hmin _ h1 h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h4
      omega
    refine ((hsep.and hg₁).comp hfst).mono ?_
    filter_upwards [eventually_ge_atTop (4 * (M ++ [g₂, g₁]).length)] with n hn p hp e he
    obtain ⟨hp₁, hp₂⟩ := hp
    obtain ⟨x, β⟩ := p
    dsimp only at hp₁ hp₂
    let W := letters (orb (φ n) C) (φ n) (upper color C) (M ++ [g₂, g₁]) x
    let keep : Orbits (φ n) C → Prop := fun s => ∃ a, orb (φ n) C (φ n (ε a) x) = s
    have hred : FreeGroup.IsReduced W := (letters_reduced (orb (φ n) C) (φ n) halt hp₁).1
    have hWlen : W.length ≤ 2 * (M ++ [g₂, g₁]).length := letters_length_le _ _ _ _ _
    -- the value of `W` is the change made by `ε e`
    have hval : ∀ f : Orbits (φ n) C → Equiv.Perm (Fin (n + 1)),
        FreeGroup.lift f (FreeGroup.mk W) =
          (coverAct (orb (φ n) C) (fun b : Bool => b) ((φ n).comp ε) e (x, β)).2 f *
            (β f)⁻¹ := by
      intro f
      have h1 := congrFun (congrArg Prod.snd he) f
      rw [cov, coverAct_prod _ color (φ n) hC (fun c hc x => orb_act (φ n) hc x) _ hL,
        coverAct_comp (orb (φ n) C) color (fun b : Bool => b) (φ n) ε hε e] at h1
      exact eq_mul_inv_of_mul_eq h1
    have hfilter : FreeGroup.mk W =
        FreeGroup.mk (W.filter fun a => decide (keep a.1)) := by
      refine mk_eq_of_lift_eq (n := n) ?_ fun f => ?_
      · have h1 := List.length_filter_le (fun a : Orbits (φ n) C × Bool => decide (keep a.1)) W
        omega
      · rw [← lift_filter keep f W, hval f, hval]
        refine ratio_eq _ _ _ _ _ e x x β β f _ fun a => ?_
        exact (ite_eq_left (⟨a, rfl⟩ : keep (orb (φ n) C (φ n (ε a) x)))).symm
    -- but the class of the last step is a letter of `W` that is deleted
    have hmem : ∃ a ∈ W, ¬ keep a.1 := by
      have hnot : ¬ keep (orb (φ n) C (φ n g₁ x)) := fun ⟨a, ha⟩ => hp₂ a ha.symm
      have hW : W = letters (orb (φ n) C) (φ n) (upper color C) M (φ n [g₂, g₁].prod x) ++
          letters (orb (φ n) C) (φ n) (upper color C) [g₂, g₁] x := letters_append _ _ _ _ _ _
      by_cases hmem : g₁ ∈ upper color C
      · have hmem₂ : g₂ ∉ upper color C := fun h => hlast.1 h hmem
        refine ⟨(orb (φ n) C (φ n g₁ x), false), ?_, hnot⟩
        rw [hW, letters_cons_neg _ _ hmem₂, letters_cons_pos _ _ hmem]
        simp
      · have hmem₂ : g₂ ∈ upper color C := hlast.2 hmem
        refine ⟨(orb (φ n) C (φ n g₁ x), true), ?_, hnot⟩
        rw [hW, letters_cons_pos _ _ hmem₂]
        simp
    have hlt : (W.filter fun a => decide (keep a.1)).length < W.length := by
      obtain ⟨a, ha, hna⟩ := hmem
      refine List.length_filter_lt_length_iff_exists.2 ⟨a, ha, by simpa using hna⟩
    have h5 : (FreeGroup.mk W).toWord = W := by
      rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have h6 : (FreeGroup.mk W).toWord.length ≤
        (W.filter fun a => decide (keep a.1)).length := by
      rw [hfilter]
      exact FreeGroup.norm_mk_le
    rw [h5] at h6
    omega

/-- Nontrivial words in the two generators move almost every point of the cover. -/
theorem cov_pair_moves (hε : ∀ b, ε (of b) ∈ side color b)
    (hE₄ : ∀ (b : Bool) (j : ℤ), j ≠ 0 →
      ∀ᶠ n in atTop, ∀ x : X n, orb (φ n) C (φ n (ε (of b ^ j)) x) ≠ orb (φ n) C x)
    {e : FreeGroup Bool} (he : e ≠ 1) :
    AE (X := Cov φ C) fun n p => cov φ color C n (ε e) p ≠ p := by
  have inj : ∀ {u v : FreeGroup Bool},
      PresentedGroup.mk (∅ : Set (FreeGroup Bool)) u = PresentedGroup.mk ∅ v → u = v := by
    intro u v huv
    have h1 := eq_of_mk_eq_mk (R := (∅ : Set (FreeGroup Bool))) (MonoidHom.id (FreeGroup Bool))
      (fun r hr => absurd hr (Set.notMem_empty r)) huv
    exact h1
  have hmove : ∀ g : FreeGroup Bool,
      g ∈ side (fun b : Bool => b) false ∨ g ∈ side (fun b : Bool => b) true ⊔ ⊥ → g ≠ 1 →
      AE fun n x => orb (φ n) C (((φ n).comp ε) g x) ≠ orb (φ n) C x := by
    intro g hg hg1
    rw [sup_bot_eq] at hg
    have hpow : ∃ (b : Bool) (j : ℤ), of b ^ j = g :=
      hg.elim (fun h => ⟨false, Subgroup.mem_zpowers_iff.1 (side_id_le false h)⟩)
        fun h => ⟨true, Subgroup.mem_zpowers_iff.1 (side_id_le true h)⟩
    obtain ⟨b, j, rfl⟩ := hpow
    have hj : j ≠ 0 := by
      rintro rfl
      exact hg1 (zpow_zero _)
    exact AE.of_eventually (hE₄ b j hj)
  have h1 := cover_moves (fun n => (φ n).comp ε) (fun n => orb (φ n) C)
    (color := fun b : Bool => b) (C := ⊥) (R := ∅) bot_le
    (fun n c hc x => by rw [Subgroup.mem_bot.1 hc, map_one, Equiv.Perm.one_apply])
    (fun r hr => absurd hr (Set.notMem_empty r)) (fun r hr => absurd hr (Set.notMem_empty r))
    (fun g hg hgC => hmove g hg fun hg1 => hgC 1 (Subgroup.one_mem _) (by rw [hg1]))
    (fun g hg hg1 => (hmove g hg fun hg2 => hg1 (by rw [hg2, map_one])).mono'
      fun n x hx hx' => hx (by rw [hx']))
    (w := e) (fun h => he (inj (h.trans (map_one _).symm)))
  refine h1.mono' fun n p hp hp' => hp ?_
  rw [← coverAct_comp (orb (φ n) C) color (fun b : Bool => b) (φ n) ε hε e]
  exact hp'

end Main

section Pair

/-- The words in two letters that fix a chosen point of the cover of the lamplighter. This
is a condition on the word, `K` and `n` only. -/
def LampFixes (K n : ℕ) (e : FreeGroup Bool) : Prop :=
  coverAct (Q := Equiv.Perm (Fin (n + 1))) (fun d : Lamps K => d) (fun b : Bool => b) (lampAct K) e
    ((fun _ => 0, 0), fun _ => 1) = ((fun _ => 0, 0), fun _ => 1)

/-- A sequence of finite sets on which the relators `R` hold almost everywhere, in which the
two words `ε (of false)` and `ε (of true)` generate a subgroup that is separated from the
other words, and with stabilizers in this subgroup that do not depend on the model. -/
structure PairModel (m : ℕ) {ι : Type} (R : Set (FreeGroup ι))
    (ε : FreeGroup Bool →* FreeGroup ι) where
  V : ℕ → Type
  fin : ∀ n, Finite (V n)
  ne : ∀ n, Nonempty (V n)
  ψ : ∀ n, FreeGroup ι →* Equiv.Perm (V n)
  resp : Respects ψ R
  sep : ∀ w, (∀ e, PresentedGroup.mk R w ≠ PresentedGroup.mk R (ε e)) →
    AE fun n x => ∀ e, ψ n w x ≠ ψ n (ε e) x
  moves : ∀ e, e ≠ 1 → AE fun n x => ψ n (ε e) x ≠ x
  stab : ∀ n x e, ψ n (ε e) x = x ↔ LampFixes (m ^ n) n e

attribute [instance] PairModel.fin PairModel.ne

variable {m : ℕ} {ι : Type} {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]

/-- The cover of a model with a map to the lamplighter is a pair model. -/
noncomputable def pairCover (hm : 2 ≤ m) (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n))
    (color : ι → Bool) (C : Subgroup (FreeGroup ι)) {R : Set (FreeGroup ι)}
    (ε : FreeGroup Bool →* FreeGroup ι) (hC : C ≤ side color false)
    (hR : ∀ r ∈ R, r ∈ side color false ∨ r ∈ upper color C) (h : Respects φ R)
    (hε : ∀ b, ε (of b) ∈ side color b)
    (ph : ∀ n, X n → Lamps (m ^ n))
    (ph_act : ∀ n b x, ph n (φ n (ε (of b)) x) = lampAct (m ^ n) (of b) (ph n x))
    (ph_inj : ∀ n e x, ph n (φ n (ε e) x) = ph n x → φ n (ε e) x = x)
    (hE : ∀ n, ∀ c ∈ C, ∀ e x, φ n c x = φ n (ε e) x → φ n c x = x)
    (hE' : ∀ c ∈ C, PresentedGroup.mk R c ≠ 1 → ∀ᶠ n in atTop, ∀ x : X n, φ n c x ≠ x)
    (hE₂ : ∀ g ∈ side color false,
      (∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of false ^ j))) →
      AE fun n x => ∀ e, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (ε e) x))
    (hE₃ : ∀ g ∈ upper color C,
      (∀ c ∈ C, ∀ j : ℤ, PresentedGroup.mk R g ≠ PresentedGroup.mk R (c * ε (of true ^ j))) →
      AE fun n x => ∀ e, orb (φ n) C (φ n g x) ≠ orb (φ n) C (φ n (ε e) x)) :
    PairModel m R ε :=
  have act : ∀ n e x, ph n (φ n (ε e) x) = lampAct (m ^ n) e (ph n x) := fun n e x =>
    equivariant (φ := (φ n).comp ε) (f := ph n) (fun b x => ph_act n b x) e x
  have hcl : ∀ n (e : FreeGroup Bool) (x : X n),
      orb (φ n) C (((φ n).comp ε) e x) = orb (φ n) C x → e ∈ (lampAct (m ^ n)).ker := by
    intro n e x hx
    obtain ⟨c, hc, hcx⟩ := (orb_eq_iff (φ n)).1 hx
    have h1 : φ n c (φ n (ε e) x) = φ n (ε e⁻¹) (φ n (ε e) x) := by
      rw [map_inv, map_inv, ← Equiv.Perm.mul_apply (φ n (ε e))⁻¹, inv_mul_cancel,
        Equiv.Perm.one_apply]
      exact hcx
    have h2 : x = φ n (ε e) x := hcx.symm.trans (hE n c hc _ _ h1)
    refine (MonoidHom.mem_ker).2 (lampAct_eq_one (d := ph n x) ?_)
    rw [← act, ← h2]
  have hN : ∀ n, ∀ e ∈ (lampAct (m ^ n)).ker, ∀ x : X n, ((φ n).comp ε) e x = x := by
    intro n e he x
    refine ph_inj n e x ?_
    rw [act, MonoidHom.mem_ker.1 he, Equiv.Perm.one_apply]
  have hE₄ : ∀ (b : Bool) (j : ℤ), j ≠ 0 →
      ∀ᶠ n in atTop, ∀ x : X n, orb (φ n) C (φ n (ε (of b ^ j)) x) ≠ orb (φ n) C x := by
    intro b j hj
    filter_upwards [eventually_not_dvd hm hj] with n hn x hx
    exact hn (dvd_of_lampAct (MonoidHom.mem_ker.1 (hcl n _ x hx)))
  { V := Cov φ C
    fin := fun n => inferInstance
    ne := fun n => inferInstance
    ψ := cov φ color C
    resp := cov_respects hC hR h
    sep := fun w hw => cov_sep_pair hC hR h hε
      (fun c hc hc1 => (hE' c hc hc1).mono fun n hn x e he => hn x (hE n c hc e x he))
      hE₂ hE₃ hE₄ hw
    moves := fun e he => cov_pair_moves hε hE₄ he
    stab := fun n p e => by
      rw [cov, coverAct_comp (orb (φ n) C) color (fun b : Bool => b) (φ n) ε hε e]
      exact fixed_iff (orb (φ n) C) (fun d : Lamps (m ^ n) => d) (fun b : Bool => b)
        ((φ n).comp ε) (lampAct (m ^ n)) (hcl n) (hN n)
        (fun e d hd => MonoidHom.mem_ker.2 (lampAct_eq_one hd))
        (fun e he d => by rw [MonoidHom.mem_ker.1 he, Equiv.Perm.one_apply]) e p _ }

end Pair

end HigmanSofic

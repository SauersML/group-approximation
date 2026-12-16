/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Grp
public import BltQuestion86.Lamp

/-!
# `G` is LERF

Let `H` be a finitely generated subgroup of `G`. Either `H` meets the centre `M` in a finite group,
or `H` contains every sequence that vanishes below some `k` (`dichotomy`). In both cases an element
outside `H` stays outside `H` modulo the sequences that vanish below some `k`, and the quotient of
`G` by these is LERF, since its form is periodic.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

open Finsupp

/-- If a lamp of `h ∈ H` has nonzero first coordinate, then `H` contains almost all `gg k`. -/
theorem case_two {H : Subgroup G} {s h : G} (hs : s ∈ H) (hs0 : s.i ≠ 0) (hh : h ∈ H)
    (hi : h.i = 0) {a₀ : ℤ} (ha₀ : (h.x a₀).1 ≠ 0) :
    ∃ k₀, ∀ k, k₀ ≤ k → gg k ∈ E.czSub H := by
  classical
  let U : Finset ℤ := h.x.support.filter fun a => (h.x a).1 ≠ 0
  have hU : ∀ a, a ∈ U ↔ (h.x a).1 ≠ 0 := fun a =>
    ⟨fun h' => (Finset.mem_filter.1 h').2, fun h' => Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 fun e => h' (by rw [e]; rfl), h'⟩⟩
  have hne : U.Nonempty := ⟨a₀, (hU a₀).2 ha₀⟩
  have hle : U.min' hne ≤ U.max' hne := U.min'_le _ (U.max'_mem hne)
  refine ⟨max (U.max' hne - U.min' hne).toNat
    (max (2 * h.x.support.sup Int.natAbs) s.i.natAbs), fun k hk => ?_⟩
  have hk1 : (U.max' hne - U.min' hne).toNat ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 * h.x.support.sup Int.natAbs ≤ k :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk3 : s.i.natAbs ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨t, ht⟩ : s.i ∣ ((((U.max' hne - U.min' hne).toNat + 1) * aa k : ℕ) : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      ((dvd_aa (Int.natAbs_pos.2 hs0) hk3).trans (Dvd.intro_left _ rfl)))
  have hu : (s ^ t).i = ((((U.max' hne - U.min' hne).toNat + 1) * aa k : ℕ) : ℤ) := by
    rw [E.zpow_i, smul_eq_mul, ht, mul_comm]
  have hc := core (x := h.x) (D := (U.max' hne - U.min' hne).toNat) (k := k)
    (lo := U.min' hne) (hi := U.max' hne) ((hU _).1 (U.min'_mem hne)) ((hU _).1 (U.max'_mem hne))
    (by omega) (fun a ha => ⟨U.min'_le _ ((hU a).2 ha), U.le_max' _ ((hU a).2 ha)⟩) hk1
    fun a ha b hb => by
      have h1 : a.natAbs ≤ h.x.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
      have h2 : b.natAbs ≤ h.x.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hb
      have h3 := two_mul_lt_aa k
      omega
  have h4 := E.comm_conj hi (s ^ t)
  rw [hu, hc] at h4
  have h5 : s ^ t * h * (s ^ t)⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.zpow_mem hs t) hh) (H.inv_mem (H.zpow_mem hs t))
  change (E.cz (gg k) : G) ∈ H
  rw [← h4]
  exact H.mul_mem (H.mul_mem (H.mul_mem hh h5) (H.inv_mem hh)) (H.inv_mem h5)

/-- The pairs `(x, z)` for which all first coordinates of `x` vanish. -/
def flat : AddSubgroup ((ℤ →₀ VV) × evs) where
  carrier := {w | ∀ a, (w.1 a).1 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {v w} hv hw a => by
    change (v.1 a).1 + (w.1 a).1 = 0
    rw [hv a, hw a, add_zero]
  neg_mem' := fun {v} hv a => by
    change -(v.1 a).1 = 0
    rw [hv a, neg_zero]

theorem mem_flat {w : (ℤ →₀ VV) × evs} : w ∈ flat ↔ ∀ a, (w.1 a).1 = 0 := Iff.rfl

theorem beta_flat {x : ℤ →₀ VV} (hx : ∀ a, (x a).1 = 0) (y : ℤ →₀ VV) : beta ph x y = 0 := by
  rw [beta_eq_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => evs_ext fun l => ?_
  rw [co_ph, hx a, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, map_zero]

theorem Th_mem_flat (s : G) {w : (ℤ →₀ VV) × evs} (hw : w ∈ flat) : E.Th s w ∈ flat := by
  intro a
  rw [E.Th_fst, sh_apply]
  exact hw _

/-- If all first coordinates of the elements of exponent `0` of `H` vanish, then `H` meets `M` in a
finite group. The reason is that these elements form a finitely generated module over `F₂[X]`, with
`X` acting as the sum of conjugation by `s` and by `s⁻¹`; and `X` acts as `2 = 0` on `M`. -/
theorem case_one {H : Subgroup G} (hH : H.FG) {s : G} (hs0 : s.i ≠ 0)
    (hstep : ∀ h ∈ H, ∃ n : ℤ, (h * s ^ (-n)).i = 0) (hs : s ∈ H)
    (h1 : ∀ h ∈ H, h.i = 0 → ∀ a, (h.x a).1 = 0) : Finite (E.czSub H) := by
  obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff H).1 hH
  choose! n hn using hstep
  let r : G → (ℤ →₀ VV) × evs := fun h => ((h * s ^ (-n h)).x, (h * s ^ (-n h)).z)
  let f : ((ℤ →₀ VV) × evs) →ₗ[ZMod 2] ((ℤ →₀ VV) × evs) :=
    (E.Th s + E.Th s⁻¹ : (ℤ →₀ VV) × evs →+ (ℤ →₀ VV) × evs).toZModLinearMap 2
  have hf : ∀ w, f w = E.Th s w + E.Th s⁻¹ w := fun _ => rfl
  let C : AddSubgroup ((ℤ →₀ VV) × evs) :=
    (E.czSub H).map (AddMonoidHom.inr (ℤ →₀ VV) evs)
  have hSS : ∀ h ∈ S, h ∈ H := fun h hh => by rw [← hS]; exact Subgroup.subset_closure hh
  have hfin : Finite C := by
    refine finite_of_stable f (S := r '' S ∪ (fun h => E.Th s (r h)) '' S)
      ((hSf.image _).union (hSf.image _)) C ?_ ?_
    · rintro _ ⟨z, -, rfl⟩
      change E.Th s (0, z) + E.Th s⁻¹ (0, z) = 0
      rw [E.Th_zero_fst, E.Th_zero_fst]
      exact ZModModule.add_self _
    · intro P hP hSP
      let P₁ : AddSubgroup ((ℤ →₀ VV) × evs) := P ⊓ P.comap (E.Th s) ⊓ flat
      have hP1 : ∀ w ∈ P₁, E.Th s w ∈ P₁ := by
        rintro w ⟨⟨h2, h3⟩, h4⟩
        refine ⟨⟨h3, ?_⟩, Th_mem_flat s h4⟩
        have h5 := P.sub_mem (hP _ h3) h2
        rw [hf, E.Th_inv_Th, add_sub_cancel_right] at h5
        exact h5
      have hP2 : ∀ w ∈ P₁, E.Th s⁻¹ w ∈ P₁ := by
        rintro w ⟨⟨h2, h3⟩, h4⟩
        refine ⟨⟨?_, ?_⟩, Th_mem_flat s⁻¹ h4⟩
        · have h5 := P.sub_mem (hP _ h2) h3
          change f w - E.Th s w ∈ P at h5
          rwa [hf, add_sub_cancel_left] at h5
        · change E.Th s (E.Th s⁻¹ w) ∈ P
          rw [E.Th_Th_inv]
          exact h2
      let D : Subgroup G := E.zeroSub P₁ fun v hv w _ => beta_flat hv.2 w.1
      have hD1 : ∀ d ∈ D, s * d * s⁻¹ ∈ D := fun d hd => E.conj_mem_zeroSub hP1 hd
      have hD2 : ∀ d ∈ D, s⁻¹ * d * s ∈ D := fun d hd => by
        have h := E.conj_mem_zeroSub (s := s⁻¹) hP2 hd
        rwa [inv_inv] at h
      have hle : H ≤ adj D s hD1 hD2 := by
        rw [← hS]
        refine (Subgroup.closure_le _).2 fun h hh => ?_
        have hi := hn h (hSS h hh)
        exact mem_adj_of_mul (n h) ⟨hi, ⟨hSP (Or.inl ⟨h, hh, rfl⟩), hSP (Or.inr ⟨h, hh, rfl⟩)⟩,
          h1 _ (H.mul_mem (hSS h hh) (H.zpow_mem hs _)) hi⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨m, hm1, hm2⟩ := hle hz
      have hm : m = 0 := by
        rw [E.mul_i, E.zpow_i, smul_eq_mul, E.cz_i, zero_add] at hm1
        rcases mul_eq_zero.1 hm1 with h | h
        · omega
        · exact absurd h hs0
      rw [hm, neg_zero, zpow_zero, mul_one] at hm2
      exact hm2.1.1
  exact Finite.of_injective
    (fun z : E.czSub H => (⟨((0 : ℤ →₀ VV), z.1), ⟨z.1, z.2, rfl⟩⟩ : C)) fun z w h =>
      Subtype.ext (congrArg (fun c : C => c.1.2) h)

/-- A finitely generated subgroup of `G` meets the centre in a finite group or contains all sequences
that vanish below some `k`. -/
theorem dichotomy {H : Subgroup G} (hH : H.FG) :
    Finite (E.czSub H) ∨ ∃ k, ∀ z, (∀ l < k, co l z = 0) → z ∈ E.czSub H := by
  by_cases h0 : ∀ h ∈ H, h.i = 0
  · left
    have hfin : Finite H := E.finite_of_fg hH h0
    exact Finite.of_injective (fun z : E.czSub H => (⟨E.cz z.1, z.2⟩ : H)) fun z w h =>
      Subtype.ext (congrArg (fun c : H => c.1.z) h)
  have h0' : ∃ h ∈ H, h.i ≠ 0 := by
    by_contra hcon
    exact h0 fun h hh => by_contra fun hi => hcon ⟨h, hh, hi⟩
  obtain ⟨s, hs, hs0, hstep⟩ := exists_step H h0'
  by_cases h1 : ∀ h ∈ H, h.i = 0 → ∀ a, (h.x a).1 = 0
  · exact Or.inl (case_one hH hs0 hstep hs h1)
  · right
    by_contra hcon
    refine h1 fun h hh hi a => by_contra fun ha => hcon ?_
    obtain ⟨k, hk⟩ := case_two hs hs0 hh hi ha
    exact ⟨k, mem_of_steps _ hk⟩

/-- An element outside `H` is outside `H` modulo the sequences that vanish below some `k`. -/
theorem exists_level {H : Subgroup G} (hH : H.FG) {g : G} (hg : g ∉ H) :
    ∃ k, ∀ h ∈ H, ∀ z : evs, (∀ l < k, co l z = 0) → h * E.cz z ≠ g := by
  by_contra hcon
  have hall : ∀ k, ∃ h ∈ H, ∃ z : evs, (∀ l < k, co l z = 0) ∧ h * E.cz z = g := by
    intro k
    by_contra h'
    exact hcon ⟨k, fun h hh z hz e => h' ⟨h, hh, z, hz, e⟩⟩
  obtain ⟨h₀, hh₀, y, -, hy⟩ := hall 0
  have hy' : y ∉ E.czSub H := fun h => hg (by rw [← hy]; exact H.mul_mem hh₀ h)
  have hdiff : ∀ k, ∃ f ∈ E.czSub H, ∀ l < k, co l (y - f) = 0 := by
    intro k
    obtain ⟨h, hh, z, hz, e⟩ := hall k
    refine ⟨y - z, ?_, fun l hl => by rw [sub_sub_cancel]; exact hz l hl⟩
    change (E.cz (y - z) : G) ∈ H
    have e' : (E.cz (y - z) : G) = h₀⁻¹ * h := by
      rw [sub_eq_add_neg, E.cz_add, E.cz_neg, mul_inv_eq_iff_eq_mul, mul_assoc, e, ← hy,
        inv_mul_cancel_left]
    rw [e']
    exact H.mul_mem (H.inv_mem hh₀) hh
  rcases dichotomy hH with hfin | ⟨k, hk⟩
  · have hne : ∀ f : E.czSub H, ∃ l, co l (y - f.1) ≠ 0 := by
      intro f
      by_contra h'
      refine hy' ?_
      have e : y - f.1 = 0 := evs_ext fun l => by
        rw [map_zero]
        exact by_contra fun h2 => h' ⟨l, h2⟩
      rw [sub_eq_zero.1 e]
      exact f.2
    choose L hL using hne
    obtain ⟨b, hb⟩ := (Set.finite_range L).bddAbove
    obtain ⟨f, hf, hf'⟩ := hdiff (b + 1)
    exact hL ⟨f, hf⟩ (hf' _ (Nat.lt_succ_of_le (hb ⟨⟨f, hf⟩, rfl⟩)))
  · obtain ⟨f, hf, hf'⟩ := hdiff k
    have h2 := (E.czSub H).add_mem (hk _ hf') hf
    rw [sub_add_cancel] at h2
    exact hy' h2

/-- The first `k` coordinates. -/
def res (k : ℕ) : evs →+ (Fin k → ZMod 2) :=
  AddMonoidHom.mk' (fun f l => co l f) fun _ _ => rfl

/-- The form of the quotient of `G` by the sequences that vanish below `k`. -/
noncomputable def phk (k : ℕ) (n : ℤ) : VV →+ VV →+ (Fin k → ZMod 2) :=
  (AddMonoidHom.compHom (res k)).comp (ph n)

theorem phk_apply (k : ℕ) (n : ℤ) (v w : VV) : phk k n v w = res k (ph n v w) := rfl

theorem phk_periodic (k : ℕ) (n n' : ℤ) (h : (aa k : ℤ) ∣ n - n') : phk k n = phk k n' := by
  refine AddMonoidHom.ext fun v => AddMonoidHom.ext fun w => funext fun l => ?_
  change co l (ph n v w) = co l (ph n' v w)
  have h1 : (aa (l + 1) : ℤ) ∣ n - n' :=
    (Int.natCast_dvd_natCast.2 (aa_dvd (Nat.succ_le_of_lt l.2))).trans h
  have h2 : (aa (l + 1) : ℤ) ∣ -n - -n' := by
    obtain ⟨c, hc⟩ := h1
    exact ⟨-c, by linear_combination -hc⟩
  rw [co_ph, co_ph, bb_congr h1, th_congr h2]

/-- `G` is LERF. -/
theorem isLERF_G : IsLERF G := by
  intro H hH g hg
  obtain ⟨k, hk⟩ := exists_level hH hg
  let μ : G →* E (phk k) := E.map (AddMonoidHom.id ℤ) (AddMonoidHom.id VV) (res k)
    fun _ _ _ => rfl
  have hL : IsLERF (E (phk k)) := isLERF_of_periodic (phk k) (phk_periodic k)
  have hgk : μ g ∉ H.map μ := by
    rintro ⟨h, hh, e⟩
    have hx : push (AddMonoidHom.id ℤ) (AddMonoidHom.id VV) h.x =
        push (AddMonoidHom.id ℤ) (AddMonoidHom.id VV) g.x := congrArg E.x e
    rw [push_id_id, push_id_id] at hx
    have hz : res k h.z = res k g.z := congrArg E.z e
    have hi := congrArg E.i e
    change h.i = g.i at hi
    refine hk h hh (g.z - h.z) (fun l hl => ?_) ?_
    · rw [map_sub, sub_eq_zero]
      exact (congrFun hz ⟨l, hl⟩).symm
    · rw [E.mul_cz, add_sub_cancel]
      exact E.ext hx rfl hi
  obtain ⟨K, hK, hHK, hgK⟩ := hL (H.map μ) (fg_map μ hH) (μ g) hgk
  have hfin : Finite (E (phk k) ⧸ K) := Subgroup.finiteIndex_iff_finite_quotient.1 hK
  refine ⟨K.comap μ, finiteIndex_of_map _ (fun p => (μ p : E (phk k) ⧸ K)) fun p q h => ?_,
    Subgroup.map_le_iff_le_comap.1 hHK, hgK⟩
  have h1 := QuotientGroup.eq.1 h
  rw [Subgroup.mem_comap, map_mul, map_inv]
  exact h1

end BltQuestion86

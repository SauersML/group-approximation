/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Ext
public import BltQuestion86.Sep
public import BltQuestion86.Poly

/-!
# LERF for groups with a periodic form

`E φ` with `I = ℤ`, `V` a finite `F₂`-space and `M` finite is LERF when `φ` is periodic. For `M = 0`
this is a lamplighter group; the general case is a finite extension of a subgroup of that one.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

variable {V M : Type} [AddCommGroup V] [AddCommGroup M]

/-- Separation of shift invariant subgroups of the lamps. -/
theorem exists_lamp_quotient [Module (ZMod 2) V] [Finite V] {m : ℤ} (hm : m ≠ 0)
    (N : AddSubgroup (ℤ →₀ V)) (h1 : ∀ x ∈ N, sh m x ∈ N) (h2 : ∀ x ∈ N, sh (-m) x ∈ N)
    {y : ℤ →₀ V} (hy : y ∉ N) :
    ∃ N' : AddSubgroup (ℤ →₀ V), N ≤ N' ∧ (∀ x ∈ N', sh m x ∈ N') ∧
      (∀ x ∈ N', sh (-m) x ∈ N') ∧ y ∉ N' ∧ Finite ((ℤ →₀ V) ⧸ N') := by
  let f : (ℤ →₀ V) →ₗ[ZMod 2] (ℤ →₀ V) :=
    (sh m + sh (-m) : (ℤ →₀ V) →+ (ℤ →₀ V)).toZModLinearMap 2
  have hf : ∀ x, f x = sh m x + sh (-m) x := fun _ => rfl
  have hinv : ∀ x : ℤ →₀ V, sh (-m) (sh m x) = x := fun x => by
    rw [sh_sh, neg_add_cancel, sh_zero]
  have hinv' : ∀ x : ℤ →₀ V, sh m (sh (-m) x) = x := fun x => by
    rw [sh_sh, add_neg_cancel, sh_zero]
  let S : Set (ℤ →₀ V) := (fun q : ℤ × V => Finsupp.single q.1 q.2) ''
    (Set.Ico (0 : ℤ) (2 * m.natAbs) ×ˢ Set.univ)
  have hS : S.Finite := ((Set.finite_Ico _ _).prod Set.finite_univ).image _
  have hgen : ∀ P : AddSubgroup (ℤ →₀ V), (∀ x ∈ P, f x ∈ P) → S ⊆ P → P = ⊤ := by
    intro P hP hSP
    -- the recursion `T² = f T - 1`, for either sign of `m`
    have hrec : ∀ (a : ℤ) (v : V), Finsupp.single (a + m.natAbs) v ∈ P →
        (Finsupp.single a v ∈ P ↔ Finsupp.single (a + 2 * m.natAbs) v ∈ P) := by
      intro a v h
      have h3 := hP _ h
      have e : f (Finsupp.single (a + m.natAbs) v) =
          Finsupp.single a v + Finsupp.single (a + 2 * m.natAbs) v := by
        rw [hf, sh_single, sh_single]
        rcases le_total 0 m with h0 | h0
        · rw [add_comm (Finsupp.single a v)]
          congr 2 <;> omega
        · congr 2 <;> omega
      rw [e] at h3
      constructor
      · intro h4
        have := P.sub_mem h3 h4
        rwa [add_sub_cancel_left] at this
      · intro h4
        have := P.sub_mem h3 h4
        rwa [add_sub_cancel_right] at this
    have hpos : 0 < m.natAbs := Int.natAbs_pos.2 hm
    have hall : ∀ n : ℕ, ∀ a : ℤ, -(n : ℤ) ≤ a → a < 2 * m.natAbs + n → ∀ v : V,
        Finsupp.single a v ∈ P := by
      intro n
      induction n with
      | zero =>
        intro a h3 h4 v
        have h5 : (0 : ℤ) ≤ a := by omega
        have h6 : a < 2 * m.natAbs := by omega
        exact hSP ⟨(a, v), ⟨⟨h5, h6⟩, Set.mem_univ _⟩, rfl⟩
      | succ n ih =>
        intro a h3 h4 v
        push_cast at h3 h4
        by_cases h5 : a = 2 * m.natAbs + n
        · have h6 := (hrec (n : ℤ) v (ih _ (by omega) (by omega) v)).1
            (ih _ (by omega) (by omega) v)
          have e : a = (n : ℤ) + 2 * m.natAbs := by omega
          rwa [e]
        · by_cases h6 : a = -((n : ℤ) + 1)
          · exact (hrec a v (ih _ (by omega) (by omega) v)).2 (ih _ (by omega) (by omega) v)
          · exact ih a (by omega) (by omega) v
    refine eq_top_iff.2 fun x _ => ?_
    induction x using Finsupp.induction_linear with
    | zero => exact P.zero_mem
    | add f g hf hg => exact P.add_mem (hf trivial) (hg trivial)
    | single a v => exact hall a.natAbs a (by omega) (by omega) v
  obtain ⟨P, hNP, hP, hyP, hfin⟩ := exists_finite_quotient f hS hgen N
    (fun x hx => N.add_mem (h1 x hx) (h2 x hx)) hy
  refine ⟨P ⊓ P.comap (sh m), fun x hx => ⟨hNP hx, hNP (h1 x hx)⟩, fun x hx => ⟨hx.2, ?_⟩,
    fun x hx => ⟨?_, ?_⟩, fun h => hyP h.1, ?_⟩
  · have h3 := P.sub_mem (hP _ hx.2) hx.1
    rw [hf, hinv, add_sub_cancel_right] at h3
    exact h3
  · have h3 := P.sub_mem (hP _ hx.1) hx.2
    change f x - sh m x ∈ P at h3
    rwa [hf, add_sub_cancel_left] at h3
  · change sh m (sh (-m) x) ∈ P
    rw [hinv']
    exact hx.1
  · refine Finite.of_injective (fun c : (ℤ →₀ V) ⧸ (P ⊓ P.comap (sh m)) =>
      (((c.out : ℤ →₀ V) : (ℤ →₀ V) ⧸ P), ((sh m c.out : ℤ →₀ V) : (ℤ →₀ V) ⧸ P)))
      fun c d hcd => ?_
    rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' d]
    obtain ⟨h3, h4⟩ := Prod.mk.inj hcd
    refine QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 h3, ?_⟩
    change sh m (-c.out + d.out) ∈ P
    rw [map_add, map_neg]
    exact QuotientAddGroup.eq.1 h4

/-- An element whose exponent is not a multiple of the exponents of `H` is separated from `H`. -/
theorem separate_exponent {φ : ℤ → V →+ V →+ M} (H : Subgroup (E φ)) {s g : E φ} (hs0 : s.i ≠ 0)
    (hstep : ∀ h ∈ H, ∃ n : ℤ, (h * s ^ (-n)).i = 0) (hg : ¬ ∃ n : ℤ, (g * s ^ (-n)).i = 0) :
    ∃ K : Subgroup (E φ), K.FiniteIndex ∧ H ≤ K ∧ g ∉ K := by
  haveI : NeZero s.i.natAbs := ⟨Int.natAbs_ne_zero.2 hs0⟩
  haveI : Finite (Multiplicative (ZMod s.i.natAbs)) :=
    inferInstanceAs (Finite (ZMod s.i.natAbs))
  refine sep_finite ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod s.i.natAbs))).comp
    (E.iHom φ)) H g fun h hh e => hg ?_
  obtain ⟨n, hn⟩ := hstep h hh
  have e' : ((h.i : ℤ) : ZMod s.i.natAbs) = ((g.i : ℤ) : ZMod s.i.natAbs) :=
    congrArg Multiplicative.toAdd e
  obtain ⟨c, hc⟩ := Int.natAbs_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e')
  refine ⟨n + c, ?_⟩
  rw [E.mul_i, E.zpow_i, smul_eq_mul] at hn ⊢
  linear_combination hn + hc

/-- Two different elements stay different modulo all large `n`. -/
theorem eventually_map_ne [Subsingleton M] {φ : ℤ → V →+ V →+ M} {p q : E φ} (h : p ≠ q) :
    ∃ B : ℕ, ∀ n : ℕ, B < n →
      (Finsupp.mapDomain (Int.castAddHom (ZMod n)) p.x, (p.i : ZMod n)) ≠
        (Finsupp.mapDomain (Int.castAddHom (ZMod n)) q.x, (q.i : ZMod n)) := by
  classical
  have small : ∀ (n : ℕ) (a b : ℤ), (b - a).natAbs < n → (a : ZMod n) = (b : ZMod n) →
      a = b := by
    intro n a b h1 h2
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [Int.abs_eq_natAbs]; omega)
    omega
  by_cases hi : p.i = q.i
  · have hx : p.x ≠ q.x := fun hx => h (E.ext hx (Subsingleton.elim _ _) hi)
    let R : Finset ℤ := p.x.support ∪ q.x.support
    refine ⟨2 * R.sup Int.natAbs, fun n hn e => hx ?_⟩
    have hinj : Set.InjOn (Int.castAddHom (ZMod n)) (R : Set ℤ) := by
      intro a ha b hb hab
      have h1 : a.natAbs ≤ R.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
      have h2 : b.natAbs ≤ R.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hb
      exact small n a b (by omega) hab
    exact Finsupp.mapDomain_injOn (R : Set ℤ) hinj
      (Finset.coe_subset.2 Finset.subset_union_left)
      (Finset.coe_subset.2 Finset.subset_union_right) (Prod.mk.inj e).1
  · exact ⟨(q.i - p.i).natAbs, fun n hn e => hi (small n _ _ hn (Prod.mk.inj e).2)⟩

/-- Finite subgroups are separated from the elements outside. -/
theorem separate_finite [Finite V] [Subsingleton M] {φ : ℤ → V →+ V →+ M} (H : Subgroup (E φ))
    (hH : Finite H) {g : E φ} (hg : g ∉ H) :
    ∃ K : Subgroup (E φ), K.FiniteIndex ∧ H ≤ K ∧ g ∉ K := by
  choose B hB using fun h : H => eventually_map_ne (p := h.1) (q := g) fun e => hg (e ▸ h.2)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  let red : E φ →* E (fun _ : ZMod (b + 1) => (0 : V →+ V →+ M)) :=
    E.map (Int.castAddHom (ZMod (b + 1))) (AddMonoidHom.id V) (AddMonoidHom.id M)
      fun _ _ _ => Subsingleton.elim _ _
  have hfin : Finite (E (fun _ : ZMod (b + 1) => (0 : V →+ V →+ M))) := E.finite_E
  refine sep_finite red H g fun h hh e => hB ⟨h, hh⟩ (b + 1) (Nat.lt_succ_of_le (hb ⟨_, rfl⟩)) ?_
  have h1 : push (Int.castAddHom (ZMod (b + 1))) (AddMonoidHom.id V) h.x =
      push (Int.castAddHom (ZMod (b + 1))) (AddMonoidHom.id V) g.x := congrArg E.x e
  rw [push_id, push_id] at h1
  exact Prod.ext h1 (congrArg E.i e)

/-- The lamplighter groups over finite `F₂`-spaces are LERF. -/
theorem isLERF_lamp [Module (ZMod 2) V] [Finite V] [Subsingleton M] [Module (ZMod 2) M]
    (φ : ℤ → V →+ V →+ M) : IsLERF (E φ) := by
  intro H hH g hg
  by_cases h0 : ∀ h ∈ H, h.i = 0
  · exact separate_finite H (E.finite_of_fg hH h0) hg
  have h0' : ∃ h ∈ H, h.i ≠ 0 := by
    by_contra hcon
    exact h0 fun h hh => by_contra fun hi => hcon ⟨h, hh, hi⟩
  obtain ⟨s, hs, hs0, hstep⟩ := exists_step H h0'
  by_cases hgs : ∃ n : ℤ, (g * s ^ (-n)).i = 0
  swap
  · exact separate_exponent H hs0 hstep hgs
  obtain ⟨j, hj⟩ := hgs
  have hmem : ∀ (K : Subgroup (E φ)) {p : E φ}, p.i = 0 → ((⟨p.x, 0, 0⟩ : E φ) ∈ K ↔ p ∈ K) := by
    intro K p hp
    have e : (⟨p.x, 0, 0⟩ : E φ) = p := E.ext rfl (Subsingleton.elim _ _) hp.symm
    rw [e]
  let N : AddSubgroup (ℤ →₀ V) :=
    { carrier := {x | (⟨x, 0, 0⟩ : E φ) ∈ H}
      zero_mem' := H.one_mem
      add_mem' := fun {x y} hx hy => by
        have h := H.mul_mem hx hy
        rw [E.mk_mul_mk] at h
        exact (hmem H (p := ⟨x + y, 0 + 0 + beta φ x y, 0⟩) rfl).2 h
      neg_mem' := fun {x} hx => by
        have h := H.inv_mem hx
        rw [E.mk_inv] at h
        exact (hmem H (p := ⟨-x, -0 + beta φ x x, 0⟩) rfl).2 h }
  have hconj : ∀ u ∈ H, ∀ x ∈ N, sh u.i x ∈ N := by
    intro u hu x hx
    have h := H.mul_mem (H.mul_mem hu hx) (H.inv_mem hu)
    rw [E.conj_eq u (q := (⟨x, 0, 0⟩ : E φ)) rfl] at h
    exact (hmem H (p := ⟨sh u.i x, _, 0⟩) rfl).2 h
  have hyN : (g * s ^ (-j)).x ∉ N := fun h => by
    have h1 := H.mul_mem ((hmem H hj).1 h) (H.zpow_mem hs j)
    rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h1
    exact hg h1
  obtain ⟨N', hNN', h1, h2, hy', hfin⟩ := exists_lamp_quotient hs0 N (hconj s hs)
    (hconj s⁻¹ (H.inv_mem hs)) hyN
  let D : Subgroup (E φ) := E.zeroSub (N'.comap (AddMonoidHom.fst (ℤ →₀ V) M))
    fun _ _ _ _ => Subsingleton.elim _ _
  have hD1 : ∀ d ∈ D, s * d * s⁻¹ ∈ D := fun d hd =>
    E.conj_mem_zeroSub (fun w hw => h1 w.1 hw) hd
  have hD2 : ∀ d ∈ D, s⁻¹ * d * s ∈ D := fun d hd => by
    have h := E.conj_mem_zeroSub (s := s⁻¹) (fun w hw => h2 w.1 hw) hd
    rwa [inv_inv] at h
  haveI : NeZero s.i.natAbs := ⟨Int.natAbs_ne_zero.2 hs0⟩
  have hdiv : ∀ p : E φ, (p * s ^ (-(p.i / s.i))).i = p.i % s.i := fun p => by
    rw [E.mul_i, E.zpow_i, smul_eq_mul, Int.emod_def]
    ring
  refine ⟨adj D s hD1 hD2, finiteIndex_of_map _ (fun p : E φ => ((p.i : ZMod s.i.natAbs),
    ((sh (-(p.i % s.i)) (p * s ^ (-(p.i / s.i))).x : ℤ →₀ V) : (ℤ →₀ V) ⧸ N'))) fun p q hpq => ?_,
    fun h hh => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := Prod.mk.inj hpq
    have h5 : p.i % s.i = q.i % s.i := by
      have h6 := Int.natAbs_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3)
      exact Int.modEq_iff_dvd.2 h6
    have h7 := QuotientAddGroup.eq.1 h4
    have h8 : (p * s ^ (-(p.i / s.i)))⁻¹ * (q * s ^ (-(q.i / s.i))) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [E.mul_i, E.inv_i, hdiv, hdiv, h5, neg_add_cancel]
      · change ((p * s ^ (-(p.i / s.i)))⁻¹ * (q * s ^ (-(q.i / s.i)))).x ∈ N'
        rw [E.mul_x, E.inv_x, E.inv_i, hdiv]
        rw [← h5] at h7
        exact h7
    have e : p⁻¹ * q = s ^ (-(p.i / s.i)) * ((p * s ^ (-(p.i / s.i)))⁻¹ *
        (q * s ^ (-(q.i / s.i)))) * s ^ (q.i / s.i) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ self_mem_adj _)
      (le_adj h8)) (Subgroup.zpow_mem _ self_mem_adj _)
  · obtain ⟨n, hn⟩ := hstep h hh
    exact mem_adj_of_mul n ⟨hn, hNN' ((hmem H hn).2 (H.mul_mem hh (H.zpow_mem hs _)))⟩
  · rintro ⟨n, hn1, hn2⟩
    have e : n = j := by
      rw [E.mul_i, E.zpow_i, smul_eq_mul] at hn1 hj
      have h3 : (n - j) * s.i = 0 := by linear_combination hj - hn1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · omega
      · exact absurd h4 hs0
    rw [e] at hn2
    exact hy' hn2

/-- `E φ` is LERF if `V`, `M` are finite and `φ` is periodic. -/
theorem isLERF_of_periodic [Module (ZMod 2) V] [Finite V] [Finite M] (φ : ℤ → V →+ V →+ M)
    {N : ℕ} [NeZero N] (hφ : ∀ n n' : ℤ, (N : ℤ) ∣ n - n' → φ n = φ n') : IsLERF (E φ) := by
  let φ' : ZMod N → V →+ V →+ M := fun c => φ ((c.val : ℕ) : ℤ)
  let μ : E φ →* E φ' := E.map (Int.castAddHom (ZMod N)) (AddMonoidHom.id V) (AddMonoidHom.id M)
    fun n v w => by
      have h : φ ((((n : ℤ) : ZMod N).val : ℕ) : ℤ) = φ n :=
        hφ _ _ ⟨-(n / N), by rw [ZMod.val_intCast, Int.emod_def]; ring⟩
      change φ ((((n : ℤ) : ZMod N).val : ℕ) : ℤ) v w = φ n v w
      rw [h]
  let κ : E φ →* E (fun _ : ℤ => (0 : V →+ V →+ PUnit)) :=
    E.map (AddMonoidHom.id ℤ) (AddMonoidHom.id V) 0 fun _ _ _ => rfl
  have hfin : Finite (E φ') := E.finite_E
  refine IsLERF.of_finiteIndex μ.ker (finiteIndex_of_map _ μ fun p q h => ?_)
    (IsLERF.of_injective (κ.comp μ.ker.subtype) (fun p q h => ?_) (isLERF_lamp _))
  · rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  · have hz : ∀ p : μ.ker, p.1.z = 0 := fun p => congrArg E.z (MonoidHom.mem_ker.1 p.2)
    have hx : push (AddMonoidHom.id ℤ) (AddMonoidHom.id V) p.1.x =
        push (AddMonoidHom.id ℤ) (AddMonoidHom.id V) q.1.x := congrArg E.x h
    have hi : p.1.i = q.1.i := congrArg E.i h
    rw [push_id_id, push_id_id] at hx
    exact Subtype.ext (E.ext hx ((hz p).trans (hz q).symm) hi)

end BltQuestion86

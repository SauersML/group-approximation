/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Window
public import FiniteRangeExclusion.Tasep.CutOff
public import FiniteRangeExclusion.Donsker.TasepHeight
public import FiniteRangeExclusion.Bridge.Finite

/-!
# The TASEP height rarely grows much faster than `t / 2`

`height_upper`: if the height varies by at most `D` within distance `6 h` of `x`, then the height at
`x` rarely grows by `2 k` in a time a little less than `4 k`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

/-- The number of particles in `[v, w)`. -/
def parts (η : Config) (v w : ℤ) : ℕ := ((Finset.Ico v w).filter fun u => η u = true).card

/-- The number of holes in `[v, w)`. -/
def holes (η : Config) (v w : ℤ) : ℕ := ((Finset.Ico v w).filter fun u => η u = false).card

theorem parts_add_holes (η : Config) {v w : ℤ} (h : v ≤ w) :
    (parts η v w : ℤ) + holes η v w = w - v := by
  have e : parts η v w + holes η v w = (Finset.Ico v w).card := by
    unfold parts holes
    rw [← card_filter_add_card_filter_not (s := Finset.Ico v w) (fun u => η u = true)]
    congr 2
    refine filter_congr fun u _ => ?_
    simp
  rw [Int.card_Ico] at e
  omega

theorem parts_split (η : Config) {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) :
    parts η u w = parts η u v + parts η v w := by
  unfold parts
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive u v w)

theorem holes_split (η : Config) {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) :
    holes η u w = holes η u v + holes η v w := by
  unfold holes
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive u v w)

theorem parts_le (η : Config) {v w : ℤ} (h : v ≤ w) : (parts η v w : ℤ) ≤ w - v := by
  have := parts_add_holes η h
  omega

theorem parts_succ (η : Config) {v w : ℤ} (h : v ≤ w) :
    parts η v (w + 1) = parts η v w + if η w = true then 1 else 0 := by
  rw [parts_split η h (by omega : w ≤ w + 1)]
  have e : Finset.Ico w (w + 1) = {w} := by
    ext u
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  unfold parts
  rw [e, filter_singleton]
  split_ifs <;> simp

theorem holes_succ (η : Config) {v w : ℤ} (h : v ≤ w) :
    holes η v (w + 1) = holes η v w + if η w = false then 1 else 0 := by
  rw [holes_split η h (by omega : w ≤ w + 1)]
  have e : Finset.Ico w (w + 1) = {w} := by
    ext u
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  unfold holes
  rw [e, filter_singleton]
  split_ifs <;> simp

/-- The height difference counts holes minus particles. -/
theorem heightAt_sub (a : ℤ) (S : Config × ℤ) {v w : ℤ} (h : v ≤ w) :
    heightAt a S w - heightAt a S v = (holes S.1 v w : ℤ) - parts S.1 v w := by
  induction w, h using Int.le_induction with
  | base => simp [holes, parts]
  | succ w h ih =>
    rw [heightAt_succ, holes_succ _ h, parts_succ _ h]
    unfold stepOf
    cases S.1 w <;> simp <;> omega

/-- The particle with exactly `k` particles from it to `x`. -/
theorem exists_kth (η : Config) {x : ℤ} {k : ℕ} (hk : 0 < k)
    (ex : ∃ y < x, parts η y x = k) :
    ∃ y < x, parts η y x = k ∧ η y = true := by
  classical
  obtain ⟨y, hy, hb⟩ := Int.exists_greatest_of_bdd (P := fun y => y < x ∧ parts η y x = k)
    ⟨x, fun z hz => hz.1.le⟩ ex
  refine ⟨y, hy.1, hy.2, ?_⟩
  by_contra c
  rw [Bool.not_eq_true] at c
  have e : parts η y x = parts η (y + 1) x := by
    have e1 : parts η y (y + 1) = 0 := by
      rw [parts_succ η le_rfl, if_neg (by simp [c])]
      simp [parts]
    rw [parts_split η (by omega : y ≤ y + 1) (by omega : y + 1 ≤ x), e1, zero_add]
  have lt : y + 1 < x := by
    rcases eq_or_lt_of_le (show y + 1 ≤ x by omega) with h | h
    · rw [h] at e
      have : parts η x x = 0 := by simp [parts]
      omega
    · exact h
  have := hb (y + 1) ⟨lt, by rw [← e]; exact hy.2⟩
  omega

/-- A site which holds the hole number `i + 1`, between two sites. -/
theorem exists_hole (η : Config) {y0 u v : ℤ} (h0 : y0 ≤ u) (huv : u ≤ v) {i : ℕ}
    (hu : holes η y0 u ≤ i) (hv : i < holes η y0 v) :
    ∃ w, u ≤ w ∧ w < v ∧ holes η y0 w = i ∧ η w = false := by
  classical
  obtain ⟨w, hw, hb⟩ := Int.exists_greatest_of_bdd
    (P := fun w => u ≤ w ∧ w ≤ v ∧ holes η y0 w ≤ i) ⟨v, fun z hz => hz.2.1⟩
    ⟨u, le_rfl, huv, hu⟩
  have lt : w < v := by
    rcases eq_or_lt_of_le hw.2.1 with h | h
    · have := hw.2.2
      rw [h] at this
      omega
    · exact h
  have next : i < holes η y0 (w + 1) := by
    by_contra c
    have := hb (w + 1) ⟨by omega, by omega, not_lt.1 c⟩
    omega
  rw [holes_succ η (h0.trans hw.1)] at next
  have := hw.2.2
  by_cases c : η w = false
  · rw [if_pos c] at next
    exact ⟨w, hw.1, lt, by omega, c⟩
  · rw [if_neg c] at next
    omega

/-- **The height rarely grows much faster than `t / 2`.** -/
theorem height_upper (η : Config) (a x : ℤ) {h D k : ℕ} {T e s X θ t : ℝ} (ht : 0 ≤ t)
    (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 8) (hX : 0 ≤ X) (hbox : ((k : ℝ) + 2 * h) + (k + 2 * h) ≤ T ^ 3)
    (hD : D + 1 ≤ 2 * h) (hk : 6 * h ≤ k) (ex : ∃ y < x, parts η y x = k)
    (data : ∀ w : ℤ, |w - x| ≤ 6 * h →
      |heightAt a (η, 0) w - heightAt a (η, 0) x| ≤ D)
    (gain : 11 * e ^ 2 * ((k + 2 * h) + (k + 2 * h)) + 2 * (s * T)
      ≤ 4 * e * (2 * h - D - 1) - 4 * (1 / T) * (4 * h + D + 1) - 2 * X)
    (time : t < 4 * k - 2 * D - 2 - s * T - 4 * (1 / T) * (4 * h + D + 1) - 2 * X) :
    (clockLaw ℤ).real
        {ω | heightAt a (η, 0) x + 2 * k ≤ heightAt a (full jumpOne t ω η) x}
      ≤ Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * X) / 2 + 16 * (3 * h : ℕ) * θ ^ 2) := by
  have h0 : 0 < h := by omega
  have k0 : 0 < k := by omega
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨y0, y0x, cnt, occ0⟩ := exists_kth η k0 ex
  set z : ℤ := x + 6 * h with hz
  set η' : Config := cutLeft η z with hη'
  have same : ∀ u < z, η' u = η u := fun u hu => by
    rw [hη']
    exact if_pos hu
  have psame : ∀ v w : ℤ, w ≤ z → parts η' v w = parts η v w := by
    intro v w hw
    unfold parts
    congr 1
    refine filter_congr fun u hu => ?_
    rw [same u (lt_of_lt_of_le (Finset.mem_Ico.1 hu).2 hw)]
  have far : y0 ≤ x - 6 * h := by
    by_contra c
    have := parts_le η y0x.le
    omega
  -- the particles
  set R : ℕ := parts η x z with hR
  set U : Finset ℤ := (Finset.Ico y0 z).filter fun u => η u = true with hU
  have Ucard : U.card = k + R := by
    change parts η y0 z = k + R
    rw [parts_split η y0x.le (by omega : x ≤ z), cnt]
  set n : ℕ := k + R - 1 with hn
  have Un : U.card = n + 1 := by omega
  set y : Fin (n + 1) → ℤ := fun i => U.orderEmbOfFin Un (Fin.rev i) with hy
  have ya : StrictAnti y := fun i j hij =>
    (U.orderEmbOfFin Un).strictMono (Fin.rev_lt_rev.2 hij)
  have ymem : ∀ i, y i ∈ U := fun i => orderEmbOfFin_mem _ _ _
  have ysur : ∀ u ∈ U, ∃ i, y i = u := by
    intro u hu
    have : u ∈ Set.range (U.orderEmbOfFin Un) := by
      rw [range_orderEmbOfFin]
      exact hu
    obtain ⟨i, hi⟩ := this
    exact ⟨Fin.rev i, by simp only [hy]; rw [Fin.rev_rev, hi]⟩
  have y0U : y0 ∈ U := by
    rw [hU, mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, by omega⟩, occ0⟩
  have last : y (Fin.last n) = y0 := by
    obtain ⟨i, hi⟩ := ysur y0 y0U
    refine le_antisymm ?_ ?_
    · rw [← hi]
      exact ya.antitone (Fin.le_last i)
    · have := ymem (Fin.last n)
      rw [hU, mem_filter, Finset.mem_Ico] at this
      exact this.1.1
  have tagged : Bridge.Tagged y η' := by
    refine ⟨ya, fun u hu => ?_⟩
    rw [last] at hu
    constructor
    · intro c
      have uz : u < z := by
        by_contra d
        rw [hη'] at c
        unfold cutLeft at c
        rw [if_neg d] at c
        exact Bool.false_ne_true c
      rw [same u uz] at c
      exact ysur u (by rw [hU, mem_filter, Finset.mem_Ico]; exact ⟨⟨hu, uz⟩, c⟩)
    · rintro ⟨i, rfl⟩
      have := ymem i
      rw [hU, mem_filter, Finset.mem_Ico] at this
      rw [same _ this.1.2]
      exact this.2
  set m : ℕ := (x - y0).toNat with hm
  have mx : y0 + (m : ℤ) = x := by omega
  set B : Set (Fin (n + 1) → ℤ) := {p | p (Fin.last n) < y (Fin.last n) + m} with hB
  obtain ⟨Xp, mX, law, ae⟩ := Bridge.tasep_law ya tagged ht B
  set H : ℕ := holes η y0 x with hH
  have mH : m = H + k := by
    have := parts_add_holes η y0x.le
    omega
  have nR : n + 1 = R + k := by omega
  -- the flux
  set b' : ℤ := leftPart (heightAt a (η, 0)) z 0 with hb'
  have incl : ∀ᵐ ω ∂(clockLaw ℤ),
      ω ∈ {ω | heightAt a (η, 0) x + 2 * k ≤ heightAt a (full jumpOne t ω η) x}
        → ω ∈ (Xp ⁻¹' B)ᶜ := by
    filter_upwards [ae_envelope ht η a z, ae] with ω env tc hω
    intro inB
    have le : heightAt a (full jumpOne t ω η) x ≤ heightAt b' (full jumpOne t ω η') x := by
      rw [env x]
      exact min_le_left _ _
    have start : heightAt b' (η', 0) x = heightAt a (η, 0) x := by
      rw [hb', hη', heightAt_cutLeft]
      unfold leftPart
      rw [if_pos (by omega : x ≤ z)]
    obtain ⟨tg, ct⟩ := tc
    have eq1 : full jumpOne t ω η' = state (exclusion Bridge.tasep) ω t η' := rfl
    rw [eq1] at le
    set S := state (exclusion Bridge.tasep) ω t η' with hS
    set c0 : ℤ := ({u : ℤ | 0 ≤ u ∧ η' u = true}.ncard : ℤ) with hc0
    -- particles from `x` on
    have count : ∀ (S : Config × ℤ) (c : ℤ), Bridge.Counted c S →
        ∃ N : ℕ, {u : ℤ | x ≤ u ∧ S.1 u = true}.Finite ∧
          {u : ℤ | x ≤ u ∧ S.1 u = true}.ncard = N ∧
          ∀ b : ℤ, heightAt b S x = b + x - 2 * c + 2 * N := by
      intro S c hc
      set P : Set ℤ := {u : ℤ | 0 ≤ u ∧ S.1 u = true} with hP
      set Q : Set ℤ := {u : ℤ | x ≤ u ∧ S.1 u = true} with hQ
      have Pf : P.Finite := hc.1
      have Pc : (P.ncard : ℤ) = c + S.2 := hc.2
      have hx0 : ∀ b : ℤ, heightAt b S 0 = b + 2 * S.2 := fun b => heightAt_zero b S
      rcases le_total 0 x with sx | sx
      · set F : Finset ℤ := (Finset.Ico 0 x).filter fun u => S.1 u = true with hF
        have un : P = (F : Set ℤ) ∪ Q := by
          ext u
          simp only [hP, hQ, hF, Set.mem_ofPred_eq, Set.mem_union, coe_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨u0, o⟩
            rcases lt_or_ge u x with l | l
            · exact Or.inl ⟨⟨u0, l⟩, o⟩
            · exact Or.inr ⟨l, o⟩
          · rintro (⟨⟨u0, -⟩, o⟩ | ⟨l, o⟩)
            · exact ⟨u0, o⟩
            · exact ⟨sx.trans l, o⟩
        have Qf : Q.Finite := Pf.subset (by rw [un]; exact Set.subset_union_right)
        have dis : Disjoint (F : Set ℤ) Q := by
          refine Set.disjoint_left.2 fun u hu hq => ?_
          rw [hF, coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hu
          exact absurd hq.1 (not_le.2 hu.1.2)
        have card : P.ncard = F.card + Q.ncard := by
          rw [un, Set.ncard_union_eq dis F.finite_toSet Qf, Set.ncard_coe_finset]
        refine ⟨Q.ncard, Qf, rfl, fun b => ?_⟩
        have d := heightAt_sub b S sx
        have tot := parts_add_holes S.1 sx
        have Fp : F.card = parts S.1 0 x := rfl
        rw [hx0] at d
        omega
      · set F : Finset ℤ := (Finset.Ico x 0).filter fun u => S.1 u = true with hF
        have un : Q = (F : Set ℤ) ∪ P := by
          ext u
          simp only [hP, hQ, hF, Set.mem_ofPred_eq, Set.mem_union, coe_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨l, o⟩
            rcases lt_or_ge u 0 with u0 | u0
            · exact Or.inl ⟨⟨l, u0⟩, o⟩
            · exact Or.inr ⟨u0, o⟩
          · rintro (⟨⟨l, -⟩, o⟩ | ⟨u0, o⟩)
            · exact ⟨l, o⟩
            · exact ⟨sx.trans u0, o⟩
        have Qf : Q.Finite := by
          rw [un]
          exact F.finite_toSet.union Pf
        have dis : Disjoint (F : Set ℤ) P := by
          refine Set.disjoint_left.2 fun u hu hp => ?_
          rw [hF, coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hu
          exact absurd hp.1 (not_le.2 hu.1.2)
        have card : Q.ncard = F.card + P.ncard := by
          rw [un, Set.ncard_union_eq dis F.finite_toSet Pf, Set.ncard_coe_finset]
        refine ⟨Q.ncard, Qf, rfl, fun b => ?_⟩
        have d := heightAt_sub b S sx
        have tot := parts_add_holes S.1 sx
        have Fp : F.card = parts S.1 x 0 := rfl
        rw [hx0] at d
        omega
    obtain ⟨N1, f1, n1, h1⟩ := count S c0 ct
    have ct0 : Bridge.Counted c0 (η', 0) := by
      refine ⟨?_, by rw [add_zero]⟩
      refine (Set.finite_Ico (0 : ℤ) z).subset fun u hu => ⟨hu.1, ?_⟩
      by_contra d
      have c := hu.2
      rw [hη'] at c
      unfold cutLeft at c
      rw [if_neg d] at c
      exact Bool.false_ne_true c
    obtain ⟨N0, f0, n0, h00⟩ := count (η', 0) c0 ct0
    have N0R : N0 = R := by
      have e : {u : ℤ | x ≤ u ∧ η' u = true}
          = (((Finset.Ico x z).filter fun u => η u = true) : Set ℤ) := by
        ext u
        simp only [Set.mem_ofPred_eq, coe_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨l, o⟩
          have uz : u < z := by
            by_contra d
            rw [hη'] at o
            unfold cutLeft at o
            rw [if_neg d] at o
            exact Bool.false_ne_true o
          exact ⟨⟨l, uz⟩, by rwa [same u uz] at o⟩
        · rintro ⟨⟨l, uz⟩, o⟩
          exact ⟨l, by rwa [same u uz]⟩
      rw [← n0, e, Set.ncard_coe_finset]
      rfl
    have big : n + 1 ≤ N1 := by
      have w1 := h1 b'
      have w0 := h00 b'
      rw [start] at w0
      have := hω
      change heightAt a (η, 0) x + 2 * k ≤ heightAt a (full jumpOne t ω η) x at this
      omega
    have Xlt : Xp ω (Fin.last n) < x := by
      have : Xp ω (Fin.last n) < y (Fin.last n) + m := inB
      rw [last] at this
      omega
    have sub : {u : ℤ | x ≤ u ∧ S.1 u = true}
        ⊆ (((Finset.univ.erase (Fin.last n)).image (Xp ω)) : Set ℤ) := by
      intro u hu
      have le' : Xp ω (Fin.last n) ≤ u := by
        have := hu.1
        omega
      obtain ⟨i, hi⟩ := (tg.2 u le').1 hu.2
      rw [coe_image]
      refine ⟨i, ?_, hi⟩
      rw [coe_erase]
      refine ⟨Finset.mem_univ _, fun c => ?_⟩
      rw [Set.mem_singleton_iff] at c
      rw [c] at hi
      have := hu.1
      omega
    have le2 := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [n1, Set.ncard_coe_finset] at le2
    have le3 := Finset.card_image_le (s := Finset.univ.erase (Fin.last n)) (f := Xp ω)
    rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin] at le3
    omega
  -- the law of the particle
  have mB : MeasurableSet B :=
    (measurable_pi_apply (Fin.last n)) (measurableSet_Iio (a := y (Fin.last n) + m))
  have le1 : (clockLaw ℤ).real
        {ω | heightAt a (η, 0) x + 2 * k ≤ heightAt a (full jumpOne t ω η) x}
      ≤ 1 - lppTail m (eOf y m y) t := by
    have s1 : (clockLaw ℤ).real
        {ω | heightAt a (η, 0) x + 2 * k ≤ heightAt a (full jumpOne t ω η) x}
        ≤ (clockLaw ℤ).real (Xp ⁻¹' B)ᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
    have s2 : (clockLaw ℤ).real (Xp ⁻¹' B) = lppTail m (eOf y m y) t := by
      have sem := semi_tasep_eq_lppTail ya m ht
      have ind : (fun p : Fin (n + 1) → ℤ =>
          if p (Fin.last n) < y (Fin.last n) + m then (1 : ℝ) else 0) = B.indicator 1 := by
        funext p
        simp only [Set.indicator_apply, hB, Set.mem_ofPred_eq, Pi.one_apply]
      rw [ind] at sem
      unfold Measure.real
      change ((clockLaw ℤ) {ω | Xp ω ∈ B}).toReal = _
      rw [law, sem, ENNReal.toReal_ofReal (lppTail_nonneg _ _)]
    rw [probReal_compl_eq_one_sub (mX mB), s2] at s1
    exact s1
  -- the last passage value
  set en := eOf y m y with hen
  have P1 := isProbabilityMeasure_weightLaw m (n + 1)
  have le4 : 1 - lppTail m en t
      = (weightLaw m (n + 1)).real
        {ω | lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) ≤ t} := by
    have meas : MeasurableSet
        {ω : LWeights m (n + 1) | t < lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1)} := by
      have e' : (fun ω : LWeights m (n + 1) => lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1))
          = fun ω => lppValue (bOf en) (0, 0) ω m (n + 1) := by
        funext ω
        rw [lppValue_eq_lppB]
        have zz : sval ((0, 0) : LState m (n + 1)) = fun _ _ => 0 := by
          funext i j
          simp [sval, extZero]
        rw [zz]
      have mv : Measurable fun ω : LWeights m (n + 1) =>
          lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) := by
        rw [e']
        exact (measurable_lppValue _ m (n + 1)).comp (measurable_id.prodMk measurable_const)
      exact measurableSet_lt measurable_const mv
    rw [lppTail_eq_lppB, ← probReal_compl_eq_one_sub meas]
    congr 1
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [le4] at le1
  refine le1.trans ?_
  -- the path near the reference point
  have path : ∀ i, H - 2 * h ≤ i → i ≤ H + h → i + bOf en i ≤ H + R + D := by
    intro i i1 i2
    have dat : ∀ w : ℤ, x - 6 * h ≤ w → w ≤ x + 6 * h →
        -(D : ℤ) ≤ heightAt a (η, 0) w - heightAt a (η, 0) x ∧
          heightAt a (η, 0) w - heightAt a (η, 0) x ≤ D := fun w w1 w2 =>
      abs_le.1 (data w (abs_le.2 ⟨by omega, by omega⟩))
    have Hlow : 2 * h ≤ holes η (x - 6 * h) x := by
      have d := heightAt_sub a (η, 0) (show x - 6 * h ≤ x by omega)
      have tot := parts_add_holes η (show x - 6 * h ≤ x by omega)
      have := dat (x - 6 * h) le_rfl (by omega)
      change _ = (holes η (x - 6 * h) x : ℤ) - parts η (x - 6 * h) x at d
      omega
    have Hhigh : 2 * h ≤ holes η x z := by
      have d := heightAt_sub a (η, 0) (show x ≤ z by omega)
      have tot := parts_add_holes η (show x ≤ z by omega)
      have := dat z (by omega) le_rfl
      change _ = (holes η x z : ℤ) - parts η x z at d
      omega
    have s1 := holes_split η far (show x - 6 * h ≤ x by omega)
    have s2 := holes_split η y0x.le (show x ≤ z by omega)
    have low : holes η y0 (x - 6 * h) ≤ i := by omega
    have high : i < holes η y0 z := by omega
    obtain ⟨w, w1, w2, wi, wf⟩ := exists_hole η far (by omega : x - 6 * h ≤ z) low high
    have y0w : y0 ≤ w := far.trans w1
    have wz : w ≤ z := w2.le
    have card : bOf en i ≤ parts η w z := by
      set J : Finset (Fin (n + 1)) := Finset.univ.filter fun j => i < en j with hJ
      have inj : Set.InjOn y (J : Set (Fin (n + 1))) := ya.injective.injOn
      have sub : J.image y ⊆ (Finset.Ico w z).filter fun u => η u = true := by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
        rw [hJ, mem_filter] at hj
        have mj := ymem j
        rw [hU, mem_filter, Finset.mem_Ico] at mj
        rw [mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, mj.1.2⟩, mj.2⟩
        by_contra c
        -- the holes before particle `j`
        have count : (holes η y0 (y j) : ℤ) = y j + (j : ℕ) - (y0 + n) := by
          have tot := parts_add_holes η mj.1.1
          have pj : parts η y0 (y j) = n - (j : ℕ) := by
            have e : (Finset.Ico y0 (y j)).filter (fun u => η u = true)
                = (Finset.Ioi j).image y := by
              ext u
              rw [mem_filter, Finset.mem_Ico, mem_image]
              constructor
              · rintro ⟨⟨u1, u2⟩, o⟩
                obtain ⟨i', hi'⟩ := ysur u (by
                  rw [hU, mem_filter, Finset.mem_Ico]
                  exact ⟨⟨u1, u2.trans mj.1.2⟩, o⟩)
                refine ⟨i', Finset.mem_Ioi.2 ?_, hi'⟩
                rw [← hi'] at u2
                exact ya.lt_iff_gt.1 u2
              · rintro ⟨i', hi', rfl⟩
                have mi := ymem i'
                rw [hU, mem_filter, Finset.mem_Ico] at mi
                exact ⟨⟨mi.1.1, ya (Finset.mem_Ioi.1 hi')⟩, mi.2⟩
            unfold parts
            rw [e, card_image_of_injective _ ya.injective, Fin.card_Ioi]
            omega
          have := j.isLt
          omega
        have le' : holes η y0 (y j) ≤ holes η y0 w := by
          have := holes_split η mj.1.1 (show y j ≤ w by omega)
          omega
        have ej : i < en j := hj.2
        have : en j ≤ (y j + (j : ℕ) - (y (Fin.last n) + n)).toNat := min_le_right _ _
        rw [last] at this
        omega
      have := card_le_card sub
      rw [card_image_of_injOn inj] at this
      exact this
    have d : heightAt a (η, 0) w - heightAt a (η, 0) x
        = (i : ℤ) - H - R + parts η w z := by
      have e1 := heightAt_sub a (η, 0) y0w
      have e2 := heightAt_sub a (η, 0) y0x.le
      change _ = (holes η y0 w : ℤ) - parts η y0 w at e1
      change _ = (holes η y0 x : ℤ) - parts η y0 x at e2
      have p1 := parts_split η y0w wz
      have p2 := parts_split η y0x.le (show x ≤ z by omega)
      omega
    have := (dat w w1 (by omega)).2
    omega
  have Hbig : 2 * h ≤ H := by
    have d := heightAt_sub a (η, 0) (show x - 6 * h ≤ x by omega)
    have tot := parts_add_holes η (show x - 6 * h ≤ x by omega)
    have := abs_le.1 (data (x - 6 * h) (abs_le.2 ⟨by omega, by omega⟩))
    change _ = (holes η (x - 6 * h) x : ℤ) - parts η (x - 6 * h) x at d
    have s1 := holes_split η far (show x - 6 * h ≤ x by omega)
    omega
  have Rbig : 2 * h ≤ R := by
    have d := heightAt_sub a (η, 0) (show x ≤ z by omega)
    have tot := parts_add_holes η (show x ≤ z by omega)
    have := abs_le.1 (data z (abs_le.2 ⟨by omega, by omega⟩))
    change _ = (holes η x z : ℤ) - parts η x z at d
    omega
  have main := weight_lower_tail_window (b := bOf en) (antitone_bOf en) (i0 := H) (j0 := R)
    (k₁ := k) (k₂ := k) (h := h) (D := D) (T := T) (e := e) (s := s) (x := X) (θ := θ) hT hs he
    he8 hθ hθ1 hX hbox hD Hbig Rbig (by omega) (by omega) path (by
      rw [sub_self, abs_zero, mul_zero, zero_add]
      exact gain)
  rw [← mH, ← nR] at main
  have bound : 0 ≤ Real.exp (-s) + 2 * Real.exp (22 - s)
      + 18 * Real.exp (-(θ * X) / 2 + 16 * (3 * h : ℕ) * θ ^ 2) := by positivity
  refine ENNReal.toReal_le_of_le_ofReal bound (le_trans (measure_mono fun ω hω => ?_) main)
  have hω' : lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) ≤ t := hω
  change lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) < _
  refine lt_of_le_of_lt hω' (lt_of_lt_of_le time (le_of_eq ?_))
  ring

end FiniteRangeExclusion.Tasep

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

set_option maxHeartbeats 1600000 in
/-- **Upper bound for the height**, from data which is close to a line of slope `2 w - 1` near
the site `c`. -/
theorem height_upper (η : Config) (a c : ℤ) {h k₁ k₂ : ℕ} {T e s X θ t w E : ℝ} (ht : 0 ≤ t)
    (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 8) (hX : 0 ≤ X) (hw1 : 31 / 64 ≤ w) (hw2 : w ≤ 33 / 64)
    (hbox : ((k₁ : ℝ) + 2 * h) + (k₂ + 2 * h) ≤ T ^ 3) (E0 : 0 ≤ E) (hE : 3 * E ≤ h)
    (h16 : 16 ≤ h) (hk1 : h ≤ k₁) (hk : 6 * h ≤ k₂) (ex : ∃ y < c, parts η y c = k₂)
    (data : ∀ u : ℤ, |u - c| ≤ 6 * h →
      |(heightAt a (η, 0) u : ℝ) - heightAt a (η, 0) c - (2 * w - 1) * (u - c)| ≤ E)
    (gain : e * |(k₁ : ℝ) / w ^ 2 - k₂ / (1 - w) ^ 2|
        + 64 * e ^ 2 * ((k₁ + 2 * h) + (k₂ + 2 * h)) + 2 * (s * T) + 30 * (1 / T) * h + 2 * X
      ≤ 2 * e * h)
    (time : t < k₁ / w + k₂ / (1 - w) - 3 * E - 3 - s * T - 40 * (1 / T) * h - 2 * X) :
    (clockLaw ℤ).real
        {ω | heightAt a (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
          ≤ heightAt a (full jumpOne t ω η) (c + ((k₁ : ℤ) - k₂))}
      ≤ Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * X) / 2 + 16 * (3 * h : ℕ) * θ ^ 2) := by
  have h0 : 0 < h := by omega
  have k0 : 0 < k₂ := by omega
  set x : ℤ := c + ((k₁ : ℤ) - k₂) with hx
  have w0 : 0 < w := by linarith
  have v0 : 0 < 1 - w := by linarith
  have hr : (16 : ℝ) ≤ h := by exact_mod_cast h16
  have Eh : E ≤ h := by linarith
  have dat : ∀ u : ℤ, |u - c| ≤ 6 * h →
      |((heightAt a (η, 0) u - heightAt a (η, 0) c : ℤ) : ℝ) - (2 * w - 1) * ((u - c : ℤ) : ℝ)|
        ≤ E := fun u hu => by
    have := data u hu
    push_cast
    exact this
  -- numbers of holes and of particles on the two sides of `c`
  have side : ∀ u v : ℤ, u ≤ v → v - u = 6 * h → (u = c ∨ v = c) →
      2 * h ≤ holes η u v ∧ 2 * h ≤ parts η u v := by
    intro u v uv len or
    have d := heightAt_sub a (η, 0) uv
    have tot := parts_add_holes η uv
    have key : |((heightAt a (η, 0) v - heightAt a (η, 0) u : ℤ) : ℝ) - (2 * w - 1) * (6 * h)|
        ≤ E := by
      have lr : ((v : ℤ) : ℝ) - u = 6 * h := by exact_mod_cast len
      rcases or with rfl | rfl
      · have := dat v (abs_le.2 ⟨by omega, by omega⟩)
        rw [Int.cast_sub v u, lr] at this
        exact this
      · have := dat u (abs_le.2 ⟨by omega, by omega⟩)
        rw [abs_sub_comm] at this
        refine le_trans (le_of_eq (congrArg _ ?_)) this
        rw [Int.cast_sub u v, show ((u : ℤ) : ℝ) - v = -(6 * h) by linarith]
        push_cast
        ring
    have tilt : |(2 * w - 1) * (6 * h)| ≤ h / 4 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 6 * h by positivity)]
      have : |2 * w - 1| ≤ 1 / 32 := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 6 * h by positivity)
      linarith
    have big : |((heightAt a (η, 0) v - heightAt a (η, 0) u : ℤ) : ℝ)| ≤ 2 * h := by
      have t1 := abs_le.1 key
      have t2 := abs_le.1 tilt
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have bigZ : |heightAt a (η, 0) v - heightAt a (η, 0) u| ≤ 2 * (h : ℤ) := by
      exact_mod_cast big
    have := abs_le.1 bigZ
    change _ = (holes η u v : ℤ) - parts η u v at d
    omega
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨y0, y0c, cnt, occ0⟩ := exists_kth η k0 ex
  set z : ℤ := c + 6 * h with hz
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
  have far : y0 ≤ c - 6 * h := by
    by_contra con
    have := parts_le η y0c.le
    omega
  -- the particles
  set R : ℕ := parts η c z with hR
  set U : Finset ℤ := (Finset.Ico y0 z).filter fun u => η u = true with hU
  have Ucard : U.card = k₂ + R := by
    change parts η y0 z = k₂ + R
    rw [parts_split η y0c.le (by omega : c ≤ z), cnt]
  set n : ℕ := k₂ + R - 1 with hn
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
  set H : ℕ := holes η y0 c with hH
  have cy : (c : ℤ) - y0 = H + k₂ := by
    have := parts_add_holes η y0c.le
    omega
  set m : ℕ := H + k₁ with hm
  have mx : y0 + (m : ℤ) = x := by omega
  set B : Set (Fin (n + 1) → ℤ) := {p | p (Fin.last n) < y (Fin.last n) + m} with hB
  obtain ⟨Xp, mX, law, ae⟩ := Bridge.tasep_law ya tagged ht B
  have nR : n + 1 = R + k₂ := by omega
  -- the flux
  set b' : ℤ := leftPart (heightAt a (η, 0)) z 0 with hb'
  have incl : ∀ᵐ ω ∂(clockLaw ℤ),
      ω ∈ {ω | heightAt a (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
          ≤ heightAt a (full jumpOne t ω η) x}
        → ω ∈ (Xp ⁻¹' B)ᶜ := by
    filter_upwards [ae_envelope ht η a z, ae] with ω env tc hω
    intro inB
    have le : heightAt a (full jumpOne t ω η) x ≤ heightAt b' (full jumpOne t ω η') x := by
      rw [env x]
      exact min_le_left _ _
    have start : heightAt b' (η', 0) c = heightAt a (η, 0) c := by
      rw [hb', hη', heightAt_cutLeft]
      unfold leftPart
      rw [if_pos (by omega : c ≤ z)]
    obtain ⟨tg, ct⟩ := tc
    have eq1 : full jumpOne t ω η' = state (exclusion Bridge.tasep) ω t η' := rfl
    rw [eq1] at le
    set S := state (exclusion Bridge.tasep) ω t η' with hS
    set c0 : ℤ := ({u : ℤ | 0 ≤ u ∧ η' u = true}.ncard : ℤ) with hc0
    -- particles from a site on
    have count : ∀ (x : ℤ) (S : Config × ℤ) (c : ℤ), Bridge.Counted c S →
        ∃ N : ℕ, {u : ℤ | x ≤ u ∧ S.1 u = true}.Finite ∧
          {u : ℤ | x ≤ u ∧ S.1 u = true}.ncard = N ∧
          ∀ b : ℤ, heightAt b S x = b + x - 2 * c + 2 * N := by
      intro x S c hc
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
    obtain ⟨N1, f1, n1, h1⟩ := count x S c0 ct
    have ct0 : Bridge.Counted c0 (η', 0) := by
      refine ⟨?_, by rw [add_zero]⟩
      refine (Set.finite_Ico (0 : ℤ) z).subset fun u hu => ⟨hu.1, ?_⟩
      by_contra d
      have c := hu.2
      rw [hη'] at c
      unfold cutLeft at c
      rw [if_neg d] at c
      exact Bool.false_ne_true c
    obtain ⟨N0, f0, n0, h00⟩ := count c (η', 0) c0 ct0
    have N0R : N0 = R := by
      have e : {u : ℤ | c ≤ u ∧ η' u = true}
          = (((Finset.Ico c z).filter fun u => η u = true) : Set ℤ) := by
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
      change heightAt a (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
        ≤ heightAt a (full jumpOne t ω η) x at this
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
      refine ⟨Finset.mem_univ _, fun con => ?_⟩
      rw [Set.mem_singleton_iff] at con
      rw [con] at hi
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
        {ω | heightAt a (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
          ≤ heightAt a (full jumpOne t ω η) x}
      ≤ 1 - lppTail m (eOf y m y) t := by
    have s1 : (clockLaw ℤ).real
        {ω | heightAt a (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
          ≤ heightAt a (full jumpOne t ω η) x}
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
  have Hbig : 2 * h ≤ H := by
    have s1 := holes_split η far (show c - 6 * h ≤ c by omega)
    have := (side (c - 6 * h) c (by omega) (by omega) (Or.inr rfl)).1
    omega
  have Rbig : 2 * h ≤ R := (side c z (by omega) (by omega) (Or.inl rfl)).2
  have path : ∀ i, H - 2 * h ≤ i → i ≤ H + h →
      (i : ℝ) / w + (bOf en i : ℝ) / (1 - w) ≤ H / w + R / (1 - w) + 3 * E := by
    intro i i1 i2
    have s1 := holes_split η far (show c - 6 * h ≤ c by omega)
    have s2 := holes_split η y0c.le (show c ≤ z by omega)
    have q1 := (side (c - 6 * h) c (by omega) (by omega) (Or.inr rfl)).1
    have q2 := (side c z (by omega) (by omega) (Or.inl rfl)).1
    have low : holes η y0 (c - 6 * h) ≤ i := by omega
    have high : i < holes η y0 z := by omega
    obtain ⟨u, u1, u2, ui, uf⟩ := exists_hole η far (by omega : c - 6 * h ≤ z) low high
    have y0u : y0 ≤ u := far.trans u1
    have uz : u ≤ z := u2.le
    have card : bOf en i ≤ parts η u z := by
      set J : Finset (Fin (n + 1)) := Finset.univ.filter fun j => i < en j with hJ
      have inj : Set.InjOn y (J : Set (Fin (n + 1))) := ya.injective.injOn
      have sub : J.image y ⊆ (Finset.Ico u z).filter fun v => η v = true := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        rw [hJ, mem_filter] at hj
        have mj := ymem j
        rw [hU, mem_filter, Finset.mem_Ico] at mj
        rw [mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, mj.1.2⟩, mj.2⟩
        by_contra con
        -- the holes before particle `j`
        have count : (holes η y0 (y j) : ℤ) = y j + (j : ℕ) - (y0 + n) := by
          have tot := parts_add_holes η mj.1.1
          have pj : parts η y0 (y j) = n - (j : ℕ) := by
            have e : (Finset.Ico y0 (y j)).filter (fun v => η v = true)
                = (Finset.Ioi j).image y := by
              ext v
              rw [mem_filter, Finset.mem_Ico, mem_image]
              constructor
              · rintro ⟨⟨v1, v2⟩, o⟩
                obtain ⟨i', hi'⟩ := ysur v (by
                  rw [hU, mem_filter, Finset.mem_Ico]
                  exact ⟨⟨v1, v2.trans mj.1.2⟩, o⟩)
                refine ⟨i', Finset.mem_Ioi.2 ?_, hi'⟩
                rw [← hi'] at v2
                exact ya.lt_iff_gt.1 v2
              · rintro ⟨i', hi', rfl⟩
                have mi := ymem i'
                rw [hU, mem_filter, Finset.mem_Ico] at mi
                exact ⟨⟨mi.1.1, ya (Finset.mem_Ioi.1 hi')⟩, mi.2⟩
            unfold parts
            rw [e, card_image_of_injective _ ya.injective, Fin.card_Ioi]
            omega
          have := j.isLt
          omega
        have le' : holes η y0 (y j) ≤ holes η y0 u := by
          have := holes_split η mj.1.1 (show y j ≤ u by omega)
          omega
        have ej : i < en j := hj.2
        have : en j ≤ (y j + (j : ℕ) - (y (Fin.last n) + n)).toNat := min_le_right _ _
        rw [last] at this
        omega
      have := card_le_card sub
      rw [card_image_of_injOn inj] at this
      exact this
    -- signed counts from `c` to `u`
    have key : ((i : ℤ) - H) + ((parts η u z : ℤ) - R) = u - c ∧
        heightAt a (η, 0) u - heightAt a (η, 0) c = ((i : ℤ) - H) - ((parts η u z : ℤ) - R) := by
      have e1 := heightAt_sub a (η, 0) y0u
      have e2 := heightAt_sub a (η, 0) y0c.le
      change _ = (holes η y0 u : ℤ) - parts η y0 u at e1
      change _ = (holes η y0 c : ℤ) - parts η y0 c at e2
      have t1 := parts_add_holes η y0u
      have p1 := parts_split η y0u uz
      have p2 := parts_split η y0c.le (show c ≤ z by omega)
      omega
    have du := dat u (abs_le.2 ⟨by omega, by omega⟩)
    set di : ℤ := (i : ℤ) - H with hdi
    set dj : ℤ := (parts η u z : ℤ) - R with hdj
    rw [key.2, ← key.1] at du
    push_cast at du
    have q : (di : ℝ) / w + (dj : ℝ) / (1 - w) ≤ 3 * E := by
      have id : (di : ℝ) / w + (dj : ℝ) / (1 - w)
          = ((di : ℝ) - dj - (2 * w - 1) * (di + dj)) / (2 * (w * (1 - w))) := by
        have := w0.ne'
        have := v0.ne'
        field_simp
        ring
      have p : 1 / 6 ≤ w * (1 - w) := by nlinarith
      rw [id, div_le_iff₀ (by positivity)]
      have := (abs_le.1 du).2
      have := mul_le_mul_of_nonneg_left p (show 0 ≤ 6 * E by positivity)
      linarith
    have ci : (i : ℝ) = H + (di : ℝ) := by
      rw [hdi]
      push_cast
      ring
    have cj : (bOf en i : ℝ) ≤ R + (dj : ℝ) := by
      have : (bOf en i : ℝ) ≤ (parts η u z : ℝ) := by exact_mod_cast card
      rw [hdj]
      push_cast
      linarith
    have := div_le_div_of_nonneg_right cj v0.le
    rw [ci, add_div]
    rw [add_div] at this
    linarith
  have main := weight_lower_tail_window (b := bOf en) (antitone_bOf en) (i0 := H) (j0 := R)
    (k₁ := k₁) (k₂ := k₂) (h := h) (T := T) (e := e) (s := s) (x := X) (θ := θ) (w := w)
    (D := 3 * E) hT hs he he8 hθ hθ1 hX hw1 hw2 hbox (by positivity) hE h16 Hbig Rbig hk1
    (by omega) path gain
  rw [← hm, ← nR] at main
  have bound : 0 ≤ Real.exp (-s) + 2 * Real.exp (22 - s)
      + 18 * Real.exp (-(θ * X) / 2 + 16 * (3 * h : ℕ) * θ ^ 2) := by positivity
  refine ENNReal.toReal_le_of_le_ofReal bound (le_trans (measure_mono fun ω hω => ?_) main)
  have hω' : lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) ≤ t := hω
  change lppB (bOf en) (fun _ _ => 0) (wext ω) m (n + 1) < _
  exact lt_of_le_of_lt hω' time

end FiniteRangeExclusion.Tasep

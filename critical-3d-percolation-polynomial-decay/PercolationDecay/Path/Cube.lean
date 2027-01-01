/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Cov

/-!
# The cube root bound for colour-weighted percolation

Induction on the number of edges whose probability is not `0` or `1`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable {ends : E → V × V} {ω : E → Bool} {S A T : Set V} {σ : V → Bool}

theorem wt_support {p : E → ℝ} {ω : E → Bool} (h : wt p ω ≠ 0) (e : E) :
    (p e = 0 → ω e = false) ∧ (p e = 1 → ω e = true) := by
  have := prod_ne_zero_iff.1 h e (mem_univ _)
  constructor <;> intro hp <;> cases hw : ω e <;> simp [hw, hp] at this ⊢

theorem ex_update_one (p : E → ℝ) (e : E) (f : (E → Bool) → ℝ) :
    ex (Function.update p e 1) f
      = ex (Function.update p e 0) (fun ω => f (Function.update ω e true)) := by
  let flip : (E → Bool) → (E → Bool) := fun ω => Function.update ω e (!ω e)
  have hflip : Function.Involutive flip := by
    intro ω
    funext g
    by_cases hg : g = e
    · subst hg; simp [flip]
    · simp [flip, Function.update_of_ne hg]
  unfold ex
  rw [← Equiv.sum_comp hflip.toPerm]
  refine sum_congr rfl fun ω => fun _ => ?_
  show wt (Function.update p e 1) (flip ω) * f (flip ω)
    = wt (Function.update p e 0) ω * f (Function.update ω e true)
  have w : wt (Function.update p e 1) (flip ω) = wt (Function.update p e 0) ω := by
    refine prod_congr rfl fun g _ => ?_
    by_cases hg : g = e
    · subst hg
      cases h : ω g <;> simp [flip, h]
    · simp [flip, Function.update_of_ne hg]
  rw [w]
  cases h : ω e
  · simp [flip, h]
  · have : wt (Function.update p e 0) ω = 0 :=
      prod_eq_zero (mem_univ e) (by simp [h])
    rw [this, zero_mul, zero_mul]

theorem conn_update {e : E} {a y : V} (he : ends e = (a, y) ∨ ends e = (y, a))
    {u v : V} (h : Conn ends (Function.update ω e true) u v) :
    Conn ends ω u v ∨ (Conn ends ω u a ∧ Conn ends ω y v)
      ∨ (Conn ends ω u y ∧ Conn ends ω a v) := by
  induction h with
  | refl => exact Or.inl (.refl _ _ _)
  | @tail b c _ s ih =>
    obtain ⟨g, hg, hbc⟩ := s
    by_cases hge : g = e
    · subst hge
      have : (b = a ∧ c = y) ∨ (b = y ∧ c = a) := by
        rcases he with he | he <;> rcases hbc with h | h <;> rw [he] at h <;>
          simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;> subst h1 h2 <;> tauto
      rcases this with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> subst hb hc
      · rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h, .refl _ _ _⟩)
        · exact Or.inr (Or.inl ⟨h1, .refl _ _ _⟩)
        · exact Or.inl h1
      · rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨h, .refl _ _ _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, .refl _ _ _⟩)
    · rw [Function.update_of_ne hge] at hg
      have s : Adj ends ω b c := ⟨g, hg, hbc⟩
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h.tail s)
      · exact Or.inr (Or.inl ⟨h1, h2.tail s⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.tail s⟩)

/-- The effect of opening an edge at the cluster of `T`. -/
theorem open_edge (hT : T ⊆ A) {e : E} {a y : V}
    (he : ends e = (a, y) ∨ ends e = (y, a)) (hω : ω e = false)
    (ha : Reach ends T ω a) :
    (count ends S A (Function.update ω e true)
      = count ends S A ω
          - ∑ σ : V → Bool, ind (Legal ends S A ω σ ∧ Blue ends ω σ y))
    ∧ (Sep ends T S (Function.update ω e true)
        ↔ Sep ends T S ω ∧ ¬ ∃ s ∈ S, Conn ends ω y s) := by
  obtain ⟨t, ht, cta⟩ := ha
  have mono : ∀ u v, Conn ends ω u v → Conn ends (Function.update ω e true) u v := by
    intro u v c
    refine c.mono fun g hg => ?_
    by_cases hge : g = e
    · subst hge; simp
    · rwa [Function.update_of_ne hge]
  have eay : Conn ends (Function.update ω e true) a y :=
    (Conn.refl _ _ _).tail ⟨e, by simp, he⟩
  constructor
  · have leg : ∀ σ, Legal ends S A (Function.update ω e true) σ
        ↔ Legal ends S A ω σ ∧ ¬ Blue ends ω σ y := by
      intro σ
      constructor
      · intro h
        refine ⟨⟨h.1, fun v u hv c => h.2.1 v u hv (mono _ _ c),
          fun v u hv c => h.2.2 v u hv (mono _ _ c)⟩, fun ⟨v, hv, c⟩ => ?_⟩
        exact h.2.1 v t hv (((mono _ _ cta).trans eay).trans (mono _ _ c)) (hT ht)
      · rintro ⟨h, nb⟩
        have old : ∀ v u, σ v = true → Conn ends (Function.update ω e true) u v →
            Conn ends ω u v := by
          intro v u hv c
          rcases conn_update he c with c | ⟨_, c⟩ | ⟨_, c⟩
          · exact c
          · exact (nb ⟨v, hv, c⟩).elim
          · exact (h.2.1 v t hv (cta.trans c) (hT ht)).elim
        exact ⟨h.1, fun v u hv c => h.2.1 v u hv (old v u hv c),
          fun v u hv c => h.2.2 v u hv (old v u hv c)⟩
    rw [count, count, eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [show ind (Legal ends S A (Function.update ω e true) σ)
        = ind (Legal ends S A ω σ ∧ ¬ Blue ends ω σ y) from congrArg ind (propext (leg σ))]
    by_cases hl : Legal ends S A ω σ <;> by_cases hb : Blue ends ω σ y <;>
      simp [ind, hl, hb]
  · constructor
    · intro h
      refine ⟨fun s hs ⟨x, hx, c⟩ => h s hs ⟨x, hx, mono _ _ c⟩, fun ⟨s, hs, c⟩ => ?_⟩
      exact h s hs ⟨t, ht, ((mono _ _ cta).trans eay).trans (mono _ _ c)⟩
    · rintro ⟨h, ny⟩ s hs ⟨x, hx, c⟩
      rcases conn_update he c with c | ⟨_, c⟩ | ⟨_, c⟩
      · exact h s hs ⟨x, hx, c⟩
      · exact ny ⟨s, hs, c⟩
      · exact h s hs ⟨t, ht, cta.trans c⟩

/-- The cube root bound when `T` is part of `A`. -/
theorem cube_of_subset (hT : T ⊆ A) {p : E → ℝ} (hp : IsProb p) :
    (ex p fun ω => count ends S A ω * ind (Sep ends T S ω)) ^ 3
      ≤ (ex p fun ω => ind (Sep ends T S ω)) * (ex p (count ends S A)) ^ 3 := by
  induction hn : (univ.filter fun e => p e ≠ 0 ∧ p e ≠ 1).card using Nat.strong_induction_on
    generalizing p with
  | _ n ih =>
    set one : E → Bool := fun e => decide (p e = 1) with hone
    by_cases hfr : ∃ e, (p e ≠ 0 ∧ p e ≠ 1) ∧ Touch ends T one e
    swap
    · -- the cluster of `T` is not random
      have det : ∀ ω, wt p ω ≠ 0 →
          (Sep ends T S ω ↔ Sep ends T S one) := by
        intro ω hω
        have le1 : ∀ v, Reach ends T one v → Reach ends T ω v := by
          intro v h
          refine reach_of_inCluster (fun e he => (wt_support hω e).2 ?_) h
          simpa [hone] using he.1
        have le2 : ∀ v, Reach ends T ω v → Reach ends T one v := by
          rintro v ⟨x, hx, c⟩
          induction c with
          | refl => exact ⟨x, hx, .refl _ _ _⟩
          | @tail b c _ s ih' =>
            obtain ⟨g, hg, hbc⟩ := s
            have hg1 : p g = 1 := by
              by_contra h1
              have h0 : p g ≠ 0 := fun h0 => by
                rw [(wt_support hω g).1 h0] at hg
                exact Bool.false_ne_true hg
              exact hfr ⟨g, ⟨h0, h1⟩, touch_of_adj ih' hbc⟩
            exact reach_step ih' ⟨g, by simpa [hone] using hg1, hbc⟩
        exact ⟨fun h s hs r => h s hs (le1 s r), fun h s hs r => h s hs (le2 s r)⟩
      set c := ind (Sep ends T S one) with hc
      have e1 : (ex p fun ω => ind (Sep ends T S ω)) = c := by
        rw [← ex_const p c]
        exact ex_congr fun ω hω => congrArg ind (propext (det ω hω))
      have e2 : (ex p fun ω => count ends S A ω * ind (Sep ends T S ω))
          = c * ex p (count ends S A) := by
        rw [← ex_mul_left]
        refine ex_congr fun ω hω => ?_
        rw [show ind (Sep ends T S ω) = c from congrArg ind (propext (det ω hω)), mul_comm]
      have c3 : c ^ 3 = c := by
        rw [hc]; unfold ind; split_ifs <;> norm_num
      rw [e1, e2, mul_pow, c3]
    obtain ⟨e, hfe, htouch⟩ := hfr
    obtain ⟨a, y, he, ha⟩ : ∃ a y, (ends e = (a, y) ∨ ends e = (y, a)) ∧
        Reach ends T one a := by
      rcases htouch with h | h
      · exact ⟨_, _, Or.inl rfl, h⟩
      · exact ⟨_, _, Or.inr rfl, h⟩
    set p0 := Function.update p e 0 with hp0def
    have hx0 : 0 ≤ p e := (hp e).1
    have hx1 : p e ≤ 1 := (hp e).2
    have hp0 : IsProb p0 := by
      intro g
      by_cases hg : g = e
      · subst hg; simp [hp0def]
      · simp only [hp0def, Function.update_of_ne hg]; exact hp g
    have hp1 : IsProb (Function.update p e 1) := by
      intro g
      by_cases hg : g = e
      · subst hg; simp
      · simp only [Function.update_of_ne hg]; exact hp g
    have fewer : ∀ c : ℝ, (c = 0 ∨ c = 1) →
        (univ.filter fun g => Function.update p e c g ≠ 0 ∧
          Function.update p e c g ≠ 1).card < n := by
      intro c hc
      rw [← hn]
      refine card_lt_card ⟨fun g hg => ?_, fun h => ?_⟩
      · rw [mem_filter] at hg ⊢
        by_cases hge : g = e
        · subst hge
          exact ⟨mem_univ _, hfe⟩
        · rwa [Function.update_of_ne hge] at hg
      · have := h (mem_filter.2 ⟨mem_univ e, hfe⟩)
        rw [mem_filter, Function.update_self] at this
        rcases hc with rfl | rfl
        · exact this.2.1 rfl
        · exact this.2.2 rfl
    have ih0 := ih _ (fewer 0 (Or.inl rfl)) hp0 rfl
    have ih1 := ih _ (fewer 1 (Or.inr rfl)) hp1 rfl
    -- facts on the support of `p0`
    have supp : ∀ ω, wt p0 ω ≠ 0 → ω e = false ∧ Reach ends T ω a := by
      intro ω hω
      refine ⟨(wt_support hω e).1 (by simp [hp0def]), ?_⟩
      refine reach_of_inCluster (fun g hg => ?_) ha
      have hg1 : p g = 1 := by simpa [hone] using hg.1
      have hge : g ≠ e := fun h => hfe.2 (h ▸ hg1)
      exact (wt_support hω g).2 (by rw [hp0def, Function.update_of_ne hge]; exact hg1)
    set N := count ends S A with hN
    set sp : (E → Bool) → ℝ := fun ω => ind (Sep ends T S ω) with hsp
    set H : (E → Bool) → ℝ := fun ω =>
      ind (Reach ends {y} ω ∈ {P : V → Prop | (∃ s ∈ S, P s) ∧ ∀ a ∈ A, ¬ P a}) with hH
    set Ry : (E → Bool) → ℝ := fun ω => ind (∃ s ∈ S, Conn ends ω y s) with hRy
    set Z := ex p0 N with hZ
    set Ns := ex p0 (fun ω => N ω * sp ω) with hNs
    set NH := ex p0 (fun ω => N ω * H ω) with hNH
    set NsR := ex p0 (fun ω => N ω * sp ω * Ry ω) with hNsR
    have N1 : ∀ ω, 1 ≤ N ω := fun ω => one_le_count
    have N0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (N1 ω)
    have Zpos : 1 ≤ Z := by
      rw [← ex_const p0 1]
      exact ex_mono hp0 fun ω _ => N1 ω
    have Zp : 0 < Z := by linarith
    have bl : ∀ ω, 2 * ∑ σ : V → Bool, ind (Legal ends S A ω σ ∧ Blue ends ω σ y)
        = N ω * H ω := fun ω => count_blue y
    have Hsp : ∀ ω, sp ω * H ω ≤ sp ω * Ry ω := by
      intro ω
      refine mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (ind_nonneg _)
      obtain ⟨⟨s, hs, x, hx, c⟩, _⟩ := h
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨s, hs, c⟩
    have Hsp' : ∀ ω, sp ω * H ω * (1 - Ry ω) = 0 := by
      intro ω
      have : H ω * (1 - Ry ω) = 0 := by
        by_cases h : H ω = 0
        · rw [h, zero_mul]
        · have hr : ∃ s ∈ S, Conn ends ω y s := by
            by_contra hc
            refine h (ind_false fun h' => ?_)
            obtain ⟨⟨s, hs, x, hx, c⟩, _⟩ := h'
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact hc ⟨s, hs, c⟩
          rw [show Ry ω = 1 from ind_true hr, sub_self, mul_zero]
      rw [mul_assoc, this, mul_zero]
    -- the weights after opening `e`
    have Z1 : ex (Function.update p e 1) N = Z - NH / 2 := by
      rw [ex_update_one, ← hp0def,
        show NH / 2 = (1 / 2) * NH by ring, hNH, ← ex_mul_left, hZ, ← ex_sub]
      refine ex_congr fun ω hω => ?_
      have := (open_edge (S := S) hT he (supp ω hω).1 (supp ω hω).2).1
      rw [← hN] at this
      have b := bl ω
      linarith
    have N1s : ex (Function.update p e 1) (fun ω => N ω * sp ω) = Ns - NsR := by
      rw [ex_update_one, ← hp0def, hNs, hNsR, ← ex_sub]
      refine ex_congr fun ω hω => ?_
      have o := open_edge (S := S) hT he (supp ω hω).1 (supp ω hω).2
      have e1 := o.1
      rw [← hN] at e1
      have e2 : sp (Function.update ω e true) = sp ω * (1 - Ry ω) := by
        simp only [hsp, hRy]
        rw [show ind (Sep ends T S (Function.update ω e true))
            = ind (Sep ends T S ω ∧ ¬ ∃ s ∈ S, Conn ends ω y s) from
          congrArg ind (propext o.2), ind_and]
        congr 1
        unfold ind
        split_ifs <;> norm_num
      have b := bl ω
      have e3 : N (Function.update ω e true) = N ω - N ω * H ω / 2 := by linarith
      rw [e2, e3]
      have := Hsp' ω
      linear_combination (-(N ω) / 2) * this
    have P1 : ex (Function.update p e 1) sp
        = ex p0 (fun ω => sp (Function.update ω e true)) := by
      rw [ex_update_one, ← hp0def]
    -- the correlation inequality
    have u2 : Ns * NH ≤ NsR * Z := by
      have cov := cov_colour (ends := ends) (S := S) (A := A) (T := T) hp0 hT y
      set ts : (E → Bool) → ℝ :=
        fun ω => ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) with hts
      have tsp : ∀ ω, ts ω = 1 - sp ω := by
        intro ω
        have : Sep ends T S ω ↔ ¬ ∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s :=
          ⟨fun h ⟨t, ht, s, hs, c⟩ => h s hs ⟨t, ht, c⟩,
            fun h s hs ⟨t, ht, c⟩ => h ⟨t, ht, s, hs, c⟩⟩
        simp only [hts, hsp]
        rw [show ind (Sep ends T S ω) = ind (¬ ∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) from
          congrArg ind (propext this)]
        unfold ind
        split_ifs <;> norm_num
      have half : ∀ ω, ∑ σ : V → Bool, ind (Legal ends S A ω σ) * ind (Blue ends ω σ y)
          = N ω * H ω / 2 := by
        intro ω
        have := bl ω
        simp only [ind_and] at this
        linarith
      have t1 : ∑ ω, wt p0 ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
            (ts ω * ind (Blue ends ω σ y))
          = (NH - ex p0 (fun ω => N ω * sp ω * H ω)) / 2 := by
        have : ∀ ω, ∑ σ : V → Bool, ind (Legal ends S A ω σ) * (ts ω * ind (Blue ends ω σ y))
            = (1 / 2) * (N ω * H ω - N ω * sp ω * H ω) := by
          intro ω
          have : ∑ σ : V → Bool, ind (Legal ends S A ω σ) * (ts ω * ind (Blue ends ω σ y))
              = ts ω * ∑ σ : V → Bool,
                  ind (Legal ends S A ω σ) * ind (Blue ends ω σ y) := by
            rw [mul_sum]
            exact sum_congr rfl fun σ _ => by ring
          rw [this, half, tsp]
          ring
        change ex p0 (fun ω => ∑ σ : V → Bool, _) = _
        rw [ex_congr (g := fun ω => (1 / 2) * (N ω * H ω - N ω * sp ω * H ω))
          fun ω _ => this ω, ex_mul_left, ex_sub, ← hNH]
        ring
      have t2 : ∑ ω, wt p0 ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) * ts ω
          = Z - Ns := by
        change ex p0 (fun ω => ∑ σ : V → Bool, _) = _
        rw [hZ, hNs, ← ex_sub]
        refine ex_congr fun ω _ => ?_
        rw [← sum_mul, tsp]
        show count ends S A ω * (1 - sp ω) = N ω - N ω * sp ω
        rw [← hN]; ring
      have t3 : ∑ ω, wt p0 ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
            ind (Blue ends ω σ y) = NH / 2 := by
        change ex p0 (fun ω => ∑ σ : V → Bool, _) = _
        rw [ex_congr (g := fun ω => (1 / 2) * (N ω * H ω)) fun ω _ => by
          rw [half]; ring, ex_mul_left, ← hNH]
        ring
      have t4 : ∑ ω, wt p0 ω * count ends S A ω = Z := rfl
      rw [t1, t2, t3, t4] at cov
      have le : ex p0 (fun ω => N ω * sp ω * H ω) ≤ NsR := by
        refine ex_mono hp0 fun ω _ => ?_
        have := mul_le_mul_of_nonneg_left (Hsp ω) (N0 ω)
        linarith
      have le' := mul_le_mul_of_nonneg_right le Zp.le
      nlinarith [cov, le']
    -- assemble
    have aff : ∀ f : (E → Bool) → ℝ,
        ex p f = (1 - p e) * ex p0 f + p e * ex (Function.update p e 1) f :=
      fun f => ex_affine p e f
    have mnn : ∀ (q : E → ℝ), IsProb q → 0 ≤ ex q sp := fun q hq =>
      ex_nonneg hq fun _ => ind_nonneg _
    have u0 : 0 ≤ NsR := ex_nonneg hp0 fun ω =>
      mul_nonneg (mul_nonneg (N0 ω) (ind_nonneg _)) (ind_nonneg _)
    have um : NsR ≤ Ns := by
      refine ex_mono hp0 fun ω _ => ?_
      exact mul_le_of_le_one_right (mul_nonneg (N0 ω) (ind_nonneg _)) (ind_le_one _)
    have NH0 : 0 ≤ NH := ex_nonneg hp0 fun ω => mul_nonneg (N0 ω) (ind_nonneg _)
    have NHZ : NH ≤ Z := ex_mono hp0 fun ω _ =>
      mul_le_of_le_one_right (N0 ω) (ind_le_one _)
    have Z1p : 0 < Z - NH / 2 := by linarith
    have key := cube_mix (m := Ns / Z) (u := NsR / Z) (β := NH / (2 * Z)) (x := p e)
      (P₀ := ex p0 sp) (P₁ := ex (Function.update p e 1) sp)
      (div_nonneg u0 Zp.le) (div_le_div_of_nonneg_right um Zp.le)
      (div_nonneg NH0 (by linarith))
      (by rw [div_le_iff₀ (by linarith)]; linarith)
      (by
        have : 2 * (NH / (2 * Z)) * (Ns / Z) = Ns * NH / (Z * Z) := by
          field_simp
        rw [this, div_le_iff₀ (mul_pos Zp Zp)]
        have e : NsR / Z * (Z * Z) = NsR * Z := by field_simp
        rw [e]
        exact u2)
      hx0 hx1
      (by rw [div_pow, div_le_iff₀ (pow_pos Zp 3)]; exact ih0)
      (by
        have e : (Ns / Z - NsR / Z) / (1 - NH / (2 * Z))
            = (Ns - NsR) / (Z - NH / 2) := by
          have : (2 * Z - NH) ≠ 0 := by linarith
          have : (Z - NH / 2) ≠ 0 := Z1p.ne'
          field_simp
        rw [e, div_pow, div_le_iff₀ (pow_pos Z1p 3), ← N1s, ← Z1]
        exact ih1)
    have eZ : ex p N = (1 - p e) * Z + p e * (Z - NH / 2) := by
      rw [aff N, Z1]
    have eN : ex p (fun ω => N ω * sp ω) = (1 - p e) * Ns + p e * (Ns - NsR) := by
      rw [aff (fun ω => N ω * sp ω), N1s]
    have Zxp : 0 < ex p N := by
      have : 1 ≤ ex p N := by
        rw [← ex_const p 1]
        exact ex_mono hp fun ω _ => N1 ω
      linarith
    have M : (Ns / Z - p e * (NsR / Z)) / (1 - p e * (NH / (2 * Z)))
        = ex p (fun ω => N ω * sp ω) / ex p N := by
      have hz : (1 - p e) * Z + p e * (Z - NH / 2) ≠ 0 := eZ ▸ Zxp.ne'
      have hz' : 2 * Z - p e * NH ≠ 0 := by
        intro h
        apply hz
        linear_combination h / 2
      rw [eN, eZ, div_eq_div_iff _ hz]
      · field_simp
        ring
      · have : 1 - p e * (NH / (2 * Z)) = (2 * Z - p e * NH) / (2 * Z) := by
          field_simp
        rw [this]
        exact div_ne_zero hz' (by positivity)
    rw [M, ← aff sp, div_pow, div_le_iff₀ (pow_pos Zxp 3)] at key
    exact key

/-- **The cube root bound.** -/
theorem cube {p : E → ℝ} (hp : IsProb p) (T : Set V) :
    (ex p fun ω => count ends S A ω * ind (Sep ends T S ω)) ^ 3
      ≤ (ex p fun ω => ind (Sep ends T S ω)) * (ex p (count ends S A)) ^ 3 := by
  have h := cube_of_subset (ends := ends) (S := S) (A := A ∪ T) (T := T)
    Set.subset_union_right hp
  have num : (ex p fun ω => count ends S A ω * ind (Sep ends T S ω))
      = ex p fun ω => count ends S (A ∪ T) ω * ind (Sep ends T S ω) := by
    refine ex_congr fun ω _ => ?_
    by_cases hs : Sep ends T S ω
    · rw [count_union_eq hs]
    · rw [ind_false hs, mul_zero, mul_zero]
  have pos : ∀ B : Set V, 1 ≤ ex p (count ends S B) := by
    intro B
    rw [← ex_const p 1]
    exact ex_mono hp fun ω _ => one_le_count
  have le : ex p (count ends S (A ∪ T)) ≤ ex p (count ends S A) :=
    ex_mono hp fun ω _ => count_union_le
  rw [num]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (ex_nonneg hp fun _ => ind_nonneg _))
  exact pow_le_pow_left₀ (zero_le_one.trans (pos _)) le 3

end PercolationDecay.Net

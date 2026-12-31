/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Fence
public import ProximityRoutesKPZ.Rate

/-!
# The fence of a good ring and the way out (Lemma 4.1 (3), (4) of chapter 1)
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
open ProximityRoutesKPZ.Winding
open scoped Real

namespace ProximityRoutesKPZ
namespace Fence

variable {V : Set ℂ} {s : ℝ} {p : ℂ} {E : Set ℂ → ℂ → ℂ → Prop}

lemma turn_append (x : ℂ) : ∀ (l m : List ℂ) (v : ℂ), l.getLast? = some v →
    turn x (l ++ m) = turn x l + turn x (v :: m)
  | [], _, _, h => by simp at h
  | [a], m, v, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [turn, h]
  | a :: b :: l, m, v, h => by
    have := turn_append x (b :: l) m v (by simpa using h)
    simp only [List.cons_append, turn] at this ⊢
    rw [this]
    ring

/-- A closed walk of the network which goes around the inner part of a ring. -/
structure IsFence (V : Set ℂ) (s : ℝ) (p : ℂ) (γ : List ℂ) : Prop where
  chain : γ.IsChain fun a b => rngAdj V a b ∧ dist a b < 4 * s
  closed : ∃ v, γ.head? = some v ∧ γ.getLast? = some v
  mem : ∀ v ∈ γ, v ∈ V
  annulus : ∀ v ∈ γ, 145 / 100 * rad s < dist v p ∧ dist v p < 155 / 100 * rad s
  avoids : ∀ x, dist x p ≤ 145 / 100 * rad s ∨ 155 / 100 * rad s ≤ dist x p → Avoids x γ
  inside : ∀ x, dist x p ≤ 145 / 100 * rad s → turn x γ = 2 * π
  outside : ∀ x, 155 / 100 * rad s ≤ dist x p → turn x γ = 0
  length : pathLength γ ≤ 8000 * s ^ 40

/-- **Lemma 4.1 (3).** A good ring has a fence. -/
lemma exists_fence (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hs : 4 ≤ s)
    (hg : AllGood V s p) : ∃ γ, IsFence V s p γ := by
  classical
  have hsm := small hs
  have hs0 : (0 : ℝ) < s := by linarith
  have s10 : (0 : ℝ) < s ^ 10 := by positivity
  have h16 := le_pow_ten hs
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  set L := s ^ 10 with hL
  have hrad : rad s = 400 * L := rfl
  set θ : ℝ := 2 * π / 8000 with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 / 1000 := by
    rw [hθ]
    linarith
  set W : ℂ := Complex.exp (θ * Complex.I) with hW
  have Wn : ‖W‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have W8 : W ^ 8000 = 1 := by
    rw [hW, ← Complex.exp_nat_mul]
    have e : ((8000 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * π * Complex.I := by
      rw [hθ]
      push_cast
      ring
    rw [e, Complex.exp_two_pi_mul_I]
  set c : ℕ → ℂ := fun k => p + (600 * L : ℝ) * W ^ k with hc
  have cp : ∀ k, c k - p = (600 * L : ℝ) * W ^ k := fun k => by simp [hc]
  have dcp : ∀ k, dist (c k) p = 600 * L := by
    intro k
    rw [dist_eq_norm, cp, norm_mul, norm_pow, Wn, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have cstep : ∀ k, dist (c k) (c (k + 1)) ≤ L / 2 := by
    intro k
    have e : c (k + 1) - c k = (600 * L : ℝ) * W ^ k * (W - 1) := by
      simp only [hc, pow_succ]
      ring
    rw [dist_comm, dist_eq_norm, e, norm_mul, norm_mul, norm_pow, Wn, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖W - 1‖ ≤ θ := by
      rw [hW, mul_comm]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_of_nonneg θ0.le])
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 600 * L by positivity)
    have t : 600 * θ ≤ 1 / 2 := by
      rw [hθ]
      linarith [Real.pi_lt_d2]
    have := mul_le_mul_of_nonneg_right t s10.le
    linarith
  have cring : ∀ k, c k ∈ ring s p (11 / 10) (39 / 10) := by
    intro k
    refine ⟨?_, ?_⟩ <;> rw [dcp, hrad] <;> linarith
  have pick : ∀ w, ∃ v, w ∈ ring s p (11 / 10) (39 / 10) → v ∈ V ∧ dist v w < 3 / 2 * s := by
    intro w
    by_cases h : w ∈ ring s p (11 / 10) (39 / 10)
    · obtain ⟨v, hv, e⟩ := fill hs0 hg h
      exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose U hU using pick
  set u : ℕ → ℂ := fun k => U (c k) with hu
  have uV : ∀ k, u k ∈ V := fun k => (hU _ (cring k)).1
  have uc : ∀ k, dist (u k) (c k) < 3 / 2 * s := fun k => (hU _ (cring k)).2
  have route : ∀ k, ∃ l : List ℂ, l.IsChain (fun a b => rngAdj V a b ∧ dist a b < 4 * s) ∧ l.head? = some (u k) ∧
      l.getLast? = some (u (k + 1)) ∧ (∀ v ∈ l, v ∈ V ∧ dist v (c k) ≤ 4 * L) ∧
      pathLength l ≤ s ^ 40 := by
    intro k
    obtain ⟨i, hi⟩ := exists_square hs0 p (c k)
    have hgood := hg i (c k) (cring k) hi
    have near : ∀ v, dist v (c k) ≤ L → v ∈ sq (ctr s p i) (3 / 2 * s ^ 10) := fun v hv =>
      sq_mono (by rw [← hL]; linarith) (mem_sq_of_dist hi hv)
    have n1 : u k ∈ sq (ctr s p i) (3 / 2 * s ^ 10) := near _ ((uc k).le.trans (by linarith))
    have n2 : u (k + 1) ∈ sq (ctr s p i) (3 / 2 * s ^ 10) := by
      refine near _ ?_
      have := dist_triangle (u (k + 1)) (c (k + 1)) (c k)
      rw [dist_comm (c (k + 1))] at this
      linarith [uc (k + 1), cstep k]
    obtain ⟨l, hl, -, hh, hlast, hm, hlen⟩ := exists_route hV hgood hs (uV k) (uV (k + 1)) n1 n2
    refine ⟨l, hl, hh, hlast, fun v hv => ⟨(hm v hv).1, ?_⟩, hlen⟩
    have a := norm_le_of_sq (hm v hv).2
    have b := norm_le_of_sq hi
    have := dist_triangle v (ctr s p i) (c k)
    rw [dist_comm (ctr s p i)] at this
    rw [← hL] at a b
    linarith
  choose l hlc hlh hlt hlm hll using route
  -- the routes one after another
  obtain ⟨γ, γ0, γs⟩ : ∃ γ : ℕ → List ℂ, γ 0 = [u 0] ∧ ∀ n, γ (n + 1) = γ n ++ (l n).tail :=
    ⟨fun n => Nat.rec [u 0] (fun k g => g ++ (l k).tail) n, rfl, fun _ => rfl⟩
  have lcons : ∀ k, l k = u k :: (l k).tail := by
    intro k
    cases h : l k with
    | nil =>
      have := hlh k
      rw [h] at this
      simp at this
    | cons a r =>
      have := hlh k
      rw [h] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      rw [this, List.tail_cons]
  have γne : ∀ n, γ n ≠ [] := by
    intro n
    induction n with
    | zero => simp [γ0]
    | succ n ih => simp [γs, ih]
  have γh : ∀ n, (γ n).head? = some (u 0) := by
    intro n
    induction n with
    | zero => rw [γ0]; rfl
    | succ n ih => rw [γs, List.head?_append_of_ne_nil _ (γne n), ih]
  have γl : ∀ n, (γ n).getLast? = some (u n) := by
    intro n
    induction n with
    | zero => rw [γ0]; rfl
    | succ n ih =>
      rw [γs]
      have h := hlt n
      rw [lcons n] at h
      cases ht : (l n).tail with
      | nil =>
        rw [ht] at h
        simp only [List.getLast?_singleton, Option.some.injEq] at h
        rw [List.append_nil, ih, h]
      | cons b r =>
        rw [ht, List.getLast?_cons_cons] at h
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), h]
  have γc : ∀ n, (γ n).IsChain (fun a b => rngAdj V a b ∧ dist a b < 4 * s) := by
    intro n
    induction n with
    | zero => rw [γ0]; exact List.isChain_singleton _
    | succ n ih =>
      rw [γs]
      have h := hlc n
      rw [lcons n] at h
      have c2 := List.isChain_cons.1 h
      refine List.isChain_append.2 ⟨ih, c2.2, fun a ha b hb => ?_⟩
      rw [γl n] at ha
      cases ha
      exact c2.1 b hb
  have γm : ∀ n, ∀ v ∈ γ n, v = u 0 ∨ ∃ k < n, v ∈ l k := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [γ0] at hv
      exact Or.inl (List.mem_singleton.1 hv)
    | succ n ih =>
      intro v hv
      rcases List.mem_append.1 (γs n ▸ hv) with h | h
      · rcases ih v h with h | ⟨k, hk, h⟩
        exacts [Or.inl h, Or.inr ⟨k, by omega, h⟩]
      · exact Or.inr ⟨n, by omega, List.mem_of_mem_tail h⟩
  have γt : ∀ x n, turn x (γ n) = ∑ k ∈ Finset.range n, turn x (l k) := by
    intro x n
    induction n with
    | zero => simp [γ0, turn]
    | succ n ih =>
      rw [γs, turn_append x _ _ _ (γl n), ih, ← lcons n, Finset.sum_range_succ]
  have γp : ∀ n, pathLength (γ n) ≤ n * s ^ 40 := by
    intro n
    induction n with
    | zero => simp [γ0, pathLength]
    | succ n ih =>
      rw [γs, Rate.pathLength_append _ _ _ (γl n), ← lcons n]
      push_cast
      linarith [hll n]
  have cN : c 8000 = c 0 := by simp [hc, W8]
  have uN : u 8000 = u 0 := by simp [hu, cN]
  have inblock : ∀ v ∈ γ 8000, ∃ k, v ∈ l k := by
    intro v hv
    rcases γm _ v hv with h | ⟨k, -, h⟩
    · exact ⟨0, h ▸ List.mem_of_head? (hlh 0)⟩
    · exact ⟨k, h⟩
  have ann : ∀ v ∈ γ 8000, 596 * L ≤ dist v p ∧ dist v p ≤ 604 * L := by
    intro v hv
    obtain ⟨k, hk⟩ := inblock v hv
    have h1 := (hlm k v hk).2
    have t1 := dist_triangle v (c k) p
    have t2 := dist_triangle (c k) v p
    rw [dist_comm (c k) v] at t2
    have := dcp k
    constructor <;> linarith
  have far : ∀ x, dist x p ≤ 145 / 100 * rad s → ∀ k, 4 * L < dist x (c k) := by
    intro x hx k
    have := dist_triangle (c k) x p
    rw [dist_comm (c k) x, dcp] at this
    rw [hrad] at hx
    linarith
  have av : ∀ x, dist x p ≤ 145 / 100 * rad s → ∀ n, Avoids x (γ n) := by
    intro x hx n
    induction n with
    | zero => rw [γ0]; exact List.isChain_singleton _
    | succ n ih =>
      rw [γs]
      have h := avoids_of_disc (far x hx n) fun v hv => (hlm n v hv).2
      rw [lcons n] at h
      have c2 := List.isChain_cons.1 h
      refine List.isChain_append.2 ⟨ih, c2.2, fun a ha b hb => ?_⟩
      rw [γl n] at ha
      cases ha
      exact c2.1 b hb
  have avout : ∀ x, 155 / 100 * rad s ≤ dist x p → Avoids x (γ 8000) := by
    intro x hx
    refine avoids_of_disc (c := p) (R := 604 * L) ?_ fun v hv => (ann v hv).2
    rw [hrad] at hx
    linarith
  -- the turning about the centre
  have centre : turn p (γ 8000) = 2 * π := by
    set δ : ℕ → ℂ := fun k => (u k - p) / (c k - p) with hδ
    have cp0 : ∀ k, c k - p ≠ 0 := by
      intro k h
      have := dcp k
      rw [dist_eq_norm, h, norm_zero] at this
      linarith
    have δ1 : ∀ k, ‖δ k - 1‖ ≤ 1 / 10 := by
      intro k
      have e : δ k - 1 = (u k - c k) / (c k - p) := by
        simp only [hδ]
        rw [div_sub_one (cp0 k), sub_sub_sub_cancel_right]
      rw [e, norm_div, ← dist_eq_norm, ← dist_eq_norm, dcp, div_le_iff₀ (by positivity)]
      linarith [uc k]
    have δre : ∀ k, 0 < (δ k).re := by
      intro k
      have h := neg_le_of_abs_le ((Complex.abs_re_le_norm (δ k - 1)).trans (δ1 k))
      rw [Complex.sub_re, Complex.one_re] at h
      linarith
    have δ0 : ∀ k, δ k ≠ 0 := fun k h => by
      have := δre k
      simp [h] at this
    have one : ∀ k, turn p (l k) = θ + Complex.arg (δ (k + 1)) - Complex.arg (δ k) := by
      intro k
      have hfar : 4 * L < dist p (c k) := by
        rw [dist_comm, dcp]
        linarith
      rw [turn_disc hfar (fun v hv => (hlm k v hv).2) (hlh k) (hlt k)]
      have e : (u (k + 1) - p) / (c k - p) = W * δ (k + 1) := by
        have ec : c (k + 1) - p = W * (c k - p) := by
          rw [cp, cp, pow_succ]
          ring
        have W0 : W ≠ 0 := Complex.exp_ne_zero _
        simp only [hδ]
        rw [ec]
        have := cp0 k
        field_simp
      have argW : W.arg = θ := by
        rw [hW, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [Real.pi_gt_three]⟩
      have a := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (δre (k + 1))))
      rw [e, Complex.arg_mul (Complex.exp_ne_zero _) (δ0 _), argW]
      rw [argW]
      exact ⟨by linarith [Real.pi_gt_three, a.1], by linarith [Real.pi_gt_three, a.2]⟩
    rw [γt, Finset.sum_congr rfl fun k _ => one k]
    have tel : ∀ n, ∑ k ∈ Finset.range n, (θ + Complex.arg (δ (k + 1)) - Complex.arg (δ k))
        = n * θ + Complex.arg (δ n) - Complex.arg (δ 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have δN : δ 8000 = δ 0 := by simp only [hδ, uN, cN]
    rw [tel, δN, hθ]
    push_cast
    ring
  have v0 : ∀ x, dist x p ≤ 145 / 100 * rad s → u 0 ≠ x := by
    intro x hx e
    have := (ann (u 0) (List.mem_of_head? (γh 8000))).1
    rw [e] at this
    rw [hrad] at hx
    linarith
  refine ⟨γ 8000, γc _, ⟨u 0, γh _, uN ▸ γl _⟩, fun v hv => ?_, fun v hv => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := inblock v hv
    exact (hlm k v hk).1
  · have := ann v hv
    rw [hrad]
    constructor <;> linarith
  · rcases hx with hx | hx
    exacts [av x hx _, avout x hx]
  · have hmem : p ∈ closedBall p (145 / 100 * rad s) := mem_closedBall_self (by rw [hrad]; positivity)
    have h1 := γh 8000
    have h2 : (γ 8000).getLast? = some (u 0) := uN ▸ γl _
    rw [← centre]
    exact turn_eq_of_preconnected (convex_closedBall p _).isPreconnected h1 h2
      (fun z hz => ⟨av z (mem_closedBall.1 hz) _, v0 z (mem_closedBall.1 hz)⟩)
      (mem_closedBall.2 hx) hmem
  · refine turn_eq_zero (c := p) (R := 604 * L) (by rw [hrad] at hx; linarith)
      (fun v hv => (ann v hv).2) (γh 8000) (uN ▸ γl _)
  · exact (γp 8000).trans (le_of_eq (by norm_num))

/-! ### The way out -/

/-- In general position a vertex lies on no edge but its own. -/
lemma eq_of_mem_segment (hV : GeneralPosition V) {x a b : ℂ} (hx : x ∈ V) (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ≠ b) (h : x ∈ segment ℝ a b) : x = a ∨ x = b := by
  by_contra hcon
  rw [not_or] at hcon
  refine hV.three ![x, a, b] ?_ ?_ (cross_eq_zero_of_mem_segment h)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    exacts [hx, ha, hb]

lemma avoids_of_notMem (hV : GeneralPosition V) {x : ℂ} (hx : x ∈ V) {γ : List ℂ}
    (hγ : γ.IsChain (rngAdj V)) (hm : ∀ v ∈ γ, v ∈ V) (hxγ : x ∉ γ) : Avoids x γ := by
  refine List.isChain_iff_getElem.2 fun i hi h => ?_
  have m1 : γ[i]'(by omega) ∈ γ := List.getElem_mem _
  have m2 : γ[i + 1] ∈ γ := List.getElem_mem _
  rcases eq_of_mem_segment hV hx (hm _ m1) (hm _ m2)
    (List.isChain_iff_getElem.1 hγ i hi).1 h with e | e
  exacts [hxγ (e ▸ m1), hxγ (e ▸ m2)]

/-- **Lemma 4.1 (4).** A vertex inside the fence is joined to the fence by a route. -/
lemma exists_way_out (hE : IsNetworkRule E) (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hV : GeneralPosition V) (hs : 4 ≤ s) {γ : List ℂ} (hγ : IsFence V s p γ) {x : ℂ}
    (hx : x ∈ V) (hxγ : x ∉ γ) (ht : turn x γ ≠ 0) :
    ∃ z b, b ∈ γ ∧ E V z b ∧
      Relation.ReflTransGen (fun a c => E V a c ∧ c ∈ V ∧ c ∉ γ) x z := by
  classical
  by_contra hcon
  set R : ℂ → ℂ → Prop := fun a c => E V a c ∧ c ∈ V ∧ c ∉ γ with hR
  set Z : Set ℂ := {z | Relation.ReflTransGen R x z} with hZ
  have hsm := small hs
  have hr : 0 < rad s := by linarith
  obtain ⟨v0, h1, h2⟩ := hγ.closed
  have γchain : γ.IsChain (E V) := hγ.chain.imp fun _ _ h => hE.of_rngAdj h.1
  have Zin : ∀ z ∈ Z, z ∈ V ∧ z ∉ γ ∧ dist z p < 155 / 100 * rad s := by
    intro z hz
    have both : z ∈ V ∧ z ∉ γ ∧ turn z γ = turn x γ := by
      induction hz with
      | refl => exact ⟨hx, hxγ, rfl⟩
      | @tail b c _ e ih =>
        refine ⟨e.2.1, e.2.2, ?_⟩
        rw [← ih.2.2]
        by_contra hne
        have av1 := avoids_of_notMem hV e.2.1 (hγ.chain.imp fun _ _ h => h.1) hγ.mem e.2.2
        have av2 := avoids_of_notMem hV ih.1 (hγ.chain.imp fun _ _ h => h.1) hγ.mem ih.2.1
        have v0γ : v0 ∈ γ := List.mem_of_head? h1
        obtain ⟨v, hv, hvγ⟩ := route_meets hE hV h1 h2 γchain hγ.mem [b, c] b c
          (List.isChain_pair.2 e.1) (fun v hv => by
            rcases List.mem_pair.1 hv with rfl | rfl
            exacts [ih.1, e.2.1]) rfl rfl av2 av1 (fun h => ih.2.1 (h ▸ v0γ))
          (fun h => e.2.2 (h ▸ v0γ)) (Ne.symm hne)
        rcases List.mem_pair.1 hv with rfl | rfl
        exacts [ih.2.1 hvγ, e.2.2 hvγ]
    refine ⟨both.1, both.2.1, ?_⟩
    by_contra h
    exact ht (both.2.2 ▸ hγ.outside z (not_lt.1 h))
  set F : Set ℂ := V ∩ closedBall p (10 * rad s) with hF
  have Ffin : F.Finite := by
    refine (hfin (‖p‖ + 10 * rad s)).subset (inter_subset_inter_right _ fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    have a := norm_le_norm_add_norm_sub' w p
    rw [← dist_eq_norm] at a
    linarith [mem_closedBall.1 hw]
  have ZF : Z ⊆ F := fun z hz =>
    ⟨(Zin z hz).1, mem_closedBall.2 ((Zin z hz).2.2.le.trans (by linarith))⟩
  have v0γ : v0 ∈ γ := List.mem_of_head? h1
  have v0p := (hγ.annulus v0 v0γ).2
  have v0Z : v0 ∉ Z := fun h => (Zin v0 h).2.1 v0γ
  have v0F : v0 ∈ F := ⟨hγ.mem v0 v0γ, mem_closedBall.2 (by linarith)⟩
  set Pairs : Set (ℂ × ℂ) := Z ×ˢ (F \ Z) with hPairs
  have Pfin : Pairs.Finite := (Ffin.subset ZF).prod (Ffin.subset sdiff_subset)
  have xZ : x ∈ Z := Relation.ReflTransGen.refl
  obtain ⟨⟨z, b⟩, hzb, hmin⟩ := Set.exists_min_image Pairs (fun q => dist q.1 q.2) Pfin
    ⟨(x, v0), xZ, v0F, v0Z⟩
  obtain ⟨hz, hbF, hbZ⟩ := hzb
  dsimp only at hz hbF hbZ hmin
  have zin := Zin z hz
  have dzb : dist z b ≤ dist z v0 := hmin (z, v0) ⟨hz, v0F, v0Z⟩
  have dzv : dist z v0 < 31 / 10 * rad s := by
    have := dist_triangle z p v0
    rw [dist_comm p v0] at this
    linarith [zin.2.2]
  have zb : z ≠ b := fun h => hbZ (h ▸ hz)
  have rng : rngAdj V z b := by
    refine ⟨zb, Set.disjoint_left.2 fun q hq hqV => ?_⟩
    have q1 : dist q z < dist z b := mem_ball.1 hq.1
    have q2 : dist q b < dist z b := mem_ball.1 hq.2
    have qF : q ∈ F := by
      refine ⟨hqV, mem_closedBall.2 ?_⟩
      have := dist_triangle q z p
      linarith [zin.2.2]
    by_cases hqZ : q ∈ Z
    · have := hmin (q, b) ⟨hqZ, hbF, hbZ⟩
      dsimp only at this
      linarith
    · have := hmin (z, q) ⟨hz, qF, hqZ⟩
      dsimp only at this
      rw [dist_comm z q] at this
      linarith
  have e := hE.of_rngAdj rng
  by_cases hbγ : b ∈ γ
  · exact hcon ⟨z, b, hbγ, e, hz⟩
  · exact hbZ (Relation.ReflTransGen.tail hz ⟨e, hbF.1, hbγ⟩)

end Fence
end ProximityRoutesKPZ

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.NoThree
public import ProximityRoutesKPZ.Ch3.Trace

/-!
# No three disjoint ways between two discs

The planar part of Lemma 1.1: three walks from the circle around one place to the circle around
another, which keep out of the two discs, are pairwise disjoint, and each of which can be left for
infinity without meeting the other two or the discs, do not exist.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace ProximityRoutesKPZ
namespace Ch3

open Winding

lemma head_mem_trace : ∀ (l : List ℂ) (a : ℂ), l.head? = some a → a ∈ Trace l
  | [], _, h => by simp at h
  | [b], a, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact rfl
  | b :: d :: l, a, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact Or.inl (left_mem_segment ℝ _ _)

lemma last_mem_trace : ∀ (l : List ℂ) (a : ℂ), l.getLast? = some a → a ∈ Trace l
  | [], _, h => by simp at h
  | [b], a, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact rfl
  | b :: d :: l, a, h =>
    Or.inr (last_mem_trace (d :: l) a (by simpa using h))

lemma isPreconnected_trace : ∀ l : List ℂ, IsPreconnected (Trace l)
  | [] => isPreconnected_empty
  | [_] => isPreconnected_singleton
  | a :: b :: l =>
    IsPreconnected.union b (right_mem_segment ℝ a b) (head_mem_trace (b :: l) b rfl)
      (convex_segment a b).isPreconnected (isPreconnected_trace (b :: l))

lemma avoids_of_trace {x : ℂ} : ∀ l : List ℂ, x ∉ Trace l → Avoids x l
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: l, h => by
    rw [avoids_cons_cons]
    exact ⟨fun h1 => h (Or.inl h1), avoids_of_trace (b :: l) fun h2 => h (Or.inr h2)⟩

/-- The walk with the two centres added. -/
lemma avoids_ends {x c c' a b : ℂ} {l : List ℂ} (h1 : l.head? = some a)
    (h2 : l.getLast? = some b) (x1 : x ∉ segment ℝ c a) (x2 : x ∉ Trace l)
    (x3 : x ∉ segment ℝ b c') : Avoids x (c :: (l ++ [c'])) := by
  have inner := avoids_of_trace l x2
  unfold Avoids at inner ⊢
  rw [List.isChain_cons]
  refine ⟨fun y hy => ?_, List.isChain_append.2 ⟨inner, List.isChain_singleton _,
    fun u hu v hv => ?_⟩⟩
  · rw [List.head?_append, h1] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact x1
  · rw [h2] at hu
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
    subst hu hv
    exact x3

/-- A point of the radius towards a point of the circle. -/
lemma dist_radius {c a : ℂ} {R t : ℝ} (ha : dist a c = R) (t0 : 0 ≤ t) :
    dist (c + t * (a - c)) c = t * R := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg t0,
    ← dist_eq_norm, ha]

lemma mem_radius {c a x : ℂ} (h : x ∈ segment ℝ c a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = c + t * (a - c) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ht, e⟩ := h
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [← e]
  change c + t • (a - c) = _
  rw [Complex.real_smul]

/-- Only the end of a radius is on the circle, and radii to different points meet only at the
centre. -/
lemma radius_eq {c a a' x : ℂ} {R : ℝ} (R0 : 0 < R) (ha : dist a c = R) (ha' : dist a' c = R)
    (h : x ∈ segment ℝ c a) (h' : x ∈ segment ℝ c a') (xc : x ≠ c) : a = a' := by
  obtain ⟨t, t0, -, e⟩ := mem_radius h
  obtain ⟨s, s0, -, e'⟩ := mem_radius h'
  have d1 : dist x c = t * R := by rw [e]; exact dist_radius ha t0
  have d2 : dist x c = s * R := by rw [e']; exact dist_radius ha' s0
  have ts : t = s := mul_right_cancel₀ R0.ne' (d1.symm.trans d2)
  have tne : (t : ℂ) ≠ 0 := by
    intro t00
    apply xc
    rw [e, t00, zero_mul, add_zero]
  have := e.symm.trans e'
  rw [← ts, add_right_inj] at this
  exact sub_left_inj.1 (mul_left_cancel₀ tne this)

lemma radius_end {c a x : ℂ} {R : ℝ} (R0 : 0 < R) (ha : dist a c = R) (h : x ∈ segment ℝ c a)
    (hx : dist x c = R) : x = a := by
  obtain ⟨t, t0, -, e⟩ := mem_radius h
  have d1 : dist x c = t * R := by rw [e]; exact dist_radius ha t0
  have t1 : t = 1 := mul_right_cancel₀ R0.ne' (by rw [one_mul, ← d1, hx])
  rw [e, t1, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- **No three disjoint ways between two discs.** -/
theorem no_three_discs {c c' : ℂ} {R : ℝ} (R0 : 0 < R) (far : 2 * R < dist c c')
    (w : Fin 3 → List ℂ) (a b : Fin 3 → ℂ) (head : ∀ k, (w k).head? = some (a k))
    (last : ∀ k, (w k).getLast? = some (b k)) (on : ∀ k, dist (a k) c = R)
    (on' : ∀ k, dist (b k) c' = R) (out : ∀ k, ∀ z ∈ Trace (w k), dist z c ≤ R → z = a k)
    (out' : ∀ k, ∀ z ∈ Trace (w k), dist z c' ≤ R → z = b k)
    (disj : ∀ i j, i ≠ j → ∀ z ∈ Trace (w i), z ∉ Trace (w j)) (X : Fin 3 → Set ℂ)
    (conn : ∀ k, IsPreconnected (X k)) (meet : ∀ k, (Trace (w k) ∩ X k).Nonempty)
    (unb : ∀ k, ∀ ρ : ℝ, ∃ y ∈ X k, ρ < dist y c)
    (Xfar : ∀ k, ∀ z ∈ X k, R < dist z c ∧ R < dist z c')
    (Xd : ∀ i j, i ≠ j → ∀ z ∈ X i, z ∉ Trace (w j)) : False := by
  have am : ∀ k, a k ∈ Trace (w k) := fun k => head_mem_trace _ _ (head k)
  have bm : ∀ k, b k ∈ Trace (w k) := fun k => last_mem_trace _ _ (last k)
  have ane : ∀ i j, i ≠ j → a i ≠ a j := fun i j ij e => disj i j ij _ (am i) (e ▸ am j)
  have bne : ∀ i j, i ≠ j → b i ≠ b j := fun i j ij e => disj i j ij _ (bm i) (e ▸ bm j)
  have apart : ∀ z : ℂ, dist z c ≤ R → ¬ dist z c' ≤ R := by
    intro z h1 h2
    have := dist_triangle_left c c' z
    linarith
  have rad : ∀ (k : Fin 3), ∀ x ∈ segment ℝ c (a k), dist x c ≤ R := by
    intro k x hx
    exact mem_closedBall.1 ((convex_closedBall c R).segment_subset
      (mem_closedBall_self R0.le) (mem_closedBall.2 (on k).le) hx)
  have rad' : ∀ (k : Fin 3), ∀ x ∈ segment ℝ (b k) c', dist x c' ≤ R := by
    intro k x hx
    exact mem_closedBall.1 ((convex_closedBall c' R).segment_subset
      (mem_closedBall.2 (on' k).le) (mem_closedBall_self R0.le) hx)
  have wc : ∀ k, c ∉ Trace (w k) := by
    intro k hc
    have e := out k c hc (by rw [dist_self]; exact R0.le)
    have := on k
    rw [← e, dist_self] at this
    exact R0.ne this
  have shape : ∀ k, ∃ t, w k = a k :: t := by
    intro k
    have h := head k
    rcases e : w k with _ | ⟨z, t⟩
    · rw [e] at h
      simp at h
    · rw [e, List.head?_cons, Option.some.injEq] at h
      exact ⟨t, by rw [h]⟩
  choose tl htl using shape
  have full : ∀ k, c :: a k :: (tl k ++ [c']) = c :: (w k ++ [c']) := by
    intro k
    rw [htl k, List.cons_append]
  refine no_three (c := c) a (fun k => tl k ++ [c']) (fun k e => ?_) (fun i j ij h => ?_)
    (fun k => ?_) (fun k i j ij ik jk => ?_)
  · have := on k
    rw [e, dist_self] at this
    exact R0.ne this
  · have ni : a i - c ≠ 0 := by
      intro e
      have := on i
      rw [sub_eq_zero.1 e, dist_self] at this
      exact R0.ne this
    have nj : a j - c ≠ 0 := by
      intro e
      have := on j
      rw [sub_eq_zero.1 e, dist_self] at this
      exact R0.ne this
    have n : ‖(a i - c) / (a j - c)‖ = 1 := by
      rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, on i, on j, div_self R0.ne']
    have e1 : (a i - c) / (a j - c) = 1 := by
      have := Complex.norm_mul_exp_arg_mul_I ((a i - c) / (a j - c))
      rw [h, n] at this
      simpa using this.symm
    rw [div_eq_one_iff_eq nj, sub_left_inj] at e1
    exact ane i j ij e1
  · have x3 : c ∉ segment ℝ (b k) c' := fun h =>
      apart c (by rw [dist_self]; exact R0.le) (rad' k c h)
    have inner := avoids_of_trace (w k) (wc k)
    change Avoids c (a k :: (tl k ++ [c']))
    rw [← List.cons_append, ← htl k]
    unfold Avoids at inner ⊢
    refine List.isChain_append.2 ⟨inner, List.isChain_singleton _, fun u hu v hv => ?_⟩
    rw [last k] at hu
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
    subst hu hv
    exact x3
  · have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [small] with e he
    set x : ℂ := c + e * (a k - c) with hx
    have dx : dist x c = e * R := dist_radius (on k) he.1.le
    have xR : dist x c ≤ R := by
      rw [dx]
      exact mul_le_of_le_one_left R0.le he.2.le
    have xa : x ∈ segment ℝ c (a k) := by
      rw [segment_eq_image']
      exact ⟨e, ⟨he.1.le, he.2.le⟩, by
        change c + e • (a k - c) = x
        rw [hx, Complex.real_smul]⟩
    set S : Set ℂ := segment ℝ x (a k) ∪ Trace (w k) ∪ X k with hS
    have sub : segment ℝ x (a k) ⊆ segment ℝ c (a k) :=
      (convex_segment c (a k)).segment_subset xa (right_mem_segment ℝ c (a k))
    have Sc : IsPreconnected S := by
      have h1 : IsPreconnected (segment ℝ x (a k) ∪ Trace (w k)) :=
        IsPreconnected.union (a k) (right_mem_segment ℝ x (a k)) (am k)
          (convex_segment x (a k)).isPreconnected (isPreconnected_trace _)
      obtain ⟨z, z1, z2⟩ := meet k
      exact IsPreconnected.union z (Or.inr z1) z2 h1 (conn k)
    have nc : ∀ y ∈ segment ℝ x (a k), y ≠ c := by
      intro y hy h
      obtain ⟨t, t0, t1, ey⟩ := mem_radius hy
      have e2 : y = c + ((e + t * (1 - e) : ℝ) : ℂ) * (a k - c) := by
        rw [ey, hx]
        push_cast
        ring
      have pos : 0 < e + t * (1 - e) :=
        add_pos_of_pos_of_nonneg he.1 (mul_nonneg t0 (by linarith [he.2]))
      have d := dist_radius (on k) pos.le
      rw [← e2, h, dist_self] at d
      exact (mul_pos pos R0).ne d
    have av : ∀ m : Fin 3, m ≠ k → ∀ y ∈ S, Avoids y (c :: (w m ++ [c'])) ∧ c ≠ y := by
      intro m mk y hy
      have main : y ∉ segment ℝ c (a m) ∧ y ∉ Trace (w m) ∧ y ∉ segment ℝ (b m) c' ∧ c ≠ y := by
        rcases hy with (hy | hy) | hy
        · have y0 := nc y hy
          have yk := sub hy
          have yR := rad k y yk
          refine ⟨fun h => mk (by
              by_contra hne
              exact ane k m (Ne.symm hne) (radius_eq R0 (on k) (on m) yk h y0)),
            fun h => ?_, fun h => apart y yR (rad' m y h), y0.symm⟩
          have e1 := out m y h yR
          have := radius_end R0 (on k) yk (by rw [e1]; exact on m)
          exact ane m k mk (e1.symm.trans this)
        · have yc : c ≠ y := fun h => wc k (h ▸ hy)
          refine ⟨fun h => ?_, disj k m (Ne.symm mk) y hy, fun h => ?_, yc⟩
          · have e1 := out k y hy (rad m y h)
            have := radius_end R0 (on m) h (by rw [e1]; exact on k)
            exact ane k m (Ne.symm mk) (e1.symm.trans this)
          · have e1 := out' k y hy (rad' m y h)
            rw [segment_symm] at h
            have := radius_end R0 (on' m) h (by rw [e1]; exact on' k)
            exact bne k m (Ne.symm mk) (e1.symm.trans this)
        · obtain ⟨f1, f2⟩ := Xfar k y hy
          refine ⟨fun h => absurd (rad m y h) (not_le.2 f1), Xd k m (Ne.symm mk) y hy,
            fun h => absurd (rad' m y h) (not_le.2 f2), fun h => ?_⟩
          rw [← h, dist_self] at f1
          exact absurd f1 (not_lt.2 R0.le)
      exact ⟨avoids_ends (head m) (last m) main.1 main.2.1 main.2.2.1, main.2.2.2⟩
    have hd : ∀ m, (c :: (w m ++ [c'])).head? = some c := fun _ => rfl
    have lt : ∀ m, (c :: (w m ++ [c'])).getLast? = some c' := by
      intro m
      rw [← List.cons_append, List.getLast?_concat]
    rw [full i, full j]
    refine turn_eq_of_escape (hd i) (hd j) (lt i) (lt j) Sc (fun ρ => ?_)
      (fun y hy => ⟨(av i ik y hy).1, (av j jk y hy).1, (av i ik y hy).2⟩)
      (Or.inl (Or.inl (left_mem_segment ℝ x (a k))))
    obtain ⟨y, hy, h⟩ := unb k ρ
    exact ⟨y, Or.inr hy, h⟩

end Ch3
end ProximityRoutesKPZ

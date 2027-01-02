/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Parity
public import ProximityRoutesKPZ.Ch3.Truncate
public import ProximityRoutesKPZ.Ch3.Separate

/-!
# Chapter 3, §2: which sign

Two walks from a common start to the two ends of a vertical segment, and the segment, form a closed
curve. A connected set which does not meet the walks, and whose two ends can be joined to infinity
without meeting the curve, cannot pass from one side of the line to the other inside the segment.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace ProximityRoutesKPZ
namespace Ch3

open Winding

/-- A closed walk does not turn about a point which can be left for infinity. -/
lemma turn_zero_of_far {l : List ℂ} {c : ℂ} (h1 : l.head? = some c) (h2 : l.getLast? = some c)
    {X : Set ℂ} (hX : IsPreconnected X) (far : ∀ R : ℝ, ∃ y ∈ X, R < dist y 0)
    (av : ∀ x ∈ X, x ∉ Trace l) {x : ℂ} (hx : x ∈ X) : turn x l = 0 := by
  set R : ℝ := (l.map fun v => ‖v‖).sum with hR
  have disc : ∀ v ∈ l, dist v 0 ≤ R := by
    intro v hv
    rw [dist_zero_right]
    exact List.single_le_sum (fun z hz => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      exact norm_nonneg w) _ (List.mem_map.2 ⟨v, hv, rfl⟩)
  obtain ⟨y, hy, fy⟩ := far R
  have cm : c ∈ Trace l := head_mem_trace _ _ h1
  rw [turn_eq_of_preconnected hX h1 h2
    (fun z hz => ⟨avoids_of_trace l (av z hz), fun e => av z hz (e ▸ cm)⟩) hx hy]
  exact turn_eq_zero fy disc h1 h2

/-- **Which sign.** -/
theorem no_passage {A B : List ℂ} {o u v : ℂ} (hA : A.head? = some o) (lA : A.getLast? = some u)
    (hB : B.head? = some o) (lB : B.getLast? = some v) (vert : v.re = u.re) (up : u.im < v.im)
    {S : Set ℂ} (hS : IsPreconnected S) (sA : ∀ z ∈ S, z ∉ Trace A) (sB : ∀ z ∈ S, z ∉ Trace B)
    (inside : ∀ z ∈ S, z.re = u.re → u.im < z.im ∧ z.im < v.im)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (left : a.re < u.re) (right : u.re < b.re)
    {X Y : Set ℂ} (hX : IsPreconnected X) (hY : IsPreconnected Y) (aX : a ∈ X) (bY : b ∈ Y)
    (farX : ∀ R : ℝ, ∃ y ∈ X, R < dist y 0) (farY : ∀ R : ℝ, ∃ y ∈ Y, R < dist y 0)
    (avX : ∀ x ∈ X, x ∉ segment ℝ u v ∧ x ∉ Trace A ∧ x ∉ Trace B)
    (avY : ∀ x ∈ Y, x ∉ segment ℝ u v ∧ x ∉ Trace A ∧ x ∉ Trace B) : False := by
  obtain ⟨A', rfl⟩ : ∃ A', A = o :: A' := by
    rcases A with _ | ⟨x, A'⟩
    · simp at hA
    · simp only [List.head?_cons, Option.some.injEq] at hA
      exact ⟨A', by rw [hA]⟩
  obtain ⟨m, hm⟩ : ∃ m, B.reverse ++ A' = v :: m := by
    have h : B.reverse.head? = some v := by rw [List.head?_reverse]; exact lB
    rcases e : B.reverse with _ | ⟨x, t⟩
    · rw [e] at h
      simp at h
    · rw [e] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      exact ⟨t ++ A', by rw [h, List.cons_append]⟩
  have lastB : B.reverse.getLast? = some o := by rw [List.getLast?_reverse]; exact hB
  have close : (v :: m).getLast? = some u := by
    rw [← hm]
    rcases A' with _ | ⟨y, A''⟩
    · rw [List.append_nil, lastB]
      simpa using lA
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ← lA,
        List.getLast?_cons_cons]
  -- the walk through the segment passes through the two walks only
  have tr : ∀ z, z ∈ Trace (v :: m) → z ∈ Trace (o :: A') ∨ z ∈ Trace B := by
    intro z hz
    rw [← hm] at hz
    rcases A' with _ | ⟨y, A''⟩
    · rw [List.append_nil, trace_reverse] at hz
      exact Or.inr hz
    · rw [trace_append _ _ o y lastB rfl, trace_reverse] at hz
      rcases hz with (hz | hz) | hz
      · exact Or.inr hz
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr hz)
  have full : ∀ z, z ∉ segment ℝ u v → z ∉ Trace (o :: A') → z ∉ Trace B →
      z ∉ Trace (u :: v :: m) := by
    intro z z1 z2 z3 h
    rcases h with h | h
    · exact z1 h
    · exact (tr z h).elim z2 z3
  have head : (u :: v :: m).head? = some u := rfl
  have last : (u :: v :: m).getLast? = some u := by
    rw [List.getLast?_cons_cons]
    exact close
  have za : Winding.turn a (u :: v :: m) = 0 := turn_zero_of_far head last hX farX
    (fun x hx => full x (avX x hx).1 (avX x hx).2.1 (avX x hx).2.2) aX
  have zb : Winding.turn b (u :: v :: m) = 0 := turn_zero_of_far head last hY farY
    (fun x hx => full x (avY x hx).1 (avY x hx).2.1 (avY x hx).2.2) bY
  exact no_single_crossing vert up close hS
    (fun z hz => avoids_of_trace _ fun h => (tr z h).elim (sA z hz) (sB z hz))
    inside ha hb left right za zb

end Ch3
end ProximityRoutesKPZ

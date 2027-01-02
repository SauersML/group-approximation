/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Sides
public import ProximityRoutesKPZ.Ch3.Linear

/-!
# Chapter 3, §2: which sign, in the frame of the tail

The closed curve argument of `no_passage`, for the coordinates `frame p e` in which the direction
`e` of the tail is the real axis.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Complex

namespace ProximityRoutesKPZ
namespace Ch3

lemma frame_affine (p e a b : ℂ) (s t : ℝ) (st : s + t = 1) :
    frame p e (s • a + t • b) = s • frame p e a + t • frame p e b := by
  have h : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast st
  unfold frame
  simp only [real_smul]
  linear_combination (p * (starRingEnd ℂ) e) * h

lemma frame_segment (p e a b : ℂ) :
    segment ℝ (frame p e a) (frame p e b) = frame p e '' segment ℝ a b := by
  ext z
  constructor
  · rintro ⟨s, t, s0, t0, st, rfl⟩
    exact ⟨_, ⟨s, t, s0, t0, st, rfl⟩, frame_affine p e a b s t st⟩
  · rintro ⟨w, ⟨s, t, s0, t0, st, rfl⟩, rfl⟩
    exact ⟨s, t, s0, t0, st, (frame_affine p e a b s t st).symm⟩

lemma trace_frame (p e : ℂ) : ∀ l : List ℂ, Trace (l.map (frame p e)) = frame p e '' Trace l
  | [] => (image_empty _).symm
  | [a] => (image_singleton).symm
  | a :: b :: l => by
    have ih := trace_frame p e (b :: l)
    change segment ℝ (frame p e a) (frame p e b) ∪ Trace ((b :: l).map (frame p e))
      = frame p e '' (segment ℝ a b ∪ Trace (b :: l))
    rw [ih, frame_segment, image_union]

lemma frame_injective {p e : ℂ} (he : ‖e‖ = 1) : Function.Injective (frame p e) := by
  intro a b h
  have k := norm_frame_sub (p := p) he a b
  rw [h, sub_self, norm_zero] at k
  exact sub_eq_zero.1 (norm_eq_zero.1 k.symm)

lemma continuous_frame (p e : ℂ) : Continuous (frame p e) :=
  (continuous_id.sub continuous_const).mul continuous_const

/-- Unbounded sets stay unbounded in a frame. -/
lemma far_frame {p e : ℂ} (he : ‖e‖ = 1) {X : Set ℂ} (far : ∀ R : ℝ, ∃ y ∈ X, R < dist y 0) :
    ∀ R : ℝ, ∃ y ∈ frame p e '' X, R < dist y 0 := by
  intro R
  obtain ⟨y, hy, h⟩ := far (R + ‖p‖)
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rw [dist_zero_right, norm_frame he]
  rw [dist_zero_right] at h
  have := norm_sub_norm_le y p
  linarith

/-- **Which sign**, in the frame of the direction `e` at `p`. The walks `A` and `B` from `o` end at
the ends `u`, `v` of a segment across the direction `e`. -/
theorem no_passage_frame {p e : ℂ} (he : ‖e‖ = 1) {A B : List ℂ} {o u v : ℂ}
    (hA : A.head? = some o) (lA : A.getLast? = some u) (hB : B.head? = some o)
    (lB : B.getLast? = some v) (vert : (frame p e v).re = (frame p e u).re)
    (up : (frame p e u).im < (frame p e v).im) {S : Set ℂ} (hS : IsPreconnected S)
    (sA : ∀ z ∈ S, z ∉ Trace A) (sB : ∀ z ∈ S, z ∉ Trace B)
    (inside : ∀ z ∈ S, (frame p e z).re = (frame p e u).re →
      (frame p e u).im < (frame p e z).im ∧ (frame p e z).im < (frame p e v).im)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (left : (frame p e a).re < (frame p e u).re)
    (right : (frame p e u).re < (frame p e b).re)
    {X Y : Set ℂ} (hX : IsPreconnected X) (hY : IsPreconnected Y) (aX : a ∈ X) (bY : b ∈ Y)
    (farX : ∀ R : ℝ, ∃ y ∈ X, R < dist y 0) (farY : ∀ R : ℝ, ∃ y ∈ Y, R < dist y 0)
    (avX : ∀ x ∈ X, x ∉ segment ℝ u v ∧ x ∉ Trace A ∧ x ∉ Trace B)
    (avY : ∀ x ∈ Y, x ∉ segment ℝ u v ∧ x ∉ Trace A ∧ x ∉ Trace B) : False := by
  set g := frame p e with hg
  have inj : Function.Injective g := frame_injective he
  have out : ∀ (T : Set ℂ) (x : ℂ), x ∉ T → g x ∉ g '' T := by
    rintro T x hx ⟨y, hy, k⟩
    exact hx (inj k ▸ hy)
  have tr : ∀ (l : List ℂ) (x : ℂ), x ∉ Trace l → g x ∉ Trace (l.map g) := by
    intro l x hx
    rw [hg, trace_frame]
    exact out _ _ hx
  have sg : ∀ x : ℂ, x ∉ segment ℝ u v → g x ∉ segment ℝ (g u) (g v) := by
    intro x hx
    rw [hg, frame_segment]
    exact out _ _ hx
  have cg : Continuous g := continuous_frame p e
  refine no_passage (A := A.map g) (B := B.map g) (o := g o) (u := g u) (v := g v)
    (by rw [List.head?_map, hA]; rfl) (by rw [List.getLast?_map, lA]; rfl)
    (by rw [List.head?_map, hB]; rfl) (by rw [List.getLast?_map, lB]; rfl) vert up
    (hS.image g cg.continuousOn) ?_ ?_ ?_ (mem_image_of_mem g ha) (mem_image_of_mem g hb) left
    right (hX.image g cg.continuousOn) (hY.image g cg.continuousOn) (mem_image_of_mem g aX)
    (mem_image_of_mem g bY) (far_frame he farX) (far_frame he farY) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact tr _ _ (sA z hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact tr _ _ (sB z hz)
  · rintro _ ⟨z, hz, rfl⟩ h
    exact inside z hz h
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨sg _ (avX x hx).1, tr _ _ (avX x hx).2.1, tr _ _ (avX x hx).2.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨sg _ (avY x hx).1, tr _ _ (avY x hx).2.1, tr _ _ (avY x hx).2.2⟩

end Ch3
end ProximityRoutesKPZ

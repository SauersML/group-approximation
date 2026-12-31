/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A forest made of roads leads out of every region

Lemma 3 of the written proof of the linear bound for route lengths. `X` is a finite set of points,
`R` a symmetric set of admissible pairs and `O ⊆ X` the points of the outer layers. If the shortest
pair leaving a set which avoids `O` is always admissible, then every point is joined to `O` by
*useful* pairs, the midpoints of different useful pairs are far apart compared with their lengths,
and no point of `X` is in the lune of a useful pair.
-/

@[expose] public section

set_option autoImplicit false

open Set Relation

namespace ProximityRoutesKPZ
namespace Forest

variable (X O : Set ℂ) (R : ℂ → ℂ → Prop)

/-- The component of `b` in the graph of the admissible pairs shorter than `d`. -/
def comp (d : ℝ) (b : ℂ) : Set ℂ :=
  {z | ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ R u v ∧ dist u v < d) b z}

/-- A useful pair, oriented: the component of `b` below the length of the pair contains neither `a`
nor a point of `O`. -/
structure Oriented (a b : ℂ) : Prop where
  memA : a ∈ X
  memB : b ∈ X
  adm : R a b
  notMem : a ∉ comp X R (dist a b) b
  avoid : Disjoint (comp X R (dist a b) b) O

/-- A useful pair. -/
def Useful (a b : ℂ) : Prop := Oriented X O R a b ∨ Oriented X O R b a

/-- The assumption on the region: the shortest pair which leaves a set without points of `O` is
admissible. -/
def ShortestAdmissible : Prop :=
  ∀ A ⊆ X, Disjoint A O → ∀ a ∈ X \ A, ∀ b ∈ A,
    (∀ a' ∈ X \ A, ∀ b' ∈ A, dist a b ≤ dist a' b') → R a b

variable {X O R}

lemma comp_subset {d : ℝ} {b : ℂ} (hb : b ∈ X) : comp X R d b ⊆ X := by
  intro z hz
  induction hz with
  | refl => exact hb
  | tail _ h _ => exact h.2.1

lemma exists_shortest_leaving (hX : X.Finite) {A : Set ℂ} (hA : A ⊆ X) (hAne : A.Nonempty)
    (hout : (X \ A).Nonempty) :
    ∃ a ∈ X \ A, ∃ b ∈ A, ∀ a' ∈ X \ A, ∀ b' ∈ A, dist a b ≤ dist a' b' := by
  have hfin : ((X \ A) ×ˢ A).Finite := (hX.subset sdiff_subset).prod (hX.subset hA)
  obtain ⟨q, hq, hmin⟩ := hfin.exists_minimalFor (fun q => dist q.1 q.2) _ (hout.prod hAne)
  refine ⟨q.1, hq.1, q.2, hq.2, fun a' ha' b' hb' => ?_⟩
  rcases le_total (dist q.1 q.2) (dist a' b') with h | h
  · exact h
  · exact hmin (show (a', b') ∈ (X \ A) ×ˢ A from ⟨ha', hb'⟩) h

/-- (2) The points outside the component of a useful pair are far from the component. -/
lemma Oriented.far (hX : X.Finite) (hR : ∀ u v, R u v → R v u) (hs : ShortestAdmissible X O R)
    {a b : ℂ} (h : Oriented X O R a b) :
    ∀ z ∈ X \ comp X R (dist a b) b, ∀ w ∈ comp X R (dist a b) b, dist a b ≤ dist z w := by
  set A := comp X R (dist a b) b with hA
  have hAX : A ⊆ X := comp_subset h.memB
  intro z hz w hw
  obtain ⟨u, hu, v, hv, hmin⟩ :=
    exists_shortest_leaving hX hAX ⟨w, hw⟩ ⟨z, hz⟩
  have hadm : R u v := hs A hAX h.avoid u hu v hv hmin
  have hge : dist a b ≤ dist u v := by
    by_contra hlt
    rw [not_le, dist_comm u v] at hlt
    exact hu.2 (ReflTransGen.tail hv ⟨hAX hv, hu.1, hR _ _ hadm, hlt⟩)
  exact hge.trans (hmin z hz w hw)

/-- (2) No point of `X` is in the lune of a useful pair. -/
lemma Oriented.lune (hX : X.Finite) (hR : ∀ u v, R u v → R v u) (hs : ShortestAdmissible X O R)
    {a b : ℂ} (h : Oriented X O R a b) :
    Disjoint (Metric.ball a (dist a b) ∩ Metric.ball b (dist a b)) X := by
  refine Set.disjoint_left.2 fun z hz hzX => ?_
  have h1 : dist z a < dist a b := hz.1
  have h2 : dist z b < dist a b := hz.2
  by_cases hzA : z ∈ comp X R (dist a b) b
  · have := h.far hX hR hs a ⟨h.memA, h.notMem⟩ z hzA
    rw [dist_comm z a] at h1
    exact absurd this (not_le.2 h1)
  · have := h.far hX hR hs z ⟨hzX, hzA⟩ b ReflTransGen.refl
    exact absurd this (not_le.2 h2)

/-- (3) The midpoints of two useful pairs are far apart compared with the longer one. -/
lemma Oriented.midpoint_far (hX : X.Finite) (hR : ∀ u v, R u v → R v u)
    (hs : ShortestAdmissible X O R) {a b u v : ℂ} (h : Oriented X O R a b) (hu : u ∈ X)
    (hv : v ∈ X) (huv : R u v) (hlt : dist u v < dist a b) :
    (Real.sqrt 3 - 1) / 2 * dist a b ≤ dist ((a + b) / 2) ((u + v) / 2) := by
  set d := dist a b with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have key : ∃ q : ℂ, (q = a ∨ q = b) ∧ d ≤ dist q u ∧ d ≤ dist q v := by
    by_cases huA : u ∈ comp X R d b
    · have hvA : v ∈ comp X R d b := ReflTransGen.tail huA ⟨hu, hv, huv, hlt⟩
      exact ⟨a, Or.inl rfl, h.far hX hR hs a ⟨h.memA, h.notMem⟩ u huA,
        h.far hX hR hs a ⟨h.memA, h.notMem⟩ v hvA⟩
    · have hvA : v ∉ comp X R d b := fun hvA =>
        huA (ReflTransGen.tail hvA ⟨hv, hu, hR _ _ huv, by rwa [dist_comm]⟩)
      have far : ∀ z ∈ X, z ∉ comp X R d b → d ≤ dist b z := by
        intro z hz hzA
        rw [dist_comm]
        exact h.far hX hR hs z ⟨hz, hzA⟩ b ReflTransGen.refl
      exact ⟨b, Or.inr rfl, far u hu huA, far v hv hvA⟩
  obtain ⟨q, hq, hqu, hqv⟩ := key
  have hmid : dist ((a + b) / 2) q = d / 2 := by
    rw [hd, dist_eq_norm, dist_eq_norm]
    rcases hq with rfl | rfl
    · rw [show (q + b) / 2 - q = (b - q) / 2 by ring, norm_div, norm_sub_rev]; norm_num
    · rw [show (a + q) / 2 - q = (a - q) / 2 by ring, norm_div]; norm_num
  have hpar : dist q u ^ 2 + dist q v ^ 2
      = 2 * dist q ((u + v) / 2) ^ 2 + dist u v ^ 2 / 2 := by
    have sq : ∀ x y : ℂ, dist x y ^ 2 = Complex.normSq (x - y) := by
      intro x y
      rw [Complex.normSq_eq_norm_sq, dist_eq_norm]
    have e : (u + v) / 2 = (2⁻¹ : ℝ) • (u + v) := by
      rw [Complex.real_smul]; push_cast; ring
    simp only [sq, e, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im]
    ring
  have hqm : Real.sqrt 3 / 2 * d ≤ dist q ((u + v) / 2) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : d ^ 2 ≤ dist q u ^ 2 := pow_le_pow_left₀ hd0 hqu 2
    have h2 : d ^ 2 ≤ dist q v ^ 2 := pow_le_pow_left₀ hd0 hqv 2
    have h4 : dist u v ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg hlt.le 2
    refine (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
    rw [mul_pow, div_pow, h3]
    nlinarith
  have htri := dist_triangle q ((a + b) / 2) ((u + v) / 2)
  rw [dist_comm q ((a + b) / 2), hmid] at htri
  linarith

/-- (4) Every point is joined to `O` by useful pairs. -/
theorem exists_useful_path (hX : X.Finite) (hR : ∀ u v, R u v → R v u)
    (hs : ShortestAdmissible X O R) (hOX : O ⊆ X) (hO : O.Nonempty) {x : ℂ} (hx : x ∈ X) :
    ∃ o ∈ O, ReflTransGen (Useful X O R) x o := by
  by_contra hcon
  push Not at hcon
  set A := {z | z ∈ X ∧ ReflTransGen (Useful X O R) x z} with hA
  have hAX : A ⊆ X := fun z hz => hz.1
  have hxA : x ∈ A := ⟨hx, ReflTransGen.refl⟩
  have hAO : Disjoint A O := Set.disjoint_left.2 fun z hz hzO => hcon z hzO hz.2
  obtain ⟨o, ho⟩ := hO
  have hout : (X \ A).Nonempty := ⟨o, hOX ho, fun h => Set.disjoint_left.1 hAO h ho⟩
  obtain ⟨a, ha, b, hb, hmin⟩ := exists_shortest_leaving hX hAX ⟨x, hxA⟩ hout
  have hadm : R a b := hs A hAX hAO a ha b hb hmin
  have hcomp : comp X R (dist a b) b ⊆ A := by
    intro z hz
    induction hz with
    | refl => exact hb
    | @tail y z _ hstep ih =>
      by_contra hzA
      have := hmin z ⟨hstep.2.1, hzA⟩ y ih
      rw [dist_comm z y] at this
      exact absurd hstep.2.2.2 (not_lt.2 this)
  have huse : Oriented X O R a b :=
    ⟨ha.1, hAX hb, hadm, fun h => ha.2 (hcomp h), hAO.mono_left hcomp⟩
  exact ha.2 ⟨ha.1, hb.2.tail (Or.inr huse)⟩

end Forest
end ProximityRoutesKPZ

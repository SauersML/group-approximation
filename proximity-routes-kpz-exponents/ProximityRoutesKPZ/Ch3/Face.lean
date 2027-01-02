/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Reach

/-!
# Chapter 3, §4: contacts near the right face

Near the right face the cost to the face is small, so the values of the contacts lie in a short
interval, and there are few of them.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

/-- From a low point of a contact near the right face, the face is reached at a small cost. -/
lemma toRight_small {M : Map} {L J : ℕ} {q : ℤ × ℤ} (h : Regular M J q)
    (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {x : ℂ} (mx : OnMap M x)
    (dx : dist x (xc q) < sa L ^ 7) (small : sa L ^ 7 ≤ sa J)
    (face : M.n - (xc q).re ≤ sa J) :
    toRight M x ≤ sa J ^ 5 / 10 := by
  have hv := h.valid
  have a6 := sa_big J
  set e : ℂ := ⟨M.n, (xc q).im⟩ with he
  have es : e ∈ strip M := ⟨hv.n_nonneg, le_rfl⟩
  have me : OnMap M e := ⟨es, Or.inr (Or.inr rfl)⟩
  have de : dist e (xc q) ≤ 145 / 100 * sa J := by
    have c := h.centre
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have x1 : (e - xc q).re = M.n - (xc q).re := by rw [Complex.sub_re]
    have x2 : (e - xc q).im = 0 := by
      rw [Complex.sub_im]
      exact sub_self _
    rw [x1, x2, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.2 c.2)]
    linarith
  have c := cheap_near h mx me (dx.le.trans (by linarith)) de
  exact (toRight_le hv x es rfl).trans c.2

/-- **The contacts near the right face are few.** -/
theorem count_face (μ : ℝ) (μ1 : 1 ≤ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Map), M.μ = μ → Connected M → ∀ (S : Sources), S.o₁.re = 0 →
      S.o₂.re = 0 → ∀ (L J : ℕ), L ≤ J → sa L ^ 7 ≤ sa J → ∀ (Q : Finset (ℤ × ℤ)),
      (∀ q ∈ Q, Regular M L q ∧ Regular M J q ∧ Contact M S (xc q) (sa L ^ 7) (tol L) ∧
        M.n - (xc q).re ≤ sa J) →
      (Q.card : ℝ) ≤ C * (sa L ^ 42 + sa J ^ 5 / 10 + tol L) ^ 10 := by
  obtain ⟨C, C0, count⟩ := count_contacts μ μ1
  refine ⟨C, C0, fun M eμ conn S s1 s2 L J LJ small Q hQ => ?_⟩
  have low : ∀ q : ℤ × ℤ, ∃ x : ℂ, q ∈ Q → Site M S (xc q) L (tol L) x := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨x, mx, dx, lo⟩ := (hQ q h).2.2.1.low
      exact ⟨x, fun _ => ⟨mx, dx, lo⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using low
  have t0 : 0 ≤ sa J ^ 5 / 10 + tol L := by
    have u : 0 ≤ sa J ^ 5 := pow_nonneg (by linarith [sa_big J]) _
    have v : 0 ≤ tol L := pow_nonneg (pow_nonneg (by linarith [sa_big L]) _) _
    linarith
  have k := count M eμ conn S s1 s2 L Q x (best M S - sa J ^ 5 / 10) (sa J ^ 5 / 10 + tol L)
    t0 fun q hq => by
      obtain ⟨r, rJ, c, face⟩ := hQ q hq
      have s := hx q hq
      have hv := r.valid
      have t := toRight_small rJ conn s.map s.near small face
      have b := best_le hv conn s1 s2 s.map
      have l := s.low
      have t' := toRight_nonneg' hv (x q)
      exact ⟨r, c, s, by constructor <;> linarith⟩
  have e : sa L ^ 42 + (sa J ^ 5 / 10 + tol L) = sa L ^ 42 + sa J ^ 5 / 10 + tol L := by ring
  rwa [e] at k

end Ch3
end ProximityRoutesKPZ

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Change
public import QuaternionicCayleyMERigidity.Taut.Integrable.Retract

/-!
# A section that is pulled towards another one

Let `z` and `o` be two sections with values in a hyperbolic group, and let `l` and `R` be natural
numbers. `exists_pulled_section` gives a section `w` with these properties. Where `z` is within `l`
of `o`, nothing changes. Where the distance is at most `R`, the new distance is at most `l`. No
point moves by more than `R`, and the displacement grows by at most twice the displacement of `o`
and `4 δ`.
-/

set_option autoImplicit false

@[expose] public section

open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-- The new distance as a function of the old one. -/
def pull (l R t : ℕ) : ℕ := min t l + (t - R)

theorem pull_le {l R : ℕ} (hlR : l ≤ R) (t : ℕ) : pull l R t ≤ t := by
  unfold pull
  omega

theorem pull_of_le {l R t : ℕ} (hlR : l ≤ R) (h : t ≤ l) : pull l R t = t := by
  unfold pull
  omega

theorem pull_le_of_le {l R t : ℕ} (h : t ≤ R) : pull l R t ≤ l := by
  unfold pull
  omega

theorem sub_pull_le (l R t : ℕ) : t ≤ pull l R t + R := by
  unfold pull
  omega

theorem pull_le_add {l R : ℕ} (hlR : l ≤ R) {t t' a : ℕ} (h : t ≤ t' + a) :
    pull l R t ≤ pull l R t' + a := by
  unfold pull
  omega

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  {S : Finset G} {T : Set H} {c : G → X → H} {δ : ℕ}

theorem exists_pulled_section [Countable H] (hT : IsSymmetricGeneratingSet T)
    (hδ : IsFourPointHyperbolic T δ) {z o : X → H} (hz : HasLevels z) (ho : HasLevels o)
    {l R : ℕ} (hlR : l ≤ R) :
    ∃ w : X → H, HasLevels w ∧ (∀ x, wordDist T (o x) (z x) ≤ l → w x = z x) ∧
      (∀ x, wordDist T (z x) (w x) ≤ R) ∧
      (∀ x, wordDist T (o x) (z x) ≤ R → wordDist T (o x) (w x) ≤ l) ∧
      ∀ x, disp S T c w x ≤ disp S T c z x + 2 * disp S T c o x + 4 * δ := by
  obtain ⟨P, hP⟩ := exists_pointAt hT
  let w : X → H := fun x => P (o x) (z x) (pull l R (wordDist T (o x) (z x)))
  have hw : ∀ x, wordDist T (o x) (w x) = pull l R (wordDist T (o x) (z x)) ∧
      wordDist T (o x) (w x) + wordDist T (w x) (z x) = wordDist T (o x) (z x) := fun x =>
    hP (o x) (z x) _ (pull_le hlR _)
  refine ⟨w, ho.map₂ hz fun a b => P a b (pull l R (wordDist T a b)), fun x hx => ?_, fun x => ?_,
    fun x hx => ?_, fun x => disp_le fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := hw x
    rw [pull_of_le hlR hx] at h1
    exact (wordDist_eq_zero_iff hT _ _).1 (by omega)
  · obtain ⟨h1, h2⟩ := hw x
    have h3 := sub_pull_le l R (wordDist T (o x) (z x))
    rw [wordDist_comm hT]
    omega
  · rw [(hw x).1]
    exact pull_le_of_le hx
  · obtain ⟨h1, h2⟩ := hw x
    obtain ⟨h3, h4⟩ := hw (s • x)
    have e1 := le_disp (T := T) (c := c) z hs x
    have e2 := le_disp (T := T) (c := c) o hs x
    have t1 := wordDist_triangle hT (o (s • x)) (c s x * o x) (z (s • x))
    have t2 := wordDist_triangle hT (c s x * o x) (c s x * z x) (z (s • x))
    have t3 := wordDist_triangle hT (c s x * o x) (o (s • x)) (c s x * z x)
    have t4 := wordDist_triangle hT (o (s • x)) (z (s • x)) (c s x * z x)
    have t5 := wordDist_left_invariant T (c s x) (o x) (z x)
    have t6 := wordDist_comm hT (c s x * z x) (z (s • x))
    have t7 := wordDist_comm hT (c s x * o x) (o (s • x))
    have p1 : pull l R (wordDist T (o (s • x)) (z (s • x))) ≤
        pull l R (wordDist T (o x) (z x)) +
          (wordDist T (z (s • x)) (c s x * z x) + wordDist T (o (s • x)) (c s x * o x)) :=
      pull_le_add hlR (by omega)
    have p2 : pull l R (wordDist T (o x) (z x)) ≤
        pull l R (wordDist T (o (s • x)) (z (s • x))) +
          (wordDist T (z (s • x)) (c s x * z x) + wordDist T (o (s • x)) (c s x * o x)) :=
      pull_le_add hlR (by omega)
    have h5 := wordDist_retract_le hT hδ (o := o (s • x)) (o' := c s x * o x) (y := z (s • x))
      (y' := c s x * z x) (m := w (s • x)) (m' := c s x * w x)
      (i := pull l R (wordDist T (o (s • x)) (z (s • x))))
      (i' := pull l R (wordDist T (o x) (z x))) h3 h4
      (by rw [wordDist_left_invariant]; exact h1)
      (by rw [wordDist_left_invariant, wordDist_left_invariant, wordDist_left_invariant]; exact h2)
      (by omega) (by omega)
    omega

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable

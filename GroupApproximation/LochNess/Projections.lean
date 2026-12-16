import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Projections, and the at most six bad places of a triangle

A group `H` acts on a set `Ω` of "lines". Every line `X` has a projection `proj W X` to every
other line `W`. The axioms are the exact form of the projection axioms that Bestvina, Bromberg,
Fujiwara and Sisto prove in arXiv:1711.08722 (Theorem 4.1 and Lemma 4.13).

The result of this file is `ProjectionSystem.card_bad_le`: for three lines `X`, `Y`, `Z` there
are at most six lines `W` that see three different projections, two of them far apart.

**What this is.** This file belongs to the algebraic half of the index two theorem for the mapping
class group of the Loch Ness monster surface. It is about abstract groups and is not yet a proof
about the surface. The four geometric inputs are assumptions of the final theorem
`exists_index_two_quotient` in `Descent.lean`: the projections with their axioms, the lines with the
elements that move along them, the infinite products over disjoint rings, and the kernel of the map
that forgets the point.
-/

namespace GroupApproximation.LochNess

/-- Lines with exact projections. `S` is the set of possible values of projections. In the example
in mind they are subsets of the lines, and `dist s t` is the diameter of `s ∪ t`; so `dist s s` need
not be `0`. Projections to different lines may lie in different spaces. Their distance has no
meaning, and the triangle inequality is only asked for projections to the same line. -/
structure ProjectionSystem (H Ω S : Type*) [Group H] [MulAction H Ω] [MulAction H S] where
  /-- `proj W X` is the projection of `X` to `W`. It has no meaning for `W = X`; there any choice
  that respects the action will do, for example `W` itself. -/
  proj : Ω → Ω → S
  /-- The diameter of the union of two projections. -/
  dist : S → S → ℝ
  /-- The constant of the axioms. -/
  bound : ℝ
  proj_smul : ∀ (g : H) (W X : Ω), proj (g • W) (g • X) = g • proj W X
  dist_smul : ∀ (g : H) (s t : S), dist (g • s) (g • t) = dist s t
  dist_comm : ∀ s t, dist s t = dist t s
  /-- The triangle inequality, for projections to the same line. -/
  dist_triangle : ∀ W X Y Z, W ≠ X → W ≠ Y → W ≠ Z →
    dist (proj W X) (proj W Z) ≤ dist (proj W X) (proj W Y) + dist (proj W Y) (proj W Z)
  /-- If `X` and `Z` are far apart seen from `W`, then `Z` sees `X` and `W` at the same place. -/
  proj_eq : ∀ W X Z, W ≠ X → W ≠ Z → X ≠ Z → bound < dist (proj W X) (proj W Z) →
    proj Z X = proj Z W
  /-- Projections are bounded. -/
  dist_self_le : ∀ W X, W ≠ X → dist (proj W X) (proj W X) ≤ bound
  /-- Two lines are far apart only seen from finitely many others. -/
  finite_far : ∀ X Z, {W | W ≠ X ∧ W ≠ Z ∧ bound < dist (proj W X) (proj W Z)}.Finite

namespace ProjectionSystem

variable {H Ω S : Type*} [Group H] [MulAction H Ω] [MulAction H S]
  (P : ProjectionSystem H Ω S)

/-- The distance of `X` and `Z` seen from `W`. -/
def far (W X Z : Ω) : ℝ := P.dist (P.proj W X) (P.proj W Z)

theorem far_comm (W X Z : Ω) : P.far W X Z = P.far W Z X := P.dist_comm _ _

theorem far_triangle {W X Y Z : Ω} (hX : W ≠ X) (hY : W ≠ Y) (hZ : W ≠ Z) :
    P.far W X Z ≤ P.far W X Y + P.far W Y Z :=
  P.dist_triangle W X Y Z hX hY hZ

theorem far_smul (g : H) (W X Z : Ω) : P.far (g • W) (g • X) (g • Z) = P.far W X Z := by
  simp only [far, P.proj_smul, P.dist_smul]

theorem proj_eq_of_far {W X Z : Ω} (hX : W ≠ X) (hZ : W ≠ Z) (hXZ : X ≠ Z)
    (h : P.bound < P.far W X Z) : P.proj Z X = P.proj Z W :=
  P.proj_eq W X Z hX hZ hXZ h

theorem ne_of_far {W X Z : Ω} (hX : W ≠ X) (h : P.bound < P.far W X Z) : X ≠ Z := by
  intro e
  rw [← e] at h
  exact absurd (P.dist_self_le W X hX) (not_le.2 h)

theorem bound_nonneg {W X : Ω} (h : W ≠ X) : 0 ≤ P.bound := by
  have h1 := P.dist_self_le W X h
  have h2 := P.dist_triangle W X X X h h h
  linarith

/-- Seen from all other lines, two lines have a bounded distance. -/
theorem exists_far_le (X Z : Ω) : ∃ R, ∀ W, W ≠ X → W ≠ Z → P.far W X Z ≤ R := by
  obtain ⟨R, hR⟩ := ((P.finite_far X Z).image fun W => P.far W X Z).bddAbove
  refine ⟨max R P.bound, fun W hX hZ => ?_⟩
  by_cases h : P.bound < P.far W X Z
  · exact (hR ⟨W, ⟨hX, hZ, h⟩, rfl⟩).trans (le_max_left _ _)
  · exact (not_lt.1 h).trans (le_max_right _ _)

/-- `W` comes before `W'` on the way from `X` to `Y`. -/
def Before (X Y W W' : Ω) : Prop :=
  P.proj W' X = P.proj W' W ∧ P.proj W W' = P.proj W Y

/-- Two lines from which `X` and `Y` are far apart are ordered on the way from `X` to `Y`. -/
theorem before_or_before {X Y W W' : Ω} (hWX : W ≠ X) (hWY : W ≠ Y) (hWX' : W' ≠ X)
    (hWY' : W' ≠ Y) (hne : W ≠ W') (h : 2 * P.bound < P.far W X Y)
    (h' : 2 * P.bound < P.far W' X Y) : P.Before X Y W W' ∨ P.Before X Y W' W := by
  have h0 := P.bound_nonneg hWX
  have htri := P.far_triangle hWX hne hWY
  by_cases h1 : P.bound < P.far W X W'
  · left
    have e : P.proj W' X = P.proj W' W := P.proj_eq_of_far hWX hne hWX'.symm h1
    refine ⟨e, ?_⟩
    have h2 : P.bound < P.far W' Y W := by
      rw [P.far_comm]
      unfold far
      rw [← e]
      change P.bound < P.far W' X Y
      linarith
    exact (P.proj_eq_of_far hWY' hne.symm hWY.symm h2).symm
  · right
    have h1' : P.bound < P.far W Y W' := by
      rw [P.far_comm]
      linarith [not_lt.1 h1]
    have e : P.proj W' Y = P.proj W' W := P.proj_eq_of_far hWY hne hWY'.symm h1'
    have h2 : P.bound < P.far W' X W := by
      unfold far
      rw [← e]
      change P.bound < P.far W' X Y
      linarith
    exact ⟨P.proj_eq_of_far hWX' hne.symm hWX.symm h2, e.symm⟩

/-- `W` sees three different projections of `X`, `Y`, `Z`, and the first two are far apart. -/
structure BadPair (X Y Z W : Ω) : Prop where
  neX : W ≠ X
  neY : W ≠ Y
  neZ : W ≠ Z
  xy : P.proj W X ≠ P.proj W Y
  yz : P.proj W Y ≠ P.proj W Z
  xz : P.proj W X ≠ P.proj W Z
  far : 2 * P.bound < P.far W X Y

variable {P} in
/-- A bad line has no bad line behind it, or no bad line before it. -/
theorem BadPair.first_or_last {X Y Z W : Ω} (h : P.BadPair X Y Z W) :
    (∀ W', P.BadPair X Y Z W' → W ≠ W' → ¬ P.Before X Y W W') ∨
      ∀ W', P.BadPair X Y Z W' → W ≠ W' → ¬ P.Before X Y W' W := by
  by_cases h1 : P.bound < P.far W Z Y
  · left
    intro W' h' hne hb
    have h2 : P.bound < P.far W Z W' := by
      unfold ProjectionSystem.far
      rw [hb.2]
      exact h1
    have e : P.proj W' Z = P.proj W' W := P.proj_eq_of_far h.neZ hne h'.neZ.symm h2
    exact h'.xz (hb.1.trans e.symm)
  · right
    intro W' h' hne hb
    have h2 : P.bound < P.far W Z W' := by
      have htri := P.far_triangle h.neX h.neZ h.neY
      have hf := h.far
      have h3 : P.bound < P.far W Z X := by
        rw [P.far_comm]
        linarith [not_lt.1 h1]
      unfold ProjectionSystem.far
      rw [← hb.1]
      exact h3
    have e : P.proj W' Z = P.proj W' W := P.proj_eq_of_far h.neZ hne h'.neZ.symm h2
    exact h'.yz (hb.2.symm.trans e.symm)

/-- At most two lines are bad with the first two projections far apart. -/
theorem card_badPair_le {X Y Z : Ω} (s : Finset Ω) (hs : ∀ W ∈ s, P.BadPair X Y Z W) :
    s.card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
  have A := hs a ha
  have B := hs b hb
  have C := hs c hc
  have oab := P.before_or_before A.neX A.neY B.neX B.neY hab A.far B.far
  have oac := P.before_or_before A.neX A.neY C.neX C.neY hac A.far C.far
  have obc := P.before_or_before B.neX B.neY C.neX C.neY hbc B.far C.far
  rcases A.first_or_last with hA | hA <;> rcases B.first_or_last with hB | hB <;>
    rcases C.first_or_last with hC | hC
  · exact oab.elim (hA b B hab) (hB a A hab.symm)
  · exact oab.elim (hA b B hab) (hB a A hab.symm)
  · exact oac.elim (hA c C hac) (hC a A hac.symm)
  · exact obc.elim (hC b B hbc.symm) (hB c C hbc)
  · exact obc.elim (hB c C hbc) (hC b B hbc.symm)
  · exact oac.elim (hC a A hac.symm) (hA c C hac)
  · exact oab.elim (hB a A hab.symm) (hA b B hab)
  · exact oab.elim (hB a A hab.symm) (hA b B hab)

/-- `W` sees three different projections of `X`, `Y`, `Z`, and two of them are far apart. -/
structure Bad (X Y Z W : Ω) : Prop where
  neX : W ≠ X
  neY : W ≠ Y
  neZ : W ≠ Z
  xy : P.proj W X ≠ P.proj W Y
  yz : P.proj W Y ≠ P.proj W Z
  xz : P.proj W X ≠ P.proj W Z
  far : 2 * P.bound < P.far W X Y ∨ 2 * P.bound < P.far W Y Z ∨ 2 * P.bound < P.far W X Z

/-- **At most six bad places.** For three lines there are at most six lines that see three
different projections, two of them far apart. -/
theorem card_bad_le {X Y Z : Ω} (s : Finset Ω) (hs : ∀ W ∈ s, P.Bad X Y Z W) :
    s.card ≤ 6 := by
  classical
  let s1 := s.filter fun W => 2 * P.bound < P.far W X Y
  let s2 := s.filter fun W => 2 * P.bound < P.far W Y Z
  let s3 := s.filter fun W => 2 * P.bound < P.far W X Z
  have h1 : s1.card ≤ 2 := P.card_badPair_le (X := X) (Y := Y) (Z := Z) s1 fun W hW => by
    obtain ⟨hW, hf⟩ := Finset.mem_filter.1 hW
    have h := hs W hW
    exact ⟨h.neX, h.neY, h.neZ, h.xy, h.yz, h.xz, hf⟩
  have h2 : s2.card ≤ 2 := P.card_badPair_le (X := Y) (Y := Z) (Z := X) s2 fun W hW => by
    obtain ⟨hW, hf⟩ := Finset.mem_filter.1 hW
    have h := hs W hW
    exact ⟨h.neY, h.neZ, h.neX, h.yz, h.xz.symm, h.xy.symm, hf⟩
  have h3 : s3.card ≤ 2 := P.card_badPair_le (X := X) (Y := Z) (Z := Y) s3 fun W hW => by
    obtain ⟨hW, hf⟩ := Finset.mem_filter.1 hW
    have h := hs W hW
    exact ⟨h.neX, h.neZ, h.neY, h.xz, h.yz.symm, h.xy, hf⟩
  have hsub : s ⊆ s1 ∪ s2 ∪ s3 := by
    intro W hW
    rcases (hs W hW).far with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hW, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hW, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hW, h⟩)
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_union_le (s1 ∪ s2) s3
  have h6 := Finset.card_union_le s1 s2
  omega

end ProjectionSystem

end GroupApproximation.LochNess

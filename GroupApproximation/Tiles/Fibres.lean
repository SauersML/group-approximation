import GroupApproximation.Tiles.Statement
import Mathlib.Order.WellFounded

/-!
# How to find a tiling, fibre by fibre

This is a version of `Roots.lean` for a group `G` with a map `π : G → Q`.  The elements of `G` over one `y ∈ Q` form a
fibre.  Go through the fibres from below, for some height of the elements of `Q`.  When it is the turn of `y`, some
elements of its fibre are already covered.  Cover all the others at once by some new translates of `T`.

`isTile_of_fibres` says that this gives a tiling, if the new translates have these properties:

* two different new translates of the same turn are disjoint;
* over `y` they contain only elements that were not yet covered;
* all other elements of them lie over higher elements of `Q`;
* if two translates of different turns `y` and `y'` have a common element, then it lies over `y` or over `y'`.
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

/-- `D` is a set of new translates that covers the set `U` of elements over `y`. -/
structure Covers {G Q : Type*} [Group G] (T : Finset G) (π : G → Q) (y : Q) (U D : Set G) : Prop where
  cover : ∀ x ∈ U, ∃ c ∈ D, ∃ t ∈ T, c * t = x
  only : ∀ c ∈ D, ∀ t ∈ T, π (c * t) = y → c * t ∈ U
  disjoint : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' → ∀ t ∈ T, ∀ t' ∈ T, c * t ≠ c' * t'

theorem isTile_of_fibres {G Q : Type*} [Group G] {T : Finset G} (π : G → Q) (h : Q → ℕ) (Cen : Q → G → Prop)
    (hD : ∀ (y : Q) (U : Set G), (∀ x ∈ U, π x = y) → ∃ D : Set G, (∀ c ∈ D, Cen y c) ∧ Covers T π y U D)
    (hh : ∀ y c, Cen y c → ∀ t ∈ T, π (c * t) ≠ y → h y < h (π (c * t)))
    (hc : ∀ y y' c c', Cen y c → Cen y' c' → y ≠ y' → ∀ t ∈ T, ∀ t' ∈ T, c * t = c' * t' →
      π (c * t) = y ∨ π (c * t) = y') : IsTile T := by
  have hD' : ∀ (y : Q) (U : Set G), ∃ D : Set G, (∀ x ∈ U, π x = y) → (∀ c ∈ D, Cen y c) ∧ Covers T π y U D := by
    intro y U
    by_cases hU : ∀ x ∈ U, π x = y
    · obtain ⟨D, h1⟩ := hD y U hU
      exact ⟨D, fun _ => h1⟩
    · exact ⟨∅, fun h' => absurd h' hU⟩
  choose D hD2 using hD'
  -- the translates that are chosen in the turn of `y`, and the elements that are not covered before
  have wf : WellFounded fun y' y : Q => h y' < h y := (measure h).wf
  obtain ⟨E, hE⟩ : ∃ E : Q → Set G, ∀ y, E y =
      D y {x | π x = y ∧ ∀ y', h y' < h y → ∀ c ∈ E y', ∀ t ∈ T, c * t ≠ x} := by
    refine ⟨wf.fix fun y ih => D y {x | π x = y ∧ ∀ y' (hy : h y' < h y), ∀ c ∈ ih y' hy, ∀ t ∈ T, c * t ≠ x},
      fun y => ?_⟩
    exact wf.fix_eq _ y
  let U : Q → Set G := fun y => {x | π x = y ∧ ∀ y', h y' < h y → ∀ c ∈ E y', ∀ t ∈ T, c * t ≠ x}
  have hE1 : ∀ y, (∀ c ∈ E y, Cen y c) ∧ Covers T π y (U y) (E y) := by
    intro y
    have h1 := hD2 y (U y) fun x hx => hx.1
    have h2 : E y = D y (U y) := hE y
    rw [h2]
    exact h1
  -- translates of different turns are disjoint
  have key : ∀ y y', y ≠ y' → ∀ c ∈ E y, ∀ c' ∈ E y', ∀ t ∈ T, ∀ t' ∈ T, c * t = c' * t' → π (c * t) ≠ y := by
    intro y y' hy c hcE c' hcE' t ht t' ht' e hπ
    have hlt : h y' < h y := by
      have h1 := hh y' c' ((hE1 y').1 c' hcE') t' ht' (by rw [← e, hπ]; exact hy)
      rwa [← e, hπ] at h1
    have h2 : c * t ∈ U y := (hE1 y).2.only c hcE t ht hπ
    exact h2.2 y' hlt c' hcE' t' ht' e.symm
  refine ⟨{c | ∃ y, c ∈ E y}, fun g => ?_⟩
  -- everything is covered
  obtain ⟨y, c, hcE, t, ht, e⟩ : ∃ y, ∃ c ∈ E y, ∃ t ∈ T, c * t = g := by
    by_cases hg : g ∈ U (π g)
    · exact ⟨π g, (hE1 (π g)).2.cover g hg⟩
    · by_contra hcon
      exact hg ⟨rfl, fun y' _ c hcE t ht e => hcon ⟨y', c, hcE, t, ht, e⟩⟩
  refine ⟨(c, t), ⟨⟨y, hcE⟩, ht, e⟩, ?_⟩
  -- and only once
  rintro ⟨c', t'⟩ ⟨⟨y', hcE'⟩, ht', e'⟩
  have hcE'' : c' ∈ E y' := hcE'
  have ht'' : t' ∈ T := ht'
  have e'' : c' * t' = g := e'
  have hcc : c' = c := by
    by_contra hne
    by_cases hy : y' = y
    · subst hy
      exact (hE1 y').2.disjoint c' hcE'' c hcE hne t' ht'' t ht (e''.trans e.symm)
    · rcases hc y' y c' c ((hE1 y').1 c' hcE'') ((hE1 y).1 c hcE) hy t' ht'' t ht (e''.trans e.symm) with h1 | h1
      · exact key y' y hy c' hcE'' c hcE t' ht'' t ht (e''.trans e.symm) h1
      · exact key y y' (Ne.symm hy) c hcE c' hcE'' t ht t' ht'' (e.trans e''.symm) (by rw [e, ← e'']; exact h1)
  refine Prod.ext hcc ?_
  show t' = t
  rw [hcc, ← e] at e''
  exact mul_left_cancel e''

end GroupApproximation.Tiles

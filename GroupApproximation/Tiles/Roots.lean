import GroupApproximation.Tiles.Statement
import Mathlib.Data.Finset.Card
import Mathlib.Order.WellFounded

/-!
# How to find the tiling

Let `T` be a finite subset of a group `G`.  Suppose that for every `x` in `G` one translate `c x * T` is chosen that
contains `x`.  All other elements of this translate shall be higher than `x`, for some height with values in the natural
numbers.  Then one can go through the elements of `G` from below.  If `x` is not yet covered, then add the translate
`c x * T`, and call `x` a *root*.  In this way all of `G` is covered.

`isTile_of_copies` says that the translates are disjoint if one more condition holds: if two of the chosen translates
have a common element that is the lowest element of neither of them, then they are equal.
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

/-- Go through the elements from below, and take those that no element taken before excludes. -/
theorem exists_roots {G : Type*} (h : G → ℕ) (A : G → G → Prop) :
    ∃ R : G → Prop, ∀ x, R x ↔ ∀ y, R y → h y < h x → ¬ A y x := by
  have wf : WellFounded fun y x : G => h y < h x := (measure h).wf
  refine ⟨wf.fix fun x ih => ∀ y (hy : h y < h x), ih y hy → ¬ A y x, fun x => ?_⟩
  rw [wf.fix_eq]
  exact ⟨fun H y hR hlt => H y hlt hR, fun H y hlt hR => H y hR hlt⟩

theorem isTile_of_copies {G : Type*} [Group G] {T : Finset G} (c : G → G) (h : G → ℕ)
    (hr : ∀ x, ∃ t ∈ T, c x * t = x)
    (hh : ∀ x, ∀ t ∈ T, c x * t ≠ x → h x < h (c x * t))
    (hc : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, c x * t = c x' * t' → c x * t ≠ x → c x' * t' ≠ x' → c x = c x') :
    IsTile T := by
  obtain ⟨R, hR'⟩ := exists_roots h fun y x => ∃ t ∈ T, c y * t = x
  have hR : ∀ x, R x ↔ ∀ y, R y → h y < h x → ¬ ∃ t ∈ T, c y * t = x := hR'
  -- a root lies in no other chosen translate
  have key : ∀ x x', R x → R x' → ∀ t ∈ T, c x' * t = x → x = x' := by
    intro x x' hx hx' t ht e
    by_contra hne
    have hlt := hh x' t ht (by rw [e]; exact hne)
    rw [e] at hlt
    exact (hR x).1 hx x' hx' hlt ⟨t, ht, e⟩
  refine ⟨{g | ∃ x, R x ∧ c x = g}, fun g => ?_⟩
  -- everything is covered
  obtain ⟨x, hx, t, ht, e⟩ : ∃ x, R x ∧ ∃ t ∈ T, c x * t = g := by
    by_cases hg : R g
    · exact ⟨g, hg, hr g⟩
    · by_contra hcon
      exact hg ((hR g).2 fun y hy _ hA => hcon ⟨y, hy, hA⟩)
  refine ⟨(c x, t), ⟨⟨x, hx, rfl⟩, ht, e⟩, ?_⟩
  -- and only once
  rintro ⟨a, t'⟩ ⟨⟨x', hx', ha⟩, ht', e'⟩
  have ha' : c x' = a := ha
  subst ha'
  have ht'' : t' ∈ T := ht'
  have e'' : c x' * t' = g := e'
  have hcc : c x' = c x := by
    by_cases h1 : c x * t = x
    · exact congrArg c (key x x' hx hx' t' ht'' (e''.trans (e.symm.trans h1))).symm
    · by_cases h2 : c x' * t' = x'
      · exact congrArg c (key x' x hx' hx t ht (e.trans (e''.symm.trans h2)))
      · exact hc x' x t' ht'' t ht (e''.trans e.symm) h2 h1
  refine Prod.ext hcc ?_
  show t' = t
  rw [hcc, ← e] at e''
  exact mul_left_cancel e''

/-- If `T` is a tile, then so is `T * g`. -/
theorem IsTile.image_mul_right {G : Type*} [Group G] [DecidableEq G] {T : Finset G} (hT : IsTile T) (g : G) :
    IsTile (T.image fun t => t * g) := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, fun a => ?_⟩
  obtain ⟨⟨c, t⟩, ⟨hc, ht, e⟩, hu⟩ := hC (a * g⁻¹)
  have hc' : c ∈ C := hc
  have ht' : t ∈ T := ht
  have e' : c * t = a * g⁻¹ := e
  refine ⟨(c, t * g), ⟨hc', Finset.mem_image_of_mem _ ht', ?_⟩, ?_⟩
  · show c * (t * g) = a
    rw [← mul_assoc, e', inv_mul_cancel_right]
  · rintro ⟨c', s⟩ ⟨hc1, hs, e1⟩
    have hc2 : c' ∈ C := hc1
    have hs' : s ∈ T.image fun t => t * g := hs
    have e2 : c' * s = a := e1
    obtain ⟨t', ht1, hts⟩ := Finset.mem_image.1 hs'
    have hts' : t' * g = s := hts
    subst hts'
    have h1 : (c', t') = (c, t) := hu (c', t') ⟨hc2, ht1, by
      show c' * t' = a * g⁻¹
      rw [← e2, ← mul_assoc, mul_inv_cancel_right]⟩
    have h2 : c' = c := congrArg Prod.fst h1
    have h3 : t' = t := congrArg Prod.snd h1
    rw [h2, h3]

end GroupApproximation.Tiles

import GroupApproximation.DeepDeadEnds.Main

/-!
# A group that never has bounded retreat depth

`far_lamp_criterion` is a criterion for unbounded retreat depth for every finite generating set, for
groups of the form `L ⋊[φ] Q`. `some_group_never_has_bounded_retreat_depth` applies it to lamps at
the elements of the free group on two letters. This answers the second half of Question 9.2 of
Brieussel and Gournay.
-/

namespace DeadEnds

--BEGIN criterion
/-- **Lamps that can be traded for one far lamp give deep dead ends, for every finite generating
set.** Let the infinite group `Q` act on the commutative group `L`, let `a * a = 1`, and let each
element of `L` be a finite product of translates `φ h a` (a finite set of lamps, one at each `h`).
Suppose that for each finite generating set `T` of `Q` there is a constant `K` such that for each
finite `D ⊆ Q` and each `R` some `x` in `L` has these three properties, for all `A ⊆ D` and all `w`
of length `R`, where lengths in `Q` are for `T`:

* `x` is the product of the lamps in `A` and one lamp at a place `p A w` (two lamps at the
  same place cancel);
* `p A w` lies beyond `w`: `|w| + |w⁻¹ (p A w)| ≤ |p A w| + K`;
* `x` cannot be written without a far lamp: each finite set of lamps that gives `x` has a lamp at
  some `h` with `|p A w| ≤ |h| + K`.

Then the retreat depth is unbounded on `L ⋊[φ] Q` for each finite generating set. -/
theorem far_lamp_criterion {L Q : Type*} [CommGroup L] [Group Q] [Infinite Q]
    (φ : Q →* MulAut L) (a : L) (ha : a * a = 1)
    (hL : ∀ n : L, ∃ A : Finset Q, ∏ h ∈ A, φ h a = n)
    (hfar : ∀ T : Set Q, T.Finite → Subgroup.closure T = ⊤ → ∃ K : ℕ, ∀ (D : Finset Q) (R : ℕ),
      ∃ (x : L) (p : Finset Q → Q → Q), ∀ A ⊆ D, ∀ w, wordLength T w = R →
        φ (p A w) a * ∏ h ∈ A, φ h a = x ∧
        wordLength T w + wordLength T (w⁻¹ * p A w) ≤ wordLength T (p A w) + K ∧
        ∀ B : Finset Q, ∏ h ∈ B, φ h a = x →
          ∃ h ∈ B, wordLength T (p A w) ≤ wordLength T h + K)
    (S : Set (L ⋊[φ] Q)) (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ¬ HasBoundedRetreatDepth S := by
  rintro ⟨d, hd⟩
  obtain ⟨x, hx⟩ := exists_lt_retreatDepth φ a ha hL hfar hfin hS d
  exact absurd (hd _) (not_le.2 hx)
--END criterion

--BEGIN answer
/-- **There is a group that never has bounded retreat depth.** There is an infinite finitely
generated group `G` such that for each finite generating set `S` of `G` the retreat depth is
unbounded on `G`. This is the answer "yes" to the second half of Question 9.2 of Brieussel and
Gournay. -/
theorem some_group_never_has_bounded_retreat_depth : SomeGroupNeverHasBoundedRetreatDepth :=
  ⟨Pattern ⋊[act] F, inferInstance, infinite_semidirectProduct,
    fg_semidirectProduct exists_prod_lamp, fun S hS =>
      far_lamp_criterion act lamp lamp_mul_lamp exists_prod_lamp
        (fun _ hfin hT => exists_far_lamps hfin hT) S S.finite_toSet hS⟩
--END answer

end DeadEnds

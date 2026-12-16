import GroupApproximation.Sofic.Mostly

/-!
# Sofic monoids: the definition by the Hamming metric

T. Ceccherini-Silberstein and M. Coornaert, *On sofic monoids*, arXiv:1304.4919, Definitions 3.1
and 3.2, call a monoid `M` sofic if for every finite `K ⊆ M` and `ε > 0` there are a nonempty finite
set `X` and a map `φ` from `M` to the self-maps of `X` such that, in the normalised Hamming metric,

* `φ (k₁ k₂)` and `φ k₁ ∘ φ k₂` have distance at most `ε` for `k₁, k₂ ∈ K`,
* `φ 1` and the identity have distance at most `ε`, and
* `φ k₁` and `φ k₂` have distance at least `1 - ε` for `k₁ ≠ k₂` in `K`.

Here `1` need not act as the identity, and this is the only difference from the definition of
M. Kambites, which is `IsSoficMonoid`.  Both define the same monoids (`isSoficMonoid_iff_hamming`):
one replaces `φ 1` by the identity.  Products in which one factor is `1` are then exact, and all
other products change only in the value of `φ (k₁ k₂)`.
-/

namespace GroupApproximation

/-- The normalised Hamming distance of two self-maps of a finite set. -/
noncomputable def mapDist {X : Type*} (f g : X → X) : ℝ :=
  proportion {x | f x ≠ g x}

/-- A `(K, 1 - ε)`-injective `(K, ε)`-morphism from a monoid to the self-maps of `X`. -/
structure IsHammingModel {M : Type*} [Monoid M] (K : Finset M) (ε : ℝ) {X : Type*}
    (φ : M → X → X) : Prop where
  map_mul : ∀ k₁ ∈ K, ∀ k₂ ∈ K, mapDist (φ (k₁ * k₂)) (φ k₁ ∘ φ k₂) ≤ ε
  map_one : mapDist (φ 1) id ≤ ε
  separated : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → 1 - ε ≤ mapDist (φ k₁) (φ k₂)

/-- **Sofic monoids**, as defined by Ceccherini-Silberstein and Coornaert. -/
def IsHammingSoficMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ (K : Finset M) (ε : ℝ), 0 < ε →
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (φ : M → X → X), IsHammingModel K ε φ

variable {M : Type*} [Monoid M]

theorem IsSoficMonoid.isHammingSoficMonoid (hM : IsSoficMonoid M) : IsHammingSoficMonoid M := by
  intro K ε hε
  obtain ⟨X, hX, hX', act, hact⟩ := hM K ε hε
  refine ⟨X, hX, hX', act, fun g hg h hh => ?_, ?_, fun g hg h hh hgh => ?_⟩
  · have h1 : Mostly ε fun x => act g (act h x) = act (g * h) x :=
      Mostly.of_le_proportion (hact.mul_act g hg h hh)
    have h2 : Mostly ε fun x => ¬ (act (g * h) x ≠ (act g ∘ act h) x) :=
      h1.mono fun _ hx hne => hne (Eq.symm hx)
    exact h2.proportion_le
  · have h1 : Mostly ε fun x => ¬ (act 1 x ≠ id x) :=
      Mostly.of_forall hε.le fun x hne => hne (hact.one_act x)
    exact h1.proportion_le
  · have h1 : Mostly ε fun x => ¬ act g x = act h x :=
      Mostly.not_of_proportion_le (hact.separated g hg h hh hgh)
    exact h1.le_proportion

theorem IsHammingSoficMonoid.isSoficMonoid (hM : IsHammingSoficMonoid M) : IsSoficMonoid M := by
  classical
  intro K ε hε
  obtain ⟨δ, hδ, hsum⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + δ + δ = ε := ⟨ε / 3, by linarith, by ring⟩
  obtain ⟨X, hX, hX', φ, hφ⟩ := hM K δ hδ
  have hone : Mostly δ fun x => φ 1 x = x := by
    have h1 : Mostly δ fun x => ¬ (φ 1 x ≠ id x) := Mostly.not_of_proportion_le hφ.map_one
    exact h1.mono fun _ hx => Classical.byContradiction fun hne => hx hne
  -- replace the map of the identity element by the identity
  obtain ⟨act, hact1, hact⟩ : ∃ act : M → X → X,
      (∀ x, act 1 x = x) ∧ ∀ m, m ≠ 1 → act m = φ m :=
    ⟨fun m => if m = 1 then id else φ m, fun _ => by simp, fun m hm => if_neg hm⟩
  have hclose : ∀ m, Mostly δ fun x => φ m x = act m x := by
    intro m
    by_cases hm : m = 1
    · rw [hm]
      exact hone.mono fun x hx => Eq.trans hx (hact1 x).symm
    · rw [hact m hm]
      exact Mostly.of_forall hδ.le fun _ => rfl
  refine ⟨X, hX, hX', act, hact1, fun g hg h hh => ?_, fun g hg h hh hgh => ?_⟩
  · refine Mostly.le_proportion ?_
    by_cases hg1 : g = 1
    · exact Mostly.of_forall hε.le fun _ => by rw [hg1, hact1, one_mul]
    · by_cases hh1 : h = 1
      · exact Mostly.of_forall hε.le fun _ => by rw [hh1, hact1, mul_one]
      · have h1 : Mostly δ fun x => ¬ (φ (g * h) x ≠ (φ g ∘ φ h) x) :=
          Mostly.not_of_proportion_le (hφ.map_mul g hg h hh)
        refine ((h1.and (hclose (g * h))).weaken (by linarith)).mono fun x hx => ?_
        have e1 : φ (g * h) x = φ g (φ h x) :=
          Classical.byContradiction fun hne => hx.1 hne
        have e2 : φ (g * h) x = act (g * h) x := hx.2
        rw [hact g hg1, hact h hh1, ← e1, e2]
  · refine Mostly.proportion_le ?_
    have h1 : Mostly δ fun x => φ g x ≠ φ h x :=
      Mostly.of_le_proportion (hφ.separated g hg h hh hgh)
    refine (((h1.and (hclose g)).and (hclose h)).weaken hsum.le).mono fun x hx e => ?_
    have e1 : φ g x = act g x := hx.1.2
    have e2 : φ h x = act h x := hx.2
    have e3 : act g x = act h x := e
    exact hx.1.1 (by rw [e1, e2, e3])

/-- **The two definitions agree.** -/
theorem isSoficMonoid_iff_hamming : IsSoficMonoid M ↔ IsHammingSoficMonoid M :=
  ⟨IsSoficMonoid.isHammingSoficMonoid, IsHammingSoficMonoid.isSoficMonoid⟩

end GroupApproximation

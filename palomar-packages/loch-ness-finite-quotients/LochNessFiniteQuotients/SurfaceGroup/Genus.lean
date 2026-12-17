/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.BridgeSides
public import LochNessFiniteQuotients.SurfaceGroup.Hopf

/-!
# Two circles of the same level cross or are equal

Let `k` be a homeomorphism of the plane that carries the action of the surface group to itself, by
the automorphism `φ`, and let `φ` carry the loop around the point `p` to itself or to its inverse.
So `k` is a lift of a homeomorphism `h` of the surface that fixes `p`. If the circle of level `n`
and its image under `h` do not cross, then they have the same group, up to conjugation
(`exists_conj_eq`).

The proof only uses the sides of ends. `Domain l E u` says that `E` is the group of the part inside
the circle `l`, where `u` is a loop inside.

* `Domain.le_or_exists`: if two circles do not cross, then one inner group contains the other or
  some translate of the second circle lies inside the first.
* `Domain.mem_or_mem`: two circles that do not cross do not both lie inside each other. For then an
  element `b` far outside the first would lie in one of the inner groups, up to conjugation.
* If one inner group contains the other, then they are equal by the Hopf property, and the circles
  lie inside each other again.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set Filter

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

/-! ### Conjugation -/

theorem conj_conj_eq (g h v : F) : g * (h * v * h⁻¹) * g⁻¹ = g * h * v * (g * h)⁻¹ := by group

theorem NoPower.of_conj {g v w : F} (h : NoPower (g * v * g⁻¹) w) :
    NoPower v (g⁻¹ * w * g⁻¹⁻¹) := by
  intro i j e
  apply h i j
  rw [conj_zpow, e, conj_zpow]
  group

theorem Indep.of_conj {g v w : F} (h : Indep (g * v * g⁻¹) w) : Indep v (g⁻¹ * w * g⁻¹⁻¹) := by
  intro i j e
  apply h i j
  rw [conj_zpow, e, conj_zpow]
  group

theorem Indep.noPower {v w : F} (h : Indep v w) : NoPower v w := fun i j e => (h i j e).1

namespace Line

theorem above_translate_inv [ContinuousConstSMul F P] {l : Line F P} {g v : F} :
    (l.translate g⁻¹).Above v ↔ l.Above (g * v * g⁻¹) := by
  rw [above_translate, inv_inv]

theorem crosses_translate_inv [ContinuousConstSMul F P] {l : Line F P} {g v : F} :
    (l.translate g⁻¹).Crosses v ↔ l.Crosses (g * v * g⁻¹) := by
  rw [crosses_translate, inv_inv]

theorem not_above_and_below {l : Line F P} {v : F} (h : l.Above v) (h' : l.Below v) : False := by
  obtain ⟨i, h1, h2⟩ := ((h (l.chart.symm 0)).and (h' (l.chart.symm 0))).exists
  exact lt_asymm h1 h2

/-- The stabilizer of a line keeps the sides. -/
theorem above_conj_of_mem {l : Line F P} {h v : F} (hh : h ∈ Subgroup.zpowers l.gen) :
    l.Above (h * v * h⁻¹) ↔ l.Above v := by
  have e : ∀ (i : ℕ) (x : P), l.height ((h * v * h⁻¹) ^ i • h • x) = l.height (v ^ i • x) := by
    intro i x
    rw [conj_pow, mul_smul, mul_smul, inv_smul_smul, l.height_of_mem hh]
  constructor
  · intro H x
    filter_upwards [H (h • x)] with i hi
    rwa [e] at hi
  · intro H x
    filter_upwards [H (h⁻¹ • x)] with i hi
    rwa [← e, smul_inv_smul] at hi

/-! ### The image of a line -/

/-- The image of a line under a homeomorphism `k` with `k (g • x) = φ g • k x`. -/
def map (l : Line F P) (k : P ≃ₜ P) (φ : F ≃* F) (h : ∀ g x, k (g • x) = φ g • k x) : Line F P where
  chart := k.symm.trans l.chart
  gen := φ l.gen
  chart_gen x := by
    have e : k.symm (φ l.gen • x) = l.gen • k.symm x := by
      apply k.injective
      rw [h, k.apply_symm_apply, k.apply_symm_apply]
    exact (congrArg l.chart e).trans (l.chart_gen (k.symm x))
  disjoint g hg x hx := by
    have e : k.symm (g • x) = φ.symm g • k.symm x := by
      apply k.injective
      rw [h, k.apply_symm_apply, k.apply_symm_apply, φ.apply_symm_apply]
    have h1 : φ.symm g ∉ Subgroup.zpowers l.gen := by
      intro h2
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h2
      refine hg (Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩)
      rw [← map_zpow, hn, φ.apply_symm_apply]
    have h2 := l.disjoint _ h1 (k.symm x) hx
    rw [← e] at h2
    exact h2

theorem above_map {l : Line F P} {k : P ≃ₜ P} {φ : F ≃* F} {h : ∀ g x, k (g • x) = φ g • k x}
    {g : F} : (l.map k φ h).Above (φ g) ↔ l.Above g := by
  have e : ∀ (i : ℕ) (x : P), (l.map k φ h).height (φ g ^ i • k x) = l.height (g ^ i • x) := by
    intro i x
    have e1 : φ g ^ i • k x = k (g ^ i • x) := by rw [h, map_pow]
    change l.height (k.symm (φ g ^ i • k x)) = _
    rw [e1, k.symm_apply_apply]
  constructor
  · intro H x
    filter_upwards [H (k x)] with i hi
    rwa [e] at hi
  · intro H x
    filter_upwards [H (k.symm x)] with i hi
    rwa [← e, k.apply_symm_apply] at hi

/-! ### Lines that do not cross -/

variable [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]

/-- If the line `z` does not cross `l` and separates two ends that lie in the closed half-plane
above `l`, then the ends of `z` are above `l`. -/
theorem above_of_separates {l z : Line F P} (hi : Indep z.gen l.gen) (hc : ¬ l.Crosses z.gen)
    {v₁ v₂ : F} (o₁ : ∀ i : ℤ, v₁ ^ i = 1 → i = 0) (o₂ : ∀ i : ℤ, v₂ ^ i = 1 → i = 0) {x : P}
    (h₁ : ∀ᶠ i : ℕ in atTop, 0 ≤ l.height (v₁ ^ i • x))
    (h₂ : ∀ᶠ i : ℕ in atTop, 0 ≤ l.height (v₂ ^ i • x)) (s₁ : z.Above v₁) (s₂ : z.Below v₂) :
    l.Above z.gen := by
  have i1 : ∀ i j : ℤ, z.gen ^ i = l.gen ^ j → i = 0 := fun i j e => (hi i j e).1
  have i2 : ∀ i j : ℤ, z.gen⁻¹ ^ i = l.gen ^ j → i = 0 := fun i j e => (hi.inv_left i j e).1
  rcases l.above_or_below i1 with a | a
  · exact a
  exfalso
  have b : l.Below z.gen⁻¹ := (l.above_or_below i2).resolve_left fun b => hc (Or.inr ⟨a, b⟩)
  obtain ⟨K, hK, hz⟩ := exists_compact_inter (l := l.flip) (z := z) i1 (l.above_flip.2 a)
    (l.above_flip.2 b)
  have h3 := l.flip.same_side z hK hz (a := fun i => v₁ ^ i • x) (b := fun i => v₂ ^ i • x)
    (fun K' hK' => eventually_notMem o₁ hK' x) (fun K' hK' => eventually_notMem o₂ hK' x)
    (h₁.mono fun i h => neg_nonpos.2 h) (h₂.mono fun i h => neg_nonpos.2 h) (s₁ x).frequently
  obtain ⟨i, h4, h5⟩ := (h3.and (s₂ x)).exists
  exact lt_asymm h4 h5

/-- A line that separates two ends has them on different sides. -/
theorem separates_cases {z : Line F P} {v₁ v₂ : F} (p₁ : NoPower v₁ z.gen) (p₂ : NoPower v₂ z.gen)
    (hd : ¬ (z.Above v₁ ↔ z.Above v₂)) :
    (z.Above v₁ ∧ z.Below v₂) ∨ (z.Above v₂ ∧ z.Below v₁) := by
  by_cases h : z.Above v₁
  · exact Or.inl ⟨h, (z.above_or_below p₂).resolve_left fun h' => hd ⟨fun _ => h', fun _ => h⟩⟩
  · refine Or.inr ⟨?_, (z.above_or_below p₁).resolve_left h⟩
    by_contra h1
    exact hd ⟨fun h2 => absurd h2 h, fun h2 => absurd h2 h1⟩

/-- If the line `z` does not cross `l` and separates two ends on the same side of `l`, then the ends
of `z` are on this side. -/
theorem same_of_separates {l z : Line F P} (hi : Indep z.gen l.gen) (hc : ¬ l.Crosses z.gen)
    {v₁ v₂ : F} (o₁ : NoPower v₁ l.gen) (o₂ : NoPower v₂ l.gen) (hs : l.Above v₁ ↔ l.Above v₂)
    (p₁ : NoPower v₁ z.gen) (p₂ : NoPower v₂ z.gen) (hd : ¬ (z.Above v₁ ↔ z.Above v₂)) :
    l.Above z.gen ↔ l.Above v₂ := by
  have t : ∀ {v : F}, NoPower v l.gen → ∀ i : ℤ, v ^ i = 1 → i = 0 := fun h i e =>
    h i 0 (by rw [e, zpow_zero])
  let x : P := l.chart.symm 0
  have main : ∀ {v w : F}, NoPower v l.gen → NoPower w l.gen → (l.Above v ↔ l.Above w) →
      z.Above v → z.Below w → (l.Above z.gen ↔ l.Above w) := by
    intro v w ov ow hs hv hw
    by_cases h : l.Above w
    · exact ⟨fun _ => h, fun _ => above_of_separates (x := x) hi hc (t ov) (t ow)
        ((hs.2 h x).mono fun i h => h.le) ((h x).mono fun i h => h.le) hv hw⟩
    · have b1 := (l.above_or_below ow).resolve_left h
      have b2 := (l.above_or_below ov).resolve_left fun h' => h (hs.1 h')
      have h3 : l.flip.Above z.gen := above_of_separates (l := l.flip) (x := x) hi
        (fun h4 => hc (l.crosses_flip.1 h4)) (t ov) (t ow)
        ((b2 x).mono fun i h => (neg_pos.2 h).le) ((b1 x).mono fun i h => (neg_pos.2 h).le) hv hw
      exact ⟨fun h4 => (not_above_and_below h4 (l.above_flip.1 h3)).elim, fun h4 => absurd h4 h⟩
  rcases separates_cases p₁ p₂ hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main o₁ o₂ hs h1 h2
  · exact (main o₂ o₁ hs.symm h1 h2).trans hs

/-- Let `b` be an end below `l` that no other translate of `l` separates from `l`. If a translate of
`z` separates `b` from the end of `l`, then the translates of `l` see it as `b`. -/
theorem same_of_far {l z : Line F P} (hi : ∀ g, Indep (g * z.gen * g⁻¹) l.gen)
    (hc : ∀ g, ¬ l.Crosses (g * z.gen * g⁻¹))
    (hm : ∀ h ∉ Subgroup.zpowers l.gen, NoPower (h * l.gen * h⁻¹) l.gen) {b : F}
    (hb : ∀ h ∉ Subgroup.zpowers l.gen, l.Above (h * b * h⁻¹) ↔ l.Above (h * l.gen * h⁻¹))
    (hb0 : l.Below b) (fb : ∀ h, NoPower (h * b * h⁻¹) l.gen)
    (fb' : ∀ h, NoPower (h * b * h⁻¹) z.gen)
    {g : F} (hd : ¬ (z.Above (g * b * g⁻¹) ↔ z.Above (g * l.gen * g⁻¹))) (h : F) :
    l.Above (h * (g⁻¹ * z.gen * g⁻¹⁻¹) * h⁻¹) ↔ l.Above (h * b * h⁻¹) := by
  have hd' : ¬ ((z.translate g⁻¹).Above l.gen ↔ (z.translate g⁻¹).Above b) := by
    rw [above_translate_inv, above_translate_inv]
    exact fun h1 => hd h1.symm
  have p1 : NoPower l.gen (z.translate g⁻¹).gen := (hi g⁻¹).symm.noPower
  have p2 : NoPower b (z.translate g⁻¹).gen := (fb' g).of_conj
  by_cases hh : h ∈ Subgroup.zpowers l.gen
  · rw [above_conj_of_mem hh, above_conj_of_mem hh]
    have o1 : ∀ i : ℤ, l.gen ^ i = 1 → i = 0 := fun i e => l.gen_zpow_eq_one e
    have o2 : ∀ i : ℤ, b ^ i = 1 → i = 0 := fun i e => p2 i 0 (by rw [e, zpow_zero])
    have k1 : ∀ᶠ i : ℕ in atTop, 0 ≤ l.flip.height (l.gen ^ i • l.chart.symm 0) := by
      refine Eventually.of_forall fun i => ?_
      have e : l.height (l.chart.symm 0) = 0 := congrArg Prod.snd (l.chart.apply_symm_apply 0)
      have h5 : l.flip.height (l.gen ^ i • l.chart.symm 0) = 0 := by
        rw [height_flip, ← zpow_natCast, l.height_zpow, e, neg_zero]
      exact h5.ge
    have k2 : ∀ᶠ i : ℕ in atTop, 0 ≤ l.flip.height (b ^ i • l.chart.symm 0) :=
      (hb0 _).mono fun i h => (neg_pos.2 h).le
    have hc' : ¬ l.flip.Crosses (z.translate g⁻¹).gen := fun h1 => hc g⁻¹ (l.crosses_flip.1 h1)
    have h3 : l.flip.Above (z.translate g⁻¹).gen := by
      rcases separates_cases p1 p2 hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact above_of_separates (l := l.flip) (hi g⁻¹) hc' o1 o2 k1 k2 h1 h2
      · exact above_of_separates (l := l.flip) (hi g⁻¹) hc' o2 o1 k2 k1 h1 h2
    exact ⟨fun h4 => (not_above_and_below h4 (l.above_flip.1 h3)).elim,
      fun h4 => (not_above_and_below h4 hb0).elim⟩
  · have hi' : Indep (z.translate g⁻¹).gen (l.translate h⁻¹).gen := by
      refine Indep.of_conj ?_
      have h1 := hi (h * g⁻¹)
      rw [← conj_conj_eq] at h1
      exact h1
    have hc' : ¬ (l.translate h⁻¹).Crosses (z.translate g⁻¹).gen := by
      rw [crosses_translate_inv]
      have h1 := hc (h * g⁻¹)
      rw [← conj_conj_eq] at h1
      exact h1
    have key := same_of_separates hi' hc' (hm h hh).of_conj (fb h).of_conj
      (by rw [above_translate_inv, above_translate_inv]; exact (hb h hh).symm) p1 p2 hd'
    rw [above_translate_inv, above_translate_inv] at key
    exact key

end Line

/-! ### Inner groups -/

/-- `E` is the group of the part inside the circle `l`, seen from the ends. Here `u` is an element
whose end lies inside. -/
structure Domain (l : Line F P) (E : Subgroup F) (u : F) : Prop where
  free : ∀ g, NoPower (g * u * g⁻¹) l.gen
  mem_iff : ∀ v, v ∈ E ↔ ∀ g, l.Above (g * (v * u * v⁻¹) * g⁻¹) ↔ l.Above (g * u * g⁻¹)
  mem_of_same : ∀ v, (∀ g, l.Above (g * v * g⁻¹) ↔ l.Above (g * u * g⁻¹)) → v ∈ E
  same_of_mem : ∀ v ∈ E, (∀ g, NoPower (g * v * g⁻¹) l.gen) →
    ∀ g, l.Above (g * v * g⁻¹) ↔ l.Above (g * u * g⁻¹)

namespace Domain

/-- The image of an inner group. -/
theorem map {l : Line F P} {E : Subgroup F} {u : F} (D : Domain l E u) {k : P ≃ₜ P} {φ : F ≃* F}
    (h : ∀ g x, k (g • x) = φ g • k x) :
    Domain (l.map k φ h) (E.comap φ.symm.toMonoidHom) (φ u) := by
  have m : ∀ v, φ v ∈ E.comap φ.symm.toMonoidHom ↔ v ∈ E := by
    intro v
    change φ.symm (φ v) ∈ E ↔ v ∈ E
    rw [φ.symm_apply_apply]
  have c : ∀ g v, φ g * φ v * (φ g)⁻¹ = φ (g * v * g⁻¹) := by
    intro g v
    rw [map_mul, map_mul, map_inv]
  have np : ∀ {v}, (∀ g, NoPower (g * φ v * g⁻¹) (φ l.gen)) ↔ ∀ g, NoPower (g * v * g⁻¹) l.gen := by
    intro v
    constructor
    · intro H g i j e
      apply H (φ g) i j
      rw [c, ← map_zpow, e, map_zpow]
    · intro H g i j e
      obtain ⟨g, rfl⟩ := φ.surjective g
      apply H g i j
      apply φ.injective
      rw [map_zpow, map_zpow, ← c]
      exact e
  refine ⟨np.2 D.free, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective v
    rw [m, D.mem_iff]
    constructor
    · intro H g
      obtain ⟨g, rfl⟩ := φ.surjective g
      rw [c, c, c, Line.above_map, Line.above_map]
      exact H g
    · intro H g
      have h1 := H (φ g)
      rw [c, c, c, Line.above_map, Line.above_map] at h1
      exact h1
  · obtain ⟨v, rfl⟩ := φ.surjective v
    rw [m]
    intro H
    refine D.mem_of_same v fun g => ?_
    have h1 := H (φ g)
    rw [c, c, Line.above_map, Line.above_map] at h1
    exact h1
  · obtain ⟨v, rfl⟩ := φ.surjective v
    rw [m]
    intro hv H g
    obtain ⟨g, rfl⟩ := φ.surjective g
    rw [c, c, Line.above_map, Line.above_map]
    exact D.same_of_mem v hv (np.1 H) g

variable [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P] {l z : Line F P}
  {E E' : Subgroup F} {u : F}

/-- If two circles do not cross, then the first inner group is contained in the second or a
translate of the second circle lies inside the first. -/
theorem le_or_exists (D : Domain l E u) (D' : Domain z E' u)
    (hi : ∀ g, Indep (g * z.gen * g⁻¹) l.gen) (hc : ∀ g, ¬ l.Crosses (g * z.gen * g⁻¹)) :
    E ≤ E' ∨ ∃ g, g * z.gen * g⁻¹ ∈ E := by
  by_cases h : E ≤ E'
  · exact Or.inl h
  right
  obtain ⟨a, ha, ha'⟩ := not_le_iff_exists_mem_notMem.1 h
  rw [D'.mem_iff] at ha'
  obtain ⟨g, hg⟩ := not_forall.1 ha'
  refine ⟨g⁻¹, D.mem_of_same _ fun h => ?_⟩
  have hi' : Indep (z.translate g⁻¹).gen (l.translate h⁻¹).gen := by
    refine Indep.of_conj ?_
    have h1 := hi (h * g⁻¹)
    rw [← conj_conj_eq] at h1
    exact h1
  have hc' : ¬ (l.translate h⁻¹).Crosses (z.translate g⁻¹).gen := by
    rw [Line.crosses_translate_inv]
    have h1 := hc (h * g⁻¹)
    rw [← conj_conj_eq] at h1
    exact h1
  have o1 : NoPower (a * u * a⁻¹) (l.translate h⁻¹).gen := by
    have h1 := D.free (h * a)
    rw [← conj_conj_eq] at h1
    exact h1.of_conj
  have p1 : NoPower (a * u * a⁻¹) (z.translate g⁻¹).gen := by
    have h1 := D'.free (g * a)
    rw [← conj_conj_eq] at h1
    exact h1.of_conj
  have key := Line.same_of_separates hi' hc' o1 (D.free h).of_conj
    (by rw [Line.above_translate_inv, Line.above_translate_inv]; exact (D.mem_iff a).1 ha h) p1
    (D'.free g).of_conj (by rw [Line.above_translate_inv, Line.above_translate_inv]; exact hg)
  rw [Line.above_translate_inv, Line.above_translate_inv] at key
  exact key

/-- If two circles do not cross and each has a translate inside the other, then an element `b` as in
`Line.same_of_far` is in one of the inner groups, up to conjugation. -/
theorem mem_or_mem (D : Domain l E u) (D' : Domain z E' u)
    (hi : ∀ g, Indep (g * z.gen * g⁻¹) l.gen) (hc : ∀ g, ¬ l.Crosses (g * z.gen * g⁻¹))
    (hm : ∀ h ∉ Subgroup.zpowers l.gen, NoPower (h * l.gen * h⁻¹) l.gen) {g₁ h₁ : F}
    (w₁ : g₁ * z.gen * g₁⁻¹ ∈ E) (x₁ : h₁ * l.gen * h₁⁻¹ ∈ E') {b : F}
    (hb : ∀ h ∉ Subgroup.zpowers l.gen, l.Above (h * b * h⁻¹) ↔ l.Above (h * l.gen * h⁻¹))
    (hb0 : l.Below b) (fb : ∀ h, NoPower (h * b * h⁻¹) l.gen)
    (fb' : ∀ h, NoPower (h * b * h⁻¹) z.gen) : (∃ e, e * b * e⁻¹ ∈ E) ∨ h₁ * b * h₁⁻¹ ∈ E' := by
  have w₂ := D.same_of_mem _ w₁ fun g => by
    rw [conj_conj_eq]
    exact (hi (g * g₁)).noPower
  have x₂ := D'.same_of_mem _ x₁ fun g => by
    rw [conj_conj_eq]
    have h1 := (hi (g * h₁)⁻¹).symm.noPower
    intro i j e
    apply h1 i j
    rw [conj_zpow] at e
    rw [conj_zpow, ← e]
    group
  by_cases H : ∀ g, z.Above (g * b * g⁻¹) ↔ z.Above (g * l.gen * g⁻¹)
  · right
    refine D'.mem_of_same _ fun g => ?_
    rw [conj_conj_eq, H (g * h₁), ← conj_conj_eq]
    exact x₂ g
  · left
    obtain ⟨g, hg⟩ := not_forall.1 H
    refine ⟨g₁ * g, D.mem_of_same _ fun h => ?_⟩
    have h1 := Line.same_of_far hi hc hm hb hb0 fb fb' hg (h * (g₁ * g))
    have e : h * (g₁ * g) * (g⁻¹ * z.gen * g⁻¹⁻¹) * (h * (g₁ * g))⁻¹ =
        h * (g₁ * z.gen * g₁⁻¹) * h⁻¹ := by group
    rw [e] at h1
    rw [conj_conj_eq]
    exact h1.symm.trans (w₂ h)

end Domain

/-! ### Common powers -/

/-- If a nontrivial power is conjugated to a power, then the conjugating element is a power. -/
def Malnormal (a : F) : Prop :=
  ∀ (g : F) (i j : ℤ), i ≠ 0 → g⁻¹ * a ^ i * g = a ^ j → g ∈ Subgroup.zpowers a

theorem Malnormal.map {a : F} (h : Malnormal a) (φ : F ≃* F) : Malnormal (φ a) := by
  intro g i j hi e
  obtain ⟨g, rfl⟩ := φ.surjective g
  have h1 : g⁻¹ * a ^ i * g = a ^ j := by
    apply φ.injective
    rw [map_mul, map_mul, map_inv, map_zpow, map_zpow]
    exact e
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (h g i j hi h1)
  exact Subgroup.mem_zpowers_iff.2 ⟨n, by rw [← map_zpow, hn]⟩

theorem Malnormal.conj {a : F} (h : Malnormal a) (g : F) : Malnormal (g * a * g⁻¹) :=
  h.map (MulAut.conj g)

/-- Two malnormal elements with a common power generate the same group. -/
theorem zpowers_eq_of_common {a b : F} (ha : Malnormal a) (hb : Malnormal b) {i j : ℤ} (hi : i ≠ 0)
    (hj : j ≠ 0) (e : a ^ i = b ^ j) : Subgroup.zpowers a = Subgroup.zpowers b := by
  have h1 : a ∈ Subgroup.zpowers b := by
    refine hb a j j hj ?_
    rw [← e, mul_assoc, ← zpow_add_one, add_comm, zpow_one_add, inv_mul_cancel_left]
  have h2 : b ∈ Subgroup.zpowers a := by
    refine ha b i i hi ?_
    rw [e, mul_assoc, ← zpow_add_one, add_comm, zpow_one_add, inv_mul_cancel_left]
  exact le_antisymm (Subgroup.zpowers_le.2 h1) (Subgroup.zpowers_le.2 h2)

/-! ### The circles of the surface -/

namespace PingPong

/-- The inner group, seen from the ends. -/
theorem domain_innerGroup {n : ℕ} (hn : 1 ≤ n) {u : surfaceGroup} (hu : u ∈ innerGroup n)
    (hf : ∀ g, NoPower (g * u * g⁻¹) (circleGen n)) :
    Domain (circleLine n hn) (innerGroup n) u := by
  have pos : ∀ v ∈ innerGroup n, ∀ g : surfaceGroup, 0 < (circleLine n hn).height (g • v • mid 0) ↔
      0 < (circleLine n hn).height (g • mid 0) := by
    intro v hv g
    rw [circleLine_pos, circleLine_pos]
    exact ((mem_innerGroup_iff hn).1 hv g).symm
  have key : ∀ v ∈ innerGroup n, (∀ g, NoPower (g * v * g⁻¹) (circleGen n)) → ∀ g,
      (circleLine n hn).Above (g * v * g⁻¹) ↔ 0 < (circleLine n hn).height (g • mid 0) :=
    fun v hv hf g => Line.above_conj_iff (hf g) fun i => pos _ (Subgroup.pow_mem _ hv i) g
  have mem : ∀ v : surfaceGroup, (∀ g : surfaceGroup, 0 < (circleLine n hn).height (g • v • mid 0) ↔
      0 < (circleLine n hn).height (g • mid 0)) → v ∈ innerGroup n := by
    intro v H
    refine (mem_innerGroup_iff hn).2 fun g => ?_
    have h1 := H g
    rw [circleLine_pos, circleLine_pos] at h1
    exact h1.symm
  refine ⟨hf, fun v => ⟨fun hv g => ?_, fun H => mem v fun g => ?_⟩, fun v H => mem v fun g => ?_,
    fun v hv hv' g => (key v hv hv' g).trans (key u hu hf g).symm⟩
  · rw [conj_conj_eq, key u hu hf, key u hu hf, mul_smul]
    exact pos v hv g
  · have h1 := H g
    rw [conj_conj_eq, key u hu hf, key u hu hf, mul_smul] at h1
    exact h1
  · have h1 := H (g * v)
    have e : g * v * v * (g * v)⁻¹ = g * v * g⁻¹ := by group
    rw [e, key u hu hf, mul_smul] at h1
    exact h1.symm.trans ((H g).trans (key u hu hf g))

theorem loop_noPower {n : ℕ} (hn : 1 ≤ n) (g : surfaceGroup) :
    NoPower (g * loop * g⁻¹) (circleGen n) := by
  intro i j e
  rw [conj_zpow] at e
  have h1 := zpow_eq_zero_of_conj hn e.symm
  rw [h1, zpow_zero] at e
  exact loop_zpow_eq_one (conj_eq_one_iff.1 e)

/-- **Two circles of the same level cross or are equal.** Let `k` be a lift of a homeomorphism of
the surface that fixes the point `p`, and `φ` the automorphism that belongs to it. If no translate
of the image of the `n`-th circle crosses the `n`-th circle, then a conjugate of its group is the
group of the `n`-th circle. -/
theorem exists_conj_eq {n : ℕ} (hn : 1 ≤ n) (k : Plane ≃ₜ Plane) (φ : surfaceGroup ≃* surfaceGroup)
    (hk : ∀ (g : surfaceGroup) (x : Plane), k (g • x) = φ g • k x)
    (hu : φ loop = loop ∨ φ loop = loop⁻¹)
    (hc : ∀ g, ¬ (circleLine n hn).Crosses (g * φ (circleGen n) * g⁻¹)) :
    ∃ g, Subgroup.zpowers (g * φ (circleGen n) * g⁻¹) = Subgroup.zpowers (circleGen n) := by
  by_contra hne
  let A := circleLine n hn
  let W := A.map k φ hk
  have mal : Malnormal (circleGen n) := fun g i j hi e => circle_malnormal hn hi e
  -- the two circles have no common powers
  have hi : ∀ g, Indep (g * W.gen * g⁻¹) A.gen := by
    intro g i j e
    by_contra h
    have h1 : i ≠ 0 := fun h1 => h ⟨h1, A.gen_zpow_eq_one (by rw [← e, h1, zpow_zero])⟩
    have h2 : j ≠ 0 := fun h2 => h1 (W.gen_zpow_eq_one (by
      rw [h2, zpow_zero, conj_zpow] at e
      exact conj_eq_one_iff.1 e))
    exact hne ⟨g, zpowers_eq_of_common ((mal.map φ).conj g) mal h1 h2 e⟩
  have hi' : ∀ g, Indep (g * A.gen * g⁻¹) W.gen := by
    intro g
    have h2 : Indep W.gen (g * A.gen * g⁻¹) := by
      have h3 := (hi g⁻¹).of_conj
      rwa [inv_inv] at h3
    exact h2.symm
  have hc' : ∀ g, ¬ W.Crosses (g * A.gen * g⁻¹) := by
    intro g h
    have h1 := (Line.crosses_comm (l := W) (m := A.translate g) (hi' g).symm).1 h
    rw [Line.crosses_translate] at h1
    refine hc g⁻¹ ?_
    rw [inv_inv]
    exact h1
  have hm : ∀ h ∉ Subgroup.zpowers A.gen, NoPower (h * A.gen * h⁻¹) A.gen := by
    intro h hh i j e
    by_contra h0
    refine hh ?_
    have h1 := mal h⁻¹ i j h0 (by rw [inv_inv, ← conj_zpow]; exact e)
    have h2 := Subgroup.inv_mem _ h1
    rwa [inv_inv] at h2
  -- the inner groups
  have D : Domain A (innerGroup n) loop :=
    domain_innerGroup hn (loop_mem_innerGroup n) (loop_noPower hn)
  have D' : Domain W ((innerGroup n).comap φ.symm.toMonoidHom) loop := by
    rcases hu with hu | hu
    · have h1 := D.map hk
      rw [hu] at h1
      exact h1
    · have h2 : Domain A (innerGroup n) loop⁻¹ := by
        refine domain_innerGroup hn (Subgroup.inv_mem _ (loop_mem_innerGroup n)) fun g i j e => ?_
        have h4 : g * loop⁻¹ * g⁻¹ = (g * loop * g⁻¹)⁻¹ := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
        have h3 : (g * loop * g⁻¹) ^ (-i) = circleGen n ^ j := by
          rw [zpow_neg, ← inv_zpow, ← h4]
          exact e
        exact neg_eq_zero.1 (loop_noPower hn g _ _ h3)
      have h1 := h2.map hk
      rw [map_inv, hu, inv_inv] at h1
      exact h1
  have hcE := circleGen_mem_innerGroup n
  -- each circle has a translate inside the other
  have P1 : ∃ g₁, g₁ * W.gen * g₁⁻¹ ∈ innerGroup n := by
    rcases D.le_or_exists D' hi hc with h | h
    · refine ⟨1, ?_⟩
      rw [one_mul, inv_one, mul_one]
      exact map_innerGroup_le hn φ (fun x hx => h hx) _ hcE
    · exact h
  have P2 : ∃ h₁, h₁ * A.gen * h₁⁻¹ ∈ (innerGroup n).comap φ.symm.toMonoidHom := by
    rcases D'.le_or_exists D hi' hc' with h | h
    · refine ⟨1, ?_⟩
      rw [one_mul, inv_one, mul_one]
      refine map_innerGroup_le hn φ.symm (fun x hx => h ?_) _ hcE
      change φ.symm (φ x) ∈ innerGroup n
      rw [φ.symm_apply_apply]
      exact hx
    · exact h
  obtain ⟨g₁, w₁⟩ := P1
  obtain ⟨h₁, x₁⟩ := P2
  -- all bridges of higher level lie in one finitely generated group
  have hbr : ∀ m (hm1 : 1 ≤ m), n < m →
      φ.symm (h₁ * bridge m hm1 * h₁⁻¹) ∈ innerGroup n := by
    intro m hm1 hnm
    have h1 := D.mem_or_mem D' hi hc hm w₁ x₁ (b := bridge m hm1)
      (fun h hh => above_bridge_iff hn hm1 hnm hh) (below_bridge hn hm1 hnm)
      (bridge_noPower hm1 hnm (g₁ := 1) (by rw [one_mul, inv_one, mul_one]; exact hcE))
      (bridge_noPower hm1 hnm w₁)
    rcases h1 with ⟨e, he⟩ | h1
    · exact absurd he (bridge_conj_not_mem hm1 hnm e)
    · exact h1
  obtain ⟨T, hT, eT⟩ := fg_innerGroup n
  let ψ : surfaceGroup →* surfaceGroup := (MulAut.conj h₁⁻¹).toMonoidHom.comp φ.toMonoidHom
  have hψ : ∀ x, ψ x = h₁⁻¹ * φ x * h₁⁻¹⁻¹ := fun _ => rfl
  obtain ⟨N, hN⟩ := exists_le_innerGroup (hT.image ψ)
  have hm1 : 1 ≤ max n N + 1 := Nat.le_add_left _ _
  have h2 := hbr (max n N + 1) hm1 (Nat.lt_succ_of_le (le_max_left _ _))
  rw [eT] at h2
  have h3 : ψ (φ.symm (h₁ * bridge (max n N + 1) hm1 * h₁⁻¹)) ∈ Subgroup.closure (ψ '' T) := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem ψ h2
  have h4 : ψ (φ.symm (h₁ * bridge (max n N + 1) hm1 * h₁⁻¹)) =
      1 * bridge (max n N + 1) hm1 * 1⁻¹ := by
    rw [hψ, φ.apply_symm_apply]
    group
  rw [h4] at h3
  exact bridge_conj_not_mem hm1 (Nat.lt_succ_of_le (le_max_right _ _)) 1 (hN h3)

end PingPong

end LochNessFiniteQuotients

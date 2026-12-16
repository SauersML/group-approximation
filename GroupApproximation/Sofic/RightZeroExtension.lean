import GroupApproximation.Sofic.LEFSofic
import GroupApproximation.Sofic.Mostly
import GroupApproximation.Sofic.SoficAction
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A group together with a set of right zeros

Let `G` act on a set `X`.  On the disjoint union of `G` and `X` put the product of `G` and

`x · g = g⁻¹ • x`,  `g · x = x`,  `x · y = y`  for `g ∈ G` and `x, y ∈ X`.

This is a monoid, `RightZeroExtension G X`.  Its units are `G`, no element of `X` is `J`-related to
the identity (`jRel_one_iff_isUnit`), and right translation by `G` is the given action, turned into
a right action.

**The point.**  If this monoid is sofic, then the action of `G` on `X` is sofic
(`isSoficAction_of_isSoficMonoid`).  In an approximate action on a finite set `Y` the elements of
`G` act by maps that are almost permutations.  Fix a point `s` of `Y`.  The map `x ↦ x · s` from
`X` to `Y` is injective on a given finite set for most `s`, and `x · (g · s) = (x g) · s` for most
`s`.  These maps are the charts of a sofic action.
-/

namespace GroupApproximation

open scoped Pointwise

/-- The disjoint union of a group `G` and a `G`-set `X`, as a monoid in which the elements of `X`
are right zeros. -/
inductive RightZeroExtension (G X : Type*) where
  | unit : G → RightZeroExtension G X
  | pt : X → RightZeroExtension G X

namespace RightZeroExtension

variable {G X : Type} [Group G] [MulAction G X]

instance : One (RightZeroExtension G X) :=
  ⟨unit 1⟩

instance : Mul (RightZeroExtension G X) :=
  ⟨fun a b => match a, b with
    | unit g, unit h => unit (g * h)
    | unit _, pt x => pt x
    | pt x, unit g => pt (g⁻¹ • x)
    | pt _, pt y => pt y⟩

omit [MulAction G X] in
theorem one_def : (1 : RightZeroExtension G X) = unit 1 :=
  rfl

theorem unit_mul_unit (g h : G) :
    (unit g : RightZeroExtension G X) * unit h = unit (g * h) :=
  rfl

theorem unit_mul_pt (g : G) (x : X) : (unit g : RightZeroExtension G X) * pt x = pt x :=
  rfl

theorem pt_mul_unit (x : X) (g : G) :
    (pt x : RightZeroExtension G X) * unit g = pt (g⁻¹ • x) :=
  rfl

theorem pt_mul_pt (x y : X) : (pt x : RightZeroExtension G X) * pt y = pt y :=
  rfl

instance : Monoid (RightZeroExtension G X) where
  mul_assoc := by
    rintro (a | a) (b | b) (c | c)
    · rw [unit_mul_unit, unit_mul_unit, unit_mul_unit, unit_mul_unit, mul_assoc]
    · rfl
    · rfl
    · rfl
    · rw [pt_mul_unit, pt_mul_unit, unit_mul_unit, pt_mul_unit, mul_inv_rev, mul_smul]
    · rfl
    · rfl
    · rfl
  one_mul := by
    rintro (a | a)
    · rw [one_def, unit_mul_unit, one_mul]
    · rfl
  mul_one := by
    rintro (a | a)
    · rw [one_def, unit_mul_unit, mul_one]
    · rw [one_def, pt_mul_unit, inv_one, one_smul]

/-- The inclusion of the group. -/
def unitHom : G →* RightZeroExtension G X where
  toFun := unit
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-! ## Units and the `J`-class of the identity -/

theorem exists_mul_pt_mul (a b : RightZeroExtension G X) (x : X) :
    ∃ y : X, a * pt x * b = pt y := by
  rcases a with g | u <;> rcases b with h | v
  · exact ⟨h⁻¹ • x, rfl⟩
  · exact ⟨v, rfl⟩
  · exact ⟨h⁻¹ • x, rfl⟩
  · exact ⟨v, rfl⟩

theorem isUnit_unit (g : G) : IsUnit (unit g : RightZeroExtension G X) :=
  (Group.isUnit g).map unitHom

theorem not_jRel_pt (x : X) : ¬ JRel (pt x : RightZeroExtension G X) 1 := by
  intro h
  obtain ⟨a, b, hab⟩ := h.exists_mul_mul_eq_one
  obtain ⟨y, hy⟩ := exists_mul_pt_mul a b x
  rw [hy, one_def] at hab
  cases hab

/-- The `J`-class of the identity is the group of units. -/
theorem jRel_one_iff_isUnit (m : RightZeroExtension G X) : JRel m 1 ↔ IsUnit m := by
  refine ⟨fun h => ?_, JRel.of_isUnit⟩
  rcases m with g | x
  · exact isUnit_unit g
  · exact absurd h (not_jRel_pt x)

theorem exists_eq_unit (u : (RightZeroExtension G X)ˣ) :
    ∃ g : G, (u : RightZeroExtension G X) = unit g := by
  have key : ∀ m : RightZeroExtension G X, JRel m 1 → ∃ g : G, m = unit g := by
    rintro (g | x) h
    · exact ⟨g, rfl⟩
    · exact absurd h (not_jRel_pt x)
  exact key u (JRel.of_isUnit u.isUnit)

variable (G X) in
/-- The group of units is `G`. -/
noncomputable def unitsEquiv : G ≃* (RightZeroExtension G X)ˣ :=
  MulEquiv.ofBijective ((Units.map (unitHom : G →* RightZeroExtension G X)).comp
    (toUnits : G ≃* Gˣ).toMonoidHom) <| by
    constructor
    · intro g h hgh
      have hval : (unit g : RightZeroExtension G X) = unit h := congrArg Units.val hgh
      exact RightZeroExtension.unit.inj hval
    · intro u
      obtain ⟨g, hg⟩ := exists_eq_unit u
      exact ⟨g, Units.ext hg.symm⟩

theorem unitsEquiv_val (g : G) :
    ((unitsEquiv G X g : (RightZeroExtension G X)ˣ) : RightZeroExtension G X) = unit g :=
  rfl

theorem units_residuallyFinite [Group.ResiduallyFinite G] :
    Group.ResiduallyFinite (RightZeroExtension G X)ˣ :=
  residuallyFinite_of_injective (unitsEquiv G X).symm.toMonoidHom (unitsEquiv G X).symm.injective

/-- If the pointwise stabiliser of every orbit in `X` is trivial, then so is the pointwise
stabiliser of every orbit of the units on the monoid under right translation. -/
theorem orbitStabiliser_eq_bot
    (htriv : ∀ (x : X) (g : G), (∀ h : G, g • h • x = h • x) → g = 1)
    (m : RightZeroExtension G X) : orbitStabiliser m = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu => ?_
  obtain ⟨g, rfl⟩ := (unitsEquiv G X).surjective u
  have hg : ∀ h : G, m * unit h * unit g = m * unit h := fun h =>
    mem_orbitStabiliser.mp hu (unitsEquiv G X h)
  suffices hone : g = 1 by rw [hone, map_one]
  rcases m with k | x
  · have h1 : (unit (k * 1 * g) : RightZeroExtension G X) = unit (k * 1) := hg 1
    exact mul_eq_left.mp (RightZeroExtension.unit.inj h1)
  · refine inv_eq_one.mp (htriv x g⁻¹ fun h => ?_)
    have h1 : (pt (g⁻¹ • h⁻¹⁻¹ • x) : RightZeroExtension G X) = pt (h⁻¹⁻¹ • x) := hg h⁻¹
    rw [inv_inv] at h1
    exact RightZeroExtension.pt.inj h1

/-- If `G` is finitely generated and transitive on `X`, then the monoid is finitely generated. -/
theorem fg_of_transitive (hG : Group.FG G) (x₀ : X) (htrans : ∀ x : X, ∃ g : G, g • x₀ = x) :
    Monoid.FG (RightZeroExtension G X) := by
  obtain ⟨S, hS, hSf⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp hG)
  let T : Set (RightZeroExtension G X) := insert (pt x₀) (unit '' S)
  have hT : T.Finite := (hSf.image unit).insert (pt x₀)
  refine Monoid.fg_iff.mpr ⟨T, ?_, hT⟩
  have hle : Submonoid.closure S ≤
      (Submonoid.closure T).comap (unitHom : G →* RightZeroExtension G X) :=
    Submonoid.closure_le.mpr fun s hs => by
      show (unit s : RightZeroExtension G X) ∈ Submonoid.closure T
      exact Submonoid.subset_closure (Or.inr ⟨s, hs, rfl⟩)
  rw [hS] at hle
  have hunit : ∀ g : G, (unit g : RightZeroExtension G X) ∈ Submonoid.closure T :=
    fun g => hle (Submonoid.mem_top g)
  refine eq_top_iff.mpr fun m _ => ?_
  rcases m with g | x
  · exact hunit g
  · obtain ⟨g, rfl⟩ := htrans x
    have hmul : (pt (g • x₀) : RightZeroExtension G X) = pt x₀ * unit g⁻¹ := by
      rw [pt_mul_unit, inv_inv]
    rw [hmul]
    exact mul_mem (Submonoid.subset_closure (Or.inl rfl)) (hunit g⁻¹)

/-! ## A sofic model of the monoid gives a sofic model of the action -/

/-- **From monoids to actions.**  If the monoid is sofic, then the action of `G` on `X` is sofic. -/
theorem isSoficAction_of_isSoficMonoid (hM : IsSoficMonoid (RightZeroExtension G X)) :
    IsSoficAction G X := by
  classical
  intro F E ε hε
  let U : Finset G := F ∪ F * F
  let K : Finset (RightZeroExtension G X) := (U ∪ U⁻¹).image unit ∪ E.image pt
  have hKU : ∀ g ∈ U, (unit g : RightZeroExtension G X) ∈ K := fun g hg =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hg))
  have hKU' : ∀ g ∈ U, (unit g⁻¹ : RightZeroExtension G X) ∈ K := fun g hg =>
    Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.inv_mem_inv hg)))
  have hKE : ∀ x ∈ E, (pt x : RightZeroExtension G X) ∈ K := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hFU : ∀ g ∈ F, g ∈ U := fun _ hg => Finset.mem_union_left _ hg
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((E ×ˢ E).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((F ×ˢ E).card : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact Nat.cast_nonneg _
  have hD : 0 < 4 + n + 2 * m := by linarith
  obtain ⟨δ, hδ, hsum⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ + n * δ + m * (2 * δ) = ε := by
    refine ⟨ε / (4 + n + 2 * m), div_pos hε hD, ?_⟩
    have hmul : ε / (4 + n + 2 * m) * (4 + n + 2 * m) = ε := div_mul_cancel₀ ε hD.ne'
    linear_combination hmul
  have hnδ : 0 ≤ n * δ := mul_nonneg hn0 hδ.le
  have hmδ : 0 ≤ m * (2 * δ) := mul_nonneg hm0 (by linarith)
  obtain ⟨Y, _, _, act, hact⟩ := hM K δ hδ
  haveI hY : Fintype Y := Fintype.ofFinite Y
  have hcardY : 0 < Fintype.card Y := Fintype.card_pos
  have hposY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr hcardY
  have hposN : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  -- the maps of the group elements are almost permutations
  have hperm : ∀ g : G, ∃ σ : Equiv.Perm Y,
      (g = 1 → σ = 1) ∧ (g ∈ U → Mostly δ fun y => act (unit g) y = σ y) := by
    intro g
    by_cases hg1 : g = 1
    · refine ⟨1, fun _ => rfl, fun _ => Mostly.of_forall hδ.le fun y => ?_⟩
      rw [hg1]
      exact hact.one_act y
    · by_cases hgU : g ∈ U
      · have hinv : Mostly δ fun y => act (unit g) (act (unit g⁻¹) y) = y := by
          refine (Mostly.of_le_proportion
            (hact.mul_act _ (hKU g hgU) _ (hKU' g hgU))).mono fun y hy => ?_
          have hy' : act (unit g) (act (unit g⁻¹) y) = act (unit g * unit g⁻¹) y := hy
          rw [unit_mul_unit, mul_inv_cancel] at hy'
          exact hy'.trans (hact.one_act y)
        obtain ⟨σ, hσ⟩ := exists_perm_mostly (act (unit g)) (act (unit g⁻¹)) hinv
        exact ⟨σ, fun h => absurd h hg1, fun _ => hσ⟩
      · exact ⟨1, fun _ => rfl, fun h => absurd h hgU⟩
  choose σ hσ1 hσ using hperm
  -- the good points
  obtain ⟨good, hgood_iff⟩ : ∃ good : Y → Prop, ∀ s, good s ↔
      (∀ q ∈ E ×ˢ E, q.1 ≠ q.2 → act (pt q.1) s ≠ act (pt q.2) s) ∧
        ∀ q ∈ F ×ˢ E, act (pt q.2) (σ q.1 s) = act (pt (q.1⁻¹ • q.2)) s :=
    ⟨fun s => (∀ q ∈ E ×ˢ E, q.1 ≠ q.2 → act (pt q.1) s ≠ act (pt q.2) s) ∧
      ∀ q ∈ F ×ˢ E, act (pt q.2) (σ q.1 s) = act (pt (q.1⁻¹ • q.2)) s, fun _ => Iff.rfl⟩
  have hgood : Mostly ε good := by
    have h1 : Mostly (n * δ) fun s =>
        ∀ q ∈ E ×ˢ E, q.1 ≠ q.2 → act (pt q.1) s ≠ act (pt q.2) s := by
      rw [hn]
      refine Mostly.forall_finset (E ×ˢ E) hδ.le fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      by_cases hne : q.1 = q.2
      · exact Mostly.of_forall hδ.le fun _ h => absurd hne h
      · have hne' : (pt q.1 : RightZeroExtension G X) ≠ pt q.2 := fun h =>
          hne (RightZeroExtension.pt.inj h)
        exact (Mostly.not_of_proportion_le
          (hact.separated _ (hKE _ hq1) _ (hKE _ hq2) hne')).mono fun _ h _ => h
    have h2 : Mostly (m * (2 * δ)) fun s =>
        ∀ q ∈ F ×ˢ E, act (pt q.2) (σ q.1 s) = act (pt (q.1⁻¹ • q.2)) s := by
      rw [hm]
      refine Mostly.forall_finset (F ×ˢ E) (by linarith) fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have h3 := Mostly.of_le_proportion
        (hact.mul_act _ (hKE _ hq2) _ (hKU _ (hFU _ hq1)))
      refine ((h3.and (hσ q.1 (hFU _ hq1))).weaken (by linarith)).mono fun s hs => ?_
      have hs2 : act (unit q.1) s = σ q.1 s := hs.2
      rw [← hs2]
      exact hs.1
    exact ((h1.and h2).weaken (by linarith)).mono fun s hs => (hgood_iff s).mpr hs
  refine ⟨{
    Site := Y
    siteFintype := hY
    siteDecEq := Classical.decEq Y
    siteNonempty := hcardY
    act := σ
    act_one := hσ1 1 rfl
    act_mul := ?_
    good := Finset.univ.filter good
    good_card := ?_
    Chart := Y
    chartFintype := hY
    chart := fun s x => act (pt x) s
    chart_inj := ?_
    chart_equivariant := ?_ }⟩
  · intro g hg h hh
    have hgh : g * h ∈ U := Finset.mem_union_right _ (Finset.mul_mem_mul hg hh)
    have h1 := hσ (g * h) hgh
    have h2 := Mostly.of_le_proportion
      (hact.mul_act _ (hKU g (hFU g hg)) _ (hKU h (hFU h hh)))
    have h3 := hσ h (hFU h hh)
    have h4 := (hσ g (hFU g hg)).comp_perm (σ h)
    have hall : Mostly ε fun y => σ (g * h) y = (σ g * σ h) y := by
      refine (((h1.and h2).and (h3.and h4)).weaken (by linarith)).mono fun y hy => ?_
      have e1 : act (unit (g * h)) y = σ (g * h) y := hy.1.1
      have e2 : act (unit g) (act (unit h) y) = act (unit (g * h)) y := hy.1.2
      have e3 : act (unit h) y = σ h y := hy.2.1
      have e4 : act (unit g) (σ h y) = σ g (σ h y) := hy.2.2
      rw [Equiv.Perm.mul_apply, ← e1, ← e2, e3, e4]
    rw [permDist, div_le_iff₀ hposY, ← ncard_setOf_eq_card_filter, ← Nat.card_eq_fintype_card]
    exact hall
  · have hprop := hgood.le_proportion
    rw [proportion, le_div_iff₀ hposN] at hprop
    rw [← ncard_setOf_eq_card_filter, ← Nat.card_eq_fintype_card]
    exact hprop
  · intro s hs x hx y hy hxy
    by_contra hne
    exact ((hgood_iff s).mp (Finset.mem_filter.mp hs).2).1 (x, y)
      (Finset.mem_product.mpr ⟨hx, hy⟩) hne hxy
  · intro g hg s hs _ x hx _
    exact ((hgood_iff s).mp (Finset.mem_filter.mp hs).2).2 (g, x)
      (Finset.mem_product.mpr ⟨hg, hx⟩)

end RightZeroExtension

end GroupApproximation

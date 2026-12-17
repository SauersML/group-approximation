import GroupApproximation.SmoothCAT.ConicParts
import GroupApproximation.SmoothCAT.Divide

/-!
# Charts of a conic space

A CHART of a conic space `Y` of dimension `j + k` is an open set `U` with coordinates `v` in `ℝ^j` and `pr` in a
conic CAT(1) sphere `Λ` of dimension `k`. It maps segments to segments of `Λ`, and each cone chart of `Λ` at `pr y`
gives a cone chart of `Y` at `y`, whose radius is smaller by a fixed factor. The translations of `ℝ^j` are motions
of `U`.

There are two sources of charts. If `Y` is a cone near `y₀`, over the link `L`, then the points near `y₀` and
different from `y₀` have a chart with `j = 1`: the coordinates are the distance from `y₀` and the direction in `L`
(`ChartOfCone`). If a chart is given and `Λ` is a cone near `λ`, then the points with `pr y ≠ λ` near this fibre have
a chart with `j + 1` in place of `j` (`ChartOfChart`).

A point is CRITICAL if no motion decreases the distance from `o` at a positive rate. `CriticalIsolated` says that
critical points are isolated. It follows from `RimIsServed`: in a CAT(1) sphere the points near a point at distance
`π / 2` from `o`, and closer to `o`, are not critical, with a uniform rate.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-- The ball of radius `R` around `z` is a cone over a conic CAT(1) sphere of dimension `m - 1`. For `m = 0` there
is no condition. -/
def HasCone : ℕ → (ℝ → ℝ → ℝ → ℝ) → {Y : Type} → [MetricSpace Y] → Y → ℝ → Prop
  | 0, _, _, _, _, _ => True
  | m + 1, D, Y, _, z, R => ∃ (L : Type) (_ : MetricSpace L) (dir : Y → L),
      CompactSpace L ∧ IsSpherical L ∧ IsConic m sphLaw L ∧
      Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧ IsConeAt D z R dir

theorem IsConic.hasCone {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsConic (m + 1) D Y)
    (z : Y) : ∃ R > 0, HasCone (m + 1) D z R := by
  obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := h z
  exact ⟨R, k5.pos, L, dL, dir, k1, k2, k3, k4, k5⟩

/-- A chart with coordinates `v` in `ℝ^j` and `pr` in the conic sphere `Λ` of dimension `k`. -/
structure IsChart (D : ℝ → ℝ → ℝ → ℝ) (j k : ℕ) {Y Λ : Type} [MetricSpace Y] [MetricSpace Λ] (U : Set Y)
    (v : Y → EuclideanSpace ℝ (Fin j)) (pr : Y → Λ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  compact : CompactSpace Λ
  spherical : IsSpherical Λ
  conic : IsConic k sphLaw Λ
  sphere : Nonempty (Λ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  isOpen : IsOpen U
  convex : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q → p ∈ U
  image : IsOpen ((fun y => (v y, pr y)) '' U)
  v_le : ∀ y ∈ U, ∀ q ∈ U, ‖v y - v q‖ ≤ C * dist y q
  pr_le : ∀ y ∈ U, ∀ q ∈ U, dist (pr y) (pr q) ≤ C * dist y q
  le : ∀ y ∈ U, ∀ q ∈ U, dist y q ≤ C * (‖v y - v q‖ + dist (pr y) (pr q))
  lt_pi : ∀ y ∈ U, ∀ q ∈ U, dist (pr y) (pr q) < Real.pi
  between : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q → Between (pr y) (pr p) (pr q)
  /-- The way in `Λ` is made at a speed that is constant up to the factor `C`. -/
  even : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q →
    dist y p * dist (pr y) (pr q) ≤ C * (dist (pr y) (pr p) * dist y q)
  cone : ∀ y ∈ U, ∀ r, 0 < r → r ≤ 1 → HasCone k sphLaw (pr y) r → HasCone (j + k) D y (r / C)

/-- Near `x` the motion `g` is the translation by the vector `u` of the chart, and its speed is at most 1. -/
def IsShift {j : ℕ} {Y Λ : Type} [MetricSpace Y] (U : Set Y) (v : Y → EuclideanSpace ℝ (Fin j)) (pr : Y → Λ)
    (u : EuclideanSpace ℝ (Fin j)) (g : ℝ → Y → Y) (x : Y) : Prop :=
  ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
    g s y ∈ U ∧ v (g s y) = v y + s • u ∧ pr (g s y) = pr y ∧ dist (g s y) y ≤ s

/-- The translations of the charts of a conic space of dimension `m`. -/
def Translations (m : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] (x : Y) : Set (ℝ → Y → Y) :=
  {g | ∃ (j k : ℕ) (Λ : Type) (_ : MetricSpace Λ) (U : Set Y) (v : Y → EuclideanSpace ℝ (Fin j)) (pr : Y → Λ)
    (C : ℝ) (u : EuclideanSpace ℝ (Fin j)), 1 ≤ j ∧ j + k = m ∧ IsChart D j k U v pr C ∧ x ∈ U ∧
      IsShift U v pr u g x}

theorem isMoves_translations (m : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] : IsMoves (Translations m D Y) where
  speed := by
    rintro x g ⟨j, k, Λ, dΛ, U, v, pr, C, u, hj, hm, hU, hx, η, η0, h⟩
    exact ⟨η, η0, h.mono fun y hy s s0 s1 => (hy s s0 s1).2.2.2⟩
  near := by
    rintro x g ⟨j, k, Λ, dΛ, U, v, pr, C, u, hj, hm, hU, hx, η, η0, h⟩
    filter_upwards [hU.isOpen.mem_nhds hx, eventually_eventually_nhds.2 h] with y y1 y2
    exact ⟨j, k, Λ, dΛ, U, v, pr, C, u, hj, hm, hU, y1, η, η0, y2⟩

/-! ### The parts -/

/-- PART B5.4. If `Y` is a cone near `y₀`, over the link `L`, then a cone chart of `L` at the direction of `y` gives
a cone chart of `Y` at `y`. Its radius is smaller by a factor that is the same for all `y` whose distance from `y₀`
is between two bounds. -/
def ConeOfPoint : Prop :=
  ∀ (n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y L : Type) [MetricSpace Y] [MetricSpace L] [ProperSpace Y] [CompactSpace L],
    IsCurved D Y → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ (y₀ : Y) (R : ℝ) (dir : Y → L), IsConeAt D y₀ R dir → ∀ a b, 0 < a → b < R → ∃ C, 1 ≤ C ∧
      ∀ y, a ≤ dist y₀ y → dist y₀ y ≤ b → ∀ r, 0 < r → r ≤ 1 →
        HasCone n sphLaw (dir y) r → HasCone (n + 1) D y (r / C)

/-- PART B4.1. Charts with `j = 1` in a cone. -/
def ChartOfCone : Prop :=
  ∀ (n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y L : Type) [MetricSpace Y] [MetricSpace L] [ProperSpace Y] [CompactSpace L],
    IsCurved D Y → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ (y₀ : Y) (R : ℝ) (dir : Y → L), IsConeAt D y₀ R dir → ∀ x, x ≠ y₀ → dist y₀ x < R →
      ∃ (U : Set Y) (C : ℝ), x ∈ U ∧ U ⊆ ball y₀ R ∧
        IsChart D 1 n U (fun y => EuclideanSpace.single 0 (dist y₀ y)) dir C

/-- PART B4.2. A chart with `j + 1` from a chart with `j`. The new first coordinate is the distance of `pr y` from
`pr z`. -/
def ChartOfChart : Prop :=
  ∀ (j n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y Λ L : Type) [MetricSpace Y] [MetricSpace Λ] [MetricSpace L]
    [ProperSpace Y] [CompactSpace L],
    IsCurved D Y → ∀ (U : Set Y) (v : Y → EuclideanSpace ℝ (Fin j)) (pr : Y → Λ) (C : ℝ),
    IsChart D j (n + 1) U v pr C → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ (l : Λ) (R : ℝ) (dir : Λ → L), IsConeAt sphLaw l R dir → ∀ x ∈ U, pr x ≠ l → dist l (pr x) < R →
      ∃ (U' : Set Y) (C' : ℝ), x ∈ U' ∧ U' ⊆ U ∧
        IsChart D (j + 1) n U' (fun y => WithLp.toLp 2 (Fin.cons (dist l (pr y)) (v y).ofLp : Fin (j + 1) → ℝ))
          (fun y => dir (pr y)) C'

/-- PART B4.3. In a CAT(1) sphere the points near a point at distance `π / 2` from `o`, and closer to `o`, are not
critical, with a uniform rate. -/
def RimIsServed (m : ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], IsSpherical Y → IsConic m sphLaw Y →
    ∀ o z : Y, dist z o = Real.pi / 2 → ∃ W ∈ 𝓝 z, ∃ r > 0, ∀ x ∈ W, dist x o < Real.pi / 2 →
      ∃ g ∈ Translations m sphLaw Y x, Serves g x r fun y => dist y o

/-- PART B4.4. Critical points are isolated. -/
def CriticalIsolated (m : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] [ProperSpace Y], IsCurved D Y → IsConic m D Y →
    ∀ o z : Y, (D = sphLaw → dist z o < Real.pi / 2) → ∃ W ∈ 𝓝 z, ∀ x ∈ W, x ≠ z →
      ∃ g ∈ Translations m D Y x, ∃ r > 0, Serves g x r fun y => dist y o

/-- PART B7 and B9. The steps near a point that is served by a translation. All radii are less than `R`, and
`c s x` is the point of the segment from `x` to `o` at the distance `s` from `x`. -/
def TranslationsAreEasy (m : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] [ProperSpace Y], IsCurved D Y → IsConic m D Y →
    ∀ (o : Y) (R : ℝ) (c : ℝ → Y → Y), (D = sphLaw → R < Real.pi / 2) → IsRadial o R c →
    ∀ z : Y, z ≠ o → dist z o < R → ∀ g ∈ Translations m D Y z, ∀ N ∈ 𝓝 z, ∀ δ κ Λ : ℝ, 0 < δ → 0 < κ → 0 < Λ →
      ∃ W, IsOpen W ∧ z ∈ W ∧ IsEasy o R c (Translations m D Y) δ κ Λ g N W

end SmoothCAT

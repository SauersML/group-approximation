import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Supramenable semigroups

`IsSupramenable S` says that for every nonempty `A ⊆ S` there is a finitely additive measure on all
subsets of `S`, with values in `[0, ∞]`, that gives `A` the measure `1` and does not change when a
set is translated from the left. For groups this is Rosenblatt's definition.

The main result, `isSupramenable_of_degree`, is about a left cancellative semigroup with an additive
degree `deg : S → ℕ`. If the number of elements of degree at most `n` grows more slowly than every
exponential function of `n`, then `S` is supramenable.

The proof chooses radii `r k` such that `A` has few elements with degree near `r k`
(`exists_flat`). A set `X` is called *good* if the same is true for `X`, compared with `A`. The good
sets are closed under unions and subsets, and `X` is good if and only if `s * X` is. The measure of
a good set `X` is a limit of the quotients `|X ∩ D (r k)| / |A ∩ D (r k)|`, where `D n` is the set
of all elements of degree at most `n`. The other sets get the measure `∞`.
-/

namespace Kourovka1012

open Filter Topology
open scoped ENNReal

/-- A semigroup `S` is *supramenable* if for every nonempty `A ⊆ S` there is a finitely additive
`μ` on all subsets of `S`, with values in `[0, ∞]`, such that `μ A = 1` and `μ (s * X) = μ X` for
all `s ∈ S` and `X ⊆ S`. (Then `μ ∅ = 0`, because `μ A = μ A + μ ∅`.) The definition is meant for
left cancellative semigroups, and it implies left cancellation (`IsSupramenable.left_cancel`). -/
def IsSupramenable (S : Type) [Semigroup S] : Prop :=
  ∀ A : Set S, A.Nonempty → ∃ μ : Set S → ℝ≥0∞,
    (∀ X Y : Set S, Disjoint X Y → μ (X ∪ Y) = μ X + μ Y) ∧ μ A = 1 ∧
      ∀ (s : S) (X : Set S), μ ((fun x => s * x) '' X) = μ X

/-- A supramenable semigroup is left cancellative: if `s * x = s * y` with `x ≠ y`, then a measure
that gives `{s * x}` the measure `1` gives `{x, y}` the measures `1` and `2`. -/
theorem IsSupramenable.left_cancel {S : Type} [Semigroup S] (h : IsSupramenable S) {s x y : S}
    (hxy : s * x = s * y) : x = y := by
  by_contra hne
  obtain ⟨μ, hadd, hone, hinv⟩ := h {s * x} (Set.singleton_nonempty _)
  have hx : μ {x} = 1 := by
    rw [← hinv s {x}, Set.image_singleton]
    exact hone
  have hy : μ {y} = 1 := by
    rw [← hinv s {y}, Set.image_singleton, ← hxy]
    exact hone
  have h1 := hinv s ({x} ∪ {y})
  rw [Set.image_union, Set.image_singleton, Set.image_singleton, ← hxy, Set.union_self, hone,
    hadd _ _ (Set.disjoint_singleton.2 hne), hx, hy] at h1
  exact absurd (h1.trans one_add_one_eq_two) ENNReal.one_lt_two.ne

/-- A monotone function that grows more slowly than every exponential function changes only by a
small proportion on some long intervals. -/
theorem exists_flat {α : ℕ → ℕ} (hmono : Monotone α) {n₀ : ℕ} (h1 : 1 ≤ α n₀)
    (h : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ n : ℕ, Real.log (α n : ℝ) ≤ δ * n + B) (k : ℕ) :
    ∃ r, k ≤ r ∧ 1 ≤ α (r - k) ∧ k * α (r + k) ≤ (k + 1) * α (r - k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨n₀, Nat.zero_le _, h1, by rw [zero_mul]; exact Nat.zero_le _⟩
  by_contra hne
  have hne' : ∀ r, k ≤ r → 1 ≤ α (r - k) → (k + 1) * α (r - k) < k * α (r + k) :=
    fun r h2 h3 => not_le.1 fun h4 => hne ⟨r, h2, h3, h4⟩
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hq : 1 + 1 / (k : ℝ) = (k + 1) / k := by rw [add_div, div_self hk'.ne']
  have hq0 : 0 < 1 + 1 / (k : ℝ) := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (1 + 1 / (k : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.2 hk'))
  have step : ∀ n, n₀ ≤ n → (1 + 1 / (k : ℝ)) * α n ≤ α (n + 2 * k) := by
    intro n hn
    have h2 := hne' (n + k) (Nat.le_add_left _ _)
      (by rw [Nat.add_sub_cancel]; exact h1.trans (hmono hn))
    rw [Nat.add_sub_cancel, show n + k + k = n + 2 * k by ring] at h2
    have h3 : ((k : ℝ) + 1) * α n ≤ k * α (n + 2 * k) := by exact_mod_cast h2.le
    rw [hq, div_mul_eq_mul_div, div_le_iff₀ hk']
    linarith
  have iter : ∀ j : ℕ, (1 + 1 / (k : ℝ)) ^ j ≤ α (n₀ + 2 * k * j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_zero, add_zero]
      exact_mod_cast h1
    | succ j ih =>
      have h2 := step (n₀ + 2 * k * j) (Nat.le_add_right _ _)
      rw [show n₀ + 2 * k * (j + 1) = n₀ + 2 * k * j + 2 * k by ring, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hq0.le).trans h2
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (4 * k) = c :=
    ⟨c / (4 * k), by positivity, div_mul_cancel₀ c (by positivity)⟩
  obtain ⟨B, hB⟩ := h δ hδ0
  obtain ⟨j, hj⟩ := exists_nat_gt ((δ * n₀ + B) / (c / 2))
  rw [div_lt_iff₀ (half_pos hc0)] at hj
  have h2 : (j : ℝ) * c ≤ δ * ((n₀ + 2 * k * j : ℕ) : ℝ) + B := by
    refine le_trans ?_ (hB _)
    rw [hc, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hq0 j) (iter j)
  have h3 : δ * ((n₀ + 2 * k * j : ℕ) : ℝ) = δ * n₀ + j * (δ * (4 * k)) / 2 := by
    push_cast
    ring
  rw [h3, hδ] at h2
  linarith

section Degree

variable {S : Type}

open scoped Classical in
/-- The number of elements of `X` in `D r`. -/
noncomputable def num (D : ℕ → Finset S) (X : Set S) (r : ℕ) : ℕ :=
  ((D r).filter fun x => x ∈ X).card

open scoped Classical in
/-- The number of elements of `X` whose degree differs from `r` by at most about `δ`. -/
noncomputable def win (deg : S → ℕ) (D : ℕ → Finset S) (X : Set S) (r δ : ℕ) : ℕ :=
  ((D (r + δ)).filter fun x => x ∈ X ∧ r < deg x + δ).card

variable {deg : S → ℕ} {D : ℕ → Finset S}

theorem num_mono (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (X : Set S) : Monotone (num D X) := by
  classical
  intro r t hrt
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨(hD _ _).2 (((hD _ _).1 h1).trans hrt), h2⟩

theorem num_union {X Y : Set S} (h : Disjoint X Y) (r : ℕ) :
    num D (X ∪ Y) r = num D X r + num D Y r := by
  classical
  have hdis : Disjoint ((D r).filter fun x => x ∈ X) ((D r).filter fun x => x ∈ Y) :=
    Finset.disjoint_left.2 fun x h1 h2 =>
      Set.disjoint_left.1 h (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  unfold num
  rw [← Finset.card_union_eq_card_add_card.2 hdis]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
  tauto

theorem win_mono {X Y : Set S} (h : X ⊆ Y) (r δ : ℕ) : win deg D X r δ ≤ win deg D Y r δ := by
  classical
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨h1, h h2, h3⟩

theorem win_union_le (X Y : Set S) (r δ : ℕ) :
    win deg D (X ∪ Y) r δ ≤ win deg D X r δ + win deg D Y r δ := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z : Set S, X ∪ Y = Z := ⟨_, rfl⟩
  rw [hZ]
  refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
  rw [← hZ] at h2
  rcases h2 with h2 | h2
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h3⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, h3⟩)

theorem win_add_num_le (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (X : Set S) {r k δ : ℕ} (hδ : δ ≤ k)
    (hk : k ≤ r) : win deg D X r δ + num D X (r - k) ≤ num D X (r + k) := by
  classical
  have hdis : Disjoint ((D (r + δ)).filter fun x => x ∈ X ∧ r < deg x + δ)
      ((D (r - k)).filter fun x => x ∈ X) := by
    refine Finset.disjoint_left.2 fun x h h' => ?_
    obtain ⟨-, -, h1⟩ := Finset.mem_filter.1 h
    have h2 := (hD _ _).1 (Finset.mem_filter.1 h').1
    omega
  unfold win num
  rw [← Finset.card_union_eq_card_add_card.2 hdis]
  refine Finset.card_le_card fun x hx => ?_
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 h
    have h3 := (hD _ _).1 h1
    exact Finset.mem_filter.2 ⟨(hD _ _).2 (by omega), h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    have h3 := (hD _ _).1 h1
    exact Finset.mem_filter.2 ⟨(hD _ _).2 (by omega), h2⟩

/-- `X` is *good* for `A` and the radii `r k` if the number of elements of `X` with degree near
`r k` is small compared with the number of elements of `A` with degree at most `r k`. -/
def Good (deg : S → ℕ) (D : ℕ → Finset S) (A : Set S) (r : ℕ → ℕ) (X : Set S) : Prop :=
  ∀ δ, Tendsto (fun k => (win deg D X (r k) δ : ℝ≥0∞) / num D A (r k)) atTop (𝓝 0)

variable {A X Y : Set S} {r : ℕ → ℕ}

theorem Good.of_le {Z : Set S} (e : ℕ) (h : Good deg D A r X)
    (hle : ∀ k δ, win deg D Z (r k) δ ≤ win deg D X (r k) (δ + e)) : Good deg D A r Z := fun δ =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (δ + e)) (fun _ => bot_le)
    fun k => ENNReal.div_le_div_right (Nat.cast_le.2 (hle k δ)) _

theorem Good.mono (h : Good deg D A r Y) (hXY : X ⊆ Y) : Good deg D A r X :=
  h.of_le 0 fun k δ => win_mono hXY (r k) δ

theorem Good.union (hX : Good deg D A r X) (hY : Good deg D A r Y) : Good deg D A r (X ∪ Y) := by
  intro δ
  have h := (hX δ).add (hY δ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun k => ?_
  change (win deg D (X ∪ Y) (r k) δ : ℝ≥0∞) / num D A (r k)
    ≤ (win deg D X (r k) δ : ℝ≥0∞) / num D A (r k) + (win deg D Y (r k) δ : ℝ≥0∞) / num D A (r k)
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast win_union_le X Y (r k) δ) _

variable [Semigroup S]

theorem num_image_le (hdeg : ∀ s t, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (s : S) (X : Set S) (r : ℕ) :
    num D ((fun x => s * x) '' X) r ≤ num D X r := by
  classical
  unfold num
  refine le_trans (Finset.card_le_card (t := ((D r).filter fun x => x ∈ X).image
    fun x => s * x) fun y hy => ?_) Finset.card_image_le
  obtain ⟨h1, x, hx, rfl⟩ := Finset.mem_filter.1 hy
  have h2 : deg (s * x) ≤ r := (hD _ _).1 h1
  rw [hdeg] at h2
  exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨(hD _ _).2 (by omega), hx⟩, rfl⟩

theorem win_image_le (hdeg : ∀ s t, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (s : S) (X : Set S) (r δ : ℕ) :
    win deg D ((fun x => s * x) '' X) r δ ≤ win deg D X r (δ + deg s) := by
  classical
  unfold win
  refine le_trans (Finset.card_le_card (t := ((D (r + (δ + deg s))).filter
    fun x => x ∈ X ∧ r < deg x + (δ + deg s)).image fun x => s * x) fun y hy => ?_)
    Finset.card_image_le
  obtain ⟨h1, ⟨x, hx, rfl⟩, h3⟩ := Finset.mem_filter.1 hy
  have h2 : deg (s * x) ≤ r + δ := (hD _ _).1 h1
  have h4 : r < deg (s * x) + δ := h3
  rw [hdeg] at h2 h4
  exact Finset.mem_image.2
    ⟨x, Finset.mem_filter.2 ⟨(hD _ _).2 (by omega), hx, by omega⟩, rfl⟩

variable [IsLeftCancelMul S]

theorem win_le_image (hdeg : ∀ s t, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (s : S) (X : Set S) (r δ : ℕ) :
    win deg D X r δ ≤ win deg D ((fun x => s * x) '' X) r (δ + deg s) := by
  classical
  refine Finset.card_le_card_of_injOn (fun x => s * x) (fun x hx => ?_)
    fun x _ y _ h => mul_left_cancel h
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
  have h4 := (hD _ _).1 h1
  have h5 := hdeg s x
  have h6 : deg (s * x) ≤ r + (δ + deg s) := by omega
  have h7 : r < deg (s * x) + (δ + deg s) := by omega
  exact Finset.mem_filter.2 ⟨(hD _ _).2 h6, ⟨x, h2, rfl⟩, h7⟩

theorem num_le_image (hdeg : ∀ s t, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (s : S) (X : Set S) (r : ℕ) :
    num D X r ≤ num D ((fun x => s * x) '' X) r + win deg D X r (deg s) := by
  classical
  have h : (((D r).filter fun x => x ∈ X).filter fun x => deg (s * x) ≤ r).card
      ≤ num D ((fun x => s * x) '' X) r := by
    refine Finset.card_le_card_of_injOn (fun x => s * x) (fun x hx => ?_)
      fun x _ y _ h => mul_left_cancel h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨(hD _ _).2 h2, ⟨x, (Finset.mem_filter.1 h1).2, rfl⟩⟩
  refine le_trans (le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _))
    (Nat.add_le_add_right h _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  have h3 := (hD _ _).1 h1
  have h4 := hdeg s x
  by_cases h5 : deg (s * x) ≤ r
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h5⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨(hD _ _).2 (by omega), h2, by omega⟩)

theorem good_image_iff (hdeg : ∀ s t, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r) (s : S) :
    Good deg D A r ((fun x => s * x) '' X) ↔ Good deg D A r X :=
  ⟨fun h => h.of_le (deg s) fun k δ => win_le_image hdeg hD s X (r k) δ,
    fun h => h.of_le (deg s) fun k δ => win_image_le hdeg hD s X (r k) δ⟩

/-- **Supramenability from a degree.** A left cancellative semigroup with an additive degree is
supramenable if the number of its elements of degree at most `n` grows more slowly than every
exponential function of `n`. -/
theorem isSupramenable_of_degree (hdeg : ∀ s t : S, deg (s * t) = deg s + deg t)
    (hD : ∀ r s, s ∈ D r ↔ deg s ≤ r)
    (hgrow : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ n : ℕ, Real.log ((D n).card : ℝ) ≤ δ * n + B) :
    IsSupramenable S := by
  classical
  rintro A ⟨a, ha⟩
  have hα1 : 1 ≤ num D A (deg a) :=
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨(hD _ _).2 le_rfl, ha⟩⟩
  have hgrowA : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ n : ℕ, Real.log (num D A n : ℝ) ≤ δ * n + B := by
    intro δ hδ
    obtain ⟨B, hB⟩ := hgrow δ hδ
    refine ⟨B, fun n => le_trans ?_ (hB n)⟩
    rcases Nat.eq_zero_or_pos (num D A n) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Finset.card_filter_le _ _))
  choose r hr1 hr2 hr3 using exists_flat (num_mono hD A) hα1 hgrowA
  have hα : ∀ k, (num D A (r k) : ℝ≥0∞) ≠ 0 := fun k =>
    Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 ((hr2 k).trans (num_mono hD A (Nat.sub_le _ _))))
  have hA : Good deg D A r A := by
    intro δ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (Eventually.of_forall fun _ => bot_le)
      (eventually_atTop.2 ⟨max δ 1, fun k hk => ?_⟩)
    have hδk : δ ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have h1 : k * win deg D A (r k) δ ≤ num D A (r k) := by
      have h2 := Nat.mul_le_mul_left k (win_add_num_le hD A hδk (hr1 k))
      have h3 := hr3 k
      have h4 := num_mono hD A (Nat.sub_le (r k) k)
      rw [mul_add] at h2
      rw [add_mul, one_mul] at h3
      omega
    have h5 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine ENNReal.div_le_of_le_mul ?_
    calc (win deg D A (r k) δ : ℝ≥0∞)
        = (k : ℝ≥0∞)⁻¹ * (k * win deg D A (r k) δ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h5 (ENNReal.natCast_ne_top k), one_mul]
      _ ≤ (k : ℝ≥0∞)⁻¹ * num D A (r k) := by
          gcongr
          exact_mod_cast h1
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim : ∀ X : Set S, ∃ L : ℝ≥0∞,
      Tendsto (fun k => (num D X (r k) : ℝ≥0∞) / num D A (r k)) (hyperfilter ℕ) (𝓝 L) :=
    fun X => ⟨_, ((hyperfilter ℕ).map
      fun k => (num D X (r k) : ℝ≥0∞) / num D A (r k)).le_nhds_lim⟩
  choose L hL using hlim
  obtain ⟨μ, hμ1, hμ2⟩ : ∃ μ : Set S → ℝ≥0∞,
      (∀ X, Good deg D A r X → μ X = L X) ∧ ∀ X, ¬ Good deg D A r X → μ X = ∞ :=
    ⟨fun X => if Good deg D A r X then L X else ∞, fun X h => if_pos h, fun X h => if_neg h⟩
  refine ⟨μ, fun X Y hXY => ?_, ?_, fun s X => ?_⟩
  · by_cases hX : Good deg D A r X
    · by_cases hY : Good deg D A r Y
      · rw [hμ1 _ (hX.union hY), hμ1 _ hX, hμ1 _ hY]
        have h : ∀ k, (num D X (r k) : ℝ≥0∞) / num D A (r k)
            + (num D Y (r k) : ℝ≥0∞) / num D A (r k)
              = (num D (X ∪ Y) (r k) : ℝ≥0∞) / num D A (r k) := fun k => by
          rw [num_union hXY, Nat.cast_add, ENNReal.add_div]
        exact tendsto_nhds_unique (hL (X ∪ Y)) (((hL X).add (hL Y)).congr h)
      · rw [hμ2 _ fun h => hY (h.mono Set.subset_union_right), hμ2 _ hY, add_top]
    · rw [hμ2 _ fun h => hX (h.mono Set.subset_union_left), hμ2 _ hX, top_add]
  · rw [hμ1 _ hA]
    exact tendsto_nhds_unique (hL A) (tendsto_const_nhds.congr fun k =>
      (ENNReal.div_self (hα k) (ENNReal.natCast_ne_top _)).symm)
  · by_cases hX : Good deg D A r X
    · rw [hμ1 _ ((good_image_iff hdeg hD s).2 hX), hμ1 _ hX]
      refine le_antisymm ?_ ?_
      · exact le_of_tendsto_of_tendsto' (hL _) (hL X) fun k =>
          ENNReal.div_le_div_right (Nat.cast_le.2 (num_image_le hdeg hD s X (r k))) _
      · have h := (hL ((fun x => s * x) '' X)).add ((hX (deg s)).mono_left hU)
        rw [add_zero] at h
        refine le_of_tendsto_of_tendsto' (hL X) h fun k => ?_
        change (num D X (r k) : ℝ≥0∞) / num D A (r k)
          ≤ (num D ((fun x => s * x) '' X) (r k) : ℝ≥0∞) / num D A (r k)
            + (win deg D X (r k) (deg s) : ℝ≥0∞) / num D A (r k)
        rw [← ENNReal.add_div]
        exact ENNReal.div_le_div_right (by exact_mod_cast num_le_image hdeg hD s X (r k)) _
    · rw [hμ2 _ fun h => hX ((good_image_iff hdeg hD s).1 h), hμ2 _ hX]

end Degree

end Kourovka1012

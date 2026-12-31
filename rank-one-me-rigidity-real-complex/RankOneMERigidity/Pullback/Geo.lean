/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Tuples
public import RankOneMERigidity.Pullback.Dim

/-!
# The two chain maps of a coupling, and their cuts

For `ω` in a conull invariant set: a vertex map `v ω : H → G`, a chain map from the Rips complex
of `G` to that of `H`, and a homotopy from the composition to the identity. Cutting to good rows
gives bounded operators on square summable cochains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset Finsupp MeasureTheory Lib.Chains
open scoped InnerProductSpace ENNReal Pointwise

variable {G H : Type} [Group G] [Group H] [Countable G] [Countable H]
  {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]

theorem push_eq_mapDomain {S T : Type*} (f : S → T) {j : ℕ} (c : Ch S j) :
    push f j c = mapDomain (fun x => f ∘ x) c := rfl

theorem mapDomain_apply_inj {α β M : Type*} [AddCommMonoid M] {g : α → β}
    (hg : Function.Injective g) (c : α →₀ M) (x : α) : mapDomain g c (g x) = c x := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => rw [mapDomain_zero, Finsupp.zero_apply, Finsupp.zero_apply]
  | add a b ha hb => rw [mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single y r =>
    rw [mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    simp only [hg.eq_iff]

theorem push_apply_of_injective {S T : Type*} {f : S → T} (hf : Function.Injective f) {j : ℕ}
    (c : Ch S j) (x : Fin j → S) : push f j c (f ∘ x) = c x := by
  rw [push_eq_mapDomain]
  exact mapDomain_apply_inj (g := fun x : Fin j → S => f ∘ x)
    (fun _ _ h => funext fun i => hf (congrFun h i)) c x

/-- The geometric data, in cochain degree `k + 2` vertices. -/
structure Geo (R : Sc G) (R' : Sc H) (k : ℕ) (μ : Measure Ω) where
  good : Set Ω
  good_meas : MeasurableSet good
  good_g : ∀ (g : G) (ω : Ω), g • ω ∈ good ↔ ω ∈ good
  good_h : ∀ (h : H) (ω : Ω), h • ω ∈ good ↔ ω ∈ good
  good_ae : ∀ᵐ ω ∂μ, ω ∈ good
  v : Ω → H → G
  v_meas : ∀ h g, MeasurableSet {ω | v ω h = g}
  v_g : ∀ (g : G), ∀ ω ∈ good, ∀ h, v (g • ω) h = g * v ω h
  v_h : ∀ (t : H), ∀ ω ∈ good, ∀ h, v (t • ω) (t * h) = v ω h
  fib : ∀ ω ∈ good, ∀ g, {h | v ω h = g}.Finite
  ρ : ∀ n, Ch G n →ₗ[ℝ] Ch G n
  ρ_bd : ∀ n c, ρ n (bd n c) = bd n (ρ (n + 1) c)
  ρ_g : ∀ (g : G) n c, ρ n (push (g * ·) n c) = push (g * ·) n (ρ n c)
  ρ_rips : ∀ n (x : Fin n → G), ∀ t ∈ (ρ n (single x 1)).support, Rips R t
  θ : Ω → ∀ n, Ch G n →ₗ[ℝ] Ch H n
  θ_bd : ∀ ω ∈ good, ∀ c, θ ω (k + 2) (bd (k + 2) c) = bd (k + 2) (θ ω (k + 3) c)
  θ_g : ∀ (g : G), ∀ ω ∈ good, ∀ n c, θ (g • ω) n (push (g * ·) n c) = θ ω n c
  θ_h : ∀ (t : H), ∀ ω ∈ good, ∀ n c, θ (t • ω) n c = push (t * ·) n (θ ω n c)
  θ_rips : ∀ ω ∈ good, ∀ n (x : Fin n → G), Rips R x →
    ∀ y ∈ (θ ω n (single x 1)).support, Rips R' y
  θ_meas : ∀ n x y, Measurable fun ω => θ ω n (single x 1) y
  U : Ω → Ch G (k + 1) →ₗ[ℝ] Ch G (k + 2)
  U' : Ω → Ch G (k + 2) →ₗ[ℝ] Ch G (k + 3)
  U_g : ∀ (g : G), ∀ ω ∈ good, ∀ c, U (g • ω) (push (g * ·) _ c) = push (g * ·) _ (U ω c)
  U_h : ∀ (t : H), ∀ ω ∈ good, ∀ c, U (t • ω) c = U ω c
  U_rips : ∀ ω ∈ good, ∀ y : Fin (k + 1) → G, Rips R y →
    ∀ t ∈ (U ω (single y 1)).support, Rips R t
  U_meas : ∀ x y, Measurable fun ω => U ω (single x 1) y
  U'_rips : ∀ ω ∈ good, ∀ x : Fin (k + 2) → G, Rips R x →
    ∀ t ∈ (U' ω (single x 1)).support, Rips R t
  homotopy : ∀ ω ∈ good, ∀ x : Fin (k + 2) → G, Rips R x →
    ρ (k + 2) (push (v ω) (k + 2) (θ ω (k + 2) (single x 1))) =
      single x 1 - bd (k + 2) (U' ω (single x 1)) - U ω (bd (k + 1) (single x 1))

namespace Geo

variable {R : Sc G} {R' : Sc H} {k : ℕ} {μ : Measure Ω} (𝒢 : Geo R R' k μ)

/-! ### An exhaustion -/

def code : G → ℕ := (Countable.exists_injective_nat G).choose

theorem code_inj : Function.Injective (code (G := G)) :=
  (Countable.exists_injective_nat G).choose_spec

/-- `g` and `h` differ by one of the first `n` elements. -/
def Small (n : ℕ) (g h : G) : Prop := code (g⁻¹ * h) < n

def smallSet (G : Type) [Group G] [Countable G] (n : ℕ) : Finset G :=
  (Set.Finite.preimage code_inj.injOn (Set.finite_lt_nat n)).toFinset

theorem mem_smallSet {n : ℕ} {g : G} : g ∈ smallSet G n ↔ code g < n := by
  rw [smallSet, Set.Finite.mem_toFinset]
  rfl

theorem card_smallSet (n : ℕ) : (smallSet G n).card ≤ n := by
  refine (card_le_card_of_injOn code (t := range n) (fun g hg => ?_) code_inj.injOn).trans
    (card_range n).le
  exact mem_range.2 (mem_smallSet.1 hg)

theorem small_mul (n : ℕ) (s g h : G) : Small n (s * g) (s * h) ↔ Small n g h := by
  unfold Small
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem Small.mem_left {n : ℕ} {g h : G} (hs : Small n g h) :
    g ∈ (smallSet G n).image fun s => h * s⁻¹ :=
  mem_image.2 ⟨g⁻¹ * h, mem_smallSet.2 hs, by group⟩

/-! ### Good tuples -/

/-- The fibre of the vertex map over `g`. -/
def fiber (ω : Ω) (g : G) : Set H := {h | 𝒢.v ω h = g}

/-- A tuple of `H` which the vertex map sends to a tuple of bounded complexity. -/
def Bg (n : ℕ) {m : ℕ} (ω : Ω) (x : Fin m → H) : Prop :=
  ω ∈ 𝒢.good ∧ (∀ i, (𝒢.fiber ω (𝒢.v ω (x i))).ncard ≤ n) ∧
    ∀ i j, Small n (𝒢.v ω (x i)) (𝒢.v ω (x j))

def Ug (n : ℕ) (ω : Ω) (y : Fin (k + 1) → G) : Prop :=
  (𝒢.U ω (single y 1)).support.card ≤ n ∧
    ∀ t, 𝒢.U ω (single y 1) t ≠ 0 → |𝒢.U ω (single y 1) t| ≤ n ∧ Small n (y 0) (t 0)

def Ag (n : ℕ) (ω : Ω) (x : Fin (k + 2) → G) : Prop :=
  ω ∈ 𝒢.good ∧ (𝒢.θ ω (k + 2) (single x 1)).support.card ≤ n ∧
    (∀ y, 𝒢.θ ω (k + 2) (single x 1) y ≠ 0 →
      |𝒢.θ ω (k + 2) (single x 1) y| ≤ n ∧ 𝒢.Bg n ω y ∧ Small n (x 0) (𝒢.v ω (y 0))) ∧
    ∀ i : Fin (k + 2), 𝒢.Ug n ω (x ∘ i.succAbove)

theorem fiber_g (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) (g' : G) :
    𝒢.fiber (g • ω) (g * g') = 𝒢.fiber ω g' := by
  ext h
  simp only [fiber, Set.mem_setOf_eq, 𝒢.v_g g ω hω, mul_right_inj]

theorem fiber_h (t : H) {ω : Ω} (hω : ω ∈ 𝒢.good) (g : G) :
    𝒢.fiber (t • ω) g = (t * ·) '' 𝒢.fiber ω g := by
  ext h
  constructor
  · intro hh
    refine ⟨t⁻¹ * h, ?_, mul_inv_cancel_left _ _⟩
    change 𝒢.v ω (t⁻¹ * h) = g
    rw [← 𝒢.v_h t ω hω, mul_inv_cancel_left]
    exact hh
  · rintro ⟨u, hu, rfl⟩
    change 𝒢.v (t • ω) (t * u) = g
    rw [𝒢.v_h t ω hω]
    exact hu

theorem Bg_g (g : G) (n : ℕ) {m : ℕ} (ω : Ω) (x : Fin m → H) :
    𝒢.Bg n (g • ω) x ↔ 𝒢.Bg n ω x := by
  unfold Bg
  rw [𝒢.good_g]
  refine and_congr_right fun hω => ?_
  simp only [𝒢.v_g g ω hω, small_mul, 𝒢.fiber_g g hω]

theorem Bg_h (t : H) (n : ℕ) {m : ℕ} (ω : Ω) (x : Fin m → H) :
    𝒢.Bg n (t • ω) ((t * ·) ∘ x) ↔ 𝒢.Bg n ω x := by
  unfold Bg
  rw [𝒢.good_h]
  refine and_congr_right fun hω => ?_
  simp only [Function.comp_apply, 𝒢.v_h t ω hω, 𝒢.fiber_h t hω,
    Set.ncard_image_of_injective _ (mul_right_injective t)]

theorem Bg_comp {n m l : ℕ} {ω : Ω} {x : Fin m → H} (h : 𝒢.Bg n ω x) (f : Fin l → Fin m) :
    𝒢.Bg n ω (x ∘ f) :=
  ⟨h.1, fun i => h.2.1 (f i), fun i j => h.2.2 (f i) (f j)⟩

/-! ### Equivariance of the good rows -/

theorem U_g_apply (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) (y : Fin (k + 1) → G)
    (t : Fin (k + 2) → G) :
    𝒢.U (g • ω) (single ((g * ·) ∘ y) 1) ((g * ·) ∘ t) = 𝒢.U ω (single y 1) t := by
  have h := 𝒢.U_g g ω hω (single y 1)
  rw [push_single] at h
  rw [h, push_apply_of_injective (mul_right_injective g)]

theorem θ_g_eq (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) {n : ℕ} (x : Fin n → G) :
    𝒢.θ (g • ω) n (single ((g * ·) ∘ x) 1) = 𝒢.θ ω n (single x 1) := by
  have h := 𝒢.θ_g g ω hω n (single x 1)
  rwa [push_single] at h

theorem Ug_g (g : G) (n : ℕ) {ω : Ω} (hω : ω ∈ 𝒢.good) (y : Fin (k + 1) → G) :
    𝒢.Ug n (g • ω) ((g * ·) ∘ y) ↔ 𝒢.Ug n ω y := by
  have h := 𝒢.U_g g ω hω (single y 1)
  rw [push_single] at h
  have hinj : Function.Injective fun t : Fin (k + 2) → G => (g * ·) ∘ t :=
    fun a b h => funext fun i => mul_right_injective g (congrFun h i)
  have hmap : 𝒢.U (g • ω) (single ((g * ·) ∘ y) 1) =
      mapDomain (fun t : Fin (k + 2) → G => (g * ·) ∘ t) (𝒢.U ω (single y 1)) := by
    rw [h, push_eq_mapDomain]
  unfold Ug
  rw [hmap, mapDomain_support_of_injective hinj, card_image_of_injective _ hinj]
  refine and_congr_right fun _ => ?_
  constructor
  · intro a t ht
    have := a ((g * ·) ∘ t) (by rwa [mapDomain_apply_inj hinj])
    rw [mapDomain_apply_inj hinj] at this
    simpa only [Function.comp_apply, small_mul] using this
  · intro a t ht
    have hm : t = (g * ·) ∘ ((g⁻¹ * ·) ∘ t) :=
      funext fun i => (mul_inv_cancel_left g (t i)).symm
    rw [hm, mapDomain_apply_inj hinj] at ht ⊢
    simpa only [Function.comp_apply, small_mul] using a _ ht

theorem Ag_g (g : G) (n : ℕ) (ω : Ω) (x : Fin (k + 2) → G) :
    𝒢.Ag n (g • ω) ((g * ·) ∘ x) ↔ 𝒢.Ag n ω x := by
  unfold Ag
  rw [𝒢.good_g]
  refine and_congr_right fun hω => ?_
  rw [𝒢.θ_g_eq g hω]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun y => imp_congr_right fun _ => and_congr_right fun _ => ?_
    rw [𝒢.Bg_g]
    refine and_congr_right fun _ => ?_
    rw [Function.comp_apply, 𝒢.v_g g ω hω, small_mul]
  · exact forall_congr' fun i => 𝒢.Ug_g g n hω (x ∘ i.succAbove)

theorem Ug_h (t : H) (n : ℕ) {ω : Ω} (hω : ω ∈ 𝒢.good) (y : Fin (k + 1) → G) :
    𝒢.Ug n (t • ω) y ↔ 𝒢.Ug n ω y := by
  unfold Ug
  rw [𝒢.U_h t ω hω]

theorem θ_h_eq (t : H) {ω : Ω} (hω : ω ∈ 𝒢.good) {n : ℕ} (x : Fin n → G) :
    𝒢.θ (t • ω) n (single x 1) =
      mapDomain (fun y : Fin n → H => (t * ·) ∘ y) (𝒢.θ ω n (single x 1)) := by
  rw [𝒢.θ_h t ω hω, push_eq_mapDomain]

theorem tup_inj (t : H) (n : ℕ) : Function.Injective fun y : Fin n → H => (t * ·) ∘ y :=
  fun _ _ h => funext fun i => mul_right_injective t (congrFun h i)

theorem Ag_h (t : H) (n : ℕ) (ω : Ω) (x : Fin (k + 2) → G) :
    𝒢.Ag n (t • ω) x ↔ 𝒢.Ag n ω x := by
  unfold Ag
  rw [𝒢.good_h]
  refine and_congr_right fun hω => ?_
  rw [𝒢.θ_h_eq t hω, mapDomain_support_of_injective (tup_inj t _),
    card_image_of_injective _ (tup_inj t _)]
  refine and_congr_right fun _ => and_congr ?_ (forall_congr' fun i => 𝒢.Ug_h t n hω _)
  have key : ∀ y : Fin (k + 2) → H,
      (𝒢.Bg n (t • ω) ((t * ·) ∘ y) ∧ Small n (x 0) (𝒢.v (t • ω) (((t * ·) ∘ y) 0))) ↔
      (𝒢.Bg n ω y ∧ Small n (x 0) (𝒢.v ω (y 0))) := by
    intro y
    rw [𝒢.Bg_h, Function.comp_apply, 𝒢.v_h t ω hω]
  constructor
  · intro a y hy
    have := a ((t * ·) ∘ y) (by rwa [mapDomain_apply_inj (tup_inj t _)])
    rw [mapDomain_apply_inj (tup_inj t _), key] at this
    exact this
  · intro a y hy
    have hm : y = (t * ·) ∘ ((t⁻¹ * ·) ∘ y) :=
      funext fun i => (mul_inv_cancel_left t (y i)).symm
    rw [hm, mapDomain_apply_inj (tup_inj t _)] at hy ⊢
    rw [key]
    exact a _ hy

/-! ### Every tuple is eventually good -/

theorem eventually_small (g h : G) : ∀ᶠ n in atTop, Small n g h :=
  eventually_gt_atTop _

theorem eventually_Bg {m : ℕ} {ω : Ω} (hω : ω ∈ 𝒢.good) (x : Fin m → H) :
    ∀ᶠ n in atTop, 𝒢.Bg n ω x := by
  have h1 : ∀ᶠ n in atTop, ∀ i, (𝒢.fiber ω (𝒢.v ω (x i))).ncard ≤ n :=
    eventually_all.2 fun i => eventually_ge_atTop _
  have h2 : ∀ᶠ n in atTop, ∀ i j, Small n (𝒢.v ω (x i)) (𝒢.v ω (x j)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_small _ _
  filter_upwards [h1, h2] with n a b
  exact ⟨hω, a, b⟩

theorem eventually_finsupp {α : Type*} (c : α →₀ ℝ) (P : ℕ → α → Prop)
    (h : ∀ a, ∀ᶠ n in atTop, P n a) : ∀ᶠ n in atTop, ∀ a, c a ≠ 0 → P n a := by
  have : ∀ᶠ n in atTop, ∀ a ∈ c.support, P n a :=
    (eventually_all_finset _).2 fun a _ => h a
  filter_upwards [this] with n hn a ha
  exact hn a (Finsupp.mem_support_iff.2 ha)

theorem eventually_abs_le (r : ℝ) : ∀ᶠ n : ℕ in atTop, |r| ≤ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge |r|
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans (by exact_mod_cast hn)

theorem eventually_Ug (ω : Ω) (y : Fin (k + 1) → G) : ∀ᶠ n in atTop, 𝒢.Ug n ω y := by
  refine (eventually_ge_atTop (𝒢.U ω (single y 1)).support.card).and ?_
  exact eventually_finsupp _ _ fun t => (eventually_abs_le _).and (eventually_small _ _)

theorem eventually_Ag {ω : Ω} (hω : ω ∈ 𝒢.good) (x : Fin (k + 2) → G) :
    ∀ᶠ n in atTop, 𝒢.Ag n ω x := by
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ y, 𝒢.θ ω (k + 2) (single x 1) y ≠ 0 →
      |𝒢.θ ω (k + 2) (single x 1) y| ≤ n ∧ 𝒢.Bg n ω y ∧ Small n (x 0) (𝒢.v ω (y 0)) :=
    eventually_finsupp _ _ fun y => (eventually_abs_le _).and
      ((𝒢.eventually_Bg hω y).and (eventually_small _ _))
  have h4 : ∀ᶠ n in atTop, ∀ i : Fin (k + 2), 𝒢.Ug n ω (x ∘ i.succAbove) :=
    eventually_all.2 fun i => 𝒢.eventually_Ug ω _
  filter_upwards [eventually_ge_atTop (𝒢.θ ω (k + 2) (single x 1)).support.card, h3, h4]
    with n a b c
  exact ⟨hω, a, b, c⟩

/-! ### Measurability of the good rows -/

theorem measurable_card_le {α : Type*} [Countable α] (c : Ω → α →₀ ℝ)
    (hc : ∀ a, Measurable fun ω => c ω a) (n : ℕ) :
    Measurable fun ω => (c ω).support.card ≤ n := by
  have e : (fun ω => (c ω).support.card ≤ n) =
      fun ω => ∀ s : Finset α, (∀ a ∈ s, c ω a ≠ 0) → s.card ≤ n := by
    funext ω
    refine propext ⟨fun h s hs => (card_le_card fun a ha =>
      Finsupp.mem_support_iff.2 (hs a ha)).trans h, fun h => h _ fun a ha =>
      Finsupp.mem_support_iff.1 ha⟩
  rw [e]
  refine Measurable.forall fun s => Measurable.imp ?_ measurable_const
  refine Measurable.forall fun a => Measurable.imp measurable_const ?_
  exact ((hc a) (measurableSet_singleton 0)).compl.mem

theorem measurable_abs_le {f : Ω → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable fun ω => |f ω| ≤ r :=
  (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const).mem

theorem measurable_of_v {β : Type*} [MeasurableSpace β] {m : ℕ} (x : Fin m → H)
    (f : (Fin m → G) → β) : Measurable fun ω => f fun i => 𝒢.v ω (x i) := by
  letI : MeasurableSpace G := ⊤
  have h : Measurable fun ω => fun i => 𝒢.v ω (x i) :=
    measurable_pi_iff.2 fun i => measurable_to_countable' fun g => 𝒢.v_meas (x i) g
  exact (measurable_of_countable f).comp h

theorem measurable_fiber_le (n : ℕ) (h : H) :
    Measurable fun ω => ω ∈ 𝒢.good ∧ (𝒢.fiber ω (𝒢.v ω h)).ncard ≤ n := by
  have e : (fun ω => ω ∈ 𝒢.good ∧ (𝒢.fiber ω (𝒢.v ω h)).ncard ≤ n) =
      fun ω => ω ∈ 𝒢.good ∧ ∃ g, 𝒢.v ω h = g ∧
        ∀ s : Finset H, (∀ u ∈ s, 𝒢.v ω u = g) → s.card ≤ n := by
    funext ω
    refine propext (and_congr_right fun hω => ?_)
    have key : ∀ g, (𝒢.fiber ω g).ncard ≤ n ↔
        ∀ s : Finset H, (∀ u ∈ s, 𝒢.v ω u = g) → s.card ≤ n := by
      intro g
      have hf : (𝒢.fiber ω g).Finite := 𝒢.fib ω hω g
      rw [Set.ncard_eq_toFinset_card _ hf]
      exact ⟨fun a s hs => (card_le_card fun u hu => hf.mem_toFinset.2 (hs u hu)).trans a,
        fun a => a _ fun u hu => hf.mem_toFinset.1 hu⟩
    exact ⟨fun a => ⟨_, rfl, (key _).1 a⟩, fun ⟨g, hg, a⟩ => (key _).2 (hg ▸ a)⟩
  rw [e]
  refine 𝒢.good_meas.mem.and (Measurable.exists fun g => (𝒢.v_meas h g).mem.and ?_)
  refine Measurable.forall fun s => Measurable.imp ?_ measurable_const
  exact Measurable.forall fun u => Measurable.imp measurable_const (𝒢.v_meas u g).mem

theorem measurable_Bg (n : ℕ) {m : ℕ} (x : Fin m → H) : Measurable fun ω => 𝒢.Bg n ω x := by
  have e : (fun ω => 𝒢.Bg n ω x) = fun ω => ω ∈ 𝒢.good ∧
      (∀ i, ω ∈ 𝒢.good ∧ (𝒢.fiber ω (𝒢.v ω (x i))).ncard ≤ n) ∧
      (fun g : Fin m → G => ∀ i j, Small n (g i) (g j)) fun i => 𝒢.v ω (x i) := by
    funext ω
    exact propext (and_congr_right fun hω => and_congr_left' ⟨fun a i => ⟨hω, a i⟩,
      fun a i => (a i).2⟩)
  rw [e]
  exact 𝒢.good_meas.mem.and ((Measurable.forall fun i => 𝒢.measurable_fiber_le n (x i)).and
    (𝒢.measurable_of_v x fun g : Fin m → G => ∀ i j, Small n (g i) (g j)))

theorem measurable_Ug (n : ℕ) (y : Fin (k + 1) → G) : Measurable fun ω => 𝒢.Ug n ω y := by
  refine (measurable_card_le _ (𝒢.U_meas y) n).and
    (Measurable.forall fun t => Measurable.imp ?_ ?_)
  · exact ((𝒢.U_meas y t) (measurableSet_singleton 0)).compl.mem
  · exact (measurable_abs_le (𝒢.U_meas y t) _).and measurable_const

theorem measurable_Ag (n : ℕ) (x : Fin (k + 2) → G) : Measurable fun ω => 𝒢.Ag n ω x := by
  refine 𝒢.good_meas.mem.and ((measurable_card_le _ (𝒢.θ_meas _ x) n).and
    ((Measurable.forall fun y => Measurable.imp ?_ ?_).and
      (Measurable.forall fun i => 𝒢.measurable_Ug n _)))
  · exact ((𝒢.θ_meas _ x y) (measurableSet_singleton 0)).compl.mem
  · refine (measurable_abs_le (𝒢.θ_meas _ x y) _).and ((𝒢.measurable_Bg n y).and ?_)
    exact 𝒢.measurable_of_v (fun _ : Fin 1 => y 0) fun g => Small n (x 0) (g 0)

end Geo

end RankOneMERigidity.Lib.Pull

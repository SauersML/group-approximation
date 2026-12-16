/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Partition
public import Mathlib.Tactic

/-!
# Almost all points of a sequence of finite sets

For finite sets `A n`, a property of the points of the disjoint union `Σ n, A n` holds *for almost all
points* if the share of the points of `A n` where it fails tends to `0`. This is a filter, `almost A`.

A sequence of maps `φ n : G → Sym(A n)` acts by `act φ g` on the disjoint union. If the sequence is
asymptotically multiplicative, the group elements that leave a labelling invariant at almost all
points form a subgroup (`invariant_of_mem_closure`).
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open Filter Topology
open scoped Finset

section Almost

variable {A : ℕ → Type} [∀ n, Fintype (A n)]

open scoped Classical in
/-- The share of the points of `A n` at which `P` fails. -/
noncomputable def badShare (P : (Σ n, A n) → Prop) (n : ℕ) : ℝ :=
  (#(Finset.univ.filter fun a : A n => ¬ P ⟨n, a⟩) : ℝ) / Fintype.card (A n)

theorem badShare_nonneg (P : (Σ n, A n) → Prop) (n : ℕ) : 0 ≤ badShare P n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem badShare_le {P : (Σ n, A n) → Prop} {n : ℕ} (s : Finset (A n))
    (h : ∀ a, ¬ P ⟨n, a⟩ → a ∈ s) : badShare P n ≤ (#s : ℝ) / Fintype.card (A n) := by
  classical
  rw [badShare]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_))
    (Nat.cast_nonneg _)
  exact h a (Finset.mem_filter.mp ha).2

theorem card_le_badShare {P : (Σ n, A n) → Prop} {n : ℕ} [Nonempty (A n)] (s : Finset (A n))
    (h : ∀ a ∈ s, ¬ P ⟨n, a⟩) : (#s : ℝ) ≤ badShare P n * Fintype.card (A n) := by
  classical
  have h1 : (Fintype.card (A n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [badShare, div_mul_cancel₀ _ h1]
  exact Nat.cast_le.mpr (Finset.card_le_card fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, h a ha⟩)

theorem le_badShare {P : (Σ n, A n) → Prop} {n : ℕ} (s : Finset (A n))
    (h : ∀ a ∈ s, ¬ P ⟨n, a⟩) : (#s : ℝ) / Fintype.card (A n) ≤ badShare P n := by
  classical
  rw [badShare]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_))
    (Nat.cast_nonneg _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h a ha⟩

theorem badShare_mono {P Q : (Σ n, A n) → Prop} (h : ∀ x, P x → Q x) (n : ℕ) :
    badShare Q n ≤ badShare P n := by
  classical
  rw [badShare, badShare]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_))
    (Nat.cast_nonneg _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun hp => (Finset.mem_filter.mp ha).2 (h _ hp)⟩

theorem badShare_and_le (P Q : (Σ n, A n) → Prop) (n : ℕ) :
    badShare (fun x => P x ∧ Q x) n ≤ badShare P n + badShare Q n := by
  classical
  refine (badShare_le ((Finset.univ.filter fun a : A n => ¬ P ⟨n, a⟩) ∪
    (Finset.univ.filter fun a : A n => ¬ Q ⟨n, a⟩)) fun a ha => ?_).trans ?_
  · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hp : P ⟨n, a⟩
    · exact Or.inr ⟨Finset.mem_univ a, fun hq => ha ⟨hp, hq⟩⟩
    · exact Or.inl ⟨Finset.mem_univ a, hp⟩
  · rw [badShare, badShare, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (Finset.card_union_le _ _)

theorem badShare_true (n : ℕ) : badShare (fun _ : Σ n, A n => True) n = 0 := by
  refine le_antisymm ((badShare_le (P := fun _ : Σ n, A n => True) (n := n) ∅
    fun a ha => absurd trivial ha).trans_eq ?_)
    (badShare_nonneg _ _)
  rw [Finset.card_empty, Nat.cast_zero, zero_div]

variable (A) in
/-- The filter of the sets that contain almost all points. -/
def almost : Filter (Σ n, A n) where
  sets := {S | Tendsto (badShare fun x => x ∈ S) atTop (𝓝 0)}
  univ_sets := by
    show Tendsto (badShare fun x => x ∈ (Set.univ : Set (Σ n, A n))) atTop (𝓝 0)
    refine tendsto_const_nhds.congr fun n => ?_
    exact le_antisymm (badShare_nonneg _ _)
      ((badShare_mono (fun x _ => Set.mem_univ x) n).trans_eq (badShare_true n))
  sets_of_superset := by
    intro S T hS hST
    have hS' : Tendsto (badShare fun x => x ∈ S) atTop (𝓝 0) := hS
    show Tendsto (badShare fun x => x ∈ T) atTop (𝓝 0)
    exact squeeze_zero (badShare_nonneg _) (badShare_mono fun x hx => hST hx) hS'
  inter_sets := by
    intro S T hS hT
    have hS' : Tendsto (badShare fun x => x ∈ S) atTop (𝓝 0) := hS
    have hT' : Tendsto (badShare fun x => x ∈ T) atTop (𝓝 0) := hT
    show Tendsto (badShare fun x => x ∈ S ∩ T) atTop (𝓝 0)
    have h := hS'.add hT'
    rw [add_zero] at h
    refine squeeze_zero (badShare_nonneg _) (fun n => ?_) h
    exact (badShare_mono (fun x hx => Set.mem_inter hx.1 hx.2) n).trans (badShare_and_le _ _ n)

theorem almost_iff {P : (Σ n, A n) → Prop} :
    (∀ᶠ x in almost A, P x) ↔ Tendsto (badShare P) atTop (𝓝 0) := Iff.rfl

theorem almost_of_le {P : (Σ n, A n) → Prop} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n, badShare P n ≤ u n) : ∀ᶠ x in almost A, P x :=
  almost_iff.mpr (squeeze_zero (badShare_nonneg _) h hu)

/-- A property that holds at all points of `A n` for large `n` holds at almost all points. -/
theorem almost_of_eventually {P : (Σ n, A n) → Prop} (h : ∀ᶠ n in atTop, ∀ a : A n, P ⟨n, a⟩) :
    ∀ᶠ x in almost A, P x := by
  refine almost_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with n hn
  refine le_antisymm (badShare_nonneg _ _) ((badShare_le (P := P) (n := n) ∅ fun a ha =>
    absurd (hn a) ha).trans_eq ?_)
  rw [Finset.card_empty, Nat.cast_zero, zero_div]

theorem not_almost_false [∀ n, Nonempty (A n)] : ¬ ∀ᶠ _x in almost A, False := by
  classical
  intro h
  have h1 := almost_iff.mp h
  have h2 : ∀ n, badShare (fun _ : Σ n, A n => False) n = 1 := by
    intro n
    have h3 : (0 : ℝ) < Fintype.card (A n) := Nat.cast_pos.mpr Fintype.card_pos
    refine le_antisymm ?_ ?_
    · refine (badShare_le (P := fun _ : Σ n, A n => False) (n := n) Finset.univ
        fun a _ => Finset.mem_univ a).trans_eq ?_
      rw [Finset.card_univ, div_self h3.ne']
    · have h4 := card_le_badShare (P := fun _ : Σ n, A n => False) (Finset.univ : Finset (A n))
        fun a _ => not_false
      rw [Finset.card_univ] at h4
      nlinarith
  exact zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h2 n).symm))

omit [∀ n, Fintype (A n)] in
theorem mk_injective (n : ℕ) : Function.Injective (Sigma.mk n : A n → Σ n, A n) :=
  sigma_mk_injective

/-- Apply a map in every `A n`. -/
def move (f : ∀ n, A n → A n) (x : Σ n, A n) : Σ n, A n := ⟨x.1, f x.1 x.2⟩

omit [∀ n, Fintype (A n)] in
theorem move_injective {f : ∀ n, A n → A n} (hf : ∀ n, Function.Injective (f n)) :
    Function.Injective (move f) := by
  rintro ⟨n, a⟩ ⟨k, b⟩ h
  have h1 : n = k := congrArg Sigma.fst h
  subst h1
  exact congrArg (Sigma.mk n) (hf n (mk_injective n h))

/-- Permutations preserve the notion of almost all points. -/
theorem tendsto_move (τ : ∀ n, Equiv.Perm (A n)) :
    Tendsto (move fun n => τ n) (almost A) (almost A) := by
  classical
  intro S hS
  have hS' : Tendsto (badShare fun x => x ∈ S) atTop (𝓝 0) := hS
  show Tendsto (badShare fun x => move (fun n => τ n) x ∈ S) atTop (𝓝 0)
  refine squeeze_zero (badShare_nonneg _) (fun n => ?_) hS'
  rw [badShare, badShare]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  refine Finset.card_le_card_of_injOn (fun a => τ n a) ?_ (τ n).injective.injOn
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩

/-- **Recurrence.** A property that is almost never lost under a permutation is almost never
gained. -/
theorem almost_iff_of_imp (τ : ∀ n, Equiv.Perm (A n)) {P : (Σ n, A n) → Prop}
    (h : ∀ᶠ x in almost A, P x → P (move (fun n => τ n) x)) :
    ∀ᶠ x in almost A, (P (move (fun n => τ n) x) ↔ P x) := by
  classical
  have h1 : ∀ᶠ x in almost A, P (move (fun n => τ n) x) → P x := by
    refine almost_of_le (almost_iff.mp h) fun n => ?_
    obtain ⟨U, hU⟩ : ∃ U : Finset (A n), ∀ a, a ∈ U ↔ P ⟨n, a⟩ :=
      ⟨Finset.univ.filter fun a => P ⟨n, a⟩, fun a => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩⟩
    refine (badShare_le (Finset.univ.filter fun a => a ∉ U ∧ τ n a ∈ U) fun a ha => ?_).trans ?_
    · rw [Classical.not_imp] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun h => ha.2 ((hU a).mp h),
        (hU _).mpr ha.1⟩
    · rw [card_enter_eq (τ n) U]
      refine le_badShare _ fun a ha h2 => ?_
      rw [Finset.mem_filter] at ha
      exact ha.2 ((hU _).mpr (h2 ((hU a).mp ha.1)))
  filter_upwards [h, h1] with x h2 h3
  exact ⟨h3, h2⟩

/-- Averages of a bounded function that is small at almost all points tend to `0`. -/
theorem tendsto_average [∀ n, Nonempty (A n)] {f : (Σ n, A n) → ℝ} {C : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hC : ∀ x, f x ≤ C) (hf : ∀ κ : ℝ, 0 < κ → ∀ᶠ x in almost A, f x ≤ κ) :
    Tendsto (fun n => (∑ a : A n, f ⟨n, a⟩) / Fintype.card (A n)) atTop (𝓝 0) := by
  classical
  have hC0 : 0 ≤ C := by
    obtain ⟨a⟩ : Nonempty (A 0) := inferInstance
    exact (h0 ⟨0, a⟩).trans (hC _)
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (A n) := fun n => Nat.cast_pos.mpr Fintype.card_pos
  have key : ∀ κ : ℝ, 0 < κ → ∀ n, (∑ a : A n, f ⟨n, a⟩) / Fintype.card (A n) ≤
      κ + C * badShare (fun x => f x ≤ κ) n := by
    intro κ hκ n
    rw [div_le_iff₀ (hcard n)]
    have h1 : ∀ a : A n, f ⟨n, a⟩ ≤ κ + C * (if ¬ f ⟨n, a⟩ ≤ κ then 1 else 0) := by
      intro a
      by_cases ha : f ⟨n, a⟩ ≤ κ
      · rw [if_neg (not_not.mpr ha), mul_zero, add_zero]
        exact ha
      · rw [if_pos ha, mul_one]
        linarith [hC ⟨n, a⟩]
    have h2 := card_le_badShare (P := fun x => f x ≤ κ)
      (Finset.univ.filter fun a : A n => ¬ f ⟨n, a⟩ ≤ κ) fun a ha => (Finset.mem_filter.mp ha).2
    calc ∑ a : A n, f ⟨n, a⟩ ≤ ∑ a : A n, (κ + C * (if ¬ f ⟨n, a⟩ ≤ κ then 1 else 0)) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = Fintype.card (A n) * κ +
          C * (#(Finset.univ.filter fun a : A n => ¬ f ⟨n, a⟩ ≤ κ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_boole]
      _ ≤ (κ + C * badShare (fun x => f x ≤ κ) n) * Fintype.card (A n) := by
          have h3 := mul_le_mul_of_nonneg_left h2 hC0
          linarith
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hlim : Tendsto (fun n => ε / 2 + C * badShare (fun x => f x ≤ ε / 2) n) atTop
      (𝓝 (ε / 2 + C * 0)) :=
    tendsto_const_nhds.add ((almost_iff.mp (hf (ε / 2) (by linarith))).const_mul C)
  rw [mul_zero, add_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by linarith : ε / 2 < ε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun a _ => h0 _) (Nat.cast_nonneg _))]
  exact (key (ε / 2) (by linarith) n).trans_lt (hN n hn)

end Almost

/-! ### Asymptotic actions -/

section Action

variable {A : ℕ → Type} [∀ n, Fintype (A n)] {G : Type} [Group G]

/-- The action of a group element on the disjoint union of the sets `A n`. -/
def act (φ : ∀ n, G → Equiv.Perm (A n)) (g : G) : (Σ n, A n) → Σ n, A n := move fun n => φ n g

/-- The maps `φ n` become multiplicative: every relation holds at almost all points. -/
def AlmostAction (φ : ∀ n, G → Equiv.Perm (A n)) : Prop :=
  ∀ g h : G, ∀ᶠ x in almost A, act φ g (act φ h x) = act φ (g * h) x

/-- The labelling `L` does not change under `g`, at almost all points. -/
def Invariant (φ : ∀ n, G → Equiv.Perm (A n)) {Λ : Type} (L : (Σ n, A n) → Λ) (g : G) : Prop :=
  ∀ᶠ x in almost A, L (act φ g x) = L x

variable {φ : ∀ n, G → Equiv.Perm (A n)} (hφ : AlmostAction φ)

theorem tendsto_act (φ : ∀ n, G → Equiv.Perm (A n)) (g : G) :
    Tendsto (act φ g) (almost A) (almost A) := tendsto_move fun n => φ n g

omit [∀ n, Fintype (A n)] in
theorem act_injective (φ : ∀ n, G → Equiv.Perm (A n)) (g : G) : Function.Injective (act φ g) :=
  move_injective fun n => (φ n g).injective

include hφ in
theorem act_one : ∀ᶠ x in almost A, act φ 1 x = x := by
  filter_upwards [hφ 1 1] with x hx
  rw [mul_one] at hx
  exact act_injective φ 1 hx

include hφ in
theorem invariant_one {Λ : Type} (L : (Σ n, A n) → Λ) : Invariant φ L 1 := by
  show ∀ᶠ x in almost A, L (act φ 1 x) = L x
  filter_upwards [act_one hφ] with x hx
  rw [hx]

include hφ in
theorem Invariant.mul {Λ : Type} {L : (Σ n, A n) → Λ} {g h : G} (hg : Invariant φ L g)
    (hh : Invariant φ L h) : Invariant φ L (g * h) := by
  show ∀ᶠ x in almost A, L (act φ (g * h) x) = L x
  filter_upwards [hφ g h, hh, (tendsto_act φ h).eventually hg] with x h1 h2 h3
  rw [← h1, h3, h2]

include hφ in
theorem Invariant.inv {Λ : Type} {L : (Σ n, A n) → Λ} {g : G} (hg : Invariant φ L g) :
    Invariant φ L g⁻¹ := by
  show ∀ᶠ x in almost A, L (act φ g⁻¹ x) = L x
  filter_upwards [hφ g g⁻¹, act_one hφ, (tendsto_act φ g⁻¹).eventually hg] with x h1 h2 h3
  rw [mul_inv_cancel, h2] at h1
  rw [h1] at h3
  exact h3.symm

include hφ in
theorem invariant_of_mem_closure {Λ : Type} {L : (Σ n, A n) → Λ} {s : Set G}
    (hs : ∀ g ∈ s, Invariant φ L g) {g : G} (hg : g ∈ Subgroup.closure s) : Invariant φ L g :=
  Subgroup.closure_induction (p := fun g _ => Invariant φ L g) hs (invariant_one hφ L)
    (fun _ _ _ _ h1 h2 => h1.mul hφ h2) (fun _ _ h => h.inv hφ) hg

include hφ in
/-- If `L` is invariant under `t g t⁻¹`, then `L ∘ t` is invariant under `g`. -/
theorem Invariant.comp {Λ : Type} {L : (Σ n, A n) → Λ} {t g : G}
    (h : Invariant φ L (t * g * t⁻¹)) : Invariant φ (fun x => L (act φ t x)) g := by
  show ∀ᶠ x in almost A, L (act φ t (act φ g x)) = L (act φ t x)
  have e : t * g * t⁻¹ * t = t * g := by group
  filter_upwards [hφ t g, hφ (t * g * t⁻¹) t, (tendsto_act φ t).eventually h] with x h1 h2 h3
  rw [h1, ← e, ← h2, h3]

end Action

end GkpCommuting

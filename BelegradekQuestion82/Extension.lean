/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.WeakLimit
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.Group

/-!
# Bounded cocycles extend over trees, without any change of the norm

Let a group `K` act on a tree, and let `A` be the stabilizer of a vertex `v`, such that the
stabilizers of the edges at `v` are cyclic (amenable would be enough). Then every bounded
alternating homogeneous 2-cocycle of `A` with values in a Hilbert space with an isometric action of
`K` is the restriction of a bounded alternating homogeneous 2-cocycle of `K`, with the same bound
(`TreeData.extend`).

The tree enters only through the following data (`TreeData`): for an element `g` of `K` the first
step `E g` on the way from `v` to `g v`, which is `g` itself if `g ∈ A`, and an edge at `v`
otherwise. The property `tree` says: if the ways from `v` to `g v` and to `h v ≠ v` begin with
different steps, then the way from `h v` to `g v` begins like the way from `h v` to `v`. For every
edge `e` at `v` a sequence `slot e` in `A` is given, on which the edge stabilizer acts by shifts; the
averages along it replace an invariant mean on the edge stabilizer.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter Topology

/-- A bounded alternating homogeneous 2-cocycle of the group `A` with values in the unitary
representation `ρ`, with bound `B`. -/
structure IsCoc {𝕜 V A : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Group A]
    (ρ : A →* (V ≃ₗᵢ[𝕜] V)) (B : ℝ) (c : A → A → A → V) : Prop where
  /-- Equivariance. -/
  equiv : ∀ k x y z, c (k * x) (k * y) (k * z) = ρ k (c x y z)
  /-- Antisymmetry in the first two variables. -/
  swap01 : ∀ x y z, c y x z = -c x y z
  /-- Antisymmetry in the last two variables. -/
  swap12 : ∀ x y z, c x z y = -c x y z
  /-- The cocycle identity. -/
  cocycle : ∀ w x y z, c x y z - c w y z + c w x z - c w x y = 0
  /-- Boundedness. -/
  bound : ∀ x y z, ‖c x y z‖ ≤ B

/-- The first steps of an action on a tree, seen from a vertex `v` with stabilizer `A`. -/
structure TreeData {A K : Type*} [Group A] [Group K] (ι : A →* K) (𝓔 : Type*) [MulAction A 𝓔] where
  /-- The first step on the way from `v` to `g v`: an element of `A` or an edge at `v`. -/
  E : K → A ⊕ 𝓔
  /-- The sequence in `A` attached to an edge at `v`. -/
  slot : 𝓔 → ℤ → A
  /-- For elements of `A` the first step is the element itself. -/
  E_base : ∀ a, E (ι a) = Sum.inl a
  /-- Only elements of `A` have an element of `A` as their first step. -/
  base_of_E : ∀ k a, E k = Sum.inl a → k = ι a
  /-- Equivariance under `A`. -/
  E_smul : ∀ a g, E (ι a * g) = a • E g
  /-- The tree property. -/
  tree : ∀ h g, h ∉ ι.range → E g = E h ∨ E (h⁻¹ * g) = E h⁻¹
  /-- The sequences are equivariant up to a shift. -/
  slot_smul : ∀ a e, ∃ m : ℤ, ∀ i, slot (a • e) i = a * slot e (i + m)

namespace TreeData

section Combinatorics

variable {A K 𝓔 : Type*} [Group A] [Group K] {ι : A →* K} [MulAction A 𝓔] (T : TreeData ι 𝓔)

/-- The sequence in `A` attached to `g`: constant if `g ∈ A`, the sequence of the first edge
otherwise. -/
def s (g : K) : ℤ → A :=
  Sum.elim (fun a _ => a) T.slot (T.E g)

theorem s_base (a : A) : T.s (ι a) = fun _ => a := by
  rw [s, T.E_base, Sum.elim_inl]

theorem s_congr {g h : K} (e : T.E g = T.E h) : T.s g = T.s h := by
  rw [s, s, e]

theorem s_smul (a : A) (g : K) : ∃ m : ℤ, ∀ i, T.s (ι a * g) i = a * T.s g (i + m) := by
  rw [s, s, T.E_smul]
  cases T.E g with
  | inl b => exact ⟨0, fun i => rfl⟩
  | inr e => exact T.slot_smul a e

theorem E_mul_base {h : K} (hh : h ∉ ι.range) (a : A) : T.E (h * ι a) = T.E h := by
  have hh' : h⁻¹ ∉ ι.range := fun hc => hh (inv_mem_iff.1 hc)
  rcases T.tree h⁻¹ (ι a) hh' with e | e
  · rw [T.E_base] at e
    exact absurd ⟨a, (T.base_of_E _ _ e.symm).symm⟩ hh'
  · rwa [inv_inv] at e

/-- Seen from the vertex `h v`, two of the three elements have the same first step. -/
def Deg (h g₀ g₁ g₂ : K) : Prop :=
  T.s (h⁻¹ * g₀) = T.s (h⁻¹ * g₁) ∨ T.s (h⁻¹ * g₀) = T.s (h⁻¹ * g₂) ∨
    T.s (h⁻¹ * g₁) = T.s (h⁻¹ * g₂)

/-- Three elements have three different first steps from at most one vertex. -/
theorem deg_or_deg {h h' : K} (hh : h⁻¹ * h' ∉ ι.range) (g₀ g₁ g₂ : K) :
    T.Deg h g₀ g₁ g₂ ∨ T.Deg h' g₀ g₁ g₂ := by
  have key : ∀ g, T.s (h⁻¹ * g) = T.s (h⁻¹ * h') ∨ T.s (h'⁻¹ * g) = T.s (h'⁻¹ * h) := by
    intro g
    have e₁ : (h⁻¹ * h')⁻¹ * (h⁻¹ * g) = h'⁻¹ * g := by group
    have e₂ : (h⁻¹ * h')⁻¹ = h'⁻¹ * h := by group
    rcases T.tree (h⁻¹ * h') (h⁻¹ * g) hh with e | e
    · exact Or.inl (T.s_congr e)
    · rw [e₁, e₂] at e
      exact Or.inr (T.s_congr e)
  rcases key g₀ with a | a
  · rcases key g₁ with b | b
    · exact Or.inl (Or.inl (a.trans b.symm))
    · rcases key g₂ with c | c
      · exact Or.inl (Or.inr (Or.inl (a.trans c.symm)))
      · exact Or.inr (Or.inr (Or.inr (b.trans c.symm)))
  · rcases key g₁ with b | b
    · rcases key g₂ with c | c
      · exact Or.inl (Or.inr (Or.inr (b.trans c.symm)))
      · exact Or.inr (Or.inr (Or.inl (a.trans c.symm)))
    · exact Or.inr (Or.inl (a.trans b.symm))

theorem deg_mul_iff (k h g₀ g₁ g₂ : K) :
    T.Deg (k * h) (k * g₀) (k * g₁) (k * g₂) ↔ T.Deg h g₀ g₁ g₂ := by
  have e : ∀ g, (k * h)⁻¹ * (k * g) = h⁻¹ * g := fun g => by group
  rw [Deg, Deg, e, e, e]

theorem deg_of_ne_mk {h g₀ g₁ g₂ : K} (hh : ¬ T.Deg h g₀ g₁ g₂) {w : K ⧸ ι.range}
    (hw : w ≠ QuotientGroup.mk h) : T.Deg w.out g₀ g₁ g₂ := by
  have hr : h⁻¹ * w.out ∉ ι.range := by
    intro hc
    apply hw
    have h1 : (QuotientGroup.mk h : K ⧸ ι.range) = QuotientGroup.mk w.out :=
      QuotientGroup.eq.2 hc
    rw [h1, QuotientGroup.out_eq']
  exact (T.deg_or_deg hr g₀ g₁ g₂).resolve_left hh

end Combinatorics

/-! ## Averages of a cocycle over three sequences -/

section Triple

variable {𝕜 V A : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Group A]

/-- The average of `c` over three sequences. -/
noncomputable def avg3 (𝕜 : Type*) {V A : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (N : ℕ) (c : A → A → A → V) (s₀ s₁ s₂ : ℤ → A) : V :=
  avg 𝕜 N fun i => avg 𝕜 N fun j => avg 𝕜 N fun k => c (s₀ i) (s₁ j) (s₂ k)

theorem eq_zero_of_eq_neg (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {x : V} (h : x = -x) : x = 0 := by
  have h2 : (2 : 𝕜) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable {ρ : A →* (V ≃ₗᵢ[𝕜] V)} {B : ℝ} {c : A → A → A → V}

theorem norm_avg3_le (hc : IsCoc ρ B c) (N : ℕ) (s₀ s₁ s₂ : ℤ → A) :
    ‖avg3 𝕜 N c s₀ s₁ s₂‖ ≤ B :=
  norm_avg_le (fun _ => norm_avg_le (fun _ => norm_avg_le (fun _ => hc.bound _ _ _) N) N) N

omit [Group A] in
theorem avg3_const (N : ℕ) (x y z : A) :
    avg3 𝕜 N c (fun _ => x) (fun _ => y) (fun _ => z) = c x y z := by
  simp only [avg3, avg_const]

theorem avg3_smul (hc : IsCoc ρ B c) (N : ℕ) (a : A) (s₀ s₁ s₂ : ℤ → A) :
    avg3 𝕜 N c (fun i => a * s₀ i) (fun i => a * s₁ i) (fun i => a * s₂ i) =
      ρ a (avg3 𝕜 N c s₀ s₁ s₂) := by
  simp only [avg3, hc.equiv, avg_map]

theorem avg3_swap01 (hc : IsCoc ρ B c) (N : ℕ) (s₀ s₁ s₂ : ℤ → A) :
    avg3 𝕜 N c s₁ s₀ s₂ = -avg3 𝕜 N c s₀ s₁ s₂ := by
  rw [avg3, avg_comm]
  simp only [avg3, ← avg_neg]
  refine congrArg (avg 𝕜 N) (funext fun i => congrArg (avg 𝕜 N) (funext fun j =>
    congrArg (avg 𝕜 N) (funext fun k => ?_)))
  exact hc.swap01 _ _ _

theorem avg3_swap12 (hc : IsCoc ρ B c) (N : ℕ) (s₀ s₁ s₂ : ℤ → A) :
    avg3 𝕜 N c s₀ s₂ s₁ = -avg3 𝕜 N c s₀ s₁ s₂ := by
  simp only [avg3, ← avg_neg]
  refine congrArg (avg 𝕜 N) (funext fun i => ?_)
  rw [avg_comm]
  refine congrArg (avg 𝕜 N) (funext fun j => congrArg (avg 𝕜 N) (funext fun k => ?_))
  exact hc.swap12 _ _ _

theorem avg3_eq_zero (hc : IsCoc ρ B c) (N : ℕ) {s₀ s₁ s₂ : ℤ → A}
    (h : s₀ = s₁ ∨ s₀ = s₂ ∨ s₁ = s₂) : avg3 𝕜 N c s₀ s₁ s₂ = 0 := by
  rcases h with h | h | h
  · rw [h]
    exact eq_zero_of_eq_neg 𝕜 (avg3_swap01 hc N s₁ s₁ s₂)
  · rw [h, avg3_swap01 hc N s₁ s₂ s₂, eq_zero_of_eq_neg 𝕜 (avg3_swap12 hc N s₁ s₂ s₂), neg_zero]
  · rw [h]
    exact eq_zero_of_eq_neg 𝕜 (avg3_swap12 hc N s₀ s₂ s₂)

theorem avg3_cocycle (hc : IsCoc ρ B c) (N : ℕ) (s₀ s₁ s₂ s₃ : ℤ → A) :
    avg3 𝕜 N c s₁ s₂ s₃ - avg3 𝕜 N c s₀ s₂ s₃ + avg3 𝕜 N c s₀ s₁ s₃ - avg3 𝕜 N c s₀ s₁ s₂ = 0 := by
  have h : (avg 𝕜 N fun i => avg 𝕜 N fun j => avg 𝕜 N fun k => avg 𝕜 N fun l =>
      c (s₁ j) (s₂ k) (s₃ l) - c (s₀ i) (s₂ k) (s₃ l) + c (s₀ i) (s₁ j) (s₃ l) -
        c (s₀ i) (s₁ j) (s₂ k)) = 0 := by
    simp only [hc.cocycle, avg_const]
  simpa only [avg3, avg_add, avg_sub, avg_const] using h

theorem avg3_shift (hc : IsCoc ρ B c) (m₀ m₁ m₂ : ℤ) : ∃ C : ℝ, ∀ (s₀ s₁ s₂ : ℤ → A) (N : ℕ),
    ‖avg3 𝕜 N c (fun i => s₀ (i + m₀)) (fun i => s₁ (i + m₁)) (fun i => s₂ (i + m₂)) -
      avg3 𝕜 N c s₀ s₁ s₂‖ ≤ C / ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨C₀, h₀⟩ := avg_shift 𝕜 V B m₀
  obtain ⟨C₁, h₁⟩ := avg_shift 𝕜 V B m₁
  obtain ⟨C₂, h₂⟩ := avg_shift 𝕜 V B m₂
  refine ⟨C₀ + (C₁ + C₂), fun s₀ s₁ s₂ N => ?_⟩
  have e₀ : ‖avg3 𝕜 N c (fun i => s₀ (i + m₀)) (fun i => s₁ (i + m₁)) (fun i => s₂ (i + m₂)) -
      avg3 𝕜 N c s₀ (fun i => s₁ (i + m₁)) (fun i => s₂ (i + m₂))‖ ≤ C₀ / ((N + 1 : ℕ) : ℝ) :=
    h₀ (fun i => avg 𝕜 N fun j => avg 𝕜 N fun k => c (s₀ i) (s₁ (j + m₁)) (s₂ (k + m₂)))
      (fun _ => norm_avg_le (fun _ => norm_avg_le (fun _ => hc.bound _ _ _) N) N) N
  have e₁ : ‖avg3 𝕜 N c s₀ (fun i => s₁ (i + m₁)) (fun i => s₂ (i + m₂)) -
      avg3 𝕜 N c s₀ s₁ (fun i => s₂ (i + m₂))‖ ≤ C₁ / ((N + 1 : ℕ) : ℝ) := by
    rw [avg3, avg3, ← avg_sub]
    exact norm_avg_le (fun i => h₁ (fun j => avg 𝕜 N fun k => c (s₀ i) (s₁ j) (s₂ (k + m₂)))
      (fun _ => norm_avg_le (fun _ => hc.bound _ _ _) N) N) N
  have e₂ : ‖avg3 𝕜 N c s₀ s₁ (fun i => s₂ (i + m₂)) - avg3 𝕜 N c s₀ s₁ s₂‖ ≤
      C₂ / ((N + 1 : ℕ) : ℝ) := by
    rw [avg3, avg3, ← avg_sub]
    refine norm_avg_le (fun i => ?_) N
    rw [← avg_sub]
    exact norm_avg_le (fun j => h₂ (fun k => c (s₀ i) (s₁ j) (s₂ k))
      (fun _ => hc.bound _ _ _) N) N
  rw [add_div, add_div]
  refine le_trans ?_ (add_le_add e₀ (add_le_add e₁ e₂))
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)))
  congr 1
  abel

end Triple

/-! ## The extension -/

section Extend

variable {𝕜 V A K 𝓔 : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Group A] [Group K] {ι : A →* K} [MulAction A 𝓔] (T : TreeData ι 𝓔)
  (ρ : K →* (V ≃ₗᵢ[𝕜] V)) {B : ℝ} {c : A → A → A → V}

/-- The contribution of the vertex `h v`. -/
noncomputable def term (c : A → A → A → V) (N : ℕ) (h g₀ g₁ g₂ : K) : V :=
  ρ h (avg3 𝕜 N c (T.s (h⁻¹ * g₀)) (T.s (h⁻¹ * g₁)) (T.s (h⁻¹ * g₂)))

theorem rho_mul (x y : K) (v : V) : ρ (x * y) v = ρ x (ρ y v) := by
  rw [map_mul]
  rfl

theorem norm_term_le (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (h g₀ g₁ g₂ : K) :
    ‖T.term ρ c N h g₀ g₁ g₂‖ ≤ B := by
  rw [term, LinearIsometryEquiv.norm_map]
  exact norm_avg3_le hc N _ _ _

theorem term_eq_zero (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) {h g₀ g₁ g₂ : K}
    (hd : T.Deg h g₀ g₁ g₂) : T.term ρ c N h g₀ g₁ g₂ = 0 := by
  rw [term, avg3_eq_zero hc N hd, map_zero]

theorem term_mul (N : ℕ) (k h g₀ g₁ g₂ : K) :
    T.term ρ c N (k * h) (k * g₀) (k * g₁) (k * g₂) = ρ k (T.term ρ c N h g₀ g₁ g₂) := by
  have e : ∀ g, (k * h)⁻¹ * (k * g) = h⁻¹ * g := fun g => by group
  rw [term, term, e, e, e, rho_mul]

/-- Another representative of the vertex changes its contribution by `O(1 / N)`. -/
theorem term_mul_base (hc : IsCoc (ρ.comp ι) B c) (h : K) (a : A) (g₀ g₁ g₂ : K) :
    ∃ C : ℝ, ∀ N : ℕ, ‖T.term ρ c N (h * ι a) g₀ g₁ g₂ - T.term ρ c N h g₀ g₁ g₂‖ ≤
      C / ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨m₀, h₀⟩ := T.s_smul a⁻¹ (h⁻¹ * g₀)
  obtain ⟨m₁, h₁⟩ := T.s_smul a⁻¹ (h⁻¹ * g₁)
  obtain ⟨m₂, h₂⟩ := T.s_smul a⁻¹ (h⁻¹ * g₂)
  obtain ⟨C, hC⟩ := avg3_shift hc m₀ m₁ m₂
  refine ⟨C, fun N => ?_⟩
  have e : ∀ g, (h * ι a)⁻¹ * g = ι a⁻¹ * (h⁻¹ * g) := fun g => by
    rw [map_inv, mul_inv_rev, mul_assoc]
  have key : T.term ρ c N (h * ι a) g₀ g₁ g₂ = ρ h (avg3 𝕜 N c
      (fun i => T.s (h⁻¹ * g₀) (i + m₀)) (fun i => T.s (h⁻¹ * g₁) (i + m₁))
      (fun i => T.s (h⁻¹ * g₂) (i + m₂))) := by
    rw [term, e, e, e, funext h₀, funext h₁, funext h₂, avg3_smul hc, MonoidHom.comp_apply,
      ← rho_mul ρ, mul_assoc, ← map_mul ι, mul_inv_cancel, map_one, mul_one]
  rw [key, term, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hC _ _ _ N

/-- The approximate extension: the sum of the contributions of all vertices in the orbit of `v`. At
most one of them is not zero. -/
noncomputable def approx (c : A → A → A → V) (N : ℕ) (g₀ g₁ g₂ : K) : V :=
  ∑ᶠ w : K ⧸ ι.range, T.term ρ c N w.out g₀ g₁ g₂

theorem approx_eq_of_not_deg (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) {h g₀ g₁ g₂ : K}
    (hh : ¬ T.Deg h g₀ g₁ g₂) :
    T.approx ρ c N g₀ g₁ g₂ =
      T.term ρ c N (QuotientGroup.mk h : K ⧸ ι.range).out g₀ g₁ g₂ := by
  rw [approx]
  exact finsum_eq_single _ _ fun w hw => T.term_eq_zero ρ hc N (T.deg_of_ne_mk hh hw)

theorem approx_eq_zero (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) {g₀ g₁ g₂ : K}
    (hd : ∀ h, T.Deg h g₀ g₁ g₂) : T.approx ρ c N g₀ g₁ g₂ = 0 := by
  rw [approx]
  exact finsum_eq_zero_of_forall_eq_zero fun w => T.term_eq_zero ρ hc N (hd _)

theorem norm_approx_le (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (g₀ g₁ g₂ : K) :
    ‖T.approx ρ c N g₀ g₁ g₂‖ ≤ B := by
  by_cases hd : ∀ h, T.Deg h g₀ g₁ g₂
  · rw [T.approx_eq_zero ρ hc N hd, norm_zero]
    exact (norm_nonneg _).trans (hc.bound 1 1 1)
  · obtain ⟨h, hh⟩ := not_forall.1 hd
    rw [T.approx_eq_of_not_deg ρ hc N hh]
    exact T.norm_term_le ρ hc N _ _ _ _

theorem term_support_finite (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (g₀ g₁ g₂ : K) :
    (fun w : K ⧸ ι.range => T.term ρ c N w.out g₀ g₁ g₂).HasFiniteSupport := by
  change (Function.support _).Finite
  refine Set.Subsingleton.finite fun w hw w' hw' => ?_
  by_contra hne
  have h1 : ¬ T.Deg w.out g₀ g₁ g₂ := fun hd =>
    Function.mem_support.1 hw (T.term_eq_zero ρ hc N hd)
  refine Function.mem_support.1 hw' (T.term_eq_zero ρ hc N (T.deg_of_ne_mk h1 ?_))
  rw [QuotientGroup.out_eq']
  exact Ne.symm hne

theorem approx_swap01 (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (g₀ g₁ g₂ : K) :
    T.approx ρ c N g₁ g₀ g₂ = -T.approx ρ c N g₀ g₁ g₂ := by
  rw [approx, approx, ← finsum_neg_distrib]
  refine finsum_congr fun w => ?_
  rw [term, term, avg3_swap01 hc N (T.s (w.out⁻¹ * g₀)) (T.s (w.out⁻¹ * g₁)), map_neg]

theorem approx_swap12 (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (g₀ g₁ g₂ : K) :
    T.approx ρ c N g₀ g₂ g₁ = -T.approx ρ c N g₀ g₁ g₂ := by
  rw [approx, approx, ← finsum_neg_distrib]
  refine finsum_congr fun w => ?_
  rw [term, term, avg3_swap12 hc N _ (T.s (w.out⁻¹ * g₁)) (T.s (w.out⁻¹ * g₂)), map_neg]

theorem approx_cocycle (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (g₀ g₁ g₂ g₃ : K) :
    T.approx ρ c N g₁ g₂ g₃ - T.approx ρ c N g₀ g₂ g₃ + T.approx ρ c N g₀ g₁ g₃ -
      T.approx ρ c N g₀ g₁ g₂ = 0 := by
  have f := fun x y z => T.term_support_finite ρ hc N x y z
  have h3 : (∑ᶠ w : K ⧸ ι.range,
      (T.term ρ c N w.out g₁ g₂ g₃ - T.term ρ c N w.out g₀ g₂ g₃ +
        (T.term ρ c N w.out g₀ g₁ g₃ - T.term ρ c N w.out g₀ g₁ g₂))) =
      T.approx ρ c N g₁ g₂ g₃ - T.approx ρ c N g₀ g₂ g₃ +
        (T.approx ρ c N g₀ g₁ g₃ - T.approx ρ c N g₀ g₁ g₂) :=
    (finsum_add_distrib ((f g₁ g₂ g₃).fun_sub (f g₀ g₂ g₃))
      ((f g₀ g₁ g₃).fun_sub (f g₀ g₁ g₂))).trans
      (congrArg₂ (· + ·) (finsum_sub_distrib (f g₁ g₂ g₃) (f g₀ g₂ g₃))
        (finsum_sub_distrib (f g₀ g₁ g₃) (f g₀ g₁ g₂)))
  have h4 : ∀ w : K ⧸ ι.range,
      T.term ρ c N w.out g₁ g₂ g₃ - T.term ρ c N w.out g₀ g₂ g₃ +
        (T.term ρ c N w.out g₀ g₁ g₃ - T.term ρ c N w.out g₀ g₁ g₂) = 0 := by
    intro w
    simp only [term, ← map_sub, ← map_add]
    rw [← add_sub_assoc, avg3_cocycle hc, map_zero]
  rw [finsum_eq_zero_of_forall_eq_zero h4] at h3
  rw [add_sub_assoc]
  exact h3.symm

theorem approx_tendsto (hc : IsCoc (ρ.comp ι) B c) {h g₀ g₁ g₂ : K} (hh : ¬ T.Deg h g₀ g₁ g₂) :
    Tendsto (fun N => T.approx ρ c N g₀ g₁ g₂ - T.term ρ c N h g₀ g₁ g₂) atTop (𝓝 0) := by
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := QuotientGroup.mk_out_eq_mul ι.range h
  obtain ⟨C, hC⟩ := T.term_mul_base ρ hc h a g₀ g₁ g₂
  refine squeeze_zero_norm (fun N => ?_) (tendsto_div_succ C)
  rw [T.approx_eq_of_not_deg ρ hc N hh, ha]
  exact hC N

theorem approx_equivariant (hc : IsCoc (ρ.comp ι) B c) (k g₀ g₁ g₂ : K) :
    Tendsto (fun N => T.approx ρ c N (k * g₀) (k * g₁) (k * g₂) -
      ρ k (T.approx ρ c N g₀ g₁ g₂)) atTop (𝓝 0) := by
  by_cases hd : ∀ h, T.Deg h g₀ g₁ g₂
  · have hd' : ∀ h, T.Deg h (k * g₀) (k * g₁) (k * g₂) := fun h => by
      have h1 := (T.deg_mul_iff k (k⁻¹ * h) g₀ g₁ g₂).2 (hd _)
      rwa [mul_inv_cancel_left] at h1
    refine tendsto_const_nhds.congr fun N => ?_
    rw [T.approx_eq_zero ρ hc N hd, T.approx_eq_zero ρ hc N hd', map_zero, sub_zero]
  · obtain ⟨h, hh⟩ := not_forall.1 hd
    have h1 := T.approx_tendsto ρ hc hh
    have h2 := T.approx_tendsto ρ hc (mt (T.deg_mul_iff k h g₀ g₁ g₂).1 hh)
    have h3 := h2.sub (((ρ k).continuous.tendsto 0).comp h1)
    rw [map_zero, sub_zero] at h3
    refine h3.congr fun N => ?_
    rw [Function.comp_apply, T.term_mul, map_sub]
    abel

theorem approx_base (hc : IsCoc (ρ.comp ι) B c) (N : ℕ) (x y z : A) :
    T.approx ρ c N (ι x) (ι y) (ι z) = c x y z := by
  rw [approx, finsum_eq_single _ (QuotientGroup.mk 1)]
  · obtain ⟨⟨_, a, rfl⟩, ha'⟩ := QuotientGroup.mk_out_eq_mul ι.range (1 : K)
    have ha : (QuotientGroup.mk 1 : K ⧸ ι.range).out = ι a := ha'.trans (one_mul _)
    have e : ∀ b, (ι a)⁻¹ * ι b = ι (a⁻¹ * b) := fun b => by rw [map_mul, map_inv]
    rw [ha, term, e, e, e, T.s_base, T.s_base, T.s_base, avg3_const]
    have h1 := hc.equiv a (a⁻¹ * x) (a⁻¹ * y) (a⁻¹ * z)
    rw [mul_inv_cancel_left, mul_inv_cancel_left, mul_inv_cancel_left] at h1
    exact h1.symm
  · intro w hw
    have hr : w.out⁻¹ ∉ ι.range := by
      intro hc'
      apply hw
      have h1 : (QuotientGroup.mk w.out : K ⧸ ι.range) = QuotientGroup.mk 1 :=
        QuotientGroup.eq.2 (by rwa [mul_one])
      rw [← h1, QuotientGroup.out_eq']
    refine T.term_eq_zero ρ hc N (Or.inl (T.s_congr ?_))
    rw [T.E_mul_base hr, T.E_mul_base hr]

/-- **Bounded cocycles extend over trees.** The last part says where the extension vanishes. -/
theorem extend [CompleteSpace V] (hc : IsCoc (ρ.comp ι) B c) :
    ∃ F : K → K → K → V, IsCoc ρ B F ∧ (∀ x y z, F (ι x) (ι y) (ι z) = c x y z) ∧
      ∀ g₀ g₁ g₂, (∀ h, T.Deg h g₀ g₁ g₂) → F g₀ g₁ g₂ = 0 := by
  choose F hF hlim using fun g₀ g₁ g₂ : K =>
    exists_weakLim 𝕜 (fun N => T.norm_approx_le ρ hc N g₀ g₁ g₂)
  refine ⟨F, ⟨fun k x y z => ?_, fun x y z => ?_, fun x y z => ?_, fun w x y z => ?_, hF⟩,
    fun x y z => ?_, fun g₀ g₁ g₂ hd => ?_⟩
  · exact (hlim _ _ _).unique
      (((hlim x y z).map (ρ k)).congr_sub (T.approx_equivariant ρ hc k x y z))
  · exact (hlim _ _ _).unique
      ((hlim x y z).neg.congr fun N => (T.approx_swap01 ρ hc N x y z).symm)
  · exact (hlim _ _ _).unique
      ((hlim x y z).neg.congr fun N => (T.approx_swap12 ρ hc N x y z).symm)
  · exact WeakLim.unique ((((hlim x y z).sub (hlim w y z)).add (hlim w x z)).sub (hlim w x y))
      ((WeakLim.const 0).congr fun N => (T.approx_cocycle ρ hc N w x y z).symm)
  · exact (hlim _ _ _).unique
      ((WeakLim.const _).congr fun N => (T.approx_base ρ hc N x y z).symm)
  · exact (hlim _ _ _).unique
      ((WeakLim.const 0).congr fun N => (T.approx_eq_zero ρ hc N hd).symm)

end Extend

end TreeData

end BelegradekQuestion82

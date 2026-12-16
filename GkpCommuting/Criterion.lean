/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Compression
public import GkpCommuting.Defs

/-!
# A criterion for an action not to be sofic

A sofic action of a countable group has a sequence of finite models
(`IsSoficAction.exists_models`). In such a sequence, the label of a point of the model at `x₀` is
invariant under every group element that fixes `x₀`. If compression makes the label invariant under
an element that moves `x₀`, the action is not sofic (`not_isSoficAction_of_compress`).
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open Filter Topology
open scoped Finset commutatorElement

section Models

variable {A : ℕ → Type} [∀ n, Fintype (A n)]

theorem almost_of_eventually_le {P : (Σ n, A n) → Prop} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, badShare P n ≤ u n) : ∀ᶠ x in almost A, P x :=
  almost_iff.mpr (squeeze_zero' (Eventually.of_forall (badShare_nonneg _)) h hu)

/-- The share of the points at which `φ n` is not multiplicative on `g` and `h`. -/
theorem badShare_le_hammingDist {G : Type} [Group G] {C : ℕ → FiniteCarrier}
    (φ : ∀ n, G → Equiv.Perm (C n)) (g h : G) (n : ℕ) :
    badShare (A := fun n => (C n : Type)) (fun x => act φ g (act φ h x) = act φ (g * h) x) n ≤
      hammingDist (C n) (φ n (g * h)) (φ n g * φ n h) := by
  rw [hammingDist]
  refine badShare_le (A := fun n => (C n : Type)) _ fun a ha => ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ a, fun he => ha
    (congrArg (Sigma.mk (β := fun n => (C n : Type)) n) he.symm)⟩

/-- A sofic action of a countable group has a sequence of finite models: an asymptotic action on
finite sets, with injective labellings of a given finite set `E` of points that are equivariant at
almost all points. -/
theorem IsSoficAction.exists_models {G X : Type} [Group G] [Countable G] {α : G →* Equiv.Perm X}
    (hs : IsSoficAction α) (E : Finset X) :
    ∃ (A : ℕ → Type) (_ : ∀ n, Fintype (A n)) (_ : ∀ n, DecidableEq (A n))
      (_ : ∀ n, Nonempty (A n)) (φ : ∀ n, G → Equiv.Perm (A n)), AlmostAction φ ∧
      ∃ (Λ : Type) (π : (Σ n, A n) → E → Λ), (∀ᶠ x in almost A, Function.Injective (π x)) ∧
        ∀ g, ∀ᶠ x in almost A, ∀ (z : X) (hz : z ∈ E) (hgz : α g⁻¹ z ∈ E),
          π (act φ g x) ⟨z, hz⟩ = π x ⟨α g⁻¹ z, hgz⟩ := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose A φ hu hmul horb using fun n : ℕ =>
    hs ((Finset.range n).image f) E (1 / ((n : ℝ) + 1)) (hε n)
  have horb' : ∀ n, ∃ (B : Type) (_ : Finite B) (S : Finset (A n)) (π : A n → E → B),
      (1 - 1 / ((n : ℝ) + 1)) * (Fintype.card (A n) : ℝ) < (S.card : ℝ) ∧
      (∀ s ∈ S, Function.Injective (π s)) ∧
      ∀ s ∈ S, ∀ g ∈ (Finset.range n).image f, ∀ (x : X) (hx : x ∈ E), φ n g s ∈ S →
        ∀ (hgx : α g⁻¹ x ∈ E), π (φ n g s) ⟨x, hx⟩ = π s ⟨α g⁻¹ x, hgx⟩ := horb
  choose B hB S π hS hinj heq using horb'
  have hF : ∀ g : G, ∀ᶠ n in atTop, g ∈ (Finset.range n).image f := by
    intro g
    obtain ⟨i, rfl⟩ := hf g
    filter_upwards [eventually_gt_atTop i] with n hn
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hn, rfl⟩
  have hne : ∀ n, Nonempty (A n) := fun n => by
    by_contra hcon
    have h0 : IsEmpty (A n) := not_nonempty_iff.mp hcon
    have h1 := hS n
    rw [Fintype.card_eq_zero, Finset.eq_empty_of_isEmpty (S n), Finset.card_empty, Nat.cast_zero,
      mul_zero] at h1
    exact lt_irrefl _ h1
  have hSa : ∀ᶠ x in almost (fun n => (A n : Type)), x.2 ∈ S x.1 :=
    almost_of_le hlim fun n => by
      have hcard : (0 : ℝ) < Fintype.card (A n) := Nat.cast_pos.mpr Fintype.card_pos
      refine (badShare_le (S n)ᶜ fun a ha => Finset.mem_compl.mpr ha).trans ?_
      rw [div_le_iff₀ hcard, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
      linarith [hS n]
  refine ⟨fun n => A n, fun n => (A n).fintype, fun n => (A n).decidableEq, hne, φ, ?_,
    Σ n, B n, fun x e => ⟨x.1, π x.1 x.2 e⟩, ?_, fun g => ?_⟩
  · intro g h
    refine almost_of_eventually_le hlim ?_
    filter_upwards [hF g, hF h] with n h1 h2
    exact (badShare_le_hammingDist φ g h n).trans (hmul n g h1 h h2).le
  · filter_upwards [hSa] with x hx e e' h
    exact hinj x.1 x.2 hx (sigma_mk_injective h)
  · have h4 : ∀ᶠ x in almost (fun n => (A n : Type)), g ∈ (Finset.range x.1).image f :=
      almost_of_eventually ((hF g).mono fun n hn _ => hn)
    filter_upwards [hSa, (tendsto_act φ g).eventually hSa, h4] with x h1 h2 h3 z hz hgz
    exact congrArg (Sigma.mk x.1) (heq x.1 x.2 h1 g h3 z hz h2 hgz)

end Models

/-- **A criterion for an action not to be sofic.** Let `h` and `k` be finite families of elements of
prime order `p` with central commutators, with `(m-1)² < p` for the number `m` of members of each.
Let the elements `t j` generate the same group as `k`, and let every `t j` conjugate every `h i`
into the group `Γ` generated by `h`. If all `h i` fix the point `x₀`, and an element `g` that some
`t j` conjugates into `Γ` moves `x₀`, then the action is not sofic. -/
theorem not_isSoficAction_of_compress {G X : Type} [Group G] [Countable G]
    (α : G →* Equiv.Perm X) {p m l s : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmp : ((m : ℝ) - 1) ^ 2 < p) (hl : 0 < l) (hlp : ((l : ℝ) - 1) ^ 2 < p) {h : Fin m → G}
    (ho : ∀ i, h i ^ p = 1) (hc : CentralFamily h) {k : Fin l → G} (ko : ∀ i, k i ^ p = 1)
    (kc : CentralFamily k) {t : Fin s → G} (htk : ∀ j, t j ∈ Subgroup.closure (Set.range k))
    (hkt : ∀ i, k i ∈ Subgroup.closure (Set.range t))
    (hth : ∀ j i, t j * h i * (t j)⁻¹ ∈ Subgroup.closure (Set.range h)) {x₀ : X}
    (hx : ∀ i, α (h i) x₀ = x₀) {j : Fin s} {g : G}
    (hg : t j * g * (t j)⁻¹ ∈ Subgroup.closure (Set.range h)) (hgx : α g x₀ ≠ x₀) :
    ¬ IsSoficAction α := by
  classical
  intro hs
  have hinv : ∀ u : G, α u (α u⁻¹ x₀) = x₀ := fun u => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hgx' : α g⁻¹ x₀ ≠ x₀ := fun e => hgx (by
    have h1 := hinv g
    rw [e] at h1
    exact h1)
  obtain ⟨A, _, _, _, φ, hφ, Λ, π, hπ, hact⟩ := hs.exists_models {x₀, α g⁻¹ x₀}
  have m0 : x₀ ∈ ({x₀, α g⁻¹ x₀} : Finset X) := Finset.mem_insert_self _ _
  have m1 : α g⁻¹ x₀ ∈ ({x₀, α g⁻¹ x₀} : Finset X) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨K⟩ := exists_components hφ hp hm hmp h ho hc
  obtain ⟨K'⟩ := exists_components hφ hp hl hlp k ko kc
  have hΛ : Nonempty Λ := ⟨π ⟨0, Classical.arbitrary _⟩ ⟨x₀, m0⟩⟩
  have hL : ∀ i, Invariant φ (fun x => π x ⟨x₀, m0⟩) (h i) := by
    intro i
    have e : α (h i)⁻¹ x₀ = x₀ := by
      refine (α (h i)).injective ?_
      rw [hinv, hx]
    show ∀ᶠ x in almost A, π (act φ (h i) x) ⟨x₀, m0⟩ = π x ⟨x₀, m0⟩
    filter_upwards [hact (h i)] with x h1
    have h2 := h1 x₀ m0 (by rw [e]; exact m0)
    rw [h2]
    exact congrArg (π x) (Subtype.ext e)
  have hLg : ∀ᶠ x in almost A, π (act φ g x) ⟨x₀, m0⟩ = π x ⟨x₀, m0⟩ :=
    Invariant.compress hφ K K' t htk hkt hth hL j hg
  refine not_almost_false (A := A) ?_
  filter_upwards [hLg, hact g, hπ] with x h1 h2 h3
  have h4 : π x ⟨α g⁻¹ x₀, m1⟩ = π x ⟨x₀, m0⟩ := (h2 x₀ m0 m1).symm.trans h1
  exact hgx' (congrArg Subtype.val (h3 h4))

end GkpCommuting

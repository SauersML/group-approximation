import GroupApproximation.TuckerDrob.Columns
import GroupApproximation.TuckerDrob.Windows

/-!
# An entropy inequality for the Bernoulli shift of `SL₂(ℤ)`

Let `L` be a function with finitely many values on `[0,1]^Γ`, `Γ = SL₂(ℤ)`, that depends on finitely
many rounded coordinates. Then

`3 H(L) ≤ H(L, L ∘ a⁻¹) + H(L, L ∘ b⁻¹)`,

where `a = U 1` and `b = V 1` act by the Bernoulli shift (`shift_entropy`). For free groups this is
an inequality of L. Bowen; for factors of Bernoulli shifts of all nonamenable groups see E. Csóka,
V. Harangi and B. Virág, *Entropy and expansion*, arXiv:1811.09560, Theorem 3.4.

The proof here: replace `Γ` by a finite quotient `G` that is injective on all coordinates that
matter. Put the seeds on `G`, reveal them one after the other, and let `α g v` be the drop of the
entropy of the label at `v` when the seed `g` is revealed. For each `g` apply the inequality of
`Columns.lean` to the function `v ↦ α g v`, and sum over `g`.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory
open scoped MatrixGroups

/-- The joint distribution of the labels at `1` and at `s` is the same on `Γ` and, at every `v`, on
a finite quotient that is injective on the coordinates that matter. -/
theorem real_quotient {Γ G : Type} [Group Γ] [Group G] {Q C : Type} [Finite Q]
    {q : unitInterval → Q} (hq : ∀ t, MeasurableSet (q ⁻¹' {t})) {W N : Finset Γ}
    {φ : (Γ → Q) → C} (hφ : ∀ u v : Γ → Q, (∀ h ∈ W, u h = v h) → φ u = φ v) (π : Γ →* G)
    (hπ : Set.InjOn π (N : Set Γ)) (s : Γ) (hW : ∀ h ∈ W, h ∈ N) (hsW : ∀ h ∈ W, s * h ∈ N)
    (R : C → C → Prop) (v : G) :
    (cube Γ).real {z | R (φ fun h => q (z h)) (φ fun h => q (z (s * h)))}
      = (cube G).real
          {z | R (φ fun h => q (z (v * π h))) (φ fun h => q (z (v * π s * π h)))} := by
  classical
  have hj : Function.Injective fun i : N => v * π i.1 := fun i k h =>
    Subtype.ext (hπ i.2 k.2 (mul_left_cancel h))
  refine (real_rename hq {u : N → Q | R (φ (fill N (q 0) u)) (φ fun h => fill N (q 0) u (s * h))}
    Subtype.val_injective _ fun z => ?_).trans (real_rename hq
      {u : N → Q | R (φ (fill N (q 0) u)) (φ fun h => fill N (q 0) u (s * h))} hj _
        fun z => ?_).symm
  · have h1 : φ (fill N (q 0) fun i : N => q (z i.1)) = φ fun h => q (z h) :=
      hφ _ _ fun h hh => fill_of_mem _ _ (hW h hh)
    have h2 : (φ fun h => fill N (q 0) (fun i : N => q (z i.1)) (s * h))
        = φ fun h => q (z (s * h)) :=
      hφ _ _ fun h hh => fill_of_mem _ _ (hsW h hh)
    exact Iff.of_eq (congrArg₂ R h1.symm h2.symm)
  · have h1 : φ (fill N (q 0) fun i : N => q (z (v * π i.1))) = φ fun h => q (z (v * π h)) :=
      hφ _ _ fun h hh => fill_of_mem _ _ (hW h hh)
    have h2 : (φ fun h => fill N (q 0) (fun i : N => q (z (v * π i.1))) (s * h))
        = φ fun h => q (z (v * π s * π h)) :=
      hφ _ _ fun h hh => (fill_of_mem _ _ (hsW h hh)).trans (congrArg (fun y => q (z y))
        (show v * π (s * h) = v * π s * π h by rw [map_mul, mul_assoc]))
    exact Iff.of_eq (congrArg₂ R h1.symm h2.symm)

theorem max_eq_add_max (x y : ℝ) : max x y = x + max 0 (y - x) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring

/-- The entropy inequality for the Bernoulli shift of `SL₂(ℤ)`. -/
theorem shift_entropy {C : Type} [Fintype C] [DecidableEq C]
    {L : (SL(2, ℤ) → unitInterval) → C} (hL : IsWindow L) :
    3 * ent (fun c => (cube SL(2, ℤ)).real {z | L z = c})
      ≤ ent (fun p : C × C => (cube SL(2, ℤ)).real {z | (L z, L fun h => z (U 1 * h)) = p})
        + ent (fun p : C × C => (cube SL(2, ℤ)).real {z | (L z, L fun h => z (V 1 * h)) = p}) := by
  classical
  obtain ⟨Q, hQ, q, W, φ, hq, hφ, hLφ⟩ := hL
  obtain rfl : L = fun z => φ fun h => q (z h) := funext hLφ
  obtain ⟨D, hD⟩ := exists_finset (W.image fun h => h⁻¹)
  obtain ⟨N, hN⟩ : ∃ N, N = W ∪ (W.image (fun h => U 1 * h) ∪ W.image (fun h => V 1 * h)) :=
    ⟨_, rfl⟩
  obtain ⟨G, _, _, π, hinj⟩ := exists_finite_quotient (N ∪ D)
  have hπN : Set.InjOn π (N : Set SL(2, ℤ)) :=
    hinj.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hπD : Set.InjOn π (D : Set SL(2, ℤ)) :=
    hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hWN : ∀ h ∈ W, h ∈ N := fun h hh => by
    rw [hN]
    exact Finset.mem_union_left _ hh
  have hUN : ∀ h ∈ W, U 1 * h ∈ N := fun h hh => by
    rw [hN]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
  have hVN : ∀ h ∈ W, V 1 * h ∈ N := fun h hh => by
    rw [hN]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))
  have hw := isProb_round hq
  obtain ⟨α, hα1, hα2, hα3⟩ := exists_alpha hw
    (fun (v : G) (t : G → Q) => φ fun h => t (v * π h))
  -- the distributions on the quotient are those on `Γ`
  have hone : ∀ v : G, law (fun t => (volume : Measure unitInterval).real (q ⁻¹' {t}))
      (fun t : G → Q => φ fun h => t (v * π h))
      = fun c => (cube SL(2, ℤ)).real {z | (φ fun h => q (z h)) = c} := by
    intro v
    funext c
    have h1 := real_quotient hq hφ π hπN (U 1) hWN hUN (fun a _ => a = c) v
    have h2 := real_labels (ι := G) hq fun t => (φ fun h => t (v * π h)) = c
    exact (h1.trans h2).symm
  have hpair : ∀ s : SL(2, ℤ), (∀ h ∈ W, s * h ∈ N) → ∀ v : G,
      law (fun t => (volume : Measure unitInterval).real (q ⁻¹' {t}))
        (fun t : G → Q => (φ fun h => t (v * π h), φ fun h => t (v * π s * π h)))
      = fun p : C × C => (cube SL(2, ℤ)).real
          {z | (φ fun h => q (z h), φ fun h => q (z (s * h))) = p} := by
    intro s hs v
    funext p
    have h1 := real_quotient hq hφ π hπN s hWN hs (fun a b => (a, b) = p) v
    have h2 := real_labels (ι := G) hq
      fun t => (φ fun h => t (v * π h), φ fun h => t (v * π s * π h)) = p
    exact (h1.trans h2).symm
  -- the inequality for each seed
  have hseed : ∀ g : G, ∑ v, α g v ≤ ∑ v, max 0 (α g (v * π (U 1)) - α g v)
      + ∑ v, max 0 (α g (v * π (V 1)) - α g v) := by
    intro g
    have h1 : ∑ v, α g (g * v) ≤ ∑ v, max 0 (α g (g * (v * π (U 1))) - α g (g * v))
        + ∑ v, max 0 (α g (g * (v * π (V 1))) - α g (g * v)) :=
      hD G π hπD (fun v => α g (g * v)) fun v hv => by
      refine hα2 g (g * v) fun t r => hφ _ _ fun h hh => ?_
      refine Function.update_of_ne (fun he => ?_) _ _
      rw [mul_assoc] at he
      have h2 := eq_inv_of_mul_eq_one_left (mul_eq_left.mp he)
      rw [← map_inv] at h2
      exact hv h⁻¹ (Finset.mem_image_of_mem _ hh) h2
    have h2 : ∑ v, α g (g * v) = ∑ v, α g v :=
      Equiv.sum_comp (Equiv.mulLeft g) fun v => α g v
    have h3 : ∀ s : G, ∑ v, max 0 (α g (g * (v * s)) - α g (g * v))
        = ∑ v, max 0 (α g (v * s) - α g v) := by
      intro s
      rw [← Equiv.sum_comp (Equiv.mulLeft g) fun v => max 0 (α g (v * s) - α g v)]
      refine Finset.sum_congr rfl fun v _ => ?_
      change _ = max 0 (α g (g * v * s) - α g (g * v))
      rw [mul_assoc]
    rw [h2, h3, h3] at h1
    exact h1
  have h3 := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) => hseed g
  rw [Finset.sum_add_distrib] at h3
  -- the sums over all pairs
  have hmax : ∀ s : G, ∑ v, ∑ g, max (α g v) (α g (v * s))
      = ∑ g, ∑ v, α g v + ∑ g, ∑ v, max 0 (α g (v * s) - α g v) := by
    intro s
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => max_eq_add_max _ _
  have hconst : ∀ x : ℝ, ∑ _v : G, x = Fintype.card G * x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ g, ∑ v, α g v = Fintype.card G
      * ent (fun c => (cube SL(2, ℤ)).real {z | (φ fun h => q (z h)) = c}) := by
    rw [Finset.sum_comm, ← hconst]
    exact Finset.sum_congr rfl fun v _ => (hα1 v).trans (congrArg ent (hone v))
  have hle : ∀ s : SL(2, ℤ), (∀ h ∈ W, s * h ∈ N) →
      ∑ v, ∑ g, max (α g v) (α g (v * π s)) ≤ Fintype.card G
        * ent (fun p : C × C => (cube SL(2, ℤ)).real
          {z | (φ fun h => q (z h), φ fun h => q (z (s * h))) = p}) := by
    intro s hs
    rw [← hconst]
    exact Finset.sum_le_sum fun v _ =>
      (hα3 v (v * π s)).trans_eq (congrArg ent (hpair s hs v))
  have hU := hle (U 1) hUN
  have hV := hle (V 1) hVN
  rw [hmax, hsum] at hU hV
  rw [hsum] at h3
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hfin : (Fintype.card G : ℝ)
        * (3 * ent (fun c => (cube SL(2, ℤ)).real {z | (φ fun h => q (z h)) = c}))
      ≤ Fintype.card G * (ent (fun p : C × C => (cube SL(2, ℤ)).real
            {z | (φ fun h => q (z h), φ fun h => q (z (U 1 * h))) = p})
          + ent (fun p : C × C => (cube SL(2, ℤ)).real
            {z | (φ fun h => q (z h), φ fun h => q (z (V 1 * h))) = p})) := by
    linarith
  exact le_of_mul_le_mul_left hfin hcard

end GroupApproximation.TuckerDrob

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeActionsGeometricDimension.Blocks
public import FreeActionsGeometricDimension.FixedPrice.RandomModels
public import FreeActionsGeometricDimension.Invariant
public import FreeActionsGeometricDimension.Transfer

/-!
# Relative to `J`, the letters `a_k` are expensive

A cocycle on a finite set `V` with values in a group `D` that is trivial on `J` is the same as a choice of
elements `x_{k,v}` of `D`, one for each letter `a_k` and each point `v`, such that the product of the
`x_{k,y}` along every row is `1`: the row relations are what it means to be trivial on `J`
(`exists_cocycle_rows`). So there is a universal such cocycle, with values in the group with the generators
`x_{k,v}` and the rows as relators. For suitable actions on `n` points this group needs at least
`η N n` generators, with `η > 0` independent of `N` and `n`.

By `transfer`, a graph that generates the letters `a_k` together with `J` gives, for every such action with
few fixed points, at most `(cost + ε) n` generators of this group. Therefore its cost is at least `η N`
(`exists_rate`), and at least `3` if `N` is large (`exists_blocks`).

The finite models are stated for the points `v, σ_1 v, ..., σ_99 v` with independent permutations `σ_i`,
and here the points of a row are `u_{k,i} v`. Both are the same, because `a_k` and the `u_{k,i}` with
`i > 0` are, together with `c`, free generators of `A` as well (`toNew`, `toOld`).

The method is that of Propositions 5.1 and 5.2 with Theorem 7.1 of OpenAI, *A group without fixed price*
(2026). The group there has one row of letters and the bound is a small constant; here there are `N` rows,
and the bound grows with `N`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory Filter
open scoped ENNReal

/-! ### Products along a row -/

theorem prod_ofFn_cons {D : Type*} [Monoid D] {m : ℕ} (f : Fin (m + 1) → D) :
    (List.ofFn f).prod = f 0 * (List.ofFn fun i => f i.succ).prod := by
  rw [List.ofFn_succ, List.prod_cons]

theorem prod_ofFn_last {D : Type*} [Monoid D] (m : ℕ) : ∀ h : ℕ → D,
    (List.ofFn fun i : Fin (m + 1) => h i.1).prod = (List.ofFn fun i : Fin m => h i.1).prod * h m := by
  induction m with
  | zero =>
    intro h
    have h1 : (List.ofFn fun i : Fin (0 + 1) => h i.1).prod
        = h 0 * (List.ofFn fun i : Fin 0 => h (i.1 + 1)).prod :=
      prod_ofFn_cons fun i : Fin (0 + 1) => h i.1
    have h2 : (List.ofFn fun i : Fin 0 => h (i.1 + 1)) = [] := by simp
    have h3 : (List.ofFn fun i : Fin 0 => h i.1) = [] := by simp
    rw [h3, List.prod_nil, one_mul]
    refine h1.trans ?_
    rw [h2, List.prod_nil, mul_one]
  | succ m ih =>
    intro h
    have h1 : (List.ofFn fun i : Fin (m + 1 + 1) => h i.1).prod
        = h 0 * (List.ofFn fun i : Fin (m + 1) => h (i.1 + 1)).prod :=
      prod_ofFn_cons fun i : Fin (m + 1 + 1) => h i.1
    have h2 : (List.ofFn fun i : Fin (m + 1) => h i.1).prod
        = h 0 * (List.ofFn fun i : Fin m => h (i.1 + 1)).prod :=
      prod_ofFn_cons fun i : Fin (m + 1) => h i.1
    have h3 : (List.ofFn fun i : Fin (m + 1) => h (i.1 + 1)).prod
        = (List.ofFn fun i : Fin m => h (i.1 + 1)).prod * h (m + 1) := ih fun j => h (j + 1)
    rw [h1, h2, h3, mul_assoc]

/-! ### Trivial on `J` means that the rows are relations -/

/-- **The row relations.** If the product of the `g k y` along every row is `1`, then there is a cocycle
that is trivial on `J` and has the value `(g k v)⁻¹` on the step along `a_k` from `v`. The inverse is there
because a cocycle reads a word from right to left. -/
theorem exists_cocycle_rows {N : ℕ} {V D : Type*} [MulAction (FA N) V] [Group D] (g : Fin N → V → D)
    (hrow : ∀ k v, (List.ofFn fun i : Fin 100 => g k (elU k i.1 • v)).prod = 1) :
    ∃ θ : V → FA N → D, IsCocycleOn θ ∧ (∀ v, ∀ j ∈ subJ N, θ v j = 1) ∧
      ∀ k v, θ v (elA k) = (g k v)⁻¹ := by
  obtain ⟨θ, hθ, hof⟩ := exists_cocycle_free (S := Gens N) (V := V) (Λ := D)
    (Sum.elim (fun k v => (g k v)⁻¹) fun _ _ => 1)
  have hm : ∀ v a b, θ v (a * b) = θ (b • v) a * θ v b := hθ
  have hA : ∀ k v, θ v (elA k) = (g k v)⁻¹ := fun k v => hof v (Sum.inl k)
  have hB : ∀ k i v, θ v (elB k i) = 1 := fun k i v => hof v (Sum.inr (Sum.inl (k, i)))
  have hC : ∀ v, θ v elC = 1 := fun v => hof v (Sum.inr (Sum.inr ()))
  have hB' : ∀ k m v, θ v (elB' k m) = 1 := by
    intro k m v
    by_cases h : m < 100
    · have e : (elB' k m : FA N) = elB k ⟨m, h⟩ := dite_eq_left h
      rw [e, hB]
    · have e : (elB' k m : FA N) = 1 := dite_eq_right h
      rw [e, hθ.one]
  have hU : ∀ k v m, θ v (elU k m) =
      ((List.ofFn fun i : Fin m => g k (elU k i.1 • v)).prod)⁻¹ := by
    intro k v m
    induction m with
    | zero =>
      have h1 : (List.ofFn fun i : Fin 0 => g k (elU k i.1 • v)) = [] := by simp
      rw [h1, List.prod_nil, inv_one]
      exact hθ.one v
    | succ m ih =>
      have h1 : (List.ofFn fun i : Fin (m + 1) => g k (elU k i.1 • v)).prod
          = (List.ofFn fun i : Fin m => g k (elU k i.1 • v)).prod * g k (elU k m • v) :=
        prod_ofFn_last m fun i => g k (elU k i • v)
      change θ v (elB' k m * elA k * elU k m) = _
      rw [hm, hm, hB', hA, ih, h1, mul_inv_rev, one_mul]
  refine ⟨θ, hθ, fun v j hj => ?_, hA⟩
  have h1 : IsCocycleOn fun (_ : V) (_ : FA N) => (1 : D) := fun _ _ _ => (one_mul (1 : D)).symm
  refine hθ.eq_of_closure h1 (S := gensJ N) ?_ hj v
  rintro s (⟨p, rfl⟩ | ⟨k, rfl⟩) v
  · exact hB p.1 p.2 v
  · change θ v (elC * elU k 100) = 1
    rw [hm, hC, hU, hrow k v, inv_one, mul_one]

/-! ### The points of a row as free generators -/

section Letters

variable {N : ℕ}

/-- The letters that take the place of the `u_{k,i}`: `1` for `i = 0`, and `b_{k,i-1}` for `i > 0`. -/
def newU (k : Fin N) : ℕ → FA N
  | 0 => 1
  | i + 1 => elB' k i

/-- The homomorphism that sends `a_k` to `a_k`, `c` to `c` and `u_{k,i+1}` to the letter `b_{k,i}`. -/
def toNew (N : ℕ) : FA N →* FA N :=
  FreeGroup.lift (Sum.elim elA (Sum.elim
    (fun p : Fin N × Fin 100 => newU p.1 (p.2.1 + 1) * (newU p.1 p.2.1)⁻¹ * (elA p.1)⁻¹)
    fun _ : Unit => elC))

/-- The homomorphism that sends `a_k` to `a_k`, `c` to `c` and the letter `b_{k,i}` to `u_{k,i+1}`. -/
def toOld (N : ℕ) : FA N →* FA N :=
  FreeGroup.lift (Sum.elim elA (Sum.elim (fun p : Fin N × Fin 100 => elU p.1 (p.2.1 + 1))
    fun _ : Unit => elC))

theorem toNew_A (k : Fin N) : toNew N (elA k) = elA k := FreeGroup.lift_apply_of

theorem toNew_B (k : Fin N) (i : Fin 100) :
    toNew N (elB k i) = newU k (i.1 + 1) * (newU k i.1)⁻¹ * (elA k)⁻¹ := FreeGroup.lift_apply_of

theorem toNew_C : toNew N elC = elC := FreeGroup.lift_apply_of

theorem toOld_A (k : Fin N) : toOld N (elA k) = elA k := FreeGroup.lift_apply_of

theorem toOld_B (k : Fin N) (i : Fin 100) : toOld N (elB k i) = elU k (i.1 + 1) :=
  FreeGroup.lift_apply_of

theorem toOld_C : toOld N elC = elC := FreeGroup.lift_apply_of

theorem toNew_U (k : Fin N) (m : ℕ) (hm : m ≤ 100) : toNew N (elU k m) = newU k m := by
  induction m with
  | zero => exact map_one (toNew N)
  | succ m ih =>
    have h1 : m < 100 := hm
    have e1 : (elB' k m : FA N) = elB k ⟨m, h1⟩ := dite_eq_left h1
    have e2 : toNew N (elB k ⟨m, h1⟩) = newU k (m + 1) * (newU k m)⁻¹ * (elA k)⁻¹ :=
      toNew_B k ⟨m, h1⟩
    change toNew N (elB' k m * elA k * elU k m) = newU k (m + 1)
    rw [map_mul, map_mul, ih h1.le, toNew_A, e1, e2, inv_mul_cancel_right, inv_mul_cancel_right]

theorem toOld_newU (k : Fin N) (m : ℕ) (hm : m ≤ 100) : toOld N (newU k m) = elU k m := by
  cases m with
  | zero => exact map_one (toOld N)
  | succ m =>
    have h1 : m < 100 := hm
    have e1 : (newU k (m + 1) : FA N) = elB k ⟨m, h1⟩ := dite_eq_left h1
    rw [e1]
    exact toOld_B k ⟨m, h1⟩

theorem toOld_toNew (g : FA N) : toOld N (toNew N g) = g := by
  have h : (toOld N).comp (toNew N) = MonoidHom.id (FA N) := by
    refine FreeGroup.ext_hom _ _ fun s => ?_
    rcases s with k | ⟨k, i⟩ | ⟨⟩
    · change toOld N (toNew N (elA k)) = elA k
      rw [toNew_A, toOld_A]
    · change toOld N (toNew N (elB k i)) = elB k i
      have e1 : (elB' k i.1 : FA N) = elB k i := dite_eq_left i.2
      rw [toNew_B, map_mul, map_mul, map_inv, map_inv, toOld_A, toOld_newU k (i.1 + 1) i.2,
        toOld_newU k i.1 i.2.le]
      change elB' k i.1 * elA k * elU k i.1 * (elU k i.1)⁻¹ * (elA k)⁻¹ = elB k i
      rw [mul_inv_cancel_right, mul_inv_cancel_right, e1]
    · change toOld N (toNew N elC) = elC
      rw [toNew_C, toOld_C]
  exact DFunLike.congr_fun h g

theorem toNew_ne_one {g : FA N} (hg : g ≠ 1) : toNew N g ≠ 1 := by
  intro h
  have h1 := toOld_toNew g
  rw [h, map_one] at h1
  exact hg h1.symm

end Letters

/-! ### The finite models -/

section Models

variable {N n : ℕ}

/-- The action of `A` in which the points of the row `(k, v)` are `v` and the `σ b_{k,i} v`. -/
@[reducible] def modelAction (σ : Gens N → Equiv.Perm (Fin n)) : MulAction (FA N) (Fin n) :=
  MulAction.compHom (Fin n) ((FreeGroup.lift σ).comp (toNew N))

/-- The letters that move the points of the rows of the block `k`. -/
def blockU (N : ℕ) (k : Fin N) : Fin 99 ↪ Gens N where
  toFun i := Sum.inr (Sum.inl (k, ⟨i.1, i.2.trans (by norm_num)⟩))
  inj' i i' h := by
    have h1 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
    exact Fin.ext (Fin.mk.inj h1)

/-- The rows of all blocks. -/
abbrev blockRows (σ : Gens N → Equiv.Perm (Fin n)) : Fin N × Fin n → Fin 100 → Fin N × Fin n :=
  FixedPrice.unionRows fun k => FixedPrice.modelRows fun i => σ (blockU N k i)

/-- The rows of the model are the rows of the action. -/
theorem blockRows_eq (σ : Gens N → Equiv.Perm (Fin n)) (k : Fin N) (v : Fin n) (i : Fin 100) :
    blockRows σ (k, v) i = (k, FreeGroup.lift σ (toNew N (elU k i.1)) v) := by
  refine Prod.ext rfl ?_
  rw [toNew_U k i.1 i.2.le]
  change FixedPrice.modelRows (fun i => σ (blockU N k i)) v i = FreeGroup.lift σ (newU k i.1) v
  refine Fin.cases ?_ (fun m => ?_) i
  · change v = FreeGroup.lift σ 1 v
    rw [map_one, Equiv.Perm.one_apply]
  · have h1 : m.1 < 100 := m.2.trans (by norm_num)
    have e1 : (newU k (m.1 + 1) : FA N) = elB k ⟨m.1, h1⟩ := dite_eq_left h1
    have e2 : (elB k ⟨m.1, h1⟩ : FA N) = FreeGroup.of (blockU N k m) := rfl
    change σ (blockU N k m) v = FreeGroup.lift σ (newU k (m.1 + 1)) v
    rw [e1, e2, FreeGroup.lift_apply_of]

/-- In the group of the rows, the product along a row is `1`. -/
theorem prod_row_eq_one {T V : Type} (c : T → Fin 100 → V) (t : T) :
    (List.ofFn fun i => (PresentedGroup.of (c t i) : FixedPrice.RowGroup c)).prod = 1 := by
  have h1 : PresentedGroup.mk (Set.range (FixedPrice.rowWord c))
      (List.ofFn fun i => FreeGroup.of (c t i)).prod = 1 :=
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨t, rfl⟩)
  rw [map_list_prod, List.map_ofFn] at h1
  exact h1

/-- The cocycle of a finite model. It is trivial on `J`, and its values on the letters `a_k` generate the
group of the rows. -/
theorem exists_cocycle_model (σ : Gens N → Equiv.Perm (Fin n)) :
    letI : MulAction (FA N) (Fin n) := modelAction σ
    ∃ θ : Fin n → FA N → FixedPrice.RowGroup (blockRows σ), IsCocycleOn θ ∧
      (∀ v, ∀ j ∈ subJ N, θ v j = 1) ∧
      Subgroup.closure {d | ∃ v k, θ v (elA k) = d} = ⊤ := by
  letI : MulAction (FA N) (Fin n) := modelAction σ
  have hrow : ∀ k v, (List.ofFn fun i : Fin 100 =>
      (PresentedGroup.of (k, elU k i.1 • v) : FixedPrice.RowGroup (blockRows σ))).prod = 1 := by
    intro k v
    have h1 : ∀ i : Fin 100,
        (PresentedGroup.of (k, elU k i.1 • v) : FixedPrice.RowGroup (blockRows σ))
          = PresentedGroup.of (blockRows σ (k, v) i) := fun i =>
      congrArg (fun q => (PresentedGroup.of q : FixedPrice.RowGroup (blockRows σ)))
        (blockRows_eq σ k v i).symm
    exact (congrArg (fun f : Fin 100 → FixedPrice.RowGroup (blockRows σ) => (List.ofFn f).prod)
      (funext h1)).trans (prod_row_eq_one (blockRows σ) (k, v))
  obtain ⟨θ, hθ, hθJ, hθA⟩ := exists_cocycle_rows
    (fun k v => (PresentedGroup.of (k, v) : FixedPrice.RowGroup (blockRows σ))) hrow
  have htop : Subgroup.closure (Set.range
      (PresentedGroup.of : Fin N × Fin n → FixedPrice.RowGroup (blockRows σ))) = ⊤ :=
    PresentedGroup.closure_range_of _
  refine ⟨θ, hθ, hθJ, top_le_iff.1 (htop.symm.le.trans ((Subgroup.closure_le _).2 ?_))⟩
  rintro _ ⟨⟨k, v⟩, rfl⟩
  have h1 : (PresentedGroup.of (k, v) : FixedPrice.RowGroup (blockRows σ))⁻¹ ∈
      Subgroup.closure {d | ∃ v k, θ v (elA k) = d} :=
    Subgroup.subset_closure ⟨v, k, hθA k v⟩
  have h2 := inv_mem h1
  rw [inv_inv] at h2
  exact h2

end Models

/-! ### The bound -/

/-- **The letters `a_k` cost a fixed amount each.** Let `A` act on `I ^ Γ` by the Bernoulli shift
of `Γ`, restricted to the subgroup that `i : A → Γ` embeds. There is `η > 0` such that for every `N`
and every such action, every graph on `I ^ Γ` that together with `J` generates the letters `a_k`,
`k < N`, has cost at least `η N`. -/
theorem exists_rate : ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∀ (Γ : Type) [Group Γ] (i : FA N →* Γ), Function.Injective i →
    ∀ (I : Type) [MeasurableSpace I] (p : Measure I) [IsProbabilityMeasure p]
      [MulAction (FA N) (Γ → I)],
      (∀ (a : FA N) (x : Γ → I) (γ : Γ), (a • x) γ = x ((i a)⁻¹ * γ)) →
      Invariant (FA N) (Measure.infinitePi fun _ : Γ => p) →
      ∀ F : (Γ → I) → FA N → Prop, (∀ g, Meas fun x => F x g) →
        (∀ᵐ x ∂(Measure.infinitePi fun _ : Γ => p), ∀ k : Fin N,
          Gen (join (fun _ g => g ∈ subJ N) F) x (elA k)) →
        ENNReal.ofReal (η * N) ≤ wordCost (Measure.infinitePi fun _ : Γ => p) F := by
  classical
  obtain ⟨η, hη, H⟩ := FixedPrice.models_union_rank
  refine ⟨η, hη, fun N hN Γ _ i hi I _ p _ _ hact hμ F hF hgen => ?_⟩
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨n, σ, hn, hfix, hrank⟩ := H (Gens N) (Fin N) (blockU N)
  by_contra hcon
  obtain ⟨b, hb1, hb2⟩ := exists_between (not_le.1 hcon)
  -- what the graph gives for every finite model with few fixed points
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (FA N), ∀ s, s ∈ S₀ ↔ ∃ k, elA k = s :=
    ⟨Finset.univ.image elA, fun s => by simp only [Finset.mem_image, Finset.mem_univ, true_and]⟩
  have hgen' : ∀ᵐ x ∂(Measure.infinitePi fun _ : Γ => p), ∀ s ∈ S₀,
      Gen (join (fun _ g => g ∈ subJ N) F) x s := by
    refine hgen.mono fun x hx s hs => ?_
    obtain ⟨k, rfl⟩ := (hS₀ s).1 hs
    exact hx k
  obtain ⟨Φ, δ, hΦ, hδ, htr⟩ := transfer hi hact p hμ (subJ N) hF S₀ hgen' (tsub_pos_of_lt hb1)
  -- a model with few fixed points
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  have hev : ∀ᶠ j in atTop, ∀ a ∈ Φ,
      ({v | FreeGroup.lift (σ j) (toNew N a) v = v}.ncard : ℝ) / n j < r :=
    (Filter.eventually_all_finset Φ).2 fun a ha =>
      (hfix (toNew N a) (toNew_ne_one fun h => hΦ (h ▸ ha))).eventually_lt_const hr
  obtain ⟨j, hj1, hj2⟩ := (hev.and (hn.eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hj2
  letI : MulAction (FA N) (Fin (n j)) := modelAction (σ j)
  have hfew : ∀ a ∈ Φ, (Nat.card {v : Fin (n j) // a • v = v} : ℝ≥0∞) ≤
      δ * Fintype.card (Fin (n j)) := by
    intro a ha
    have h0 : Nat.card {v : Fin (n j) // a • v = v}
        = {v | FreeGroup.lift (σ j) (toNew N a) v = v}.ncard :=
      Nat.card_coe_set_eq {v | FreeGroup.lift (σ j) (toNew N a) v = v}
    have h1 := (div_lt_iff₀ hn0).1 (hj1 a ha)
    rw [← h0] at h1
    calc (Nat.card {v : Fin (n j) // a • v = v} : ℝ≥0∞)
        = ENNReal.ofReal (Nat.card {v : Fin (n j) // a • v = v} : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (r * n j) := ENNReal.ofReal_le_ofReal h1.le
      _ = ENNReal.ofReal r * ENNReal.ofReal (n j) := ENNReal.ofReal_mul hr.le
      _ ≤ δ * Fintype.card (Fin (n j)) := by
        rw [ENNReal.ofReal_natCast, Fintype.card_fin]
        exact mul_le_mul' hr2.le le_rfl
  -- its group needs many generators, and the graph gives few
  obtain ⟨θ, hθ, hθJ, hθg⟩ := exists_cocycle_model (σ j)
  have hD : Subgroup.closure {d | ∃ v, ∃ s ∈ S₀, θ v s = d} = ⊤ := by
    refine top_le_iff.1 (hθg.symm.le.trans (Subgroup.closure_mono ?_))
    rintro d ⟨v, k, h⟩
    exact ⟨v, elA k, (hS₀ _).2 ⟨k, rfl⟩, h⟩
  obtain ⟨T, hT, hTcard⟩ := htr (Fin (n j)) (FixedPrice.RowGroup (blockRows (σ j))) θ hθ hθJ hD hfew
  rw [add_tsub_cancel_of_le hb1.le, Fintype.card_fin] at hTcard
  have h2 : ENNReal.ofReal (η * N) * n j ≤ T.card := by
    have h3 := hrank j T hT
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
    have h4 : (0 : ℝ) ≤ η * N := mul_nonneg hη.le (Nat.cast_nonneg N)
    calc ENNReal.ofReal (η * N) * n j = ENNReal.ofReal (η * (N * n j)) := by
          rw [← mul_assoc, ENNReal.ofReal_mul h4, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal T.card := ENNReal.ofReal_le_ofReal h3.le
      _ = T.card := ENNReal.ofReal_natCast _
  have h5 : (n j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hj2)
  have h6 : (n j : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h7 := mul_le_mul' (h2.trans hTcard) (le_refl ((n j : ℝ≥0∞)⁻¹))
  rw [ENNReal.mul_inv_cancel_right h5 h6, ENNReal.mul_inv_cancel_right h5 h6] at h7
  exact absurd hb2 (not_lt.2 h7)

/-- **Enough blocks.** For some `N` the following holds for every group `Γ` that contains `A`: if `A`
acts on `I ^ Γ` by the restricted Bernoulli shift of `Γ`, then every graph on `I ^ Γ` that together
with `J` generates the letters `a_k` has cost at least `3`. -/
theorem exists_blocks : ∃ N : ℕ, 0 < N ∧ BlockBound N := by
  obtain ⟨η, hη, H⟩ := exists_rate
  obtain ⟨m, hm⟩ := exists_nat_ge (3 / η)
  have h1 : (3 : ℝ) ≤ η * ((m + 1 : ℕ) : ℝ) := by
    have h2 : (3 : ℝ) ≤ m * η := (div_le_iff₀ hη).1 hm
    have h3 : η * ((m + 1 : ℕ) : ℝ) = m * η + η := by
      push_cast
      ring
    rw [h3]
    linarith
  refine ⟨m + 1, Nat.succ_pos m, fun Γ _ i hi I _ p _ _ hact hμ F hF hgen => ?_⟩
  calc (3 : ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
    _ ≤ ENNReal.ofReal (η * ((m + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal h1
    _ ≤ _ := H (m + 1) (Nat.succ_pos m) Γ i hi I p hact hμ F hF hgen

end FreeActionsGeometricDimension

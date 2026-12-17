/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.ChainModel

/-!
# Stacks

Let the names `b_0, …, b_p` act on `A` and the names `b_p, b_(p+1), …` on `B`; on `B`
they are called `b_0, b_1, …`. The stack is the set of pairs `(y, u)` with `y` in `A` and
`u` a function from a set `S` of places to `B`. A clock `θ` for `b_p` on `A` and a map
`lam : A → S` that `b_p` does not change combine both actions: the map
`(y, u) ↦ b_p ^ θ(y) (u (lam y))` to `B` commutes with all `b_j`, `j ≥ p`.
-/

@[expose] public section

set_option autoImplicit false

open Function
open FreeGroup (of)

namespace HigmanSofic

section Level

variable {A B S : Type} {K : ℕ}

theorem pow_congr_of_cast {G : Type} [Group G] {g : G} (hg : g ^ K = 1) {i j : ℕ}
    (h : (i : ZMod K) = j) : g ^ i = g ^ j := by
  have h1 : i % K = j % K := (ZMod.natCast_eq_natCast_iff i j K).1 h
  rw [pow_eq_pow_mod i hg, pow_eq_pow_mod j hg, h1]

/-- Permutations of `A` act on the first coordinate. -/
def base (T : Type) : Equiv.Perm A →* Equiv.Perm (A × T) where
  toFun c := Equiv.prodCongr c (Equiv.refl T)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem base_apply (T : Type) (c : Equiv.Perm A) (x : A × T) : base T c x = (c x.1, x.2) := rfl

variable (b : Equiv.Perm B) (θ : A → ZMod K) (lam : A → S)

/-- The power of `b` that is read off at `y`. -/
def turn (y : A) : Equiv.Perm B := b ^ (θ y).val

/-- The value in `B` that is visible at the point `(y, u)`. -/
def view (x : A × (S → B)) : B := turn b θ x.1 (x.2 (lam x.1))

variable [DecidableEq S]

/-- A permutation of `B` acts on the visible value only. -/
def lamp : Equiv.Perm B →* Equiv.Perm (A × (S → B)) :=
  MonoidHom.toHomPerm
    { toFun := fun σ x => (x.1, update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (σ (view b θ lam x))))
      map_one' := by
        funext x
        refine Prod.ext rfl ?_
        change update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (turn b θ x.1 (x.2 (lam x.1)))) = x.2
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, update_eq_self]
      map_mul' := by
        intro σ τ
        funext x
        refine Prod.ext rfl ?_
        change update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (σ (τ (view b θ lam x)))) =
          update (update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (τ (view b θ lam x)))) (lam x.1)
            ((turn b θ x.1)⁻¹ (σ (turn b θ x.1
              (update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (τ (view b θ lam x))) (lam x.1)))))
        rw [update_self, update_idem, ← Equiv.Perm.mul_apply (turn b θ x.1) (turn b θ x.1)⁻¹,
          mul_inv_cancel, Equiv.Perm.one_apply] }

theorem lamp_apply (σ : Equiv.Perm B) (x : A × (S → B)) : lamp b θ lam σ x =
    (x.1, update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (σ (view b θ lam x)))) := rfl

theorem view_lamp (σ : Equiv.Perm B) (x : A × (S → B)) :
    view b θ lam (lamp b θ lam σ x) = σ (view b θ lam x) := by
  change turn b θ x.1
    (update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (σ (view b θ lam x))) (lam x.1)) = _
  rw [update_self, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

theorem lifts_view : Lifts (view b θ lam) := fun σ =>
  ⟨lamp b θ lam σ, view_lamp b θ lam σ⟩

theorem lamp_eq_self {σ : Equiv.Perm B} {x : A × (S → B)}
    (h : σ (view b θ lam x) = view b θ lam x) : lamp b θ lam σ x = x := by
  rw [lamp_apply, h]
  refine Prod.ext rfl ?_
  change update x.2 (lam x.1) ((turn b θ x.1)⁻¹ (turn b θ x.1 (x.2 (lam x.1)))) = x.2
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, update_eq_self]

variable {b θ lam} [NeZero K]

omit [DecidableEq S] in
theorem turn_step (hb : b ^ K = 1) {c : Equiv.Perm A} (hθ : ∀ y, θ (c y) = θ y + 1) (y : A) :
    turn b θ (c y) = b * turn b θ y := by
  unfold turn
  rw [← pow_succ', hθ]
  refine pow_congr_of_cast hb ?_
  rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

omit [DecidableEq S] in
theorem view_base (hb : b ^ K = 1) {c : Equiv.Perm A} (hθ : ∀ y, θ (c y) = θ y + 1)
    (hlam : ∀ y, lam (c y) = lam y) (x : A × (S → B)) :
    view b θ lam (base (S → B) c x) = b (view b θ lam x) := by
  change turn b θ (c x.1) (x.2 (lam (c x.1))) = b (turn b θ x.1 (x.2 (lam x.1)))
  rw [turn_step hb hθ, hlam, Equiv.Perm.mul_apply]

/-- Conjugation by the common generator on `A` is conjugation by it on `B`. -/
theorem lamp_conj (hb : b ^ K = 1) {c : Equiv.Perm A} (hθ : ∀ y, θ (c y) = θ y + 1)
    (hlam : ∀ y, lam (c y) = lam y) (σ : Equiv.Perm B) :
    (base (S → B) c)⁻¹ * lamp b θ lam σ * base (S → B) c = lamp b θ lam (b⁻¹ * σ * b) := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq,
    lamp_apply b θ lam σ,
    view_base hb hθ hlam]
  change (c x.1, update x.2 (lam (c x.1)) ((turn b θ (c x.1))⁻¹ (σ (b (view b θ lam x))))) =
    (c x.1, update x.2 (lam x.1) ((turn b θ x.1)⁻¹ ((b⁻¹ * σ * b) (view b θ lam x))))
  rw [turn_step hb hθ, hlam, mul_inv_rev]
  rfl

end Level

section Names

variable (p : ℕ)

/-- The words in the names `b_0, …, b_p`. -/
def Low : Subgroup (FreeGroup ℕ) := Subgroup.closure {g | ∃ i, i ≤ p ∧ of i = g}

theorem of_mem_low {p i : ℕ} (h : i ≤ p) : of i ∈ Low p := Subgroup.subset_closure ⟨i, h, rfl⟩

/-- Kill the names after `b_p`. -/
def low : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun i => if i ≤ p then of i else 1

theorem low_of (i : ℕ) : low p (of i) = if i ≤ p then of i else 1 := FreeGroup.lift_apply_of

theorem low_eq_self {w : FreeGroup ℕ} (hw : w ∈ Low p) : low p w = w := by
  have h : Low p ≤ (low p).eqLocus (MonoidHom.id _) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    change low p (of i) = of i
    rw [low_of, ite_eq_left hi]
  exact h hw

/-- Rename `b_i` to `b_(i+p)`. -/
def shift : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun i => of (i + p)

theorem shift_of (i : ℕ) : shift p (of i) = of (i + p) := FreeGroup.lift_apply_of

theorem shift_bsRel (m i : ℕ) : shift p (bsRel m i) = bsRel m (i + p) := by
  have h : i + 1 + p = i + p + 1 := by omega
  simp only [bsRel, map_mul, map_inv, map_pow, shift_of, h]

/-- A homomorphism that kills the relators respects equality in the group. -/
theorem eq_of_mk_eq_mk {ι G : Type} [Group G] {R : Set (FreeGroup ι)} (h : FreeGroup ι →* G)
    (hR : ∀ r ∈ R, h r = 1) {u v : FreeGroup ι}
    (huv : PresentedGroup.mk R u = PresentedGroup.mk R v) : h u = h v := by
  have h1 : PresentedGroup.mk R (u⁻¹ * v) = 1 := by
    rw [map_mul, map_inv, huv, inv_mul_cancel]
  have h2 : u⁻¹ * v ∈ h.ker :=
    Subgroup.normalClosure_le_normal (N := h.ker) (fun r hr => hR r hr)
      (PresentedGroup.mk_eq_one_iff.1 h1)
  rw [MonoidHom.mem_ker, map_mul, map_inv] at h2
  exact inv_mul_eq_one.1 h2

variable {m p}

/-- Words in the names of the first group that are equal there are equal in the
longer chain group. -/
theorem chainMk_low {q : ℕ} {u v : FreeGroup ℕ} (hu : u ∈ Low p) (hv : v ∈ Low p)
    (h : chainMk m p u = chainMk m p v) : chainMk m (q + p) u = chainMk m (q + p) v := by
  have h1 := eq_of_mk_eq_mk ((chainMk m (q + p)).comp (low p)) (fun r hr => ?_) h
  · rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, low_eq_self p hu, low_eq_self p hv] at h1
  · rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have h2 : low p (bsRel m i) = bsRel m i := by
        simp only [bsRel, map_mul, map_inv, map_pow, low_of,
          ite_eq_left (Nat.succ_le_of_lt hi), ite_eq_left hi.le]
      rw [MonoidHom.comp_apply, h2]
      exact PresentedGroup.one_of_mem (Or.inl ⟨i, by omega, rfl⟩)
    · rw [MonoidHom.comp_apply, low_of, ite_eq_right (by omega), map_one]

/-- Words that are equal in the second group are equal, after renaming, in the
longer chain group. -/
theorem chainMk_shift {q : ℕ} {u v : FreeGroup ℕ} (h : chainMk m q u = chainMk m q v) :
    chainMk m (q + p) (shift p u) = chainMk m (q + p) (shift p v) := by
  refine eq_of_mk_eq_mk ((chainMk m (q + p)).comp (shift p)) (fun r hr => ?_) h
  rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [MonoidHom.comp_apply, shift_bsRel]
    exact PresentedGroup.one_of_mem (Or.inl ⟨i + p, by omega, rfl⟩)
  · rw [MonoidHom.comp_apply, shift_of]
    exact PresentedGroup.one_of_mem (Or.inr ⟨i + p, by omega, rfl⟩)

end Names

section Action

variable {A B S : Type} [DecidableEq S] {K : ℕ} (p : ℕ)
  (φA : FreeGroup ℕ →* Equiv.Perm A) (φB : FreeGroup ℕ →* Equiv.Perm B)
  (θ : A → ZMod K) (lam : A → S)

/-- The generators on the stack. -/
def stackGen (i : ℕ) : Equiv.Perm (A × (S → B)) :=
  if i ≤ p then base (S → B) (φA (of i)) else lamp (φB (of 0)) θ lam (φB (of (i - p)))

/-- The action of the free group on the stack. -/
def stackAct : FreeGroup ℕ →* Equiv.Perm (A × (S → B)) :=
  FreeGroup.lift (stackGen p φA φB θ lam)

theorem stackAct_low {i : ℕ} (h : i ≤ p) :
    stackAct p φA φB θ lam (of i) = base (S → B) (φA (of i)) := by
  rw [stackAct, FreeGroup.lift_apply_of, stackGen, ite_eq_left h]

theorem stackAct_high {i : ℕ} (h : 0 < i) :
    stackAct p φA φB θ lam (of (i + p)) = lamp (φB (of 0)) θ lam (φB (of i)) := by
  rw [stackAct, FreeGroup.lift_apply_of, stackGen, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Words in the names of `A` act on the first coordinate only. -/
theorem stackAct_of_low {w : FreeGroup ℕ} (hw : w ∈ Low p) :
    stackAct p φA φB θ lam w = base (S → B) (φA w) := by
  have h : Low p ≤
      (stackAct p φA φB θ lam).eqLocus ((base (S → B)).comp φA) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact stackAct_low p φA φB θ lam hi
  exact h hw

/-- The first coordinate moves as in `A`. -/
theorem stackAct_fst (hA : ∀ i, p < i → φA (of i) = 1) (w : FreeGroup ℕ) (x : A × (S → B)) :
    (stackAct p φA φB θ lam w x).1 = φA w x.1 := by
  refine equivariant (f := fun x : A × (S → B) => x.1) (fun i x => ?_) w x
  by_cases h : i ≤ p
  · rw [stackAct_low p φA φB θ lam h]
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + p := ⟨i - p, by omega⟩
    rw [stackAct_high p φA φB θ lam (by omega), hA _ (by omega)]
    rfl

variable [NeZero K] (hb : φB (of 0) ^ K = 1) (hθ : ∀ y, θ (φA (of p) y) = θ y + 1)
  (hlam : ∀ y, lam (φA (of p) y) = lam y)

include hb hθ hlam

/-- The visible value moves as in `B`. -/
theorem view_stackAct (w : FreeGroup ℕ) (x : A × (S → B)) :
    view (φB (of 0)) θ lam (stackAct p φA φB θ lam (shift p w) x) =
      φB w (view (φB (of 0)) θ lam x) := by
  refine equivariant (φ := (stackAct p φA φB θ lam).comp (shift p))
    (f := view (φB (of 0)) θ lam) (fun i x => ?_) w x
  rw [MonoidHom.comp_apply, shift_of]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_add p, stackAct_low p φA φB θ lam le_rfl, view_base hb hθ hlam]
  · rw [stackAct_high p φA φB θ lam hi, view_lamp]

/-- The relators of `B` act on the visible value only. -/
theorem stackAct_bsRel (m i : ℕ) : stackAct p φA φB θ lam (bsRel m (i + p)) =
    lamp (φB (of 0)) θ lam (φB (bsRel m i)) := by
  have h : i + p + 1 = i + 1 + p := by omega
  simp only [bsRel, h, map_mul, map_inv, map_pow]
  rw [stackAct_high p φA φB θ lam (i := i + 1) (Nat.succ_pos i)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_add p, stackAct_low p φA φB θ lam le_rfl, lamp_conj hb hθ hlam]
    simp only [map_mul, map_inv]
  · rw [stackAct_high p φA φB θ lam hi]

theorem stackAct_bsRel_eq_self {m i : ℕ} {x : A × (S → B)}
    (h : φB (bsRel m i) (view (φB (of 0)) θ lam x) = view (φB (of 0)) θ lam x) :
    stackAct p φA φB θ lam (bsRel m (i + p)) x = x := by
  rw [stackAct_bsRel p φA φB θ lam hb hθ hlam]
  exact lamp_eq_self _ _ _ h

end Action

end HigmanSofic

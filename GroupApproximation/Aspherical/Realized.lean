import GroupApproximation.Aspherical.TowerAspherical

/-!
# Groups realized by finite aspherical graphs

A group `Γ` is *realized* by a finite graph if the complex of cliques is aspherical, and there are
group elements on the edges such that the transport is full and faithful, and every element belongs
to a closed walk at one vertex (`IsRealized`).  So the complex of cliques is a finite classifying
space of `Γ`, and one can read `Γ` off the edges.

* `isRealized_unit`: the trivial group, by a point.
* `isRealized_int`: the infinite cyclic group, by a circle with four edges.
* `IsRealized.hnn`: **if `Γ` is realized, and `a`, `b` in `Γ` have infinite order, then
  `⟨Γ, t | t * b = a * t⟩` is realized.**
* `IsRealized.congr`: isomorphic groups.

The graphs are explicit.  In the third statement the new graph contains the old one as a full
subgraph, see `grow_adj` and `grow_old`.
-/

namespace GroupApproximation.Aspherical

noncomputable section

/-! ## All elements have laps -/

namespace Lap

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}

/-- The walk that stays at `v₀`. -/
def rest₀ (γ : Voltage G Γ) (v₀ : V) : Lap γ v₀ 1 where
  walk _ := v₀
  len := 0
  start := rfl
  step _ := Or.inl rfl
  rest _ _ := rfl
  elt := rfl

/-- A product, with the first factor split off. -/
theorem upTo_head (χ : ℕ → Γ) (N : ℕ) : upTo χ (N + 1) = χ 0 * upTo (fun j ↦ χ (j + 1)) N := by
  induction N with
  | zero => rw [upTo_succ, upTo_zero, upTo_zero, one_mul, mul_one]
  | succ N ih => rw [upTo_succ, ih, upTo_succ, mul_assoc]

/-- The product along a walk that is run backwards. -/
theorem upTo_back (γ : Voltage G Γ) (w : ℕ → V) (hw : ∀ k, Close G (w k) (w (k + 1))) (N : ℕ) :
    upTo (fun k ↦ γ.g (w (N - k)) (w (N - (k + 1)))) N =
      (upTo (fun k ↦ γ.g (w k) (w (k + 1))) N)⁻¹ := by
  induction N with
  | zero => rw [upTo_zero, upTo_zero, inv_one]
  | succ N ih =>
    have e : ∀ j, N + 1 - (j + 1) = N - j := fun j ↦ by omega
    rw [upTo_head, upTo_succ, mul_inv_rev, ← ih]
    refine congrArg₂ (· * ·) ?_ (upTo_congr fun k _ ↦ ?_)
    · exact (congrArg₂ γ.g (congrArg w (Nat.sub_zero _)) (congrArg w (e 0))).trans
        (γ.g_symm (hw N))
    · exact congrArg₂ γ.g (congrArg w (e k)) (congrArg w (e (k + 1)))

theorem back_step (l : Lap γ v₀ a) (k : ℕ) :
    Close G (l.walk (l.len - k)) (l.walk (l.len - (k + 1))) := by
  rcases Nat.lt_or_ge k l.len with h | h
  · rw [show l.len - k = l.len - (k + 1) + 1 by omega]
    exact (l.step _).symm
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (show l.len ≤ k + 1 by omega)]
    exact Or.inl rfl

/-- **The walk back.** -/
def inv (l : Lap γ v₀ a) : Lap γ v₀ a⁻¹ where
  walk k := l.walk (l.len - k)
  len := l.len
  start := (congrArg l.walk (Nat.sub_zero _)).trans (l.rest l.len le_rfl)
  step := l.back_step
  rest _ h := (congrArg l.walk (Nat.sub_eq_zero_of_le h)).trans l.start
  elt := (upTo_back γ l.walk l.step l.len).trans (congrArg Inv.inv l.elt)

variable (γ v₀) in
/-- The elements that have laps. -/
def elements : Subgroup Γ where
  carrier := {a | Nonempty (Lap γ v₀ a)}
  mul_mem' := fun ⟨l⟩ ⟨l'⟩ ↦ ⟨l.mul l'⟩
  one_mem' := ⟨rest₀ γ v₀⟩
  inv_mem' := fun ⟨l⟩ ↦ ⟨l.inv⟩

end Lap

/-! ## Realized groups -/

/-- The complex of cliques of a finite graph is aspherical and has the fundamental group `Γ`, given
by elements on the edges.  Every element of `Γ` belongs to a closed walk at one vertex `v₀`. -/
def IsRealized (Γ : Type) [Group Γ] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (γ : Voltage G Γ) (v₀ : V),
    γ.transport.Full ∧ γ.transport.Faithful ∧ IsAsph (Realization G) ∧
      ∀ a, Nonempty (Lap γ v₀ a)

/-- **The HNN extension of a realized group over infinite cyclic subgroups is realized.** -/
theorem IsRealized.hnn {Γ : Type} [Group Γ] (h : IsRealized Γ) {a b : Γ}
    (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a)) :
    IsRealized (Letter hb ha) := by
  obtain ⟨V, _, _, G, γ, v₀, h₁, h₂, h₄, h₃⟩ := h
  obtain ⟨l⟩ := h₃ a
  obtain ⟨l'⟩ := h₃ b
  refine ⟨Grown l l', inferInstance, Classical.decEq _, grow l l', growVoltage l l' hb ha,
    growOld l l' v₀, grow_full l l' hb ha h₁ h₂, grow_faithful l l' hb ha h₁ h₂,
    grow_isAsph l l' hb ha h₁ h₂ h₄, fun c ↦ ?_⟩
  have e := letter_gen hb ha (Lap.elements (growVoltage l l' hb ha) (growOld l l' v₀))
    (fun g ↦ (h₃ g).elim fun k ↦ ⟨oldLap l l' hb ha k⟩) ⟨letterLap l l' hb ha⟩
  have k : c ∈ Lap.elements (growVoltage l l' hb ha) (growOld l l' v₀) := by
    rw [e]
    exact Subgroup.mem_top c
  exact k

/-! ### Isomorphic groups -/

section Iso

variable {V : Type} {G : SimpleGraph V} {Γ Γ' : Type} [Group Γ] [Group Γ'] (γ : Voltage G Γ)
  (e : Γ ≃* Γ')

theorem Voltage.full_map (h : γ.transport.Full) : (γ.map e.toMonoidHom).transport.Full := by
  intro x y g
  obtain ⟨p, hp⟩ := h x y (e.symm g)
  refine ⟨p, ?_⟩
  rw [γ.transport_map]
  change e (γ.transport.hol p) = g
  rw [hp, e.apply_symm_apply]

theorem Voltage.faithful_map (h : γ.transport.Faithful) :
    (γ.map e.toMonoidHom).transport.Faithful := by
  intro x p hp
  rw [γ.transport_map] at hp
  exact h x p ((map_eq_one_iff e e.injective).1 hp)

end Iso

/-- A group isomorphic to a realized group is realized. -/
theorem IsRealized.congr {Γ Γ' : Type} [Group Γ] [Group Γ'] (h : IsRealized Γ) (e : Γ ≃* Γ') :
    IsRealized Γ' := by
  obtain ⟨V, _, _, G, γ, v₀, h₁, h₂, h₄, h₃⟩ := h
  refine ⟨V, inferInstance, inferInstance, G, γ.map e.toMonoidHom, v₀, γ.full_map e h₁,
    γ.faithful_map e h₂, h₄, fun a ↦ ?_⟩
  obtain ⟨l⟩ := h₃ (e.symm a)
  have k : Lap (γ.map e.toMonoidHom) v₀ (e.toMonoidHom (e.symm a)) :=
    l.map id e.toMonoidHom (fun _ _ k ↦ k) fun _ _ ↦ rfl
  exact ⟨k.cast (e.apply_symm_apply a)⟩

/-! ## A point and a circle -/

/-- The trivial group is realized by a point. -/
theorem isRealized_unit : IsRealized Unit :=
  ⟨Fin 1, inferInstance, inferInstance, chain 1, oneVoltage (chain 1) Unit, 0, (chain_spec 0).1,
    (chain_spec 0).2.1, (chain_spec 0).2.2, fun _ ↦ ⟨Lap.rest₀ _ _⟩⟩

/-- The lap around the circle with four edges. -/
def circleLap : Lap (necklaceVoltage (le_refl 4)) 0 (Multiplicative.ofAdd 1) := by
  have a : ∀ {u v : Fin 4}, (chain 4).Adj u v → Close (necklace 4) u v := fun k ↦
    Or.inr ((necklaceSeam (le_refl 4)).adj_iff.2 (Or.inl k))
  have k₁ : (chain 4).Adj 0 1 := chain_adj.2 (Or.inl rfl)
  have k₂ : (chain 4).Adj 1 2 := chain_adj.2 (Or.inl rfl)
  have k₃ : (chain 4).Adj 2 3 := chain_adj.2 (Or.inl rfl)
  have k₄ : lastStep 4 3 0 := ⟨rfl, rfl⟩
  refine (Lap.square (necklaceVoltage (le_refl 4)) (a k₁) (a k₂) (a k₃)
    (Or.inr ((necklaceSeam (le_refl 4)).adj_iff.2 (Or.inr (Or.inl k₄))))).cast ?_
  have e₁ : (necklaceVoltage (le_refl 4)).g 0 1 = 1 := (necklaceSeam (le_refl 4)).val_old k₁
  have e₂ : (necklaceVoltage (le_refl 4)).g 1 2 = 1 := (necklaceSeam (le_refl 4)).val_old k₂
  have e₃ : (necklaceVoltage (le_refl 4)).g 2 3 = 1 := (necklaceSeam (le_refl 4)).val_old k₃
  have e₄ : (necklaceVoltage (le_refl 4)).g 3 0 = Multiplicative.ofAdd 1 :=
    (necklaceSeam (le_refl 4)).val_new k₄
  rw [e₁, e₂, e₃, e₄, one_mul, one_mul, one_mul]

/-- **The infinite cyclic group is realized** by a circle with four edges. -/
theorem isRealized_int : IsRealized (Multiplicative ℤ) := by
  obtain ⟨h₁, h₂, h₃⟩ := necklace_spec (le_refl 4)
  refine ⟨Fin 4, inferInstance, inferInstance, necklace 4, necklaceVoltage (le_refl 4), 0, h₁, h₂,
    h₃, fun a ↦ ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) ∈ Lap.elements (necklaceVoltage (le_refl 4)) 0 :=
    ⟨circleLap⟩
  have e := (Lap.elements (necklaceVoltage (le_refl 4)) 0).zpow_mem h a.toAdd
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at e
  exact e

end

end GroupApproximation.Aspherical

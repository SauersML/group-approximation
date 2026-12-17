import GroupApproximation.Aspherical.Interface
import GroupApproximation.Aspherical.Realized

/-!
# The finite complex of the row

`Interface.lean` asks for a finite graph whose complex of cliques is aspherical with a given group
`Γ` (`Voltage.IsUniversal`), and in it a full subcomplex that is aspherical with a given subgroup
(`Voltage.IsSub`).

* `grow_isUniversal`, `grow_isSub`: one step of the tower of `Loops.lean` gives both, for
  `⟨Γ, t | t * b = a * t⟩` and the subgroup `Γ`, where `a` and `b` have infinite order.
* `IsRealized.exists_sub`: so if `Γ` is realized by a finite aspherical graph, then the HNN
  extension over infinite cyclic subgroups is realized together with its subgroup `Γ`.
* `RowA = ⟨x, y | y₁ * y * y₁⁻¹ = y ^ 2⟩` with `y₁ = x * y * x⁻¹`, and
  `RowG = ⟨RowA, s | s * x * s⁻¹ = y⟩`.  Both are towers over `ℤ`.  `exists_rowGraph`: **the graph
  half of Part B**, for the group `RowG` and the subgroup `RowA`.
  `RowA` is Baumslag's one-relator group (J. Austral. Math. Soc. 10 (1969), 497-498), also called
  the Baumslag-Gersten group.

That `RowG` is a row (`IsRow` in `RowDef.lean`) is not proved here, but in `RowIso.lean`.
-/

namespace GroupApproximation.Aspherical

noncomputable section

/-! ## One step of the tower, in the language of the interface -/

section Step

variable {Γ : Type} [Group Γ]

/-- A graph that folds onto a graph with an aspherical complex and the group `Γ` is another one. -/
theorem IsFold.isUniversal {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {H : SimpleGraph U} {G : SimpleGraph V} {ι : V → U} {r : U → V} (hf : IsFold H G ι r)
    {γ : Voltage G Γ} (h : γ.IsUniversal) : (γ.pull hf.back).IsUniversal :=
  ⟨hf.full h.full, hf.faithful h.full h.faithful, hf.isAsph h.asph⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {γ : Voltage G Γ} {v₀ : V}
  {a b : Γ} (l : Lap γ v₀ a) (l' : Lap γ v₀ b) (hb : Function.Injective (zpowersHom Γ b))
  (ha : Function.Injective (zpowersHom Γ a))

theorem grow_isUniversal (h : γ.IsUniversal) : (growVoltage l l' hb ha).IsUniversal :=
  ⟨grow_full l l' hb ha h.full h.faithful, grow_faithful l l' hb ha h.full h.faithful,
    grow_isAsph l l' hb ha h.full h.faithful h.asph⟩

/-- **The old graph is the subcomplex for the old group.** -/
theorem grow_isSub (h : γ.IsUniversal) : (growVoltage l l' hb ha).IsSub
    (HNNExtension.of : Γ →* Letter hb ha).range (Set.range (growOld l l')) := by
  classical
  have hr : ∀ u : Set.range (growOld l l'), ∃ v, growOld l l' v = u.1 := fun u ↦ u.2
  choose r hr using hr
  have hf : IsFold ((grow l l').induce (Set.range (growOld l l'))) G
      (fun v ↦ ⟨growOld l l' v, v, rfl⟩) r :=
    { retract := fun v ↦ growOld_injective l l' (hr _)
      incl := fun _ _ k ↦ by
        rcases k with e | k
        · exact Or.inl (Subtype.ext (congrArg (growOld l l') e))
        · exact Or.inr ((grow_adj l l' hb ha).2 k)
      back := fun u u' k ↦ k.imp (congrArg r) fun k ↦
        (grow_adj l l' hb ha).1 ((congrArg₂ (grow l l').Adj (hr u) (hr u')).mpr k)
      near := fun u u' k ↦ (congrArg (Close _ u) (Subtype.ext (hr u'))).mpr k }
  let e := MonoidHom.ofInjective (f := (HNNExtension.of : Γ →* Letter hb ha))
    (HNNExtension.of_injective _)
  refine ⟨⟨_, v₀, rfl⟩, (γ.map e.toMonoidHom).pull hf.back, fun y z _ ↦ ?_, ?_⟩
  · exact (grow_old l l' hb ha _ _).symm.trans
      (congrArg₂ (growVoltage l l' hb ha).g (hr y) (hr z))
  · exact hf.isUniversal ⟨γ.full_map e h.full, γ.faithful_map e h.faithful, h.asph⟩

end Step

/-- **An HNN extension over infinite cyclic subgroups of a realized group is realized, together with
the group itself.** -/
theorem IsRealized.exists_sub {Γ : Type} [Group Γ] (h : IsRealized Γ) {a b : Γ}
    (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (G : SimpleGraph V)
      (γ : Voltage G (Letter hb ha)) (V₁ : Set V),
      γ.IsUniversal ∧ γ.IsSub (HNNExtension.of : Γ →* Letter hb ha).range V₁ := by
  obtain ⟨V, _, _, G, γ, v₀, h₁, h₂, h₄, h₃⟩ := h
  obtain ⟨l⟩ := h₃ a
  obtain ⟨l'⟩ := h₃ b
  have hu : γ.IsUniversal := ⟨h₁, h₂, h₄⟩
  exact ⟨Grown l l', inferInstance, Classical.decEq _, ⟨growOld l l' v₀⟩, grow l l',
    growVoltage l l' hb ha, Set.range (growOld l l'), grow_isUniversal l l' hb ha hu,
    grow_isSub l l' hb ha hu⟩

/-! ## The groups of the row -/

/-- A nonzero integer has infinite order. -/
theorem zpowers_int {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd k)) := by
  intro m n e
  rw [zpowersHom_apply, zpowersHom_apply, ← ofAdd_zsmul, ← ofAdd_zsmul, smul_eq_mul,
    smul_eq_mul] at e
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ hk (Multiplicative.ofAdd.injective e))

/-- `⟨y, y₁ | y₁ * y * y₁⁻¹ = y ^ 2⟩` -/
abbrev RowB : Type :=
  Letter (zpowers_int one_ne_zero) (zpowers_int two_ne_zero)

/-- The generator `y` in `RowB`. -/
def rowY : RowB := HNNExtension.of (Multiplicative.ofAdd 1)

theorem rowY_order : Function.Injective (zpowersHom RowB rowY) :=
  zpowers_of (HNNExtension.of_injective _) (zpowers_int one_ne_zero)

/-- `⟨x, y | y₁ * y * y₁⁻¹ = y ^ 2⟩` with `y₁ = x * y * x⁻¹` -/
abbrev RowA : Type :=
  Letter rowY_order (zpowers_t (zpowers_int one_ne_zero) (zpowers_int two_ne_zero))

/-- `⟨RowA, s | s * x * s⁻¹ = y⟩` -/
abbrev RowG : Type :=
  Letter (zpowers_t rowY_order (zpowers_t (zpowers_int one_ne_zero) (zpowers_int two_ne_zero)))
    (zpowers_of (ι := (HNNExtension.of : RowB →* RowA)) (HNNExtension.of_injective _) rowY_order)

/-- **The graph half of Part B**: a finite graph whose complex is aspherical with the group `RowG`,
and in it a full subcomplex that is aspherical with the group `RowA`. -/
theorem exists_rowGraph : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (G : SimpleGraph V) (γ : Voltage G RowG) (V₁ : Set V),
    γ.IsUniversal ∧ γ.IsSub (HNNExtension.of : RowA →* RowG).range V₁ := by
  have h₁ : IsRealized RowB := isRealized_int.hnn _ _
  have h₂ : IsRealized RowA := h₁.hnn _ _
  exact h₂.exists_sub _ _

end

end GroupApproximation.Aspherical

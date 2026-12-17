import GroupApproximation.Aspherical.RowGraph
import GroupApproximation.Aspherical.RowGroup
import GroupApproximation.Aspherical.RowStep

/-!
# A finite complex with a row of groups

`RowGraph.lean` has a finite graph whose complex is aspherical with the group `RowG`, and in it a
full subcomplex that is aspherical with the group `RowA`.  `RowGroup.lean` shows that the group `Gam`
with its subgroup `rA` is a row.  Both are towers of HNN extensions over infinite cyclic groups, and
here they are identified.

* `exists_equiv_hnn`: two HNN extensions over infinite cyclic groups with the same relation are
  isomorphic; the letter goes to the letter or to its inverse.
* `exists_rowGraph_isRow`: **Part B**: a finite graph with an aspherical complex, a full aspherical
  subcomplex, and a map to `ℤ`, such that the two groups form a row.
-/

namespace GroupApproximation.Aspherical

noncomputable section

section Letter

variable {Γ H : Type} [Group Γ] [Group H] {a b : Γ}

/-- The relation of `Letter`, for the generators. -/
theorem letter_rel_one (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) :
    SemiconjBy (HNNExtension.t : Letter hb ha) (HNNExtension.of b) (HNNExtension.of a) := by
  have h := letter_rel hb ha (Multiplicative.ofAdd 1)
  rwa [zpowersHom_one, zpowersHom_one] at h

/-- The relation of `Hnn`. -/
theorem hnn_rel_one {c d : H} (hc : RowGroup.Inf c) (hd : RowGroup.Inf d) :
    SemiconjBy (HNNExtension.t : RowGroup.Hnn hc hd) (HNNExtension.of c) (HNNExtension.of d) :=
  mul_inv_eq_iff_eq_mul.1 (RowGroup.hnn_rel hc hd)

/-- **Two extensions with the same relation are isomorphic.**  Here `s` and `s'` are the letters, or
the inverses of the letters. -/
theorem exists_equiv_hnn (e : Γ ≃* H) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) {c d : H} (hc : RowGroup.Inf c) (hd : RowGroup.Inf d)
    {s : RowGroup.Hnn hc hd} {s' : Letter hb ha}
    (hs : SemiconjBy s (HNNExtension.of (e b)) (HNNExtension.of (e a)))
    (hs' : SemiconjBy s' (HNNExtension.of (e.symm c)) (HNNExtension.of (e.symm d)))
    (h : s = HNNExtension.t ∧ s' = HNNExtension.t ∨
      s = HNNExtension.t⁻¹ ∧ s' = HNNExtension.t⁻¹) :
    ∃ E : Letter hb ha ≃* RowGroup.Hnn hc hd,
      (∀ g, E (HNNExtension.of g) = HNNExtension.of (e g)) ∧ E HNNExtension.t = s := by
  let i : Γ →* RowGroup.Hnn hc hd :=
    (HNNExtension.of : H →* RowGroup.Hnn hc hd).comp e.toMonoidHom
  let i' : H →* Letter hb ha := (HNNExtension.of : Γ →* Letter hb ha).comp e.symm.toMonoidHom
  have h1 : ∀ x : Multiplicative ℤ, i (zpowersHom Γ a x) * s = s * i (zpowersHom Γ b x) :=
    fun x ↦ by
      have h2 : SemiconjBy s (i b) (i a) := hs
      rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow]
      exact (h2.zpow_right (Multiplicative.toAdd x)).eq.symm
  obtain ⟨F, hF, hFt⟩ := letter_lift hb ha i s h1
  have hF' : ∀ g, F (HNNExtension.of g) = HNNExtension.of (e g) := fun g ↦
    DFunLike.congr_fun hF g
  let K : RowGroup.Hnn hc hd →* Letter hb ha := RowGroup.hnnLift hc hd i' s' hs'
  have hK : ∀ g, K (HNNExtension.of g) = HNNExtension.of (e.symm g) := fun g ↦
    RowGroup.hnnLift_of hc hd i' s' hs' g
  have hKt : K HNNExtension.t = s' := RowGroup.hnnLift_t hc hd i' s' hs'
  have k1 : K.comp F = MonoidHom.id _ := by
    refine HNNExtension.hom_ext (MonoidHom.ext fun g ↦ ?_) ?_
    · change K (F (HNNExtension.of g)) = HNNExtension.of g
      rw [hF', hK, MulEquiv.symm_apply_apply]
    · change K (F HNNExtension.t) = HNNExtension.t
      rw [hFt]
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, hKt, e2]
      · rw [e1, map_inv, hKt, e2, inv_inv]
  have k2 : F.comp K = MonoidHom.id _ := by
    refine HNNExtension.hom_ext (MonoidHom.ext fun g ↦ ?_) ?_
    · change F (K (HNNExtension.of g)) = HNNExtension.of g
      rw [hK, hF', MulEquiv.apply_symm_apply]
    · change F (K HNNExtension.t) = HNNExtension.t
      rw [hKt]
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2, hFt, e1]
      · rw [e2, map_inv, hFt, e1, inv_inv]
  exact ⟨F.toMulEquiv K k1 k2, hF', hFt⟩

/-- The letter goes to the letter. -/
theorem exists_equiv_hnn_pos (e : Γ ≃* H) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) {c d : H} (hc : RowGroup.Inf c) (hd : RowGroup.Inf d)
    (h1 : e b = c) (h2 : e a = d) :
    ∃ E : Letter hb ha ≃* RowGroup.Hnn hc hd,
      (∀ g, E (HNNExtension.of g) = HNNExtension.of (e g)) ∧ E HNNExtension.t = HNNExtension.t := by
  refine exists_equiv_hnn e hb ha hc hd (s' := HNNExtension.t) ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · rw [h1, h2]
    exact hnn_rel_one hc hd
  · rw [← h1, ← h2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    exact letter_rel_one hb ha

/-- The letter goes to the inverse of the letter. -/
theorem exists_equiv_hnn_neg (e : Γ ≃* H) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) {c d : H} (hc : RowGroup.Inf c) (hd : RowGroup.Inf d)
    (h1 : e b = d) (h2 : e a = c) :
    ∃ E : Letter hb ha ≃* RowGroup.Hnn hc hd,
      (∀ g, E (HNNExtension.of g) = HNNExtension.of (e g)) ∧
        E HNNExtension.t = HNNExtension.t⁻¹ := by
  refine exists_equiv_hnn e hb ha hc hd (s' := HNNExtension.t⁻¹) ?_ ?_ (Or.inr ⟨rfl, rfl⟩)
  · rw [h1, h2]
    exact (hnn_rel_one hc hd).inv_symm_left
  · rw [← h1, ← h2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    exact (letter_rel_one hb ha).inv_symm_left

/-- One floor of the tower: an isomorphism of the groups below that takes the two elements to the two
elements gives one of the extensions. -/
theorem exists_floor (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a))
    {c d : H} (hc : RowGroup.Inf c) (hd : RowGroup.Inf d) (h : ∃ e : Γ ≃* H, e a = d ∧ e b = c) :
    ∃ (E : Letter hb ha ≃* RowGroup.Hnn hc hd) (e : Γ ≃* H),
      ∀ g, E (HNNExtension.of g) = HNNExtension.of (e g) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨E, h3, -⟩ := exists_equiv_hnn_pos e hb ha hc hd h2 h1
  exact ⟨E, e, h3⟩

end Letter

/-- Isomorphic pairs of groups: if one of them is a row, then so is the other. -/
theorem isRow_of_equiv {P Q R S : Type} [Group P] [Group Q] [Group R] [Group S] (E : P ≃* Q) (e : R ≃* S)
    {i : R →* P} {j : S →* Q} (h : ∀ a, E (i a) = j (e a)) {l : Q →* Multiplicative ℤ}
    (hr : IsRow l j.range) : IsRow (l.comp E.toMonoidHom) i.range := by
  have hA : j.range.map E.symm.toMonoidHom = i.range := by
    ext g
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨e.symm a, ?_⟩
      change i (e.symm a) = E.symm (j a)
      rw [MulEquiv.eq_symm_apply, h, MulEquiv.apply_symm_apply]
    · rintro ⟨a, rfl⟩
      refine ⟨j (e a), ⟨e a, rfl⟩, ?_⟩
      change E.symm (j (e a)) = i a
      rw [MulEquiv.symm_apply_eq, h]
  rw [← hA]
  exact RowStep.isRow_map E.symm (fun g ↦ congrArg l (MulEquiv.apply_symm_apply E g)) hr

/-- `RowB` is `⟨u, z | z u z⁻¹ = u²⟩`. -/
theorem exists_rowB : ∃ E : RowB ≃* RowGroup.D, E rowY = RowGroup.u ∧ E HNNExtension.t = RowGroup.z := by
  obtain ⟨E, h1, h2⟩ := exists_equiv_hnn_pos (MulEquiv.refl (Multiplicative ℤ))
    (zpowers_int one_ne_zero) (zpowers_int two_ne_zero) RowGroup.inf_ofAdd_one RowGroup.inf_two rfl rfl
  exact ⟨E, h1 _, h2⟩

/-- `RowA` is the group `A` of `RowGroup.lean`. -/
theorem exists_rowA : ∃ E : RowA ≃* RowGroup.A,
    E (HNNExtension.of rowY) = RowGroup.y ∧ E HNNExtension.t = RowGroup.x := by
  obtain ⟨E₀, h1, h2⟩ := exists_rowB
  obtain ⟨E, h3, h4⟩ := exists_equiv_hnn_neg E₀ rowY_order
    (zpowers_t (zpowers_int one_ne_zero) (zpowers_int two_ne_zero)) RowGroup.inf_z RowGroup.inf_u h1 h2
  refine ⟨E, ?_, h4⟩
  rw [h3, h1]
  rfl

/-- `RowG` is the group `Gam` of `RowGroup.lean`, and the subgroup `RowA` is `rA`. -/
theorem exists_rowG : ∃ (E : RowG ≃* RowGroup.Gam) (e : RowA ≃* RowGroup.A),
    ∀ a, E (HNNExtension.of a) = RowGroup.inA (e a) :=
  exists_floor (Γ := RowA) (H := RowGroup.A) _ _ RowGroup.inf_x RowGroup.inf_y exists_rowA

/-- **Part B: a finite aspherical complex and a full aspherical subcomplex whose groups form a
row.** -/
theorem exists_rowGraph_isRow : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (G : SimpleGraph V) (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)
    (A : Subgroup Γ) (V₁ : Set V), γ.IsUniversal ∧ γ.IsSub A V₁ ∧ IsRow l A := by
  obtain ⟨V, i₁, i₂, i₃, G, γ, V₁, hu, hs⟩ := exists_rowGraph
  obtain ⟨E, e, h⟩ := exists_rowG
  haveI : Countable RowGroup.Gam := RowGroup.countable_hnn _ _
  exact ⟨V, i₁, i₂, i₃, G, RowG, inferInstance, Countable.of_equiv _ E.symm.toEquiv, γ,
    RowGroup.l.comp E.toMonoidHom, _, V₁, hu, hs, isRow_of_equiv E e h RowGroup.isRow⟩

end

end GroupApproximation.Aspherical

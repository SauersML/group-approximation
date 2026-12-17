import GroupApproximation.Aspherical.Interface
import GroupApproximation.Aspherical.Link
import GroupApproximation.Aspherical.WReflect

/-!
# Part F: `W` is compact, its reflected space has charts, and mirrors that meet are comparable

* `goodLinks`: for a clique `C` of `G` that is not empty, `2 |C| ≤ |I|`, and the points of the cone over the sphere with
  all pairs of `C` in the middle form a space `ℝ^(|I| - 2 |C|)`. This comes from the links of the fan (`Link.lean`).
* `partF`: the three statements. Nothing is assumed.
-/

namespace GroupApproximation.Aspherical

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) {C : Finset V}

/-- With the pairs of a clique in the middle a point of the link becomes a point of the core. -/
theorem flat_mem_core_of_link (hC : G.IsClique (C : Set V)) {x : S.U → ℝ} (hx : x ∈ S.linkCone (C : Set V)) :
    S.flat C (1 / 2) x ∈ S.Core C := by
  have aux : ∀ y ∈ C, ∀ b v, v ≠ S.ι (y, b) → ¬ S.H.Adj (S.ι (y, b)) v → S.flat C (1 / 2) x v = 0 := by
    intro y hy b v hne hadj
    by_cases h : ∃ y' ∈ C, ∃ b', S.ι (y', b') = v
    · obtain ⟨y', hy', b', rfl⟩ := h
      refine absurd ((S.full (y, b) (y', b')).2 ⟨fun h => hne (by rw [h]), ?_⟩) hadj
      by_cases h1 : y = y'
      · exact Or.inl h1
      · exact Or.inr (hC hy hy' h1)
    · rw [S.flat_other C _ x h]
      by_contra h1
      exact hadj ((hx.2 y hy b).2 v h1)
  refine ⟨⟨fun v => ?_, fun v w hvw hadj => ?_⟩, fun y hy β => S.flat_pair C _ x hy β⟩
  · by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · obtain ⟨y, hy, b, rfl⟩ := h
      rw [S.flat_pair C _ x hy b]
      norm_num
    · rw [S.flat_other C _ x h]
      exact hx.1.1 v
  · by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · obtain ⟨y, hy, b, rfl⟩ := h
      exact Or.inr (aux y hy b w hvw.symm hadj)
    by_cases h' : ∃ y ∈ C, ∃ b, S.ι (y, b) = w
    · obtain ⟨y, hy, b, rfl⟩ := h'
      exact Or.inl (aux y hy b v hvw fun h1 => hadj h1.symm)
    · rw [S.flat_other C _ x h, S.flat_other C _ x h']
      exact hx.1.2 v w hvw hadj

/-- And back. -/
theorem flat_mem_link {x : S.U → ℝ} (hx : x ∈ S.Core C) : S.flat C 0 x ∈ S.linkCone (C : Set V) := by
  have t : ∀ v, x v = 0 → S.flat C 0 x v = 0 := by
    intro v hv
    by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · exact if_pos h
    · rw [S.flat_other C _ x h, hv]
  refine ⟨⟨fun v => ?_, fun v w hvw hadj => (hx.1.2 v w hvw hadj).imp (t v) (t w)⟩, fun y hy b =>
    ⟨S.flat_pair C _ x hy b, fun v hv => ?_⟩⟩
  · by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · exact (if_pos h : S.flat C 0 x v = 0).ge
    · rw [S.flat_other C _ x h]
      exact hx.1.1 v
  · have h : ¬ ∃ y' ∈ C, ∃ b', S.ι (y', b') = v := fun h => hv (if_pos h)
    rw [S.flat_other C _ x h] at hv
    by_contra hadj
    rcases hx.1.2 (S.ι (y, b)) v (fun h1 => h ⟨y, hy, b, h1⟩) hadj with h1 | h1
    · rw [hx.2 y hy b] at h1
      norm_num at h1
    · exact hv h1

/-- The core of a clique is the cone on its link. -/
def coreHomeo (hC : G.IsClique (C : Set V)) : S.Core C ≃ₜ S.linkCone (C : Set V) where
  toFun x := ⟨S.flat C 0 x.1, S.flat_mem_link x.2⟩
  invFun x := ⟨S.flat C (1 / 2) x.1, S.flat_mem_core_of_link hC x.2⟩
  left_inv x := by
    refine Subtype.ext (funext fun v => ?_)
    show S.flat C (1 / 2) (S.flat C 0 x.1) v = x.1 v
    by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · obtain ⟨y, hy, b, rfl⟩ := h
      rw [S.flat_pair C _ _ hy b, x.2.2 y hy b]
    · rw [S.flat_other C _ _ h, S.flat_other C _ _ h]
  right_inv x := by
    refine Subtype.ext (funext fun v => ?_)
    show S.flat C 0 (S.flat C (1 / 2) x.1) v = x.1 v
    by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · obtain ⟨y, hy, b, rfl⟩ := h
      rw [S.flat_pair C _ _ hy b, (x.2.2 y hy b).1]
    · rw [S.flat_other C _ _ h, S.flat_other C _ _ h]
  continuous_toFun := ((S.continuous_flat C 0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((S.continuous_flat C (1 / 2)).comp continuous_subtype_val).subtype_mk _

/-- **What part F needs to know about the space of the fan.** -/
theorem goodLinks [Fintype I] : S.GoodLinks := by
  intro C _ hC
  have hb : LinearIndependent ℝ fun e => S.w (pv S C e) := by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    refine (eq_of_toFan (S := S) hC zero_mem_link zero_mem_link (a := a) ?_).2
    rw [ha, add_zero]
  have h1 := hb.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Module.finrank_fintype_fun_eq_card] at h1
  obtain ⟨e, _⟩ := statementLink V I G S C hC
  exact ⟨by omega, ⟨(S.coreHomeo hC).trans e⟩⟩

variable [Fintype V] [DecidableEq V] [Nonempty V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- **Part F.** `W` is compact, the space reflected in the mirrors of `W` has charts to `ℝ^n`, and mirrors that meet belong
to comparable cells. -/
theorem partF [Fintype I] : IsCompact (S.W γ l) ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin S.dim))
      (Reflect fun (r : S.Mirror γ l) (x : S.W γ l) => S.mir r.1 x)) ∧
    ∀ (r r' : S.Mirror γ l) (x : S.W γ l), S.mir r.1 x = 0 → S.mir r'.1 x = 0 → r.1 ≤ r'.1 ∨ r'.1 ≤ r.1 :=
  ⟨S.isCompact_W γ l, (S.locEuc_reflect γ l S.goodLinks).charted, fun _ _ x h h' =>
    HalfCube.comparable x.2.1.1.1.1 (S.norm_le_one x.2.1.1) h h'⟩

end Sphere

/-- **Part F**, in the form of `Interface.lean`. -/
theorem statementF : StatementF := by
  intro V _ _ _ G I Γ _ _ S γ l
  exact S.partF γ l

end

end GroupApproximation.Aspherical

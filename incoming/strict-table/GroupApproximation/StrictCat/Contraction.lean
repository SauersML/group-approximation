import GroupApproximation.StrictCat.Acyclic

set_option autoImplicit false

/-!
# A contraction modulo 2 shows that a complex is acyclic
-/

namespace Simpson.DirCx

/-- `H` is a contraction of `K` modulo 2 onto the point `v`. For a finite `K` this is a table. -/
def Contracts (K : DirCx) (H : K.B → K.B → ZMod 2) (v : K.B) : Prop :=
  ∀ b x, (if b = x then (1 : ZMod 2) else 0) =
    ∑ a, (K.d b a : ZMod 2) * H a x + ∑ e, H b e * (K.d e x : ZMod 2) +
      if K.dim b = 0 ∧ x = v then 1 else 0

theorem Contracts.acyclic {K : DirCx} {H : K.B → K.B → ZMod 2} {v : K.B} (h : K.Contracts H v) :
    K.Acyclic := by
  refine ⟨⟨v⟩, fun c hc => ⟨fun a => ∑ x, H a x * c x, c v, fun b => ?_⟩⟩
  have h₁ : c b = ∑ x, (if b = x then (1 : ZMod 2) else 0) * c x := by
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl, one_mul]
    · intro x _ hx
      rw [if_neg fun h => hx h.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h₂ (x : K.B) : (if b = x then (1 : ZMod 2) else 0) * c x =
      ∑ a, (K.d b a : ZMod 2) * (H a x * c x) + ∑ e, H b e * ((K.d e x : ZMod 2) * c x) +
        (if K.dim b = 0 ∧ x = v then 1 else 0) * c x := by
    rw [h b x, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [mul_assoc]
  have h₃ : ∑ x, ∑ a, (K.d b a : ZMod 2) * (H a x * c x) =
      ∑ a, (K.d b a : ZMod 2) * ∑ x, H a x * c x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have h₄ : ∑ x, ∑ e, H b e * ((K.d e x : ZMod 2) * c x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, hc e, mul_zero]
  have h₅ : ∑ x, (if K.dim b = 0 ∧ x = v then (1 : ZMod 2) else 0) * c x =
      if K.dim b = 0 then c v else 0 := by
    by_cases hb : K.dim b = 0
    · rw [if_pos hb, Finset.sum_eq_single v]
      · rw [if_pos ⟨hb, rfl⟩, one_mul]
      · intro x _ hx
        rw [if_neg fun h => hx h.2, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun x _ => by rw [if_neg fun h => hb h.1, zero_mul]
  refine h₁.trans ?_
  rw [Finset.sum_congr rfl fun x _ => h₂ x, Finset.sum_add_distrib, Finset.sum_add_distrib, h₃, h₄,
    h₅, add_zero]

end Simpson.DirCx

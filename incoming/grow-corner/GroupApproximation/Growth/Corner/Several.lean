import GroupApproximation.Growth.Corner.Ends

/-!
# Several times: the cost of a product along the path

If every function of a list of functions and times is cheap at its time, then so is the function of
the start that `chain` makes of them: its cost is at most the sum of the costs (`forward`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth

namespace Corner

variable {N m : ℕ} {a b c k t : ℝ} {K : ℝ≥0∞}

/-- Every function of the list has values in `[0, 1]` and costs at most `K` at its time. -/
def Cheap (N : ℕ) (a b : ℝ) (K : ℝ≥0∞) : ℝ → List ((Front → ℝ) × ℝ) → (Front → ℝ) → Prop
  | s, [], G => InUnit G ∧ cost N a b s G ≤ K
  | s, (F, t) :: l, G => (InUnit F ∧ cost N a b s F ≤ K) ∧ 0 ≤ t ∧ Cheap N a b K (s + t) l G

theorem forward (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) {G : Front → ℝ} :
    ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ), Cheap N a b K s l G →
      InUnit (chain (grow N m a b c k) l G) ∧
        cost N a b s (chain (grow N m a b c k) l G) ≤ ((l.length + 1 : ℕ) : ℝ≥0∞) * K
  | [], s, h => by
    rw [List.length_nil, zero_add, Nat.cast_one, one_mul]
    exact h
  | (F, t) :: l, s, h => by
    obtain ⟨⟨hF, hK⟩, ht, h1⟩ := h
    obtain ⟨hV, hC⟩ := forward adj hN hc hk l (s + t) h1
    have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
    have hS := hV.semi hR ht
    refine ⟨hF.mul hS, ?_⟩
    have e : (((((F, t) :: l).length + 1 : ℕ) : ℝ≥0∞)) * K =
        K + ((l.length + 1 : ℕ) : ℝ≥0∞) * K := by
      rw [List.length_cons, Nat.cast_add (l.length + 1) 1, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [e]
    exact (cost_mul_le N a b s hF hS).trans
      (add_le_add hK ((cost_semi_le adj hN hc hk ht s hV).trans hC))

theorem isTest_inUnit {A : Finset ℤ} {z L : ℝ} {F : Front → ℝ} (hF : IsTest A z L F) : InUnit F :=
  fun h ↦ ⟨hF.nonneg h, hF.le_one h⟩

end Corner

end GroupApproximation.Growth

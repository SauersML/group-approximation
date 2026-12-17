import GroupApproximation.TwoTapes.Crew.Child

/-!
# The family tree

Let `X₀` be a list that has the same form as its child.  Its members have parents, these have parents again, and so on.  We
follow the tree for `k` steps: start with `X₀`, take the child, then the child of the child, and so on, `k` times.  All these
lists have the same form.  In the last one a member has a generation `t < k`, if its family tree ends in time, and otherwise
the label `k`, which means "not known".

`exists_family` says that this list and its child have the same form in each generation `t < k`, and that the members with an
unknown origin are rare: with the weight `(1 - η)⁻ᵏ` they are still honest.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- The weight `1` is honest for a full list. -/
theorem honest_one {d : ℕ} {κ : Type*} [Fintype κ] {X : κ → Mat d} (hX : Bdd X) : Honest X fun _ => 1 := fun r => by
  calc ∑ i, 1 * hit (X i) r ≤ ∑ i, msq (X i) * msq r := Finset.sum_le_sum fun i _ => by
        rw [one_mul]
        exact hit_le _ _
    _ = lsq X * msq r := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * msq r := mul_le_mul_of_nonneg_right hX.lsq_le (msq_nonneg r)
    _ = msq r := one_mul _

theorem nd_or (b : Bool) (k : Fin 4) : nd1 b k = true ∨ nd2 b k = true := by
  cases b
  · exact Or.inl (Bool.or_true _)
  · exact Or.inr (Bool.or_true _)

/-- If a child is in the generation `k + 1`, and no parent comes later than `k`, then some parent is in the generation `k`. -/
theorem parent_of_blab {κ : Type*} {l : κ → ℕ} {k : ℕ} (hl : ∀ i, l i ≤ k) {b : Bool} {c : Fin 4} {i j : κ}
    (h : blab l (b, (c, (i, j))) = k + 1) : (nd1 b c = true ∧ l i = k) ∨ (nd2 b c = true ∧ l j = k) := by
  have h1 : max (cond (nd1 b c) (l i) 0) (cond (nd2 b c) (l j) 0) = k := Nat.succ.inj h
  have hi := hl i
  have hj := hl j
  have h2 := nd_or b c
  cases h3 : nd1 b c
  · cases h4 : nd2 b c
    · rw [h3, h4] at h2
      exact absurd (h2.elim id id) Bool.false_ne_true
    · rw [h3, h4] at h1
      have h5 : max 0 (l j) = k := h1
      rw [Nat.zero_max] at h5
      exact Or.inr ⟨rfl, h5⟩
  · cases h4 : nd2 b c
    · rw [h3, h4] at h1
      have h5 : max (l i) 0 = k := h1
      rw [Nat.max_zero] at h5
      exact Or.inl ⟨rfl, h5⟩
    · rw [h3, h4] at h1
      have h5 : max (l i) (l j) = k := h1
      rcases max_choice (l i) (l j) with h6 | h6
      · exact Or.inl ⟨rfl, h6.symm.trans h5⟩
      · exact Or.inr ⟨rfl, h6.symm.trans h5⟩

theorem cond_nonneg (c : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cond c x 0 := by
  cases c
  · exact le_rfl
  · exact hx

namespace CrewRooms

variable {S : Type} [Fintype S] {d n : ℕ} {K C ε : ℝ} (R : CrewRooms S d n K C ε) {η : ℝ} {a : Fin 4 → Mat d}

/-- The weight of the members with an unknown origin. -/
def lost {J : Type} (η : ℝ) (k : ℕ) (l : J → ℕ) (j : J) : ℝ := if l j = k then ((1 - η) ^ k)⁻¹ else 0

theorem lost_nonneg {J : Type} (h1 : η < 1) (k : ℕ) (l : J → ℕ) (j : J) : 0 ≤ lost η k l j := by
  rw [lost]
  split_ifs
  · exact inv_nonneg.2 (pow_nonneg (by linarith) k)
  · exact le_rfl

/-- A child with an unknown origin inherits enough weight from a parent with an unknown origin. -/
theorem lost_child_le {J : Type} (h1 : η < 1) {k : ℕ} {l : J → ℕ} (hl : ∀ j, l j ≤ k)
    (q : (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit) :
    lost η (k + 1) (childLab n l) q ≤ childWeight n η (lost η k l) q := by
  have h2 : (0 : ℝ) < 1 - η := by linarith
  rcases q with ⟨i, b, c, p, p'⟩ | q
  · have hw : childWeight n η (lost η k l) (Sum.inl (i, (b, (c, (p, p')))))
        = (1 - η)⁻¹ * (cond (nd1 b c) (lost η k l p.2) 0 + cond (nd2 b c) (lost η k l p'.2) 0) := rfl
    have hp := cond_nonneg (nd1 b c) (lost_nonneg h1 k l p.2)
    have hp' := cond_nonneg (nd2 b c) (lost_nonneg h1 k l p'.2)
    by_cases h : childLab n l (Sum.inl (i, (b, (c, (p, p'))))) = k + 1
    · have e : ((1 - η) ^ (k + 1))⁻¹ = (1 - η)⁻¹ * ((1 - η) ^ k)⁻¹ := by rw [pow_succ, mul_inv, mul_comm]
      rw [lost, if_pos h, hw, e]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h2.le)
      have h3 : blab (copyLab n l) (b, (c, (p, p'))) = k + 1 := h
      rcases parent_of_blab (l := copyLab n l) (fun p => hl p.2) h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h6 : cond (nd1 b c) (lost η k l p.2) 0 = ((1 - η) ^ k)⁻¹ := by
          rw [h4]
          exact if_pos h5
        linarith
      · have h6 : cond (nd2 b c) (lost η k l p'.2) 0 = ((1 - η) ^ k)⁻¹ := by
          rw [h4]
          exact if_pos h5
        linarith
    · rw [lost, if_neg h, hw]
      exact mul_nonneg (inv_nonneg.2 h2.le) (add_nonneg hp hp')
  · have h : ¬ childLab n l (Sum.inr q) = k + 1 := fun h => Nat.succ_ne_zero k h.symm
    rw [lost, if_neg h]
    exact le_rfl

/-- **Every family tree ends.**  For each `k` there is a list with the same form as `X₀` whose members have generations up to
`k`, such that the list and its child have the same form in each generation before `k`, and only few members have the
label `k`. -/
theorem exists_family (hn : 2 ≤ n) (h : Patterns R.w R.x a) (h0 : 0 < η) (h1 : η < 1) {X₀ : Vx d → Mat d} (hs : LSym X₀)
    (hX : Full X₀) (hown : cov (R.child η a X₀) = cov X₀) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (X : J → Mat d) (l : J → ℕ) (e : J ≃ J), Gens X l e ∧ cov X = cov X₀ ∧ (∀ j, l j ≤ k) ∧
      (∀ t < k, cov (cut (fun j => l j ≤ t) X) = cov (cut (fun q => childLab n l q ≤ t) (R.child η a X))) ∧
      Honest X (lost η k l) := by
  induction k with
  | zero =>
    refine ⟨Vx d ⊕ Vx d, inferInstance, lsymm X₀, fun _ => 0, Equiv.sumComm _ _, ⟨hX.lsymm, lsymm_star X₀, fun _ => rfl⟩,
      cov_lsymm hs, fun _ => le_rfl, fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
    refine (honest_one hX.lsymm.bdd).mono fun j => ?_
    rw [lost, if_pos rfl, pow_zero, inv_one]
  | succ k ih =>
    obtain ⟨J, _, X, l, e, hG, hc, hl, ht, hh⟩ := ih
    have hc' : cov (R.child η a X) = cov X₀ := (R.cov_child_congr hc).trans hown
    have hcc : cov X = cov (R.child η a X) := hc.trans hc'.symm
    refine ⟨_, inferInstance, R.child η a X, childLab n l, childTurn n e, R.gens_child hn h h0 h1.le hG, hc', fun q => ?_,
      fun t htk => ?_, ?_⟩
    · rcases q with ⟨i, b, c, p, p'⟩ | q
      · exact (blab_le_iff (copyLab n l) k b c p p').2 ⟨fun _ => hl p.2, fun _ => hl p'.2⟩
      · exact Nat.zero_le _
    · cases t with
      | zero => exact R.cov_cut_child_zero l (childLab n l) hcc
      | succ t => exact R.cov_cut_child_succ hcc (ht t (Nat.lt_of_succ_lt_succ htk))
    · exact (R.honest_child hn h h1 hG.full.bdd (lost_nonneg h1 k l) hh).mono (lost_child_le h1 hl)

end CrewRooms

end

end GroupApproximation.TwoTapes.Crew

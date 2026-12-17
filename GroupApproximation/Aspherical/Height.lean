import GroupApproximation.Aspherical.Turn

/-!
# The map to the circle on `Theta`, and its fibre `W`

`WSpace.lean` writes the map `Theta → circle` by the formula `hAt y₀`, at a vertex `y₀` whose pair is near the
middle. This file proves:

* `hAt_eq`: the value does not depend on `y₀`;
* `norm_hAt`, `continuousOn_hAt`: it is a continuous map to the unit circle;
* `hAt_flow`: along the flow it turns with constant speed, `hAt y₀ (flow s x) = exp (2 π i s) * hAt y₀ x`;
* `isCompact_W`: its fibre `W` is compact;
* `mir_flow`: near the boundary the flow does not change the mirror functions.

Paper version: `incoming/aspherical/F-paper.md`, sections 2, 3 and 5.
-/

namespace GroupApproximation.Aspherical

noncomputable section

/-! ## The integers on the edges -/

namespace Voltage

variable {V Γ : Type} {G : SimpleGraph V} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

theorem zeta_self (y : V) : γ.zeta l y y = 0 := by
  unfold zeta
  rw [γ.self, map_one, toAdd_one]

theorem zeta_symm {y z : V} (h : G.Adj y z) : γ.zeta l z y = -γ.zeta l y z := by
  unfold zeta
  rw [γ.symm y z h, map_inv, toAdd_inv]

/-- The integers add up, for three vertices any two of which are equal or joined. -/
theorem zeta_add {x y z : V} (hxy : x ≠ y → G.Adj x y) (hyz : y ≠ z → G.Adj y z) (hxz : x ≠ z → G.Adj x z) :
    γ.zeta l x y + γ.zeta l y z = γ.zeta l x z := by
  by_cases h1 : x = y
  · subst h1
    rw [zeta_self, zero_add]
  by_cases h2 : y = z
  · subst h2
    rw [zeta_self, add_zero]
  by_cases h3 : x = z
  · subst h3
    rw [γ.zeta_symm l (hxy h1), zeta_self, add_neg_cancel]
  unfold zeta
  rw [← γ.tri x y z (hxy h1) (hyz h2) (hxz h3), map_mul, toAdd_mul]

end Voltage

namespace Sphere

/-! ## Turning by integers and by sums -/

theorem turn_int (n : ℤ) : turn n = 1 := by
  have h : (2 * Real.pi * ((n : ℝ) : ℂ) * Complex.I : ℂ) = n * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  unfold turn
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem turn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, turn (f i) = turn (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, turn_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, turn_add]

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-! ## Pairs near the middle are joined -/

/-- Two different pairs near the middle belong to joined vertices of `G`. -/
theorem adj_of_near {x : S.U → ℝ} (hx : x ∈ S.Theta) {y z : V} (hy : ‖S.om y x‖ ≤ 1 / 2)
    (hz : ‖S.om z x‖ ≤ 1 / 2) (hyz : y ≠ z) : G.Adj y z := by
  obtain ⟨⟨⟨-, hc⟩, -⟩, -⟩ := hx
  have hne : ((y, true) : V × Bool) ≠ (z, true) := fun h => hyz (congrArg Prod.fst h)
  by_contra hG
  have hH : ¬ S.H.Adj (S.ι (y, true)) (S.ι (z, true)) := by
    intro h
    rcases ((S.full (y, true) (z, true)).1 h).2 with h1 | h1
    · exact hyz h1
    · exact hG h1
  rcases hc _ _ (S.ι.injective.ne hne) hH with h | h
  · exact (S.om_near hy true).1.ne' h
  · exact (S.om_near hz true).1.ne' h

/-! ## Continuity -/

theorem om_continuous (y : V) : Continuous (S.om y) := by
  have h : S.om y = fun x : S.U → ℝ =>
      ((1 - x (S.ι (y, true)) - x (S.ι (y, false)) : ℝ) : ℂ) +
        ((x (S.ι (y, true)) - x (S.ι (y, false)) : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext
    · simp [om_re]
    · simp [om_im]
  rw [h]
  fun_prop

theorem continuous_wt (y : V) : Continuous (S.wt y) := by
  show Continuous fun x : S.U → ℝ => max 0 (5 / 16 - ‖S.om y x‖)
  exact continuous_const.max (continuous_const.sub (S.om_continuous y).norm)

theorem isClosed_cliqueCone {U : Type} (H : SimpleGraph U) : IsClosed (CliqueCone H) := by
  have h1 : IsClosed {x : U → ℝ | ∀ v, 0 ≤ x v} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {x : U → ℝ | ∀ v w, v ≠ w → ¬ H.Adj v w → x v = 0 ∨ x w = 0} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_eq (continuous_apply v) continuous_const).union
      (isClosed_eq (continuous_apply w) continuous_const)
  exact h1.inter h2

theorem isClosed_Ball : IsClosed S.Ball := by
  have h : IsClosed {x : S.U → ℝ | ∀ v, x v ≤ 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
  exact (isClosed_cliqueCone S.H).inter h

theorem isClosed_eq_quarter (y : V) : IsClosed {x : S.U → ℝ | ‖S.om y x‖ = 1 / 4} :=
  isClosed_eq (S.om_continuous y).norm continuous_const

theorem isClosed_Theta [Finite V] : IsClosed S.Theta := by
  have h1 : IsClosed {x : S.U → ℝ | ∀ y, 1 / 4 ≤ ‖S.om y x‖} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_le continuous_const (S.om_continuous y).norm
  have h2 : IsClosed {x : S.U → ℝ | ∃ y, ‖S.om y x‖ = 1 / 4} := by
    simp only [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun y => S.isClosed_eq_quarter y
  exact S.isClosed_Ball.inter (h1.inter h2)

theorem om_ne_zero {x : S.U → ℝ} (hx : x ∈ S.Theta) (y : V) : S.om y x ≠ 0 := by
  have h : 1 / 4 ≤ ‖S.om y x‖ := hx.2.1 y
  exact norm_pos_iff.1 (by linarith)

/-! ## The boundary of the ball -/

theorem norm_le_one {x : S.U → ℝ} (hx : x ∈ S.Ball) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => by
    rw [Real.norm_of_nonneg (hx.1.1 v)]
    exact hx.2 v

variable [Fintype V]

theorem continuousOn_nwt (y : V) : ContinuousOn (S.nwt y) S.Theta := by
  show ContinuousOn (fun x : S.U → ℝ => S.wt y x / ∑ z, S.wt z x) S.Theta
  exact (S.continuous_wt y).continuousOn.div
    (continuous_finsetSum _ fun z _ => S.continuous_wt z).continuousOn fun x hx => (S.sum_wt_pos hx).ne'

/-! ## The map to the circle -/

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The formula for `hAt`, with `turn`. -/
theorem hAt_def (y₀ : V) (x : S.U → ℝ) : S.hAt γ l y₀ x =
    (∏ y, S.om y x / (‖S.om y x‖ : ℂ)) * turn (∑ y, S.nwt y x * γ.zeta l y₀ y) := rfl

theorem continuousOn_hAt (y₀ : V) : ContinuousOn (S.hAt γ l y₀) S.Theta := by
  have h1 : ContinuousOn (fun x => ∏ y, S.om y x / (‖S.om y x‖ : ℂ)) S.Theta := by
    refine continuousOn_finsetProd _ fun y _ => ?_
    refine (S.om_continuous y).continuousOn.div
      (Complex.continuous_ofReal.comp (S.om_continuous y).norm).continuousOn fun x hx => ?_
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (S.om_ne_zero hx y))
  have h2 : ContinuousOn (fun x => ∑ y, S.nwt y x * (γ.zeta l y₀ y : ℝ)) S.Theta :=
    continuousOn_finsetSum _ fun y _ => (S.continuousOn_nwt y).mul continuousOn_const
  exact h1.mul (continuous_turn.comp_continuousOn h2)

theorem norm_hAt {x : S.U → ℝ} (hx : x ∈ S.Theta) (y₀ : V) : ‖S.hAt γ l y₀ x‖ = 1 := by
  rw [hAt_def, norm_mul, norm_turn, mul_one, norm_prod]
  refine Finset.prod_eq_one fun y _ => ?_
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 (S.om_ne_zero hx y))

/-- **The value does not depend on the vertex**, as long as its pair is near the middle. -/
theorem hAt_eq {x : S.U → ℝ} (hx : x ∈ S.Theta) {y₀ y₁ : V} (h₀ : ‖S.om y₀ x‖ ≤ 1 / 2)
    (h₁ : ‖S.om y₁ x‖ ≤ 1 / 2) : S.hAt γ l y₀ x = S.hAt γ l y₁ x := by
  have key : ∑ y, S.nwt y x * (γ.zeta l y₀ y : ℝ) =
      (γ.zeta l y₀ y₁ : ℝ) + ∑ y, S.nwt y x * (γ.zeta l y₁ y : ℝ) := by
    calc ∑ y, S.nwt y x * (γ.zeta l y₀ y : ℝ)
        = ∑ y, (S.nwt y x * (γ.zeta l y₀ y₁ : ℝ) + S.nwt y x * (γ.zeta l y₁ y : ℝ)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : S.nwt y x = 0
          · rw [hy, zero_mul, zero_mul, zero_mul, add_zero]
          have h : ‖S.om y x‖ ≤ 1 / 2 := (S.om_lt_of_nwt hy).le.trans (by norm_num)
          have h2 := γ.zeta_add l (S.adj_of_near hx h₀ h₁) (S.adj_of_near hx h₁ h) (S.adj_of_near hx h₀ h)
          rw [← h2, Int.cast_add, mul_add]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, S.sum_nwt hx, one_mul]
  rw [hAt_def, hAt_def, key, turn_add, turn_int, one_mul]

/-- **Along the flow the value turns with constant speed.** -/
theorem hAt_flow {x : S.U → ℝ} (hx : x ∈ S.Theta) (y₀ : V) (s : ℝ) :
    S.hAt γ l y₀ (S.flow s x) = turn s * S.hAt γ l y₀ x := by
  have h1 : ∏ y, S.om y (S.flow s x) / (‖S.om y (S.flow s x)‖ : ℂ) =
      turn s * ∏ y, S.om y x / (‖S.om y x‖ : ℂ) := by
    have h : ∑ y, s * S.nwt y x = s := by rw [← Finset.mul_sum, S.sum_nwt hx, mul_one]
    calc ∏ y, S.om y (S.flow s x) / (‖S.om y (S.flow s x)‖ : ℂ)
        = ∏ y, turn (s * S.nwt y x) * (S.om y x / (‖S.om y x‖ : ℂ)) :=
          Finset.prod_congr rfl fun y _ => by rw [S.norm_om_flow, S.om_flow, mul_div_assoc]
      _ = _ := by rw [Finset.prod_mul_distrib, turn_sum, h]
  rw [hAt_def, hAt_def, h1, mul_assoc]
  simp only [S.nwt_flow]

/-! ## The fibre is compact -/

theorem mem_W_iff {x : S.U → ℝ} (hx : x ∈ S.Theta) {y : V} (hy : ‖S.om y x‖ ≤ 1 / 2) :
    x ∈ S.W γ l ↔ S.hAt γ l y x = 1 := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨z, hz⟩ := hx.2.2
    rw [S.hAt_eq γ l hx hy (hz.le.trans (by norm_num))]
    exact h z hz
  · intro h
    refine ⟨hx, fun z hz => ?_⟩
    rw [S.hAt_eq γ l hx (hz.le.trans (by norm_num)) hy]
    exact h

theorem isClosed_W : IsClosed (S.W γ l) := by
  have h : S.W γ l = ⋃ y, (S.Theta ∩ {x | ‖S.om y x‖ = 1 / 4}) ∩ S.hAt γ l y ⁻¹' {1} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hx.1.2.2
      exact ⟨y, ⟨hx.1, hy⟩, hx.2 y hy⟩
    · rintro ⟨y, ⟨hx, hy⟩, h⟩
      have hy' : ‖S.om y x‖ = 1 / 4 := hy
      exact (S.mem_W_iff γ l hx (hy'.le.trans (by norm_num))).2 h
  rw [h]
  refine isClosed_iUnion_of_finite fun y => ?_
  exact ((S.continuousOn_hAt γ l y).mono Set.inter_subset_left).preimage_isClosed_of_isClosed
    (S.isClosed_Theta.inter (S.isClosed_eq_quarter y)) isClosed_singleton

/-- **`W` is compact.** -/
theorem isCompact_W : IsCompact (S.W γ l) := by
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : S.U → ℝ) 1)).of_isClosed_subset (S.isClosed_W γ l) ?_
  intro x hx
  exact ⟨fun v => hx.1.1.1.1 v, fun v => hx.1.1.2 v⟩

/-! ## The flow and the mirrors -/

/-- A coordinate that is moved by the flow lies in `[1/5, 4/5]`, before and after. -/
theorem flow_coord (s : ℝ) (x : S.U → ℝ) (v : S.U) : S.flow s x v = x v ∨
    (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ S.flow s x v ∧ S.flow s x v ≤ 4 / 5 := by
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · by_cases hy : S.nwt y x = 0
    · exact Or.inl (S.rot_of_zero x (by show s * S.nwt y x = 0; rw [hy, mul_zero]) b)
    · have h1 := (S.om_lt_of_nwt hy).le
      exact Or.inr ⟨S.om_near' h1 b, S.om_near' ((S.norm_om_flow s x y).le.trans h1) b⟩
  · exact Or.inl (S.rot_of_ne _ x h)

variable [Nonempty V]

/-- **Near the boundary the flow does not change the mirror functions.** -/
theorem mir_flow {x : S.U → ℝ} (hx : x ∈ S.Theta) (h : 9 / 10 ≤ ‖x‖) (s : ℝ) (r : HalfCube.Cell S.U) :
    S.mir r (S.flow s x) = S.mir r x :=
  HalfCube.mir_congr hx.1.1.1 (S.flow_mem_Theta hx s).1.1.1 h (S.flow_coord s x) r

end Sphere

end

end GroupApproximation.Aspherical

import GroupApproximation.Growth.Corner.BoxTest
import GroupApproximation.Growth.Rings.Moves

/-!
# Corners in a box: what the energy costs

The growth rule multiplies the weights by `exp (cornerRate * t)`, so the mass of a function that has
been moved for the time `t`, with the growth of the weights up to its own time, is the mass of the
function itself (`cost_semi_le`, and `cost_back_le` for the reversed rule).  For a product of
functions with values in `[0, 1]` the finite sides add up (`side_mul_le`).  By induction along the
list of functions and times, every forward and backward function costs at most the sum of the costs of
the test functions in it (`end_values`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth

namespace Corner

/-! ### The finite side of a function -/

/-- The values lie in `[0, 1]`. -/
def InUnit (F : Front → ℝ) : Prop :=
  ∀ h, 0 ≤ F h ∧ F h ≤ 1

theorem InUnit.mul {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) :
    InUnit fun h ↦ F h * G h := fun h ↦
  ⟨mul_nonneg (hF h).1 (hG h).1, mul_le_one₀ (hF h).2 (hG h).1 (hG h).2⟩

theorem inUnit_side {F : Front → ℝ} (hF : InUnit F) (a b : ℝ) : InUnit (side a b F) := by
  intro h
  have h1 := hF h
  rw [side]
  split_ifs
  · exact h1
  · constructor <;> linarith [h1.1, h1.2]

theorem side_mul_le (a b : ℝ) {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) (h : Front) :
    side a b (fun g ↦ F g * G g) h ≤ side a b F h + side a b G h := by
  have h1 := hF h
  have h2 := hG h
  have h3 := mul_nonneg h1.1 h2.1
  have h4 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)
  have h5 := mul_le_mul_of_nonneg_left h2.2 h1.1
  rw [side, side, side]
  split_ifs
  · linarith [h2.1]
  · linarith

theorem variance_le_side (a b : ℝ) {F : Front → ℝ} (hF : InUnit F) (h : Front) :
    F h * (1 - F h) ≤ side a b F h := by
  have h1 := hF h
  have h2 := mul_nonneg h1.1 h1.1
  have h3 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h1.2)
  rw [side]
  split_ifs
  · linarith
  · linarith

/-! ### The moved functions -/

section Moved

variable {I : Type*} [Fintype I] {R : Rings Front I}

theorem InUnit.semi {F : Front → ℝ} (hF : InUnit F) (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) :
    InUnit (R.semi t F) :=
  Rings.semi_mem hR ht hF

omit [Fintype I] in
theorem InUnit.tame {F : Front → ℝ} (hF : InUnit F) : R.Tame F :=
  Rings.tame_of_bounded (M := 1) fun h ↦ abs_le.2 ⟨by linarith [(hF h).1], (hF h).2⟩

/-- The rule moves the finite side with the function. -/
theorem side_semi (a b t : ℝ) {F : Front → ℝ} (hF : InUnit F) (h : Front) :
    side a b (R.semi t F) h = R.semi t (side a b F) h := by
  by_cases hab : b < a
  · have e : side a b F = F := funext fun g ↦ if_pos hab
    rw [e, side, if_pos hab]
  · have e : side a b F = fun g ↦ 1 - F g := funext fun g ↦ if_neg hab
    have h1 := (R.hasSum_weight t).sub ((InUnit.tame (R := R) hF).summable t h).hasSum
    rw [e, side, if_neg hab]
    refine h1.tsum_eq.symm.trans (tsum_congr fun l ↦ ?_)
    change R.weight t l - R.weight t l * F (R.run h l) = R.weight t l * (1 - F (R.run h l))
    ring

end Moved

/-! ### Costs -/

/-- The mass of the finite side of `F`, with the growth of the weights up to the time `s`. -/
noncomputable def cost (N : ℕ) (a b s : ℝ) (F : Front → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (cornerRate a b * s)) * boxMass N a b (side a b F)

theorem cost_mul_le (N : ℕ) (a b s : ℝ) {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) :
    cost N a b s (fun h ↦ F h * G h) ≤ cost N a b s F + cost N a b s G := by
  rw [cost, cost, cost, ← mul_add]
  exact mul_le_mul' le_rfl
    ((boxMass_mono (side_mul_le a b hF hG)).trans (boxMass_add_le N a b _ _))

theorem variance_le_cost (N : ℕ) (a b s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    ENNReal.ofReal (Real.exp (cornerRate a b * s)) * boxMass N a b (fun h ↦ F h * (1 - F h)) ≤
      cost N a b s F :=
  mul_le_mul' le_rfl (boxMass_mono (variance_le_side a b hF))

/-- **The rule multiplies the weights.** -/
theorem mass_semi_le (adj : AdjointRule) {N m : ℕ} {a b p q k t : ℝ} (hN : 0 < N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) {F : Front → ℝ} (hF : InUnit F) :
    boxMass N a b ((boxRule N m a b p q k).semi t F) ≤
      ENNReal.ofReal (Real.exp ((p - q) * cornerRate a b * t)) * boxMass N a b F := by
  have pos : 0 < Real.exp ((p - q) * cornerRate a b * t) := Real.exp_pos _
  by_cases hf : boxMass N a b F = ∞
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 pos).ne']
    exact le_top
  have w0 : ∀ h, 0 ≤ boxWeight N a b h := boxWeight_nonneg N a b
  have hF0 : ∀ h, 0 ≤ boxWeight N a b h * F h := fun h ↦ mul_nonneg (w0 h) (hF h).1
  have hV : InUnit ((boxRule N m a b p q k).semi t F) := hF.semi (boxRule_nonneg hp hq hk) ht
  have s0 : Summable fun h ↦ boxWeight N a b h * F h := summable_of_mass hF0 hf
  have s1 : Summable fun h ↦ boxWeight N a b h * |F h| :=
    s0.congr fun h ↦ by rw [abs_of_nonneg (hF h).1]
  obtain ⟨s2, e⟩ := adj N m a b p q k t 1 (fun _ ↦ 1) F hN hp hq hk ht
    (fun _ ↦ by simp) s1
  have s3 : Summable fun h ↦ boxWeight N a b h * (boxRule N m a b p q k).semi t F h :=
    s2.congr fun h ↦ by rw [abs_of_nonneg (hV h).1]
  have e1 : ∑' h, boxWeight N a b h * (boxRule N m a b p q k).semi t F h =
      Real.exp ((p - q) * cornerRate a b * t) * ∑' h, boxWeight N a b h * F h := by
    simpa only [Rings.semi_const, one_mul] using e
  refine le_of_eq ?_
  rw [boxMass, boxMass, ← ENNReal.ofReal_tsum_of_nonneg (fun h ↦ mul_nonneg (w0 h) (hV h).1) s3,
    ← ENNReal.ofReal_tsum_of_nonneg hF0 s0, e1, ENNReal.ofReal_mul pos.le]

theorem cost_move_le (adj : AdjointRule) {N m : ℕ} {a b p q k t s s' : ℝ} (hN : 0 < N)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) (hs : s + (p - q) * t = s')
    {F : Front → ℝ} (hF : InUnit F) :
    cost N a b s ((boxRule N m a b p q k).semi t F) ≤ cost N a b s' F := by
  have e : side a b ((boxRule N m a b p q k).semi t F) =
      (boxRule N m a b p q k).semi t (side a b F) := funext (side_semi a b t hF)
  have e1 : Real.exp (cornerRate a b * s) * Real.exp ((p - q) * cornerRate a b * t) =
      Real.exp (cornerRate a b * s') := by
    rw [← Real.exp_add, ← hs]
    congr 1
    ring
  rw [cost, cost, e, ← e1, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul' le_rfl (mass_semi_le adj hN hp hq hk ht (inUnit_side hF a b))

variable {N m : ℕ} {a b c k t : ℝ}

/-- Forwards: the function at the beginning of an interval costs as much as the one at its end. -/
theorem cost_semi_le (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    cost N a b s ((grow N m a b c k).semi t F) ≤ cost N a b (s + t) F :=
  cost_move_le adj hN (add_nonneg zero_le_one hc) hc hk ht (by ring) hF

/-- Backwards: the function at the end of an interval costs as much as the one at its beginning. -/
theorem cost_back_le (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    cost N a b (s + t) ((growBack N m a b c k).semi t F) ≤ cost N a b s F :=
  cost_move_le adj hN hc (add_nonneg zero_le_one hc) hk ht (by ring) hF

/-! ### Along the list of functions and times -/

/-- Every function of the list has values in `[0, 1]` and costs at most `K` at its time. -/
def Cheap (N : ℕ) (a b : ℝ) (K : ℝ≥0∞) : ℝ → List ((Front → ℝ) × ℝ) → (Front → ℝ) → Prop
  | s, [], G => InUnit G ∧ cost N a b s G ≤ K
  | s, (F, t) :: l, G => (InUnit F ∧ cost N a b s F ≤ K) ∧ 0 ≤ t ∧ Cheap N a b K (s + t) l G

theorem duration_nil : duration [] = 0 :=
  rfl

theorem duration_cons (F : Front → ℝ) (t : ℝ) (l : List ((Front → ℝ) × ℝ)) :
    duration ((F, t) :: l) = t + duration l :=
  List.sum_cons

variable {K : ℝ≥0∞}

theorem cheap_drop {G : Front → ℝ} {l₂ : List ((Front → ℝ) × ℝ)} :
    ∀ (l₁ : List ((Front → ℝ) × ℝ)) (s : ℝ), Cheap N a b K s (l₁ ++ l₂) G →
      Cheap N a b K (s + duration l₁) l₂ G
  | [], s, h => by
    rw [duration_nil, add_zero]
    exact h
  | (F, t) :: l₁, s, h => by
    rw [duration_cons, ← add_assoc]
    exact cheap_drop l₁ (s + t) h.2.2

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

theorem backward (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) {G : Front → ℝ}
    {l₂ : List ((Front → ℝ) × ℝ)} :
    ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ) (B : Front → ℝ) (r : ℕ), Cheap N a b K s (l ++ l₂) G →
      InUnit B → cost N a b s B ≤ (r : ℝ≥0∞) * K →
      InUnit (past (growBack N m a b c k) B l) ∧
        cost N a b (s + duration l) (past (growBack N m a b c k) B l) ≤
          ((r + l.length : ℕ) : ℝ≥0∞) * K
  | [], s, B, r, _, hB, hr => by
    rw [duration_nil, add_zero, List.length_nil, add_zero]
    exact ⟨hB, hr⟩
  | (F, t) :: l, s, B, r, h, hB, hr => by
    obtain ⟨⟨hF, hK⟩, ht, h1⟩ := h
    have hR : (growBack N m a b c k).Nonneg := boxRule_nonneg hc (add_nonneg zero_le_one hc) hk
    have hS := (hB.mul hF).semi hR ht
    have hr' : cost N a b (s + t) ((growBack N m a b c k).semi t fun h ↦ B h * F h) ≤
        ((r + 1 : ℕ) : ℝ≥0∞) * K := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (cost_back_le adj hN hc hk ht s (hB.mul hF)).trans
        ((cost_mul_le N a b s hB hF).trans (add_le_add hr hK))
    have h2 := backward adj hN hc hk l (s + t) _ (r + 1) h1 hS hr'
    rw [duration_cons, ← add_assoc, List.length_cons, add_comm l.length 1, ← add_assoc]
    exact h2

theorem isTest_inUnit {A : Finset ℤ} {z L : ℝ} {F : Front → ℝ} (hF : IsTest A z L F) : InUnit F :=
  fun h ↦ ⟨hF.nonneg h, hF.le_one h⟩

/-- Functions on the scale of growth are cheap. -/
theorem cheap_of_onScale {Q ρ S : ℝ} (hQ : 0 < Q) (hρ : 0 < ρ)
    (hT : ∀ (s : ℝ) (A : Finset ℤ) (F : Front → ℝ), 0 ≤ s → s ≤ S * ρ ^ 3 → (A.card : ℝ) ≤ Q →
      (∀ x ∈ A, |(x : ℝ)| ≤ Q * ρ ^ 2) → IsTest A (s / 2) (Q * ρ) F → cost N a b s F ≤ K)
    {G : Front → ℝ} :
    ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ), 0 ≤ s → s + l.length * (Q * ρ ^ 3) ≤ S * ρ ^ 3 →
      OnScale Q ρ s l G → Cheap N a b K s l G
  | [], s, h0, hs, h => by
    obtain ⟨A, _, h1, h2, h3⟩ := h
    rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero] at hs
    exact ⟨isTest_inUnit h3, hT s A G h0 hs h1 h2 h3⟩
  | (F, t) :: l, s, h0, hs, h => by
    obtain ⟨⟨A, _, h1, h2, h3⟩, h4, h5, h6⟩ := h
    have p : 0 < Q * ρ ^ 3 := by positivity
    have q : 0 ≤ (l.length : ℝ) * (Q * ρ ^ 3) := by positivity
    have ht : 0 ≤ t := le_trans (by positivity) h4
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hs
    exact ⟨⟨isTest_inUnit h3, hT s A F h0 (by linarith) h1 h2 h3⟩, ht,
      cheap_of_onScale hQ hρ hT l (s + t) (by linarith) (by linarith) h6⟩

/-- **The values at the ends**, from the adjoint of the rule. -/
theorem end_values (adj : AdjointRule) : EndValues := by
  intro n a b Q hab hQ
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  obtain ⟨C, hC, hT⟩ := test_mass a b Q (n * Q) hab hQ (by positivity)
  refine ⟨(n + 1 : ℕ) * C, by positivity, ?_⟩
  intro ρ N m c k t l₁ l₂ F G hρ hN hc hk hn hl
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have hN0 : 0 < N := by
    have h1 : (1 : ℝ) ≤ Q * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hρ)
    exact_mod_cast (one_pos.trans_le (h1.trans hN))
  have cheap : Cheap N (a / ρ) (b / ρ) (ENNReal.ofReal (C * ρ)) 0 (l₁ ++ (F, t) :: l₂) G := by
    refine cheap_of_onScale (S := n * Q) hQ0 hρ'
      (fun s A F h0 hs h1 h2 h3 ↦ hT ρ s N A F hρ h0 hs hN h1 h2 h3) _ 0 le_rfl ?_ hl
    have h1 : ((l₁ ++ (F, t) :: l₂).length : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Q * ρ ^ 3)
    linarith
  have total : ∀ r : ℕ, r ≤ n + 1 → (r : ℝ≥0∞) * ENNReal.ofReal (C * ρ) ≤
      ENNReal.ofReal ((n + 1 : ℕ) * C * ρ) := by
    intro r hr
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' (by exact_mod_cast hr) le_rfl
  have len : (l₁ ++ (F, t) :: l₂).length = l₁.length + l₂.length + 1 := by
    rw [List.length_append, List.length_cons, add_assoc]
  dsimp only
  constructor
  · -- forwards
    have h1 := cheap_drop l₁ 0 cheap
    rw [zero_add] at h1
    obtain ⟨_, ht, h2⟩ := h1
    obtain ⟨hV, hC'⟩ := forward (m := m) adj hN0 hc hk l₂ (duration l₁ + t) h2
    have hR : (grow N m (a / ρ) (b / ρ) c k).Nonneg :=
      boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
    exact (variance_le_cost N _ _ (duration l₁) (hV.semi hR ht)).trans
      ((cost_semi_le adj hN0 hc hk ht (duration l₁) hV).trans (hC'.trans (total _ (by omega))))
  · -- backwards; the first interval begins with the constant function `1`
    have split : l₁ ++ (F, t) :: l₂ = (l₁ ++ [(F, t)]) ++ l₂ := by
      rw [List.append_assoc, List.singleton_append]
    have dur : duration l₁ + t = duration (l₁ ++ [(F, t)]) := by
      rw [duration, duration, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
    have len' : (l₁ ++ [(F, t)]).length ≤ n := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [split] at cheap
    rw [dur]
    obtain ⟨F₁, t₁, l', e⟩ : ∃ F₁ t₁ l', l₁ ++ [(F, t)] = (F₁, t₁) :: l' := by
      cases l₁ with
      | nil => exact ⟨F, t, [], rfl⟩
      | cons g l => exact ⟨g.1, g.2, l ++ [(F, t)], rfl⟩
    rw [e] at cheap len' ⊢
    obtain ⟨⟨hF, hK⟩, ht, h1⟩ := cheap
    have e1 : (fun h ↦ (fun _ : Front ↦ (1 : ℝ)) h * F₁ h) = F₁ := funext fun h ↦ one_mul (F₁ h)
    have hR : (growBack N m (a / ρ) (b / ρ) c k).Nonneg :=
      boxRule_nonneg hc (add_nonneg zero_le_one hc) hk
    have hr : cost N (a / ρ) (b / ρ) (0 + t₁) ((growBack N m (a / ρ) (b / ρ) c k).semi t₁ F₁) ≤
        ((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * ρ) := by
      rw [Nat.cast_one, one_mul]
      exact (cost_back_le adj hN0 hc hk ht 0 hF).trans hK
    obtain ⟨hU, hC'⟩ := backward (m := m) adj hN0 hc hk l' (0 + t₁) _ 1 h1 (hF.semi hR ht) hr
    rw [List.length_cons] at len'
    have e2 : past (growBack N m (a / ρ) (b / ρ) c k) (fun _ ↦ 1) ((F₁, t₁) :: l') =
        past (growBack N m (a / ρ) (b / ρ) c k)
          ((growBack N m (a / ρ) (b / ρ) c k).semi t₁ F₁) l' :=
      congrArg (fun B ↦ past (growBack N m (a / ρ) (b / ρ) c k)
        ((growBack N m (a / ρ) (b / ρ) c k).semi t₁ B) l') e1
    rw [duration_cons]
    rw [zero_add] at hC'
    change ENNReal.ofReal (Real.exp (cornerRate (a / ρ) (b / ρ) * (t₁ + duration l'))) *
      boxMass N (a / ρ) (b / ρ) (fun h ↦
        past (growBack N m (a / ρ) (b / ρ) c k) (fun _ ↦ 1) ((F₁, t₁) :: l') h *
          (1 - past (growBack N m (a / ρ) (b / ρ) c k) (fun _ ↦ 1) ((F₁, t₁) :: l') h)) ≤ _
    rw [e2]
    exact (variance_le_cost N _ _ (t₁ + duration l') hU).trans
      (hC'.trans (total _ (by omega)))

end Corner

end GroupApproximation.Growth

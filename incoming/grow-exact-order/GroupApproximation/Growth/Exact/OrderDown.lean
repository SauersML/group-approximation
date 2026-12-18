import GroupApproximation.Growth.Exact.Order

/-!
# Order between two rules, for decreasing functions

`falls_times` says that the correlation of increasing functions at several times goes down when the
asymmetry or the rate of the window moves goes up.  The same is true for decreasing functions, if
the one at the start can be summed with the weight of the box (`falls_times_down`).  So symmetric
moves make it less likely that the heights at several times are all large, and also less likely
that they are all small: they loosen the tie between the times.

A decreasing function is `1 - F` for an increasing `F`.  On one interval of time the difference of
the two rules is bilinear, and constants do not contribute, since both rules let the sum of a
function over all fronts grow by the same factor (`sum_rule`).
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Exact

variable {N m : ℕ} {a b c k c₀ k₀ c₁ k₁ t : ℝ} {B F G : Front → ℝ}

/-- The decreasing functions with values in `[0, 1]` that are near `1` for low fronts and near `0`
for high ones. -/
def Sinks (F : Front → ℝ) : Prop :=
  Goes fun h ↦ 1 - F h

/-- **Order between the rules at several times, for decreasing functions.** -/
def FallsTimesDown : Prop :=
  ∀ (N m : ℕ) (a b c₀ k₀ c₁ k₁ t : ℝ) (F G : Front → ℝ) (l : List ((Front → ℝ) × ℝ)), 0 < N →
    |a| ≤ 1 → |b| ≤ 1 → |a - b| ≤ 1 / 2 → 0 ≤ c₀ → 0 ≤ k₀ → c₀ ≤ c₁ → k₀ ≤ k₁ → 0 ≤ t →
    Sinks F → (Summable fun h ↦ boxWeight N a b h * F h) → Sinks G →
    (∀ p ∈ l, Sinks p.1 ∧ 0 ≤ p.2) →
      ∑' h, boxWeight N a b h * chain (grow N m a b c₁ k₁) ((F, t) :: l) G h ≤
        ∑' h, boxWeight N a b h * chain (grow N m a b c₀ k₀) ((F, t) :: l) G h

/-! ### The class of decreasing functions -/

theorem Sinks.nonneg (hF : Sinks F) (h : Front) : 0 ≤ F h := by
  have h1 : 1 - F h ≤ 1 := Goes.le_one hF h
  linarith

theorem Sinks.le_one (hF : Sinks F) (h : Front) : F h ≤ 1 := by
  have h1 : 0 ≤ 1 - F h := Goes.nonneg hF h
  linarith

theorem Sinks.abs_le (hF : Sinks F) (h : Front) : |F h| ≤ 1 := by
  rw [abs_of_nonneg (hF.nonneg h)]
  exact hF.le_one h

theorem Sinks.anti (hF : Sinks F) {g h : Front} (hgh : g ≤ h) : F h ≤ F g := by
  have h1 : 1 - F g ≤ 1 - F h := Goes.mono hF hgh
  linarith

theorem Sinks.mul (hF : Sinks F) (hG : Sinks G) : Sinks fun h ↦ F h * G h := by
  obtain ⟨D, hD⟩ := id hF
  obtain ⟨E, hE⟩ := id hG
  refine ⟨|D| + |E|, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h hgh
    exact sub_le_sub_left (mul_le_mul (hF.anti hgh) (hG.anti hgh) (hG.nonneg h) (hF.nonneg g)) 1
  · intro h
    exact sub_nonneg.2 (mul_le_one₀ (hF.le_one h) (hG.nonneg h) (hG.le_one h))
  · intro h
    exact sub_le_self 1 (mul_nonneg (hF.nonneg h) (hG.nonneg h))
  · intro h
    change 1 - F h * G h ≤ _
    have h1 : 1 - F h ≤ D * Real.exp (h 0) := hD.low h
    have h2 : 1 - G h ≤ E * Real.exp (h 0) := hE.low h
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos (h 0 : ℝ)).le
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self E) (Real.exp_pos (h 0 : ℝ)).le
    have h5 := mul_nonneg (sub_nonneg.2 (hF.le_one h)) (sub_nonneg.2 (hG.le_one h))
    linarith
  · intro h
    change 1 - (1 - F h * G h) ≤ _
    have h1 : 1 - (1 - F h) ≤ D * Real.exp (-h 0) := hD.high h
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos (-h 0 : ℝ)).le
    have h4 := mul_nonneg (abs_nonneg E) (Real.exp_pos (-h 0 : ℝ)).le
    have h5 := mul_le_mul_of_nonneg_left (hG.le_one h) (hF.nonneg h)
    linarith

theorem semi_one_sub {I : Type*} [Fintype I] {R : Rings Front I} (hG : ∀ h, |G h| ≤ 1) (t : ℝ)
    (h : Front) : R.semi t (fun g ↦ 1 - G g) h = 1 - R.semi t G h := by
  have h1 : R.semi t (fun g ↦ 1 - G g) h = R.semi t (fun _ ↦ 1) h - R.semi t G h :=
    semi_sub (Rings.tame_const 1) (Rings.tame_of_bounded hG) t h
  rwa [Rings.semi_const] at h1

theorem Sinks.rule (hG : Sinks G) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (ht : 0 ≤ t) : Sinks ((boxRule N m a b p q k).semi t G) := by
  have e : (fun h ↦ 1 - (boxRule N m a b p q k).semi t G h) =
      (boxRule N m a b p q k).semi t fun h ↦ 1 - G h :=
    funext fun h ↦ (semi_one_sub hG.abs_le t h).symm
  unfold Sinks
  rw [e]
  exact Goes.rule hG hp hq hk ht

theorem sinks_chain (hc : 0 ≤ c) (hk : 0 ≤ k) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Sinks p.1 ∧ 0 ≤ p.2) (hG : Sinks G) :
    Sinks (chain (grow N m a b c k) l G) := by
  induction l with
  | nil => exact hG
  | cons p l ih =>
    obtain ⟨F, t⟩ := p
    have h1 := hl (F, t) List.mem_cons_self
    exact h1.1.mul ((ih fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)).rule (by linarith) hc hk h1.2)

/-- If one of these functions can be summed, then all can. -/
theorem Sinks.summable (hC : Converges) (hab : |a - b| ≤ 1 / 2) (hB : Sinks B)
    (sB : Summable fun h ↦ boxWeight N a b h * B h) (hG : Sinks G) :
    Summable fun h ↦ boxWeight N a b h * G h := by
  have h1 : Summable fun h ↦ boxWeight N a b h * (1 - B h - isUp h) := Goes.near' hB hC hab
  have h2 : Summable fun h ↦ boxWeight N a b h * (1 - G h - isUp h) := Goes.near' hG hC hab
  refine ((sB.add h1).sub h2).congr fun h ↦ ?_
  ring

theorem Sinks.summable_abs (hG : Sinks G) (sG : Summable fun h ↦ boxWeight N a b h * G h) :
    Summable fun h ↦ boxWeight N a b h * |G h| := by
  refine sG.congr fun h ↦ ?_
  rw [abs_of_nonneg (hG.nonneg h)]

/-! ### Constants do not contribute -/

/-- The sum over all fronts grows by the same factor under every rule. -/
theorem sum_rule (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hG : Summable fun h ↦ boxWeight N a b h * |G h|) :
    (Summable fun h ↦ boxWeight N a b h * |(grow N m a b c k).semi t G h|) ∧
      ∑' h, boxWeight N a b h * (grow N m a b c k).semi t G h =
        Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * G h := by
  obtain ⟨h1, h2⟩ := hA N m a b (1 + c) c k t 1 (fun _ ↦ 1) G hN (by linarith) hc hk ht
    (fun _ ↦ abs_one.le) hG
  exact ⟨h1, by simpa only [add_sub_cancel_right, Rings.semi_const, one_mul] using h2⟩

/-- **One interval.** -/
theorem gap_one_down (hO : Falls) (hC : Converges) (hA : AdjointRule) (hN : 0 < N) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hab : |a - b| ≤ 1 / 2) (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀) (hc : c₀ ≤ c₁)
    (hk : k₀ ≤ k₁) (ht : 0 ≤ t) (hB : Sinks B) (sB : Summable fun h ↦ boxWeight N a b h * B h)
    (hG : Sinks G) : 0 ≤ gap N m a b c₀ k₀ c₁ k₁ B t [] G := by
  have hc₁ : 0 ≤ c₁ := hc₀.trans hc
  have hk₁ : 0 ≤ k₁ := hk₀.trans hk
  have p₀ : 0 ≤ 1 + c₀ := by linarith
  have p₁ : 0 ≤ 1 + c₁ := by linarith
  have aG := hG.summable_abs (hB.summable hC hab sB hG)
  obtain ⟨-, e₀⟩ := sum_rule (m := m) hA hN hc₀ hk₀ ht aG
  obtain ⟨-, e₁⟩ := sum_rule (m := m) hA hN hc₁ hk₁ ht aG
  have s₀ := hB.summable hC hab sB (hG.rule (N := N) (m := m) (a := a) (b := b) p₀ hc₀ hk₀ ht)
  have s₁ := hB.summable hC hab sB (hG.rule (N := N) (m := m) (a := a) (b := b) p₁ hc₁ hk₁ ht)
  have hd : Summable fun h ↦ boxWeight N a b h *
      |(grow N m a b c₀ k₀).semi t G h - (grow N m a b c₁ k₁).semi t G h| := by
    refine (s₀.sub s₁).abs.congr fun h ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]
  have h1 := summable_mul hB.abs_le hd
  have h2 : gap N m a b c₀ k₀ c₁ k₁ (fun h ↦ 1 - B h) t [] (fun h ↦ 1 - G h) =
      ∑' h, boxWeight N a b h * (grow N m a b c₁ k₁).semi t G h -
        ∑' h, boxWeight N a b h * (grow N m a b c₀ k₀).semi t G h +
          gap N m a b c₀ k₀ c₁ k₁ B t [] G := by
    refine (tsum_congr fun h ↦ ?_).trans ((s₁.hasSum.sub s₀.hasSum).add h1.hasSum).tsum_eq
    change boxWeight N a b h * ((1 - B h) *
      ((grow N m a b c₀ k₀).semi t (fun g ↦ 1 - G g) h -
        (grow N m a b c₁ k₁).semi t (fun g ↦ 1 - G g) h)) =
      boxWeight N a b h * (grow N m a b c₁ k₁).semi t G h -
        boxWeight N a b h * (grow N m a b c₀ k₀).semi t G h +
          boxWeight N a b h * (B h *
            ((grow N m a b c₀ k₀).semi t G h - (grow N m a b c₁ k₁).semi t G h))
    rw [semi_one_sub hG.abs_le, semi_one_sub hG.abs_le]
    ring
  have h3 : 0 ≤ gap N m a b c₀ k₀ c₁ k₁ (fun h ↦ 1 - B h) t [] (fun h ↦ 1 - G h) :=
    gap_one hO hC hN ha hb hab hc₀ hk₀ hc hk ht hB hG
  rwa [h2, e₀, e₁, sub_self, zero_add] at h3

/-! ### Several times -/

theorem gap_nonneg_down (hO : Falls) (hC : Converges) (hA : AdjointRule) (hN : 0 < N)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a - b| ≤ 1 / 2) (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀)
    (hc : c₀ ≤ c₁) (hk : k₀ ≤ k₁) (hG : Sinks G) {l : List ((Front → ℝ) × ℝ)} :
    ∀ {B : Front → ℝ} {t : ℝ}, Sinks B → (Summable fun h ↦ boxWeight N a b h * B h) → 0 ≤ t →
      (∀ p ∈ l, Sinks p.1 ∧ 0 ≤ p.2) → 0 ≤ gap N m a b c₀ k₀ c₁ k₁ B t l G := by
  have hc₁ : 0 ≤ c₁ := hc₀.trans hc
  have hk₁ : 0 ≤ k₁ := hk₀.trans hk
  have p₀ : 0 ≤ 1 + c₀ := by linarith
  have p₁ : 0 ≤ 1 + c₁ := by linarith
  induction l with
  | nil => exact fun hB sB ht _ ↦ gap_one_down hO hC hA hN ha hb hab hc₀ hk₀ hc hk ht hB sB hG
  | cons p l ih =>
    obtain ⟨F, u⟩ := p
    intro B t hB sB ht hl
    have h0 := hl (F, u) List.mem_cons_self
    have gV : Sinks (chain (grow N m a b c₀ k₀) ((F, u) :: l) G) := sinks_chain hc₀ hk₀ hl hG
    have gW : Sinks (chain (grow N m a b c₁ k₁) ((F, u) :: l) G) := sinks_chain hc₁ hk₁ hl hG
    have gB : Sinks fun h ↦ (growBack N m a b c₁ k₁).semi t B h * F h :=
      (hB.rule hc₁ p₁ hk₁ ht).mul h0.1
    have key : ∀ {X Y : Front → ℝ}, Sinks X → Sinks Y →
        Summable fun h ↦ boxWeight N a b h * |X h - Y h| := by
      intro X Y hX hY
      refine ((hB.summable hC hab sB hX).sub (hB.summable hC hab sB hY)).abs.congr fun h ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]
    rw [gap_cons_of hA hN hc₁ hk₁ ht hB.abs_le gV.abs_le gW.abs_le rfl rfl
      (key (gV.rule p₀ hc₀ hk₀ ht) (gV.rule p₁ hc₁ hk₁ ht)) (key gV gW)]
    exact add_nonneg (gap_one_down hO hC hA hN ha hb hab hc₀ hk₀ hc hk ht hB sB gV)
      (mul_nonneg (Real.exp_pos _).le (ih gB (hB.summable hC hab sB gB) h0.2
        fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)))

theorem fallsTimesDown_of (hO : Falls) (hC : Converges) (hA : AdjointRule) : FallsTimesDown := by
  intro N m a b c₀ k₀ c₁ k₁ t F G l hN ha hb hab hc₀ hk₀ hc hk ht hF sF hG hl
  have h1 := gap_nonneg_down (m := m) hO hC hA hN ha hb hab hc₀ hk₀ hc hk hG hF sF ht hl
  have hl' : ∀ p ∈ (F, t) :: l, Sinks p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hF, ht⟩
    · exact hl p hp
  have s₀ := hF.summable hC hab sF (sinks_chain (N := N) (m := m) (a := a) (b := b) hc₀ hk₀ hl' hG)
  have s₁ := hF.summable hC hab sF (sinks_chain (N := N) (m := m) (a := a) (b := b)
    (hc₀.trans hc) (hk₀.trans hk) hl' hG)
  have h2 : gap N m a b c₀ k₀ c₁ k₁ F t l G =
      ∑' h, boxWeight N a b h * chain (grow N m a b c₀ k₀) ((F, t) :: l) G h -
        ∑' h, boxWeight N a b h * chain (grow N m a b c₁ k₁) ((F, t) :: l) G h := by
    refine (tsum_congr fun h ↦ ?_).trans (s₀.hasSum.sub s₁.hasSum).tsum_eq
    change boxWeight N a b h * (F h *
      ((grow N m a b c₀ k₀).semi t (chain (grow N m a b c₀ k₀) l G) h -
        (grow N m a b c₁ k₁).semi t (chain (grow N m a b c₁ k₁) l G) h)) =
      boxWeight N a b h * (F h *
        (grow N m a b c₀ k₀).semi t (chain (grow N m a b c₀ k₀) l G) h) -
      boxWeight N a b h * (F h *
        (grow N m a b c₁ k₁).semi t (chain (grow N m a b c₁ k₁) l G) h)
    ring
  rw [h2] at h1
  exact sub_nonneg.1 h1

/-- **The correlation of decreasing functions at several times goes down when the asymmetry or the
rate of the windows goes up**, in every box. -/
theorem falls_times_down : FallsTimesDown :=
  fallsTimesDown_of (falls_of keeps_rising Corner.converges Sign.interpolation_of_rules
    Sign.forms_nonneg) Corner.converges adjoint_rule

end GroupApproximation.Growth.Exact

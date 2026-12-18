import GroupApproximation.Growth.Corner.BoxTail
import GroupApproximation.Growth.Exact.Times
import GroupApproximation.Growth.Frame.Least
import GroupApproximation.Growth.Rings.Main
import GroupApproximation.Growth.Sign.Forms

/-!
# Order between two rules at several times

`falls` compares two growth rules with one function of the front at the start and one at a later
time: the correlation `J` of increasing functions goes down when the asymmetry `c` or the rate `k`
of the reversible window moves goes up.  Here the same is proved for any number of times
(`falls_times`).

The rules are exchanged on one interval of time after the other.  What lies before the interval is
moved by the adjoint of the second rule, what lies after it by the first rule (`gap_cons`).  Both
stay increasing, so every interval gives a term that is not negative.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Exact

variable {N m : ℕ} {a b c k c₀ k₀ c₁ k₁ t : ℝ} {F G : Front → ℝ}

/-- **Order between the rules at several times.**  The front is seen by `F` at the start, after the
time `t` by the first function of the list, and so on, and by `G` at the end. -/
def FallsTimes : Prop :=
  ∀ (N m : ℕ) (a b c₀ k₀ c₁ k₁ t : ℝ) (F G : Front → ℝ) (l : List ((Front → ℝ) × ℝ)), 0 < N →
    |a| ≤ 1 → |b| ≤ 1 → |a - b| ≤ 1 / 2 → 0 ≤ c₀ → 0 ≤ k₀ → c₀ ≤ c₁ → k₀ ≤ k₁ → 0 ≤ t →
    Goes F → Goes G → (∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) →
      boxJ N a b (grow N m a b c₁ k₁) ((F, t) :: l) G ≤
        boxJ N a b (grow N m a b c₀ k₀) ((F, t) :: l) G

/-! ### The class of increasing functions -/

theorem Goes.rule (hG : Goes G) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (ht : 0 ≤ t) : Goes ((boxRule N m a b p q k).semi t G) := by
  obtain ⟨D, hG⟩ := hG
  exact ⟨_, hG.semi hp ((le_max_left p q).trans (le_max_left _ k)) hq
    ((le_max_right p q).trans (le_max_left _ k)) hk (le_max_right _ k) ht⟩

theorem goes_chain_rule (hc : 0 ≤ c) (hk : 0 ≤ k) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) (hG : Goes G) : Goes (chain (grow N m a b c k) l G) := by
  induction l with
  | nil => exact hG
  | cons p l ih =>
    obtain ⟨F, t⟩ := p
    have h1 := hl (F, t) List.mem_cons_self
    exact h1.1.mul ((ih fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)).rule (by linarith) hc hk h1.2)

/-! ### The difference of the two rules -/

/-- `B` times the difference of the two means after the time `t`, summed over all fronts with the
weight of the box.  After the time `t` follows the list `l`. -/
noncomputable def gap (N m : ℕ) (a b c₀ k₀ c₁ k₁ : ℝ) (B : Front → ℝ) (t : ℝ)
    (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ) : ℝ :=
  ∑' h, boxWeight N a b h *
    (B h * ((grow N m a b c₀ k₀).semi t (chain (grow N m a b c₀ k₀) l G) h -
      (grow N m a b c₁ k₁).semi t (chain (grow N m a b c₁ k₁) l G) h))

theorem gap_eq (hC : Converges) (hab : |a - b| ≤ 1 / 2) (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀)
    (hc₁ : 0 ≤ c₁) (hk₁ : 0 ≤ k₁) (ht : 0 ≤ t) (hF : Goes F) (hG : Goes G)
    {l : List ((Front → ℝ) × ℝ)} (hl : ∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) :
    gap N m a b c₀ k₀ c₁ k₁ F t l G = boxJ N a b (grow N m a b c₀ k₀) ((F, t) :: l) G -
      boxJ N a b (grow N m a b c₁ k₁) ((F, t) :: l) G := by
  have h1 := (hF.mul ((goes_chain_rule (N := N) (m := m) (a := a) (b := b) hc₀ hk₀ hl hG).rule
    (N := N) (m := m) (a := a) (b := b) (by linarith : 0 ≤ 1 + c₀) hc₀ hk₀ ht)).near' (N := N)
    hC hab
  have h2 := (hF.mul ((goes_chain_rule (N := N) (m := m) (a := a) (b := b) hc₁ hk₁ hl hG).rule
    (N := N) (m := m) (a := a) (b := b) (by linarith : 0 ≤ 1 + c₁) hc₁ hk₁ ht)).near' (N := N)
    hC hab
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.sub h2.hasSum).tsum_eq
  change boxWeight N a b h * (F h *
    ((grow N m a b c₀ k₀).semi t (chain (grow N m a b c₀ k₀) l G) h -
      (grow N m a b c₁ k₁).semi t (chain (grow N m a b c₁ k₁) l G) h)) =
      boxWeight N a b h * (F h *
        (grow N m a b c₀ k₀).semi t (chain (grow N m a b c₀ k₀) l G) h - isUp h) -
      boxWeight N a b h * (F h *
        (grow N m a b c₁ k₁).semi t (chain (grow N m a b c₁ k₁) l G) h - isUp h)
  ring

/-- **The first interval, and the others**, for functions with values in `[-1, 1]`. -/
theorem gap_cons_of (hA : AdjointRule) (hN : 0 < N) (hc₁ : 0 ≤ c₁) (hk₁ : 0 ≤ k₁) (ht : 0 ≤ t)
    {u : ℝ} {l : List ((Front → ℝ) × ℝ)} {B V W : Front → ℝ} (hB : ∀ h, |B h| ≤ 1)
    (tV : ∀ h, |V h| ≤ 1) (tW : ∀ h, |W h| ≤ 1)
    (hV : V = chain (grow N m a b c₀ k₀) ((F, u) :: l) G)
    (hW : W = chain (grow N m a b c₁ k₁) ((F, u) :: l) G)
    (h0 : Summable fun h ↦ boxWeight N a b h *
      |(grow N m a b c₀ k₀).semi t V h - (grow N m a b c₁ k₁).semi t V h|)
    (hd : Summable fun h ↦ boxWeight N a b h * |V h - W h|) :
    gap N m a b c₀ k₀ c₁ k₁ B t ((F, u) :: l) G = gap N m a b c₀ k₀ c₁ k₁ B t [] V +
      Real.exp (cornerRate a b * t) * gap N m a b c₀ k₀ c₁ k₁
        (fun h ↦ (growBack N m a b c₁ k₁).semi t B h * F h) u l G := by
  have h1 := summable_mul hB h0
  obtain ⟨h2, h3⟩ := hA N m a b (1 + c₁) c₁ k₁ t 1 B (fun g ↦ V g - W g) hN (by linarith) hc₁
    hk₁ ht hB hd
  have h4 := summable_mul hB h2
  rw [add_sub_cancel_right, one_mul] at h3
  have h5 : Real.exp (cornerRate a b * t) * gap N m a b c₀ k₀ c₁ k₁
      (fun h ↦ (growBack N m a b c₁ k₁).semi t B h * F h) u l G =
      ∑' h, boxWeight N a b h *
        (B h * (grow N m a b c₁ k₁).semi t (fun g ↦ V g - W g) h) := by
    rw [h3]
    refine congrArg (Real.exp (cornerRate a b * t) * ·) (tsum_congr fun h ↦ ?_)
    rw [hV, hW]
    change boxWeight N a b h * ((growBack N m a b c₁ k₁).semi t B h * F h *
      ((grow N m a b c₀ k₀).semi u (chain (grow N m a b c₀ k₀) l G) h -
        (grow N m a b c₁ k₁).semi u (chain (grow N m a b c₁ k₁) l G) h)) =
      boxWeight N a b h * ((growBack N m a b c₁ k₁).semi t B h *
        (F h * (grow N m a b c₀ k₀).semi u (chain (grow N m a b c₀ k₀) l G) h -
          F h * (grow N m a b c₁ k₁).semi u (chain (grow N m a b c₁ k₁) l G) h))
    ring
  rw [h5]
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.add h4.hasSum).tsum_eq
  rw [← hV, ← hW]
  change boxWeight N a b h * (B h * ((grow N m a b c₀ k₀).semi t V h -
    (grow N m a b c₁ k₁).semi t W h)) =
      boxWeight N a b h * (B h * ((grow N m a b c₀ k₀).semi t V h -
        (grow N m a b c₁ k₁).semi t V h)) +
      boxWeight N a b h * (B h * (grow N m a b c₁ k₁).semi t (fun g ↦ V g - W g) h)
  rw [semi_sub (R := grow N m a b c₁ k₁) (Rings.tame_of_bounded tV) (Rings.tame_of_bounded tW)]
  ring

/-- The same for increasing functions. -/
theorem gap_cons (hC : Converges) (hA : AdjointRule) (hN : 0 < N) (hab : |a - b| ≤ 1 / 2)
    (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀) (hc₁ : 0 ≤ c₁) (hk₁ : 0 ≤ k₁) {B : Front → ℝ} (hB : Goes B)
    (ht : 0 ≤ t) (hG : Goes G) {u : ℝ} {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ (F, u) :: l, Goes p.1 ∧ 0 ≤ p.2) :
    gap N m a b c₀ k₀ c₁ k₁ B t ((F, u) :: l) G =
      gap N m a b c₀ k₀ c₁ k₁ B t [] (chain (grow N m a b c₀ k₀) ((F, u) :: l) G) +
        Real.exp (cornerRate a b * t) * gap N m a b c₀ k₀ c₁ k₁
          (fun h ↦ (growBack N m a b c₁ k₁).semi t B h * F h) u l G := by
  have gV : Goes (chain (grow N m a b c₀ k₀) ((F, u) :: l) G) := goes_chain_rule hc₀ hk₀ hl hG
  have gW : Goes (chain (grow N m a b c₁ k₁) ((F, u) :: l) G) := goes_chain_rule hc₁ hk₁ hl hG
  exact gap_cons_of hA hN hc₁ hk₁ ht hB.abs_le gV.abs_le gW.abs_le rfl rfl
    ((gV.rule (by linarith) hc₀ hk₀ ht).diff (gV.rule (by linarith) hc₁ hk₁ ht) hC hab)
    (gV.diff gW hC hab)

/-- On one interval this is `Falls`. -/
theorem gap_one (hO : Falls) (hC : Converges) (hN : 0 < N) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hab : |a - b| ≤ 1 / 2) (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀) (hc : c₀ ≤ c₁) (hk : k₀ ≤ k₁)
    (ht : 0 ≤ t) (hF : Goes F) (hG : Goes G) : 0 ≤ gap N m a b c₀ k₀ c₁ k₁ F t [] G := by
  rw [gap_eq hC hab hc₀ hk₀ (hc₀.trans hc) (hk₀.trans hk) ht hF hG
    fun p hp ↦ absurd hp List.not_mem_nil]
  obtain ⟨D, hF⟩ := hF
  obtain ⟨E, hG⟩ := hG
  exact sub_nonneg.2 (hO N m a b c₀ k₀ c₁ k₁ t (max D E) F G hN ha hb hab hc₀ hk₀ hc hk ht
    (hF.weaken (le_max_left D E)) (hG.weaken (le_max_right D E)))

theorem gap_nonneg (hO : Falls) (hC : Converges) (hA : AdjointRule) (hN : 0 < N) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hab : |a - b| ≤ 1 / 2) (hc₀ : 0 ≤ c₀) (hk₀ : 0 ≤ k₀) (hc : c₀ ≤ c₁)
    (hk : k₀ ≤ k₁) (hG : Goes G) {l : List ((Front → ℝ) × ℝ)} :
    ∀ {B : Front → ℝ} {t : ℝ}, Goes B → 0 ≤ t → (∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) →
      0 ≤ gap N m a b c₀ k₀ c₁ k₁ B t l G := by
  have hc₁ : 0 ≤ c₁ := hc₀.trans hc
  have hk₁ : 0 ≤ k₁ := hk₀.trans hk
  induction l with
  | nil => exact fun hB ht _ ↦ gap_one hO hC hN ha hb hab hc₀ hk₀ hc hk ht hB hG
  | cons p l ih =>
    obtain ⟨F, u⟩ := p
    intro B t hB ht hl
    have h0 := hl (F, u) List.mem_cons_self
    rw [gap_cons hC hA hN hab hc₀ hk₀ hc₁ hk₁ hB ht hG hl]
    exact add_nonneg
      (gap_one hO hC hN ha hb hab hc₀ hk₀ hc hk ht hB (goes_chain_rule hc₀ hk₀ hl hG))
      (mul_nonneg (Real.exp_pos _).le
        (ih ((hB.rule hc₁ (by linarith) hk₁ ht).mul h0.1) h0.2
          fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)))

theorem fallsTimes_of (hO : Falls) (hC : Converges) (hA : AdjointRule) : FallsTimes := by
  intro N m a b c₀ k₀ c₁ k₁ t F G l hN ha hb hab hc₀ hk₀ hc hk ht hF hG hl
  have h1 := gap_nonneg (m := m) hO hC hA hN ha hb hab hc₀ hk₀ hc hk hG hF ht hl
  rw [gap_eq hC hab hc₀ hk₀ (hc₀.trans hc) (hk₀.trans hk) ht hF hG hl] at h1
  exact sub_nonneg.1 h1

/-- **The correlation of increasing functions at several times goes down when the asymmetry or the
rate of the windows goes up**, in every box. -/
theorem falls_times : FallsTimes :=
  fallsTimes_of (falls_of keeps_rising Corner.converges Sign.interpolation_of_rules
    Sign.forms_nonneg) Corner.converges adjoint_rule

end GroupApproximation.Growth.Exact

import Mathlib
import GroupApproximation.Growth.Frame.ByStart

/-!
# The squeeze start by start, at several times

`StartByStart` compares the rule with window moves and the exclusion process at one time.  Here the
functions `F₁, ..., Fₙ` are read at the beginnings of `n` intervals of time and `G` at the end.  On
each interval the rule is exchanged for the exclusion process; the function that follows is
increasing, so `StartByStart` applies to it.  What went before does no harm: the square of a mean
is at most the mean of the square, and a growth rule only multiplies the weights.

* `apart`: how far two rules are apart along a list, summed over its end pieces.
* `SeveralTimes`, `severalTimes_of`: with window moves and without, the means are close from most
  starts, if this is so for two exclusion processes with different asymmetries. -/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth

/-! ### Means of differences and of squares -/

section Means

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {t : ℝ} {f g : Ω → ℝ}

theorem semi_sub_semi (hf : R.Tame f) (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t f x - R.semi t g x = R.semi t (fun y ↦ f y - g y) x := by
  have h := ((hf.summable t x).hasSum.sub (hg.summable t x).hasSum).tsum_eq
  refine h.symm.trans (tsum_congr fun l ↦ ?_)
  ring

/-- The square of the mean is at most the mean of the square. -/
theorem sq_semi_le (hR : R.Nonneg) (ht : 0 ≤ t) {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : Ω) :
    R.semi t f x ^ 2 ≤ R.semi t (fun y ↦ f y ^ 2) x := by
  obtain ⟨z, hz⟩ : ∃ z, z = R.semi t f x := ⟨_, rfl⟩
  have tf : R.Tame f := Rings.tame_of_bounded hf
  have t2 : R.Tame fun y ↦ f y ^ 2 := Rings.tame_of_bounded (M := M ^ 2) fun y ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
  have h1 := Rings.semi_le_semi hR ht (tf.affine (-z ^ 2) (2 * z)) t2
    (fun y ↦ show -z ^ 2 + 2 * z * f y ≤ f y ^ 2 by linarith [sq_nonneg (f y - z)]) x
  rw [Rings.semi_affine tf, ← hz] at h1
  rw [← hz]
  linarith

/-- The absolute value of the mean is at most the mean of the absolute value. -/
theorem abs_semi_le_semi_abs (hR : R.Nonneg) (ht : 0 ≤ t) {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : Ω) :
    |R.semi t f x| ≤ R.semi t (fun y ↦ |f y|) x := by
  have tf : R.Tame f := Rings.tame_of_bounded hf
  have ta : R.Tame fun y ↦ |f y| := Rings.tame_of_bounded (M := M) fun y ↦ by
    rw [abs_abs]
    exact hf y
  refine abs_le.2 ⟨?_, Rings.semi_le_semi hR ht tf ta (fun y ↦ le_abs_self _) x⟩
  have h1 := Rings.semi_le_semi hR ht (ta.affine 0 (-1)) tf
    (fun y ↦ show 0 + -1 * |f y| ≤ f y by linarith [neg_abs_le (f y)]) x
  rw [Rings.semi_affine ta] at h1
  linarith

end Means

/-! ### Sums over all starts -/

section Sums

variable {N m : ℕ} {a b c k s t : ℝ}

/-- A rule multiplies the weights. -/
theorem tsum_semi (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    {H : Front → ℝ} (hH : Summable fun h ↦ boxWeight N a b h * |H h|) :
    (Summable fun h ↦ boxWeight N a b h * |(grow N m a b c k).semi t H h|) ∧
      ∑' h, boxWeight N a b h * (grow N m a b c k).semi t H h =
        Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * H h := by
  obtain ⟨h1, h2⟩ := hA N m a b (1 + c) c k t 1 (fun _ ↦ 1) H hN (add_nonneg zero_le_one hc) hc hk
    ht (fun _ ↦ by simp) hH
  refine ⟨h1, ?_⟩
  have e : (1 + c - c) * cornerRate a b * t = cornerRate a b * t := by ring
  rw [e] at h2
  simpa only [Rings.semi_const, one_mul] using h2

/-- The case of a function that is not negative. -/
theorem hasSum_semi_of_nonneg (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (ht : 0 ≤ t) {H : Front → ℝ} (h0 : ∀ h, 0 ≤ H h ∧ H h ≤ 1)
    (hH : Summable fun h ↦ boxWeight N a b h * H h) :
    HasSum (fun h ↦ boxWeight N a b h * (grow N m a b c k).semi t H h)
      (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * H h) := by
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  obtain ⟨h1, h2⟩ := tsum_semi (m := m) (k := k) hA hN hc hk ht
    (hH.congr fun h ↦ by rw [abs_of_nonneg (h0 h).1])
  rw [← h2]
  exact (h1.congr fun h ↦ by rw [abs_of_nonneg (Rings.semi_mem hR ht h0 h).1]).hasSum

theorem abs_sub_le_one {X Y : Front → ℝ} (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h : Front) : |X h - Y h| ≤ 1 :=
  abs_le.2 ⟨by linarith [(hX h).1, (hY h).2], by linarith [(hX h).2, (hY h).1]⟩

theorem summable_sq_sub {X Y : Front → ℝ} (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h : Summable fun h ↦ boxWeight N a b h * |X h - Y h|) :
    Summable fun h ↦ boxWeight N a b h * (X h - Y h) ^ 2 := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  refine Summable.of_nonneg_of_le (fun g ↦ mul_nonneg (hw g) (sq_nonneg _)) (fun g ↦ ?_) h
  refine mul_le_mul_of_nonneg_left ?_ (hw g)
  calc (X g - Y g) ^ 2 = |X g - Y g| * |X g - Y g| := by rw [← pow_two, sq_abs]
    _ ≤ |X g - Y g| * 1 := mul_le_mul_of_nonneg_left (abs_sub_le_one hX hY g) (abs_nonneg _)
    _ = |X g - Y g| := mul_one _

theorem exp_split (a b s t : ℝ) : Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) =
    Real.exp (cornerRate a b * (s + t)) := by
  rw [← Real.exp_add, mul_add]

/-- **One interval, squares.**  `Y` and `X` are what follows, for the exclusion process and for the
rule with window moves; `F` is read at the beginning. -/
theorem step_sq (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t) (s : ℝ)
    {F X Y V : Front → ℝ} (hF : Corner.InUnit F) (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h1 : Summable fun h ↦ boxWeight N a b h * |Y h - X h|)
    (h2 : Summable fun h ↦ boxWeight N a b h * (V h - (grow N m a b c k).semi t Y h) ^ 2) :
    Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 ≤
      2 * (Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (V h - (grow N m a b c k).semi t Y h) ^ 2) +
      2 * (Real.exp (cornerRate a b * (s + t)) *
        ∑' h, boxWeight N a b h * (Y h - X h) ^ 2) := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  have h3 := hasSum_semi_of_nonneg (m := m) (k := k) hA hN hc hk ht
    (H := fun h ↦ (Y h - X h) ^ 2) (fun h ↦ ⟨sq_nonneg _, by
      have i := pow_le_one₀ (n := 2) (abs_nonneg _) (abs_sub_le_one hY hX h)
      rwa [sq_abs] at i⟩) (summable_sq_sub hY hX h1)
  have h4 := (h2.hasSum.mul_left 2).add (h3.mul_left 2)
  have h5 : ∀ h, boxWeight N a b h * (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 ≤
      2 * (boxWeight N a b h * (V h - (grow N m a b c k).semi t Y h) ^ 2) +
        2 * (boxWeight N a b h * (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h) := by
    intro h
    have i1 : ((grow N m a b c k).semi t Y h - (grow N m a b c k).semi t X h) ^ 2 ≤
        (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h := by
      rw [semi_sub_semi (R := grow N m a b c k) hY.tame hX.tame]
      exact sq_semi_le hR ht (abs_sub_le_one hY hX) h
    have i2 : F h ^ 2 ≤ 1 := pow_le_one₀ (hF h).1 (hF h).2
    have i3 : (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 ≤
        2 * (V h - (grow N m a b c k).semi t Y h) ^ 2 +
          2 * ((grow N m a b c k).semi t Y h - (grow N m a b c k).semi t X h) ^ 2 := by
      calc (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2
          = F h ^ 2 * (V h - (grow N m a b c k).semi t X h) ^ 2 := by ring
        _ ≤ 1 * (V h - (grow N m a b c k).semi t X h) ^ 2 :=
            mul_le_mul_of_nonneg_right i2 (sq_nonneg _)
        _ ≤ _ := by
            linarith [sq_nonneg (V h - (grow N m a b c k).semi t Y h -
              ((grow N m a b c k).semi t Y h - (grow N m a b c k).semi t X h))]
    calc boxWeight N a b h * (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2
        ≤ boxWeight N a b h * (2 * (V h - (grow N m a b c k).semi t Y h) ^ 2 +
            2 * (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw h)
      _ = _ := by ring
  have h6 : Summable fun h ↦ boxWeight N a b h *
      (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (sq_nonneg _)) h5 h4.summable
  have h7 := mul_le_mul_of_nonneg_left (hasSum_le h5 h6.hasSum h4)
    (Real.exp_pos (cornerRate a b * s)).le
  refine h7.trans (le_of_eq ?_)
  rw [← exp_split]
  ring

/-- **One interval, absolute values.**  `Y` and `Y'` are what follows, for two processes. -/
theorem step_abs (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t) (s : ℝ)
    {Y Y' V : Front → ℝ} (hY : Corner.InUnit Y) (hY' : Corner.InUnit Y')
    (h1 : Summable fun h ↦ boxWeight N a b h * |Y h - Y' h|)
    (h2 : Summable fun h ↦ boxWeight N a b h * |V h - (grow N m a b c k).semi t Y' h|) :
    Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        |V h - (grow N m a b c k).semi t Y h| ≤
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        |V h - (grow N m a b c k).semi t Y' h| +
      Real.exp (cornerRate a b * (s + t)) * ∑' h, boxWeight N a b h * |Y h - Y' h| := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  have h3 := hasSum_semi_of_nonneg (m := m) (k := k) hA hN hc hk ht
    (H := fun h ↦ |Y h - Y' h|) (fun h ↦ ⟨abs_nonneg _, abs_sub_le_one hY hY' h⟩) h1
  have h4 := h2.hasSum.add h3
  have h5 : ∀ h, boxWeight N a b h * |V h - (grow N m a b c k).semi t Y h| ≤
      boxWeight N a b h * |V h - (grow N m a b c k).semi t Y' h| +
        boxWeight N a b h * (grow N m a b c k).semi t (fun h ↦ |Y h - Y' h|) h := by
    intro h
    have i1 : |(grow N m a b c k).semi t Y h - (grow N m a b c k).semi t Y' h| ≤
        (grow N m a b c k).semi t (fun h ↦ |Y h - Y' h|) h := by
      rw [semi_sub_semi (R := grow N m a b c k) hY.tame hY'.tame]
      exact abs_semi_le_semi_abs hR ht (abs_sub_le_one hY hY') h
    have i2 := abs_sub_le (V h) ((grow N m a b c k).semi t Y' h) ((grow N m a b c k).semi t Y h)
    rw [abs_sub_comm ((grow N m a b c k).semi t Y' h)] at i2
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw h)
  have h6 : Summable fun h ↦ boxWeight N a b h * |V h - (grow N m a b c k).semi t Y h| :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (abs_nonneg _)) h5 h4.summable
  have h7 := mul_le_mul_of_nonneg_left (hasSum_le h5 h6.hasSum h4)
    (Real.exp_pos (cornerRate a b * s)).le
  refine h7.trans (le_of_eq ?_)
  rw [← exp_split]
  ring

theorem mass_le_of_cost {x K : ℝ} {B : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.exp x) * B ≤ ENNReal.ofReal K) :
    B ≤ ENNReal.ofReal (Real.exp (-x) * K) :=
  calc B = ENNReal.ofReal (Real.exp (-x)) * (ENNReal.ofReal (Real.exp x) * B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal K := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal (Real.exp (-x) * K) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end Sums

/-! ### Along the list -/

/-- How far two rules are apart along a list of functions and times: the sum over the end pieces of
the list of the integral of `|difference of the means|`, each with the growth of the weights up to
its time.  The function at the beginning of an end piece is left out. -/
noncomputable def apart (N : ℕ) (a b : ℝ) {I : Type*} [Fintype I] (R R' : Rings Front I)
    (G : Front → ℝ) : ℝ → List ((Front → ℝ) × ℝ) → ℝ
  | _, [] => 0
  | s, (_, t) :: l => Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
      |R.semi t (chain R l G) h - R'.semi t (chain R' l G) h| + apart N a b R R' G (s + t) l

/-- **Start by start, at several times.**  `Cheap` says that each function of the list, and `G`, has
an integral of at most `M` on its finite side at its time.  Then the means under the rule with
window moves and under the exclusion process differ, in the square mean over all starts, by at most
a constant times the distance of two exclusion processes, up to a small multiple of `M`. -/
def SeveralTimes : Prop :=
  ∀ (m n : ℕ) (c k ε : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, c ≤ c' ∧
    ∀ t₀ D η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b M : ℝ) (l : List ((Front → ℝ) × ℝ))
      (G : Front → ℝ), |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 0 ≤ M → l.length ≤ n →
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Rising D p.1) → Rising D G →
      Corner.Cheap N a b (ENNReal.ofReal M) 0 l G →
      ∑' h, boxWeight N a b h *
          (chain (grow N m a b c 0) l G h - chain (grow N m a b c k) l G h) ^ 2 ≤
        4 ^ n * apart N a b (grow N m a b c 0) (grow N m a b c' 0) G 0 l + ε * M + η

theorem apart_nonneg (N : ℕ) (a b : ℝ) {I : Type*} [Fintype I] (R R' : Rings Front I)
    (G : Front → ℝ) : ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ), 0 ≤ apart N a b R R' G s l
  | [], _ => le_rfl
  | (_, t) :: l, s => add_nonneg (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun h ↦
      mul_nonneg (Corner.boxWeight_nonneg N a b h) (abs_nonneg _))) (apart_nonneg N a b R R' G l _)

/-- The functions that occur along a list stay in the class `Rising`, uniformly in the box. -/
theorem chain_rising (hK : KeepsRising) (m : ℕ) (r D t₀ : ℝ) : ∀ n : ℕ, ∃ D' : ℝ, D ≤ D' ∧
    ∀ (N : ℕ) (a b c k : ℝ) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), |a| ≤ 1 → |b| ≤ 1 →
      0 ≤ c → 1 + c ≤ r → 0 ≤ k → k ≤ r → l.length ≤ n →
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Rising D p.1) → Rising D G →
      Rising D' (chain (grow N m a b c k) l G)
  | 0 => ⟨D, le_rfl, fun N a b c k l G _ _ _ _ _ _ hl _ hG ↦ by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
      exact hG⟩
  | n + 1 => by
    obtain ⟨D₁, h1, h2⟩ := chain_rising hK m r D t₀ n
    obtain ⟨D₂, h3⟩ := hK m r D₁ t₀
    obtain ⟨D₃, h4⟩ := hK m r (max D₁ D₂) t₀
    refine ⟨max D₁ D₃, h1.trans (le_max_left _ _), ?_⟩
    intro N a b c k l G ha hb hc hcr hk hkr hl hp hG
    rcases l with _ | ⟨⟨F, t⟩, l⟩
    · exact hG.weaken (h1.trans (le_max_left _ _))
    · obtain ⟨ht1, htt, hF⟩ := hp (F, t) List.mem_cons_self
      have ht0 : 0 ≤ t := zero_le_one.trans ht1
      have hc' : c ≤ r := by linarith
      have hc1 : 0 ≤ 1 + c := by linarith
      have h5 := h2 N a b c k l G ha hb hc hcr hk hkr (Nat.le_of_succ_le_succ hl)
        (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')) hG
      have h6 := (h3 N a b (1 + c) c k t _ _ ha hb hc1 hcr hc hc' hk hkr ht0 htt h5 h5).1
      exact ((h4 N a b (1 + c) c k t F _ ha hb hc1 hcr hc hc' hk hkr ht0 htt
        (hF.weaken (h1.trans (le_max_left _ _))) (h6.weaken (le_max_right _ _))).2).weaken
        (le_max_right _ _)

/-- **Start by start at several times**, from the case of one time. -/
theorem severalTimes_of (hK : KeepsRising) (hC : Converges) (hA : AdjointRule)
    (hS : StartByStart) : SeveralTimes := by
  intro m n c k ε hc hk hε
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨c', hcc, h1⟩ := hS m c k (ε / (4 ^ n * (n + 1))) hc hk (by positivity)
  have hc0 : 0 ≤ c' := hc.trans hcc
  refine ⟨c', hcc, fun t₀ D η hη ↦ ?_⟩
  obtain ⟨D₁, hD, h2⟩ := chain_rising hK m (1 + c' + k) D t₀ n
  obtain ⟨D₂, h3⟩ := hK m (1 + c' + k) D₁ t₀
  obtain ⟨N₁, h5⟩ := h1 t₀ D₁ (η / (4 ^ n * Real.exp (n * |t₀|))) (by positivity)
  refine ⟨max N₁ 1, fun N hN a b M l G ha hb hM hln hl hG hcheap ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have ha1 : |a| ≤ 1 := ha.trans (by norm_num)
  have hb1 : |b| ≤ 1 := hb.trans (by norm_num)
  have hab : |a - b| ≤ 1 / 2 := by
    have i1 := abs_le.1 ha
    have i2 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩
  have hrate : |cornerRate a b| ≤ 1 := by
    have i1 := Real.abs_tanh_lt_one a
    have i2 := Real.abs_tanh_lt_one b
    rw [abs_lt] at i1 i2
    rw [cornerRate]
    exact abs_le.2 ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have unit : ∀ {E : ℝ} {X : Front → ℝ}, Rising E X → Corner.InUnit X := fun hX h ↦
    ⟨hX.nonneg h, hX.le_one h⟩
  -- the error of one interval
  obtain ⟨E, hE⟩ : ∃ E, E = ε / (4 ^ n * (n + 1)) * ((n + 1) * M) +
    η / (4 ^ n * Real.exp (n * |t₀|)) * Real.exp (n * |t₀|) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have key : ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ), 0 ≤ s → l.length ≤ n →
      s + l.length * |t₀| ≤ n * |t₀| → (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Rising D p.1) →
      Corner.Cheap N a b (ENNReal.ofReal M) s l G →
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
          (chain (grow N m a b c 0) l G h - chain (grow N m a b c k) l G h) ^ 2 ≤
        4 ^ l.length * (apart N a b (grow N m a b c 0) (grow N m a b c' 0) G s l + E) ∧
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
          |chain (grow N m a b c 0) l G h - chain (grow N m a b c' 0) l G h| ≤
        apart N a b (grow N m a b c 0) (grow N m a b c' 0) G s l := by
    intro l
    induction l with
    | nil =>
      intro s _ _ _ _ _
      constructor
      · have e : ∀ h, boxWeight N a b h * (G h - G h) ^ 2 = 0 := fun h ↦ by ring
        change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * (G h - G h) ^ 2 ≤
          4 ^ 0 * (0 + E)
        rw [tsum_congr e, tsum_zero, mul_zero, pow_zero, one_mul, zero_add]
        exact hE0
      · have e : ∀ h, boxWeight N a b h * |G h - G h| = 0 := fun h ↦ by
          rw [sub_self, abs_zero, mul_zero]
        change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * |G h - G h| ≤ 0
        rw [tsum_congr e, tsum_zero, mul_zero]
    | cons p l ih =>
      obtain ⟨F, t⟩ := p
      intro s hs hlen hsum hp hch
      obtain ⟨ht1, htt, hF⟩ := hp (F, t) List.mem_cons_self
      obtain ⟨-, -, hch'⟩ := hch
      have ht0 : 0 ≤ t := zero_le_one.trans ht1
      have hp' : ∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Rising D p.1 := fun p hp1 ↦
        hp p (List.mem_cons_of_mem _ hp1)
      have hlen' : l.length ≤ n := (Nat.le_succ _).trans hlen
      have hsum' : s + t + l.length * |t₀| ≤ n * |t₀| := by
        have i1 : (((F, t) :: l).length : ℝ) = l.length + 1 := by
          rw [List.length_cons, Nat.cast_add_one]
        rw [i1, add_mul, one_mul] at hsum
        linarith [le_abs_self t₀]
      obtain ⟨ih1, ih2⟩ := ih (s + t) (add_nonneg hs ht0) hlen' hsum' hp' hch'
      -- what follows this interval, for the three rules
      obtain ⟨X, hX⟩ : ∃ X, X = chain (grow N m a b c k) l G := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = chain (grow N m a b c 0) l G := ⟨_, rfl⟩
      obtain ⟨Y', hY'⟩ : ∃ Y', Y' = chain (grow N m a b c' 0) l G := ⟨_, rfl⟩
      have rX : Rising D₁ X := by
        rw [hX]
        exact h2 N a b c k l G ha1 hb1 hc (by linarith) hk (by linarith) hlen' hp' hG
      have rY : Rising D₁ Y := by
        rw [hY]
        exact h2 N a b c 0 l G ha1 hb1 hc (by linarith) le_rfl (by linarith) hlen' hp' hG
      have rY' : Rising D₁ Y' := by
        rw [hY']
        exact h2 N a b c' 0 l G ha1 hb1 hc0 (by linarith) le_rfl (by linarith) hlen' hp' hG
      have rV : ∀ {γ κ : ℝ} {Z : Front → ℝ}, 0 ≤ γ → γ ≤ c' → 0 ≤ κ → κ ≤ k → Rising D₁ Z →
          Rising D₂ ((grow N m a b γ κ).semi t Z) := fun {γ κ Z} i1 i2 i3 i4 hZ ↦
        (h3 N a b (1 + γ) γ κ t Z Z ha1 hb1 (by linarith) (by linarith) i1 (by linarith) i3
          (by linarith) ht0 htt hZ hZ).1
      -- the price of what follows
      have cost := (Corner.forward hA hN0 hc le_rfl (m := m) (k := 0) l (s + t) hch').2
      rw [← hY] at cost
      have cost' : Corner.cost N a b (s + t) Y ≤ ENNReal.ofReal ((n + 1) * M) := by
        refine cost.trans ?_
        have i1 : ((l.length + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (n + 1) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          exact_mod_cast Nat.succ_le_succ hlen'
        rw [ENNReal.ofReal_mul hn.le]
        exact mul_le_mul' i1 le_rfl
      have one := (h5 N hN1 a b t (Real.exp (-(cornerRate a b * (s + t))) * ((n + 1) * M)) Y ha hb
        ht1 htt (by positivity) rY (mass_le_of_cost cost')).2.2
      change ∑' h, boxWeight N a b h * ((grow N m a b c 0).semi t Y h -
          (grow N m a b c k).semi t Y h) ^ 2 ≤
        ∑' h, boxWeight N a b h * |(grow N m a b c 0).semi t Y h -
          (grow N m a b c' 0).semi t Y h| + ε / (4 ^ n * (n + 1)) * (Real.exp (cornerRate a b * t) *
            (Real.exp (-(cornerRate a b * (s + t))) * ((n + 1) * M))) +
          η / (4 ^ n * Real.exp (n * |t₀|)) at one
      have one' := mul_le_mul_of_nonneg_left one (Real.exp_pos (cornerRate a b * s)).le
      have price : Real.exp (cornerRate a b * s) * (ε / (4 ^ n * (n + 1)) *
            (Real.exp (cornerRate a b * t) *
              (Real.exp (-(cornerRate a b * (s + t))) * ((n + 1) * M))) +
          η / (4 ^ n * Real.exp (n * |t₀|))) ≤ E := by
        have i1 : Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) *
            Real.exp (-(cornerRate a b * (s + t))) = 1 := by
          rw [exp_split, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have i2 : Real.exp (cornerRate a b * s) ≤ Real.exp (n * |t₀|) := by
          refine Real.exp_le_exp.2 ?_
          have i3 : cornerRate a b * s ≤ 1 * s :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hrate) hs
          have i4 : 0 ≤ (((F, t) :: l).length : ℝ) * |t₀| := by positivity
          linarith
        have i5 : 0 ≤ η / (4 ^ n * Real.exp (n * |t₀|)) := by positivity
        calc _ = ε / (4 ^ n * (n + 1)) * ((Real.exp (cornerRate a b * s) *
                Real.exp (cornerRate a b * t) * Real.exp (-(cornerRate a b * (s + t)))) *
                  ((n + 1) * M)) +
              η / (4 ^ n * Real.exp (n * |t₀|)) * Real.exp (cornerRate a b * s) := by ring
          _ ≤ E := by
            rw [i1, one_mul, hE]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left i2 i5)
      have sY' : Summable fun h ↦ boxWeight N a b h *
          |(grow N m a b c 0).semi t Y h - (grow N m a b c' 0).semi t Y' h| :=
        summable_abs_sub hC hab (rV hc hcc le_rfl hk rY) (rV hc0 le_rfl le_rfl hk rY')
      have sq := step_sq (m := m) (k := k) hA hN0 hc hk ht0 s (V := (grow N m a b c 0).semi t Y)
        (unit hF) (unit rX) (unit rY) (summable_abs_sub hC hab rY rX)
        (summable_sq_sub (unit (rV hc hcc le_rfl hk rY)) (unit (rV hc hcc hk le_rfl rY))
          (summable_abs_sub hC hab (rV hc hcc le_rfl hk rY) (rV hc hcc hk le_rfl rY)))
      have ab := step_abs (m := m) (k := 0) hA hN0 hc0 le_rfl ht0 s
        (V := (grow N m a b c 0).semi t Y) (unit rY) (unit rY')
        (summable_abs_sub hC hab rY rY') sY'
      have a0 := apart_nonneg N a b (grow N m a b c 0) (grow N m a b c' 0) G l (s + t)
      have g0 : 0 ≤ Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
          |(grow N m a b c 0).semi t Y h - (grow N m a b c' 0).semi t Y' h| :=
        mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun h ↦ mul_nonneg (hw h) (abs_nonneg _))
      rw [← hX, ← hY] at ih1
      rw [← hY, ← hY'] at ih2
      have p1 : (1 : ℝ) ≤ 4 ^ l.length := one_le_pow₀ (by norm_num)
      constructor
      · change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            (F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              F h * (grow N m a b c k).semi t (chain (grow N m a b c k) l G) h) ^ 2 ≤
          4 ^ (l.length + 1) * (Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            |(grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h| +
            apart N a b (grow N m a b c 0) (grow N m a b c' 0) G (s + t) l + E)
        rw [← hX, ← hY, ← hY', pow_succ]
        linarith [mul_nonneg (sub_nonneg.2 p1) g0, mul_nonneg (sub_nonneg.2 p1) a0,
          mul_nonneg (sub_nonneg.2 p1) hE0]
      · change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            |F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              F h * (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h| ≤
          Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            |(grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h| +
            apart N a b (grow N m a b c 0) (grow N m a b c' 0) G (s + t) l
        rw [← hY, ← hY']
        refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) a0
        have i1 : ∀ h, boxWeight N a b h * |F h * (grow N m a b c 0).semi t Y h -
            F h * (grow N m a b c' 0).semi t Y' h| ≤ boxWeight N a b h *
              |(grow N m a b c 0).semi t Y h - (grow N m a b c' 0).semi t Y' h| := by
          intro h
          refine mul_le_mul_of_nonneg_left ?_ (hw h)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hF.nonneg h)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hF.le_one h)
        exact Summable.tsum_le_tsum i1 (Summable.of_nonneg_of_le
          (fun h ↦ mul_nonneg (hw h) (abs_nonneg _)) i1 sY') sY'
  have first := (key l 0 le_rfl hln (by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hln) (abs_nonneg _)) hl hcheap).1
  rw [mul_zero, Real.exp_zero, one_mul] at first
  have a0 := apart_nonneg N a b (grow N m a b c 0) (grow N m a b c' 0) G l 0
  have p1 : (4 : ℝ) ^ l.length ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hln
  have eE : 4 ^ n * E = ε * M + η := by
    have i1 : (4 : ℝ) ^ n * (n + 1) ≠ 0 := (mul_pos h4 hn).ne'
    have i2 : (4 : ℝ) ^ n * Real.exp (n * |t₀|) ≠ 0 := (mul_pos h4 (Real.exp_pos _)).ne'
    calc 4 ^ n * E = ε / (4 ^ n * (n + 1)) * (4 ^ n * (n + 1)) * M +
          η / (4 ^ n * Real.exp (n * |t₀|)) * (4 ^ n * Real.exp (n * |t₀|)) := by
            rw [hE]
            ring
      _ = ε * M + η := by rw [div_mul_cancel₀ _ i1, div_mul_cancel₀ _ i2]
  calc _ ≤ _ := first
    _ ≤ 4 ^ n * (apart N a b (grow N m a b c 0) (grow N m a b c' 0) G 0 l + E) :=
        mul_le_mul_of_nonneg_right p1 (add_nonneg a0 hE0)
    _ = _ := by rw [mul_add, eE, add_assoc]

end GroupApproximation.Growth

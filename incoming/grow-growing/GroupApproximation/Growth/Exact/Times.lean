import GroupApproximation.Growth.Exact.Loss

/-!
# Several times: only pairs of functions count

The quantity `J` for several times and test functions is compared for the exclusion processes with
the asymmetries `0` and `c`.  The difference is a sum over the intervals of time.  The term of an
interval is a `loss`: on the left stands everything before the interval, moved by the adjoint of the
process with parameter `c`; on the right everything after it, moved by the process with parameter
`0` (`lag_cons`).

If every test function is covered by a list of simple functions, then what lies before the interval
is covered by the simple functions of the earlier times, moved up to the interval, and likewise for
what lies after it.  And a loss on a part of an interval is at most the loss on the whole interval
(`loss_middle_le`).  So the difference is at most a constant times the largest loss of one simple
function at one time and another one at a later time, each loss multiplied by the growth of the
weight up to the earlier time, `exp (cornerRate a b * s)` for the time `s` (`lag_le`).
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Exact

variable {N m : ℕ} {a b c s t : ℝ} {F G : Front → ℝ}

/-! ### One interval in two parts -/

/-- The adjoint of the exclusion process. -/
theorem pull (hA : AdjointRule) (hr : InRange N a b c) (ht : 0 ≤ t) {B d : Front → ℝ} {M : ℝ}
    (hB : ∀ h, |B h| ≤ M) (hd : Summable fun h ↦ boxWeight N a b h * |d h|) :
    ∑' h, boxWeight N a b h * (B h * (grow N m a b c 0).semi t d h) =
      Real.exp (cornerRate a b * t) *
        ∑' h, boxWeight N a b h * ((growBack N m a b c 0).semi t B h * d h) := by
  have h1 := (hA N m a b (1 + c) c 0 t M B d hr.size (by linarith [hr.rate]) hr.rate le_rfl ht hB
    hd).2
  rwa [add_sub_cancel_right, one_mul] at h1

theorem pull_summable (hA : AdjointRule) (hr : InRange N a b c) (ht : 0 ≤ t) {d : Front → ℝ}
    (hd : Summable fun h ↦ boxWeight N a b h * |d h|) :
    Summable fun h ↦ boxWeight N a b h * |(grow N m a b c 0).semi t d h| :=
  (hA N m a b (1 + c) c 0 t 0 (fun _ ↦ 0) d hr.size (by linarith [hr.rate]) hr.rate le_rfl ht
    (fun _ ↦ abs_zero.le) hd).1

theorem semi_sub {Ω I : Type*} [Fintype I] {R : Rings Ω I} {f g : Ω → ℝ} (hf : R.Tame f)
    (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ f y - g y) x = R.semi t f x - R.semi t g x := by
  have h1 := semi_lin hf hg 1 (-1) t x
  have e : (fun y ↦ 1 * f y + -1 * g y) = fun y ↦ f y - g y := funext fun y ↦ by ring
  rw [e] at h1
  rw [h1]
  ring

theorem lead_add (hc : 0 ≤ c) (ht : 0 ≤ t) (hG : Goes G) (h : Front) :
    lead N m a b c (s + t) G h = lead N m a b c s ((grow N m a b 0 0).semi t G) h +
      (grow N m a b c 0).semi s (lead N m a b c t G) h := by
  have e : (grow N m a b c 0).semi s (lead N m a b c t G) h =
      (grow N m a b c 0).semi s ((grow N m a b 0 0).semi t G) h -
        (grow N m a b c 0).semi s ((grow N m a b c 0).semi t G) h :=
    semi_sub (hG.grow le_rfl ht).tame (hG.grow hc ht).tame s h
  rw [e]
  unfold lead
  rw [Rings.semi_add (R := grow N m a b 0 0) hG.tame,
    Rings.semi_add (R := grow N m a b c 0) hG.tame]
  ring

/-- **The loss on an interval in two parts.** -/
theorem loss_add (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hF : Goes F) (hG : Goes G) :
    loss N m a b c (s + t) F G = loss N m a b c s F ((grow N m a b 0 0).semi t G) +
      Real.exp (cornerRate a b * s) * loss N m a b c t ((growBack N m a b c 0).semi s F) G := by
  have h1 := summable_loss (m := m) hC hr hs
    (hG.grow (N := N) (m := m) (a := a) (b := b) le_rfl ht) hF.abs_le
  have h2 := summable_lead (m := m) hC hr ht hG
  have h3 := summable_mul hF.abs_le (pull_summable (m := m) hA hr hs h2)
  have h4 : Real.exp (cornerRate a b * s) *
      loss N m a b c t ((growBack N m a b c 0).semi s F) G =
      ∑' h, boxWeight N a b h * (F h * (grow N m a b c 0).semi s (lead N m a b c t G) h) :=
    (pull hA hr hs hF.abs_le h2).symm
  rw [h4]
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.add h3.hasSum).tsum_eq
  change boxWeight N a b h * (F h * lead N m a b c (s + t) G h) =
    boxWeight N a b h * (F h * lead N m a b c s ((grow N m a b 0 0).semi t G) h) +
      boxWeight N a b h * (F h * (grow N m a b c 0).semi s (lead N m a b c t G) h)
  rw [lead_add hr.rate ht hG]
  ring

/-- **The loss in the middle of an interval is at most the loss on the whole interval.** -/
theorem loss_middle_le (hO : Falls) (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c)
    {r u : ℝ} (hr0 : 0 ≤ r) (ht : 0 ≤ t) (hu : 0 ≤ u) (hF : Goes F) (hG : Goes G) :
    Real.exp (cornerRate a b * r) * loss N m a b c t ((growBack N m a b c 0).semi r F)
      ((grow N m a b 0 0).semi u G) ≤ loss N m a b c (r + (t + u)) F G := by
  have gF : Goes ((growBack N m a b c 0).semi r F) := hF.growBack hr.rate hr0
  have h1 := loss_nonneg (m := m) hO hC hr hr0 hF
    (hG.grow (N := N) (m := m) (a := a) (b := b) le_rfl (add_nonneg ht hu))
  have h2 := loss_nonneg (m := m) hO hC hr hu (gF.growBack (N := N) (m := m) (a := a) (b := b)
    hr.rate ht) hG
  have h3 := mul_nonneg (Real.exp_pos (cornerRate a b * t)).le h2
  rw [loss_add hC hA hr hr0 (add_nonneg ht hu) hF hG, loss_add hC hA hr ht hu gF hG]
  have h4 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h3 :
    loss N m a b c t ((growBack N m a b c 0).semi r F) ((grow N m a b 0 0).semi u G) ≤ _)
    (Real.exp_pos (cornerRate a b * r)).le
  linarith

/-! ### Several times -/

theorem goes_chain (hc : 0 ≤ c) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) (hG : Goes G) : Goes (chain (grow N m a b c 0) l G) := by
  induction l with
  | nil => exact hG
  | cons p l ih =>
    obtain ⟨F, t⟩ := p
    have h1 := hl (F, t) List.mem_cons_self
    exact h1.1.mul ((ih fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)).grow hc h1.2)

/-- The difference of the two processes, for a function `B` of the front at the start, a time `t`
without test functions, and then the list `l`. -/
noncomputable def lag (N m : ℕ) (a b c : ℝ) (B : Front → ℝ) (t : ℝ) (l : List ((Front → ℝ) × ℝ))
    (G : Front → ℝ) : ℝ :=
  ∑' h, boxWeight N a b h * (B h * ((grow N m a b 0 0).semi t (chain (grow N m a b 0 0) l G) h -
    (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h))

/-- `J` for the two processes. -/
theorem lag_eq (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hF : Goes F) (hG : Goes G)
    {l : List ((Front → ℝ) × ℝ)} (hl : ∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) :
    lag N m a b c F t l G = boxJ N a b (grow N m a b 0 0) ((F, t) :: l) G -
      boxJ N a b (grow N m a b c 0) ((F, t) :: l) G := by
  have h1 := (hF.mul ((goes_chain (N := N) (m := m) (a := a) (b := b) le_rfl hl hG).grow (N := N)
    (m := m) (a := a) (b := b) le_rfl ht)).near' (N := N) hC hr.close
  have h2 := (hF.mul ((goes_chain (N := N) (m := m) (a := a) (b := b) hr.rate hl hG).grow (N := N)
    (m := m) (a := a) (b := b) hr.rate ht)).near' (N := N) hC hr.close
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.sub h2.hasSum).tsum_eq
  change boxWeight N a b h * (F h * ((grow N m a b 0 0).semi t (chain (grow N m a b 0 0) l G) h -
    (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h)) =
      boxWeight N a b h * (F h * (grow N m a b 0 0).semi t (chain (grow N m a b 0 0) l G) h -
        isUp h) -
      boxWeight N a b h * (F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
        isUp h)
  ring

/-- **The first interval, and the others.** -/
theorem lag_cons (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c) {B : Front → ℝ}
    (hB : Goes B) (ht : 0 ≤ t) (hG : Goes G) {u : ℝ} {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ (F, u) :: l, Goes p.1 ∧ 0 ≤ p.2) :
    lag N m a b c B t ((F, u) :: l) G =
      loss N m a b c t B (chain (grow N m a b 0 0) ((F, u) :: l) G) +
        Real.exp (cornerRate a b * t) *
          lag N m a b c (fun h ↦ (growBack N m a b c 0).semi t B h * F h) u l G := by
  obtain ⟨V, hV⟩ : ∃ V, V = chain (grow N m a b 0 0) ((F, u) :: l) G := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = chain (grow N m a b c 0) ((F, u) :: l) G := ⟨_, rfl⟩
  have gV : Goes V := by rw [hV]; exact goes_chain le_rfl hl hG
  have gW : Goes W := by rw [hW]; exact goes_chain hr.rate hl hG
  have h1 := summable_loss (m := m) hC hr ht gV hB.abs_le
  have h2 := gV.diff (N := N) gW hC hr.close
  have h3 := summable_mul hB.abs_le (pull_summable (m := m) hA hr ht h2)
  have h4 : Real.exp (cornerRate a b * t) *
      lag N m a b c (fun h ↦ (growBack N m a b c 0).semi t B h * F h) u l G =
      ∑' h, boxWeight N a b h * (B h * (grow N m a b c 0).semi t (fun g ↦ V g - W g) h) := by
    rw [pull hA hr ht hB.abs_le h2]
    refine congrArg (Real.exp (cornerRate a b * t) * ·) (tsum_congr fun h ↦ ?_)
    rw [hV, hW]
    change boxWeight N a b h * ((growBack N m a b c 0).semi t B h * F h *
      ((grow N m a b 0 0).semi u (chain (grow N m a b 0 0) l G) h -
        (grow N m a b c 0).semi u (chain (grow N m a b c 0) l G) h)) =
      boxWeight N a b h * ((growBack N m a b c 0).semi t B h *
        (F h * (grow N m a b 0 0).semi u (chain (grow N m a b 0 0) l G) h -
          F h * (grow N m a b c 0).semi u (chain (grow N m a b c 0) l G) h))
    ring
  rw [h4, ← hV]
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.add h3.hasSum).tsum_eq
  rw [← hV, ← hW]
  change boxWeight N a b h * (B h * ((grow N m a b 0 0).semi t V h -
    (grow N m a b c 0).semi t W h)) = boxWeight N a b h * (B h * lead N m a b c t V h) +
      boxWeight N a b h * (B h * (grow N m a b c 0).semi t (fun g ↦ V g - W g) h)
  rw [semi_sub (R := grow N m a b c 0) gV.tame gW.tame]
  unfold lead
  ring

theorem lag_nonneg (hO : Falls) (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c)
    (hG : Goes G) {l : List ((Front → ℝ) × ℝ)} : ∀ {B : Front → ℝ} {t : ℝ}, Goes B → 0 ≤ t →
      (∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) → 0 ≤ lag N m a b c B t l G := by
  induction l with
  | nil => exact fun hB ht _ ↦ loss_nonneg hO hC hr ht hB hG
  | cons p l ih =>
    obtain ⟨F, u⟩ := p
    intro B t hB ht hl
    have h0 := hl (F, u) List.mem_cons_self
    rw [lag_cons hC hA hr hB ht hG hl]
    exact add_nonneg (loss_nonneg hO hC hr ht hB (goes_chain le_rfl hl hG))
      (mul_nonneg (Real.exp_pos _).le (ih ((hB.growBack hr.rate ht).mul h0.1) h0.2
        fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)))

/-! ### Simple functions -/

/-- A test function, a list of simple functions that covers it, and the time that follows. -/
abbrev Stage : Type :=
  (Front → ℝ) × List (Front → ℝ) × ℝ

/-- The stages without the simple functions. -/
def plain (L : List Stage) : List ((Front → ℝ) × ℝ) :=
  L.map fun q ↦ (q.1, q.2.2)

/-- The list `𝓕` covers `F`, and everything rises. -/
structure Dressed (C : ℝ) (F : Front → ℝ) (𝓕 : List (Front → ℝ)) : Prop where
  goes : Goes F
  all : ∀ A ∈ 𝓕, Goes A
  ne : 𝓕 ≠ []
  covers : Covers C 𝓕 F

/-- The simple functions of the later times, each with the time until then. -/
def later (𝓖 : List (Front → ℝ)) : List Stage → List ((Front → ℝ) × ℝ)
  | [] => 𝓖.map fun A ↦ (A, 0)
  | (_, 𝓕, t) :: L => 𝓕.map (fun A ↦ (A, 0)) ++ (later 𝓖 L).map fun p ↦ (p.1, t + p.2)

/-- The number of simple functions. -/
def count (𝓖 : List (Front → ℝ)) : List Stage → ℕ
  | [] => 𝓖.length
  | (_, 𝓕, _) :: L => 𝓕.length + count 𝓖 L

/-- For all pairs of simple functions at different times the loss, multiplied by the growth of the
weight up to the earlier time, is at most `δ`.  The list `𝓟` contains the earlier simple functions,
each with the time that has passed since then; `s` is the present time, and `t` the time until the
next stage.  So the earlier time is `s - p.2`. -/
def PairsLe (N m : ℕ) (a b c δ : ℝ) (𝓖 : List (Front → ℝ)) :
    ℝ → List ((Front → ℝ) × ℝ) → ℝ → List Stage → Prop
  | s, 𝓟, t, [] => ∀ p ∈ 𝓟, ∀ q ∈ later 𝓖 [],
      Real.exp (cornerRate a b * (s - p.2)) * loss N m a b c (p.2 + (t + q.2)) p.1 q.1 ≤ δ
  | s, 𝓟, t, (F, 𝓕, u) :: L => (∀ p ∈ 𝓟, ∀ q ∈ later 𝓖 ((F, 𝓕, u) :: L),
      Real.exp (cornerRate a b * (s - p.2)) * loss N m a b c (p.2 + (t + q.2)) p.1 q.1 ≤ δ) ∧
      PairsLe N m a b c δ 𝓖 (s + t)
        (𝓟.map (fun p ↦ (p.1, t + p.2)) ++ 𝓕.map fun A ↦ (A, 0)) u L

theorem PairsLe.now {δ : ℝ} {𝓖 : List (Front → ℝ)} {𝓟 : List ((Front → ℝ) × ℝ)} {L : List Stage}
    (h : PairsLe N m a b c δ 𝓖 s 𝓟 t L) : ∀ p ∈ 𝓟, ∀ q ∈ later 𝓖 L,
      Real.exp (cornerRate a b * (s - p.2)) * loss N m a b c (p.2 + (t + q.2)) p.1 q.1 ≤ δ := by
  cases L with
  | nil => exact h
  | cons q L =>
    obtain ⟨F, 𝓕, u⟩ := q
    exact h.1

section Later

variable {C : ℝ} {𝓖 : List (Front → ℝ)} {L : List Stage}

theorem length_later : ∀ L : List Stage, (later 𝓖 L).length = count 𝓖 L
  | [] => List.length_map _
  | (F, 𝓕, u) :: L => by
    rw [later, count, List.length_append, List.length_map, List.length_map, length_later L]

theorem later_ne (h𝓖 : 𝓖 ≠ []) (hL : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1) :
    later 𝓖 L ≠ [] := by
  cases L with
  | nil => exact fun e ↦ h𝓖 (List.map_eq_nil_iff.1 e)
  | cons q L =>
    obtain ⟨F, 𝓕, u⟩ := q
    intro e
    exact (hL (F, 𝓕, u) List.mem_cons_self).2.ne
      (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 e).1)

theorem goes_later (h𝓖 : ∀ A ∈ 𝓖, Goes A) (hL : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1) :
    ∀ p ∈ later 𝓖 L, Goes p.1 ∧ 0 ≤ p.2 := by
  induction L with
  | nil =>
    intro p hp
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hp
    exact ⟨h𝓖 A hA, le_rfl⟩
  | cons q L ih =>
    obtain ⟨F, 𝓕, u⟩ := q
    have h0 := hL (F, 𝓕, u) List.mem_cons_self
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hp
      exact ⟨h0.2.all A hA, le_rfl⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      have h1 := ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) p' hp'
      exact ⟨h1.1, add_nonneg h0.1 h1.2⟩

theorem good_plain (hL : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1) :
    ∀ p ∈ plain L, Goes p.1 ∧ 0 ≤ p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨(hL q hq).2.goes, (hL q hq).1⟩

/-- A list of functions, each moved by the time that stands with it. -/
theorem map_zero_moved {I : Type*} [Fintype I] {R : Rings Front I} {𝓕 : List (Front → ℝ)}
    (h𝓕 : ∀ A ∈ 𝓕, Goes A) :
    (𝓕.map fun A ↦ (A, (0 : ℝ))).map (fun p ↦ R.semi p.2 p.1) = 𝓕 := by
  rw [List.map_map]
  refine (List.map_congr_left fun A hA ↦ ?_).trans (List.map_id 𝓕)
  exact Rings.semi_zero (h𝓕 A hA).tame

theorem map_add_moved {I : Type*} [Fintype I] {R : Rings Front I} {𝓟 : List ((Front → ℝ) × ℝ)}
    (h𝓟 : ∀ p ∈ 𝓟, Goes p.1 ∧ 0 ≤ p.2) (t : ℝ) :
    (𝓟.map fun p ↦ (p.1, t + p.2)).map (fun p ↦ R.semi p.2 p.1) =
      (𝓟.map fun p ↦ R.semi p.2 p.1).map (R.semi t) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun p hp ↦ Rings.semi_add (h𝓟 p hp).1.tame t p.2

/-- The later simple functions, moved back to the present, cover what is to come. -/
theorem covers_later (hG : Dressed C G 𝓖) (hL : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1) :
    Covers C ((later 𝓖 L).map fun p ↦ (grow N m a b 0 0).semi p.2 p.1)
      (chain (grow N m a b 0 0) (plain L) G) := by
  induction L with
  | nil =>
    have e := map_zero_moved (R := grow N m a b 0 0) hG.all
    simp only [later, plain, List.map_nil, chain]
    rw [e]
    exact hG.covers
  | cons q L ih =>
    obtain ⟨F, 𝓕, u⟩ := q
    have h0 := hL (F, 𝓕, u) List.mem_cons_self
    have hL' : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1 :=
      fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have g1 := goes_later hG.all hL'
    have g2 : Goes (chain (grow N m a b 0 0) (plain L) G) :=
      goes_chain le_rfl (good_plain hL') hG.goes
    have g3 : ∀ A ∈ (later 𝓖 L).map fun p ↦ (grow N m a b 0 0).semi p.2 p.1, Goes A :=
      fun A hA ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
        exact (g1 p hp).1.grow le_rfl (g1 p hp).2
    have h1 : Covers C (((later 𝓖 L).map fun p ↦ (grow N m a b 0 0).semi p.2 p.1).map
        ((grow N m a b 0 0).semi u))
        ((grow N m a b 0 0).semi u (chain (grow N m a b 0 0) (plain L) G)) :=
      (ih hL').semi g3 g2 (by norm_num) le_rfl h0.1
    have h2 := h0.2.covers.mul h1 h0.2.goes (g2.grow le_rfl h0.1)
    have e : (later 𝓖 ((F, 𝓕, u) :: L)).map (fun p ↦ (grow N m a b 0 0).semi p.2 p.1) =
        𝓕 ++ ((later 𝓖 L).map fun p ↦ (grow N m a b 0 0).semi p.2 p.1).map
          ((grow N m a b 0 0).semi u) := by
      rw [later, List.map_append, map_zero_moved (R := grow N m a b 0 0) h0.2.all,
        map_add_moved (R := grow N m a b 0 0) g1]
    rw [e]
    exact h2

end Later

theorem sum_map_le {α : Type*} {l : List α} {f : α → ℝ} {δ : ℝ} (h : ∀ x ∈ l, f x ≤ δ) :
    (l.map f).sum ≤ l.length * δ := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
  | cons x l ih =>
    have h1 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    have h2 := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- One interval: what lies before it and what lies after it are covered by simple functions. -/
theorem loss_pairs_le (hO : Falls) (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c)
    {C δ : ℝ} (hC0 : 0 < C) (hδ : 0 ≤ δ) (ht : 0 ≤ t) {B V : Front → ℝ} (hB : Goes B) (hV : Goes V)
    {𝓟 𝓠 : List ((Front → ℝ) × ℝ)} (n𝓟 : 𝓟 ≠ []) (n𝓠 : 𝓠 ≠ [])
    (h𝓟 : ∀ p ∈ 𝓟, Goes p.1 ∧ 0 ≤ p.2) (h𝓠 : ∀ p ∈ 𝓠, Goes p.1 ∧ 0 ≤ p.2)
    (cB : Covers C (𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1) B)
    (cV : Covers C (𝓠.map fun p ↦ (grow N m a b 0 0).semi p.2 p.1) V)
    (h : ∀ p ∈ 𝓟, ∀ q ∈ 𝓠,
      Real.exp (cornerRate a b * (s - p.2)) * loss N m a b c (p.2 + (t + q.2)) p.1 q.1 ≤ δ)
    {K : ℝ} (k𝓟 : 𝓟.length ≤ K) (k𝓠 : 𝓠.length ≤ K) :
    Real.exp (cornerRate a b * s) * loss N m a b c t B V ≤ (C + 1) ^ 2 * K ^ 2 * δ := by
  obtain ⟨l, hl⟩ : ∃ l, l = cornerRate a b := ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = Real.exp (-(l * s)) * δ := ⟨_, rfl⟩
  have d0 : 0 ≤ δ' := by
    rw [hδ']
    exact mul_nonneg (Real.exp_pos _).le hδ
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans k𝓟
  have hC1 : 0 ≤ C + 1 := by linarith
  have g𝓟 : ∀ A ∈ 𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1, Goes A := fun A hA' ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA'
    exact (h𝓟 p hp).1.growBack hr.rate (h𝓟 p hp).2
  have g𝓠 : ∀ A ∈ 𝓠.map fun p ↦ (grow N m a b 0 0).semi p.2 p.1, Goes A := fun A hA' ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA'
    exact (h𝓠 p hp).1.grow le_rfl (h𝓠 p hp).2
  -- one pair
  have h1 : ∀ p ∈ 𝓟, ∀ q ∈ 𝓠, loss N m a b c t ((growBack N m a b c 0).semi p.2 p.1)
      ((grow N m a b 0 0).semi q.2 q.1) ≤ δ' := fun p hp q hq ↦ by
    have i1 := loss_middle_le (m := m) hO hC hA hr (h𝓟 p hp).2 ht (h𝓠 q hq).2 (h𝓟 p hp).1
      (h𝓠 q hq).1
    have i2 := h p hp q hq
    rw [← hl] at i1 i2
    have i3 := mul_le_mul_of_nonneg_left i1 (Real.exp_pos (l * (s - p.2))).le
    have i4 := mul_le_mul_of_nonneg_left (i3.trans i2) (Real.exp_pos (-(l * s))).le
    have e : Real.exp (-(l * s)) * (Real.exp (l * (s - p.2)) * Real.exp (l * p.2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      exact congrArg Real.exp (by ring)
    rw [← mul_assoc (Real.exp (l * (s - p.2))), ← mul_assoc, e, one_mul, ← hδ'] at i4
    exact i4
  -- all pairs
  have h2 : ∀ p ∈ 𝓟, loss N m a b c t ((growBack N m a b c 0).semi p.2 p.1) V ≤
      (C + 1) * (K * δ') := fun p hp ↦ by
    refine (loss_right_le (m := m) hO hC hr ht hC0 (fun e ↦ n𝓠 (List.map_eq_nil_iff.1 e)) g𝓠
      ((h𝓟 p hp).1.growBack hr.rate (h𝓟 p hp).2) hV cV).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC1
    rw [List.map_map]
    exact (sum_map_le fun q hq ↦ h1 p hp q hq).trans (mul_le_mul_of_nonneg_right k𝓠 d0)
  have h3 : loss N m a b c t B V ≤ (C + 1) * (K * ((C + 1) * (K * δ'))) := by
    refine (loss_left_le (m := m) hO hC hr ht hC0 (fun e ↦ n𝓟 (List.map_eq_nil_iff.1 e)) g𝓟 hB hV
      cB).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC1
    rw [List.map_map]
    exact (sum_map_le fun p hp ↦ h2 p hp).trans
      (mul_le_mul_of_nonneg_right k𝓟 (mul_nonneg hC1 (mul_nonneg hK d0)))
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (l * s)).le
  have e : Real.exp (l * s) * δ' = δ := by
    rw [hδ', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [← hl]
  refine h4.trans (le_of_eq ?_)
  calc Real.exp (l * s) * ((C + 1) * (K * ((C + 1) * (K * δ')))) =
      (C + 1) ^ 2 * K ^ 2 * (Real.exp (l * s) * δ') := by ring
    _ = (C + 1) ^ 2 * K ^ 2 * δ := by rw [e]

/-- **Several times.**  If for every pair of simple functions at different times the loss, times the
growth of the weight up to the earlier time, is at most `δ` (`PairsLe`), then `J`, with the
growth of the weight up to the time `s` as a factor, differs for the two processes by at most a
constant times `δ`. -/
theorem lag_le (hO : Falls) (hC : Converges) (hA : AdjointRule) (hr : InRange N a b c) {C δ : ℝ}
    (hC0 : 0 < C) (hδ : 0 ≤ δ) {𝓖 : List (Front → ℝ)} (hG : Dressed C G 𝓖) {K : ℝ}
    {L : List Stage} : ∀ {B : Front → ℝ} {𝓟 : List ((Front → ℝ) × ℝ)} {s t : ℝ}, 0 ≤ t → Goes B →
      𝓟 ≠ [] → (∀ p ∈ 𝓟, Goes p.1 ∧ 0 ≤ p.2) →
      Covers C (𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1) B →
      (∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1) → PairsLe N m a b c δ 𝓖 s 𝓟 t L →
      ((𝓟.length + count 𝓖 L : ℕ) : ℝ) ≤ K →
      Real.exp (cornerRate a b * s) * lag N m a b c B t (plain L) G ≤
        (L.length + 1) * ((C + 1) ^ 2 * K ^ 2 * δ) := by
  have key : ∀ (L : List Stage) (𝓟 : List ((Front → ℝ) × ℝ)),
      ((𝓟.length + count 𝓖 L : ℕ) : ℝ) ≤ K →
        (𝓟.length : ℝ) ≤ K ∧ ((later 𝓖 L).length : ℝ) ≤ K := fun L 𝓟 h ↦ by
    rw [length_later]
    push_cast at h
    have h1 : (0 : ℝ) ≤ 𝓟.length := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ count 𝓖 L := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  induction L with
  | nil =>
    intro B 𝓟 s t ht hB n𝓟 h𝓟 cB hL hp hK
    have k := key [] 𝓟 hK
    have h1 := loss_pairs_le (m := m) (s := s) hO hC hA hr hC0 hδ ht hB hG.goes n𝓟
      (later_ne hG.ne hL) h𝓟 (goes_later hG.all hL) cB (covers_later hG hL) hp.now k.1 k.2
    rw [List.length_nil, Nat.cast_zero, zero_add, one_mul]
    exact h1
  | cons q L ih =>
    obtain ⟨F, 𝓕, u⟩ := q
    intro B 𝓟 s t ht hB n𝓟 h𝓟 cB hL hp hK
    have k := key _ 𝓟 hK
    have h0 := hL (F, 𝓕, u) List.mem_cons_self
    have hL' : ∀ q ∈ L, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1 :=
      fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have hl := good_plain hL
    have h1 := loss_pairs_le (m := m) (s := s) hO hC hA hr hC0 hδ ht hB
      (goes_chain (N := N) (m := m) (a := a) (b := b) le_rfl hl hG.goes) n𝓟
      (later_ne hG.ne hL) h𝓟 (goes_later hG.all hL) cB (covers_later hG hL) hp.now k.1 k.2
    -- the next stage
    have g𝓟 : ∀ A ∈ 𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1, Goes A := fun A hA' ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA'
      exact (h𝓟 p hp).1.growBack hr.rate (h𝓟 p hp).2
    have gB : Goes ((growBack N m a b c 0).semi t B) := hB.growBack hr.rate ht
    have c1 : Covers C ((𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1).map
        ((growBack N m a b c 0).semi t)) ((growBack N m a b c 0).semi t B) :=
      cB.semi g𝓟 hB hr.rate (by linarith [hr.rate]) ht
    have c2 := c1.mul h0.2.covers gB h0.2.goes
    have e1 : (𝓟.map (fun p ↦ (p.1, t + p.2)) ++ 𝓕.map fun A ↦ (A, (0 : ℝ))).map
        (fun p ↦ (growBack N m a b c 0).semi p.2 p.1) =
        (𝓟.map fun p ↦ (growBack N m a b c 0).semi p.2 p.1).map
          ((growBack N m a b c 0).semi t) ++ 𝓕 := by
      rw [List.map_append, map_zero_moved (R := growBack N m a b c 0) h0.2.all,
        map_add_moved (R := growBack N m a b c 0) h𝓟]
    rw [← e1] at c2
    have h2 := @ih _ (𝓟.map (fun p ↦ (p.1, t + p.2)) ++ 𝓕.map fun A ↦ (A, (0 : ℝ))) (s + t) u h0.1
      (gB.mul h0.2.goes)
      (fun e ↦ n𝓟 (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 e).1))
      (fun p hp ↦ by
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
          exact ⟨(h𝓟 p' hp').1, add_nonneg ht (h𝓟 p' hp').2⟩
        · obtain ⟨A, hA', rfl⟩ := List.mem_map.1 hp
          exact ⟨h0.2.all A hA', le_rfl⟩) c2 hL' hp.2 (by
        rw [List.length_append, List.length_map, List.length_map]
        have e : 𝓟.length + 𝓕.length + count 𝓖 L = 𝓟.length + count 𝓖 ((F, 𝓕, u) :: L) := by
          rw [count, Nat.add_assoc]
        rw [e]
        exact hK)
    have e2 : lag N m a b c B t (plain ((F, 𝓕, u) :: L)) G =
        loss N m a b c t B (chain (grow N m a b 0 0) (plain ((F, 𝓕, u) :: L)) G) +
          Real.exp (cornerRate a b * t) *
            lag N m a b c (fun h ↦ (growBack N m a b c 0).semi t B h * F h) u (plain L) G :=
      lag_cons hC hA hr hB ht hG.goes hl
    have e3 : Real.exp (cornerRate a b * (s + t)) =
        Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [e3, mul_assoc] at h2
    rw [e2, mul_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end GroupApproximation.Growth.Exact

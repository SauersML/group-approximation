import GroupApproximation.Growth.Line.Continuation
import GroupApproximation.Growth.Line.Powers

/-!
# Uniqueness, and convergence of small systems to a large one

All statements follow from `tendsto_zero_of_bounded`, applied to differences of the functions
`t ↦ P t (A.gen^[k] F) h`.  Each is the derivative of the one before, and by `iterate_le` they are at
most `C * a ^ k * k!` at all times.

* two evolutions with the same moves: all derivatives agree at time `0` (`evolution_unique`);
* two starts that agree at many sites: the first derivatives agree at time `0`
  (`Moves.Evolves.nearlyLocal`);
* a small system that approximates a large one: the same (`follows_evolution`).
-/

set_option autoImplicit false

open Filter Set Topology

namespace GroupApproximation.Growth

open Line

variable {V J E Ω : Type*}

/-! ### Nearly local functions and means -/

section Nearly

variable {val : Ω → V → E}

/-- A nearly local function is uniformly close to a local one. -/
theorem NearlyLocal.approx {F : Ω → ℝ} (hF : NearlyLocal val F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, IsLocal val G ∧ ∀ h, |F h - G h| ≤ ε := by
  obtain ⟨hF1, B, hB⟩ := hF
  obtain ⟨S, hS⟩ := hF1 ε hε
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨F, ⟨⟨S, fun h ↦ (hΩ.false h).elim⟩, B, hB⟩, fun h ↦ (hΩ.false h).elim⟩
  · let r : Ω → Ω := fun h ↦ Classical.epsilon fun g ↦ ∀ v ∈ S, val g v = val h v
    have hr : ∀ h, ∀ v ∈ S, val (r h) v = val h v := fun h ↦
      Classical.epsilon_spec (p := fun g ↦ ∀ v ∈ S, val g v = val h v) ⟨h, fun _ _ ↦ rfl⟩
    refine ⟨fun h ↦ F (r h), ⟨⟨S, fun h h' e ↦ ?_⟩, B, fun h ↦ hB _⟩, fun h ↦ ?_⟩
    · have h1 : (fun g ↦ ∀ v ∈ S, val g v = val h v) = fun g ↦ ∀ v ∈ S, val g v = val h' v := by
        funext g
        exact propext ⟨fun H v hv ↦ (H v hv).trans (e v hv),
          fun H v hv ↦ (H v hv).trans (e v hv).symm⟩
      change F (Classical.epsilon fun g ↦ ∀ v ∈ S, val g v = val h v) =
        F (Classical.epsilon fun g ↦ ∀ v ∈ S, val g v = val h' v)
      rw [h1]
    · exact hS h (r h) fun v hv ↦ (hr h v hv).symm

theorem NearlyLocal.of_approx {F : Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G, NearlyLocal val G ∧ ∀ h, |F h - G h| ≤ ε) : NearlyLocal val F := by
  constructor
  · intro ε hε
    obtain ⟨G, ⟨hG, _⟩, h1⟩ := h (ε / 3) (by linarith)
    obtain ⟨S, hS⟩ := hG (ε / 3) (by linarith)
    refine ⟨S, fun g g' e ↦ ?_⟩
    have h2 := abs_le.mp (h1 g)
    have h3 := abs_le.mp (h1 g')
    have h4 := abs_le.mp (hS g g' e)
    exact abs_le.mpr ⟨by linarith [h2.1, h3.2, h4.1], by linarith [h2.2, h3.1, h4.2]⟩
  · obtain ⟨G, ⟨_, B, hB⟩, h1⟩ := h 1 one_pos
    refine ⟨B + 1, fun g ↦ ?_⟩
    have h2 := abs_le.mp (h1 g)
    have h3 := abs_le.mp (hB g)
    exact abs_le.mpr ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩

theorem NearlyLocal.sub {F G : Ω → ℝ} (hF : NearlyLocal val F) (hG : NearlyLocal val G) :
    NearlyLocal val fun h ↦ F h - G h := by
  classical
  obtain ⟨hF1, B, hB⟩ := hF
  obtain ⟨hG1, C, hC⟩ := hG
  constructor
  · intro ε hε
    obtain ⟨S, hS⟩ := hF1 (ε / 2) (half_pos hε)
    obtain ⟨T, hT⟩ := hG1 (ε / 2) (half_pos hε)
    refine ⟨S ∪ T, fun g g' e ↦ ?_⟩
    have h1 := abs_le.mp (hS g g' fun v hv ↦ e v (Finset.mem_union_left _ hv))
    have h2 := abs_le.mp (hT g g' fun v hv ↦ e v (Finset.mem_union_right _ hv))
    change |F g - G g - (F g' - G g')| ≤ ε
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · refine ⟨B + C, fun g ↦ ?_⟩
    have h1 := abs_le.mp (hB g)
    have h2 := abs_le.mp (hC g)
    change |F g - G g| ≤ B + C
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem NearlyLocal.mul {F G : Ω → ℝ} (hF : NearlyLocal val F) (hG : NearlyLocal val G) :
    NearlyLocal val fun h ↦ F h * G h := by
  classical
  obtain ⟨hF1, B, hB⟩ := hF
  obtain ⟨hG1, C, hC⟩ := hG
  have hB' : ∀ g, |F g| ≤ |B| + 1 := fun g ↦ (hB g).trans ((le_abs_self B).trans (by linarith))
  have hC' : ∀ g, |G g| ≤ |C| + 1 := fun g ↦ (hC g).trans ((le_abs_self C).trans (by linarith))
  have hB0 : 0 < |B| + 1 := by positivity
  have hC0 : 0 < |C| + 1 := by positivity
  constructor
  · intro ε hε
    obtain ⟨S, hS⟩ := hF1 (ε / 2 / (|C| + 1)) (by positivity)
    obtain ⟨T, hT⟩ := hG1 (ε / 2 / (|B| + 1)) (by positivity)
    refine ⟨S ∪ T, fun g g' e ↦ ?_⟩
    have h1 := hS g g' fun v hv ↦ e v (Finset.mem_union_left _ hv)
    have h2 := hT g g' fun v hv ↦ e v (Finset.mem_union_right _ hv)
    have h3 : F g * G g - F g' * G g' = (F g - F g') * G g + F g' * (G g - G g') := by ring
    have h4 : |F g - F g'| * |G g| ≤ ε / 2 / (|C| + 1) * (|C| + 1) :=
      mul_le_mul h1 (hC' g) (abs_nonneg _) (by positivity)
    have h5 : |G g - G g'| * |F g'| ≤ ε / 2 / (|B| + 1) * (|B| + 1) :=
      mul_le_mul h2 (hB' g') (abs_nonneg _) (by positivity)
    rw [div_mul_cancel₀ _ hC0.ne'] at h4
    rw [div_mul_cancel₀ _ hB0.ne'] at h5
    change |F g * G g - F g' * G g'| ≤ ε
    rw [h3]
    refine (abs_add_le_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_comm |F g'| |G g - G g'|]
  · refine ⟨(|B| + 1) * (|C| + 1), fun g ↦ ?_⟩
    change |F g * G g| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hB' g) (hC' g) (abs_nonneg _) hB0.le

/-- Means of functions that are uniformly close are close. -/
theorem IsMean.abs_sub_le {m : (Ω → ℝ) → ℝ} (hm : IsMean val m) {F G : Ω → ℝ}
    (hF : NearlyLocal val F) (hG : NearlyLocal val G) {ε : ℝ} (h : ∀ h, |F h - G h| ≤ ε) :
    |m F - m G| ≤ ε := by
  rw [← hm.sub F G hF hG]
  exact hm.bound _ ε (hF.sub hG) h

end Nearly

/-! ### The derivatives of all orders -/

section Derivatives

variable [DecidableEq V] {A : Moves V J E Ω} {b c : ℕ} {M : ℝ} {P : ℝ → (Ω → ℝ) → Ω → ℝ}

theorem Moves.Evolves.iterate_deriv (hP : A.Evolves P) (R : A.Range b c M) {F : Ω → ℝ}
    (hF : IsLocal A.val F) (h : Ω) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ P s (A.gen^[k] F) h) (P t (A.gen^[k + 1] F) h) (Ici 0) t := by
  rw [Function.iterate_succ_apply']
  exact hP.deriv _ (R.iterate_local hF k) h t ht

theorem Moves.Evolves.iterate_bound (hP : A.Evolves P) (R : A.Range b c M) {F : Ω → ℝ} {s : ℕ}
    {S : Finset V} {B : ℝ} (hF : Sees A.val S F) (hS : S.card ≤ s) (hB : ∀ h, |F h| ≤ B) (h : Ω)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |P t (A.gen^[k] F) h| ≤ B * ((b * M * (s + c)) ^ k * (k.factorial : ℝ)) :=
  (hP.mean t ht h).bound _ _ (R.iterate_local ⟨⟨S, hF⟩, B, hB⟩ k).nearly (R.iterate_le hF hS hB k)

theorem Moves.Evolves.iterate_zero (hP : A.Evolves P) (R : A.Range b c M) {F : Ω → ℝ}
    (hF : IsLocal A.val F) (h : Ω) (k : ℕ) : P 0 (A.gen^[k] F) h = A.gen^[k] F h :=
  hP.zero _ (R.iterate_local hF k) h

/-- For a function of finitely many sites the mean at time `t` is a nearly local function of the
start. -/
theorem Moves.Evolves.nearly_of_local (hP : A.Evolves P) (R : A.Range b c M) {F : Ω → ℝ}
    (hF : IsLocal A.val F) {t : ℝ} (ht : 0 ≤ t) : NearlyLocal A.val (P t F) := by
  obtain ⟨⟨S, hS⟩, B, hB⟩ := hF
  have hF : IsLocal A.val F := ⟨⟨S, hS⟩, B, hB⟩
  refine ⟨fun ε hε ↦ ?_, B, fun h ↦ (hP.mean t ht h).bound F B hF.nearly hB⟩
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨h₀⟩
  · exact ⟨∅, fun h ↦ (hΩ.false h).elim⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h₀)
  have hM := R.nonneg
  let u : (Σ S : Finset V, {p : Ω × Ω // ∀ v ∈ S, A.val p.1 v = A.val p.2 v}) → ℕ → ℝ → ℝ :=
    fun q k t ↦ P t (A.gen^[k] F) q.2.1.1 - P t (A.gen^[k] F) q.2.1.2
  have key : Tendsto (fun q ↦ u q 0 t) (comap Sigma.fst atTop) (𝓝 0) := by
    refine tendsto_zero_of_bounded (u := u) (C := 2 * B) (a := b * M * (S.card + c)) (by positivity)
      (by positivity) (Eventually.of_forall fun q k t ht ↦ ?_)
      (Eventually.of_forall fun q k t ht ↦ ?_) (fun k ↦ ?_) ht 0
    · exact (hP.iterate_deriv R hF _ k ht).sub (hP.iterate_deriv R hF _ k ht)
    · have h1 := hP.iterate_bound R hS le_rfl hB q.2.1.1 k ht
      have h2 := hP.iterate_bound R hS le_rfl hB q.2.1.2 k ht
      change |P t (A.gen^[k] F) q.2.1.1 - P t (A.gen^[k] F) q.2.1.2| ≤ _
      refine (abs_sub_le_add _ _).trans ?_
      linarith
    · obtain ⟨S', hS'⟩ := (R.iterate_local hF k).1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(eventually_ge_atTop S').comap Sigma.fst] with q hq
      change 0 = P 0 (A.gen^[k] F) q.2.1.1 - P 0 (A.gen^[k] F) q.2.1.2
      rw [hP.iterate_zero R hF, hP.iterate_zero R hF, hS' _ _ fun v hv ↦ q.2.2 v ((show S' ⊆ q.1 from hq) hv), sub_self]
  have h1 := eventually_comap.mp ((Metric.tendsto_nhds.mp key) ε hε)
  obtain ⟨S', hS'⟩ := h1.exists
  refine ⟨S', fun h h' e ↦ ?_⟩
  have h2 := hS' ⟨S', ⟨(h, h'), e⟩⟩ rfl
  rw [Real.dist_eq, sub_zero] at h2
  exact h2.le

/-- For a nearly local function the mean at time `t` is a nearly local function of the start. -/
theorem Moves.Evolves.nearlyLocal (hP : A.Evolves P) (R : A.Range b c M) {F : Ω → ℝ}
    (hF : NearlyLocal A.val F) {t : ℝ} (ht : 0 ≤ t) : NearlyLocal A.val (P t F) := by
  refine NearlyLocal.of_approx fun ε hε ↦ ?_
  obtain ⟨G, hG, h1⟩ := hF.approx hε
  exact ⟨P t G, hP.nearly_of_local R hG ht,
    fun h ↦ (hP.mean t ht h).abs_sub_le hF hG.nearly h1⟩

end Derivatives

/-! ### Small systems follow the large one -/

section Follows

variable {ι : Type*} {V' J' Ω' : ι → Type*} {l : Filter ι}
  {A' : ∀ i, Moves (V' i) (J' i) E (Ω' i)} {A : Moves V J E Ω} {e : ∀ i, Ω' i → Ω} {b c : ℕ}
  {M : ℝ} {P' : ∀ i, ℝ → (Ω' i → ℝ) → Ω' i → ℝ} {P : ℝ → (Ω → ℝ) → Ω → ℝ}

theorem Approximates.sees (H : Approximates l A' A e) (i : ι) {S : Finset V} {F : Ω → ℝ}
    (hF : Sees A.val S F) :
    ∃ S' : Finset (V' i), S'.card ≤ S.card ∧ Sees (A' i).val S' fun h ↦ F (e i h) := by
  classical
  choose w hw using H.site i
  refine ⟨S.image w, Finset.card_image_le, fun h h' he ↦ hF _ _ fun v hv ↦ ?_⟩
  exact hw v h h' (he _ (Finset.mem_image_of_mem w hv))

theorem Approximates.isLocal (H : Approximates l A' A e) (i : ι) {F : Ω → ℝ}
    (hF : IsLocal A.val F) : IsLocal (A' i).val fun h ↦ F (e i h) := by
  obtain ⟨⟨S, hS⟩, B, hB⟩ := hF
  obtain ⟨S', _, h⟩ := H.sees i hS
  exact ⟨⟨S', h⟩, B, fun h ↦ hB _⟩

theorem Approximates.nearly (H : Approximates l A' A e) (i : ι) {F : Ω → ℝ}
    (hF : NearlyLocal A.val F) : NearlyLocal (A' i).val fun h ↦ F (e i h) := by
  refine NearlyLocal.of_approx fun ε hε ↦ ?_
  obtain ⟨G, hG, h1⟩ := hF.approx hε
  exact ⟨_, (H.isLocal i hG).nearly, fun h ↦ h1 _⟩

/-- The powers of the generators agree on a function of finitely many sites, once `i` is large. -/
theorem Approximates.iterate [DecidableEq V] (H : Approximates l A' A e) (R : A.Range b c M) (k : ℕ) :
    ∀ F, IsLocal A.val F →
      ∀ᶠ i in l, ∀ h, (A' i).gen^[k] (fun g ↦ F (e i g)) h = A.gen^[k] F (e i h) := by
  induction k with
  | zero => exact fun _ _ ↦ Eventually.of_forall fun _ _ ↦ rfl
  | succ k ih =>
    intro F hF
    filter_upwards [H.gen F hF, ih (A.gen F) (R.gen_local hF)] with i h1 h2 h
    have h3 : (A' i).gen (fun g ↦ F (e i g)) = fun g ↦ A.gen F (e i g) := funext h1
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h3]
    exact h2 h

/-- **The evolutions of the small systems converge to that of the large one**, uniformly over all
starts, for a function of finitely many sites. -/
theorem follows_of_local [DecidableEq V] [∀ i, DecidableEq (V' i)]
    (H : Approximates l A' A e) (R : A.Range b c M) (hP : A.Evolves P)
    (hP' : ∀ᶠ i in l, (A' i).Range b c M ∧ (A' i).Evolves (P' i)) {F : Ω → ℝ}
    (hF : IsLocal A.val F) {t : ℝ} (ht : 0 ≤ t) :
    Follows l e (fun i ↦ P' i t fun g ↦ F (e i g)) (P t F) := by
  intro ε hε
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨h₀⟩
  · exact Eventually.of_forall fun i h ↦ (hΩ.false (e i h)).elim
  obtain ⟨⟨S, hS⟩, B, hB⟩ := hF
  have hF : IsLocal A.val F := ⟨⟨S, hS⟩, B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h₀)
  have hM := R.nonneg
  let u : (Σ i, Ω' i) → ℕ → ℝ → ℝ := fun q k t ↦
    P' q.1 t ((A' q.1).gen^[k] fun g ↦ F (e q.1 g)) q.2 - P t (A.gen^[k] F) (e q.1 q.2)
  have key : Tendsto (fun q ↦ u q 0 t) (comap Sigma.fst l) (𝓝 0) := by
    refine tendsto_zero_of_bounded (u := u) (C := 2 * B) (a := b * M * (S.card + c)) (by positivity)
      (by positivity) ?_ ?_ (fun k ↦ ?_) ht 0
    · filter_upwards [hP'.comap Sigma.fst] with q hq k t ht
      exact (hq.2.iterate_deriv hq.1 (H.isLocal q.1 hF) q.2 k ht).sub (hP.iterate_deriv R hF _ k ht)
    · filter_upwards [hP'.comap Sigma.fst] with q hq k t ht
      obtain ⟨S', h1, h2⟩ := H.sees q.1 hS
      have h3 := hq.2.iterate_bound hq.1 h2 h1 (fun g ↦ hB (e q.1 g)) q.2 k ht
      have h4 := hP.iterate_bound R hS le_rfl hB (e q.1 q.2) k ht
      change |P' q.1 t ((A' q.1).gen^[k] fun g ↦ F (e q.1 g)) q.2 -
        P t (A.gen^[k] F) (e q.1 q.2)| ≤ _
      refine (abs_sub_le_add _ _).trans ?_
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hP'.comap Sigma.fst, (H.iterate R k F hF).comap Sigma.fst] with q hq h1
      change 0 = P' q.1 0 ((A' q.1).gen^[k] fun g ↦ F (e q.1 g)) q.2 -
        P 0 (A.gen^[k] F) (e q.1 q.2)
      rw [hq.2.iterate_zero hq.1 (H.isLocal q.1 hF), hP.iterate_zero R hF, h1 q.2, sub_self]
  filter_upwards [eventually_comap.mp ((Metric.tendsto_nhds.mp key) ε hε)] with i hi h
  have h2 := hi ⟨i, h⟩ rfl
  rw [Real.dist_eq, sub_zero] at h2
  exact h2.le

/-- **The evolutions of the small systems converge to that of the large one**, uniformly over all
starts, for functions that come close to a nearly local function. -/
theorem follows_evolution [DecidableEq V] [∀ i, DecidableEq (V' i)]
    (H : Approximates l A' A e) (R : A.Range b c M) (hP : A.Evolves P)
    (hP' : ∀ᶠ i in l, (A' i).Range b c M ∧ (A' i).Evolves (P' i)) {F' : ∀ i, Ω' i → ℝ}
    {F : Ω → ℝ} (hF : NearlyLocal A.val F) (hF' : ∀ᶠ i in l, NearlyLocal (A' i).val (F' i))
    (hFF : Follows l e F' F) {t : ℝ} (ht : 0 ≤ t) :
    Follows l e (fun i ↦ P' i t (F' i)) (P t F) := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨G, hG, h1⟩ := hF.approx hε4
  filter_upwards [hP', hF', hFF (ε / 4) hε4, follows_of_local H R hP hP' hG ht (ε / 4) hε4]
    with i h2 h3 h4 h5 h
  have h6 : |P' i t (F' i) h - P' i t (fun g ↦ G (e i g)) h| ≤ ε / 2 := by
    refine (h2.2.mean t ht h).abs_sub_le h3 (H.isLocal i hG).nearly fun g ↦ ?_
    have h7 := abs_le.mp (h4 g)
    have h8 := abs_le.mp (h1 (e i g))
    change |F' i g - G (e i g)| ≤ _
    exact abs_le.mpr ⟨by linarith [h7.1, h8.1], by linarith [h7.2, h8.2]⟩
  have h7 : |P t F (e i h) - P t G (e i h)| ≤ ε / 4 :=
    (hP.mean t ht _).abs_sub_le hF hG.nearly h1
  have h8 := abs_le.mp h6
  have h9 := abs_le.mp h7
  have h10 := abs_le.mp (h5 h)
  exact abs_le.mpr ⟨by linarith [h8.1, h9.2, h10.1], by linarith [h8.2, h9.1, h10.2]⟩

/-- A product of two functions that follow. -/
theorem Follows.mul {val : Ω → V → E} {F' G' : ∀ i, Ω' i → ℝ} {F G : Ω → ℝ}
    (hF : Follows l e F' F) (hG : Follows l e G' G) (hF1 : NearlyLocal val F)
    (hG1 : NearlyLocal val G) : Follows l e (fun i h ↦ F' i h * G' i h) fun h ↦ F h * G h := by
  intro ε hε
  obtain ⟨_, B, hB⟩ := hF1
  obtain ⟨_, C, hC⟩ := hG1
  have hB0 : 0 < |B| + 1 := by positivity
  have hC0 : 0 < |C| + 1 := by positivity
  let δ := min 1 (ε / (|B| + 1 + (|C| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (|B| + 1 + (|C| + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hF δ hδ, hG δ hδ] with i h1 h2 h
  have h3 : F' i h * G' i h - F (e i h) * G (e i h) =
      (F' i h - F (e i h)) * G' i h + F (e i h) * (G' i h - G (e i h)) := by ring
  have h4 : |G' i h| ≤ |C| + 1 := by
    have h5 := abs_sub_abs_le_abs_sub (G' i h) (G (e i h))
    have h6 := (hC (e i h)).trans (le_abs_self C)
    linarith [h2 h]
  have h5 : |F (e i h)| ≤ |B| + 1 := (hB (e i h)).trans ((le_abs_self B).trans (by linarith))
  have h6 : |F' i h - F (e i h)| * |G' i h| ≤ δ * (|C| + 1) :=
    mul_le_mul (h1 h) h4 (abs_nonneg _) hδ.le
  have h7 : |F (e i h)| * |G' i h - G (e i h)| ≤ (|B| + 1) * δ :=
    mul_le_mul h5 (h2 h) (abs_nonneg _) hB0.le
  change |F' i h * G' i h - F (e i h) * G (e i h)| ≤ ε
  rw [h3]
  refine (abs_add_le_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_add δ (|B| + 1) (|C| + 1), mul_comm δ (|B| + 1)]

/-- Products of functions at several times: they are nearly local, and the small systems follow. -/
theorem follows_chain [DecidableEq V] [∀ i, DecidableEq (V' i)] {K : Type*}
    (H : Approximates l A' A e) (R : A.Range b c M)
    (hP : A.Evolves P) (hP' : ∀ᶠ i in l, (A' i).Range b c M ∧ (A' i).Evolves (P' i))
    {F' : ∀ i, K → Ω' i → ℝ} {F : K → Ω → ℝ}
    (hF : ∀ k, NearlyLocal A.val (F k) ∧ (∀ᶠ i in l, NearlyLocal (A' i).val (F' i k)) ∧
      Follows l e (fun i ↦ F' i k) (F k)) (k : K) :
    ∀ times : List (K × ℝ), (∀ p ∈ times, 0 ≤ p.2) →
      NearlyLocal A.val (chain P (times.map fun p ↦ (F p.1, p.2)) (F k)) ∧
        (∀ᶠ i in l, NearlyLocal (A' i).val
          (chain (P' i) (times.map fun p ↦ (F' i p.1, p.2)) (F' i k))) ∧
        Follows l e (fun i ↦ chain (P' i) (times.map fun p ↦ (F' i p.1, p.2)) (F' i k))
          (chain P (times.map fun p ↦ (F p.1, p.2)) (F k)) := by
  intro times
  induction times with
  | nil => exact fun _ ↦ hF k
  | cons p times ih =>
    intro hp
    obtain ⟨h1, h2, h3⟩ := ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    have ht : 0 ≤ p.2 := hp p List.mem_cons_self
    obtain ⟨h4, h5, h6⟩ := hF p.1
    have h7 := hP.nearlyLocal R h1 ht
    refine ⟨h4.mul h7, ?_, h6.mul (follows_evolution H R hP hP' h1 h2 h3 ht) h4 h7⟩
    filter_upwards [hP', h2, h5] with i h8 h9 h10
    exact h10.mul (h8.2.nearlyLocal h8.1 h9 ht)

end Follows

/-- Kolmogorov's equation for functions of finitely many sites has only one solution. -/
theorem evolution_unique [DecidableEq V] {A : Moves V J E Ω} {b c : ℕ} {M : ℝ}
    {P Q : ℝ → (Ω → ℝ) → Ω → ℝ} (R : A.Range b c M) (hP : A.Evolves P) (hQ : A.Evolves Q)
    {F : Ω → ℝ} (hF : NearlyLocal A.val F) {t : ℝ} (ht : 0 ≤ t) (h : Ω) : P t F h = Q t F h := by
  have H : Approximates (⊤ : Filter Unit) (fun _ ↦ A) A fun _ ↦ id :=
    ⟨fun _ v ↦ ⟨v, fun _ _ e ↦ e⟩, fun F _ ↦ Eventually.of_forall fun _ _ ↦ rfl⟩
  have h1 : Follows (⊤ : Filter Unit) (fun _ ↦ id) (fun _ ↦ P t F) (Q t F) :=
    follows_evolution (P' := fun _ ↦ P) (F' := fun _ ↦ F) H R hQ
      (Eventually.of_forall fun _ ↦ ⟨R, hP⟩) hF (Eventually.of_forall fun _ ↦ hF)
      (fun ε hε ↦ Eventually.of_forall fun _ g ↦ by simpa using hε.le) ht
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  exact (h1 ε hε).exists.choose_spec h

/-- If the laws of the starts converge on functions of finitely many sites, then the means of
functions that come close to a nearly local function converge. -/
theorem tendsto_mean {ι : Type*} {V' Ω' : ι → Type*}
    {l : Filter ι} {val' : ∀ i, Ω' i → V' i → E} {val : Ω → V → E} {e : ∀ i, Ω' i → Ω}
    {m' : ∀ i, (Ω' i → ℝ) → ℝ} {m : (Ω → ℝ) → ℝ}
    (hs : ∀ i v, ∃ w, ∀ h h', val' i h w = val' i h' w → val (e i h) v = val (e i h') v)
    (hm' : ∀ᶠ i in l, IsMean (val' i) (m' i)) (hm : IsMean val m)
    (hl : ∀ F, IsLocal val F → Tendsto (fun i ↦ m' i fun h ↦ F (e i h)) l (𝓝 (m F)))
    {F' : ∀ i, Ω' i → ℝ} {F : Ω → ℝ} (hF : NearlyLocal val F)
    (hF' : ∀ᶠ i in l, NearlyLocal (val' i) (F' i)) (hFF : Follows l e F' F) :
    Tendsto (fun i ↦ m' i (F' i)) l (𝓝 (m F)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 5 := by linarith
  obtain ⟨G, hG, h1⟩ := hF.approx hε4
  have hG' : ∀ i, NearlyLocal (val' i) fun h ↦ G (e i h) := by
    intro i
    obtain ⟨⟨S, hS⟩, B, hB⟩ := hG
    choose w hw using hs i
    refine IsLocal.nearly ⟨⟨S.image w, fun h h' he ↦ hS _ _ fun v hv ↦ ?_⟩, B, fun h ↦ hB _⟩
    exact hw v h h' (he _ (Finset.mem_image_of_mem w hv))
  filter_upwards [hm', hF', hFF (ε / 5) hε4, (Metric.tendsto_nhds.mp (hl G hG)) (ε / 5) hε4]
    with i h2 h3 h4 h5
  have h6 : |m' i (F' i) - m' i fun h ↦ G (e i h)| ≤ 2 * (ε / 5) := by
    refine h2.abs_sub_le h3 (hG' i) fun g ↦ ?_
    have h7 := abs_le.mp (h4 g)
    have h8 := abs_le.mp (h1 (e i g))
    change |F' i g - G (e i g)| ≤ _
    exact abs_le.mpr ⟨by linarith [h7.1, h8.1], by linarith [h7.2, h8.2]⟩
  have h7 : |m F - m G| ≤ ε / 5 := hm.abs_sub_le hF hG.nearly h1
  rw [Real.dist_eq] at h5 ⊢
  have h8 := abs_le.mp h6
  have h9 := abs_le.mp h7
  have h10 := abs_lt.mp h5
  exact abs_lt.mpr ⟨by linarith [h8.1, h9.2, h10.1], by linarith [h8.2, h9.1, h10.2]⟩

end GroupApproximation.Growth

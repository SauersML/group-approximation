import GroupApproximation.KExclusion.Equilibrium.Order
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Clocks
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Joined

/-!
# The equilibria are the laws that the process keeps

`keptByProcess`: let `ν` be the law of a row with at most `K` particles at every place.  The mean
rate of change is zero for every function `f` of finitely many places if and only if the process
keeps the mean of each such `f` at all times, in the limit in which all bonds act.

* *Kept, so mean rate zero* (`integral_rowChange_eq_zero`).  For a short time `t` the mean of `f`
  is `f + t * change f`, up to `C * t ^ 2`, with one `C` for all large boxes.
* *Mean rate zero, so kept* (`exists_box_kept`).  Let `g` be the mean of `f` at the time `s` with
  the bonds from `-n` to `n`.  It is a function of the places from `-n` to `n + 1`, so the mean of
  its rate of change is zero.  That rate is the one with the bonds of the box and two more terms,
  from the bonds `-n - 1` and `n + 1`.  These are small: between the places that `f` looks at and
  the ends of the box there are silent bonds, with high probability, and then the starts near the
  ends don't matter (`exists_start_matters_little`).

That a law is kept if the mean of the generator is zero on sufficiently many functions is a general
fact on Markov processes; for systems of infinitely many particles see T. M. Liggett, *Interacting
Particle Systems*, Springer 1985, Chapter I.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)
open Growth.Line (Simple IsRecord)

variable {K : ℕ} {p q : ℝ} {a b : ℤ} {f : (ℤ → ℕ) → ℝ} {ν : Measure (ℤ → ℕ)}

/-! ### Functions of finitely many places -/

theorem LooksAt.continuous (hf : LooksAt a b f) : Continuous f := by
  have h : Local (Finset.Icc a b) fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ f z.1 :=
    fun _ _ h' ↦ hf _ _ fun i hi ↦ (h' i (Finset.mem_Icc.2 hi)).1
  exact h.continuous.comp (continuous_id.prodMk continuous_id)

/-- The row in which all numbers above `K` are replaced by `K`. -/
def trim (K : ℕ) (x : ℤ → ℕ) : ℤ → ℕ :=
  fun i ↦ min (x i) K

theorem trim_of_le {x : ℤ → ℕ} (h : ∀ i, x i ≤ K) : trim K x = x :=
  funext fun i ↦ min_eq_left (h i)

theorem LooksAt.cut (hf : LooksAt a b f) (K : ℕ) : LooksAt a b fun x ↦ f (trim K x) :=
  fun _ _ h ↦ hf _ _ fun i hi ↦ congrArg (fun m ↦ min m K) (h i hi)

theorem LooksAt.exists_bound (hf : LooksAt a b f) (K : ℕ) :
    ∃ M : ℝ, ∀ x : ℤ → ℕ, |f (trim K x)| ≤ M := by
  obtain ⟨g, C, -, hC, hfg⟩ := exists_bounded K hf
  refine ⟨C, fun x ↦ ?_⟩
  rw [hfg (trim K x) fun i ↦ min_le_right _ _]
  exact hC _

theorem abs_diff_le {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x y : ℤ → ℕ) : |f x - f y| ≤ 2 * M := by
  have u := abs_le.1 (hM x)
  have v := abs_le.1 (hM y)
  exact abs_le.2 ⟨by linarith [u.1, v.2], by linarith [u.2, v.1]⟩

theorem abs_weighted_le {A B D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : |A| ≤ D) (hB : |B| ≤ D) :
    |p * A + q * B| ≤ (p + q) * D := by
  have u := abs_le.1 hA
  have v := abs_le.1 hB
  have u₁ := mul_le_mul_of_nonneg_left u.1 hp
  have u₂ := mul_le_mul_of_nonneg_left u.2 hp
  have v₁ := mul_le_mul_of_nonneg_left v.1 hq
  have v₂ := mul_le_mul_of_nonneg_left v.2 hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The rate of change -/

/-- The rate at which the value of `f` changes if only the bonds in `S` ring. -/
noncomputable def rowChange (K : ℕ) (p q : ℝ) (S : Finset ℤ) (f : (ℤ → ℕ) → ℝ) (x : ℤ → ℕ) : ℝ :=
  ∑ i ∈ S, (p * (f (hop K (i, true) x) - f x) + q * (f (hop K (i, false) x) - f x))

theorem hop_left (K : ℕ) (i : ℤ) (x : ℤ → ℕ) : hop K (i, false) x = Both.leap K (i + 1) i x :=
  if_neg Bool.false_ne_true

theorem change_eq (K : ℕ) (p q : ℝ) (a b : ℤ) (f : (ℤ → ℕ) → ℝ) :
    change K p q a b f = rowChange K p q (Finset.Icc (a - 1) b) f := by
  funext x
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hop_true, hop_left]

/-- With the clocks of a box, the generator is the rate of change over the bonds of the box. -/
theorem gen_rowRings (K : ℕ) (p q : ℝ) (n : ℕ) (g : (ℤ → ℕ) → ℝ) :
    (rowRings K p q (box n)).gen g = rowChange K p q (Finset.Icc (-(n : ℤ)) n) g := by
  funext x
  rw [Rings.gen_apply]
  refine (Finset.sum_coe_sort (box n)
    fun c ↦ rate p q c * (g (hop K c x) - g x)).trans ?_
  unfold box rowChange
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have r₁ : rate p q (i, true) = p := by simp [rate]
  have r₂ : rate p q (i, false) = q := by simp [rate]
  rw [Fintype.sum_bool, r₁, r₂]

theorem continuous_rowChange (S : Finset ℤ) (hf : Continuous f) :
    Continuous (rowChange K p q S f) := by
  change Continuous fun x ↦
    ∑ i ∈ S, (p * (f (hop K (i, true) x) - f x) + q * (f (hop K (i, false) x) - f x))
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul ((hf.comp (continuous_hop K (i, true))).sub hf)).add
      (continuous_const.mul ((hf.comp (continuous_hop K (i, false))).sub hf))

theorem abs_rowChange_le (hp : 0 ≤ p) (hq : 0 ≤ q) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (S : Finset ℤ)
    (x : ℤ → ℕ) : |rowChange K p q S f x| ≤ S.card * ((p + q) * (2 * M)) := by
  unfold rowChange
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ ((p + q) * (2 * M)) fun i _ ↦
    abs_weighted_le hp hq (abs_diff_le hM _ _) (abs_diff_le hM _ _)).trans_eq (nsmul_eq_mul _ _)

/-- A ring away from the places that `f` looks at changes nothing. -/
theorem LooksAt.hop_eq (hf : LooksAt a b f) {i : ℤ} (h : i < a - 1 ∨ b < i) (K : ℕ) (d : Bool)
    (x : ℤ → ℕ) : f (hop K (i, d) x) = f x := by
  refine hf _ _ fun j hj ↦ ?_
  have h₁ : a ≤ j := hj.1
  have h₂ : j ≤ b := hj.2
  exact hop_of_ne (show j ≠ i by omega) (show j ≠ i + 1 by omega)

/-- Only the bonds that touch the places from `a` to `b` count. -/
theorem LooksAt.rowChange_eq (hf : LooksAt a b f) {S : Finset ℤ} (h : Finset.Icc (a - 1) b ⊆ S) :
    rowChange K p q S f = rowChange K p q (Finset.Icc (a - 1) b) f := by
  funext x
  unfold rowChange
  refine (Finset.sum_subset h fun i _ hi ↦ ?_).symm
  have h' : i < a - 1 ∨ b < i := by
    rw [Finset.mem_Icc] at hi
    omega
  change p * (f (hop K (i, true) x) - f x) + q * (f (hop K (i, false) x) - f x) = 0
  rw [hf.hop_eq h' K true x, hf.hop_eq h' K false x, sub_self, mul_zero, mul_zero, add_zero]

/-- The rate of change looks at one more place on each side. -/
theorem LooksAt.looksAt_rowChange (hf : LooksAt a b f) (K : ℕ) (p q : ℝ) :
    LooksAt (a - 1) (b + 1) (rowChange K p q (Finset.Icc (a - 1) b) f) := by
  intro x y h
  unfold rowChange
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨i₁, i₂⟩ := Finset.mem_Icc.1 hi
  have h' : ∀ j ∈ Set.Icc a b, x j = y j := fun j hj ↦ by
    have h₁ : a ≤ j := hj.1
    have h₂ : j ≤ b := hj.2
    exact h j ⟨by omega, by omega⟩
  have e : ∀ d, f (hop K (i, d) x) = f (hop K (i, d) y) := fun d ↦ hf _ _ fun j hj ↦
    hop_congr (h i ⟨i₁, by omega⟩) (h (i + 1) ⟨by omega, by omega⟩) (h' j hj)
  rw [e true, e false, hf x y h']

/-! ### The means in a box -/

/-- The rings of a box do not carry anything over its ends. -/
theorem run_congr_box (n : ℕ) (l : List (box n)) : ∀ {x y : ℤ → ℕ},
    (∀ j ∈ Set.Icc (-(n : ℤ)) (n + 1), x j = y j) → ∀ j ∈ Set.Icc (-(n : ℤ)) (n + 1),
      (rowRings K p q (box n)).run x l j = (rowRings K p q (box n)).run y l j := by
  induction l with
  | nil => exact fun h ↦ h
  | cons c l ih =>
    intro x y h
    obtain ⟨c₁, c₂⟩ : -(n : ℤ) ≤ c.1.1 ∧ c.1.1 ≤ n := mem_box.1 c.2
    exact ih (x := hop K c x) (y := hop K c y) fun j hj ↦
      hop_congr (h _ ⟨c₁, by omega⟩) (h _ ⟨by omega, by omega⟩) (h j hj)

/-- The mean at the time `t` is a function of the places in the box. -/
theorem LooksAt.semi (hf : LooksAt a b f) {n : ℕ} (ha : -(n : ℤ) ≤ a) (hb : b ≤ n + 1) (t : ℝ) :
    LooksAt (-(n : ℤ)) (n + 1) ((rowRings K p q (box n)).semi t f) := by
  intro x y h
  unfold Rings.semi
  refine tsum_congr fun l ↦ ?_
  exact congrArg (fun v ↦ (rowRings K p q (box n)).weight t l * v)
    (hf _ _ fun j hj ↦ run_congr_box n l h j ⟨ha.trans hj.1, hj.2.trans hb⟩)

theorem semi_clocks (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ) (g : (ℤ → ℕ) → ℝ) (x : ℤ → ℕ) :
    (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t g x =
      (rowRings K p q (box n)).semi t g x := by
  rw [← semi_rowRings]

/-- For a start with at most `K` particles at every place, numbers above `K` do not matter. -/
theorem semi_trim (n : ℕ) (t : ℝ) (f : (ℤ → ℕ) → ℝ) {x : ℤ → ℕ} (hx : ∀ i, x i ≤ K) :
    (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x =
      (rowRings K p q (box n)).semi t (fun y ↦ f (trim K y)) x := by
  rw [semi_clocks]
  unfold Rings.semi
  refine tsum_congr fun l ↦ ?_
  exact congrArg (fun v ↦ (rowRings K p q (box n)).weight t l * f v)
    (trim_of_le (run_rowRings_le _ _ hx)).symm

theorem change_trim (f : (ℤ → ℕ) → ℝ) {x : ℤ → ℕ} (hx : ∀ i, x i ≤ K) :
    change K p q a b f x =
      rowChange K p q (Finset.Icc (a - 1) b) (fun y ↦ f (trim K y)) x := by
  rw [change_eq]
  unfold rowChange
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : ∀ d, f (trim K (hop K (i, d) x)) = f (hop K (i, d) x) := fun d ↦
    congrArg f (trim_of_le (hop_le hx (i, d)))
  have e₀ : f (trim K x) = f x := congrArg f (trim_of_le hx)
  change _ = p * (f (trim K (hop K (i, true) x)) - f (trim K x)) +
    q * (f (trim K (hop K (i, false) x)) - f (trim K x))
  rw [e true, e false, e₀]

/-! ### Kept, so the mean rate is zero -/

/-- For a short time `t` the mean of `f` is `f + t * rowChange f`, up to `C * t ^ 2`, with one `C`
for all large boxes and all starts. -/
theorem exists_short_time_box (K : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : LooksAt a b f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∃ (m : ℕ) (C : ℝ), ∀ n, m ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ x,
      |(rowRings K p q (box n)).semi t f x - f x -
        t * rowChange K p q (Finset.Icc (a - 1) b) f x| ≤ C * t ^ 2 := by
  have hg := hf.looksAt_rowChange K p q
  obtain ⟨M₁, h₁⟩ : ∃ M₁ : ℝ, ∀ x, |rowChange K p q (Finset.Icc (a - 1) b) f x| ≤ M₁ :=
    ⟨_, abs_rowChange_le hp hq hM _⟩
  obtain ⟨C, h₂⟩ : ∃ C : ℝ, ∀ x, |rowChange K p q (Finset.Icc (a - 1 - 1) (b + 1))
      (rowChange K p q (Finset.Icc (a - 1) b) f) x| ≤ C :=
    ⟨_, abs_rowChange_le hp hq h₁ _⟩
  refine ⟨a.natAbs + b.natAbs + 2, C, fun n hn t ht x ↦ ?_⟩
  have g₁ : (rowRings K p q (box n)).gen f = rowChange K p q (Finset.Icc (a - 1) b) f :=
    (gen_rowRings K p q n f).trans
      (hf.rowChange_eq (Finset.Icc_subset_Icc (by omega) (by omega)))
  have g₂ : (rowRings K p q (box n)).gen (rowChange K p q (Finset.Icc (a - 1) b) f) =
      rowChange K p q (Finset.Icc (a - 1 - 1) (b + 1))
        (rowChange K p q (Finset.Icc (a - 1) b) f) :=
    (gen_rowRings K p q n _).trans
      (hg.rowChange_eq (Finset.Icc_subset_Icc (by omega) (by omega)))
  have h := abs_semi_sub_gen_le (R := rowRings K p q (box n)) (M' := M₁) (C := C)
    (fun c ↦ rate_nonneg hp hq c) hM (fun y ↦ by rw [g₁]; exact h₁ y)
    (fun y ↦ by rw [g₁, g₂]; exact h₂ y) ht x
  rw [g₁] at h
  exact h

/-- **If the process keeps the mean of `f`, then the mean rate of change of `f` is zero.** -/
theorem integral_rowChange_eq_zero [IsProbabilityMeasure ν] (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : LooksAt a b f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hk : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ ↦ ∫ x, (rowRings K p q (box n)).semi t f x ∂ν) atTop
      (𝓝 (∫ x, f x ∂ν))) :
    ∫ x, rowChange K p q (Finset.Icc (a - 1) b) f x ∂ν = 0 := by
  obtain ⟨m, C, hC⟩ := exists_short_time_box K hp hq hf hM
  have i₁ : Integrable (fun x ↦ f x) ν :=
    integrable_of_abs_le hf.continuous.measurable.aestronglyMeasurable (ae_of_all _ hM)
  have i₂ : Integrable (fun x ↦ rowChange K p q (Finset.Icc (a - 1) b) f x) ν :=
    integrable_of_abs_le
      (continuous_rowChange _ hf.continuous).measurable.aestronglyMeasurable
      (ae_of_all _ (abs_rowChange_le hp hq hM _))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x, rowChange K p q (Finset.Icc (a - 1) b) f x ∂ν := ⟨_, rfl⟩
  have h₁ : ∀ t : ℝ, 0 ≤ t → |t * A| ≤ C * t ^ 2 := by
    intro t ht
    have l := (((hk t ht).sub (tendsto_const_nhds (x := ∫ x, f x ∂ν))).sub
      (tendsto_const_nhds (x := t * A))).abs
    have e : (∫ x, f x ∂ν) - ∫ x, f x ∂ν - t * A = -(t * A) := by ring
    rw [e, abs_neg] at l
    refine le_of_tendsto l ((eventually_ge_atTop (m + (a.natAbs + b.natAbs))).mono fun n hn ↦ ?_)
    have hn' : m ≤ n := (Nat.le_add_right _ _).trans hn
    have hR : (rowRings K p q (box n)).Nonneg := fun c ↦ rate_nonneg hp hq c
    have i₃ : Integrable (fun x ↦ (rowRings K p q (box n)).semi t f x) ν :=
      integrable_of_abs_le
        (hf.semi (by omega) (by omega) t).continuous.measurable.aestronglyMeasurable
        (ae_of_all _ (Rings.abs_semi_le hR ht hM))
    have i₄ : Integrable (fun x ↦ (rowRings K p q (box n)).semi t f x - f x) ν := i₃.sub i₁
    have i₅ : Integrable (fun x ↦ t * rowChange K p q (Finset.Icc (a - 1) b) f x) ν :=
      i₂.const_mul t
    have e' : ∫ x, ((rowRings K p q (box n)).semi t f x - f x -
        t * rowChange K p q (Finset.Icc (a - 1) b) f x) ∂ν =
          (∫ x, (rowRings K p q (box n)).semi t f x ∂ν) - ∫ x, f x ∂ν - t * A := by
      rw [integral_sub i₄ i₅, integral_sub i₃ i₁, integral_const_mul, hA]
    rw [← e']
    exact abs_integral_le_of_abs_le fun x ↦ hC n hn' t ht x
  rw [← hA]
  by_contra hne
  have hpos : 0 < |A| := abs_pos.2 hne
  have hC₁ : |A| ≤ C := by simpa using h₁ 1 zero_le_one
  have hC₀ : 0 < C := hpos.trans_le hC₁
  obtain ⟨t, ht, et⟩ : ∃ t : ℝ, 0 < t ∧ C * t = |A| / 2 :=
    ⟨|A| / 2 / C, div_pos (half_pos hpos) hC₀, by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC₀.ne']⟩
  have h₂ := h₁ t ht.le
  rw [abs_mul, abs_of_pos ht] at h₂
  have h₃ : C * t ^ 2 = t * (|A| / 2) := by
    rw [← et]
    ring
  have h₄ := mul_pos ht hpos
  linarith

/-! ### Far places at the start -/

/-- There are silent bonds on both sides of the places from `a` to `b`, not far away, with high
probability. -/
theorem exists_silent_sides (p q : ℝ) (a b : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Set Readings), MeasurableSet E ∧ (law p q).real E ≤ δ ∧ ∀ ω, ω ∉ E →
      (∃ i, -(m : ℤ) ≤ i ∧ i < a ∧ Silent ω N i) ∧ ∃ i, b ≤ i ∧ i ≤ m ∧ Silent ω N i := by
  have g₁ : Function.Injective fun k : ℕ ↦ a - 1 - (k : ℤ) := fun u v h ↦ by
    have h' : a - 1 - (u : ℤ) = a - 1 - (v : ℤ) := h
    omega
  have g₂ : Function.Injective fun k : ℕ ↦ b + (k : ℤ) := fun u v h ↦ by
    have h' : b + (u : ℤ) = b + (v : ℤ) := h
    omega
  obtain ⟨n₁, h₁⟩ := exists_loud_le p q N g₁ (half_pos hδ)
  obtain ⟨n₂, h₂⟩ := exists_loud_le p q N g₂ (half_pos hδ)
  refine ⟨a.natAbs + b.natAbs + n₁ + n₂ + 1,
    loud N n₁ (fun k : ℕ ↦ a - 1 - (k : ℤ)) ∪ loud N n₂ (fun k : ℕ ↦ b + (k : ℤ)),
    (measurableSet_loud _ _ _).union (measurableSet_loud _ _ _), ?_, fun ω hω ↦ ⟨?_, ?_⟩⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith
  · obtain ⟨k, hk, s⟩ : ∃ k : ℕ, k < n₁ ∧ Silent ω N (a - 1 - (k : ℤ)) := by
      by_contra h
      exact hω (mem_union_left _ fun k hk s ↦ h ⟨k, hk, s⟩)
    exact ⟨a - 1 - (k : ℤ), by omega, by omega, s⟩
  · obtain ⟨k, hk, s⟩ : ∃ k : ℕ, k < n₂ ∧ Silent ω N (b + (k : ℤ)) := by
      by_contra h
      exact hω (mem_union_right _ fun k hk s ↦ h ⟨k, hk, s⟩)
    exact ⟨b + (k : ℤ), by omega, by omega, s⟩

/-- **Between two silent bonds only the start between them counts.** -/
theorem run_congr_between {S : Type*} {move : ℤ × Bool → (ℤ → S) → ℤ → S} (hm : TouchesBond move)
    {A : Finset (ℤ × Bool)} {R : Rings (ℤ → S) A}
    (hR : ∀ (u : A) (x : ℤ → S), R.move u x = move u x) {N : ℕ}
    {L : ℝ × Bool → Readings → List A} (hL : IsRecord A N L) {ω : Readings} (hω : Simple ω)
    {i₁ i₂ : ℤ} (s₁ : Silent ω N i₁) (s₂ : Silent ω N i₂) {x y : ℤ → S}
    (hxy : ∀ l, i₁ < l → l ≤ i₂ → x l = y l) (c : ℝ × Bool) :
    ∀ l, i₁ < l → l ≤ i₂ → R.run x (L c ω) l = R.run y (L c ω) l := by
  refine Growth.Line.ring_induction (A ×ˢ Finset.range N) ω
    (motive := fun c ↦ ∀ l, i₁ < l → l ≤ i₂ → R.run x (L c ω) l = R.run y (L c ω) l)
    (fun c ih ↦ ?_) c
  rcases Growth.Line.none_or_last (A ×ˢ Finset.range N) c ω with h | ⟨⟨⟨i, d⟩, n⟩, v, h⟩
  · intro l hl₁ hl₂
    rw [hL.none c ω hω h]
    exact hxy l hl₁ hl₂
  · have hn : n < N := Finset.mem_range.1 (Finset.mem_product.1 h.mem).2
    have hiA : (i, d) ∈ A := (Finset.mem_product.1 h.mem).1
    have hi₁ : i ≠ i₁ := fun hi ↦ s₁.not_rung d hn v (by rw [← hi]; exact h.rung)
    have hi₂ : i ≠ i₂ := fun hi ↦ s₂.not_rung d hn v (by rw [← hi]; exact h.rung)
    have ih' : ∀ l, i₁ < l → l ≤ i₂ → R.run x (L (v, false) ω) l = R.run y (L (v, false) ω) l :=
      ih ((i, d), n) h.mem v h.rung h.before
    intro l hl₁ hl₂
    rw [run_ring hR hL (Finset.Subset.refl _) hω h hn x,
      run_ring hR hL (Finset.Subset.refl _) hω h hn y, if_pos hiA, if_pos hiA]
    by_cases hi : i₁ < i ∧ i < i₂
    · exact hm.congr i d _ _ l (ih' i hi.1 hi.2.le) (ih' (i + 1) (by omega) (by omega))
        (ih' l hl₁ hl₂)
    · have n₁ : l ≠ i := by omega
      have n₂ : l ≠ i + 1 := by omega
      rw [hm.away i d _ l n₁ n₂, hm.away i d _ l n₁ n₂]
      exact ih' l hl₁ hl₂

/-- **In a large box the starts near its ends hardly matter** for the mean of a function of the
places from `a` to `b`, at all times up to `T`. -/
theorem exists_start_matters_little (K : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (a b : ℤ) (T : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m : ℕ, ∀ n, m ≤ n → ∀ (f : (ℤ → ℕ) → ℝ) (M : ℝ), LooksAt a b f →
      (∀ x, |f x| ≤ M) → ∀ s : ℝ≥0, (s : ℝ) ≤ T → ∀ x y : ℤ → ℕ,
        (∀ j, -(n : ℤ) < j → j ≤ n → x j = y j) →
          |(rowRings K p q (box n)).semi s f x - (rowRings K p q (box n)).semi s f y| ≤
            2 * M * δ := by
  obtain ⟨m, E, mE, pE, hE⟩ := exists_silent_sides p q a b T hδ
  refine ⟨m, fun n hn f M hf hM s hs x y hxy ↦ ?_⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hsT : ⌈(s : ℝ)⌉₊ ≤ T := Nat.ceil_le.2 hs
  have hd : ∀ᵐ ω ∂law p q, ‖f (rowBox K p q n s (x, ω)) - f (rowBox K p q n s (y, ω))‖ ≤
      E.indicator (fun _ ↦ 2 * M) ω := by
    refine (ae_good p q).mono fun ω hω ↦ ?_
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE, Real.norm_eq_abs]
      exact abs_diff_le hM _ _
    · obtain ⟨⟨i₁, l₁, r₁, s₁⟩, i₂, l₂, r₂, s₂⟩ := hE ω hωE
      have e : f (rowBox K p q n s (x, ω)) = f (rowBox K p q n s (y, ω)) := by
        rw [rowBox_of_good hω, rowBox_of_good hω]
        refine hf _ _ fun j hj ↦ ?_
        have hj₁ : a ≤ j := hj.1
        have hj₂ : j ≤ b := hj.2
        exact run_congr_between (touchesBond_hop K) (R := rowRings K p q (box n))
          (fun _ _ ↦ rfl) (isRecord_heard (box n) _) (isGood_of_mem hω).1
          (fun d k hk ↦ s₁ d k (hk.trans_le hsT)) (fun d k hk ↦ s₂ d k (hk.trans_le hsT))
          (fun l h h' ↦ hxy l (by omega) (by omega)) _ j (by omega) (by omega)
      rw [indicator_of_notMem hωE, e, sub_self, norm_zero]
  have hi : ∀ w : ℤ → ℕ, Integrable (fun ω ↦ f (rowBox K p q n s (w, ω))) (law p q) := fun w ↦
    integrable_of_abs_le (hf.continuous.measurable.comp
      ((measurable_rowBox K p q n s).comp measurable_prodMk_left)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hM _)
  rw [← mean_rowBox hp hq hM n s x, ← mean_rowBox hp hq hM n s y, ← integral_sub (hi x) (hi y),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * M)).indicator mE) hd).trans ?_
  rw [integral_indicator_const _ mE, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left pE (mul_nonneg zero_le_two hM₀)

/-! ### The mean rate is zero, so kept -/

/-- The two bonds at the ends of a box change little, if the places there hardly matter. -/
theorem abs_rowChange_sub_gen_le (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} {g : (ℤ → ℕ) → ℝ} {D : ℝ}
    (hD : ∀ x y : ℤ → ℕ, (∀ j, -(n : ℤ) < j → j ≤ n → x j = y j) → |g x - g y| ≤ D)
    (x : ℤ → ℕ) :
    |rowChange K p q (Finset.Icc (-(n : ℤ) - 1) (n + 1)) g x -
      (rowRings K p q (box n)).gen g x| ≤ 2 * ((p + q) * D) := by
  have e : Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) =
      insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have n₁ : -(n : ℤ) - 1 ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n) := by
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have n₂ : (n : ℤ) + 1 ∉ Finset.Icc (-(n : ℤ)) n := by
    simp only [Finset.mem_Icc]
    omega
  have small : ∀ i : ℤ, i < -(n : ℤ) ∨ (n : ℤ) < i →
      |p * (g (hop K (i, true) x) - g x) + q * (g (hop K (i, false) x) - g x)| ≤ (p + q) * D := by
    intro i hi
    have h : ∀ d, |g (hop K (i, d) x) - g x| ≤ D := fun d ↦ hD _ _ fun j h₁ h₂ ↦
      hop_of_ne (show j ≠ i by omega) (show j ≠ i + 1 by omega)
    exact abs_weighted_le hp hq (h true) (h false)
  rw [gen_rowRings, e]
  unfold rowChange
  rw [Finset.sum_insert n₁, Finset.sum_insert n₂]
  have t₁ := abs_le.1 (small (-(n : ℤ) - 1) (Or.inl (by omega)))
  have t₂ := abs_le.1 (small ((n : ℤ) + 1) (Or.inr (by omega)))
  exact abs_le.2 ⟨by linarith [t₁.1, t₂.1], by linarith [t₁.2, t₂.2]⟩

/-- If a step of the length `u` changes `φ` by at most `D * u + c * u ^ 2`, then `φ` changes by at
most `D * t` up to the time `t`. -/
theorem abs_sub_le_of_steps {φ : ℝ → ℝ} {t D c : ℝ} (ht : 0 ≤ t)
    (h : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u → s + u ≤ t → |φ (s + u) - φ s| ≤ D * u + c * u ^ 2) :
    |φ t - φ 0| ≤ D * t := by
  have step : ∀ N : ℕ, |φ t - φ 0| ≤ D * t + c * t ^ 2 * (1 / ((N : ℝ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t / ((N : ℝ) + 1) := ⟨_, rfl⟩
    have hu₀ : 0 ≤ u := by
      rw [hu]
      exact div_nonneg ht hN.le
    have hut : ((N : ℝ) + 1) * u = t := by
      rw [hu, ← mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']
    have ind : ∀ k : ℕ, k ≤ N + 1 → |φ (k * u) - φ 0| ≤ k * (D * u + c * u ^ 2) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hk
        have h₁ := ih ((Nat.le_succ k).trans hk)
        have h₂ : k * u + u ≤ t := by
          calc k * u + u = ((k : ℝ) + 1) * u := by ring
            _ ≤ ((N : ℝ) + 1) * u := mul_le_mul_of_nonneg_right hk' hu₀
            _ = t := hut
        have h₃ := h (k * u) u (mul_nonneg (Nat.cast_nonneg k) hu₀) hu₀ h₂
        have h₄ := abs_sub_le (φ (k * u + u)) (φ (k * u)) (φ 0)
        have e₁ : ((k + 1 : ℕ) : ℝ) * u = k * u + u := by
          push_cast
          ring
        have e₂ : ((k + 1 : ℕ) : ℝ) * (D * u + c * u ^ 2) =
            k * (D * u + c * u ^ 2) + (D * u + c * u ^ 2) := by
          push_cast
          ring
        rw [e₁, e₂]
        linarith
    have h₁ := ind (N + 1) le_rfl
    have e₁ : ((N + 1 : ℕ) : ℝ) * u = t := by
      push_cast
      exact hut
    have e₂ : ((N + 1 : ℕ) : ℝ) * (D * u + c * u ^ 2) =
        D * t + c * t ^ 2 * (1 / ((N : ℝ) + 1)) := by
      have hu' : u = t * (1 / ((N : ℝ) + 1)) := by rw [hu, mul_one_div]
      calc ((N + 1 : ℕ) : ℝ) * (D * u + c * u ^ 2)
          = D * (((N : ℝ) + 1) * u) + c * (((N : ℝ) + 1) * u) * u := by
            push_cast
            ring
        _ = D * t + c * t * u := by rw [hut]
        _ = D * t + c * t * (t * (1 / ((N : ℝ) + 1))) := by rw [← hu']
        _ = D * t + c * t ^ 2 * (1 / ((N : ℝ) + 1)) := by ring
    rw [e₁, e₂] at h₁
    exact h₁
  have l : Tendsto (fun N : ℕ ↦ D * t + c * t ^ 2 * (1 / ((N : ℝ) + 1))) atTop
      (𝓝 (D * t + c * t ^ 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at l
  exact ge_of_tendsto' l step

/-- If the mean of the generator is at most `D` at all times up to `t`, then the mean of `f` changes
by at most `D * t`. -/
theorem abs_mean_semi_sub_le {I : Type*} [Fintype I] {R : Rings (ℤ → ℕ) I} (hR : R.Nonneg)
    [IsProbabilityMeasure ν] {M M₁ M₂ D t : ℝ} (hM : ∀ x, |f x| ≤ M)
    (h₁ : ∀ s : ℝ, 0 ≤ s → ∀ x, |R.gen (R.semi s f) x| ≤ M₁)
    (h₂ : ∀ s : ℝ, 0 ≤ s → ∀ x, |R.gen (R.gen (R.semi s f)) x| ≤ M₂)
    (m₁ : ∀ s : ℝ, Measurable (R.semi s f)) (m₂ : ∀ s : ℝ, Measurable (R.gen (R.semi s f)))
    (hD : ∀ s : ℝ, 0 ≤ s → s ≤ t → |∫ x, R.gen (R.semi s f) x ∂ν| ≤ D) (ht : 0 ≤ t) :
    |(∫ x, R.semi t f x ∂ν) - ∫ x, f x ∂ν| ≤ D * t := by
  have tf : R.Tame f := Rings.tame_of_bounded hM
  have i₁ : ∀ s : ℝ, 0 ≤ s → Integrable (fun x ↦ R.semi s f x) ν := fun s hs ↦
    integrable_of_abs_le (m₁ s).aestronglyMeasurable (ae_of_all _ (Rings.abs_semi_le hR hs hM))
  have i₂ : ∀ s : ℝ, 0 ≤ s → Integrable (fun x ↦ R.gen (R.semi s f) x) ν := fun s hs ↦
    integrable_of_abs_le (m₂ s).aestronglyMeasurable (ae_of_all _ (h₁ s hs))
  have key : |(∫ x, R.semi t f x ∂ν) - ∫ x, R.semi 0 f x ∂ν| ≤ D * t := by
    refine abs_sub_le_of_steps (φ := fun s ↦ ∫ x, R.semi s f x ∂ν) (c := M₂) ht
      fun s u hs hu hsu ↦ ?_
    have a₁ : R.semi (s + u) f = R.semi u (R.semi s f) := by
      rw [add_comm]
      exact Rings.semi_add tf u s
    have i₃ : Integrable (fun x ↦ R.semi (s + u) f x - R.semi s f x) ν :=
      (i₁ (s + u) (add_nonneg hs hu)).sub (i₁ s hs)
    have i₄ : Integrable (fun x ↦ u * R.gen (R.semi s f) x) ν := (i₂ s hs).const_mul u
    have e : ∫ x, (R.semi (s + u) f x - R.semi s f x - u * R.gen (R.semi s f) x) ∂ν =
        (∫ x, R.semi (s + u) f x ∂ν) - ∫ x, R.semi s f x ∂ν -
          u * ∫ x, R.gen (R.semi s f) x ∂ν := by
      rw [integral_sub i₃ i₄, integral_sub (i₁ (s + u) (add_nonneg hs hu)) (i₁ s hs),
        integral_const_mul]
    have b₁ : |(∫ x, R.semi (s + u) f x ∂ν) - ∫ x, R.semi s f x ∂ν -
        u * ∫ x, R.gen (R.semi s f) x ∂ν| ≤ M₂ * u ^ 2 := by
      rw [← e]
      refine abs_integral_le_of_abs_le fun x ↦ ?_
      rw [a₁]
      exact abs_semi_sub_gen_le hR (Rings.abs_semi_le hR hs hM) (h₁ s hs) (h₂ s hs) hu x
    have b₂ : |u * ∫ x, R.gen (R.semi s f) x ∂ν| ≤ D * u := by
      rw [abs_mul, abs_of_nonneg hu, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD s hs (by linarith)) hu
    have c₁ := abs_le.1 b₁
    have c₂ := abs_le.1 b₂
    exact abs_le.2 ⟨by linarith [c₁.1, c₂.1], by linarith [c₁.2, c₂.2]⟩
  rw [Rings.semi_zero tf] at key
  exact key

/-- **If the mean rate of change is zero for every function of finitely many places, then in a large
box the mean of `f` hardly changes** up to the time `t`. -/
theorem exists_box_kept [IsProbabilityMeasure ν] (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hν : ∀ (a b : ℤ) (g : (ℤ → ℕ) → ℝ), LooksAt a b g →
      ∫ x, rowChange K p q (Finset.Icc (a - 1) b) g x ∂ν = 0)
    (hf : LooksAt a b f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ n, m ≤ n → |(∫ x, (rowRings K p q (box n)).semi t f x ∂ν) - ∫ x, f x ∂ν| ≤
      2 * ((p + q) * (2 * M * δ)) * t := by
  obtain ⟨m, hm⟩ := exists_start_matters_little K hp hq a b ⌈t⌉₊ hδ
  refine ⟨m + (a.natAbs + b.natAbs), fun n hn ↦ ?_⟩
  have hn' : m ≤ n := (Nat.le_add_right _ _).trans hn
  have hR : (rowRings K p q (box n)).Nonneg := fun c ↦ rate_nonneg hp hq c
  have lf : ∀ s : ℝ, LooksAt (-(n : ℤ)) (n + 1) ((rowRings K p q (box n)).semi s f) := fun s ↦
    hf.semi (by omega) (by omega) s
  have bf : ∀ s : ℝ, 0 ≤ s → ∀ x, |(rowRings K p q (box n)).semi s f x| ≤ M := fun s hs x ↦
    Rings.abs_semi_le hR hs hM x
  have cf : ∀ s : ℝ, Continuous ((rowRings K p q (box n)).gen
      ((rowRings K p q (box n)).semi s f)) := fun s ↦ by
    rw [gen_rowRings]
    exact continuous_rowChange _ (lf s).continuous
  obtain ⟨M₁, eM₁⟩ : ∃ M₁ : ℝ, M₁ =
      (Finset.Icc (-(n : ℤ)) n).card * ((p + q) * (2 * M)) := ⟨_, rfl⟩
  have h₁ : ∀ s : ℝ, 0 ≤ s → ∀ x, |(rowRings K p q (box n)).gen
      ((rowRings K p q (box n)).semi s f) x| ≤ M₁ := fun s hs x ↦ by
    rw [gen_rowRings, eM₁]
    exact abs_rowChange_le hp hq (bf s hs) _ x
  have h₂ : ∀ s : ℝ, 0 ≤ s → ∀ x, |(rowRings K p q (box n)).gen ((rowRings K p q (box n)).gen
      ((rowRings K p q (box n)).semi s f)) x| ≤
        (Finset.Icc (-(n : ℤ)) n).card * ((p + q) * (2 * M₁)) := fun s hs x ↦ by
    rw [gen_rowRings K p q n ((rowRings K p q (box n)).gen ((rowRings K p q (box n)).semi s f))]
    exact abs_rowChange_le hp hq (h₁ s hs) _ x
  refine abs_mean_semi_sub_le hR hM h₁ h₂ (fun s ↦ (lf s).continuous.measurable)
    (fun s ↦ (cf s).measurable) (fun s hs hst ↦ ?_) ht
  have hd : ∀ x y : ℤ → ℕ, (∀ j, -(n : ℤ) < j → j ≤ n → x j = y j) →
      |(rowRings K p q (box n)).semi s f x - (rowRings K p q (box n)).semi s f y| ≤ 2 * M * δ :=
    fun x y hxy ↦ hm n hn' f M hf hM ⟨s, hs⟩ (hst.trans (Nat.le_ceil t)) x y hxy
  have i₁ : Integrable (fun x ↦ rowChange K p q (Finset.Icc (-(n : ℤ) - 1) (n + 1))
      ((rowRings K p q (box n)).semi s f) x) ν :=
    integrable_of_abs_le
      (continuous_rowChange _ (lf s).continuous).measurable.aestronglyMeasurable
      (ae_of_all _ (abs_rowChange_le hp hq (bf s hs) _))
  have i₂ : Integrable (fun x ↦ (rowRings K p q (box n)).gen
      ((rowRings K p q (box n)).semi s f) x) ν :=
    integrable_of_abs_le (cf s).measurable.aestronglyMeasurable (ae_of_all _ (h₁ s hs))
  have e : ∫ x, (rowChange K p q (Finset.Icc (-(n : ℤ) - 1) (n + 1))
      ((rowRings K p q (box n)).semi s f) x -
        (rowRings K p q (box n)).gen ((rowRings K p q (box n)).semi s f) x) ∂ν =
      -∫ x, (rowRings K p q (box n)).gen ((rowRings K p q (box n)).semi s f) x ∂ν := by
    rw [integral_sub i₁ i₂, hν _ _ _ (lf s), zero_sub]
  rw [← abs_neg, ← e]
  exact abs_integral_le_of_abs_le (abs_rowChange_sub_gen_le hp hq hd)

/-! ### Both directions -/

/-- **The equilibria are the laws that the process keeps.** -/
theorem keptByProcess : KeptByProcess := by
  intro K p q ν hp hq hν room
  constructor
  · intro h t ht a b f hf
    obtain ⟨M, hM⟩ := hf.exists_bound K
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM fun _ ↦ 0)
    have e₁ : ∀ n : ℕ, ∫ x, (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x ∂ν =
        ∫ x, (rowRings K p q (box n)).semi t (fun y ↦ f (trim K y)) x ∂ν := fun n ↦
      integral_congr_ae (room.mono fun x hx ↦ semi_trim n t f hx)
    have e₂ : ∫ x, f x ∂ν = ∫ x, f (trim K x) ∂ν :=
      integral_congr_ae (room.mono fun x hx ↦ congrArg f (trim_of_le hx).symm)
    have zero : ∀ (a b : ℤ) (g : (ℤ → ℕ) → ℝ), LooksAt a b g →
        ∫ x, rowChange K p q (Finset.Icc (a - 1) b) g x ∂ν = 0 := fun a b g hg ↦ by
      rw [← change_eq]
      exact h.stays a b g hg
    simp only [e₁]
    rw [e₂]
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (p + q) * M * t := ⟨_, rfl⟩
    have hA₀ : 0 ≤ A := by
      rw [hA]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hp hq)) hM₀) ht
    have hA₁ : 0 < A + 1 := by linarith
    have hδ : 0 < ε / (A + 1) := div_pos hε hA₁
    obtain ⟨m, hm⟩ := exists_box_kept hp hq zero (hf.cut K) hM ht hδ
    refine ⟨m, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hm n hn).trans_lt ?_
    calc 2 * ((p + q) * (2 * M * (ε / (A + 1)))) * t = A * (ε / (A + 1)) := by
          rw [hA]
          ring
      _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_right (lt_add_one A) hδ
      _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hA₁.ne']
  · intro h
    refine ⟨hν, room, fun a b f hf ↦ ?_⟩
    obtain ⟨M, hM⟩ := hf.exists_bound K
    have e : ∫ x, change K p q a b f x ∂ν =
        ∫ x, rowChange K p q (Finset.Icc (a - 1) b) (fun y ↦ f (trim K y)) x ∂ν :=
      integral_congr_ae (room.mono fun x hx ↦ change_trim f hx)
    rw [e]
    refine integral_rowChange_eq_zero hp hq (hf.cut K) hM fun t ht ↦ ?_
    refine (h t ht a b (fun y ↦ f (trim K y)) (hf.cut K)).congr fun n ↦ ?_
    exact integral_congr_ae (ae_of_all _ fun x ↦ semi_clocks K p q n t _ x)

end GroupApproximation.KExclusion.Equilibrium.TwoWay

import GroupApproximation.Dye.Folner
import GroupApproximation.Dye.Lift
import GroupApproximation.Dye.Products

/-!
# The action at the end of a tower of finite sets

A `FolnerTower` of the countable group `G` gives a free ergodic action of `G` on the `2`-adic
integers with the orbits of the odometer (`FolnerTower.hasOdometerOrbits`).

The first `k n` digits of `x` are a point of level `n`, which has a piece and a place in the group.
`τ.Rel g x y` says that from some level on, `y` lies in the piece of `x` and its place is `g` times
that of `x`.  For almost every `x`, each `y` in the orbit of `x` under the odometer has exactly one
such `g`, and each `g` has exactly one such `y`.  The action sends `x` to this `y`.
-/

open Filter MeasureTheory Set

namespace NoQuantitativeDye

variable {G : Type} [Group G]

/-! ## From a relation to an action -/

/-- Let `R g x y` be a relation such that, for almost every `x`, it is a bijection between the group
and the orbit of `x` under the odometer.  If it respects products, then it is a free ergodic action
with the orbits of the odometer, and `g` sends almost every `x` to the related point. -/
theorem exists_action_of_relation {R : G → ℤ_[2] → ℤ_[2] → Prop} {S : Set ℤ_[2]}
    (hS : MeasurableSet S) (hae : ∀ᵐ x ∂haar, x ∈ S) (hadd : ∀ x ∈ S, ∀ l : ℤ, x + l ∈ S)
    (hone : ∀ x, R 1 x x) (hmul : ∀ g h x y z, R h x y → R g y z → R (g * h) x z)
    (hex : ∀ x ∈ S, ∀ g, ∃ l : ℤ, R g x (x + l))
    (huniq : ∀ x ∈ S, ∀ g, ∀ l l' : ℤ, R g x (x + l) → R g x (x + l') → l = l')
    (hcov : ∀ x ∈ S, ∀ l : ℤ, ∃ g, R g x (x + l)) (hfree : ∀ g x, R g x x → g = 1)
    (hmeas : ∀ g, ∀ l : ℤ, MeasurableSet {x | R g x (x + l)}) :
    ∃ σ : G →* Equiv.Perm ℤ_[2], IsFreeErgodic haar σ ∧
      (∀ᵐ x ∂haar,
        (Set.range fun g ↦ σ g x) = Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x) ∧
      ∀ g, ∀ x ∈ S, R g x (σ g x) := by
  classical
  obtain ⟨e, he, he0⟩ : ∃ e : G → ℤ_[2] → ℤ,
      (∀ g, ∀ x ∈ S, R g x (x + (e g x : ℤ_[2]))) ∧ ∀ g, ∀ x ∉ S, e g x = 0 := by
    refine ⟨fun g x ↦ if h : x ∈ S then (hex x h g).choose else 0, fun g x hx ↦ ?_,
      fun g x hx ↦ dif_neg hx⟩
    simp only [dif_pos hx]
    exact (hex x hx g).choose_spec
  have heq : ∀ g, ∀ x ∈ S, ∀ l : ℤ, R g x (x + l) → e g x = l := fun g x hx l h ↦
    huniq x hx g _ _ (he g x hx) h
  have he1 : ∀ x, x + (e 1 x : ℤ_[2]) = x := by
    intro x
    have h1 : e 1 x = 0 := by
      by_cases hx : x ∈ S
      · refine heq 1 x hx 0 ?_
        rw [Int.cast_zero, add_zero]
        exact hone x
      · exact he0 1 x hx
    rw [h1, Int.cast_zero, add_zero]
  have hem : ∀ g h x, x + (e (g * h) x : ℤ_[2]) =
      x + (e h x : ℤ_[2]) + (e g (x + (e h x : ℤ_[2])) : ℤ_[2]) := by
    intro g h x
    by_cases hx : x ∈ S
    · have h1 : R (g * h) x (x + ((e h x + e g (x + (e h x : ℤ_[2])) : ℤ) : ℤ_[2])) := by
        rw [Int.cast_add, ← add_assoc]
        exact hmul g h _ _ _ (he h x hx) (he g _ (hadd x hx _))
      rw [heq (g * h) x hx _ h1, Int.cast_add, ← add_assoc]
    · rw [he0 h x hx, Int.cast_zero, add_zero, he0 g x hx, he0 (g * h) x hx]
  let σ : G →* Equiv.Perm ℤ_[2] := MonoidHom.toHomPerm
    { toFun := fun g x ↦ x + (e g x : ℤ_[2])
      map_one' := funext he1
      map_mul' := fun g h ↦ funext (hem g h) }
  have hσ : ∀ g x, σ g x = x + (e g x : ℤ_[2]) := fun _ _ ↦ rfl
  have hem' : ∀ g, Measurable (e g) := by
    intro g
    refine measurable_to_countable' fun l ↦ ?_
    have h1 : e g ⁻¹' {l} = S ∩ {x | R g x (x + l)} ∪ Sᶜ ∩ {_x | (0 : ℤ) = l} := by
      ext x
      constructor
      · intro hl
        have hl' : e g x = l := hl
        by_cases hx : x ∈ S
        · have h2 := he g x hx
          rw [hl'] at h2
          exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨hx, (he0 g x hx).symm.trans hl'⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact heq g x hx l h
        · exact (he0 g x hx).trans h
    rw [h1]
    exact (hS.inter (hmeas g l)).union (hS.compl.inter (MeasurableSet.const _))
  have hm : ∀ g, MeasurePreserving (σ g) haar haar := fun g ↦
    measurePreserving_of_powers measurePreserving_odometer (σ g) (hem' g)
      fun y ↦ (hσ g y).trans (odometer_zpow (e g y) y).symm
  have hf : ∀ g, g ≠ 1 → ∀ᵐ x ∂haar, σ g x ≠ x := by
    refine fun g hg ↦ hae.mono fun x hx h ↦ hg ?_
    have h1 := he g x hx
    rw [← hσ g x, h] at h1
    exact hfree g x h1
  have ho : ∀ᵐ x ∂haar,
      (Set.range fun g ↦ σ g x) = Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x := by
    refine hae.mono fun x hx ↦ Set.ext fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨e g x, (odometer_zpow (e g x) x).trans hg⟩
    · rintro ⟨l, hl⟩
      obtain ⟨g, hg⟩ := hcov x hx l
      have h1 : σ g x = (odometer.toEquiv ^ l) x := by
        rw [hσ, heq g x hx l hg, odometer_zpow]
      exact ⟨g, h1.trans hl⟩
  exact ⟨σ, isFreeErgodic_of_orbits hm hf ho, ho, he⟩

/-! ## Points whose digits agree from some place on -/

/-- The digits of `x` and `y` agree from the place `m` on. -/
def AgreeFrom (m : ℕ) (x y : ℤ_[2]) : Prop :=
  ∀ i, m ≤ i → digit x i = digit y i

theorem div_pos_eq {m : ℕ} (n : ℕ) {x y : ℤ_[2]} (h : AgreeFrom m x y) :
    pos n x / 2 ^ m = pos n y / 2 ^ m := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i + m < n
  · rw [testBit_pos hi, testBit_pos hi]
    exact h _ (Nat.le_add_left m i)
  · rw [testBit_pos_of_le (not_lt.1 hi), testBit_pos_of_le (not_lt.1 hi)]

/-! ## Null sets -/

/-- The set of all `x` whose first `m` digits lie in the finite set `A`. -/
theorem measureReal_pos_mem_le (m : ℕ) (A : Finset ℕ) :
    haar.real {x | pos m x ∈ A} ≤ A.card * (1 / 2) ^ m := by
  have h1 : {x | pos m x ∈ A} = ⋃ p ∈ A, {x : ℤ_[2] | pos m x = p} := by
    ext x
    simp
  rw [h1]
  refine (measureReal_biUnion_finset_le A _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul A _ _ fun p _ ↦ ?_
  by_cases hp : p < 2 ^ m
  · exact (haar_pos_eq hp).le
  · have h2 : {x : ℤ_[2] | pos m x = p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x (hx : pos m x = p) ↦ hp (hx ▸ pos_lt m x)
    rw [h2, measureReal_empty]
    positivity

/-- The lemma of Borel and Cantelli for sets with the measure `C / 2 ^ n`. -/
theorem ae_eventually_notMem_of_le {E : ℕ → Set ℤ_[2]} {C : ℝ}
    (h : ∀ᶠ n in atTop, haar.real (E n) ≤ C * (1 / 2) ^ n) :
    ∀ᵐ x ∂haar, ∀ᶠ n in atTop, x ∉ E n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 : ∀ n, haar {x | N ≤ n ∧ x ∈ E n} ≤ ENNReal.ofReal (C * (1 / 2) ^ n) := by
    intro n
    by_cases hn : N ≤ n
    · have h2 : {x | N ≤ n ∧ x ∈ E n} ⊆ E n := fun x hx ↦ hx.2
      have h3 : haar (E n) = ENNReal.ofReal (haar.real (E n)) :=
        (ENNReal.ofReal_toReal (measure_ne_top haar (E n))).symm
      refine (measure_mono h2).trans ?_
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (hN n hn)
    · have h2 : {x | N ≤ n ∧ x ∈ E n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hn hx.1
      rw [h2, measure_empty]
      simp
  have h3 : (∑' n, haar {x | N ≤ n ∧ x ∈ E n}) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_geometric_two.mul_left C).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum h1)
  filter_upwards [ae_eventually_notMem h3] with x hx
  filter_upwards [hx, eventually_ge_atTop N] with n h4 h5 h6
  exact h4 ⟨h5, h6⟩

/-- `Finset.mem_filter` for every way to decide. -/
theorem mem_filter_of_dec {p : ℕ → Prop} {_ : DecidablePred p} {s : Finset ℕ} {a : ℕ} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

namespace FolnerTower

variable (τ : FolnerTower G)

theorem k_le (n : ℕ) : τ.k n ≤ τ.k (n + 1) :=
  (τ.strictMono_k (Nat.lt_succ_self n)).le

/-! ## The relation -/

/-- At level `n`, `y` lies in the piece of `x`, and its place is `g` times that of `x`. -/
def RelAt (g : G) (n : ℕ) (x y : ℤ_[2]) : Prop :=
  τ.piece n (pos (τ.k n) y) = τ.piece n (pos (τ.k n) x) ∧
    τ.place n (pos (τ.k n) y) = g * τ.place n (pos (τ.k n) x)

/-- From some level on, `y` lies in the piece of `x`, and its place is `g` times that of `x`. -/
def Rel (g : G) (x y : ℤ_[2]) : Prop :=
  ∀ᶠ n in atTop, τ.RelAt g n x y

theorem rel_one (x : ℤ_[2]) : τ.Rel 1 x x :=
  Eventually.of_forall fun _ ↦ ⟨rfl, (one_mul _).symm⟩

theorem rel_mul (g h : G) (x y z : ℤ_[2]) (h1 : τ.Rel h x y) (h2 : τ.Rel g y z) :
    τ.Rel (g * h) x z := by
  unfold Rel at h1 h2 ⊢
  filter_upwards [h1, h2] with n a b
  exact ⟨b.1.trans a.1, by rw [b.2, a.2, mul_assoc]⟩

theorem eq_one_of_rel (g : G) (x : ℤ_[2]) (h : τ.Rel g x x) : g = 1 := by
  obtain ⟨n, hn⟩ := Filter.Eventually.exists h
  exact mul_eq_right.1 hn.2.symm

theorem measurableSet_rel (g : G) (l : ℤ) : MeasurableSet {x | τ.Rel g x (x + l)} := by
  have h1 : ∀ n, MeasurableSet {x : ℤ_[2] | τ.RelAt g n x (x + l)} := by
    intro n
    have h2 : Measurable fun x : ℤ_[2] ↦ (pos (τ.k n) (x + l), pos (τ.k n) x) :=
      ((measurable_pos (τ.k n)).comp (measurePreserving_add (l : ℤ_[2])).measurable).prodMk
        (measurable_pos (τ.k n))
    exact h2 (MeasurableSet.of_discrete (s := {p : ℕ × ℕ |
      τ.piece n p.1 = τ.piece n p.2 ∧ τ.place n p.1 = g * τ.place n p.2}))
  have h2 : {x | τ.Rel g x (x + l)} =
      ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), {x : ℤ_[2] | τ.RelAt g n x (x + l)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact eventually_atTop
  rw [h2]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ h1 n

/-! ## From one level to the next -/

theorem eventually_agree {x y : ℤ_[2]} (h : SameTail (digit x) (digit y)) :
    ∀ᶠ n in atTop, AgreeFrom (τ.k n) x y := by
  obtain ⟨m, hm⟩ := Set.Finite.bddAbove h
  filter_upwards [τ.strictMono_k.tendsto_atTop.eventually_gt_atTop m] with n hn i hi
  by_contra hcon
  have h1 : i ≤ m := hm hcon
  omega

/-- If `x` and `y` are good, then they are in the same piece of the next level, and the ratio of
their places stays the same if they were in the same piece before. -/
theorem step {n : ℕ} {x y : ℤ_[2]} (ha : AgreeFrom (τ.k n) x y)
    (hx : pos (τ.k (n + 1)) x ∉ τ.bad n) (hy : pos (τ.k (n + 1)) y ∉ τ.bad n) :
    τ.piece (n + 1) (pos (τ.k (n + 1)) y) = τ.piece (n + 1) (pos (τ.k (n + 1)) x) ∧
      ∀ g, τ.RelAt g n x y → τ.RelAt g (n + 1) x y := by
  have h0 := (div_pos_eq (τ.k (n + 1)) ha).symm
  have h3 := τ.same_piece n _ (pos_lt _ y) _ (pos_lt _ x) hy hx h0
  refine ⟨h3, fun g hg ↦ ⟨h3, ?_⟩⟩
  have h1 := τ.ratio n _ (pos_lt _ y) _ (pos_lt _ x) hy hx h0
  rw [pos_mod (τ.k_le n) y, pos_mod (τ.k_le n) x] at h1
  have h2 := h1 hg.1
  rw [hg.2, mul_inv_cancel_right] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- Two good points with the same tail are related by some `g`. -/
theorem exists_rel {x y : ℤ_[2]} (hs : SameTail (digit x) (digit y))
    (hx : ∀ᶠ n in atTop, pos (τ.k (n + 1)) x ∉ τ.bad n)
    (hy : ∀ᶠ n in atTop, pos (τ.k (n + 1)) y ∉ τ.bad n) : ∃ g, τ.Rel g x y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((τ.eventually_agree hs).and (hx.and hy))
  have h0 := τ.step (hN N le_rfl).1 (hN N le_rfl).2.1 (hN N le_rfl).2.2
  refine ⟨τ.place (N + 1) (pos (τ.k (N + 1)) y) * (τ.place (N + 1) (pos (τ.k (N + 1)) x))⁻¹,
    eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h0.1, (inv_mul_cancel_right _ _).symm⟩
  | succ n hn ih =>
    have h1 := hN n (Nat.le_of_succ_le hn)
    have h2 := τ.step h1.1 h1.2.1 h1.2.2
    exact h2.2 _ ih

/-- For each `g` there is at most one related point. -/
theorem rel_unique {g : G} {x y z : ℤ_[2]} (hy : SameTail (digit x) (digit y))
    (hz : SameTail (digit x) (digit z)) (h1 : τ.Rel g x y) (h2 : τ.Rel g x z) : y = z := by
  obtain ⟨n, ⟨a1, a2⟩, b1, b2⟩ := (((τ.eventually_agree hy).and (τ.eventually_agree hz)).and
    (Filter.Eventually.and h1 h2)).exists
  have h3 : pos (τ.k n) y = pos (τ.k n) z :=
    τ.inj n _ (pos_lt _ y) _ (pos_lt _ z) (b1.1.trans b2.1.symm) (b1.2.trans b2.2.symm)
  refine digit_injective (funext fun i ↦ ?_)
  by_cases hi : i < τ.k n
  · exact pos_eq_iff.1 h3 i hi
  · exact (a1 i (not_lt.1 hi)).symm.trans (a2 i (not_lt.1 hi))

/-! ## Partners -/

/-- In its piece of level `n`, the point `x` can be moved by `g`, to a point that is good. -/
def HasPartner (g : G) (n : ℕ) (x : ℤ_[2]) : Prop :=
  ∃ w < 2 ^ τ.k n, τ.piece n w = τ.piece n (pos (τ.k n) x) ∧
    τ.place n w = g * τ.place n (pos (τ.k n) x) ∧
    w + 2 ^ τ.k n * (pos (τ.k (n + 1)) x / 2 ^ τ.k n) ∉ τ.bad n

/-- For each `g` there is a related point.  The partner of `x` at one level is its partner at all
later levels. -/
theorem exists_partner {g : G} {x : ℤ_[2]}
    (hx : ∀ᶠ n in atTop, pos (τ.k (n + 1)) x ∉ τ.bad n)
    (hg : ∀ᶠ n in atTop, τ.HasPartner g n x) :
    ∃ y, SameTail (digit x) (digit y) ∧ τ.Rel g x y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.and hg)
  obtain ⟨w, hw, hw1, hw2, -⟩ := (hN N le_rfl).2
  obtain ⟨y, hy⟩ := digit_surjective fun i ↦ if i < τ.k N then w.testBit i else digit x i
  have hy1 : ∀ i, i < τ.k N → digit y i = w.testBit i := fun i hi ↦
    (congrFun hy i).trans (if_pos hi)
  have ha : AgreeFrom (τ.k N) x y := fun i hi ↦
    ((congrFun hy i).trans (if_neg (not_lt.2 hi))).symm
  have hp : pos (τ.k N) y = w := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    by_cases hi : i < τ.k N
    · rw [testBit_pos hi, hy1 i hi]
    · rw [testBit_pos_of_le (not_lt.1 hi)]
      exact (Nat.testBit_lt_two_pow
        (hw.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (not_lt.1 hi)))).symm
  have hs : SameTail (digit x) (digit y) := by
    refine Set.Finite.subset (Set.finite_lt_nat (τ.k N)) fun i hi ↦ ?_
    have hi' : digit x i ≠ digit y i := hi
    exact not_le.1 fun hcon ↦ hi' (ha i hcon)
  refine ⟨y, hs, eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨(congrArg (τ.piece N) hp).trans hw1, (congrArg (τ.place N) hp).trans hw2⟩
  | succ n hn ih =>
    obtain ⟨u, hu, hu1, hu2, hu3⟩ := (hN n hn).2
    have han : AgreeFrom (τ.k n) x y := fun i hi ↦
      ha i ((τ.strictMono_k.monotone hn).trans hi)
    have h1 : u = pos (τ.k n) y :=
      τ.inj n _ hu _ (pos_lt _ y) (hu1.trans ih.1.symm) (hu2.trans ih.2.symm)
    have h2 : u + 2 ^ τ.k n * (pos (τ.k (n + 1)) x / 2 ^ τ.k n) = pos (τ.k (n + 1)) y := by
      rw [div_pos_eq _ han, h1, ← pos_mod (τ.k_le n) y]
      exact Nat.mod_add_div _ _
    rw [h2] at hu3
    have h3 := τ.step han (hN n hn).1 hu3
    exact h3.2 g ih

/-! ## Almost every point is good -/

theorem pow_mul_half_pow (m : ℕ) (a b : ℝ) : a * b * 2 ^ m * (1 / 2) ^ m = a * b := by
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem ae_notMem_bad : ∀ᵐ x ∂haar, ∀ᶠ n in atTop, pos (τ.k (n + 1)) x ∉ τ.bad n := by
  refine ae_eventually_notMem_of_le (E := fun n ↦ {x | pos (τ.k (n + 1)) x ∈ τ.bad n}) (C := 4)
    (Eventually.of_forall fun n ↦ ?_)
  refine (measureReal_pos_mem_le _ _).trans ?_
  rw [← pow_mul_half_pow (τ.k (n + 1)) 4 ((1 / 2) ^ n)]
  exact mul_le_mul_of_nonneg_right (τ.card_bad n) (by positivity)

/-- The point `z` of level `n + 1` is the partner of `v`: it lies in the same copy of level `n`, in
the same piece, and its place is `g` times that of `v`. -/
def IsPartner (g : G) (n v z : ℕ) : Prop :=
  z / 2 ^ τ.k n = v / 2 ^ τ.k n ∧
    τ.piece n (z % 2 ^ τ.k n) = τ.piece n (v % 2 ^ τ.k n) ∧
    τ.place n (z % 2 ^ τ.k n) = g * τ.place n (v % 2 ^ τ.k n)

/-- The points whose partner is bad are at most as many as the bad points. -/
theorem exists_badPartner (g : G) (n : ℕ) : ∃ B : Finset ℕ, B.card ≤ (τ.bad n).card ∧
    ∀ v < 2 ^ τ.k (n + 1), ∀ z ∈ τ.bad n, τ.IsPartner g n v z → v ∈ B := by
  classical
  refine ⟨(Finset.range (2 ^ τ.k (n + 1))).filter fun v ↦ ∃ z, z ∈ τ.bad n ∧ τ.IsPartner g n v z,
    ?_, fun v hv z hz h ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, z, hz, h⟩⟩
  refine Finset.card_le_card_of_forall_subsingleton (τ.IsPartner g n)
    (fun v hv ↦ (Finset.mem_filter.1 hv).2) fun z _ v hv v' hv' ↦ ?_
  have h1 : τ.IsPartner g n v z := hv.2
  have h2 : τ.IsPartner g n v' z := hv'.2
  have hpos : 0 < 2 ^ τ.k n := Nat.two_pow_pos _
  have h3 : v % 2 ^ τ.k n = v' % 2 ^ τ.k n :=
    τ.inj n _ (Nat.mod_lt _ hpos) _ (Nat.mod_lt _ hpos) (h1.2.1.symm.trans h2.2.1)
      (mul_left_cancel (h1.2.2.symm.trans h2.2.2))
  rw [← Nat.mod_add_div v (2 ^ τ.k n), ← Nat.mod_add_div v' (2 ^ τ.k n), h3,
    h1.1.symm.trans h2.1]

theorem ae_hasPartner (g : G) : ∀ᵐ x ∂haar, ∀ᶠ n in atTop, τ.HasPartner g n x := by
  have h1 : ∀ᶠ n in atTop, haar.real {x | ¬ τ.HasPartner g n x} ≤ 6 * (1 / 2) ^ n := by
    filter_upwards [τ.move g] with n hn
    obtain ⟨A, hA, hA'⟩ : ∃ A : Finset ℕ, (A.card : ℝ) ≤ 2 * (1 / 2) ^ n * 2 ^ τ.k n ∧
        ∀ v < 2 ^ τ.k n, v ∉ A →
          ∃ w < 2 ^ τ.k n, τ.piece n w = τ.piece n v ∧ τ.place n w = g * τ.place n v :=
      ⟨_, hn, fun v hv hvA ↦ by_contra fun hcon ↦
        hvA (mem_filter_of_dec.2 ⟨Finset.mem_range.2 hv, hcon⟩)⟩
    obtain ⟨B, hB, hB'⟩ := τ.exists_badPartner g n
    have h2 : {x | ¬ τ.HasPartner g n x} ⊆
        {x | pos (τ.k n) x ∈ A} ∪ {x | pos (τ.k (n + 1)) x ∈ B} := by
      intro x hx
      by_contra hcon
      rw [mem_union, not_or, mem_setOf_eq, mem_setOf_eq] at hcon
      obtain ⟨w, hw, hw1, hw2⟩ := hA' _ (pos_lt _ x) hcon.1
      refine hx ⟨w, hw, hw1, hw2, fun hz ↦ hcon.2 ?_⟩
      have h3 : (w + 2 ^ τ.k n * (pos (τ.k (n + 1)) x / 2 ^ τ.k n)) % 2 ^ τ.k n = w := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
      have h4 : (w + 2 ^ τ.k n * (pos (τ.k (n + 1)) x / 2 ^ τ.k n)) / 2 ^ τ.k n =
          pos (τ.k (n + 1)) x / 2 ^ τ.k n := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hw, zero_add]
      refine hB' _ (pos_lt _ x) _ hz ⟨h4, ?_, ?_⟩
      · rw [h3, pos_mod (τ.k_le n) x, hw1]
      · rw [h3, pos_mod (τ.k_le n) x, hw2]
    refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_)
    have h5 : haar.real {x | pos (τ.k n) x ∈ A} ≤ 2 * (1 / 2) ^ n := by
      refine (measureReal_pos_mem_le _ _).trans ?_
      rw [← pow_mul_half_pow (τ.k n) 2 ((1 / 2) ^ n)]
      exact mul_le_mul_of_nonneg_right hA (by positivity)
    have h6 : haar.real {x | pos (τ.k (n + 1)) x ∈ B} ≤ 4 * (1 / 2) ^ n := by
      refine (measureReal_pos_mem_le _ _).trans ?_
      rw [← pow_mul_half_pow (τ.k (n + 1)) 4 ((1 / 2) ^ n)]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hB).trans (τ.card_bad n)) (by positivity)
    linarith
  exact (ae_eventually_notMem_of_le h1).mono fun x hx ↦ hx.mono fun n hn ↦
    by_contra fun h ↦ hn h

/-! ## The action -/

include τ in
/-- **The action at the end of the tower.** -/
theorem hasOdometerOrbits [Countable G] : HasOdometerOrbits G := by
  have h1 : ∀ᵐ x ∂haar, (∀ᶠ n in atTop, pos (τ.k (n + 1)) x ∉ τ.bad n) ∧
      (∀ g, ∀ᶠ n in atTop, τ.HasPartner g n x) ∧
      ∀ y, SameTail (digit x) (digit y) ↔ ∃ k : ℤ, y = x + k := by
    filter_upwards [τ.ae_notMem_bad, ae_all_iff.2 τ.ae_hasPartner, ae_sameTail_iff] with x a b c
    exact ⟨a, b, c⟩
  obtain ⟨t, ht, htm, hgood⟩ := Filter.Eventually.exists_measurable_mem h1
  have ht' : ∀ᵐ x ∂haar, x ∈ t := ht
  have hae : ∀ᵐ (x : ℤ_[2]) ∂haar, ∀ l : ℤ, x + l ∈ t := ae_add_int (p := fun x ↦ x ∈ t) ht'
  have hSm : MeasurableSet {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t} := by
    have h2 : {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t} = ⋂ l : ℤ, (fun x : ℤ_[2] ↦ x + l) ⁻¹' t := by
      ext x
      rw [mem_iInter]
      exact Iff.rfl
    rw [h2]
    exact MeasurableSet.iInter fun l ↦ (measurePreserving_add (l : ℤ_[2])).measurable htm
  have h0 : ∀ x : ℤ_[2], (∀ l : ℤ, x + l ∈ t) → x ∈ t := by
    intro x hx
    have h2 := hx 0
    rwa [Int.cast_zero, add_zero] at h2
  refine Exists.imp (fun σ h ↦ ⟨h.1, h.2.1⟩) (exists_action_of_relation (R := τ.Rel) hSm hae
    (fun x hx l ↦ ?_) τ.rel_one τ.rel_mul (fun x hx g ↦ ?_) (fun x hx g l l' h2 h3 ↦ ?_)
    (fun x hx l ↦ ?_) τ.eq_one_of_rel τ.measurableSet_rel)
  · have hx' : ∀ l : ℤ, x + l ∈ t := hx
    have h2 : ∀ l' : ℤ, x + l + l' ∈ t := by
      intro l'
      have h3 := hx' (l + l')
      rwa [Int.cast_add, ← add_assoc] at h3
    exact h2
  · obtain ⟨a, b, c⟩ := hgood x (h0 x hx)
    obtain ⟨y, hy, hr⟩ := τ.exists_partner a (b g)
    obtain ⟨l, rfl⟩ := (c y).1 hy
    exact ⟨l, hr⟩
  · obtain ⟨-, -, c⟩ := hgood x (h0 x hx)
    have h4 : (l : ℤ_[2]) = l' :=
      add_left_cancel (τ.rel_unique ((c (x + l)).2 ⟨l, rfl⟩) ((c (x + l')).2 ⟨l', rfl⟩) h2 h3)
    exact Int.cast_injective h4
  · obtain ⟨a, -, c⟩ := hgood x (h0 x hx)
    have hx' : ∀ l : ℤ, x + l ∈ t := hx
    exact τ.exists_rel ((c (x + l)).2 ⟨l, rfl⟩) a (hgood (x + l) (hx' l)).1

end FolnerTower

end NoQuantitativeDye

import GroupApproximation.Hierarchies.Blocks
import GroupApproximation.Hierarchies.Statement

/-!
# The coin measure

* `measurePreserving_add`: the translations of `{0,1}^ℕ` preserve the coin measure.
* `measureReal_le_of_translates`: a set that meets each orbit of the words of length `i` at a given
  place at most once has measure at most `2 ^ (-i)`.
* `measurePreserving_of_agree`: a measurable bijection that changes only finitely many letters of
  each sequence preserves the coin measure.
* `exists_forall_measureReal_ne_le`: a translation by a sequence that starts with many zeros changes
  a given colouring only on a small set.
* `isDyadicHierarchy_standard`: the standard hierarchy is dyadic.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace NoRateForHierarchies

/-! ## Sequences and words -/

theorem standard_iff {n : ℕ} {x y : Cantor} : standard n x y ↔ ∀ m, n ≤ m → x m = y m := Iff.rfl

theorem letter_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

theorem add_self_eq (w : Cantor) : w + w = 0 := funext fun m ↦ letter_add_self (w m)

theorem bump_injective (s i : ℕ) : Function.Injective fun c : Fin i → ZMod 2 ↦ bump s c :=
  fun c c' h ↦ funext fun q ↦
    (bump_add c q).symm.trans ((congrFun h (s + (q : ℕ))).trans (bump_add c' q))

theorem bump_add_bump (s : ℕ) {i : ℕ} (c c' : Fin i → ZMod 2) :
    bump s c + bump s c' = bump s (c + c') := by
  funext m
  rw [Pi.add_apply]
  by_cases h : s ≤ m ∧ m < s + i
  · unfold bump
    rw [dif_pos h, dif_pos h, dif_pos h, Pi.add_apply]
  · unfold bump
    rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

/-! ## Measurable sets -/

section Measurable

variable {X : Type} [MeasurableSpace X]

theorem measurableSet_eq_letter {p q : X → ZMod 2} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | p x = q x} :=
  (hp.prodMk hq) (MeasurableSet.of_discrete (s := {z : ZMod 2 × ZMod 2 | z.1 = z.2}))

theorem measurableSet_agree {p q : X → Cantor} (hp : Measurable p) (hq : Measurable q) (n : ℕ) :
    MeasurableSet {x | ∀ m, n ≤ m → p x m = q x m} := by
  rw [setOf_forall]
  refine .iInter fun m ↦ ?_
  rw [setOf_forall]
  exact .iInter fun _ ↦ measurableSet_eq_letter ((measurable_pi_apply m).comp hp)
    ((measurable_pi_apply m).comp hq)

theorem measurableSet_eq_seq {p q : X → Cantor} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | p x = q x} := by
  have h : {x | p x = q x} = {x | ∀ m, 0 ≤ m → p x m = q x m} := by
    ext x
    exact ⟨fun h m _ ↦ congrFun h m, fun h ↦ funext fun m ↦ h m (Nat.zero_le m)⟩
  rw [h]
  exact measurableSet_agree hp hq 0

end Measurable

theorem measurable_code (s i : ℕ) : Measurable fun y : Cantor ↦ code y s i := by
  induction i with
  | zero =>
    have h : (fun y : Cantor ↦ code y s 0) = fun _ ↦ 0 := rfl
    rw [h]
    exact measurable_const
  | succ i ih =>
    have h : Measurable fun y : Cantor ↦ (if y (s + i) = 0 then 0 else 2 ^ i : ℕ) :=
      (measurable_of_countable fun x : ZMod 2 ↦ (if x = 0 then 0 else 2 ^ i : ℕ)).comp
        (measurable_pi_apply (s + i))
    exact ih.add h

theorem measurable_ty (a : ℕ → ℕ) (i : ℕ) : Measurable fun y : Cantor ↦ ty a i y :=
  measurable_code _ _

theorem measurable_ptr (a : ℕ → ℕ) (i : ℕ) : Measurable fun y : Cantor ↦ ptr a i y :=
  measurable_const.add (measurable_ty a (i + 1))

/-! ## The coin measure and its translations -/

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

theorem uniformOn_preimage_add (c : ZMod 2) (s : Set (ZMod 2)) :
    ProbabilityTheory.uniformOn (univ : Set (ZMod 2)) ((fun x : ZMod 2 ↦ x + c) ⁻¹' s) =
      ProbabilityTheory.uniformOn (univ : Set (ZMod 2)) s := by
  have h1 : MeasurableSet s := .of_discrete
  have h2 : MeasurableSet ((fun x : ZMod 2 ↦ x + c) ⁻¹' s) := .of_discrete
  rw [ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply h2, Measure.count_apply h1,
    encard_preimage_of_bijective (AddGroup.addRight_bijective c)]

theorem measurePreserving_add (w : Cantor) :
    MeasurePreserving (fun y : Cantor ↦ y + w) coin coin := by
  have hm : Measurable fun y : Cantor ↦ y + w := measurable_pi_lambda _ fun m ↦
    (measurable_of_countable fun x : ZMod 2 ↦ x + w m).comp (measurable_pi_apply m)
  refine ⟨hm, ?_⟩
  unfold coin
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have h1 : MeasurableSet (Set.pi (s : Set ℕ) t) := .pi s.countable_toSet fun i _ ↦ ht i
  have h2 := Measure.infinitePi_pi
    (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (univ : Set (ZMod 2))) (s := s)
    (t := fun m ↦ (fun x : ZMod 2 ↦ x + w m) ⁻¹' t m) fun _ _ ↦ .of_discrete
  exact (Measure.map_apply hm h1).trans
    (h2.trans (Finset.prod_congr rfl fun m _ ↦ uniformOn_preimage_add (w m) (t m)))

theorem measureReal_preimage {f : Cantor → Cantor} (hf : MeasurePreserving f coin coin)
    {s : Set Cantor} (hs : MeasurableSet s) : coin.real (f ⁻¹' s) = coin.real s := by
  rw [measureReal_def, measureReal_def, hf.measure_preimage hs.nullMeasurableSet]

theorem card_words (i : ℕ) : Fintype.card (Fin i → ZMod 2) = 2 ^ i := by
  rw [Fintype.card_pi_const, ZMod.card]

theorem measureReal_le_of_translates (s : ℕ) {i : ℕ} {B : Set Cantor} (hB : MeasurableSet B)
    (h : ∀ (x : Cantor) (c c' : Fin i → ZMod 2), x + bump s c ∈ B → x + bump s c' ∈ B → c = c') :
    coin.real B ≤ (1 / 2) ^ i := by
  let D : (Fin i → ZMod 2) → Set Cantor := fun c ↦ (fun x : Cantor ↦ x + bump s c) ⁻¹' B
  have h1 : Pairwise (Function.onFun Disjoint D) := fun c c' hc ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hc (h x c c' hx hx')
  have h2 : coin.real (⋃ c, D c) = ∑ c, coin.real (D c) :=
    measureReal_iUnion_fintype h1 fun c ↦ (measurePreserving_add (bump s c)).measurable hB
  have h3 : ∑ c, coin.real (D c) = 2 ^ i * coin.real B := by
    have h6 : ∀ c ∈ (Finset.univ : Finset (Fin i → ZMod 2)), coin.real (D c) = coin.real B :=
      fun c _ ↦ measureReal_preimage (measurePreserving_add (bump s c)) hB
    rw [Finset.sum_congr rfl h6, Finset.sum_const, Finset.card_univ, card_words, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have h4 : 2 ^ i * coin.real B ≤ 1 := by
    rw [← h3, ← h2]
    exact measureReal_le_one
  have h5 : ((1 : ℝ) / 2) ^ i * 2 ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  calc coin.real B = (1 / 2) ^ i * (2 ^ i * coin.real B) := by rw [← mul_assoc, h5, one_mul]
    _ ≤ (1 / 2) ^ i * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (1 / 2) ^ i := mul_one _

/-- Every type of level `i` has probability at most `2 ^ (-i)`. -/
theorem measureReal_ty_eq_le (a : ℕ → ℕ) (i l : ℕ) :
    coin.real {y : Cantor | ty a i y = l} ≤ (1 / 2) ^ i := by
  refine measureReal_le_of_translates (start a i) (measurable_ty a i (measurableSet_singleton l))
    fun x c c' h h' ↦ ?_
  have h1 : ty a i (x + bump (start a i) c) = l := h
  have h2 : ty a i (x + bump (start a i) c') = l := h'
  exact eq_of_ty_add_bump (h1.trans h2.symm)

/-- The sequences that start with `n` zeros have positive probability. -/
theorem measureReal_zeros_pos (n : ℕ) : 0 < coin.real {w : Cantor | ∀ m, m < n → w m = 0} := by
  let W : Set Cantor := {w | ∀ m, m < n → w m = 0}
  have hW : MeasurableSet W := by
    have h : W = ⋂ m, ⋂ _ : m < n, {w : Cantor | w m = 0} := by
      ext w
      simp only [mem_iInter]
      rfl
    rw [h]
    exact .iInter fun m ↦ .iInter fun _ ↦ measurable_pi_apply m (measurableSet_singleton 0)
  let D : (Fin n → ZMod 2) → Set Cantor := fun c ↦ (fun x : Cantor ↦ x + bump 0 c) ⁻¹' W
  have h1 : (univ : Set Cantor) ⊆ ⋃ c, D c := by
    intro y _
    refine mem_iUnion.2 ⟨fun q ↦ y q, fun m hm ↦ ?_⟩
    have h2 := bump_add (s := 0) (fun q : Fin n ↦ y q) ⟨m, hm⟩
    rw [Nat.zero_add] at h2
    have h3 : bump 0 (fun q : Fin n ↦ y q) m = y m := h2
    change y m + bump 0 (fun q : Fin n ↦ y q) m = 0
    rw [h3, letter_add_self]
  have h2 : coin.real univ ≤ ∑ c, coin.real (D c) :=
    (measureReal_mono h1).trans (measureReal_iUnion_fintype_le D)
  have h6 : ∀ c ∈ (Finset.univ : Finset (Fin n → ZMod 2)), coin.real (D c) = coin.real W :=
    fun c _ ↦ measureReal_preimage (measurePreserving_add (bump 0 c)) hW
  rw [probReal_univ, Finset.sum_congr rfl h6, Finset.sum_const, nsmul_eq_mul] at h2
  by_contra hcon
  have h3 : coin.real W = 0 := le_antisymm (not_lt.1 hcon) measureReal_nonneg
  rw [h3, mul_zero] at h2
  exact absurd h2 (not_le.2 one_pos)

/-! ## Bijections that change finitely many letters -/

theorem countable_finite_sequences : {v : Cantor | ∃ k, ∀ m, k ≤ m → v m = 0}.Countable := by
  refine (countable_range fun p : (Σ k : ℕ, Fin k → ZMod 2) ↦ (bump 0 p.2 : Cantor)).mono ?_
  rintro v ⟨k, hk⟩
  obtain ⟨c, hc⟩ := exists_bump (x := 0) (y := v) fun m hm ↦ (hk m hm).symm
  refine ⟨⟨k, c⟩, ?_⟩
  change bump 0 c = v
  rw [hc, zero_add]

theorem measurePreserving_of_agree (g : Cantor ≃ᵐ Cantor)
    (hg : ∀ x, ∃ k, ∀ m, k ≤ m → x m = g x m) : MeasurePreserving g coin coin := by
  let Γ : Set Cantor := {v | ∃ k, ∀ m, k ≤ m → v m = 0}
  haveI : Countable Γ := countable_finite_sequences.to_subtype
  refine ⟨g.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply g.measurable hs]
  let D : Γ → Set Cantor := fun v ↦ {x | g x = x + v} ∩ g ⁻¹' s
  let E : Γ → Set Cantor := fun v ↦ {y | y = g.symm y + v} ∩ s
  have hD : ∀ v, MeasurableSet (D v) := fun v ↦
    (measurableSet_eq_seq g.measurable (measurePreserving_add v).measurable).inter
      (g.measurable hs)
  have hE : ∀ v, MeasurableSet (E v) := fun v ↦
    (measurableSet_eq_seq measurable_id
      ((measurePreserving_add v).measurable.comp g.symm.measurable)).inter hs
  have hDE : ∀ v : Γ, D v = (fun x : Cantor ↦ x + v) ⁻¹' E v := by
    intro v
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : g x = x + v := h1
      have h2' : g x ∈ s := h2
      have h3 : x + v = g.symm (x + v) + v := by rw [← h1', g.symm_apply_apply, h1']
      rw [h1'] at h2'
      exact ⟨h3, h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : x + (v : Cantor) = g.symm (x + v) + v := h1
      have h2' : x + (v : Cantor) ∈ s := h2
      have h3 : g x = x + v := by
        have h4 := congrArg g (add_right_cancel h1')
        rwa [g.apply_symm_apply] at h4
      refine ⟨h3, ?_⟩
      change g x ∈ s
      rwa [h3]
  have hDd : Pairwise (Function.onFun Disjoint D) := fun v v' hv ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hv (Subtype.ext (add_left_cancel
      ((show g x = x + (v : Cantor) from hx.1).symm.trans
        (show g x = x + (v' : Cantor) from hx'.1))))
  have hEd : Pairwise (Function.onFun Disjoint E) := fun v v' hv ↦
    Set.disjoint_left.2 fun y hy hy' ↦ hv (Subtype.ext (add_left_cancel
      ((show y = g.symm y + (v : Cantor) from hy.1).symm.trans
        (show y = g.symm y + (v' : Cantor) from hy'.1))))
  have hDU : g ⁻¹' s = ⋃ v, D v := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := hg x
      refine ⟨⟨g x - x, k, fun m hm ↦ ?_⟩, ?_, h⟩
      · rw [Pi.sub_apply, hk m hm, sub_self]
      · change g x = x + (g x - x)
        rw [add_sub_cancel]
    · rintro ⟨_, _, h⟩
      exact h
  have hEU : ⋃ v, E v = s := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, _, h⟩
      exact h
    · intro h
      obtain ⟨k, hk⟩ := hg (g.symm y)
      rw [g.apply_symm_apply] at hk
      refine ⟨⟨y - g.symm y, k, fun m hm ↦ ?_⟩, ?_, h⟩
      · rw [Pi.sub_apply, hk m hm, sub_self]
      · change y = g.symm y + (y - g.symm y)
        rw [add_sub_cancel]
  calc coin (g ⁻¹' s) = ∑' v, coin (D v) := by rw [hDU, measure_iUnion hDd hD]
    _ = ∑' v, coin (E v) := tsum_congr fun v ↦ by
        rw [hDE v, (measurePreserving_add (v : Cantor)).measure_preimage (hE v).nullMeasurableSet]
    _ = coin s := by rw [← measure_iUnion hEd hE, hEU]

/-! ## Translations by small sequences -/

theorem exists_zeros_of_mem_nhds {U : Set Cantor} (hU : U ∈ 𝓝 (0 : Cantor)) :
    ∃ n, ∀ w : Cantor, (∀ m, m < n → w m = 0) → w ∈ U := by
  rw [nhds_pi] at hU
  obtain ⟨I, t, ht, hIt⟩ := Filter.mem_pi'.1 hU
  refine ⟨I.sup id + 1, fun w hw ↦ hIt fun m hm ↦ ?_⟩
  have h1 : m ≤ I.sup id := Finset.le_sup (f := id) (Finset.mem_coe.1 hm)
  rw [hw m (Nat.lt_succ_of_le h1)]
  exact mem_of_mem_nhds (ht m)

/-- Translations by sequences that start with many zeros change a colouring only on a small set. -/
theorem exists_forall_measureReal_ne_le {L : Cantor → ℕ} (hL : Measurable L) {N : ℕ}
    (hN : ∀ x, L x < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ w : Cantor, (∀ m, m < n → w m = 0) → coin.real {x | L x ≠ L (x + w)} ≤ ε := by
  let f : C(Cantor × Cantor, Cantor) := ⟨fun p ↦ p.2 + p.1, continuous_snd.add continuous_fst⟩
  have hf : ∀ w : Cantor, ⇑(f.curry w) = fun x ↦ x + w := fun _ ↦ rfl
  have h1 : ∀ l, Tendsto (fun w : Cantor ↦ coin (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆
      ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l})))) (𝓝 0) (𝓝 0) := by
    intro l
    have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := coin) (ν := coin)
      (l := 𝓝 (0 : Cantor)) (f := ⇑f.curry) (g := f.curry 0) (s := L ⁻¹' {l})
      (f.curry.continuous.tendsto 0)
      (Eventually.of_forall fun w ↦ by rw [hf]; exact measurePreserving_add w)
      (by rw [hf]; exact measurePreserving_add 0)
      (hL (measurableSet_singleton l)).nullMeasurableSet (measure_ne_top _ _)
    simpa only [hf] using h
  have h2 : Tendsto (fun w : Cantor ↦ ∑ l ∈ Finset.range N,
      coin (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆ ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l}))))
      (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range N) fun l _ ↦ h1 l
  obtain ⟨n, hn⟩ := exists_zeros_of_mem_nhds
    (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  refine ⟨n, fun w hw ↦ ?_⟩
  have h4 : ∑ l ∈ Finset.range N, coin (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆
      ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l}))) < ENNReal.ofReal ε := hn w hw
  have h5 : coin {x | L x ≠ L (x + w)} ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ h4.le
    refine le_trans (measure_mono fun x (hx : L x ≠ L (x + w)) ↦ ?_)
      (measure_biUnion_finset_le (Finset.range N) _)
    refine mem_iUnion₂.2 ⟨L x, Finset.mem_range.2 (hN x),
      Set.mem_symmDiff.2 (Or.inr ⟨?_, fun h ↦ hx (Eq.symm h)⟩)⟩
    change L (x + 0) = L x
    rw [add_zero]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h5

/-! ## The standard hierarchy -/

theorem ncard_standard (n : ℕ) (x : Cantor) : {y | standard n x y}.ncard = 2 ^ n := by
  have h1 : {y | standard n x y} = range fun c : Fin n → ZMod 2 ↦ x + bump 0 c := by
    ext y
    constructor
    · intro h
      obtain ⟨c, hc⟩ := exists_bump (standard_iff.1 h)
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      refine standard_iff.2 fun m hm ↦ ?_
      change x m = x m + bump 0 c m
      rw [bump_of_le c (by omega), add_zero]
  have h2 : Function.Injective fun c : Fin n → ZMod 2 ↦ x + bump 0 c := fun _ _ h ↦
    bump_injective 0 n (add_left_cancel h)
  rw [h1, ncard_range_of_injective h2, Nat.card_eq_fintype_card, card_words]

theorem isDyadicHierarchy_standard : IsDyadicHierarchy coin standard where
  eq_of_zero _ _ h := funext fun m ↦ standard_iff.1 h m (Nat.zero_le m)
  mono := by
    intro n n' hn x y h
    exact standard_iff.2 fun m hm ↦ standard_iff.1 h m (hn.trans hm)
  card_class := ncard_standard
  measurableSet n := measurableSet_agree measurable_fst measurable_snd n
  measurePreserving n g hg := measurePreserving_of_agree g fun x ↦ ⟨n, standard_iff.1 (hg x)⟩

end NoRateForHierarchies

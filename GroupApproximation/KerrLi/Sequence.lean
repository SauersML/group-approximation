import GroupApproximation.KerrLi.Loeb
import GroupApproximation.KerrLi.UniformErgodicity
import GroupApproximation.KerrLi.Interfaces

/-!
# From an ergodic centralizer to a uniformly ergodic sequence of finite models

Let an infinite countable group `G` be embedded in the metric ultraproduct of finite symmetric
groups along a free ultrafilter, with an ergodic centralizer. Then there is a sofic
approximation of `G` by a sequence of finite permutation models, with errors that tend to zero
in the usual sense, in which every set of middle proportion is moved by a definite proportion by
a permutation that almost commutes with a given finite set of generators.

The embedding is only assumed to be injective. Ergodicity gives the rest: the fixed points of
the image of `g ≠ 1` form an invariant internal set, so they have measure zero.
-/

open Filter MeasureTheory Set GroupApproximation
open scoped Topology ENNReal

namespace KerrLi

/-! ## More on proportions -/

theorem proportion_not {n : ℕ} (hn : 0 < n) (p : Fin n → Prop) :
    proportion (fun k ↦ ¬ p k) = 1 - proportion p := by
  have h := proportion_or (p := p) (q := fun k ↦ ¬ p k) fun k hk hk' ↦ hk' hk
  have h1 : (fun k ↦ p k ∨ ¬ p k) = fun _ : Fin n ↦ True := by
    funext k
    exact eq_true (em (p k))
  rw [h1, proportion_true hn] at h
  linarith

theorem one_div_le_proportion {n : ℕ} {p : Fin n → Prop} (k : Fin n) (hk : p k) :
    1 / (n : ℝ) ≤ proportion p := by
  classical
  rw [proportion_eq_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_pos.2 ⟨k, by simpa using hk⟩

theorem proportion_coe {n : ℕ} (Y : Finset (Fin n)) :
    proportion (fun k ↦ k ∈ (Y : Set (Fin n))) = (Y.card : ℝ) / n := by
  classical
  have h : (Finset.univ.filter fun k ↦ k ∈ (Y : Set (Fin n))) = Y := by
    ext k
    simp
  rw [proportion_eq_card, h]

theorem proportion_moved {n : ℕ} (Y : Finset (Fin n)) (v : Equiv.Perm (Fin n)) :
    proportion (fun k ↦ k ∈ (Y : Set (Fin n)) ∧ v k ∉ (Y : Set (Fin n))) =
      ((Y.filter fun k ↦ v k ∉ Y).card : ℝ) / n := by
  classical
  have h : (Finset.univ.filter fun k ↦ k ∈ (Y : Set (Fin n)) ∧ v k ∉ (Y : Set (Fin n))) =
      Y.filter fun k ↦ v k ∉ Y := by
    ext k
    simp
  rw [proportion_eq_card, h]

/-- The set `{1, …, n}` as a finite model. -/
def finModel (n : ℕ) : FiniteModel := ⟨Fin n, inferInstance, inferInstance⟩

theorem hammingDistance_finModel (n : ℕ) (p q : Equiv.Perm (Fin n)) :
    hammingDistance (finModel n) p q = proportion fun k ↦ p k ≠ q k := by
  rw [proportion_eq_card]
  change ((Finset.univ.filter fun y : Fin n ↦ p y ≠ q y).card : ℝ) /
    (Fintype.card (Fin n) : ℝ) = _
  rw [Fintype.card_fin]

/-! ## Elements of the ultraproduct -/

section Ultra

variable {𝔉 : Ultrafilter ℕ} {d : ℕ → ℕ+}

theorem tendsto_of_mk_eq {τ τ' : ∀ i, Equiv.Perm (Fin (d i))}
    (h : (QuotientGroup.mk τ : UniversalSofic 𝔉 d) = QuotientGroup.mk τ') :
    Tendsto (fun i ↦ proportion fun k ↦ τ i k ≠ τ' i k) 𝔉 (𝓝 0) := by
  have h' : Tendsto (fun i ↦ proportion fun k ↦ (τ⁻¹ * τ') i k ≠ k) 𝔉 (𝓝 0) :=
    QuotientGroup.eq.1 h
  refine h'.congr fun i ↦ ?_
  congr 1
  funext k
  exact propext (not_congr ((Equiv.Perm.inv_eq_iff_eq (f := τ i)).trans eq_comm))

theorem internal_mono {Y Z : ∀ i, Set (Fin (d i))} (h : ∀ i, Y i ⊆ Z i) :
    internal 𝔉 d Y ⊆ internal 𝔉 d Z := by
  intro y hy
  obtain ⟨x, rfl⟩ := exists_mk y
  rw [mk_mem_internal] at hy ⊢
  exact hy.mono fun i hi ↦ h i hi

theorem real_internal {μ : Measure (Space 𝔉 d)} (hμ : IsLoebMeasure 𝔉 d μ)
    (Y : ∀ i, Set (Fin (d i))) : μ.real (internal 𝔉 d Y) = limit 𝔉 Y :=
  tendsto_nhds_unique (hμ.2 Y) (tendsto_limit Y)

theorem null_of_tendsto {μ : Measure (Space 𝔉 d)} (hμ : IsLoebMeasure 𝔉 d μ)
    {Y : ∀ i, Set (Fin (d i))}
    (h : Tendsto (fun i ↦ proportion fun k ↦ k ∈ Y i) 𝔉 (𝓝 0)) :
    μ (internal 𝔉 d Y) = 0 := by
  have := hμ.1
  exact ((ENNReal.toReal_eq_zero_iff _).1 (tendsto_nhds_unique (hμ.2 Y) h)).resolve_right
    (measure_ne_top μ _)

/-- Ergodicity on internal sets, in uniform form. -/
theorem exists_moved_internal {H : Set (UniversalSofic 𝔉 d)} (herg : ErgodicCentralizer 𝔉 d H)
    (Y : ∀ i, Set (Fin (d i))) {c : ℝ} (hc : c < limit 𝔉 Y * (1 - limit 𝔉 Y)) :
    ∃ τ : ∀ i, Equiv.Perm (Fin (d i)),
      (QuotientGroup.mk τ : UniversalSofic 𝔉 d) ∈ Subgroup.centralizer H ∧
        c < limit 𝔉 fun i ↦ Y i \ τ i ⁻¹' Y i := by
  obtain ⟨μ, hμ, hZ⟩ := herg
  have := hμ.1
  let C : Subgroup (∀ i, Equiv.Perm (Fin (d i))) :=
    (Subgroup.centralizer H).comap (QuotientGroup.mk' (nullSubgroup 𝔉 d))
  letI : MulAction C (Space 𝔉 d) :=
    { smul := fun τ y ↦ act 𝔉 d τ.1 y
      one_smul := fun y ↦ by
        obtain ⟨x, rfl⟩ := exists_mk y
        rfl
      mul_smul := fun τ τ' y ↦ by
        obtain ⟨x, rfl⟩ := exists_mk y
        rfl }
  obtain ⟨τ, hτ⟩ := exists_moved_of_ergodic (Γ := C) μ
    (fun g ↦ measurePreserving_act hμ g.1)
    (fun Z hZm hinv ↦ hZ Z hZm fun τ hτ ↦ hinv ⟨τ, hτ⟩)
    (measurableSet_internal Y) (c := c) (by rw [real_internal hμ]; exact hc)
  refine ⟨τ.1, τ.2, ?_⟩
  have h : (fun x : Space 𝔉 d ↦ τ • x) ⁻¹' internal 𝔉 d Y =
      internal 𝔉 d fun i ↦ τ.1 i ⁻¹' Y i := act_preimage_internal τ.1 Y
  rw [h, ← internal_sdiff, real_internal hμ] at hτ
  exact hτ

/-! ## The models along the ultrafilter -/

variable {G : Type} [Group G] {π : G →* UniversalSofic 𝔉 d} {σ : G → ∀ i, Equiv.Perm (Fin (d i))}

theorem mk_comm {H : Set (UniversalSofic 𝔉 d)} {τ ω : ∀ i, Equiv.Perm (Fin (d i))}
    (hτ : (QuotientGroup.mk τ : UniversalSofic 𝔉 d) ∈ Subgroup.centralizer H)
    (hω : (QuotientGroup.mk ω : UniversalSofic 𝔉 d) ∈ H) :
    (QuotientGroup.mk (τ * ω) : UniversalSofic 𝔉 d) = QuotientGroup.mk (ω * τ) := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  exact (Subgroup.mem_centralizer_iff.1 hτ _ hω).symm

/-- If the centralizer of an embedded group is ergodic, then every element except `1` moves
almost all points. -/
theorem tendsto_fixed (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (range π)) (hσ : ∀ g, QuotientGroup.mk (σ g) = π g)
    {g : G} (hg : g ≠ 1) :
    Tendsto (fun i ↦ proportion fun k ↦ σ g i k = k) 𝔉 (𝓝 0) := by
  obtain ⟨μ, hμ, hZ⟩ := herg
  let Y : ∀ i, Set (Fin (d i)) := fun i ↦ {k | σ g i k = k}
  have h := hZ (internal 𝔉 d Y) (measurableSet_internal Y) fun τ hτ ↦ by
    have hcomm := mk_comm hτ (ω := σ g) ⟨g, (hσ g).symm⟩
    rw [act_preimage_internal, Set.symmDiff_def, ← internal_sdiff, ← internal_sdiff,
      ← internal_union]
    refine measure_mono_null
      (t := internal 𝔉 d fun i ↦ {k | (τ * σ g) i k ≠ (σ g * τ) i k})
      (internal_mono fun i k hk hne ↦ ?_) (null_of_tendsto hμ (tendsto_of_mk_eq hcomm))
    have hne' : τ i (σ g i k) = σ g i (τ i k) := hne
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : σ g i (τ i k) = τ i k := h1
      exact h2 ((τ i).injective (hne'.trans h1'))
    · have h1' : σ g i k = k := h1
      rw [h1'] at hne'
      exact h2 hne'.symm
  have hlim : Tendsto (fun i ↦ proportion fun k ↦ σ g i k = k) 𝔉
      (𝓝 (μ (internal 𝔉 d Y)).toReal) := hμ.2 Y
  rcases h with h | h
  · rwa [h, ENNReal.toReal_zero] at hlim
  · rw [h, ENNReal.toReal_one] at hlim
    exfalso
    refine hg (hπ ?_)
    rw [map_one, ← hσ g]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    change Tendsto (fun i ↦ proportion fun k ↦ σ g i k ≠ k) 𝔉 (𝓝 0)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    rw [sub_self] at h1
    exact h1.congr fun i ↦ (proportion_not (d i).pos _).symm

theorem tendsto_mul (hσ : ∀ g, QuotientGroup.mk (σ g) = π g) (g h : G) :
    Tendsto (fun i ↦ proportion fun k ↦ σ (g * h) i k ≠ (σ g i * σ h i) k) 𝔉 (𝓝 0) :=
  tendsto_of_mk_eq (τ := σ (g * h)) (τ' := σ g * σ h)
    (by rw [QuotientGroup.mk_mul, hσ, hσ, hσ, map_mul])

theorem tendsto_pair (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (range π)) (hσ : ∀ g, QuotientGroup.mk (σ g) = π g)
    {g h : G} (hgh : g ≠ h) :
    Tendsto (fun i ↦ proportion fun k ↦ σ g i k = σ h i k) 𝔉 (𝓝 0) := by
  have hne : h⁻¹ * g ≠ 1 := fun hcon ↦ hgh (inv_mul_eq_one.1 hcon).symm
  have h1 := tendsto_fixed hπ herg hσ hne
  have h2 := tendsto_mul hσ h (h⁻¹ * g)
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine squeeze_zero (fun _ ↦ proportion_nonneg _)
    (fun i ↦ proportion_le_add fun k hk ↦ ?_) h3
  rw [mul_inv_cancel_left]
  by_cases h4 : σ g i k = (σ h i * σ (h⁻¹ * g) i) k
  · right
    exact (σ h i).injective (h4.symm.trans hk)
  · left
    exact h4

/-- The degrees tend to infinity along the ultrafilter. -/
theorem eventually_le_degree [Infinite G] (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (range π)) (hσ : ∀ g, QuotientGroup.mk (σ g) = π g)
    (n : ℕ) : ∀ᶠ i in (𝔉 : Filter ℕ), n ≤ (d i : ℕ) := by
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq G (n + 1)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h : ∀ᶠ i in (𝔉 : Filter ℕ), ∀ g ∈ T, ∀ h ∈ T, g ≠ h →
      (proportion fun k ↦ σ g i k = σ h i k) < 1 / ((n : ℝ) + 1) := by
    refine (eventually_all_finset T).2 fun g _ ↦ (eventually_all_finset T).2 fun h _ ↦ ?_
    by_cases hgh : g = h
    · exact Eventually.of_forall fun i hne ↦ (hne hgh).elim
    · exact ((tendsto_pair hπ herg hσ hgh).eventually_lt_const hpos).mono fun i hi _ ↦ hi
  refine h.mono fun i hi ↦ ?_
  by_contra hlt
  rw [not_le] at hlt
  have hcard : T.card ≤ (Finset.univ : Finset (Fin (d i))).card := by
    refine Finset.card_le_card_of_injOn (fun g ↦ σ g i ⟨0, (d i).pos⟩)
      (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro g hg h hh hgh
    by_contra hne
    have h1 := hi g hg h hh hne
    have h2 : 1 / ((d i : ℕ) : ℝ) ≤ proportion fun k ↦ σ g i k = σ h i k :=
      one_div_le_proportion ⟨0, (d i).pos⟩ hgh
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((d i : ℕ) : ℝ) := by
      refine one_div_le_one_div_of_le (by exact_mod_cast (d i).pos) ?_
      have h4 : (d i : ℕ) ≤ n + 1 := by omega
      exact_mod_cast h4
    linarith
  rw [hT, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every set of proportion in `[δ, 1 - δ]` is moved by at least `c` by a permutation that
commutes with the permutations of `F` up to `ε`. -/
def Moved (σ : G → ∀ i, Equiv.Perm (Fin (d i))) (F : Finset G) (δ c ε : ℝ) (i : ℕ) : Prop :=
  ∀ Y : Set (Fin (d i)), δ ≤ (proportion fun k ↦ k ∈ Y) → (proportion fun k ↦ k ∈ Y) ≤ 1 - δ →
    ∃ v : Equiv.Perm (Fin (d i)),
      (∀ s ∈ F, (proportion fun k ↦ (v * σ s i) k ≠ (σ s i * v) k) ≤ ε) ∧
        c ≤ proportion fun k ↦ k ∈ Y ∧ v k ∉ Y

theorem eventually_moved (herg : ErgodicCentralizer 𝔉 d (range π))
    (hσ : ∀ g, QuotientGroup.mk (σ g) = π g) (F : Finset G) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∀ᶠ i in (𝔉 : Filter ℕ), Moved σ F δ (δ * (1 - δ) / 2) ε i := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hex : ∀ i, ∃ Y : Set (Fin (d i)), ¬ Moved σ F δ (δ * (1 - δ) / 2) ε i →
      δ ≤ (proportion fun k ↦ k ∈ Y) ∧ (proportion fun k ↦ k ∈ Y) ≤ 1 - δ ∧
        ∀ v : Equiv.Perm (Fin (d i)),
          (∀ s ∈ F, (proportion fun k ↦ (v * σ s i) k ≠ (σ s i * v) k) ≤ ε) →
            ¬ δ * (1 - δ) / 2 ≤ proportion fun k ↦ k ∈ Y ∧ v k ∉ Y := by
    intro i
    by_cases hi : Moved σ F δ (δ * (1 - δ) / 2) ε i
    · exact ⟨∅, fun h ↦ (h hi).elim⟩
    · by_contra hno
      rw [not_exists] at hno
      refine hi fun Y h1 h2 ↦ ?_
      by_contra hv
      exact hno Y fun _ ↦ ⟨h1, h2, fun v hv' hc ↦ hv ⟨v, hv', hc⟩⟩
  choose Y hY using hex
  have h1 : δ ≤ limit 𝔉 Y :=
    ge_of_tendsto (tendsto_limit Y) (hcon.mono fun i hi ↦ (hY i hi).1)
  have h2 : limit 𝔉 Y ≤ 1 - δ :=
    le_of_tendsto (tendsto_limit Y) (hcon.mono fun i hi ↦ (hY i hi).2.1)
  have hc : δ * (1 - δ) / 2 < limit 𝔉 Y * (1 - limit 𝔉 Y) := by
    have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have h4 : 0 < δ * (1 - δ) := mul_pos hδ (by linarith)
    nlinarith
  obtain ⟨τ, hτ, hlt⟩ := exists_moved_internal herg Y hc
  have h3 : ∀ᶠ i in (𝔉 : Filter ℕ),
      δ * (1 - δ) / 2 < proportion fun k ↦ k ∈ Y i \ τ i ⁻¹' Y i :=
    (tendsto_limit _).eventually_const_lt hlt
  have h4 : ∀ᶠ i in (𝔉 : Filter ℕ), ∀ s ∈ F,
      (proportion fun k ↦ (τ i * σ s i) k ≠ (σ s i * τ i) k) ≤ ε := by
    refine (eventually_all_finset F).2 fun s _ ↦ ?_
    have h5 := tendsto_of_mk_eq (mk_comm hτ (ω := σ s) ⟨s, (hσ s).symm⟩)
    exact (h5.eventually_lt_const hε).mono fun i hi ↦ hi.le
  obtain ⟨i, hi, h3i, h4i⟩ := (hcon.and (h3.and h4)).exists
  exact (hY i hi).2.2 (τ i) h4i h3i.le

/-! ## The sequence -/

/-- What the `n`-th model of the sequence has to satisfy. -/
structure GoodIndex (σ : G → ∀ i, Equiv.Perm (Fin (d i))) (S : Finset G) (enum : ℕ → G)
    (n i : ℕ) : Prop where
  degree : n ≤ (d i : ℕ)
  mul : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
    (proportion fun k ↦ σ (enum a * enum b) i k ≠ (σ (enum a) i * σ (enum b) i) k) <
      1 / ((n : ℝ) + 1)
  fixed : ∀ a ∈ Finset.range n, enum a ≠ 1 →
    (proportion fun k ↦ σ (enum a) i k = k) < 1 / ((n : ℝ) + 1)
  moved : ∀ m ∈ Finset.range n, Moved σ S (1 / ((m : ℝ) + 2))
    (1 / ((m : ℝ) + 2) * (1 - 1 / ((m : ℝ) + 2)) / 2) (1 / ((n : ℝ) + 1)) i

theorem exists_goodIndex [Infinite G] (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (range π)) (hσ : ∀ g, QuotientGroup.mk (σ g) = π g)
    (S : Finset G) (enum : ℕ → G) (n : ℕ) : ∃ i, GoodIndex σ S enum n i := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h1 := eventually_le_degree hπ herg hσ n
  have h2 : ∀ᶠ i in (𝔉 : Filter ℕ), ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
      (proportion fun k ↦ σ (enum a * enum b) i k ≠ (σ (enum a) i * σ (enum b) i) k) <
        1 / ((n : ℝ) + 1) :=
    (eventually_all_finset _).2 fun a _ ↦ (eventually_all_finset _).2 fun b _ ↦
      (tendsto_mul hσ (enum a) (enum b)).eventually_lt_const hpos
  have h3 : ∀ᶠ i in (𝔉 : Filter ℕ), ∀ a ∈ Finset.range n, enum a ≠ 1 →
      (proportion fun k ↦ σ (enum a) i k = k) < 1 / ((n : ℝ) + 1) := by
    refine (eventually_all_finset _).2 fun a _ ↦ ?_
    by_cases ha : enum a = 1
    · exact Eventually.of_forall fun i hne ↦ (hne ha).elim
    · exact ((tendsto_fixed hπ herg hσ ha).eventually_lt_const hpos).mono fun i hi _ ↦ hi
  have h4 : ∀ᶠ i in (𝔉 : Filter ℕ), ∀ m ∈ Finset.range n, Moved σ S (1 / ((m : ℝ) + 2))
      (1 / ((m : ℝ) + 2) * (1 - 1 / ((m : ℝ) + 2)) / 2) (1 / ((n : ℝ) + 1)) i :=
    (eventually_all_finset _).2 fun m _ ↦ eventually_moved herg hσ S (by positivity) hpos
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact ⟨i, hi1, hi2, hi3, hi4⟩

theorem exists_one_div_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ hN⟩
  have h : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **From the ultrafilter to a sequence.** -/
theorem exists_sequence_of_ergodic [Countable G] [Infinite G] (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (range π)) (S : Finset G) :
    ∃ (A : SoficApproximation G) (ρ : ℕ → ℝ),
      (∀ n, 0 ≤ ρ n) ∧ Vanishing ρ ∧ UniformlyErgodic A S ρ := by
  choose σ hσ using fun g : G ↦ QuotientGroup.mk_surjective (π g)
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  choose i hi using exists_goodIndex hπ herg hσ S enum
  let A : SoficApproximation G :=
    { model := fun n ↦ finModel (d (i n))
      map := fun n g ↦ σ g (i n)
      card_tendsToInfinity := fun M ↦ ⟨M, fun n hn ↦ by
        have h : Fintype.card (finModel (d (i n))) = (d (i n) : ℕ) := Fintype.card_fin _
        rw [h]
        exact hn.trans (hi n).degree⟩
      asymptoticallyMultiplicative := by
        intro g h ε hε
        obtain ⟨a, rfl⟩ := henum g
        obtain ⟨b, rfl⟩ := henum h
        obtain ⟨N, hN⟩ := exists_one_div_lt hε
        refine ⟨max N (max (a + 1) (b + 1)), fun n hn ↦ ?_⟩
        have ha : a + 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
        have hb : b + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
        rw [hammingDistance_finModel]
        exact ((hi n).mul a (Finset.mem_range.2 ha) b (Finset.mem_range.2 hb)).trans
          (hN n ((le_max_left _ _).trans hn))
      asymptoticallyFaithful := by
        intro g hg ε hε
        obtain ⟨a, rfl⟩ := henum g
        obtain ⟨N, hN⟩ := exists_one_div_lt hε
        refine ⟨max N (a + 1), fun n hn ↦ ?_⟩
        have ha : a + 1 ≤ n := (le_max_right _ _).trans hn
        rw [hammingDistance_finModel]
        have h1 := ((hi n).fixed a (Finset.mem_range.2 ha) hg).trans
          (hN n ((le_max_left _ _).trans hn))
        have h2 := proportion_not (d (i n)).pos fun k ↦ σ (enum a) (i n) k = k
        change 1 - ε < proportion fun k ↦ ¬ σ (enum a) (i n) k = k
        rw [h2]
        linarith }
  refine ⟨A, fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact hN n hn
  · intro δ hδ
    obtain ⟨m, hm⟩ := exists_one_div_lt hδ
    have hm' : 1 / ((m : ℝ) + 2) ≤ δ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hm m le_rfl).le
    have hhalf : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    refine ⟨1 / ((m : ℝ) + 2) * (1 - 1 / ((m : ℝ) + 2)) / 2,
      div_pos (mul_pos hm0 (by linarith)) two_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    intro Y hY1 hY2
    have hcard : (Fintype.card (A.model n) : ℝ) = ((d (i n) : ℕ) : ℝ) := by
      have h : Fintype.card (finModel (d (i n))) = (d (i n) : ℕ) := Fintype.card_fin _
      exact_mod_cast h
    have hpos : (0 : ℝ) < ((d (i n) : ℕ) : ℝ) := by exact_mod_cast (d (i n)).pos
    rw [hcard] at hY1 hY2 ⊢
    let Y' : Finset (Fin (d (i n))) := Y
    have hprop := proportion_coe Y'
    obtain ⟨v, hv1, hv2⟩ := (hi n).moved m (Finset.mem_range.2 hn) (Y' : Set (Fin (d (i n))))
      (by rw [hprop, le_div_iff₀ hpos]; exact (mul_le_mul_of_nonneg_right hm' hpos.le).trans hY1)
      (by
        rw [hprop, div_le_iff₀ hpos]
        exact hY2.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le))
    refine ⟨v, fun s hs ↦ ?_, ?_⟩
    · exact (hammingDistance_finModel (d (i n)) (v * σ s (i n)) (σ s (i n) * v)).trans_le
        (hv1 s hs)
    · rw [proportion_moved, le_div_iff₀ hpos] at hv2
      exact hv2

end Ultra

end KerrLi

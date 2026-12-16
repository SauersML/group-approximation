import GroupApproximation.KerrLi.Main

/-!
# Tests of the definitions

Each definition of `Defs.lean` is tried on a case where it holds and on a case where it fails, so
that a definition that is always true or always false by accident is caught. Nothing here is used
in the proof.

* `IsSoficSequence`, `IsSofic`: the permutations of two points acting on these points; the constant
  map `1` is not such a sequence.
* `IsSoficApproximationSequence`: the trivial group in growing degrees; not in constant degree.
* `nullSubgroup`: transpositions in growing degrees belong to it, a transposition of two points in
  constant degree `2` does not.
* `IsLoebMeasure`: exists (`exists_isLoebMeasure`); the zero measure is none.
* `ErgodicCentralizer`: holds if every permutation is in the centralizer; fails for the group of
  permutations of three points, where a transposition has a fixed point.
-/

open Filter MeasureTheory
open scoped Topology

namespace KerrLi

namespace ModelTests

/-! ## Sofic sequences -/

theorem tendsto_one {d : ℕ → ℕ+} {p : ∀ i, Fin (d i) → Prop} (h : ∀ i k, p i k) :
    Tendsto (fun i ↦ proportion (p i)) atTop (𝓝 1) := by
  have h1 : (fun i ↦ proportion (p i)) = fun _ ↦ 1 := by
    funext i
    have h2 : p i = fun _ ↦ True := funext fun k ↦ eq_true (h i k)
    rw [h2]
    exact proportion_true (d i).pos
  rw [h1]
  exact tendsto_const_nhds

/-- The degrees `2, 2, 2, …`. -/
def deg2 : ℕ → ℕ+ := fun _ ↦ ⟨2, Nat.two_pos⟩

/-- The permutations of two points, acting on these points. -/
def act2 : ∀ i, Equiv.Perm (Fin 2) → Equiv.Perm (Fin (deg2 i)) := fun _ g ↦ g

theorem isSoficSequence_act2 : IsSoficSequence deg2 act2 := by
  refine ⟨fun s t ↦ tendsto_one fun i k ↦ rfl, fun s t hst ↦ tendsto_one fun i k ↦ ?_⟩
  exact (by decide : ∀ s t : Equiv.Perm (Fin 2), s ≠ t → ∀ k, s k ≠ t k) s t hst k

/-- A finite group is sofic. -/
theorem isSofic_perm_two : IsSofic (Equiv.Perm (Fin 2)) :=
  ⟨deg2, act2, isSoficSequence_act2⟩

/-- The constant map `1` does not separate the elements of a nontrivial group. -/
theorem not_isSoficSequence_one (d : ℕ → ℕ+) :
    ¬ IsSoficSequence (G := Equiv.Perm (Fin 2)) d fun _ _ ↦ 1 := by
  intro h
  have h1 : Tendsto (fun i ↦ proportion fun k : Fin (d i) ↦
      (1 : Equiv.Perm (Fin (d i))) k ≠ (1 : Equiv.Perm (Fin (d i))) k) atTop (𝓝 1) :=
    h.2 1 (Equiv.swap 0 1) (by decide)
  have h2 : (fun i ↦ proportion fun k : Fin (d i) ↦
      (1 : Equiv.Perm (Fin (d i))) k ≠ (1 : Equiv.Perm (Fin (d i))) k) = fun _ ↦ 0 := by
    funext i
    have h3 : (fun k : Fin (d i) ↦ (1 : Equiv.Perm (Fin (d i))) k ≠
        (1 : Equiv.Perm (Fin (d i))) k) = fun _ ↦ False :=
      funext fun k ↦ eq_false fun h ↦ h rfl
    rw [h3]
    exact proportion_false
  rw [h2] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- The trivial group in the degrees `1, 2, 3, …`. -/
theorem isSoficApproximationSequence_unit :
    IsSoficApproximationSequence (G := Unit) Nat.succPNat fun _ _ ↦ 1 :=
  ⟨⟨fun _ _ ↦ tendsto_one fun _ _ ↦ rfl, fun s t hst ↦ (hst (Subsingleton.elim s t)).elim⟩,
    tendsto_add_atTop_nat 1⟩

/-- In constant degree a sequence is not a sofic approximation sequence. -/
theorem not_isSoficApproximationSequence_act2 : ¬ IsSoficApproximationSequence deg2 act2 := by
  rintro ⟨-, h⟩
  have h1 : Tendsto (fun _ : ℕ ↦ 2) atTop atTop := h
  exact not_tendsto_const_atTop 2 atTop h1

/-! ## The metric ultraproduct -/

theorem proportion_swap_le {n : ℕ} (a b : Fin n) :
    proportion (fun k ↦ Equiv.swap a b k ≠ k) ≤ 2 / n := by
  classical
  rw [proportion_eq_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have h : (Finset.univ.filter fun k ↦ Equiv.swap a b k ≠ k) ⊆ {a, b} := by
    intro k hk
    by_contra hk'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    exact (Finset.mem_filter.1 hk).2 (Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2)
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_le_two

/-- Transpositions of the first two points of `{1, …, i + 2}`. -/
def transpositions : ∀ i : ℕ, Equiv.Perm (Fin (Nat.succPNat (i + 1))) := fun i ↦
  Equiv.swap ⟨0, (Nat.succPNat (i + 1)).pos⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos i)⟩

/-- In growing degrees a transposition is at distance `0` from the identity. -/
theorem transpositions_mem (𝔉 : Ultrafilter ℕ) (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite) :
    transpositions ∈ nullSubgroup 𝔉 fun i ↦ Nat.succPNat (i + 1) := by
  have hle : (𝔉 : Filter ℕ) ≤ atTop := by rwa [← Nat.cofinite_eq_atTop]
  have h : Tendsto (fun i : ℕ ↦ (2 : ℝ) / ((i + 2 : ℕ) : ℝ)) 𝔉 (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 2)).mono_left
      hle
  change Tendsto (fun i ↦ proportion fun k ↦ transpositions i k ≠ k) 𝔉 (𝓝 0)
  exact squeeze_zero (fun _ ↦ proportion_nonneg _) (fun i ↦ proportion_swap_le _ _) h

/-- The transposition of two points in constant degree `2`. -/
def flip2 : ∀ i, Equiv.Perm (Fin (deg2 i)) := fun i ↦ act2 i (Equiv.swap 0 1)

/-- In constant degree `2` the transposition is not at distance `0` from the identity. -/
theorem flip2_notMem (𝔉 : Ultrafilter ℕ) : flip2 ∉ nullSubgroup 𝔉 deg2 := by
  intro h
  have h1 : Tendsto (fun _ : ℕ ↦ proportion fun k : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 k ≠ k) 𝔉
      (𝓝 0) := h
  have h2 : (fun k : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 k ≠ k) = fun _ ↦ True :=
    funext fun k ↦ eq_true ((by decide : ∀ k : Fin 2, Equiv.swap (0 : Fin 2) 1 k ≠ k) k)
  rw [h2, proportion_true Nat.two_pos] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-! ## The Loeb measure -/

/-- The zero measure is not a Loeb measure. -/
theorem not_isLoebMeasure_zero (𝔉 : Ultrafilter ℕ) (d : ℕ → ℕ+) : ¬ IsLoebMeasure 𝔉 d 0 := by
  intro h
  have h1 : (0 : Measure (Space 𝔉 d)) Set.univ = 1 := h.1.measure_univ
  rw [Measure.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-! ## Ergodic centralizers -/

theorem eq_or_eq_act (𝔉 : Ultrafilter ℕ) (y w : Space 𝔉 deg2) :
    w = y ∨ w = act 𝔉 deg2 flip2 y := by
  obtain ⟨x, rfl⟩ := exists_mk y
  obtain ⟨x', rfl⟩ := exists_mk w
  have h : ∀ i, x' i = x i ∨ x' i = flip2 i (x i) := fun i ↦
    (by decide : ∀ a b : Fin 2, a = b ∨ a = Equiv.swap (0 : Fin 2) 1 b) (x' i) (x i)
  have h' : (∀ᶠ i in (𝔉 : Filter ℕ), x' i = x i) ∨
      ∀ᶠ i in (𝔉 : Filter ℕ), x' i = flip2 i (x i) :=
    Ultrafilter.eventually_or.1 (Eventually.of_forall h)
  rcases h' with h' | h'
  · exact Or.inl (Quotient.sound (s := productSetoid (𝔉 : Filter ℕ) fun i ↦ Fin (deg2 i)) h')
  · exact Or.inr (Quotient.sound (s := productSetoid (𝔉 : Filter ℕ) fun i ↦ Fin (deg2 i)) h')

theorem act_act (𝔉 : Ultrafilter ℕ) (y : Space 𝔉 deg2) :
    act 𝔉 deg2 flip2 (act 𝔉 deg2 flip2 y) = y := by
  obtain ⟨x, rfl⟩ := exists_mk y
  have h : (fun i ↦ flip2 i (flip2 i (x i))) = x := funext fun i ↦
    (by decide : ∀ a : Fin 2, Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 a) = a) (x i)
  exact congrArg (mk 𝔉 deg2) h

/-- If every permutation is in the centralizer, then it is ergodic (here on two points). -/
theorem ergodicCentralizer_empty (𝔉 : Ultrafilter ℕ) (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite) :
    ErgodicCentralizer 𝔉 deg2 ∅ := by
  obtain ⟨μ, hμ⟩ := exists_isLoebMeasure h𝔉 deg2
  have := hμ.1
  refine ⟨μ, hμ, fun Z _ hinv ↦ ?_⟩
  have h := hinv flip2 (Subgroup.mem_centralizer_iff.2 fun g hg ↦ (Set.notMem_empty g hg).elim)
  by_cases hne : ∃ y ∈ Z, ∃ z, z ∉ Z
  · obtain ⟨y, hy, z, hz⟩ := hne
    have hzy : act 𝔉 deg2 flip2 y ∉ Z := by
      rcases eq_or_eq_act 𝔉 y z with h1 | h1
      · rw [h1] at hz
        exact (hz hy).elim
      · rwa [← h1]
    have hU : symmDiff (act 𝔉 deg2 flip2 ⁻¹' Z) Z = Set.univ := by
      refine Set.eq_univ_of_forall fun w ↦ Set.mem_symmDiff.2 ?_
      rcases eq_or_eq_act 𝔉 y w with h1 | h1
      · rw [h1]
        exact Or.inr ⟨hy, hzy⟩
      · rw [h1]
        refine Or.inl ⟨?_, hzy⟩
        rw [Set.mem_preimage, act_act]
        exact hy
    rw [hU, measure_univ] at h
    exact (one_ne_zero h).elim
  · rcases Z.eq_empty_or_nonempty with h1 | ⟨y, hy⟩
    · left
      rw [h1, measure_empty]
    · right
      have h1 : Z = Set.univ := Set.eq_univ_of_forall fun z ↦ by
        by_contra hz
        exact hne ⟨y, hy, z, hz⟩
      rw [h1, measure_univ]

/-- The degrees `3, 3, 3, …`. -/
def deg3 : ℕ → ℕ+ := fun _ ↦ ⟨3, Nat.succ_pos 2⟩

/-- The permutations of three points, acting on these points. -/
def act3 (g : Equiv.Perm (Fin 3)) : ∀ i, Equiv.Perm (Fin (deg3 i)) := fun _ ↦ g

/-- The permutations of three points in the metric ultraproduct. -/
def embed3 (𝔉 : Ultrafilter ℕ) : Equiv.Perm (Fin 3) →* UniversalSofic 𝔉 deg3 :=
  MonoidHom.mk' (fun g ↦ QuotientGroup.mk (act3 g)) fun _ _ ↦ rfl

theorem embed3_injective (𝔉 : Ultrafilter ℕ) : Function.Injective (embed3 𝔉) := by
  intro g h hgh
  have h1 : Tendsto (fun _ : ℕ ↦ proportion fun k : Fin 3 ↦ g k ≠ h k) 𝔉 (𝓝 0) :=
    tendsto_of_mk_eq (τ := act3 g) (τ' := act3 h) hgh
  have h2 := tendsto_nhds_unique tendsto_const_nhds h1
  refine Equiv.ext fun k ↦ ?_
  by_contra hk
  have h3 := one_div_le_proportion (p := fun k : Fin 3 ↦ g k ≠ h k) k hk
  have h4 : (0 : ℝ) < 1 / ((3 : ℕ) : ℝ) := by norm_num
  exact not_le.2 h4 (h3.trans h2.le)

/-- The centralizer of all permutations of three points is not ergodic: the fixed points of a
transposition are an invariant set of measure `1 / 3`. -/
theorem not_ergodicCentralizer_embed3 (𝔉 : Ultrafilter ℕ) :
    ¬ ErgodicCentralizer 𝔉 deg3 (Set.range (embed3 𝔉)) := by
  intro h
  have h1 : Tendsto (fun _ : ℕ ↦ proportion fun k : Fin 3 ↦ Equiv.swap (0 : Fin 3) 1 k = k) 𝔉
      (𝓝 0) :=
    tendsto_fixed (σ := act3) (embed3_injective 𝔉) h (fun _ ↦ rfl)
      (g := Equiv.swap (0 : Fin 3) 1) (by decide)
  have h2 := tendsto_nhds_unique tendsto_const_nhds h1
  have h3 := one_div_le_proportion (p := fun k : Fin 3 ↦ Equiv.swap (0 : Fin 3) 1 k = k) 2
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
  have h4 : (0 : ℝ) < 1 / ((3 : ℕ) : ℝ) := by norm_num
  exact not_le.2 h4 (h3.trans h2.le)

end ModelTests

end KerrLi

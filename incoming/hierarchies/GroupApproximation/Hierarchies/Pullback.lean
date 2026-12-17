import GroupApproximation.Hierarchies.Coin

/-!
# The hierarchy pulled back along `ψ`

Two sequences are in the same class of level `n` for `pull a` if they agree from some coordinate on,
and their images under `psi a` agree from the coordinate `n` on.

* `pull_start`: at the start of each block this is the standard hierarchy.
* `exists_pull_iff`: the union is the same as for the standard hierarchy.
* `isDyadicHierarchy_pull`: `pull a` is a dyadic hierarchy for the coin measure.
-/

open Filter MeasureTheory Set

namespace NoRateForHierarchies

/-- The standard hierarchy pulled back along `psi a`. -/
def pull (a : ℕ → ℕ) (n : ℕ) : Setoid Cantor where
  r y y' := (∃ k, ∀ m, k ≤ m → y m = y' m) ∧ ∀ m, n ≤ m → psi a y m = psi a y' m
  iseqv := ⟨fun _ ↦ ⟨⟨0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨⟨k, fun m hm ↦ (hk m hm).symm⟩, fun m hm ↦ (h m hm).symm⟩,
    fun ⟨⟨k, hk⟩, h⟩ ⟨⟨k', hk'⟩, h'⟩ ↦ ⟨⟨max k k', fun m hm ↦
      (hk m ((le_max_left _ _).trans hm)).trans (hk' m ((le_max_right _ _).trans hm))⟩,
      fun m hm ↦ (h m hm).trans (h' m hm)⟩⟩

variable {a : ℕ → ℕ}

theorem pull_iff {n : ℕ} {y y' : Cantor} : pull a n y y' ↔
    (∃ k, ∀ m, k ≤ m → y m = y' m) ∧ ∀ m, n ≤ m → psi a y m = psi a y' m := Iff.rfl

theorem pull_mono {n n' : ℕ} (hn : n ≤ n') {y y' : Cantor} (h : pull a n y y') :
    pull a n' y y' :=
  pull_iff.2 ⟨(pull_iff.1 h).1, fun m hm ↦ (pull_iff.1 h).2 m (hn.trans hm)⟩

theorem measurable_psi (a : ℕ → ℕ) : Measurable fun y : Cantor ↦ (psi a y : Cantor) := by
  refine measurable_pi_lambda _ fun m ↦ ?_
  have h1 : Measurable fun p : Cantor × ℕ ↦ p.1 p.2 :=
    measurable_from_prod_countable_left fun k ↦ measurable_pi_apply k
  have h2 : Measurable fun y : Cantor ↦
      swap (start a (blk a m)) (a (ptr a (blk a m) y)) (blk a m) m :=
    (measurable_of_countable fun t ↦ swap (start a (blk a m)) (a t) (blk a m) m).comp
      (measurable_ptr a (blk a m))
  exact h1.comp (measurable_id.prodMk h2)

theorem finite_standard (n : ℕ) (x : Cantor) : {y | standard n x y}.Finite :=
  finite_of_ncard_ne_zero (by rw [ncard_standard]; exact pow_ne_zero n two_ne_zero)

section Scale

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

theorem pull_start (i : ℕ) : pull a (start a i) = standard (start a i) := by
  refine Setoid.ext fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact standard_iff.2 (agree_of_psi_agree ha (pull_iff.1 h).1 (pull_iff.1 h).2)
  · exact pull_iff.2 ⟨⟨_, standard_iff.1 h⟩, psi_agree ha (standard_iff.1 h)⟩

theorem exists_pull_iff (x y : Cantor) : (∃ n, pull a n x y) ↔ ∃ n, standard n x y := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨k, hk⟩ := (pull_iff.1 h).1
    exact ⟨k, standard_iff.2 hk⟩
  · rintro ⟨k, h⟩
    refine ⟨start a k, ?_⟩
    rw [pull_start ha]
    exact standard_iff.2 fun m hm ↦ standard_iff.1 h m ((le_start ha k).trans hm)

theorem frequently_pull_eq : ∃ᶠ n in atTop, pull a n = standard n :=
  frequently_atTop.2 fun k ↦ ⟨start a k, le_start ha k, pull_start ha k⟩

theorem injOn_psi (N : ℕ) (x : Cantor) :
    InjOn (fun y : Cantor ↦ (psi a y : Cantor)) {y | standard N x y} := by
  intro y hy y' hy' h
  exact eq_of_psi_eq ha ⟨N, fun m hm ↦
    (standard_iff.1 hy m hm).symm.trans (standard_iff.1 hy' m hm)⟩ (congrFun h)

theorem image_psi_standard (i : ℕ) (x : Cantor) :
    (fun y : Cantor ↦ (psi a y : Cantor)) '' {y | standard (start a i) x y} =
      {z | standard (start a i) (psi a x) z} := by
  refine eq_of_subset_of_ncard_le ?_ ?_ (finite_standard _ _)
  · rintro _ ⟨y, hy, rfl⟩
    exact standard_iff.2 (psi_agree ha (standard_iff.1 hy))
  · rw [(injOn_psi ha _ x).ncard_image, ncard_standard, ncard_standard]

theorem ncard_pull (n : ℕ) (x : Cantor) : {y | pull a n x y}.ncard = 2 ^ n := by
  have hle : n ≤ start a n := le_start ha n
  have hsub : {y | pull a n x y} ⊆ {y | standard (start a n) x y} := by
    intro y hy
    have h1 : pull a (start a n) x y := pull_mono hle hy
    rw [pull_start ha] at h1
    exact h1
  have h2 : (fun y : Cantor ↦ (psi a y : Cantor)) '' {y | pull a n x y} =
      {z | standard n (psi a x) z} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact standard_iff.2 (pull_iff.1 hy).2
    · intro hz
      have h3 : z ∈ {z | standard (start a n) (psi a x) z} :=
        standard_iff.2 fun m hm ↦ standard_iff.1 hz m (hle.trans hm)
      rw [← image_psi_standard ha n x] at h3
      obtain ⟨y, hy, rfl⟩ := h3
      exact ⟨y, pull_iff.2 ⟨⟨_, standard_iff.1 hy⟩, standard_iff.1 hz⟩, rfl⟩
  rw [← ((injOn_psi ha (start a n) x).mono hsub).ncard_image, h2, ncard_standard]

omit ha in
theorem measurableSet_pull (n : ℕ) :
    MeasurableSet {p : Cantor × Cantor | pull a n p.1 p.2} := by
  have h1 : {p : Cantor × Cantor | pull a n p.1 p.2} =
      {p | ∃ k, ∀ m, k ≤ m → p.1 m = p.2 m} ∩
        {p | ∀ m, n ≤ m → psi a p.1 m = psi a p.2 m} := rfl
  rw [h1, setOf_exists]
  exact (MeasurableSet.iUnion fun k ↦ measurableSet_agree measurable_fst measurable_snd k).inter
    (measurableSet_agree ((measurable_psi a).comp measurable_fst)
      ((measurable_psi a).comp measurable_snd) n)

theorem isDyadicHierarchy_pull : IsDyadicHierarchy coin (pull a) where
  eq_of_zero x y h := eq_of_psi_eq ha (pull_iff.1 h).1 fun m ↦ (pull_iff.1 h).2 m (Nat.zero_le m)
  mono := by
    intro n n' hn x y h
    exact pull_mono hn h
  card_class := ncard_pull ha
  measurableSet := measurableSet_pull
  measurePreserving _ g hg := measurePreserving_of_agree g fun x ↦ (pull_iff.1 (hg x)).1

end Scale

end NoRateForHierarchies

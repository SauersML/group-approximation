import GroupApproximation.KerrLi.Interfaces
import Mathlib

/-!
# Exact free models from an ergodic centralizer

V. Alekseev, A. Thom, arXiv:2608.05362v1, Lemmas 2.6 and 2.8 and Proposition 2.7, in a form with
sequences. The input is a sofic approximation of a group `B` whose centralizer is uniformly ergodic
and is given by finite permutation groups `𝒜 n`. The result is a sequence of finite sets on which
exact representatives of the elements of `B` act freely.

* `eventually_no_invariant`: for large `n` no set of middle proportion is invariant under `𝒜 n`.
* `exists_large_orbit`: so one orbit of `𝒜 n` has almost full proportion.
* `IsCut`: every permutation of the large set induces one on this orbit, wherever this makes sense.
  Cutting changes products only at few points (`hammingDistance_cut_le`). This gives a
  `TransitiveModel`.
* `exists_commuting`: a permutation that commutes with each element of a transitive finite group up
  to `E` points is equal, up to `E` points, to one that commutes with the group exactly. The
  constants do not depend on the group.
* `eq_of_transitive`: two permutations that commute with a transitive group and agree at one point
  are equal. So the exact representatives act freely, and small errors between them are zero.
-/

open Filter GroupApproximation

namespace KerrLi
namespace FreeModels

/-! ## Permutations that commute with a transitive group -/

section Transitive

variable {W : Type*} (𝒯 : Subgroup (Equiv.Perm W))

/-- Permutations that commute with a transitive group are determined by one value. -/
theorem eq_of_transitive (htr : ∀ x y, ∃ a ∈ 𝒯, a x = y) {h k : Equiv.Perm W}
    (hh : h ∈ Subgroup.centralizer (𝒯 : Set (Equiv.Perm W)))
    (hk : k ∈ Subgroup.centralizer (𝒯 : Set (Equiv.Perm W))) {x : W} (hx : h x = k x) :
    h = k := by
  ext y
  obtain ⟨a, ha, hy⟩ := htr x y
  have h1 : a * h = h * a := Subgroup.mem_centralizer_iff.1 hh a ha
  have h2 : a * k = k * a := Subgroup.mem_centralizer_iff.1 hk a ha
  have h3 : a (h x) = h (a x) := DFunLike.congr_fun h1 x
  have h4 : a (k x) = k (a x) := DFunLike.congr_fun h2 x
  rw [← hy, ← h3, ← h4, hx]

/-- **Rounding to the centralizer of a transitive group.** If `f` commutes with each element of
the finite transitive group `𝒯` at all but `E` points, and `2 E` is smaller than the number of
points, then `f` agrees at all but `E` points with a permutation that commutes with `𝒯`.

Take a point `x₀` at which `f` commutes with most elements of `𝒯`. Then `a x₀ ↦ a (f x₀)` is well
defined. -/
theorem exists_commuting [Fintype W] [DecidableEq W] [Nonempty W]
    (htr : ∀ x y, ∃ a ∈ 𝒯, a x = y) (f : Equiv.Perm W) {E : ℕ}
    (hf : ∀ a ∈ 𝒯, (Finset.univ.filter fun w ↦ f (a w) ≠ a (f w)).card ≤ E)
    (hE : 2 * E < Fintype.card W) :
    ∃ r ∈ Subgroup.centralizer (𝒯 : Set (Equiv.Perm W)),
      (Finset.univ.filter fun w ↦ r w ≠ f w).card ≤ E := by
  classical
  cases nonempty_fintype 𝒯
  have hTpos : 0 < Fintype.card 𝒯 := Fintype.card_pos
  have hWpos : 0 < Fintype.card W := Fintype.card_pos
  -- the elements that do not commute with `f` at a point
  obtain ⟨bad, hbad⟩ : ∃ bad : W → Finset 𝒯, ∀ w a, a ∈ bad w ↔
      f ((a : Equiv.Perm W) w) ≠ (a : Equiv.Perm W) (f w) :=
    ⟨fun w ↦ Finset.univ.filter fun a ↦ f ((a : Equiv.Perm W) w) ≠ (a : Equiv.Perm W) (f w),
      fun _ a ↦ Finset.mem_filter_univ a⟩
  have hsum : ∑ w, (bad w).card ≤ Fintype.card 𝒯 * E := by
    have hb : ∀ w, (bad w).card =
        ∑ a : 𝒯, if f ((a : Equiv.Perm W) w) ≠ (a : Equiv.Perm W) (f w) then 1 else 0 := by
      intro w
      have h : bad w = Finset.univ.filter fun a : 𝒯 ↦
          f ((a : Equiv.Perm W) w) ≠ (a : Equiv.Perm W) (f w) := by
        ext a
        rw [hbad, Finset.mem_filter_univ]
      rw [h, Finset.card_filter]
    calc ∑ w, (bad w).card
        = ∑ a : 𝒯, (Finset.univ.filter fun w ↦
            f ((a : Equiv.Perm W) w) ≠ (a : Equiv.Perm W) (f w)).card := by
          simp only [hb, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _a : 𝒯, E := Finset.sum_le_sum fun a _ ↦ hf a a.2
      _ = Fintype.card 𝒯 * E := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun w ↦ (bad w).card
  have h1 : Fintype.card W * (bad x₀).card ≤ Fintype.card 𝒯 * E := by
    calc Fintype.card W * (bad x₀).card = ∑ _w : W, (bad x₀).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ w, (bad w).card := Finset.sum_le_sum fun w _ ↦ hx₀ w
      _ ≤ Fintype.card 𝒯 * E := hsum
  have h2 : 2 * (bad x₀).card < Fintype.card 𝒯 := by
    by_contra hcon
    have h3 := Nat.mul_le_mul_left (Fintype.card W) (not_lt.1 hcon)
    have h4 := mul_lt_mul_of_pos_left hE hTpos
    nlinarith
  -- the value at `a x₀` does not depend on `a`
  have h3 : ∀ a b : 𝒯, (a : Equiv.Perm W) x₀ = (b : Equiv.Perm W) x₀ →
      (a : Equiv.Perm W) (f x₀) = (b : Equiv.Perm W) (f x₀) := by
    intro a b hab
    obtain ⟨c, hc1, hc2⟩ : ∃ c : 𝒯, c * a ∉ bad x₀ ∧ c * b ∉ bad x₀ := by
      by_contra hcon
      have hcov : (Finset.univ : Finset 𝒯) ⊆ (Finset.univ.filter fun c ↦ c * a ∈ bad x₀) ∪
          Finset.univ.filter fun c ↦ c * b ∈ bad x₀ := by
        intro c _
        by_contra hc
        simp only [Finset.mem_union, Finset.mem_filter_univ, not_or] at hc
        exact hcon ⟨c, hc⟩
      have hA : ∀ d : 𝒯, (Finset.univ.filter fun c ↦ c * d ∈ bad x₀).card = (bad x₀).card :=
        fun d ↦ Finset.card_equiv (Equiv.mulRight d) fun c ↦ by
          simp only [Finset.mem_filter_univ, Equiv.coe_mulRight]
      have h4 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, hA, hA] at h4
      omega
    rw [hbad, not_ne_iff] at hc1 hc2
    have hc1' : f ((c : Equiv.Perm W) ((a : Equiv.Perm W) x₀)) =
        (c : Equiv.Perm W) ((a : Equiv.Perm W) (f x₀)) := hc1
    have hc2' : f ((c : Equiv.Perm W) ((b : Equiv.Perm W) x₀)) =
        (c : Equiv.Perm W) ((b : Equiv.Perm W) (f x₀)) := hc2
    rw [hab, hc2'] at hc1'
    exact ((c : Equiv.Perm W).injective hc1').symm
  choose g hgT hg using htr x₀
  have hr : ∀ a ∈ 𝒯, g (a x₀) (f x₀) = a (f x₀) := fun a ha ↦
    h3 ⟨g (a x₀), hgT _⟩ ⟨a, ha⟩ (hg _)
  have hsurj : Function.Surjective fun y ↦ g y (f x₀) := by
    intro z
    obtain ⟨a, ha, haz⟩ := htr (f x₀) z
    exact ⟨a x₀, (hr a ha).trans haz⟩
  obtain ⟨r, hrapp⟩ : ∃ r : Equiv.Perm W, ∀ y, r y = g y (f x₀) :=
    ⟨Equiv.ofBijective (fun y ↦ g y (f x₀))
      ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, fun _ ↦ rfl⟩
  have hr' : ∀ a ∈ 𝒯, r (a x₀) = a (f x₀) := fun a ha ↦ (hrapp _).trans (hr a ha)
  refine ⟨r, Subgroup.mem_centralizer_iff.2 fun a ha ↦ ?_, ?_⟩
  · ext w
    have h4 : r (a w) = a (r w) := by
      calc r (a w) = r ((a * g w) x₀) := by rw [Equiv.Perm.mul_apply, hg]
        _ = (a * g w) (f x₀) := hr' _ (𝒯.mul_mem ha (hgT w))
        _ = a (r w) := by rw [Equiv.Perm.mul_apply, hrapp]
    exact h4.symm
  · -- the map `a ↦ a x₀` has fibres of equal size
    obtain ⟨k, hk⟩ : ∃ k, ∀ w, (Finset.univ.filter fun a : 𝒯 ↦
        (a : Equiv.Perm W) x₀ = w).card = k := by
      refine ⟨(Finset.univ.filter fun a : 𝒯 ↦ (a : Equiv.Perm W) x₀ = x₀).card, fun w ↦ ?_⟩
      symm
      refine Finset.card_equiv (Equiv.mulLeft (⟨g w, hgT w⟩ : 𝒯)) fun a ↦ ?_
      rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
      change (a : Equiv.Perm W) x₀ = x₀ ↔ g w ((a : Equiv.Perm W) x₀) = w
      constructor
      · intro h
        rw [h, hg]
      · intro h
        exact (g w).injective (h.trans (hg w).symm)
    have hcardT : Fintype.card 𝒯 = Fintype.card W * k := by
      have h5 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset 𝒯))
        (t := (Finset.univ : Finset W)) (f := fun a : 𝒯 ↦ (a : Equiv.Perm W) x₀)
        fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
      rw [Finset.card_univ] at h5
      refine h5.trans ((Finset.sum_congr rfl fun w _ ↦ hk w).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hbadcard : (bad x₀).card = (Finset.univ.filter fun w ↦ r w ≠ f w).card * k := by
      have hmaps : Set.MapsTo (fun a : 𝒯 ↦ (a : Equiv.Perm W) x₀) (bad x₀ : Set 𝒯)
          (Finset.univ.filter fun w ↦ r w ≠ f w : Finset W) := by
        intro a ha
        refine Finset.mem_coe.2 ((Finset.mem_filter_univ _).2 ?_)
        change r ((a : Equiv.Perm W) x₀) ≠ f ((a : Equiv.Perm W) x₀)
        rw [hr' _ a.2]
        exact ((hbad _ _).1 (Finset.mem_coe.1 ha)).symm
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_const_nat fun w hw ↦ ?_
      rw [← hk w]
      congr 1
      ext a
      rw [Finset.mem_filter, Finset.mem_filter_univ]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨(hbad _ _).2 ?_, h⟩⟩
      have hw' := (Finset.mem_filter_univ w).1 hw
      rw [← h, hr' _ a.2] at hw'
      exact hw'.symm
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hcardT
        omega
      · exact h
    have h6 : Fintype.card W * k * (Finset.univ.filter fun w ↦ r w ≠ f w).card ≤
        Fintype.card W * k * E := by
      calc Fintype.card W * k * (Finset.univ.filter fun w ↦ r w ≠ f w).card
          = Fintype.card W * ((Finset.univ.filter fun w ↦ r w ≠ f w).card * k) := by ring
        _ = Fintype.card W * (bad x₀).card := by rw [hbadcard]
        _ ≤ Fintype.card 𝒯 * E := h1
        _ = Fintype.card W * k * E := by rw [hcardT]
    exact le_of_mul_le_mul_left h6 (Nat.mul_pos hWpos hkpos)

end Transitive

/-! ## One large orbit -/

/-- The orbit of a point under a permutation group, as a finite set. -/
noncomputable def orbitSet {Y : Type*} [Fintype Y] (𝒜 : Subgroup (Equiv.Perm Y)) (y : Y) :
    Finset Y := by
  classical
  exact Finset.univ.filter fun z ↦ ∃ a ∈ 𝒜, a y = z

theorem mem_orbitSet {Y : Type*} [Fintype Y] (𝒜 : Subgroup (Equiv.Perm Y)) {y z : Y} :
    z ∈ orbitSet 𝒜 y ↔ ∃ a ∈ 𝒜, a y = z := by
  classical
  unfold orbitSet
  exact Finset.mem_filter_univ z

theorem apply_mem_orbitSet {Y : Type*} [Fintype Y] (𝒜 : Subgroup (Equiv.Perm Y)) {y z : Y}
    {a : Equiv.Perm Y} (ha : a ∈ 𝒜) (hz : z ∈ orbitSet 𝒜 y) : a z ∈ orbitSet 𝒜 y := by
  obtain ⟨b, hb, rfl⟩ := (mem_orbitSet 𝒜).1 hz
  exact (mem_orbitSet 𝒜).2 ⟨a * b, 𝒜.mul_mem ha hb, rfl⟩

/-- If no invariant set has middle proportion, then one orbit has almost full proportion. -/
theorem exists_large_orbit {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (𝒜 : Subgroup (Equiv.Perm Y)) (e : X → Y) {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3)
    (hX : 0 < Fintype.card X)
    (h : ∀ Z : Finset Y, (∀ a ∈ 𝒜, ∀ z ∈ Z, a z ∈ Z) →
      δ * Fintype.card X ≤ ((Finset.univ.filter fun x ↦ e x ∈ Z).card : ℝ) →
      ((Finset.univ.filter fun x ↦ e x ∈ Z).card : ℝ) ≤ (1 - δ) * Fintype.card X → False) :
    ∃ y, (1 - δ) * Fintype.card X <
      ((Finset.univ.filter fun x ↦ e x ∈ orbitSet 𝒜 y).card : ℝ) := by
  classical
  by_contra hcon
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 hX
  have hsmall : ∀ y, ((Finset.univ.filter fun x ↦ e x ∈ orbitSet 𝒜 y).card : ℝ) <
      δ * Fintype.card X := by
    intro y
    by_contra hy
    exact h (orbitSet 𝒜 y) (fun a ha z hz ↦ apply_mem_orbitSet 𝒜 ha hz) (not_lt.1 hy)
      (not_lt.1 fun hy' ↦ hcon ⟨y, hy'⟩)
  have key : ∀ T : Finset Y, ((Finset.univ.filter fun x ↦
      e x ∈ T.biUnion (orbitSet 𝒜)).card : ℝ) < δ * Fintype.card X := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : (Finset.univ.filter fun x ↦ e x ∈ (∅ : Finset Y).biUnion (orbitSet 𝒜)) = ∅ := by
        ext x
        simp
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact mul_pos hδ hXpos
    | insert t T _ ih =>
      have hsub : (Finset.univ.filter fun x ↦ e x ∈ (insert t T).biUnion (orbitSet 𝒜)) ⊆
          (Finset.univ.filter fun x ↦ e x ∈ orbitSet 𝒜 t) ∪
            Finset.univ.filter fun x ↦ e x ∈ T.biUnion (orbitSet 𝒜) := by
        intro x hx
        rw [Finset.mem_filter_univ, Finset.biUnion_insert, Finset.mem_union] at hx
        rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
        exact hx
      have h1 : ((Finset.univ.filter fun x ↦
          e x ∈ (insert t T).biUnion (orbitSet 𝒜)).card : ℝ) ≤
          (Finset.univ.filter fun x ↦ e x ∈ orbitSet 𝒜 t).card +
            (Finset.univ.filter fun x ↦ e x ∈ T.biUnion (orbitSet 𝒜)).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hsmall t
      by_contra hlarge
      refine h ((insert t T).biUnion (orbitSet 𝒜)) ?_ (not_lt.1 hlarge) ?_
      · intro a ha z hz
        obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 hz
        exact Finset.mem_biUnion.2 ⟨y, hy, apply_mem_orbitSet 𝒜 ha hzy⟩
      · have h3 : δ * Fintype.card X ≤ 1 / 3 * Fintype.card X :=
          mul_le_mul_of_nonneg_right hδ3 hXpos.le
        linarith
  have hall : (Finset.univ.filter fun x ↦
      e x ∈ (Finset.univ : Finset Y).biUnion (orbitSet 𝒜)) = Finset.univ := by
    ext x
    rw [Finset.mem_filter_univ]
    refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_biUnion.2 ⟨e x, Finset.mem_univ _, ?_⟩⟩
    exact (mem_orbitSet 𝒜).2 ⟨1, 𝒜.one_mem, rfl⟩
  have h1 := key Finset.univ
  rw [hall, Finset.card_univ] at h1
  have h2 : δ * Fintype.card X ≤ 1 / 3 * Fintype.card X :=
    mul_le_mul_of_nonneg_right hδ3 hXpos.le
  linarith

/-- `v` almost commutes with the generators and moves an invariant set of `𝒜 n` by a proportion
of at least `η`. -/
def MovesInvariant {B : Type} [Group B] {A : SoficApproximation B} {S : Finset B} {ρ : ℕ → ℝ}
    (C : CentralizerModel A S ρ) (η : ℝ) (n : ℕ) (v : Equiv.Perm (A.model n)) : Prop :=
  (∀ s ∈ S, hammingDistance (A.model n) (v * A.map n s) (A.map n s * v) ≤ ρ n) ∧
    ∃ Z : Finset (C.A'.model n), (∀ a ∈ C.𝒜 n, ∀ z ∈ Z, a z ∈ Z) ∧
      η * Fintype.card (A.model n) ≤ (((Finset.univ.filter fun x ↦ C.e n x ∈ Z).filter
        fun x ↦ v x ∉ Finset.univ.filter fun x ↦ C.e n x ∈ Z).card : ℝ)

/-- **No invariant set of middle proportion.** If there were such sets for infinitely many `n`,
then ergodicity would give permutations `v n` that move them by a definite proportion. They
commute with the generators, so they are close to elements of `𝒜 n`, which do not move the
sets. -/
theorem eventually_no_invariant {B : Type} [Group B] {A : SoficApproximation B} {S : Finset B}
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n) (herg : UniformlyErgodic A S ρ) (C : CentralizerModel A S ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ Z : Finset (C.A'.model n), (∀ a ∈ C.𝒜 n, ∀ z ∈ Z, a z ∈ Z) →
      δ * Fintype.card (A.model n) ≤ ((Finset.univ.filter fun x ↦ C.e n x ∈ Z).card : ℝ) →
      ((Finset.univ.filter fun x ↦ C.e n x ∈ Z).card : ℝ) ≤
        (1 - δ) * Fintype.card (A.model n) → False := by
  obtain ⟨η, hη, hev⟩ := herg δ hδ
  -- at each index a permutation that moves an invariant set, if there is one
  have hchoice : ∀ n, ∃ v : Equiv.Perm (A.model n),
      (∀ s ∈ S, hammingDistance (A.model n) (v * A.map n s) (A.map n s * v) ≤ ρ n) ∧
        ((∃ v', MovesInvariant C η n v') → MovesInvariant C η n v) := by
    intro n
    by_cases h : ∃ v', MovesInvariant C η n v'
    · obtain ⟨v', hv'⟩ := h
      exact ⟨v', hv'.1, fun _ ↦ hv'⟩
    · refine ⟨1, fun s _ ↦ ?_, fun h' ↦ absurd h' h⟩
      rw [one_mul, mul_one, hammingDistance_self]
      exact hρ0 n
  choose v hv1 hv2 using hchoice
  obtain ⟨a, ha, hvan⟩ := C.exhausts v hv1
  obtain ⟨N, hN⟩ := hvan η hη
  obtain ⟨N₁, hN₁⟩ := A.card_tendsToInfinity 1
  filter_upwards [hev, eventually_ge_atTop N, eventually_ge_atTop N₁] with n hn hnN hnN₁ Z hZ h1 h2
  obtain ⟨w, hw1, hw2⟩ := hn _ h1 h2
  obtain ⟨-, Z', hZ', hlarge⟩ := hv2 n ⟨w, hw1, Z, hZ, hw2⟩
  have hpos : (0 : ℝ) < Fintype.card (A.model n) := Nat.cast_pos.2 (hN₁ n hnN₁)
  have hsmall := lt_of_abs_lt (hN n hnN)
  rw [div_lt_iff₀ hpos] at hsmall
  have hle : ((Finset.univ.filter fun x ↦ C.e n x ∈ Z').filter
      fun x ↦ v n x ∉ Finset.univ.filter fun x ↦ C.e n x ∈ Z').card ≤
      (Finset.univ.filter fun x : A.model n ↦ a n (C.e n x) ≠ C.e n (v n x)).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    refine (Finset.mem_filter_univ x).2 fun heq ↦ hx2 ((Finset.mem_filter_univ _).2 ?_)
    rw [← heq]
    exact hZ' _ (ha n) _ ((Finset.mem_filter_univ x).1 hx1)
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  linarith

/-! ## Cutting permutations to a subset -/

/-- `q` is a cut of `p` along `ι : W → Y` if it agrees with `p` wherever `p` stays in `W`. -/
def IsCut {W Y : Type*} (ι : W → Y) (p : Equiv.Perm Y) (q : Equiv.Perm W) : Prop :=
  ∀ w w', p (ι w) = ι w' → q w = w'

theorem exists_isCut {W Y : Type*} [Finite W] {ι : W → Y} (hι : Function.Injective ι)
    (p : Equiv.Perm Y) : ∃ q : Equiv.Perm W, IsCut ι p q := by
  classical
  cases nonempty_fintype W
  choose u hu using fun w : {w // ∃ w', p (ι w) = ι w'} ↦ w.2
  choose v hv using fun w' : {w' // ∃ w, p (ι w) = ι w'} ↦ w'.2
  let e : {w // ∃ w', p (ι w) = ι w'} ≃ {w' // ∃ w, p (ι w) = ι w'} :=
    { toFun := fun w ↦ ⟨u w, w.1, hu w⟩
      invFun := fun w' ↦ ⟨v w', w'.1, hv w'⟩
      left_inv := fun w ↦ Subtype.ext
        (hι (p.injective ((hv ⟨u w, w.1, hu w⟩).trans (hu w).symm)))
      right_inv := fun w' ↦ Subtype.ext
        (hι ((hu ⟨v w', w'.1, hv w'⟩).symm.trans (hv w'))) }
  refine ⟨e.extendSubtype, fun w w' h ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e w ⟨w', h⟩]
  exact hι ((hu ⟨w, w', h⟩).symm.trans h)

/-- Few points of `W` are moved out of `W`. -/
theorem card_escape_le {W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq Y] {ι : W → Y}
    (hι : Function.Injective ι) (p : Equiv.Perm Y) (s : Finset W)
    (hs : ∀ w ∈ s, ∀ w', p (ι w) ≠ ι w') : s.card ≤ Fintype.card Y - Fintype.card W := by
  calc s.card = (s.image (p ∘ ι)).card :=
        (Finset.card_image_of_injective s (p.injective.comp hι)).symm
    _ ≤ (Finset.univ.image ι)ᶜ.card := by
        refine Finset.card_le_card fun y hy ↦ ?_
        rw [Finset.mem_compl]
        intro hy'
        obtain ⟨w, hw, h1⟩ := Finset.mem_image.1 hy
        obtain ⟨w', _, h2⟩ := Finset.mem_image.1 hy'
        exact hs w hw w' (h1.trans h2.symm)
    _ = Fintype.card Y - Fintype.card W := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ hι, Finset.card_univ]

section Cut

variable {W Y : Type*} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] {ι : W → Y}

/-- Cutting adds few disagreements between two products. -/
theorem card_cut_mul_le (hι : Function.Injective ι) {p₁ p₂ q₁ q₂ : Equiv.Perm Y}
    {P₁ P₂ Q₁ Q₂ : Equiv.Perm W} (h₁ : IsCut ι p₁ P₁) (h₂ : IsCut ι p₂ P₂) (h₃ : IsCut ι q₁ Q₁)
    (h₄ : IsCut ι q₂ Q₂) :
    (hammingDisagreement (P₁ * P₂) (Q₁ * Q₂)).card ≤
      (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card +
        4 * (Fintype.card Y - Fintype.card W) := by
  obtain ⟨esc, hesc⟩ : ∃ esc : Equiv.Perm Y → Finset W,
      ∀ p w, w ∈ esc p ↔ ∀ w', p (ι w) ≠ ι w' :=
    ⟨fun p ↦ Finset.univ.filter fun w ↦ ∀ w', p (ι w) ≠ ι w',
      fun _ w ↦ Finset.mem_filter_univ w⟩
  have hA : ∀ p, (esc p).card ≤ Fintype.card Y - Fintype.card W := fun p ↦
    card_escape_le hι p _ fun w hw ↦ (hesc p w).1 hw
  have hB : ∀ (p : Equiv.Perm Y) (P : Equiv.Perm W),
      (Finset.univ.filter fun w ↦ P w ∈ esc p).card ≤ Fintype.card Y - Fintype.card W := by
    intro p P
    have h : (Finset.univ.filter fun w ↦ P w ∈ esc p).card = (esc p).card :=
      Finset.card_equiv P fun w ↦ Finset.mem_filter_univ w
    exact h.trans_le (hA p)
  have hD : (Finset.univ.filter fun w ↦ ι w ∈ hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card ≤
      (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card :=
    Finset.card_le_card_of_injOn ι
      (fun w hw ↦ Finset.mem_coe.2 ((Finset.mem_filter_univ w).1 (Finset.mem_coe.1 hw)))
      hι.injOn
  have hstep : ∀ {p : Equiv.Perm Y} {P : Equiv.Perm W}, IsCut ι p P → ∀ w, w ∉ esc p →
      p (ι w) = ι (P w) := by
    intro p P hcut w hw
    obtain ⟨w', hw'⟩ : ∃ w', p (ι w) = ι w' := by
      by_contra h
      exact hw ((hesc p w).2 fun w' hw' ↦ h ⟨w', hw'⟩)
    rw [hcut w w' hw']
    exact hw'
  have hcov : hammingDisagreement (P₁ * P₂) (Q₁ * Q₂) ⊆
      (((Finset.univ.filter fun w ↦ ι w ∈ hammingDisagreement (p₁ * p₂) (q₁ * q₂)) ∪ esc p₂) ∪
        Finset.univ.filter fun w ↦ P₂ w ∈ esc p₁) ∪
        (esc q₂ ∪ Finset.univ.filter fun w ↦ Q₂ w ∈ esc q₁) := by
    intro w hw
    by_contra hcon
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      Finset.mem_filter_univ, Finset.mem_filter_univ, Finset.mem_filter_univ] at hcon
    obtain ⟨hcon1, hcon2⟩ := not_or.1 hcon
    obtain ⟨hcon3, hp₁⟩ := not_or.1 hcon1
    obtain ⟨hd, hp₂⟩ := not_or.1 hcon3
    obtain ⟨hq₂, hq₁⟩ := not_or.1 hcon2
    have e1 : p₁ (p₂ (ι w)) = ι (P₁ (P₂ w)) := by rw [hstep h₂ w hp₂, hstep h₁ _ hp₁]
    have e2 : q₁ (q₂ (ι w)) = ι (Q₁ (Q₂ w)) := by rw [hstep h₄ w hq₂, hstep h₃ _ hq₁]
    have hd' : p₁ (p₂ (ι w)) = q₁ (q₂ (ι w)) := by
      by_contra h
      exact hd ((mem_hammingDisagreement _ _ _).2 h)
    exact (mem_hammingDisagreement _ _ _).1 hw (hι (e1.symm.trans (hd'.trans e2)))
  have c0 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have c1 := Finset.card_union_le
    ((Finset.univ.filter fun w ↦ ι w ∈ hammingDisagreement (p₁ * p₂) (q₁ * q₂)) ∪ esc p₂)
    (Finset.univ.filter fun w ↦ P₂ w ∈ esc p₁)
  have c2 := Finset.card_union_le
    (Finset.univ.filter fun w ↦ ι w ∈ hammingDisagreement (p₁ * p₂) (q₁ * q₂)) (esc p₂)
  have c3 := Finset.card_union_le (esc q₂) (Finset.univ.filter fun w ↦ Q₂ w ∈ esc q₁)
  have d1 := hA p₂
  have d2 := hB p₁ P₂
  have d3 := hA q₂
  have d4 := hB q₁ Q₂
  omega

/-- Cutting adds few fixed points. -/
theorem card_fixed_cut_le (hι : Function.Injective ι) {p : Equiv.Perm Y} {P : Equiv.Perm W}
    (h : IsCut ι p P) :
    (hammingDisagreement P 1)ᶜ.card ≤
      (hammingDisagreement p 1)ᶜ.card + (Fintype.card Y - Fintype.card W) := by
  have hcov : (hammingDisagreement P 1)ᶜ ⊆
      (Finset.univ.filter fun w ↦ ι w ∈ (hammingDisagreement p 1)ᶜ) ∪
        Finset.univ.filter fun w ↦ ∀ w', p (ι w) ≠ ι w' := by
    intro w hw
    rw [Finset.mem_compl, mem_hammingDisagreement, not_ne_iff] at hw
    rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
    by_cases hesc : ∃ w', p (ι w) = ι w'
    · obtain ⟨w', hw'⟩ := hesc
      have hfix : p (ι w) = ι w := by
        rw [hw', ← h w w' hw']
        exact congrArg ι hw
      exact Or.inl (Finset.mem_compl.2 fun hy ↦ (mem_hammingDisagreement _ _ _).1 hy hfix)
    · exact Or.inr fun w' hw' ↦ hesc ⟨w', hw'⟩
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h2 : (Finset.univ.filter fun w ↦ ι w ∈ (hammingDisagreement p 1)ᶜ).card ≤
      (hammingDisagreement p 1)ᶜ.card :=
    Finset.card_le_card_of_injOn ι
      (fun w hw ↦ Finset.mem_coe.2 ((Finset.mem_filter_univ w).1 (Finset.mem_coe.1 hw)))
      hι.injOn
  have h3 := card_escape_le hι p (Finset.univ.filter fun w ↦ ∀ w', p (ι w) ≠ ι w')
    fun w hw ↦ (Finset.mem_filter_univ w).1 hw
  omega

end Cut

/-- The proportion of `Y` that is not covered by `W`. -/
noncomputable def gap (Y W : FiniteModel) : ℝ :=
  ((Fintype.card Y : ℝ) - Fintype.card W) / Fintype.card Y

section CutDistance

variable {Y W : FiniteModel} {ι : W → Y}

theorem gap_nonneg (hι : Function.Injective ι) : 0 ≤ gap Y W := by
  have h := (Nat.cast_le (α := ℝ)).2 (Fintype.card_le_of_injective ι hι)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- If the gap is at most one half, then `W` is not empty and has at least half as many points
as `Y`. -/
theorem half_le_div (hY : 0 < Fintype.card Y) (hW : gap Y W ≤ 1 / 2) :
    (0 : ℝ) < Fintype.card W ∧ (1 : ℝ) / 2 ≤ (Fintype.card W : ℝ) / Fintype.card Y := by
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 hY
  unfold gap at hW
  rw [div_le_iff₀ hYpos] at hW
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hYpos]
  linarith

/-- The distance of two products after cutting. -/
theorem hammingDistance_cut_le (hι : Function.Injective ι) (hY : 0 < Fintype.card Y)
    (hW : gap Y W ≤ 1 / 2) {p₁ p₂ q₁ q₂ : Equiv.Perm Y} {P₁ P₂ Q₁ Q₂ : Equiv.Perm W}
    (h₁ : IsCut ι p₁ P₁) (h₂ : IsCut ι p₂ P₂) (h₃ : IsCut ι q₁ Q₁) (h₄ : IsCut ι q₂ Q₂) :
    hammingDistance W (P₁ * P₂) (Q₁ * Q₂) ≤
      2 * hammingDistance Y (p₁ * p₂) (q₁ * q₂) + 8 * gap Y W := by
  obtain ⟨hWpos, hhalf⟩ := half_le_div hY hW
  have hle := Fintype.card_le_of_injective ι hι
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  have h : ((hammingDisagreement (P₁ * P₂) (Q₁ * Q₂)).card : ℝ) ≤
      (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card +
        4 * ((Fintype.card Y : ℝ) - Fintype.card W) := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast card_cut_mul_le hι h₁ h₂ h₃ h₄
  have hd : (0 : ℝ) ≤ (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card := Nat.cast_nonneg _
  unfold hammingDistance gap
  rw [div_le_iff₀ hWpos]
  calc ((hammingDisagreement (P₁ * P₂) (Q₁ * Q₂)).card : ℝ)
      ≤ (2 * (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card +
          8 * ((Fintype.card Y : ℝ) - Fintype.card W)) * (1 / 2) := by linarith
    _ ≤ (2 * (hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card +
          8 * ((Fintype.card Y : ℝ) - Fintype.card W)) *
            ((Fintype.card W : ℝ) / Fintype.card Y) :=
        mul_le_mul_of_nonneg_left hhalf (by linarith)
    _ = (2 * (((hammingDisagreement (p₁ * p₂) (q₁ * q₂)).card : ℝ) / Fintype.card Y) +
          8 * (((Fintype.card Y : ℝ) - Fintype.card W) / Fintype.card Y)) *
            Fintype.card W := by ring

/-- A permutation that moves almost all points still does so after cutting. -/
theorem le_hammingDistance_cut (hι : Function.Injective ι) (hY : 0 < Fintype.card Y)
    (hW : gap Y W ≤ 1 / 2) {p : Equiv.Perm Y} {P : Equiv.Perm W} (h : IsCut ι p P) :
    1 - 2 * ((1 - hammingDistance Y p 1) + gap Y W) ≤ hammingDistance W P 1 := by
  obtain ⟨hWpos, hhalf⟩ := half_le_div hY hW
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 hY
  have hle := Fintype.card_le_of_injective ι hι
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  have h1 := card_fixed_cut_le hι h
  have h2 := Finset.card_add_card_compl (hammingDisagreement P 1)
  have h3 := Finset.card_add_card_compl (hammingDisagreement p 1)
  have h4 : (Fintype.card W : ℝ) - (hammingDisagreement P 1).card ≤
      ((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) +
        ((Fintype.card Y : ℝ) - Fintype.card W) := by
    have h5 : Fintype.card W + (hammingDisagreement p 1).card + Fintype.card W ≤
        Fintype.card Y + Fintype.card Y + (hammingDisagreement P 1).card := by omega
    have h6 : (Fintype.card W : ℝ) + (hammingDisagreement p 1).card + Fintype.card W ≤
        Fintype.card Y + Fintype.card Y + (hammingDisagreement P 1).card := by
      exact_mod_cast h5
    linarith
  have h7 : ((hammingDisagreement p 1).card : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast Finset.card_le_univ _
  unfold hammingDistance gap
  rw [le_div_iff₀ hWpos]
  have h8 : (1 : ℝ) - ((hammingDisagreement p 1).card : ℝ) / Fintype.card Y =
      ((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) / Fintype.card Y := by
    rw [sub_div, div_self hYpos.ne']
  have h9 : (((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) +
      ((Fintype.card Y : ℝ) - Fintype.card W)) * (1 / 2) ≤
      (((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) +
        ((Fintype.card Y : ℝ) - Fintype.card W)) *
          ((Fintype.card W : ℝ) / Fintype.card Y) :=
    mul_le_mul_of_nonneg_left hhalf (by linarith)
  rw [h8]
  calc (1 - 2 * (((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) / Fintype.card Y +
        ((Fintype.card Y : ℝ) - Fintype.card W) / Fintype.card Y)) * Fintype.card W
      = Fintype.card W - 2 * ((((Fintype.card Y : ℝ) - (hammingDisagreement p 1).card) +
          ((Fintype.card Y : ℝ) - Fintype.card W)) *
            ((Fintype.card W : ℝ) / Fintype.card Y)) := by ring
    _ ≤ (hammingDisagreement P 1).card := by linarith

end CutDistance

/-- The distance of two permutations that extend permutations of a subset. -/
theorem hammingDistance_extend_le {X Y : FiniteModel} (e : X ↪ Y) (hX : 0 < Fintype.card X)
    {p q : Equiv.Perm X} {p' q' : Equiv.Perm Y} (hp : ∀ x, p' (e x) = e (p x))
    (hq : ∀ x, q' (e x) = e (q x)) :
    hammingDistance Y p' q' ≤ hammingDistance X p q +
      ((Fintype.card Y : ℝ) - Fintype.card X) / Fintype.card X := by
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 hX
  have hle := Fintype.card_le_of_injective e e.injective
  have hcov : hammingDisagreement p' q' ⊆
      (hammingDisagreement p q).image e ∪ (Finset.univ.image e)ᶜ := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_compl]
    by_cases h : y ∈ Finset.univ.image e
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
      refine Or.inl (Finset.mem_image_of_mem e ((mem_hammingDisagreement _ _ _).2 fun hx ↦ ?_))
      exact (mem_hammingDisagreement _ _ _).1 hy (by rw [hp, hq, hx])
    · exact Or.inr h
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [Finset.card_compl, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective, Finset.card_univ] at h1
  have h2 : ((hammingDisagreement p' q').card : ℝ) ≤
      (hammingDisagreement p q).card + ((Fintype.card Y : ℝ) - Fintype.card X) := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast h1
  unfold hammingDistance
  rw [← add_div]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hXpos (Nat.cast_le.2 hle)).trans
    (div_le_div_of_nonneg_right h2 hXpos.le)

/-! ## Models with a transitive group -/

/-- An approximation of `B` that almost commutes, uniformly, with transitive permutation groups,
and permutations that almost implement `φ`. -/
structure TransitiveModel {B : Type} [Group B] (φ : B →* B) where
  /-- The finite sets. -/
  W : ℕ → FiniteModel
  card_pos : ∀ n, 0 < Fintype.card (W n)
  /-- The transitive groups. -/
  𝒯 : ∀ n, Subgroup (Equiv.Perm (W n))
  transitive : ∀ n x y, ∃ a ∈ 𝒯 n, a x = y
  /-- The approximation of `B`. -/
  σ : ∀ n, B → Equiv.Perm (W n)
  σ_mul : ∀ b c : B, Vanishing fun n ↦ hammingDistance (W n) (σ n (b * c)) (σ n b * σ n c)
  σ_ne : ∀ b : B, b ≠ 1 → ∀ᶠ n in atTop, 1 / 2 ≤ hammingDistance (W n) (σ n b) 1
  commutes : ∀ (b : B) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ a ∈ 𝒯 n,
    hammingDistance (W n) (a * σ n b) (σ n b * a) ≤ ε
  /-- The permutations that almost implement `φ`. -/
  τ : ∀ n, Equiv.Perm (W n)
  τ_σ : ∀ b : B, Vanishing fun n ↦
    hammingDistance (W n) (τ n * σ n b) (σ n (φ b) * τ n)

theorem hammingDistance_mul_le (Y : FiniteModel) (p p' q q' : Equiv.Perm Y) :
    hammingDistance Y (p * q) (p' * q') ≤ hammingDistance Y p p' + hammingDistance Y q q' := by
  have h := hammingDistance_triangle Y (p * q) (p * q') (p' * q')
  rw [hammingDistance_left_invariant, hammingDistance_right_invariant] at h
  linarith

/-- **From transitive groups to exact free models.** The exact representative of `b` is an element
of the centralizer of `𝒯 n` nearest to `σ n b`. -/
theorem TransitiveModel.nonempty_freeModel {B : Type} [Group B] {φ : B →* B}
    (M : TransitiveModel φ) : Nonempty (FreeModel φ) := by
  have hmin : ∀ n b, ∃ r ∈ Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n))),
      ∀ h ∈ Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n))),
        hammingDistance (M.W n) r (M.σ n b) ≤ hammingDistance (M.W n) h (M.σ n b) := by
    intro n b
    obtain ⟨r, hr⟩ := Finite.exists_min
      fun h : Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n))) ↦
        hammingDistance (M.W n) h (M.σ n b)
    exact ⟨r, r.2, fun h hh ↦ hr ⟨h, hh⟩⟩
  choose r hrmem hrmin using hmin
  have hclose : ∀ b, Vanishing fun n ↦ hammingDistance (M.W n) (r n b) (M.σ n b) := by
    intro b ε hε
    obtain ⟨δ, hδ, hδε, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ 1 / 4 :=
      ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num),
        (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (M.commutes b δ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have : Nonempty (M.W n) := Fintype.card_pos_iff.1 (M.card_pos n)
    have hW : (0 : ℝ) < Fintype.card (M.W n) := Nat.cast_pos.2 (M.card_pos n)
    have hfloor : (⌊δ * Fintype.card (M.W n)⌋₊ : ℝ) ≤ δ * Fintype.card (M.W n) :=
      Nat.floor_le (mul_nonneg hδ.le hW.le)
    have hquarter : δ * Fintype.card (M.W n) ≤ 1 / 4 * Fintype.card (M.W n) :=
      mul_le_mul_of_nonneg_right hδ4 hW.le
    obtain ⟨h, hh, hcount⟩ := exists_commuting (M.𝒯 n) (M.transitive n) (M.σ n b)
      (E := ⌊δ * Fintype.card (M.W n)⌋₊) (fun a ha ↦ by
        have h1 := hN n hn a ha
        unfold hammingDistance at h1
        rw [div_le_iff₀ hW] at h1
        have h2 : (Finset.univ.filter fun w ↦ M.σ n b (a w) ≠ a (M.σ n b w)) =
            hammingDisagreement (a * M.σ n b) (M.σ n b * a) := by
          ext w
          rw [Finset.mem_filter_univ, mem_hammingDisagreement]
          exact ne_comm
        rw [h2]
        exact Nat.le_floor h1) (by
        have h1 : (2 : ℝ) * ⌊δ * Fintype.card (M.W n)⌋₊ < Fintype.card (M.W n) := by linarith
        exact_mod_cast h1)
    have h1 : hammingDistance (M.W n) h (M.σ n b) ≤ δ := by
      unfold hammingDistance
      rw [div_le_iff₀ hW]
      exact ((Nat.cast_le (α := ℝ)).2 hcount).trans hfloor
    rw [abs_of_nonneg (hammingDistance_nonnegative _ _ _)]
    exact ((hrmin n b h hh).trans h1).trans_lt hδε
  have hfree : ∀ n, ∀ h ∈ Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n))),
      ∀ k ∈ Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n))),
        hammingDistance (M.W n) h k < 1 → h = k := by
    intro n h hh k hk hd
    by_contra hne
    have hU : hammingDisagreement h k = Finset.univ := by
      ext x
      rw [mem_hammingDisagreement]
      exact ⟨fun _ ↦ Finset.mem_univ x, fun _ hx ↦
        hne (eq_of_transitive (M.𝒯 n) (M.transitive n) hh hk hx)⟩
    have hW : (Fintype.card (M.W n) : ℝ) ≠ 0 := (Nat.cast_pos.2 (M.card_pos n)).ne'
    unfold hammingDistance at hd
    rw [hU, Finset.card_univ, div_self hW] at hd
    exact lt_irrefl _ hd
  refine ⟨{ W := M.W
            card_pos := M.card_pos
            H := fun n ↦ Subgroup.centralizer (M.𝒯 n : Set (Equiv.Perm (M.W n)))
            free := fun n h hh x hx ↦
              eq_of_transitive (M.𝒯 n) (M.transitive n) hh (Subgroup.one_mem _) hx
            r := r
            r_mem := hrmem
            r_mul := ?_
            r_ne := ?_
            τ := M.τ
            τ_r := ?_ }⟩
  · intro b c
    obtain ⟨N, hN⟩ :=
      (((hclose (b * c)).add (M.σ_mul b c)).add ((hclose b).add (hclose c))) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hfree n _ (hrmem n _) _ (Subgroup.mul_mem _ (hrmem n b) (hrmem n c)) ?_
    have h0 : hammingDistance (M.W n) (r n (b * c)) (M.σ n (b * c)) +
        hammingDistance (M.W n) (M.σ n (b * c)) (M.σ n b * M.σ n c) +
        (hammingDistance (M.W n) (r n b) (M.σ n b) +
          hammingDistance (M.W n) (r n c) (M.σ n c)) < 1 := lt_of_abs_lt (hN n hn)
    have h1 := hammingDistance_triangle (M.W n) (r n (b * c)) (M.σ n (b * c)) (r n b * r n c)
    have h2 := hammingDistance_triangle (M.W n) (M.σ n (b * c)) (M.σ n b * M.σ n c)
      (r n b * r n c)
    have h3 := hammingDistance_mul_le (M.W n) (r n b) (M.σ n b) (r n c) (M.σ n c)
    rw [hammingDistance_comm _ (r n b * r n c)] at h3
    linarith
  · intro b hb
    obtain ⟨N, hN⟩ := hclose b (1 / 2) (by norm_num)
    filter_upwards [M.σ_ne b hb, eventually_ge_atTop N] with n h1 hn h2
    have h3 : hammingDistance (M.W n) (r n b) (M.σ n b) < 1 / 2 := lt_of_abs_lt (hN n hn)
    rw [h2, hammingDistance_comm] at h3
    linarith
  · intro b
    refine Vanishing.squeeze (fun n ↦ hammingDistance_nonnegative _ _ _) (fun n ↦ ?_)
      (((hclose b).add (M.τ_σ b)).add (hclose (φ b)))
    have h1 := hammingDistance_triangle (M.W n) (M.τ n * r n b) (M.τ n * M.σ n b)
      (r n (φ b) * M.τ n)
    have h2 := hammingDistance_triangle (M.W n) (M.τ n * M.σ n b) (M.σ n (φ b) * M.τ n)
      (r n (φ b) * M.τ n)
    rw [hammingDistance_left_invariant] at h1
    rw [hammingDistance_right_invariant,
      hammingDistance_comm _ (M.σ n (φ b)) (r n (φ b))] at h2
    linarith

/-! ## From the centralizer model to transitive groups -/

/-- The permutations of `W` that are restrictions of elements of `𝒜`. -/
def restrictGroup {W Y : Type*} (ι : W → Y) (𝒜 : Subgroup (Equiv.Perm Y)) :
    Subgroup (Equiv.Perm W) where
  carrier := {q | ∃ a ∈ 𝒜, ∀ w, a (ι w) = ι (q w)}
  one_mem' := ⟨1, 𝒜.one_mem, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro p q ⟨a, ha, hp⟩ ⟨b, hb, hq⟩
    exact ⟨a * b, 𝒜.mul_mem ha hb, fun w ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hq, hp]⟩
  inv_mem' := by
    rintro q ⟨a, ha, hq⟩
    refine ⟨a⁻¹, 𝒜.inv_mem ha, fun w ↦ ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hq]
    exact congrArg ι (Equiv.Perm.eq_inv_iff_eq.1 rfl).symm

theorem mem_restrictGroup {W Y : Type*} {ι : W → Y} {𝒜 : Subgroup (Equiv.Perm Y)}
    {q : Equiv.Perm W} : q ∈ restrictGroup ι 𝒜 ↔ ∃ a ∈ 𝒜, ∀ w, a (ι w) = ι (q w) := Iff.rfl

/-- The restriction to an orbit is transitive. -/
theorem restrictGroup_transitive {W Y : Type*} [Finite W] {ι : W → Y}
    (hι : Function.Injective ι) (𝒜 : Subgroup (Equiv.Perm Y))
    (hinv : ∀ a ∈ 𝒜, ∀ w, ∃ w', a (ι w) = ι w') {y : Y} (horb : ∀ w, ∃ a ∈ 𝒜, a y = ι w)
    (w w' : W) : ∃ q ∈ restrictGroup ι 𝒜, q w = w' := by
  obtain ⟨a, ha, haw⟩ := horb w
  obtain ⟨b, hb, hbw⟩ := horb w'
  obtain ⟨q, hq⟩ := exists_isCut hι (b * a⁻¹)
  have hmem : b * a⁻¹ ∈ 𝒜 := 𝒜.mul_mem hb (𝒜.inv_mem ha)
  refine ⟨q, mem_restrictGroup.2 ⟨b * a⁻¹, hmem, fun u ↦ ?_⟩, hq w w' ?_⟩
  · obtain ⟨u', hu'⟩ := hinv _ hmem u
    rw [hq u u' hu']
    exact hu'
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 haw.symm, hbw]

/-- Alekseev and Thom, Lemma 2.8: one orbit fills almost everything, and everything can be cut to
it. -/
theorem nonempty_transitiveModel {B : Type} [Group B] (φ : B →* B) (A : SoficApproximation B)
    (t : ∀ n, Equiv.Perm (A.model n))
    (ht : ∀ b : B, Vanishing fun n ↦
      hammingDistance (A.model n) (t n * A.map n b) (A.map n (φ b) * t n))
    (S : Finset B) (ρ : ℕ → ℝ) (hρ0 : ∀ n, 0 ≤ ρ n) (herg : UniformlyErgodic A S ρ)
    (C : CentralizerModel A S ρ) : Nonempty (TransitiveModel φ) := by
  obtain ⟨N₀, hN₀⟩ := A.card_tendsToInfinity 1
  have hXpos : ∀ n, 0 < Fintype.card (A.model (n + N₀)) := fun n ↦ hN₀ _ (Nat.le_add_left _ _)
  have hXle : ∀ n, Fintype.card (A.model (n + N₀)) ≤ Fintype.card (C.A'.model (n + N₀)) :=
    fun n ↦ Fintype.card_le_of_injective _ (C.e (n + N₀)).injective
  have hYpos : ∀ n, 0 < Fintype.card (C.A'.model (n + N₀)) := fun n ↦
    (hXpos n).trans_le (hXle n)
  have hYne : ∀ n, Nonempty (C.A'.model (n + N₀)) := fun n ↦ Fintype.card_pos_iff.1 (hYpos n)
  -- the largest orbit
  choose y hy using fun n ↦ Finite.exists_max fun z : C.A'.model (n + N₀) ↦
    (Finset.univ.filter fun x ↦ C.e (n + N₀) x ∈ orbitSet (C.𝒜 (n + N₀)) z).card
  obtain ⟨W, ι, hι, hrange⟩ : ∃ (W : ℕ → FiniteModel) (ι : ∀ n, W n → C.A'.model (n + N₀)),
      (∀ n, Function.Injective (ι n)) ∧
        ∀ n z, z ∈ orbitSet (C.𝒜 (n + N₀)) (y n) ↔ ∃ w, ι n w = z :=
    ⟨fun n ↦ ⟨{z // z ∈ orbitSet (C.𝒜 (n + N₀)) (y n)}, inferInstance, inferInstance⟩,
      fun _ w ↦ w.1, fun _ _ _ h ↦ Subtype.ext h,
      fun _ z ↦ ⟨fun h ↦ ⟨⟨z, h⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩⟩
  have hcount : ∀ n, (Finset.univ.filter fun x ↦
      C.e (n + N₀) x ∈ orbitSet (C.𝒜 (n + N₀)) (y n)).card ≤ Fintype.card (W n) := by
    intro n
    calc (Finset.univ.filter fun x ↦
          C.e (n + N₀) x ∈ orbitSet (C.𝒜 (n + N₀)) (y n)).card
        ≤ (Finset.univ.image (ι n)).card := by
          refine Finset.card_le_card_of_injOn (C.e (n + N₀)) (fun x hx ↦ ?_)
            (C.e (n + N₀)).injective.injOn
          obtain ⟨w, hw⟩ := (hrange n _).1 ((Finset.mem_filter_univ x).1 (Finset.mem_coe.1 hx))
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨w, Finset.mem_univ w, hw⟩)
      _ = Fintype.card (W n) := by
          rw [Finset.card_image_of_injective _ (hι n), Finset.card_univ]
  have hshift : Tendsto (fun n ↦ n + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  -- the part of the large set outside the orbit is negligible
  have hgap : Vanishing fun n ↦ gap (C.A'.model (n + N₀)) (W n) := by
    intro ε hε
    obtain ⟨δ, hδ, hδε, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * δ ≤ ε ∧ δ ≤ 1 / 3 :=
      ⟨min (ε / 3) (1 / 3), lt_min (by linarith) (by norm_num),
        by linarith [min_le_left (ε / 3) (1 / 3)], min_le_right _ _⟩
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.1 (hshift.eventually (eventually_no_invariant hρ0 herg C hδ))
    obtain ⟨N₂, hN₂⟩ := (C.card_close.shift N₀) δ hδ
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨z, hz⟩ := exists_large_orbit (C.𝒜 (n + N₀)) (C.e (n + N₀)) hδ hδ3 (hXpos n)
      (hN₁ n ((le_max_left _ _).trans hn))
    have h1 : (1 - δ) * Fintype.card (A.model (n + N₀)) < Fintype.card (W n) :=
      hz.trans_le (Nat.cast_le.2 ((hy n z).trans (hcount n)))
    have hX : (0 : ℝ) < Fintype.card (A.model (n + N₀)) := Nat.cast_pos.2 (hXpos n)
    have hY : (0 : ℝ) < Fintype.card (C.A'.model (n + N₀)) := Nat.cast_pos.2 (hYpos n)
    have h2 : ((Fintype.card (C.A'.model (n + N₀)) : ℝ) - Fintype.card (A.model (n + N₀))) /
        Fintype.card (A.model (n + N₀)) < δ :=
      lt_of_abs_lt (hN₂ n ((le_max_right _ _).trans hn))
    rw [div_lt_iff₀ hX] at h2
    have h3 : (Fintype.card (A.model (n + N₀)) : ℝ) ≤ Fintype.card (C.A'.model (n + N₀)) :=
      Nat.cast_le.2 (hXle n)
    have h4 : δ * Fintype.card (A.model (n + N₀)) ≤ δ * Fintype.card (C.A'.model (n + N₀)) :=
      mul_le_mul_of_nonneg_left h3 hδ.le
    have h5 : 3 * δ * Fintype.card (C.A'.model (n + N₀)) ≤
        ε * Fintype.card (C.A'.model (n + N₀)) := mul_le_mul_of_nonneg_right hδε hY.le
    have h6 : 0 < δ * Fintype.card (C.A'.model (n + N₀)) := mul_pos hδ hY
    rw [abs_of_nonneg (gap_nonneg (hι n))]
    unfold gap
    rw [div_lt_iff₀ hY]
    linarith
  obtain ⟨N₁, hN₁⟩ := hgap (1 / 2) (by norm_num)
  have hhalf : ∀ n, N₁ ≤ n → gap (C.A'.model (n + N₀)) (W n) ≤ 1 / 2 := fun n hn ↦
    (lt_of_abs_lt (hN₁ n hn)).le
  -- distances after cutting
  have hcut : ∀ {p₁ p₂ q₁ q₂ : ∀ n, Equiv.Perm (C.A'.model (n + N₀))}
      {P₁ P₂ Q₁ Q₂ : ∀ n, Equiv.Perm (W n)}, (∀ n, IsCut (ι n) (p₁ n) (P₁ n)) →
      (∀ n, IsCut (ι n) (p₂ n) (P₂ n)) → (∀ n, IsCut (ι n) (q₁ n) (Q₁ n)) →
      (∀ n, IsCut (ι n) (q₂ n) (Q₂ n)) →
      (Vanishing fun n ↦ hammingDistance (C.A'.model (n + N₀)) (p₁ n * p₂ n) (q₁ n * q₂ n)) →
      Vanishing fun n ↦ hammingDistance (W n) (P₁ n * P₂ n) (Q₁ n * Q₂ n) := by
    intro p₁ p₂ q₁ q₂ P₁ P₂ Q₁ Q₂ h₁ h₂ h₃ h₄ h
    exact Vanishing.squeeze_eventually ((h.const_mul 2).add (hgap.const_mul 8)) N₁
      fun n hn ↦ ⟨hammingDistance_nonnegative _ _ _,
        hammingDistance_cut_le (hι n) (hYpos n) (hhalf n hn) (h₁ n) (h₂ n) (h₃ n) (h₄ n)⟩
  choose σ hσ using fun n b ↦ exists_isCut (hι n) (C.A'.map (n + N₀) b)
  choose τ hτ using fun n ↦ exists_isCut (hι n) ((t (n + N₀)).viaEmbedding (C.e (n + N₀)))
  have hinv : ∀ n, ∀ a ∈ C.𝒜 (n + N₀), ∀ w, ∃ w', a (ι n w) = ι n w' := by
    intro n a ha w
    obtain ⟨w', hw'⟩ := (hrange n _).1
      (apply_mem_orbitSet (C.𝒜 (n + N₀)) ha ((hrange n (ι n w)).2 ⟨w, rfl⟩))
    exact ⟨w', hw'.symm⟩
  refine ⟨{ W := W
            card_pos := fun n ↦ ?_
            𝒯 := fun n ↦ restrictGroup (ι n) (C.𝒜 (n + N₀))
            transitive := fun n ↦ restrictGroup_transitive (hι n) (C.𝒜 (n + N₀)) (hinv n)
              fun w ↦ (mem_orbitSet (C.𝒜 (n + N₀))).1 ((hrange n (ι n w)).2 ⟨w, rfl⟩)
            σ := σ
            σ_mul := fun b c ↦ ?_
            σ_ne := fun b hb ↦ ?_
            commutes := fun b ε hε ↦ ?_
            τ := τ
            τ_σ := fun b ↦ ?_ }⟩
  · obtain ⟨w, _⟩ := (hrange n (y n)).1
      ((mem_orbitSet (C.𝒜 (n + N₀))).2 ⟨1, (C.𝒜 (n + N₀)).one_mem, rfl⟩)
    exact Fintype.card_pos_iff.2 ⟨w⟩
  · have h1 : Vanishing fun n ↦ hammingDistance (C.A'.model (n + N₀))
        (C.A'.map (n + N₀) (b * c) * 1) (C.A'.map (n + N₀) b * C.A'.map (n + N₀) c) := by
      intro ε hε
      obtain ⟨N, hN⟩ := C.A'.asymptoticallyMultiplicative b c ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [abs_of_nonneg (hammingDistance_nonnegative _ _ _), mul_one]
      exact hN _ (hn.trans (Nat.le_add_right _ _))
    have h2 := hcut (p₁ := fun n ↦ C.A'.map (n + N₀) (b * c)) (p₂ := fun _ ↦ 1)
      (q₁ := fun n ↦ C.A'.map (n + N₀) b) (q₂ := fun n ↦ C.A'.map (n + N₀) c)
      (P₁ := fun n ↦ σ n (b * c)) (P₂ := fun _ ↦ 1) (Q₁ := fun n ↦ σ n b)
      (Q₂ := fun n ↦ σ n c) (fun n ↦ hσ n (b * c)) (fun n _ _ h ↦ hι n h) (fun n ↦ hσ n b)
      (fun n ↦ hσ n c) h1
    exact h2.congr fun n ↦ by simp only [mul_one]
  · obtain ⟨N₂, hN₂⟩ := C.A'.asymptoticallyFaithful b hb (1 / 8) (by norm_num)
    obtain ⟨N₃, hN₃⟩ := hgap (1 / 8) (by norm_num)
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂,
      eventually_ge_atTop N₃] with n hn₁ hn₂ hn₃
    have h1 := hN₂ (n + N₀) (hn₂.trans (Nat.le_add_right _ _))
    have h2 : gap (C.A'.model (n + N₀)) (W n) < 1 / 8 := lt_of_abs_lt (hN₃ n hn₃)
    have h3 := le_hammingDistance_cut (hι n) (hYpos n) (hhalf n hn₁) (hσ n b)
    linarith
  · obtain ⟨N₃, hN₃⟩ := hgap (ε / 16) (by linarith)
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₃,
      hshift.eventually (C.commutes b (ε / 4) (by linarith))] with n hn₁ hn₃ hcomm q hq
    obtain ⟨a, ha, haq⟩ := mem_restrictGroup.1 hq
    have hqcut : IsCut (ι n) a q := fun w w' h ↦ hι n ((haq w).symm.trans h)
    have h1 := hammingDistance_cut_le (hι n) (hYpos n) (hhalf n hn₁) hqcut (hσ n b) (hσ n b) hqcut
    have h2 : gap (C.A'.model (n + N₀)) (W n) < ε / 16 := lt_of_abs_lt (hN₃ n hn₃)
    have h3 := hcomm a ha
    linarith
  · refine hcut (p₁ := fun n ↦ (t (n + N₀)).viaEmbedding (C.e (n + N₀)))
      (p₂ := fun n ↦ C.A'.map (n + N₀) b) (q₁ := fun n ↦ C.A'.map (n + N₀) (φ b))
      (q₂ := fun n ↦ (t (n + N₀)).viaEmbedding (C.e (n + N₀))) hτ (fun n ↦ hσ n b)
      (fun n ↦ hσ n (φ b)) hτ ?_
    refine Vanishing.squeeze (fun n ↦ hammingDistance_nonnegative _ _ _) (fun n ↦ ?_)
      (((ht b).shift N₀).add (C.card_close.shift N₀))
    refine hammingDistance_extend_le (C.e (n + N₀)) (hXpos n) (fun x ↦ ?_) fun x ↦ ?_
    · change (t (n + N₀)).viaEmbedding (C.e (n + N₀))
          (C.A'.map (n + N₀) b (C.e (n + N₀) x)) =
        C.e (n + N₀) (t (n + N₀) (A.map (n + N₀) b x))
      rw [C.map_e, Equiv.Perm.viaEmbedding_apply]
    · change C.A'.map (n + N₀) (φ b)
          ((t (n + N₀)).viaEmbedding (C.e (n + N₀)) (C.e (n + N₀) x)) =
        C.e (n + N₀) (A.map (n + N₀) (φ b) (t (n + N₀) x))
      rw [Equiv.Perm.viaEmbedding_apply, C.map_e]

end FreeModels

/-- **Exact free models.** Let `A` be a sofic approximation of `B` whose centralizer is uniformly
ergodic and is given by finite permutation groups, and let the permutations `t n` almost implement
the endomorphism `φ`. Then `B` has exact free finite models on which `φ` is almost implemented. -/
theorem exists_freeModel {B : Type} [Group B] (φ : B →* B) (A : SoficApproximation B)
    (t : ∀ n, Equiv.Perm (A.model n))
    (ht : ∀ b : B, Vanishing fun n ↦
      hammingDistance (A.model n) (t n * A.map n b) (A.map n (φ b) * t n))
    (S : Finset B) (ρ : ℕ → ℝ) (hρ0 : ∀ n, 0 ≤ ρ n) (herg : UniformlyErgodic A S ρ)
    (C : CentralizerModel A S ρ) : Nonempty (FreeModel φ) := by
  obtain ⟨M⟩ := FreeModels.nonempty_transitiveModel φ A t ht S ρ hρ0 herg C
  exact M.nonempty_freeModel

end KerrLi

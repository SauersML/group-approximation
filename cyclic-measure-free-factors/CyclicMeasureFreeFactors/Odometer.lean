/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A 2-adic integer for every right coset of a cyclic subgroup

Let `g` be an element of infinite order in a countable group `Γ`. The group acts on the compact group
`⟨g⟩\Γ → ℤ_[2]` and preserves the Haar measure, and there is a function `o` with values in `ℤ_[2]` on this
space such that

* `o (g ^ i • x) = o x + i`;
* for elements `z₁, …, z_n` of different right cosets of `⟨g⟩` the numbers `o (z_j • x)` are independent
  and have the Haar measure as distribution.

Only the residues of `o` modulo the powers of `2` are used later. They are the data of an `Odometer`, and the
second property is `Odometer.IsUniform`. The theorem is `exists_odometer`. The action is free almost
everywhere, `Odometer.ae_free`.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open MeasureTheory

universe u

/-- The residues `res m x` modulo `2 ^ m` of a function with values in the 2-adic integers that grows by `1`
under `g`. -/
structure Odometer {Γ : Type*} [Group Γ] (g : Γ) (X : Type*) [MulAction Γ X] where
  /-- the residue modulo `2 ^ m` -/
  res : ℕ → X → ℕ
  res_lt : ∀ m x, res m x < 2 ^ m
  res_smul : ∀ (m : ℕ) (i : ℤ) (x : X), (res m (g ^ i • x) : ℤ) = (res m x + i) % 2 ^ m
  res_mod : ∀ {m m' : ℕ}, m ≤ m' → ∀ x, res m' x % 2 ^ m = res m x

/-- The residues at the points `z i j • x` are independent and uniform if the elements `z i j` lie in
different right cosets of `⟨g⟩`. (The index has two parts for convenience only.) -/
def Odometer.IsUniform {Γ : Type*} [Group Γ] {g : Γ} {X : Type*} [MulAction Γ X] [MeasurableSpace X]
    (O : Odometer g X) (μ : Measure X) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (z : I → J → Γ),
    (∀ i j i' j', z i j * (z i' j')⁻¹ ∈ Subgroup.zpowers g → i = i' ∧ j = j') →
    ∀ (m : ℕ) (E : Finset (I → J → ℕ)), (∀ h ∈ E, ∀ i j, h i j < 2 ^ m) →
      μ.real {x | (fun i j => O.res m (z i j • x)) ∈ E} =
        E.card / ((2 ^ m : ℝ) ^ Fintype.card J) ^ Fintype.card I

/-- An equivariant map onto a finite group is uniformly distributed. -/
theorem real_preimage_eq {G H : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [AddGroup H] [Fintype H]
    (F Φ : G → H) (hF : Function.Surjective F) (hΦ : ∀ a b, Φ (a + b) = F a + Φ b)
    (hm : ∀ h, MeasurableSet (Φ ⁻¹' {h})) (E : Finset H) :
    μ.real (Φ ⁻¹' (E : Set H)) = E.card / Fintype.card H := by
  have h1 : ∀ h h' : H, μ (Φ ⁻¹' {h}) = μ (Φ ⁻¹' {h'}) := by
    intro h h'
    obtain ⟨a, ha⟩ := hF (h' - h)
    have h2 : (fun b => a + b) ⁻¹' (Φ ⁻¹' {h'}) = Φ ⁻¹' {h} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hΦ, ha]
      constructor
      · intro h3
        exact add_left_cancel (h3.trans (sub_add_cancel h' h).symm)
      · intro h3
        rw [h3, sub_add_cancel]
    rw [← h2, measure_preimage_add]
  have h3 : ∀ s : Finset H, μ (Φ ⁻¹' (s : Set H)) = s.card * μ (Φ ⁻¹' {0}) := by
    intro s
    rw [← sum_measure_preimage_singleton s fun y _ => hm y, Finset.sum_congr rfl fun y _ => h1 y 0,
      Finset.sum_const, nsmul_eq_mul]
  have h6 : ∀ s : Finset H, μ.real (Φ ⁻¹' (s : Set H)) = s.card * μ.real (Φ ⁻¹' {0}) := by
    intro s
    rw [measureReal_def, measureReal_def, h3, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h5 := h6 Finset.univ
  rw [Finset.coe_univ, Set.preimage_univ, probReal_univ, Finset.card_univ] at h5
  have h7 : (Fintype.card H : ℝ) ≠ 0 := fun h => by
    rw [h, zero_mul] at h5
    exact one_ne_zero h5
  rw [h6, eq_div_iff h7, mul_assoc, mul_comm (μ.real _), ← h5, mul_one]

section Cosets

variable {Γ : Type u} [Group Γ] (g : Γ)

/-- The right cosets of `⟨g⟩`. -/
abbrev RightCosets : Type u := Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))

/-- The right coset of an element. -/
def coset (z : Γ) : RightCosets g := Quotient.mk _ z

theorem coset_eq_iff {z w : Γ} : coset g z = coset g w ↔ w * z⁻¹ ∈ Subgroup.zpowers g :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

theorem coset_out (c : RightCosets g) : coset g c.out = c := Quotient.out_eq c

theorem exists_exponent (z : Γ) : ∃ n : ℤ, g ^ n * (coset g z).out = z := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 ((coset_eq_iff g).1 (coset_out g (coset g z)))
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

/-- The exponent `n` in `z = g ^ n * w`, where `w` is the representative of the right coset of `z`. -/
noncomputable def exponent (z : Γ) : ℤ := (exists_exponent g z).choose

theorem exponent_spec (z : Γ) : g ^ exponent g z * (coset g z).out = z :=
  (exists_exponent g z).choose_spec

theorem coset_zpow_mul (i : ℤ) (z : Γ) : coset g (g ^ i * z) = coset g z := by
  refine (coset_eq_iff g).2 (Subgroup.mem_zpowers_iff.2 ⟨-i, ?_⟩)
  rw [mul_inv_rev, mul_inv_cancel_left, zpow_neg]

variable (hg : ∀ n : ℤ, g ^ n = 1 → n = 0)

include hg

theorem exponent_zpow_mul (i : ℤ) (z : Γ) : exponent g (g ^ i * z) = i + exponent g z := by
  have h1 := exponent_spec g (g ^ i * z)
  rw [coset_zpow_mul] at h1
  have h2 : g ^ (i + exponent g z) * (coset g z).out = g ^ i * z := by
    rw [zpow_add, mul_assoc, exponent_spec]
  have h3 : g ^ exponent g (g ^ i * z) = g ^ (i + exponent g z) := mul_right_cancel (h1.trans h2.symm)
  have h4 := hg (exponent g (g ^ i * z) - (i + exponent g z)) (by rw [zpow_sub, h3, mul_inv_cancel])
  omega

theorem exponent_out (c : RightCosets g) : exponent g c.out = 0 := by
  have h := exponent_spec g c.out
  rw [coset_out] at h
  exact hg _ (mul_right_cancel (h.trans (one_mul _).symm))

omit hg

/-- The value at `z` of a point `ω` of the space. -/
noncomputable def ev (z : Γ) (ω : RightCosets g → ℤ_[2]) : ℤ_[2] := ω (coset g z) + (exponent g z : ℤ_[2])

/-- The action of the group on the space. -/
noncomputable def move (γ : Γ) (ω : RightCosets g → ℤ_[2]) : RightCosets g → ℤ_[2] :=
  fun c => ev g (c.out * γ) ω

include hg

theorem ev_zpow_mul (i : ℤ) (z : Γ) (ω : RightCosets g → ℤ_[2]) :
    ev g (g ^ i * z) ω = ev g z ω + i := by
  rw [ev, ev, coset_zpow_mul, exponent_zpow_mul g hg, Int.cast_add]
  ring

theorem ev_move (z γ : Γ) (ω : RightCosets g → ℤ_[2]) : ev g z (move g γ ω) = ev g (z * γ) ω := by
  have h : z * γ = g ^ exponent g z * ((coset g z).out * γ) := by rw [← mul_assoc, exponent_spec]
  rw [h, ev_zpow_mul g hg]
  rfl

/-- The action of the group on the space. -/
@[reducible]
noncomputable def moveAction : MulAction Γ (RightCosets g → ℤ_[2]) where
  smul := move g
  one_smul ω := by
    funext c
    show ev g (c.out * 1) ω = ω c
    rw [mul_one, ev, exponent_out g hg, coset_out, Int.cast_zero, add_zero]
  mul_smul a b ω := by
    funext c
    show ev g (c.out * (a * b)) ω = ev g (c.out * a) (move g b ω)
    rw [ev_move g hg, mul_assoc]

/-- The residues of the value at `1`. -/
noncomputable def odometer : @Odometer Γ _ g (RightCosets g → ℤ_[2]) (moveAction g hg) :=
  letI := moveAction g hg
  { res := fun m ω => (PadicInt.toZModPow m (ev g 1 ω)).val
    res_lt := fun m ω => ZMod.val_lt _
    res_smul := by
      intro m i ω
      have h1 : ev g 1 (move g (g ^ i) ω) = ev g 1 ω + i := by
        rw [ev_move g hg, one_mul, ← mul_one (g ^ i), ev_zpow_mul g hg]
      have h2 : PadicInt.toZModPow m (ev g 1 ω) + (i : ZMod (2 ^ m)) =
          ((((PadicInt.toZModPow m (ev g 1 ω)).val : ℤ) + i : ℤ) : ZMod (2 ^ m)) := by
        rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      show ((PadicInt.toZModPow m (ev g 1 (move g (g ^ i) ω))).val : ℤ) = _
      rw [h1, map_add, map_intCast, h2, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat]
    res_mod := by
      intro m m' h ω
      show (PadicInt.toZModPow m' (ev g 1 ω)).val % 2 ^ m = (PadicInt.toZModPow m (ev g 1 ω)).val
      rw [← PadicInt.cast_toZModPow m m' h (ev g 1 ω), ← ZMod.natCast_val, ZMod.val_natCast] }

theorem odometer_res_smul (m : ℕ) (z : Γ) (ω : RightCosets g → ℤ_[2]) :
    @Odometer.res Γ _ g _ (moveAction g hg) (odometer g hg) m (move g z ω) =
      (PadicInt.toZModPow m (ev g z ω)).val := by
  show (PadicInt.toZModPow m (ev g 1 (move g z ω))).val = _
  rw [ev_move g hg, one_mul]

omit hg

theorem coset_mul_injective (γ : Γ) :
    Function.Injective fun c : RightCosets g => coset g (c.out * γ) := by
  intro c c' h
  have h1 := (coset_eq_iff g).1 h
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at h1
  have h2 := (coset_eq_iff g).2 h1
  rwa [coset_out, coset_out] at h2

noncomputable section Haar

local instance : MeasurableSpace ℤ_[2] := borel _

local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The residue classes modulo `2 ^ m` are closed. -/
theorem measurableSet_residue (m : ℕ) (c : ZMod (2 ^ m)) :
    MeasurableSet {a : ℤ_[2] | PadicInt.toZModPow m a = c} := by
  obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) m) c
  have h : {a : ℤ_[2] | PadicInt.toZModPow m a = PadicInt.toZModPow m b} =
      {a : ℤ_[2] | ‖a - b‖ ≤ ((2 : ℕ) : ℝ) ^ (-m : ℤ)} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [h]
  exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

theorem measurable_ev (z : Γ) : Measurable (ev g z) :=
  (measurable_pi_apply (coset g z)).add_const _

variable [Countable Γ]

/-- The Haar measure of the space. -/
def haar : Measure (RightCosets g → ℤ_[2]) := Measure.addHaarMeasure ⊤

instance : (haar g).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

instance : IsProbabilityMeasure (haar g) := by
  refine ⟨?_⟩
  have h := Measure.addHaarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (RightCosets g → ℤ_[2])))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

/-- The permutation of the coordinates in the action. -/
def permute (γ : Γ) : (RightCosets g → ℤ_[2]) →+ (RightCosets g → ℤ_[2]) where
  toFun ω c := ω (coset g (c.out * γ))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem measurePreserving_move (γ : Γ) : MeasurePreserving (move g γ) (haar g) (haar g) := by
  have h1 : MeasurePreserving (permute g γ) (haar g) (haar g) :=
    AddMonoidHom.measurePreserving (continuous_pi fun c => continuous_apply _)
      (coset_mul_injective g γ).surjective_comp_right rfl
  have h2 := (measurePreserving_add_left (haar g)
    (fun c : RightCosets g => (exponent g (c.out * γ) : ℤ_[2]))).comp h1
  have h3 : move g γ = (fun ω => (fun c : RightCosets g => (exponent g (c.out * γ) : ℤ_[2])) + ω) ∘
      permute g γ := by
    funext ω c
    exact add_comm _ _
  rw [h3]
  exact h2

theorem isUniform_odometer (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) :
    letI := moveAction g hg
    (odometer g hg).IsUniform (haar g) := by
  letI := moveAction g hg
  intro I J _ _ z hz m E hE
  classical
  let F : (RightCosets g → ℤ_[2]) → I → J → ZMod (2 ^ m) :=
    fun ω i j => PadicInt.toZModPow m (ω (coset g (z i j)))
  let Φ : (RightCosets g → ℤ_[2]) → I → J → ZMod (2 ^ m) :=
    fun ω i j => PadicInt.toZModPow m (ev g (z i j) ω)
  have hF : Function.Surjective F := by
    intro h
    have hb : ∀ p : I × J, ∃ b : ℤ_[2], PadicInt.toZModPow m b = h p.1 p.2 := fun p =>
      ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) m) _
    choose b hb using hb
    have hinj : Function.Injective fun p : I × J => coset g (z p.1 p.2) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ e
      obtain ⟨h1, h2⟩ := hz i' j' i j ((coset_eq_iff g).1 e)
      exact Prod.ext h1.symm h2.symm
    refine ⟨Function.extend (fun p : I × J => coset g (z p.1 p.2)) b 0, ?_⟩
    funext i j
    have h1 := hinj.extend_apply b 0 (i, j)
    show PadicInt.toZModPow m (Function.extend (fun p : I × J => coset g (z p.1 p.2)) b 0
      (coset g (z i j))) = h i j
    exact (congrArg (PadicInt.toZModPow m) h1).trans (hb (i, j))
  have hΦ : ∀ a b, Φ (a + b) = F a + Φ b := by
    intro a b
    funext i j
    show PadicInt.toZModPow m (a (coset g (z i j)) + b (coset g (z i j)) + _) =
      PadicInt.toZModPow m (a (coset g (z i j))) + PadicInt.toZModPow m (b (coset g (z i j)) + _)
    rw [← map_add, add_assoc]
  have hm : ∀ h, MeasurableSet (Φ ⁻¹' {h}) := by
    intro h
    have h1 : Φ ⁻¹' {h} = ⋂ i, ⋂ j, ev g (z i j) ⁻¹' {a | PadicInt.toZModPow m a = h i j} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun e i j => congrFun (congrFun e i) j, fun e => funext fun i => funext fun j => e i j⟩
    rw [h1]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurable_ev g _ (measurableSet_residue m _)
  let ι : (I → J → ℕ) → I → J → ZMod (2 ^ m) := fun h i j => (h i j : ZMod (2 ^ m))
  have hι : ∀ h ∈ E, ∀ i j, (ι h i j).val = h i j := by
    intro h hh i j
    show ((h i j : ZMod (2 ^ m))).val = h i j
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hE h hh i j)]
  have hcard : (E.image ι).card = E.card := by
    refine Finset.card_image_of_injOn fun h hh h' hh' e => ?_
    funext i j
    rw [← hι h hh i j, ← hι h' hh' i j]
    exact congrArg ZMod.val (congrFun (congrFun e i) j)
  have hset : {ω | (fun i j => (odometer g hg).res m (z i j • ω)) ∈ E} =
      Φ ⁻¹' ((E.image ι : Finset (I → J → ZMod (2 ^ m))) : Set (I → J → ZMod (2 ^ m))) := by
    ext ω
    have hres : ∀ i j, (odometer g hg).res m (z i j • ω) = (Φ ω i j).val := fun i j =>
      odometer_res_smul g hg m (z i j) ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      funext i j
      show (((odometer g hg).res m (z i j • ω) : ℕ) : ZMod (2 ^ m)) = Φ ω i j
      rw [hres, ZMod.natCast_zmod_val]
    · rintro ⟨h, hh, e⟩
      have h1 : (fun i j => (odometer g hg).res m (z i j • ω)) = h := by
        funext i j
        rw [hres, ← e, hι h hh]
      rw [h1]
      exact hh
  rw [hset, real_preimage_eq (haar g) F Φ hF hΦ hm, hcard, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

omit [Countable Γ] in
theorem measurable_odometer (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) (m : ℕ) :
    Measurable (@Odometer.res Γ _ g _ (moveAction g hg) (odometer g hg) m) := by
  refine measurable_to_countable' fun n => ?_
  have h : (@Odometer.res Γ _ g _ (moveAction g hg) (odometer g hg) m) ⁻¹' {n} =
      ⋃ c : ZMod (2 ^ m), ⋃ _ : c.val = n, ev g 1 ⁻¹' {a | PadicInt.toZModPow m a = c} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨c, h1, h2⟩ => by rw [← h1, ← h2]; rfl⟩
  rw [h]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
    measurable_ev g _ (measurableSet_residue m c)

end Haar

end Cosets

/-- **The space of 2-adic integers on the right cosets.** -/
theorem exists_odometer (Γ : Type u) [Group Γ] [Countable Γ] (g : Γ) (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (_ : MulAction Γ X) (O : Odometer g X),
      (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧ (∀ m, Measurable (O.res m)) ∧
        O.IsUniform μ := by
  letI : MeasurableSpace ℤ_[2] := borel _
  haveI : BorelSpace ℤ_[2] := ⟨rfl⟩
  letI := moveAction g hg
  exact ⟨RightCosets g → ℤ_[2], inferInstance, inferInstance, haar g, inferInstance, inferInstance,
    odometer g hg, measurePreserving_move g, measurable_odometer g hg, isUniform_odometer g hg⟩

/-- The action is free almost everywhere. -/
theorem Odometer.ae_free {Γ : Type*} [Group Γ] [Countable Γ] {g : Γ} {X : Type*} [MulAction Γ X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (O : Odometer g X)
    (hU : O.IsUniform μ) : ∀ᵐ x ∂μ, ∀ γ : Γ, γ • x = x → γ = 1 := by
  refine ae_all_iff.2 fun γ => ?_
  by_cases hγ : γ ∈ Subgroup.zpowers g
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    refine Filter.Eventually.of_forall fun x hx => ?_
    have h1 := O.res_smul i.natAbs i x
    rw [hx] at h1
    have h2 : (2 : ℤ) ^ i.natAbs ∣ i := by
      have h3 := Int.mul_ediv_add_emod ((O.res i.natAbs x : ℤ) + i) (2 ^ i.natAbs)
      rw [← h1] at h3
      exact ⟨((O.res i.natAbs x : ℤ) + i) / 2 ^ i.natAbs, by linarith⟩
    have h4 : i.natAbs < 2 ^ i.natAbs := Nat.lt_two_pow_self
    have h5 : |i| < (2 : ℤ) ^ i.natAbs := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h4
    rw [Int.eq_zero_of_abs_lt_dvd h2 h5, zpow_zero]
  · -- the residues at `x` and at `γ • x` are independent
    have hz : ∀ (i : Bool) (j : Unit) (i' : Bool) (j' : Unit),
        (fun (i : Bool) (_ : Unit) => if i then γ else 1) i j *
          ((fun (i : Bool) (_ : Unit) => if i then γ else 1) i' j')⁻¹ ∈ Subgroup.zpowers g →
            i = i' ∧ j = j' := by
      rintro (_ | _) _ (_ | _) _ h
      · exact ⟨rfl, rfl⟩
      · refine absurd ?_ hγ
        have h' := inv_mem h
        simpa using h'
      · refine absurd ?_ hγ
        simpa using h
      · exact ⟨rfl, rfl⟩
    have hle : ∀ m : ℕ, μ.real {x | γ • x = x} ≤ (1 / 2 : ℝ) ^ m := by
      intro m
      have hsub : {x : X | γ • x = x} ⊆ ⋃ a ∈ Finset.range (2 ^ m),
          {x | (fun (i : Bool) (_ : Unit) => O.res m ((if i then γ else 1) • x)) ∈
            ({fun _ _ => a} : Finset (Bool → Unit → ℕ))} := by
        intro x hx
        have hx' : γ • x = x := hx
        refine Set.mem_iUnion₂.2 ⟨O.res m x, Finset.mem_range.2 (O.res_lt m x), ?_⟩
        rw [Set.mem_ofPred_eq, Finset.mem_singleton]
        funext i _
        cases i
        · simp
        · simp [hx']
      have hone : ∀ a ∈ Finset.range (2 ^ m), μ.real
          {x | (fun (i : Bool) (_ : Unit) => O.res m ((if i then γ else 1) • x)) ∈
            ({fun _ _ => a} : Finset (Bool → Unit → ℕ))} = 1 / ((2 : ℝ) ^ m * 2 ^ m) := by
        intro a ha
        have h := hU Bool Unit (fun i _ => if i then γ else 1) hz m {fun _ _ => a} (by
          intro h hh i j
          rw [Finset.mem_singleton] at hh
          rw [hh]
          exact Finset.mem_range.1 ha)
        rw [h, Finset.card_singleton, Fintype.card_unit, Fintype.card_bool, pow_one, sq, Nat.cast_one]
      calc μ.real {x | γ • x = x} ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ _ := measureReal_biUnion_finset_le _ _
        _ = (2 ^ m : ℝ) * (1 / ((2 : ℝ) ^ m * 2 ^ m)) := by
          rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
        _ = (1 / 2 : ℝ) ^ m := by
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          rw [one_div_pow]
          field_simp
    have h0 : μ.real {x | γ • x = x} ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hle
    have h1 : μ {x | γ • x = x} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h1
    rw [Set.mem_ofPred_eq, Classical.not_imp] at hx
    exact hx.1

end CyclicMeasureFreeFactors

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Contradiction
public import SoficSectionConjecture.Library.Kazhdan.KazhdanFiniteGeneration

/-!
# Unrolling the clock

A model of a group which carries a compact central clock gives finite data of the following kind,
`CocycleModel`: a finite set `V` on which finitely many elements of a countable group `E` act
partially, and for each of them a cocycle with values in the clock `K`, an abelian group, in which
the central element `z ∈ E` acts as an element `ζ` of infinite order.

The clock `K` itself has no useful finite pictures here. But the rational numbers are a divisible
group, so there is a homomorphism `K → ℚ` which sends `ζ` to `1` (`exists_rational_hom`). It turns
the cocycle into one with rational values. These have a common denominator `m`, so the cocycle lifts
to finite cyclic clocks `ℤ/(2mM)` of any length we like, in which `z` moves the hand by `m`. The
result (`exists_clockModel`) is a finite permutation model of `E` in which `z` commutes with
everything, `z^M` exchanges the first half of the clock and the second half, and very few points are
moved from one half to the other when `M` is large.

If `E` is infinite and has property (T), this is impossible by `false_of_halves`
(`false_of_cocycleModels`).
-/

@[expose] public noncomputable section

namespace SoficSectionConjecture

open GroupApproximation
open scoped BigOperators

/-! ### A rational linear function on the clock -/

/-- An element `ζ` of infinite order in an abelian group is sent to `1` by a homomorphism to `ℚ`. -/
theorem exists_rational_hom {K : Type*} [CommGroup K] (ζ : K) (hζ : ∀ j : ℤ, ζ ^ j = 1 → j = 0) :
    ∃ l : K → ℚ, (∀ a b, l (a * b) = l a + l b) ∧ ∀ j : ℤ, l (ζ ^ j) = j := by
  let f : ℤ →+ Additive K := zmultiplesHom (Additive K) (Additive.ofMul ζ)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro j hj
    refine hζ j ?_
    have h1 : j • Additive.ofMul ζ = 0 := hj
    rw [← ofMul_zpow] at h1
    exact ofMul_eq_zero.mp h1
  obtain ⟨l, hl⟩ := (Module.Baer.of_isDivisibleBy ℚ).extension_property_addMonoidHom f hf
    (Int.castAddHom ℚ)
  refine ⟨fun a ↦ l (Additive.ofMul a), fun a b ↦ ?_, fun j ↦ ?_⟩
  · change l (Additive.ofMul (a * b)) = l (Additive.ofMul a) + l (Additive.ofMul b)
    rw [ofMul_mul, map_add]
  · change l (Additive.ofMul (ζ ^ j)) = j
    have h1 := DFunLike.congr_fun hl j
    have h2 : f j = Additive.ofMul (ζ ^ j) := by
      rw [ofMul_zpow]
      rfl
    rw [AddMonoidHom.comp_apply, h2] at h1
    exact h1

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_common_denominator {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i ∈ s, ∃ b : ℤ, (b : ℚ) = m * q i := by
  classical
  refine ⟨∏ i ∈ s, (q i).den, Finset.prod_pos fun i _ ↦ (q i).den_pos, fun i hi ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) hi
  refine ⟨k * (q i).num, ?_⟩
  rw [hk]
  push_cast
  have h1 : ((q i).num : ℚ) = q i * (q i).den := (Rat.mul_den_eq_num (q i)).symm
  rw [h1]
  ring

/-! ### Halves of a cyclic clock -/

section Halves

variable {k : ℕ} [NeZero (2 * k)]

/-- The first half of a clock with `2k` positions. -/
def firstHalf (k : ℕ) (l : ZMod (2 * k)) : Prop := l.val < k

instance : DecidablePred (firstHalf k) := fun l ↦ inferInstanceAs (Decidable (l.val < k))

theorem firstHalf_add_half (l : ZMod (2 * k)) :
    firstHalf k (l + ((k : ℕ) : ZMod (2 * k))) ↔ ¬firstHalf k l := by
  have hk : 0 < 2 * k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hl := ZMod.val_lt l
  unfold firstHalf
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < 2 * k)]
  by_cases h : l.val < k
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The number of positions which a rotation by `b` moves from one half to the other. -/
noncomputable def crossCount (k : ℕ) [NeZero (2 * k)] (b : ZMod (2 * k)) : ℕ :=
  (Finset.univ.filter fun l : ZMod (2 * k) ↦ ¬(firstHalf k l ↔ firstHalf k (l + b))).card

theorem crossCount_zero : crossCount k 0 = 0 := by
  simp [crossCount]

theorem crossCount_add_le (a b : ZMod (2 * k)) :
    crossCount k (a + b) ≤ crossCount k a + crossCount k b := by
  have h1 := card_filter_le_add (Finset.univ : Finset (ZMod (2 * k)))
    (fun l ↦ ¬(firstHalf k l ↔ firstHalf k (l + (a + b))))
    (fun l ↦ ¬(firstHalf k l ↔ firstHalf k (l + a)))
    (fun l ↦ ¬(firstHalf k (l + a) ↔ firstHalf k (l + a + b))) (fun l _ hl ↦ by
      have hl' : ¬(firstHalf k l ↔ firstHalf k (l + (a + b))) := hl
      rw [← add_assoc] at hl'
      change ¬(firstHalf k l ↔ firstHalf k (l + a)) ∨
        ¬(firstHalf k (l + a) ↔ firstHalf k (l + a + b))
      tauto)
  have h2 := card_filter_le_of_injective (Finset.univ : Finset (ZMod (2 * k)))
    (Finset.univ : Finset (ZMod (2 * k)))
    (fun l ↦ ¬(firstHalf k (l + a) ↔ firstHalf k (l + a + b)))
    (fun l ↦ ¬(firstHalf k l ↔ firstHalf k (l + b))) (fun l ↦ l + a) (add_left_injective a)
    (fun l _ hl ↦ ⟨Finset.mem_univ _, hl⟩)
  have h3 := h1.trans (add_le_add le_rfl h2)
  unfold crossCount
  exact_mod_cast h3

theorem crossCount_neg_le (b : ZMod (2 * k)) : crossCount k (-b) ≤ crossCount k b := by
  have h2 := card_filter_le_of_injective (Finset.univ : Finset (ZMod (2 * k)))
    (Finset.univ : Finset (ZMod (2 * k)))
    (fun l ↦ ¬(firstHalf k l ↔ firstHalf k (l + -b)))
    (fun l ↦ ¬(firstHalf k l ↔ firstHalf k (l + b))) (fun l ↦ l + -b) (add_left_injective (-b))
    (fun l _ hl ↦ ⟨Finset.mem_univ _, by
      have hl' : ¬(firstHalf k l ↔ firstHalf k (l + -b)) := hl
      change ¬(firstHalf k (l + -b) ↔ firstHalf k (l + -b + b))
      rw [neg_add_cancel_right]
      tauto⟩)
  unfold crossCount
  exact_mod_cast h2

theorem crossCount_one_le : crossCount k 1 ≤ 2 := by
  have hk : 0 < 2 * k := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : crossCount k 1 ≤ ({k - 1, 2 * k - 1} : Finset ℕ).card := by
    unfold crossCount
    refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective _).injOn
    intro l hl
    have hl' := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    have hlt := ZMod.val_lt l
    unfold firstHalf at hl'
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)] at hl'
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : l.val + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt h] at hl'
      left
      omega
    · right
      omega
  exact h1.trans Finset.card_le_two

theorem crossCount_natCast_le (b : ℕ) : crossCount k (b : ZMod (2 * k)) ≤ 2 * b := by
  induction b with
  | zero => simp [crossCount_zero]
  | succ b ih =>
    rw [Nat.cast_succ]
    have h1 := crossCount_add_le (k := k) (b : ZMod (2 * k)) 1
    have h2 := crossCount_one_le (k := k)
    omega

theorem crossCount_intCast_le (b : ℤ) : crossCount k (b : ZMod (2 * k)) ≤ 2 * b.natAbs := by
  rcases Int.natAbs_eq b with hb | hb
  · have h1 := crossCount_natCast_le (k := k) b.natAbs
    have h2 : ((b : ℤ) : ZMod (2 * k)) = ((b.natAbs : ℕ) : ZMod (2 * k)) := by
      conv_lhs => rw [hb]
      simp
    rw [h2]
    exact h1
  · have h1 := crossCount_natCast_le (k := k) b.natAbs
    have h2 : ((b : ℤ) : ZMod (2 * k)) = -((b.natAbs : ℕ) : ZMod (2 * k)) := by
      conv_lhs => rw [hb]
      simp
    rw [h2]
    exact (crossCount_neg_le _).trans h1

end Halves

/-! ### The data -/

variable {E : Type} [Group E]

/-- Finitely many elements `g ∈ T` of `E` act partially on a finite set `V`: at the points of
`D g`, all but a proportion `ε`, the map `v ↦ g v` is defined, and it is injective there. The
cocycle `κ` takes its values in an abelian group `K`. The central element `z` fixes every point, and
its cocycle is the element `ζ` of `K`; no element outside `⟨z⟩` fixes a point. -/
structure CocycleModel (z : E) {K : Type*} [CommGroup K] (ζ : K) (T : Finset E) (ε : ℝ) where
  /-- The points. -/
  V : Type
  [fintype : Fintype V]
  [decidableEq : DecidableEq V]
  [nonempty : Nonempty V]
  /-- The points at which `g` acts. -/
  D : E → Finset V
  /-- The partial action. -/
  act : E → V → V
  /-- The cocycle. -/
  κ : E → V → K
  bad : ∀ g ∈ T, ((Finset.univ.filter fun v ↦ v ∉ D g).card : ℝ) ≤ ε * Fintype.card V
  inj : ∀ g ∈ T, ∀ v ∈ D g, ∀ w ∈ D g, act g v = act g w → v = w
  mul : ∀ g ∈ T, ∀ h ∈ T, g * h ∈ T → ∀ v ∈ D h, act h v ∈ D g → v ∈ D (g * h) →
    act (g * h) v = act g (act h v) ∧ κ (g * h) v = κ h v * κ g (act h v)
  central : ∀ j : ℤ, z ^ j ∈ T → ∀ v, v ∈ D (z ^ j) ∧ act (z ^ j) v = v ∧ κ (z ^ j) v = ζ ^ j
  free : ∀ g ∈ T, g ∉ Subgroup.zpowers z → ∀ v ∈ D g, act g v ≠ v

attribute [instance] CocycleModel.fintype CocycleModel.decidableEq CocycleModel.nonempty

/-- A finite permutation model of `E`, accurate to `ε` on `F`, with a set `H` as in
`false_of_halves`. -/
structure ClockModel (z : E) (F : Finset E) (ε : ℝ) where
  /-- The points. -/
  Y : FiniteModel
  /-- The permutations. -/
  map : E → Equiv.Perm Y
  /-- The first half of the clock. -/
  H : Finset Y
  /-- The power of `z` which exchanges the two halves. -/
  M : ℕ
  card_ge : 1 / ε ≤ Fintype.card Y
  mult : ∀ g ∈ F, ∀ h ∈ F, hammingDistance Y (map (g * h)) (map g * map h) ≤ ε
  free : ∀ g ∈ F, g ≠ 1 → 1 - ε ≤ hammingDistance Y (map g) 1
  comm : ∀ g x, map z (map g x) = map g (map z x)
  swap : ∀ x, ((map z) ^ M) x ∈ H ↔ x ∉ H
  cut : ∀ g ∈ F, ((Finset.univ.filter fun x ↦ ¬(x ∈ H ↔ map g x ∈ H)).card : ℝ) ≤
    ε * Fintype.card Y

/-- A property of the first coordinate only. -/
theorem card_filter_fst {V L : Type*} [Fintype V] [Fintype L] (q : V → Prop) [DecidablePred q] :
    ((Finset.univ : Finset (V × L)).filter fun p ↦ q p.1).card =
      (Finset.univ.filter q).card * Fintype.card L := by
  have h1 : ((Finset.univ : Finset (V × L)).filter fun p ↦ q p.1) =
      (Finset.univ.filter q) ×ˢ (Finset.univ : Finset L) := by
    ext p
    simp
  rw [h1, Finset.card_product, Finset.card_univ]

/-- **Unrolling.** -/
theorem exists_clockModel {K : Type*} [CommGroup K] (z : E) (ζ : K)
    (hζ : ∀ j : ℤ, ζ ^ j = 1 → j = 0) (F T : Finset E) (hzT : z ∈ T)
    (hFT : F ⊆ T) (hFFT : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ T) {ε : ℝ} (hε : 0 < ε)
    (C : CocycleModel z ζ T (ε / 3)) : Nonempty (ClockModel z F ε) := by
  classical
  obtain ⟨l, hlmul, hlζ⟩ := exists_rational_hom ζ hζ
  -- the common denominator and the integral cocycle `b`
  obtain ⟨m, hm, hmden⟩ := exists_common_denominator (T ×ˢ (Finset.univ : Finset C.V))
    fun p ↦ l (C.κ p.1 p.2)
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : ∀ (g : E) (v : C.V), ∃ b : ℤ, g ∈ T → (b : ℚ) = m * l (C.κ g v) := by
    intro g v
    by_cases hg : g ∈ T
    · obtain ⟨b, hb⟩ := hmden (g, v) (Finset.mem_product.mpr ⟨hg, Finset.mem_univ _⟩)
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  choose b hb using hb
  -- the permutations of `V`
  have hπ : ∀ g : E, ∃ σ : Equiv.Perm C.V, g ∈ T → ∀ v ∈ C.D g, σ v = C.act g v := by
    intro g
    by_cases hg : g ∈ T
    · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun v : C.D g ↦ (v : C.V))
        (fun v : C.D g ↦ C.act g v) Subtype.val_injective
        (fun v w hvw ↦ Subtype.ext (C.inj g hg v v.2 w w.2 hvw))
      exact ⟨σ, fun _ v hv ↦ hσ ⟨v, hv⟩⟩
    · exact ⟨1, fun h ↦ absurd h hg⟩
  choose π hπ using hπ
  -- a bound for the cocycle, and the length of the clock
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ g ∈ T, ∀ v, (b g v).natAbs ≤ B :=
    ⟨∑ p ∈ T ×ˢ (Finset.univ : Finset C.V), (b p.1 p.2).natAbs, fun g hg v ↦
      Finset.single_le_sum (f := fun p : E × C.V ↦ (b p.1 p.2).natAbs) (a := (g, v))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_product.mpr ⟨hg, Finset.mem_univ v⟩)⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε + B + 2 * B / ε)
  have hε' : 0 < 1 / ε := one_div_pos.mpr hε
  have hBε : 0 ≤ 2 * (B : ℝ) / ε := by positivity
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hk : 0 < m * M := Nat.mul_pos hm hMpos
  haveI : NeZero (2 * (m * M)) := ⟨by omega⟩
  have hMle : (M : ℝ) ≤ ((2 * (m * M) : ℕ) : ℝ) := by
    have h1 : M ≤ 2 * (m * M) := by
      have := Nat.le_mul_of_pos_left M hm
      omega
    exact_mod_cast h1
  -- the permutations of the model
  let c : E → C.V → ZMod (2 * (m * M)) := fun g v ↦ if v ∈ C.D g then ((b g v : ℤ) : ZMod _) else 0
  let σ : E → Equiv.Perm (C.V × ZMod (2 * (m * M))) := fun g ↦
    if g ∈ T then Equiv.prodShear (π g) fun v ↦ Equiv.addRight (c g v) else 1
  have hσ : ∀ g ∈ T, ∀ v x, σ g (v, x) = (π g v, x + c g v) := by
    intro g hg v x
    simp only [σ, if_pos hg]
    rfl
  have hσ' : ∀ g ∈ T, ∀ v ∈ C.D g, ∀ x,
      σ g (v, x) = (C.act g v, x + ((b g v : ℤ) : ZMod _)) := by
    intro g hg v hv x
    rw [hσ g hg, hπ g hg v hv]
    simp only [c, if_pos hv]
  -- the powers of `z`
  have hzpow : ∀ j : ℤ, z ^ j ∈ T → ∀ v, b (z ^ j) v = m * j := by
    intro j hj v
    have h1 := hb (z ^ j) v hj
    rw [(C.central j hj v).2.2, hlζ] at h1
    exact_mod_cast h1
  have hz1 : z ^ (1 : ℤ) ∈ T := by rwa [zpow_one]
  have hzσ : ∀ p : C.V × ZMod (2 * (m * M)), σ z p = (p.1, p.2 + ((m : ℕ) : ZMod _)) := by
    rintro ⟨v, x⟩
    have h1 := C.central 1 hz1 v
    have h2 := hzpow 1 hz1 v
    rw [zpow_one] at h1 h2
    rw [hσ' z hzT v h1.1, h1.2.1, h2]
    simp
  have hzσpow : ∀ (j : ℕ) (p : C.V × ZMod (2 * (m * M))),
      ((σ z) ^ j) p = (p.1, p.2 + ((m * j : ℕ) : ZMod _)) := by
    intro j
    induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hzσ]
      refine Prod.ext rfl ?_
      change p.2 + ((m * j : ℕ) : ZMod (2 * (m * M))) + ((m : ℕ) : ZMod (2 * (m * M))) =
        p.2 + ((m * (j + 1) : ℕ) : ZMod (2 * (m * M)))
      push_cast
      ring
  -- counting
  let Y : FiniteModel := ⟨C.V × ZMod (2 * (m * M)), inferInstance, inferInstance⟩
  have hcardY : (Fintype.card Y : ℝ) = Fintype.card C.V * ((2 * (m * M) : ℕ) : ℝ) := by
    have h1 : Fintype.card Y = Fintype.card C.V * (2 * (m * M)) := by
      change Fintype.card (C.V × ZMod (2 * (m * M))) = _
      rw [Fintype.card_prod, ZMod.card]
    rw [h1, Nat.cast_mul]
  have hVpos : (1 : ℝ) ≤ Fintype.card C.V := by
    have : 0 < Fintype.card C.V := Fintype.card_pos
    exact_mod_cast this
  have hLpos : (0 : ℝ) < ((2 * (m * M) : ℕ) : ℝ) := by
    have : 0 < 2 * (m * M) := by omega
    exact_mod_cast this
  have hYpos : (0 : ℝ) < Fintype.card Y := by
    rw [hcardY]
    exact mul_pos (by linarith) hLpos
  have hbad : ∀ g ∈ T, (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
      fun p ↦ p.1 ∉ C.D g).card : ℝ) ≤ ε / 3 * Fintype.card Y := by
    intro g hg
    have h1 : ((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
        fun p ↦ p.1 ∉ C.D g).card =
        (Finset.univ.filter fun v ↦ v ∉ C.D g).card * (2 * (m * M)) :=
      (card_filter_fst fun v ↦ v ∉ C.D g).trans (by rw [ZMod.card])
    rw [h1, hcardY, Nat.cast_mul]
    have h2 := mul_le_mul_of_nonneg_right (C.bad g hg) hLpos.le
    linarith
  refine ⟨{
    Y := Y
    map := σ
    H := (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦ firstHalf (m * M) p.2
    M := M
    card_ge := ?_
    mult := ?_
    free := ?_
    comm := ?_
    swap := ?_
    cut := ?_ }⟩
  · rw [hcardY]
    have h1 : 1 / ε ≤ ((2 * (m * M) : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hVpos) hLpos.le]
  · intro g hg h hh
    have hgT := hFT hg
    have hhT := hFT hh
    have hghT := hFFT g hg h hh
    unfold hammingDistance
    rw [div_le_iff₀ hYpos]
    have h1 := card_filter_le_add (Finset.univ : Finset (C.V × ZMod (2 * (m * M))))
      (fun p ↦ σ (g * h) p ≠ (σ g * σ h) p) (fun p ↦ p.1 ∉ C.D h)
      (fun p ↦ p.1 ∉ C.D (g * h) ∨ (σ h p).1 ∉ C.D g) (by
        rintro ⟨v, x⟩ - hne
        by_contra hcon
        push Not at hcon
        obtain ⟨hv, hvgh, hvg⟩ := hcon
        apply hne
        change v ∈ C.D h at hv
        change v ∈ C.D (g * h) at hvgh
        rw [hσ' h hhT v hv] at hvg
        change C.act h v ∈ C.D g at hvg
        obtain ⟨hm1, hm2⟩ := C.mul g hgT h hhT hghT v hv hvg hvgh
        rw [Equiv.Perm.mul_apply, hσ' h hhT v hv, hσ' g hgT _ hvg, hσ' (g * h) hghT v hvgh, hm1]
        have h3 : b (g * h) v = b h v + b g (C.act h v) := by
          have h4 : ((b (g * h) v : ℤ) : ℚ) = b h v + b g (C.act h v) := by
            rw [hb _ _ hghT, hb _ _ hhT, hb _ _ hgT, hm2, hlmul]
            ring
          exact_mod_cast h4
        rw [h3]
        push_cast
        rw [add_assoc])
    have h2 := card_filter_le_add (Finset.univ : Finset (C.V × ZMod (2 * (m * M))))
      (fun p ↦ p.1 ∉ C.D (g * h) ∨ (σ h p).1 ∉ C.D g) (fun p ↦ p.1 ∉ C.D (g * h))
      (fun p ↦ (σ h p).1 ∉ C.D g) (fun _ _ hp ↦ hp)
    have h3 := card_filter_le_of_injective (Finset.univ : Finset (C.V × ZMod (2 * (m * M))))
      (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))) (fun p ↦ (σ h p).1 ∉ C.D g)
      (fun p ↦ p.1 ∉ C.D g) (σ h) (σ h).injective (fun p _ hp ↦ ⟨Finset.mem_univ _, hp⟩)
    have h4 := hbad g hgT
    have h5 := hbad h hhT
    have h6 := hbad (g * h) hghT
    change (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
      fun p ↦ σ (g * h) p ≠ (σ g * σ h) p).card : ℝ) ≤ ε * Fintype.card Y
    linarith
  · intro g hg hg1
    have hgT := hFT hg
    unfold hammingDistance
    rw [le_div_iff₀ hYpos]
    -- the fixed points
    have h1 : (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
        fun p ↦ ¬(σ g p ≠ p)).card : ℝ) ≤ ε / 3 * Fintype.card Y := by
      refine le_trans ?_ (hbad g hgT)
      have h2 : ((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
          fun p ↦ ¬(σ g p ≠ p)) ⊆ (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
          fun p ↦ p.1 ∉ C.D g := by
        rintro ⟨v, x⟩ hp
        have hp' : σ g (v, x) = (v, x) := not_not.mp (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hv ↦ ?_⟩
        change v ∈ C.D g at hv
        rw [hσ' g hgT v hv] at hp'
        obtain ⟨h3, h4⟩ := Prod.mk.inj hp'
        by_cases hgz : g ∈ Subgroup.zpowers z
        · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgz
          have hj : j ≠ 0 := by
            rintro rfl
            exact hg1 (zpow_zero z)
          have h5 : ((b (z ^ j) v : ℤ) : ZMod (2 * (m * M))) = 0 := add_eq_left.mp h4
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
          have h6 : b (z ^ j) v ≠ 0 := by
            rw [hzpow j hgT v]
            exact mul_ne_zero (by exact_mod_cast hm.ne') hj
          have h7 := Int.natAbs_dvd_natAbs.mpr h5
          rw [Int.natAbs_natCast] at h7
          have h8 := Nat.le_of_dvd (Int.natAbs_pos.mpr h6) h7
          have h9 := hB _ hgT v
          have h10 : (B : ℝ) < M := by linarith
          have h11 : B < M := by exact_mod_cast h10
          have h12 := Nat.le_mul_of_pos_left M hm
          omega
        · exact C.free g hgT hgz v hv h3
      exact_mod_cast Finset.card_le_card h2
    have h2 := card_filter_add_not (Finset.univ : Finset (C.V × ZMod (2 * (m * M))))
      fun p ↦ σ g p ≠ p
    have h3 : ((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).card : ℝ) = Fintype.card Y := by
      rw [Finset.card_univ]
    rw [h3] at h2
    change (1 - ε) * (Fintype.card Y : ℝ) ≤
      (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦ σ g p ≠ p).card : ℝ)
    nlinarith [mul_pos hε hYpos]
  · intro g p
    by_cases hg : g ∈ T
    · obtain ⟨v, x⟩ := p
      have h1 : σ z (σ g (v, x)) = (π g v, x + c g v + ((m : ℕ) : ZMod _)) := by
        rw [hσ g hg v x, hzσ]
      have h2 : σ g (σ z (v, x)) = (π g v, x + ((m : ℕ) : ZMod _) + c g v) := by
        rw [hzσ (v, x)]
        exact hσ g hg v _
      exact h1.trans ((congrArg (Prod.mk (π g v)) (add_right_comm _ _ _)).trans h2.symm)
    · have : σ g = 1 := if_neg hg
      rw [this]
      rfl
  · intro p
    have h1 := firstHalf_add_half (k := m * M) p.2
    have h2 : ∀ q : C.V × ZMod (2 * (m * M)), q ∈ (Finset.univ : Finset (C.V × ZMod
        (2 * (m * M)))).filter (fun p ↦ firstHalf (m * M) p.2) ↔ firstHalf (m * M) q.2 := by
      intro q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : (σ z ^ M) p = (p.1, p.2 + ((m * M : ℕ) : ZMod _)) := hzσpow M p
    have h4 : (σ z ^ M) p ∈ (Finset.univ : Finset (C.V × ZMod
        (2 * (m * M)))).filter (fun p ↦ firstHalf (m * M) p.2) ↔
        firstHalf (m * M) (p.2 + ((m * M : ℕ) : ZMod _)) := by
      rw [h3]
      exact h2 _
    exact h4.trans (h1.trans (not_congr (h2 p)).symm)
  · intro g hg
    have hgT := hFT hg
    have h2 : ∀ q : C.V × ZMod (2 * (m * M)), q ∈ (Finset.univ : Finset (C.V × ZMod
        (2 * (m * M)))).filter (fun p ↦ firstHalf (m * M) p.2) ↔ firstHalf (m * M) q.2 := by
      intro q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : ∀ v, crossCount (m * M) (c g v) ≤ 2 * B := by
      intro v
      by_cases hv : v ∈ C.D g
      · have h4 : c g v = ((b g v : ℤ) : ZMod _) := if_pos hv
        rw [h4]
        exact (crossCount_intCast_le _).trans (Nat.mul_le_mul_left 2 (hB g hgT v))
      · have h4 : c g v = 0 := if_neg hv
        rw [h4, crossCount_zero]
        exact Nat.zero_le _
    have h4 : ((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦
        ¬(firstHalf (m * M) p.2 ↔ firstHalf (m * M) (p.2 + c g p.1))).card ≤
        Fintype.card C.V * (2 * B) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine (Finset.sum_le_card_nsmul Finset.univ _ (2 * B) fun v _ ↦ ?_).trans ?_
      · have h5 := h3 v
        unfold crossCount at h5
        rw [Finset.card_filter] at h5
        exact h5
      · rw [Finset.card_univ, smul_eq_mul]
    have h5 : ((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦
        ¬(p ∈ (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
            (fun p ↦ firstHalf (m * M) p.2) ↔
          σ g p ∈ (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
            (fun p ↦ firstHalf (m * M) p.2))) =
        (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦
          ¬(firstHalf (m * M) p.2 ↔ firstHalf (m * M) (p.2 + c g p.1)) := by
      refine Finset.filter_congr fun p _ ↦ ?_
      obtain ⟨v, x⟩ := p
      refine not_congr (iff_congr (h2 _) ((h2 _).trans ?_))
      rw [hσ g hgT v x]
    have h6 : (Fintype.card C.V : ℝ) * (2 * B) ≤ ε * Fintype.card Y := by
      rw [hcardY]
      have h7 : 2 * (B : ℝ) ≤ ε * ((2 * (m * M) : ℕ) : ℝ) := by
        have h8 : 2 * (B : ℝ) / ε ≤ ((2 * (m * M) : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
          linarith
        rw [div_le_iff₀ hε] at h8
        linarith
      have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ Fintype.card C.V)
      linarith
    have h7 : (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦
        ¬(firstHalf (m * M) p.2 ↔ firstHalf (m * M) (p.2 + c g p.1))).card : ℝ) ≤
        (Fintype.card C.V : ℝ) * (2 * B) := by exact_mod_cast h4
    change (((Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter fun p ↦
        ¬(p ∈ (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
            (fun p ↦ firstHalf (m * M) p.2) ↔
          σ g p ∈ (Finset.univ : Finset (C.V × ZMod (2 * (m * M)))).filter
            (fun p ↦ firstHalf (m * M) p.2))).card : ℝ) ≤ ε * Fintype.card Y
    rw [h5]
    exact h7.trans h6

/-! ### The contradiction -/

/-- Models as in `ClockModel` for all finite subsets and all accuracies form a sofic approximation,
to which `false_of_halves` applies. -/
theorem false_of_clockModels [Infinite E] [Countable E] (hT : HasKazhdanPropertyT.{0, 0} E) (z : E)
    (h : ∀ (F : Finset E) (ε : ℝ), 0 < ε → Nonempty (ClockModel z F ε)) : False := by
  classical
  -- a finite symmetric generating set which contains `1` and `z`
  haveI : Group.FG E := KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT E hT
  obtain ⟨T₀, hS₀, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG E)
  obtain ⟨S₀, rfl⟩ := hfin.exists_finset_coe
  let S₁ : Finset E := insert 1 (insert z S₀)
  let S : Finset E := S₁ ∪ S₁.image fun g ↦ g⁻¹
  have hS₁S : S₁ ⊆ S := Finset.subset_union_left
  have hsymm : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      rw [inv_inv]
      exact hS₁S hx
  have hgen : Subgroup.closure (S : Set E) = ⊤ := by
    rw [eq_top_iff, ← hS₀]
    refine Subgroup.closure_mono fun x hx ↦ ?_
    exact Finset.mem_coe.mpr (hS₁S
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
  -- an exhaustion of `E`
  obtain ⟨f, hf⟩ := exists_surjective_nat E
  let F : ℕ → Finset E := fun n ↦ S ∪ (Finset.range (n + 1)).image f
  have hF : ∀ g : E, ∃ N, ∀ n ≥ N, g ∈ F n := by
    intro g
    obtain ⟨k, rfl⟩ := hf g
    exact ⟨k, fun n hn ↦ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))⟩
  have hεpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hεsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
  let C : ∀ n : ℕ, ClockModel z (F n) (1 / ((n : ℝ) + 1)) := fun n ↦
    Classical.choice (h (F n) (1 / ((n : ℝ) + 1)) (hεpos n))
  let A : SoficApproximation E := {
    model := fun n ↦ (C n).Y
    map := fun n ↦ (C n).map
    card_tendsToInfinity := by
      intro M
      refine ⟨M, fun n hn ↦ ?_⟩
      have h1 := (C n).card_ge
      rw [one_div_one_div] at h1
      have h2 : (M : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (M : ℝ) ≤ Fintype.card (C n).Y := by linarith
      have h4 : M ≤ Fintype.card (C n).Y := by exact_mod_cast h3
      exact h4
    asymptoticallyMultiplicative := by
      intro g h ε hε
      obtain ⟨N₁, h₁⟩ := hF g
      obtain ⟨N₂, h₂⟩ := hF h
      obtain ⟨N₃, h₃⟩ := hεsmall ε hε
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      exact lt_of_le_of_lt ((C n).mult g (h₁ n (by omega)) h (h₂ n (by omega))) (h₃ n (by omega))
    asymptoticallyFaithful := by
      intro g hg ε hε
      obtain ⟨N₁, h₁⟩ := hF g
      obtain ⟨N₃, h₃⟩ := hεsmall ε hε
      refine ⟨max N₁ N₃, fun n hn ↦ ?_⟩
      have h4 := (C n).free g (h₁ n (by omega)) hg
      have h5 := h₃ n (by omega)
      exact lt_of_lt_of_le (by linarith : 1 - ε < 1 - 1 / ((n : ℝ) + 1)) h4 }
  refine false_of_halves hT S (hS₁S (Finset.mem_insert_self _ _)) hsymm hgen z
    (hS₁S (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) A (fun n ↦ (C n).H)
    (fun n ↦ (C n).M) (fun n g _ x ↦ (C n).comm g x) (fun n x ↦ (C n).swap x) ?_
  intro s hs ε hε
  obtain ⟨N₁, h₁⟩ := hF s
  obtain ⟨N₃, h₃⟩ := hεsmall ε hε
  refine ⟨max N₁ N₃, fun n hn ↦ ?_⟩
  have h4 := (C n).cut s (h₁ n (by omega))
  have h5 := h₃ n (by omega)
  have h6 : (0 : ℝ) < Fintype.card (C n).Y := lt_of_lt_of_le (by positivity) (C n).card_ge
  change |((Finset.univ.filter fun x ↦ ¬(x ∈ (C n).H ↔ (C n).map s x ∈ (C n).H)).card : ℝ) /
    (Fintype.card (C n).Y : ℝ)| < ε
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ h6]
  exact lt_of_le_of_lt h4 (mul_lt_mul_of_pos_right h5 h6)

/-- **No cocycle models.** An infinite group with property (T) has no models as in
`CocycleModel`. -/
theorem false_of_cocycleModels [Infinite E] [Countable E] (hT : HasKazhdanPropertyT.{0, 0} E)
    {K : Type*} [CommGroup K] (z : E) (ζ : K) (hζ : ∀ j : ℤ, ζ ^ j = 1 → j = 0)
    (h : ∀ (T : Finset E) (ε : ℝ), 0 < ε → Nonempty (CocycleModel z ζ T ε)) : False := by
  classical
  refine false_of_clockModels hT z fun F ε hε ↦ ?_
  let T : Finset E := insert z (F ∪ Finset.image₂ (· * ·) F F)
  obtain ⟨C⟩ := h T (ε / 3) (by positivity)
  exact exists_clockModel z ζ hζ F T (Finset.mem_insert_self _ _)
    (fun g hg ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
    (fun g hg h hh ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hh))) hε C

end SoficSectionConjecture

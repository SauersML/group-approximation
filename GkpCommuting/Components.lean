/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Almost
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Expanding components of an asymptotic action

Let `φ n : G → Sym(A n)` be asymptotically multiplicative and let `h 0, …, h (m-1)` be elements of
`G` of prime order `p > (m-1)²`, any two of which have a commutator that commutes with both. Two
such elements generate a finite group (`finite_closure_pair`), so they act honestly on almost all
points (`localPerm`, `systemOf`). The partition theorem then gives a labelling `Q` of the points by
expanding components, which is invariant under all `h i` (`exists_components`).

* `Components.dominate`: every labelling that is invariant under the `h i` is a function of `Q`, at
  almost all points.
* `Components.negligible`: an invariant set that fills at most three quarters of every component is
  negligible.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open Filter Topology
open scoped Finset commutatorElement Pointwise

/-! ### Two elements with a central commutator -/

section Pair

variable {G : Type} [Group G]

/-- Two elements of finite order whose commutator commutes with both generate a finite group. -/
theorem finite_closure_pair {p : ℕ} (hp : 0 < p) {x y : G} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hcx : Commute ⁅x, y⁆ x) (hcy : Commute ⁅x, y⁆ y) :
    ((Subgroup.closure {x, y} : Subgroup G) : Set G).Finite := by
  obtain ⟨z, hz⟩ : ∃ z, z = ⁅x, y⁆ := ⟨_, rfl⟩
  rw [← hz] at hcx hcy
  have hzp : z ^ p = 1 := by
    have h := commutator_pow (y := y) hx (hz ▸ hcx)
    rw [hz]
    exact h
  have fin : ∀ g : G, g ^ p = 1 → ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := by
    intro g hg
    have h : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, hg⟩
    have h' : Finite (Subgroup.zpowers g) := h.finite_zpowers
    exact Set.toFinite _
  -- moving `x` to the left past a power of `y`
  have e1 : x * y * x⁻¹ = z * y := by
    rw [hz, commutatorElement_def]
    group
  have e2 : x⁻¹ * y * x = z⁻¹ * y := by
    have h1 : y = x⁻¹ * (z * y) * x := by
      rw [← e1]
      group
    have h2 : x⁻¹ * (z * y) * x = z * (x⁻¹ * y * x) := by
      have h3 : x⁻¹ * z = z * x⁻¹ := (hcx.inv_right).eq.symm
      calc x⁻¹ * (z * y) * x = x⁻¹ * z * (y * x) := by group
        _ = z * x⁻¹ * (y * x) := by rw [h3]
        _ = z * (x⁻¹ * y * x) := by group
    rw [h2] at h1
    exact eq_inv_mul_iff_mul_eq.mpr h1.symm
  have m1 : ∀ b : ℤ, y ^ b * x = x * y ^ b * z ^ (-b) := by
    intro b
    have h1 : x⁻¹ * y ^ b * x = z ^ (-b) * y ^ b := by
      have h2 := conj_zpow (a := x⁻¹) (b := y) (i := b)
      rw [inv_inv] at h2
      rw [← h2, e2, (hcy.inv_left).mul_zpow, inv_zpow, zpow_neg]
    have h3 : z ^ (-b) * y ^ b = y ^ b * z ^ (-b) := (hcy.zpow_zpow (-b) b).eq
    calc y ^ b * x = x * (x⁻¹ * y ^ b * x) := by group
      _ = x * y ^ b * z ^ (-b) := by rw [h1, h3, mul_assoc]
  have m2 : ∀ b : ℤ, y ^ b * x⁻¹ = x⁻¹ * y ^ b * z ^ b := by
    intro b
    have h1 : x * y ^ b * x⁻¹ = z ^ b * y ^ b := by
      rw [← conj_zpow, e1, hcy.mul_zpow]
    have h3 : z ^ b * y ^ b = y ^ b * z ^ b := (hcy.zpow_zpow b b).eq
    calc y ^ b * x⁻¹ = x⁻¹ * (x * y ^ b * x⁻¹) := by group
      _ = x⁻¹ * y ^ b * z ^ b := by rw [h1, h3, mul_assoc]
  have key : ∀ g ∈ Subgroup.closure ({x, y} : Set G),
      ∃ a b c : ℤ, g = x ^ a * y ^ b * z ^ c := by
    intro g hg
    refine Subgroup.closure_induction_right (p := fun g _ => ∃ a b c : ℤ, g = x ^ a * y ^ b * z ^ c)
      ⟨0, 0, 0, by simp⟩ ?_ ?_ hg
    · rintro _ _ w hw ⟨a, b, c, rfl⟩
      rcases Set.mem_insert_iff.mp hw with h | h
      · refine ⟨a + 1, b, -b + c, ?_⟩
        have h1 : z ^ c * x = x * z ^ c := (hcx.zpow_left c).eq
        calc x ^ a * y ^ b * z ^ c * w = x ^ a * y ^ b * (z ^ c * x) := by rw [h, mul_assoc]
          _ = x ^ a * (y ^ b * x) * z ^ c := by rw [h1]; group
          _ = x ^ (a + 1) * y ^ b * z ^ (-b + c) := by rw [m1, zpow_add, zpow_add, zpow_one]; group
      · refine ⟨a, b + 1, c, ?_⟩
        have h1 : z ^ c * y = y * z ^ c := (hcy.zpow_left c).eq
        calc x ^ a * y ^ b * z ^ c * w = x ^ a * y ^ b * (z ^ c * y) := by
              rw [Set.mem_singleton_iff.mp h, mul_assoc]
          _ = x ^ a * y ^ (b + 1) * z ^ c := by rw [h1, zpow_add, zpow_one]; group
    · rintro _ _ w hw ⟨a, b, c, rfl⟩
      rcases Set.mem_insert_iff.mp hw with h | h
      · refine ⟨a - 1, b, b + c, ?_⟩
        have h1 : z ^ c * x⁻¹ = x⁻¹ * z ^ c := ((hcx.zpow_left c).inv_right).eq
        calc x ^ a * y ^ b * z ^ c * w⁻¹ = x ^ a * y ^ b * (z ^ c * x⁻¹) := by rw [h, mul_assoc]
          _ = x ^ a * (y ^ b * x⁻¹) * z ^ c := by rw [h1]; group
          _ = x ^ (a - 1) * y ^ b * z ^ (b + c) := by
              rw [m2, zpow_add, zpow_sub, zpow_one]
              group
      · refine ⟨a, b - 1, c, ?_⟩
        have h1 : z ^ c * y⁻¹ = y⁻¹ * z ^ c := ((hcy.zpow_left c).inv_right).eq
        calc x ^ a * y ^ b * z ^ c * w⁻¹ = x ^ a * y ^ b * (z ^ c * y⁻¹) := by
              rw [Set.mem_singleton_iff.mp h, mul_assoc]
          _ = x ^ a * y ^ (b - 1) * z ^ c := by rw [h1, zpow_sub, zpow_one]; group
  refine (((fin x hx).mul (fin y hy)).mul (fin z hzp)).subset fun g hg => ?_
  obtain ⟨a, b, c, rfl⟩ := key g hg
  exact Set.mul_mem_mul (Set.mul_mem_mul (Subgroup.mem_zpowers_iff.mpr ⟨a, rfl⟩)
    (Subgroup.mem_zpowers_iff.mpr ⟨b, rfl⟩)) (Subgroup.mem_zpowers_iff.mpr ⟨c, rfl⟩)

end Pair

/-! ### Honest actions of subgroups -/

section Local

variable {A G : Type} [Group G]

/-- At the point `a` the map `φ` is multiplicative on the subgroup `H`. -/
def Regular (φ : G → Equiv.Perm A) (H : Subgroup G) (a : A) : Prop :=
  ∀ g ∈ H, ∀ g' ∈ H, φ g (φ g' a) = φ (g * g') a

theorem Regular.one {φ : G → Equiv.Perm A} {H : Subgroup G} {a : A} (h : Regular φ H a) :
    φ 1 a = a := by
  have h1 := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h1
  exact (φ 1).injective h1

theorem Regular.apply {φ : G → Equiv.Perm A} {H : Subgroup G} {a : A} (h : Regular φ H a) {g : G}
    (hg : g ∈ H) : Regular φ H (φ g a) := by
  intro g₁ h₁ g₂ h₂
  rw [h g₂ h₂ g hg, h g₁ h₁ (g₂ * g) (H.mul_mem h₂ hg), h (g₁ * g₂) (H.mul_mem h₁ h₂) g hg,
    mul_assoc]

theorem Regular.mono {φ : G → Equiv.Perm A} {H K : Subgroup G} {a : A} (h : Regular φ K a)
    (hHK : H ≤ K) : Regular φ H a := fun g hg g' hg' => h g (hHK hg) g' (hHK hg')

open scoped Classical in
/-- The action of `H` that is given by `φ` at the points where `φ` is multiplicative on `H`, and
trivial at the others. -/
noncomputable def localEnd (φ : G → Equiv.Perm A) (H : Subgroup G) : H →* Function.End A where
  toFun g a := if Regular φ H a then φ g a else a
  map_one' := by
    funext a
    show (if Regular φ H a then φ ((1 : H) : G) a else a) = a
    by_cases h : Regular φ H a
    · rw [if_pos h]
      exact h.one
    · rw [if_neg h]
  map_mul' g g' := by
    funext a
    show (if Regular φ H a then φ ((g * g' : H) : G) a else a) =
      (if Regular φ H (if Regular φ H a then φ g' a else a) then
        φ g (if Regular φ H a then φ g' a else a) else (if Regular φ H a then φ g' a else a))
    by_cases h : Regular φ H a
    · have h1 : (if Regular φ H a then φ g' a else a) = φ g' a := if_pos h
      rw [h1, if_pos h, if_pos (h.apply g'.2)]
      exact (h g g.2 g' g'.2).symm
    · have h1 : (if Regular φ H a then φ g' a else a) = a := if_neg h
      rw [h1, if_neg h, if_neg h]

/-- The same action, by permutations. -/
noncomputable def localPerm (φ : G → Equiv.Perm A) (H : Subgroup G) : H →* Equiv.Perm A :=
  (localEnd φ H).toHomPerm

theorem localPerm_of_regular {φ : G → Equiv.Perm A} {H : Subgroup G} {a : A} (h : Regular φ H a)
    (g : H) : localPerm φ H g a = φ g a := by
  classical
  show (if Regular φ H a then φ g a else a) = φ g a
  exact if_pos h

theorem localPerm_of_not {φ : G → Equiv.Perm A} {H : Subgroup G} {a : A} (h : ¬ Regular φ H a)
    (g : H) : localPerm φ H g a = a := by
  classical
  show (if Regular φ H a then φ g a else a) = a
  exact if_neg h

theorem localPerm_pow {φ : G → Equiv.Perm A} {H : Subgroup G} {a : A} (h : Regular φ H a)
    (g : H) (r : ℕ) : (localPerm φ H g ^ r) a = φ ((g : G) ^ r) a := by
  rw [← map_pow, localPerm_of_regular h, Subgroup.coe_pow]

/-- The subgroup generated by two members of a family. -/
def pairGroup {m : ℕ} (h : Fin m → G) (i j : Fin m) : Subgroup G := Subgroup.closure {h i, h j}

theorem left_mem_pairGroup {m : ℕ} (h : Fin m → G) (i j : Fin m) : h i ∈ pairGroup h i j :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem right_mem_pairGroup {m : ℕ} (h : Fin m → G) (i j : Fin m) : h j ∈ pairGroup h i j :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The commutators of the family are central in the groups generated by two members. -/
def CentralFamily {m : ℕ} (h : Fin m → G) : Prop :=
  ∀ i j, i ≠ j → Commute ⁅h i, h j⁆ (h i) ∧ Commute ⁅h i, h j⁆ (h j)

open scoped Classical in
/-- The approximate system of permutations that a map `φ` gives. -/
noncomputable def systemOf [Fintype A] {p m : ℕ} (φ : G → Equiv.Perm A) (h : Fin m → G)
    (ho : ∀ i, h i ^ p = 1) (hc : CentralFamily h) : System p m A where
  σ i := localPerm φ (Subgroup.zpowers (h i)) ⟨h i, Subgroup.mem_zpowers _⟩
  bad := Finset.univ.filter fun a => ∃ i j, i ≠ j ∧ ¬ Regular φ (pairGroup h i j) a
  order i := by
    have e : (⟨h i, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (h i)) ^ p = 1 :=
      Subtype.ext (ho i)
    rw [← map_pow, e, map_one]
  pair i j hij := by
    obtain ⟨x, hx⟩ : ∃ x : pairGroup h i j, (x : G) = h i := ⟨⟨_, left_mem_pairGroup h i j⟩, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : pairGroup h i j, (y : G) = h j := ⟨⟨_, right_mem_pairGroup h i j⟩, rfl⟩
    have cx : Commute ⁅x, y⁆ x := by
      have h1 := (hc i j hij).1
      rw [← hx, ← hy] at h1
      exact Subtype.ext h1.eq
    have cy : Commute ⁅x, y⁆ y := by
      have h1 := (hc i j hij).2
      rw [← hx, ← hy] at h1
      exact Subtype.ext h1.eq
    have ox : x ^ p = 1 := Subtype.ext (by
      rw [Subgroup.coe_pow, hx, ho i, Subgroup.coe_one])
    have oy : y ^ p = 1 := Subtype.ext (by
      rw [Subgroup.coe_pow, hy, ho j, Subgroup.coe_one])
    refine ⟨localPerm φ _ x, localPerm φ _ y, ?_, ?_, ?_, ?_, fun a => ?_⟩
    · rw [← map_pow, ox, map_one]
    · rw [← map_pow, oy, map_one]
    · rw [← map_commutatorElement]
      exact cx.map _
    · rw [← map_commutatorElement]
      exact cy.map _
    · by_cases hr : Regular φ (pairGroup h i j) a
      · refine Or.inl fun r => ⟨?_, ?_⟩
        · rw [localPerm_pow hr, localPerm_pow (hr.mono
            (Subgroup.zpowers_le.mpr (left_mem_pairGroup h i j))), hx]
        · rw [localPerm_pow hr, localPerm_pow (hr.mono
            (Subgroup.zpowers_le.mpr (right_mem_pairGroup h i j))), hy]
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, i, j, hij, hr⟩,
          localPerm_of_not hr x, localPerm_of_not hr y⟩

theorem systemOf_apply [Fintype A] {p m : ℕ} {φ : G → Equiv.Perm A} {h : Fin m → G}
    (ho : ∀ i, h i ^ p = 1) (hc : CentralFamily h) (i : Fin m) {a : A}
    (ha : Regular φ (Subgroup.zpowers (h i)) a) : (systemOf φ h ho hc).σ i a = φ (h i) a :=
  localPerm_of_regular ha _

theorem not_mem_bad [Fintype A] {p m : ℕ} {φ : G → Equiv.Perm A} {h : Fin m → G}
    (ho : ∀ i, h i ^ p = 1) (hc : CentralFamily h) {a : A}
    (ha : ∀ i j, i ≠ j → Regular φ (pairGroup h i j) a) : a ∉ (systemOf φ h ho hc).bad := by
  classical
  intro h1
  obtain ⟨-, i, j, hij, h2⟩ := Finset.mem_filter.mp h1
  exact h2 (ha i j hij)

end Local

/-! ### The components -/

section Components

variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] {G : Type} [Group G]
  {φ : ∀ n, G → Equiv.Perm (A n)}

omit [∀ n, DecidableEq (A n)] in
/-- An asymptotic action is multiplicative on a finite subgroup at almost all points. -/
theorem almost_regular (hφ : AlmostAction φ) {H : Subgroup G} (hH : (H : Set G).Finite) :
    ∀ᶠ x in almost A, Regular (φ x.1) H x.2 := by
  have h1 : ∀ᶠ x in almost A, ∀ g ∈ (H : Set G), ∀ g' ∈ (H : Set G),
      act φ g (act φ g' x) = act φ (g * g') x :=
    (eventually_all_finite hH).mpr fun g _ => (eventually_all_finite hH).mpr fun g' _ => hφ g g'
  filter_upwards [h1] with x hx g hg g' hg'
  exact mk_injective x.1 (hx g hg g' hg')

/-- A sequence is null if it is bounded by a null sequence up to any given constant. -/
theorem tendsto_zero_of_le {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ n, u n ≤ δ + v n) :
    Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨v, hv, huv⟩ := h (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually_lt_const (by linarith : 0 < ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  linarith [huv n, hN n hn]

omit [∀ n, DecidableEq (A n)] in
/-- A property holds at almost all points if the exceptions are controlled by those of another. -/
theorem almost_of_card [∀ n, Nonempty (A n)] {ε c : ℝ} (hε : 0 < ε) {P R : (Σ n, A n) → Prop}
    (hP : ∀ᶠ x in almost A, P x)
    (h : ∀ n, ∃ T : Finset (A n), (∀ a, ¬ R ⟨n, a⟩ → a ∈ T) ∧
      ε * (#T : ℝ) ≤ c * (badShare P n * Fintype.card (A n))) : ∀ᶠ x in almost A, R x := by
  have h1 : Tendsto (fun n => c / ε * badShare P n) atTop (𝓝 0) := by
    have h2 := (almost_iff.mp hP).const_mul (c / ε)
    rw [mul_zero] at h2
    exact h2
  refine almost_of_le h1 fun n => ?_
  obtain ⟨T, hT, hle⟩ := h n
  have hcard : (0 : ℝ) < Fintype.card (A n) := Nat.cast_pos.mpr Fintype.card_pos
  refine (badShare_le T hT).trans ?_
  rw [div_le_iff₀ hcard, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

omit [∀ n, DecidableEq (A n)] in
theorem sum_card_le [∀ n, Nonempty (A n)] {m : ℕ} {P : (Σ n, A n) → Prop} {n : ℕ}
    (T : Fin m → Finset (A n)) (h : ∀ i, ∀ a ∈ T i, ¬ P ⟨n, a⟩) :
    ((∑ i, #(T i) : ℕ) : ℝ) ≤ m * (badShare P n * Fintype.card (A n)) := by
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun i _ => card_le_badShare (T i) (h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A labelling `Q` of the points by expanding components, which is invariant under the elements
`h i` of the group. The permutations `σ n i` agree with the action of `h i` at almost all points. -/
structure Components (φ : ∀ n, G → Equiv.Perm (A n)) {m : ℕ} (h : Fin m → G) where
  /-- The labelling. -/
  Q : ∀ n, A n → A n
  /-- The permutations. -/
  σ : ∀ n, Fin m → Equiv.Perm (A n)
  /-- The expansion constant. -/
  ε : ℝ
  /-- The expansion constant is positive. -/
  pos : 0 < ε
  /-- The components expand. -/
  expanding : ∀ n, Expanding ε (σ n) (Q n)
  /-- The permutations agree with the action. -/
  agree : ∀ i, ∀ᶠ x in almost A, move (fun n => σ n i) x = act φ (h i) x
  /-- The labelling is invariant. -/
  invariant : ∀ i, Invariant φ (move Q) (h i)

/-- **Existence of the components.** -/
theorem exists_components [∀ n, Nonempty (A n)] (hφ : AlmostAction φ) {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hmp : ((m : ℝ) - 1) ^ 2 < p) (h : Fin m → G) (ho : ∀ i, h i ^ p = 1)
    (hc : CentralFamily h) : Nonempty (Components φ h) := by
  obtain ⟨ε, hε, hpart⟩ := exists_partition hp hm hmp
  obtain ⟨D, hD⟩ : ∃ D : ∀ n, System p m (A n), ∀ n, D n = systemOf (φ n) h ho hc :=
    ⟨fun n => systemOf (φ n) h ho hc, fun _ => rfl⟩
  have hbad : ∀ᶠ x in almost A, x.2 ∉ (D x.1).bad := by
    have h1 : ∀ᶠ x in almost A, ∀ i j, i ≠ j → Regular (φ x.1) (pairGroup h i j) x.2 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun x hne => absurd hij hne
      · filter_upwards [almost_regular hφ (finite_closure_pair hp.pos (ho i) (ho j) (hc i j hij).1
          (hc i j hij).2)] with x hx _
        exact hx
    filter_upwards [h1] with x hx
    rw [hD]
    exact not_mem_bad ho hc hx
  have hagree : ∀ i, ∀ᶠ x in almost A, move (fun n => (D n).σ i) x = act φ (h i) x := by
    intro i
    have h1 : ((Subgroup.zpowers (h i) : Subgroup G) : Set G).Finite := by
      have h2 : IsOfFinOrder (h i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, ho i⟩
      have h3 : Finite (Subgroup.zpowers (h i)) := h2.finite_zpowers
      exact Set.toFinite _
    filter_upwards [almost_regular hφ h1] with x hx
    show (⟨x.1, (D x.1).σ i x.2⟩ : Σ n, A n) = ⟨x.1, φ x.1 (h i) x.2⟩
    rw [hD, systemOf_apply ho hc i hx]
  have hex : ∀ n, ∃ Q : A n → A n, Expanding ε (D n).σ Q ∧
      ∀ Q', Expanding ε (D n).σ Q' → crossings (D n).σ Q ≤ crossings (D n).σ Q' := by
    intro n
    obtain ⟨C, _, hC⟩ := hpart 1 one_pos
    obtain ⟨Q₀, hQ₀, _⟩ := hC (A n) (D n)
    obtain ⟨Q, hQ, hmin⟩ := Set.exists_min_image {Q | Expanding ε (D n).σ Q}
      (crossings (D n).σ) (Set.toFinite _) ⟨Q₀, hQ₀⟩
    exact ⟨Q, hQ, hmin⟩
  choose Q hQ hmin using hex
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (A n) := fun n => Nat.cast_pos.mpr Fintype.card_pos
  have hcross : Tendsto (fun n => (crossings (D n).σ (Q n) : ℝ) / Fintype.card (A n)) atTop
      (𝓝 0) := by
    refine tendsto_zero_of_le (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      fun δ hδ => ?_
    obtain ⟨C, hC0, hC⟩ := hpart δ hδ
    have h1 := (almost_iff.mp hbad).const_mul C
    rw [mul_zero] at h1
    refine ⟨_, h1, fun n => ?_⟩
    obtain ⟨Q', hQ', hle⟩ := hC (A n) (D n)
    have h2 : (crossings (D n).σ (Q n) : ℝ) ≤ crossings (D n).σ Q' :=
      Nat.cast_le.mpr (hmin n Q' hQ')
    have h3 := mul_le_mul_of_nonneg_left (card_le_badShare
      (P := fun x : Σ n, A n => x.2 ∉ (D x.1).bad) (D n).bad fun a ha => not_not.mpr ha) hC0
    rw [div_le_iff₀ (hcard n), add_mul, mul_assoc]
    exact (h2.trans hle).trans (add_le_add le_rfl h3)
  refine ⟨⟨Q, fun n => (D n).σ, ε, hε, hQ, hagree, fun i => ?_⟩⟩
  have h1 : ∀ᶠ x in almost A, Q x.1 ((D x.1).σ i x.2) = Q x.1 x.2 := by
    refine almost_of_le hcross fun n => ?_
    refine (badShare_le (Finset.univ.filter fun a => Q n ((D n).σ i a) ≠ Q n a) fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩).trans ?_
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact Finset.single_le_sum
      (f := fun i => #(Finset.univ.filter fun a => Q n ((D n).σ i a) ≠ Q n a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  filter_upwards [h1, hagree i] with x h2 h3
  show move Q (act φ (h i) x) = move Q x
  rw [← h3]
  exact congrArg (Sigma.mk x.1) h2

namespace Components

variable {m : ℕ} {h : Fin m → G} (K : Components φ h)

theorem stable {Λ : Type} {L : (Σ n, A n) → Λ} (hL : ∀ i, Invariant φ L (h i)) :
    ∀ᶠ x in almost A, ∀ i, K.Q x.1 (K.σ x.1 i x.2) = K.Q x.1 x.2 ∧
      L ⟨x.1, K.σ x.1 i x.2⟩ = L x := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [K.agree i, K.invariant i, hL i] with x h2 h3 h4
  constructor
  · have h5 : move K.Q (move (fun n => K.σ n i) x) = move K.Q x := by
      rw [h2]
      exact h3
    exact mk_injective x.1 h5
  · have h5 : L (move (fun n => K.σ n i) x) = L x := by
      rw [h2]
      exact h4
    exact h5

/-- **Domination.** An invariant labelling is a function of the component, at almost all points. -/
theorem dominate [∀ n, Nonempty (A n)] {Λ : Type} [Nonempty Λ] (L : (Σ n, A n) → Λ)
    (hL : ∀ i, Invariant φ L (h i)) :
    ∃ r : (Σ n, A n) → Λ, ∀ᶠ x in almost A, L x = r (move K.Q x) := by
  classical
  have h1 : ∀ n, ∃ r : A n → Λ,
      K.ε * (#(Finset.univ.filter fun a => L ⟨n, a⟩ ≠ r (K.Q n a)) : ℝ) ≤
        ((∑ i, #(Finset.univ.filter fun a => K.Q n (K.σ n i a) ≠ K.Q n a ∨
          L ⟨n, K.σ n i a⟩ ≠ L ⟨n, a⟩) : ℕ) : ℝ) := fun n =>
    (K.expanding n).exists_label K.pos fun a => L ⟨n, a⟩
  choose r hr using h1
  refine ⟨fun x => r x.1 x.2, almost_of_card K.pos (K.stable hL) fun n =>
    ⟨_, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
      (hr n).trans (sum_card_le _ fun i a ha hP => ?_)⟩⟩
  rcases (Finset.mem_filter.mp ha).2 with h2 | h2
  · exact h2 (hP i).1
  · exact h2 (hP i).2

/-- An invariant set that fills at most three quarters of every component is negligible. -/
theorem negligible [∀ n, Nonempty (A n)] {L : (Σ n, A n) → Prop} (hL : ∀ i, Invariant φ L (h i))
    (hsmall : ∀ n l, ∀ T : Finset (A n), (∀ a ∈ T, L ⟨n, a⟩ ∧ K.Q n a = l) →
      (#T : ℝ) ≤ 3 / 4 * (#(Finset.univ.filter fun a => K.Q n a = l) : ℝ)) :
    ∀ᶠ x in almost A, ¬ L x := by
  classical
  refine almost_of_card K.pos (K.stable hL) fun n =>
    ⟨Finset.univ.filter fun a => L ⟨n, a⟩, fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, not_not.mp ha⟩,
      ((K.expanding n).card_le_of_small _ fun l => hsmall n l _ fun a ha => ?_).trans
        (sum_card_le _ fun i a ha hP => ?_)⟩
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp h2).2, h3⟩
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp ha
    have h4 : L ⟨n, a⟩ := (Finset.mem_filter.mp h2).2
    rcases h3 with h3 | h3
    · refine h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have h5 : L ⟨n, K.σ n i a⟩ = L ⟨n, a⟩ := (hP i).2
      rw [h5]
      exact h4
    · exact h3 (hP i).1

end Components

end Components

end GkpCommuting

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CyclicMeasureFreeFactors.Linear
public import CyclicMeasureFreeFactors.Chains

/-!
# Exchange of edges

A free group acts freely on `X`, and `g` is an element of infinite order. Every orbit of `⟨g⟩` is cut into
finite intervals, and every interval has a *level*, a natural number (`LevelData`). In every interval one
edge of the graph of the action is chosen that is used by the path of the interval.

*Suppose that every other interval whose path uses the chosen edge of an interval `J` has a level above that
of `J`. Join the first points of the intervals by the kept edges only, and let `S` be the relation that we
get on the set of first points. Then the orbit relation of the free group is the free product of the orbit
relation of `⟨g⟩` and `S`* (`disjoint_complement`, `sup_complement`).

The reason is that the matrix "path of the interval `J`, chosen edge of the interval `J'`" is triangular
with respect to the levels, with non-zero diagonal. So the paths of the intervals and the edges that are not
chosen form together a basis of the chains.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open Finsupp

section Triangular

variable {k : Type*} [Field k] {E X : Type*}

theorem single_eq_smul_single (a : E) (b : k) : (single a b : E →₀ k) = b • single a 1 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A combination of the rows of a triangular matrix that vanishes on all pivots is `0`. -/
theorem eq_zero_of_triangular {Y : Set X} (f : X → E →₀ k) (e : X → E) (lev : X → ℕ)
    (hdiag : ∀ y ∈ Y, f y (e y) ≠ 0)
    (htri : ∀ y ∈ Y, ∀ y' ∈ Y, f y (e y') ≠ 0 → y = y' ∨ lev y' < lev y)
    {v : E →₀ k} (hv : v ∈ Submodule.span k (f '' Y)) (hv' : ∀ y ∈ Y, v (e y) = 0) : v = 0 := by
  classical
  rw [Finsupp.mem_span_image_iff_linearCombination] at hv
  obtain ⟨c, hc, rfl⟩ := hv
  rw [Finsupp.mem_supported] at hc
  have hcY : ∀ y ∈ c.support, y ∈ Y := fun y hy => hc hy
  by_contra hne
  have hc0 : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hne (map_zero _)
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image c.support lev hc0
  have h := hv' y₀ (hcY y₀ hy₀)
  rw [linearCombination_apply, Finsupp.sum, _root_.sum_apply, Finset.sum_eq_single y₀] at h
  · rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at h
    exact h.elim (Finsupp.mem_support_iff.1 hy₀) (hdiag y₀ (hcY y₀ hy₀))
  · intro y hy hyne
    by_contra hcon
    have h1 : f y (e y₀) ≠ 0 := fun h0 => hcon (by rw [_root_.smul_apply, h0, smul_zero])
    rcases htri y (hcY y hy) y₀ (hcY y₀ hy₀) h1 with h2 | h2
    · exact hyne h2
    · have := hmax y hy
      omega
  · intro h0
    exact absurd hy₀ h0

/-- The rows of a triangular matrix and the unit vectors off the pivots span everything. -/
theorem eq_top_of_triangular {Y : Set X} (f : X → E →₀ k) (e : X → E) (lev : X → ℕ)
    (hdiag : ∀ y ∈ Y, f y (e y) ≠ 0)
    (htri : ∀ y ∈ Y, ∀ y' ∈ Y, f y (e y') ≠ 0 → y = y' ∨ lev y' < lev y)
    (W : Submodule k (E →₀ k)) (hf : ∀ y ∈ Y, f y ∈ W)
    (hW : ∀ a : E, (∀ y ∈ Y, a ≠ e y) → (single a 1 : E →₀ k) ∈ W) : W = ⊤ := by
  classical
  have hsum : ∀ v : E →₀ k, (∀ a ∈ v.support, (single a 1 : E →₀ k) ∈ W) → v ∈ W := by
    intro v h
    have h1 : ∑ a ∈ v.support, single a (v a) = v := Finsupp.sum_single v
    rw [← h1]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [single_eq_smul_single]
    exact W.smul_mem _ (h a ha)
  have key : ∀ n : ℕ, ∀ y ∈ Y, lev y = n → (single (e y) 1 : E →₀ k) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy hyn
      have h2 : (f y).erase (e y) ∈ W := by
        refine hsum _ fun a ha => ?_
        rw [Finsupp.support_erase, Finset.mem_erase, mem_support_iff] at ha
        by_cases hY : ∀ y' ∈ Y, a ≠ e y'
        · exact hW a hY
        · push Not at hY
          obtain ⟨y', hy', rfl⟩ := hY
          rcases htri y hy y' hy' ha.2 with h | h
          · exact absurd (by rw [h]) ha.1
          · exact ih (lev y') (by omega) y' hy' rfl
      have h4 : (single (e y) (f y (e y)) : E →₀ k) ∈ W := by
        have := W.sub_mem (hf y hy) h2
        rwa [Finsupp.erase_eq_sub_single, sub_sub_cancel] at this
      have h5 : (single (e y) 1 : E →₀ k) = (f y (e y))⁻¹ • single (e y) (f y (e y)) := by
        rw [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ (hdiag y hy)]
      rw [h5]
      exact W.smul_mem _ h4
  refine eq_top_iff.2 fun v _ => hsum v fun a _ => ?_
  by_cases hY : ∀ y ∈ Y, a ≠ e y
  · exact hW a hY
  · push Not at hY
    obtain ⟨y, hy, rfl⟩ := hY
    exact key _ y hy rfl

end Triangular

section Coset

variable {k : Type*} [Field k] {β : Type*}

/-- The sum of the coefficients on a left coset of `⟨g⟩`, written as a sum over a window that is long
enough. -/
theorem mapDomain_coset_eq_sum {g : FreeGroup β} (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) (s : β)
    (a : FreeGroup β) (c : β × FreeGroup β →₀ k) {r p L : ℕ}
    (hc : ∀ n : ℤ, c (s, a * g ^ n) ≠ 0 → |n| ≤ r) (hp : r ≤ p) (hL : p + r < L) :
    mapDomain (Prod.map id (QuotientGroup.mk : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g)) c
        (s, QuotientGroup.mk a) = ∑ i ∈ Finset.range L, c (s, a * g ^ ((p : ℤ) - i)) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => (s, a * g ^ ((p : ℤ) - i))) (Finset.range L : Set ℕ) := by
    intro i _ j _ hij
    have h1 : a * g ^ ((p : ℤ) - i) = a * g ^ ((p : ℤ) - j) := congrArg Prod.snd hij
    have h2 : g ^ (((p : ℤ) - i) - ((p : ℤ) - j)) = 1 := by
      rw [zpow_sub, mul_left_cancel h1, mul_inv_cancel]
    have := hg _ h2
    omega
  have hmem : ∀ n : ℤ, (QuotientGroup.mk (a * g ^ n) : FreeGroup β ⧸ Subgroup.zpowers g) =
      QuotientGroup.mk a := by
    intro n
    refine (QuotientGroup.eq.2 ?_).symm
    rw [inv_mul_cancel_left]
    exact Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩
  have h1 : mapDomain (Prod.map id (QuotientGroup.mk : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g)) c
      (s, QuotientGroup.mk a) =
      ∑ e ∈ c.support with (e.1, (QuotientGroup.mk e.2 : FreeGroup β ⧸ Subgroup.zpowers g)) =
        (s, QuotientGroup.mk a), c e := by
    rw [mapDomain_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.single_apply]
    exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl
  rw [h1, ← Finset.sum_image (f := fun e => c e) hinj]
  refine Finset.sum_subset ?_ ?_
  · rintro ⟨s', w⟩ hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hs : s' = s := congrArg Prod.fst hw2
    have hq : (QuotientGroup.mk a : FreeGroup β ⧸ Subgroup.zpowers g) = QuotientGroup.mk w :=
      (congrArg Prod.snd hw2).symm
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 hq)
    have hw3 : w = a * g ^ n := by rw [hn, mul_inv_cancel_left]
    subst hs
    subst hw3
    have hnr := abs_le.1 (hc n (Finsupp.mem_support_iff.1 hw1))
    refine Finset.mem_image.2 ⟨((p : ℤ) - n).toNat, Finset.mem_range.2 (by omega), ?_⟩
    have h2 : ((((p : ℤ) - n).toNat : ℕ) : ℤ) = p - n := Int.toNat_of_nonneg (by omega)
    show (s', a * g ^ ((p : ℤ) - (((p : ℤ) - n).toNat : ℕ))) = _
    rw [h2, sub_sub_cancel]
  · intro e he he'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    by_contra hcon
    refine he' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hcon, ?_⟩)
    show (s, _) = (s, _)
    rw [hmem]

end Coset

/-- The orbits of `⟨g⟩` in `X` cut into finite intervals with levels. The interval of a point `x` has the
level `lev x` and `len (lev x)` points, and `x` has the place `idx x` in it, counted from `0`. In the
interval with the first point `y` the point at the place `pick y` is chosen, at least `r` steps away from
both ends. For the elements `q` of a given set `Q` that are not in `⟨g⟩` the point `q v` has a higher level
than the chosen point `v`. -/
structure LevelData {β : Type*} (g : FreeGroup β) (Q : Set (FreeGroup β)) (r : ℕ) (X : Type*)
    [MulAction (FreeGroup β) X] where
  /-- the level of a point -/
  lev : X → ℕ
  /-- the length of the intervals of a level -/
  len : ℕ → ℕ
  /-- the place of a point in its interval -/
  idx : X → ℕ
  /-- the place of the chosen point -/
  pick : X → ℕ
  idx_lt : ∀ x, idx x < len (lev x)
  inside : ∀ (x : X) (i : ℤ), 0 ≤ (idx x : ℤ) + i → (idx x : ℤ) + i < len (lev x) →
    (idx (g ^ i • x) : ℤ) = idx x + i ∧ lev (g ^ i • x) = lev x
  next : ∀ x, idx x = 0 → idx (g ^ len (lev x) • x) = 0
  le_pick : ∀ y, idx y = 0 → r ≤ pick y
  pick_lt : ∀ y, idx y = 0 → pick y + r < len (lev y)
  pick_good : ∀ y, idx y = 0 → ∀ q ∈ Q, q ∉ Subgroup.zpowers g → lev y < lev (q • g ^ pick y • y)

namespace LevelData

variable {k : Type*} [Field k] {β : Type*} {X : Type*} [MulAction (FreeGroup β) X]
variable {g : FreeGroup β} {Q : Set (FreeGroup β)} {r : ℕ} (D : LevelData g Q r X)
variable (s₀ : β) (a : FreeGroup β)

/-- The edge that is removed for the interval with the first point `y`. -/
def edge (y : X) : β × X := (s₀, a • g ^ D.pick y • y)

/-- The removed edges. -/
def removed : Set (β × X) := {e | ∃ y, D.idx y = 0 ∧ e = D.edge s₀ a y}

/-- The relation generated by the edges that are kept. -/
def keptRel : Setoid X :=
  Relation.EqvGen.setoid fun x z => ∃ s : β, (s, x) ∉ D.removed s₀ a ∧ z = FreeGroup.of s • x

/-- The relation generated by the kept edges, on the set of the first points of the intervals. -/
def complement : Setoid X where
  r x y := x = y ∨ (D.idx x = 0 ∧ D.idx y = 0 ∧ D.keptRel s₀ a x y)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, Setoid.symm' _ h3⟩
    · rintro x y z (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h4, h5, h6⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h5, Setoid.trans' _ h3 h6⟩

theorem complement_iff {x y : X} :
    D.complement s₀ a x y ↔ x = y ∨ (D.idx x = 0 ∧ D.idx y = 0 ∧ D.keptRel s₀ a x y) := Iff.rfl

theorem complement_le_keptRel : D.complement s₀ a ≤ D.keptRel s₀ a := by
  rintro x y (rfl | ⟨_, _, h⟩)
  · exact Setoid.refl' _ x
  · exact h

theorem keptRel_smul {s : β} {x : X} (h : (s, x) ∉ D.removed s₀ a) :
    D.keptRel s₀ a x (FreeGroup.of s • x) :=
  Relation.EqvGen.rel _ _ ⟨s, h, rfl⟩

theorem keptRel_le : D.keptRel s₀ a ≤ MulAction.orbitRel (FreeGroup β) X := by
  refine Setoid.eqvGen_le ?_
  rintro x z ⟨s, _, rfl⟩
  exact Setoid.symm' _ (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x (FreeGroup.of s)))

/-- The first point of the interval of `x`. -/
def start (x : X) : X := g ^ (-(D.idx x : ℤ)) • x

theorem smul_start (x : X) : g ^ (D.idx x : ℤ) • D.start x = x := by
  rw [start, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

theorem start_spec (x : X) : D.idx (D.start x) = 0 ∧ D.lev (D.start x) = D.lev x := by
  have h0 := D.idx_lt x
  have h := D.inside x (-(D.idx x : ℤ)) (by omega) (by omega)
  refine ⟨?_, h.2⟩
  have h1 := h.1
  rw [add_neg_cancel] at h1
  exact_mod_cast h1

theorem start_eq_self {x : X} (h : D.idx x = 0) : D.start x = x := by
  rw [start, h, Nat.cast_zero, neg_zero, zpow_zero, one_smul]

/-- The chain of the path of the interval with the first point `y`. -/
noncomputable def path (k : Type*) [Field k] (y : X) : β × X →₀ k := chain k (g ^ D.len (D.lev y)) y

theorem boundary_path (y : X) :
    boundary k β X (D.path k y) = single (g ^ D.len (D.lev y) • y) 1 - single y 1 :=
  boundary_chain _ y

/-- One step along `g` does not change the first point or leads to the next interval. -/
theorem single_start_sub_mem (x : X) :
    (single (D.start (g • x)) 1 - single (D.start x) 1 : X →₀ k) ∈
      (Submodule.span k (D.path k '' {y | D.idx y = 0})).map (boundary k β X) := by
  have h0 := D.idx_lt x
  by_cases h : D.idx x + 1 < D.len (D.lev x)
  · have h1 := (D.inside x 1 (by omega) (by omega)).1
    rw [zpow_one] at h1
    have h2 : D.start (g • x) = D.start x := by
      rw [start, start, h1, smul_smul, ← zpow_add_one]
      congr 2
      omega
    rw [h2, sub_self]
    exact Submodule.zero_mem _
  · have hL : D.len (D.lev x) = D.idx x + 1 := by omega
    obtain ⟨hs1, hs2⟩ := D.start_spec x
    have h1 : g ^ D.len (D.lev (D.start x)) • D.start x = g • x := by
      rw [hs2, hL, pow_succ', mul_smul, ← zpow_natCast, D.smul_start]
    have h2 : D.start (g • x) = g • x := by
      refine D.start_eq_self ?_
      rw [← h1]
      exact D.next _ hs1
    refine ⟨D.path k (D.start x), Submodule.subset_span ⟨_, hs1, rfl⟩, ?_⟩
    rw [boundary_path, h1, h2]

theorem mapDomain_start_mem {ξ : X →₀ k}
    (hξ : ξ ∈ diffSpan k (MulAction.orbitRel (Subgroup.zpowers g) X)) :
    mapDomain D.start ξ ∈
      (Submodule.span k (D.path k '' {y | D.idx y = 0})).map (boundary k β X) := by
  set N := (Submodule.span k (D.path k '' {y | D.idx y = 0})).map (boundary k β X) with hN
  have hpow : ∀ (n : ℤ) (x : X),
      (single (D.start (g ^ n • x)) 1 - single (D.start x) 1 : X →₀ k) ∈ N := by
    intro n x
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h := N.add_mem (D.single_start_sub_mem (k := k) (g ^ (i : ℤ) • x)) ih
      rwa [sub_add_sub_cancel, smul_smul, ← zpow_one_add, add_comm] at h
    | pred i ih =>
      have h := N.sub_mem ih (D.single_start_sub_mem (k := k) (g ^ (-(i : ℤ) - 1) • x))
      rwa [smul_smul, ← zpow_one_add, add_sub_cancel, sub_sub_sub_cancel_left] at h
  have hle : diffSpan k (MulAction.orbitRel (Subgroup.zpowers g) X) ≤
      N.comap (lmapDomain k k D.start) := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨x, y, hxy, rfl⟩
    obtain ⟨⟨h, hh⟩, hx⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    have hx' : g ^ n • y = x := hx
    show lmapDomain k k D.start (single x 1 - single y 1) ∈ N
    rw [map_sub, lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single, ← hx']
    exact hpow n y
  exact hle hξ

theorem mapDomain_start_eq {ξ : X →₀ k} (hξ : ξ ∈ diffSpan k (D.complement s₀ a)) :
    mapDomain D.start ξ = ξ := by
  have hle : diffSpan k (D.complement s₀ a) ≤
      LinearMap.ker (lmapDomain k k D.start - LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨x, y, hxy, rfl⟩
    show (lmapDomain k k D.start - LinearMap.id : (X →₀ k) →ₗ[k] (X →₀ k))
      (single x 1 - single y 1) = 0
    rw [LinearMap.sub_apply, map_sub, lmapDomain_apply, lmapDomain_apply, mapDomain_single,
      mapDomain_single, LinearMap.id_apply]
    rcases (D.complement_iff s₀ a).1 hxy with rfl | ⟨hx, hy, _⟩
    · simp
    · rw [D.start_eq_self hx, D.start_eq_self hy, sub_self]
  have h : (lmapDomain k k D.start - LinearMap.id : (X →₀ k) →ₗ[k] (X →₀ k)) ξ = 0 := hle hξ
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
  exact h

theorem diffSpan_complement_le : diffSpan k (D.complement s₀ a) ≤
    (supported k k (D.removed s₀ a)ᶜ).map (boundary k β X) := by
  refine (diffSpan_mono (D.complement_le_keptRel s₀ a)).trans (diffSpan_eqvGen_le _ _ ?_)
  rintro x z ⟨s, hs, rfl⟩
  refine ⟨-single (s, x) 1, Submodule.neg_mem _ (single_mem_supported _ _ hs), ?_⟩
  rw [map_neg, boundary_single, neg_sub]

section Main

variable (hfree : ∀ (γ : FreeGroup β) (x : X), γ • x = x → γ = 1)
  (hsmall : ∀ n : ℤ, chain k g (1 : FreeGroup β) (s₀, a * g ^ n) ≠ 0 → |n| ≤ r)

include hfree hsmall

theorem triangular (hQ : ∀ q, chain k g (1 : FreeGroup β) (s₀, a * q⁻¹) ≠ 0 → q ∈ Q)
    {y y' : X} (hy : D.idx y = 0) (hy' : D.idx y' = 0)
    (h : D.path k y (D.edge s₀ a y') ≠ 0) : y = y' ∨ D.lev y' < D.lev y := by
  rw [path, chain_pow, _root_.sum_apply] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hi' : i < D.len (D.lev y) := Finset.mem_range.1 hi
  obtain ⟨w, hw, hw0⟩ := exists_smul_of_chain_ne_zero hfree hne
  have hqv : (w⁻¹ * a) • g ^ D.pick y' • y' = g ^ i • y := by
    rw [mul_smul, ← hw, inv_smul_smul]
  have hq0 : chain k g (1 : FreeGroup β) (s₀, a * (w⁻¹ * a)⁻¹) ≠ 0 := by
    have : a * (w⁻¹ * a)⁻¹ = w := by group
    rwa [this]
  have hin := D.inside y i (by omega) (by rw [hy]; exact_mod_cast (by omega : 0 + i < _))
  rw [zpow_natCast, hy, Nat.cast_zero, zero_add] at hin
  by_cases hq : w⁻¹ * a ∈ Subgroup.zpowers g
  · left
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hq
    have hnr : |-n| ≤ r := by
      refine hsmall (-n) ?_
      rwa [← hn, ← zpow_neg] at hq0
    rw [abs_neg] at hnr
    have hnr' := abs_le.1 hnr
    have h1 := D.le_pick y' hy'
    have h2 := D.pick_lt y' hy'
    have hin' := D.inside y' (n + D.pick y') (by omega) (by omega)
    have h3 : g ^ (n + D.pick y' : ℤ) • y' = g ^ i • y := by
      rw [zpow_add, mul_smul, zpow_natCast, hn, hqv]
    rw [h3, hy', Nat.cast_zero, zero_add] at hin'
    have h4 : (n + D.pick y' : ℤ) = i := by rw [← hin'.1, ← hin.1]
    rw [h4, zpow_natCast] at h3
    exact (smul_left_cancel _ h3).symm
  · right
    have h1 := D.pick_good y' hy' _ (hQ _ hq0) hq
    rw [hqv, hin.2] at h1
    exact h1

theorem path_edge_ne_zero (hg : ∀ n : ℤ, g ^ n = 1 → n = 0)
    (hκ : mapDomain (Prod.map id
        (QuotientGroup.mk : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g))
      (chain k g (1 : FreeGroup β)) (s₀, QuotientGroup.mk a) ≠ 0)
    {y : X} (hy : D.idx y = 0) : D.path k y (D.edge s₀ a y) ≠ 0 := by
  rw [mapDomain_coset_eq_sum hg s₀ a _ hsmall (D.le_pick y hy) (D.pick_lt y hy)] at hκ
  rw [path, chain_pow, _root_.sum_apply]
  convert hκ using 2 with i _
  have h1 : a • g ^ D.pick y • y = (a * g ^ ((D.pick y : ℤ) - i)) • g ^ i • y := by
    rw [smul_smul, smul_smul, mul_assoc, ← zpow_natCast g i, ← zpow_add, sub_add_cancel, zpow_natCast]
  rw [edge, h1, chain_apply hfree]

variable (hg : ∀ n : ℤ, g ^ n = 1 → n = 0)
  (hQ : ∀ q, chain k g (1 : FreeGroup β) (s₀, a * q⁻¹) ≠ 0 → q ∈ Q)
  (hκ : mapDomain (Prod.map id
      (QuotientGroup.mk : FreeGroup β → FreeGroup β ⧸ Subgroup.zpowers g))
    (chain k g (1 : FreeGroup β)) (s₀, QuotientGroup.mk a) ≠ 0)

include hg hQ hκ

/-- **The complement is free from the orbits of `⟨g⟩`.** -/
theorem disjoint_complement :
    Disjoint (diffSpan k (MulAction.orbitRel (Subgroup.zpowers g) X))
      (diffSpan k (D.complement s₀ a)) := by
  refine Submodule.disjoint_def.2 fun ξ h1 h2 => ?_
  have h3 := D.mapDomain_start_mem h1
  rw [D.mapDomain_start_eq s₀ a h2] at h3
  obtain ⟨v, hv, hvξ⟩ := h3
  obtain ⟨u, hu, huξ⟩ := D.diffSpan_complement_le s₀ a h2
  have huv : v = u := boundary_injective hfree (hvξ.trans huξ.symm)
  have hv0 : v = 0 := by
    refine eq_zero_of_triangular (D.path k) (D.edge s₀ a) D.lev
      (fun y hy => D.path_edge_ne_zero s₀ a hfree hsmall hg hκ hy)
      (fun y hy y' hy' h => D.triangular s₀ a hfree hsmall hQ hy hy' h) hv fun y hy => ?_
    rw [huv]
    have hu' := (Finsupp.mem_supported' (R := k) u).1 hu
    exact hu' _ fun hcon => hcon ⟨y, hy, rfl⟩
  rw [← hvξ, hv0, map_zero]

/-- **The complement and the orbits of `⟨g⟩` generate the orbits of the free group.** -/
theorem sup_complement :
    MulAction.orbitRel (Subgroup.zpowers g) X ⊔ D.complement s₀ a =
      MulAction.orbitRel (FreeGroup β) X := by
  classical
  set T := MulAction.orbitRel (Subgroup.zpowers g) X ⊔ D.complement s₀ a with hT
  have hT1 : MulAction.orbitRel (Subgroup.zpowers g) X ≤ T := le_sup_left
  have hT2 : D.complement s₀ a ≤ T := le_sup_right
  have hTg : ∀ (n : ℤ) (x : X), T (g ^ n • x) x := fun n x =>
    hT1 (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨g ^ n, Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩⟩, rfl⟩))
  refine le_antisymm (sup_le ?_ ((D.complement_le_keptRel s₀ a).trans (D.keptRel_le s₀ a))) ?_
  · intro x y hxy
    obtain ⟨h, hx⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨h, hx⟩)
  -- first points of intervals
  have key : ∀ (γ : FreeGroup β) (y : X), D.idx y = 0 → D.idx (γ • y) = 0 → T (γ • y) y := by
    intro γ y hy hγy
    let χ : X → k := fun z =>
      if ∃ y', D.idx y' = 0 ∧ D.keptRel s₀ a y' z ∧ T y' y then 1 else 0
    have hχ : ∀ {z z' : X}, ((∃ y', D.idx y' = 0 ∧ D.keptRel s₀ a y' z ∧ T y' y) ↔
        ∃ y', D.idx y' = 0 ∧ D.keptRel s₀ a y' z' ∧ T y' y) → χ z = χ z' := by
      intro z z' h
      simp only [χ, h]
    have hχY : ∀ z, D.idx z = 0 →
        ((∃ y', D.idx y' = 0 ∧ D.keptRel s₀ a y' z ∧ T y' y) ↔ T z y) := by
      intro z hz
      constructor
      · rintro ⟨y', h1, h2, h3⟩
        exact Setoid.trans' _ (Setoid.symm' _ (hT2 (Or.inr ⟨h1, hz, h2⟩))) h3
      · intro h
        exact ⟨z, hz, Setoid.refl' _ z, h⟩
    have hW : LinearMap.ker ((linearCombination k χ).comp (boundary k β X)) = ⊤ := by
      refine eq_top_of_triangular (Y := {y | D.idx y = 0}) (D.path k) (D.edge s₀ a) D.lev
        (fun y hy => D.path_edge_ne_zero s₀ a hfree hsmall hg hκ hy)
        (fun y hy y' hy' h => D.triangular s₀ a hfree hsmall hQ hy hy' h) _ ?_ ?_
      · intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, boundary_path, map_sub, linearCombination_single,
          linearCombination_single, one_smul, one_smul, sub_eq_zero]
        have hz' := D.next z hz
        refine hχ ?_
        rw [hχY z hz, hχY _ hz']
        have h1 := hTg (D.len (D.lev z) : ℤ) z
        rw [zpow_natCast] at h1
        exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ h1) h, fun h => Setoid.trans' _ h1 h⟩
      · rintro ⟨s, x⟩ hx
        have hx' : (s, x) ∉ D.removed s₀ a := by
          rintro ⟨y', hy', h⟩
          exact hx y' hy' h
        rw [LinearMap.mem_ker, LinearMap.comp_apply, boundary_single, map_sub, linearCombination_single,
          linearCombination_single, one_smul, one_smul, sub_eq_zero]
        have h1 := D.keptRel_smul s₀ a hx'
        refine hχ ⟨?_, ?_⟩
        · rintro ⟨y', h2, h3, h4⟩
          exact ⟨y', h2, Setoid.trans' _ h3 (Setoid.symm' _ h1), h4⟩
        · rintro ⟨y', h2, h3, h4⟩
          exact ⟨y', h2, Setoid.trans' _ h3 h1, h4⟩
    have h1 : chain k γ y ∈ LinearMap.ker ((linearCombination k χ).comp (boundary k β X)) := by
      rw [hW]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.comp_apply, boundary_chain, map_sub, linearCombination_single,
      linearCombination_single, one_smul, one_smul, sub_eq_zero] at h1
    have h2 : χ y = 1 := ite_eq_left ((hχY y hy).2 (Setoid.refl' _ y))
    rw [h2] at h1
    by_contra hcon
    have h3 : χ (γ • y) = 0 := ite_eq_right fun h => hcon ((hχY _ hγy).1 h)
    rw [h3] at h1
    exact zero_ne_one h1
  -- all points
  intro x z hxz
  have hstart : ∀ x, T x (D.start x) := by
    intro x
    have h := hTg (D.idx x : ℤ) (D.start x)
    rwa [D.smul_start] at h
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxz)
  have h1 : (g ^ (-(D.idx x : ℤ)) * γ * g ^ (D.idx z : ℤ)) • D.start z = D.start x := by
    rw [mul_smul, mul_smul, D.smul_start, hγ]
    rfl
  have h2 := key (g ^ (-(D.idx x : ℤ)) * γ * g ^ (D.idx z : ℤ)) (D.start z) (D.start_spec z).1
    (by rw [h1]; exact (D.start_spec x).1)
  rw [h1] at h2
  exact Setoid.trans' _ (hstart x) (Setoid.trans' _ h2 (Setoid.symm' _ (hstart z)))

end Main

end LevelData

end CyclicMeasureFreeFactors

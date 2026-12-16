import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Commuting elements in free groups

Three facts about a free group `F`, all from the Nielsen-Schreier theorem.

* `comm_of_solvable`: if `F` is soluble, it is abelian.
* `comm_trans`: if `x` and `y` commute with the same `a ≠ 1`, they commute with each other.
* `comm_of_normal`: if `F` has an abelian normal subgroup that is not trivial, `F` is abelian.
-/

namespace GroupApproximation.Plotkin

/-- A free group with two different free generators is not soluble: it maps onto the group of all
permutations of five points. -/
theorem freeGroup_not_solvable {X : Type*} {x y : X} (hxy : x ≠ y) :
    ¬ IsSolvable (FreeGroup X) := by
  classical
  intro hsol
  let s : Equiv.Perm (Fin 5) := finRotate 5
  let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have htop : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 5))) = ⊤ :=
    Equiv.Perm.closure_prime_cycle_swap (by rw [Fintype.card_fin]; exact Nat.prime_five)
      (isCycle_finRotate (n := 3)) (support_finRotate (n := 3)) ⟨0, 1, by decide, rfl⟩
  let g : X → Equiv.Perm (Fin 5) := fun i => if i = x then s else t
  have hle : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 5))) ≤ (FreeGroup.lift g).range := by
    rw [Subgroup.closure_le]
    intro p hp
    rcases hp with hp | hp
    · rw [hp]
      exact ⟨FreeGroup.of x, FreeGroup.lift_apply_of.trans (if_pos rfl)⟩
    · rw [Set.mem_singleton_iff.mp hp]
      exact ⟨FreeGroup.of y, FreeGroup.lift_apply_of.trans (if_neg hxy.symm)⟩
  rw [htop] at hle
  have hsurj : Function.Surjective (FreeGroup.lift g) := fun p => hle (Subgroup.mem_top p)
  exact Equiv.Perm.fin_5_not_solvable (solvable_of_surjective hsurj)

/-- A free group without two different free generators consists of the powers of one element. -/
theorem freeGroup_cyclic {X : Type*} (h : ∀ x y : X, x = y) :
    ∃ w : FreeGroup X, ∀ g : FreeGroup X, g ∈ Subgroup.zpowers w := by
  have key : ∀ w : FreeGroup X, (∀ x : X, FreeGroup.of x ∈ Subgroup.zpowers w) →
      ∀ g : FreeGroup X, g ∈ Subgroup.zpowers w := by
    intro w hw g
    have hle : Subgroup.closure (Set.range (FreeGroup.of : X → FreeGroup X)) ≤
        Subgroup.zpowers w := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact hw x
    rw [FreeGroup.closure_range_of] at hle
    exact hle (Subgroup.mem_top g)
  rcases isEmpty_or_nonempty X with hX | ⟨x⟩
  · exact ⟨1, key 1 fun x => (hX.false x).elim⟩
  · refine ⟨FreeGroup.of x, key _ fun y => ?_⟩
    rw [h y x]
    exact Subgroup.mem_zpowers _

/-- Two powers of one element commute. -/
theorem comm_of_mem_zpowers {G : Type*} [Group G] {w g h : G} (hg : g ∈ Subgroup.zpowers w)
    (hh : h ∈ Subgroup.zpowers w) : g * h = h * g := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  exact ((Commute.refl w).zpow_zpow m n).eq

/-- A soluble free group consists of the powers of one element. -/
theorem exists_zpowers_of_solvable (G : Type*) [Group G] [IsFreeGroup G] (hsol : IsSolvable G) :
    ∃ w : G, ∀ g : G, g ∈ Subgroup.zpowers w := by
  have e : G ≃* FreeGroup (IsFreeGroup.Generators G) := IsFreeGroup.toFreeGroup G
  have hX : ∀ x y : IsFreeGroup.Generators G, x = y := by
    intro x y
    by_contra hxy
    exact freeGroup_not_solvable hxy
      (solvable_of_surjective (f := e.toMonoidHom) e.surjective)
  obtain ⟨w, hw⟩ := freeGroup_cyclic hX
  refine ⟨e.symm w, fun g => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hw (e g))
  refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
  rw [← map_zpow, hn, e.symm_apply_apply]

/-- A soluble free group is abelian. -/
theorem comm_of_solvable (G : Type*) [Group G] [IsFreeGroup G] (hsol : IsSolvable G) (g h : G) :
    g * h = h * g := by
  obtain ⟨w, hw⟩ := exists_zpowers_of_solvable G hsol
  exact comm_of_mem_zpowers (hw g) (hw h)

/-- Two commuting elements of a free group are powers of one element. -/
theorem exists_common_root {F : Type*} [Group F] [IsFreeGroup F] {a b : F}
    (hab : a * b = b * a) : ∃ (w : F) (m n : ℤ), w ^ m = a ∧ w ^ n = b := by
  let A : Subgroup F := Subgroup.closure ({a, b} : Set F)
  have hcomm : ∀ x ∈ ({a, b} : Set F), ∀ y ∈ ({a, b} : Set F), x * y = y * x := by
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy]
    · rw [hx, Set.mem_singleton_iff.mp hy, hab]
    · rw [Set.mem_singleton_iff.mp hx, hy, hab]
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  have hsol : IsSolvable A :=
    isSolvable_of_comm (isMulCommutative_iff.mp (Subgroup.isMulCommutative_closure hcomm))
  obtain ⟨w, hw⟩ := exists_zpowers_of_solvable A hsol
  have ha : a ∈ A := Subgroup.subset_closure (Set.mem_insert a {b})
  have hb : b ∈ A := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hw ⟨a, ha⟩)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hw ⟨b, hb⟩)
  exact ⟨w, m, n, congrArg Subtype.val hm, congrArg Subtype.val hn⟩

/-- In a free group with two different free generators only 1 commutes with everything. -/
theorem eq_one_of_central {X : Type*} {x y : X} (hxy : x ≠ y) {z : FreeGroup X}
    (hz : ∀ g : FreeGroup X, g * z = z * g) : z = 1 := by
  classical
  -- `p g` counts the letter `y` in `g`, with signs
  let q : FreeGroup X →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = y then Multiplicative.ofAdd (1 : ℤ) else 1
  let p : FreeGroup X → ℤ := fun g => (q g).toAdd
  have hpow : ∀ (g : FreeGroup X) (k : ℤ), p (g ^ k) = k * p g := by
    intro g k
    change (q (g ^ k)).toAdd = k * (q g).toAdd
    rw [map_zpow, Int.toAdd_zpow, mul_comm]
  have hpx : p (FreeGroup.of x) = 0 := by
    change (q (FreeGroup.of x)).toAdd = 0
    have : q (FreeGroup.of x) = 1 := FreeGroup.lift_apply_of.trans (if_neg hxy)
    rw [this, toAdd_one]
  have hpy : p (FreeGroup.of y) = 1 := by
    change (q (FreeGroup.of y)).toAdd = 1
    have : q (FreeGroup.of y) = Multiplicative.ofAdd (1 : ℤ) :=
      FreeGroup.lift_apply_of.trans (if_pos rfl)
    rw [this, toAdd_ofAdd]
  -- `z` is a power of a root of `x`, so it does not count any `y`
  have hpz : p z = 0 := by
    obtain ⟨w, m, n, hm, hn⟩ := exists_common_root (hz (FreeGroup.of x))
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hm
      exact FreeGroup.of_ne_one x hm.symm
    have hw : m * p w = 0 := by rw [← hpow, hm, hpx]
    rw [← hn, hpow, (mul_eq_zero.mp hw).resolve_left hm0, mul_zero]
  -- `z` is a power of a root of `y`, and this root does count `y`
  obtain ⟨u, l, k, hl, hk⟩ := exists_common_root (hz (FreeGroup.of y))
  have hu : l * p u = 1 := by rw [← hpow, hl, hpy]
  have hu0 : p u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact zero_ne_one hu
  have hk0 : k * p u = 0 := by rw [← hpow, hk, hpz]
  rw [← hk, (mul_eq_zero.mp hk0).resolve_right hu0, zpow_zero]

/-- A free group in which some `z ≠ 1` commutes with everything is abelian. -/
theorem comm_of_central {G : Type*} [Group G] [IsFreeGroup G] {z : G} (hz : z ≠ 1)
    (hc : ∀ g : G, g * z = z * g) (g h : G) : g * h = h * g := by
  have e : G ≃* FreeGroup (IsFreeGroup.Generators G) := IsFreeGroup.toFreeGroup G
  rcases Classical.em (∃ x y : IsFreeGroup.Generators G, x ≠ y) with ⟨x, y, hxy⟩ | hX
  · have hz1 : e z = 1 := by
      refine eq_one_of_central hxy fun a => ?_
      obtain ⟨b, rfl⟩ := e.surjective a
      rw [← map_mul, ← map_mul, hc]
    exact absurd (e.injective (hz1.trans (map_one e).symm)) hz
  · obtain ⟨w, hw⟩ := freeGroup_cyclic fun x y =>
      Classical.byContradiction fun hxy => hX ⟨x, y, hxy⟩
    apply e.injective
    rw [map_mul, map_mul]
    exact comm_of_mem_zpowers (hw (e g)) (hw (e h))

/-- In a free group, two elements that commute with the same `a ≠ 1` commute with each other. -/
theorem comm_trans {F : Type*} [Group F] [IsFreeGroup F] {a x y : F} (ha : a ≠ 1)
    (hx : x * a = a * x) (hy : y * a = a * y) : x * y = y * x := by
  let C : Subgroup F := Subgroup.centralizer {a}
  have hmem : ∀ {g : F}, g * a = a * g → g ∈ C := fun h =>
    Subgroup.mem_centralizer_singleton_iff.mpr h
  have key := comm_of_central (G := C) (z := ⟨a, hmem rfl⟩)
    (fun h => ha (congrArg Subtype.val h))
    (fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.2))
    ⟨x, hmem hx⟩ ⟨y, hmem hy⟩
  exact congrArg Subtype.val key

/-- A free group with an abelian normal subgroup that is not trivial is abelian. -/
theorem comm_of_normal {G : Type*} [Group G] [IsFreeGroup G] (A : Subgroup G) (hn : A.Normal)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {a : G} (ha : a ∈ A) (ha1 : a ≠ 1) (g h : G) :
    g * h = h * g := by
  refine comm_of_central ha1 (fun r => ?_) g h
  -- the group generated by `A` and `r` is soluble, so it is abelian
  let q : G →* G ⧸ A := QuotientGroup.mk' A
  let Z : Subgroup (G ⧸ A) := Subgroup.zpowers (q r)
  let S : Subgroup G := Z.comap q
  have hq : ∀ x : G, q x = 1 ↔ x ∈ A := fun x => QuotientGroup.eq_one_iff x
  have hAS : A ≤ S := by
    intro x hx
    change q x ∈ Z
    rw [(hq x).mpr hx]
    exact Z.one_mem
  have hr : r ∈ S := Subgroup.mem_zpowers (q r)
  haveI : IsSolvable A := isSolvable_of_comm fun x y => Subtype.ext (hA x x.2 y y.2)
  haveI : IsSolvable Z :=
    isSolvable_of_comm fun x y => Subtype.ext (comm_of_mem_zpowers x.2 y.2)
  have hS : IsSolvable S := by
    refine solvable_of_ker_le_range (Subgroup.inclusion hAS) (q.subgroupComap Z) ?_
    intro x hx
    have hx' : q x.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨⟨x.1, (hq x.1).mp hx'⟩, Subtype.ext rfl⟩
  exact congrArg Subtype.val (comm_of_solvable S hS ⟨r, hr⟩ ⟨a, hAS ha⟩)

end GroupApproximation.Plotkin

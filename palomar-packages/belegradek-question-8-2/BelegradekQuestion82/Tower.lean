/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.HNNTree
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A tower of HNN extensions

Every countable group `A` embeds into a countable group `G` in which every element has finite order
or is conjugate to its square, such that all bounded cocycles of `A` with values in a unitary
representation of `G` extend to `G`, with the same bound (`exists_tower`).

`G` is the union of a sequence of groups, starting with `A`. In each step one element `x` of infinite
order gets a new letter `t` with `t x t⁻¹ = x²`. This is an HNN extension with cyclic edge groups, so
cocycles extend by `TreeData.extend`. The elements are handled one after the other, in such an order
that everyone's turn comes.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Function

/-- An injective homomorphism `ι : A → K` such that bounded cocycles of `A` extend to `K`. -/
structure Extends {A K : Type} [Group A] [Group K] (ι : A →* K) : Prop where
  /-- `ι` is injective. -/
  injective : Injective ι
  /-- Bounded cocycles with values in a unitary representation of `K` extend. -/
  extend : ∀ (𝕜 V : Type) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] (ρ : K →* (V ≃ₗᵢ[𝕜] V)) (B : ℝ) (c : A → A → A → V),
      IsCoc (ρ.comp ι) B c →
        ∃ F : K → K → K → V, IsCoc ρ B F ∧ ∀ x y z, F (ι x) (ι y) (ι z) = c x y z

/-- An element that has finite order or is conjugate to its square. -/
def Tame {G : Type*} [Group G] (g : G) : Prop :=
  (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2

theorem Tame.map {G H : Type*} [Group G] [Group H] (f : G →* H) {g : G} (h : Tame g) :
    Tame (f g) := by
  rcases h with ⟨m, hm, h⟩ | ⟨t, h⟩
  · exact Or.inl ⟨m, hm, by rw [← map_pow, h, map_one]⟩
  · exact Or.inr ⟨f t, by rw [← map_inv, ← map_mul, ← map_mul, h, map_pow]⟩

/-! ## One step -/

theorem countable_hnn {G : Type*} [Group G] [Countable G] {A B : Subgroup G} (φ : A ≃* B) :
    Countable (HNNExtension G A B φ) := by
  refine Surjective.countable
    (f := fun p : G × List (ℤˣ × G) => HNNExtension.of p.1 * listProd φ p.2) fun k => ?_
  obtain ⟨y, l, -, h⟩ := exists_word φ k
  exact ⟨(y, l), h⟩

theorem mem_zpowers_gen {G : Type*} [Group G] (x : G) (z : Subgroup.zpowers x) :
    z ∈ Subgroup.zpowers (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 z.2
  exact Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hn)⟩

/-- Cyclic groups of the same order are isomorphic. -/
theorem exists_cyclic_equiv {G : Type*} [Group G] {x y : G} (h : orderOf x = orderOf y) :
    ∃ φ : Subgroup.zpowers x ≃* Subgroup.zpowers y,
      (φ ⟨x, Subgroup.mem_zpowers x⟩ : G) = y := by
  have h' : orderOf (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) =
      orderOf (⟨y, Subgroup.mem_zpowers y⟩ : Subgroup.zpowers y) := by
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, h]
  exact ⟨mulEquivOfOrderOfEq (mem_zpowers_gen x) (mem_zpowers_gen y) h',
    congrArg Subtype.val (mulEquivOfOrderOfEq_apply_gen (mem_zpowers_gen x) (mem_zpowers_gen y) h')⟩

theorem exists_step (A : Type) [Group A] [Countable A] (x : A) :
    ∃ (K : Type) (_ : Group K) (_ : Countable K) (ι : A →* K), Extends ι ∧ Tame (ι x) := by
  by_cases hx : IsOfFinOrder x
  · refine ⟨A, inferInstance, inferInstance, MonoidHom.id A, ⟨injective_id, ?_⟩,
      Or.inl (isOfFinOrder_iff_pow_eq_one.1 hx)⟩
    intro 𝕜 V _ _ _ _ ρ B c hc
    rw [MonoidHom.comp_id] at hc
    exact ⟨c, hc, fun _ _ _ => rfl⟩
  · have hx2 : ¬ IsOfFinOrder (x ^ 2) := fun h => hx (h.of_pow two_ne_zero)
    obtain ⟨φ, hφ⟩ := exists_cyclic_equiv (x := x) (y := x ^ 2)
      (by rw [orderOf_eq_zero_iff.2 hx, orderOf_eq_zero_iff.2 hx2])
    let gen : ℤˣ → A := fun u => if u = 1 then x ^ 2 else x
    have g₁ : gen 1 = x ^ 2 := ite_eq_left rfl
    have g₂ : gen (-1) = x := ite_eq_right (by decide)
    have hgen : ∀ u, HNNExtension.toSubgroup (Subgroup.zpowers x) (Subgroup.zpowers (x ^ 2)) (-u) =
        Subgroup.zpowers (gen u) := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [g₁]
        exact HNNExtension.toSubgroup_neg_one _ _
      · rw [g₂, neg_neg]
        exact HNNExtension.toSubgroup_one _ _
    refine ⟨HNNExtension A _ _ φ, inferInstance, countable_hnn φ, HNNExtension.of,
      ⟨HNNExtension.of_injective (φ := φ), ?_⟩, Or.inr ⟨HNNExtension.t, ?_⟩⟩
    · intro 𝕜 V _ _ _ _ ρ B c hc
      obtain ⟨F, hF, h, -⟩ := (hnnTree φ gen hgen).extend ρ hc
      exact ⟨F, hF, h⟩
    · have h := HNNExtension.equiv_eq_conj (φ := φ) ⟨x, Subgroup.mem_zpowers x⟩
      rw [hφ, map_pow] at h
      exact h.symm

/-! ## Increasing unions -/

theorem exists_limit (A : ℕ → Type) [∀ n, Group (A n)] (ι : ∀ n, A n →* A (n + 1))
    (hι : ∀ n, Injective (ι n)) :
    ∃ (G : Type) (_ : Group G) (j : ∀ n, A n →* G), (∀ n, Injective (j n)) ∧
      (∀ n x, j (n + 1) (ι n x) = j n x) ∧ ∀ g, ∃ n x, j n x = g := by
  let f : ∀ i j : ℕ, i ≤ j → (A i →* A j) := fun i j h =>
    Nat.leRec (motive := fun j _ => A i →* A j) (MonoidHom.id (A i))
      (fun k _ g => (ι k).comp g) h
  have f_self : ∀ i, f i i le_rfl = MonoidHom.id (A i) := fun i =>
    Nat.leRec_self (motive := fun j _ => A i →* A j) _ _
  have f_succ : ∀ i j (h : i ≤ j) (h' : i ≤ j + 1), f i (j + 1) h' = (ι j).comp (f i j h) :=
    fun i j h h' => Nat.leRec_succ (motive := fun j _ => A i →* A j) _ _ h
  have f_inj : ∀ i j h, Injective (f i j h) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base =>
      rw [f_self]
      exact injective_id
    | succ j h ih =>
      rw [f_succ i j h]
      exact (hι j).comp ih
  have f_map : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : A i),
      f j k hjk (f i j hij x) = f i k (hij.trans hjk) x := by
    intro i j k hij hjk x
    induction k, hjk using Nat.le_induction with
    | base =>
      rw [f_self]
      rfl
    | succ k hjk ih =>
      rw [f_succ j k hjk, f_succ i k (hij.trans hjk)]
      exact congrArg (ι k) ih
  haveI : DirectedSystem A fun i j h => ⇑(f i j h) :=
    ⟨fun i x => by rw [f_self]; rfl, fun k j i hij hjk x => f_map i j k hij hjk x⟩
  refine ⟨DirectLimit A f, inferInstance, fun n => MonoidHom.mk'
    (fun x => Quotient.mk (DirectLimit.setoid f) ⟨n, x⟩)
    fun x y => (DirectLimit.mul_def (f := f) n x y).symm, ?_, ?_, ?_⟩
  · intro n
    exact DirectLimit.mk_injective f f_inj n
  · intro n x
    have h : f n (n + 1) (Nat.le_succ n) = ι n := by
      rw [f_succ n n le_rfl, f_self]
      rfl
    have h1 := DirectLimit.mk_apply (f := f) n (n + 1) x (Nat.le_succ n)
    rw [h] at h1
    exact h1
  · intro g
    obtain ⟨n, x, h⟩ := DirectLimit.exists_eq_mk f g
    exact ⟨n, x, h.symm⟩

/-- Cocycles extend to an increasing union, if they extend in each step. -/
theorem extends_limit {A : ℕ → Type} [∀ n, Group (A n)] {ι : ∀ n, A n →* A (n + 1)}
    (hι : ∀ n, Extends (ι n)) {G : Type} [Group G] {j : ∀ n, A n →* G}
    (hj : ∀ n, Injective (j n)) (hjι : ∀ n x, j (n + 1) (ι n x) = j n x)
    (hjs : ∀ g, ∃ n x, j n x = g) : Extends (j 0) := by
  refine ⟨hj 0, ?_⟩
  intro 𝕜 V _ _ _ _ ρ B c₀ h₀
  -- the cocycles on the members of the sequence
  have hcomp : ∀ n, (ρ.comp (j (n + 1))).comp (ι n) = ρ.comp (j n) := fun n =>
    MonoidHom.ext fun x => congrArg ρ (hjι n x)
  have hext : ∀ n (c : {c : A n → A n → A n → V // IsCoc (ρ.comp (j n)) B c}),
      ∃ c' : {c : A (n + 1) → A (n + 1) → A (n + 1) → V // IsCoc (ρ.comp (j (n + 1))) B c},
        ∀ x y z, c'.1 (ι n x) (ι n y) (ι n z) = c.1 x y z := by
    intro n c
    have hc : IsCoc ((ρ.comp (j (n + 1))).comp (ι n)) B c.1 := by
      rw [hcomp n]
      exact c.2
    obtain ⟨F, hF, h⟩ := (hι n).extend 𝕜 V _ B c.1 hc
    exact ⟨⟨F, hF⟩, h⟩
  choose nxt hnxt using hext
  let C : ∀ n, {c : A n → A n → A n → V // IsCoc (ρ.comp (j n)) B c} := fun n =>
    Nat.rec (motive := fun n => {c : A n → A n → A n → V // IsCoc (ρ.comp (j n)) B c})
      ⟨c₀, h₀⟩ nxt n
  have hC : ∀ n x y z, (C (n + 1)).1 (ι n x) (ι n y) (ι n z) = (C n).1 x y z := fun n =>
    hnxt n (C n)
  -- they fit together
  have lift : ∀ n m, n ≤ m → ∀ x : A n, ∃ y : A m, j m y = j n x := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ m h ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨ι m y, (hjι m y).trans hy⟩
  have key : ∀ n m, n ≤ m → ∀ (x y z : A n) (x' y' z' : A m), j m x' = j n x → j m y' = j n y →
      j m z' = j n z → (C m).1 x' y' z' = (C n).1 x y z := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      intro x y z x' y' z' hx hy hz
      rw [hj n hx, hj n hy, hj n hz]
    | succ m h ih =>
      intro x y z x' y' z' hx hy hz
      obtain ⟨a, ha⟩ := lift n m h x
      obtain ⟨b, hb⟩ := lift n m h y
      obtain ⟨d, hd⟩ := lift n m h z
      have ex : x' = ι m a := hj (m + 1) (hx.trans (ha.symm.trans (hjι m a).symm))
      have ey : y' = ι m b := hj (m + 1) (hy.trans (hb.symm.trans (hjι m b).symm))
      have ez : z' = ι m d := hj (m + 1) (hz.trans (hd.symm.trans (hjι m d).symm))
      rw [ex, ey, ez, hC]
      exact ih x y z a b d ha hb hd
  have common : ∀ g₀ g₁ g₂ g₃ : G, ∃ (n : ℕ) (x₀ x₁ x₂ x₃ : A n),
      j n x₀ = g₀ ∧ j n x₁ = g₁ ∧ j n x₂ = g₂ ∧ j n x₃ = g₃ := by
    intro g₀ g₁ g₂ g₃
    obtain ⟨n₀, y₀, h₀⟩ := hjs g₀
    obtain ⟨n₁, y₁, h₁⟩ := hjs g₁
    obtain ⟨n₂, y₂, h₂⟩ := hjs g₂
    obtain ⟨n₃, y₃, h₃⟩ := hjs g₃
    obtain ⟨x₀, e₀⟩ := lift n₀ (n₀ + n₁ + n₂ + n₃) (by omega) y₀
    obtain ⟨x₁, e₁⟩ := lift n₁ (n₀ + n₁ + n₂ + n₃) (by omega) y₁
    obtain ⟨x₂, e₂⟩ := lift n₂ (n₀ + n₁ + n₂ + n₃) (by omega) y₂
    obtain ⟨x₃, e₃⟩ := lift n₃ (n₀ + n₁ + n₂ + n₃) (by omega) y₃
    exact ⟨_, x₀, x₁, x₂, x₃, e₀.trans h₀, e₁.trans h₁, e₂.trans h₂, e₃.trans h₃⟩
  have hF : ∀ g₀ g₁ g₂ : G, ∃ v : V, ∀ n (x y z : A n), j n x = g₀ → j n y = g₁ → j n z = g₂ →
      (C n).1 x y z = v := by
    intro g₀ g₁ g₂
    obtain ⟨n, x, y, z, -, hx, hy, hz, -⟩ := common g₀ g₁ g₂ g₂
    refine ⟨(C n).1 x y z, fun m x' y' z' hx' hy' hz' => ?_⟩
    rcases le_total n m with h | h
    · exact key n m h x y z x' y' z' (hx'.trans hx.symm) (hy'.trans hy.symm) (hz'.trans hz.symm)
    · exact (key m n h x' y' z' x y z (hx.trans hx'.symm) (hy.trans hy'.symm)
        (hz.trans hz'.symm)).symm
  choose F hF using hF
  have hF' : ∀ n x y z, F (j n x) (j n y) (j n z) = (C n).1 x y z := fun n x y z =>
    (hF _ _ _ n x y z rfl rfl rfl).symm
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x y z => hF' 0 x y z⟩
  · intro k x y z
    obtain ⟨n, k, x, y, z, rfl, rfl, rfl, rfl⟩ := common k x y z
    rw [← map_mul, ← map_mul, ← map_mul, hF', hF']
    exact (C n).2.equiv k x y z
  · intro x y z
    obtain ⟨n, x, y, z, -, rfl, rfl, rfl, -⟩ := common x y z z
    rw [hF', hF']
    exact (C n).2.swap01 x y z
  · intro x y z
    obtain ⟨n, x, y, z, -, rfl, rfl, rfl, -⟩ := common x y z z
    rw [hF', hF']
    exact (C n).2.swap12 x y z
  · intro w x y z
    obtain ⟨n, w, x, y, z, rfl, rfl, rfl, rfl⟩ := common w x y z
    rw [hF', hF', hF', hF']
    exact (C n).2.cocycle w x y z
  · intro x y z
    obtain ⟨n, x, y, z, -, rfl, rfl, rfl, -⟩ := common x y z z
    rw [hF']
    exact (C n).2.bound x y z

/-! ## The tower -/

/-- A countable group with sequences `L 0`, `L 1`, … of elements. In the `n`-th member of the tower
`L i` for `i ≤ n` lists the elements that come from the `i`-th member. -/
structure Stage where
  /-- The group. -/
  A : Type
  /-- The group structure. -/
  [grp : Group A]
  /-- The group is countable. -/
  [cnt : Countable A]
  /-- The lists of elements. -/
  L : ℕ → ℕ → A

attribute [instance] Stage.grp Stage.cnt

theorem exists_next (n : ℕ) (S : Stage) : ∃ (S' : Stage) (ι : S.A →* S'.A), Extends ι ∧
    Tame (ι (S.L n.unpair.1 n.unpair.2)) ∧ (∀ i, i ≤ n → ∀ k, S'.L i k = ι (S.L i k)) ∧
      ∀ i, n < i → Surjective (S'.L i) := by
  obtain ⟨K, _, _, ι, hι, ht⟩ := exists_step S.A (S.L n.unpair.1 n.unpair.2)
  obtain ⟨e, he⟩ := exists_surjective_nat K
  refine ⟨{ A := K, L := fun i k => if i ≤ n then ι (S.L i k) else e k }, ι, hι, ht, ?_, ?_⟩
  · intro i hi k
    exact ite_eq_left hi
  · intro i hi g
    obtain ⟨k, hk⟩ := he g
    exact ⟨k, (ite_eq_right (not_le.2 hi)).trans hk⟩

/-- Every countable group `A₀` embeds into a countable group in which every element has finite order
or is conjugate to its square, such that all bounded cocycles of `A₀` extend. -/
theorem exists_tower (A₀ : Type) [Group A₀] [Countable A₀] :
    ∃ (G : Type) (_ : Group G) (_ : Countable G) (j : A₀ →* G), Extends j ∧ ∀ g : G, Tame g := by
  obtain ⟨e₀, he₀⟩ := exists_surjective_nat A₀
  choose next f hf using exists_next
  let S : ℕ → Stage := fun n =>
    Nat.rec (motive := fun _ => Stage) { A := A₀, L := fun _ => e₀ } next n
  let ι : ∀ n, (S n).A →* (S (n + 1)).A := fun n => f n (S n)
  have hι : ∀ n, Extends (ι n) ∧ Tame (ι n ((S n).L n.unpair.1 n.unpair.2)) ∧
      (∀ i, i ≤ n → ∀ k, (S (n + 1)).L i k = ι n ((S n).L i k)) ∧
        ∀ i, n < i → Surjective ((S (n + 1)).L i) := fun n => hf n (S n)
  have hsurj : ∀ n i, n ≤ i → Surjective ((S n).L i) := by
    intro n i hi
    cases n with
    | zero => exact he₀
    | succ n => exact (hι n).2.2.2 i hi
  obtain ⟨G, _, j, hj, hjι, hjs⟩ :=
    exists_limit (fun n => (S n).A) ι fun n => (hι n).1.injective
  have hL : ∀ n N, n ≤ N → ∀ k, j N ((S N).L n k) = j n ((S n).L n k) := by
    intro n N h k
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ N h ih => rw [(hι N).2.2.1 n h k, hjι, ih]
  have htame : ∀ N a b, Nat.unpair N = (a, b) → Tame (j N ((S N).L a b)) := by
    intro N a b e
    have h := (hι N).2.1.map (j (N + 1))
    rw [hjι, e] at h
    exact h
  refine ⟨G, inferInstance, ?_, j 0, extends_limit (fun n => (hι n).1) hj hjι hjs, ?_⟩
  · refine Surjective.countable (f := fun p : Σ n, (S n).A => j p.1 p.2) fun g => ?_
    obtain ⟨n, x, h⟩ := hjs g
    exact ⟨⟨n, x⟩, h⟩
  · intro g
    obtain ⟨n, x, rfl⟩ := hjs g
    obtain ⟨k, rfl⟩ := hsurj n n le_rfl x
    have h := htame (Nat.pair n k) n k (Nat.unpair_pair n k)
    rwa [hL n _ (Nat.left_le_pair n k) k] at h

end BelegradekQuestion82

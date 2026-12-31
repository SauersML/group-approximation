/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Tactic

/-!
# Cycles of permutations under transpositions, and spherical pairs

`nc p` is the number of cycles of a permutation `p` of a finite set, fixed points included.
Multiplication by a transposition changes it by one, up or down.

A pair `σ, α` is *spherical* (`Sph σ α`) if for every function `f` that is invariant under both,
`|D| + 4 |image f| ≤ 2 (nc σ + nc (α * σ))`.  If `α` is an involution without fixed points, then `σ, α`
describe a graph on a closed surface: vertices are the cycles of `σ`, edges the pairs of `α`, faces the
cycles of `α * σ`; and `Sph` says that `V - E + F ≥ 2 c`, where `c` is the number of components.  So every
component is a sphere.  We never need this picture, only that the property survives the changes below.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv

/-! ### Counting cycles -/

section Count

variable {D : Type}

/-- The number of cycles of `p`, fixed points included. -/
noncomputable def nc (p : Perm D) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid p))

/-- The cycle of a point. -/
def cyc (p : Perm D) (z : D) : Quotient (Perm.SameCycle.setoid p) :=
  Quotient.mk _ z

theorem cyc_eq (p : Perm D) {a b : D} : cyc p a = cyc p b ↔ p.SameCycle a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem cyc_apply (p : Perm D) (a : D) : cyc p (p a) = cyc p a :=
  (cyc_eq p).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl p a))

theorem apply_eq_of_sameCycle [Finite D] {T : Type} (p : Perm D) (f : D → T)
    (h : ∀ z, f (p z) = f z) {a b : D} (hab : p.SameCycle a b) : f a = f b := by
  have key : ∀ n : ℕ, f ((p ^ n) a) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  rw [← hn, key]

/-- An invariant function has at most as many values as there are cycles. -/
theorem image_card_le_nc [Fintype D] {T : Type} [DecidableEq T] (p : Perm D) (f : D → T)
    (h : ∀ z, f (p z) = f z) : (Finset.univ.image f).card ≤ nc p := by
  classical
  let F : Quotient (Perm.SameCycle.setoid p) → T :=
    Quotient.lift f fun _ _ hab => apply_eq_of_sameCycle p f h hab
  letI : Fintype (Quotient (Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have hsub : Finset.univ.image f ⊆ Finset.univ.image F := by
    intro t ht
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_image.2 ⟨Quotient.mk _ z, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.image f).card ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid p))).card := Finset.card_image_le
    _ = nc p := by rw [Finset.card_univ, nc, Nat.card_eq_fintype_card]

theorem card_le_nc_of_surjective [Fintype D] {Q : Type} [Fintype Q] (p : Perm D) (f : D → Q)
    (h : ∀ z, f (p z) = f z) (hf : Function.Surjective f) : Fintype.card Q ≤ nc p := by
  classical
  have h1 := image_card_le_nc p f h
  rwa [Finset.image_univ_of_surjective hf, Finset.card_univ] at h1

theorem image_cyc_card [Fintype D] (p : Perm D)
    [DecidableEq (Quotient (Perm.SameCycle.setoid p))] :
    (Finset.univ.image (cyc p)).card = nc p := by
  letI : Fintype (Quotient (Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have hs : Function.Surjective (cyc p) := fun q => Quotient.inductionOn q fun z => ⟨z, rfl⟩
  rw [Finset.image_univ_of_surjective hs, Finset.card_univ, nc, Nat.card_eq_fintype_card]

/-- If a set meets every cycle, it has at least as many points as there are cycles. -/
theorem nc_le_card_of_forall_exists [Fintype D] (p : Perm D) (H : Finset D)
    (h : ∀ z, ∃ y ∈ H, p.SameCycle y z) : nc p ≤ H.card := by
  classical
  rw [← image_cyc_card p]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := H) (f := cyc p))
  intro q hq
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨y, hy, hyz⟩ := h z
  exact Finset.mem_image.2 ⟨y, hy, (cyc_eq p).2 hyz⟩

/-- Merging two values of a function costs at most one value. -/
theorem image_card_le_merge [Fintype D] {T : Type} [DecidableEq T] (f : D → T) (r s : T) :
    (Finset.univ.image f).card ≤
      (Finset.univ.image fun z => if f z = s then r else f z).card + 1 := by
  have hsub : Finset.univ.image f ⊆
      insert s (Finset.univ.image fun z => if f z = s then r else f z) := by
    intro t ht
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht
    by_cases hz : f z = s
    · exact Finset.mem_insert.2 (Or.inl hz)
    · exact Finset.mem_insert.2
        (Or.inr (Finset.mem_image.2 ⟨z, Finset.mem_univ _, ite_eq_right hz⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- One can merge the values at `x` and `y`, at the cost of at most one value. -/
theorem exists_merge [Fintype D] {T : Type} [DecidableEq T] (f : D → T) (x y : D) :
    ∃ k : D → T, (∀ a b, f a = f b → k a = k b) ∧ k x = k y ∧
      (Finset.univ.image f).card ≤ (Finset.univ.image k).card + 1 := by
  refine ⟨fun z => if f z = f y then f x else f z, ?_, ?_, image_card_le_merge f (f x) (f y)⟩
  · intro a b h
    simp only [h]
  · simp

/-- If a second function separates two points that `f` does not separate, the pair has more values. -/
theorem image_card_add_one_le_prod [Fintype D] {T S : Type} [DecidableEq T] [DecidableEq S]
    (f : D → T) (g : D → S) {x y : D} (hf : f x = f y) (hg : g x ≠ g y) :
    (Finset.univ.image f).card + 1 ≤ (Finset.univ.image fun z => (f z, g z)).card := by
  have hx : (f x, g x) ∈ Finset.univ.image fun z => (f z, g z) :=
    Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have hsub : Finset.univ.image f ⊆
      ((Finset.univ.image fun z => (f z, g z)).erase (f x, g x)).image Prod.fst := by
    intro t ht
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht
    by_cases hz : (f z, g z) = (f x, g x)
    · have h1 : f z = f x := (Prod.ext_iff.1 hz).1
      refine Finset.mem_image.2 ⟨(f y, g y), Finset.mem_erase.2 ⟨?_, ?_⟩, ?_⟩
      · intro h
        exact hg (Prod.ext_iff.1 h).2.symm
      · exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, rfl⟩
      · exact hf.symm.trans h1.symm
    · exact Finset.mem_image.2 ⟨(f z, g z), Finset.mem_erase.2
        ⟨hz, Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := Finset.card_erase_add_one hx
  omega

/-- A function that does not separate `x` and `y` is invariant under the transposition. -/
theorem apply_swap_eq [DecidableEq D] {T : Type} (f : D → T) {x y : D} (h : f x = f y) (z : D) :
    f (swap x y z) = f z := by
  rcases eq_or_ne z x with hx | hx
  · rw [hx, swap_apply_left, h]
  · rcases eq_or_ne z y with hy | hy
    · rw [hy, swap_apply_right, h]
    · rw [swap_apply_of_ne_of_ne hx hy]

theorem nc_le_nc_mul_swap [Fintype D] [DecidableEq D] (p : Perm D) (x y : D) :
    nc p ≤ nc (p * swap x y) + 1 := by
  classical
  obtain ⟨k, hk, hxy, h⟩ := exists_merge (cyc p) x y
  rw [image_cyc_card] at h
  refine h.trans (Nat.add_le_add_right (image_card_le_nc _ k ?_) 1)
  intro z
  exact (hk _ _ (cyc_apply p (swap x y z))).trans (apply_swap_eq k hxy z)

/-- A transposition of two points of one cycle splits it. -/
theorem nc_add_one_le_of_sameCycle [Fintype D] [DecidableEq D] (p : Perm D) {x y : D}
    (hxy : x ≠ y) (h : p.SameCycle x y) : nc p + 1 ≤ nc (p * swap x y) := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, (p ^ k) x = y ∧ ∀ i, (p ^ i) x = y → k ≤ i := by
    have hex : ∃ k : ℕ, (p ^ k) x = y := h.exists_nat_pow_eq
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min' hex hi⟩
  have hk0 : k ≠ 0 := by
    intro h0
    apply hxy
    rw [h0] at hk
    simpa using hk
  have hsucc : ∀ i : ℕ, (p ^ (i + 1)) x = p ((p ^ i) x) := fun i => by
    rw [pow_succ', Perm.mul_apply]
  have hnx : ∀ i, 1 ≤ i → i ≤ k → (p ^ i) x ≠ x := by
    intro i h1 h2 hi
    have h3 : (p ^ (k - i)) x = y := by
      calc (p ^ (k - i)) x = (p ^ (k - i)) ((p ^ i) x) := by rw [hi]
        _ = (p ^ (k - i + i)) x := by rw [pow_add, Perm.mul_apply]
        _ = y := by rw [Nat.sub_add_cancel h2, hk]
    have := hmin _ h3
    omega
  have hinv : ∀ z, (∃ i, 1 ≤ i ∧ i ≤ k ∧ (p ^ i) x = (p * swap x y) z) ↔
      ∃ i, 1 ≤ i ∧ i ≤ k ∧ (p ^ i) x = z := by
    intro z
    constructor
    · rintro ⟨i, h1, h2, hi⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hsucc, Perm.mul_apply] at hi
      have hj : z = swap x y ((p ^ j) x) := by
        rw [p.injective hi, swap_apply_self]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · refine ⟨k, by omega, le_rfl, ?_⟩
        rw [hj, h0, pow_zero, Perm.one_apply, swap_apply_left, hk]
      · have hx : (p ^ j) x ≠ x := hnx j h0 (by omega)
        have hy : (p ^ j) x ≠ y := fun e => by
          have := hmin _ e
          omega
        exact ⟨j, h0, by omega, by rw [hj, swap_apply_of_ne_of_ne hx hy]⟩
    · rintro ⟨i, h1, h2, rfl⟩
      rcases Nat.lt_or_ge i k with h3 | h3
      · have hx : (p ^ i) x ≠ x := hnx i h1 h2
        have hy : (p ^ i) x ≠ y := fun e => by
          have := hmin _ e
          omega
        exact ⟨i + 1, by omega, by omega, by
          rw [hsucc, Perm.mul_apply, swap_apply_of_ne_of_ne hx hy]⟩
      · have hik : i = k := by omega
        refine ⟨1, le_rfl, by omega, ?_⟩
        rw [hik, hk, Perm.mul_apply, swap_apply_right, pow_one]
  obtain ⟨g, hg⟩ : ∃ g : D → Bool, ∀ z, g z = true ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ (p ^ i) x = z :=
    ⟨fun z => decide (∃ i, 1 ≤ i ∧ i ≤ k ∧ (p ^ i) x = z), fun z => decide_eq_true_iff⟩
  have hgx : g x = false := by
    refine Bool.eq_false_iff.2 fun h3 => ?_
    obtain ⟨i, h1, h2, hi⟩ := (hg x).1 h3
    exact hnx i h1 h2 hi
  have hgy : g y = true := (hg y).2 ⟨k, by omega, le_rfl, hk⟩
  have h1 := image_card_add_one_le_prod (cyc p) g ((cyc_eq p).2 h)
    (by rw [hgx, hgy]; exact Bool.false_ne_true)
  rw [image_cyc_card] at h1
  refine h1.trans (image_card_le_nc _ _ ?_)
  intro z
  refine Prod.ext ?_ ?_
  · change cyc p (p (swap x y z)) = cyc p z
    rw [cyc_apply]
    exact apply_swap_eq (cyc p) ((cyc_eq p).2 h) z
  · change g ((p * swap x y) z) = g z
    exact Bool.eq_iff_iff.2 ((hg _).trans ((hinv z).trans (hg z).symm))

/-- A transposition of two points of different cycles joins these cycles. -/
theorem sameCycle_mul_swap [Finite D] [DecidableEq D] (p : Perm D) {x y : D}
    (h : ¬ p.SameCycle x y) : (p * swap x y).SameCycle x y := by
  have h1 : (p * swap x y).SameCycle x (p y) := by
    have e : (p * swap x y) x = p y := by rw [Perm.mul_apply, swap_apply_left]
    rw [← e]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have key : ∀ i : ℕ, (p * swap x y).SameCycle x ((p ^ (i + 1)) y) := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hy : (p ^ (i + 1)) y = y
      · rw [hy]
        exact h1
      · have hx : (p ^ (i + 1)) y ≠ x := by
          intro e
          apply h
          rw [← e]
          exact Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl p y)
        have e : (p * swap x y) ((p ^ (i + 1)) y) = p ((p ^ (i + 1)) y) := by
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne hx hy]
        rw [← e]
        exact Perm.sameCycle_apply_right.2 ih
  have h2 := key (orderOf p - 1)
  rwa [Nat.sub_add_cancel (orderOf_pos p), pow_orderOf_eq_one, Perm.one_apply] at h2

theorem nc_mul_swap_add_one_le [Fintype D] [DecidableEq D] (p : Perm D) {x y : D}
    (h : ¬ p.SameCycle x y) : nc (p * swap x y) + 1 ≤ nc p := by
  have hne : x ≠ y := by
    rintro rfl
    exact h (Perm.SameCycle.refl p x)
  have h1 := nc_add_one_le_of_sameCycle (p * swap x y) hne (sameCycle_mul_swap p h)
  rwa [mul_swap_mul_self] at h1

/-! The same three facts for the transposition on the other side. -/

theorem sameCycle_inv_inv (p : Perm D) (x y : D) :
    p.SameCycle (p⁻¹ x) (p⁻¹ y) ↔ p.SameCycle x y :=
  Perm.sameCycle_symm_apply_left.trans Perm.sameCycle_symm_apply_right

theorem nc_le_nc_swap_mul [Fintype D] [DecidableEq D] (p : Perm D) (x y : D) :
    nc p ≤ nc (swap x y * p) + 1 := by
  rw [swap_mul_eq_mul_swap]
  exact nc_le_nc_mul_swap _ _ _

theorem nc_add_one_le_swap_mul [Fintype D] [DecidableEq D] (p : Perm D) {x y : D}
    (hxy : x ≠ y) (h : p.SameCycle x y) : nc p + 1 ≤ nc (swap x y * p) := by
  rw [swap_mul_eq_mul_swap]
  exact nc_add_one_le_of_sameCycle p (fun e => hxy (p⁻¹.injective e))
    ((sameCycle_inv_inv p x y).2 h)

theorem nc_swap_mul_add_one_le [Fintype D] [DecidableEq D] (p : Perm D) {x y : D}
    (h : ¬ p.SameCycle x y) : nc (swap x y * p) + 1 ≤ nc p := by
  rw [swap_mul_eq_mul_swap]
  exact nc_mul_swap_add_one_le p fun hc => h ((sameCycle_inv_inv p x y).1 hc)

end Count

/-! ### Spherical pairs -/

section Spherical

variable {D : Type}

/-- `V - E + F ≥ 2 c`, see the head of the file. -/
def Sph [Fintype D] (σ α : Perm D) : Prop :=
  ∀ (T : Type) [DecidableEq T] (f : D → T), (∀ z, f (σ z) = f z) → (∀ z, f (α z) = f z) →
    Fintype.card D + 4 * (Finset.univ.image f).card ≤ 2 * (nc σ + nc (α * σ))

theorem Sph.of_isEmpty [Fintype D] [IsEmpty D] (σ α : Perm D) : Sph σ α := by
  intro T _ f _ _
  simp

variable [Fintype D] [DecidableEq D] {σ α : Perm D}

/-- A vertex can always be split into two. -/
theorem Sph.split (h : Sph σ α) {x y : D} (hxy : x ≠ y) (hc : σ.SameCycle x y) :
    Sph (σ * swap x y) α := by
  intro T _ f hσ hα
  have hV := nc_add_one_le_of_sameCycle σ hxy hc
  have hσ' : ∀ z, f (σ z) = f (swap x y z) := fun z => by
    have h1 := hσ (swap x y z)
    rwa [Perm.mul_apply, swap_apply_self] at h1
  by_cases hf : f x = f y
  · have h1 := h T f (fun z => (hσ' z).trans (apply_swap_eq f hf z)) hα
    have h2 := nc_le_nc_mul_swap (α * σ) x y
    rw [mul_assoc] at h2
    omega
  · have hF := nc_mul_swap_add_one_le (α * (σ * swap x y)) (x := x) (y := y) fun hs =>
      hf (apply_eq_of_sameCycle _ f (fun z => by rw [Perm.mul_apply, hα, hσ]) hs)
    rw [← mul_assoc α, mul_swap_mul_self] at hF
    obtain ⟨k, hk, hkxy, h3⟩ := exists_merge f x y
    have h1 := h T k (fun z => (hk _ _ (hσ' z)).trans (apply_swap_eq k hkxy z))
      fun z => hk _ _ (hα z)
    rw [← mul_assoc α]
    omega

/-- Two vertices can be joined inside a face that meets both. -/
theorem Sph.merge_face (h : Sph σ α) {x y : D} (hc : ¬ σ.SameCycle x y)
    (hF : (α * σ).SameCycle x y) : Sph (σ * swap x y) α := by
  intro T _ f hσ hα
  have hne : x ≠ y := by
    rintro rfl
    exact hc (Perm.SameCycle.refl σ x)
  have hσ' : ∀ z, f (σ z) = f (swap x y z) := fun z => by
    have h1 := hσ (swap x y z)
    rwa [Perm.mul_apply, swap_apply_self] at h1
  have hV := nc_le_nc_mul_swap σ x y
  have hF' := nc_add_one_le_of_sameCycle (α * σ) hne hF
  rw [mul_assoc] at hF'
  have hf : f x = f y := apply_eq_of_sameCycle _ f hσ (sameCycle_mul_swap σ hc)
  have h1 := h T f (fun z => (hσ' z).trans (apply_swap_eq f hf z)) hα
  omega

/-- Two vertices of different components can be joined. -/
theorem Sph.merge_comp (h : Sph σ α) {x y : D} (ω : D → Bool) (hωσ : ∀ z, ω (σ z) = ω z)
    (hωα : ∀ z, ω (α z) = ω z) (hω : ω x ≠ ω y) : Sph (σ * swap x y) α := by
  intro T _ f hσ hα
  have hc : ¬ σ.SameCycle x y := fun hs => hω (apply_eq_of_sameCycle σ ω hωσ hs)
  have hσ' : ∀ z, f (σ z) = f (swap x y z) := fun z => by
    have h1 := hσ (swap x y z)
    rwa [Perm.mul_apply, swap_apply_self] at h1
  have hV := nc_le_nc_mul_swap σ x y
  have hF := nc_le_nc_mul_swap (α * σ) x y
  rw [mul_assoc] at hF
  have hf : f x = f y := apply_eq_of_sameCycle _ f hσ (sameCycle_mul_swap σ hc)
  have h1 := h (T × Bool) (fun z => (f z, ω z))
    (fun z => Prod.ext ((hσ' z).trans (apply_swap_eq f hf z)) (hωσ z))
    (fun z => Prod.ext (hα z) (hωα z))
  have h2 := image_card_add_one_le_prod f ω hf hω
  omega

/-- Two neighbours `d, σ d` at a vertex can be joined to each other; their old partners are then joined. -/
theorem Sph.repair (h : Sph σ α) (hinv : ∀ z, α (α z) = z) {d : D} (hd : σ d ≠ d)
    (hB : α (σ d) ≠ σ d) (hAe : α d ≠ σ d) :
    Sph σ (swap (σ d) (α d) * (swap d (α (σ d)) * α)) := by
  intro T _ f hσ hα
  have hAB : α d ≠ α (σ d) := fun e => hd (α.injective e).symm
  have hBd : α (σ d) ≠ d := fun e => hAe (by
    have h1 := congrArg α e
    rw [hinv] at h1
    exact h1.symm)
  have hAB' : f (α d) = f (α (σ d)) := by
    have h1 := hα (α d)
    rw [Perm.mul_apply, Perm.mul_apply, hinv, swap_apply_left,
      swap_apply_of_ne_of_ne hB hAB.symm] at h1
    exact h1.symm
  have hF1 := nc_add_one_le_swap_mul (α * σ) (x := d) (y := α (σ d)) hBd.symm
    (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl (α * σ) d))
  have hF2 := nc_le_nc_swap_mul (swap d (α (σ d)) * (α * σ)) (σ d) (α d)
  have e1 : swap (σ d) (α d) * (swap d (α (σ d)) * α) * σ =
      swap (σ d) (α d) * (swap d (α (σ d)) * (α * σ)) := by
    rw [mul_assoc, mul_assoc]
  rw [e1]
  by_cases hf : f (σ d) = f (α d)
  · have hdB : f d = f (α (σ d)) := by rw [← hσ d, hf, hAB']
    have h1 := h T f hσ fun z => by
      have h2 := hα z
      rw [Perm.mul_apply, Perm.mul_apply, apply_swap_eq f hf, apply_swap_eq f hdB] at h2
      exact h2
    omega
  · have hF3 := nc_swap_mul_add_one_le (swap (σ d) (α d) * (swap d (α (σ d)) * (α * σ)))
      (x := σ d) (y := α d) fun hs => hf (apply_eq_of_sameCycle _ f (fun z => by
        rw [← e1, Perm.mul_apply, hα, hσ]) hs)
    rw [swap_mul_self_mul] at hF3
    obtain ⟨k, hk, hk1, h3⟩ := exists_merge f (σ d) (α d)
    have hk2 : k d = k (α (σ d)) := by
      rw [← hk _ _ (hσ d), hk1, hk _ _ hAB']
    have h1 := h T k (fun z => hk _ _ (hσ z)) fun z => by
      have h2 := hk _ _ (hα z)
      rw [Perm.mul_apply, Perm.mul_apply, apply_swap_eq k hk1, apply_swap_eq k hk2] at h2
      exact h2
    omega

omit [DecidableEq D] in
/-- A separate edge with both ends at one vertex can be added. -/
theorem Sph.add_edge (h : Sph σ α) :
    Sph (Perm.sumCongr σ Equiv.boolNot) (Perm.sumCongr α Equiv.boolNot) := by
  classical
  intro T _ f hσ hα
  letI : Fintype (Quotient (Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  letI : Fintype (Quotient (Perm.SameCycle.setoid (α * σ))) := Fintype.ofFinite _
  have hV := card_le_nc_of_surjective (Perm.sumCongr σ Equiv.boolNot)
    (Sum.elim (fun z => Sum.inl (cyc σ z)) fun _ => Sum.inr () :
      D ⊕ Bool → Quotient (Perm.SameCycle.setoid σ) ⊕ Unit)
    (by
      rintro (z | b)
      · exact congrArg Sum.inl (cyc_apply σ z)
      · rfl)
    (by
      rintro (q | u)
      · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
        exact ⟨Sum.inl z, rfl⟩
      · exact ⟨Sum.inr true, rfl⟩)
  have hF := card_le_nc_of_surjective (Perm.sumCongr α Equiv.boolNot * Perm.sumCongr σ Equiv.boolNot)
    (Sum.elim (fun z => Sum.inl (cyc (α * σ) z)) fun b => Sum.inr b :
      D ⊕ Bool → Quotient (Perm.SameCycle.setoid (α * σ)) ⊕ Bool)
    (by
      rintro (z | b)
      · exact congrArg Sum.inl (cyc_apply (α * σ) z)
      · cases b <;> rfl)
    (by
      rintro (q | b)
      · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
        exact ⟨Sum.inl z, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩)
  have e1 : Fintype.card (Quotient (Perm.SameCycle.setoid σ) ⊕ Unit) = nc σ + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, nc, Nat.card_eq_fintype_card]
  have e2 : Fintype.card (Quotient (Perm.SameCycle.setoid (α * σ)) ⊕ Bool) = nc (α * σ) + 2 := by
    rw [Fintype.card_sum, Fintype.card_bool, nc, Nat.card_eq_fintype_card]
  rw [e1] at hV
  rw [e2] at hF
  have h1 := h T (fun z => f (Sum.inl z)) (fun z => hσ (Sum.inl z)) fun z => hα (Sum.inl z)
  have h2 : (Finset.univ.image f).card ≤
      (Finset.univ.image fun z => f (Sum.inl z)).card + 1 := by
    have hsub : Finset.univ.image f ⊆
        insert (f (Sum.inr true)) (Finset.univ.image fun z => f (Sum.inl z)) := by
      intro t ht
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht
      rcases z with z | b
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩))
      · refine Finset.mem_insert.2 (Or.inl ?_)
        cases b
        · exact hσ (Sum.inr true)
        · rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h3 : Fintype.card (D ⊕ Bool) = Fintype.card D + 2 := by
    rw [Fintype.card_sum, Fintype.card_bool]
  omega

end Spherical

end FreeActionsGeometricDimension.FixedPrice

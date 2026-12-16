/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Places
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short elements, and copies of copies

* `Short s n g`: the element `g` is a product of at most `n` of the generators `s i` and their inverses.
* Let `Φ` be a homomorphism from the functions `Y → G` to `G`. Then `copyAt Φ y` is the copy of `G` at the place `y`, and
  `Φ fun _ => g` runs `g` at all places at once. Copies at different places commute.
* `exists_iterate`: if `|Y|` copies of a generator together have length at most `c`, then `|Y| ^ (l + 1)` copies together
  have length at most `c ^ (l + 1)`. The new places are the paths of `l + 1` places.
* `exists_family`: finitely many elements of finite order are images of one element of a finite commutative group.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContractingGroup

universe u v w

/-! ### Short elements -/

section Short

variable {G : Type*} [Group G] {I : Type*} {s : I → G}

/-- `g` is a product of at most `n` factors, and every factor is some `s i` or some `(s i)⁻¹`. -/
def Short (s : I → G) (n : ℕ) (g : G) : Prop :=
  ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) ∧ l.prod = g

theorem Short.mono {n m : ℕ} {g : G} (h : Short s n g) (hnm : n ≤ m) : Short s m g := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hnm, h2, h3⟩

theorem short_one : Short s 0 1 := ⟨[], le_rfl, by simp, rfl⟩

theorem short_gen (i : I) : Short s 1 (s i) :=
  ⟨[s i], le_rfl, fun _ hx => ⟨i, Or.inl (List.mem_singleton.mp hx)⟩, by simp⟩

theorem Short.mul {n m : ℕ} {g h : G} (hg : Short s n g) (hh : Short s m h) : Short s (n + m) (g * h) := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  obtain ⟨l', h1', h2', h3'⟩ := hh
  refine ⟨l ++ l', ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add h1 h1'
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact h2' x hx
  · rw [List.prod_append, h3, h3']

theorem Short.inv {n : ℕ} {g : G} (hg : Short s n g) : Short s n g⁻¹ := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  refine ⟨(l.map fun x => x⁻¹).reverse, ?_, ?_, ?_⟩
  · rw [List.length_reverse, List.length_map]
    exact h1
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hi | hi⟩ := h2 y hy
    · exact ⟨i, Or.inr (by rw [hi])⟩
    · exact ⟨i, Or.inl (by rw [hi, inv_inv])⟩
  · rw [← List.prod_inv_reverse, h3]

/-- A homomorphism that sends the generators to products of `c` factors makes words `c` times as long. -/
theorem Short.map {n c : ℕ} {g : G} (hg : Short s n g) (D : G →* G) (hD : ∀ i, Short s c (D (s i))) :
    Short s (n * c) (D g) := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  have key : ∀ l : List G, (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) → Short s (l.length * c) (D l.prod) := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, map_one, List.length_nil, Nat.zero_mul]
      exact short_one
    | cons a l ih =>
      intro h
      have ha : Short s c (D a) := by
        obtain ⟨i, hi | hi⟩ := h a List.mem_cons_self
        · rw [hi]
          exact hD i
        · rw [hi, map_inv]
          exact (hD i).inv
      have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.prod_cons, map_mul, List.length_cons, add_mul, one_mul, Nat.add_comm (l.length * c) c]
      exact ha.mul hl
  rw [← h3]
  exact (key l h2).mono (Nat.mul_le_mul_right c h1)

theorem exists_short (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) : ∃ n, Short s n g := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by
    rw [hs]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, short_gen i⟩
  | one => exact ⟨0, short_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, hn.mul hm⟩
  | inv x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn.inv⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H}

/-- A product of `n` factors moves `0` by at most `n` times as much as the generators do. -/
theorem Short.norm_le {n : ℕ} {g : G} (hg : Short s n g) (hb : IsCocycle π b) {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ i, ‖b (s i)‖ ≤ E) : ‖b g‖ ≤ n * E := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  have key : ∀ l : List G, (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) → ‖b l.prod‖ ≤ l.length * E := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, hb.apply_one, norm_zero]
      positivity
    | cons a l ih =>
      intro h
      have ha : ‖b a‖ ≤ E := by
        obtain ⟨i, hi | hi⟩ := h a List.mem_cons_self
        · rw [hi]
          exact hs i
        · rw [hi, hb.apply_inv, norm_neg, (π (s i)⁻¹).norm_map]
          exact hs i
      have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have h4 : ‖b (a * l.prod)‖ ≤ ‖b a‖ + ‖b l.prod‖ := by
        rw [hb a l.prod]
        exact (norm_add_le _ _).trans (by rw [(π a).norm_map])
      rw [List.prod_cons, List.length_cons]
      push_cast
      linarith
  rw [← h3]
  exact (key l h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hE)

end Short

/-! ### Copies, and copies of copies -/

section Copies

variable {G : Type*} [Group G] {Y : Type*} [DecidableEq Y]

theorem mulSingle_eq_spot (y : Y) (g : G) : (Pi.mulSingle y g : Y → G) = spot y g := by
  funext w
  rw [Pi.mulSingle_apply]
  rfl

/-- The copy of `G` at the place `y`. -/
def copyAt (Φ : (Y → G) →* G) (y : Y) : G →* G :=
  MonoidHom.mk' (fun g => Φ (spot y g)) fun g h => by
    show Φ (spot y (g * h)) = Φ (spot y g) * Φ (spot y h)
    rw [spot_mul, map_mul]

theorem copyAt_apply (Φ : (Y → G) →* G) (y : Y) (g : G) : copyAt Φ y g = Φ (spot y g) := rfl

/-- Run `g` at all places. -/
def everywhere (Φ : (Y → G) →* G) : G →* G :=
  MonoidHom.mk' (fun g => Φ fun _ => g) fun g h => map_mul Φ (fun _ => g) fun _ => h

/-- Copies at different places commute. -/
theorem copyAt_comm (Φ : (Y → G) →* G) {y y' : Y} (h : y ≠ y') (a b : G) :
    copyAt Φ y a * copyAt Φ y' b = copyAt Φ y' b * copyAt Φ y a := by
  have h1 : spot y a * spot y' b = spot y' b * spot y a := by
    funext w
    by_cases hw : w = y
    · simp [spot, hw, h]
    · simp [spot, hw]
  rw [copyAt_apply, copyAt_apply, ← map_mul, h1, map_mul]

/-- `l + 1` times copies of copies. There are `|Y| ^ (l + 1)` places, and running a generator at all of them
takes at most `c ^ (l + 1)` factors. -/
theorem exists_iterate {Y : Type w} [DecidableEq Y] [Fintype Y] {I : Type*} {s : I → G} {Φ : (Y → G) →* G}
    {c : ℕ} (hinj : ∀ y, Function.Injective (copyAt Φ y)) (hc : ∀ i, Short s c (Φ fun _ => s i)) (l : ℕ) :
    ∃ (U : Type w) (_ : Fintype U) (_ : DecidableEq U) (Ψ : (U → G) →* G),
      Fintype.card U = Fintype.card Y ^ (l + 1) ∧ (∀ i, Short s (c ^ (l + 1)) (Ψ fun _ => s i)) ∧
      ∀ u, Function.Injective (copyAt Ψ u) ∧ ∃ (y : Y) (ψ : G →* G), copyAt Ψ u = (copyAt Φ y).comp ψ := by
  induction l with
  | zero =>
    refine ⟨Y, inferInstance, inferInstance, Φ, by simp, fun i => ?_, fun u => ⟨hinj u, u, MonoidHom.id G, rfl⟩⟩
    rw [zero_add, pow_one]
    exact hc i
  | succ l ih =>
    obtain ⟨U, hU, hUd, Ψ, hcard, hs, hcp⟩ := ih
    let Θ : (Y × U → G) →* G := MonoidHom.mk' (fun f => Φ fun y => Ψ fun u => f (y, u)) (by
      intro f f'
      show Φ (fun y => Ψ fun u => (f * f') (y, u))
        = Φ (fun y => Ψ fun u => f (y, u)) * Φ (fun y => Ψ fun u => f' (y, u))
      rw [← map_mul]
      exact congrArg Φ (funext fun y => map_mul Ψ (fun u => f (y, u)) fun u => f' (y, u)))
    have hΘ : ∀ y u, copyAt Θ (y, u) = (copyAt Φ y).comp (copyAt Ψ u) := by
      intro y u
      refine MonoidHom.ext fun g => ?_
      show Φ (fun y' => Ψ fun u' => spot (y, u) g (y', u')) = Φ (spot y (Ψ (spot u g)))
      refine congrArg Φ (funext fun y' => ?_)
      show Ψ (fun u' => spot (y, u) g (y', u')) = spot y (Ψ (spot u g)) y'
      by_cases h : y' = y
      · have h1 : (fun u' => spot (y, u) g (y', u')) = spot u g := by
          funext u'
          simp [spot, h]
        have h2 : spot y (Ψ (spot u g)) y' = Ψ (spot u g) := by simp [spot, h]
        rw [h1, h2]
      · have h1 : (fun u' => spot (y, u) g (y', u')) = 1 := by
          funext u'
          simp [spot, h]
        have h2 : spot y (Ψ (spot u g)) y' = 1 := by simp [spot, h]
        rw [h1, h2, map_one]
    refine ⟨Y × U, inferInstance, inferInstance, Θ, ?_, fun i => ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, pow_succ' (Fintype.card Y) (l + 1)]
    · rw [pow_succ]
      exact (hs i).map (everywhere Φ) hc
    · rintro ⟨y, u⟩
      rw [hΘ]
      exact ⟨(hinj y).comp (hcp u).1, y, copyAt Ψ u, rfl⟩

end Copies

/-! ### The elements of finite order as images of one element of a finite abelian group -/

section Row

variable {G : Type*} [Group G]

/-- There are a finite abelian group `F` and an element `t` of `F` such that every `s i` is the image of `t`
under a homomorphism `F →* G`: take for `F` the product of the cyclic groups that the `s i` generate. -/
theorem exists_family {G : Type u} [Group G] {I : Type v} [Finite I] {s : I → G} (hs : ∀ i, IsOfFinOrder (s i)) :
    ∃ (F : Type (max u v)) (_ : CommGroup F) (_ : Fintype F) (t : F) (j : I → F →* G), ∀ i, j i t = s i := by
  have : ∀ i, Finite (Subgroup.zpowers (s i)) := fun i => (hs i).finite_zpowers
  let hF : CommGroup (∀ i, Subgroup.zpowers (s i)) :=
    { (inferInstance : Group (∀ i, Subgroup.zpowers (s i))) with
      mul_comm := fun a b => funext fun i =>
        (Subgroup.zpowers_isMulCommutative (s i)).is_comm.comm (a i) (b i) }
  exact ⟨∀ i, Subgroup.zpowers (s i), hF, Fintype.ofFinite _, fun i => ⟨s i, Subgroup.mem_zpowers (s i)⟩,
    fun i => MonoidHom.mk' (fun f => ((f i : Subgroup.zpowers (s i)) : G)) fun _ _ => rfl, fun _ => rfl⟩

variable {U : Type*} [DecidableEq U] {F : Type*} [Group F]

/-- Run the image of `k u` at the place `u`, for all `u` at once. -/
def row (Ψ : (U → G) →* G) (j : F →* G) : (U → F) →* G :=
  MonoidHom.mk' (fun k => Ψ fun w => j (k w)) (by
    intro k k'
    show Ψ (fun w => j ((k * k') w)) = Ψ (fun w => j (k w)) * Ψ (fun w => j (k' w))
    rw [← map_mul]
    exact congrArg Ψ (funext fun w => map_mul j (k w) (k' w)))

omit [DecidableEq U] in
theorem row_apply (Ψ : (U → G) →* G) (j : F →* G) (k : U → F) : row Ψ j k = Ψ fun w => j (k w) := rfl

theorem row_spot (Ψ : (U → G) →* G) (j : F →* G) (u : U) (a : F) : row Ψ j (spot u a) = copyAt Ψ u (j a) := by
  rw [row_apply, copyAt_apply]
  refine congrArg Ψ (funext fun w => ?_)
  by_cases h : w = u <;> simp [spot, h]

theorem row_comm (Ψ : (U → G) →* G) (j j' : F →* G) (u : U) (a : F) (k : U → F) :
    row Ψ j (spot u a) * row Ψ j' (cut u k) = row Ψ j' (cut u k) * row Ψ j (spot u a) := by
  have h1 : (fun w => j (spot u a w)) * (fun w => j' (cut u k w))
      = (fun w => j' (cut u k w)) * (fun w => j (spot u a w)) := by
    funext w
    by_cases h : w = u <;> simp [spot, cut, h]
  rw [row_apply, row_apply, ← map_mul, h1, map_mul]

end Row

end ContractingGroup

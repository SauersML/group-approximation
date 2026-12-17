/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic

/-!
# Elementary matrices as permutations

For an additive group `M`, `el i j f` adds `f` of the coordinate `j` to the coordinate `i` of a
vector in `ι → M`. These permutations satisfy the relations of elementary matrices: `el_bracket`,
`el_commute` and `el_pow_eq_one`. In particular `central_el`: two of them have a commutator that
commutes with both, unless they are of the form `el i j`, `el j i`.

`stab R` is the group of the permutations that preserve the relation `R`.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open scoped commutatorElement

/-! ### Commutators -/

section Commutators

variable {G : Type} [Group G]

theorem bracket_eq {a b q : G} (h : a * b = q * (b * a)) : ⁅a, b⁆ = q := by
  rw [commutatorElement_def, h]
  group

theorem bracket_mem {K : Subgroup G} {a b : G} (ha : a ∈ K) (hb : b ∈ K) : ⁅a, b⁆ ∈ K := by
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)

theorem central_symm {a b : G} (h : Commute ⁅a, b⁆ a ∧ Commute ⁅a, b⁆ b) :
    Commute ⁅b, a⁆ b ∧ Commute ⁅b, a⁆ a := by
  rw [← commutatorElement_inv]
  exact ⟨h.2.inv_left, h.1.inv_left⟩

theorem central_of_commute {a b : G} (h : Commute a b) :
    Commute ⁅a, b⁆ a ∧ Commute ⁅a, b⁆ b := by
  rw [commutatorElement_eq_one_iff_commute.mpr h]
  exact ⟨Commute.one_left a, Commute.one_left b⟩

theorem central_map {G' : Type} [Group G'] (f : G →* G') {a b : G}
    (h : Commute ⁅a, b⁆ a ∧ Commute ⁅a, b⁆ b) :
    Commute ⁅f a, f b⁆ (f a) ∧ Commute ⁅f a, f b⁆ (f b) := by
  rw [← map_commutatorElement]
  exact ⟨h.1.map f, h.2.map f⟩

/-- Homomorphisms map generated subgroups to generated subgroups. -/
theorem map_mem_closure {G' : Type} [Group G'] (f : G →* G') {ι : Type} {s : ι → G} {g : G}
    (hg : g ∈ Subgroup.closure (Set.range s)) :
    f g ∈ Subgroup.closure (Set.range fun i => f (s i)) := by
  have h : Subgroup.closure (Set.range s) ≤
      (Subgroup.closure (Set.range fun i => f (s i))).comap f := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    show f (s i) ∈ Subgroup.closure (Set.range fun i => f (s i))
    exact Subgroup.subset_closure ⟨i, rfl⟩
  exact h hg

/-- Membership in a subgroup generated inside a subgroup `H` can be checked outside `H`. -/
theorem mem_closure_of_coe {H : Subgroup G} {ι : Type} {s : ι → H} {x : H}
    (hx : (x : G) ∈ Subgroup.closure (Set.range fun i => (s i : G))) :
    x ∈ Subgroup.closure (Set.range s) := by
  have h : Subgroup.closure (Set.range fun i => (s i : G)) ≤
      (Subgroup.closure (Set.range s)).map H.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_map.mpr ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := Subgroup.mem_map.mp (h hx)
  have h1 : y = x := Subtype.ext e
  rw [← h1]
  exact hy

end Commutators

/-! ### Permutations that preserve a relation -/

theorem perm_apply_inv {W : Type} (g : Equiv.Perm W) (v : W) : g (g⁻¹ v) = v :=
  Equiv.apply_symm_apply g v

/-- The permutations that preserve the relation `R`. -/
def stab {W : Type} (R : W → W → Prop) : Subgroup (Equiv.Perm W) where
  carrier := {g | ∀ v v', R (g v) (g v') ↔ R v v'}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g g'} hg hg' v v' => (hg (g' v) (g' v')).trans (hg' v v')
  inv_mem' := fun {g} hg v v' => by
    have h1 := hg (g⁻¹ v) (g⁻¹ v')
    rw [perm_apply_inv, perm_apply_inv] at h1
    exact h1.symm

theorem mem_stab {W : Type} {R : W → W → Prop} {g : Equiv.Perm W} :
    g ∈ stab R ↔ ∀ v v', R (g v) (g v') ↔ R v v' := Iff.rfl

/-! ### Elementary matrices -/

section Elementary

variable {ι M : Type} [DecidableEq ι] [AddCommGroup M]

/-- Add `f` of the coordinate `j` to the coordinate `i`. -/
def el (i j : ι) (hij : i ≠ j) (f : M →+ M) : Equiv.Perm (ι → M) where
  toFun v r := v r + if r = i then f (v j) else 0
  invFun v r := v r - if r = i then f (v j) else 0
  left_inv v := by
    funext r
    show v r + (if r = i then f (v j) else 0) -
      (if r = i then f (v j + if j = i then f (v j) else 0) else 0) = v r
    rw [if_neg (Ne.symm hij), add_zero, add_sub_cancel_right]
  right_inv v := by
    funext r
    show v r - (if r = i then f (v j) else 0) +
      (if r = i then f (v j - if j = i then f (v j) else 0) else 0) = v r
    rw [if_neg (Ne.symm hij), sub_zero, sub_add_cancel]

variable {i j k l : ι} {hij : i ≠ j} {hkl : k ≠ l} {f g : M →+ M}

theorem el_apply (v : ι → M) (r : ι) :
    el i j hij f v r = v r + if r = i then f (v j) else 0 := rfl

theorem el_self (v : ι → M) : el i j hij f v i = v i + f (v j) := by
  rw [el_apply, if_pos rfl]

theorem el_ne {r : ι} (h : r ≠ i) (v : ι → M) : el i j hij f v r = v r := by
  rw [el_apply, if_neg h, add_zero]

theorem el_add : el i j hij f * el i j hij g = el i j hij (f + g) := by
  refine Equiv.ext fun v => funext fun r => ?_
  show el i j hij f (el i j hij g v) r = el i j hij (f + g) v r
  rw [el_apply (el i j hij g v), el_ne hij.symm, el_apply, el_apply, AddMonoidHom.add_apply]
  by_cases h : r = i
  · simp only [if_pos h]
    abel
  · simp only [if_neg h, add_zero]

theorem el_zero : el i j hij (0 : M →+ M) = 1 := by
  refine Equiv.ext fun v => funext fun r => ?_
  show el i j hij (0 : M →+ M) v r = v r
  rw [el_apply, AddMonoidHom.zero_apply, ite_self, add_zero]

theorem el_pow (n : ℕ) : el i j hij f ^ n = el i j hij (n • f) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, el_zero]
  | succ n ih => rw [pow_succ, ih, el_add, succ_nsmul]

theorem el_pow_eq_one {p : ℕ} (hM : ∀ u : M, p • u = 0) : el i j hij f ^ p = 1 := by
  have h : p • f = 0 := AddMonoidHom.ext fun u => hM (f u)
  rw [el_pow, h, el_zero]

theorem el_commute (h₁ : j ≠ k) (h₂ : l ≠ i) : Commute (el i j hij f) (el k l hkl g) := by
  show el i j hij f * el k l hkl g = el k l hkl g * el i j hij f
  refine Equiv.ext fun v => funext fun r => ?_
  show el i j hij f (el k l hkl g v) r = el k l hkl g (el i j hij f v) r
  rw [el_apply (el k l hkl g v), el_apply (el i j hij f v), el_ne h₁, el_ne h₂, el_apply, el_apply,
    add_right_comm]

theorem el_bracket {hjk : j ≠ k} (hik : i ≠ k) :
    ⁅el i j hij f, el j k hjk g⁆ = el i k hik (f.comp g) := by
  refine bracket_eq (Equiv.ext fun v => funext fun r => ?_)
  show el i j hij f (el j k hjk g v) r =
    el i k hik (f.comp g) (el j k hjk g (el i j hij f v)) r
  have c₂ : el i j hij f v k = v k := el_ne hik.symm v
  have c₃ : el j k hjk g (el i j hij f v) k = v k := (el_ne hjk.symm _).trans c₂
  rw [el_apply (el j k hjk g v), el_apply (el j k hjk g (el i j hij f v)), c₃, el_self,
    el_apply (el i j hij f v), c₂, el_apply, el_apply, AddMonoidHom.comp_apply, map_add]
  by_cases h : r = i
  · have h' : r ≠ j := fun e => hij (h.symm.trans e)
    simp only [if_pos h, if_neg h', add_zero]
    abel
  · simp only [if_neg h, add_zero]

/-- Two elementary matrices have a commutator that commutes with both, unless one is of the form
`el i j` and the other of the form `el j i`. -/
theorem central_el (h : ¬ (j = k ∧ l = i)) :
    Commute ⁅el i j hij f, el k l hkl g⁆ (el i j hij f) ∧
      Commute ⁅el i j hij f, el k l hkl g⁆ (el k l hkl g) := by
  by_cases h₁ : j = k
  · have h₂ : l ≠ i := fun e => h ⟨h₁, e⟩
    subst h₁
    rw [el_bracket h₂.symm]
    exact ⟨el_commute h₂ hij.symm, el_commute hkl.symm h₂⟩
  · by_cases h₂ : l = i
    · subst h₂
      refine central_symm ?_
      rw [el_bracket (Ne.symm h₁)]
      exact ⟨el_commute h₁ hkl.symm, el_commute hij.symm h₁⟩
    · exact central_of_commute (el_commute h₁ h₂)

/-- If `f` maps the additive subgroup `N` to itself, then `el i j f` preserves the set of the
vectors with entries in `N`. -/
theorem el_mem_iff (N : AddSubgroup M) (hf : ∀ u ∈ N, f u ∈ N) {v : ι → M} :
    (∀ r, el i j hij f v r ∈ N) ↔ ∀ r, v r ∈ N := by
  have key : v j ∈ N → ∀ r, (if r = i then f (v j) else 0) ∈ N := by
    intro h r
    by_cases hr : r = i
    · rw [if_pos hr]
      exact hf _ h
    · rw [if_neg hr]
      exact N.zero_mem
  constructor
  · intro h r
    have h₁ := h j
    rw [el_ne hij.symm] at h₁
    have h₂ := h r
    rw [el_apply] at h₂
    exact (N.add_mem_cancel_right (key h₁ r)).mp h₂
  · intro h r
    rw [el_apply]
    exact N.add_mem (h r) (key (h j) r)

theorem el_sub (v v' : ι → M) (r : ι) :
    el i j hij f v r - el i j hij f v' r = el i j hij f (fun r => v r - v' r) r := by
  rw [el_apply, el_apply, el_apply]
  by_cases h : r = i
  · simp only [if_pos h, map_sub]
    abel
  · simp only [if_neg h, add_zero]

end Elementary

end GkpCommuting

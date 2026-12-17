import GroupApproximation.Branch.Group
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Pi

/-!
# The group is a branch group

`IsBranch (grp N)` holds if `L` is perfect and all `N j` have finite index (`isBranch_grp`). The proofs go by induction
on the level, for all sequences `N` at the same time.

* `exists_split`: every element of `grp N` changes the first letter, and behind each letter it acts by an element of
  `grp (shift N)`.
* `mem_rigidLevel`: an element of `grp N` that keeps the first `n` letters of all words is in the rigid stabilizer of
  level `n`. If `n > 0`, it is a product of elements that act behind one first letter only, and each of them comes from
  an element of `grp (shift N)` that keeps the first `n - 1` letters.
* The elements that keep the first `n` letters have finite index, because there are only finitely many words with `n`
  letters.
-/

set_option autoImplicit false

open Equiv
open scoped Classical

noncomputable section

namespace BranchGroup

variable {L : Type} [Group L]

theorem place_mem (N : ℕ → Subgroup L) (p : Alt5 × L) (x : Letter (N 0)) :
    place N (sections N p) x ∈ grp (shift N) := by
  by_cases h : x.2 = unit (N 0)
  · rw [place_unit N _ h, sections]
    rcases pick_cases x.1 with h1 | h1 | h1 | h1
    · rw [h1, pick_zero]
      exact mark_mem (shift N) p
    · rw [h1, pick_one]
      exact rt_mem (shift N) p
    · rw [h1, pick_two]
      exact diag_mem (shift N) p.2
    · rw [pick_else h1]
      exact (grp (shift N)).one_mem
  · rw [place_ne N _ h]
    exact (grp (shift N)).one_mem

/-- The permutations that change the first letter and act behind each letter by an element of the next group. -/
def splitGroup (N : ℕ → Subgroup L) : Subgroup (Perm (Path N)) where
  carrier := {g | ∃ (q : Perm (Letter (N 0))) (k : Letter (N 0) → Perm (Path (shift N))),
    (∀ x, k x ∈ grp (shift N)) ∧ g = root N q * spread N k}
  one_mem' := ⟨1, 1, fun _ => (grp (shift N)).one_mem, by rw [map_one, map_one, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨q, k, hk, rfl⟩ ⟨q', k', hk', rfl⟩
    refine ⟨q * q', (fun x => k (q' x)) * k', fun x => (grp (shift N)).mul_mem (hk _) (hk' x), ?_⟩
    calc root N q * spread N k * (root N q' * spread N k')
        = root N q * (spread N k * root N q') * spread N k' := by simp only [mul_assoc]
      _ = root N q * (root N q' * spread N fun x => k (q' x)) * spread N k' := by rw [spread_mul_root]
      _ = root N (q * q') * spread N ((fun x => k (q' x)) * k') := by
        rw [map_mul, map_mul]
        simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨q, k, hk, rfl⟩
    refine ⟨q⁻¹, fun x => (k (q⁻¹ x))⁻¹, fun x => (grp (shift N)).inv_mem (hk _), ?_⟩
    have h1 : (root N q * spread N k)⁻¹ = spread N k⁻¹ * root N q⁻¹ := by rw [mul_inv_rev, map_inv, map_inv]
    exact h1.trans (spread_mul_root N k⁻¹ q⁻¹)

theorem exists_split {N : ℕ → Subgroup L} {g : Perm (Path N)} (hg : g ∈ grp N) :
    ∃ (q : Perm (Letter (N 0))) (k : Letter (N 0) → Perm (Path (shift N))),
      (∀ x, k x ∈ grp (shift N)) ∧ g = root N q * spread N k := by
  have h : grp N ≤ splitGroup N := grp_le
    (fun p => ⟨act (N 0) p, 1, fun _ => (grp (shift N)).one_mem, by rw [map_one, mul_one, rt_apply]⟩)
    (fun p => ⟨1, place N (sections N p), place_mem N p, by rw [map_one, one_mul, mark_eq]⟩)
    (fun l => ⟨act (N 0) (1, l), fun _ => diag (shift N) l, fun _ => diag_mem (shift N) l, diag_eq N l⟩)
  exact h hg

theorem split_cons (N : ℕ → Subgroup L) (q : Perm (Letter (N 0))) (k : Letter (N 0) → Perm (Path (shift N)))
    (x : Letter (N 0)) (v : Path (shift N)) : (root N q * spread N k) (cons x v) = cons (q x) (k x v) := rfl

/-- The elements of the group keep common beginnings. -/
theorem grp_agree (n : ℕ) : ∀ (N : ℕ → Subgroup L) {g : Perm (Path N)}, g ∈ grp N → ∀ x y : Path N,
    Agree n x y → Agree n (g x) (g y) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro N g hg w w' h
    obtain ⟨q, k, hk, rfl⟩ := exists_split hg
    obtain ⟨x, v, rfl⟩ := exists_cons w
    obtain ⟨y, u, rfl⟩ := exists_cons w'
    obtain ⟨h1, h2⟩ := agree_cons.1 h
    rw [split_cons, split_cons, ← h1]
    exact agree_cons.2 ⟨rfl, ih (shift N) (hk x) v u h2⟩

/-- The group is transitive on every level. -/
theorem grp_transitive (hL : commutator L = ⊤) (n : ℕ) : ∀ (N : ℕ → Subgroup L) (x y : Path N),
    ∃ g ∈ grp N, Agree n (g x) y := by
  induction n with
  | zero => exact fun N _ _ => ⟨1, (grp N).one_mem, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro N w w'
    obtain ⟨x, v, rfl⟩ := exists_cons w
    obtain ⟨y, u, rfl⟩ := exists_cons w'
    obtain ⟨p, hp⟩ := exists_act (N 0) x y
    obtain ⟨h, hh, hh'⟩ := ih (shift N) v u
    refine ⟨rt N p * behind N x h, (grp N).mul_mem (rt_mem N p) (behind_mem hL N x hh), ?_⟩
    rw [Perm.mul_apply, behind_same, rt_apply, root_cons, hp]
    exact agree_cons.2 ⟨rfl, hh'⟩

theorem behind_rigid (hL : commutator L = ⊤) (N : ℕ → Subgroup L) (x : Letter (N 0)) {n : ℕ} {v : Path (shift N)}
    {g : Perm (Path (shift N))} (hg : g ∈ rigid (grp (shift N)) n v) :
    behind N x g ∈ rigid (grp N) (n + 1) (cons x v : Path N) := by
  refine ⟨behind_mem hL N x hg.1, fun w hw => ?_⟩
  obtain ⟨y, u, rfl⟩ := exists_cons w
  by_cases h : y = x
  · have h1 : g u = u := hg.2 u fun h' => hw (agree_cons.2 ⟨h.symm, h'⟩)
    rw [h, behind_same, h1]
  · exact behind_other N h g u

theorem behind_rigidLevel (hL : commutator L = ⊤) (N : ℕ → Subgroup L) (x : Letter (N 0)) {n : ℕ}
    {g : Perm (Path (shift N))} (hg : g ∈ rigidLevel (grp (shift N)) n) :
    behind N x g ∈ rigidLevel (grp N) (n + 1) := by
  have h : rigidLevel (grp (shift N)) n ≤ (rigidLevel (grp N) (n + 1)).comap (behind N x) := by
    refine iSup_le fun v => ?_
    intro g hg
    show behind N x g ∈ ⨆ w, rigid (grp N) (n + 1) w
    exact Subgroup.mem_iSup_of_mem (cons x v : Path N) (behind_rigid hL N x hg)
  exact h hg

/-- An element that keeps the first `n` letters of all words is in the rigid stabilizer of level `n`. -/
theorem mem_rigidLevel (hL : commutator L = ⊤) (n : ℕ) : ∀ (N : ℕ → Subgroup L), (∀ j, (N j).FiniteIndex) →
    ∀ g ∈ grp N, (∀ w, Agree n (g w) w) → g ∈ rigidLevel (grp N) n := by
  induction n with
  | zero =>
    intro N _ g hg _
    show g ∈ ⨆ w, rigid (grp N) 0 w
    exact Subgroup.mem_iSup_of_mem (fun j => (0, unit (N j)) : Path N)
      ⟨hg, fun _ hy => (hy fun i hi => absurd hi (Nat.not_lt_zero i)).elim⟩
  | succ n ih =>
    intro N hN g hg h
    obtain ⟨q, k, hk, rfl⟩ := exists_split hg
    have h1 : ∀ x v, q x = x ∧ Agree n (k x v) v := fun x v => by
      have h2 := h (cons x v)
      rw [split_cons] at h2
      exact agree_cons.1 h2
    have h2 : q = 1 := Equiv.ext fun x => (h1 x fun j => (0, unit (shift N j))).1
    haveI := hN 0
    have h3 : k ∈ (rigidLevel (grp N) (n + 1)).comap (spread N) := Subgroup.pi_mem_of_mulSingle_mem k fun x =>
      behind_rigidLevel hL N x (ih (shift N) (fun j => hN (j + 1)) (k x) (hk x) fun v => (h1 x v).2)
    rw [h2, map_one, one_mul]
    exact h3

/-- The rigid stabilizers of the levels have finite index. -/
theorem finiteIndex_rigidLevel (hL : commutator L = ⊤) (N : ℕ → Subgroup L) [hN : ∀ j, (N j).FiniteIndex] (n : ℕ) :
    ((rigidLevel (grp N) n).subgroupOf (grp N)).FiniteIndex := by
  -- `fill a` is the word with the beginning `a`, and `F g a` is the beginning of its image under `g`.
  let fill : (∀ i : Fin n, Letter (N i)) → Path N := fun a j => if h : j < n then a ⟨j, h⟩ else (0, unit (N j))
  let F : grp N → (∀ i : Fin n, Letter (N i)) → ∀ i : Fin n, Letter (N i) := fun g a i => g.1 (fill a) i
  have key : ∀ g h : grp N, F g = F h → g⁻¹ * h ∈ (rigidLevel (grp N) n).subgroupOf (grp N) := by
    intro g h hgh
    refine Subgroup.mem_subgroupOf.2 (mem_rigidLevel hL n N hN _ (g⁻¹ * h).2 fun w => ?_)
    have h1 : Agree n w (fill fun i => w i) := fun i hi => (dif_pos hi).symm
    have h2 : Agree n (h.1 w) (g.1 w) := fun i hi =>
      (grp_agree n N h.2 _ _ h1 i hi).trans
        ((congrFun (congrFun hgh fun i => w i) ⟨i, hi⟩).symm.trans (grp_agree n N g.2 _ _ h1 i hi).symm)
    have h3 := grp_agree n N ((grp N).inv_mem g.2) _ _ h2
    have h4 : (g.1)⁻¹ (g.1 w) = w := g.1.symm_apply_apply w
    rw [h4] at h3
    exact h3
  haveI : Finite (grp N ⧸ (rigidLevel (grp N) n).subgroupOf (grp N)) :=
    Finite.of_injective (fun c => F c.out) fun c c' h =>
      (QuotientGroup.out_eq' c).symm.trans ((QuotientGroup.eq.2 (key _ _ h)).trans (QuotientGroup.out_eq' c'))
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **The group is a branch group.** -/
theorem isBranch_grp (hL : commutator L = ⊤) (N : ℕ → Subgroup L) [∀ j, (N j).FiniteIndex] : IsBranch (grp N) where
  agree := fun _ hg n x y h => grp_agree n N hg x y h
  transitive := fun n x y => grp_transitive hL n N x y
  finiteIndex := fun n => finiteIndex_rigidLevel hL N n

theorem nontrivial_letter (K : Subgroup L) : Nontrivial (Letter K) :=
  ⟨⟨(0, unit K), (1, unit K), fun h => by
    have h1 : (0 : Fin 5) = 1 := congrArg Prod.fst h
    exact absurd h1 (by decide)⟩⟩

end BranchGroup

end

import Mathlib.GroupTheory.Solvable
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Backward.Relators

/-!
# The second derived subgroup of `G(M)` is not trivial

Input for `thm:fixed-radical-membership` of `non_mf_group_notes.tex`, where the group is
said to be solvable *of derived length three*.  The library proves that the third derived
subgroup of `G(M)` is trivial.  Here it is shown that the second one is not, as soon as the
machine has a glass, so that the derived length is exactly three.

The element is `[[x_{q_j}, A_0], [a_{n+1}, A_{n+1}]]`.  In the model of
Kharlampovich--Myasnikov--Sapir (arXiv:1204.6506, Sec. 4.1) the first commutator is the
translation belonging to the class `c = q_j A_0`.  The second one sends a function `φ` to a
function whose value at `(v0, c)` is
`φ v0 c + φ v0 (c A_{n+1}) + φ (v0[n ↦ z3]) (c A_{n+1})` (`comm_a_bigA_val`).  A function that
depends only on the auxiliary coordinate `n` tells the two apart.
-/

namespace GroupApproximation.Full.Kharlampovich

namespace KMS

namespace Backward

open scoped commutatorElement

variable {K N : ℕ}

/-! ## Commutators in the derived series -/

theorem khComm_mem_derivedSeries_succ {G : Type*} [Group G] {k : ℕ} {u v : G}
    (hu : u ∈ derivedSeries G k) (hv : v ∈ derivedSeries G k) :
    khComm u v ∈ derivedSeries G (k + 1) := by
  have h : ⁅u⁻¹, v⁻¹⁆ ∈ derivedSeries G (k + 1) := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ((derivedSeries G k).inv_mem hu)
      ((derivedSeries G k).inv_mem hv)
  rw [commutatorElement_def, inv_inv, inv_inv] at h
  exact h

/-! ## The commutator of `a_{n+1}` and `A_{n+1}` on the model -/

theorem tAi_z1 (g : Tri → ZMod 2) (y : ZMod 2) : tAi.app .z1 g y = g .z3 := by
  simp only [Tab.app, tAi, Tri.sel_z1, Tri.sel_z2, Tri.sel_z3]
  ring

theorem tA_z3 (g : Tri → ZMod 2) (y : ZMod 2) : tA.app .z3 g y = g .z1 := by
  simp only [Tab.app, tA, Tri.sel_z1, Tri.sel_z2, Tri.sel_z3]
  ring

variable {M : Minsky.Machine K N}

/-- The value of `[a_{n+1}, A_{n+1}]` at the base vector and a class without the flag
`A_{n+1}`. -/
theorem comm_a_bigA_val (n : Fin K) {c : Cls M} (hc : actB M n.succ c) (φ : Fn K (Cls M)) :
    khComm (Small.perm M ⟨n, false, false⟩) (pB M n.succ) φ v0 c =
      φ v0 c + φ v0 (Cls.appBig n.succ c) +
        φ (Function.update v0 n .z3) (Cls.appBig n.succ c) := by
  have hd : ¬ actB M n.succ (Cls.appBig n.succ c) := not_actB_appBig n.succ c
  have h1 : ∀ ψ : Fn K (Cls M), (Small.perm M ⟨n, false, false⟩)⁻¹ ψ v0 c =
      ψ (Function.update v0 n .z3) c := by
    intro ψ
    have e : (Small.perm M ⟨n, false, false⟩)⁻¹ ψ v0 c =
        tAi.app .z1 (fun s ↦ ψ (Function.update v0 n s) c) (ψ v0 (Cls.appA n c)) :=
      perm_inv_of_act ⟨n, false, false⟩ ψ v0 hc
    rw [e, tAi_z1]
  have h2 : ∀ ψ : Fn K (Cls M), (pB M n.succ)⁻¹ ψ (Function.update v0 n .z3) c =
      ψ (Function.update v0 n .z3) c +
        ψ (Function.update v0 n .z3) (Cls.appBig n.succ c) := by
    intro ψ
    rw [pB_inv_apply]
    exact if_pos hc
  have h3 : ∀ ψ : Fn K (Cls M),
      Small.perm M ⟨n, false, false⟩ ψ (Function.update v0 n .z3) c = ψ v0 c := by
    intro ψ
    have e : Small.perm M ⟨n, false, false⟩ ψ (Function.update v0 n .z3) c =
        tA.app (Function.update v0 n .z3 n)
          (fun s ↦ ψ (Function.update (Function.update v0 n .z3) n s) c)
          (ψ (Function.update v0 n .z3) (Cls.appA n c)) :=
      perm_of_act ⟨n, false, false⟩ ψ (Function.update v0 n .z3) hc
    rw [e, Function.update_self, tA_z3, Function.update_idem, update_v0]
  have h4 : ∀ ψ : Fn K (Cls M),
      Small.perm M ⟨n, false, false⟩ ψ (Function.update v0 n .z3) (Cls.appBig n.succ c) =
        ψ (Function.update v0 n .z3) (Cls.appBig n.succ c) := fun ψ ↦
    (Small.isFix ⟨n, false, false⟩).fix ψ (Function.update v0 n .z3) (Cls.appBig n.succ c) hd
  show (Small.perm M ⟨n, false, false⟩)⁻¹ ((pB M n.succ)⁻¹
    (Small.perm M ⟨n, false, false⟩ (pB M n.succ φ))) v0 c = _
  rw [h1, h2, h3, h4, pB_of_act n.succ φ v0 hc, pB_fix n.succ φ (Function.update v0 n .z3) hd]

/-- A function on the model that depends only on the auxiliary coordinate `n`. -/
def coordFn (M : Minsky.Machine K N) (n : Fin K) : Fn K (Cls M) :=
  fun v _ ↦ Tri.sel (v n) 1 0 0

theorem coordFn_v0 (n : Fin K) (d : Cls M) : coordFn M n v0 d = 1 := rfl

theorem coordFn_z3 (n : Fin K) (d : Cls M) :
    coordFn M n (Function.update v0 n .z3) d = 0 := by
  show Tri.sel (Function.update v0 n .z3 n) (1 : ZMod 2) 0 0 = 0
  simp only [Function.update_self, Tri.sel_z3]

/-! ## The element of the second derived subgroup -/

/-- `[[x_{q_j}, A_0], [a_{n+1}, A_{n+1}]]` acts non-trivially on the model. -/
theorem mF_deep_ne_one (M : Minsky.Machine K N) (j : Fin (N + 1)) (n : Fin K) :
    mF M (khComm (khComm (gx j ∅) (gA 0)) (khComm (ga n) (gA n.succ))) ≠ 1 := by
  have h0 : actB M 0 (xCls M j ∅) := actB_xCls (Finset.notMem_empty 0)
  have hc : actB M n.succ (Cls.appBig 0 (xCls M j ∅)) :=
    (actB_appBig_ne (Fin.succ_ne_zero n).symm (xCls M j ∅)).2
      (actB_xCls (Finset.notMem_empty n.succ))
  have key : mF M (khComm (khComm (gx j ∅) (gA 0)) (khComm (ga n) (gA n.succ))) =
      tau (ev (v0 (K := K)) (Cls.appBig 0 (xCls M j ∅)) + fun φ ↦
        ev (v0 (K := K)) (Cls.appBig 0 (xCls M j ∅))
          (khComm (Small.perm M ⟨n, false, false⟩) (pB M n.succ) φ)) := by
    rw [map_khComm, map_khComm, map_khComm, mF_gx, mF_gA, mF_gA, mF_ga, bigA_val 0 h0,
      ← map_khComm liftP (Small.perm M ⟨n, false, false⟩) (pB M n.succ), khComm_tau_liftP]
  intro h
  have h1 := congrFun (tau_injective (key.symm.trans (h.trans tau_zero.symm))) (coordFn M n)
  have h2 : coordFn M n v0 (Cls.appBig 0 (xCls M j ∅)) +
      khComm (Small.perm M ⟨n, false, false⟩) (pB M n.succ) (coordFn M n) v0
        (Cls.appBig 0 (xCls M j ∅)) = 0 := h1
  rw [comm_a_bigA_val n hc, coordFn_v0, coordFn_v0, coordFn_z3] at h2
  exact absurd h2 (by decide)

/-- The second derived subgroup of `G(M)` is not trivial when `M` has a glass. -/
theorem derivedSeries_two_ne_bot (M : Minsky.Machine K N) (n : Fin K) :
    derivedSeries (KhGroup M) 2 ≠ ⊥ := by
  intro h
  have ht : ∀ g : KhGroup M, g ∈ derivedSeries (KhGroup M) 0 := by
    intro g
    rw [derivedSeries_zero]
    exact Subgroup.mem_top g
  have hx : PresentedGroup.mk (relators M)
      (khComm (khComm (gx 0 ∅) (gA 0)) (khComm (ga n) (gA n.succ))) ∈
        derivedSeries (KhGroup M) 2 := by
    rw [map_khComm, map_khComm, map_khComm]
    exact khComm_mem_derivedSeries_succ (k := 1)
      (khComm_mem_derivedSeries_succ (k := 0) (ht _) (ht _))
      (khComm_mem_derivedSeries_succ (k := 0) (ht _) (ht _))
  rw [h, Subgroup.mem_bot] at hx
  exact mF_deep_ne_one M 0 n ((modelHom_mk (M := M) _).symm.trans
    ((congrArg (fun y ↦ modelHom M y) hx).trans (map_one (modelHom M))))

end Backward

end KMS

end GroupApproximation.Full.Kharlampovich

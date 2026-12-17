import GroupApproximation.Branch.Average
import GroupApproximation.Branch.Cohomology
import GroupApproximation.Branch.FreeProduct

/-!
# A branch group that is not boundedly acyclic: the theorem

This answers Problem 21.116 of the Kourovka Notebook, by E. Schesler: "Is every branch group boundedly acyclic?" The
answer is no. `Statement.lean` says how the words are read.

The group is `grp N` for the free product `FreeAlt` of two copies of the alternating group on five points and a sequence
`N` of normal subgroups of finite index. `FreeAlt` is finitely generated and perfect, and it has a quasimorphism that
grows linearly on the powers of one element `g` (`FreeProduct.lean`). So `grp N` is a finitely generated perfect branch
group (`Group.lean`, `Branch.lean`) and has a quasimorphism that grows linearly on the powers of `diag N g`
(`Average.lean`). The homogeneous quasimorphism near it is not `0`. On a perfect group its coboundary is a bounded
cocycle that is not the coboundary of a bounded function (`Cohomology.lean`).
-/

set_option autoImplicit false

namespace BranchGroup

/-- **There is a finitely generated perfect branch group with a homogeneous quasimorphism that is not `0`, and this
group is not boundedly acyclic.** -/
theorem exists_branch_not_isBoundedlyAcyclic :
    ∃ (X : ℕ → Type) (_ : ∀ n, Finite (X n)) (_ : ∀ n, Nontrivial (X n)) (G : Subgroup (Equiv.Perm (∀ n, X n))),
      IsBranch G ∧ G.FG ∧ commutator G = ⊤ ∧
      (∃ φ : G → ℝ, IsQuasimorphism φ ∧ (∀ (g : G) (n : ℤ), φ (g ^ n) = n * φ g) ∧ ∃ g, φ g ≠ 0) ∧
      ¬ IsBoundedlyAcyclic G := by
  obtain ⟨N, h1, h2, h3⟩ := exists_subgroups_freeAlt
  obtain ⟨f, a, hf, ha⟩ := exists_quasimorphism_freeAlt
  haveI : ∀ n, (N n).FiniteIndex := h2
  have hN : Fine N := ⟨h1, h3⟩
  obtain ⟨F, hF, hFd⟩ := hN.exists_quasimorphism_grp hf
  obtain ⟨φ, hφ, hhom, hval⟩ := exists_homogeneous hF
  have hperf := perfect_grp commutator_freeAlt N
  have hne : φ ⟨diag N a, diag_mem N a⟩ ≠ 0 := by
    have h4 : φ ⟨diag N a, diag_mem N a⟩ = 2 := by
      refine hval _ 2 fun n => ?_
      have h5 : (⟨diag N a, diag_mem N a⟩ : grp N) ^ n = ⟨diag N (a ^ n), diag_mem N (a ^ n)⟩ :=
        Subtype.ext (map_pow (diag N) a n).symm
      rw [h5, hFd, ha]
    rw [h4]
    exact two_ne_zero
  exact ⟨fun n => Letter (N n), fun _ => inferInstance, fun n => nontrivial_letter (N n), grp N,
    isBranch_grp commutator_freeAlt N, fg_grp fg_freeAlt N, hperf, ⟨φ, hφ, hhom, _, hne⟩,
    not_isBoundedlyAcyclic hperf hφ (unbounded_of_homogeneous hhom hne)⟩

end BranchGroup

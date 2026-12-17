import GroupApproximation.Stirring.Hull.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Filling in the finite pockets of the complement of a finite set

For a finite set `A` in `ℤ^d`, `d ≥ 2`, the complement has one infinite component `outside A`, and
`hull A` is the rest.

* `outside_conn`, `hull_finite`, `hull_conn`, `hull_box`: the outside is connected; the hull is
  finite, it is connected if `A` is, and it lies in the coordinate bounding box of `A`.
* `mem_of_hull`: if an edge leads out of the hull, its inner end is in `A`.
* `hull_laminar`: the hulls of two disjoint finite connected sets are disjoint or nested.
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ} {A A' S : Set (Site d)} {v w : Site d}

/-! ## Far away -/

/-- The sites with a coordinate larger than `N` or smaller than `-N`. -/
def far (d : ℕ) (N : ℤ) : Set (Site d) := {z | ∃ i, N < z i ∨ z i < -N}

theorem far_linked (hd : 2 ≤ d) {N : ℤ} {z : Site d} (hz : z ∈ far d N) :
    Linked Adj (far d N) z fun _ ↦ N + 1 := by
  obtain ⟨i, hi⟩ := hz
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 : Linked Adj (far d N) z (Function.update z j (N + 1)) := linked_to fun m _ ↦
    ⟨i, by rwa [Function.update_of_ne hj.symm]⟩
  refine h1.trans (linked_coords fun p hp k _ ↦ ?_)
  have hpj : p j = N + 1 := by
    rcases hp j with h | h
    · rw [h, Function.update_self]
    · exact h
  by_cases hkj : k = j
  · have e : Function.update p k (N + 1) = p := by
      rw [hkj, ← hpj, Function.update_eq_self]
    show Linked Adj (far d N) p (Function.update p k (N + 1))
    rw [e]
    exact Linked.refl p
  · refine linked_to fun m _ ↦ ⟨j, Or.inl ?_⟩
    rw [Function.update_of_ne (Ne.symm hkj), hpj]
    omega

theorem far_conn (hd : 2 ≤ d) (N : ℤ) : IsConn Adj (far d N) := fun _ hx _ hy ↦
  (far_linked hd hx).trans ((far_linked hd hy).symm fun _ _ ↦ adj_symm)

theorem far_infinite (hd : 2 ≤ d) (N : ℤ) : (far d N).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun (n : ℕ) (_ : Fin d) ↦ N + 1 + n) ?_ ?_
  · intro m n h
    have h' : N + 1 + (m : ℤ) = N + 1 + n := congrFun h ⟨0, by omega⟩
    omega
  · intro n
    refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
    show N < N + 1 + (n : ℤ)
    omega

theorem compl_far_finite (d : ℕ) (N : ℤ) : (far d N)ᶜ.Finite := by
  refine (Set.finite_Icc (fun _ : Fin d ↦ -N) fun _ ↦ N).subset fun z hz ↦ ?_
  have h : ∀ i, -N ≤ z i ∧ z i ≤ N := fun i ↦ by
    have h' : ¬ (N < z i ∨ z i < -N) := fun h' ↦ hz ⟨i, h'⟩
    omega
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

theorem exists_far (hA : A.Finite) : ∃ N, ∀ z ∈ far d N, z ∉ A := by
  obtain ⟨N, hN⟩ := (hA.image fun a ↦ ∑ i, |a i|).bddAbove
  refine ⟨N, ?_⟩
  rintro z ⟨i, hi⟩ hz
  have h1 : ∑ i, |z i| ≤ N := hN ⟨z, hz, rfl⟩
  have h2 : |z i| ≤ ∑ i, |z i| :=
    Finset.single_le_sum (f := fun i ↦ |z i|) (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  have h3 := abs_le.1 (h2.trans h1)
  omega

/-! ## The outside -/

theorem outside_closed (hv : v ∈ outside A) (h : Linked Adj Aᶜ v w) : w ∈ outside A :=
  ⟨h.mem hv.1, hv.2.mono fun _ hz ↦ (h.symm fun _ _ ↦ adj_symm).trans hz⟩

/-- A path that starts in the outside and avoids `A` stays in the outside. -/
theorem linked_outside (hv : v ∈ outside A) (h : Linked Adj Aᶜ v w) :
    Linked Adj (outside A) v w :=
  (h.induct (P := fun z ↦ Linked Adj Aᶜ v z ∧ Linked Adj (outside A) v z)
    ⟨Linked.refl v, Linked.refl v⟩ fun _ _ ha hb hab ih ↦
      ⟨ih.1.tail ha hb hab, ih.2.tail (outside_closed hv ih.1)
        (outside_closed hv (ih.1.tail ha hb hab)) hab⟩).2

theorem mem_outside_iff (hd : 2 ≤ d) {N : ℤ} (hN : ∀ z ∈ far d N, z ∉ A) :
    v ∈ outside A ↔ v ∉ A ∧ ∃ w ∈ far d N, Linked Adj Aᶜ v w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 ((compl_far_finite d N).subset fun w hw hf ↦ h ⟨w, hf, hw⟩)
  · rintro ⟨h1, w, hw, h⟩
    exact ⟨h1, (far_infinite hd N).mono fun z hz ↦ h.trans ((far_conn hd N w hw z hz).mono hN)⟩

theorem outside_conn (hd : 2 ≤ d) (hA : A.Finite) : IsConn Adj (outside A) := by
  intro v hv v' hv'
  obtain ⟨N, hN⟩ := exists_far hA
  obtain ⟨-, w, hw, h⟩ := (mem_outside_iff hd hN).1 hv
  obtain ⟨-, w', hw', h'⟩ := (mem_outside_iff hd hN).1 hv'
  exact linked_outside hv ((h.trans ((far_conn hd N w hw w' hw').mono hN)).trans
    (h'.symm fun _ _ ↦ adj_symm))

/-- A connected set that avoids `A` and has one site in the outside lies in the outside. -/
theorem subset_outside (hS : IsConn Adj S) (hSA : S ⊆ Aᶜ) (hv : v ∈ S) (hvA : v ∈ outside A) :
    S ⊆ outside A := fun x hx ↦ outside_closed hvA ((hS v hv x hx).mono hSA)

/-! ## The hull -/

theorem hull_compl (A : Set (Site d)) : (hull A)ᶜ = outside A := compl_compl _

theorem subset_hull (A : Set (Site d)) : A ⊆ hull A := fun _ ha h ↦ h.1 ha

theorem mem_outside_of_notMem (h : v ∉ hull A) : v ∈ outside A :=
  by_contra fun h' ↦ h h'

theorem hull_finite (hd : 2 ≤ d) (hA : A.Finite) : (hull A).Finite := by
  obtain ⟨N, hN⟩ := exists_far hA
  exact (compl_far_finite d N).subset fun z hz hf ↦
    hz ((mem_outside_iff hd hN).2 ⟨hN z hf, z, hf, Linked.refl z⟩)

/-- A step from a site of the hull that is not in `A` does not leave the hull. -/
theorem hull_step (hv : v ∈ hull A) (hvA : v ∉ A) (h : Adj v w) : w ∈ hull A := fun hw ↦
  hv (outside_closed hw (Linked.single hw.1 hvA (adj_symm h)))

/-- If an edge leads out of the hull, its inner end is in `A`. -/
theorem mem_of_hull (hv : v ∈ hull A) (hw : w ∉ hull A) (h : Adj v w) : v ∈ A :=
  by_contra fun hvA ↦ hw (hull_step hv hvA h)

theorem hull_conn (hA : IsConn Adj A) (hne : A.Nonempty) : IsConn Adj (hull A) := by
  obtain ⟨a₀, ha₀⟩ := hne
  have key : ∀ z, z ∈ hull A → ∃ a ∈ A, Linked Adj (hull A) z a := fun z ↦
    (linked_univ a₀ z).induct (P := fun z ↦ z ∈ hull A → ∃ a ∈ A, Linked Adj (hull A) z a)
      (fun _ ↦ ⟨a₀, ha₀, Linked.refl a₀⟩) fun u v _ _ huv ih hv ↦ by
        by_cases hvA : v ∈ A
        · exact ⟨v, hvA, Linked.refl v⟩
        · have hu := hull_step hv hvA (adj_symm huv)
          obtain ⟨a, ha, h⟩ := ih hu
          exact ⟨a, ha, (Linked.single hv hu (adj_symm huv)).trans h⟩
  intro x hx y hy
  obtain ⟨a, ha, h⟩ := key x hx
  obtain ⟨b, hb, h'⟩ := key y hy
  exact (h.trans ((hA a ha b hb).mono (subset_hull A))).trans (h'.symm fun _ _ ↦ adj_symm)

/-- The hull lies in the coordinate bounding box. -/
theorem hull_box (hd : 2 ≤ d) (hA : A.Finite) : hull A ⊆ box 0 A := by
  obtain ⟨N, hN⟩ := exists_far hA
  intro z hz i
  by_contra h
  refine hz ((mem_outside_iff hd hN).2 ?_)
  by_cases h1 : ∃ a ∈ A, a i ≤ z i
  · by_cases h2 : ∃ b ∈ A, z i ≤ b i
    · obtain ⟨a, ha, h1⟩ := h1
      obtain ⟨b, hb, h2⟩ := h2
      exact (h ⟨a, ha, b, hb, by omega, by omega⟩).elim
    · -- All sites of `A` are below: go up.
      obtain ⟨t, ht1, ht2⟩ : ∃ t, z i ≤ t ∧ N < t := ⟨max (z i) (N + 1), by omega, by omega⟩
      refine ⟨fun hzA ↦ h2 ⟨z, hzA, le_rfl⟩, Function.update z i t, ⟨i, Or.inl ?_⟩,
        linked_to fun m hm hmA ↦ h2 ⟨_, hmA, ?_⟩⟩
      · rwa [Function.update_self]
      · rw [Function.update_self]
        omega
  · -- All sites of `A` are above: go down.
    obtain ⟨t, ht1, ht2⟩ : ∃ t, t ≤ z i ∧ t < -N := ⟨min (z i) (-N - 1), by omega, by omega⟩
    refine ⟨fun hzA ↦ h1 ⟨z, hzA, le_rfl⟩, Function.update z i t, ⟨i, Or.inr ?_⟩,
      linked_to fun m hm hmA ↦ h1 ⟨_, hmA, ?_⟩⟩
    · rwa [Function.update_self]
    · rw [Function.update_self]
      omega

theorem rim_nonempty (hd : 2 ≤ d) {H : Set (Site d)} (hH : H.Finite) (hne : H.Nonempty) :
    (rim H).Nonempty := by
  obtain ⟨i⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu, hmax⟩ := Set.exists_max_image H (fun z ↦ z i) hH hne
  refine ⟨u + Pi.single i 1, fun h ↦ ?_, u, hu, adj_add u i⟩
  have h1 : (u + Pi.single i 1 : Site d) i ≤ u i := hmax _ h
  rw [Pi.add_apply, Pi.single_apply, if_pos rfl] at h1
  omega

/-! ## Two hulls -/

theorem hull_subset (h : A' ⊆ hull A) : hull A' ⊆ hull A := by
  intro v hv hvA
  refine hv ⟨fun h' ↦ h h' hvA, hvA.2.mono fun w hw ↦ ?_⟩
  exact (linked_outside hvA hw).mono fun z hz h' ↦ h h' hz

/-- **The hulls of two disjoint finite connected sets are disjoint or nested.** -/
theorem hull_laminar (hA : IsConn Adj A) (hne : A.Nonempty) (hA' : IsConn Adj A')
    (h : Disjoint A A') :
    Disjoint (hull A) (hull A') ∨ hull A ⊆ hull A' ∨ hull A' ⊆ hull A := by
  by_cases h1 : A' ⊆ hull A
  · exact Or.inr (Or.inr (hull_subset h1))
  by_cases h2 : A ⊆ hull A'
  · exact Or.inr (Or.inl (hull_subset h2))
  left
  obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 h1
  obtain ⟨w, hw, hwA⟩ := Set.not_subset.1 h2
  have h3 : A' ⊆ outside A := subset_outside hA'
    (fun _ hx hx' ↦ Set.disjoint_left.1 h hx' hx) hv (mem_outside_of_notMem hvA)
  have h4 : hull A ⊆ outside A' := subset_outside (hull_conn hA hne)
    (fun _ hx hx' ↦ hx (h3 hx')) (subset_hull A hw) (mem_outside_of_notMem hwA)
  exact Set.disjoint_left.2 fun _ hx hx' ↦ hx' (h4 hx)

end Stirring.Hull

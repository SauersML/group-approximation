import GroupApproximation.Stirring.Hull.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The outer boundary of a connected set with connected complement is connected

* `exists_potential`: a function on the edges of `ℤ^d` whose sum around each unit square is zero is
  the difference of a function on the sites.
* `rim_conn`: if `H` and its complement are connected by nearest-neighbour steps, then the sites just
  outside `H` are connected by steps of sup norm at most one.  Neither `H` nor its complement has to
  be finite, and `d` is arbitrary.

This is the case of `ℤ^d` in a theorem of Á. Timár, *Boundary-connectivity via graph theory*,
Proc. Amer. Math. Soc. 141 (2013).  The proof here: suppose that the boundary has a component `T`
that is not all of it.  Count an edge from the complement into `H` with weight one if its outer end is
in `T`, and with weight zero otherwise.  Around each unit square the weights add up to zero, since the
boundary sites of one square are all in `T` or all outside `T`.  So the weights are the differences of
a function on the sites.  It is constant on `H` and constant on the complement, hence all edges across
the boundary have the same weight, a contradiction.
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ}

/-! ## Functions with given differences -/

theorem exists_primitive (h : ℤ → ℤ) : ∃ F : ℤ → ℤ, ∀ n, F (n + 1) - F n = h n := by
  refine ⟨fun n ↦ ∑ m ∈ Finset.Ico 0 n, h m - ∑ m ∈ Finset.Ico n 0, h m, fun n ↦ ?_⟩
  beta_reduce
  rcases le_or_gt 0 n with hn | hn
  · have e1 : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have e2 : Finset.Ico (n + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico n 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e4 : n ∉ Finset.Ico 0 n := by
      rw [Finset.mem_Ico]
      omega
    rw [e1, e2, e3, Finset.sum_insert e4, Finset.sum_empty]
    ring
  · have e1 : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have e2 : Finset.Ico 0 (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico 0 n = ∅ := Finset.Ico_eq_empty (by omega)
    have e4 : n ∉ Finset.Ico (n + 1) 0 := by
      rw [Finset.mem_Ico]
      omega
    rw [e1, e2, e3, Finset.sum_insert e4, Finset.sum_empty]
    ring

theorem update_add_same (x : Site d) (j : Fin d) (t : ℤ) :
    Function.update (x + Pi.single j 1) j t = Function.update x j t := by
  ext k
  by_cases h : k = j
  · rw [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Pi.add_apply, Pi.single_apply, if_neg h,
      add_zero]

theorem update_add_ne (x : Site d) {i j : Fin d} (hij : i ≠ j) (t : ℤ) :
    Function.update (x + Pi.single i 1) j t = Function.update x j t + Pi.single i 1 := by
  ext k
  simp only [Pi.add_apply, Function.update_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> first | omega | exact absurd (h2.symm.trans h1) hij | exact absurd (h1.symm.trans h2) hij

/-- If the values of `δ` on the edges add up to zero around each unit square, then `δ` is the
difference of a function on the sites. -/
theorem exists_potential (δ : Site d → Fin d → ℤ)
    (hδ : ∀ x i j, δ x i + δ (x + Pi.single i 1) j = δ x j + δ (x + Pi.single j 1) i) :
    ∃ f : Site d → ℤ, ∀ x i, f (x + Pi.single i 1) - f x = δ x i := by
  choose P hP using exists_primitive
  have key : ∀ s : Finset (Fin d), ∃ f : Site d → ℤ,
      ∀ i ∈ s, ∀ x, f (x + Pi.single i 1) - f x = δ x i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
    | insert j s hj ih =>
      obtain ⟨f, hf⟩ := ih
      -- What `f` leaves over in the direction `j` does not change in the directions in `s`.
      obtain ⟨η, hη⟩ : ∃ η : Site d → ℤ, ∀ x, η x = δ x j - (f (x + Pi.single j 1) - f x) :=
        ⟨_, fun _ ↦ rfl⟩
      have hc : ∀ i ∈ s, ∀ x, η (x + Pi.single i 1) = η x := by
        intro i hi x
        have h1 := hδ x i j
        have h2 := hf i hi x
        have h3 := hf i hi (x + Pi.single j 1)
        rw [add_right_comm] at h3
        rw [hη, hη]
        linarith
      -- Sum it up along the lines in the direction `j`.
      obtain ⟨L, hL⟩ : ∃ L : Site d → ℤ → ℤ, ∀ x t, L x t = η (Function.update x j t) :=
        ⟨_, fun _ _ ↦ rfl⟩
      have hL1 : ∀ x, L (x + Pi.single j 1) = L x := fun x ↦ funext fun t ↦ by
        rw [hL, hL, update_add_same]
      have hL2 : ∀ i ∈ s, ∀ x, L (x + Pi.single i 1) = L x := fun i hi x ↦ funext fun t ↦ by
        have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
        rw [hL, hL, update_add_ne x hij, hc i hi]
      refine ⟨fun x ↦ f x + P (L x) (x j), fun i hi x ↦ ?_⟩
      beta_reduce
      rcases Finset.mem_insert.1 hi with h | h
      · rw [h, hL1]
        have e2 : (x + Pi.single j 1 : Site d) j = x j + 1 := by
          rw [Pi.add_apply, Pi.single_apply, if_pos rfl]
        have e3 := hP (L x) (x j)
        rw [hL, Function.update_eq_self, hη] at e3
        rw [e2]
        linarith
      · have hij : i ≠ j := fun e ↦ hj (e ▸ h)
        have e2 : (x + Pi.single i 1 : Site d) j = x j := by
          rw [Pi.add_apply, Pi.single_apply, if_neg hij.symm, add_zero]
        have e3 := hf i h x
        rw [hL2 i h, e2]
        linarith
  obtain ⟨f, hf⟩ := key Finset.univ
  exact ⟨f, fun x i ↦ hf i (Finset.mem_univ i) x⟩

/-! ## The corners of a unit square -/

/-- Each coordinate of `p` is that of `x`, or larger by one. -/
def InCube (x p : Site d) : Prop := ∀ k, x k ≤ p k ∧ p k ≤ x k + 1

theorem InCube.near {x p q : Site d} (hp : InCube x p) (hq : InCube x q) : Near 1 p q :=
  near_iff.2 fun k ↦ by
    have h1 := hp k
    have h2 := hq k
    omega

theorem inCube_self (x : Site d) : InCube x x := fun k ↦ by omega

theorem inCube_add (x : Site d) (i : Fin d) : InCube x (x + Pi.single i 1) := fun k ↦ by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

theorem inCube_add_add (x : Site d) {i j : Fin d} (hij : i ≠ j) :
    InCube x (x + Pi.single i 1 + Pi.single j 1) := fun k ↦ by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> first | omega | exact absurd (h1.symm.trans h2) hij

/-! ## The boundary -/

/-- **The outer boundary is connected.**  If `H` and its complement are connected by nearest-neighbour
steps, then the sites just outside `H` are connected by steps of sup norm at most one. -/
theorem rim_conn {H : Set (Site d)} (hH : IsConn Adj H) (hU : IsConn Adj Hᶜ) :
    IsConn (Near 1) (rim H) := by
  classical
  intro a ha b hb
  by_contra hab
  -- The component `T` of `a` in the boundary.
  obtain ⟨T, hT⟩ : ∃ T : Set (Site d), ∀ v, v ∈ T ↔ v ∈ rim H ∧ Linked (Near 1) (rim H) a v :=
    ⟨{v | v ∈ rim H ∧ Linked (Near 1) (rim H) a v}, fun _ ↦ Iff.rfl⟩
  have haT : a ∈ T := (hT a).2 ⟨ha, Linked.refl a⟩
  have hbT : b ∉ T := fun h ↦ hab ((hT b).1 h).2
  have hTH : ∀ v ∈ H, v ∉ T := fun v hv h ↦ ((hT v).1 h).1.1 hv
  have habs : ∀ p ∈ T, ∀ v ∈ rim H, Near 1 p v → v ∈ T := fun p hp v hv h ↦
    (hT v).2 ⟨hv, ((hT p).1 hp).2.tail ((hT p).1 hp).1 hv h⟩
  -- The indicators of `T` and `H`, and the weights of the edges.
  obtain ⟨τ, hτ1, hτ0⟩ : ∃ τ : Site d → ℤ, (∀ v ∈ T, τ v = 1) ∧ ∀ v ∉ T, τ v = 0 :=
    ⟨fun v ↦ if v ∈ T then 1 else 0, fun _ h ↦ if_pos h, fun _ h ↦ if_neg h⟩
  obtain ⟨η, hη1, hη0⟩ : ∃ η : Site d → ℤ, (∀ v ∈ H, η v = 1) ∧ ∀ v ∉ H, η v = 0 :=
    ⟨fun v ↦ if v ∈ H then 1 else 0, fun _ h ↦ if_pos h, fun _ h ↦ if_neg h⟩
  obtain ⟨w, hw⟩ : ∃ w : Site d → Site d → ℤ, ∀ p q, w p q = τ p * η q - τ q * η p :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hanti : ∀ p q, w q p = -w p q := fun p q ↦ by
    rw [hw, hw]
    ring
  -- Away from `T` the weights are zero.
  have hnone : ∀ p q, p ∉ T → q ∉ T → w p q = 0 := fun p q hp hq ↦ by
    rw [hw, hτ0 p hp, hτ0 q hq, zero_mul, zero_mul, sub_zero]
  -- Near a site of `T` they are the differences of the indicator of `H`.
  have hfull : ∀ t ∈ T, ∀ p q, Adj p q → Near 1 t p → Near 1 t q → w p q = η q - η p := by
    intro t ht p q hpq hp hq
    rw [hw]
    by_cases h1 : p ∈ H
    · by_cases h2 : q ∈ H
      · rw [hη1 p h1, hη1 q h2, hτ0 p (hTH p h1), hτ0 q (hTH q h2)]
        ring
      · rw [hη1 p h1, hη0 q h2, hτ0 p (hTH p h1), hτ1 q (habs t ht q ⟨h2, p, h1, hpq⟩ hq)]
        ring
    · by_cases h2 : q ∈ H
      · rw [hη0 p h1, hη1 q h2, hτ0 q (hTH q h2),
          hτ1 p (habs t ht p ⟨h1, q, h2, adj_symm hpq⟩ hp)]
        ring
      · rw [hη0 p h1, hη0 q h2]
        ring
  -- So they add up to zero around each unit square.
  have hclosed : ∀ (x : Site d) (i j : Fin d),
      w x (x + Pi.single i 1) + w (x + Pi.single i 1) (x + Pi.single i 1 + Pi.single j 1) =
        w x (x + Pi.single j 1) + w (x + Pi.single j 1) (x + Pi.single j 1 + Pi.single i 1) := by
    intro x i j
    by_cases hij : i = j
    · rw [hij]
    have e : x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1 :=
      add_right_comm _ _ _
    have a1 := adj_add x i
    have a2 := adj_add (x + Pi.single i 1) j
    have a3 := adj_add x j
    have a4 := adj_add (x + Pi.single j 1) i
    have c0 := inCube_self x
    have c1 := inCube_add x i
    have c2 := inCube_add x j
    have c3 := inCube_add_add x hij
    rw [e] at a4 ⊢
    by_cases h : ∃ t ∈ T, InCube x t
    · obtain ⟨t, ht, hc⟩ := h
      rw [hfull t ht _ _ a1 (hc.near c0) (hc.near c1), hfull t ht _ _ a2 (hc.near c1) (hc.near c3),
        hfull t ht _ _ a3 (hc.near c0) (hc.near c2), hfull t ht _ _ a4 (hc.near c2) (hc.near c3)]
      ring
    · have n0 : x ∉ T := fun ht ↦ h ⟨_, ht, c0⟩
      have n1 : x + Pi.single i 1 ∉ T := fun ht ↦ h ⟨_, ht, c1⟩
      have n2 : x + Pi.single j 1 ∉ T := fun ht ↦ h ⟨_, ht, c2⟩
      have n3 : x + Pi.single i 1 + Pi.single j 1 ∉ T := fun ht ↦ h ⟨_, ht, c3⟩
      rw [hnone _ _ n0 n1, hnone _ _ n1 n3, hnone _ _ n0 n2, hnone _ _ n2 n3]
  -- Hence they are the differences of a function on the sites.
  obtain ⟨f, hf⟩ := exists_potential (fun x i ↦ w x (x + Pi.single i 1)) hclosed
  have hstep : ∀ p q, Adj p q → f q - f p = w p q := by
    rintro p q ⟨i, h | h⟩
    · rw [h]
      exact hf p i
    · have h1 : f (q + Pi.single i 1) - f q = w q (q + Pi.single i 1) := hf q i
      rw [h, hanti, ← h1]
      ring
  -- It is constant on `H` and constant on the complement.
  have hconst : ∀ S : Set (Site d), (∀ p ∈ S, ∀ q ∈ S, w p q = 0) → ∀ p q,
      Linked Adj S p q → f q = f p := fun S hS p q h ↦
    h.induct (P := fun v ↦ f v = f p) rfl fun u v hu hv huv e ↦ by
      have h1 := hstep u v huv
      rw [hS u hu v hv] at h1
      have h2 : f u = f p := e
      show f v = f p
      linarith
  obtain ⟨u, hu, hua⟩ := ha.2
  obtain ⟨u', hu', hub⟩ := hb.2
  have c1 : f u' = f u :=
    hconst H (fun p hp q hq ↦ hnone p q (hTH p hp) (hTH q hq)) u u' (hH u hu u' hu')
  have c2 : f b = f a := by
    refine hconst Hᶜ (fun p hp q hq ↦ ?_) a b (hU a ha.1 b hb.1)
    rw [hw, hη0 p hp, hη0 q hq, mul_zero, mul_zero, sub_zero]
  -- But the edges at `a` and at `b` have different weights.
  have s1 := hstep u a hua
  have s2 := hstep u' b hub
  rw [hw, hτ0 u (hTH u hu), hτ1 a haT, hη1 u hu] at s1
  rw [hnone u' b (hTH u' hu') hbT] at s2
  linarith

end Stirring.Hull

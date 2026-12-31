/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Law

/-!
# The factor of the square

The weight of a stepped interface in the cylinder over the square `Q` differs from its weight in a
larger cylinder over `Q'` by the factor `rho`.  This is the factor `rho (S)` of section 6 of the
paper on surfaces, and `abs_logRho_sub_le` is the bound (6) on its logarithm (bound (10) of the
paper on the Ising model): the energies of the plaquettes cancel exactly, and only the clusters of
contours which leave the smaller cylinder remain.  Away from the cells `Z` of the step and the walls
the interface is a vertical shift of a fixed reference surface, so only clusters over a cell of `Z`
are left, and such a cluster has at least as many plaquettes as that cell is far from the outside of
the square.

`massOf_stair_logRho` writes the probability of a stepped interface in the box through the weight in
the larger cylinder and `rho`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Contours LinkedSets GroupGas Compare
open ColdIsing.Columns (ground)
open ColdIsing.Mixing
open ColdIsing.Frame (cylinder)
open ColdIsing.InterfaceWeight (nearSum)

/-! ## 1. Two sets of free sites -/

section Sites

variable {d : ℕ} {η : Site d → ZMod 2} {Λ Λ' : Finset (Site d)}

theorem contours_mono (h : Λ ⊆ Λ') : contours Λ ⊆ contours Λ' := by
  intro Γ hΓ
  obtain ⟨⟨V, hV, e⟩, hne, hl⟩ := mem_contours.1 hΓ
  exact mem_contours.2 ⟨⟨V, hV.trans h, e⟩, hne, hl⟩

/-- The plaquettes that do not touch the free sites add the same number to all energies. -/
theorem cost_larger (h : Λ ⊆ Λ') {W : Finset (Site d)} (hW : W ⊆ Λ) :
    cost η Λ' W =
      cost η Λ W + ((touching Λ' \ touching Λ).filter fun b ↦ bd η b ≠ 0).card := by
  have ht : touching Λ ⊆ touching Λ' := by
    intro b hb
    exact mem_touching.2 ((mem_touching.1 hb).imp (fun x ↦ h x) fun x ↦ h x)
  have e : ∀ b ∈ touching Λ' \ touching Λ, bd (spins η W) b = bd η b := by
    intro b hb
    have hb' : ¬(b.1 ∈ Λ ∨ b.1 + (Pi.single b.2 1 : Site d) ∈ Λ) := fun c ↦
      (Finset.mem_sdiff.1 hb).2 (mem_touching.2 c)
    rw [not_or] at hb'
    have z : ind (bdry W) b = 0 := by
      rw [ind_bdry]
      unfold bd
      rw [ind_of_notMem fun c ↦ hb'.1 (hW c), ind_of_notMem fun c ↦ hb'.2 (hW c), add_zero]
    rw [bd_spins, z, add_zero]
  have f : (touching Λ' \ touching Λ).filter (fun b ↦ bd (spins η W) b ≠ 0) =
      (touching Λ' \ touching Λ).filter fun b ↦ bd η b ≠ 0 :=
    Finset.filter_congr fun b hb ↦ by rw [e b hb]
  unfold cost
  rw [← f, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_sdiff ht, add_comm]

end Sites

/-! ## 2. The clusters which leave the smaller set -/

section Leave

variable {D : ℕ}

/-- A finite set of sites has a boundary plaquette above each of its sites. -/
theorem exists_bdry_above {V : Finset (Site (D + 1))} {x : Site (D + 1)} (hx : x ∈ V) :
    ∃ b ∈ bdry V, Fin.tail b.1 = Fin.tail x := by
  set F := V.filter fun y ↦ Fin.tail y = Fin.tail x with hF
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image F (fun y ↦ y 0)
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hy' := Finset.mem_filter.1 hy
  refine ⟨(y, 0), mem_bdry.2 ?_, hy'.2⟩
  have up : y + (Pi.single 0 1 : Site (D + 1)) ∉ V := by
    intro c
    have t : Fin.tail (y + (Pi.single 0 1 : Site (D + 1))) = Fin.tail x := by
      rw [← hy'.2]
      funext j
      simp [Fin.tail, Fin.succ_ne_zero]
    have := hmax _ (Finset.mem_filter.2 ⟨c, t⟩)
    simp at this
  unfold bd
  rw [ind_of_mem hy'.1, ind_of_notMem up, add_zero]
  exact one_ne

theorem self_mem_near (hD : 1 ≤ D) (b : Bond (D + 1)) : b ∈ near b := by
  have : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne b.2
  exact mem_near.2 ⟨b.1, b.2, j, hj.symm, Contours.mem_square.2 (Or.inl rfl), Contours.mem_square.2 (Or.inl rfl)⟩

/-- The pull of the cells `Z` on the cell `v`, each with a factor that decays with the distance
`far` of the cell from the outside. -/
noncomputable def pullOut (α γ : ℝ) (Z : Finset (Site D)) (far : Site D → ℝ) (v : Site D) : ℝ :=
  ∑ w ∈ Z, Real.exp (-(α * dist v w)) * Real.exp (-(γ * far w))

theorem pullOut_nonneg (α γ : ℝ) (Z : Finset (Site D)) (far : Site D → ℝ) (v : Site D) :
    0 ≤ pullOut α γ Z far v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

variable {Q Q' Z : Finset (Site D)} {H n : ℕ} {β α γ : ℝ} {far : Site D → ℝ}
  {τ τ₀ : Site (D + 1) → ZMod 2} {g : Site D → ℤ}

/-- A contour of the cylinder over `Q'` which is not a contour of the cylinder over `Q` has a
plaquette over a cell outside `Q`. -/
theorem exists_outside {Γ : Finset (Bond (D + 1))} (hΓ : Γ ∈ contours (cylinder Q' H H))
    (hΓ' : Γ ∉ contours (cylinder Q H H)) : ∃ c ∈ Γ, Fin.tail c.1 ∉ Q := by
  obtain ⟨⟨V, hV, e⟩, hne, hl⟩ := mem_contours.1 hΓ
  have : ¬ V ⊆ cylinder Q H H := fun c ↦ hΓ' (mem_contours.2 ⟨⟨V, c, e⟩, hne, hl⟩)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 this
  have out : Fin.tail x ∉ Q := by
    intro c
    apply hx'
    have h₁ := hV hx
    unfold cylinder at h₁ ⊢
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 h₁
    refine Finset.mem_image.2 ⟨y, Finset.mem_product.2 ⟨(Finset.mem_product.1 hy).1, ?_⟩, ey⟩
    have t : Fin.tail x = y.2 := by
      rw [← ey, Fin.tail_cons]
    rwa [t] at c
  obtain ⟨b, hb, t⟩ := exists_bdry_above hx
  exact ⟨b, e ▸ hb, t ▸ out⟩

open scoped Classical in
/-- **The clusters over `Z` which leave the smaller cylinder** have a small sum. -/
theorem cutAbs_leave_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hαγ : α + γ ≤ β / 4)
    (hfar : ∀ w ∈ Z, ∀ v ∉ Q, far w ≤ dist w v) :
    cutAbs β (contours (cylinder Q' H H)) n τ
        (fun K ↦ Over (↑Z : Set (Site D)) K ∧ ¬ K ⊆ contours (cylinder Q H H)) ≤
      16 * ((D + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - α - γ)) *
        ∑ b ∈ visible (cylinder Q' H H) τ, pullOut α γ Z far (Fin.tail b.1) := by
  have e : cutAbs β (contours (cylinder Q' H H)) n τ
        (fun K ↦ Over (↑Z : Set (Site D)) K ∧ ¬ K ⊆ contours (cylinder Q H H)) =
      cutAbs β (contours (cylinder Q' H H)) n τ
        (fun K ↦ (Over (↑Z : Set (Site D)) K ∧ ¬ K ⊆ contours (cylinder Q H H)) ∧
          K ⊆ contours (cylinder Q' H H)) := by
    unfold cutAbs
    refine Finset.sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
    rw [mem_cut, mem_cut, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.1⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  rw [e, mul_assoc (16 * ((D + 1 : ℕ) : ℝ)), Finset.mul_sum]
  refine cutAbs_le hD hβ (fun b ↦ mul_nonneg (Real.exp_pos _).le (pullOut_nonneg _ _ _ _ _))
    fun K hK hp a ha b hb ↦ ?_
  obtain ⟨⟨⟨c, hc, hcZ⟩, hleave⟩, hsub⟩ := hp
  obtain ⟨Γ, hΓ, hΓQ⟩ := Finset.not_subset.1 hleave
  obtain ⟨c', hc', hout⟩ := exists_outside (hsub hΓ) hΓQ
  have hc'K : c' ∈ K.biUnion id := Finset.mem_biUnion.2 ⟨Γ, hΓ, hc'⟩
  have hZ : Fin.tail c.1 ∈ Z := hcZ
  have h₁ : dist (Fin.tail b.1) (Fin.tail c.1) ≤ ((K.biUnion id).card : ℝ) :=
    dist_tail_le hK ha hc hb
  have h₂ : far (Fin.tail c.1) ≤ ((K.biUnion id).card : ℝ) :=
    (hfar _ hZ _ hout).trans (dist_tail_le hK hc hc'K (self_mem_near hD c))
  have h₃ : (1 : ℝ) ≤ ((K.biUnion id).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  have one : Real.exp (-(β / 4 - α - γ)) *
      (Real.exp (-(α * dist (Fin.tail b.1) (Fin.tail c.1))) *
        Real.exp (-(γ * far (Fin.tail c.1)))) ≤
      Real.exp (-(β / 4 - α - γ)) * pullOut α γ Z far (Fin.tail b.1) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.single_le_sum (f := fun w ↦ Real.exp (-(α * dist (Fin.tail b.1) w)) *
      Real.exp (-(γ * far w)))
      (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hZ
  refine le_trans ?_ one
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have m₁ := mul_le_mul_of_nonneg_left h₁ hα
  have m₂ := mul_le_mul_of_nonneg_left h₂ hγ
  have m₃ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ β / 4 - α - γ by linarith)
  have id : -β / 4 * ((K.biUnion id).card : ℝ) =
      -((β / 4 - α - γ) * ((K.biUnion id).card : ℝ)) - α * ((K.biUnion id).card : ℝ)
        - γ * ((K.biUnion id).card : ℝ) := by ring
  linarith

open scoped Classical in
/-- **The difference between the two cylinders**, up to what the reference surface gives. -/
theorem abs_nearSum_sub_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hαγ : α + γ ≤ β / 4)
    (hfar : ∀ w ∈ Z, ∀ v ∉ Q, far w ≤ dist w v) (hQ : Q ⊆ Q')
    (h : Shifted (↑Z : Set (Site D)) g τ₀ τ)
    (s₁ : Stays (↑Z : Set (Site D)) g (contours (cylinder Q H H)) n τ₀)
    (s₂ : Stays (↑Z : Set (Site D)) (-g) (contours (cylinder Q H H)) n τ)
    (s₁' : Stays (↑Z : Set (Site D)) g (contours (cylinder Q' H H)) n τ₀)
    (s₂' : Stays (↑Z : Set (Site D)) (-g) (contours (cylinder Q' H H)) n τ) :
    |(nearSum β (cylinder Q' H H) n (bd τ) - nearSum β (cylinder Q H H) n (bd τ)) -
        (nearSum β (cylinder Q' H H) n (bd τ₀) - nearSum β (cylinder Q H H) n (bd τ₀))| ≤
      16 * ((D + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - α - γ)) *
        (∑ b ∈ visible (cylinder Q' H H) τ, pullOut α γ Z far (Fin.tail b.1) +
          ∑ b ∈ visible (cylinder Q' H H) τ₀, pullOut α γ Z far (Fin.tail b.1)) := by
  have hΛ : cylinder Q H H ⊆ cylinder Q' H H := by
    unfold cylinder
    exact Finset.image_subset_image (Finset.product_subset_product_right hQ)
  have hC := contours_mono hΛ
  have linked : ∀ Λ : Finset (Site (D + 1)), ∀ Γ ∈ contours Λ, Linked near Γ :=
    fun Λ Γ hΓ ↦ (mem_contours.1 hΓ).2.2
  -- the clusters over `Z` that leave the smaller cylinder
  have split : ∀ σ : Site (D + 1) → ZMod 2,
      cutSum β (contours (cylinder Q' H H)) n σ (Over (↑Z : Set (Site D))) =
        cutSum β (contours (cylinder Q H H)) n σ (Over (↑Z : Set (Site D))) +
          cutSum β (contours (cylinder Q' H H)) n σ
            (fun K ↦ Over (↑Z : Set (Site D)) K ∧ ¬ K ⊆ contours (cylinder Q H H)) := by
    intro σ
    have inner : cutSum β (contours (cylinder Q H H)) n σ (Over (↑Z : Set (Site D))) =
        cutSum β (contours (cylinder Q' H H)) n σ
          (fun K ↦ Over (↑Z : Set (Site D)) K ∧ K ⊆ contours (cylinder Q H H)) := by
      unfold cutSum
      refine Finset.sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
      rw [mem_cut, mem_cut, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨h.1.trans hC, h.2.1, h.2.2.1, h.2.2.2, h.1⟩,
        fun h ↦ ⟨h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
    rw [inner]
    refine cutSum_split (fun K ↦ ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩)
      fun K h ↦ h.2.2 h.1.2
    by_cases c : K ⊆ contours (cylinder Q H H)
    · exact Or.inl ⟨h, c⟩
    · exact Or.inr ⟨h, c⟩
  have away : ∀ Λ : Finset (Site (D + 1)),
      Stays (↑Z : Set (Site D)) g (contours Λ) n τ₀ →
      Stays (↑Z : Set (Site D)) (-g) (contours Λ) n τ →
      cutSum β (contours Λ) n τ₀ (fun K ↦ ¬ Over (↑Z : Set (Site D)) K ∧ True) =
        cutSum β (contours Λ) n τ (fun K ↦ ¬ Over (↑Z : Set (Site D)) K ∧ True) :=
    fun Λ a b ↦ cutSum_away_eq (p := fun _ ↦ True) h (linked Λ) a b fun _ ↦ Iff.rfl
  have leave : ∀ σ : Site (D + 1) → ZMod 2,
      |cutSum β (contours (cylinder Q' H H)) n σ
          (fun K ↦ Over (↑Z : Set (Site D)) K ∧ ¬ K ⊆ contours (cylinder Q H H))| ≤
        16 * ((D + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - α - γ)) *
          ∑ b ∈ visible (cylinder Q' H H) σ, pullOut α γ Z far (Fin.tail b.1) :=
    fun σ ↦ abs_cutSum_le.trans (cutAbs_leave_le hD hβ hα hγ hαγ hfar)
  rw [nearSum_eq_cutSum, nearSum_eq_cutSum, nearSum_eq_cutSum, nearSum_eq_cutSum,
    cutSum_over (S := contours (cylinder Q' H H)) (τ := τ) (↑Z : Set (Site D)),
    cutSum_over (S := contours (cylinder Q H H)) (τ := τ) (↑Z : Set (Site D)),
    cutSum_over (S := contours (cylinder Q' H H)) (τ := τ₀) (↑Z : Set (Site D)),
    cutSum_over (S := contours (cylinder Q H H)) (τ := τ₀) (↑Z : Set (Site D)),
    split τ, split τ₀, away _ s₁ s₂, away _ s₁' s₂', mul_add]
  have a := abs_le.1 (leave τ)
  have b := abs_le.1 (leave τ₀)
  rw [abs_le]
  constructor
  · linarith [a.1, b.2]
  · linarith [a.2, b.1]

end Leave

/-! ## 3. The factor `rho` -/

section Rho

variable {k H : ℕ} {g : Walls.Cell k → ℤ} {Q Q' Z : Finset (Site k)}
  {U : Finset (Site (k + 1))} {β α γ : ℝ} {far : Site k → ℝ}
  {τ₀ : Site (k + 1) → ZMod 2} {h : Site k → ℤ}

/-- The logarithm of the factor of the square: the weight in the cylinder over `Q` divided by the
weight in the cylinder over `Q'`. -/
noncomputable def logRho (g : Walls.Cell k → ℤ) (β : ℝ) (Q Q' : Finset (Site k)) (H : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  stepEnergy g β (cylinder Q' H H) (H / 4) U - stepEnergy g β (cylinder Q H H) (H / 4) U

theorem stepWeight_eq_mul_exp :
    stepWeight g β Q H U = stepWeight g β Q' H U * Real.exp (logRho g β Q Q' H U) := by
  unfold stepWeight logRho
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- The energies of the plaquettes cancel: `log rho` consists of clusters only. -/
theorem logRho_eq (hQ : Q ⊆ Q') (hU : U ⊆ cylinder Q H H) :
    logRho g β Q Q' H U =
      nearSum β (cylinder Q' H H) (H / 4) (bd (spins (ground g) U)) -
        nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) U)) := by
  have hΛ : cylinder Q H H ⊆ cylinder Q' H H := by
    unfold cylinder
    exact Finset.image_subset_image (Finset.product_subset_product_right hQ)
  have a := cost_larger (η := ground g) hΛ hU
  have b := cost_larger (η := ground g) hΛ (Finset.empty_subset _)
  have c : (cost (ground g) (cylinder Q' H H) U : ℝ) - cost (ground g) (cylinder Q' H H) ∅ =
      (cost (ground g) (cylinder Q H H) U : ℝ) - cost (ground g) (cylinder Q H H) ∅ := by
    rw [a, b, Nat.cast_add, Nat.cast_add]
    ring
  unfold logRho stepEnergy
  rw [c]
  ring

/-- **The bound on `log rho`** (estimate (6) of the paper on surfaces): up to a number that does
not depend on the interface, it is at most the pull of the cells `Z` of the step and the walls,
each with a factor that decays with its distance from the outside of the square. -/
theorem abs_logRho_sub_le (hk : 1 ≤ k) (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hαγ : α + γ ≤ β / 4)
    (hfar : ∀ w ∈ Z, ∀ v ∉ Q, far w ≤ dist w v) (hQ : Q ⊆ Q') (hU : U ⊆ cylinder Q H H)
    (hsh : Shifted (↑Z : Set (Site k)) h τ₀ (spins (ground g) U))
    (s₁ : Stays (↑Z : Set (Site k)) h (contours (cylinder Q H H)) (H / 4) τ₀)
    (s₂ : Stays (↑Z : Set (Site k)) (-h) (contours (cylinder Q H H)) (H / 4)
      (spins (ground g) U))
    (s₁' : Stays (↑Z : Set (Site k)) h (contours (cylinder Q' H H)) (H / 4) τ₀)
    (s₂' : Stays (↑Z : Set (Site k)) (-h) (contours (cylinder Q' H H)) (H / 4)
      (spins (ground g) U)) :
    |logRho g β Q Q' H U - (nearSum β (cylinder Q' H H) (H / 4) (bd τ₀) -
        nearSum β (cylinder Q H H) (H / 4) (bd τ₀))| ≤
      16 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - α - γ)) *
        (∑ b ∈ visible (cylinder Q' H H) (spins (ground g) U), pullOut α γ Z far (Fin.tail b.1) +
          ∑ b ∈ visible (cylinder Q' H H) τ₀, pullOut α γ Z far (Fin.tail b.1)) := by
  rw [logRho_eq hQ hU]
  exact abs_nearSum_sub_le hk hβ hα hγ hαγ hfar hQ hsh s₁ s₂ s₁' s₂'

/-- **The probability of a stepped interface in the box**, through its weight in a larger cylinder
and the factor of the square. -/
theorem massOf_stair_logRho {L i H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ : 72 ≤ β)
    (Q' : Finset (Site 2)) (U : Finset (Site 3)) :
    ∃ t : ℝ, |t| ≤ 12 * (cylinder (base 1 L 0) H H).card *
        Real.exp (-(β - 72) * ((H / 4 : ℕ) + 1)) ∧
      Bubbles.massOf β (stairSpins L i) (cylinder (base 1 L 0) H H) U =
        InterfaceWeight.scale β (stairSpins L i) (cylinder (base 1 L 0) H H) *
          stepWeight (boxStair L i) β Q' H U *
          Real.exp (logRho (boxStair L i) β (base 1 L 0) Q' H U) * Real.exp t := by
  obtain ⟨t, ht, e⟩ := massOf_stair_stepWeight (L := L) (i := i) (H := H) hH hβ U
  refine ⟨t, ht, ?_⟩
  rw [e, stepWeight_eq_mul_exp (Q' := Q'), mul_assoc (InterfaceWeight.scale _ _ _)]

end Rho

end ColdIsing.Stepped

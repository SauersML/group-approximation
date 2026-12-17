import Mathlib
import GroupApproximation.Ising.GroupSetting
import GroupApproximation.Ising.PathMass
import GroupApproximation.Ising.RearrangePaths

/-!
# The loss of probability while the columns over a group of walls are made regular

`RearrangePaths.exists_labelled` shows that the paths that make the columns over a group of walls
regular are a family of paths with labels, if not too much probability is lost on the way.  Here
this last condition is proved, with the comparison in `Ising/PathMass`.

* `shifted_path`: only the columns over irregular cells of the group change.  So away from the cells
  near the group the surface is the one at the beginning, and the shift is zero.
* `exists_path_mass_le`: the loss of probability up to a point of the path, and the loss of the
  surface at this point.
* `exists_mass_le`: the condition on the loss of probability.
* `exists_rearranged_loss_le`: the loss of the surface at the end of the path.  There the paths
  begin that lower the group.
-/

set_option autoImplicit false

namespace ColdIsing.RearrangeMass

open Walls Walls.Compose
open Frame (ground groupsOf groupExcess flatInterfaces capped cylinder InSlab IsRegion)
open RearrangePaths (path steps flips floorOf rearranged)
open GroupSetting (nearCells mem_nearCells)
open SweepPaths (nearby mem_nearby)
open Columns (site exists_site)
open Compare (Shifted loss visible)
open Contours (Site spins ind)
open Bubbles (massOf massOf_pos)

variable {k : ℕ} {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

/-- **Away from the cells near the group nothing changes.** -/
theorem shifted_path (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U)
    {Y : Finset (Site k)} (hY : nearby (nearCells G) 1 ⊆ Y) {j : ℕ} (hj : j ≤ steps ⟨U, G⟩) :
    Shifted (↑Y) (fun _ ↦ 0) (spins (ground k) U) (spins (ground k) (path ⟨U, G⟩ j)) := by
  have P : Facts k := facts_of_two_le hk
  have hs := RearrangePaths.separate_of_mem hk hU hG
  refine ⟨fun _ _ _ _ ↦ rfl, fun u hu x hx ↦ ?_⟩
  have e₀ : x + (Pi.single 0 (0 : ℤ) : Site (k + 1)) = x := by
    rw [Pi.single_zero, add_zero]
  change spins (ground k) (path ⟨U, G⟩ j) (x + (Pi.single 0 (0 : ℤ) : Site (k + 1))) = _
  rw [e₀]
  have hreg : Regular (Groups.conf G (Fin.tail x)) := by
    by_contra h
    have h₁ : (Fin.tail x : Cell k) ∈ nearCells G :=
      (mem_nearCells hs).2 ((RearrangePaths.mem_near_conf P hs).1
        (near_of_irregular P (b := Groups.conf G) (x := Fin.tail x) h))
    exact hu (Finset.mem_coe.2 (hY (mem_nearby.2 ⟨Fin.tail x, h₁, fun i ↦ by
      rw [abs_sub_comm]
      exact hx i⟩)))
  have h := RearrangePaths.mem_path_iff hk hU hG hj hreg (x 0)
  have e : site (Fin.tail x) (x 0) = x := Fin.cons_self_tail x
  rw [e] at h
  change ground k x + ind (path ⟨U, G⟩ j) x = ground k x + ind U x
  by_cases hx' : x ∈ U
  · rw [Contours.ind_of_mem hx', Contours.ind_of_mem (h.2 hx')]
  · rw [Contours.ind_of_notMem hx', Contours.ind_of_notMem fun h' ↦ hx' (h.1 h')]

theorem abs_le_of_slab {z : ℤ} {s : ℕ} (h : -(s : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) + 1 ≤ s) :
    |z| ≤ (s : ℤ) := by
  have h₁ : -(s : ℤ) ≤ z := by exact_mod_cast h.1
  have h₂ : z + 1 ≤ (s : ℤ) := by exact_mod_cast h.2
  rw [abs_le]
  constructor <;> omega

/-- On the way the surface stays as close to its level as the interface. -/
theorem height_path (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {s : ℕ}
    (hs : InSlab (s : ℝ) U) {j : ℕ} (hj : j ≤ steps ⟨U, G⟩) {x : Site (k + 1)}
    (hx : x ∈ path ⟨U, G⟩ j) : |x 0| ≤ (s : ℤ) := by
  have h : x ∈ U ∧ x ∉ Rearrange.beginning (flips (floorOf U G) G) j ∨
      x ∈ Rearrange.beginning (flips (floorOf U G) G) j ∧ x ∉ U := Finset.mem_symmDiff.1 hx
  rcases h with h | h
  · exact abs_le_of_slab (hs x h.1)
  · have h₁ : x ∈ flips (floorOf U G) G := Rearrange.beginning_subset hj h.1
    obtain ⟨y, z, e⟩ := exists_site x
    rw [e] at h₁ ⊢
    change |z| ≤ (s : ℤ)
    exact abs_le_of_slab (RearrangePaths.slab_of_mem_flips hk hU hG hs h₁)

/-- **The loss of probability up to a point of the path.**  The set `Y` contains the cells near the
group and those next to them. -/
theorem exists_path_mass_le (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R : ℝ} {Q Y : Finset (Site k)} {H M s n : ℕ} {D U : Finset (Site (k + 1))}
      {G : Finset (Cell k → Col)}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β → IsRegion Q H R D → R ≤ H →
      (s : ℝ) + n + 5 ≤ R → U ∈ flatInterfaces (cylinder Q H H) → InSlab (s : ℝ) U →
      G ∈ groupsOf U → groupExcess G ≤ M → nearby (nearCells G) 1 ⊆ Y →
      ∀ j ≤ steps ⟨U, G⟩,
        massOf β (ground k) D U ≤
            Real.exp (c * β * (6 * (M : ℝ) + loss β Y n (visible D (spins (ground k) U)))) *
              massOf β (ground k) D (path ⟨U, G⟩ j) ∧
          loss β Y n (visible D (spins (ground k) (path ⟨U, G⟩ j))) ≤
            c * (6 * (M : ℝ) + loss β Y n (visible D (spins (ground k) U))) := by
  obtain ⟨c, hc, hmain⟩ := PathMass.exists_massOf_and_loss_le (k := k) (by omega)
  refine ⟨c, hc, ?_⟩
  intro β R Q Y H M s n D U G hβ hD hRH hR hU hs hG hM hY j hj
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsR : (s : ℝ) ≤ R := by linarith
  have hUD : U ⊆ D :=
    RearrangePaths.subset_region ((Frame.mem_flatInterfaces hk).1 hU).1 hs hD hsR
  have hWD : path ⟨U, G⟩ j ⊆ D := Bubbles.symmDiff_subset hUD
    ((Rearrange.beginning_subset hj).trans (RearrangePaths.flips_subset hk hU hG hs hD hsR))
  have hcost : Contours.cost (ground k) D (path ⟨U, G⟩ j) ≤
      Contours.cost (ground k) D U + 6 * M := by
    have h := RearrangePaths.cost_path_le hk hU hG D hj
    omega
  have h := hmain (B := Q) (Q := Y) (T := 0) (n := n) (m := 6 * M) (g := fun _ ↦ 0) hβ hD hRH hUD
    hWD (shifted_path hk hU hG hY hj) (fun _ ↦ by simp) (fun x hx ↦ abs_le_of_slab (hs x hx))
    (fun x hx ↦ height_path hk hU hG hs hj hx) (by rw [Nat.cast_zero]; linarith) hcost
  have e : ((6 * M : ℕ) : ℝ) = 6 * (M : ℝ) := by push_cast; ring
  rw [e] at h
  exact h

/-- **The loss of probability on the way**, in the form in which `RearrangePaths.exists_labelled`
wants it.  The number `E` bounds the loss of the interfaces, seen from the cells near a group. -/
theorem exists_mass_le (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R E : ℝ} {Q : Finset (Site k)} {H M K s n : ℕ} {D : Finset (Site (k + 1))}
      {T : Finset (Finset (Site (k + 1)))}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β →
      T ⊆ capped M (cylinder Q H H) → (∀ U ∈ T, InSlab (s : ℝ) U) → IsRegion Q H R D → R ≤ H →
      (s : ℝ) + n + 5 ≤ R →
      (∀ i ∈ T.sigma groupsOf, loss β (nearby (nearCells i.2) 1) n
        (visible D (spins (ground k) i.1)) ≤ E) →
      Real.exp (c * β * (6 * (M : ℝ) + E)) ≤ K →
      ∀ i ∈ T.sigma groupsOf, ∀ j ≤ steps i,
        massOf β (ground k) D i.1 ≤ K * massOf β (ground k) D (path i j) := by
  obtain ⟨c, hc, hmain⟩ := exists_path_mass_le hk
  refine ⟨c, hc, ?_⟩
  intro β R E Q H M K s n D T hβ hT hs hD hRH hR hE hK i hi j hj
  obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
  have h := RearrangePaths.mem_capped.1 (hT hU)
  have h₁ := (hmain (Y := nearby (nearCells i.2) 1) hβ hD hRH hR h.1 (hs _ hU) hG (h.2 _ hG)
    (Finset.Subset.refl _) j hj).1
  have hβ₀ : 0 ≤ β := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  refine h₁.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans hK) (massOf_pos _).le)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE i hi)) (mul_nonneg hc.le hβ₀)

/-- **The loss of the surface at the end of the path**, seen from the cells near the group and from
the cells of a set `J`, and from those next to them. -/
theorem exists_rearranged_loss_le (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R : ℝ} {Q J : Finset (Site k)} {H M s n : ℕ} {D U : Finset (Site (k + 1))}
      {G : Finset (Cell k → Col)}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β → IsRegion Q H R D → R ≤ H →
      (s : ℝ) + n + 5 ≤ R → U ∈ flatInterfaces (cylinder Q H H) → InSlab (s : ℝ) U →
      G ∈ groupsOf U → groupExcess G ≤ M →
      loss β (nearby (nearCells G ∪ J) 1) n (visible D (spins (ground k) (rearranged U G))) ≤
        c * (6 * (M : ℝ) +
          loss β (nearby (nearCells G ∪ J) 1) n (visible D (spins (ground k) U))) := by
  obtain ⟨c, hc, hmain⟩ := exists_path_mass_le hk
  refine ⟨c, hc, ?_⟩
  intro β R Q J H M s n D U G hβ hD hRH hR hU hs hG hM
  have hY : nearby (nearCells G) 1 ⊆ nearby (nearCells G ∪ J) 1 := by
    intro u hu
    obtain ⟨w, hw, h⟩ := mem_nearby.1 hu
    exact mem_nearby.2 ⟨w, Finset.mem_union_left _ hw, h⟩
  have h := (hmain hβ hD hRH hR hU hs hG hM hY (steps ⟨U, G⟩) le_rfl).2
  rwa [RearrangePaths.path_last hk hU hG] at h

end ColdIsing.RearrangeMass

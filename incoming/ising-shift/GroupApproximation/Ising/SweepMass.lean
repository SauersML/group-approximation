import Mathlib
import GroupApproximation.Ising.PathMass
import GroupApproximation.Ising.SweepPaths

/-!
# The loss of probability while a group of walls is lowered

`SweepPaths.Setting.exists_labelled` shows that the paths that lower the groups of walls are a
family of paths with labels, if not too much probability is lost on the way.  Here this last
condition is proved, with the comparison in `Ising/PathMass`.

* `fall`: by how much the column over a cell has moved since the beginning of the path.
* `shifted_conf`: **on the way the surface is the one at the beginning, shifted vertically**, away
  from the cells near `C` and near the slice that is being lowered.  Away from `C` the height of the
  group is the same at neighbouring cells.  Away from the slice two neighbouring cells of the swept
  set are both before the slice or both behind it, so both columns have come down or none.
* `exists_mass_le`: the condition on the loss of probability.  The hypothesis `hE` in it bounds the
  loss of the surface at the beginning of the path.
-/

set_option autoImplicit false

namespace ColdIsing.SweepMass

open Contours Stack Slide SweepPaths
open Bubbles (massOf massOf_pos)
open Compare (Shifted loss visible)
open Pieces (twice)

universe u v

variable {m : ℕ} {g : Site (m + 1) → ℤ} {S : Finset (Site (m + 1))} {l : Label m}

/-! ## 1. The shift -/

/-- By how much the column over the cell `v` has moved since the beginning of the path, if one looks
at the step with the label `l`. -/
noncomputable def fall (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) (l : Label m)
    (v : Site (m + 1)) : ℤ :=
  heights (base g l.back l.level) (swept g S l.back l.level) l.cell v - g v

theorem abs_fall_le (hS : ∀ v, g v ≠ 0 → v ∈ S) {H : ℕ} (hH : ∀ v, |g v| ≤ H)
    (hl : l.cell ∈ swept g S l.back l.level) (v : Site (m + 1)) :
    |fall g S l v| ≤ 2 * (H : ℤ) + 1 := by
  have h₁ := base_bounds hH l.back l.level v
  have h₂ := abs_le.1 (hH v)
  have h₃ := (sweep_conf hS l hl).height v
  unfold fall
  rw [abs_le]
  rcases h₃ with h₃ | ⟨_, h₃⟩
  · constructor <;> omega
  · constructor <;> omega

/-- Two neighbouring cells with the same height `g`, both outside the slice that is being lowered,
have the same height at any time. -/
theorem heights_eq (hS : ∀ v, g v ≠ 0 → v ∈ S) (hl : l.cell ∈ swept g S l.back l.level)
    {u v : Site (m + 1)} (hg : g v = g u) (hd : |v 0 - u 0| ≤ 1) (hu : u ∉ slice g S l)
    (hv : v ∉ slice g S l) :
    heights (base g l.back l.level) (swept g S l.back l.level) l.cell v =
      heights (base g l.back l.level) (swept g S l.back l.level) l.cell u := by
  obtain ⟨hγ, hR⟩ := (sweep_conf hS l hl).same v u hg
  have hR' : v ∈ swept g S l.back l.level ↔ u ∈ swept g S l.back l.level :=
    Finset.mem_coe.symm.trans (hR.trans Finset.mem_coe)
  have hd' := abs_le.1 hd
  have hne : ∀ w ∈ swept g S l.back l.level, w ∉ slice g S l → w 0 ≠ l.cell 0 :=
    fun w hw hws e ↦ hws (Finset.mem_filter.2 ⟨hw, e⟩)
  -- outside the slice the first coordinate decides which cells come first
  have key : ∀ w ∈ swept g S l.back l.level, w ∉ slice g S l →
      (toLex w < toLex l.cell ↔ w 0 < l.cell 0) := by
    intro w hw hws
    have h₀ := hne w hw hws
    constructor
    · intro h
      have h₁ := first_le h
      omega
    · intro h
      rcases lt_trichotomy (toLex w) (toLex l.cell) with h' | h' | h'
      · exact h'
      · exact absurd (congrFun (toLex_inj.1 h') 0) h₀
      · have h₁ := first_le h'
        omega
  by_cases hv' : v ∈ swept g S l.back l.level ∧ toLex v < toLex l.cell
  · have hu₁ := hR'.1 hv'.1
    have h₁ := (key v hv'.1 hv).1 hv'.2
    have h₂ := hne u hu₁ hu
    have hu' : u ∈ swept g S l.back l.level ∧ toLex u < toLex l.cell :=
      ⟨hu₁, (key u hu₁ hu).2 (by omega)⟩
    rw [heights_of hv', heights_of hu', hγ]
  · have hu' : ¬ (u ∈ swept g S l.back l.level ∧ toLex u < toLex l.cell) := by
      rintro ⟨hu₁, hlt⟩
      have hv₁ := hR'.2 hu₁
      have h₁ := (key u hu₁ hu).1 hlt
      have h₂ := hne v hv₁ hv
      exact hv' ⟨hv₁, (key v hv₁ hv).2 (by omega)⟩
    rw [heights_of_not hv', heights_of_not hu', hγ]

/-- **On the way the surface is the one at the beginning, shifted vertically**, away from the cells
near `C` and near the slice that is being lowered. -/
theorem shifted_conf (hS : ∀ v, g v ≠ 0 → v ∈ S) (hl : l.cell ∈ swept g S l.back l.level)
    {C : Finset (Site (m + 1))} {X : Set (Site (m + 1))}
    (hparts : ∀ u, (∀ v, Around u v → v ∈ (C : Set (Site (m + 1)))) ∨
      (∀ v, Around u v → v ∉ X) ∧ ∀ v w, Around u v → Around u w → g v = g w)
    (a : Site (m + 1) → ℤ → ZMod 2) (b : Bool) :
    Shifted (↑(nearby (C ∪ slice g S l) 1)) (fall g S l) (stack (raised a g))
      (stack (conf g S a l b)) := by
  have hout : ∀ u ∉ (↑(nearby (C ∪ slice g S l) 1) : Set (Site (m + 1))), ∀ v : Site (m + 1),
      (∀ j, |v j - u j| ≤ 1) → v ∉ C ∧ v ∉ slice g S l := by
    intro u hu v hv
    have h : v ∉ C ∪ slice g S l := fun h ↦
      hu (Finset.mem_coe.2 (mem_nearby.2 ⟨v, h, fun j ↦ by
        rw [abs_sub_comm]
        exact hv j⟩))
    exact ⟨fun h' ↦ h (Finset.mem_union_left _ h'), fun h' ↦ h (Finset.mem_union_right _ h')⟩
  have hself : ∀ (u : Site (m + 1)) (j : Fin (m + 1)), |u j - u j| ≤ 1 := by
    intro u j
    rw [sub_self, abs_zero]
    exact zero_le_one
  -- away from `C` neighbouring cells have the same height
  have hg : ∀ u ∉ (↑(nearby (C ∪ slice g S l) 1) : Set (Site (m + 1))), ∀ v : Site (m + 1),
      (∀ j, |v j - u j| ≤ 1) → g v = g u := by
    intro u hu v hv
    obtain ⟨w, hw⟩ : ∃ w : Site (m + 1), ∀ j, w j = min (u j) (v j) :=
      ⟨fun j ↦ min (u j) (v j), fun _ ↦ rfl⟩
    have h₁ : Around w u := fun j ↦ by
      have h := hw j
      have h' := abs_le.1 (hv j)
      constructor <;> omega
    have h₂ : Around w v := fun j ↦ by
      have h := hw j
      have h' := abs_le.1 (hv j)
      constructor <;> omega
    rcases hparts w with h | h
    · exact absurd (Finset.mem_coe.1 (h u h₁)) (hout u hu u (hself u)).1
    · exact h.2 v u h₂ h₁
  have hfall : ∀ u ∉ (↑(nearby (C ∪ slice g S l) 1) : Set (Site (m + 1))), ∀ v : Site (m + 1),
      (∀ j, |v j - u j| ≤ 1) → fall g S l v = fall g S l u := by
    intro u hu v hv
    unfold fall
    rw [heights_eq hS hl (hg u hu v hv) (hv 0) (hout u hu u (hself u)).2 (hout u hu v hv).2,
      hg u hu v hv]
  refine ⟨hfall, fun u hu x hx ↦ ?_⟩
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  have h₁ : fall g S l (Fin.tail x) = fall g S l u := hfall u hu (Fin.tail x) hx
  have hne : (Fin.tail x : Site (m + 1)) ≠ l.cell := fun e ↦
    (hout u hu (Fin.tail x) hx).2 (Finset.mem_filter.2 ⟨by rw [e]; exact hl, congrFun e 0⟩)
  have h₂ : heights (base g l.back l.level) (swept g S l.back l.level) l.cell (Fin.tail x) =
      fall g S l (Fin.tail x) + g (Fin.tail x) := by
    unfold fall
    ring
  have e : (x + (Pi.single 0 (fall g S l u) : Site (m + 1 + 1))) 0 = x 0 + fall g S l u :=
    add_single_same x 0 _
  change conf g S a l b (Fin.tail (x + (Pi.single 0 (fall g S l u) : Site (m + 1 + 1))))
    ((x + (Pi.single 0 (fall g S l u) : Site (m + 1 + 1))) 0) =
      a (Fin.tail x) (x 0 - g (Fin.tail x))
  rw [e, Compare.tail_vert, hz a, state_other _ _ z₀ hne]
  change a (Fin.tail x) (x 0 + fall g S l u -
    heights (base g l.back l.level) (swept g S l.back l.level) l.cell (Fin.tail x)) = _
  rw [h₂, h₁]
  exact congrArg (a (Fin.tail x)) (by ring)

/-- The cells around a set, in the form in which `PathLoss.loss_le_of_isTypical` wants them. -/
theorem exists_dist_le {J : Finset (Site m)} {u : Site m} (hu : u ∈ nearby J 1) :
    ∃ w ∈ J, dist u w ≤ 1 := by
  obtain ⟨w, hw, h⟩ := mem_nearby.1 hu
  refine ⟨w, hw, (dist_pi_le_iff zero_le_one).2 fun j ↦ ?_⟩
  rw [Int.dist_eq]
  exact_mod_cast h j

/-! ## 2. Heights of plaquettes -/

/-- A surface that is regular outside a window has no plaquettes far from the window. -/
theorem height_of_window {B : ℕ} {t : Site (m + 1) → ℤ → ZMod 2} (ht : Window B t)
    {p : Bond (m + 1 + 1)} (hp : bd (stack t) p ≠ 0) : |p.1 0 - 0| ≤ (B : ℤ) + 1 := by
  rw [sub_zero]
  by_contra hcon
  refine hp ?_
  have h₁ := step_le p.2 (0 : Fin (m + 1 + 1))
  obtain ⟨y, hy⟩ : ∃ y : Site (m + 1 + 1), y = p.1 + (Pi.single p.2 1 : Site (m + 1 + 1)) :=
    ⟨_, rfl⟩
  have h₂ : y 0 = p.1 0 + (Pi.single p.2 1 : Site (m + 1 + 1)) 0 := by
    rw [hy]
    rfl
  change stack t p.1 + stack t (p.1 + (Pi.single p.2 1 : Site (m + 1 + 1))) = 0
  rw [← hy]
  change t (Fin.tail p.1) (p.1 0) + t (Fin.tail y) (y 0) = 0
  have h₃ : p.1 0 < -((B : ℤ) + 1) ∨ (B : ℤ) + 1 < p.1 0 := by
    rw [abs_le] at hcon
    omega
  rcases h₃ with h₃ | h₃
  · rw [(ht (Fin.tail p.1) (p.1 0)).1 (by omega), (ht (Fin.tail y) (y 0)).1 (by omega)]
    exact twice 1
  · rw [(ht (Fin.tail p.1) (p.1 0)).2 (by omega), (ht (Fin.tail y) (y 0)).2 (by omega)]
    exact twice 0

/-! ## 3. The loss of probability -/

/-- **The loss of probability on the way.**  The set `P` consists of the cells below `Λ`, and over
these cells `Λ` contains all sites up to the height `B + 3 * H + n + 4`, above and below.  The
number `E` bounds the loss of the surfaces at the beginning, seen from the cells near `C` and near a
slice.  Then the last condition of `Setting.exists_labelled` holds with each number `K` that is at
least `exp (c * β * (2 * (m + 1) * N + E))`. -/
theorem exists_mass_le (m : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type u} {Key : Type v} {η : Site (m + 1 + 1) → ZMod 2}
      {Λ : Finset (Site (m + 1 + 1))} {s : Finset ι} {κ : ι → Key} {g : Key → Site (m + 1) → ℤ}
      {S C : Key → Finset (Site (m + 1))} {X : Key → Set (Site (m + 1))} {T : Key → ℤ}
      {a I : ι → Site (m + 1) → ℤ → ZMod 2} {H B R M N : ℕ},
      Setting η Λ s κ g S C X T a I H B R M N →
      ∀ {β E : ℝ} {P : Set (Site (m + 1))} {n K : ℕ}, 64 * ((m + 1 + 1 : ℕ) : ℝ) ≤ β →
      Escapes η Λ → (∀ x ∈ Λ, Fin.tail x ∈ P) →
      (∀ x : Site (m + 1 + 1), Fin.tail x ∈ P → |x 0| ≤ (B : ℤ) + 3 * H + n + 4 → x ∈ Λ) →
      (∀ i ∈ s, ∀ l : Label m, Good (g (κ i)) (S (κ i)) H B l → ∀ W₀ ⊆ Λ,
        spins η W₀ = stack (raised (a i) (g (κ i))) →
          loss β (nearby (C (κ i) ∪ slice (g (κ i)) (S (κ i)) l) 1) n
            (visible Λ (spins η W₀)) ≤ E) →
      Real.exp (c * β * (2 * ((m : ℝ) + 1) * N + E)) ≤ K →
      ∀ i ∈ s, ∀ l : Label m, Good (g (κ i)) (S (κ i)) H B l → ∀ b : Bool,
        ∀ W₀ ⊆ Λ, ∀ W ⊆ Λ, spins η W₀ = stack (raised (a i) (g (κ i))) →
          spins η W = stack (conf (g (κ i)) (S (κ i)) (a i) l b) →
            massOf β η Λ W₀ ≤ K * massOf β η Λ W := by
  obtain ⟨c, hc, hmain⟩ := PathMass.exists_massOf_le_of_shifted (D := m + 1) (by omega)
  refine ⟨c, hc, ?_⟩
  intro ι Key η Λ s κ g S C X T a I H B R M N h β E P n K hβ hesc hΛP hPΛ hE hK i hi l hl b W₀ hW₀
    W hW h₀ h₁
  have hsh := shifted_conf (h.support i hi) hl.cell (h.parts i hi) (a i) b
  rw [← h₀, ← h₁] at hsh
  have hw₀ : Window (B + H) (raised (a i) (g (κ i))) := by
    intro v y
    have h₂ := abs_le.1 (h.height i hi v)
    have h₃ := h.window i hi v (y - g (κ i) v)
    exact ⟨fun hy ↦ h₃.1 (by omega), fun hy ↦ h₃.2 (by omega)⟩
  have hw₁ := (conf_outside (h.support i hi) (h.height i hi) (h.window i hi) hl.cell b).2
  have hs₀ : ∀ p ∈ visible Λ (spins η W₀), |p.1 0 - 0| ≤ (B : ℤ) + H + 2 := by
    intro p hp
    have h₂ : bd (spins η W₀) p ≠ 0 := (Finset.mem_filter.1 hp).2
    rw [h₀] at h₂
    refine (height_of_window hw₀ h₂).trans ?_
    omega
  have hs₁ : ∀ p ∈ visible Λ (spins η W), |p.1 0 - 0| ≤ (B : ℤ) + H + 2 := by
    intro p hp
    have h₂ : bd (spins η W) p ≠ 0 := (Finset.mem_filter.1 hp).2
    rw [h₁] at h₂
    refine (height_of_window hw₁ h₂).trans ?_
    omega
  have h₂ := (hmain (B := P) (ℓ := 0) (r := (B : ℤ) + 3 * H + n + 4) (s := (B : ℤ) + H + 2)
    (T := 2 * (H : ℤ) + 1) (n := n) (m := 2 * (m + 1) * N) hβ hesc hW₀ hW hsh hΛP
    (fun x hx hxr ↦ hPΛ x hx (by rwa [sub_zero] at hxr))
    (abs_fall_le (h.support i hi) (h.height i hi) hl.cell) hs₀ hs₁ (by omega) (by omega)
    (h.cost_le hi hl b hW₀ hW h₀ h₁)).1
  have hβ₀ : 0 ≤ β := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1 + 1)]
  have e : ((2 * (m + 1) * N : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) * N := by push_cast; ring
  refine h₂.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans hK) (massOf_pos W).le)
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE i hi l hl W₀ hW₀ h₀))
    (mul_nonneg hc.le hβ₀)

end ColdIsing.SweepMass

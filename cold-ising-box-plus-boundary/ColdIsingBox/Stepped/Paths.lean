/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Lift
public import ColdIsingBox.Stepped.Slab
public import ColdIsingBox.Ising.Removal

/-!
# The paths that remove a standard group from a stepped interface

Let `U` be a stepped interface with the base `b₀`, `G` one of its standard groups, and `F = flatOf
g U` the flat interface made by all finite walls of `U`.  A state `W` on the flat way from `F` to
`remove F G` is carried to the state `liftState g U W`: the sites in which `W` differs from `F` are
moved up by the height of the base.

* `clear`: the base has no bad pieces within distance two of the cells of a standard group.
* `spins_liftState`: where the base is flat, the column of `liftState g U W` is the column of `W`,
  moved up by the height of the base.
* `shifted_lift`, `cost_lift`: vertical shifts and the numbers of the plaquettes are carried over.
* `stepLabelled`: **the carried paths satisfy the conditions of `Bubbles.Labelled`.**
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd bdry spins ind cost touching NoBubble Isolated Escapes)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder mem_cylinder InSlab groupsOf groupExcess)
open ColdIsing.GroupSetting (nearCells covered)
open ColdIsing.Removal (Known Trace)
open Compare (Shifted)
open Stack (stack up Moved Around)
open Bubbles (Labelled Carries massOf)

variable {k : ℕ} {g : Cell k → ℤ} {b₀ : Cell k → Col} {F S : Finset (Cell k → Col)}
  {G : Finset (Cell k → Col)} {U V W : Finset (Site (k + 1))}

/-! ## 1. The base is flat near a standard group -/

theorem dist_cell_le {u v : Cell k} {d : ℝ} (hd : 0 ≤ d) (h : ∀ j, |((u j - v j : ℤ) : ℝ)| ≤ d) :
    dist u v ≤ d := by
  refine (dist_pi_le_iff hd).2 fun j ↦ ?_
  rw [Int.dist_eq, ← Int.cast_sub]
  exact h j

/-- Far from a standard group: a cell with plaquettes of the base is more than two away from each
cell of the group, and the number of its plaquettes is at most a power of the distance. -/
theorem base_far (hk : 2 ≤ k) {A : Finset (Cell k → Col)} (hb₀ : b₀ ∈ A)
    (hG : Groups.Separate G) (hfar : Groups.FarApart Groups.plaqs (Groups.root k) A G)
    {v w : Cell k} (hv : Groups.plaqs b₀ v ≠ 0) (hw : w ∈ nearCells G) :
    2 < dist w v ∧ (Groups.plaqs b₀ v : ℝ) ≤ dist w v ^ k := by
  obtain ⟨b, hb, hw'⟩ := Finset.mem_biUnion.1 hw
  have hbc := (hG.1 b hb).config
  have hwn : Groups.plaqs b w ≠ 0 :=
    (Groups.plaqs_ne_zero hbc).2 ((Groups.mem_support hbc).1 hw')
  have h := hfar b₀ hb₀ b hb v w hv hwn
  rw [dist_comm v w] at h
  have h₁ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb₀ hv)
  have h₂ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb hwn)
  refine ⟨by linarith, ?_⟩
  have h₃ : (Groups.plaqs b₀ v : ℝ) ≤ (Groups.load Groups.plaqs A v : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun b ↦ Groups.plaqs b v)
      (fun _ _ ↦ Nat.zero_le _) hb₀
  refine h₃.trans ?_
  have h₄ : Groups.root k (Groups.load Groups.plaqs A v) ≤ dist w v := by linarith
  have h₅ := pow_le_pow_left₀ (zero_le_one.trans h₁) h₄ k
  unfold Groups.root at h₅
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at h₅

/-- From a covered cell to a cell that is not covered one passes a cell near the group. -/
theorem exists_nearCell (hk : 2 ≤ k) (hG : Groups.Separate G) {u v : Cell k}
    (hu : u ∈ covered G) (hv : v ∉ covered G) : ∃ w ∈ nearCells G, dist w v ≤ dist u v := by
  have P := facts_of_two_le hk
  have key : ∀ n : ℕ, ∀ u : Cell k, (∑ i, (u i - v i).natAbs) = n → u ∈ covered G →
      ∃ w ∈ nearCells G, dist w v ≤ dist u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hn hu
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
        by_contra h
        have e : u = v := funext fun i ↦ by
          by_contra h'
          exact h ⟨i, h'⟩
        exact hv (e ▸ hu)
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = if u i < v i then 1 else -1 := ⟨_, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u' : Cell k, u' = Function.update u i (u i + t) := ⟨_, rfl⟩
      have h₀ : ∀ j, (u' j - v j).natAbs ≤ (u j - v j).natAbs := by
        intro j
        rcases eq_or_ne j i with e | e
        · rw [hu', e, Function.update_self, ht]
          split_ifs <;> omega
        · rw [hu', Function.update_of_ne e]
      have h₁ : (u' i - v i).natAbs < (u i - v i).natAbs := by
        rw [hu', Function.update_self, ht]
        split_ifs <;> omega
      have hd : dist u' v ≤ dist u v := by
        refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ le_trans ?_ (dist_le_pi_dist u v j)
        rw [Int.dist_eq, Int.dist_eq]
        have h := h₀ j
        have h' : |u' j - v j| ≤ |u j - v j| := by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
          exact_mod_cast h
        exact_mod_cast h'
      by_cases hc : u' ∈ covered G
      · have hlt : (∑ j, (u' j - v j).natAbs) < n := by
          rw [← hn]
          exact Finset.sum_lt_sum (fun j _ ↦ h₀ j) ⟨i, Finset.mem_univ i, h₁⟩
        obtain ⟨w, hw, h⟩ := ih _ hlt u' rfl hc
        exact ⟨w, hw, h.trans hd⟩
      refine ⟨u, ?_, le_rfl⟩
      have hne : Groups.conf G u ≠ Groups.conf G u' := by
        intro e
        refine (GroupSetting.mem_covered hk hG).1 hu ?_
        rw [e]
        by_contra h
        exact hc ((GroupSetting.mem_covered hk hG).2 h)
      refine (GroupSetting.mem_nearCells hG).2 ((RearrangePaths.mem_near_conf P hG).1 ?_)
      by_cases h : u i < v i
      · have e : u' = u + Walls.dir i := by
          funext j
          rcases eq_or_ne j i with ej | ej
          · rw [hu', ej, Function.update_self, ht, if_pos h]
            simp [Walls.dir]
          · rw [hu', Function.update_of_ne ej]
            simp [Walls.dir, ej]
        have hf : Piece.face u i ∈ bad (Groups.conf G) := by
          change Groups.conf G u ≠ Groups.conf G (u + Walls.dir i)
          rwa [← e]
        exact (P.near_face hf).1
      · have e : u = u' + Walls.dir i := by
          funext j
          rcases eq_or_ne j i with ej | ej
          · rw [ej, Pi.add_apply, hu', Function.update_self, ht, if_neg h]
            simp [Walls.dir]
          · rw [Pi.add_apply, hu', Function.update_of_ne ej]
            simp [Walls.dir, ej]
        have hf : Piece.face u' i ∈ bad (Groups.conf G) := by
          change Groups.conf G u' ≠ Groups.conf G (u' + Walls.dir i)
          rw [← e]
          exact hne.symm
        have h' := (P.near_face hf).2
        rwa [← e] at h'
  exact key _ u rfl hu

/-- A standard group `G` with the base and the family `F` of all finite walls. -/
structure Apart (g : Cell k → ℤ) (b₀ : Cell k → Col) (F G : Finset (Cell k → Col)) : Prop where
  family : IsFamily g b₀ F
  subset : G ⊆ F
  far : ∃ A : Finset (Cell k → Col), b₀ ∈ A ∧ Groups.FarApart Groups.plaqs (Groups.root k) A G

theorem Apart.separate (h : Apart g b₀ F G) : Groups.Separate G :=
  ⟨fun b hb ↦ h.family.standard b (h.subset hb),
    fun b hb b' hb' e ↦ h.family.apart b (h.subset hb) b' (h.subset hb') e⟩

/-- A cell with plaquettes of the base is not covered. -/
theorem not_covered (hk : 2 ≤ k) (h : Apart g b₀ F G) {v : Cell k} (hv : Groups.plaqs b₀ v ≠ 0) :
    v ∉ covered G := fun hc ↦
  (GroupSetting.mem_covered hk h.separate).1 hc
    (base_flat hk h.family h.subset
    ((plaqs_ne_zero_of_column h.family.config.column).1 hv)).2

/-- **The base has no bad pieces within distance two of a standard group.** -/
theorem clear (hk : 2 ≤ k) (h : Apart g b₀ F G) {x w : Cell k}
    (hw : w ∈ nearCells G ∨ w ∈ covered G) (hd : dist w x ≤ 2) : x ∉ near (bad b₀) := by
  intro hx
  have P := facts_of_two_le hk
  obtain ⟨A, hbA, hfar⟩ := h.far
  have hbase : IsConfig g b₀ := h.family.config
  have hx' : Groups.plaqs b₀ x ≠ 0 := (plaqs_ne_zero_of_column hbase.column).2 hx
  rcases hw with hw | hw
  · exact absurd (base_far hk hbA h.separate hfar hx' hw).1 (not_lt.2 hd)
  · obtain ⟨w', hw', h'⟩ := exists_nearCell hk h.separate hw (not_covered hk h hx')
    exact absurd (base_far hk hbA h.separate hfar hx' hw').1 (not_lt.2 (h'.trans hd))

/-! ## 2. Columns that are flat at the end -/

theorem regular_of_clear (hk : 2 ≤ k) {x : Cell k} (h : x ∉ near (bad b₀)) : Regular (b₀ x) := by
  by_contra hr
  exact h (near_of_irregular (facts_of_two_le hk) hr)

theorem eq_of_clear_face (hk : 2 ≤ k) {x : Cell k} {i : Fin k} (h : x ∉ near (bad b₀)) :
    b₀ x = b₀ (x + Walls.dir i) := by
  by_contra hne
  have hf : Piece.face x i ∈ bad b₀ := hne
  exact h ((facts_of_two_le hk).near_face hf).1

/-- A column of spins that is `1` far below and `0` far above is not periodic. -/
theorem no_climb {f : ℤ → ZMod 2} {θ : ℤ → ℤ} {ρ : ℤ} (hθ : ∀ z, f z = f (θ z))
    (hlow : ∀ z, z < -ρ → f z = 1) (hhigh : ∀ z, ρ ≤ z → f z = 0)
    (hstep : ∀ z, z + 1 ≤ θ z) : False := by
  have key : ∀ n : ℕ, ∃ z : ℤ, -ρ - 1 + n ≤ z ∧ f z = 1 := by
    intro n
    induction n with
    | zero => exact ⟨-ρ - 1, by omega, hlow _ (by omega)⟩
    | succ n ih =>
      obtain ⟨z, hz, h⟩ := ih
      refine ⟨θ z, ?_, (hθ z).symm.trans h⟩
      have h' := hstep z
      omega
  obtain ⟨z, hz, h⟩ := key (2 * ρ + 1).toNat
  rw [hhigh z (by omega)] at h
  exact zero_ne_one h

theorem shift_eq_zero {f : ℤ → ZMod 2} {θ : ℤ → ℤ} {ρ m : ℤ} (hθ : ∀ z, f z = f (θ z))
    (hlow : ∀ z, z < -ρ → f z = 1) (hhigh : ∀ z, ρ ≤ z → f z = 0)
    (hm : ∀ z, z + m - 1 ≤ θ z ∧ θ z ≤ z + m + 1) : -1 ≤ m ∧ m ≤ 1 := by
  constructor
  · by_contra hcon
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    refine no_climb (f := fun z ↦ 1 + f (-z)) (θ := fun z ↦ -θ (-z)) (ρ := ρ + 1) (fun z ↦ ?_)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun z ↦ ?_
    · change 1 + f (-z) = 1 + f (- -θ (-z))
      rw [neg_neg, ← hθ]
    · change 1 + f (-z) = 1
      rw [hhigh (-z) (by omega), add_zero]
    · change 1 + f (-z) = 0
      rw [hlow (-z) (by omega), h11]
    · have h := hm (-z)
      omega
  · by_contra hcon
    refine no_climb hθ hlow hhigh fun z ↦ ?_
    have h := hm z
    omega

theorem exact_shift_eq_zero {f : ℤ → ZMod 2} {ρ m : ℤ} (hθ : ∀ z, f z = f (z + m))
    (hlow : ∀ z, z < -ρ → f z = 1) (hhigh : ∀ z, ρ ≤ z → f z = 0) : m = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases lt_trichotomy m 0 with h | h | h
  · refine (no_climb (f := fun z ↦ 1 + f (-z)) (θ := fun z ↦ z - m) (ρ := ρ + 1) (fun z ↦ ?_)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun z ↦ by omega).elim
    · change 1 + f (-z) = 1 + f (-(z - m))
      rw [show -(z - m) = -z + m by omega, ← hθ]
    · change 1 + f (-z) = 1
      rw [hhigh (-z) (by omega), add_zero]
    · change 1 + f (-z) = 0
      rw [hlow (-z) (by omega), h11]
  · exact h
  · exact (no_climb hθ hlow hhigh fun z ↦ by omega).elim

/-- The column of a flat interface is `1` far below and `0` far above. -/
theorem flat_column (V : Finset (Site (k + 1))) : ∃ ρ : ℤ, ∀ x : Cell k,
    (∀ z, z < -ρ → spins (Frame.ground k) V (site x z) = 1) ∧
      ∀ z, ρ ≤ z → spins (Frame.ground k) V (site x z) = 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ∀ y ∈ V, |y 0| ≤ ρ :=
    ⟨∑ y ∈ V, |y 0|, fun y hy ↦
      Finset.single_le_sum (f := fun y : Site (k + 1) ↦ |y 0|) (fun _ _ ↦ abs_nonneg _) hy⟩
  refine ⟨|ρ| + 1, fun x ↦ ?_⟩
  have h₀ : ∀ z, spins (Frame.ground k) V (site x z) =
      ((Frame.columns V x z : ℤ) : ZMod 2) := fun z ↦ by
    rw [RearrangePaths.spins_ground, Columns.spinsOf_site]
  have h₁ : ∀ z : ℤ, |ρ| < |z| → Frame.columns V x z = Walls.flat 0 z := by
    intro z hz
    refine Frame.columns_iff.2 fun h ↦ ?_
    have h' : |z| ≤ ρ := hρ _ h
    exact absurd (h'.trans (le_abs_self ρ)) (not_le.2 hz)
  constructor
  · intro z hz
    have h₂ := le_abs_self ρ
    have h₃ := abs_nonneg ρ
    rw [h₀, h₁ z (lt_abs.2 (Or.inr (by omega))),
      Walls.Compose.flat_of_lt (by omega), Int.cast_one]
  · intro z hz
    have h₃ := abs_nonneg ρ
    rw [h₀, h₁ z (lt_abs.2 (Or.inl (by omega))),
      Walls.Compose.flat_of_le (by omega), Int.cast_zero]

/-! ## 3. The carried states -/

/-- The state of the stepped interface that belongs to the state `W` of the flat one. -/
noncomputable def liftState (g : Cell k → ℤ) (U W : Finset (Site (k + 1))) :
    Finset (Site (k + 1)) :=
  symmDiff U ((symmDiff (flatOf g U) W).image (upSite (baseWall g U)))

theorem upSite_apply (b₀ : Cell k → Col) (x : Cell k) (z : ℤ) :
    upSite b₀ (site x z) = site x (z + height (b₀ x)) := rfl

theorem upSite_injective (b₀ : Cell k → Col) : Function.Injective (upSite b₀) := by
  intro v w h
  unfold upSite at h
  obtain ⟨h₁, h₂⟩ := site_eq_iff.1 h
  rw [h₁, add_left_inj] at h₂
  rw [← site_tail v, ← site_tail w, h₁, h₂]

theorem mem_image_upSite (b₀ : Cell k → Col) (B : Finset (Site (k + 1))) (x : Cell k) (z : ℤ) :
    site x z ∈ B.image (upSite b₀) ↔ site x (z - height (b₀ x)) ∈ B := by
  have e : site x z = upSite b₀ (site x (z - height (b₀ x))) := by
    rw [upSite_apply, sub_add_cancel]
  rw [e, (upSite_injective b₀).mem_finset_image]
  rw [upSite_apply, sub_add_cancel]

theorem spins_eq_cols (g : Cell k → ℤ) (V : Finset (Site (k + 1))) (x : Cell k) (z : ℤ) :
    spins (ground g) V (site x z) = ((cols g V x z : ℤ) : ZMod 2) := by
  rw [← spinsOf_cols, Columns.spinsOf_site]

theorem spins_liftState_add (g : Cell k → ℤ) (U W : Finset (Site (k + 1))) (x : Cell k) (z : ℤ) :
    spins (ground g) (liftState g U W) (site x z) = spins (ground g) U (site x z) +
      ind (symmDiff (flatOf g U) W) (site x (z - height (baseWall g U x))) := by
  have h : ind ((symmDiff (flatOf g U) W).image (upSite (baseWall g U))) (site x z) =
      ind (symmDiff (flatOf g U) W) (site x (z - height (baseWall g U x))) := by
    unfold ind
    exact ite_congr (propext (mem_image_upSite _ _ _ _)) (fun _ ↦ rfl) fun _ ↦ rfl
  change ground g (site x z) + ind (symmDiff U _) (site x z) = _
  rw [Contours.ind_symmDiff, ← add_assoc, h]
  rfl

/-- On a column where `W` is as `flatOf g U`, the carried state is `U`. -/
theorem spins_liftState_same {x : Cell k}
    (h : ∀ z, site x z ∈ W ↔ site x z ∈ flatOf g U) (z : ℤ) :
    spins (ground g) (liftState g U W) (site x z) = spins (ground g) U (site x z) := by
  rw [spins_liftState_add, Contours.ind_symmDiff]
  have e : ind W (site x (z - height (baseWall g U x))) =
      ind (flatOf g U) (site x (z - height (baseWall g U x))) := by
    unfold ind
    exact ite_congr (propext (h _)) (fun _ ↦ rfl) fun _ ↦ rfl
  rw [e, CharTwo.add_self_eq_zero, add_zero]

/-- Where the base is flat, `U` is its flat interface, moved up. -/
theorem spins_regular (hk : 2 ≤ k) (hg : Tame g) {x : Cell k} (hr : Regular (baseWall g U x))
    (z : ℤ) : spins (ground g) U (site x z) =
      spins (Frame.ground k) (flatOf g U) (site x (z - height (baseWall g U x))) := by
  have h := (graft_conf hk (isFamily_walls hk hg U)).2
  rw [cols_eq_compose hk hg] at h
  rw [spins_eq_cols, RearrangePaths.spins_ground, Columns.spinsOf_site, frame_columns_eq,
    cols_flatOf hk hg, h]
  unfold graft
  rw [if_pos hr]
  rfl

/-- **Where the base is flat, the carried state is the flat state, moved up.** -/
theorem spins_liftState (hk : 2 ≤ k) (hg : Tame g) {x : Cell k} (hr : Regular (baseWall g U x))
    (W : Finset (Site (k + 1))) (z : ℤ) :
    spins (ground g) (liftState g U W) (site x z) =
      spins (Frame.ground k) W (site x (z - height (baseWall g U x))) := by
  rw [spins_liftState_add, spins_regular hk hg hr, Contours.ind_symmDiff]
  unfold spins
  rw [add_assoc, ← add_assoc (ind (flatOf g U) _), CharTwo.add_self_eq_zero, zero_add]

theorem liftState_flatOf (g : Cell k → ℤ) (U : Finset (Site (k + 1))) :
    liftState g U (flatOf g U) = U := by
  unfold liftState
  rw [symmDiff_self, Finset.bot_eq_empty, Finset.image_empty, ← Finset.bot_eq_empty, symmDiff_bot]

/-- `W` is as `flatOf g U` away from the cells that `G` covers. -/
def Away (g : Cell k → ℤ) (U : Finset (Site (k + 1))) (G : Finset (Cell k → Col))
    (W : Finset (Site (k + 1))) : Prop :=
  ∀ y : Site (k + 1), Fin.tail y ∉ covered G → (y ∈ W ↔ y ∈ flatOf g U)

theorem Away.column {x : Cell k} (h : Away g U G W) (hx : x ∉ covered G) (z : ℤ) :
    site x z ∈ W ↔ site x z ∈ flatOf g U := by
  have e : (Fin.tail (site x z) : Cell k) = x := funext fun _ ↦ rfl
  exact h _ (by rwa [e])

theorem tail_mem_covered {y : Site (k + 1)} {W₁ W₂ : Finset (Site (k + 1))}
    (h₁ : Away g U G W₁) (h₂ : Away g U G W₂) (h : ¬ (y ∈ W₁ ↔ y ∈ W₂)) :
    (Fin.tail y : Cell k) ∈ covered G := by
  by_contra hc
  exact h ((h₁ y hc).trans (h₂ y hc).symm)

theorem regular_covered (hk : 2 ≤ k) (h : Apart g b₀ F G) {x : Cell k} (hx : x ∈ covered G) :
    Regular (b₀ x) :=
  regular_of_clear hk (clear hk h (Or.inr hx) (by rw [dist_self]; norm_num))

/-- **Removal of the group commutes with the carrying.** -/
theorem liftState_remove (hk : 2 ≤ k) (hg : Tame g) (hU : IsInterface (cols g U))
    (hA : Apart g (baseWall g U) (walls g U) G)
    (haway : Away g U G (Frame.remove (flatOf g U) G)) :
    liftState g U (Frame.remove (flatOf g U) G) = removeW g U G := by
  obtain ⟨W, hW⟩ : ∃ W, W = Frame.remove (flatOf g U) G := ⟨_, rfl⟩
  have hF := isFamily_walls hk hg U
  have hcompat : Compatible (baseWall g U) (cols 0 W) := by
    intro x
    by_cases hx : x ∈ covered G
    · exact Or.inl (regular_covered hk hA hx)
    · have e : cols 0 W x = cols 0 (flatOf g U) x := funext fun z ↦
        (cols_eq_iff_mem 0 _ _ _ _).2 (by rw [hW]; exact haway.column hx z)
      rw [e, cols_flatOf hk hg]
      exact (graft_conf hk hF).1 x
  have hlift : cols g (removeW g U G) = graft (baseWall g U) (cols 0 W) := by
    rw [← lift_remove_flatOf hk hg hU G, ← hW]
    exact cols_sitesOf (isConfig_graft hk hF.config (isConfig_cols 0 W) hcompat)
  rw [← hW]
  refine eq_of_cols_eq (g := g) ?_
  funext x z
  refine (cols_eq_iff_mem g _ _ x z).2 ?_
  have e : spins (ground g) (liftState g U W) (site x z) =
      spins (ground g) (removeW g U G) (site x z) := by
    by_cases hr : Regular (baseWall g U x)
    · rw [spins_liftState hk hg hr, spins_eq_cols g (removeW g U G), hlift,
        RearrangePaths.spins_ground, Columns.spinsOf_site, frame_columns_eq]
      unfold graft
      rw [if_pos hr]
      rfl
    · have hx : x ∉ covered G := fun hx ↦ hr (regular_covered hk hA hx)
      have hcol : ∀ z, site x z ∈ W ↔ site x z ∈ flatOf g U := fun z ↦ by
        rw [hW]
        exact haway.column hx z
      have e₀ : cols 0 W x = cols 0 (flatOf g U) x := funext fun z ↦
        (cols_eq_iff_mem 0 _ _ _ _).2 (hcol z)
      have h := (graft_conf hk hF).2
      rw [cols_eq_compose hk hg, ← cols_flatOf hk hg U] at h
      have e₁ : cols g (removeW g U G) x = cols g U x := by
        rw [hlift, h]
        unfold graft
        rw [e₀]
      rw [spins_liftState_same hcol, spins_eq_cols, spins_eq_cols, e₁]
  have e' : ind (liftState g U W) (site x z) = ind (removeW g U G) (site x z) := add_left_cancel e
  change site x z ∈ liftState g U W ↔ site x z ∈ removeW g U G
  by_cases a₁ : site x z ∈ liftState g U W <;> by_cases a₂ : site x z ∈ removeW g U G <;>
    simp_all [ind]

/-! ## 4. What is carried over -/

/-- A cell within distance two of the group. -/
def Within (G : Finset (Cell k → Col)) (r : ℤ) (x : Cell k) : Prop :=
  ∃ w : Cell k, (w ∈ nearCells G ∨ w ∈ covered G) ∧ ∀ j, |x j - w j| ≤ r

theorem clear_within (hk : 2 ≤ k) (h : Apart g b₀ F G) {x : Cell k} (hx : Within G 2 x) :
    x ∉ near (bad b₀) := by
  obtain ⟨w, hw, hd⟩ := hx
  refine clear hk h hw (dist_cell_le (by norm_num) fun j ↦ ?_)
  have h : |w j - x j| ≤ 2 := by
    rw [abs_sub_comm]
    exact hd j
  exact_mod_cast h

/-- **Vertical shifts are carried over.** -/
theorem shifted_lift (hk : 2 ≤ k) (hg : Tame g) (hA : Apart g (baseWall g U) (walls g U) G)
    {W₁ W₂ : Finset (Site (k + 1))} (h₁ : Away g U G W₁) (h₂ : Away g U G W₂)
    {Q : Set (Cell k)} {f : Cell k → ℤ}
    (h : Shifted Q f (spins (Frame.ground k) W₁) (spins (Frame.ground k) W₂)) :
    Shifted Q f (spins (ground g) (liftState g U W₁)) (spins (ground g) (liftState g U W₂)) := by
  refine ⟨h.const, fun u hu y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : Cell k, x = Fin.tail y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = y 0 := ⟨_, rfl⟩
  have ey : y = site x z := by rw [hx, hz, site_tail]
  have hmove : ∀ (z n : ℤ), site x z + (Pi.single 0 n : Site (k + 1)) = site x (z + n) := by
    intro z n
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [Pi.add_apply, Pi.single_eq_same]
      rfl
    · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
      rfl
  have hflat : ∀ z : ℤ, spins (Frame.ground k) W₂ (site x (z + f u)) =
      spins (Frame.ground k) W₁ (site x z) := fun z ↦ by
    rw [← hmove]
    refine h.spin u hu _ fun j ↦ ?_
    have e : site x z j.succ = y j.succ := by
      rw [ey]
      rfl
    rw [e]
    exact hy j
  rw [ey, hmove]
  by_cases hr : Regular (baseWall g U x)
  · rw [spins_liftState hk hg hr, spins_liftState hk hg hr,
      show z + f u - height (baseWall g U x) = z - height (baseWall g U x) + f u by omega, hflat]
  · have hc : x ∉ covered G := fun hc ↦ hr (regular_covered hk hA hc)
    have hW : ∀ z, spins (Frame.ground k) W₁ (site x z) =
        spins (Frame.ground k) W₂ (site x z) := fun z ↦ by
      unfold spins ind
      exact congrArg _ (ite_congr (propext ((h₁.column hc z).trans (h₂.column hc z).symm))
        (fun _ ↦ rfl) fun _ ↦ rfl)
    obtain ⟨ρ, hρ⟩ := flat_column W₂
    have h0 : f u = 0 := by
      refine exact_shift_eq_zero (f := fun z ↦ spins (Frame.ground k) W₂ (site x z))
        (fun z ↦ ?_) (hρ x).1 (hρ x).2
      change spins (Frame.ground k) W₂ (site x z) = spins (Frame.ground k) W₂ (site x (z + f u))
      rw [hflat, hW]
    rw [h0, add_zero, spins_liftState_same (h₂.column hc), spins_liftState_same (h₁.column hc)]

/-- Around the group a plaquette of the carried state is the plaquette of the flat one, moved up. -/
theorem bd_lift (hk : 2 ≤ k) (hg : Tame g) (hA : Apart g (baseWall g U) (walls g U) G)
    (W : Finset (Site (k + 1))) {p : Bond (k + 1)} (hp : Within G 1 (Fin.tail p.1)) :
    bd (spins (ground g) (liftState g U W))
        (upSite (baseWall g U) p.1, p.2) = bd (spins (Frame.ground k) W) p := by
  obtain ⟨y, e₂⟩ : ∃ y, y = p.1 + (Pi.single p.2 1 : Site (k + 1)) := ⟨_, rfl⟩
  obtain ⟨w, hw, hd⟩ := hp
  have hstep := fun j : Fin k ↦ Stack.step_le p.2 j.succ
  have hy : ∀ j : Fin k, (Fin.tail y : Cell k) j =
      (Fin.tail p.1 : Cell k) j + (Pi.single p.2 1 : Site (k + 1)) j.succ := by
    intro j
    rw [e₂]
    rfl
  have h₁ : (Fin.tail p.1 : Cell k) ∉ near (bad (baseWall g U)) := by
    refine clear_within hk hA ⟨w, hw, fun j ↦ (hd j).trans (by norm_num)⟩
  have h₂ : (Fin.tail y : Cell k) ∉ near (bad (baseWall g U)) := by
    refine clear_within hk hA ⟨w, hw, fun j ↦ ?_⟩
    have h := abs_le.1 (hd j)
    have h' := hstep j
    have h'' := hy j
    rw [abs_le]
    constructor <;> omega
  have hb : baseWall g U (Fin.tail y) = baseWall g U (Fin.tail p.1) := by
    refine Fin.cases (motive := fun i ↦ y = p.1 + (Pi.single i 1 : Site (k + 1)) →
      baseWall g U (Fin.tail y) = baseWall g U (Fin.tail p.1)) ?_ ?_ p.2 e₂
    · intro e
      have e' : (Fin.tail y : Cell k) = Fin.tail p.1 := by
        funext j
        rw [e]
        change p.1 j.succ + (Pi.single 0 1 : Site (k + 1)) j.succ = p.1 j.succ
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
      rw [e']
    · intro i e
      have e' : (Fin.tail y : Cell k) = Fin.tail p.1 + Walls.dir i := by
        funext j
        rw [e]
        change p.1 j.succ + (Pi.single i.succ 1 : Site (k + 1)) j.succ =
          p.1 j.succ + (Pi.single i 1 : Cell k) j
        rcases eq_or_ne j i with h | h
        · rw [h, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e ↦ h (Fin.succ_injective _ e))]
      rw [e']
      exact (eq_of_clear_face hk h₁).symm
  have hup : upSite (baseWall g U) p.1 + (Pi.single p.2 1 : Site (k + 1)) =
      upSite (baseWall g U) y := by
    unfold upSite
    rw [hb]
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · change p.1 0 + height (baseWall g U (Fin.tail p.1)) + (Pi.single p.2 1 : Site (k + 1)) 0 =
        y 0 + height (baseWall g U (Fin.tail p.1))
      rw [e₂, Pi.add_apply]
      omega
    · change (Fin.tail p.1 : Cell k) i + (Pi.single p.2 1 : Site (k + 1)) i.succ =
        (Fin.tail y : Cell k) i
      exact (hy i).symm
  have key : ∀ v : Site (k + 1), (Fin.tail v : Cell k) ∉ near (bad (baseWall g U)) →
      spins (ground g) (liftState g U W) (upSite (baseWall g U) v) =
        spins (Frame.ground k) W v := by
    intro v hv
    unfold upSite
    rw [spins_liftState hk hg (regular_of_clear hk hv), add_sub_cancel_right, site_tail]
  unfold bd
  change spins (ground g) (liftState g U W) (upSite (baseWall g U) p.1) +
    spins (ground g) (liftState g U W)
      (upSite (baseWall g U) p.1 + (Pi.single p.2 1 : Site (k + 1))) = _
  rw [hup, ← e₂, key p.1 h₁, key y h₂]

/-- The site of the flat interface that belongs to a site of the stepped one. -/
noncomputable def downSite (b₀ : Cell k → Col) (v : Site (k + 1)) : Site (k + 1) :=
  site (Fin.tail v) (v 0 - height (b₀ (Fin.tail v)))

theorem upSite_downSite (b₀ : Cell k → Col) (v : Site (k + 1)) :
    upSite b₀ (downSite b₀ v) = v := by
  unfold downSite
  rw [upSite_apply, sub_add_cancel, site_tail]

theorem downSite_upSite (b₀ : Cell k → Col) (v : Site (k + 1)) :
    downSite b₀ (upSite b₀ v) = v :=
  upSite_injective b₀ (upSite_downSite b₀ _)

theorem tail_upSite (b₀ : Cell k → Col) (v : Site (k + 1)) :
    (Fin.tail (upSite b₀ v) : Cell k) = Fin.tail v := funext fun _ ↦ rfl

theorem tail_downSite (b₀ : Cell k → Col) (v : Site (k + 1)) :
    (Fin.tail (downSite b₀ v) : Cell k) = Fin.tail v := funext fun _ ↦ rfl

end ColdIsing.Stepped

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Statement
public import FiniteRangeExclusion.Growth.Frame.Tidy
public import FiniteRangeExclusion.Growth.Rings.Moves

/-!
# The box as an instance of the local comparison

The sites are the integers `-N, ..., N`, and the states are the fronts whose steps outside the box
alternate (`TidyFront`).  Such a front is determined by its heights at the sites of the box, and
every move of the box keeps this property (`Tidy.move`).  Each clock acts on an interval of sites:
one site, one end, or a window.  So the box satisfies `IsHeights` and `IsLocal` (`isHeights_box`,
`isLocal_box`), and its semigroup is that of `boxRule` (`semi_tidyRule`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

variable {N m : ℕ}

/-! ### Fronts whose steps outside the box alternate -/

namespace Tidy

variable {h g : Front}

/-- The order can be read off from the heights in the box. -/
theorem le_of_box (hh : Tidy N h) (hg : Tidy N g)
    (hin : ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ N → h x ≤ g x) : h ≤ g := by
  have h1 : ∀ r : ℕ, h ((N : ℤ) + (r : ℕ)) ≤ g ((N : ℤ) + (r : ℕ)) := by
    intro r
    induction r with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact hin N (by omega) le_rfl
    | succ r ih =>
      have e : (N : ℤ) + ((r + 1 : ℕ) : ℤ) = (N : ℤ) + (r : ℕ) + 1 := by omega
      have h2 := hh ((N : ℤ) + (r : ℕ)) (Or.inr (by omega))
      have h3 := hg ((N : ℤ) + (r : ℕ)) (Or.inr (by omega))
      rw [e, h2, h3]
      linarith
  have h2 : ∀ r : ℕ, h (-(N : ℤ) - (r : ℕ)) ≤ g (-(N : ℤ) - (r : ℕ)) := by
    intro r
    induction r with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact hin (-(N : ℤ)) le_rfl (by omega)
    | succ r ih =>
      have e : -(N : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) - (r : ℕ) := by omega
      have h3 := hh (-(N : ℤ) - ((r + 1 : ℕ) : ℤ)) (Or.inl (by omega))
      have h4 := hg (-(N : ℤ) - ((r + 1 : ℕ) : ℤ)) (Or.inl (by omega))
      rw [e] at h3 h4
      linarith
  refine Front.le_iff.2 fun x ↦ ?_
  by_cases hx : (N : ℤ) ≤ x
  · have h3 := h1 (x - N).toNat
    have e : (N : ℤ) + ((x - N).toNat : ℕ) = x := by omega
    rwa [e] at h3
  · by_cases hx' : x ≤ -(N : ℤ)
    · have h3 := h2 (-(N : ℤ) - x).toNat
      have e : -(N : ℤ) - ((-(N : ℤ) - x).toNat : ℕ) = x := by omega
      rwa [e] at h3
    · exact hin x (by omega) (by omega)

/-- Such a front is determined by its heights in the box. -/
theorem eq_of_box (hh : Tidy N h) (hg : Tidy N g)
    (hin : ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ N → h x = g x) : h = g :=
  le_antisymm (hh.le_of_box hg fun x h1 h2 ↦ (hin x h1 h2).le)
    (hg.le_of_box hh fun x h1 h2 ↦ (hin x h1 h2).ge)

theorem congr_outside (hh : Tidy N h)
    (hout : ∀ x : ℤ, x ≤ -(N : ℤ) ∨ (N : ℤ) ≤ x → g x = h x) : Tidy N g := by
  intro x hx
  have h1 : x ≤ -(N : ℤ) ∨ (N : ℤ) ≤ x := by omega
  have h2 : x + 1 ≤ -(N : ℤ) ∨ (N : ℤ) ≤ x + 1 := by omega
  rw [hout x h1, hout (x + 1) h2]
  exact hh x hx

theorem shift (hh : Tidy N h) (u : ℤ) : Tidy N (h.shift u) := by
  intro x hx
  rw [Front.shift_apply, Front.shift_apply, hh x hx]
  ring

theorem up (hh : Tidy N h) {y : ℤ} (hy : -(N : ℤ) < y ∧ y < N) : Tidy N (h.up y) :=
  hh.congr_outside fun x hx ↦ by
    have h1 : ¬ (h.Valley y ∧ x = y) := fun h2 ↦ by omega
    rw [Front.up_apply, if_neg h1]

theorem down (hh : Tidy N h) {y : ℤ} (hy : -(N : ℤ) < y ∧ y < N) : Tidy N (h.down y) :=
  hh.congr_outside fun x hx ↦ by
    have h1 : ¬ (h.Peak y ∧ x = y) := fun h2 ↦ by omega
    rw [Front.down_apply, if_neg h1]

end Tidy

/-- The place of a window: it lies in the middle half of the box. -/
theorem place_bounds (hN : 0 < N) (x : Place N m) :
    -(N : ℤ) < x.1 ∧ x.1 + m + 1 < N := by
  have h := Finset.mem_Icc.1 x.2
  omega

namespace Compare

/-! ### Sites and clocks -/

/-- The sites of the box, with both ends. -/
abbrev Site (N : ℕ) : Type :=
  Finset.Icc (-(N : ℤ)) N

/-- Neighbouring sites. -/
def Near {N : ℕ} (x y : Site N) : Prop :=
  y.1 = x.1 + 1 ∨ y.1 = x.1 - 1

/-- The height at a site of the box. -/
def height {N : ℕ} (h : TidyFront N) (x : Site N) : ℤ :=
  h.1 x.1

/-- The sites `l + 1, ..., r`. -/
noncomputable def sites (N : ℕ) (l r : ℤ) : Finset (Site N) :=
  Finset.univ.filter fun v ↦ l < v.1 ∧ v.1 ≤ r

theorem mem_sites {l r : ℤ} {v : Site N} : v ∈ sites N l r ↔ l < v.1 ∧ v.1 ≤ r := by
  rw [sites, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ v)

theorem site_bounds (v : Site N) : -(N : ℤ) ≤ v.1 ∧ v.1 ≤ N :=
  Finset.mem_Icc.1 v.2

/-- The site before the first one and the last site that a clock can change. -/
def reachOf (N m : ℕ) : BoxClock N m → ℤ × ℤ :=
  Sum.elim (Sum.elim (fun y ↦ (y.1 - 1, y.1)) fun y ↦ (y.1 - 1, y.1)) (Sum.elim
    (Sum.elim (fun _ ↦ (-(N : ℤ) - 1, -(N : ℤ))) fun _ ↦ ((N : ℤ) - 1, (N : ℤ)))
    fun w ↦ (w.1.1, w.1.1 + m))

/-- The sites that a clock can change. -/
noncomputable def support (N m : ℕ) (i : BoxClock N m) : Finset (Site N) :=
  sites N (reachOf N m i).1 (reachOf N m i).2

theorem mem_support {i : BoxClock N m} {v : Site N} :
    v ∈ support N m i ↔ (reachOf N m i).1 < v.1 ∧ v.1 ≤ (reachOf N m i).2 :=
  mem_sites

theorem reachOf_bounds (hN : 0 < N) (hm : 0 < m) (i : BoxClock N m) :
    -(N : ℤ) - 1 ≤ (reachOf N m i).1 ∧ (reachOf N m i).1 < (reachOf N m i).2 ∧
      (reachOf N m i).2 ≤ N ∧ (reachOf N m i).2 ≤ (reachOf N m i).1 + m := by
  rcases i with ((y | y) | (s | s) | w)
  · have h1 := Finset.mem_Ioo.1 y.2
    change -(N : ℤ) - 1 ≤ y.1 - 1 ∧ y.1 - 1 < y.1 ∧ y.1 ≤ N ∧ y.1 ≤ y.1 - 1 + m
    omega
  · have h1 := Finset.mem_Ioo.1 y.2
    change -(N : ℤ) - 1 ≤ y.1 - 1 ∧ y.1 - 1 < y.1 ∧ y.1 ≤ N ∧ y.1 ≤ y.1 - 1 + m
    omega
  · change -(N : ℤ) - 1 ≤ -(N : ℤ) - 1 ∧ -(N : ℤ) - 1 < -(N : ℤ) ∧ -(N : ℤ) ≤ N ∧
      -(N : ℤ) ≤ -(N : ℤ) - 1 + m
    omega
  · change -(N : ℤ) - 1 ≤ (N : ℤ) - 1 ∧ (N : ℤ) - 1 < N ∧ (N : ℤ) ≤ N ∧ (N : ℤ) ≤ N - 1 + m
    omega
  · have h1 := place_bounds hN w.1
    change -(N : ℤ) - 1 ≤ w.1.1 ∧ w.1.1 < w.1.1 + m ∧ w.1.1 + m ≤ N ∧ w.1.1 + m ≤ w.1.1 + m
    omega

/-! ### The heights -/

theorem isHeights_box (hN : 0 < N) : IsHeights (Near (N := N)) height where
  symm x y h := by
    unfold Near at h ⊢
    omega
  inj h g e := Subtype.ext (h.2.eq_of_box g.2 fun x h1 h2 ↦
    congrFun e ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩⟩)
  step h x y hxy := by
    have h1 := h.1.step x.1
    have h2 := h.1.step_left x.1
    change |h.1 x.1 - h.1 y.1| = 1
    refine (abs_eq zero_le_one).2 ?_
    rcases hxy with e | e
    · rw [e]
      omega
    · rw [e]
      omega
  parity h g x := by
    have h1 := h.1.two_dvd_sub x.1
    have h2 := g.1.two_dvd_sub x.1
    change Even (h.1 x.1 - g.1 x.1)
    rw [Int.even_iff]
    omega
  raise h z hz := by
    have hb := site_bounds z
    -- it is enough to give the front and its heights
    have key : ∀ g : TidyFront N, g.1 z.1 = h.1 z.1 + 2 →
        (∀ y : Site N, y.1 ≠ z.1 → g.1 y.1 = h.1 y.1) →
        height g = Function.update (height h) z (height h z + 2) := by
      intro g h1 h2
      funext y
      by_cases hy : y = z
      · subst hy
        rw [Function.update_self]
        exact h1
      · rw [Function.update_of_ne hy]
        exact h2 y fun e ↦ hy (Subtype.ext e)
    by_cases h1 : z.1 = N
    · have h2 : h.1 ((N : ℤ) - 1) = h.1 (N : ℤ) + 1 := by
        have h3 := hz ⟨(N : ℤ) - 1, Finset.mem_Icc.2 (by omega)⟩ (Or.inr (by rw [h1]))
        change h.1 ((N : ℤ) - 1) = h.1 z.1 + 1 at h3
        rwa [h1] at h3
      refine ⟨⟨Front.liftRight (N : ℤ) 1 h.1, h.2.liftRight hN 1⟩, key _ ?_ fun y hy ↦ ?_⟩
      · change Front.liftRight (N : ℤ) 1 h.1 z.1 = _
        rw [h1, Front.liftRight_apply, if_pos le_rfl, if_pos h2]
        ring
      · have h3 := site_bounds y
        have h4 : ¬ (N : ℤ) ≤ y.1 := by omega
        change Front.liftRight (N : ℤ) 1 h.1 y.1 = _
        rw [Front.liftRight_apply, if_neg h4]
    · by_cases h2 : z.1 = -(N : ℤ)
      · have h3 : h.1 (-(N : ℤ) + 1) = h.1 (-(N : ℤ)) + 1 := by
          have h4 := hz ⟨-(N : ℤ) + 1, Finset.mem_Icc.2 (by omega)⟩ (Or.inl (by rw [h2]))
          change h.1 (-(N : ℤ) + 1) = h.1 z.1 + 1 at h4
          rwa [h2] at h4
        refine ⟨⟨Front.liftLeft (-(N : ℤ)) 1 h.1, h.2.liftLeft hN 1⟩, key _ ?_ fun y hy ↦ ?_⟩
        · change Front.liftLeft (-(N : ℤ)) 1 h.1 z.1 = _
          rw [h2, Front.liftLeft_apply, if_pos le_rfl, if_pos h3]
          ring
        · have h4 := site_bounds y
          have h5 : ¬ y.1 ≤ -(N : ℤ) := by omega
          change Front.liftLeft (-(N : ℤ)) 1 h.1 y.1 = _
          rw [Front.liftLeft_apply, if_neg h5]
      · have h3 : h.1.Valley z.1 :=
          ⟨hz ⟨z.1 + 1, Finset.mem_Icc.2 (by omega)⟩ (Or.inl rfl),
            hz ⟨z.1 - 1, Finset.mem_Icc.2 (by omega)⟩ (Or.inr rfl)⟩
        refine ⟨⟨h.1.up z.1, h.2.up (by omega)⟩, key _ ?_ fun y hy ↦ ?_⟩
        · have h4 : h.1.Valley z.1 ∧ z.1 = z.1 := ⟨h3, rfl⟩
          change h.1.up z.1 z.1 = _
          rw [Front.up_apply, if_pos h4]
        · have h4 : ¬ (h.1.Valley z.1 ∧ y.1 = z.1) := fun h5 ↦ hy h5.2
          change h.1.up z.1 y.1 = _
          rw [Front.up_apply, if_neg h4]
  shift h := ⟨⟨h.1.shift 1, h.2.shift 1⟩, fun y ↦ by
    change h.1.shift 1 y.1 = h.1 y.1 + 2
    rw [Front.shift_apply, mul_one]⟩

/-! ### The moves act locally -/

/-- Intervals of sites are connected. -/
theorem sites_subset {l r : ℤ} {S : Finset (Site N)} {x : Site N} (hx : x ∈ sites N l r)
    (hxS : x ∈ S) (hS : ∀ u ∈ sites N l r, u ∈ S → ∀ v ∈ sites N l r, Near u v → v ∈ S) :
    sites N l r ⊆ S := by
  have h1 : ∀ (n : ℕ) (v : Site N), v ∈ sites N l r → (v.1 - x.1).natAbs = n → v ∈ S := by
    intro n
    induction n with
    | zero =>
      intro v _ hv
      have e : v = x := Subtype.ext (by omega)
      rw [e]
      exact hxS
    | succ n ih =>
      intro v hv hn
      have h2 := mem_sites.1 hv
      have h3 := mem_sites.1 hx
      have h4 := site_bounds v
      have h5 := site_bounds x
      by_cases h6 : x.1 < v.1
      · obtain ⟨u, hu⟩ : ∃ u : Site N, u.1 = v.1 - 1 :=
          ⟨⟨v.1 - 1, Finset.mem_Icc.2 (by omega)⟩, rfl⟩
        have hu1 : u ∈ sites N l r := mem_sites.2 (by omega)
        exact hS u hu1 (ih u hu1 (by omega)) v hv (Or.inl (by omega))
      · obtain ⟨u, hu⟩ : ∃ u : Site N, u.1 = v.1 + 1 :=
          ⟨⟨v.1 + 1, Finset.mem_Icc.2 (by omega)⟩, rfl⟩
        have hu1 : u ∈ sites N l r := mem_sites.2 (by omega)
        exact hS u hu1 (ih u hu1 (by omega)) v hv (Or.inr (by omega))
  exact fun v hv ↦ h1 _ v hv rfl

/-- What a clock changes, it changes at its sites. -/
theorem move_off (a b p q k : ℝ) (i : BoxClock N m) (h : Front) {y : ℤ}
    (hb : -(N : ℤ) ≤ y ∧ y ≤ N) (hy : ¬ ((reachOf N m i).1 < y ∧ y ≤ (reachOf N m i).2)) :
    (boxRule N m a b p q k).move i h y = h y := by
  rcases i with ((z | z) | (s | s) | w)
  · change ¬ (z.1 - 1 < y ∧ y ≤ z.1) at hy
    have h1 : ¬ (h.Valley z.1 ∧ y = z.1) := fun h2 ↦ hy (by omega)
    change h.up z.1 y = h y
    rw [Front.up_apply, if_neg h1]
  · change ¬ (z.1 - 1 < y ∧ y ≤ z.1) at hy
    have h1 : ¬ (h.Peak z.1 ∧ y = z.1) := fun h2 ↦ hy (by omega)
    change h.down z.1 y = h y
    rw [Front.down_apply, if_neg h1]
  · change ¬ (-(N : ℤ) - 1 < y ∧ y ≤ -(N : ℤ)) at hy
    have h1 : ¬ y ≤ -(N : ℤ) := by omega
    change Front.liftLeft (-(N : ℤ)) _ h y = h y
    rw [Front.liftLeft_apply, if_neg h1]
  · change ¬ ((N : ℤ) - 1 < y ∧ y ≤ (N : ℤ)) at hy
    have h1 : ¬ (N : ℤ) ≤ y := by omega
    change Front.liftRight (N : ℤ) _ h y = h y
    rw [Front.liftRight_apply, if_neg h1]
  · exact Front.redraw_outside w.1.1 w.2 h hy

theorem ups_congr {x : ℤ} {h g : Front}
    (e : ∀ z, x ≤ z → z ≤ x + m + 1 → h z = g z) : h.ups m x = g.ups m x := by
  unfold Front.ups
  refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [e (x + (i : ℕ)) (by omega) (by omega), e (x + (i : ℕ) + 1) (by omega) (by omega)]

/-- The new heights depend on the old ones at these sites and next to them. -/
theorem move_loc (hN : 0 < N) (a b p q k : ℝ) (i : BoxClock N m) {h g : Front}
    (e : ∀ z : ℤ, -(N : ℤ) ≤ z → z ≤ N → (reachOf N m i).1 ≤ z → z ≤ (reachOf N m i).2 + 1 →
      h z = g z) {y : ℤ} (hy : (reachOf N m i).1 < y ∧ y ≤ (reachOf N m i).2) :
    (boxRule N m a b p q k).move i h y = (boxRule N m a b p q k).move i g y := by
  rcases i with ((z | z) | (s | s) | w)
  · change ∀ v : ℤ, -(N : ℤ) ≤ v → v ≤ N → z.1 - 1 ≤ v → v ≤ z.1 + 1 → h v = g v at e
    change z.1 - 1 < y ∧ y ≤ z.1 at hy
    have hz := Finset.mem_Ioo.1 z.2
    obtain rfl : y = z.1 := by omega
    change h.up z.1 z.1 = g.up z.1 z.1
    have e0 := e z.1 (by omega) (by omega) (by omega) (by omega)
    have h1 : h.Valley z.1 ↔ g.Valley z.1 := by
      unfold Front.Valley
      rw [e0, e (z.1 + 1) (by omega) (by omega) (by omega) (by omega),
        e (z.1 - 1) (by omega) (by omega) (by omega) (by omega)]
    rw [Front.up_apply, Front.up_apply, e0]
    exact if_congr (and_congr h1 Iff.rfl) rfl rfl
  · change ∀ v : ℤ, -(N : ℤ) ≤ v → v ≤ N → z.1 - 1 ≤ v → v ≤ z.1 + 1 → h v = g v at e
    change z.1 - 1 < y ∧ y ≤ z.1 at hy
    have hz := Finset.mem_Ioo.1 z.2
    obtain rfl : y = z.1 := by omega
    change h.down z.1 z.1 = g.down z.1 z.1
    have e0 := e z.1 (by omega) (by omega) (by omega) (by omega)
    have h1 : h.Peak z.1 ↔ g.Peak z.1 := by
      unfold Front.Peak
      rw [e0, e (z.1 + 1) (by omega) (by omega) (by omega) (by omega),
        e (z.1 - 1) (by omega) (by omega) (by omega) (by omega)]
    rw [Front.down_apply, Front.down_apply, e0]
    exact if_congr (and_congr h1 Iff.rfl) rfl rfl
  · change ∀ v : ℤ, -(N : ℤ) ≤ v → v ≤ N → -(N : ℤ) - 1 ≤ v → v ≤ -(N : ℤ) + 1 → h v = g v at e
    change -(N : ℤ) - 1 < y ∧ y ≤ -(N : ℤ) at hy
    obtain rfl : y = -(N : ℤ) := by omega
    change Front.liftLeft (-(N : ℤ)) _ h (-(N : ℤ)) = Front.liftLeft (-(N : ℤ)) _ g (-(N : ℤ))
    rw [Front.liftLeft_apply, Front.liftLeft_apply,
      e (-(N : ℤ)) (by omega) (by omega) (by omega) (by omega),
      e (-(N : ℤ) + 1) (by omega) (by omega) (by omega) (by omega)]
  · change ∀ v : ℤ, -(N : ℤ) ≤ v → v ≤ N → (N : ℤ) - 1 ≤ v → v ≤ (N : ℤ) + 1 → h v = g v at e
    change (N : ℤ) - 1 < y ∧ y ≤ (N : ℤ) at hy
    obtain rfl : y = (N : ℤ) := by omega
    change Front.liftRight (N : ℤ) _ h (N : ℤ) = Front.liftRight (N : ℤ) _ g (N : ℤ)
    rw [Front.liftRight_apply, Front.liftRight_apply,
      e (N : ℤ) (by omega) (by omega) (by omega) (by omega),
      e ((N : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)]
  · change ∀ v : ℤ, -(N : ℤ) ≤ v → v ≤ N → w.1.1 ≤ v → v ≤ w.1.1 + m + 1 → h v = g v at e
    change w.1.1 < y ∧ y ≤ w.1.1 + m at hy
    have hw := place_bounds hN w.1
    have h1 : h.ups m w.1.1 = g.ups m w.1.1 :=
      ups_congr fun z h1 h2 ↦ e z (by omega) (by omega) h1 h2
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, y = w.1.1 + r := ⟨(y - w.1.1).toNat, by omega⟩
    have hr : r ≤ m + 1 := by omega
    change h.redraw w.1.1 w.2 (w.1.1 + r) = g.redraw w.1.1 w.2 (w.1.1 + r)
    rw [Front.redraw_apply, Front.redraw_apply, Front.redrawn_inside _ _ _ hr,
      Front.redrawn_inside _ _ _ hr, h1, e w.1.1 (by omega) (by omega) le_rfl (by omega)]

theorem isLocal_box (hN : 0 < N) (hm : 0 < m) (a b : ℝ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) : IsLocal (Near (N := N)) height (tidyRule N m hN a b p q k) (support N m) where
  nonneg := boxRule_nonneg hp hq hk
  nonempty i := by
    have h1 := reachOf_bounds hN hm i
    exact ⟨⟨(reachOf N m i).2, Finset.mem_Icc.2 (by omega)⟩, mem_support.2 ⟨h1.2.1, le_rfl⟩⟩
  conn i S := by
    rintro ⟨x, hx, hxS⟩ hS
    exact sites_subset hx hxS hS
  off i h y hy := move_off a b p q k i h.1 (site_bounds y) fun h1 ↦ hy (mem_support.2 h1)
  loc i h g e y hy := by
    have h1 := reachOf_bounds hN hm i
    refine move_loc hN a b p q k i (fun z hz1 hz2 hz3 hz4 ↦ ?_) (mem_support.1 hy)
    refine e ⟨z, Finset.mem_Icc.2 ⟨hz1, hz2⟩⟩ ?_
    by_cases h2 : (reachOf N m i).1 < z ∧ z ≤ (reachOf N m i).2
    · exact Or.inl (mem_support.2 h2)
    · refine Or.inr ?_
      by_cases h3 : z ≤ (reachOf N m i).1
      · refine ⟨⟨z + 1, Finset.mem_Icc.2 (by omega)⟩, mem_support.2 ?_, Or.inr ?_⟩
        · change (reachOf N m i).1 < z + 1 ∧ z + 1 ≤ (reachOf N m i).2
          omega
        · change z = z + 1 - 1
          omega
      · refine ⟨⟨z - 1, Finset.mem_Icc.2 (by omega)⟩, mem_support.2 ?_, Or.inl ?_⟩
        · change (reachOf N m i).1 < z - 1 ∧ z - 1 ≤ (reachOf N m i).2
          omega
        · change z = z - 1 + 1
          omega
  mono i h g e y := by
    have h1 : h.1 ≤ g.1 := h.2.le_of_box g.2 fun x h1 h2 ↦ e ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩⟩
    exact Front.le_iff.1 (boxRule_mono (a := a) (b := b) (p := p) (q := q) (k := k) i h1) y.1
  shift i h g e y := by
    have h1 : g.1 = h.1.shift 1 := g.2.eq_of_box (h.2.shift 1) fun x h1 h2 ↦ by
      rw [Front.shift_apply, mul_one]
      exact e ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩⟩
    change (boxRule N m a b p q k).move i g.1 y.1 = (boxRule N m a b p q k).move i h.1 y.1 + 2
    rw [h1, boxRule_shift, Front.shift_apply, mul_one]

end Compare

end FiniteRangeExclusion.Growth

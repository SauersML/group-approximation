/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Words

/-!
# Configurations

A configuration is a function `c : F → ℤ/2`. It is *good* if for each level `Y` and each `g` the sum
`c (g · pt Y i) + ∑_{x ∈ A} c (g x)` is the same for all `i = (A, w)` in `Y`.

`exists_conf`: for each level `Y₀` there is a good configuration for which this common value is `1`
at `Y₀` and `g = 1`, and which vanishes at every point that cannot be reached from the far points of
`Y₀` by the steps `Step`. It is found by recursion on the length. The point is that an element `h`
can be `g · pt Y i` with little cancellation in at most one way (`Outw.unique`), and that among the
products `g · pt Y k`, `k ∈ Y`, at most one has much cancellation (`Inw.unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

/-- The sum of `c` over the translate `g A`. -/
def val (c : F → ZMod 2) (g : F) (A : Finset F) : ZMod 2 := ∑ x ∈ A, c (g * x)

lemma val_congr {f c : F → ZMod 2} {g : F} {A : Finset F} (h : ∀ x ∈ A, f (g * x) = c (g * x)) :
    val f g A = val c g A := Finset.sum_congr rfl h

/-- For each level and each place, the relations of the level hold there. -/
def Good (c : F → ZMod 2) : Prop :=
  ∀ (Y : Level) (g : F), ∀ i ∈ Y, ∀ k ∈ Y,
    c (g * pt Y i) + val c g i.1 = c (g * pt Y k) + val c g k.1

lemma Good.shift {c : F → ZMod 2} (h : Good c) (g : F) : Good fun x => c (g * x) := by
  intro Y g' i hi k hk
  have h1 := h Y (g * g') i hi k hk
  simpa only [val, mul_assoc] using h1

/-- `h = g · pt Y i` with little cancellation. -/
def Outw (Y : Level) (i : Idx) (h : F) : Prop :=
  i ∈ Y ∧ canc (h * (pt Y i)⁻¹) (pt Y i) < scale Y

/-- There is much cancellation in `g · pt Y k`. -/
def Inw (Y : Level) (k : Idx) (g : F) : Prop := k ∈ Y ∧ scale Y ≤ canc g (pt Y k)

lemma canc_add_rad_lt {Y : Level} {i k : Idx} {g : F} (hi : i ∈ Y) (hk : Inw Y k g)
    (hik : i ≠ k) : canc g (pt Y i) + rad Y < scale Y := by
  have h3 := gp_pt_pt_lt hi hk.1 hik
  have h4 := min_gp_le (pt Y i) g⁻¹ (pt Y k)
  have h5 : canc g (pt Y i) = gp (pt Y i) g⁻¹ := gp_comm _ _
  have h6 : scale Y ≤ gp g⁻¹ (pt Y k) := hk.2
  omega

lemma Inw.unique {Y : Level} {i k : Idx} {g : F} (h1 : Inw Y i g) (h2 : Inw Y k g) : i = k := by
  by_contra hik
  have h3 := canc_add_rad_lt h1.1 h2 hik
  have h4 := h1.2
  omega

lemma Outw.norm_lt {Y : Level} {i : Idx} {h : F} (h1 : Outw Y i h) :
    (pt Y i).norm < gp h⁻¹ (pt Y i)⁻¹ + scale Y := by
  have h2 := gp_inv_add_canc (h * (pt Y i)⁻¹) (pt Y i)
  rw [inv_mul_cancel_right] at h2
  have h3 := h1.2
  omega

lemma Outw.unique {Y Y' : Level} {i k : Idx} {h : F} (h1 : Outw Y i h) (h2 : Outw Y' k h) :
    (Y, i) = (Y', k) := by
  by_contra hne
  have h3 := gp_inv_pt_le hne
  have h4 := min_gp_le (pt Y i)⁻¹ h⁻¹ (pt Y' k)⁻¹
  have h5 := h1.norm_lt
  have h6 := h2.norm_lt
  rw [gp_comm] at h5
  have h7 := norm_pt h1.1
  have h8 := norm_pt h2.1
  have h9 := ten_mul_scale_le Y
  have h10 := ten_mul_scale_le Y'
  have h11 := gap_le h1.1
  have h12 := gap_le h2.1
  omega

/-- The relation between a point `h'` and a point `h` whose value was computed from that of `h'`. -/
def Step (h' h : F) : Prop :=
  ∃ Y : Level, h'.norm ≤ gp h' h + 2 * scale Y ∧ h'.norm + len Y ≤ h.norm + 3 * scale Y

lemma step_lamp {Y : Level} {i : Idx} {g x : F} (hi : i ∈ Y) (hc : canc g (pt Y i) < scale Y)
    (hx : x.norm ≤ rad Y) :
    Step (g * x) (g * pt Y i) ∧ (g * x).norm < (g * pt Y i).norm := by
  have h1 := norm_mul g (pt Y i)
  have h2 := norm_mul' g (pt Y i)
  have h3 := norm_mul g x
  have h4 := norm_mul' g x
  have h5 : canc g x ≤ x.norm := gp_le_right _ _
  have h6 := min_gp_le (g * x) g (g * pt Y i)
  rw [gp_comm (g * x) g] at h6
  have h7 := norm_pt hi
  have h8 := rad_lt_gap Y i
  have h9 := gap_le hi
  have h10 := ten_mul_scale_le Y
  refine ⟨⟨Y, ?_, ?_⟩, ?_⟩ <;> omega

lemma inward_lt {Y : Level} {i k : Idx} {g : F} (hi : i ∈ Y) (hk : Inw Y k g) (hik : i ≠ k) :
    (g * pt Y k).norm < (g * pt Y i).norm := by
  have h1 := norm_mul g (pt Y i)
  have h2 := norm_mul g (pt Y k)
  have h3 := canc_add_rad_lt hi hk hik
  have h4 := hk.2
  have h5 := norm_pt hi
  have h6 := norm_pt hk.1
  have h7 := norm_le_rad hk.1
  omega

lemma step_inward {Y Y' : Level} {i k m : Idx} {g : F} (hi : i ∈ Y) (hk : Inw Y k g)
    (hc : canc g (pt Y i) < scale Y) (hm : Outw Y' m (g * pt Y k)) :
    Step (g * pt Y k) (g * pt Y i) := by
  have hne : (Y, k) ≠ (Y', m) := by
    intro e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e1' : Y = Y' := e1
    have e2' : k = m := e2
    rw [← e1', ← e2'] at hm
    have h1 := hm.2
    rw [mul_inv_cancel_right] at h1
    exact absurd hk.2 (not_le.2 h1)
  have h3 := gp_inv_pt_le hne
  have h4 := min_gp_le (pt Y k)⁻¹ (g * pt Y k)⁻¹ (pt Y' m)⁻¹
  have h5 := gp_inv_add_canc g (pt Y k)
  rw [gp_comm] at h5
  have h6 := hm.norm_lt
  have h7 := norm_pt hk.1
  have h8 := norm_pt hm.1
  have h9 := ten_mul_scale_le Y
  have h10 := ten_mul_scale_le Y'
  have h11 := gap_le hk.1
  have h12 := gap_le hm.1
  have h13 := norm_mul g (pt Y k)
  have h14 := norm_mul' g (pt Y k)
  have h15 := norm_mul g (pt Y i)
  have h16 := norm_mul' g (pt Y i)
  have h17 := min_gp_le (g * pt Y k) g (g * pt Y i)
  rw [gp_comm (g * pt Y k) g] at h17
  have h18 := norm_pt hi
  have h19 : (pt Y k).norm < canc g (pt Y k) + scale Y := by omega
  refine ⟨Y, ?_, ?_⟩ <;> omega

/-! ## The recursion -/

/-- A function can be defined by recursion on a size `μ`. -/
lemma exists_recursion {α β : Type*} [Zero β] (μ : α → ℕ) (Ψ : α → (α → β) → β) :
    ∃ c : α → β, ∀ h, c h = Ψ h (fun y => if μ y < μ h then c y else 0) := by
  have wf : WellFounded (fun a b : α => μ a < μ b) := InvImage.wf μ Nat.lt_wfRel.wf
  let Φ : ∀ h, (∀ y, μ y < μ h → β) → β :=
    fun h ih => Ψ h (fun y => if hy : μ y < μ h then ih y hy else 0)
  refine ⟨wf.fix Φ, fun h => ?_⟩
  have e : wf.fix Φ h = Φ h (fun y _ => wf.fix Φ y) := wf.fix_eq Φ h
  have e2 : (fun y => if _hy : μ y < μ h then wf.fix Φ y else 0) =
      (fun y => if μ y < μ h then wf.fix Φ y else 0) := by
    funext y
    exact dite_eq_ite
  calc wf.fix Φ h = Φ h (fun y _ => wf.fix Φ y) := e
    _ = Ψ h (fun y => if _hy : μ y < μ h then wf.fix Φ y else 0) := rfl
    _ = _ := by rw [e2]

section Recursion

variable {ξ : Level → F → ZMod 2} {f : F → ZMod 2} {Y : Level} {i k : Idx} {g h : F}

open Classical in
/-- The common value of the level `Y` at the place `g`: it is read off at the point with much
cancellation if there is one, and it is `ξ Y g` otherwise. -/
noncomputable def common (ξ : Level → F → ZMod 2) (f : F → ZMod 2) (Y : Level) (g : F) : ZMod 2 :=
  if h : ∃ k, Inw Y k g then f (g * pt Y h.choose) + val f g h.choose.1 else ξ Y g

lemma common_of_inw (hk : Inw Y k g) : common ξ f Y g = f (g * pt Y k) + val f g k.1 := by
  have h : ∃ k, Inw Y k g := ⟨k, hk⟩
  have e : h.choose = k := h.choose_spec.unique hk
  rw [common, dif_pos h, e]

lemma common_of_not (h : ¬ ∃ k, Inw Y k g) : common ξ f Y g = ξ Y g := by
  rw [common, dif_neg h]

open Classical in
/-- The value at `h`, computed from the values `f` at shorter elements. -/
noncomputable def recStep (ξ : Level → F → ZMod 2) (h : F) (f : F → ZMod 2) : ZMod 2 :=
  if hz : ∃ z : Level × Idx, Outw z.1 z.2 h then
    common ξ f hz.choose.1 (h * (pt hz.choose.1 hz.choose.2)⁻¹) +
      val f (h * (pt hz.choose.1 hz.choose.2)⁻¹) hz.choose.2.1
  else 0

lemma recStep_of_outw (ho : Outw Y i h) : recStep ξ h f =
    common ξ f Y (h * (pt Y i)⁻¹) + val f (h * (pt Y i)⁻¹) i.1 := by
  have hz : ∃ z : Level × Idx, Outw z.1 z.2 h := ⟨(Y, i), ho⟩
  have e : hz.choose = (Y, i) := hz.choose_spec.unique ho
  rw [recStep, dif_pos hz, e]

lemma exists_solution (ξ : Level → F → ZMod 2) : ∃ c : F → ZMod 2,
    (∀ (Y : Level) (i : Idx) (g : F), i ∈ Y → canc g (pt Y i) < scale Y →
      c (g * pt Y i) = common ξ c Y g + val c g i.1) ∧
    ∀ h, (¬ ∃ z : Level × Idx, Outw z.1 z.2 h) → c h = 0 := by
  obtain ⟨c, hc⟩ := exists_recursion FreeGroup.norm (recStep ξ)
  refine ⟨c, fun Y i g hi hcanc => ?_, fun h hz => ?_⟩
  · have ho : Outw Y i (g * pt Y i) := ⟨hi, by rwa [mul_inv_cancel_right]⟩
    have hlamp : ∀ k ∈ Y,
        val (fun y => if y.norm < (g * pt Y i).norm then c y else 0) g k.1 = val c g k.1 :=
      fun k hk => val_congr fun x hx =>
        if_pos (step_lamp hi hcanc (norm_le_rad_of_mem hk hx)).2
    rw [hc (g * pt Y i), recStep_of_outw ho, mul_inv_cancel_right, hlamp i hi]
    by_cases h2 : ∃ k, Inw Y k g
    · obtain ⟨k, hk⟩ := h2
      have hik : i ≠ k := by
        intro e
        rw [← e] at hk
        exact absurd hk.2 (not_le.2 hcanc)
      rw [common_of_inw hk, common_of_inw hk, hlamp k hk.1, if_pos (inward_lt hi hk hik)]
    · rw [common_of_not h2, common_of_not h2]
  · rw [hc h, recStep, dif_neg hz]

end Recursion

/-- For each level `Y₀` there is a good configuration with value `1` at `Y₀`, which vanishes at all
points that cannot be reached by steps from the far points of `Y₀`. -/
theorem exists_conf (Y₀ : Level) : ∃ c : F → ZMod 2, Good c ∧
    (∀ i ∈ Y₀, c (pt Y₀ i) + val c 1 i.1 = 1) ∧
    ∀ P : F → Prop, (∀ i ∈ Y₀, P (pt Y₀ i)) → (∀ h' h, Step h' h → P h' → P h) →
      ∀ h, c h ≠ 0 → P h := by
  classical
  obtain ⟨c, hmain, hzero⟩ := exists_solution fun Y g => if Y = Y₀ ∧ g = 1 then 1 else 0
  have hcommon : ∀ (Y : Level) (g : F), ∀ i ∈ Y, c (g * pt Y i) + val c g i.1 =
      common (fun Y g => if Y = Y₀ ∧ g = 1 then 1 else 0) c Y g := by
    intro Y g i hi
    rcases lt_or_ge (canc g (pt Y i)) (scale Y) with h | h
    · rw [hmain Y i g hi h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · exact (common_of_inw ⟨hi, h⟩).symm
  refine ⟨c, fun Y g i hi k hk => (hcommon Y g i hi).trans (hcommon Y g k hk).symm, ?_, ?_⟩
  · intro i hi
    have h1 : ¬ ∃ k, Inw Y₀ k 1 := by
      rintro ⟨k, hk⟩
      have h2 := hk.2
      rw [canc_one_left, scale] at h2
      omega
    have h3 := hcommon Y₀ 1 i hi
    rw [common_of_not h1, one_mul] at h3
    rw [h3]
    exact if_pos ⟨rfl, rfl⟩
  · intro P h0 hstep
    have key : ∀ n : ℕ, ∀ h : F, h.norm < n → c h ≠ 0 → P h := by
      intro n
      induction n with
      | zero => exact fun h hn => absurd hn (Nat.not_lt_zero _)
      | succ n ih =>
        intro h hn hch
        by_cases hz : ∃ z : Level × Idx, Outw z.1 z.2 h
        swap
        · exact absurd (hzero h hz) hch
        obtain ⟨⟨Y, i⟩, hi, hcanc⟩ := hz
        replace hi : i ∈ Y := hi
        replace hcanc : canc (h * (pt Y i)⁻¹) (pt Y i) < scale Y := hcanc
        obtain ⟨g, rfl⟩ : ∃ g, h = g * pt Y i :=
          ⟨h * (pt Y i)⁻¹, (inv_mul_cancel_right _ _).symm⟩
        rw [mul_inv_cancel_right] at hcanc
        rw [hmain Y i g hi hcanc] at hch
        have hv : ∀ k ∈ Y, val c g k.1 ≠ 0 → P (g * pt Y i) := by
          intro k hk hk0
          obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk0
          have hs := step_lamp hi hcanc (norm_le_rad_of_mem hk hx)
          exact hstep _ _ hs.1 (ih _ (by have h9 := hs.2; omega) hx0)
        by_cases h1 : val c g i.1 = 0
        swap
        · exact hv i hi h1
        rw [h1, add_zero] at hch
        by_cases h2 : ∃ k, Inw Y k g
        · obtain ⟨k, hk⟩ := h2
          rw [common_of_inw hk] at hch
          by_cases h3 : val c g k.1 = 0
          swap
          · exact hv k hk.1 h3
          rw [h3, add_zero] at hch
          have h4 : ∃ z : Level × Idx, Outw z.1 z.2 (g * pt Y k) := by
            by_contra h4
            exact hch (hzero _ h4)
          obtain ⟨⟨Y', m⟩, hm⟩ := h4
          have hik : i ≠ k := by
            intro e
            rw [← e] at hk
            exact absurd hk.2 (not_le.2 hcanc)
          exact hstep _ _ (step_inward hi hk hcanc hm)
            (ih _ (by have h9 := inward_lt hi hk hik; omega) hch)
        · rw [common_of_not h2] at hch
          have h5 : Y = Y₀ ∧ g = 1 := by
            by_contra h5
            exact hch (if_neg h5)
          have h6 := h0 i (h5.1 ▸ hi)
          rw [h5.2, one_mul, h5.1]
          exact h6
    exact fun h => key (h.norm + 1) h (Nat.lt_succ_self _)

end NeverBoundedRetreatDepth

import Mathlib
import GroupApproximation.Ising.Compare
import GroupApproximation.Ising.InterfaceWeight
import GroupApproximation.Ising.TypicalCells
import GroupApproximation.Ising.Frame.Surface

/-!
# How much probability is lost on the way when a group is removed

Let `U` be an interface, and let `W` be a configuration that arises from it by vertical shifts away
from the cells of a finite set `Q`.  If `W` has at most `m` plaquettes more than `U`, then the
probability of `U` is at most `exp (c * β * (m + loss))` times the probability of `W`.  Here `loss`
adds up how much of `U` is seen from `Q`, and `c` depends on the dimension only.

This is used for the condition `mass` of `Frame.LabelledPaths`.  Each configuration on the way is
compared with the beginning of the path or of its part, not with the one before.

* `massOf_le_of_log`: from the number of plaquettes and the partition functions to the
  probabilities.
* `loss_le_of_shifted`: the loss of `W` is bounded by the loss of `U` and by `m`.  Away from `Q` the
  plaquettes of `W` are those of `U`, shifted.  Over `Q` nothing is known about them but their
  number.
* `exists_massOf_le_of_shifted`: the comparison of the probabilities.
* `exists_massOf_le`: the same for the flat boundary condition and a region of the cylinder.
* `exists_massOf_le_from`: the same for a path in two parts, measured from the beginning of the
  second part.
* `loss_le_sum`: the loss, sorted by cells.  In `Ising/PathLoss` it is bounded for typical
  interfaces.
-/

set_option autoImplicit false

namespace ColdIsing.PathMass

open Contours Bubbles Compare
open TrueLaw (contourWeight single_bounds)

/-! ## 1. From the partition functions to the probabilities -/

section Mass

variable {d : ℕ} {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

open scoped Classical in
/-- If `W` has at most `m` plaquettes more than `U`, and the logarithm of the partition function of
the contours far from it is smaller by at most `E`, then `W` is not much less likely than `U`. -/
theorem massOf_le_of_log (hd : 2 ≤ d) (hβ : 0 ≤ β) (hΛ : Escapes η Λ) {U W : Finset (Site d)}
    {m E : ℝ} (hcost : (cost η Λ W : ℝ) ≤ cost η Λ U + m)
    (hlog : Real.log (PolymerGas.Z Touch (contourWeight β)
          ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ)) ≤
        Real.log (PolymerGas.Z Touch (contourWeight β)
          ((contours Λ).filter fun Γ ↦ Far (bd (spins η W)) Γ)) + E) :
    massOf β η Λ U ≤ Real.exp (β * m + E) * massOf β η Λ W := by
  have hU := InterfaceWeight.Z_pos (β := β)
    ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ)
  have hW := InterfaceWeight.Z_pos (β := β)
    ((contours Λ).filter fun Γ ↦ Far (bd (spins η W)) Γ)
  have h₁ := InterfaceWeight.massOf_eq (β := β) hd hΛ U
  have h₂ := InterfaceWeight.massOf_eq (β := β) hd hΛ W
  have hT : 0 < ∑ V ∈ Λ.powerset, Real.exp (-β * cost η Λ V) := partition_pos
  obtain ⟨z, hz⟩ : ∃ z, z = PolymerGas.Z Touch (contourWeight β)
    ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = PolymerGas.Z Touch (contourWeight β)
    ((contours Λ).filter fun Γ ↦ Far (bd (spins η W)) Γ) := ⟨_, rfl⟩
  rw [← hz] at hU h₁
  rw [← hz'] at hW h₂
  rw [← hz, ← hz'] at hlog
  have h₃ : Real.exp (-β * cost η Λ U) * z ≤
      Real.exp (β * m + E) * (Real.exp (-β * cost η Λ W) * z') := by
    calc Real.exp (-β * cost η Λ U) * z
        = Real.exp (-β * cost η Λ U + Real.log z) := by
          rw [Real.exp_add, Real.exp_log hU]
      _ ≤ Real.exp (β * m + E + (-β * cost η Λ W + Real.log z')) := by
          refine Real.exp_le_exp.2 ?_
          have h := mul_le_mul_of_nonneg_left hcost hβ
          linarith
      _ = Real.exp (β * m + E) * (Real.exp (-β * cost η Λ W) * z') := by
          rw [Real.exp_add (β * m + E) _, Real.exp_add (-β * (cost η Λ W : ℝ)) _,
            Real.exp_log hW]
  rw [h₁, h₂, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₃ hT.le

/-- The visible plaquettes are those that count for the cost, and some that do not depend on the
configuration in `Λ`. -/
theorem card_visible (hd : 2 ≤ d) {U : Finset (Site d)} (hU : U ⊆ Λ) :
    (visible Λ (spins η U)).card = cost η Λ U +
      (((touching Λ).biUnion near \ touching Λ).filter fun p ↦ bd η p ≠ 0).card := by
  unfold cost
  refine Eq.trans (congrArg Finset.card (Finset.ext fun b ↦ ?_))
    (Finset.card_union_eq_card_add_card.2 ?_)
  · change b ∈ ((touching Λ).biUnion near).filter (fun p ↦ bd (spins η U) p ≠ 0) ↔ _
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_sdiff]
    by_cases hb : b ∈ touching Λ
    · have hb' : b ∈ (touching Λ).biUnion near := Finset.mem_biUnion.2 ⟨b, hb, near_refl hd b⟩
      exact ⟨fun h ↦ Or.inl ⟨hb, h.2⟩,
        fun h ↦ ⟨hb', h.elim (fun h' ↦ h'.2) fun h' ↦ absurd hb h'.1.2⟩⟩
    · have h₁ : b ∉ bdry U := fun h ↦
        hb (mem_touching.2 ((mem_or_mem h).imp (fun h' ↦ hU h') fun h' ↦ hU h'))
      have h₂ : bd (spins η U) b = bd η b := by
        rw [bd_spins, ind_of_notMem h₁, add_zero]
      rw [h₂]
      refine ⟨fun h ↦ Or.inr ⟨⟨h.1, hb⟩, h.2⟩, fun h ↦ ?_⟩
      have h' := h.resolve_left fun h' ↦ hb h'.1
      exact ⟨h'.1.1, h'.2⟩
  · exact Finset.disjoint_left.2 fun b hb hb' ↦
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hb').1).2 (Finset.mem_filter.1 hb).1

end Mass

/-! ## 2. The loss of the shifted surface -/

section Shift

variable {D : ℕ} {Λ : Finset (Site (D + 1))} {β : ℝ} {Q : Finset (Site D)} {g : Site D → ℤ}
  {τ₀ τ : Site (D + 1) → ZMod 2} {B : Set (Site D)} {ℓ r s T : ℤ}

theorem tail_slide (g : Site D → ℤ) (b : Bond (D + 1)) :
    Fin.tail (slide g b).1 = Fin.tail b.1 :=
  tail_vert _ _

/-- Away from `Q` a visible plaquette of `τ₀` becomes, shifted, a visible plaquette of `τ`. -/
theorem slide_visible (hD : 1 ≤ D) (h : Shifted (↑Q) g τ₀ τ) (hΛB : ∀ x ∈ Λ, Fin.tail x ∈ B)
    (hBΛ : ∀ x : Site (D + 1), Fin.tail x ∈ B → |x 0 - ℓ| ≤ r → x ∈ Λ) (hg : ∀ v, |g v| ≤ T)
    (hs : ∀ p ∈ visible Λ τ₀, |p.1 0 - ℓ| ≤ s) (hr : s + T + 1 ≤ r) {p : Bond (D + 1)}
    (hp : p ∈ visible Λ τ₀) (hpQ : Fin.tail p.1 ∉ Q) : slide g p ∈ visible Λ τ := by
  have hp' := Finset.mem_filter.1 hp
  obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.1 hp'.1
  obtain ⟨w, hw⟩ : ∃ w : Site (D + 1), w = Pi.single 0 (g (Fin.tail p.1)) := ⟨_, rfl⟩
  have hsl : slide g p = translate w p := congrArg (fun w ↦ translate w p) hw.symm
  have h₁ : bd τ (translate w p) = bd τ₀ p := by
    rw [hw]
    exact h.bd_eq (fun h' ↦ hpQ (Finset.mem_coe.1 h')) (near_refl (by omega) p)
  have hp₀ := abs_le.1 (hs p hp)
  have hT := abs_le.1 (hg (Fin.tail p.1))
  -- a site of `Λ` beside `p` stays in `Λ`
  have hmove : ∀ x ∈ Λ, |x 0 - p.1 0| ≤ 1 → x + w ∈ Λ := by
    intro x hx hxp
    have h₂ := abs_le.1 hxp
    have h₃ : (x + w) 0 = x 0 + g (Fin.tail p.1) := by
      rw [hw]
      exact add_single_same x 0 _
    refine hBΛ (x + w) ?_ ?_
    · rw [hw, tail_vert]
      exact hΛB x hx
    · rw [h₃, abs_le]
      constructor <;> omega
  have h₄ := beside_near (near_symm a p hpa) 0
  have ha' : translate w a ∈ touching Λ := by
    refine mem_touching.2 ((mem_touching.1 ha).imp (fun hx ↦ hmove _ hx h₄.1) fun hx ↦ ?_)
    have h₅ := hmove _ hx h₄.2
    have e : a.1 + w + (Pi.single a.2 1 : Site (D + 1)) =
        a.1 + (Pi.single a.2 1 : Site (D + 1)) + w := add_right_comm _ _ _
    change a.1 + w + (Pi.single a.2 1 : Site (D + 1)) ∈ Λ
    rw [e]
    exact h₅
  rw [hsl]
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, ha', translate_near w hpa⟩, ?_⟩
  rw [h₁]
  exact hp'.2

/-- **Away from `Q` the visible plaquettes of `τ` are those of `τ₀`, shifted.** -/
theorem visible_out (hD : 1 ≤ D) (h : Shifted (↑Q) g τ₀ τ) (hΛB : ∀ x ∈ Λ, Fin.tail x ∈ B)
    (hBΛ : ∀ x : Site (D + 1), Fin.tail x ∈ B → |x 0 - ℓ| ≤ r → x ∈ Λ) (hg : ∀ v, |g v| ≤ T)
    (hs₀ : ∀ p ∈ visible Λ τ₀, |p.1 0 - ℓ| ≤ s) (hs : ∀ p ∈ visible Λ τ, |p.1 0 - ℓ| ≤ s)
    (hr : s + T + 1 ≤ r) :
    (visible Λ τ).filter (fun p ↦ Fin.tail p.1 ∉ Q) =
      ((visible Λ τ₀).filter fun p ↦ Fin.tail p.1 ∉ Q).image (slide g) := by
  refine Finset.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hp' := Finset.mem_filter.1 hp
    have hg' : ∀ v, |(-g) v| ≤ T := fun v ↦ by
      rw [Pi.neg_apply, abs_neg]
      exact hg v
    have h₁ := slide_visible hD h.symm hΛB hBΛ hg' hs hr hp'.1 hp'.2
    have h₂ : slide g (slide (-g) p) = p := by
      have h₃ := slide_neg (-g) p
      rwa [neg_neg] at h₃
    have h₃ : Fin.tail (slide (-g) p).1 ∉ Q := by
      rw [tail_slide]
      exact hp'.2
    exact Finset.mem_image.2 ⟨slide (-g) p, Finset.mem_filter.2 ⟨h₁, h₃⟩, h₂⟩
  · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hp
    have hq' := Finset.mem_filter.1 hq
    have h₃ : Fin.tail (slide g q).1 ∉ Q := by
      rw [tail_slide]
      exact hq'.2
    rw [← e]
    exact Finset.mem_filter.2 ⟨slide_visible hD h hΛB hBΛ hg hs₀ hr hq'.1 hq'.2, h₃⟩

theorem exp_dist_le (hβ : 4 ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-β / 4 * t) ≤ Real.exp (-t) := by
  refine Real.exp_le_exp.2 ?_
  have h := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ β / 4) ht
  linarith

/-- The bookkeeping for `loss_le_of_shifted`: `I` and `O` belong to the plaquettes over `Q` and to
the others, and `N` is the number of those over `Q`. -/
theorem split_le {A I N O I₀ m : ℝ} (h₁ : I ≤ (A + 1) * N) (h₂ : N ≤ I₀ + m) (hA : 0 ≤ A)
    (hO : 0 ≤ O) : I + O ≤ (A + 1) * (I₀ + O + m) := by
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ A + 1)
  have h₄ := mul_nonneg hA hO
  linarith

/-- **The loss of the shifted surface.**  If `τ` has at most `m` visible plaquettes more than `τ₀`,
its loss is bounded by that of `τ₀` and by `m`. -/
theorem loss_le_of_shifted (hD : 1 ≤ D) (hβ : 4 ≤ β) {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ u : Site D, ∑ q ∈ Q, Real.exp (-dist u q) ≤ A) (h : Shifted (↑Q) g τ₀ τ)
    (hΛB : ∀ x ∈ Λ, Fin.tail x ∈ B)
    (hBΛ : ∀ x : Site (D + 1), Fin.tail x ∈ B → |x 0 - ℓ| ≤ r → x ∈ Λ) (hg : ∀ v, |g v| ≤ T)
    (hs₀ : ∀ p ∈ visible Λ τ₀, |p.1 0 - ℓ| ≤ s) (hs : ∀ p ∈ visible Λ τ, |p.1 0 - ℓ| ≤ s)
    (hr : s + T + 1 ≤ r) {m : ℝ}
    (hcard : ((visible Λ τ).card : ℝ) ≤ (visible Λ τ₀).card + m) (n : ℕ) :
    loss β Q n (visible Λ τ) ≤ (A + 1) * (loss β Q n (visible Λ τ₀) + m) := by
  obtain ⟨w, hw⟩ : ∃ w : Site D → ℝ, ∀ u, w u =
      ∑ q ∈ Q, Real.exp (-β / 4 * dist u q) + Real.exp (-β / 4 * n) := ⟨_, fun _ ↦ rfl⟩
  have hw₀ : ∀ u, 0 ≤ w u := fun u ↦ by
    rw [hw]
    exact add_nonneg (Finset.sum_nonneg fun q _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hw₁ : ∀ u, w u ≤ A + 1 := fun u ↦ by
    rw [hw]
    refine add_le_add ((Finset.sum_le_sum fun q _ ↦ exp_dist_le hβ dist_nonneg).trans (hA u)) ?_
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.2 ?_
    have h₁ := mul_nonneg (by linarith : 0 ≤ β / 4) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hw₂ : ∀ u ∈ Q, 1 ≤ w u := fun u hu ↦ by
    have h₁ : Real.exp (-β / 4 * dist u u) ≤ ∑ q ∈ Q, Real.exp (-β / 4 * dist u q) :=
      Finset.single_le_sum (f := fun q ↦ Real.exp (-β / 4 * dist u q))
        (fun q _ ↦ (Real.exp_pos _).le) hu
    rw [dist_self, mul_zero, Real.exp_zero] at h₁
    have h₂ := (Real.exp_pos (-β / 4 * n)).le
    rw [hw]
    linarith
  have hloss : ∀ P : Finset (Bond (D + 1)), loss β Q n P = ∑ p ∈ P, w (Fin.tail p.1) :=
    fun P ↦ Finset.sum_congr rfl fun p _ ↦ (hw _).symm
  have hsplit : ∀ (P : Finset (Bond (D + 1))) (f : Bond (D + 1) → ℝ), ∑ p ∈ P, f p =
      ∑ p ∈ P.filter (fun p ↦ Fin.tail p.1 ∈ Q), f p +
        ∑ p ∈ P.filter (fun p ↦ Fin.tail p.1 ∉ Q), f p :=
    fun P f ↦ (Finset.sum_filter_add_sum_filter_not P _ f).symm
  have hone : ∀ P : Finset (Bond (D + 1)), (P.card : ℝ) =
      ∑ p ∈ P.filter (fun p ↦ Fin.tail p.1 ∈ Q), (1 : ℝ) +
        ∑ p ∈ P.filter (fun p ↦ Fin.tail p.1 ∉ Q), (1 : ℝ) := by
    intro P
    refine Eq.trans ?_ (hsplit P fun _ ↦ 1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinj : Function.Injective (slide g) := fun a b e ↦ by
    rw [← slide_neg g a, e, slide_neg]
  have hout := visible_out hD h hΛB hBΛ hg hs₀ hs hr
  have hmove : ∀ f : Site D → ℝ,
      ∑ p ∈ (visible Λ τ).filter (fun p ↦ Fin.tail p.1 ∉ Q), f (Fin.tail p.1) =
        ∑ p ∈ (visible Λ τ₀).filter (fun p ↦ Fin.tail p.1 ∉ Q), f (Fin.tail p.1) := by
    intro f
    rw [hout]
    refine (Finset.sum_image hinj.injOn).trans ?_
    exact Finset.sum_congr rfl fun p _ ↦ congrArg f (tail_slide g p)
  have h₁ : ∑ p ∈ (visible Λ τ).filter (fun p ↦ Fin.tail p.1 ∉ Q), (1 : ℝ) =
      ∑ p ∈ (visible Λ τ₀).filter (fun p ↦ Fin.tail p.1 ∉ Q), (1 : ℝ) := hmove fun _ ↦ 1
  have h₂ : ∑ p ∈ (visible Λ τ).filter (fun p ↦ Fin.tail p.1 ∈ Q), w (Fin.tail p.1) ≤
      (A + 1) * ∑ p ∈ (visible Λ τ).filter (fun p ↦ Fin.tail p.1 ∈ Q), (1 : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ by
      rw [mul_one]
      exact hw₁ _
  have h₃ : ∑ p ∈ (visible Λ τ₀).filter (fun p ↦ Fin.tail p.1 ∈ Q), (1 : ℝ) ≤
      ∑ p ∈ (visible Λ τ₀).filter (fun p ↦ Fin.tail p.1 ∈ Q), w (Fin.tail p.1) :=
    Finset.sum_le_sum fun p hp ↦ hw₂ _ (Finset.mem_filter.1 hp).2
  have h₄ : 0 ≤ ∑ p ∈ (visible Λ τ₀).filter (fun p ↦ Fin.tail p.1 ∉ Q), w (Fin.tail p.1) :=
    Finset.sum_nonneg fun p _ ↦ hw₀ _
  have h₅ := hone (visible Λ τ)
  have h₆ := hone (visible Λ τ₀)
  rw [hloss, hloss, hsplit (visible Λ τ) fun p ↦ w (Fin.tail p.1),
    hsplit (visible Λ τ₀) fun p ↦ w (Fin.tail p.1), hmove w]
  exact split_le h₂ (by linarith) hA₀ h₄

/-! ## 3. The comparison of the probabilities -/

/-- The arithmetic of the exponent. -/
theorem exponent_le {A b β L L' m : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hβ : 64 * b ≤ β) (hL : 0 ≤ L)
    (hL' : 0 ≤ L') (hm : 0 ≤ m) (h : L' ≤ (A + 1) * (L + m)) :
    β * m + 16 * b * (L + L') ≤ (A + 2) * β * (m + L) := by
  have hβ₀ : 0 ≤ β := by linarith
  have h₁ : L + L' ≤ (A + 2) * (m + L) := by linarith
  have h₂ : 16 * b * (L + L') ≤ β / 4 * ((A + 2) * (m + L)) :=
    mul_le_mul (by linarith) h₁ (add_nonneg hL hL') (by linarith)
  have h₃ : 0 ≤ β * L := mul_nonneg hβ₀ hL
  have h₄ : 0 ≤ β * m := mul_nonneg hβ₀ hm
  have h₅ : 0 ≤ A * (β * L) := mul_nonneg hA h₃
  have h₆ : 0 ≤ A * (β * m) := mul_nonneg hA h₄
  linarith

/-- **The probability on the way.**  Let `W` arise from `U` by vertical shifts away from the cells
of `Q`, by at most `T`, and let it have at most `m` plaquettes more.  Suppose that `Λ` lies over the
set `B` of cells and contains all sites over `B` up to the distance `r` from the level `ℓ`, and that
the visible plaquettes of both are within `s` of this level.  Then `U` is at most
`exp (c * β * (m + loss))` times as likely as `W`, with the loss of `U`, and the loss of `W` is at
most `c * (m + loss)`. -/
theorem exists_massOf_le_of_shifted (hD : 1 ≤ D) : ∃ c : ℝ, 0 < c ∧
    ∀ {β : ℝ} {η : Site (D + 1) → ZMod 2} {Λ U W : Finset (Site (D + 1))} {Q : Finset (Site D)}
      {g : Site D → ℤ} {B : Set (Site D)} {ℓ r s T : ℤ} {n m : ℕ},
      64 * ((D + 1 : ℕ) : ℝ) ≤ β → Escapes η Λ → U ⊆ Λ → W ⊆ Λ →
      Shifted (↑Q) g (spins η U) (spins η W) → (∀ x ∈ Λ, Fin.tail x ∈ B) →
      (∀ x : Site (D + 1), Fin.tail x ∈ B → |x 0 - ℓ| ≤ r → x ∈ Λ) → (∀ v, |g v| ≤ T) →
      (∀ p ∈ visible Λ (spins η U), |p.1 0 - ℓ| ≤ s) →
      (∀ p ∈ visible Λ (spins η W), |p.1 0 - ℓ| ≤ s) → s + T + n ≤ r → s + T + 1 ≤ r →
      cost η Λ W ≤ cost η Λ U + m →
      massOf β η Λ U ≤
          Real.exp (c * β * (m + loss β Q n (visible Λ (spins η U)))) * massOf β η Λ W ∧
        loss β Q n (visible Λ (spins η W)) ≤ c * (m + loss β Q n (visible Λ (spins η U))) := by
  obtain ⟨A, hA₀, hA, _⟩ := Typical.exists_sum_exp_neg_dist_le D
  refine ⟨A + 2, by linarith, ?_⟩
  intro β η Λ U W Q g B ℓ r s T n m hβ hesc hU hW h hΛB hBΛ hg hs₀ hs hn hr hcost
  have hd : 2 ≤ D + 1 := by omega
  have hb : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 D
  have hcard : ((visible Λ (spins η W)).card : ℝ) ≤ (visible Λ (spins η U)).card + m := by
    have h₁ := card_visible (η := η) hd hU
    have h₂ := card_visible (η := η) hd hW
    have h₃ : (visible Λ (spins η W)).card ≤ (visible Λ (spins η U)).card + m := by omega
    exact_mod_cast h₃
  have h₁ := loss_le_of_shifted hD (by linarith : 4 ≤ β) hA₀.le (fun u ↦ hA u Q) h hΛB hBΛ hg hs₀
    hs hr hcard n
  have h₂ := abs_log_sub_slab_le hD hβ h hΛB hBΛ hg hs₀ hs hn
  have hloss : ∀ P : Finset (Bond (D + 1)), 0 ≤ loss β Q n P := fun P ↦
    Finset.sum_nonneg fun p _ ↦
      add_nonneg (Finset.sum_nonneg fun q _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hcost' : (cost η Λ W : ℝ) ≤ cost η Λ U + (m : ℝ) := by exact_mod_cast hcost
  refine ⟨?_, by linarith [hloss (visible Λ (spins η U)), Nat.cast_nonneg (α := ℝ) m]⟩
  refine (massOf_le_of_log (E := 16 * ((D + 1 : ℕ) : ℝ) *
    (loss β Q n (visible Λ (spins η U)) + loss β Q n (visible Λ (spins η W)))) hd
      (by linarith) hesc hcost' ?_).trans ?_
  · have h₃ := (abs_le.1 h₂).1
    linarith
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (massOf_pos W).le
    exact exponent_le hA₀.le (by linarith) hβ (hloss _) (hloss _) (Nat.cast_nonneg m) h₁

end Shift

/-! ## 4. The flat boundary condition -/

section Flat

variable {k : ℕ}

theorem mem_cylinder {B : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ Frame.cylinder B p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ (Fin.tail x : Site k) ∈ B := by
  unfold Frame.cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := Finset.mem_product.1 hy
    exact ⟨Finset.mem_Ico.1 h.1, h.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨(x 0, Fin.tail x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h, h'⟩,
      Fin.cons_self_tail x⟩

/-- If the sites of `U` are within `s` of the level, the plaquettes are within `s + 1` of it. -/
theorem height_visible {s : ℕ} {Λ U : Finset (Site (k + 1))} (hs : ∀ x ∈ U, |x 0| ≤ (s : ℤ))
    {p : Bond (k + 1)} (hp : p ∈ visible Λ (spins (Frame.ground k) U)) :
    |p.1 0 - 0| ≤ (s : ℤ) + 1 := by
  have hne : bd (spins (Frame.ground k) U) p ≠ 0 := (Finset.mem_filter.1 hp).2
  have h₁ := single_bounds p.2 (0 : Fin (k + 1))
  obtain ⟨t, ht⟩ : ∃ t, t = (Pi.single p.2 1 : Site (k + 1)) 0 := ⟨_, rfl⟩
  have e : (p.1 + (Pi.single p.2 1 : Site (k + 1))) 0 = p.1 0 + t := by
    rw [ht]
    rfl
  rw [← ht] at h₁
  rw [sub_zero, abs_le]
  by_cases hb : p ∈ bdry U
  · rcases mem_or_mem hb with h₂ | h₂
    · have h₃ := abs_le.1 (hs _ h₂)
      constructor <;> omega
    · have h₃ := abs_le.1 (hs _ h₂)
      rw [e] at h₃
      constructor <;> omega
  · rw [bd_spins, ind_of_notMem hb, add_zero] at hne
    by_contra hcon
    refine hne ?_
    change (if p.1 0 < 0 then (1 : ZMod 2) else 0) +
      (if (p.1 + (Pi.single p.2 1 : Site (k + 1))) 0 < 0 then (1 : ZMod 2) else 0) = 0
    rw [e]
    by_cases h₃ : p.1 0 < 0
    · have h₄ : p.1 0 + t < 0 := by omega
      rw [if_pos h₃, if_pos h₄]
      decide
    · have h₄ : ¬ p.1 0 + t < 0 := by omega
      rw [if_neg h₃, if_neg h₄, add_zero]

/-- **The probability and the loss on the way, for the flat boundary condition.**  `D` is a region
of the cylinder over the base `B` in which only spins at distance at least `R` from the level are
frozen. -/
theorem exists_massOf_and_loss_le (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R : ℝ} {B Q : Finset (Site k)} {H s T n m : ℕ} {D U W : Finset (Site (k + 1))}
      {g : Site k → ℤ}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β → Frame.IsRegion B H R D → R ≤ H →
      U ⊆ D → W ⊆ D →
      Shifted (↑Q) g (spins (Frame.ground k) U) (spins (Frame.ground k) W) →
      (∀ v, |g v| ≤ (T : ℤ)) → (∀ x ∈ U, |x 0| ≤ (s : ℤ)) → (∀ x ∈ W, |x 0| ≤ (s : ℤ)) →
      (s : ℝ) + T + n + 5 ≤ R →
      cost (Frame.ground k) D W ≤ cost (Frame.ground k) D U + m →
      massOf β (Frame.ground k) D U ≤
          Real.exp (c * β * (m + loss β Q n (visible D (spins (Frame.ground k) U)))) *
            massOf β (Frame.ground k) D W ∧
        loss β Q n (visible D (spins (Frame.ground k) W)) ≤
          c * (m + loss β Q n (visible D (spins (Frame.ground k) U))) := by
  obtain ⟨c, hc, h⟩ := exists_massOf_le_of_shifted hk
  refine ⟨c, hc, ?_⟩
  intro β R B Q H s T n m D U W g hβ hD hRH hU hW hsh hg hs₀ hs hR hcost
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ⌊R⌋ - 1 := ⟨_, rfl⟩
  have h₁ : (r : ℝ) + 1 ≤ R := by
    have h₀ := Int.floor_le R
    rw [hr]
    push_cast
    linarith
  have h₂ : (s : ℤ) + T + n + 5 ≤ ⌊R⌋ := by
    refine Int.le_floor.2 ?_
    push_cast
    exact hR
  have hrH : r + 1 ≤ (H : ℤ) := by
    have h₃ : (r : ℝ) + 1 ≤ (H : ℝ) := h₁.trans hRH
    exact_mod_cast h₃
  refine h (B := (↑B : Set (Site k))) (ℓ := 0) (r := r) (s := (s : ℤ) + 1) (T := (T : ℤ)) hβ
    hD.escapes hU hW hsh (fun x hx ↦ Finset.mem_coe.2 (mem_cylinder.1 (hD.inside hx)).2) ?_ hg
    (fun p hp ↦ height_visible hs₀ hp) (fun p hp ↦ height_visible hs hp) (by omega) (by omega)
    hcost
  intro x hx hxr
  rw [sub_zero] at hxr
  have h₃ := abs_le.1 hxr
  have h₄ : -(r : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by exact_mod_cast h₃.1
  have h₅ : ((x 0 : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h₃.2
  exact hD.free x (mem_cylinder.2 ⟨⟨by omega, by omega⟩, Finset.mem_coe.1 hx⟩) (by linarith)
    (by linarith)

/-- **The probability on the way, for the flat boundary condition**, compared with the interface at
the beginning of the whole path. -/
theorem exists_massOf_le (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R : ℝ} {B Q : Finset (Site k)} {H s T n m : ℕ} {D U W : Finset (Site (k + 1))}
      {g : Site k → ℤ}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β → Frame.IsRegion B H R D → R ≤ H →
      U ⊆ D → W ⊆ D →
      Shifted (↑Q) g (spins (Frame.ground k) U) (spins (Frame.ground k) W) →
      (∀ v, |g v| ≤ (T : ℤ)) → (∀ x ∈ U, |x 0| ≤ (s : ℤ)) → (∀ x ∈ W, |x 0| ≤ (s : ℤ)) →
      (s : ℝ) + T + n + 5 ≤ R →
      cost (Frame.ground k) D W ≤ cost (Frame.ground k) D U + m →
      massOf β (Frame.ground k) D U ≤
        Real.exp (c * β * (m + loss β Q n (visible D (spins (Frame.ground k) U)))) *
          massOf β (Frame.ground k) D W := by
  obtain ⟨c, hc, h⟩ := exists_massOf_and_loss_le hk
  refine ⟨c, hc, ?_⟩
  intro β R B Q H s T n m D U W g hβ hD hRH hU hW hsh hg hs₀ hs hR hcost
  exact (h hβ hD hRH hU hW hsh hg hs₀ hs hR hcost).1

/-- The arithmetic for two parts. -/
theorem two_parts_le {c β L L' m₁ m₂ : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hL : 0 ≤ L) (h₁ : 0 ≤ m₁)
    (h₂ : 0 ≤ m₂) (h : L' ≤ c * (m₁ + L)) :
    c * β * (m₂ + L') ≤ c * (1 + c) * β * (m₁ + m₂ + L) := by
  have hcβ : 0 ≤ c * β := mul_nonneg hc hβ
  have h₃ : c * β * (m₂ + L') ≤ c * β * (m₂ + c * (m₁ + L)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcβ
  have h₄ : 0 ≤ c * β * (m₁ + L + c * m₂) :=
    mul_nonneg hcβ (add_nonneg (add_nonneg h₁ hL) (mul_nonneg hc h₂))
  linarith

/-- **The probability on the way, measured from the beginning `V` of the second part of the path.**
The path leads from the interface `U` to `V` and from there to `W`.  In the bound there is only the
loss of `U`, because nothing else is known about `V` but that it arises from `U`. -/
theorem exists_massOf_le_from (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ {β R : ℝ} {B Q : Finset (Site k)} {H s T n m₁ m₂ : ℕ} {D U V W : Finset (Site (k + 1))}
      {g₁ g₂ : Site k → ℤ}, 64 * ((k + 1 : ℕ) : ℝ) ≤ β → Frame.IsRegion B H R D → R ≤ H →
      U ⊆ D → V ⊆ D → W ⊆ D →
      Shifted (↑Q) g₁ (spins (Frame.ground k) U) (spins (Frame.ground k) V) →
      Shifted (↑Q) g₂ (spins (Frame.ground k) V) (spins (Frame.ground k) W) →
      (∀ v, |g₁ v| ≤ (T : ℤ)) → (∀ v, |g₂ v| ≤ (T : ℤ)) → (∀ x ∈ U, |x 0| ≤ (s : ℤ)) →
      (∀ x ∈ V, |x 0| ≤ (s : ℤ)) → (∀ x ∈ W, |x 0| ≤ (s : ℤ)) → (s : ℝ) + T + n + 5 ≤ R →
      cost (Frame.ground k) D V ≤ cost (Frame.ground k) D U + m₁ →
      cost (Frame.ground k) D W ≤ cost (Frame.ground k) D V + m₂ →
      massOf β (Frame.ground k) D V ≤
        Real.exp (c * β * (m₁ + m₂ + loss β Q n (visible D (spins (Frame.ground k) U)))) *
          massOf β (Frame.ground k) D W := by
  obtain ⟨c, hc, h⟩ := exists_massOf_and_loss_le hk
  refine ⟨c * (1 + c), mul_pos hc (by linarith), ?_⟩
  intro β R B Q H s T n m₁ m₂ D U V W g₁ g₂ hβ hD hRH hU hV hW h₁ h₂ hg₁ hg₂ hsU hsV hsW hR hc₁ hc₂
  have h₃ := (h hβ hD hRH hU hV h₁ hg₁ hsU hsV hR hc₁).2
  have h₄ := (h hβ hD hRH hV hW h₂ hg₂ hsV hsW hR hc₂).1
  have hβ₀ : 0 ≤ β := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hloss : 0 ≤ loss β Q n (visible D (spins (Frame.ground k) U)) :=
    Finset.sum_nonneg fun p _ ↦
      add_nonneg (Finset.sum_nonneg fun q _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
  exact h₄.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (two_parts_le hc.le hβ₀ hloss
    (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂) h₃)) (massOf_pos W).le)

end Flat

/-! ## 5. The loss, sorted by cells -/

section Cells

variable {D : ℕ} {β : ℝ} {Q V : Finset (Site D)} {P : Finset (Bond (D + 1))}

/-- **The loss, sorted by cells.**  If at most `N v` of the plaquettes in `P` lie over the cell `v`,
the loss is a sum over the cells of `Q` and the cells below `P`. -/
theorem loss_le_sum (hβ : 4 ≤ β) (n : ℕ) (hV : ∀ p ∈ P, Fin.tail p.1 ∈ V) {N : Site D → ℝ}
    (hN : ∀ v ∈ V, ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) ≤ N v) :
    loss β Q n P ≤ ∑ u ∈ Q, ∑ v ∈ V, N v * Real.exp (-dist u v) +
      P.card * Real.exp (-β / 4 * n) := by
  obtain ⟨f, hf⟩ : ∃ f : Site D → ℝ, ∀ v, f v = ∑ q ∈ Q, Real.exp (-β / 4 * dist v q) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf₀ : ∀ v, 0 ≤ f v := fun v ↦ by
    rw [hf]
    exact Finset.sum_nonneg fun q _ ↦ (Real.exp_pos _).le
  have hf₁ : ∀ v, f v ≤ ∑ u ∈ Q, Real.exp (-dist u v) := fun v ↦ by
    rw [hf]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [dist_comm q v]
    exact exp_dist_le hβ dist_nonneg
  have h₁ : loss β Q n P = ∑ p ∈ P, f (Fin.tail p.1) + P.card * Real.exp (-β / 4 * n) := by
    unfold loss
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact congrArg (· + (P.card : ℝ) * Real.exp (-β / 4 * n))
      (Finset.sum_congr rfl fun p _ ↦ (hf _).symm)
  have h₂ : ∑ p ∈ P, f (Fin.tail p.1) =
      ∑ v ∈ V, ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) * f v := by
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun p : Bond (D + 1) ↦ (Fin.tail p.1 : Site D)) hV _).symm.trans ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ congrArg f (Finset.mem_filter.1 hp).2
  have h₃ : ∑ v ∈ V, ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) * f v ≤
      ∑ v ∈ V, N v * ∑ u ∈ Q, Real.exp (-dist u v) :=
    Finset.sum_le_sum fun v hv ↦ mul_le_mul (hN v hv) (hf₁ v) (hf₀ v)
      ((Nat.cast_nonneg _).trans (hN v hv))
  have h₄ : ∑ v ∈ V, N v * ∑ u ∈ Q, Real.exp (-dist u v) =
      ∑ u ∈ Q, ∑ v ∈ V, N v * Real.exp (-dist u v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
  rw [h₁, h₂]
  exact add_le_add (h₃.trans h₄.le) le_rfl

end Cells

end ColdIsing.PathMass

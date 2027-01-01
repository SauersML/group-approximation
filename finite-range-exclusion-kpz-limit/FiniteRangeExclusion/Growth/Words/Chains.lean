/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Statement
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith

/-!
# Chains of flips between two ordered paths

Let `h ≤ g` be two paths of the same parity that agree outside a finite set and are not equal. Among
the sites where they differ take one where `h` is lowest. It is a minimum of `h`, and it can rise
without leaving the region below `g`. Repeating this gives a chain of flips from `h` to `g`. It uses
the site `y` exactly `(g y - h y) / 2` times.

Two consequences, for a function `G` of the profile with values in a normed group:

* if `g ≤ h + 2`, all sites in the chain are different, and Cauchy-Schwarz bounds the square of
  `G g - G h` by the number of sites times the sum of the squared differences over single flips;
* `G g - G h` is at most the sum of the differences over all flips, also for paths that are not
  ordered: go through their minimum, and no flip is used twice.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

section Paths

variable {V : Type*} [AddCommGroupWithOne V]

/-- The step on the left of `y`. -/
theorem IsPath.pred {h : V → ℤ} (hh : IsPath h) (y : V) :
    h (y - 1) = h y + 1 ∨ h (y - 1) = h y - 1 := by
  have h1 := hh (y - 1)
  rw [sub_add_cancel] at h1
  omega

/-- The parity of the difference of two paths is the same at neighbouring sites. -/
theorem IsPath.even_sub_succ {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g) {y : V}
    (he : Even (g y - h y)) : Even (g (y + 1) - h (y + 1)) := by
  obtain ⟨r, hr⟩ := he
  rcases hh y with h1 | h1 <;> rcases hg y with h2 | h2
  · exact ⟨r, by omega⟩
  · exact ⟨r - 1, by omega⟩
  · exact ⟨r + 1, by omega⟩
  · exact ⟨r, by omega⟩

/-- The same, to the left. -/
theorem IsPath.even_sub_pred {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g) {y : V}
    (he : Even (g y - h y)) : Even (g (y - 1) - h (y - 1)) := by
  obtain ⟨r, hr⟩ := he
  rcases hh.pred y with h1 | h1 <;> rcases hg.pred y with h2 | h2
  · exact ⟨r, by omega⟩
  · exact ⟨r - 1, by omega⟩
  · exact ⟨r + 1, by omega⟩
  · exact ⟨r, by omega⟩

/-- Two different ordered paths: some minimum of the lower one can rise and stays below the upper
one. -/
theorem exists_isMinAt_lt {B : Finset V} {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g)
    (hle : ∀ y, h y ≤ g y) (hpar : ∀ y, Even (g y - h y)) (hB : ∀ y, y ∉ B → h y = g y)
    (hne : h ≠ g) : ∃ z ∈ B, IsMinAt h z ∧ h z + 2 ≤ g z := by
  have hS : (B.filter fun y => h y < g y).Nonempty := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
    have hyB : y ∈ B := by_contra fun hn => hy (hB y hn)
    exact ⟨y, Finset.mem_filter.2 ⟨hyB, lt_of_le_of_ne (hle y) hy⟩⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ h hS
  obtain ⟨hzB, hlt⟩ := Finset.mem_filter.1 hz
  have h2 : h z + 2 ≤ g z := by
    obtain ⟨k, hk⟩ := hpar z
    omega
  have key : ∀ w, (h w = h z + 1 ∨ h w = h z - 1) → (g w = g z + 1 ∨ g w = g z - 1) →
      h w = h z + 1 := by
    intro w hw hw'
    by_contra hcon
    have hlt' : h w < g w := by omega
    have hwB : w ∈ B := by_contra fun hn => (ne_of_lt hlt') (hB w hn)
    have h3 := hmin w (Finset.mem_filter.2 ⟨hwB, hlt'⟩)
    omega
  exact ⟨z, hzB, ⟨key _ (hh.pred z) (hg.pred z), key _ (hh z) (hg z)⟩, h2⟩

/-- The minimum of two paths of the same parity is a path. -/
theorem isPath_min {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g)
    (hpar : ∀ y, Even (g y - h y)) : IsPath fun y => min (h y) (g y) := by
  intro y
  obtain ⟨r, hr⟩ := hpar y
  have h1 := hh y
  have h2 := hg y
  simp only [min_def]
  split_ifs <;> omega

end Paths

section Chains

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]

/-- A path stays a path if a minimum rises by two. -/
theorem IsPath.flip {h : V → ℤ} (hh : IsPath h) {y : V} (hy : IsMinAt h y) :
    IsPath (Function.update h y (h y + 2)) := by
  obtain ⟨h1, h2⟩ := hy
  intro z
  have h3 := hh z
  by_cases hz : z = y
  · subst hz
    have hne : z + 1 ≠ z := fun e => by
      rw [e] at h2
      omega
    rw [Function.update_of_ne hne, Function.update_self]
    omega
  · by_cases hz' : z + 1 = y
    · have h4 : h z = h y + 1 := by
        rw [← h1, ← hz', add_sub_cancel_right]
      rw [hz', Function.update_self, Function.update_of_ne hz]
      omega
    · rw [Function.update_of_ne hz, Function.update_of_ne hz']
      exact h3

theorem exists_flipChain_aux (B : Finset V) (n : ℕ) : ∀ h g : V → ℤ, IsPath h → IsPath g →
    (∀ y, h y ≤ g y) → (∀ y, Even (g y - h y)) → (∀ y, y ∉ B → h y = g y) →
    ∑ y ∈ B, (g y - h y) ≤ (n : ℤ) →
    ∃ l : List V, FlipChain h l g ∧ ∀ y, 2 * (l.count y : ℤ) = g y - h y := by
  induction n with
  | zero =>
    intro h g hh hg hle hpar hB hsum
    have he : h = g := by
      by_contra hne
      obtain ⟨z, hzB, -, hz2⟩ := exists_isMinAt_lt hh hg hle hpar hB hne
      have h1 : g z - h z ≤ ∑ y ∈ B, (g y - h y) :=
        Finset.single_le_sum (f := fun y => g y - h y) (fun y _ => sub_nonneg.2 (hle y)) hzB
      rw [Nat.cast_zero] at hsum
      omega
    subst he
    exact ⟨[], .nil h, fun y => by simp⟩
  | succ n ih =>
    intro h g hh hg hle hpar hB hsum
    by_cases he : h = g
    · subst he
      exact ⟨[], .nil h, fun y => by simp⟩
    obtain ⟨z, hzB, hzmin, hz2⟩ := exists_isMinAt_lt hh hg hle hpar hB he
    obtain ⟨h', hh'⟩ : ∃ h', h' = Function.update h z (h z + 2) := ⟨_, rfl⟩
    have hz' : h' z = h z + 2 := by rw [hh', Function.update_self]
    have hne' : ∀ y, y ≠ z → h' y = h y := fun y hy => by rw [hh', Function.update_of_ne hy]
    have hpath : IsPath h' := by
      rw [hh']
      exact hh.flip hzmin
    have hle' : ∀ y, h' y ≤ g y := by
      intro y
      by_cases hy : y = z
      · rw [hy, hz']
        exact hz2
      · rw [hne' y hy]
        exact hle y
    have hpar' : ∀ y, Even (g y - h' y) := by
      intro y
      by_cases hy : y = z
      · rw [hy, hz']
        obtain ⟨r, hr⟩ := hpar z
        exact ⟨r - 1, by omega⟩
      · rw [hne' y hy]
        exact hpar y
    have hB' : ∀ y, y ∉ B → h' y = g y := by
      intro y hy
      rw [hne' y fun e => hy (e ▸ hzB)]
      exact hB y hy
    have hlt : ∑ y ∈ B, (g y - h' y) < ∑ y ∈ B, (g y - h y) := by
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨z, hzB, ?_⟩
      · by_cases hy : y = z
        · rw [hy, hz']
          omega
        · exact le_of_eq (by rw [hne' y hy])
      · rw [hz']
        omega
    have hsum' : ∑ y ∈ B, (g y - h' y) ≤ (n : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one] at hsum
      omega
    obtain ⟨l, hl, hc⟩ := ih h' g hpath hg hle' hpar' hB' hsum'
    refine ⟨z :: l, .cons ⟨hzmin, hh'⟩ hl, fun y => ?_⟩
    have h1 := hc y
    by_cases hy : y = z
    · subst hy
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one]
      rw [hz'] at h1
      omega
    · have h2 : (z :: l).count y = l.count y := by
        simp [Ne.symm hy]
      rw [h2, h1, hne' y hy]

/-- **Chains of flips.** Two ordered paths of the same parity that agree outside a finite set are
joined by flips upwards, and the site `y` is used exactly `(g y - h y) / 2` times. -/
theorem exists_flipChain {B : Finset V} {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g)
    (hle : ∀ y, h y ≤ g y) (hpar : ∀ y, Even (g y - h y)) (hB : ∀ y, y ∉ B → h y = g y) :
    ∃ l : List V, FlipChain h l g ∧ ∀ y, 2 * (l.count y : ℤ) = g y - h y :=
  exists_flipChain_aux B (∑ y ∈ B, (g y - h y)).toNat h g hh hg hle hpar hB
    (Int.self_le_toNat _)

/-- Two ordered paths at distance at most two are joined by flips at different sites, namely at the
sites where they differ. -/
theorem exists_flipChain_nodup {B : Finset V} {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g)
    (hle : ∀ y, h y ≤ g y) (hle2 : ∀ y, g y ≤ h y + 2) (hpar : ∀ y, Even (g y - h y))
    (hB : ∀ y, y ∉ B → h y = g y) :
    ∃ l : List V, FlipChain h l g ∧ l.Nodup ∧ ∀ y, y ∈ l ↔ h y ≠ g y := by
  obtain ⟨l, hl, hc⟩ := exists_flipChain hh hg hle hpar hB
  refine ⟨l, hl, List.nodup_iff_count_le_one.2 fun y => ?_, fun y => ?_⟩
  · have h1 := hc y
    have h2 := hle2 y
    omega
  · have h1 := hc y
    constructor
    · intro h2
      have h3 := List.count_pos_iff.2 h2
      omega
    · intro h2
      refine List.count_pos_iff.1 ?_
      omega

/-- Along a chain the profile only rises. -/
theorem FlipChain.le {h g : V → ℤ} {l : List V} (c : FlipChain h l g) : ∀ y, h y ≤ g y := by
  induction c with
  | nil h => exact fun _ => le_rfl
  | @cons h h' g y l hf _ ih =>
    intro z
    refine le_trans ?_ (ih z)
    rw [hf.2]
    by_cases hz : z = y
    · rw [hz, Function.update_self]
      omega
    · exact le_of_eq (Function.update_of_ne hz _ _).symm

/-- At the lower path of a flip `D_y G` is the difference over this flip. -/
theorem siteDiff_of_isFlip {E : Type*} [AddGroup E] {y : V} {a b : V → ℤ} (hf : IsFlip y a b)
    (G : (V → ℤ) → E) : siteDiff y G a = G b - G a := by
  rw [siteDiff, if_pos hf.1, ← hf.2]

end Chains

section Norms

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]
variable {E : Type*} [SeminormedAddCommGroup E]

theorem norm_sub_le_sum_sqrt (G : (V → ℤ) → E) (B : Finset V) (C : Finset (V → ℤ)) {h g : V → ℤ}
    {l : List V} (c : FlipChain h l g) : IsPath h → (∀ y ∈ l, y ∈ B) →
    (∀ f, IsPath f → (∀ y, y ∉ B → f y = h y) → f ∈ C) →
    ‖G g - G h‖ ≤ (l.map fun y => Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2)).sum := by
  induction c with
  | nil h =>
    intro _ _ _
    simp
  | @cons h h' g y l hf _ ih =>
    intro hh hl hC
    have hyB : y ∈ B := hl y (by simp)
    have hh' : IsPath h' := by
      rw [hf.2]
      exact hh.flip hf.1
    have hoff : ∀ z, z ∉ B → h' z = h z := fun z hz => by
      rw [hf.2, Function.update_of_ne fun e : z = y => hz (e ▸ hyB)]
    have h1 := ih hh' (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      fun f hf1 hf2 => hC f hf1 fun z hz => (hf2 z hz).trans (hoff z hz)
    have h2 : ‖G h' - G h‖ ≤ Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2) := by
      rw [← siteDiff_of_isFlip hf G]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun f => ‖siteDiff y G f‖ ^ 2) (fun f _ => sq_nonneg _) (hC h hh fun _ _ => rfl))
    have h3 : ‖G g - G h‖ ≤ ‖G g - G h'‖ + ‖G h' - G h‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [List.map_cons, List.sum_cons]
    linarith

/-- **Paths at distance at most two.** The square of `G g - G h` is at most the number of sites times
the sum of the squares of `D_y G` over the sites and over the profiles with these surroundings. -/
theorem norm_sub_sq_le (G : (V → ℤ) → E) {B : Finset V} {C : Finset (V → ℤ)} {h g : V → ℤ}
    (hh : IsPath h) (hg : IsPath g) (hle : ∀ y, h y ≤ g y) (hle2 : ∀ y, g y ≤ h y + 2)
    (hpar : ∀ y, Even (g y - h y)) (hB : ∀ y, y ∉ B → h y = g y)
    (hC : ∀ f, IsPath f → (∀ y, y ∉ B → f y = h y) → f ∈ C) :
    ‖G g - G h‖ ^ 2 ≤ (B.card : ℝ) * ∑ y ∈ B, ∑ f ∈ C, ‖siteDiff y G f‖ ^ 2 := by
  obtain ⟨l, hl, hnd, hmem⟩ := exists_flipChain_nodup hh hg hle hle2 hpar hB
  have hlB : ∀ y ∈ l, y ∈ B := fun y hy => by_contra fun hn => (hmem y).1 hy (hB y hn)
  have h1 := norm_sub_le_sum_sqrt G B C hl hh hlB hC
  rw [← List.sum_toFinset _ hnd] at h1
  have h2 : ∑ y ∈ l.toFinset, Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2) ≤
      ∑ y ∈ B, Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => hlB y (List.mem_toFinset.1 hy))
      fun _ _ _ => Real.sqrt_nonneg _
  calc ‖G g - G h‖ ^ 2
      ≤ (∑ y ∈ B, Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ ≤ (B.card : ℝ) * ∑ y ∈ B, Real.sqrt (∑ f ∈ C, ‖siteDiff y G f‖ ^ 2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (B.card : ℝ) * ∑ y ∈ B, ∑ f ∈ C, ‖siteDiff y G f‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun y _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

open Classical in
theorem norm_sub_le_sum_between (G : (V → ℤ) → E) {W : Finset V} {o : V → ℤ}
    {F : Finset ((V → ℤ) × (V → ℤ))} (hF : flips W o ⊆ F) {h g : V → ℤ} {l : List V}
    (c : FlipChain h l g) : IsPath h → (∀ y, y ∉ W → h y = o y) → (∀ y ∈ l, y ∈ W) →
    ‖G g - G h‖ ≤ ∑ e ∈ F.filter fun e =>
      e ∈ flips W o ∧ (∀ y, h y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y, ‖G e.2 - G e.1‖ := by
  induction c with
  | nil h =>
    intro _ _ _
    rw [sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  | @cons h h' g y l hf hc ih =>
    intro hh ho hl
    have hyW : y ∈ W := hl y (by simp)
    have hh' : IsPath h' := by
      rw [hf.2]
      exact hh.flip hf.1
    have hoff : ∀ z, z ∉ W → h' z = o z := fun z hz => by
      rw [hf.2, Function.update_of_ne fun e : z = y => hz (e ▸ hyW)]
      exact ho z hz
    have hy2 : h' y = h y + 2 := by rw [hf.2, Function.update_self]
    have hhh' : ∀ z, h z ≤ h' z := (FlipChain.cons hf (.nil h')).le
    have h1 := ih hh' hoff fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hmem : (h, h') ∈ flips W o := ⟨hh, ho, y, hyW, hf⟩
    have hnot : (h, h') ∉ F.filter fun e =>
        e ∈ flips W o ∧ (∀ y, h' y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y := by
      intro hn
      have h2 : h' y ≤ h y := (Finset.mem_filter.1 hn).2.2.1 y
      omega
    have hsub : insert (h, h') (F.filter fun e =>
        e ∈ flips W o ∧ (∀ y, h' y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y) ⊆
        F.filter fun e => e ∈ flips W o ∧ (∀ y, h y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y := by
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact Finset.mem_filter.2 ⟨hF hmem, hmem, fun _ => le_rfl, hc.le⟩
      · obtain ⟨he1, he2, he3, he4⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨he1, he2, fun z => (hhh' z).trans (he3 z), he4⟩
    have h3 : ‖G g - G h‖ ≤ ‖G g - G h'‖ + ‖G h' - G h‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => ‖G e.2 - G e.1‖) hsub
      fun _ _ _ => norm_nonneg _
    rw [Finset.sum_insert hnot] at h4
    linarith

/-- **Oscillation.** For two paths of the same parity with the surroundings `o` the difference of `G`
is at most the sum of its differences over all flips in `W` with these surroundings. -/
theorem norm_sub_le_sum_flips (G : (V → ℤ) → E) {W : Finset V} {o : V → ℤ}
    {F : Finset ((V → ℤ) × (V → ℤ))} (hF : flips W o ⊆ F) {h g : V → ℤ} (hh : IsPath h)
    (hg : IsPath g) (hpar : ∀ y, Even (g y - h y)) (hho : ∀ y, y ∉ W → h y = o y)
    (hgo : ∀ y, y ∉ W → g y = o y) :
    ‖G g - G h‖ ≤ ∑ e ∈ F, ‖G e.2 - G e.1‖ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : V → ℤ, k = fun y => min (h y) (g y) := ⟨_, rfl⟩
  have hky : ∀ y, k y = min (h y) (g y) := fun y => by rw [hk]
  have hkp : IsPath k := by
    rw [hk]
    exact isPath_min hh hg hpar
  have hkh : ∀ y, k y ≤ h y := fun y => by
    rw [hky]
    exact min_le_left _ _
  have hkg : ∀ y, k y ≤ g y := fun y => by
    rw [hky]
    exact min_le_right _ _
  have hko : ∀ y, y ∉ W → k y = o y := fun y hy => by rw [hky, hho y hy, hgo y hy, min_self]
  have hph : ∀ y, Even (h y - k y) := fun y => by
    rw [hky]
    obtain ⟨r, hr⟩ := hpar y
    rcases le_total (h y) (g y) with h1 | h1
    · rw [min_eq_left h1, sub_self]
      exact Even.zero
    · rw [min_eq_right h1]
      exact ⟨-r, by omega⟩
  have hpg : ∀ y, Even (g y - k y) := fun y => by
    rw [hky]
    rcases le_total (h y) (g y) with h1 | h1
    · rw [min_eq_left h1]
      exact hpar y
    · rw [min_eq_right h1, sub_self]
      exact Even.zero
  obtain ⟨l, hl, hcl⟩ := exists_flipChain (B := W) hkp hh hkh hph
    fun y hy => (hko y hy).trans (hho y hy).symm
  obtain ⟨l', hl', hcl'⟩ := exists_flipChain (B := W) hkp hg hkg hpg
    fun y hy => (hko y hy).trans (hgo y hy).symm
  have hlW : ∀ y ∈ l, y ∈ W := fun y hy => by
    by_contra hn
    have h1 := hcl y
    have h2 := List.count_pos_iff.2 hy
    rw [hko y hn, hho y hn] at h1
    omega
  have hlW' : ∀ y ∈ l', y ∈ W := fun y hy => by
    by_contra hn
    have h1 := hcl' y
    have h2 := List.count_pos_iff.2 hy
    rw [hko y hn, hgo y hn] at h1
    omega
  have h1 := norm_sub_le_sum_between G hF hl hkp hko hlW
  have h2 := norm_sub_le_sum_between G hF hl' hkp hko hlW'
  have hdis : Disjoint
      (F.filter fun e => e ∈ flips W o ∧ (∀ y, k y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ h y)
      (F.filter fun e => e ∈ flips W o ∧ (∀ y, k y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y) := by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨-, ⟨-, -, y, -, hy⟩, he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨-, -, -, he3⟩ := Finset.mem_filter.1 he'
    have h3 := he1 y
    have h4 := he2 y
    have h5 := he3 y
    have h6 : e.2 y = e.1 y + 2 := by rw [hy.2, Function.update_self]
    have h7 : e.2 y ≤ k y := by
      rw [hky]
      exact le_min h4 h5
    omega
  have h3 : ‖G g - G h‖ ≤ ‖G g - G k‖ + ‖G k - G h‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (G k) (G h)] at h3
  have h4 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => ‖G e.2 - G e.1‖)
    (Finset.union_subset (Finset.filter_subset (fun e => e ∈ flips W o ∧ (∀ y, k y ≤ e.1 y) ∧
      ∀ y, e.2 y ≤ h y) F) (Finset.filter_subset (fun e => e ∈ flips W o ∧
      (∀ y, k y ≤ e.1 y) ∧ ∀ y, e.2 y ≤ g y) F)) fun _ _ _ => norm_nonneg _
  rw [Finset.sum_union hdis] at h4
  linarith

end Norms

end FiniteRangeExclusion.Growth.Words

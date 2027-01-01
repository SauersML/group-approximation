/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Words.Connection
public import FiniteRangeExclusion.Growth.Words.Count
public import FiniteRangeExclusion.Growth.Words.Sites

/-!
# Words of flips on fronts

The results on words of single flips, for the state space `Front`: height functions on `ℤ` with steps
`1` and `-1` that are even at `0`.

* `Front.connection`: a word of at most `m ^ 2 + 4 * m` moves `up` and `down` at sites of a window of
  `m` sites takes one flip to any other flip with the same surroundings, for the lower and the upper
  front at once.
* `Front.sameOff B h`: the finite set of all fronts that agree with `h` outside the finite set `B`; for
  a window of `m` sites there are at most `2 ^ m`.
* `Front.sq_sub_le`: for `h ≤ g ≤ h + 2` that agree outside `B`, the square of `G g - G h` is at most
  the number of sites of `B` times the sum of the squares of `flipDiff y G`.
* `Front.abs_sub_le`: for two fronts that agree outside `W`, the difference `G g - G h` is at most the
  sum of the differences of `G` over all flips in `W` with these surroundings.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

namespace Front

theorem isPath (h : Front) : Words.IsPath h.1 :=
  h.2.2

theorem even_sub (h g : Front) (y : ℤ) : Even (g.1 y - h.1 y) :=
  Words.even_sub_int h.isPath g.isPath (g.2.1.sub h.2.1) y

/-! ### Moves -/

theorem valley_iff (h : Front) (y : ℤ) : h.Valley y ↔ Words.IsMinAt h.1 y :=
  And.comm

theorem peak_iff (h : Front) (y : ℤ) : h.Peak y ↔ Words.IsMaxAt h.1 y :=
  And.comm

/-- The move up on fronts is the up-ring on profiles. -/
theorem up_val (h : Front) (y : ℤ) : (h.up y).1 = Words.upRing y h.1 := by
  rw [Front.up, Words.upRing]
  by_cases hv : h.Valley y
  · have h1 : h.1 (y + 1) = h.1 y + 1 := hv.1
    have h2 : h.1 (y - 1) = h.1 y + 1 := hv.2
    have e : h.1 (y + 1) + h.1 (y - 1) - h.1 y = h.1 y + 2 := by omega
    rw [if_pos hv, if_pos ((h.valley_iff y).1 hv), ← e]
    rfl
  · rw [if_neg hv, if_neg fun hm => hv ((h.valley_iff y).2 hm)]

/-- The move down on fronts is the down-ring on profiles. -/
theorem down_val (h : Front) (y : ℤ) : (h.down y).1 = Words.downRing y h.1 := by
  rw [Front.down, Words.downRing]
  by_cases hv : h.Peak y
  · have h1 : h.1 (y + 1) = h.1 y - 1 := hv.1
    have h2 : h.1 (y - 1) = h.1 y - 1 := hv.2
    have e : h.1 (y + 1) + h.1 (y - 1) - h.1 y = h.1 y - 2 := by omega
    rw [if_pos hv, if_pos ((h.peak_iff y).1 hv), ← e]
    rfl
  · rw [if_neg hv, if_neg fun hm => hv ((h.peak_iff y).2 hm)]

/-- A single move: `(y, true)` is the move up at `y`, `(y, false)` the move down at `y`. -/
def move : ℤ × Bool → Front → Front
  | (y, true) => Front.up y
  | (y, false) => Front.down y

/-- The front after a word of moves; the head of the list comes first. -/
def runMoves (w : List (ℤ × Bool)) (h : Front) : Front :=
  w.foldl (fun g r => move r g) h

theorem move_val (r : ℤ × Bool) (h : Front) : (move r h).1 = Words.singleRing r h.1 := by
  obtain ⟨y, b⟩ := r
  cases b
  · exact h.down_val y
  · exact h.up_val y

theorem runMoves_val (w : List (ℤ × Bool)) : ∀ h : Front,
    (runMoves w h).1 = Words.runWord w h.1 := by
  induction w with
  | nil => exact fun _ => rfl
  | cons r w ih =>
    intro h
    have h1 : runMoves (r :: w) h = runMoves w (move r h) := rfl
    have h2 : Words.runWord (r :: w) h.1 = Words.runWord w (Words.singleRing r h.1) := rfl
    rw [h1, h2, ih, move_val]

theorem isFlip_up {h : Front} {y : ℤ} (hv : h.Valley y) : Words.IsFlip y h.1 (h.up y).1 := by
  refine ⟨(h.valley_iff y).1 hv, ?_⟩
  rw [up_val, Words.upRing, if_pos ((h.valley_iff y).1 hv)]

/-- **Connection for fronts.** Let `y` be a minimum of `a` and `y'` a minimum of `a'`, both in the
window `x + 1, ..., x + m`, and let `a` and `a'` agree outside the window. Then a word of at most
`m ^ 2 + 4 * m` moves at sites of the window takes `a` to `a'` and `a.up y` to `a'.up y'`. -/
theorem connection {m : ℕ} {x y y' : ℤ} {a a' : Front} (hy : x < y ∧ y ≤ x + (m : ℤ))
    (hy' : x < y' ∧ y' ≤ x + (m : ℤ)) (ha : a.Valley y) (ha' : a'.Valley y')
    (ho : ∀ z : ℤ, ¬(x < z ∧ z ≤ x + (m : ℤ)) → a.1 z = a'.1 z) :
    ∃ w : List (ℤ × Bool), w.length ≤ m ^ 2 + 4 * m ∧
      (∀ r ∈ w, x < r.1 ∧ r.1 ≤ x + (m : ℤ)) ∧
      runMoves w a = a' ∧ runMoves w (a.up y) = a'.up y' := by
  obtain ⟨w, hw, hwm, h1, h2⟩ := Words.connection (Words.fits_int m) a.isPath a'.isPath
    (Words.mem_window_int.2 hy) (Words.mem_window_int.2 hy') (isFlip_up ha) (isFlip_up ha')
    fun z hz => ho z fun h => hz (Words.mem_window_int.2 h)
  refine ⟨w, hw, fun r hr => Words.mem_window_int.1 (hwm r hr), Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [runMoves_val]
    exact h1
  · rw [runMoves_val]
    exact h2

/-! ### Fronts with given surroundings -/

/-- Fronts as profiles. -/
def valEmb : Front ↪ (ℤ → ℤ) :=
  ⟨fun h => h.1, fun _ _ e => Subtype.ext e⟩

/-- A path that agrees with a front outside a finite set is a front. -/
theorem exists_eq_val {B : Finset ℤ} {h : Front} {f : ℤ → ℤ} (hf : Words.IsPath f)
    (hfo : ∀ y, y ∉ B → f y = h.1 y) : ∃ g : Front, g.1 = f := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset B
  have h1 : Even (f z - h.1 z) := by
    rw [hfo z hz, sub_self]
    exact Even.zero
  have h2 := (Words.even_sub_int h.isPath hf h1 0).add h.2.1
  rw [sub_add_cancel] at h2
  exact ⟨⟨f, h2, hf⟩, rfl⟩

theorem sameOff_window_finite (x : ℤ) (m : ℕ) (h : Front) :
    {f : Front | ∀ y, y ∉ Words.window x m → f.1 y = h.1 y}.Finite :=
  Set.Finite.of_injOn (t := Words.pathClass (Words.window x m) h.1) (f := valEmb)
    (fun f hf => ⟨f.isPath, hf⟩) valEmb.injective.injOn
    (Words.pathClass_finite (Words.fits_int m) h.1)

theorem sameOff_finite (B : Finset ℤ) (h : Front) :
    {f : Front | ∀ y, y ∉ B → f.1 y = h.1 y}.Finite := by
  refine (sameOff_window_finite (-((B.sup Int.natAbs : ℕ) : ℤ) - 1) (2 * B.sup Int.natAbs + 1)
    h).subset fun f hf y hy => hf y fun hyB => hy ?_
  have h1 : y.natAbs ≤ B.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hyB
  rw [Words.mem_window_int]
  omega

/-- All fronts that agree with `h` outside the finite set `B`. -/
noncomputable def sameOff (B : Finset ℤ) (h : Front) : Finset Front :=
  (sameOff_finite B h).toFinset

theorem mem_sameOff {B : Finset ℤ} {h f : Front} :
    f ∈ sameOff B h ↔ ∀ y, y ∉ B → f.1 y = h.1 y :=
  (sameOff_finite B h).mem_toFinset

/-- In a window of `m` sites at most `2 ^ m` fronts have given surroundings. -/
theorem card_sameOff_window_le (x : ℤ) (m : ℕ) (h : Front) :
    (sameOff (Words.window x m) h).card ≤ 2 ^ m := by
  have h1 := Set.ncard_eq_toFinset_card _ (sameOff_finite (Words.window x m) h)
  have h2 := Set.ncard_le_ncard_of_injOn (t := Words.pathClass (Words.window x m) h.1)
    (s := {f : Front | ∀ y, y ∉ Words.window x m → f.1 y = h.1 y}) valEmb
    (fun f hf => ⟨f.isPath, hf⟩) valEmb.injective.injOn
    (Words.pathClass_finite (Words.fits_int m) h.1)
  rw [h1] at h2
  exact h2.trans (Words.pathClass_ncard_le (Words.fits_int m) h.1)

/-! ### Functions of the front -/

open Classical in
/-- A function of the front, as a function of all profiles. -/
noncomputable def onPaths (G : Front → ℝ) (f : ℤ → ℤ) : ℝ :=
  if hf : Even (f 0) ∧ ∀ x, f (x + 1) = f x + 1 ∨ f (x + 1) = f x - 1 then G ⟨f, hf⟩ else 0

theorem onPaths_val (G : Front → ℝ) (h : Front) : onPaths G h.1 = G h :=
  dif_pos h.2

theorem siteDiff_onPaths (G : Front → ℝ) (y : ℤ) (h : Front) :
    Words.siteDiff y (onPaths G) h.1 = flipDiff y G h := by
  rw [Words.siteDiff, flipDiff]
  by_cases hm : Words.IsMinAt h.1 y
  · have hx : ¬Words.IsMaxAt h.1 y := fun hx => by
      have h1 := hm.1
      have h2 := hx.1
      omega
    have e1 : (h.up y).1 = Function.update h.1 y (h.1 y + 2) := by
      rw [up_val, Words.upRing, if_pos hm]
    have e2 : h.down y = h := Subtype.ext (by rw [down_val, Words.downRing, if_neg hx])
    rw [if_pos hm, ← e1, onPaths_val, onPaths_val, e2]
  · have e2 : h.up y = h := Subtype.ext (by rw [up_val, Words.upRing, if_neg hm])
    by_cases hx : Words.IsMaxAt h.1 y
    · have e1 : (h.down y).1 = Function.update h.1 y (h.1 y - 2) := by
        rw [down_val, Words.downRing, if_pos hx]
      rw [if_neg hm, if_pos hx, ← e1, onPaths_val, onPaths_val, e2]
    · have e3 : h.down y = h := Subtype.ext (by rw [down_val, Words.downRing, if_neg hx])
      rw [if_neg hm, if_neg hx, e2, e3, sub_self]

/-- **Fronts at distance at most two.** If `h ≤ g ≤ h + 2` agree outside `B`, the square of
`G g - G h` is at most the number of sites of `B` times the sum of the squares of `flipDiff y G` over
the sites of `B` and over all fronts with these surroundings. -/
theorem sq_sub_le (G : Front → ℝ) {B : Finset ℤ} {h g : Front} (hle : h ≤ g)
    (hle2 : ∀ y, g.1 y ≤ h.1 y + 2) (hB : ∀ y, y ∉ B → h.1 y = g.1 y) :
    (G g - G h) ^ 2 ≤ (B.card : ℝ) * ∑ y ∈ B, ∑ f ∈ sameOff B h, flipDiff y G f ^ 2 := by
  have hle' : ∀ y, h.1 y ≤ g.1 y := hle
  have hC : ∀ f : ℤ → ℤ, Words.IsPath f → (∀ y, y ∉ B → f y = h.1 y) →
      f ∈ (sameOff B h).map valEmb := by
    intro f hf hfo
    obtain ⟨f', rfl⟩ := exists_eq_val hf hfo
    exact Finset.mem_map.2 ⟨f', mem_sameOff.2 hfo, rfl⟩
  have key := Words.norm_sub_sq_le (onPaths G) h.isPath g.isPath hle' hle2 (h.even_sub g) hB hC
  rw [onPaths_val, onPaths_val, Real.norm_eq_abs, sq_abs] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : Words.siteDiff y (onPaths G) (valEmb f) = flipDiff y G f := siteDiff_onPaths G y f
  rw [h1, Real.norm_eq_abs, sq_abs]

/-- **Oscillation.** For two fronts that agree outside `W`, the difference of `G` is at most the sum of
its differences over all flips at sites of `W` with these surroundings. -/
theorem abs_sub_le (G : Front → ℝ) {W : Finset ℤ} {h g : Front}
    (hW : ∀ y, y ∉ W → h.1 y = g.1 y) :
    |G g - G h| ≤ ∑ y ∈ W, ∑ f ∈ (sameOff W h).filter (fun f => f.Valley y),
      |G (f.up y) - G f| := by
  classical
  have hF : Words.flips W h.1 ⊆ (((W ×ˢ sameOff W h).filter fun p => p.2.Valley p.1).image
      fun p => (p.2.1, (p.2.up p.1).1) : Finset ((ℤ → ℤ) × (ℤ → ℤ))) := by
    rintro ⟨a, b⟩ ⟨ha, hao, y, hy, hf⟩
    obtain ⟨f, rfl⟩ := exists_eq_val (B := W) (h := h) ha hao
    have hv : f.Valley y := (f.valley_iff y).2 hf.1
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(y, f), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hy, mem_sameOff.2 hao⟩, hv⟩, ?_⟩)
    exact Prod.ext rfl ((isFlip_up hv).2.trans hf.2.symm)
  have key := Words.norm_sub_le_sum_flips (onPaths G) hF h.isPath g.isPath (h.even_sub g)
    (fun _ _ => rfl) fun y hy => (hW y hy).symm
  rw [onPaths_val, onPaths_val, Real.norm_eq_abs] at key
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_image]
  · rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    rw [onPaths_val, onPaths_val, Real.norm_eq_abs]
  · rintro ⟨y, f⟩ hp ⟨y', f'⟩ hp' e
    have hv : f.Valley y := (Finset.mem_filter.1 hp).2
    have hv' : f'.Valley y' := (Finset.mem_filter.1 hp').2
    have e1 : f = f' := Subtype.ext (congrArg Prod.fst e)
    subst e1
    have e2 : (f.up y).1 = (f.up y').1 := congrArg Prod.snd e
    rw [(isFlip_up hv).2, (isFlip_up hv').2] at e2
    by_cases hyy : y = y'
    · rw [hyy]
    · exfalso
      have e3 := congrFun e2 y
      rw [Function.update_self, Function.update_of_ne hyy] at e3
      omega

end Front

end FiniteRangeExclusion.Growth

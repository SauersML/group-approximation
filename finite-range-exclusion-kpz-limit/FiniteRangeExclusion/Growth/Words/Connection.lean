/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Sort
public import FiniteRangeExclusion.Growth.Words.Window
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Connection: one word takes a flip to any other flip in the window

The lower path of a flip at the place `k + 1` has there the steps `-1, +1`, the upper one `+1, -1`, and
all other steps are common. Read these two steps as one letter. Two flips with the same surroundings
have the same number of common steps `+1`, so their words are permutations of each other, and sorting
(`go_flip`) gives one word of rings for the lower and the upper path.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

theorem exists_split : ∀ (k : ℕ) (l : List Bool), k + 2 ≤ l.length →
    ∃ (u : List Bool) (p q : Bool) (v : List Bool), l = u ++ p :: q :: v ∧ u.length = k
  | 0, p :: q :: v, _ => ⟨[], p, q, v, rfl, rfl⟩
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | k + 1, [], h => absurd h (by simp)
  | k + 1, a :: l, h => by
    rw [List.length_cons] at h
    obtain ⟨u, p, q, v, e, hu⟩ := exists_split k l (by omega)
    exact ⟨a :: u, p, q, v, by rw [e, List.cons_append], by rw [List.length_cons, hu]⟩

/-- At a minimum the steps are `-1, +1`. -/
theorem steps_at_min {s : ℕ → ℤ} {u v : List Bool} {p q : Bool}
    (h : HasSteps s 0 (u ++ p :: q :: v)) (h1 : s u.length = s (u.length + 1) + 1)
    (h2 : s (u.length + 1 + 1) = s (u.length + 1) + 1) : p = false ∧ q = true := by
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons, hasSteps_cons] at h
  obtain ⟨-, h3, h4, -⟩ := h
  have et : step true = 1 := rfl
  have ef : step false = -1 := rfl
  constructor
  · cases p
    · rfl
    · exfalso
      omega
  · cases q
    · exfalso
      omega
    · rfl

/-- `dup` in the first path. -/
theorem map_fst_dup (l : List Bool) : (l.map dup).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.map_cons, ih]
    rfl

/-- `dup` in the second path. -/
theorem map_snd_dup (l : List Bool) : (l.map dup).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.map_cons, ih]
    rfl

theorem hasPairs_flip {s t : ℕ → ℤ} {u v : List Bool} :
    HasPairs (u.map dup ++ (false, true) :: (true, false) :: v.map dup) s t ↔
      HasSteps s 0 (u ++ false :: true :: v) ∧ HasSteps t 0 (u ++ true :: false :: v) := by
  unfold HasPairs
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, map_fst_dup, map_fst_dup, map_snd_dup, map_snd_dup]

section Flips

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]

/-- The steps of the two paths of a flip at a site of the window. -/
theorem exists_steps_of_isFlip {x y : V} {m : ℕ} (hV : Fits V m) {a b : V → ℤ}
    (ha : PathOn x m a) (hy : y ∈ window x m) (hf : IsFlip y a b) :
    ∃ u v : List Bool, u.length + v.length + 1 = m ∧ y = x + ((u.length + 1 : ℕ) : V) ∧
      HasSteps (seq x a) 0 (u ++ false :: true :: v) ∧
      HasSteps (seq x b) 0 (u ++ true :: false :: v) := by
  obtain ⟨k, hk, e⟩ := mem_window.1 hy
  obtain ⟨l, hl, hs⟩ := ha.exists_steps
  obtain ⟨u, p, q, v, rfl, hu⟩ := exists_split k l (by omega)
  subst hu
  obtain ⟨hmin, hb⟩ := hf
  have h1 : seq x a u.length = seq x a (u.length + 1) + 1 := by
    have h := hmin.1
    rw [e, site_pred] at h
    exact h
  have h2 : seq x a (u.length + 1 + 1) = seq x a (u.length + 1) + 1 := by
    have h := hmin.2
    rw [e, site_succ] at h
    exact h
  obtain ⟨rfl, rfl⟩ := steps_at_min hs h1 h2
  rw [List.length_append, List.length_cons, List.length_cons] at hl
  refine ⟨u, v, by omega, e, hs, ?_⟩
  have hb' : b = singleRing (embed x (u.length, true)) a := by
    have h3 : singleRing (embed x (u.length, true)) a = upRing y a := by
      rw [e]
      rfl
    rw [h3, upRing, if_pos hmin, hb]
  have h4 := seq_singleRing hV (r := (u.length, true)) hk (f := a) (s := seq x a) fun _ _ => rfl
  refine hasSteps_congr (hasSteps_act_true hs fun h => Bool.false_ne_true h.1) fun i _ hi => ?_
  rw [List.length_append, List.length_cons, List.length_cons] at hi
  rw [hb']
  exact h4 i (by omega)

/-- **Connection.** Two flips in a window of `m` sites with the same surroundings: a word of at most
`m ^ 2 + 4 * m` single rings at sites of the window takes the lower path to the lower path and the
upper path to the upper path. -/
theorem connection {m : ℕ} {x y y' : V} {a b a' b' : V → ℤ} (hV : Fits V m) (ha : IsPath a)
    (ha' : IsPath a') (hy : y ∈ window x m) (hy' : y' ∈ window x m) (hf : IsFlip y a b)
    (hf' : IsFlip y' a' b') (ho : ∀ z, z ∉ window x m → a z = a' z) :
    ∃ w : List (V × Bool), w.length ≤ m ^ 2 + 4 * m ∧ (∀ r ∈ w, r.1 ∈ window x m) ∧
      runWord w a = a' ∧ runWord w b = b' := by
  obtain ⟨u, v, hlen, -, hsa, hsb⟩ := exists_steps_of_isFlip hV (ha.pathOn x m) hy hf
  obtain ⟨u', v', hlen', -, hsa', hsb'⟩ := exists_steps_of_isFlip hV (ha'.pathOn x m) hy' hf'
  have h0 : a x = a' x := ho x (left_not_mem_window hV x)
  have h1 : seq x a (m + 1) = seq x a' (m + 1) := ho _ (not_mem_window hV x (Or.inr rfl))
  have hla : (u ++ false :: true :: v).length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  have hla' : (u' ++ false :: true :: v').length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  have hlb' : (u' ++ true :: false :: v').length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  have hperm := perm_of_ends hsa hsa' hla hla' (by rw [seq_zero, seq_zero, h0]) h1
  obtain ⟨w, hw, hwm, hP⟩ := go_flip hlen hperm _ _ (hasPairs_flip.2 ⟨hsa, hsb⟩)
  obtain ⟨hPa, hPb⟩ := hasPairs_flip.1 hP
  have hbound : 2 * m.choose 2 ≤ m ^ 2 + 4 * m := by
    rw [Nat.choose_two_right]
    have h2 : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le _ _
    have h3 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    rw [pow_two]
    omega
  have hoff : ∀ z, z ∉ window x m → b z = b' z := by
    intro z hz
    have h2 : b z = a z := by
      rw [hf.2]
      exact Function.update_of_ne (fun e : z = y => hz (e ▸ hy)) _ _
    have h3 : b' z = a' z := by
      rw [hf'.2]
      exact Function.update_of_ne (fun e : z = y' => hz (e ▸ hy')) _ _
    rw [h2, h3, ho z hz]
  have hin : ∀ {f g : V → ℤ} {l : List Bool}, l.length = m + 1 →
      HasSteps (runSeq w (seq x f)) 0 l → HasSteps (seq x g) 0 l →
      (∀ z, z ∉ window x m → f z = g z) → runWord (embedWord x w) f = g := by
    intro f g l hl hf1 hg1 hfg
    funext z
    by_cases hz : z ∈ window x m
    · obtain ⟨k, hk, e⟩ := mem_window.1 hz
      have h2 := runWord_eq_add hV hwm hl hf1 hg1 (k + 1) (by omega)
      rw [hfg x (left_not_mem_window hV x), sub_self, add_zero] at h2
      rw [e]
      exact h2
    · rw [runWord_of_not_mem hz _ (embedWord_mem hwm)]
      exact hfg z hz
  refine ⟨embedWord x w, ?_, embedWord_mem hwm, hin hla' hPa hsa' ho, hin hlb' hPb hsb' hoff⟩
  rw [embedWord, List.length_map]
  exact hw.trans hbound

end Flips

end FiniteRangeExclusion.Growth.Words

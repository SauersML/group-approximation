/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Depth
public import ColdIsingBox.Stepped.LetterSum

/-!
# The error terms of a word in the square are at most its cost
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words
open ColdIsing.Words.Kinds (cellTerm)

/-- A cell whose coordinates are at least `d` inside the square is `d` away from outside. -/
theorem le_bdist {Q : Finset (Cell 2)} {L : ℤ}
    (hQ : ∀ z : Cell 2, (∀ k, 1 ≤ z k ∧ z k ≤ L) → z ∈ Q) {u : Cell 2} {d : ℕ}
    (inside : ∀ k, (d : ℤ) ≤ u k ∧ (d : ℤ) ≤ L + 1 - u k) : d ≤ bdist Q u := by
  obtain ⟨z, hz, e⟩ := exists_bdist Q u
  rw [← e]
  by_contra c
  refine hz (hQ z fun k ↦ ?_)
  have : Groups.gap u z ≤ d - 1 := by omega
  have one := Groups.gap_le_iff.1 this k
  have := inside k
  omega

/-- The real number `d` is at most the distance of `u` to the outside. -/
theorem max_le_bdist {Q : Finset (Cell 2)} {L : ℤ}
    (hQ : ∀ z : Cell 2, (∀ k, 1 ≤ z k ∧ z k ≤ L) → z ∈ Q) {u : Cell 2} {d : ℝ}
    (inside : ∀ k, d ≤ (u k : ℝ) ∧ d ≤ ((L : ℝ) + 1 - (u k : ℝ))) :
    max 0 (d - 1) ≤ (bdist Q u : ℝ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  by_cases neg : d - 1 ≤ 0
  · exact neg.trans (Nat.cast_nonneg _)
  rw [not_le] at neg
  have le : ⌊d⌋₊ ≤ bdist Q u := by
    refine le_bdist hQ fun k ↦ ?_
    have fl : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le (by linarith)
    obtain ⟨a, b⟩ := inside k
    have a' : ((⌊d⌋₊ : ℤ) : ℝ) ≤ (u k : ℝ) := by
      push_cast
      linarith
    have b' : ((⌊d⌋₊ : ℤ) : ℝ) ≤ ((L + 1 - u k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact ⟨by exact_mod_cast a', by exact_mod_cast b'⟩
  have up := Nat.lt_floor_add_one d
  have : (⌊d⌋₊ : ℝ) ≤ bdist Q u := by exact_mod_cast le
  linarith

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

/-- The junctions of a word in the square: `α = 2 x₀` and `β = 2 x₁` of the cell where it
starts, `α'` and `β'` of the cell where it ends. -/
structure Ends (L α β α' β' : ℤ) : Prop where
  a0 : 0 ≤ α
  b1 : β ≤ 2 * L + 2
  a1 : α' ≤ 2 * L + 2
  b0 : 0 ≤ β'
  endA : α' = α + K.T + K.Y
  endB : β' = β + K.Y - K.T
  deepB : 15 * (K.T : ℤ) + 112 * K.l + 64 ≤ 16 * β
  deepA : 15 * (K.T : ℤ) + 112 * K.l + 64 ≤ 16 * (2 * L + 2 - α)
  deepA' : 15 * (K.T : ℤ) + 112 * K.l + 64 ≤ 16 * α'
  deepB' : 15 * (K.T : ℤ) + 112 * K.l + 64 ≤ 16 * (2 * L + 2 - β')

/-- The depth bounds of the letters of the first part. -/
theorem first_bounds {L α β α' β' τ Δ z : ℤ} (e : Ends K L α β α' β') (τ0 : 0 ≤ τ)
    (z0 : 0 ≤ z) (half : 2 * τ ≤ K.T + 8 * K.l + 4) (slow : 4 * |Δ| ≤ 3 * τ + 8 * z) :
    τ ≤ 4 * (min (α + τ + Δ) (2 * L + 2 - (β + Δ - τ)) + 8 * z) ∧
      (K.T : ℤ) ≤ 16 * (min (β + Δ - τ) (2 * L + 2 - (α + τ + Δ)) + 8 * z) := by
  have d := abs_le.1 (le_refl |Δ|)
  have e1 := e.a0
  have e2 := e.b1
  have e3 := e.deepB
  have e4 := e.deepA
  omega

/-- The depth bounds of the letters of the second part. -/
theorem second_bounds {L α β α' β' τ Δ z : ℤ} (e : Ends K L α β α' β') (τ0 : 0 ≤ τ)
    (z0 : 0 ≤ z) (half : 2 * τ ≤ K.T + 8 * K.l + 4) (slow : 4 * |Δ| ≤ 3 * τ + 8 * z) :
    τ ≤ 4 * (min (β' + τ - Δ) (2 * L + 2 - (α' - τ - Δ)) + 8 * z) ∧
      (K.T : ℤ) ≤ 16 * (min (α' - τ - Δ) (2 * L + 2 - (β' + τ - Δ)) + 8 * z) := by
  have d := abs_le.1 (le_refl |Δ|)
  have e1 := e.b0
  have e2 := e.a1
  have e3 := e.deepA'
  have e4 := e.deepB'
  omega

theorem dur_disp_le (good : K.Good) (x : Bool ⊕ A) : |K.disp x| + (K.dur x : ℤ) ≤ 2 * K.sz x := by
  rcases x with b | a
  · cases b <;> simp [Kinds.disp, Kinds.dur, Kinds.sz]
  · exact good.s_le a

theorem one_le_sz (good : K.Good) (x : Bool ⊕ A) : 1 ≤ K.sz x := by
  rcases x with b | a
  · exact le_rfl
  · exact good.w_pos a

theorem one_le_dur (good : K.Good) (x : Bool ⊕ A) : 1 ≤ K.dur x := by
  rcases x with b | a
  · exact le_rfl
  · exact good.t_pos a

/-- A beginning beyond the longest fast one is nearly slow. -/
theorem slow_of_lastFast (good : K.Good) (u : List (Bool ⊕ A)) {j : ℕ} (hj : j < u.length)
    (late : K.lastFast u ≤ j) :
    4 * |K.wdisp (u.take j)| ≤ 3 * (K.wdur (u.take j) : ℤ) + 8 * K.sz u[j] := by
  have slow : ¬K.Fast (u.take (j + 1)) :=
    Nat.findGreatest_is_greatest (P := fun i ↦ K.Fast (u.take i))
      (Nat.lt_succ_of_le late) hj
  unfold Kinds.Fast at slow
  have e : u.take (j + 1) = u.take j ++ [u[j]] := List.take_succ_eq_append_getElem hj
  have dur : K.wdur (u.take (j + 1)) = K.wdur (u.take j) + K.dur u[j] := by
    rw [e, K.wdur_append]
    simp [Kinds.wdur]
  have disp : K.wdisp (u.take (j + 1)) = K.wdisp (u.take j) + K.disp u[j] := by
    rw [e, K.wdisp_append]
    simp [Kinds.wdisp]
  rw [dur, disp, Nat.cast_add] at slow
  have le := dur_disp_le K good u[j]
  have tri : |K.wdisp (u.take j)| ≤ |K.wdisp (u.take j) + K.disp u[j]| + |K.disp u[j]| := by
    have := abs_sub (K.wdisp (u.take j) + K.disp u[j]) (K.disp u[j])
    rwa [add_sub_cancel_right] at this
  have := abs_nonneg (K.disp u[j])
  omega

theorem length_le_wdur (good : K.Good) (u : List (Bool ⊕ A)) : u.length ≤ K.wdur u := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons x u ih =>
    have e : K.wdur (x :: u) = K.dur x + K.wdur u := by simp [Kinds.wdur]
    have := one_le_dur K good x
    rw [e, List.length_cons]
    omega

section
variable {s : ℤ} {r N₀ : ℕ}

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **L16, the sum over plaquettes and large cells.**  For a field whose blocks are the letters
of `u ++ v`, the sum is at most a constant times the cost of the word. -/
theorem sum_square (good : K.Good) {κ : ℕ} (hκ : 4096 * 36 ≤ κ) (u v : List (Bool ⊕ A))
    (half₁ : 2 * K.wdur u ≤ K.T + 8 * K.l + 4) (half₂ : K.T ≤ 2 * K.wdur u + 8 * K.l + 4)
    (durs : K.wdur u + K.wdur v = K.T) (disps : K.wdisp u + K.wdisp v = K.Y)
    (long : 100000 * (K.l + 1) + 100000 ≤ K.T) (wide : 64 * 2304 * (K.l + 1) ≤ K.T)
    (bs : List (Block r N₀ s)) (normal : ∀ B ∈ bs, B.Normal) (len : bs.length = (u ++ v).length)
    (letters : ∀ (i : ℕ) (hi : i < bs.length),
      (bs[i]).n = K.dur ((u ++ v)[i]'(len ▸ hi)) ∧
      (bs[i]).v - (bs[i]).u = K.disp ((u ++ v)[i]'(len ▸ hi)) ∧
      (bs[i]).exc + (bs[i]).n ≤ 2 * K.sz ((u ++ v)[i]'(len ▸ hi)))
    {T₀ Y₀ : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} (f : Front r N₀ s T₀ Y₀ σ a)
    {Q : Finset (Cell 2)} {L : ℤ} (hQ : ∀ z : Cell 2, (∀ k, 1 ≤ z k ∧ z k ≤ L) → z ∈ Q)
    (ends : Ends K L (Y₀ - 1 + T₀ + s) (Y₀ - 1 - T₀ - s)
      (Y₀ - 1 + T₀ + s + K.T + K.Y) (Y₀ - 1 - T₀ - s + K.Y - K.T))
    (Pl : Finset (Plaq 2)) (U : Finset (Cell 2))
    (hPl : ∀ q ∈ Pl, q ∈ surface (chain T₀ Y₀ a bs) ∧ q.under ∈ bad (chain T₀ Y₀ a bs) ∧
      T₀ ≤ ptime s q.under ∧ ptime s q.under < T₀ + chainTime bs)
    (hU : ∀ w ∈ U, N₀ < Groups.plaqs (chain T₀ Y₀ a bs) w ∧ T₀ ≤ tm s w ∧
      tm s w < T₀ + chainTime bs) :
    ∑ q ∈ Pl, Real.exp (-(pdist Q q : ℝ) / 4) +
        ∑ w ∈ U, cellTerm (Groups.plaqs (chain T₀ Y₀ a bs) w) (bdist Q w) ≤
      216 * K.cost2 κ u v + 4 * 4718592 := by
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = Y₀ - 1 + T₀ + s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = Y₀ - 1 - T₀ - s := ⟨_, rfl⟩
  rw [← hα, ← hβ] at ends
  have wlen : (u ++ v).length = u.length + v.length := List.length_append
  have vlen : v.reverse.length = v.length := List.length_reverse
  -- the twice-coordinates of the start of the letter `j` of each part
  obtain ⟨X₁, hX₁⟩ : ∃ X : ℕ → ℤ, ∀ j, X j =
      min (α + K.wdur (u.take j) + K.wdisp (u.take j))
        (2 * L + 2 - (β + K.wdisp (u.take j) - K.wdur (u.take j))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ X : ℕ → ℤ, ∀ j, X j =
      min (β + K.wdisp (u.take j) - K.wdur (u.take j))
        (2 * L + 2 - (α + K.wdur (u.take j) + K.wdisp (u.take j))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X : ℕ → ℤ, ∀ j, X j =
      min (β + K.Y - K.T + K.wdur (v.reverse.take j) - K.wdisp (v.reverse.take j))
        (2 * L + 2 - (α + K.T + K.Y - K.wdur (v.reverse.take j) -
          K.wdisp (v.reverse.take j))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ X : ℕ → ℤ, ∀ j, X j =
      min (α + K.T + K.Y - K.wdur (v.reverse.take j) - K.wdisp (v.reverse.take j))
        (2 * L + 2 - (β + K.Y - K.T + K.wdur (v.reverse.take j) -
          K.wdisp (v.reverse.take j))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, ∀ i, z i = if h : i < (u ++ v).length then
      K.sz (u ++ v)[i] else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, ∀ i, M i = if h : i < bs.length then
      18 * (((bs[i]).exc : ℝ) + (bs[i]).n) else 0 := ⟨_, fun _ ↦ rfl⟩
  have M0 : ∀ i, 0 ≤ M i := by
    intro i
    rw [hM]
    split_ifs with h
    · have e0 : (0 : ℝ) ≤ (bs[i]).exc := by exact_mod_cast (bs[i]).exc_nonneg
      positivity
    · exact le_rfl
  have Mz : ∀ i < (u ++ v).length, M i ≤ 36 * z i := by
    intro i hi
    have hi' : i < bs.length := len.symm ▸ hi
    rw [hM, hz, dif_pos hi', dif_pos hi]
    have le : ((bs[i]).exc : ℝ) + (bs[i]).n ≤ 2 * (K.sz (u ++ v)[i] : ℝ) := by
      exact_mod_cast (letters i hi').2.2
    linarith
  -- the depth of a letter
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ i, D i = if i < u.length then
      max 0 (min (((X₁ i + 8 * z i : ℤ) : ℝ) / 2) (((Y₁ i + 8 * z i : ℤ) : ℝ) / 2) -
        2304 * z i)
    else max 0 (min (((X₂ ((u ++ v).length - 1 - i) + 8 * z i : ℤ) : ℝ) / 2)
      (((Y₂ ((u ++ v).length - 1 - i) + 8 * z i : ℤ) : ℝ) / 2) - 2304 * z i) :=
    ⟨_, fun _ ↦ rfl⟩
  have D0 : ∀ i, 0 ≤ D i := by
    intro i
    rw [hD]
    split_ifs <;> exact le_max_left _ _
  -- blocks and letters have the same times and positions
  have times : ∀ i, chainTime (bs.take i) = K.wdur ((u ++ v).take i) ∧
      chainDisp (bs.take i) = K.wdisp ((u ++ v).take i) := by
    have e₁ : bs.map (fun B ↦ (B.n : ℤ)) = (u ++ v).map fun x ↦ (K.dur x : ℤ) := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, len]) fun i h₁ h₂ ↦ ?_
      rw [List.getElem_map, List.getElem_map, (letters i (by simpa using h₁)).1]
    have e₂ : bs.map (fun B ↦ B.v - B.u) = (u ++ v).map K.disp := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, len]) fun i h₁ h₂ ↦ ?_
      rw [List.getElem_map, List.getElem_map, (letters i (by simpa using h₁)).2.1]
    intro i
    constructor
    · unfold chainTime Kinds.wdur
      rw [List.map_take, e₁, Nat.cast_list_sum, List.map_map, List.map_take]
      rfl
    · unfold chainDisp Kinds.wdisp
      rw [List.map_take, e₂, List.map_take]
  have far : ∀ (i : ℕ) (hi : i < bs.length) (w : Cell 2),
      T₀ + chainTime (bs.take i) - 3 ≤ tm s w →
      tm s w ≤ T₀ + chainTime (bs.take i) + (bs[i]).n + 3 →
      |sm w - (Y₀ + chainDisp (bs.take i))| ≤ 330 * ((bs[i]).exc + (bs[i]).n) + 3710 →
      D i ≤ bdist Q w := by
    intro i hi w t0 t1 across
    have hiw : i < (u ++ v).length := len ▸ hi
    have zi : z i = K.sz (u ++ v)[i] := by rw [hz, dif_pos hiw]
    have z1 : 1 ≤ z i := zi ▸ one_le_sz K good _
    obtain ⟨n, d, exc⟩ := letters i hi
    have dd := dur_disp_le K good (u ++ v)[i]
    rw [← zi, ← n] at dd
    rw [← zi] at exc
    have e0 := (bs[i]).exc_nonneg
    rw [(times i).1] at t0 t1
    rw [(times i).2] at across
    have a := abs_le.1 across
    have ad := abs_le.1 (le_refl |K.disp (u ++ v)[i]|)
    have ad0 := abs_nonneg (K.disp (u ++ v)[i])
    -- the start of the letter is deep
    obtain ⟨m, hm, x0, x1, y0, y1⟩ : ∃ m : ℤ,
        D i = max 0 (((m + 8 * z i : ℤ) : ℝ) / 2 - 2304 * z i) ∧
        m - 2 * z i ≤ α + K.wdur ((u ++ v).take i) + K.wdisp ((u ++ v).take i) ∧
        m - 2 * z i ≤
          2 * L + 2 - (α + K.wdur ((u ++ v).take i) + K.wdisp ((u ++ v).take i)) ∧
        m - 2 * z i ≤ β + K.wdisp ((u ++ v).take i) - K.wdur ((u ++ v).take i) ∧
        m - 2 * z i ≤
          2 * L + 2 - (β + K.wdisp ((u ++ v).take i) - K.wdur ((u ++ v).take i)) := by
      have half : ∀ p q : ℤ, min (((p + 8 * z i : ℤ) : ℝ) / 2) (((q + 8 * z i : ℤ) : ℝ) / 2) =
          ((min p q + 8 * z i : ℤ) : ℝ) / 2 := by
        intro p q
        rw [min_div_div_right zero_le_two, ← Int.cast_min, min_add_add_right]
      by_cases first : i < u.length
      · have e : (u ++ v).take i = u.take i := List.take_append_of_le_length first.le
        refine ⟨min (X₁ i) (Y₁ i), ?_, ?_⟩
        · rw [hD, if_pos first, half]
        · rw [e, hX₁, hY₁]
          omega
      · have j : (u ++ v).length - 1 - i < v.reverse.length := by omega
        have split : v = (v.reverse.drop ((u ++ v).length - 1 - i + 1)).reverse ++
            (u ++ v)[i] :: (v.reverse.take ((u ++ v).length - 1 - i)).reverse := by
          have g : v.reverse[(u ++ v).length - 1 - i] = (u ++ v)[i] := by
            rw [List.getElem_reverse, List.getElem_append_right (by omega)]
            congr 1
            omega
          have h := List.take_append_drop ((u ++ v).length - 1 - i + 1) v.reverse
          rw [List.take_succ_eq_append_getElem j, g] at h
          have := congrArg List.reverse h
          simpa using this.symm
        have e : (u ++ v).take i =
            u ++ (v.reverse.drop ((u ++ v).length - 1 - i + 1)).reverse := by
          have l : (u ++ (v.reverse.drop ((u ++ v).length - 1 - i + 1)).reverse).length = i := by
            rw [List.length_append, List.length_reverse, List.length_drop]
            omega
          conv_lhs => rw [split, ← List.append_assoc]
          rw [← split, List.take_left' l]
        have durv : K.wdur v = K.wdur (v.reverse.drop ((u ++ v).length - 1 - i + 1)).reverse +
            K.dur (u ++ v)[i] + K.wdur (v.reverse.take ((u ++ v).length - 1 - i)) := by
          conv_lhs => rw [split]
          rw [K.wdur_append, ← K.wdur_reverse (v.reverse.take _), add_assoc]
          congr 1
          simp [Kinds.wdur]
        have dispv : K.wdisp v =
            K.wdisp (v.reverse.drop ((u ++ v).length - 1 - i + 1)).reverse +
              K.disp (u ++ v)[i] +
              K.wdisp (v.reverse.take ((u ++ v).length - 1 - i)) := by
          conv_lhs => rw [split]
          rw [K.wdisp_append, ← K.wdisp_reverse (v.reverse.take _), add_assoc]
          congr 1
          simp [Kinds.wdisp]
        refine ⟨min (X₂ ((u ++ v).length - 1 - i)) (Y₂ ((u ++ v).length - 1 - i)), ?_, ?_⟩
        · rw [hD, if_neg first, half]
        · rw [e, K.wdur_append, K.wdisp_append, hX₂, hY₂]
          rw [← n] at durv
          omega
    rw [hm]
    have half : ∀ k, ((((m : ℤ) : ℝ) / 2 - 2189 * z i) ≤ (w k : ℝ)) ∧
        (((m : ℝ) / 2 - 2189 * z i) ≤ (L : ℝ) + 1 - (w k : ℝ)) := by
      have key : ∀ k, m - 4378 * z i ≤ 2 * w k ∧ m - 4378 * z i ≤ 2 * (L + 1 - w k) := by
        intro k
        have t : tm s w = w 0 - w 1 - s := rfl
        have c : sm w = w 0 + w 1 + 1 := rfl
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
      intro k
      obtain ⟨p, q⟩ := key k
      have p' : (m : ℝ) - 4378 * z i ≤ 2 * (w k : ℝ) := by exact_mod_cast p
      have q' : (m : ℝ) - 4378 * z i ≤ 2 * ((L : ℝ) + 1 - (w k : ℝ)) := by exact_mod_cast q
      constructor <;> linarith
    have zr : (1 : ℝ) ≤ z i := by exact_mod_cast z1
    refine le_trans ?_ (max_le_bdist hQ half)
    refine max_le_max le_rfl ?_
    push_cast
    linarith
  have main := sum_letters room load big bs normal f Q Pl U hPl hU D (fun i _ ↦ D0 i) far
  refine main.trans ?_
  have e : ∀ i ∈ range bs.length,
      2 * cellTerm (if h : i < bs.length then 18 * (((bs[i]).exc : ℝ) + (bs[i]).n) else 0)
        (D i) = 2 * cellTerm (M i) (D i) := fun i _ ↦ by rw [hM]
  rw [sum_congr rfl e, ← mul_sum, len, wlen, sum_range_add,
    ← sum_range_reflect (fun p ↦ cellTerm (M (u.length + p)) (D (u.length + p))) v.length]
  have lu : u.length ≤ K.T := (length_le_wdur K good u).trans (by omega)
  have lv : v.reverse.length ≤ K.T := by
    rw [vlen]
    exact (length_le_wdur K good v).trans (by omega)
  have one := K.sum_half (b := 2304) (κ := κ) (by omega) hκ good u M
    (fun j ↦ ((X₁ j + 8 * z j : ℤ) : ℝ)) (fun j ↦ ((Y₁ j + 8 * z j : ℤ) : ℝ))
    (fun j ↦ 2304 * z j) M0
    (fun j hj ↦ by
      have h : j < (u ++ v).length := by omega
      have := Mz j h
      rwa [hz, dif_pos h, List.getElem_append_left hj] at this)
    (fun j hj ↦ by
      have h : j < (u ++ v).length := by omega
      rw [hz, dif_pos h, List.getElem_append_left hj]
      norm_num)
    (fun j hj late ↦ by
      have h : j < (u ++ v).length := by omega
      have zj : z j = K.sz u[j] := by rw [hz, dif_pos h, List.getElem_append_left hj]
      have slow := slow_of_lastFast K good u hj late
      rw [← zj] at slow
      have mono := K.wdur_take_mono u (show j ≤ u.length from hj.le)
      rw [List.take_length] at mono
      have b := (first_bounds K ends (Int.natCast_nonneg _) (Int.natCast_nonneg (z j))
        (by omega) slow).1
      rw [← hX₁] at b
      have b' : ((K.wdur (u.take j) : ℤ) : ℝ) ≤ ((4 * (X₁ j + 8 * z j) : ℤ) : ℝ) :=
        Int.cast_le.2 b
      push_cast at b' ⊢
      linarith)
    (fun j hj late ↦ by
      have h : j < (u ++ v).length := by omega
      have zj : z j = K.sz u[j] := by rw [hz, dif_pos h, List.getElem_append_left hj]
      have slow := slow_of_lastFast K good u hj late
      rw [← zj] at slow
      have mono := K.wdur_take_mono u (show j ≤ u.length from hj.le)
      rw [List.take_length] at mono
      have b := (first_bounds K ends (Int.natCast_nonneg _) (Int.natCast_nonneg (z j))
        (by omega) slow).2
      rw [← hY₁] at b
      have b' : ((K.T : ℤ) : ℝ) ≤ ((16 * (Y₁ j + 8 * z j) : ℤ) : ℝ) := Int.cast_le.2 b
      push_cast at b' ⊢
      linarith) lu long wide
  have rev : ∀ (j : ℕ) (hj : j < v.reverse.length),
      z (u.length + (v.length - 1 - j)) = K.sz v.reverse[j] := by
    intro j hj
    have h : u.length + (v.length - 1 - j) < (u ++ v).length := by omega
    rw [hz, dif_pos h, List.getElem_append_right (by omega), List.getElem_reverse]
    congr 1
    congr 1
    omega
  have two := K.sum_half (b := 2304) (κ := κ) (by omega) hκ good v.reverse
    (fun j ↦ M (u.length + (v.length - 1 - j)))
    (fun j ↦ ((X₂ j + 8 * z (u.length + (v.length - 1 - j)) : ℤ) : ℝ))
    (fun j ↦ ((Y₂ j + 8 * z (u.length + (v.length - 1 - j)) : ℤ) : ℝ))
    (fun j ↦ 2304 * z (u.length + (v.length - 1 - j))) (fun j ↦ M0 _)
    (fun j hj ↦ by
      rw [← rev j hj]
      exact Mz _ (by omega))
    (fun j hj ↦ by
      rw [← rev j hj]
      norm_num)
    (fun j hj late ↦ by
      have slow := slow_of_lastFast K good v.reverse hj late
      rw [← rev j hj] at slow
      have mono := K.wdur_take_mono v.reverse (show j ≤ v.reverse.length from hj.le)
      rw [List.take_length, K.wdur_reverse] at mono
      have b := (second_bounds K ends (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by omega) slow).1
      rw [← hX₂] at b
      have b' : ((K.wdur (v.reverse.take j) : ℤ) : ℝ) ≤
          ((4 * (X₂ j + 8 * z (u.length + (v.length - 1 - j))) : ℤ) : ℝ) := Int.cast_le.2 b
      push_cast at b' ⊢
      linarith)
    (fun j hj late ↦ by
      have slow := slow_of_lastFast K good v.reverse hj late
      rw [← rev j hj] at slow
      have mono := K.wdur_take_mono v.reverse (show j ≤ v.reverse.length from hj.le)
      rw [List.take_length, K.wdur_reverse] at mono
      have b := (second_bounds K ends (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by omega) slow).2
      rw [← hY₂] at b
      have b' : ((K.T : ℤ) : ℝ) ≤
          ((16 * (Y₂ j + 8 * z (u.length + (v.length - 1 - j))) : ℤ) : ℝ) := Int.cast_le.2 b
      push_cast at b' ⊢
      linarith) lv long wide
  have first : ∑ i ∈ range u.length, cellTerm (M i) (D i) ≤
      108 * K.cost1 κ u + 4718592 := by
    refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) one
    rw [hD, if_pos (mem_range.1 hi)]
  have second : ∑ j ∈ range v.length,
      cellTerm (M (u.length + (v.length - 1 - j))) (D (u.length + (v.length - 1 - j))) ≤
      108 * K.cost1 κ v.reverse + 4718592 := by
    rw [vlen] at two
    refine le_trans (le_of_eq (sum_congr rfl fun j hj ↦ ?_)) two
    rw [mem_range] at hj
    have ni : ¬u.length + (v.length - 1 - j) < u.length := by omega
    have back : (u ++ v).length - 1 - (u.length + (v.length - 1 - j)) = j := by omega
    rw [hD, if_neg ni, back]
  unfold Kinds.cost2
  linarith

end

end ColdIsing.Stepped

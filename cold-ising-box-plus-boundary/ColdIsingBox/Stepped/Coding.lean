/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Model
public import ColdIsingBox.Stepped.Signs
public import ColdIsingBox.Stepped.DefectOf
public import ColdIsingBox.Stepped.ChainDeco

/-!
# The word of a cut

Every block of a cut is a letter of the strip model: a block of one step is a sign, a longer
block is the code of its defect block.  The word keeps the duration, the displacement, the
weight and the decorations.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

namespace Par

variable {P : Par} {l : ℕ}

theorem load27 (P : Par) : 27 ≤ P.N₀ := le_trans (by norm_num) P.load

variable (P) in
/-- The letters of the words. -/
abbrev Alpha (l : ℕ) : Type := Bool ⊕ (P.strips l).Letter 1 l

/-- The letter of a defect block. -/
noncomputable def letter (x : P.Small l) : P.Alpha l :=
  .inr ⟨code x, (Strips.mem_alphabet (good_strips l)).2 (isDefect_code x)⟩

theorem exists_small (b : (P.strips l).Letter 1 l) : ∃ x : P.Small l, b.1 = code x :=
  ((Strips.mem_alphabet (good_strips l)).1 b.2).2.2.2.2

/-- The decorated block of a letter. -/
noncomputable def dec (hs : P.s % 2 = 0) : P.Alpha l → P.DBlock
  | .inl c => (signB hs P.load27 c, ∅)
  | .inr b => (Classical.choose (exists_small b)).1

theorem dec_letter (hs : P.s % 2 = 0) (x : P.Small l) : dec hs (letter x) = x.1 := by
  have h := Classical.choose_spec (exists_small
    (⟨code x, (Strips.mem_alphabet (good_strips l)).2 (isDefect_code x)⟩ :
      (P.strips l).Letter 1 l))
  change (Classical.choose (exists_small _)).1 = x.1
  exact congrArg Subtype.val (code_injective h.symm)

/-- A block of a cut which can be coded. -/
structure Codable (P : Par) (l : ℕ) (p : P.DBlock) : Prop where
  normal : p.1.Normal
  nc : 0 < p.1.n ∧ ∀ t : ℤ, 0 < t → t < p.1.n → ¬Clear P.r P.N₀ P.s p.1.b p.2 t
  dec : ∀ R ∈ p.2, FootLinked R ∧ R.Nonempty ∧ R.card ≤ P.N₀ ∧ R.card ≤ P.ρ₀ ∧
    1 ≤ nR P.rm P.N₀ p.1.b R ∧ (∀ w ∈ R, (P.r : ℤ) < tm P.s w ∧ tm P.s w < p.1.n - P.r) ∧
    0 < p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R
  envs : ∀ R ∈ p.2, Envs P.Q₀ P.H P.L P.M p.1.b R
  oracle : ∀ X : Block P.r P.N₀ P.s, X.SymNormal → X.n = p.1.n → X.exc = p.1.exc →
    ∀ d : ℤ, ∀ R ∈ p.2, Envs P.Q₀ P.H P.L P.M X.b (R.image fun x ↦ x + ![d, d])
  short : p.1.n ≤ l
  size : P.Kc * (p.1.ex p.2).toNat ≤ l

/-- What the letter `a` keeps of the block `p`. -/
structure Codes (P : Par) (l : ℕ) (hs : P.s % 2 = 0) (p : P.DBlock) (a : P.Alpha l) : Prop where
  len : ((P.strips l).strips 1 l a).length = p.1.n
  disp : (P.strips l).bdisp ((P.strips l).strips 1 l a) = p.1.v - p.1.u
  weight : (P.strips l).W ((P.strips l).strips 1 l a) =
    p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c
  n : (dec hs a).1.n = p.1.n
  u : (dec hs a).1.u = 0
  v : (dec hs a).1.v = p.1.v - p.1.u
  deco : ∃ d : ℤ, p.1.u + (d + d) = 0 ∧ (dec hs a).2 = p.2.image (image fun x ↦ x + ![d, d]) ∧
    ∀ x, 0 ≤ tm P.s x → tm P.s x ≤ p.1.n → (p.1.shift d).b x = (dec hs a).1.b x

/-- The last position of a block of one step. -/
theorem sign_step {p : P.DBlock} (one : p.1.n = 1) :
    p.1.v = p.1.u + 1 ∨ p.1.v = p.1.u - 1 := by
  have e : (p.1.n : ℤ) = 1 := by exact_mod_cast one
  have f := p.1.at_end
  rw [e] at f
  have room : 1 ≤ P.r := le_trans (by norm_num) P.room
  rcases p.1.first_step room with h | h
  · exact Or.inl (f.unique h)
  · exact Or.inr (f.unique h)

theorem codes_sign (hs : P.s % 2 = 0) (big : 4 * Real.sqrt P.N₀ + 10 < P.r)
    (wide : 2 * P.rm + 8 ≤ P.r) {p : P.DBlock} (h : Codable P l p) (one : p.1.n = 1) :
    ∃ a : P.Alpha l, Codes P l hs p a := by
  have room := P.room
  have load := P.load27
  have none : p.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun R hR ↦ ?_
    obtain ⟨-, ⟨w, hw⟩, -, -, -, inside, -⟩ := h.dec R hR
    have := inside w hw
    omega
  obtain ⟨up, hup⟩ : ∃ up : Bool, up = decide (p.1.v = p.1.u + 1) := ⟨_, rfl⟩
  have step : p.1.v - p.1.u = if up then 1 else -1 := by
    rcases sign_step one with e | e
    · have : up = true := by
        rw [hup]
        exact decide_eq_true e
      rw [this, if_pos rfl]
      omega
    · have : up = false := by
        rw [hup]
        exact decide_eq_false (by omega)
      rw [this, if_neg Bool.false_ne_true]
      omega
  have even : p.1.u % 2 = 0 := by
    have := p.1.at_start.1
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = -(p.1.u / 2) := ⟨_, rfl⟩
  have u0 : p.1.u + (d + d) = 0 := by omega
  obtain ⟨S, hS⟩ : ∃ S : Block P.r P.N₀ P.s, S = signB hs load up := ⟨_, rfl⟩
  have Sn : S.n = 1 := by rw [hS, signB_n]
  have Su : S.u = 0 := by rw [hS, signB_u]
  have Sv : S.v = p.1.v - p.1.u := by rw [hS, signB_v, step]
  have agree : ∀ x, 0 ≤ tm P.s x → tm P.s x ≤ (p.1.shift d).n →
      (p.1.shift d).b x = S.b x := by
    intro x x0 x1
    change tm P.s x ≤ (p.1.n : ℤ) at x1
    rcases (show tm P.s x = 0 ∨ tm P.s x = 1 by omega) with t | t
    · have a := (p.1.shift d).at_start.2 x t
      have b := S.at_start.2 x t
      have e : (p.1.shift d).u = S.u := by
        rw [Su]
        exact u0
      rw [a, b, e]
    · have t1 : tm P.s x = ((p.1.shift d).n : ℤ) := by
        change _ = (p.1.n : ℤ)
        omega
      have t2 : tm P.s x = (S.n : ℤ) := by omega
      have a := (p.1.shift d).at_end.2 x t1
      have b := S.at_end.2 x t2
      have e : (p.1.shift d).v = S.v := by
        rw [Sv]
        change p.1.v + (d + d) = _
        omega
      rw [a, b, e]
  have wt : p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c = 1 := by
    have moved := p.1.shift_wt (rm := P.rm) (ρ₀ := P.ρ₀) (β := P.β) (c := P.c) (Q₀ := P.Q₀)
      (H := P.H) (L := P.L) (M := P.M) room load d (D := ∅)
      (fun R hR ↦ absurd hR (notMem_empty R))
    rw [image_empty] at moved
    have len : S.n = (p.1.shift d).n := Sn.trans one.symm
    have same := (p.1.shift d).wt_inner (B' := S) (rm := P.rm) (ρ₀ := P.ρ₀) (β := P.β)
      (c := P.c) (Q₀ := P.Q₀) (H := P.H) (L := P.L) (M := P.M) len agree room load big wide
      (D := ∅) (fun R hR ↦ absurd hR (notMem_empty R)) (fun R hR ↦ absurd hR (notMem_empty R))
      (fun R hR ↦ absurd hR (notMem_empty R))
    rw [none, ← moved, same, hS, signB_wt]
  refine ⟨.inl up, ⟨?_, ?_, ?_, ?_, ?_, ?_, d, u0, ?_⟩⟩
  · change 1 = p.1.n
    exact one.symm
  · change (P.strips l).bdisp [.inl up] = _
    rw [step]
    cases up <;> simp [Strips.bdisp, Strips.disp1]
  · change (P.strips l).W [.inl up] = _
    rw [wt]
    simp [Strips.W, Strips.weight1]
  · change (signB (r := P.r) hs load up).n = _
    rw [← hS, Sn, one]
  · change (signB (r := P.r) hs load up).u = 0
    rw [← hS, Su]
  · change (signB (r := P.r) hs load up).v = _
    rw [← hS, Sv]
  · refine ⟨by change ∅ = _; rw [none, image_empty], fun x x0 x1 ↦ ?_⟩
    change _ = (signB (r := P.r) hs load up).b x
    rw [← hS]
    exact agree x x0 x1

theorem codes_defect (hs : P.s % 2 = 0) (big : 4 * Real.sqrt P.N₀ + 10 < P.r)
    (wide : 2 * P.rm + 8 ≤ P.r) {p : P.DBlock} (h : Codable P l p) (long : 2 ≤ p.1.n) :
    ∃ a : P.Alpha l, Codes P l hs p a := by
  have room := P.room
  have load := P.load27
  obtain ⟨d, B', def', len, v, exc, half, wt, agree⟩ := exists_defect_block (Q₀ := P.Q₀) (H := P.H)
    (L := P.L) (M := P.M) (rm := P.rm) (ρ₀ := P.ρ₀) (β := P.β) (c := P.c) room load big wide
    hs h.normal long h.nc.2 h.dec h.envs h.oracle
  obtain ⟨D', hD'⟩ : ∃ D', D' = p.2.image (image fun x ↦ x + ![d, d]) := ⟨_, rfl⟩
  rw [← hD'] at def' wt
  have defect : P.Defect (B', D') := def'
  have ex : B'.ex D' = p.1.ex p.2 := by
    unfold Block.ex
    rw [exc, hD', sum_image (image_injective (add_left_injective _)).injOn]
    congr 2
    exact sum_congr rfl fun R _ ↦ card_image_of_injective _ (add_left_injective _)
  have small : (B', D') ∈ P.small l := by
    refine ⟨defect, ?_⟩
    change P.Kc * (B'.ex D').toNat ≤ l
    rw [ex]
    exact h.size
  obtain ⟨x, hx⟩ : ∃ x : P.Small l, x.1 = (B', D') :=
    ⟨⟨(B', D'), (P.finite_small l).mem_toFinset.2 small⟩, rfl⟩
  have x1 : x.1.1 = B' := by rw [hx]
  have x2 : x.1.2 = D' := by rw [hx]
  have u0 : B'.u = 0 := def'.u0
  have strips' : (P.strips l).strips 1 l (letter x) = code x := rfl
  refine ⟨letter x, ⟨?_, ?_, ?_, ?_, ?_, ?_, d, half, ?_⟩⟩
  · rw [strips', length_code, x1, len]
  · rw [strips', bdisp_code, x1, v]
  · rw [strips', W_code, x1, x2, wt]
  · rw [dec_letter, x1, len]
  · rw [dec_letter, x1, u0]
  · rw [dec_letter, x1, v]
  · refine ⟨by rw [dec_letter, x2, hD'], fun y y0 y1 ↦ ?_⟩
    rw [dec_letter, x1]
    exact agree y y0 y1

end Par

end ColdIsing.Stepped

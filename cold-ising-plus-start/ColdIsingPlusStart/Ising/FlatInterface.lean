/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Flat.Reduction

/-!
# A flat interface relaxes: from the pieces to the theorem

* `surfaceRelaxes_of_pieces` derives `Frame.SurfaceRelaxes 2` from `MassForm`, `Heights`, `Removal`,
  `TrueLaw`, `GroupsRelax`, `TypicalPaths` and a bound for the number of groups of one interface.
* `flatInterface_of_pieces` derives `Frame.FlatInterface 3` from `SpinsAgree`, `MassForm`,
  `Heights`, `Removal`, `TrueLaw` and `SurfaceRelaxes`.

These statements are defined in `Ising/Frame`.  They are hypotheses here and are proved elsewhere.
What this file proves is that they fit together, and that the constants can be chosen.

## The constants

1. Absolute constants, in particular the constant `c` of `TypicalPaths`: the paths that remove a
   group cost a factor `L ^ (5 * c * β)`.
2. `C ≥ 10 * c + 2`.  Contours with more than `C * log L` plaquettes are left out, which costs
   `L ^ (-(C * β / 2))`.  So the paths do no harm.  This is the only reason for a large `C`.
3. `β`.  All other errors have an exponent that decreases with `β`, for each `C ≥ 1`.
4. `L`.

The interface stays in the slab of height `C * log L / 4`, and the spins in the slab of height
`C * log L / 2` are free.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Flat

open Contours Bubbles Frame

/-! ## 1. The box -/

section Box

variable {k L p q H : ℕ}

theorem card_cube (k L : ℕ) : (cube k L).card = L ^ k := by
  unfold cube
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    add_sub_cancel_right, Int.toNat_natCast]

theorem card_cylinder_le (Q : Finset (Site k)) (p q : ℕ) :
    (cylinder Q p q).card ≤ (p + q) * Q.card := by
  unfold cylinder
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Ico]
  refine Nat.mul_le_mul_right _ ?_
  omega

theorem isRegion_cylinder {R : ℝ} (hp : p ≤ H) (hq : q ≤ H) (hRp : R ≤ p) (hRq : R ≤ q) :
    IsRegion (cube k L) H R (cylinder (cube k L) p q) where
  inside := by
    intro x hx
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_cylinder.1 hx
    exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩
  free := by
    intro x hx h₁ h₂
    refine mem_cylinder.2 ⟨⟨?_, ?_⟩, (mem_cylinder.1 hx).2⟩
    · have h : -(p : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by linarith
      exact_mod_cast h
    · have h : ((x 0 : ℤ) : ℝ) < (q : ℝ) := by linarith
      exact_mod_cast h
  escapes := escapes_cylinder (cube k L) p q

theorem ground_eq (k : ℕ) :
    (fun x : Site (k + 1) ↦ if flatSpins x then (0 : ZMod 2) else 1) = ground k := by
  funext x
  unfold ground
  by_cases h : x 0 < 0
  · have h' : ¬ flatSpins x = true := by
      intro hs
      unfold flatSpins at hs
      exact absurd (of_decide_eq_true hs 0 rfl) (not_le.2 h)
    rw [ite_eq_left h, ite_eq_right h']
  · have h' : flatSpins x = true := by
      unfold flatSpins
      refine decide_eq_true fun i hi ↦ ?_
      have e : i = 0 := Fin.ext hi
      rw [e]
      exact not_lt.1 h
    rw [ite_eq_right h, ite_eq_left h']

theorem tower_eq (k L p q : ℕ) : tower (k + 1) L p q = cylinder (cube k L) p q := by
  ext x
  rw [mem_cylinder]
  constructor
  · intro hx
    have h := Fintype.mem_piFinset.1 hx
    refine ⟨?_, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    · have e : ((0 : Fin (k + 1)) : ℕ) = 0 := rfl
      have h₀ : x 0 ∈ if ((0 : Fin (k + 1)) : ℕ) = 0 then Finset.Ico (-(p : ℤ)) (q : ℤ) else
        Finset.Icc 1 (L : ℤ) := h 0
      rw [ite_eq_left e] at h₀
      exact Finset.mem_Ico.1 h₀
    · have e : ¬ ((i.succ : Fin (k + 1)) : ℕ) = 0 := by
        rw [Fin.val_succ]
        exact Nat.succ_ne_zero _
      have h₁ : x i.succ ∈ if ((i.succ : Fin (k + 1)) : ℕ) = 0 then
        Finset.Ico (-(p : ℤ)) (q : ℤ) else Finset.Icc 1 (L : ℤ) := h i.succ
      rw [ite_eq_right e] at h₁
      exact h₁
  · rintro ⟨h, h'⟩
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    by_cases hi : (i : ℕ) = 0
    · have e : i = 0 := Fin.ext hi
      rw [ite_eq_left hi, e]
      exact Finset.mem_Ico.2 h
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e ↦ hi (congrArg Fin.val e)
      rw [ite_eq_right hi]
      exact Fintype.mem_piFinset.1 h' j

theorem relaxes_tower {β α δ : ℝ}
    (h : Relaxes β (ground k) (cylinder (cube k L) p q) α δ) :
    Relaxes β (fun x ↦ if flatSpins x then 0 else 1) (tower (k + 1) L p q) α δ := by
  rw [ground_eq, tower_eq]
  exact h

end Box

/-! ## 2. Numbers -/

section Numbers

variable {u : ℝ}

theorem exp_le_rpow (hu : 0 < u) {s t : ℝ} (h : s ≤ Real.log u * t) : Real.exp s ≤ u ^ t := by
  rw [Real.rpow_def_of_pos hu]
  exact Real.exp_le_exp.2 h

theorem pow_mul_rpow_le (hu : 1 ≤ u) (n : ℕ) {s t : ℝ} (h : n + s ≤ t) :
    u ^ n * u ^ s ≤ u ^ t := by
  rw [← Real.rpow_natCast u n, ← Real.rpow_add (zero_lt_one.trans_le hu)]
  exact Real.rpow_le_rpow_of_exponent_le hu h

theorem mul_rpow_eq (hu : 0 < u) {s t : ℝ} (h : 1 + s = t) : u * u ^ s = u ^ t := by
  rw [← h, Real.rpow_add hu, Real.rpow_one]

/-- The bounds of `Heights`, with one exponent `β * r / 4`. -/
theorem height_le {c c' β r m h : ℝ} (hc : 1 ≤ c) (hc' : c' ≤ c) (hβ : 2 * c ≤ β) (hr : 0 ≤ r)
    (hm : r / 2 ≤ m) (hh : 2 * r ≤ h) (hu : 1 ≤ u) :
    c' * u ^ 2 * Real.exp (-((β - c') * m)) + Real.exp (-(β * h / 8)) ≤
      2 * c * u ^ 2 * Real.exp (-(β * r / 4)) := by
  have hu₂ : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hβ₀ : 0 ≤ β := by linarith
  have h₁ : β * r / 4 ≤ (β - c') * m := by
    have h₀ : β / 2 * (r / 2) ≤ (β - c') * m :=
      mul_le_mul (by linarith) hm (by linarith) (by linarith)
    linarith
  have h₂ : β * r / 4 ≤ β * h / 8 := by
    have h₀ := mul_le_mul_of_nonneg_left hh hβ₀
    linarith
  have h₃ : Real.exp (-((β - c') * m)) ≤ Real.exp (-(β * r / 4)) :=
    Real.exp_le_exp.2 (neg_le_neg h₁)
  have h₄ : Real.exp (-(β * h / 8)) ≤ Real.exp (-(β * r / 4)) :=
    Real.exp_le_exp.2 (neg_le_neg h₂)
  have h₅ : c' * u ^ 2 * Real.exp (-((β - c') * m)) ≤ c * u ^ 2 * Real.exp (-(β * r / 4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc' (by linarith)) h₃ (Real.exp_pos _).le
      (mul_nonneg (by linarith) (by linarith))
  have h₆ : 1 * Real.exp (-(β * r / 4)) ≤ c * u ^ 2 * Real.exp (-(β * r / 4)) :=
    mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hc hu₂) (Real.exp_pos _).le
  linarith

/-- The error of `TrueLaw`, with the same exponent. -/
theorem true_le {c c' β r q y : ℝ} (hc : 1 ≤ c) (hc' : c' ≤ c) (hβ : 2 * c ≤ β) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hqu : q ≤ u ^ 2) (hy : y = Real.exp (-(β * r / 4))) :
    c' * (2 * c * u ^ 2 * y + q * Real.exp (-((β - c') * r / 2))) ≤ 3 * c ^ 2 * u ^ 2 * y := by
  have hy₀ : 0 < y := by
    rw [hy]
    exact Real.exp_pos _
  have h₁ : Real.exp (-((β - c') * r / 2)) ≤ y := by
    rw [hy]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h : β / 2 * r ≤ (β - c') * r := mul_le_mul_of_nonneg_right (by linarith) hr
    linarith
  have h₂ : q * Real.exp (-((β - c') * r / 2)) ≤ u ^ 2 * y :=
    mul_le_mul hqu h₁ (Real.exp_pos _).le (sq_nonneg u)
  have h₃ : 0 ≤ q * Real.exp (-((β - c') * r / 2)) := mul_nonneg hq (Real.exp_pos _).le
  have h₄ : 0 ≤ c * (u ^ 2 * y) := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg u) hy₀.le)
  have h₅ : c * (u ^ 2 * y) ≤ c * (c * (u ^ 2 * y)) := le_mul_of_one_le_left h₄ hc
  calc c' * (2 * c * u ^ 2 * y + q * Real.exp (-((β - c') * r / 2)))
      ≤ c * (2 * c * u ^ 2 * y + q * Real.exp (-((β - c') * r / 2))) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
    _ ≤ c * (2 * c * u ^ 2 * y + u ^ 2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ 3 * c ^ 2 * u ^ 2 * y := by linarith

/-- All errors together. -/
theorem errors_le (hu : 18 ≤ u) {e₁ e₂ δ : ℝ} (h₁ : e₁ ≤ u ^ (-61 : ℝ))
    (h₂ : e₂ ≤ u ^ (-62 : ℝ)) (h₃ : δ ≤ u ^ (-61 : ℝ)) :
    e₁ + 18 * e₂ + 3 * δ ≤ u ^ (-60 : ℝ) := by
  have hu₀ : 0 < u := by linarith
  have h₅ : 18 * u ^ (-62 : ℝ) ≤ u ^ (-61 : ℝ) := by
    rw [← mul_rpow_eq hu₀ (show (1 : ℝ) + -62 = -61 by norm_num)]
    exact mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hu₀ _).le
  have h₆ : 5 * u ^ (-61 : ℝ) ≤ u ^ (-60 : ℝ) := by
    rw [← mul_rpow_eq hu₀ (show (1 : ℝ) + -61 = -60 by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hu₀ _).le
  linarith

/-- Both factors of the energy together. -/
theorem factor_le (hu : 18 ≤ u) {s β A : ℝ} (hs : 0 ≤ s) (hβ : 9 ≤ β)
    (hA : A ≤ u ^ 8 * u ^ (4 * β)) : A + 18 * u ^ (s * β) ≤ u ^ ((s + 5) * β) := by
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  have hsβ : 0 ≤ s * β := mul_nonneg hs (by linarith)
  have h₁ : u ^ 8 * u ^ (4 * β) ≤ u ^ ((s + 5) * β - 1) := by
    refine pow_mul_rpow_le hu₁ 8 ?_
    push_cast
    linarith
  have h₂ : 18 * u ^ (s * β) ≤ u ^ ((s + 5) * β - 1) := by
    calc 18 * u ^ (s * β) ≤ u * u ^ (s * β) :=
          mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hu₀ _).le
      _ = u ^ (1 + s * β) := mul_rpow_eq hu₀ rfl
      _ ≤ u ^ ((s + 5) * β - 1) := Real.rpow_le_rpow_of_exponent_le hu₁ (by linarith)
  have h₃ : 2 * u ^ ((s + 5) * β - 1) ≤ u ^ ((s + 5) * β) := by
    calc 2 * u ^ ((s + 5) * β - 1) ≤ u * u ^ ((s + 5) * β - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hu₀ _).le
      _ = u ^ ((s + 5) * β) := mul_rpow_eq hu₀ (by ring)
  linarith

/-- The logarithm is small in comparison with `L`. -/
theorem eventually_log_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℕ in Filter.atTop, C * Real.log L ≤ 16 * L := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def (div_pos (by norm_num : (0 : ℝ) < 16) hC))
  refine h.mono fun L hL ↦ ?_
  have h₁ : |Real.log (L : ℝ)| ≤ 16 / C * |(L : ℝ)| := hL
  rw [Nat.abs_cast] at h₁
  calc C * Real.log L ≤ C * (16 / C * L) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) hC.le
    _ = C * (16 / C) * L := by ring
    _ = 16 * L := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC.ne']

end Numbers

/-! ## 3. The laws of the interface agree -/

/-- The statements `MassForm`, `Heights`, `Removal` and `TrueLaw` together, with the constants in
the right order.  Here each `C ≥ 1` will do. -/
theorem lawsAgree (h₂ : MassForm 2) (h₃ : Heights 2) (h₄ : Removal 2) (h₅ : TrueLaw 2) :
    AtScales fun C β L ↦ ∀ (Q : Finset (Site 2)) (H : ℕ) (D : Finset (Site (2 + 1))),
      Sizes 2 L H L Q → IsRegion Q H (C * Real.log L / 2) D →
        LawsAgree β L H (C * Real.log L / 4) ((L : ℝ) ^ (-61 : ℝ)) Q D := by
  obtain ⟨β₂, h₂⟩ := h₂
  obtain ⟨cH, β₃, h₃⟩ := h₃
  obtain ⟨β₄, h₄⟩ := h₄
  obtain ⟨cT, β₅, h₅⟩ := h₅
  obtain ⟨c, hc₁, hcH, hcT⟩ : ∃ c : ℝ, 1 ≤ c ∧ cH ≤ c ∧ cT ≤ c :=
    ⟨max 1 (max cH cT), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  unfold AtScales
  refine (Filter.eventually_ge_atTop (1 : ℝ)).mono fun C hC₁ ↦ ?_
  have hC₀ : 0 < C := zero_lt_one.trans_le hC₁
  have hev : ∀ᶠ β : ℝ in Filter.atTop, β₂ ≤ β ∧ β₃ ≤ β ∧ β₄ ≤ β ∧ β₅ ≤ β ∧ 2 * c ≤ β ∧
      2240 ≤ β :=
    (Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
        ((Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)))))
  refine hev.mono fun β hβ ↦ ?_
  obtain ⟨hβ₂, hβ₃, hβ₄, hβ₅, hβc, hβn⟩ := hβ
  have hβ₀ : 0 ≤ β := by linarith
  have hlog : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev' : ∀ᶠ L : ℕ in Filter.atTop, 3 * c ^ 2 ≤ (L : ℝ) ∧ 16 / C ≤ Real.log (L : ℝ) ∧
      C * Real.log L ≤ 16 * L :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _).and
      ((hlog.eventually_ge_atTop _).and (eventually_log_le hC₀))
  refine hev'.mono fun L hL ↦ ?_
  obtain ⟨hLc, hXC, hXL⟩ := hL
  intro Q H D hQ hD
  have hu₁ : (1 : ℝ) ≤ L := by exact_mod_cast hQ.side
  have hu₀ : (0 : ℝ) < L := by linarith
  have hX₀ : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hu₁
  -- the sizes
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = C * Real.log L / 8 := ⟨_, rfl⟩
  have hr₂ : 2 ≤ r := by
    have h := (div_le_iff₀ hC₀).1 hXC
    rw [hr]
    linarith
  have hrL : r ≤ 2 * L := by
    rw [hr]
    linarith
  have hr₄ : 4 * r = C * Real.log L / 2 := by
    rw [hr]
    ring
  have hr₂' : 2 * r = C * Real.log L / 4 := by
    rw [hr]
    ring
  have hHr : 2 * r ≤ (H : ℝ) := by
    have h : (4 : ℝ) * L ≤ H := by
      have h₁ := hQ.room
      have h₂ := Nat.le_mul_self L
      have h' : 4 * L ≤ H := by linarith
      exact_mod_cast h'
    linarith
  rw [← hr₄] at hD
  have hQL : (Q.card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h := Finset.card_le_card hQ.base
    rw [card_cube] at h
    exact_mod_cast h
  -- the small number `y`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (-(β * r / 4)) := ⟨_, rfl⟩
  have hy₀ : 0 < y := by
    rw [hy]
    exact Real.exp_pos _
  have hy₇₀ : y ≤ (L : ℝ) ^ (-70 : ℝ) := by
    rw [hy]
    refine exp_le_rpow hu₀ ?_
    have h : 2240 * 1 * Real.log L ≤ β * C * Real.log L :=
      mul_le_mul_of_nonneg_right (mul_le_mul hβn hC₁ zero_le_one hβ₀) hX₀
    rw [hr]
    linarith
  have hsmall : 3 * c ^ 2 * (L : ℝ) ^ 2 * y ≤ (L : ℝ) ^ (-61 : ℝ) := by
    calc 3 * c ^ 2 * (L : ℝ) ^ 2 * y ≤ L * (L : ℝ) ^ 2 * (L : ℝ) ^ (-70 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hLc (sq_nonneg _)) hy₇₀ hy₀.le
            (mul_nonneg hu₀.le (sq_nonneg _))
      _ = (L : ℝ) ^ 3 * (L : ℝ) ^ (-70 : ℝ) := by ring
      _ ≤ (L : ℝ) ^ (-61 : ℝ) := pow_mul_rpow_le hu₁ 3 (by norm_num)
  have hsmall' : 2 * c * (L : ℝ) ^ 2 * y ≤ (L : ℝ) ^ (-61 : ℝ) := by
    refine le_trans ?_ hsmall
    have h : c * 1 ≤ c * c := mul_le_mul_of_nonneg_left hc₁ (by linarith)
    have h' : 2 * c ≤ 3 * c ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (sq_nonneg _)) hy₀.le
  -- the interface in the long cylinder
  have hhigh := h₃ β hβ₃ L H L Q hQ
  have hδ : chance (flatInterfaces (cylinder Q H H)) (massOf β (ground 2) (cylinder Q H H))
      (fun U ↦ ¬ InSlab r U) ≤ 2 * c * (L : ℝ) ^ 2 * y := by
    rw [hy]
    exact (hhigh.1 r hr₂).trans
      (height_le hc₁ hcH hβc (by linarith) (by linarith) hHr hu₁)
  have hε : chance (flatInterfaces (cylinder Q H H)) (massOf β (ground 2) (cylinder Q H H))
      (fun U ↦ U ∉ capped L (cylinder Q H H)) ≤ 2 * c * (L : ℝ) ^ 2 * y := by
    rw [hy]
    exact hhigh.2.trans (height_le hc₁ hcH hβc (by linarith) (by linarith) hHr hu₁)
  -- the true law
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = cT * (2 * c * (L : ℝ) ^ 2 * y +
    Q.card * Real.exp (-((β - cT) * r / 2))) := ⟨_, rfl⟩
  have hδ₆₁ : δ' ≤ (L : ℝ) ^ (-61 : ℝ) := by
    refine le_trans ?_ hsmall
    rw [hδ']
    exact true_le hc₁ hcT hβc (by linarith) (Nat.cast_nonneg _) hQL hy
  have htrue := h₅ β hβ₅ Q H r _ δ' D hr₂ hD hδ hδ'
    (hδ₆₁.trans (Real.rpow_le_one_of_one_le_of_nonpos hu₁ (by norm_num)))
  refine ⟨close_of_mass hβ₀ (h₂ β hβ₂ L H L Q hQ) fun U hU ↦ (h₄ β hβ₄ L H L Q hQ U hU).1,
    hε.trans hsmall', fun U hU hUr ↦ ?_, fun g a b hg ↦ ?_⟩
  · rw [← hr₂'] at hUr
    exact (htrue.2.1 U hU hUr).1
  · have h := htrue.2.2 g a b hg
    rw [hr₂'] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ₆₁ (sq_nonneg _)))

/-! ## 4. The conditional mean relaxes -/

/-- **The conditional mean, given the interface, relaxes**, if the pieces hold.  The hypothesis `h₈`
bounds the number of groups of walls of an interface; it is proved in `Ising/Flat/FromPaths`. -/
theorem surfaceRelaxes_of_pieces (h₂ : MassForm 2) (h₃ : Heights 2) (h₄ : Removal 2)
    (h₅ : TrueLaw 2) (h₆ : GroupsRelax 2) (h₇ : TypicalPaths 2)
    (h₈ : ∀ (L H M : ℕ) (Q : Finset (Site 2)), Sizes 2 L H M Q →
      ∀ U ∈ capped M (cylinder Q H H), (groupsOf U).card ≤ (L + 2) ^ 2) : SurfaceRelaxes 2 := by
  have hlaws := lawsAgree h₂ h₃ h₄ h₅
  obtain ⟨β₆, h₆⟩ := h₆
  obtain ⟨c, hc, h₇⟩ := h₇
  refine ⟨5 * c + 10, by linarith, ?_⟩
  have hall := hlaws.and h₇
  unfold AtScales at hall ⊢
  refine ((Filter.eventually_ge_atTop (10 * c + 2)).and hall).mono fun C hC ↦ ?_
  obtain ⟨hC₂, hC⟩ := hC
  have hC₁ : 1 ≤ C := by linarith
  have hev : ∀ᶠ β : ℝ in Filter.atTop, β₆ ≤ β ∧ 2 * coldFrom (2 + 1) ≤ β ∧ 13 ≤ β :=
    (Filter.eventually_ge_atTop _).and
      ((Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _))
  refine (hev.and hC).mono fun β hβ ↦ ?_
  obtain ⟨⟨hβ₆, hβd, hβ₁₃⟩, hβ⟩ := hβ
  have hβ₀ : 0 ≤ β := by linarith
  have hlog : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev' : ∀ᶠ L : ℕ in Filter.atTop, 5184 ≤ L ∧ 3 ≤ Real.log (L : ℝ) :=
    (Filter.eventually_ge_atTop _).and (hlog.eventually_ge_atTop _)
  refine (hev'.and hβ).mono fun L hL ↦ ?_
  obtain ⟨⟨hL₀, hX₃⟩, hL, hP⟩ := hL
  intro Q H D hQ hD hcard f a b hf
  obtain ⟨T, hTS, hT₁, hT₂, hT₃, K, Lab, len, W, v, label, hK, hpath⟩ := hP Q H D hQ hD hcard
  have hu : (5184 : ℝ) ≤ L := by exact_mod_cast hL₀
  have hu₀ : (0 : ℝ) < L := by linarith
  have hu₁ : (1 : ℝ) ≤ L := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.log (L : ℝ) := ⟨_, rfl⟩
  rw [← hX] at hX₃
  have hCX : 6 ≤ C * X := by
    have h : 2 * 3 ≤ C * X := mul_le_mul (by linarith) hX₃ (by norm_num) (by linarith)
    linarith
  have hlaw := hL Q H D hQ hD
  have hhalf : (L : ℝ) ^ (-61 : ℝ) ≤ 1 / 2 := by
    have h : (L : ℝ) * (L : ℝ) ^ (-61 : ℝ) = (L : ℝ) ^ (-60 : ℝ) :=
      mul_rpow_eq hu₀ (by norm_num)
    have h' : (L : ℝ) ^ (-60 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu₁ (by norm_num)
    have h'' : 2 * (L : ℝ) ^ (-61 : ℝ) ≤ L * (L : ℝ) ^ (-61 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hu₀ _).le
    linarith
  -- the length at which contours are left out
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈C * X⌉₊ := ⟨_, rfl⟩
  have hnX : C * X ≤ n := by
    rw [hn]
    exact Nat.le_ceil _
  have hnX' : (n : ℝ) ≤ C * X + 1 := by
    rw [hn]
    exact (Nat.ceil_lt_add_one (by linarith)).le
  have hn₆ : 2 * (2 + 1) ≤ n := by
    have h : (6 : ℝ) ≤ n := by linarith
    have h' : 6 ≤ n := by exact_mod_cast h
    omega
  have hrR : C * Real.log L / 4 ≤ C * Real.log L / 2 := by
    rw [← hX]
    linarith
  -- the number of groups
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (L + 2) ^ 2 := ⟨_, rfl⟩
  have hcount : ∀ U ∈ capped L (cylinder Q H H), (groupsOf U).card ≤ N := by
    rw [hN]
    exact h₈ L H L Q hQ
  have hNL : (N : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
    have h : 5184 * (L : ℝ) ≤ L * L := mul_le_mul_of_nonneg_right hu hu₀.le
    rw [hN]
    push_cast
    linarith
  have h := vari_capped_le (n := n) (by norm_num) (by linarith) hlaw hhalf hD hrR
    (h₆ β hβ₆ L H L Q hQ) hTS hT₁ hT₂ hT₃ hcount hpath hf hn₆
  -- the sizes of the factors
  have hK₅ : (K : ℝ) ^ 5 ≤ (L : ℝ) ^ (c * β * 5) := by
    calc (K : ℝ) ^ 5 ≤ ((L : ℝ) ^ (c * β)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 5
      _ = (L : ℝ) ^ (c * β * 5) := by
        rw [Real.rpow_mul hu₀.le (c * β) 5, ← Real.rpow_natCast ((L : ℝ) ^ (c * β)) 5]
        norm_num
  have hcard' : (D.card : ℝ) ≤ (L : ℝ) ^ 4 := by
    have h' : D.card ≤ L ^ 4 := hcard
    exact_mod_cast h'
  have hD₂ : (D.card : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := by
    calc (D.card : ℝ) ^ 2 ≤ ((L : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 2
      _ = (L : ℝ) ^ 8 := by ring
  have hD₃ : (D.card : ℝ) ^ 3 ≤ (L : ℝ) ^ 12 := by
    calc (D.card : ℝ) ^ 3 ≤ ((L : ℝ) ^ 4) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 3
      _ = (L : ℝ) ^ 12 := by ring
  have hβC : β ≤ C * β := le_mul_of_one_le_left hβ₀ hC₁
  have hcβ : 0 ≤ c * β := mul_nonneg hc.le hβ₀
  have hcβC : c * β ≤ C * (c * β) := le_mul_of_one_le_left hcβ hC₁
  have hC₂β : (10 * c + 2) * β ≤ C * β := mul_le_mul_of_nonneg_right hC₂ hβ₀
  have hpow : ∀ s : ℝ, 0 ≤ (L : ℝ) ^ s := fun s ↦ (Real.rpow_pos_of_pos hu₀ s).le
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (flipEnergy_nonneg f))
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  · -- the factor of the energy
    have he : Real.exp (3 * β * n) ≤ (L : ℝ) ^ (4 * C * β) := by
      refine exp_le_rpow hu₀ ?_
      have h₁ : 3 * β * n ≤ 3 * β * (C * X + 1) := mul_le_mul_of_nonneg_left hnX' (by linarith)
      have h₂ : β * 6 ≤ β * (C * X) := mul_le_mul_of_nonneg_left hCX hβ₀
      rw [← hX]
      linarith
    calc 5184 * (K : ℝ) ^ 5 * (D.card : ℝ) ^ 3 * Real.exp (3 * β * n)
        ≤ L * (L : ℝ) ^ (c * β * 5) * (L : ℝ) ^ 12 * (L : ℝ) ^ (4 * C * β) :=
          mul_le_mul (mul_le_mul (mul_le_mul hu hK₅ (pow_nonneg (Nat.cast_nonneg _) 5) hu₀.le)
            hD₃ (pow_nonneg (Nat.cast_nonneg _) 3) (mul_nonneg hu₀.le (hpow _))) he
            (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hu₀.le (hpow _)) (pow_nonneg hu₀.le 12))
      _ = (L : ℝ) ^ 13 * ((L : ℝ) ^ (c * β * 5) * (L : ℝ) ^ (4 * C * β)) := by ring
      _ = (L : ℝ) ^ 13 * (L : ℝ) ^ (c * β * 5 + 4 * C * β) := by rw [Real.rpow_add hu₀]
      _ ≤ (L : ℝ) ^ ((5 * c + 10) * C * β) := by
          refine pow_mul_rpow_le hu₁ 13 ?_
          push_cast
          linarith
  · -- the errors
    have hc' : 1 ≤ 5 * c + 10 := by linarith
    have hd₁ : β / (5 * c + 10) ≤ β := div_le_self hβ₀ hc'
    have hd₂ : β / (5 * c + 10) ≤ β / c := div_le_div_of_nonneg_left hβ₀ hc (by linarith)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 5 * c + 10 - β / (5 * c + 10) := ⟨_, rfl⟩
    have he : Real.exp (-(β - coldFrom (2 + 1)) * n) ≤ (L : ℝ) ^ (-(C * β / 2)) := by
      refine exp_le_rpow hu₀ ?_
      have h₁ : β / 2 * (C * X) ≤ (β - coldFrom (2 + 1)) * n :=
        mul_le_mul (by linarith) hnX (by linarith) (by linarith)
      rw [← hX]
      linarith
    have h₁ : 1728 * (K : ℝ) ^ 5 * (D.card : ℝ) ^ 2 *
        Real.exp (-(β - coldFrom (2 + 1)) * n) ≤ (L : ℝ) ^ (s - 1) := by
      calc 1728 * (K : ℝ) ^ 5 * (D.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom (2 + 1)) * n)
          ≤ L * (L : ℝ) ^ (c * β * 5) * (L : ℝ) ^ 8 * (L : ℝ) ^ (-(C * β / 2)) :=
            mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hK₅
              (pow_nonneg (Nat.cast_nonneg _) 5) hu₀.le) hD₂ (pow_nonneg (Nat.cast_nonneg _) 2)
              (mul_nonneg hu₀.le (hpow _))) he (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg hu₀.le (hpow _)) (pow_nonneg hu₀.le 8))
        _ = (L : ℝ) ^ 9 * ((L : ℝ) ^ (c * β * 5) * (L : ℝ) ^ (-(C * β / 2))) := by ring
        _ = (L : ℝ) ^ 9 * (L : ℝ) ^ (c * β * 5 + -(C * β / 2)) := by rw [Real.rpow_add hu₀]
        _ ≤ (L : ℝ) ^ (s - 1) := by
            refine pow_mul_rpow_le hu₁ 9 ?_
            push_cast
            rw [hs]
            linarith
    have h₂ : (4 * (N : ℝ) + 2) * (L : ℝ) ^ (c - β / c) ≤ (L : ℝ) ^ (s - 1) := by
      have h₃ : 4 * (N : ℝ) + 2 ≤ (L : ℝ) ^ 3 := by
        have h₄ : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ hu₁
        have h₅ : 10 * (L : ℝ) ^ 2 ≤ L * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h₆ : (L : ℝ) * (L : ℝ) ^ 2 = (L : ℝ) ^ 3 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right h₃ (hpow _)).trans (pow_mul_rpow_le hu₁ 3 ?_)
      push_cast
      rw [hs]
      linarith
    have h₃ : 2 * (L : ℝ) ^ (s - 1) ≤ (L : ℝ) ^ s := by
      calc 2 * (L : ℝ) ^ (s - 1) ≤ L * (L : ℝ) ^ (s - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (hpow _)
        _ = (L : ℝ) ^ s := mul_rpow_eq hu₀ (by ring)
    rw [← hs]
    linarith

/-! ## 5. The theorem -/

/-- **A flat interface relaxes**, if the pieces hold. -/
theorem flatInterface_of_pieces (h₁ : SpinsAgree 3) (h₂ : MassForm 2) (h₃ : Heights 2)
    (h₄ : Removal 2) (h₅ : TrueLaw 2) (h₆ : SurfaceRelaxes 2) : FlatInterface 3 := by
  have hlaws := lawsAgree h₂ h₃ h₄ h₅
  obtain ⟨c, hc, h₆⟩ := h₆
  have hall := hlaws.and h₆
  unfold AtScales at hall
  -- first `C`, then `β`
  obtain ⟨C, hC₁, hC⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and hall).exists
  have hC₀ : 0 < C := zero_lt_one.trans_le hC₁
  have hev : ∀ᶠ β : ℝ in Filter.atTop, coldFrom (2 + 1) + 65 ≤ β ∧ 9 ≤ β ∧
      c * (c + 62) ≤ β :=
    (Filter.eventually_ge_atTop _).and
      ((Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _))
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 (hev.and hC)
  refine ⟨C, b₀, c * C + 5, fun β hβ ↦ ?_⟩
  obtain ⟨⟨hβd, hβ₉, hβc⟩, hC'⟩ := hb₀ β hβ
  have hβ₀ : 0 ≤ β := by linarith
  -- then `L`
  have hlog : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev' : ∀ᶠ L : ℕ in Filter.atTop, 18 ≤ L ∧ 3 ≤ Real.log (L : ℝ) :=
    (Filter.eventually_ge_atTop _).and (hlog.eventually_ge_atTop _)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (hev'.and hC')
  refine ⟨L₀, fun L hL p q hp hq hp' hq' ↦ ?_⟩
  obtain ⟨⟨hL₁₈, hX₃⟩, hlaw, hS⟩ := hL₀ L hL
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.log (L : ℝ) := ⟨_, rfl⟩
  have hX₃' : 3 ≤ X := by
    rw [hX]
    exact hX₃
  have hu : (18 : ℝ) ≤ L := by exact_mod_cast hL₁₈
  have hu₀ : (0 : ℝ) < L := by linarith
  have hu₁ : (1 : ℝ) ≤ L := by linarith
  have hCX : 0 ≤ C * Real.log L := mul_nonneg hC₀.le (by linarith)
  -- the sizes
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 8 * L ^ 2 := ⟨_, rfl⟩
  have hHL : 2 * L ≤ H := by
    have h : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
    rw [hH]
    linarith
  have hQ : Sizes 2 L H L (cube 2 L) := by
    rw [hH]
    exact sizes_cube (by linarith)
  have hD : IsRegion (cube 2 L) H (C * Real.log L / 2) (cylinder (cube 2 L) p q) :=
    isRegion_cylinder (hp'.trans hHL) (hq'.trans hHL) (by linarith) (by linarith)
  have hcard : (cylinder (cube 2 L) p q).card ≤ L ^ (2 + 2) := by
    refine (card_cylinder_le _ p q).trans ?_
    rw [card_cube]
    have h : p + q ≤ L * L :=
      le_trans (by linarith : p + q ≤ 4 * L) (Nat.mul_le_mul_right L (by linarith))
    calc (p + q) * L ^ 2 ≤ L * L * L ^ 2 := Nat.mul_le_mul_right _ h
      _ = L ^ (2 + 2) := by ring
  have hcard' : ((cylinder (cube 2 L) p q).card : ℝ) ≤ (L : ℝ) ^ 4 := by
    have h' : (cylinder (cube 2 L) p q).card ≤ L ^ 4 := hcard
    exact_mod_cast h'
  -- the length at which contours are left out
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈X⌉₊ := ⟨_, rfl⟩
  have hnX : X ≤ n := by
    rw [hn]
    exact Nat.le_ceil X
  have hnX' : (n : ℝ) ≤ X + 1 := by
    rw [hn]
    exact (Nat.ceil_lt_add_one (by linarith)).le
  have hrel : Relaxes β (ground 2) (cylinder (cube 2 L) p q) ((L : ℝ) ^ ((c * C + 5) * β))
      ((L : ℝ) ^ (-60 : ℝ)) := by
    intro f a b hf
    have h := vari_le_of_pieces (n := n) (by norm_num) (by linarith) hD.escapes
      (hlaw (cube 2 L) H _ hQ hD) hf (hS (cube 2 L) H _ hQ hD hcard f a b hf)
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (flipEnergy_nonneg f))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    · -- the factor of the energy
      refine factor_le hu (mul_nonneg hc.le hC₀.le) hβ₉ ?_
      have h₇ : ((cylinder (cube 2 L) p q).card : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := by
        calc ((cylinder (cube 2 L) p q).card : ℝ) ^ 2 ≤ ((L : ℝ) ^ 4) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 2
          _ = (L : ℝ) ^ 8 := by ring
      have h₈ : Real.exp (3 * β * n) ≤ (L : ℝ) ^ (4 * β) := by
        refine exp_le_rpow hu₀ ?_
        have h₉ : 3 * β * n ≤ 3 * β * (X + 1) :=
          mul_le_mul_of_nonneg_left hnX' (by linarith)
        have h₁₀ : β * 3 ≤ β * X := mul_le_mul_of_nonneg_left hX₃' hβ₀
        rw [← hX]
        linarith
      exact mul_le_mul h₇ h₈ (Real.exp_pos _).le (pow_nonneg hu₀.le 8)
    · -- the errors
      refine errors_le hu ?_ ?_ le_rfl
      · have h₇ : Real.exp (-(β - coldFrom (2 + 1)) * n) ≤ (L : ℝ) ^ (-65 : ℝ) := by
          refine exp_le_rpow hu₀ ?_
          have h₈ : 65 * X ≤ (β - coldFrom (2 + 1)) * n :=
            mul_le_mul (by linarith) hnX (by linarith) (by linarith)
          rw [← hX]
          linarith
        calc ((cylinder (cube 2 L) p q).card : ℝ) * Real.exp (-(β - coldFrom (2 + 1)) * n)
            ≤ (L : ℝ) ^ 4 * (L : ℝ) ^ (-65 : ℝ) :=
              mul_le_mul hcard' h₇ (Real.exp_pos _).le (pow_nonneg hu₀.le 4)
          _ ≤ (L : ℝ) ^ (-61 : ℝ) := pow_mul_rpow_le hu₁ 4 (by norm_num)
      · refine Real.rpow_le_rpow_of_exponent_le hu₁ ?_
        have h₇ : c + 62 ≤ β / c := (le_div_iff₀ hc).2 (by linarith)
        linarith
  exact h₁ β flatSpins (tower 3 L p q) _ _ (relaxes_tower hrel)

end ColdIsing.Flat

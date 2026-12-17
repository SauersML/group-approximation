/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Complex
public import BorsukMutualDomination.Construction.ConvexUnion

/-!
# The complex of a finite presentation is a finite simplicial complex up to homotopy

`exists_finComplex_homotopyEquiv`: for finitely many letters and words, `PC rel` is homotopy
equivalent to a finite simplicial complex.

The complex is embedded in the normed space `(S → ℝ²) × (R → ℝ × ℝ²)`.

* The loop of the letter `s` goes once around a triangle in the plane of `s` (`triLoop`).
* A point `v` of the square `[-1, 1]²` of the relator `r` is written `v = m p` with
  `m = max ‖v‖ (1/2)`.  Let `s = 2 m - 1`, and let `x` be the point of the boundary word at `p`.
  Then `v` goes to `join r s x p`, which is `s x` in the first factor and `(1 - s) (1, p)` at the
  place `r` in the second.  So the inner half of the square is a flat disc, and the outer half joins
  its boundary to the boundary word.

The image lies in a union of finitely many compact convex sets: the edges of the triangles, the flat
discs, and for each piece of the boundary on which the word is affine the join of that piece with
the edge that the word runs along.  In such a join the point `x` is free.  The map `retr` pushes the
union onto the image, along straight lines.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap
open scoped unitInterval

noncomputable section

namespace Triangulate

/-! ## Piecewise affine paths -/

section PiecewiseAffine

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {x y z : E}

/-- Finitely many closed intervals cover the unit interval, and the path is affine on each. -/
def PiecewiseAffine (γ : Path x y) : Prop :=
  ∃ 𝒞 : Set (Set ℝ), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsClosed C ∧ C.OrdConnected) ∧
    (∀ t : I, ∃ C ∈ 𝒞, (t : ℝ) ∈ C) ∧
    ∀ C ∈ 𝒞, ∃ a b : E, ∀ t : I, (t : ℝ) ∈ C → γ t = (t : ℝ) • a + b

theorem piecewiseAffine_refl (x : E) : PiecewiseAffine (Path.refl x) := by
  refine ⟨{Set.univ}, Set.finite_singleton _, ?_, fun t ↦ ⟨_, rfl, Set.mem_univ _⟩, ?_⟩
  · rintro C rfl
    exact ⟨isClosed_univ, Set.ordConnected_univ⟩
  · rintro C rfl
    refine ⟨0, x, fun t _ ↦ ?_⟩
    have h : (t : ℝ) • (0 : E) + x = x := by rw [smul_zero, zero_add]
    exact h.symm

theorem PiecewiseAffine.symm {γ : Path x y} (h : PiecewiseAffine γ) : PiecewiseAffine γ.symm := by
  obtain ⟨𝒞, hfin, hC, hcov, haff⟩ := h
  have hcont : Continuous fun t : ℝ ↦ 1 - t := by fun_prop
  have hanti : Antitone fun t : ℝ ↦ 1 - t := fun _ _ h ↦ sub_le_sub_left h 1
  refine ⟨(fun C ↦ (fun t : ℝ ↦ 1 - t) ⁻¹' C) '' 𝒞, hfin.image _, ?_, fun t ↦ ?_, ?_⟩
  · rintro _ ⟨C, hCm, rfl⟩
    exact ⟨(hC C hCm).1.preimage hcont, (hC C hCm).2.preimage_anti hanti⟩
  · obtain ⟨C, hCm, ht⟩ := hcov (σ t)
    exact ⟨_, ⟨C, hCm, rfl⟩, ht⟩
  · rintro _ ⟨C, hCm, rfl⟩
    obtain ⟨a, b, hab⟩ := haff C hCm
    refine ⟨-a, a + b, fun t ht ↦ ?_⟩
    have h1 : γ (σ t) = (1 - (t : ℝ)) • a + b := hab (σ t) ht
    change γ (σ t) = (t : ℝ) • (-a) + (a + b)
    rw [h1]
    module

theorem PiecewiseAffine.trans {γ : Path x y} {γ' : Path y z} (h : PiecewiseAffine γ)
    (h' : PiecewiseAffine γ') : PiecewiseAffine (γ.trans γ') := by
  obtain ⟨𝒞, hfin, hC, hcov, haff⟩ := h
  obtain ⟨𝒞', hfin', hC', hcov', haff'⟩ := h'
  have hcont : Continuous fun t : ℝ ↦ 2 * t := by fun_prop
  have hcont' : Continuous fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have hmono : Monotone fun t : ℝ ↦ 2 * t := fun s t h ↦
    (by linarith : 2 * s ≤ 2 * t)
  have hmono' : Monotone fun t : ℝ ↦ 2 * t - 1 := fun s t h ↦
    (by linarith : 2 * s - 1 ≤ 2 * t - 1)
  -- the two halves of the path
  have hlow : ∀ t : I, (t : ℝ) ≤ 1 / 2 → ∃ s : I, (s : ℝ) = 2 * t ∧ (γ.trans γ') t = γ s := by
    intro t ht
    have hs : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    refine ⟨⟨_, hs⟩, rfl, ?_⟩
    rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_le_half _ _ ht,
      Path.extend_apply γ hs]
  have hhigh : ∀ t : I, 1 / 2 ≤ (t : ℝ) →
      ∃ s : I, (s : ℝ) = 2 * t - 1 ∧ (γ.trans γ') t = γ' s := by
    intro t ht
    have hs : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    refine ⟨⟨_, hs⟩, rfl, ?_⟩
    rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_half_le _ _ ht,
      Path.extend_apply γ' hs]
  refine ⟨(fun C ↦ Set.Iic (1 / 2) ∩ (fun t : ℝ ↦ 2 * t) ⁻¹' C) '' 𝒞 ∪
    (fun C ↦ Set.Ici (1 / 2) ∩ (fun t : ℝ ↦ 2 * t - 1) ⁻¹' C) '' 𝒞',
    (hfin.image _).union (hfin'.image _), ?_, fun t ↦ ?_, ?_⟩
  · rintro _ (⟨C, hCm, rfl⟩ | ⟨C, hCm, rfl⟩)
    · exact ⟨isClosed_Iic.inter ((hC C hCm).1.preimage hcont),
        Set.ordConnected_Iic.inter ((hC C hCm).2.preimage_mono hmono)⟩
    · exact ⟨isClosed_Ici.inter ((hC' C hCm).1.preimage hcont'),
        Set.ordConnected_Ici.inter ((hC' C hCm).2.preimage_mono hmono')⟩
  · rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · obtain ⟨s, hs, -⟩ := hlow t ht
      obtain ⟨C, hCm, hsC⟩ := hcov s
      rw [hs] at hsC
      exact ⟨_, Or.inl ⟨C, hCm, rfl⟩, ht, hsC⟩
    · obtain ⟨s, hs, -⟩ := hhigh t ht
      obtain ⟨C, hCm, hsC⟩ := hcov' s
      rw [hs] at hsC
      exact ⟨_, Or.inr ⟨C, hCm, rfl⟩, ht, hsC⟩
  · rintro _ (⟨C, hCm, rfl⟩ | ⟨C, hCm, rfl⟩)
    · obtain ⟨a, b, hab⟩ := haff C hCm
      refine ⟨(2 : ℝ) • a, b, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hts⟩ := hlow t ht.1
      have hsC : (s : ℝ) ∈ C := by
        rw [hs]
        exact ht.2
      rw [hts, hab s hsC, hs]
      module
    · obtain ⟨a, b, hab⟩ := haff' C hCm
      refine ⟨(2 : ℝ) • a, b - a, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hts⟩ := hhigh t ht.1
      have hsC : (s : ℝ) ∈ C := by
        rw [hs]
        exact ht.2
      rw [hts, hab s hsC, hs]
      module

theorem piecewiseAffine_wordPath {S : Type*} {g : S → Path x x} (hg : ∀ s, PiecewiseAffine (g s))
    (w : List (S × Bool)) : PiecewiseAffine (wordPath g w) := by
  induction w with
  | nil => exact piecewiseAffine_refl x
  | cons a w ih =>
    obtain ⟨s, _ | _⟩ := a
    · exact (hg s).symm.trans ih
    · exact (hg s).trans ih

/-- The part of a path over a closed interval on which it is affine is compact and convex. -/
theorem piece_compact_convex {γ : Path x y} {C : Set ℝ} (hC : IsClosed C ∧ C.OrdConnected)
    {a b : E} (h : ∀ t : I, (t : ℝ) ∈ C → γ t = (t : ℝ) • a + b) :
    IsCompact (γ '' {t : I | (t : ℝ) ∈ C}) ∧ Convex ℝ (γ '' {t : I | (t : ℝ) ∈ C}) := by
  constructor
  · exact (hC.1.preimage continuous_subtypeVal).isCompact.image γ.continuous
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ α β hα hβ hαβ
    obtain rfl : β = 1 - α := by linarith
    have hI : α • (s : ℝ) + (1 - α) • (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 s.2 t.2 hα hβ hαβ
    have hC' : α • (s : ℝ) + (1 - α) • (t : ℝ) ∈ C :=
      convex_iff_ordConnected.mpr hC.2 hs ht hα hβ hαβ
    refine ⟨⟨_, hI⟩, hC', ?_⟩
    rw [h ⟨_, hI⟩ hC', h s hs, h t ht]
    change (α * (s : ℝ) + (1 - α) * (t : ℝ)) • a + b =
      α • ((s : ℝ) • a + b) + (1 - α) • ((t : ℝ) • a + b)
    module

end PiecewiseAffine

/-! ## A triangle for each letter -/

section Triangle

/-- The first coordinate of the loop around the triangle. -/
def planeX (t : ℝ) : ℝ := min t (1 - t)

/-- The second coordinate of the loop around the triangle. -/
def planeY (t : ℝ) : ℝ := max 0 (min (2 * t - 1) (2 - 2 * t))

theorem continuous_planeX : Continuous planeX :=
  Continuous.min (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ 1 - t) (by fun_prop) (by fun_prop)

theorem continuous_planeY : Continuous planeY :=
  Continuous.max (f := fun _ : ℝ ↦ 0) (g := fun t : ℝ ↦ min (2 * t - 1) (2 - 2 * t))
    continuous_const
    (Continuous.min (f := fun t : ℝ ↦ 2 * t - 1) (g := fun t : ℝ ↦ 2 - 2 * t) (by fun_prop)
      (by fun_prop))

theorem planeX_low {t : ℝ} (h : t ≤ 1 / 2) : planeX t = t := min_eq_left (by linarith)

theorem planeX_high {t : ℝ} (h : 1 / 2 ≤ t) : planeX t = 1 - t := min_eq_right (by linarith)

theorem planeY_low {t : ℝ} (h : t ≤ 1 / 2) : planeY t = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem planeY_mid {t : ℝ} (h : 1 / 2 ≤ t) (h' : t ≤ 3 / 4) : planeY t = 2 * t - 1 := by
  rw [planeY, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem planeY_high {t : ℝ} (h : 3 / 4 ≤ t) (h' : t ≤ 1) : planeY t = 2 - 2 * t := by
  rw [planeY, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem planeX_pos {t : ℝ} (h : 0 < t) (h' : t < 1) : 0 < planeX t :=
  lt_min h (by linarith)

theorem planeY_pos {t : ℝ} (h : 1 / 2 < t) (h' : t < 1) : 0 < planeY t :=
  lt_max_of_lt_right (lt_min (by linarith) (by linarith))

/-- The loop passes each point of the triangle once. -/
theorem plane_injective {s t : ℝ} (hs1 : s < 1) (ht1 : t < 1)
    (hX : planeX s = planeX t) (hY : planeY s = planeY t) : s = t := by
  rcases le_or_gt s (1 / 2) with hs | hs <;> rcases le_or_gt t (1 / 2) with ht | ht
  · rwa [planeX_low hs, planeX_low ht] at hX
  · have h := planeY_pos ht ht1
    rw [← hY, planeY_low hs] at h
    exact absurd h (lt_irrefl _)
  · have h := planeY_pos hs hs1
    rw [hY, planeY_low ht] at h
    exact absurd h (lt_irrefl _)
  · rw [planeX_high hs.le, planeX_high ht.le] at hX
    linarith

variable {S : Type*}

/-- A point of the wedge is the base point or an inner point of a loop. -/
theorem wedge_cases (w : Wedge S) :
    w = Wedge.pt S ∨ ∃ (s : S) (t : I), w = Wedge.loop s t ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := w
  · exact Or.inl rfl
  · by_cases h0 : t = 0
    · subst h0
      exact Or.inl (Quot.sound (.zero s))
    · by_cases h1 : t = 1
      · subst h1
        exact Or.inl (Quot.sound (.one s))
      · exact Or.inr ⟨s, t, rfl, lt_of_le_of_ne t.2.1 fun h ↦ h0 (Subtype.ext h.symm),
          lt_of_le_of_ne t.2.2 fun h ↦ h1 (Subtype.ext h)⟩

variable [DecidableEq S]

/-- The loop around the triangle in the plane of `s`. -/
def triLoop (s : S) : Path (0 : S → ℝ × ℝ) 0 where
  toFun t := Pi.single s (planeX t, planeY t)
  continuous_toFun := (continuous_single s).comp
    ((continuous_planeX.comp continuous_subtypeVal).prodMk
      (continuous_planeY.comp continuous_subtypeVal))
  source' := by
    have h : ((0 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_zero]
      norm_num
    change (Pi.single s (planeX ((0 : I) : ℝ), planeY ((0 : I) : ℝ)) : S → ℝ × ℝ) = 0
    rw [planeX_low h, planeY_low h, Set.Icc.coe_zero]
    exact Pi.single_zero s
  target' := by
    have h : 3 / 4 ≤ ((1 : I) : ℝ) := by
      rw [Set.Icc.coe_one]
      norm_num
    have h' : 1 / 2 ≤ ((1 : I) : ℝ) := by
      rw [Set.Icc.coe_one]
      norm_num
    change (Pi.single s (planeX ((1 : I) : ℝ), planeY ((1 : I) : ℝ)) : S → ℝ × ℝ) = 0
    rw [planeX_high h', planeY_high h (1 : I).2.2, Set.Icc.coe_one, sub_self, mul_one, sub_self]
    exact Pi.single_zero s

theorem triLoop_apply (s : S) (t : I) : triLoop s t = Pi.single s (planeX t, planeY t) := rfl

theorem single_affine (s : S) {t : ℝ} {p a b : ℝ × ℝ} (h : p = t • a + b) :
    (Pi.single s p : S → ℝ × ℝ) =
      t • (Pi.single s a : S → ℝ × ℝ) + (Pi.single s b : S → ℝ × ℝ) := by
  have h1 : (Pi.single s (t • a + b) : S → ℝ × ℝ) =
      (Pi.single s (t • a) : S → ℝ × ℝ) + (Pi.single s b : S → ℝ × ℝ) :=
    map_add (LinearMap.single ℝ (fun _ : S ↦ ℝ × ℝ) s) (t • a) b
  have h2 : (Pi.single s (t • a) : S → ℝ × ℝ) = t • (Pi.single s a : S → ℝ × ℝ) :=
    map_smul (LinearMap.single ℝ (fun _ : S ↦ ℝ × ℝ) s) t a
  rw [h, h1, h2]

theorem piecewiseAffine_triLoop (s : S) : PiecewiseAffine (triLoop s) := by
  refine ⟨{Set.Iic (1 / 2), Set.Icc (1 / 2) (3 / 4), Set.Ici (3 / 4)}, Set.toFinite _, ?_,
    fun t ↦ ?_, ?_⟩
  · rintro C (rfl | rfl | rfl)
    · exact ⟨isClosed_Iic, Set.ordConnected_Iic⟩
    · exact ⟨isClosed_Icc, Set.ordConnected_Icc⟩
    · exact ⟨isClosed_Ici, Set.ordConnected_Ici⟩
  · rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · rcases le_total (t : ℝ) (3 / 4) with h' | h'
      · exact ⟨_, Or.inr (Or.inl rfl), h, h'⟩
      · exact ⟨_, Or.inr (Or.inr rfl), h'⟩
  · rintro C (rfl | rfl | rfl)
    · refine ⟨(Pi.single s ((1, 0) : ℝ × ℝ) : S → ℝ × ℝ),
        (Pi.single s ((0, 0) : ℝ × ℝ) : S → ℝ × ℝ), fun t ht ↦
        (triLoop_apply s t).trans (single_affine s ?_)⟩
      have h : (t : ℝ) ≤ 1 / 2 := ht
      rw [planeX_low h, planeY_low h]
      exact Prod.ext (by change (t : ℝ) = t * 1 + 0; ring) (by change (0 : ℝ) = t * 0 + 0; ring)
    · refine ⟨(Pi.single s ((-1, 2) : ℝ × ℝ) : S → ℝ × ℝ),
        (Pi.single s ((1, -1) : ℝ × ℝ) : S → ℝ × ℝ), fun t ht ↦
        (triLoop_apply s t).trans (single_affine s ?_)⟩
      have h : 1 / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4 := ht
      rw [planeX_high h.1, planeY_mid h.1 h.2]
      exact Prod.ext (by change 1 - (t : ℝ) = t * (-1) + 1; ring)
        (by change 2 * (t : ℝ) - 1 = t * 2 + (-1); ring)
    · refine ⟨(Pi.single s ((-1, -2) : ℝ × ℝ) : S → ℝ × ℝ),
        (Pi.single s ((1, 2) : ℝ × ℝ) : S → ℝ × ℝ), fun t ht ↦
        (triLoop_apply s t).trans (single_affine s ?_)⟩
      have h : 3 / 4 ≤ (t : ℝ) := ht
      rw [planeX_high (by linarith), planeY_high h t.2.2]
      exact Prod.ext (by change 1 - (t : ℝ) = t * (-1) + 1; ring)
        (by change 2 - 2 * (t : ℝ) = t * (-2) + 2; ring)

/-- The wedge of circles as a union of triangles. -/
def wedgeEmb : C(Wedge S, S → ℝ × ℝ) := Wedge.out triLoop

theorem wedgeEmb_loop (s : S) (t : I) : wedgeEmb (Wedge.loop s t) = triLoop s t := rfl

theorem wedgeEmb_pt : wedgeEmb (Wedge.pt S) = 0 := rfl

theorem wedgeEmb_wordPath (w : List (S × Bool)) (t : I) :
    wedgeEmb (wordPath Wedge.loop w t) = wordPath triLoop w t :=
  wordPath_map (f := wedgeEmb (S := S)) wedgeEmb_pt wedgeEmb_loop w t

theorem wedgeEmb_injective : Function.Injective (wedgeEmb (S := S)) := by
  -- the value at an inner point of a loop is not zero at the place of its letter
  have hpos : ∀ (s : S) (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (triLoop s t s).1 := by
    intro s t h0 h1
    rw [triLoop_apply, Pi.single_eq_same]
    exact planeX_pos h0 h1
  intro w w' h
  rcases wedge_cases w with rfl | ⟨s, t, rfl, ht0, ht1⟩ <;>
    rcases wedge_cases w' with rfl | ⟨s', t', rfl, ht0', ht1'⟩
  · rfl
  · have h1 := hpos s' t' ht0' ht1'
    rw [← wedgeEmb_loop, ← h, wedgeEmb_pt] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 := hpos s t ht0 ht1
    rw [← wedgeEmb_loop, h, wedgeEmb_pt] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [wedgeEmb_loop, wedgeEmb_loop] at h
    by_cases hs : s = s'
    · subst hs
      have h1 := congrFun h s
      rw [triLoop_apply, triLoop_apply, Pi.single_eq_same, Pi.single_eq_same] at h1
      have h2 : t = t' := Subtype.ext
        (plane_injective ht1 ht1' (congrArg Prod.fst h1) (congrArg Prod.snd h1))
      rw [h2]
    · have h1 := hpos s t ht0 ht1
      rw [h, triLoop_apply, Pi.single_eq_of_ne hs] at h1
      exact absurd h1 (lt_irrefl _)

end Triangle

/-! ## Coordinates on the square -/

section Square

/-- The square with the coordinates of `[-1, 1]²`. -/
def sq (u t : I) : ℝ × ℝ := (2 * (u : ℝ) - 1, 2 * (t : ℝ) - 1)

theorem clamp_val {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : (clamp a : ℝ) = a :=
  congrArg Subtype.val (clamp_coe ⟨a, h0, h1⟩)

theorem abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

theorem norm_le_one {v : ℝ × ℝ} (h1 : |v.1| ≤ 1) (h2 : |v.2| ≤ 1) : ‖v‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le h1 h2

theorem norm_sq_le (u t : I) : ‖sq u t‖ ≤ 1 :=
  norm_le_one (abs_two_mul_sub_one_le u) (abs_two_mul_sub_one_le t)

theorem norm_eq_one_of_fst {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) (h1 : |v.1| = 1) : ‖v‖ = 1 :=
  le_antisymm h (h1.symm.le.trans (norm_fst_le v))

theorem norm_eq_one_of_snd {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) (h1 : |v.2| = 1) : ‖v‖ = 1 :=
  le_antisymm h (h1.symm.le.trans (norm_snd_le v))

theorem abs_fst_le {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : |v.1| ≤ 1 := (norm_fst_le v).trans h

theorem abs_snd_le {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : |v.2| ≤ 1 := (norm_snd_le v).trans h

theorem exists_sq {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : ∃ u t : I, sq u t = v := by
  have h1 := abs_le.mp (abs_fst_le h)
  have h2 := abs_le.mp (abs_snd_le h)
  refine ⟨⟨(v.1 + 1) / 2, by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨(v.2 + 1) / 2, by linarith [h2.1], by linarith [h2.2]⟩, Prod.ext ?_ ?_⟩
  · change 2 * ((v.1 + 1) / 2) - 1 = v.1
    ring
  · change 2 * ((v.2 + 1) / 2) - 1 = v.2
    ring

theorem sq_injective {u t u' t' : I} (h : sq u t = sq u' t') : u = u' ∧ t = t' := by
  have h1 : 2 * (u : ℝ) - 1 = 2 * (u' : ℝ) - 1 := congrArg Prod.fst h
  have h2 : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg Prod.snd h
  exact ⟨Subtype.ext (by linarith), Subtype.ext (by linarith)⟩

theorem continuous_sq : Continuous fun q : I × I ↦ sq q.1 q.2 := by
  unfold sq
  fun_prop

/-- The radius of a point, but at least one half. -/
def rad (v : ℝ × ℝ) : ℝ := max ‖v‖ (1 / 2)

theorem rad_pos (v : ℝ × ℝ) : 0 < rad v := lt_max_of_lt_right (by norm_num)

theorem half_le_rad (v : ℝ × ℝ) : 1 / 2 ≤ rad v := le_max_right _ _

theorem rad_le_one {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : rad v ≤ 1 := max_le h (by norm_num)

theorem continuous_rad : Continuous rad :=
  Continuous.max (f := fun v : ℝ × ℝ ↦ ‖v‖) (g := fun _ ↦ 1 / 2) continuous_norm continuous_const

/-- The pairs `(s, p)` that belong to points of the square: an inner point has `s = 0`, and
otherwise `p` is on the boundary. -/
def Good (s : ℝ) (p : ℝ × ℝ) : Prop := (s = 0 ∧ ‖p‖ ≤ 1) ∨ ‖p‖ = 1

theorem Good.norm_le {s : ℝ} {p : ℝ × ℝ} (h : Good s p) : ‖p‖ ≤ 1 :=
  h.elim (fun h ↦ h.2) fun h ↦ h.le

theorem good_rad (v : ℝ × ℝ) : Good (2 * rad v - 1) ((rad v)⁻¹ • v) := by
  rcases le_total ‖v‖ (1 / 2) with h | h
  · have hr : rad v = 1 / 2 := max_eq_right h
    have h2 : ‖(1 / 2 : ℝ)⁻¹‖ = 2 := by norm_num
    refine Or.inl ⟨by rw [hr]; norm_num, ?_⟩
    rw [norm_smul, hr, h2]
    linarith
  · have hr : rad v = ‖v‖ := max_eq_left h
    have hv : ‖v‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
    refine Or.inr ?_
    rw [norm_smul, hr, norm_inv, norm_norm, inv_mul_cancel₀ hv]

theorem rad_smul_of_good {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h : Good s p) :
    rad (((s + 1) / 2) • p) = (s + 1) / 2 := by
  have hs : 0 ≤ (s + 1) / 2 := by linarith
  rw [rad, norm_smul, Real.norm_of_nonneg hs]
  rcases h with ⟨h1, hp⟩ | hp
  · have h2 : (s + 1) / 2 = 1 / 2 := by rw [h1, zero_add]
    rw [h2]
    exact max_eq_right (mul_le_of_le_one_right (by norm_num) hp)
  · rw [hp, mul_one]
    exact max_eq_left (by linarith)

end Square

/-! ## Joins -/

section Join

variable {S R : Type}

/-- The space that contains the complex. -/
abbrev Ambient (S R : Type) : Type := (S → ℝ × ℝ) × (R → ℝ × (ℝ × ℝ))

variable [DecidableEq R]

theorem single_same (r : R) (k : ℝ × (ℝ × ℝ)) : (Pi.single r k : R → ℝ × (ℝ × ℝ)) r = k :=
  Pi.single_eq_same (M := fun _ : R ↦ ℝ × (ℝ × ℝ)) r k

theorem single_ne {r r' : R} (h : r' ≠ r) (k : ℝ × (ℝ × ℝ)) :
    (Pi.single r k : R → ℝ × (ℝ × ℝ)) r' = 0 :=
  Pi.single_eq_of_ne (M := fun _ : R ↦ ℝ × (ℝ × ℝ)) h k

/-- The point that divides the segment from `(1, p)` at the place `r` to `x` in the ratio `s`. -/
def join (r : R) (s : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) : Ambient S R :=
  (s • x, Pi.single r (1 - s, (1 - s) • p))

theorem join_one (r : R) (x : S → ℝ × ℝ) (p : ℝ × ℝ) : join r 1 x p = (x, 0) := by
  rw [join, one_smul, sub_self, zero_smul]
  exact Prod.ext rfl (Pi.single_zero r)

theorem join_zero (r : R) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    join r 0 x p = ((0, Pi.single r (1, p)) : Ambient S R) := by
  rw [join, zero_smul, sub_zero, one_smul]

theorem join_eq (r : R) (s : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    join r s x p =
      s • ((x, 0) : Ambient S R) + (1 - s) • ((0, Pi.single r (1, p)) : Ambient S R) := by
  refine Prod.ext ?_ ?_
  · change s • x = s • x + (1 - s) • (0 : S → ℝ × ℝ)
    rw [smul_zero, add_zero]
  · change (Pi.single r (1 - s, (1 - s) • p) : R → ℝ × (ℝ × ℝ)) =
      s • (0 : R → ℝ × (ℝ × ℝ)) + (1 - s) • (Pi.single r ((1 : ℝ), p) : R → ℝ × (ℝ × ℝ))
    have h1 : (Pi.single r ((1 - s) • ((1 : ℝ), p)) : R → ℝ × (ℝ × ℝ)) =
        (1 - s) • (Pi.single r ((1 : ℝ), p) : R → ℝ × (ℝ × ℝ)) :=
      map_smul (LinearMap.single ℝ (fun _ : R ↦ ℝ × (ℝ × ℝ)) r) (1 - s) ((1 : ℝ), p)
    have h2 : (1 - s, (1 - s) • p) = (1 - s) • ((1 : ℝ), p) :=
      Prod.ext (mul_one (1 - s)).symm rfl
    rw [smul_zero, zero_add, ← h1, ← h2]

/-- For fixed `x` and `p` the point `join r s x p` is affine in `s`. -/
theorem join_segment (r : R) (s s' τ : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    (1 - τ) • join r s x p + τ • join r s' x p = join r ((1 - τ) * s + τ * s') x p := by
  rw [join_eq r s, join_eq r s', join_eq r ((1 - τ) * s + τ * s')]
  module

end Join

/-! ## The embedding -/

section Embedding

variable {S R : Type} (rel : R → List (S × Bool))

/-- A point of the complex lies on the wedge of circles or inside a square. -/
theorem pc_cases (P : PC rel) :
    (∃ w, P = PC.skel rel w) ∨ ∃ r u t, P = PC.disc rel r u t ∧ ‖sq u t‖ < 1 := by
  obtain ⟨w | ⟨r, u, t⟩⟩ := P
  · exact Or.inl ⟨w, rfl⟩
  · by_cases hu0 : u = 0
    · subst hu0
      exact Or.inl ⟨wordPath Wedge.loop (rel r) t, Quot.sound (.bottom r t)⟩
    by_cases hu1 : u = 1
    · subst hu1
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.top r t)⟩
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.left r u)⟩
    by_cases ht1 : t = 1
    · subst ht1
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.right r u)⟩
    have hin : ∀ s : I, s ≠ 0 → s ≠ 1 → |2 * (s : ℝ) - 1| < 1 := by
      intro s h0 h1
      have h0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h ↦ h0 (Subtype.ext h.symm)
      have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h ↦ h1 (Subtype.ext h)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine Or.inr ⟨r, u, t, rfl, ?_⟩
    rw [Prod.norm_def]
    exact max_lt (hin u hu0 hu1) (hin t ht0 ht1)

variable [DecidableEq S]

/-- The boundary word of `r` as a loop along the triangles. -/
def wordLoop (r : R) : Path (0 : S → ℝ × ℝ) 0 := wordPath triLoop (rel r)

/-- The boundary word on the side `v.1 = -1`, extended to the plane.  It is zero on the other three
sides of the square. -/
def bdry (r : R) : C(ℝ × ℝ, S → ℝ × ℝ) where
  toFun v := (1 - (clamp ((v.1 + 1) / 2) : ℝ)) • wordLoop rel r (clamp ((v.2 + 1) / 2))
  continuous_toFun := by
    have h1 : Continuous fun v : ℝ × ℝ ↦ (clamp ((v.1 + 1) / 2) : ℝ) :=
      continuous_subtypeVal.comp (clamp.continuous.comp (by fun_prop))
    have h2 : Continuous fun v : ℝ × ℝ ↦ wordLoop rel r (clamp ((v.2 + 1) / 2)) :=
      (wordLoop rel r).continuous.comp (clamp.continuous.comp (by fun_prop))
    exact (continuous_const.sub h1).smul h2

theorem bdry_apply (r : R) (v : ℝ × ℝ) : bdry rel r v =
    (1 - (clamp ((v.1 + 1) / 2) : ℝ)) • wordLoop rel r (clamp ((v.2 + 1) / 2)) := rfl

theorem bdry_left (r : R) {v : ℝ × ℝ} (h : v.1 = -1) :
    bdry rel r v = wordLoop rel r (clamp ((v.2 + 1) / 2)) := by
  rw [bdry_apply, h, clamp_of_nonpos (a := (-1 + 1) / 2) (by norm_num), Set.Icc.coe_zero, sub_zero,
    one_smul]

theorem bdry_right (r : R) {v : ℝ × ℝ} (h : v.1 = 1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_one_le (a := (1 + 1) / 2) (by norm_num), Set.Icc.coe_one, sub_self,
    zero_smul]

theorem bdry_bottom (r : R) {v : ℝ × ℝ} (h : v.2 = -1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_nonpos (a := (-1 + 1) / 2) (by norm_num), Path.source, smul_zero]

theorem bdry_top (r : R) {v : ℝ × ℝ} (h : v.2 = 1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_one_le (a := (1 + 1) / 2) (by norm_num), Path.target, smul_zero]

variable [DecidableEq R]

/-- The image of the point `v` of the square of `r`. -/
def discPt (r : R) (v : ℝ × ℝ) : Ambient S R :=
  join r (2 * rad v - 1) (bdry rel r ((rad v)⁻¹ • v)) ((rad v)⁻¹ • v)

theorem continuous_discPt (r : R) : Continuous (discPt rel r) := by
  have h1 : Continuous fun v : ℝ × ℝ ↦ 2 * rad v - 1 :=
    (continuous_const.mul continuous_rad).sub continuous_const
  have h2 : Continuous fun v : ℝ × ℝ ↦ (rad v)⁻¹ • v :=
    (continuous_rad.inv₀ fun v ↦ (rad_pos v).ne').smul continuous_id
  have h3 : Continuous fun v : ℝ × ℝ ↦ 1 - (2 * rad v - 1) := continuous_const.sub h1
  exact (h1.smul ((bdry rel r).continuous.comp h2)).prodMk
    ((continuous_single r).comp (h3.prodMk (h3.smul h2)))

theorem discPt_of_norm_one (r : R) {v : ℝ × ℝ} (h : ‖v‖ = 1) :
    discPt rel r v = (bdry rel r v, 0) := by
  have hr : rad v = 1 := by
    rw [rad, h]
    exact max_eq_left (by norm_num)
  have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [discPt, hr, inv_one, one_smul, h1, join_one]

theorem discPt_eq_join (r : R) {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h : Good s p) :
    discPt rel r (((s + 1) / 2) • p) = join r s (bdry rel r p) p := by
  have hs : 0 < (s + 1) / 2 := by linarith
  have h1 : 2 * ((s + 1) / 2) - 1 = s := by ring
  rw [discPt, rad_smul_of_good h0 h, inv_smul_smul₀ hs.ne', h1]

/-- The embedding of the complex. -/
def emb : C(PC rel, Ambient S R) where
  toFun := Quot.lift
    (Sum.elim (fun w ↦ (wedgeEmb w, 0)) fun q ↦ discPt rel q.1 (sq q.2.1 q.2.2)) (by
    have hside : ∀ (r : R) (u t : I), ‖sq u t‖ = 1 → bdry rel r (sq u t) = 0 →
        discPt rel r (sq u t) = (wedgeEmb (Wedge.pt S), 0) := by
      intro r u t h h'
      rw [discPt_of_norm_one rel r h, h', wedgeEmb_pt]
    have hzero : 2 * ((0 : I) : ℝ) - 1 = -1 := by
      rw [Set.Icc.coe_zero]
      norm_num
    have hone : 2 * ((1 : I) : ℝ) - 1 = 1 := by
      rw [Set.Icc.coe_one]
      norm_num
    have habs : |2 * ((0 : I) : ℝ) - 1| = 1 := by rw [hzero, abs_neg, abs_one]
    have habs' : |2 * ((1 : I) : ℝ) - 1| = 1 := by rw [hone, abs_one]
    rintro _ _ (⟨r, t⟩ | ⟨r, t⟩ | ⟨r, u⟩ | ⟨r, u⟩)
    · change discPt rel r (sq 0 t) = (wedgeEmb (wordPath Wedge.loop (rel r) t), 0)
      have h1 : ‖sq 0 t‖ = 1 := norm_eq_one_of_fst (norm_sq_le 0 t) habs
      have h2 : ((sq 0 t).2 + 1) / 2 = (t : ℝ) := by
        change (2 * (t : ℝ) - 1 + 1) / 2 = t
        ring
      rw [discPt_of_norm_one rel r h1, bdry_left rel r (v := sq 0 t) hzero, h2, clamp_coe,
        wedgeEmb_wordPath, wordLoop]
    · exact hside r 1 t (norm_eq_one_of_fst (norm_sq_le 1 t) habs')
        (bdry_right rel r (v := sq 1 t) hone)
    · exact hside r u 0 (norm_eq_one_of_snd (norm_sq_le u 0) habs)
        (bdry_bottom rel r (v := sq u 0) hzero)
    · exact hside r u 1 (norm_eq_one_of_snd (norm_sq_le u 1) habs')
        (bdry_top rel r (v := sq u 1) hone))
  continuous_toFun := continuous_quot_lift _
    ((wedgeEmb.continuous.prodMk continuous_const).sumElim
      (continuous_sigma fun r ↦ (continuous_discPt rel r).comp continuous_sq))

theorem emb_skel (w : Wedge S) : emb rel (PC.skel rel w) = (wedgeEmb w, 0) := rfl

theorem emb_disc (r : R) (u t : I) : emb rel (PC.disc rel r u t) = discPt rel r (sq u t) := rfl

theorem emb_injective : Function.Injective (emb rel) := by
  have hpos : ∀ v : ℝ × ℝ, ‖v‖ < 1 → 0 < 1 - (2 * rad v - 1) := by
    intro v hv
    have : rad v < 1 := max_lt hv (by norm_num)
    linarith
  have hval : ∀ (r : R) (v : ℝ × ℝ), (discPt rel r v).2 r =
      (1 - (2 * rad v - 1), (1 - (2 * rad v - 1)) • (rad v)⁻¹ • v) := fun r v ↦ single_same r _
  -- an inner point of a square is not on the wedge
  have hne : ∀ (r : R) (v : ℝ × ℝ) (x : S → ℝ × ℝ), ‖v‖ < 1 → discPt rel r v ≠ (x, 0) := by
    intro r v x hv h
    have h1 := congrArg (fun z : Ambient S R ↦ (z.2 r).1) h
    change ((discPt rel r v).2 r).1 = 0 at h1
    rw [hval] at h1
    exact (hpos v hv).ne' h1
  intro P P' h
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩ <;>
    rcases pc_cases rel P' with ⟨w', rfl⟩ | ⟨r', u', t', rfl, hv'⟩
  · rw [emb_skel, emb_skel] at h
    rw [wedgeEmb_injective (congrArg Prod.fst h)]
  · rw [emb_skel, emb_disc] at h
    exact absurd h.symm (hne r' _ _ hv')
  · rw [emb_skel, emb_disc] at h
    exact absurd h (hne r _ _ hv)
  · rw [emb_disc, emb_disc] at h
    have h1 := congrArg (fun z : Ambient S R ↦ z.2 r) h
    change (discPt rel r (sq u t)).2 r = (discPt rel r' (sq u' t')).2 r at h1
    by_cases hr : r = r'
    · subst hr
      rw [hval, hval] at h1
      have h2 : 1 - (2 * rad (sq u t) - 1) = 1 - (2 * rad (sq u' t') - 1) := congrArg Prod.fst h1
      have h3 : (1 - (2 * rad (sq u t) - 1)) • (rad (sq u t))⁻¹ • sq u t =
          (1 - (2 * rad (sq u' t') - 1)) • (rad (sq u' t'))⁻¹ • sq u' t' := congrArg Prod.snd h1
      have h4 : rad (sq u t) = rad (sq u' t') := by linarith
      rw [← h4] at h3
      have h5 := smul_right_injective (ℝ × ℝ) (hpos _ hv).ne' h3
      have h6 := smul_right_injective (ℝ × ℝ) (inv_ne_zero (rad_pos (sq u t)).ne') h5
      obtain ⟨h7, h8⟩ := sq_injective h6
      rw [h7, h8]
    · have h2 : (discPt rel r' (sq u' t')).2 r = 0 := single_ne hr _
      rw [hval, h2] at h1
      exact absurd (congrArg Prod.fst h1) (hpos _ hv).ne'

/-- The points `join r s x p` with `x` on the boundary word at `p` are in the image. -/
theorem join_mem_range (r : R) {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : Good s p) :
    join r s (bdry rel r p) p ∈ Set.range (emb rel) := by
  have hs : 0 ≤ (s + 1) / 2 := by linarith
  have hn : ‖((s + 1) / 2) • p‖ ≤ 1 := by
    have hs' : (s + 1) / 2 ≤ 1 := by linarith
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans h.norm_le
  obtain ⟨u, t, hut⟩ := exists_sq hn
  refine ⟨PC.disc rel r u t, ?_⟩
  rw [emb_disc, hut, discPt_eq_join rel r h0 h]

end Embedding

/-! ## The retraction -/

section Retraction

/-- `0` up to `1/4` and `1` from `1/2` on. -/
def cut (h : ℝ) : ℝ := (clamp (4 * h - 1) : ℝ)

theorem continuous_cut : Continuous cut :=
  continuous_subtypeVal.comp (clamp.continuous.comp (by fun_prop))

theorem cut_nonneg (h : ℝ) : 0 ≤ cut h := (clamp (4 * h - 1)).2.1

theorem cut_le_one (h : ℝ) : cut h ≤ 1 := (clamp (4 * h - 1)).2.2

theorem cut_low {h : ℝ} (hh : h ≤ 1 / 4) : cut h = 0 := by
  rw [cut, clamp_of_nonpos (by linarith), Set.Icc.coe_zero]

theorem cut_high {h : ℝ} (hh : 1 / 2 ≤ h) : cut h = 1 := by
  rw [cut, clamp_of_one_le (by linarith), Set.Icc.coe_one]

theorem cut_zero : cut 0 = 0 := cut_low (by norm_num)

/-- The direction of a point at the place `r`, computed so that it is continuous at zero. -/
def dirPt (k : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (max k.1 (1 / 4))⁻¹ • k.2

theorem continuous_dirPt : Continuous dirPt := by
  have h1 : Continuous fun k : ℝ × (ℝ × ℝ) ↦ max k.1 (1 / 4) := continuous_fst.max continuous_const
  exact (h1.inv₀ fun _ ↦ (lt_max_of_lt_right (by norm_num)).ne').smul continuous_snd

theorem dirPt_join {h : ℝ} (hh : 1 / 4 ≤ h) (p : ℝ × ℝ) : dirPt (h, h • p) = p := by
  have h0 : h ≠ 0 := (lt_of_lt_of_le (by norm_num) hh).ne'
  change (max h (1 / 4))⁻¹ • h • p = p
  rw [max_eq_left hh, inv_smul_smul₀ h0]

variable {S R : Type} [Fintype R] [DecidableEq S] (rel : R → List (S × Bool))

/-- The retraction, as a map of the whole space. -/
def retr : C(Ambient S R, Ambient S R) where
  toFun z :=
    (((1 - ∑ r, cut (z.2 r).1) / max (1 - ∑ r, (z.2 r).1) (1 / 2)) • z.1 +
        ∑ r, (min 1 (2 - 2 * (z.2 r).1) * cut (z.2 r).1) • bdry rel r (dirPt (z.2 r)),
      fun r ↦ (max 0 (2 * (z.2 r).1 - 1), max 0 (2 * (z.2 r).1 - 1) • dirPt (z.2 r)))
  continuous_toFun := by
    have hk : ∀ r, Continuous fun z : Ambient S R ↦ z.2 r := fun r ↦
      (continuous_apply r).comp continuous_snd
    have hh : ∀ r, Continuous fun z : Ambient S R ↦ (z.2 r).1 := fun r ↦
      continuous_fst.comp (hk r)
    have hd : ∀ r, Continuous fun z : Ambient S R ↦ dirPt (z.2 r) := fun r ↦
      continuous_dirPt.comp (hk r)
    have hc : ∀ r, Continuous fun z : Ambient S R ↦ cut (z.2 r).1 := fun r ↦
      continuous_cut.comp (hh r)
    have hm : ∀ r, Continuous fun z : Ambient S R ↦ max 0 (2 * (z.2 r).1 - 1) := fun r ↦
      continuous_const.max ((continuous_const.mul (hh r)).sub continuous_const)
    have hn : ∀ r, Continuous fun z : Ambient S R ↦ min 1 (2 - 2 * (z.2 r).1) := fun r ↦
      continuous_const.min (continuous_const.sub (continuous_const.mul (hh r)))
    have hq : Continuous fun z : Ambient S R ↦ max (1 - ∑ r, (z.2 r).1) (1 / 2) :=
      (continuous_const.sub (continuous_finsetSum _ fun r _ ↦ hh r)).max continuous_const
    have h1 : Continuous fun z : Ambient S R ↦
        (1 - ∑ r, cut (z.2 r).1) / max (1 - ∑ r, (z.2 r).1) (1 / 2) :=
      (continuous_const.sub (continuous_finsetSum _ fun r _ ↦ hc r)).div hq
        fun _ ↦ (lt_max_of_lt_right (by norm_num)).ne'
    have h2 : Continuous fun z : Ambient S R ↦
        ∑ r, (min 1 (2 - 2 * (z.2 r).1) * cut (z.2 r).1) • bdry rel r (dirPt (z.2 r)) :=
      continuous_finsetSum _ fun r _ ↦
        ((hn r).mul (hc r)).smul ((bdry rel r).continuous.comp (hd r))
    exact ((h1.smul continuous_fst).add h2).prodMk
      (continuous_pi fun r ↦ (hm r).prodMk ((hm r).smul (hd r)))

theorem retr_apply (x : S → ℝ × ℝ) (k : R → ℝ × (ℝ × ℝ)) : retr rel (x, k) =
    (((1 - ∑ r, cut (k r).1) / max (1 - ∑ r, (k r).1) (1 / 2)) • x +
        ∑ r, (min 1 (2 - 2 * (k r).1) * cut (k r).1) • bdry rel r (dirPt (k r)),
      fun r ↦ (max 0 (2 * (k r).1 - 1), max 0 (2 * (k r).1 - 1) • dirPt (k r))) := rfl

/-- Points of the wedge do not move. -/
theorem retr_wedge (x : S → ℝ × ℝ) : retr rel (x, 0) = (x, 0) := by
  have h4 : max 0 (2 * (0 : ℝ) - 1) = 0 := max_eq_left (by norm_num)
  have h5 : max (1 - (0 : ℝ)) (1 / 2) = 1 := by
    rw [sub_zero]
    exact max_eq_left (by norm_num)
  rw [retr_apply]
  refine Prod.ext ?_ (funext fun r ↦ Prod.ext h4 ?_)
  · change ((1 - ∑ _r : R, cut 0) / max (1 - ∑ _r : R, (0 : ℝ)) (1 / 2)) • x +
      ∑ r : R, (min 1 (2 - 2 * (0 : ℝ)) * cut 0) • bdry rel r (dirPt 0) = x
    rw [cut_zero, Finset.sum_const_zero, h5, sub_zero, div_one, one_smul]
    simp only [mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  · change max 0 (2 * (0 : ℝ) - 1) • dirPt 0 = 0
    rw [h4, zero_smul]

variable [DecidableEq R]

/-- The retraction at a point with only one place in use. -/
theorem retr_single (x : S → ℝ × ℝ) (r : R) (k : ℝ × (ℝ × ℝ)) :
    retr rel (x, Pi.single r k) =
      (((1 - cut k.1) / max (1 - k.1) (1 / 2)) • x +
          (min 1 (2 - 2 * k.1) * cut k.1) • bdry rel r (dirPt k),
        Pi.single r (max 0 (2 * k.1 - 1), max 0 (2 * k.1 - 1) • dirPt k)) := by
  rw [retr_apply]
  generalize hK : (Pi.single r k : R → ℝ × (ℝ × ℝ)) = K
  have hr : K r = k := by rw [← hK, single_same]
  have hs : ∀ r', r' ≠ r → K r' = 0 := fun r' hr' ↦ by rw [← hK, single_ne hr']
  have h1 : ∑ r', cut (K r').1 = cut k.1 := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero, cut_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have h2 : ∑ r', (K r').1 = k.1 := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have h3 : ∑ r', (min 1 (2 - 2 * (K r').1) * cut (K r').1) • bdry rel r' (dirPt (K r')) =
      (min 1 (2 - 2 * k.1) * cut k.1) • bdry rel r (dirPt k) := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero, cut_zero, mul_zero, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  rw [h1, h2, h3]
  refine Prod.ext rfl (funext fun r' ↦ ?_)
  change (max 0 (2 * (K r').1 - 1), max 0 (2 * (K r').1 - 1) • dirPt (K r')) =
    (Pi.single r (max 0 (2 * k.1 - 1), max 0 (2 * k.1 - 1) • dirPt k) : R → ℝ × (ℝ × ℝ)) r'
  by_cases hr' : r' = r
  · rw [hr', hr, single_same]
  · have h4 : max 0 (2 * (0 : ℝ) - 1) = 0 := max_eq_left (by norm_num)
    have h5 : max 0 (2 * (0 : ℝ) - 1) • dirPt 0 = 0 := by rw [h4, zero_smul]
    rw [hs r' hr', single_ne hr']
    exact Prod.ext h4 h5

/-- Near the disc the retraction stretches the join. -/
theorem retr_join_low (r : R) {s : ℝ} (h1 : s ≤ 1 / 2) (x : S → ℝ × ℝ)
    (p : ℝ × ℝ) : retr rel (join r s x p) = join r (2 * s) (bdry rel r p) p := by
  have hc : cut (1 - s) = 1 := cut_high (by linarith)
  have hm : max 0 (2 * (1 - s) - 1) = 1 - 2 * s := by
    rw [max_eq_right (by linarith)]
    ring
  have hn : min 1 (2 - 2 * (1 - s)) = 2 * s := by
    rw [min_eq_right (by linarith)]
    ring
  rw [join, retr_single, dirPt_join (by linarith)]
  change (((1 - cut (1 - s)) / max (1 - (1 - s)) (1 / 2)) • s • x +
      (min 1 (2 - 2 * (1 - s)) * cut (1 - s)) • bdry rel r p,
    (Pi.single r (max 0 (2 * (1 - s) - 1), max 0 (2 * (1 - s) - 1) • p) :
      R → ℝ × (ℝ × ℝ))) = join r (2 * s) (bdry rel r p) p
  rw [hc, hm, hn, sub_self, zero_div, zero_smul, zero_add, mul_one, join]

/-- Near the wedge the retraction ends on the wedge. -/
theorem retr_join_high (r : R) {s : ℝ} (h0 : 1 / 2 ≤ s) (x : S → ℝ × ℝ)
    (p : ℝ × ℝ) : ∃ τ : I, retr rel (join r s x p) =
      ((1 - (τ : ℝ)) • x + (τ : ℝ) • bdry rel r p, 0) := by
  refine ⟨⟨cut (1 - s), cut_nonneg _, cut_le_one _⟩, ?_⟩
  have hs : s ≠ 0 := (lt_of_lt_of_le (by norm_num) h0).ne'
  have hm : max 0 (2 * (1 - s) - 1) = 0 := max_eq_left (by linarith)
  have hn : min 1 (2 - 2 * (1 - s)) = 1 := min_eq_left (by linarith)
  have hq : max (1 - (1 - s)) (1 / 2) = s := by
    rw [sub_sub_cancel]
    exact max_eq_left h0
  have hd : cut (1 - s) • bdry rel r (dirPt (1 - s, (1 - s) • p)) = cut (1 - s) • bdry rel r p := by
    rcases le_total (1 / 4) (1 - s) with h | h
    · rw [dirPt_join h]
    · rw [cut_low h, zero_smul, zero_smul]
  rw [join, retr_single]
  change (((1 - cut (1 - s)) / max (1 - (1 - s)) (1 / 2)) • s • x +
      (min 1 (2 - 2 * (1 - s)) * cut (1 - s)) • bdry rel r (dirPt (1 - s, (1 - s) • p)),
    (Pi.single r (max 0 (2 * (1 - s) - 1),
      max 0 (2 * (1 - s) - 1) • dirPt (1 - s, (1 - s) • p)) : R → ℝ × (ℝ × ℝ))) =
    (((1 - cut (1 - s)) • x + cut (1 - s) • bdry rel r p, 0) : Ambient S R)
  rw [hm, hn, hq, one_mul, hd, smul_smul, div_mul_cancel₀ _ hs, zero_smul]
  exact Prod.ext rfl (Pi.single_zero r)

end Retraction

/-! ## The convex sets -/

section Cells

/-- The union of the segments between two compact sets is compact. -/
theorem isCompact_convexJoin {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousSMul ℝ T] {A B : Set T} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  have h : convexJoin ℝ A B = (fun q : ℝ × T × T ↦ (1 - q.1) • q.2.1 + q.1 • q.2.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ A ×ˢ B) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨a, ha, b, hb, hz⟩
      rw [segment_eq_image] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      exact ⟨(θ, a, b), ⟨hθ, ha, hb⟩, rfl⟩
    · rintro ⟨⟨θ, a, b⟩, ⟨hθ, ha, hb⟩, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      rw [segment_eq_image]
      exact ⟨θ, hθ, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

variable {S R : Type}

section Sides

variable [DecidableEq S] (rel : R → List (S × Bool))

/-- A piece `q.1` of the boundary of the square of `r`, and a convex part `q.2` of the wedge that
contains the boundary word along this piece. -/
structure IsSide (r : R) (q : Set (ℝ × ℝ) × Set (S → ℝ × ℝ)) : Prop where
  compact₁ : IsCompact q.1
  convex₁ : Convex ℝ q.1
  compact₂ : IsCompact q.2
  convex₂ : Convex ℝ q.2
  norm_eq : ∀ p ∈ q.1, ‖p‖ = 1
  bdry_mem : ∀ p ∈ q.1, bdry rel r p ∈ q.2
  subset : q.2 ⊆ Set.range (wedgeEmb (S := S))

/-- A piece of the boundary along which the boundary word is zero. -/
theorem isSide_zero {r : R} {D : Set (ℝ × ℝ)} (h1 : IsCompact D) (h2 : Convex ℝ D)
    (h3 : ∀ p ∈ D, ‖p‖ = 1) (h4 : ∀ p ∈ D, bdry rel r p = 0) : IsSide rel r (D, {0}) where
  compact₁ := h1
  convex₁ := h2
  compact₂ := isCompact_singleton
  convex₂ := convex_singleton _
  norm_eq := h3
  bdry_mem := h4
  subset := by
    rintro _ rfl
    exact ⟨Wedge.pt S, wedgeEmb_pt⟩

/-- The part over `C` of the side that carries the boundary word. -/
def side (r : R) (C : Set ℝ) : Set (ℝ × ℝ) × Set (S → ℝ × ℝ) :=
  (({-1} : Set ℝ) ×ˢ (Set.Icc (-1 : ℝ) 1 ∩ (fun b : ℝ ↦ (b + 1) / 2) ⁻¹' C),
    wordLoop rel r '' {t : I | (t : ℝ) ∈ C})

theorem isSide_side {r : R} {C : Set ℝ} (hC : IsClosed C ∧ C.OrdConnected) {a b : S → ℝ × ℝ}
    (hab : ∀ t : I, (t : ℝ) ∈ C → wordLoop rel r t = (t : ℝ) • a + b) :
    IsSide rel r (side rel r C) := by
  obtain ⟨hcomp, hconv⟩ := piece_compact_convex hC hab
  have hcont : Continuous fun b : ℝ ↦ (b + 1) / 2 := by fun_prop
  have hmono : Monotone fun b : ℝ ↦ (b + 1) / 2 := fun a b h ↦
    (by linarith : (a + 1) / 2 ≤ (b + 1) / 2)
  refine ⟨isCompact_singleton.prod (isCompact_Icc.inter_right (hC.1.preimage hcont)),
    (convex_singleton _).prod (convex_iff_ordConnected.mpr
      (Set.ordConnected_Icc.inter (hC.2.preimage_mono hmono))), hcomp, hconv, ?_, ?_, ?_⟩
  · rintro p ⟨ha, hb, -⟩
    have ha' : p.1 = -1 := ha
    have h1 : |p.1| = 1 := by rw [ha', abs_neg, abs_one]
    exact norm_eq_one_of_fst (norm_le_one h1.le (abs_le.mpr hb)) h1
  · rintro p ⟨ha, hb, hbC⟩
    have ha' : p.1 = -1 := ha
    have hb' : -1 ≤ p.2 ∧ p.2 ≤ 1 := hb
    refine ⟨clamp ((p.2 + 1) / 2), ?_, (bdry_left rel r ha').symm⟩
    change (clamp ((p.2 + 1) / 2) : ℝ) ∈ C
    rw [clamp_val (by linarith [hb'.1]) (by linarith [hb'.2])]
    exact hbC
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨wordPath Wedge.loop (rel r) t, wedgeEmb_wordPath (rel r) t⟩

/-- Finitely many such pieces cover the boundary of the square. -/
theorem exists_sides (r : R) : ∃ 𝒮 : Set (Set (ℝ × ℝ) × Set (S → ℝ × ℝ)), 𝒮.Finite ∧
    (∀ q ∈ 𝒮, IsSide rel r q) ∧ ∀ p, ‖p‖ = 1 → ∃ q ∈ 𝒮, p ∈ q.1 := by
  obtain ⟨𝒞, hfin, hC, hcov, haff⟩ := piecewiseAffine_wordPath piecewiseAffine_triLoop (rel r)
  have hJ : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hJ' : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc _ _
  refine ⟨{(({1} : Set ℝ) ×ˢ Set.Icc (-1 : ℝ) 1, {0}),
    (Set.Icc (-1 : ℝ) 1 ×ˢ ({-1} : Set ℝ), {0}),
    (Set.Icc (-1 : ℝ) 1 ×ˢ ({1} : Set ℝ), {0})} ∪ side rel r '' 𝒞,
    (Set.toFinite _).union (hfin.image _), ?_, ?_⟩
  · rintro _ ((rfl | rfl | rfl) | ⟨C, hCm, rfl⟩)
    · refine isSide_zero rel (isCompact_singleton.prod hJ) ((convex_singleton _).prod hJ') ?_ ?_
      · rintro p ⟨ha, hb⟩
        have ha' : p.1 = 1 := ha
        have h1 : |p.1| = 1 := by rw [ha', abs_one]
        exact norm_eq_one_of_fst (norm_le_one h1.le (abs_le.mpr hb)) h1
      · rintro p ⟨ha, -⟩
        exact bdry_right rel r (v := p) ha
    · refine isSide_zero rel (hJ.prod isCompact_singleton) (hJ'.prod (convex_singleton _)) ?_ ?_
      · rintro p ⟨ha, hb⟩
        have hb' : p.2 = -1 := hb
        have h1 : |p.2| = 1 := by rw [hb', abs_neg, abs_one]
        exact norm_eq_one_of_snd (norm_le_one (abs_le.mpr ha) h1.le) h1
      · rintro p ⟨-, hb⟩
        exact bdry_bottom rel r (v := p) hb
    · refine isSide_zero rel (hJ.prod isCompact_singleton) (hJ'.prod (convex_singleton _)) ?_ ?_
      · rintro p ⟨ha, hb⟩
        have hb' : p.2 = 1 := hb
        have h1 : |p.2| = 1 := by rw [hb', abs_one]
        exact norm_eq_one_of_snd (norm_le_one (abs_le.mpr ha) h1.le) h1
      · rintro p ⟨-, hb⟩
        exact bdry_top rel r (v := p) hb
    · obtain ⟨a, b, hab⟩ := haff C hCm
      exact isSide_side rel (hC C hCm) hab
  · intro p hp
    have ha : -1 ≤ p.1 ∧ p.1 ≤ 1 := abs_le.mp (abs_fst_le hp.le)
    have hb : -1 ≤ p.2 ∧ p.2 ≤ 1 := abs_le.mp (abs_snd_le hp.le)
    have hmax : max |p.1| |p.2| = 1 := (Prod.norm_def p).symm.trans hp
    rcases max_choice |p.1| |p.2| with h | h
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · exact ⟨_, Or.inl (Or.inl rfl), h1, hb⟩
      · obtain ⟨C, hCm, htC⟩ := hcov ⟨(p.2 + 1) / 2, by linarith [hb.1], by linarith [hb.2]⟩
        exact ⟨_, Or.inr ⟨C, hCm, rfl⟩, h1, hb, htC⟩
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), ha, h1⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), ha, h1⟩

end Sides

section Plates

variable [DecidableEq R]

/-- The points `(1, p)` at the place `r`, for `p` in `D`. -/
def plate (S : Type) (r : R) (D : Set (ℝ × ℝ)) : Set (Ambient S R) :=
  ({0} : Set (S → ℝ × ℝ)) ×ˢ
    ((fun k ↦ (Pi.single r k : R → ℝ × (ℝ × ℝ))) '' (({1} : Set ℝ) ×ˢ D))

theorem isCompact_plate (r : R) {D : Set (ℝ × ℝ)} (hD : IsCompact D) : IsCompact (plate S r D) :=
  isCompact_singleton.prod ((isCompact_singleton.prod hD).image
    (continuous_single (A := fun _ : R ↦ ℝ × (ℝ × ℝ)) r))

theorem convex_plate (r : R) {D : Set (ℝ × ℝ)} (hD : Convex ℝ D) : Convex ℝ (plate S r D) :=
  (convex_singleton _).prod (((convex_singleton _).prod hD).linear_image
    (LinearMap.single ℝ (fun _ : R ↦ ℝ × (ℝ × ℝ)) r))

/-- A convex part `Q` of the wedge, as a subset of the ambient space. -/
def edge (R : Type) (Q : Set (S → ℝ × ℝ)) : Set (Ambient S R) :=
  Q ×ˢ ({0} : Set (R → ℝ × (ℝ × ℝ)))

theorem mem_convexJoin_plate {r : R} {D : Set (ℝ × ℝ)} {Q : Set (S → ℝ × ℝ)} {z : Ambient S R} :
    z ∈ convexJoin ℝ (edge R Q) (plate S r D) ↔
      ∃ s x p, 0 ≤ s ∧ s ≤ 1 ∧ x ∈ Q ∧ p ∈ D ∧ z = join r s x p := by
  rw [mem_convexJoin]
  constructor
  · rintro ⟨⟨x, k⟩, ⟨hx, hk⟩, ⟨x', k'⟩, ⟨hx', ⟨a, p⟩, ⟨ha, hp⟩, hk'⟩, α, β, hα, hβ, hαβ, rfl⟩
    have h1 : k = 0 := hk
    have h2 : x' = 0 := hx'
    have h3 : a = 1 := ha
    have h4 : (Pi.single r (a, p) : R → ℝ × (ℝ × ℝ)) = k' := hk'
    refine ⟨α, x, p, hα, by linarith, hx, hp, ?_⟩
    have h5 : β = 1 - α := by linarith
    rw [join_eq, h1, h2, ← h4, h3, h5]
  · rintro ⟨s, x, p, h0, h1, hx, hp, rfl⟩
    refine ⟨(x, 0), ⟨hx, rfl⟩, (0, Pi.single r (1, p)), ⟨rfl, (1, p), ⟨rfl, hp⟩, rfl⟩,
      s, 1 - s, h0, by linarith, by ring, ?_⟩
    rw [join_eq]

end Plates

end Cells

end Triangulate

/-! ## The result -/

open Triangulate in
/-- **The complex of a finite presentation is homotopy equivalent to a finite simplicial
complex.** -/
theorem exists_finComplex_homotopyEquiv {S R : Type} [Fintype S] [Fintype R]
    (rel : R → List (S × Bool)) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Nonempty (PC rel ≃ₕ L.space) := by
  classical
  choose 𝒞 hfin hC hcov haff using fun s : S ↦ piecewiseAffine_triLoop s
  choose 𝒮 hSfin hS hScov using fun r : R ↦ exists_sides rel r
  -- the convex sets: the base point, the edges of the triangles, the flat discs, the joins
  let edges : Set (Set (Ambient S R)) :=
    ⋃ s, (fun C ↦ edge R (triLoop s '' {t : I | (t : ℝ) ∈ C})) '' 𝒞 s
  let discs : Set (Set (Ambient S R)) := Set.range fun r : R ↦ plate S r (Metric.closedBall 0 1)
  let joins : Set (Set (Ambient S R)) :=
    ⋃ r, (fun q ↦ convexJoin ℝ (edge R q.2) (plate S r q.1)) '' 𝒮 r
  let 𝒬 : Set (Set (Ambient S R)) := {q | q = {0} ∨ q ∈ edges ∨ q ∈ discs ∨ q ∈ joins}
  have hQfin : 𝒬.Finite := (Set.finite_singleton ({0} : Set (Ambient S R))).union
    ((Set.finite_iUnion fun s ↦ (hfin s).image _).union
      ((Set.finite_range _).union (Set.finite_iUnion fun r ↦ (hSfin r).image _)))
  have hzero : ({0} : Set (Ambient S R)) ∈ 𝒬 := Or.inl rfl
  have hedge : ∀ s, ∀ C ∈ 𝒞 s, edge R (triLoop s '' {t : I | (t : ℝ) ∈ C}) ∈ 𝒬 :=
    fun s C hCm ↦ Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨s, C, hCm, rfl⟩))
  have hdisc : ∀ r : R, plate S r (Metric.closedBall 0 1) ∈ 𝒬 :=
    fun r ↦ Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))
  have hjoins : ∀ r, ∀ q ∈ 𝒮 r, convexJoin ℝ (edge R q.2) (plate S r q.1) ∈ 𝒬 :=
    fun r q hqm ↦ Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, q, hqm, rfl⟩)))
  have hcases : ∀ {m : Set (Ambient S R) → Prop}, m {0} →
      (∀ s, ∀ C ∈ 𝒞 s, m (edge R (triLoop s '' {t : I | (t : ℝ) ∈ C}))) →
      (∀ r : R, m (plate S r (Metric.closedBall 0 1))) →
      (∀ r, ∀ q ∈ 𝒮 r, m (convexJoin ℝ (edge R q.2) (plate S r q.1))) → ∀ q ∈ 𝒬, m q := by
    intro m h1 h2 h3 h4 q hq
    rcases hq with hq | hq | hq | hq
    · rw [hq]
      exact h1
    · obtain ⟨s, C, hCm, hq'⟩ := Set.mem_iUnion.mp hq
      rw [← hq']
      exact h2 s C hCm
    · obtain ⟨r, hq'⟩ := hq
      rw [← hq']
      exact h3 r
    · obtain ⟨r, q', hqm, hq'⟩ := Set.mem_iUnion.mp hq
      rw [← hq']
      exact h4 r q' hqm
  have hQ : ∀ q ∈ 𝒬, IsCompact q ∧ Convex ℝ q := by
    refine hcases ⟨isCompact_singleton, convex_singleton _⟩ (fun s C hCm ↦ ?_) (fun r ↦ ?_)
      fun r q hqm ↦ ?_
    · obtain ⟨a, b, hab⟩ := haff s C hCm
      obtain ⟨h1, h2⟩ := piece_compact_convex (hC s C hCm) hab
      exact ⟨h1.prod isCompact_singleton, h2.prod (convex_singleton _)⟩
    · exact ⟨isCompact_plate r (isCompact_closedBall 0 1), convex_plate r (convex_closedBall 0 1)⟩
    · have hq := hS r q hqm
      exact ⟨isCompact_convexJoin (hq.compact₂.prod isCompact_singleton)
        (isCompact_plate r hq.compact₁),
        (hq.convex₂.prod (convex_singleton _)).convexJoin (convex_plate r hq.convex₁)⟩
  -- the image of the complex lies in the union
  have hwedge : ∀ w : Wedge S, ∃ q ∈ 𝒬, ((wedgeEmb w, 0) : Ambient S R) ∈ q := by
    intro w
    rcases wedge_cases w with rfl | ⟨s, t, rfl, -, -⟩
    · exact ⟨{0}, hzero, rfl⟩
    · obtain ⟨C, hCm, htC⟩ := hcov s t
      exact ⟨_, hedge s C hCm, ⟨t, htC, rfl⟩, rfl⟩
  have hjoin : ∀ (r : R) (s : ℝ) (p : ℝ × ℝ), 0 ≤ s → s ≤ 1 → Good s p →
      ∃ q ∈ 𝒬, join r s (bdry rel r p) p ∈ q := by
    intro r s p h0 h1 hg
    rcases hg with ⟨hs, hp⟩ | hp
    · refine ⟨_, hdisc r, ?_⟩
      rw [hs, join_zero]
      exact ⟨rfl, (1, p), ⟨rfl, mem_closedBall_zero_iff.mpr hp⟩, rfl⟩
    · obtain ⟨q, hqm, hpq⟩ := hScov r p hp
      exact ⟨_, hjoins r q hqm, mem_convexJoin_plate.mpr
        ⟨s, _, p, h0, h1, (hS r q hqm).bdry_mem p hpq, hpq, rfl⟩⟩
  have hemb : ∀ P, ∃ q ∈ 𝒬, emb rel P ∈ q := by
    intro P
    rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
    · rw [emb_skel]
      exact hwedge w
    · have h1 := half_le_rad (sq u t)
      have h2 := rad_le_one hv.le
      rw [emb_disc, discPt]
      exact hjoin r (2 * rad (sq u t) - 1) ((rad (sq u t))⁻¹ • sq u t) (by linarith) (by linarith)
        (good_rad (sq u t))
  -- a point of a convex set and its image under the retraction lie in one convex set
  have hrange : ∀ x ∈ Set.range (wedgeEmb (S := S)),
      ((x, 0) : Ambient S R) ∈ Set.range (emb rel) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨PC.skel rel w, emb_skel rel w⟩
  have hretr : ∀ q ∈ 𝒬, ∀ z ∈ q, retr rel z ∈ q ∧ retr rel z ∈ Set.range (emb rel) := by
    refine hcases (fun z hz ↦ ?_) (fun s C hCm z hz ↦ ?_) (fun r z hz ↦ ?_) fun r q hqm z hz ↦ ?_
    · have hz' : z = (0, 0) := hz
      rw [hz', retr_wedge]
      exact ⟨rfl, hrange 0 ⟨Wedge.pt S, wedgeEmb_pt⟩⟩
    · obtain ⟨x, k⟩ := z
      obtain ⟨⟨t, ht, hx⟩, hk⟩ := hz
      have hk' : k = 0 := hk
      have hx' : triLoop s t = x := hx
      rw [hk', ← hx', retr_wedge]
      exact ⟨⟨⟨t, ht, rfl⟩, rfl⟩, hrange _ ⟨Wedge.loop s t, wedgeEmb_loop s t⟩⟩
    · obtain ⟨x, k⟩ := z
      obtain ⟨hx, ⟨a, p⟩, ⟨ha, hp⟩, hk⟩ := hz
      have hx' : x = 0 := hx
      have ha' : a = 1 := ha
      have hk' : (Pi.single r (a, p) : R → ℝ × (ℝ × ℝ)) = k := hk
      have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
      have h1 : retr rel (join r 0 (bdry rel r p) p) = join r 0 (bdry rel r p) p := by
        rw [retr_join_low rel r (s := 0) (by norm_num), mul_zero]
      rw [hx', ← hk', ha', ← join_zero r (bdry rel r p) p, h1]
      refine ⟨?_, join_mem_range rel r le_rfl zero_le_one (Or.inl ⟨rfl, hp'⟩)⟩
      rw [join_zero]
      exact ⟨rfl, (1, p), ⟨rfl, hp⟩, rfl⟩
    · have hq := hS r q hqm
      obtain ⟨s, x, p, h0, -, hx, hp, hz'⟩ := mem_convexJoin_plate.mp hz
      have hb := hq.bdry_mem p hp
      rw [hz']
      rcases le_total s (1 / 2) with hs | hs
      · rw [retr_join_low rel r hs]
        exact ⟨mem_convexJoin_plate.mpr ⟨2 * s, _, p, by linarith, by linarith, hb, hp, rfl⟩,
          join_mem_range rel r (by linarith) (by linarith) (Or.inr (hq.norm_eq p hp))⟩
      · obtain ⟨τ, hτ⟩ := retr_join_high rel r hs x p
        have hy := segment_mem_of_convex hq.convex₂ hx hb τ
        rw [hτ]
        exact ⟨mem_convexJoin_plate.mpr ⟨1, _, p, zero_le_one, le_rfl, hy, hp,
          (join_one r _ p).symm⟩, hrange _ (hq.subset hy)⟩
  -- from a point of the image the line stays in the image
  have hstay : ∀ (P : PC rel) (τ : I),
      (1 - (τ : ℝ)) • emb rel P + (τ : ℝ) • retr rel (emb rel P) ∈ Set.range (emb rel) := by
    intro P τ
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
    · rw [emb_skel, retr_wedge, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨PC.skel rel w, rfl⟩
    · have h1 := half_le_rad (sq u t)
      have h2 := rad_le_one hv.le
      have hg := good_rad (sq u t)
      have hs0 : 0 ≤ 2 * rad (sq u t) - 1 := by linarith
      have hs1 : 2 * rad (sq u t) - 1 ≤ 1 := by linarith
      rw [emb_disc, discPt]
      generalize (rad (sq u t))⁻¹ • sq u t = p at hg ⊢
      generalize 2 * rad (sq u t) - 1 = s at hg hs0 hs1 ⊢
      rcases le_total s (1 / 2) with hs | hs
      · rw [retr_join_low rel r hs, join_segment]
        have h3 : (1 - (τ : ℝ)) * s + τ * (2 * s) = (1 + τ) * s := by ring
        rw [h3]
        refine join_mem_range rel r (mul_nonneg (by linarith) hs0) ?_ ?_
        · calc (1 + (τ : ℝ)) * s ≤ 2 * (1 / 2) :=
                mul_le_mul (by linarith) hs hs0 (by norm_num)
            _ = 1 := by norm_num
        · rcases hg with ⟨h4, hp⟩ | hp
          · exact Or.inl ⟨by rw [h4, mul_zero], hp⟩
          · exact Or.inr hp
      · have hp : ‖p‖ = 1 := by
          rcases hg with ⟨h4, -⟩ | hp
          · linarith
          · exact hp
        obtain ⟨c, hc⟩ := retr_join_high rel r hs (bdry rel r p) p
        have h3 : (1 - (c : ℝ)) • bdry rel r p + (c : ℝ) • bdry rel r p = bdry rel r p := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [hc, h3, ← join_one r (bdry rel r p) p, join_segment]
        refine join_mem_range rel r ?_ ?_ (Or.inr hp)
        · exact add_nonneg (mul_nonneg hτ1 hs0) (mul_nonneg hτ0 zero_le_one)
        · have h4 : (1 - (τ : ℝ)) * s ≤ (1 - (τ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs1 hτ1
          linarith
  obtain ⟨V, hV, L, ⟨e⟩⟩ := exists_finComplex_of_convex hQfin (fun q hq ↦ (hQ q hq).1.isClosed)
    fun q hq ↦ (hQ q hq).2
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_of_retract (A := ⋃₀ 𝒬) (emb rel) (emb_injective rel)
    (fun P ↦ hemb P) (retr rel)
    (fun z ⟨q, hq, hz⟩ ↦ (hretr q hq z hz).2)
    (fun z ⟨q, hq, hz⟩ τ ↦
      ⟨q, hq, segment_mem_of_convex (hQ q hq).2 hz (hretr q hq z hz).1 τ⟩)
    hstay
  exact ⟨V, hV, L, ⟨e'.trans e⟩⟩

/-- The same for a finite presentation; this is `Triangulable` of `Domination.lean`. -/
theorem triangulable (P : PresData) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Nonempty (PC P.rel ≃ₕ L.space) :=
  exists_finComplex_homotopyEquiv P.rel

end

end BorsukMutualDomination.Construction

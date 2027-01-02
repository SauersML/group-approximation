/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.LatticePlanes

/-!
# A set of squares, cut from their centres, is a flag complex, and has its planes

`Q` is a finite set of centres of unit squares (in doubled coordinates).  Its triangles are the halves
of the sides joined to the centres.  The complex is flag, whatever `Q` is, so `exists_planeData` applies
(`exists_squares_planeData`).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace SmoothAsphericalDimFour.Planes

/-- The data of a triangle: a corner, a side and the direction of the centre. -/
structure TriData where
  v : Fin 4 → ℤ
  i : Fin 4
  j : Fin 4
  σ : ℤ
  ς : ℤ
  even : ∀ l, Even (v l)
  ne : i ≠ j
  hσ : σ = 1 ∨ σ = -1
  hς : ς = 1 ∨ ς = -1

namespace TriData

variable (t : TriData)

/-- The second corner. -/
def corner : Fin 4 → ℤ := t.v + unit t.i (2 * t.σ)

/-- The centre. -/
def centre : Fin 4 → ℤ := t.v + (unit t.i t.σ + unit t.j t.ς)

/-- The vertices. -/
def verts : Finset (Fin 4 → ℤ) := {t.v, t.corner, t.centre}

theorem mem_verts {d : Fin 4 → ℤ} : d ∈ t.verts ↔ d = t.v ∨ d = t.corner ∨ d = t.centre := by
  simp [verts]

theorem sub_mem_tri {d : Fin 4 → ℤ} (hd : d ∈ t.verts) : d - t.v ∈ tri t.i t.j t.σ t.ς := by
  rcases t.mem_verts.1 hd with h | h | h
  · simp [tri, h]
  · simp [tri, h, corner]
  · simp [tri, h, centre]

theorem isVertex_of_mem {d : Fin 4 → ℤ} (hd : d ∈ t.verts) : IsVertex d := by
  have h := isVertex_of_mem_tri t.ne t.hσ t.hς (t.sub_mem_tri hd)
  have hneg : ∀ l, Even ((-t.v) l) := fun l => (t.even l).neg
  have := isVertex_sub hneg h
  rwa [sub_neg_eq_add, sub_add_cancel] at this

theorem even_corner : ∀ l, Even (t.corner l) := by
  intro l
  refine (t.even l).add ?_
  unfold unit
  by_cases h : l = t.i
  · rw [h, Pi.single_eq_same]
    exact even_two_mul _
  · rw [Pi.single_eq_of_ne h]
    exact Even.zero

theorem centre_i : t.centre t.i = t.v t.i + t.σ := by
  simp [centre, unit, t.ne]

theorem not_even_centre : ¬ ∀ l, Even (t.centre l) := by
  intro h
  have h1 := h t.i
  rw [t.centre_i] at h1
  have h2 := (Int.even_add.1 h1).1 (t.even t.i)
  rcases t.hσ with h3 | h3 <;> rw [h3] at h2 <;> exact absurd h2 (by decide)

/-- A vertex with even coordinates is a corner, any other one is the centre. -/
theorem even_cases {d : Fin 4 → ℤ} (hd : d ∈ t.verts) :
    ((∀ l, Even (d l)) ∧ (d = t.v ∨ d = t.corner)) ∨ ((¬ ∀ l, Even (d l)) ∧ d = t.centre) := by
  rcases t.mem_verts.1 hd with h | h | h
  · exact Or.inl ⟨h ▸ t.even, Or.inl h⟩
  · exact Or.inl ⟨h ▸ t.even_corner, Or.inr h⟩
  · exact Or.inr ⟨h ▸ t.not_even_centre, h⟩

/-- The centre is at distance `±1` from a corner in two coordinates. -/
theorem centre_sub_v (l : Fin 4) : t.centre l - t.v l = -1 ∨ t.centre l - t.v l = 0 ∨
    t.centre l - t.v l = 1 := by
  have e : t.centre l - t.v l = unit t.i t.σ l + unit t.j t.ς l := by
    simp [centre]
  rw [e]
  unfold unit
  by_cases hi : l = t.i
  · have hj : l ≠ t.j := hi ▸ t.ne
    rw [Pi.single_eq_of_ne hj, hi, Pi.single_eq_same, add_zero]
    rcases t.hσ with h | h <;> simp [h]
  · rw [Pi.single_eq_of_ne hi, zero_add]
    by_cases hj : l = t.j
    · rw [hj, Pi.single_eq_same]
      rcases t.hς with h | h <;> simp [h]
    · rw [Pi.single_eq_of_ne hj]
      exact Or.inr (Or.inl rfl)

theorem centre_sub_corner (l : Fin 4) : t.centre l - t.corner l = -1 ∨
    t.centre l - t.corner l = 0 ∨ t.centre l - t.corner l = 1 := by
  have e : t.centre l - t.corner l = unit t.i t.σ l + unit t.j t.ς l - unit t.i (2 * t.σ) l := by
    simp [centre, corner]
  rw [e]
  unfold unit
  by_cases hi : l = t.i
  · have hj : l ≠ t.j := hi ▸ t.ne
    rw [Pi.single_eq_of_ne hj, hi, Pi.single_eq_same, Pi.single_eq_same, add_zero]
    rcases t.hσ with h | h <;> simp [h]
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_add, sub_zero]
    by_cases hj : l = t.j
    · rw [hj, Pi.single_eq_same]
      rcases t.hς with h | h <;> simp [h]
    · rw [Pi.single_eq_of_ne hj]
      exact Or.inr (Or.inl rfl)

end TriData

variable (Q : Finset (Fin 4 → ℤ))

/-- A set of vertices of a triangle of `Q`. -/
def SqSimp (S : Finset (Fin 4 → ℤ)) : Prop :=
  S = ∅ ∨ ∃ t : TriData, t.centre ∈ Q ∧ S ⊆ t.verts

theorem sqSimp_mono {S T : Finset (Fin 4 → ℤ)} (h : S ⊆ T) (hT : SqSimp Q T) : SqSimp Q S := by
  rcases hT with hT | ⟨t, ht, hT⟩
  · exact Or.inl (Finset.subset_empty.1 (hT ▸ h))
  · exact Or.inr ⟨t, ht, h.trans hT⟩

/-- **The complex of a set of squares is flag.** -/
theorem sqSimp_flag (S : Finset (Fin 4 → ℤ)) (h : ∀ a ∈ S, ∀ b ∈ S, SqSimp Q {a, b}) :
    SqSimp Q S := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  -- every pair lies in a triangle
  have pair : ∀ a ∈ S, ∀ b ∈ S, ∃ t : TriData, t.centre ∈ Q ∧ a ∈ t.verts ∧ b ∈ t.verts := by
    intro a ha b hb
    rcases h a ha b hb with h0 | ⟨t, ht, hs⟩
    · exact absurd h0 (Finset.insert_ne_empty _ _)
    · exact ⟨t, ht, hs (Finset.mem_insert_self _ _),
        hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have two : ∀ a ∈ S, ∀ b ∈ S, S ⊆ {a, b} → SqSimp Q S :=
    fun a ha b hb hs => sqSimp_mono Q hs (h a ha b hb)
  -- at most one vertex is a centre
  have oneCentre : ∀ a ∈ S, ∀ b ∈ S, (¬ ∀ l, Even (a l)) → (¬ ∀ l, Even (b l)) → a = b := by
    intro a ha b hb h1 h2
    obtain ⟨t, -, hat, hbt⟩ := pair a ha b hb
    rcases t.even_cases hat with ⟨e, -⟩ | ⟨-, e1⟩
    · exact absurd e h1
    rcases t.even_cases hbt with ⟨e, -⟩ | ⟨-, e2⟩
    · exact absurd e h2
    rw [e1, e2]
  -- two different corners are the ends of a side
  have side : ∀ a ∈ S, ∀ b ∈ S, (∀ l, Even (a l)) → (∀ l, Even (b l)) → a ≠ b →
      ∃ (i : Fin 4) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ b = a + unit i (2 * σ) := by
    intro a ha b hb h1 h2 hab
    obtain ⟨t, -, hat, hbt⟩ := pair a ha b hb
    rcases t.even_cases hat with ⟨-, e1⟩ | ⟨e, -⟩
    swap
    · exact absurd h1 e
    rcases t.even_cases hbt with ⟨-, e2⟩ | ⟨e, -⟩
    swap
    · exact absurd h2 e
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact absurd (e1.trans e2.symm) hab
    · exact ⟨t.i, t.σ, t.hσ, by rw [e1, e2]; rfl⟩
    · refine ⟨t.i, -t.σ, by rcases t.hσ with h | h <;> omega, ?_⟩
      rw [e1, e2, TriData.corner, add_assoc]
      have : unit t.i (2 * t.σ) + unit t.i (2 * -t.σ) = 0 := by
        unfold unit
        rw [← Pi.single_add, show 2 * t.σ + 2 * -t.σ = 0 by ring, Pi.single_zero]
      rw [this, add_zero]
    · exact absurd (e1.trans e2.symm) hab
  -- the centre and a corner
  have near : ∀ a ∈ S, ∀ c ∈ S, (∀ l, Even (a l)) → (¬ ∀ l, Even (c l)) →
      c ∈ Q ∧ ∃ t : TriData, t.centre = c ∧ (a = t.v ∨ a = t.corner) := by
    intro a ha c hc h1 h2
    obtain ⟨t, ht, hat, hct⟩ := pair a ha c hc
    rcases t.even_cases hat with ⟨-, e1⟩ | ⟨e, -⟩
    swap
    · exact absurd h1 e
    rcases t.even_cases hct with ⟨e, -⟩ | ⟨-, e2⟩
    · exact absurd e h2
    exact ⟨e2 ▸ ht, t, e2.symm, e1⟩
  have dist : ∀ a ∈ S, ∀ c ∈ S, (∀ l, Even (a l)) → (¬ ∀ l, Even (c l)) →
      ∀ l, c l - a l = -1 ∨ c l - a l = 0 ∨ c l - a l = 1 := by
    intro a ha c hc h1 h2 l
    obtain ⟨-, t, rfl, e | e⟩ := near a ha c hc h1 h2
    · rw [e]
      exact t.centre_sub_v l
    · rw [e]
      exact t.centre_sub_corner l
  by_cases hc : ∃ c ∈ S, ¬ ∀ l, Even (c l)
  swap
  · have hall : ∀ a ∈ S, ∀ l, Even (a l) := fun a ha => by
      by_contra h'
      exact hc ⟨a, ha, h'⟩
    by_cases hb : ∃ b ∈ S, b ≠ x
    swap
    · refine two x hx x hx fun y hy => ?_
      have : y = x := by
        by_contra h'
        exact hb ⟨y, hy, h'⟩
      simp [this]
    obtain ⟨b, hb, hbx⟩ := hb
    refine two x hx b hb fun y hy => ?_
    by_contra hy'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    obtain ⟨t, -, h1, h2⟩ := pair x hx b hb
    -- three corners are never pairwise joined
    obtain ⟨i, σ, hσ, e1⟩ := side x hx b hb (hall x hx) (hall b hb) hbx.symm
    obtain ⟨k, τ, hτ, e2⟩ := side x hx y hy (hall x hx) (hall y hy) (Ne.symm hy'.1)
    obtain ⟨m, υ, hυ, e3⟩ := side b hb y hy (hall b hb) (hall y hy) (Ne.symm hy'.2)
    have hsum : unit k (2 * τ) = unit i (2 * σ) + unit m (2 * υ) := by
      have := e2.symm.trans (e3.trans (by rw [e1, add_assoc]))
      exact add_left_cancel this
    have s := congrArg (fun f : Fin 4 → ℤ => ∑ l, f l) hsum
    simp only [unit, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true] at s
    omega
  obtain ⟨c, hcS, hcodd⟩ := hc
  have hcor : ∀ a ∈ S, a ≠ c → ∀ l, Even (a l) := fun a ha hac => by
    by_contra h'
    exact hac (oneCentre a ha c hcS h' hcodd)
  by_cases ha : ∃ a ∈ S, a ≠ c
  swap
  · refine two c hcS c hcS fun y hy => ?_
    have : y = c := by
      by_contra h'
      exact ha ⟨y, hy, h'⟩
    simp [this]
  obtain ⟨a, haS, hac⟩ := ha
  by_cases hb : ∃ b ∈ S, b ≠ c ∧ b ≠ a
  swap
  · refine two a haS c hcS fun y hy => ?_
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra h'
    rw [not_or] at h'
    exact hb ⟨y, hy, h'.2, h'.1⟩
  obtain ⟨b, hbS, hbc, hba⟩ := hb
  have ea := hcor a haS hac
  have eb := hcor b hbS hbc
  obtain ⟨i, σ, hσ, e1⟩ := side a haS b hbS ea eb hba.symm
  -- the centre of the triangle at `a`
  obtain ⟨hcQ, t, htc, hat⟩ := near a haS c hcS ea hcodd
  have hci : c i - a i = σ := by
    have h1 := dist a haS c hcS ea hcodd i
    have h2 := dist b hbS c hcS eb hcodd i
    have h3 : b i = a i + 2 * σ := by
      rw [e1]
      simp [unit]
    rcases hσ with h | h <;> omega
  -- the other direction of the centre
  have hj : ∃ (j : Fin 4) (ς : ℤ), i ≠ j ∧ (ς = 1 ∨ ς = -1) ∧
      c = a + (unit i σ + unit j ς) := by
    -- the vector from `a` to `c` has two entries `±1`
    have key : ∀ (k m : Fin 4) (α β : ℤ), k ≠ m → (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
        c - a = unit k α + unit m β → ∃ (j : Fin 4) (ς : ℤ), i ≠ j ∧ (ς = 1 ∨ ς = -1) ∧
          c = a + (unit i σ + unit j ς) := by
      intro k m α β hkm hα hβ he
      have hei := congrFun he i
      rw [Pi.sub_apply, hci, Pi.add_apply] at hei
      have back : c = a + (unit k α + unit m β) := by rw [← he]; abel
      by_cases hik : i = k
      · refine ⟨m, β, hik ▸ hkm, hβ, ?_⟩
        have : σ = α := by
          have hm : unit m β i = 0 := Pi.single_eq_of_ne (hik ▸ hkm) _
          have hk : unit k α i = α := by rw [hik]; exact Pi.single_eq_same _ _
          omega
        rw [this, hik]
        exact back
      · have him : i = m := by
          by_contra him
          have hk : unit k α i = 0 := Pi.single_eq_of_ne hik _
          have hm : unit m β i = 0 := Pi.single_eq_of_ne him _
          rcases hσ with h | h <;> omega
        refine ⟨k, α, him ▸ hkm.symm, hα, ?_⟩
        have : σ = β := by
          have hm : unit m β i = β := by rw [him]; exact Pi.single_eq_same _ _
          have hk : unit k α i = 0 := Pi.single_eq_of_ne hik _
          omega
        rw [this, him, add_comm (unit m β)]
        exact back
    rcases hat with hat | hat
    · refine key t.i t.j t.σ t.ς t.ne t.hσ t.hς ?_
      rw [← htc, hat, TriData.centre, add_sub_cancel_left]
    · refine key t.i t.j (-t.σ) t.ς t.ne (by rcases t.hσ with h | h <;> omega) t.hς ?_
      have hneg : unit t.i (-t.σ) = unit t.i t.σ - unit t.i (2 * t.σ) := by
        unfold unit
        rw [← Pi.single_sub]
        congr 1
        ring
      rw [← htc, hat, TriData.centre, TriData.corner, hneg]
      abel
  obtain ⟨j, ς, hij, hς, hc_eq⟩ := hj
  set T : TriData := ⟨a, i, j, σ, ς, ea, hij, hσ, hς⟩ with hT
  have hTc : T.centre = c := hc_eq.symm
  have hTb : T.corner = b := e1.symm
  refine Or.inr ⟨T, hTc ▸ hcQ, fun y hy => T.mem_verts.2 ?_⟩
  rw [hTc, hTb]
  change y = a ∨ y = b ∨ y = c
  by_cases hyc : y = c
  · exact Or.inr (Or.inr hyc)
  by_cases hya : y = a
  · exact Or.inl hya
  refine Or.inr (Or.inl ?_)
  -- a third corner is `a` or `b`
  by_contra hyb
  have ey := hcor y hy hyc
  obtain ⟨k, τ, hτ, e2⟩ := side a haS y hy ea ey (Ne.symm hya)
  obtain ⟨m, υ, hυ, e3⟩ := side b hbS y hy eb ey (Ne.symm hyb)
  have hsum : unit k (2 * τ) = unit i (2 * σ) + unit m (2 * υ) := by
    have := e2.symm.trans (e3.trans (by rw [e1, add_assoc]))
    exact add_left_cancel this
  have s := congrArg (fun f : Fin 4 → ℤ => ∑ l, f l) hsum
  simp only [unit, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, if_true] at s
  omega

/-- The vertices of the triangles of `Q`. -/
theorem finite_sqVerts : {d | ∃ t : TriData, t.centre ∈ Q ∧ d ∈ t.verts}.Finite := by
  set box : Finset (Fin 4 → ℤ) := Q.biUnion fun c =>
    Fintype.piFinset fun l => Finset.Icc (c l - 2) (c l + 2) with hbox
  refine box.finite_toSet.subset ?_
  rintro d ⟨t, ht, hd⟩
  refine Finset.mem_biUnion.2 ⟨t.centre, ht, Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 ?_⟩
  rcases t.mem_verts.1 hd with h | h | h
  · have := t.centre_sub_v l
    rw [h]
    omega
  · have := t.centre_sub_corner l
    rw [h]
    omega
  · rw [h]
    omega

/-- The vertices of the complex of `Q`. -/
noncomputable def sqVerts : Finset (Fin 4 → ℤ) := (finite_sqVerts Q).toFinset

theorem mem_sqVerts {d : Fin 4 → ℤ} :
    d ∈ sqVerts Q ↔ ∃ t : TriData, t.centre ∈ Q ∧ d ∈ t.verts :=
  (finite_sqVerts Q).mem_toFinset

/-- **The plane data of the complex of a set of squares.** -/
theorem exists_squares_planeData {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (hη : η ≠ 0) :
    ∃ D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) (sqVerts Q),
      (∀ S, D.Simp S ↔ SqSimp Q (S.map (Function.Embedding.subtype _))) ∧
        (∀ v, D.w v = wA κ η v.1) ∧ ∀ S, D.Simp S → S.Nonempty →
          IsPointOf κ η (κ / 82) (S.map (Function.Embedding.subtype _)) (D.pt S).1 := by
  classical
  have hX : ∀ n ∈ sqVerts Q, IsVertex n := fun n hn => by
    obtain ⟨t, -, ht⟩ := (mem_sqVerts Q).1 hn
    exact t.isVertex_of_mem ht
  obtain ⟨D, hD, hw, hpt⟩ := exists_planeData hκ hκ' hη (sqVerts Q) hX
    (fun S => SqSimp Q (S.map (Function.Embedding.subtype _))) (Or.inl (Finset.map_empty _))
    (fun S T h hT => sqSimp_mono Q (Finset.map_subset_map.2 h) hT)
    (fun S h => by
      refine sqSimp_flag Q _ fun a ha b hb => ?_
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      have := h a' ha' b' hb'
      rwa [Finset.map_insert, Finset.map_singleton] at this)
    (fun S hS hne => by
      rcases hS with h0 | ⟨t, -, hs⟩
      · exact absurd h0 (hne.map).ne_empty
      · exact ⟨t.v, t.i, t.j, t.σ, t.ς, t.even, t.ne, t.hσ, t.hς,
          fun d hd => t.sub_mem_tri (hs hd)⟩)
  exact ⟨D, fun S => by rw [hD], hw, fun S hS => hpt S (by rwa [hD] at hS)⟩

end SmoothAsphericalDimFour.Planes

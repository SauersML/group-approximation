/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Seam

/-!
# A cylinder between two closed walks

Let `f` and `g` be closed walks of the same length `n` in `G` without a common vertex.  Hang a fine
circle on each of them (`cylOpen`), and join the two circles along a seam (`cylinder`).

If one element `w i` is given for each `i`, with
`g (f i) (f (i+1)) * w (i+1) = w i * g (g i) (g (i+1))`, then all edges of the cylinder have group
elements (`cylinderVoltage`): the old ones pull back along the fold, and the new edge from the
circle of `f` at `i` to the circle of `g` at `j` gets `w i * g (g i) (g j)`.

*Where `w` comes from.*  In a group with `a * s = s * b`, where `a` and `b` are the elements of the
two closed walks, take `w i = (a up to i)⁻¹ * s * (b up to i)`.

*Why the walks are disjoint.*  A vertex of `G` joined to both circles would lie on both walks.  So
every clique that meets both circles lies in their union, and the seam is a wall.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set

noncomputable section

section Vertices

variable {V : Type} {n : ℕ}

/-- The vertices: the old ones and four circles of length `n`. -/
abbrev Cyl (V : Type) (n : ℕ) : Type := (((V ⊕ ZMod n) ⊕ ZMod n) ⊕ ZMod n) ⊕ ZMod n

/-- An old vertex. -/
def old (v : V) : Cyl V n := Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))

/-- The odd vertices of the circle on `f`. -/
def c₁ (i : ZMod n) : Cyl V n := Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The even vertices of the circle on `f`. -/
def c₀ (i : ZMod n) : Cyl V n := Sum.inl (Sum.inl (Sum.inr i))

/-- The odd vertices of the circle on `g`. -/
def m₁ (i : ZMod n) : Cyl V n := Sum.inl (Sum.inr i)

/-- The even vertices of the circle on `g`. -/
def m₀ (i : ZMod n) : Cyl V n := Sum.inr i

/-- The circle on `f`. -/
def cSide : Set (Cyl V n) := {u | (∃ i, u = c₀ i) ∨ ∃ i, u = c₁ i}

/-- The circle on `g`. -/
def mSide : Set (Cyl V n) := {u | (∃ i, u = m₀ i) ∨ ∃ i, u = m₁ i}

theorem not_mSide_of_cSide {u : Cyl V n} (h : u ∈ cSide) : u ∉ mSide := by
  rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [hi] at hj
  · exact Sum.inl_ne_inr hj
  · exact Sum.inl_ne_inr hj
  · exact Sum.inl_ne_inr (Sum.inl.inj hj)
  · exact Sum.inl_ne_inr (Sum.inl.inj hj)

theorem old_not_cSide (v : V) : (old v : Cyl V n) ∉ cSide := by
  rintro (⟨i, h⟩ | ⟨i, h⟩)
  · exact Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h))
  · exact Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))

theorem old_not_mSide (v : V) : (old v : Cyl V n) ∉ mSide := by
  rintro (⟨i, h⟩ | ⟨i, h⟩)
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr (Sum.inl.inj h)

theorem old_injective : Function.Injective (old : V → Cyl V n) := fun _ _ h ↦
  Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))

/-- The new edges.  They run around the seam in a zigzag. -/
def seamRel (u u' : Cyl V n) : Prop :=
  ∃ i, (u = c₀ i ∧ u' = m₀ i) ∨ (u = c₀ i ∧ u' = m₁ i) ∨ (u = c₁ i ∧ u' = m₁ i) ∨
    (u = c₁ i ∧ u' = m₀ (i + 1))

/-- The number of a vertex on its circle. -/
def idx : Cyl V n → ZMod n := Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ ↦ 0) id) id) id) id

theorem seam_left {u u' : Cyl V n} (h : seamRel u u') : u ∈ cSide := by
  obtain ⟨i, h | h | h | h⟩ := h
  · exact Or.inl ⟨i, h.1⟩
  · exact Or.inl ⟨i, h.1⟩
  · exact Or.inr ⟨i, h.1⟩
  · exact Or.inr ⟨i, h.1⟩

theorem seam_right {u u' : Cyl V n} (h : seamRel u u') : u' ∈ mSide := by
  obtain ⟨i, h | h | h | h⟩ := h
  · exact Or.inl ⟨i, h.2⟩
  · exact Or.inr ⟨i, h.2⟩
  · exact Or.inr ⟨i, h.2⟩
  · exact Or.inl ⟨i + 1, h.2⟩

theorem seam_idx {u u' : Cyl V n} (h : seamRel u u') : idx u' = idx u ∨ idx u' = idx u + 1 := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end Vertices

/-! ## The two circles without the seam -/

section Open

variable {V : Type} (G : SimpleGraph V) {n : ℕ} (f g : ZMod n → V)

/-- Two fine circles, one hung on `f` and one hung on `g`. -/
def cylOpen : SimpleGraph (Cyl V n) := fine (fine G f) fun i ↦ Sum.inl (Sum.inl (g i))

/-- The fold back onto the old vertices. -/
def cylBack : Cyl V n → V :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim id f) f) g) g

variable {G f g}

theorem cylBack_simplicial (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hg : ∀ i, Close G (g i) (g (i + 1))) : IsSimplicial (cylOpen G f g) G (cylBack f g) := by
  have h1 := (fineOdd_isFold hf).back
  have h2 := (fine_isFold (G := G) (f := f)).back
  have hg' : ∀ i, Close (fine G f) (Sum.inl (Sum.inl (g i))) (Sum.inl (Sum.inl (g (i + 1)))) :=
    fun i ↦ close_inl.2 (close_inl.2 (hg i))
  have h3 := (fineOdd_isFold hg').back
  have h4 := (fine_isFold (G := fine G f) (f := fun i ↦ Sum.inl (Sum.inl (g i)))).back
  have e : ∀ u : Cyl V n, cylBack f g u = Sum.elim id f (Sum.elim id (fun i ↦ Sum.inl (f i))
      (Sum.elim id (fun i ↦ Sum.inl (Sum.inl (g i)))
        (Sum.elim id (fun i ↦ Sum.inl (Sum.inl (Sum.inl (g i)))) u))) := by
    rintro ((((v | i) | i) | i) | i) <;> rfl
  intro u u' h
  rw [e, e]
  exact h1 _ _ (h2 _ _ (h3 _ _ (h4 _ _ h)))

/-- The neighbours of the circle on `f`: itself, and vertices of `f`. -/
theorem adj_cSide {u v : Cyl V n} (hu : u ∈ cSide) (h : (cylOpen G f g).Adj u v) :
    v ∈ cSide ∨ ∃ i, v = old (f i) := by
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases v with (((v | j) | j) | j) | j
  · rcases hang_inr_inl.1 (hang_inl_inl.1 (hang_inl_inl.1 h)) with k | k | k
    · exact Or.inr ⟨i, congrArg old (Sum.inl.inj k)⟩
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr
  · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, rfl⟩)
  · rcases hang_inr_inl.1 (hang_inl_inl.1 h).symm with k | k
    · exact absurd k Sum.inr_ne_inl
    · exact absurd k Sum.inr_ne_inl
  · rcases hang_inr_inl.1 h.symm with k | k | k
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr
  · rcases hang_inr_inl.1 (hang_inl_inl.1 (hang_inl_inl.1 (hang_inl_inl.1 h))) with k | k
    · exact Or.inr ⟨i, congrArg old k⟩
    · exact Or.inr ⟨i + 1, congrArg old k⟩
  · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, rfl⟩)
  · rcases hang_inr_inl.1 (hang_inl_inl.1 h).symm with k | k
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
  · rcases hang_inr_inl.1 h.symm with k | k | k
    · exact absurd (Sum.inl.inj (Sum.inl.inj k)) Sum.inr_ne_inl
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr

/-- The neighbours of the circle on `g`: itself, and vertices of `g`. -/
theorem adj_mSide {u v : Cyl V n} (hu : u ∈ mSide) (h : (cylOpen G f g).Adj u v) :
    v ∈ mSide ∨ ∃ i, v = old (g i) := by
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases v with (((v | j) | j) | j) | j
  · rcases hang_inr_inl.1 h with k | k | k
    · exact Or.inr ⟨i, congrArg old (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj k)))⟩
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr
  · rcases hang_inr_inl.1 h with k | k | k
    · exact absurd (Sum.inl.inj (Sum.inl.inj k)) Sum.inr_ne_inl
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr
  · rcases hang_inr_inl.1 h with k | k | k
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
    · exact absurd k Sum.inl_ne_inr
    · exact absurd k Sum.inl_ne_inr
  · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, rfl⟩)
  · rcases hang_inr_inl.1 (hang_inl_inl.1 h) with k | k
    · exact Or.inr ⟨i, congrArg old (Sum.inl.inj (Sum.inl.inj k))⟩
    · exact Or.inr ⟨i + 1, congrArg old (Sum.inl.inj (Sum.inl.inj k))⟩
  · rcases hang_inr_inl.1 (hang_inl_inl.1 h) with k | k
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
    · exact absurd (Sum.inl.inj k) Sum.inr_ne_inl
  · rcases hang_inr_inl.1 (hang_inl_inl.1 h) with k | k
    · exact absurd k Sum.inr_ne_inl
    · exact absurd k Sum.inr_ne_inl
  · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, rfl⟩)

end Open

/-! ## The seam and its group elements -/

section Seam

variable {V : Type} {G : SimpleGraph V} {n : ℕ} {f g : ZMod n → V}

theorem cylBack_cSide {u : Cyl V n} (h : u ∈ cSide) : cylBack f g u = f (idx u) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem cylBack_mSide {u : Cyl V n} (h : u ∈ mSide) : cylBack f g u = g (idx u) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) {w : ZMod n → Γ}

/-- Along the circle on `f`, seen from a fixed vertex `j` of the other circle. -/
theorem seam_alg (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hw : ∀ i, γ.g (f i) (f (i + 1)) * w (i + 1) = w i * γ.g (g i) (g (i + 1))) {a b j : ZMod n}
    (ha : j = a ∨ j = a + 1) (hb : j = b ∨ j = b + 1) :
    γ.g (f a) (f b) * (w b * γ.g (g b) (g j)) = w a * γ.g (g a) (g j) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · obtain rfl : a = b := ha.symm.trans hb
    rw [γ.self, one_mul]
  · obtain rfl : a = b + 1 := ha.symm.trans hb
    rw [hb, ← hw b, γ.self, mul_one, ← mul_assoc, γ.g_symm (hf b), inv_mul_cancel, one_mul]
  · obtain rfl : b = a + 1 := hb.symm.trans ha
    rw [ha, γ.self, mul_one, hw a]
  · obtain rfl : a = b := add_right_cancel (ha.symm.trans hb)
    rw [γ.self, one_mul]

/-- **The seam of the cylinder.** -/
def cylinderSeam (hf : ∀ i, Close G (f i) (f (i + 1))) (hg : ∀ i, Close G (g i) (g (i + 1)))
    (hd : ∀ i j, f i ≠ g j)
    (hw : ∀ i, γ.g (f i) (f (i + 1)) * w (i + 1) = w i * γ.g (g i) (g (i + 1))) :
    Seam (γ.pull (cylBack_simplicial hf hg)) seamRel cSide mSide where
  e u u' := w (idx u) * γ.g (g (idx u)) (g (idx u'))
  left _ _ h := seam_left h
  right _ _ h := seam_right h
  disjoint _ h := not_mSide_of_cSide h
  apart u u' hu hu' h := by
    rcases adj_cSide hu h with h' | ⟨i, rfl⟩
    · exact not_mSide_of_cSide h' hu'
    · exact old_not_mSide _ hu'
  leftSide u v u' h _ h' := by
    change γ.g (cylBack f g u) (cylBack f g v) * _ = _
    rw [cylBack_cSide (seam_left h), cylBack_cSide (seam_left h')]
    exact seam_alg γ hf hw (seam_idx h) (seam_idx h')
  rightSide u u' v h k h' := by
    have near : ∀ a b, (b = a ∨ b = a + 1) → Close G (g a) (g b) := by
      rintro a b (e | e)
      · exact Or.inl (congrArg g e.symm)
      · rw [e]
        exact hg a
    have hk : Close G (cylBack f g u') (cylBack f g v) := cylBack_simplicial hf hg _ _ (Or.inr k)
    rw [cylBack_mSide (seam_right h), cylBack_mSide (seam_right h')] at hk
    change w (idx u) * γ.g (g (idx u)) (g (idx u')) * γ.g (cylBack f g u') (cylBack f g v) = _
    rw [cylBack_mSide (seam_right h), cylBack_mSide (seam_right h'), mul_assoc,
      γ.g_tri (near _ _ (seam_idx h)) hk (near _ _ (seam_idx h'))]
  full u u' v h k k' := by
    rcases adj_cSide (seam_left h) k with h₁ | ⟨i, h₁⟩ <;>
      rcases adj_mSide (seam_right h) k'.symm with h₂ | ⟨j, h₂⟩
    · exact not_mSide_of_cSide h₁ h₂
    · rw [h₂] at h₁
      exact old_not_cSide _ h₁
    · rw [h₁] at h₂
      exact old_not_mSide _ h₂
    · exact hd i j (old_injective (h₁.symm.trans h₂))

/-- The cylinder between the walks `f` and `g`. -/
def cylinder (G : SimpleGraph V) (f g : ZMod n → V) : SimpleGraph (Cyl V n) :=
  sew (cylOpen G f g) seamRel

end Seam

end

end AsphericalHopfQuestion.Aspherical

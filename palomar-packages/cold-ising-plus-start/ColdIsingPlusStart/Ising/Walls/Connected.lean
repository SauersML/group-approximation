/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Walls.Defs

/-!
# A configuration is a connected interface if and only if its walls are

The third part of the correspondence between interfaces and families of standard walls.

* `isInterface_iff_colour`: the plaquettes of `a` are connected if and only if each colouring with
  two colours that does not change between adjacent plaquettes is constant.
* `Fits`: `b` has the same columns as `a`, shifted by one height, near its own bad pieces, and no
  other bad piece of `a` touches them.  The base of `a` and its standard walls have this property
  (`fits_rest`, `fits_single`).
* `Fits.isInterface`: if `a` is a connected interface, `b` is one.
* `isInterface_iff`: **`a` is a connected interface if and only if its base and all its standard
  walls are.**
* `isInterface_iff_of_zero`: with flat boundary condition the base is no condition.

The description of interfaces by walls is due to R. Dobrushin (1972).  For the converse, take a
colouring of `a`.  Near a finite wall it differs from a function that the wall alone contributes by
a constant (`Facts.sub_part`), so it gives a colouring of the standard wall, which is constant
(`Fits.colour_finite`).  When this is done for all finite walls, the colour can change only at the
base, and there it is constant for the same reason (`Fits.colour`).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls

variable {k : ℕ} {a b : Cell k → Col} {t : ℤ}

/-! ## Colourings -/

section Colourings

/-- The colouring `χ` does not change between adjacent plaquettes of `a`. -/
def Respects (a : Cell k → Col) (χ : Plaq k → ZMod 2) : Prop :=
  ∀ p ∈ surface a, ∀ q ∈ surface a, Adjacent p q → χ p = χ q

theorem adjacent_symm {p q : Plaq k} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨x, i, z, h₁, h₂⟩ | ⟨x, i, j, z, hij, h₁, h₂⟩
  · exact Or.inl ⟨x, i, z, h₂, h₁⟩
  · exact Or.inr ⟨x, i, j, z, hij, h₂, h₁⟩

/-- **Connected means that there is only one colour.** -/
theorem isInterface_iff_colour : IsInterface a ↔
    ∀ χ : Plaq k → ZMod 2, Respects a χ → ∀ p ∈ surface a, ∀ q ∈ surface a, χ p = χ q := by
  classical
  constructor
  · intro h χ hχ p hp q hq
    have h₁ : ∀ r, Relation.ReflTransGen
        (fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q) p r → χ p = χ r := by
      intro r hr
      induction hr with
      | refl => rfl
      | tail _ h₂ ih => exact ih.trans (hχ _ h₂.1 _ h₂.2.1 h₂.2.2)
    exact h₁ q (h p hp q hq)
  · intro h p hp q hq
    by_contra hcon
    obtain ⟨R, hR⟩ : ∃ R : Plaq k → Prop, R = Relation.ReflTransGen
        (fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q) p := ⟨_, rfl⟩
    have hstep : ∀ r ∈ surface a, ∀ r' ∈ surface a, Adjacent r r' → R r → R r' := by
      intro r hr r' hr' had h'
      rw [hR] at h' ⊢
      exact h'.tail ⟨hr, hr', had⟩
    have h₁ : Respects a fun r ↦ if R r then (1 : ZMod 2) else 0 := fun r hr r' hr' had ↦
      if_congr ⟨hstep r hr r' hr' had, hstep r' hr' r hr (adjacent_symm had)⟩ rfl rfl
    have h₂ : (if R p then (1 : ZMod 2) else 0) = if R q then 1 else 0 := h _ h₁ p hp q hq
    have hRp : R p := by
      rw [hR]
    have hRq : ¬ R q := by
      rw [hR]
      exact hcon
    rw [ite_eq_left hRp, ite_eq_right hRq] at h₂
    exact absurd h₂ (by decide)

/-- A colouring is given by its values on the two kinds of plaquettes. -/
theorem exists_colouring (F : Cell k → ℤ → ZMod 2) (G : Cell k → Fin k → ℤ → ZMod 2) :
    ∃ χ : Plaq k → ZMod 2, (∀ x z, χ (.hor x z) = F x z) ∧ ∀ x i z, χ (.ver x i z) = G x i z :=
  ⟨fun p ↦ match p with
    | .hor x z => F x z
    | .ver x i z => G x i z, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Colourings

/-! ## Vertical shifts of plaquettes -/

section Lift

/-- The plaquette `p`, shifted upwards by `t`. -/
def lift (t : ℤ) : Plaq k → Plaq k
  | .hor x z => .hor x (z + t)
  | .ver x i z => .ver x i (z + t)

theorem lift_lift_neg (t : ℤ) (p : Plaq k) : lift t (lift (-t) p) = p := by
  cases p with
  | hor x z => exact congrArg (Plaq.hor x) (neg_add_cancel_right z t)
  | ver x i z => exact congrArg (Plaq.ver x i) (neg_add_cancel_right z t)

theorem lift_neg_lift (t : ℤ) (p : Plaq k) : lift (-t) (lift t p) = p := by
  cases p with
  | hor x z => exact congrArg (Plaq.hor x) (add_neg_cancel_right z t)
  | ver x i z => exact congrArg (Plaq.ver x i) (add_neg_cancel_right z t)

theorem lift_flatEdge (t : ℤ) {x : Cell k} {i : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ flatEdge x i z) : lift t p ∈ flatEdge x i (z + t) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have e : z - 1 + t = z + t - 1 := by ring
    exact Or.inr (Or.inr (Or.inl (congrArg (Plaq.ver x i) e)))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem lift_uprightEdge (t : ℤ) {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ uprightEdge x i j z) : lift t p ∈ uprightEdge x i j (z + t) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

end Lift

/-! ## Columns and bad pieces -/

section Basic

/-- A column changes at some height. -/
theorem IsColumn.exists_change {c : Col} (hc : IsColumn c) : ∃ z, c (z - 1) ≠ c z := by
  obtain ⟨m, hm⟩ := hc.below
  obtain ⟨m', hm'⟩ := hc.above
  by_contra hcon
  have h₁ : ∀ z, c (z - 1) = c z := by
    intro z
    by_contra h'
    exact hcon ⟨z, h'⟩
  have h₂ : ∀ n : ℕ, c (m - 1 + (n : ℤ)) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact hm _ (by omega)
    | succ n ih =>
      have h₃ := h₁ (m - 1 + ((n + 1 : ℕ) : ℤ))
      have e : m - 1 + ((n + 1 : ℕ) : ℤ) - 1 = m - 1 + (n : ℤ) := by
        push_cast
        ring
      rw [e, ih] at h₃
      exact h₃.symm
  have h₄ := h₂ (m' - m + 1).toNat
  have h₅ := hm' (m - 1 + ((m' - m + 1).toNat : ℤ)) (by omega)
  rw [h₅] at h₄
  exact zero_ne_one h₄

/-- A regular column changes only at its height. -/
theorem flat_change {h z : ℤ} : flat h (z - 1) ≠ flat h z ↔ z = h := by
  constructor
  · intro h'
    by_contra hne
    refine h' ?_
    change (if z - 1 < h then (1 : ℤ) else 0) = if z < h then 1 else 0
    exact if_congr ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ rfl rfl
  · intro e
    change (if z - 1 < h then (1 : ℤ) else 0) ≠ if z < h then 1 else 0
    rw [ite_eq_left (show z - 1 < h by omega), ite_eq_right (show ¬ z < h by omega)]
    exact one_ne_zero

/-- The heights of the regular columns. -/
theorem exists_flat (b : Cell k → Col) : ∃ H : Cell k → ℤ,
    ∀ x, Regular (b x) → b x = flat (H x) := by
  have h₁ : ∀ x, ∃ h : ℤ, Regular (b x) → b x = flat h := by
    intro x
    by_cases hx : Regular (b x)
    · obtain ⟨h, hh⟩ := hx
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose H hH using h₁
  exact ⟨H, hH⟩

/-- Across a face that is not bad the columns are equal. -/
theorem eq_of_notMem {x : Cell k} {i : Fin k} (h : Piece.face x i ∉ bad a) :
    a x = a (x + dir i) := by
  by_contra h'
  exact h h'

/-- The face under a vertical plaquette is bad. -/
theorem face_mem_bad {x : Cell k} {i : Fin k} {z : ℤ} (h : Plaq.ver x i z ∈ surface a) :
    Piece.face x i ∈ bad a := by
  have h₁ : a x z ≠ a (x + dir i) z := h
  have h₂ : a x ≠ a (x + dir i) := fun h' ↦ h₁ (congrFun h' z)
  exact h₂

/-- The four plaquettes around a vertical edge: they stand at one height, over faces with a common
vertex, next to three cells. -/
theorem exists_of_mem_uprightEdge (P : Facts k) {x : Cell k} {i j : Fin k} (hij : i ≠ j) {z : ℤ}
    {p : Plaq k} (hp : p ∈ uprightEdge x i j z) : ∃ y l, p = .ver y l z ∧
      x + dir i + dir j ∈ (Piece.face y l).verts ∧ (y = x ∨ y = x + dir i ∨ y = x + dir j) := by
  have h := P.square x hij
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨x, i, rfl, h.1, Or.inl rfl⟩
  · exact ⟨x + dir i, j, rfl, h.2.1, Or.inr (Or.inl rfl)⟩
  · exact ⟨x, j, rfl, h.2.2.1, Or.inl rfl⟩
  · exact ⟨x + dir j, i, rfl, h.2.2.2, Or.inr (Or.inr rfl)⟩

end Basic

/-! ## Parts of a configuration -/

section Fits

/-- Near its bad pieces `b` is `a`, shifted by one height, and the other bad pieces of `a` do not
touch them. -/
structure Fits (a b : Cell k → Col) (t : ℤ) : Prop where
  eq_shift : ∀ x ∈ near (bad b), a x = shift t (b x)
  saturated : ∀ p ∈ bad a, ∀ v ∈ p.verts, v ∈ vset (bad b) → p ∈ bad b

/-- The plaquettes over the cells near the bad pieces of `b` and over the bad faces of `b`. -/
def Over (b : Cell k → Col) : Plaq k → Prop
  | .hor x _ => x ∈ near (bad b)
  | .ver x i _ => Piece.face x i ∈ bad b

theorem over_lift (t : ℤ) {p : Plaq k} (h : Over b p) : Over b (lift t p) := by
  cases p with
  | hor x z => exact h
  | ver x i z => exact h

theorem Fits.apply (h : Fits a b t) {x : Cell k} (hx : x ∈ near (bad b)) (z : ℤ) :
    a x (z + t) = b x z :=
  (congrFun (h.eq_shift x hx) (z + t)).trans (congrArg (b x) (add_sub_cancel_right z t))

theorem Fits.regular (P : Facts k) (h : Fits a b t) {x : Cell k} (hx : x ∈ near (bad b))
    (hr : Regular (b x)) : Regular (a x) := by
  obtain ⟨w, hw⟩ := hr
  exact ⟨w + t, by rw [h.eq_shift x hx, hw, P.shift_flat]⟩

/-- Over the part `b` the plaquettes of `a` are the shifted ones of `b`. -/
theorem Fits.lift_mem (P : Facts k) (h : Fits a b t) {p : Plaq k} (hp : Over b p) :
    lift t p ∈ surface a ↔ p ∈ surface b := by
  cases p with
  | hor x z =>
    have hx : x ∈ near (bad b) := hp
    have e : z + t - 1 = z - 1 + t := by ring
    change a x (z + t - 1) ≠ a x (z + t) ↔ b x (z - 1) ≠ b x z
    rw [e, h.apply hx (z - 1), h.apply hx z]
  | ver x i z =>
    have hf : Piece.face x i ∈ bad b := hp
    have hN := P.near_face hf
    change a x (z + t) ≠ a (x + dir i) (z + t) ↔ b x z ≠ b (x + dir i) z
    rw [h.apply hN.1 z, h.apply hN.2 z]

/-- Next to the other bad faces of `a` the columns of `b` are regular. -/
theorem Fits.regular_of_face (hk : 2 ≤ k) (P : Facts k) (h : Fits a b t) {x : Cell k} {i : Fin k}
    (hfa : Piece.face x i ∈ bad a) (hfb : Piece.face x i ∉ bad b) : Regular (b x) := by
  by_contra hx
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨j, hj⟩ := exists_ne i
  have hv := (P.square x hj.symm).1
  have hx' : Piece.cell x ∈ bad b := hx
  exact hfb (h.saturated _ hfa _ hv ⟨Piece.cell x, hx', (P.mem_face.1 hv).1⟩)

/-- Beside a bad face or an irregular column of `b` both cells are near the bad pieces. -/
theorem sides_mem (P : Facts k) {x : Cell k} {i : Fin k}
    (hf : Piece.face x i ∈ bad b ∨ ¬ Regular (b x)) :
    x ∈ near (bad b) ∧ x + dir i ∈ near (bad b) := by
  by_cases hl : Piece.face x i ∈ bad b
  · exact P.near_face hl
  · have hs := hf.resolve_left hl
    have hs' : ¬ Regular (b (x + dir i)) := by
      rw [← eq_of_notMem hl]
      exact hs
    have h₁ : Piece.cell x ∈ bad b := hs
    have h₂ : Piece.cell (x + dir i) ∈ bad b := hs'
    exact ⟨P.near_cell h₁, P.near_cell h₂⟩

/-! ## The parts of a connected interface -/

/-- **If `a` is a connected interface, its parts are.** -/
theorem Fits.isInterface (hk : 2 ≤ k) (P : Facts k) (h : Fits a b t)
    (ha : ∀ x, IsColumn (a x)) (hc : IsInterface a) : IsInterface b := by
  classical
  refine isInterface_iff_colour.2 fun χ hχ p hp q hq ↦ ?_
  obtain ⟨H, hH⟩ := exists_flat b
  have hHmem : ∀ x, Regular (b x) → Plaq.hor x (H x) ∈ surface b := by
    intro x hx
    change b x (H x - 1) ≠ b x (H x)
    rw [hH x hx]
    exact flat_change.2 rfl
  have hHeq : ∀ x z, Regular (b x) → b x (z - 1) ≠ b x z → z = H x := by
    intro x z hx hz
    rw [hH x hx] at hz
    exact flat_change.1 hz
  -- The colouring of `a`: over the part `b` it is that of `b`, and everything else over a cell or
  -- a face gets the colour of the only horizontal plaquette of `b` there.
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_colouring
    (fun (x : Cell k) (z : ℤ) ↦
      if Regular (b x) then χ (.hor x (H x)) else χ (.hor x (z + -t)))
    (fun (x : Cell k) (i : Fin k) (z : ℤ) ↦
      if Piece.face x i ∈ bad b then χ (.ver x i (z + -t)) else χ (.hor x (H x)))
  have hlow : ∀ r ∈ surface a, Over b r → ψ r = χ (lift (-t) r) ∧ lift (-t) r ∈ surface b := by
    intro r hr hN
    have h₂ : Over b (lift (-t) r) := over_lift (-t) hN
    have h₃ : lift (-t) r ∈ surface b := by
      refine (h.lift_mem P h₂).1 ?_
      rw [lift_lift_neg]
      exact hr
    refine ⟨?_, h₃⟩
    cases r with
    | hor x z =>
      have h₃' : b x (z + -t - 1) ≠ b x (z + -t) := h₃
      refine (hψ₁ x z).trans ?_
      change (if Regular (b x) then χ (.hor x (H x)) else χ (.hor x (z + -t))) =
        χ (.hor x (z + -t))
      by_cases hx : Regular (b x)
      · rw [ite_eq_left hx, hHeq x _ hx h₃']
      · rw [ite_eq_right hx]
    | ver x i z =>
      have hf : Piece.face x i ∈ bad b := hN
      exact (hψ₂ x i z).trans (ite_eq_left hf)
  -- across a face that is not bad in `b`, between regular columns
  have hflat : ∀ x i, Piece.face x i ∉ bad b → Regular (b x) →
      χ (.hor x (H x)) = χ (.hor (x + dir i) (H (x + dir i))) ∧ Regular (b (x + dir i)) := by
    intro x i hf hs
    have e := eq_of_notMem hf
    have hs' : Regular (b (x + dir i)) := by
      rw [← e]
      exact hs
    have h₁ : H x = H (x + dir i) := by
      refine hHeq _ _ hs' ?_
      rw [← e]
      exact hHmem x hs
    refine ⟨hχ _ (hHmem x hs) _ (hHmem _ hs') (Or.inl ⟨x, i, H x, Or.inl rfl, ?_⟩), hs'⟩
    exact Or.inr (Or.inl (congrArg (Plaq.hor (x + dir i)) h₁.symm))
  have hψ : Respects a ψ := by
    rintro p hp q hq (⟨x, i, z, hpf, hqf⟩ | ⟨x, i, j, z, hij, hpf, hqf⟩)
    · by_cases hf : Piece.face x i ∈ bad b ∨ ¬ Regular (b x)
      · have hN := sides_mem P hf
        have hside : Piece.face x i ∈ bad a → Piece.face x i ∈ bad b := by
          intro hfa
          by_contra hl
          exact hf.elim hl fun h' ↦ h' (h.regular_of_face hk P hfa hl)
        have hover : ∀ r ∈ surface a, r ∈ flatEdge x i z → Over b r := by
          intro r hr hrf
          rcases hrf with rfl | rfl | rfl | rfl
          · exact hN.1
          · exact hN.2
          · exact hside (face_mem_bad hr)
          · exact hside (face_mem_bad hr)
        obtain ⟨h₁, h₁'⟩ := hlow p hp (hover p hp hpf)
        obtain ⟨h₂, h₂'⟩ := hlow q hq (hover q hq hqf)
        rw [h₁, h₂]
        exact hχ _ h₁' _ h₂'
          (Or.inl ⟨x, i, z + -t, lift_flatEdge (-t) hpf, lift_flatEdge (-t) hqf⟩)
      · rw [not_or, not_not] at hf
        have h₁ := hflat x i hf.1 hf.2
        have hv : ∀ r ∈ flatEdge x i z, ψ r = χ (.hor x (H x)) := by
          intro r hrf
          rcases hrf with rfl | rfl | rfl | rfl
          · exact (hψ₁ _ _).trans (ite_eq_left hf.2)
          · exact ((hψ₁ _ _).trans (ite_eq_left h₁.2)).trans h₁.1.symm
          · exact (hψ₂ _ _ _).trans (ite_eq_right hf.1)
          · exact (hψ₂ _ _ _).trans (ite_eq_right hf.1)
        exact (hv p hpf).trans (hv q hqf).symm
    · obtain ⟨y, l, rfl, hv, hy⟩ := exists_of_mem_uprightEdge P hij hpf
      obtain ⟨y', l', rfl, hv', hy'⟩ := exists_of_mem_uprightEdge P hij hqf
      have hfa := face_mem_bad hp
      have hfa' := face_mem_bad hq
      by_cases hfb : Piece.face y l ∈ bad b
      · have hfb' : Piece.face y' l' ∈ bad b :=
          h.saturated _ hfa' _ hv' ⟨Piece.face y l, hfb, hv⟩
        obtain ⟨h₁, h₁'⟩ := hlow (.ver y l z) hp hfb
        obtain ⟨h₂, h₂'⟩ := hlow (.ver y' l' z) hq hfb'
        rw [h₁, h₂]
        exact hχ _ h₁' _ h₂'
          (Or.inr ⟨x, i, j, z + -t, hij, lift_uprightEdge (-t) hpf, lift_uprightEdge (-t) hqf⟩)
      · -- no face with this vertex is bad in `b`
        have hno : ∀ e : Piece k, x + dir i + dir j ∈ e.verts → e ∉ bad b := fun e he heb ↦
          hfb (h.saturated _ hfa _ hv ⟨e, heb, he⟩)
        have hxi := hno _ (P.square x hij).1
        have hxj := hno _ (P.square x hij).2.2.1
        have hby : b y = b x := by
          rcases hy with e | e | e
          · rw [e]
          · rw [e]
            exact (eq_of_notMem hxi).symm
          · rw [e]
            exact (eq_of_notMem hxj).symm
        have hreg : Regular (b x) := by
          rw [← hby]
          exact h.regular_of_face hk P hfa hfb
        have hval : ∀ u, u = x ∨ u = x + dir i ∨ u = x + dir j →
            χ (.hor u (H u)) = χ (.hor x (H x)) := by
          intro u hu
          rcases hu with e | e | e
          · rw [e]
          · rw [e]
            exact (hflat x i hxi hreg).1.symm
          · rw [e]
            exact (hflat x j hxj hreg).1.symm
        have h₁ : ψ (.ver y l z) = χ (.hor x (H x)) :=
          ((hψ₂ y l z).trans (ite_eq_right hfb)).trans (hval y hy)
        have h₂ : ψ (.ver y' l' z) = χ (.hor x (H x)) :=
          ((hψ₂ y' l' z).trans (ite_eq_right (hno _ hv'))).trans (hval y' hy')
        exact h₁.trans h₂.symm
  -- each colour of `b` occurs in `a`
  have hsurj : ∀ r ∈ surface b, ∃ r' ∈ surface a, ψ r' = χ r := by
    intro r hr
    by_cases hN : Over b r
    · have h₁ := (h.lift_mem P hN).2 hr
      refine ⟨lift t r, h₁, ?_⟩
      have h₂ := (hlow (lift t r) h₁ (over_lift t hN)).1
      rw [lift_neg_lift] at h₂
      exact h₂
    · cases r with
      | hor x z =>
        have hx : Regular (b x) := by
          by_contra hx
          have hx' : Piece.cell x ∈ bad b := hx
          exact hN (P.near_cell hx')
        obtain ⟨w, hw⟩ := (ha x).exists_change
        refine ⟨.hor x w, hw, ?_⟩
        rw [hHeq x z hx hr]
        exact (hψ₁ x w).trans (ite_eq_left hx)
      | ver x i z => exact (hN (face_mem_bad hr)).elim
  obtain ⟨p', hp', e⟩ := hsurj p hp
  obtain ⟨q', hq', e'⟩ := hsurj q hq
  exact e.symm.trans ((isInterface_iff_colour.1 hc ψ hψ p' hp' q' hq').trans e')

/-! ## Configurations with connected parts -/

/-- **A connected part has only one colour.**  Let `χ` be a colouring that does not change between
adjacent plaquettes of `a` over the part `b`, and let `γ` be a colouring of the cells that does not
change across the good faces of `b` and agrees with `χ` over the regular columns near the bad pieces
of `b`.  If `b` is connected, `χ` has one value over the part `b`, and `γ` has this value at all
regular columns of `b`. -/
theorem Fits.colour (P : Facts k) (h : Fits a b t) (hb : IsInterface b) {χ : Plaq k → ZMod 2}
    (hχ : ∀ p ∈ surface a, Over b p → ∀ q ∈ surface a, Over b q → Adjacent p q → χ p = χ q)
    {γ : Cell k → ZMod 2}
    (hγ : ∀ x i, Piece.face x i ∉ bad b → γ x = γ (x + dir i))
    (hγN : ∀ x ∈ near (bad b), ∀ z, Plaq.hor x z ∈ surface a → Regular (b x) →
      χ (.hor x z) = γ x) :
    ∃ s, (∀ x, Regular (b x) → γ x = s) ∧ ∀ p ∈ surface a, Over b p → χ p = s := by
  classical
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_colouring
    (fun (x : Cell k) (z : ℤ) ↦ if Regular (b x) then γ x else χ (.hor x (z + t)))
    (fun (x : Cell k) (i : Fin k) (z : ℤ) ↦ χ (.ver x i (z + t)))
  have hup : ∀ p ∈ surface b, Over b p → ψ p = χ (lift t p) := by
    intro p hp hN
    have h₁ := (h.lift_mem P hN).2 hp
    cases p with
    | hor x z =>
      have hx : x ∈ near (bad b) := hN
      refine (hψ₁ x z).trans ?_
      by_cases hs : Regular (b x)
      · exact (ite_eq_left hs).trans (hγN x hx (z + t) h₁ hs).symm
      · exact ite_eq_right hs
    | ver x i z => exact hψ₂ x i z
  have hψ : Respects b ψ := by
    rintro p hp q hq (⟨x, i, z, hpf, hqf⟩ | ⟨x, i, j, z, hij, hpf, hqf⟩)
    · by_cases hf : Piece.face x i ∈ bad b ∨ ¬ Regular (b x)
      · have hN := sides_mem P hf
        have hover : ∀ r ∈ surface b, r ∈ flatEdge x i z → Over b r := by
          intro r hr hrf
          rcases hrf with rfl | rfl | rfl | rfl
          · exact hN.1
          · exact hN.2
          · exact face_mem_bad hr
          · exact face_mem_bad hr
        have hp' := hover p hp hpf
        have hq' := hover q hq hqf
        rw [hup p hp hp', hup q hq hq']
        exact hχ _ ((h.lift_mem P hp').2 hp) (over_lift t hp') _ ((h.lift_mem P hq').2 hq)
          (over_lift t hq') (Or.inl ⟨x, i, z + t, lift_flatEdge t hpf, lift_flatEdge t hqf⟩)
      · rw [not_or, not_not] at hf
        have hs : Regular (b (x + dir i)) := by
          rw [← eq_of_notMem hf.1]
          exact hf.2
        have hv : ∀ r ∈ surface b, r ∈ flatEdge x i z → ψ r = γ x := by
          intro r hr hrf
          rcases hrf with rfl | rfl | rfl | rfl
          · exact (hψ₁ _ _).trans (ite_eq_left hf.2)
          · exact ((hψ₁ _ _).trans (ite_eq_left hs)).trans (hγ x i hf.1).symm
          · exact (hf.1 (face_mem_bad hr)).elim
          · exact (hf.1 (face_mem_bad hr)).elim
        exact (hv p hp hpf).trans (hv q hq hqf).symm
    · obtain ⟨y, l, rfl, _, _⟩ := exists_of_mem_uprightEdge P hij hpf
      obtain ⟨y', l', rfl, _, _⟩ := exists_of_mem_uprightEdge P hij hqf
      have hp' : Over b (.ver y l z) := face_mem_bad hp
      have hq' : Over b (.ver y' l' z) := face_mem_bad hq
      rw [hup _ hp hp', hup _ hq hq']
      exact hχ _ ((h.lift_mem P hp').2 hp) (over_lift t hp') _ ((h.lift_mem P hq').2 hq)
        (over_lift t hq')
        (Or.inr ⟨x, i, j, z + t, hij, lift_uprightEdge t hpf, lift_uprightEdge t hqf⟩)
  -- all values occur in `b`
  have hs₁ : ∀ x, Regular (b x) → ∃ q ∈ surface b, ψ q = γ x := by
    intro x hx
    have hx' := hx
    obtain ⟨w, hw⟩ := hx'
    refine ⟨.hor x w, ?_, (hψ₁ x w).trans (ite_eq_left hx)⟩
    change b x (w - 1) ≠ b x w
    rw [hw]
    exact flat_change.2 rfl
  have hs₂ : ∀ p ∈ surface a, Over b p → ∃ q ∈ surface b, ψ q = χ p := by
    intro p hp hN
    have h₂ : Over b (lift (-t) p) := over_lift (-t) hN
    have h₃ : lift (-t) p ∈ surface b := by
      refine (h.lift_mem P h₂).1 ?_
      rw [lift_lift_neg]
      exact hp
    refine ⟨lift (-t) p, h₃, ?_⟩
    rw [hup _ h₃ h₂, lift_lift_neg]
  have hone := isInterface_iff_colour.1 hb ψ hψ
  by_cases hex : (surface b).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hex
    refine ⟨ψ p₀, fun x hx ↦ ?_, fun p hp hN ↦ ?_⟩
    · obtain ⟨q, hq, e⟩ := hs₁ x hx
      exact e.symm.trans (hone q hq p₀ hp₀)
    · obtain ⟨q, hq, e⟩ := hs₂ p hp hN
      exact e.symm.trans (hone q hq p₀ hp₀)
  · refine ⟨0, fun x hx ↦ ?_, fun p hp hN ↦ ?_⟩
    · obtain ⟨q, hq, _⟩ := hs₁ x hx
      exact (hex ⟨q, hq⟩).elim
    · obtain ⟨q, hq, _⟩ := hs₂ p hp hN
      exact (hex ⟨q, hq⟩).elim

/-- **A connected finite wall has only one colour.**  Here `w` is a finite wall of some set `S` of
pieces, and `c` is a colouring of the cells that does not change across the faces outside `S` and
agrees with `χ` over the regular columns of `a`. -/
theorem Fits.colour_finite (P : Facts k) (h : Fits a b t) {S w : Set (Piece k)}
    (hw : IsWall S w) (hfin : w.Finite) (hbw : bad b = w) (hb : IsInterface b)
    {χ : Plaq k → ZMod 2}
    (hχ : ∀ p ∈ surface a, Over b p → ∀ q ∈ surface a, Over b q → Adjacent p q → χ p = χ q)
    {c : Cell k → ZMod 2} (hc : ∀ x i, Piece.face x i ∉ S → c x = c (x + dir i))
    (hcχ : ∀ x z, Plaq.hor x z ∈ surface a → Regular (a x) → χ (.hor x z) = c x) :
    ∃ s, ∀ p ∈ surface a, Over b p → χ p = s := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ x ∈ near w, c x - part w c x = s₀ := by
    by_cases hne : (near w).Nonempty
    · obtain ⟨y, hy⟩ := hne
      exact ⟨c y - part w c y, fun x hx ↦ P.sub_part hw hfin hc x hx y hy⟩
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  have hpart : ∀ x i, Piece.face x i ∉ bad b → part w c x = part w c (x + dir i) := by
    intro x i hx
    rw [hbw] at hx
    have h₁ : diff (part w c) x i = cut w (diff c) x i :=
      congrFun (congrFun (P.diff_part hw hfin hc) x) i
    have h₂ : cut w (diff c) x i = 0 := by
      unfold cut
      exact ite_eq_right hx
    exact (sub_eq_zero.1 (h₁.trans h₂)).symm
  obtain ⟨s, _, hs⟩ := h.colour P hb hχ (γ := fun x ↦ s₀ + part w c x)
    (fun x i hx ↦ congrArg (fun y ↦ s₀ + y) (hpart x i hx))
    (fun x hx z hz hr ↦ by
      have h₁ := hcχ x z hz (h.regular P hx hr)
      rw [hbw] at hx
      exact h₁.trans (sub_eq_iff_eq_add.1 (hs₀ x hx)))
  exact ⟨s, hs⟩

/-! ## The base and the standard walls are parts -/

/-- The standard wall `single a w` is a part of `a`. -/
theorem fits_single (P : Facts k) {g : Cell k → ℤ} (ha : IsConfig g a) {w : Set (Piece k)}
    (hw : IsWall (bad a) w) (hfin : w.Finite) : Fits a (single a w) (level a w) where
  eq_shift := by
    rw [P.bad_single ha hw hfin]
    exact P.eq_shift ha hw hfin
  saturated := by
    rw [P.bad_single ha hw hfin]
    exact fun p hp v hv hvw ↦ P.mem_wall hw hp hv hvw

/-- A bad piece of the base lies in an infinite wall of `a`. -/
theorem exists_infinite_wall (P : Facts k) {g : Cell k → ℤ} (ha : IsConfig g a) (hf : FewWalls a)
    {p : Piece k} (hp : p ∈ bad (rest a)) :
    ∃ w, IsWall (bad a) w ∧ w.Infinite ∧ p ∈ w ∧ w ⊆ bad (rest a) := by
  obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
  have h₁ := (P.wall_rest ha hf).1 hw
  exact ⟨w, h₁.1, h₁.2, hpw, P.subset hw⟩

/-- The base is a part of `a`. -/
theorem fits_rest (P : Facts k) {g : Cell k → ℤ} (ha : IsConfig g a) (hf : FewWalls a) :
    Fits a (rest a) 0 where
  eq_shift := by
    rintro x ⟨v, ⟨p, hp, hvp⟩, hvx⟩
    obtain ⟨w, hw, hinf, hpw, _⟩ := exists_infinite_wall P ha hf hp
    refine (P.eq_rest ha hf hw hinf x ⟨v, ⟨p, hpw, hvp⟩, hvx⟩).trans ?_
    exact funext fun z ↦ congrArg (rest a x) (sub_zero z).symm
  saturated := by
    rintro q hq v hvq ⟨p, hp, hvp⟩
    obtain ⟨w, hw, _, hpw, hsub⟩ := exists_infinite_wall P ha hf hp
    exact hsub (P.mem_wall hw hq hvq ⟨p, hpw, hvp⟩)

/-! ## The theorem -/

/-- Some height at which a column changes, chosen in the same way for equal columns. -/
theorem exists_choice (ha : ∀ x, IsColumn (a x)) :
    ∃ τ : Col → ℤ, ∀ x, Plaq.hor x (τ (a x)) ∈ surface a := by
  have h₁ : ∀ c : Col, ∃ z, IsColumn c → c (z - 1) ≠ c z := by
    intro c
    by_cases hc : IsColumn c
    · obtain ⟨w, hw⟩ := hc.exists_change
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ (hc h).elim⟩
  choose τ hτ using h₁
  exact ⟨τ, fun x ↦ hτ (a x) (ha x)⟩

/-- A regular column changes only at the chosen height. -/
theorem eq_choice {τ : Col → ℤ} (hτ : ∀ x, Plaq.hor x (τ (a x)) ∈ surface a) {x : Cell k} {z : ℤ}
    (hz : Plaq.hor x z ∈ surface a) (hr : Regular (a x)) : z = τ (a x) := by
  obtain ⟨w, hw⟩ := hr
  have h₁ : ∀ y, a x (y - 1) ≠ a x y → y = w := by
    intro y hy
    rw [hw] at hy
    exact flat_change.1 hy
  exact (h₁ z hz).trans (h₁ _ (hτ x)).symm

/-- **A configuration is a connected interface if and only if its base and its standard walls are.**
The walls are those of `a`; for the family of standard walls see `isInterface_iff`. -/
theorem isInterface_iff_walls (hk : 2 ≤ k) (P : Facts k) {g : Cell k → ℤ} (ha : IsConfig g a)
    (hf : FewWalls a) : IsInterface a ↔ IsInterface (rest a) ∧
      ∀ w, IsWall (bad a) w → w.Finite → IsInterface (single a w) := by
  refine ⟨fun hc ↦ ⟨(fits_rest P ha hf).isInterface hk P ha.column hc, fun w hw hfin ↦
    (fits_single P ha hw hfin).isInterface hk P ha.column hc⟩, ?_⟩
  rintro ⟨hb₀, hb⟩
  refine isInterface_iff_colour.2 fun χ hχ ↦ ?_
  -- the colour of a cell is that of one horizontal plaquette over it
  obtain ⟨τ, hτ⟩ := exists_choice ha.column
  obtain ⟨c, hc⟩ : ∃ c : Cell k → ZMod 2, ∀ x, c x = χ (.hor x (τ (a x))) := ⟨_, fun _ ↦ rfl⟩
  have hcq : ∀ x i, Piece.face x i ∉ bad a → c x = c (x + dir i) := by
    intro x i hx
    have e : τ (a (x + dir i)) = τ (a x) := by rw [eq_of_notMem hx]
    rw [hc, hc]
    exact hχ _ (hτ x) _ (hτ (x + dir i)) (Or.inl ⟨x, i, τ (a x), Or.inl rfl,
      Or.inr (Or.inl (congrArg (Plaq.hor (x + dir i)) e))⟩)
  have hcs : ∀ x z, Plaq.hor x z ∈ surface a → Regular (a x) → χ (.hor x z) = c x := by
    intro x z hz hr
    exact (congrArg (fun y ↦ χ (.hor x y)) (eq_choice hτ hz hr)).trans (hc x).symm
  have hχ' : ∀ b : Cell k → Col, ∀ p ∈ surface a, Over b p → ∀ q ∈ surface a, Over b q →
      Adjacent p q → χ p = χ q := fun _ p hp _ q hq _ had ↦ hχ p hp q hq had
  -- the finite walls
  have hwall : ∀ w, IsWall (bad a) w → w.Finite → ∃ s, (∀ x ∈ near w, c x = s) ∧
      ∀ p ∈ surface a, Over (single a w) p → χ p = s := by
    intro w hw hfin
    have hbw := P.bad_single ha hw hfin
    obtain ⟨s, hs⟩ := (fits_single P ha hw hfin).colour_finite P hw hfin hbw (hb w hw hfin)
      (hχ' _) hcq hcs
    refine ⟨s, fun x hx ↦ (hc x).trans (hs _ (hτ x) ?_), hs⟩
    change x ∈ near (bad (single a w))
    rw [hbw]
    exact hx
  -- so the colour changes at most across the bad faces of the base
  have hc₀ : ∀ x i, Piece.face x i ∉ bad (rest a) → c x = c (x + dir i) := by
    intro x i hx
    by_cases hxa : Piece.face x i ∈ bad a
    · obtain ⟨w, hw, hxw⟩ := P.exists_wall hxa
      by_cases hfin : w.Finite
      · obtain ⟨s, hs, _⟩ := hwall w hw hfin
        have hN := P.near_face hxw
        exact (hs _ hN.1).trans (hs _ hN.2).symm
      · exact (hx (P.subset ((P.wall_rest ha hf).2 ⟨hw, hfin⟩) hxw)).elim
    · exact hcq x i hxa
  obtain ⟨s₀, h₂, h₃⟩ := (fits_rest P ha hf).colour P hb₀ (hχ' _) hc₀
    fun x hx z hz hr ↦ hcs x z hz ((fits_rest P ha hf).regular P hx hr)
  have hcall : ∀ x, c x = s₀ := by
    intro x
    by_cases hx : Regular (rest a x)
    · exact h₂ x hx
    · have hx' : Piece.cell x ∈ bad (rest a) := hx
      have hN : Over (rest a) (.hor x (τ (a x))) := P.near_cell hx'
      exact (hc x).trans (h₃ _ (hτ x) hN)
  -- a plaquette over a bad piece of `a`
  have hbad : ∀ p ∈ surface a, p.under ∈ bad a → χ p = s₀ := by
    intro p hp hpa
    obtain ⟨w, hw, hpw⟩ := P.exists_wall hpa
    by_cases hfin : w.Finite
    · obtain ⟨s, hs, hs'⟩ := hwall w hw hfin
      have hbw := P.bad_single ha hw hfin
      have hsame : s = s₀ := by
        obtain ⟨y, hy⟩ : (near w).Nonempty := by
          cases p with
          | hor x z => exact ⟨x, P.near_cell hpw⟩
          | ver x i z => exact ⟨x, (P.near_face hpw).1⟩
        exact (hs y hy).symm.trans (hcall y)
      refine (hs' p hp ?_).trans hsame
      cases p with
      | hor x z =>
        change x ∈ near (bad (single a w))
        rw [hbw]
        exact P.near_cell hpw
      | ver x i z =>
        change Piece.face x i ∈ bad (single a w)
        rw [hbw]
        exact hpw
    · have hsub := P.subset ((P.wall_rest ha hf).2 ⟨hw, hfin⟩)
      refine h₃ p hp ?_
      cases p with
      | hor x z => exact P.near_cell (hsub hpw)
      | ver x i z => exact hsub hpw
  have hall : ∀ p ∈ surface a, χ p = s₀ := by
    intro p hp
    cases p with
    | hor x z =>
      by_cases hx : Regular (a x)
      · exact (hcs x z hp hx).trans (hcall x)
      · exact hbad (.hor x z) hp hx
    | ver x i z => exact hbad (.ver x i z) hp (face_mem_bad hp)
  exact fun p hp q hq ↦ (hall p hp).trans (hall q hq).symm

/-- **A configuration is a connected interface if and only if its base and all standard walls of its
family are.** -/
theorem isInterface_iff (hk : 2 ≤ k) (P : Facts k) {g : Cell k → ℤ} (ha : IsConfig g a)
    (hf : FewWalls a) :
    IsInterface a ↔ IsInterface (rest a) ∧ ∀ b ∈ family a, IsInterface b := by
  classical
  refine (isInterface_iff_walls hk P ha hf).trans (and_congr_right fun _ ↦ ?_)
  unfold family
  constructor
  · intro h b hb
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have hw' := (P.mem_finWalls hf).1 hw
    exact h w hw'.1 hw'.2
  · intro h w hw hfin
    exact h _ (Finset.mem_image_of_mem _ ((P.mem_finWalls hf).2 ⟨hw, hfin⟩))

end Fits

/-! ## The flat boundary condition -/

section Flat

/-- The flat configuration is a connected interface. -/
theorem isInterface_flat (P : Facts k) (h : ℤ) : IsInterface fun _ : Cell k ↦ flat h := by
  refine isInterface_iff_colour.2 fun χ hχ p hp q hq ↦ ?_
  have h₀ : flat h (h - 1) ≠ flat h h := flat_change.2 rfl
  have hmem : ∀ x : Cell k, Plaq.hor x h ∈ surface fun _ : Cell k ↦ flat h := fun _ ↦ h₀
  have hform : ∀ r ∈ surface (fun _ : Cell k ↦ flat h), ∃ x, r = .hor x h := by
    intro r hr
    cases r with
    | hor x z =>
      have h₁ : flat h (z - 1) ≠ flat h z := hr
      exact ⟨x, congrArg (Plaq.hor x) (flat_change.1 h₁)⟩
    | ver x i z =>
      have h₁ : flat h z ≠ flat h z := hr
      exact (h₁ rfl).elim
  have hconst := P.const (f := fun x ↦ χ (.hor x h)) fun x i ↦
    hχ _ (hmem x) _ (hmem (x + dir i)) (Or.inl ⟨x, i, h, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  obtain ⟨x, rfl⟩ := hform p hp
  obtain ⟨y, rfl⟩ := hform q hq
  exact hconst x y

/-- **With flat boundary condition: a configuration is a connected interface if and only if all its
standard walls are.** -/
theorem isInterface_iff_of_zero (hk : 2 ≤ k) (P : Facts k) (ha : IsConfig 0 a) :
    IsInterface a ↔ ∀ b ∈ family a, IsInterface b := by
  refine (isInterface_iff hk P ha (P.tame_zero a ha)).trans ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [P.rest_zero ha]
  exact isInterface_flat P 0

end Flat

end ColdIsing.Walls

import GroupApproximation.Steiner.Defs

/-!
# Calculating in a strict infinity-category

The composite as a relation, the arrows that are built from given ones by composing, and the
product of two infinity-categories. Nothing here is new; it is the notation in which Steiner's
theorem is proved in the files after this one.
-/

set_option autoImplicit false

namespace Simpson

universe u v

namespace InfCat

variable {X : Type u} (C : InfCat X)

/-- The composite as a relation: `z` is `x #_n y`. -/
def Is (n : ℕ) (x y z : X) : Prop := ∃ h, C.comp n x y h = z

/-- What is built from the arrows `g b` by composing. -/
inductive Gen {B : Type v} (g : B → X) : X → Prop
  | gen (b : B) : Gen g (g b)
  | comp {n : ℕ} {x y z : X} (h : C.Is n x y z) (hx : Gen g x) (hy : Gen g y) : Gen g z

variable {C}

theorem Is.unique {n : ℕ} {x y z z' : X} (h : C.Is n x y z) (h' : C.Is n x y z') : z = z' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  rfl

theorem Is.glue {n : ℕ} {x y z : X} (h : C.Is n x y z) : C.tgt n x = C.src n y := by
  obtain ⟨a, -⟩ := h
  exact a

theorem exists_is {n : ℕ} {x y : X} (h : C.tgt n x = C.src n y) : ∃ z, C.Is n x y z :=
  ⟨_, h, rfl⟩

/-- Composing with an end changes nothing. -/
theorem is_left {n : ℕ} {s x : X} (h : C.src n x = s) : C.Is n s x x := by
  subst h
  exact ⟨C.tgt_src_ge x le_rfl, C.src_comp_self ..⟩

theorem is_right {n : ℕ} {t x : X} (h : C.tgt n x = t) : C.Is n x t x := by
  subst h
  exact ⟨(C.src_tgt_ge x le_rfl).symm, C.comp_tgt_self ..⟩

/-- `x (y z) = (x y) z`, with the brackets moved to the left. -/
theorem Is.assoc_left {n : ℕ} {x y z yz t : X} (h : C.Is n x yz t) (h' : C.Is n y z yz) :
    ∃ xy, C.Is n x y xy ∧ C.Is n xy z t := by
  obtain ⟨b, rfl⟩ := h'
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, d, e⟩ := C.assoc n x y z b a
  exact ⟨_, ⟨c, rfl⟩, ⟨d, e.symm⟩⟩

/-- `(x y) z = x (y z)`, with the brackets moved to the right. -/
theorem Is.assoc_right {n : ℕ} {x y z xy t : X} (h : C.Is n xy z t) (h' : C.Is n x y xy) :
    ∃ yz, C.Is n y z yz ∧ C.Is n x yz t := by
  obtain ⟨b, rfl⟩ := h'
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, d, e⟩ := C.assoc' n x y z b a
  exact ⟨_, ⟨c, rfl⟩, ⟨d, e.symm⟩⟩

/-- Interchange: rows `x y`, `z w` in direction `n`, columns in direction `k < n`. -/
theorem Is.inter {k n : ℕ} {x y z w xy zw t : X} (hk : k < n) (h₁ : C.Is n x y xy)
    (h₂ : C.Is n z w zw) (h₃ : C.Is k xy zw t) :
    ∃ xz yw, C.Is k x z xz ∧ C.Is k y w yw ∧ C.Is n xz yw t := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  obtain ⟨c, rfl⟩ := h₃
  obtain ⟨d, e, f, h⟩ := C.interchange x y z w a b c hk
  exact ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, ⟨f, h.symm⟩⟩

/-- A composite in a low direction is one in a high direction: first `u`, then `v`. -/
theorem Is.first_left {k n : ℕ} {u v t : X} (hk : k < n) (h : C.Is k u v t) :
    ∃ p q, C.Is k u (C.src n v) p ∧ C.Is k (C.tgt n u) v q ∧ C.Is n p q t :=
  Is.inter hk (is_right rfl) (is_left rfl) h

/-- A composite in a low direction is one in a high direction: first `v`, then `u`. -/
theorem Is.first_right {k n : ℕ} {u v t : X} (hk : k < n) (h : C.Is k u v t) :
    ∃ p q, C.Is k (C.src n u) v p ∧ C.Is k u (C.tgt n v) q ∧ C.Is n p q t :=
  Is.inter hk (is_left rfl) (is_right rfl) h

/-! ### Dimension -/

theorem HasDim.unique {n m : ℕ} {x : X} (h : C.HasDim n x) (h' : C.HasDim m x) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h.1 (h'.2 n hlt)
  · exact heq
  · exact absurd h'.1 (h.2 m hgt)

variable (C) in
theorem exists_hasDim (x : X) : ∃ n, C.HasDim n x := by
  classical
  have h : ∃ n, C.src n x = x := by
    obtain ⟨n, hn, -⟩ := C.exists_dim x
    exact ⟨n, hn⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem HasDim.src_eq {n m : ℕ} {x : X} (h : C.HasDim n x) (hm : n ≤ m) : C.src m x = x := by
  have := C.src_src_ge x hm
  rwa [h.1] at this

theorem HasDim.tgt_eq {n m : ℕ} {x : X} (h : C.HasDim n x) (hm : n ≤ m) : C.tgt m x = x := by
  have := C.tgt_src_ge x hm
  rwa [h.1] at this

theorem HasDim.le_of_src_eq {n m : ℕ} {x : X} (h : C.HasDim n x) (hm : C.src m x = x) : n ≤ m := by
  by_contra hlt
  exact h.2 m (not_le.1 hlt) hm

/-! ### The product -/

/-- The product of two infinity-categories. -/
def prod {Y : Type v} (C : InfCat X) (D : InfCat Y) : InfCat (X × Y) where
  src n p := (C.src n p.1, D.src n p.2)
  tgt n p := (C.tgt n p.1, D.tgt n p.2)
  comp n p q h := (C.comp n p.1 q.1 (congrArg Prod.fst h), D.comp n p.2 q.2 (congrArg Prod.snd h))
  exists_dim p := by
    obtain ⟨n, hn, hn'⟩ := C.exists_dim p.1
    obtain ⟨m, hm, hm'⟩ := D.exists_dim p.2
    refine ⟨max n m, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · have := C.src_src_ge p.1 (le_max_left n m)
      rwa [hn] at this
    · have := D.src_src_ge p.2 (le_max_right n m)
      rwa [hm] at this
    · have := C.tgt_src_ge p.1 (le_max_left n m)
      rwa [hn] at this
    · have := D.tgt_src_ge p.2 (le_max_right n m)
      rwa [hm] at this
  src_src_lt p h := Prod.ext (C.src_src_lt p.1 h) (D.src_src_lt p.2 h)
  src_tgt_lt p h := Prod.ext (C.src_tgt_lt p.1 h) (D.src_tgt_lt p.2 h)
  tgt_src_lt p h := Prod.ext (C.tgt_src_lt p.1 h) (D.tgt_src_lt p.2 h)
  tgt_tgt_lt p h := Prod.ext (C.tgt_tgt_lt p.1 h) (D.tgt_tgt_lt p.2 h)
  src_src_ge p h := Prod.ext (C.src_src_ge p.1 h) (D.src_src_ge p.2 h)
  src_tgt_ge p h := Prod.ext (C.src_tgt_ge p.1 h) (D.src_tgt_ge p.2 h)
  tgt_src_ge p h := Prod.ext (C.tgt_src_ge p.1 h) (D.tgt_src_ge p.2 h)
  tgt_tgt_ge p h := Prod.ext (C.tgt_tgt_ge p.1 h) (D.tgt_tgt_ge p.2 h)
  src_comp_self _ _ _ := Prod.ext (C.src_comp_self ..) (D.src_comp_self ..)
  comp_tgt_self _ _ _ := Prod.ext (C.comp_tgt_self ..) (D.comp_tgt_self ..)
  src_comp _ _ _ _ := Prod.ext (C.src_comp ..) (D.src_comp ..)
  tgt_comp _ _ _ _ := Prod.ext (C.tgt_comp ..) (D.tgt_comp ..)
  src_comp_gt p q h hk := by
    obtain ⟨a, ha⟩ := C.src_comp_gt p.1 q.1 (congrArg Prod.fst h) hk
    obtain ⟨b, hb⟩ := D.src_comp_gt p.2 q.2 (congrArg Prod.snd h) hk
    exact ⟨Prod.ext a b, Prod.ext ha hb⟩
  tgt_comp_gt p q h hk := by
    obtain ⟨a, ha⟩ := C.tgt_comp_gt p.1 q.1 (congrArg Prod.fst h) hk
    obtain ⟨b, hb⟩ := D.tgt_comp_gt p.2 q.2 (congrArg Prod.snd h) hk
    exact ⟨Prod.ext a b, Prod.ext ha hb⟩
  assoc n p q r h₁ h₂ := by
    obtain ⟨a, b, h⟩ := C.assoc n p.1 q.1 r.1 (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
    obtain ⟨a', b', h'⟩ := D.assoc n p.2 q.2 r.2 (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
    exact ⟨Prod.ext a a', Prod.ext b b', Prod.ext h h'⟩
  assoc' n p q r h₁ h₂ := by
    obtain ⟨a, b, h⟩ := C.assoc' n p.1 q.1 r.1 (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
    obtain ⟨a', b', h'⟩ := D.assoc' n p.2 q.2 r.2 (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
    exact ⟨Prod.ext a a', Prod.ext b b', Prod.ext h h'⟩
  interchange p q r s h₁ h₂ h₃ hk := by
    obtain ⟨a, b, c, h⟩ := C.interchange p.1 q.1 r.1 s.1 (congrArg Prod.fst h₁)
      (congrArg Prod.fst h₂) (congrArg Prod.fst h₃) hk
    obtain ⟨a', b', c', h'⟩ := D.interchange p.2 q.2 r.2 s.2 (congrArg Prod.snd h₁)
      (congrArg Prod.snd h₂) (congrArg Prod.snd h₃) hk
    exact ⟨Prod.ext a a', Prod.ext b b', Prod.ext c c', Prod.ext h h'⟩

theorem prod_is_iff {Y : Type v} {D : InfCat Y} {n : ℕ} {p q r : X × Y} :
    (C.prod D).Is n p q r ↔ C.Is n p.1 q.1 r.1 ∧ D.Is n p.2 q.2 r.2 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨congrArg Prod.fst h, rfl⟩, ⟨congrArg Prod.snd h, rfl⟩⟩
  · rintro ⟨⟨h, e⟩, ⟨h', e'⟩⟩
    exact ⟨Prod.ext h h', Prod.ext e e'⟩

end InfCat

end Simpson

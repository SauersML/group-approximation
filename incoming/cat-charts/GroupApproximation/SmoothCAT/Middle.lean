import GroupApproximation.SmoothCAT.Outer

/-!
# The step across a lens

Let `φ1 = min φ (max φ' h1)` and `φ2 = min φ1 (max φ' h2)`, as in `Outer.lean`. The LENS is the set
`{0 ≤ h1, h2 ≤ 0}`. Let it lie between the boundaries of `φ'` and `φ`. Then the boundaries of `φ2` and `φ1` are equal
outside the lens. In the lens they are the two faces `{h2 = 0}` and `{h1 = 0}`. So a homeomorphism of the two
faces that fixes the common points gives a homeomorphism of the two boundaries (`isGood_middle`).
`isGood_of_lens` is the general form, for a lens of any size.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Gluing a homeomorphism to the identity -/

section Glue

variable {Y : Type*} [TopologicalSpace Y] {A B C P Q : Set Y}

open Classical in
/-- The map `T` on `P`, and the identity elsewhere. -/
noncomputable def glueFun (T : P → Q) (x : Y) : Y := if hx : x ∈ P then (T ⟨x, hx⟩ : Y) else x

theorem glueFun_mem (T : P → Q) {x : Y} (hx : x ∈ P) : glueFun T x = (T ⟨x, hx⟩ : Y) := dif_pos hx

theorem glueFun_fix {T : P → Q} (fix : ∀ p : P, (p : Y) ∈ C → (T p : Y) = p) {x : Y} (hx : x ∈ C) :
    glueFun T x = x := by
  by_cases h : x ∈ P
  · rw [glueFun_mem T h]
    exact fix ⟨x, h⟩ hx
  · exact dif_neg h

theorem continuous_glueFun {T : P → Q} (cT : Continuous T) (hC : IsClosed C) (hP : IsClosed P)
    (hA : ∀ x ∈ A, x ∈ C ∨ x ∈ P) (fix : ∀ p : P, (p : Y) ∈ C → (T p : Y) = p) :
    Continuous fun x : A => glueFun T (x : Y) := by
  rw [continuous_iff_isClosed]
  intro S hS
  have e : (fun x : A => glueFun T (x : Y)) ⁻¹' S = ((Subtype.val : A → Y) ⁻¹' (C ∩ S)) ∪
      ((Subtype.val : A → Y) ⁻¹' ((Subtype.val : P → Y) '' {p : P | (T p : Y) ∈ S})) := by
    ext x
    constructor
    · intro hx
      have hx' : glueFun T (x : Y) ∈ S := hx
      rcases hA x x.2 with h | h
      · rw [glueFun_fix fix h] at hx'
        exact Or.inl ⟨h, hx'⟩
      · rw [glueFun_mem T h] at hx'
        exact Or.inr ⟨⟨x, h⟩, hx', rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨p, hp, hpx⟩)
      · show glueFun T (x : Y) ∈ S
        rw [glueFun_fix fix h1]
        exact h2
      · show glueFun T (x : Y) ∈ S
        have hp' : (T p : Y) ∈ S := hp
        rw [← hpx, glueFun_mem T p.2]
        exact hp'
  rw [e]
  exact ((hC.inter hS).preimage continuous_subtype_val).union
    ((hP.isClosedEmbedding_subtypeVal.isClosedMap _
      (hS.preimage (continuous_subtype_val.comp cT))).preimage continuous_subtype_val)

theorem glueFun_inv (T : P ≃ₜ Q) (fix : ∀ p : P, (p : Y) ∈ C → (T p : Y) = p)
    (fix' : ∀ q : Q, (q : Y) ∈ C → (T.symm q : Y) = q) {x : Y} (hx : x ∈ C ∨ x ∈ P) :
    glueFun (⇑T.symm) (glueFun (⇑T) x) = x := by
  rcases hx with h | h
  · rw [glueFun_fix fix h, glueFun_fix fix' h]
  · rw [glueFun_mem (⇑T) h, glueFun_mem (⇑T.symm) (T ⟨x, h⟩).2]
    have e : T.symm (T ⟨x, h⟩) = ⟨x, h⟩ := T.symm_apply_apply _
    exact congrArg Subtype.val e

/-- A homeomorphism of closed sets `P` and `Q` that is the identity on `C` extends by the identity of `C`. -/
theorem exists_homeo_glue (hC : IsClosed C) (hP : IsClosed P) (hQ : IsClosed Q)
    (hA : ∀ x, x ∈ A ↔ x ∈ C ∨ x ∈ P) (hB : ∀ x, x ∈ B ↔ x ∈ C ∨ x ∈ Q) (T : P ≃ₜ Q)
    (fix : ∀ p : P, (p : Y) ∈ C → (T p : Y) = p) (fix' : ∀ q : Q, (q : Y) ∈ C → (T.symm q : Y) = q) :
    ∃ ψ : A ≃ₜ B, (∀ x : A, (x : Y) ∈ C → (ψ x : Y) = x) ∧
      ∀ (x : A) (hx : (x : Y) ∈ P), (ψ x : Y) = T ⟨x, hx⟩ := by
  have mem : ∀ x : A, glueFun (⇑T) (x : Y) ∈ B := fun x => by
    rcases (hA x).1 x.2 with h | h
    · rw [glueFun_fix fix h]
      exact (hB _).2 (Or.inl h)
    · rw [glueFun_mem (⇑T) h]
      exact (hB _).2 (Or.inr (T ⟨x, h⟩).2)
  have mem' : ∀ y : B, glueFun (⇑T.symm) (y : Y) ∈ A := fun y => by
    rcases (hB y).1 y.2 with h | h
    · rw [glueFun_fix fix' h]
      exact (hA _).2 (Or.inl h)
    · rw [glueFun_mem (⇑T.symm) h]
      exact (hA _).2 (Or.inr (T.symm ⟨y, h⟩).2)
  refine ⟨
    { toFun := fun x => ⟨glueFun (⇑T) (x : Y), mem x⟩
      invFun := fun y => ⟨glueFun (⇑T.symm) (y : Y), mem' y⟩
      left_inv := fun x => Subtype.ext (glueFun_inv T fix fix' ((hA x).1 x.2))
      right_inv := fun y => Subtype.ext (glueFun_inv T.symm fix' fix ((hB y).1 y.2))
      continuous_toFun := (continuous_glueFun T.continuous hC hP (fun x hx => (hA x).1 hx) fix).subtype_mk _
      continuous_invFun :=
        (continuous_glueFun (⇑T.symm).continuous hC hQ (fun y hy => (hB y).1 hy) fix').subtype_mk _ },
    fun x hx => glueFun_fix fix hx, fun x hx => glueFun_mem (⇑T) hx⟩

end Glue

/-! ### The boundaries of `φ1` and `φ2` -/

section Core

variable {a a' u v : ℝ}

theorem zero_core1 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a)
    (h : min (min a (max a' u)) (max a' v) = 0) : min a (max a' u) = 0 ∨ (0 ≤ u ∧ v = 0) := by
  have k1 : 0 ≤ min a (max a' u) := h.symm.le.trans (min_le_left _ _)
  rcases k1.eq_or_lt with k | k
  · exact Or.inl k.symm
  · have k2 : max a' v = 0 := by
      rcases min_choice (min a (max a' u)) (max a' v) with e | e
      · exact absurd (e.symm.trans h) k.ne'
      · exact e.symm.trans h
    have k3 : a' ≤ 0 := (le_max_left _ _).trans k2.le
    have k4 : v ≤ 0 := (le_max_right _ _).trans k2.le
    have k5 : 0 < u := by
      rcases lt_max_iff.1 (lt_min_iff.1 k).2 with q | q
      · exact absurd q (not_lt.2 k3)
      · exact q
    have k6 := (hL k5.le k4).1
    rcases le_max_iff.1 k2.symm.le with q | q
    · exact absurd k6 (not_lt.2 q)
    · exact Or.inr ⟨k5.le, le_antisymm k4 q⟩

theorem zero_core2 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a) (h1 : 0 ≤ u) (h2 : v = 0) :
    min (min a (max a' u)) (max a' v) = 0 := by
  obtain ⟨k1, k2⟩ := hL h1 h2.le
  rw [h2, max_eq_right k1.le]
  exact min_eq_right (le_min k2.le (h1.trans (le_max_right _ _)))

theorem zero_core3 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a) (h : min a (max a' u) = 0) :
    min (min a (max a' u)) (max a' v) = 0 ∨ (u = 0 ∧ v ≤ 0) := by
  rw [h]
  rcases lt_or_ge 0 v with q | q
  · exact Or.inl (min_eq_left (q.le.trans (le_max_right _ _)))
  · have k := h.symm.le.trans (min_le_right _ _)
    rcases lt_trichotomy u 0 with p | p | p
    · rcases le_max_iff.1 k with k1 | k1
      · exact Or.inl (min_eq_left (k1.trans (le_max_left _ _)))
      · exact absurd p (not_lt.2 k1)
    · exact Or.inr ⟨p, q⟩
    · have k1 : 0 < min a (max a' u) := lt_min (hL p.le q).2 (p.trans_le (le_max_right _ _))
      exact absurd h k1.ne'

theorem zero_core4 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a) (h1 : u = 0) (h2 : v ≤ 0) :
    min a (max a' u) = 0 := by
  obtain ⟨k1, k2⟩ := hL h1.symm.le h2
  rw [h1, max_eq_right k1.le]
  exact min_eq_right k2.le

theorem zero_core5 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a) (h : min a (max a' u) = 0) (h1 : 0 ≤ u)
    (h2 : v ≤ 0) : u = 0 := by
  rcases h1.eq_or_lt with p | p
  · exact p.symm
  · have k1 : 0 < min a (max a' u) := lt_min (hL h1 h2).2 (p.trans_le (le_max_right _ _))
    exact absurd h k1.ne'

theorem zero_core6 (hL : 0 ≤ u → v ≤ 0 → a' < 0 ∧ 0 < a) (h : min (min a (max a' u)) (max a' v) = 0)
    (h1 : 0 ≤ u) (h2 : v ≤ 0) : v = 0 := by
  rcases le_max_iff.1 (h.symm.le.trans (min_le_right _ _)) with p | p
  · exact absurd (hL h1 h2).1 (not_lt.2 p)
  · exact le_antisymm h2 p

end Core

variable {Y : Type*} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {κ Λ δ ε : ℝ} {φ φ' : Y → ℝ}

/-- THE MIDDLE STEP. The map `T` is a homeomorphism from the face `{h2 = 0}` of the lens to the face `{h1 = 0}`. -/
theorem isGood_middle (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (ε0 : 0 ≤ ε)
    {h1 h2 φ1 φ2 : Y → ℝ} (cont1 : Continuous h1) (cont2 : Continuous h2) (e1 : φ1 = cut φ' φ h1)
    (e2 : φ2 = cut φ' φ1 h2) (b1 : IsBody o R c κ Λ φ1) (b2 : IsBody o R c κ Λ φ2)
    (hL : ∀ x, 0 ≤ h1 x → h2 x ≤ 0 → φ' x < 0 ∧ 0 < φ x)
    (T : {x | 0 ≤ h1 x ∧ h2 x = 0} ≃ₜ {x | h1 x = 0 ∧ h2 x ≤ 0})
    (fix : ∀ p : {x | 0 ≤ h1 x ∧ h2 x = 0}, h1 (p : Y) = 0 → (T p : Y) = p)
    (fix' : ∀ q : {x | h1 x = 0 ∧ h2 x ≤ 0}, h2 (q : Y) = 0 → (T.symm q : Y) = q)
    (err : ∀ (p : {x | 0 ≤ h1 x ∧ h2 x = 0}) (s : ℝ), IsHit o c φ1 (p : Y) s →
      dist (T p : Y) (c s (p : Y)) ≤ δ * s + ε) : IsGood o c δ ε φ2 φ1 := by
  have f1 : ∀ x, φ1 x = min (φ x) (max (φ' x) (h1 x)) := fun x => by
    rw [e1]
    rfl
  have f2 : ∀ x, φ2 x = min (min (φ x) (max (φ' x) (h1 x))) (max (φ' x) (h2 x)) := fun x => by
    rw [← f1 x, e2]
    rfl
  have hC : IsClosed {x | φ1 x = 0 ∧ φ2 x = 0} :=
    (isClosed_eq b1.continuous continuous_const).inter (isClosed_eq b2.continuous continuous_const)
  have hP : IsClosed {x | 0 ≤ h1 x ∧ h2 x = 0} :=
    (isClosed_le continuous_const cont1).inter (isClosed_eq cont2 continuous_const)
  have hQ : IsClosed {x | h1 x = 0 ∧ h2 x ≤ 0} :=
    (isClosed_eq cont1 continuous_const).inter (isClosed_le cont2 continuous_const)
  have hA : ∀ x, x ∈ Zeros φ2 ↔
      x ∈ {x | φ1 x = 0 ∧ φ2 x = 0} ∨ x ∈ {x | 0 ≤ h1 x ∧ h2 x = 0} := fun x => by
    constructor
    · intro k
      have k' : φ2 x = 0 := k
      have k2 := k'
      rw [f2] at k2
      rcases zero_core1 (hL x) k2 with q | q
      · exact Or.inl ⟨(f1 x).trans q, k'⟩
      · exact Or.inr q
    · rintro (⟨-, q⟩ | ⟨q1, q2⟩)
      · exact q
      · exact (f2 x).trans (zero_core2 (hL x) q1 q2)
  have hB : ∀ x, x ∈ Zeros φ1 ↔
      x ∈ {x | φ1 x = 0 ∧ φ2 x = 0} ∨ x ∈ {x | h1 x = 0 ∧ h2 x ≤ 0} := fun x => by
    constructor
    · intro k
      have k' : φ1 x = 0 := k
      have k2 := k'
      rw [f1] at k2
      rcases zero_core3 (hL x) k2 with q | q
      · exact Or.inl ⟨k', (f2 x).trans q⟩
      · exact Or.inr q
    · rintro (⟨q, -⟩ | ⟨q1, q2⟩)
      · exact q
      · exact (f1 x).trans (zero_core4 (hL x) q1 q2)
  obtain ⟨ψ, k1, k2⟩ := exists_homeo_glue hC hP hQ hA hB T
    (fun p hp => fix p (zero_core5 (hL p) ((f1 p).symm.trans hp.1) p.2.1 p.2.2.le))
    (fun q hq => fix' q (zero_core6 (hL q) ((f2 q).symm.trans hq.2) q.2.1.symm.le q.2.2))
  refine ⟨ψ, fun x s hs => ?_⟩
  rcases (hA x).1 x.2 with q | q
  · have q1 : φ1 (x : Y) = 0 := q.1
    have hx := b1.inside x q1.le
    have hit : IsHit o c φ1 (x : Y) 0 := ⟨le_rfl, dist_nonneg, by rw [h.zero hx]; exact q1⟩
    rw [k1 x q, b1.hit_unique h κ0 Λ0 hx hs hit, h.zero hx, dist_self, mul_zero, zero_add]
    exact ε0
  · rw [k2 x q]
    exact err ⟨x, q⟩ s hs

/-- THE MIDDLE STEP, if the lens is not between the boundaries of `φ'` and `φ`. The map `T` is a homeomorphism of
the parts of the two boundaries that are in the lens. -/
theorem isGood_of_lens (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (ε0 : 0 ≤ ε) {h1 h2 φ1 φ2 : Y → ℝ}
    (cont1 : Continuous h1) (cont2 : Continuous h2) (e1 : φ1 = cut φ' φ h1) (e2 : φ2 = cut φ' φ1 h2)
    (b1 : IsBody o R c κ Λ φ1) (b2 : IsBody o R c κ Λ φ2)
    (T : {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ2 x = 0} ≃ₜ {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ1 x = 0})
    (fix : ∀ p : {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ2 x = 0}, φ1 (p : Y) = 0 → (T p : Y) = p)
    (fix' : ∀ q : {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ1 x = 0}, φ2 (q : Y) = 0 → (T.symm q : Y) = q)
    (err : ∀ (p : {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ2 x = 0}) (s : ℝ), IsHit o c φ1 (p : Y) s →
      dist (T p : Y) (c s (p : Y)) ≤ δ * s + ε) : IsGood o c δ ε φ2 φ1 := by
  have f1 : ∀ x, φ1 x = min (φ x) (max (φ' x) (h1 x)) := fun x => by
    rw [e1]
    rfl
  have f2 : ∀ x, φ2 x = min (φ1 x) (max (φ' x) (h2 x)) := fun x => by
    rw [e2]
    rfl
  have z1 : IsClosed {x | φ1 x = 0} := isClosed_eq b1.continuous continuous_const
  have z2 : IsClosed {x | φ2 x = 0} := isClosed_eq b2.continuous continuous_const
  have hL : IsClosed {x | 0 ≤ h1 x ∧ h2 x ≤ 0} :=
    (isClosed_le continuous_const cont1).inter (isClosed_le cont2 continuous_const)
  have hC : IsClosed {x | φ1 x = 0 ∧ φ2 x = 0} := z1.inter z2
  have hP : IsClosed {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ2 x = 0} := hL.inter z2
  have hQ : IsClosed {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ1 x = 0} := hL.inter z1
  have g1 : ∀ x, φ2 x = 0 → φ1 x = 0 ∨ (0 ≤ h1 x ∧ h2 x ≤ 0) := fun x k => by
    have k' := k
    rw [f2] at k'
    have k1 : 0 ≤ φ1 x := k'.symm.le.trans (min_le_left _ _)
    rcases k1.eq_or_lt with q | q
    · exact Or.inl q.symm
    · have k2 : max (φ' x) (h2 x) = 0 := by
        rcases min_choice (φ1 x) (max (φ' x) (h2 x)) with e | e
        · exact absurd (e.symm.trans k') q.ne'
        · exact e.symm.trans k'
      have k3 : φ' x ≤ 0 := (le_max_left _ _).trans k2.le
      rw [f1] at q
      rcases lt_max_iff.1 (lt_min_iff.1 q).2 with r | r
      · exact absurd r (not_lt.2 k3)
      · exact Or.inr ⟨r.le, (le_max_right _ _).trans k2.le⟩
  have g2 : ∀ x, φ1 x = 0 → φ2 x = 0 ∨ (0 ≤ h1 x ∧ h2 x ≤ 0) := fun x k => by
    have back : 0 ≤ max (φ' x) (h2 x) → φ2 x = 0 := fun q => by
      rw [f2, k]
      exact min_eq_left q
    rcases le_total (h2 x) 0 with q | q
    · have k' := k
      rw [f1] at k'
      rcases le_max_iff.1 (k'.symm.le.trans (min_le_right _ _)) with r | r
      · exact Or.inl (back (r.trans (le_max_left _ _)))
      · exact Or.inr ⟨r, q⟩
    · exact Or.inl (back (q.trans (le_max_right _ _)))
  have hA : ∀ x, x ∈ Zeros φ2 ↔
      x ∈ {x | φ1 x = 0 ∧ φ2 x = 0} ∨ x ∈ {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ2 x = 0} := fun x => by
    constructor
    · intro k
      have k' : φ2 x = 0 := k
      exact (g1 x k').elim (fun q => Or.inl ⟨q, k'⟩) fun q => Or.inr ⟨q, k'⟩
    · rintro (⟨-, q⟩ | ⟨-, q⟩)
      · exact q
      · exact q
  have hB : ∀ x, x ∈ Zeros φ1 ↔
      x ∈ {x | φ1 x = 0 ∧ φ2 x = 0} ∨ x ∈ {x | (0 ≤ h1 x ∧ h2 x ≤ 0) ∧ φ1 x = 0} := fun x => by
    constructor
    · intro k
      have k' : φ1 x = 0 := k
      exact (g2 x k').elim (fun q => Or.inl ⟨k', q⟩) fun q => Or.inr ⟨q, k'⟩
    · rintro (⟨q, -⟩ | ⟨-, q⟩)
      · exact q
      · exact q
  obtain ⟨ψ, k1, k2⟩ := exists_homeo_glue hC hP hQ hA hB T (fun p hp => fix p hp.1) (fun q hq => fix' q hq.2)
  refine ⟨ψ, fun x s hs => ?_⟩
  rcases (hA x).1 x.2 with q | q
  · have q1 : φ1 (x : Y) = 0 := q.1
    have hx := b1.inside x q1.le
    have hit : IsHit o c φ1 (x : Y) 0 := ⟨le_rfl, dist_nonneg, by rw [h.zero hx]; exact q1⟩
    rw [k1 x q, b1.hit_unique h κ0 Λ0 hx hs hit, h.zero hx, dist_self, mul_zero, zero_add]
    exact ε0
  · rw [k2 x q]
    exact err ⟨x, q⟩ s hs

/-- If the map of the faces moves all points by at most `μ`, then the error is at most `(1 + Λ / κ) μ`. -/
theorem IsBody.dist_hit_le (h : IsRadial o R c) (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) {x y : Y}
    (hx : dist x o ≤ R) (hy : φ y = 0) {s : ℝ} (hs : IsHit o c φ x s) :
    dist y (c s x) ≤ (1 + Λ / κ) * dist x y := by
  have hy' := b.inside y hy.le
  have hit : IsHit o c φ y 0 := ⟨le_rfl, dist_nonneg, by rw [h.zero hy']; exact hy⟩
  have k := (b.hit_close h κ0 Λ0 hx hy' hs hit).1
  rwa [h.zero hy', dist_comm (c s x) y] at k

end SmoothCAT

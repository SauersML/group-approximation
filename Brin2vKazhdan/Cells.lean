/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Cells.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Exchange
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Acting inside the cells of a grid

`cellwise M N φ` acts on the cell `(p, q)` with `|p| = M`, `|q| = N` as `φ p q` acts on the whole square:
`(p u, q v) ↦ (p u', q v')` when `φ p q` sends `(u, v)` to `(u', v')`.  It is a homomorphism in `φ`.

`inside p q` is the action inside the single rectangle `(p, q)`: a copy of `2V` in itself.

* `inside_injective`, `inside_append`, `inside_exch`;
* `conj_inside`: conjugation by an element which moves `(p, q)` to `(a, b)` by prefix replacement;
* `inside_commute`: actions inside disjoint rectangles commute;
* `exists_inside_of_supportedIn`: every element supported in a rectangle is an action inside it.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

noncomputable section

/-! ### Different actions in all cells of a grid at once -/

/-- Act in the cell `(p, q)` of the `M`,`N` grid as `φ p q`. -/
def cellFun (M N : ℕ) (φ : List Bool → List Bool → brinTwoV) (x : Square) : Square :=
  (prepend (firstWord M x.1)
      ((φ (firstWord M x.1) (firstWord N x.2)).1 (dropN M x.1, dropN N x.2)).1,
    prepend (firstWord N x.2)
      ((φ (firstWord M x.1) (firstWord N x.2)).1 (dropN M x.1, dropN N x.2)).2)

theorem cellFun_prepend {M N : ℕ} (φ : List Bool → List Bool → brinTwoV) {p q : List Bool}
    (hp : p.length = M) (hq : q.length = N) (u v : Tape) :
    cellFun M N φ (prepend p u, prepend q v) =
      (prepend p ((φ p q).1 (u, v)).1, prepend q ((φ p q).1 (u, v)).2) := by
  simp only [cellFun, firstWord_prepend hp, firstWord_prepend hq, dropN_prepend_of_length hp,
    dropN_prepend_of_length hq]

theorem cellFun_cellFun (M N : ℕ) (φ ψ : List Bool → List Bool → brinTwoV) (x : Square) :
    cellFun M N φ (cellFun M N ψ x) = cellFun M N (φ * ψ) x := by
  obtain ⟨p, q, u, v, hp, hq, rfl⟩ := exists_split M N x
  rw [cellFun_prepend ψ hp hq, cellFun_prepend φ hp hq, cellFun_prepend (φ * ψ) hp hq]
  rfl

theorem cellFun_one (M N : ℕ) (x : Square) :
    cellFun M N (1 : List Bool → List Bool → brinTwoV) x = x := by
  obtain ⟨p, q, u, v, hp, hq, rfl⟩ := exists_split M N x
  rw [cellFun_prepend _ hp hq]
  rfl

/-- `cellFun` as a permutation of the square. -/
def cellPerm (M N : ℕ) (φ : List Bool → List Bool → brinTwoV) : Equiv.Perm Square where
  toFun := cellFun M N φ
  invFun := cellFun M N φ⁻¹
  left_inv x := by rw [cellFun_cellFun, inv_mul_cancel, cellFun_one]
  right_inv x := by rw [cellFun_cellFun, mul_inv_cancel, cellFun_one]

theorem cellPerm_mem (M N : ℕ) (φ : List Bool → List Bool → brinTwoV) :
    cellPerm M N φ ∈ brinTwoV := by
  refine mem_brinTwoV_of_local fun x ↦ ?_
  obtain ⟨p, q, u, v, hp, hq, rfl⟩ := exists_split M N x
  obtain ⟨p', q', a, b, _, _, _, _, hx, hm⟩ := exists_mapsRect (φ p q).2 (u, v) 0
  obtain ⟨u', v', huv⟩ := mem_rect_iff.1 hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
  refine ⟨p ++ p', q ++ q', p ++ a, q ++ b, ?_, fun s t ↦ ?_⟩
  · rw [← prepend_append, ← prepend_append]
    exact prepend_mem_rect _ _ _ _
  · rw [prepend_append, prepend_append, prepend_append, prepend_append]
    refine (cellFun_prepend φ hp hq _ _).trans ?_
    rw [hm s t]

/-- **Acting in all cells at once.**  The element which acts in the cell `(p, q)` of the `M`,`N` grid as
`φ p q` acts on the square, as a homomorphism in the family `φ`. -/
def cellwise (M N : ℕ) : (List Bool → List Bool → brinTwoV) →* brinTwoV where
  toFun φ := ⟨cellPerm M N φ, cellPerm_mem M N φ⟩
  map_one' := Subtype.ext (Equiv.ext fun x ↦ cellFun_one M N x)
  map_mul' φ ψ := Subtype.ext (Equiv.ext fun x ↦ (cellFun_cellFun M N φ ψ x).symm)

theorem cellwise_apply {M N : ℕ} (φ : List Bool → List Bool → brinTwoV) {p q : List Bool}
    (hp : p.length = M) (hq : q.length = N) (u v : Tape) :
    (cellwise M N φ).1 (prepend p u, prepend q v) =
      (prepend p ((φ p q).1 (u, v)).1, prepend q ((φ p q).1 (u, v)).2) :=
  cellFun_prepend φ hp hq u v

theorem mul_apply (f g : brinTwoV) (x : Square) : (f * g).1 x = f.1 (g.1 x) := rfl

theorem cellwise_pow_apply {M N : ℕ} (φ : List Bool → List Bool → brinTwoV) (k : ℕ)
    {p q : List Bool} (hp : p.length = M) (hq : q.length = N) (u v : Tape) :
    (cellwise M N φ ^ k).1 (prepend p u, prepend q v) =
      (prepend p ((φ p q ^ k).1 (u, v)).1, prepend q ((φ p q ^ k).1 (u, v)).2) := by
  rw [← map_pow, cellwise_apply _ hp hq, Pi.pow_apply, Pi.pow_apply]

/-! ### Acting inside one rectangle -/

/-- **Acting inside a rectangle**: `(p u, q v) ↦ (p u', q v')` when `g` sends `(u, v)` to `(u', v')`, and
every point outside `rect p q` is fixed. -/
def inside (p q : List Bool) : brinTwoV →* brinTwoV where
  toFun g := cellwise p.length q.length fun p' q' ↦ if p' = p ∧ q' = q then g else 1
  map_one' := by
    have h : (fun p' q' : List Bool ↦ if p' = p ∧ q' = q then (1 : brinTwoV) else 1) = 1 := by
      funext p' q'
      exact ite_self _
    rw [h, map_one]
  map_mul' g h := by
    rw [← map_mul]
    congr 1
    funext p' q'
    show (if p' = p ∧ q' = q then g * h else 1) =
      (if p' = p ∧ q' = q then g else 1) * (if p' = p ∧ q' = q then h else 1)
    split_ifs
    · rfl
    · rw [mul_one]

theorem inside_apply (p q : List Bool) (g : brinTwoV) (u v : Tape) :
    (inside p q g).1 (prepend p u, prepend q v) =
      (prepend p (g.1 (u, v)).1, prepend q (g.1 (u, v)).2) := by
  have h := cellwise_apply (fun p' q' ↦ if p' = p ∧ q' = q then g else 1) (p := p) (q := q)
    rfl rfl u v
  simp only [and_self, ite_true] at h
  exact h

theorem inside_of_not {p q : List Bool} {x : Square} (hx : x ∉ rect p q) (g : brinTwoV) :
    (inside p q g).1 x = x := by
  obtain ⟨p', q', u, v, hp, hq, rfl⟩ := exists_split p.length q.length x
  have hne : ¬ (p' = p ∧ q' = q) := by
    rintro ⟨rfl, rfl⟩
    exact hx (prepend_mem_rect _ _ u v)
  have h := cellwise_apply (fun p' q' ↦ if p' = p ∧ q' = q then g else 1) hp hq u v
  simp only [ite_eq_right hne] at h
  exact h

theorem supportedIn_inside (p q : List Bool) (g : brinTwoV) :
    SupportedIn (inside p q g).1 (rect p q) :=
  fun _ hx ↦ inside_of_not hx g

/-- An element of `2V` which acts inside `rect p q` as `g` and fixes all other points is `inside p q g`. -/
theorem eq_inside {p q : List Bool} {f g : brinTwoV}
    (h1 : ∀ u v, f.1 (prepend p u, prepend q v) =
      (prepend p (g.1 (u, v)).1, prepend q (g.1 (u, v)).2))
    (h2 : SupportedIn f.1 (rect p q)) : f = inside p q g := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hx : x ∈ rect p q
  · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hx
    rw [h1, inside_apply]
  · rw [h2 x hx, inside_of_not hx]

theorem inside_injective (p q : List Bool) : Function.Injective (inside p q) := by
  intro g h hgh
  refine twoV_ext fun u v ↦ ?_
  have h1 := inside_apply p q g u v
  rw [hgh, inside_apply] at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact (Prod.ext (prepend_injective p h2) (prepend_injective q h3)).symm

theorem ReplacesPrefixes.inside {g : brinTwoV} {c d c' d' : List Bool} (h : ReplacesPrefixes g.1 c d c' d')
    (p q : List Bool) : ReplacesPrefixes (inside p q g).1 (p ++ c) (q ++ d) (p ++ c') (q ++ d') := by
  intro u v
  rw [prepend_append, prepend_append, prepend_append, prepend_append, inside_apply, h u v]

theorem inside_nil (g : brinTwoV) : inside [] [] g = g :=
  (eq_inside (fun u v ↦ by simp only [prepend_nil]) fun x hx ↦ (hx (mem_rect_nil x)).elim).symm

/-- Acting inside a rectangle of a rectangle. -/
theorem inside_append (p q p' q' : List Bool) (g : brinTwoV) :
    inside (p ++ p') (q ++ q') g = inside p q (inside p' q' g) := by
  refine (eq_inside (fun u v ↦ ?_) fun x hx ↦ ?_).symm
  · rw [prepend_append, prepend_append, inside_apply, inside_apply, ← prepend_append,
      ← prepend_append]
  · by_cases h1 : x ∈ rect p q
    · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 h1
      have h2 : ((u, v) : Square) ∉ rect p' q' := by
        intro h3
        obtain ⟨u', v', huv⟩ := mem_rect_iff.1 h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
        rw [← prepend_append, ← prepend_append] at hx
        exact hx (prepend_mem_rect _ _ _ _)
      rw [inside_apply, inside_of_not h2]
    · exact inside_of_not h1 _

/-- Conjugating an action inside a rectangle by a prefix replacement moves it to the image rectangle. -/
theorem conj_inside {f : brinTwoV} {p q a b : List Bool} (hf : ReplacesPrefixes f.1 p q a b)
    (g : brinTwoV) : f * inside p q g * f⁻¹ = inside a b g := by
  refine eq_inside (fun u v ↦ ?_) ?_
  · show f.1 ((inside p q g).1 (f.1⁻¹ (prepend a u, prepend b v))) = _
    rw [hf.inv u v, inside_apply]
    exact hf _ _
  · have h := (supportedIn_inside p q g).conj f.1
    rw [hf.image_rect] at h
    exact h

/-- Actions inside disjoint rectangles commute. -/
theorem inside_commute {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b))
    (g g' : brinTwoV) : Commute (inside p q g) (inside a b g') :=
  Subtype.ext ((supportedIn_inside p q g).commute (supportedIn_inside a b g') h)

/-- An action inside a rectangle is unchanged by conjugation with an element supported off it. -/
theorem commute_inside_of_supportedIn {f : brinTwoV} {U : Set Square} {p q : List Bool}
    (hf : SupportedIn f.1 U) (h : Disjoint U (rect p q)) (g : brinTwoV) :
    Commute f (inside p q g) :=
  Subtype.ext (hf.commute (supportedIn_inside p q g) h)

/-- Every element of `2V` supported in a rectangle is an action inside it. -/
theorem exists_inside_of_supportedIn {f : brinTwoV} {p q : List Bool}
    (hf : SupportedIn f.1 (rect p q)) : ∃ g : brinTwoV, inside p q g = f := by
  -- remove the two prefixes
  let strip : Equiv.Perm Square → Square → Square := fun k x ↦
    (dropN p.length (k (prepend p x.1, prepend q x.2)).1,
      dropN q.length (k (prepend p x.1, prepend q x.2)).2)
  have hstrip : ∀ k : Equiv.Perm Square, SupportedIn k (rect p q) → ∀ x : Square,
      k (prepend p x.1, prepend q x.2) = (prepend p (strip k x).1, prepend q (strip k x).2) := by
    intro k hk x
    obtain ⟨u, v, huv⟩ := mem_rect_iff.1 (hk.apply_mem (prepend_mem_rect p q x.1 x.2))
    simp only [strip, huv, dropN_prepend]
  have hcancel : ∀ k l : Equiv.Perm Square, SupportedIn k (rect p q) → SupportedIn l (rect p q) →
      (∀ y, k (l y) = y) → ∀ x, strip k (strip l x) = x := by
    intro k l hk hl hkl x
    have h1 := hstrip k hk (strip l x)
    rw [← hstrip l hl x, hkl] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact (Prod.ext (prepend_injective p h2) (prepend_injective q h3)).symm
  let g : Equiv.Perm Square :=
    { toFun := strip f.1
      invFun := strip f.1⁻¹
      left_inv := hcancel f.1⁻¹ f.1 hf.inv hf fun y ↦ f.1.symm_apply_apply y
      right_inv := hcancel f.1 f.1⁻¹ hf hf.inv fun y ↦ f.1.apply_symm_apply y }
  have hg : g ∈ brinTwoV := by
    refine mem_brinTwoV_of_local fun x ↦ ?_
    obtain ⟨P, Q, A, B, hP, hQ, hA, hB, hx, hm⟩ :=
      exists_mapsRect f.2 (prepend p x.1, prepend q x.2) (p.length + q.length)
    have hx0 := prepend_mem_rect p q x.1 x.2
    obtain ⟨⟨P', rfl⟩, ⟨Q', rfl⟩⟩ := prefix_of_mem_rect hx0 hx (by omega) (by omega)
    obtain ⟨⟨A', rfl⟩, ⟨B', rfl⟩⟩ := prefix_of_mem_rect (hf.apply_mem hx0) (hm.apply_mem hx)
      (by omega) (by omega)
    refine ⟨P', Q', A', B', ?_, fun u v ↦ ?_⟩
    · obtain ⟨u, v, huv⟩ := mem_rect_iff.1 hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj huv
      rw [prepend_append] at h1 h2
      exact mem_rect_iff.2 ⟨u, v, Prod.ext (prepend_injective p h1) (prepend_injective q h2)⟩
    · have h1 := hm u v
      rw [prepend_append, prepend_append, prepend_append, prepend_append] at h1
      show strip f.1 (prepend P' u, prepend Q' v) = _
      simp only [strip, h1, dropN_prepend]
  exact ⟨⟨g, hg⟩, (eq_inside (fun u v ↦ hstrip f.1 hf (u, v)) hf).symm⟩

/-- The elements supported in a rectangle are exactly the actions inside it. -/
theorem mem_range_inside {f : brinTwoV} {p q : List Bool} :
    f ∈ (inside p q).range ↔ SupportedIn f.1 (rect p q) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact supportedIn_inside p q g
  · exact exists_inside_of_supportedIn

/-- An exchange inside a rectangle. -/
theorem inside_exch (p q a b c d : List Bool) :
    inside p q (exch a b c d) = exch (p ++ a) (q ++ b) (p ++ c) (q ++ d) := by
  have hiff : Disjoint (rect (p ++ a) (q ++ b)) (rect (p ++ c) (q ++ d)) ↔
      Disjoint (rect a b) (rect c d) := by
    simp only [disjoint_rect_iff, List.prefix_append_right_inj]
  by_cases h : Disjoint (rect a b) (rect c d)
  · refine eq_exch (hiff.2 h) ((exch_left h).inside p q) ((exch_right h).inside p q) fun x h1 h2 ↦ ?_
    by_cases hx : x ∈ rect p q
    · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hx
      have h3 : ∀ s t : List Bool, ((u, v) : Square) ∈ rect s t →
          ((prepend p u, prepend q v) : Square) ∈ rect (p ++ s) (q ++ t) := by
        intro s t hst
        obtain ⟨u', v', huv⟩ := mem_rect_iff.1 hst
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
        rw [← prepend_append, ← prepend_append]
        exact prepend_mem_rect _ _ _ _
      rw [inside_apply, exch_of_not (fun h4 ↦ h1 (h3 _ _ h4)) fun h4 ↦ h2 (h3 _ _ h4)]
    · exact inside_of_not hx _
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h (hiff.1 h'), map_one]

end

end Brin2vKazhdan

import Mathlib

/-!
# Finite pointed sets, the simplicial circle, and multi-indices

The index category `Γ × Δⁿ` for symmetric monoidal (∞,n)-categories, with the simplicial circle
`Δᵒᵖ ⥤ Γ` along which a tensor product is viewed as composition in a category with one object.
-/

set_option autoImplicit false

open CategoryTheory Simplicial Opposite

namespace GroupApproximation.Cobordism

/-! ## Finite pointed sets -/

/-- Finite pointed sets. The object `⟨m⟩` stands for `{*, 0, …, m - 1}` with base point `*`. -/
structure FinPt where
  /-- the number of points different from the base point -/
  card : ℕ

/-- A pointed map `⟨a⟩ → ⟨b⟩` is a partial map: `none` is the base point. -/
instance : Category.{0} FinPt where
  Hom a b := Fin a.card → Option (Fin b.card)
  id _ := some
  comp f g := fun i => (f i).bind g
  id_comp _ := rfl
  comp_id f := by
    funext i
    change (f i).bind some = f i
    rcases f i with _ | j <;> rfl
  assoc f g h := by
    funext i
    change ((f i).bind g).bind h = (f i).bind fun j => (g j).bind h
    rcases f i with _ | j <;> rfl

/-- The pointed map `⟨m⟩ → ⟨1⟩` that keeps the point `i` and sends all others to the base point. -/
def FinPt.proj {m : ℕ} (i : Fin m) : (⟨m⟩ : FinPt) ⟶ ⟨1⟩ :=
  fun j => if j = i then some (0 : Fin 1) else none

/-! ## The simplicial circle

`circle : Δᵒᵖ ⥤ FinPt` sends `[a]` to `⟨a⟩`; the point `j` of `⟨a⟩` is the edge from the vertex `j` to the
vertex `j + 1`. Restricting a `Γ`-object along it forgets that the tensor product is commutative
and views it as composition in a category with one object. -/

/-- The interval `{0, …, a + 1}` with its two end points identified is the pointed set `⟨a⟩`. -/
def inner {a : ℕ} (y : Fin (a + 2)) : Option (Fin a) :=
  if h : y ≠ 0 ∧ y ≠ Fin.last (a + 1) then
    some ⟨y.val - 1, by
      have h0 : 0 < y.val := Fin.pos_iff_ne_zero.2 h.1
      have h1 : y.val < a + 1 := Fin.lt_last_iff_ne_last.2 h.2
      omega⟩
  else none

lemma inner_zero {a : ℕ} : inner (0 : Fin (a + 2)) = none :=
  dif_neg fun h => h.1 rfl

lemma inner_last {a : ℕ} : inner (Fin.last (a + 1)) = none :=
  dif_neg fun h => h.2 rfl

lemma inner_succ {a : ℕ} (j : Fin a) : inner j.succ.castSucc = some j := by
  have h0 : j.succ.castSucc ≠ 0 := fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero j.val)
  have h : j.succ.castSucc ≠ 0 ∧ j.succ.castSucc ≠ Fin.last (a + 1) :=
    ⟨h0, Fin.castSucc_ne_last _⟩
  rw [inner, dif_pos h]
  refine congrArg some (Fin.ext ?_)
  change j.val + 1 - 1 = j.val
  omega

lemma inner_cases {a : ℕ} (y : Fin (a + 2)) :
    y = 0 ∨ y = Fin.last (a + 1) ∨ ∃ j : Fin a, y = j.succ.castSucc := by
  by_cases h0 : y = 0
  · exact Or.inl h0
  by_cases h1 : y = Fin.last (a + 1)
  · exact Or.inr (Or.inl h1)
  have h0' : 0 < y.val := Fin.pos_iff_ne_zero.2 h0
  have h1' : y.val < a + 1 := Fin.lt_last_iff_ne_last.2 h1
  refine Or.inr (Or.inr ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩)
  change y.val = y.val - 1 + 1
  omega

/-- The effect of a monotone map `[b] → [a]` on edges: the edge `j` of `[a]` goes to the edge of `[b]`
whose image contains it, and to the base point if there is none. -/
def cutMap {a b : ℕ} (g : Fin (b + 1) →o Fin (a + 1)) (j : Fin a) : Option (Fin b) :=
  inner (SimplexCategory.II.map' g j.succ.castSucc)

lemma inner_bind {a b : ℕ} (g : Fin (b + 1) →o Fin (a + 1)) (y : Fin (a + 2)) :
    (inner y).bind (cutMap g) = inner (SimplexCategory.II.map' g y) := by
  rcases inner_cases y with rfl | rfl | ⟨j, rfl⟩
  · exact (congrArg (fun o => Option.bind o (cutMap g)) inner_zero).trans
      ((congrArg inner (SimplexCategory.II.map'_zero g)).trans inner_zero).symm
  · exact (congrArg (fun o => Option.bind o (cutMap g)) inner_last).trans
      ((congrArg inner (SimplexCategory.II.map'_last g)).trans inner_last).symm
  · exact congrArg (fun o => Option.bind o (cutMap g)) (inner_succ j)

/-- The simplicial circle as a functor to finite pointed sets. -/
def circle : SimplexCategoryᵒᵖ ⥤ FinPt where
  obj a := ⟨a.unop.len⟩
  map g := cutMap g.unop.toOrderHom
  map_id a := by
    funext j
    change inner (SimplexCategory.II.map' OrderHom.id j.succ.castSucc) = some j
    rw [SimplexCategory.II.map'_id, inner_succ]
  map_comp g h := by
    funext j
    change inner (SimplexCategory.II.map' (g.unop.toOrderHom.comp h.unop.toOrderHom) j.succ.castSucc)
      = (inner (SimplexCategory.II.map' g.unop.toOrderHom j.succ.castSucc)).bind
          (cutMap h.unop.toOrderHom)
    rw [inner_bind, SimplexCategory.II.map'_map']

lemma inner_eq_some_iff {a : ℕ} (y : Fin (a + 2)) (i : Fin a) :
    inner y = some i ↔ y = i.succ.castSucc := by
  constructor
  · intro h
    rcases inner_cases y with rfl | rfl | ⟨j, rfl⟩
    · exact absurd (inner_zero.symm.trans h) (Option.some_ne_none i).symm
    · exact absurd (inner_last.symm.trans h) (Option.some_ne_none i).symm
    · rw [Option.some.inj ((inner_succ j).symm.trans h)]
  · rintro rfl
    exact inner_succ i

/-- Check of `circle`: under a monotone map `g : [b] → [a]` the edge `j → j + 1` goes to the edge `i → i + 1`
exactly if `g i ≤ j` and `j + 1 ≤ g (i + 1)`. So the inner face of `[2]` gives the multiplication
`⟨2⟩ → ⟨1⟩`, and the outer faces give the two projections. -/
theorem cutMap_eq_some_iff {a b : ℕ} (g : Fin (b + 1) →o Fin (a + 1)) (j : Fin a) (i : Fin b) :
    cutMap g j = some i ↔ g i.castSucc ≤ j.castSucc ∧ j.succ ≤ g i.succ := by
  rw [cutMap, inner_eq_some_iff, SimplexCategory.II.map'_eq_castSucc_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h : (g i.castSucc).val < j.val + 1 := h2 i.castSucc (Fin.lt_def.2 (Nat.lt_succ_self _))
    exact ⟨Fin.le_def.2 (Nat.lt_succ_iff.1 h), h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun i' hi' => ?_⟩
    have h3 : g i' ≤ g i.castSucc :=
      g.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 hi')))
    exact Fin.lt_def.2 (Nat.lt_succ_of_le ((Fin.le_def.1 h3).trans (Fin.le_def.1 h1)))

/-! ## Multi-indices -/

/-- The index category `Γ × Δⁿ` (opposite): a finite pointed set and `n` simplices. -/
abbrev Idx (n : ℕ) : Type := FinPt × (Fin n → SimplexCategoryᵒᵖ)

/-- The line through `(m, K)` in the direction `i`: only the `i`-th simplex varies. -/
def line {n : ℕ} (m : FinPt) (K : Fin n → SimplexCategoryᵒᵖ) (i : Fin n) :
    SimplexCategoryᵒᵖ ⥤ Idx n :=
  Functor.prod' ((Functor.const _).obj m)
    (Functor.pi' (C := fun _ : Fin n => SimplexCategoryᵒᵖ) fun j =>
      if j = i then 𝟭 _ else (Functor.const _).obj (K j))

end GroupApproximation.Cobordism

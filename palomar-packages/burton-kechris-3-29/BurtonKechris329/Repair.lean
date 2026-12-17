/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Nearest

/-!
# Repairing a graph with the help of a treeing

A forest `T` and an arbitrary graph `K` on the orbits of the same action are given, and a finite set
`V` of words. This file builds a forest `repaired T K V F` that generates the same relation as `T` and
that is as similar to `K` as the behaviour of `K` in finite windows allows.

1. An edge `x → h • x` of `T` is *good* if a path of `K` with a word in `V` leads from `x` to
   `h • x` with the value `h` (`good`). Fix one such word for each good edge (`route`).
2. The good edges generate a relation. The routes give a cocycle on it with values in the free group
   on the labels (`position`). `Nearest.lean` turns it into a forest that generates the same relation
   and contains every edge of `K` whose place is its own label (`kept`).
3. The edges outside `kept` with a label in the finite set `F` are moved away: one end is moved inside
   its component of `kept`, so that the label leaves `F`. This is possible if one of the two
   components has more than `|F|` points (`shiftSource`, `shiftTarget`).
4. The edges of `T` that are not good are added.

`repaired_diff` says where the result differs from `K`, and `kept_of_word` says when an edge of `K` is
kept. No measure is used; `meas_repaired` says that the construction is measurable.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-! ### Good edges and their routes -/

/-- A path of `K` with a word in `V` leads from `x` to `h • x`, with the value `h`. -/
def Reached (K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (h : G) : Prop :=
  ∃ w, w ∈ V ∧ Allowed K w x ∧ wordVal w = h

/-- The edges of `T` whose ends are joined by a short path of `K`. -/
def good (T K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (h : G) : Prop :=
  T x h ∧ Reached K V x h

theorem good_le (T K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (h : G)
    (hg : good T K V x h) : T x h := hg.1

section Route

variable [Countable G]

/-- The first word in `V` that is a path of `K` from `x` to `h • x`. -/
noncomputable def pick (K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (h : G) :
    List (G × Bool) :=
  first fun w => w ∈ V ∧ Allowed K w x ∧ wordVal w = h

/-- The class of `pick K V x h` in the free group. -/
noncomputable def route (K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (h : G) :
    FreeGroup G := FreeGroup.mk (pick K V x h)

theorem pick_spec {K : X → G → Prop} {V : Set (List (G × Bool))} {x : X} {h : G}
    (hr : Reached K V x h) :
    pick K V x h ∈ V ∧ Allowed K (pick K V x h) x ∧ wordVal (pick K V x h) = h :=
  first_spec (q := fun w => w ∈ V ∧ Allowed K w x ∧ wordVal w = h) hr

/-- The cocycle of the routes. -/
noncomputable def position (T K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (g : G) :
    FreeGroup G := coc (good T K V) (route K V) x g

variable {T K : X → G → Prop} {V : Set (List (G × Bool))}

theorem isLift_position (hT : IsForest T) : IsLift (Gen (good T K V)) (position T K V) := by
  have hf : IsForest (good T K V) := hT.mono (good_le T K V)
  have hP := isSubrel_gen (good T K V)
  have hs : IsCocycle (Gen (good T K V)) (position T K V) := isCocycle_coc hf _
  have h1 : IsCocycle (Gen (good T K V)) fun x g => FreeGroup.prod (position T K V x g) := by
    refine ⟨fun {x g h} hx hg => ?_⟩
    rw [hs.mul hx hg, map_mul]
  have h2 : IsCocycle (Gen (good T K V)) fun (_ : X) (g : G) => g := ⟨fun _ _ => rfl⟩
  refine ⟨hP, hs, fun x g hg => (IsCocycle.eq_on_gen hP h1 h2 (fun x g h => ?_) hg).2⟩
  refine ⟨Gen.edge h, ?_⟩
  have h3 : position T K V x g = route K V x g := coc_edge hf _ h
  rw [h3, route, prod_mk_eq]
  exact (pick_spec h.2).2.2

/-! ### Replacing the letters of a word by routes -/

/-- All words that arise from `w` if each letter is replaced by a word in `V` or by the reverse of
such a word. -/
def expand (V : Set (List (G × Bool))) : List (G × Bool) → Set (List (G × Bool))
  | [] => {[]}
  | _ :: w => Set.image2 (fun v v' => v ++ v') (V ∪ FreeGroup.invRev '' V) (expand V w)

omit [Group G] [Countable G] in
theorem finite_expand (hV : V.Finite) (w : List (G × Bool)) : (expand V w).Finite := by
  induction w with
  | nil => exact Set.finite_singleton _
  | cons a w ih => exact (hV.union (hV.image _)).image2 _ ih

theorem exists_expand {w : List (G × Bool)} {x : X} (hw : Allowed (good T K V) w x) :
    ∃ v ∈ expand V w, Allowed K v x ∧ wordVal v = wordVal w ∧
      FreeGroup.mk v = val (route K V) x (FreeGroup.mk w) := by
  induction w with
  | nil => exact ⟨[], rfl, trivial, rfl, (val_one _ _).symm⟩
  | cons a w ih =>
    obtain ⟨hw', ha⟩ := hw
    obtain ⟨v, hv, hv1, hv2, hv3⟩ := ih hw'
    obtain ⟨h, b⟩ := a
    cases b with
    | true =>
      have ha' : good T K V (wordVal w • x) h := ha
      obtain ⟨h1, h2, h3⟩ := pick_spec ha'.2
      refine ⟨pick K V (wordVal w • x) h ++ v,
        Set.mem_image2_of_mem (f := fun v v' => v ++ v') (Or.inl h1) hv, ?_, ?_, ?_⟩
      · rw [allowed_append, hv2]
        exact ⟨hv1, h2⟩
      · rw [wordVal_append, wordVal_cons, hv2, h3]
        rfl
      · rw [mk_cons_true, val_of_mul, prod_mk_eq, ← hv3, route, FreeGroup.mul_mk]
    | false =>
      have ha' : good T K V (h⁻¹ • wordVal w • x) h := ha
      obtain ⟨h1, h2, h3⟩ := pick_spec ha'.2
      have h4 := h2.invRev
      rw [h3, smul_inv_smul] at h4
      have h5 : wordVal (FreeGroup.invRev (pick K V (h⁻¹ • wordVal w • x) h)) = h⁻¹ := by
        rw [← prod_mk_eq, ← FreeGroup.inv_mk, map_inv, prod_mk_eq, h3]
      refine ⟨FreeGroup.invRev (pick K V (h⁻¹ • wordVal w • x) h) ++ v,
        Set.mem_image2_of_mem (f := fun v v' => v ++ v') (Or.inr ⟨_, h1, rfl⟩) hv, ?_, ?_, ?_⟩
      · rw [allowed_append, hv2]
        exact ⟨hv1, h4⟩
      · rw [wordVal_append, wordVal_cons, hv2, h5]
        rfl
      · rw [mk_cons_false, val_inv_of_mul, prod_mk_eq, ← hv3, route, FreeGroup.inv_mk,
          FreeGroup.mul_mk]

/-! ### The edges of `K` that are kept -/

/-- The edges `x → g • x` of `K` inside the relation of the good edges whose place is `g`. -/
def kept (T K : X → G → Prop) (V : Set (List (G × Bool))) (x : X) (g : G) : Prop :=
  K x g ∧ Gen (good T K V) x g ∧ position T K V x g = FreeGroup.of g

/-- If the edge `x → g • x` of `K` is bridged by good edges of `T`, and `K` has no short closed paths
at `x`, then the edge is kept. -/
theorem kept_of_word (hT : IsForest T) {x : X} {g : G} {w : List (G × Bool)} (hK : K x g)
    (hw : Allowed (good T K V) w x) (hg : wordVal w = g)
    (hc : ∀ v ∈ expand V w, Allowed K ((g, false) :: v) x → wordVal ((g, false) :: v) = 1 →
      FreeGroup.mk ((g, false) :: v) = 1) : kept T K V x g := by
  have hp : Path (good T K V) x (FreeGroup.mk w) := ⟨w, hw, rfl⟩
  have hg' : FreeGroup.prod (FreeGroup.mk w) = g := (prod_mk_eq w).trans hg
  refine ⟨hK, ⟨_, hp, hg'⟩, ?_⟩
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_expand hw
  have h1 : position T K V x g = FreeGroup.mk v := by
    have h2 := coc_prod (hT.mono (good_le T K V)) (route K V) hp
    rw [hg'] at h2
    rw [hv3]
    exact h2
  have h3 : Allowed K ((g, false) :: v) x := by
    refine ⟨hv1, ?_⟩
    change K (g⁻¹ • wordVal v • x) g
    rw [hv2, hg, inv_smul_smul]
    exact hK
  have h4 : wordVal ((g, false) :: v) = 1 := by
    rw [wordVal_cons, hv2, hg]
    exact inv_mul_cancel g
  have h5 := hc v hv h3 h4
  rw [mk_cons_false] at h5
  rw [h1]
  exact (inv_mul_eq_one.1 h5).symm

/-! ### Moving the other edges away -/

/-- The component of `x` in the graph `D` has more than `N` points. -/
def Big (D : X → G → Prop) (N : ℕ) (x : X) : Prop := ∃ A : Finset G, N < A.card ∧ ∀ a ∈ A, Gen D x a

open Classical in
/-- How far the target of the edge `x → g • x` is moved. -/
noncomputable def shiftTarget (D : X → G → Prop) (F : Finset G) (x : X) (g : G) : G :=
  if g ∈ F ∧ Big D F.card (g • x) then first fun n => Gen D (g • x) n ∧ n * g ∉ F else 1

open Classical in
/-- How far the source of the edge `x → g • x` is moved. -/
noncomputable def shiftSource (D : X → G → Prop) (F : Finset G) (x : X) (g : G) : G :=
  if g ∈ F ∧ ¬ Big D F.card (g • x) ∧ Big D F.card x then
    first fun m => Gen D x m ∧ g * m⁻¹ ∉ F else 1

omit [Countable G] in
theorem Big.exists_not_mem {D : X → G → Prop} {F : Finset G} {x : X} (h : Big D F.card x)
    {f : G → G} (hf : Function.Injective f) : ∃ n, Gen D x n ∧ f n ∉ F := by
  obtain ⟨A, hA, hA'⟩ := h
  by_contra h1
  have h2 : ∀ a ∈ A, f a ∈ F := fun a ha => by_contra fun h3 => h1 ⟨a, hA' a ha, h3⟩
  exact absurd (Finset.card_le_card_of_injOn f (fun a ha => h2 a ha) hf.injOn) (not_le.2 hA)

theorem shiftTarget_spec {D : X → G → Prop} {F : Finset G} {x : X} {g : G}
    (h : g ∈ F ∧ Big D F.card (g • x)) :
    Gen D (g • x) (shiftTarget D F x g) ∧ shiftTarget D F x g * g ∉ F := by
  rw [shiftTarget, ite_eq_left h]
  exact first_spec (q := fun n => Gen D (g • x) n ∧ n * g ∉ F)
    (h.2.exists_not_mem (mul_left_injective g))

theorem shiftSource_spec {D : X → G → Prop} {F : Finset G} {x : X} {g : G}
    (h : g ∈ F ∧ ¬ Big D F.card (g • x) ∧ Big D F.card x) :
    Gen D x (shiftSource D F x g) ∧ g * (shiftSource D F x g)⁻¹ ∉ F := by
  rw [shiftSource, ite_eq_left h]
  exact first_spec (q := fun m => Gen D x m ∧ g * m⁻¹ ∉ F)
    (h.2.2.exists_not_mem (f := fun m => g * m⁻¹)
      fun a b e => inv_injective (mul_left_cancel e))

theorem gen_shiftTarget (D : X → G → Prop) (F : Finset G) (x : X) (g : G) :
    Gen D (g • x) (shiftTarget D F x g) := by
  by_cases h : g ∈ F ∧ Big D F.card (g • x)
  · exact (shiftTarget_spec h).1
  · rw [shiftTarget, ite_eq_right h]
    exact (isSubrel_gen D).one _

theorem gen_shiftSource (D : X → G → Prop) (F : Finset G) (x : X) (g : G) :
    Gen D x (shiftSource D F x g) := by
  by_cases h : g ∈ F ∧ ¬ Big D F.card (g • x) ∧ Big D F.card x
  · exact (shiftSource_spec h).1
  · rw [shiftSource, ite_eq_right h]
    exact (isSubrel_gen D).one _

/-- A moved edge whose label is still in `F` starts in a point with a small component. -/
theorem not_big_of_label {D : X → G → Prop} {F : Finset G} {x : X} {g : G}
    (h : shiftTarget D F x g * g * (shiftSource D F x g)⁻¹ ∈ F) :
    ¬ Big D F.card (shiftSource D F x g • x) := by
  by_cases hg : g ∈ F
  · by_cases h1 : Big D F.card (g • x)
    · have h2 : shiftSource D F x g = 1 := ite_eq_right fun h3 => h3.2.1 h1
      rw [h2, inv_one, mul_one] at h
      exact absurd h (shiftTarget_spec ⟨hg, h1⟩).2
    · have h2 : shiftTarget D F x g = 1 := ite_eq_right fun h3 => h1 h3.2
      by_cases h3 : Big D F.card x
      · rw [h2, one_mul] at h
        exact absurd h (shiftSource_spec ⟨hg, h1, h3⟩).2
      · have h4 : shiftSource D F x g = 1 := ite_eq_right fun h5 => h3 h5.2.2
        rw [h4, one_smul]
        exact h3
  · have h2 : shiftTarget D F x g = 1 := ite_eq_right fun h3 => hg h3.1
    have h4 : shiftSource D F x g = 1 := ite_eq_right fun h3 => hg h3.1
    rw [h2, h4, one_mul, inv_one, mul_one] at h
    exact absurd h hg

/-! ### The repaired graph -/

/-- The forest of the good edges, with the edges outside `kept` moved away from the labels in `F`. -/
noncomputable def inner (T K : X → G → Prop) (V : Set (List (G × Bool))) (F : Finset G) :
    X → G → Prop :=
  moved (tree (Gen (good T K V)) (position T K V)) (kept T K V) (shiftSource (kept T K V) F)
    (shiftTarget (kept T K V) F)

/-- The repaired graph: a forest that generates the same relation as `T` and is similar to `K`. -/
noncomputable def repaired (T K : X → G → Prop) (V : Set (List (G × Bool))) (F : Finset G) (x : X)
    (g : G) : Prop :=
  inner T K V F x g ∨ (T x g ∧ ¬ good T K V x g)

theorem kept_le (hT : IsForest T) (x : X) (g : G) (h : kept T K V x g) :
    tree (Gen (good T K V)) (position T K V) x g :=
  tree_of_edge (isLift_position hT) h.2.1 h.2.2

theorem isForest_inner (hT : IsForest T) (F : Finset G) : IsForest (inner T K V F) :=
  (isForest_tree (isLift_position hT)).move (kept_le hT) (fun _ _ _ _ => gen_shiftSource _ F _ _)
    fun _ _ _ _ => gen_shiftTarget _ F _ _

theorem gen_inner (hT : IsForest T) (F : Finset G) (x : X) (g : G) :
    Gen (inner T K V F) x g ↔ Gen (good T K V) x g :=
  (gen_move (kept_le hT) (fun _ _ _ _ => gen_shiftSource _ F _ _)
    (fun _ _ _ _ => gen_shiftTarget _ F _ _) x g).trans (gen_tree (isLift_position hT) x g)

theorem isForest_repaired (hT : IsForest T) (F : Finset G) : IsForest (repaired T K V F) :=
  hT.replace (good_le T K V) (isForest_inner hT F) (gen_inner hT F)

theorem gen_repaired (hT : IsForest T) (F : Finset G) (x : X) (g : G) :
    Gen (repaired T K V F) x g ↔ Gen T x g :=
  gen_replace (good_le T K V) (gen_inner hT F) x g

/-- For labels in `F`, the repaired graph differs from `K` only at points with a small component of
kept edges, at places that no word in `V` reaches, and at edges of `K` that are not kept. -/
theorem repaired_diff {F : Finset G} {x : X} {g : G} (hg : g ∈ F)
    (h : ¬ (repaired T K V F x g ↔ K x g)) :
    ¬ Big (kept T K V) F.card x ∨ ¬ Reached K V x g ∨ (K x g ∧ ¬ kept T K V x g) := by
  by_contra h1
  rw [not_or, not_or, not_not, not_not] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  refine h ⟨?_, fun h5 => ?_⟩
  · rintro (h5 | h5)
    · have h6 : ∀ (y : X) (k : G), inner T K V F y k → k ∈ F → Big (kept T K V) F.card y →
          K y k := by
        intro y k hy
        refine moved_cases (C := fun y k => k ∈ F → Big (kept T K V) F.card y → K y k) ?_ ?_ hy
        · exact fun y k hk _ _ => hk.1
        · exact fun y k _ _ hk hb => absurd hb (not_big_of_label hk)
      exact h6 x g h5 hg h2
    · exact absurd (show good T K V x g from ⟨h5.1, h3⟩) h5.2
  · by_contra h6
    refine h4 ⟨h5, fun h7 => h6 (Or.inl (Or.inl h7))⟩

end Route

/-! ### Measurability -/

section Measurability

variable [MeasurableSpace X] [Countable G]

theorem meas_allowed (hact : ∀ g : G, Measurable fun x : X => g • x) {D : X → G → Prop}
    (hD : ∀ g, Meas fun x => D x g) (w : List (G × Bool)) : Meas fun x => Allowed D w x := by
  simp only [allowed_iff]
  exact Meas.forall fun p => Meas.forall fun _ => (hD p.2).comp (hact p.1)

theorem meas_gen (hact : ∀ g : G, Measurable fun x : X => g • x) {D : X → G → Prop}
    (hD : ∀ g, Meas fun x => D x g) (g : G) : Meas fun x => Gen D x g := by
  simp only [gen_iff]
  exact Meas.exists fun w => (meas_allowed hact hD w).and (meas_const _)

omit [Countable G] in
theorem meas_val {Λ : Type*} [Group Λ] [Countable Λ] (hact : ∀ g : G, Measurable fun x : X => g • x)
    {c : X → G → Λ} (hc : ∀ g, Meas fun x => c x g) (φ : FreeGroup G) :
    Meas fun x => val c x φ := by
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = φ := Quot.exists_rep φ
  induction w with
  | nil =>
    have e : (fun x => val c x (FreeGroup.mk [])) = fun _ => (1 : Λ) := by
      funext x
      exact val_one c x
    rw [e]
    exact meas_const 1
  | cons a w ih =>
    obtain ⟨g, b⟩ := a
    cases b with
    | true =>
      simp only [mk_cons_true, val_of_mul]
      exact ((hc g).comp (hact _)).map₂ ih fun a b => a * b
    | false =>
      simp only [mk_cons_false, val_inv_of_mul]
      exact (((hc g).comp (hact _)).comp (hact _)).map₂ ih fun a b => a⁻¹ * b

theorem meas_coc {Λ : Type*} [Group Λ] [Countable Λ] (hact : ∀ g : G, Measurable fun x : X => g • x)
    {D : X → G → Prop} (hf : IsForest D) (hD : ∀ g, Meas fun x => D x g) {c : X → G → Λ}
    (hc : ∀ g, Meas fun x => c x g) (g : G) : Meas fun x => coc D c x g := by
  intro l
  have e : {x | coc D c x g = l} = {x | (∃ w, (Allowed D w x ∧ wordVal w = g) ∧
      val c x (FreeGroup.mk w) = l) ∨ (¬ Gen D x g ∧ (1 : Λ) = l)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases h : Gen D x g
    · have h0 := h
      obtain ⟨w, hw, hg⟩ := gen_iff.1 h0
      have h1 : ∀ w, Allowed D w x → wordVal w = g → coc D c x g = val c x (FreeGroup.mk w) := by
        intro w hw hg
        have h2 := coc_prod hf c (φ := FreeGroup.mk w) ⟨w, hw, rfl⟩
        rwa [prod_mk_eq, hg] at h2
      constructor
      · intro h2
        exact Or.inl ⟨w, ⟨hw, hg⟩, (h1 w hw hg).symm.trans h2⟩
      · rintro (⟨w', ⟨hw', hg'⟩, h2⟩ | ⟨h2, _⟩)
        · exact (h1 w' hw' hg').trans h2
        · exact absurd h h2
    · have h1 : coc D c x g = 1 := dite_eq_right h
      rw [h1]
      constructor
      · exact fun h2 => Or.inr ⟨h, h2⟩
      · rintro (⟨w', ⟨hw', hg'⟩, _⟩ | ⟨_, h2⟩)
        · exact absurd (gen_iff.2 ⟨w', hw', hg'⟩) h
        · exact h2
  rw [e]
  refine Meas.measurableSet (Meas.or (Meas.exists fun w => ?_)
    ((meas_gen hact hD g).not.and (meas_const _)))
  exact ((meas_allowed hact hD w).and (meas_const _)).and
    ((meas_val hact hc _).eq (meas_const l))

theorem meas_moved (hact : ∀ g : G, Measurable fun x : X => g • x) {T K : X → G → Prop}
    {m n : X → G → G} (hT : ∀ g, Meas fun x => T x g) (hK : ∀ g, Meas fun x => K x g)
    (hm : ∀ g, Meas fun x => m x g) (hn : ∀ g, Meas fun x => n x g) (g : G) :
    Meas fun x => moved T K m n x g := by
  refine (hK g).or (Meas.exists fun u => Meas.exists fun h => ?_)
  refine ((hT h).comp (hact u)).and (((hK h).comp (hact u)).not.and (Meas.and ?_ ?_))
  · exact ((hm h).comp (hact u)).map fun a => a * u = 1
  · exact ((hn h).comp (hact u)).map fun a => g = a * h * u

theorem meas_big (hact : ∀ g : G, Measurable fun x : X => g • x) {D : X → G → Prop}
    (hD : ∀ g, Meas fun x => D x g) (N : ℕ) : Meas fun x => Big D N x :=
  Meas.exists fun _ => (meas_const _).and
    (Meas.forall fun a => Meas.forall fun _ => meas_gen hact hD a)

variable {T K : X → G → Prop} {V : Set (List (G × Bool))}

theorem meas_reached (hact : ∀ g : G, Measurable fun x : X => g • x)
    (hK : ∀ g, Meas fun x => K x g) (g : G) : Meas fun x => Reached K V x g :=
  Meas.exists fun w => (meas_const _).and ((meas_allowed hact hK w).and (meas_const _))

theorem meas_good (hact : ∀ g : G, Measurable fun x : X => g • x) (hT : ∀ g, Meas fun x => T x g)
    (hK : ∀ g, Meas fun x => K x g) (g : G) : Meas fun x => good T K V x g :=
  (hT g).and (meas_reached hact hK g)

theorem meas_position (hact : ∀ g : G, Measurable fun x : X => g • x) (hf : IsForest T)
    (hT : ∀ g, Meas fun x => T x g) (hK : ∀ g, Meas fun x => K x g) (g : G) :
    Meas fun x => position T K V x g := by
  refine meas_coc hact (hf.mono (good_le T K V)) (meas_good hact hT hK) (fun h => ?_) g
  have h1 : Meas fun x => pick K V x h :=
    meas_first (q := fun x w => w ∈ V ∧ Allowed K w x ∧ wordVal w = h) fun w =>
      (meas_const _).and ((meas_allowed hact hK w).and (meas_const _))
  exact h1.map fun w => FreeGroup.mk w

theorem meas_kept (hact : ∀ g : G, Measurable fun x : X => g • x) (hf : IsForest T)
    (hT : ∀ g, Meas fun x => T x g) (hK : ∀ g, Meas fun x => K x g) (g : G) :
    Meas fun x => kept T K V x g :=
  (hK g).and ((meas_gen hact (meas_good hact hT hK) g).and
    ((meas_position hact hf hT hK g).eq (meas_const _)))

theorem meas_repaired (hact : ∀ g : G, Measurable fun x : X => g • x) (hf : IsForest T)
    (hT : ∀ g, Meas fun x => T x g) (hK : ∀ g, Meas fun x => K x g) (F : Finset G) (g : G) :
    Meas fun x => repaired T K V F x g := by
  classical
  have h1 : ∀ g, Meas fun x => kept T K V x g := meas_kept hact hf hT hK
  have h2 : ∀ g, Meas fun x => shiftTarget (kept T K V) F x g := by
    intro g
    refine Meas.select ((meas_const _).and ((meas_big hact h1 _).comp (hact g))) ?_ (meas_const 1)
    exact meas_first (q := fun x n => Gen (kept T K V) (g • x) n ∧ n * g ∉ F) fun n =>
      ((meas_gen hact h1 n).comp (hact g)).and (meas_const _)
  have h3 : ∀ g, Meas fun x => shiftSource (kept T K V) F x g := by
    intro g
    refine Meas.select ((meas_const _).and
      (((meas_big hact h1 _).comp (hact g)).not.and (meas_big hact h1 _))) ?_ (meas_const 1)
    exact meas_first (q := fun x m => Gen (kept T K V) x m ∧ g * m⁻¹ ∉ F) fun m =>
      (meas_gen hact h1 m).and (meas_const _)
  have h4 : ∀ g, Meas fun x => tree (Gen (good T K V)) (position T K V) x g :=
    meas_tree (meas_gen hact (meas_good hact hT hK)) (meas_position hact hf hT hK)
  exact (meas_moved hact h4 h1 h3 h2 g).or ((hT g).and (meas_good hact hT hK g).not)

end Measurability

end BurtonKechris329

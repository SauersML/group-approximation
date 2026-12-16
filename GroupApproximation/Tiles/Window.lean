import GroupApproximation.Tiles.PingPong
import GroupApproximation.Tiles.Roots
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tiles in wreath products

Let `L` act on a set `X` of places.  An element `x` of the wreath product of `H` with `L` has an element `place x s` of
`H` at each place `s`, and an element `x.right` of `L`.  Let `look x p` be the inverse of the element of `H` that `x` has
at the place `x.right • p`.  This is what one sees at `p` if one stands at `x`.  The *length* of `x` is the sum of the
lengths of its elements of `H` at all places.

A finite nonempty set `P` of places is a *window* for a finite set `F` if for any two different `f, f' ∈ F` the element
`b = f * f'⁻¹` does something visible in `P`: there is a `p ∈ P` with `b.right • p ∈ P`, and either `b` moves this `p`, or
`b` has an element different from `1` at this place.

`exists_tile_of_window`: if `P` is a window for `F`, and if `H` has many independent directions, then `F` lies in a tile
with at most `|F| + |P|` elements.

The proof.  Take one new element `extra i` for each `i ∈ P`.  It has an element `z (i, p)` of `H` at each place
`p ∈ P`, and all these `|P| ^ 2` elements lead in independent directions.  Let `T` be `F` together with the elements
`extra i`.  For `x` in the group call `i` *bad* at `p` if `look x p` lies in the direction of the inverse of `z (i, p)`.
At each place at most one `i` is bad.

* If some `i` is bad nowhere, then `x` is *good*.  Choose the translate of `T` that has `x` at the position `extra i`.  All
  its other elements are much longer than `x`.
* If `x` is not good, then at every place exactly one `i` is bad, because there are as many `i` as places.  Choose the
  translate `x * T`.

The *height* of `x` is its length, plus `M + 1` if `x` is good, where `M` is the largest length of an element of `F`.  If
`x` is not good, then `x * f` is good for every `f ≠ 1` in `F`.  So it is higher than `x`, although it may be shorter.

In both cases the base point `c` of the translate looks in a chosen direction at every place of the window.  Suppose that
two translates have a common element that is the chosen one in neither of them.

* If it is `c * f = c' * f'` with `f, f' ∈ F`, then the element `b = f * f'⁻¹` carries one base point to the other.  If
  `b ≠ 1`, then something of `b` is visible in the window, and the directions of the two base points do not fit together
  (`clash`).  So `c = c'`.
* It cannot be `c * f = c' * extra i` with `f ∈ F` (`old_ne_new`).
* If it is `c * extra i = c' * extra j`, then this element looks in the directions of the inverses of `z (i, p)` and of
  `z (j, p)`.  So `i = j` and `c = c'`.
-/

set_option autoImplicit false

open Function

namespace GroupApproximation.Tiles

variable {H : Type*} [Group H] {L : Type*} [Group L] {X : Type*} [MulAction L X]

/-! ### Places -/

/-- The element of `H` that `x` has at the place `s`. -/
def place (x : Wreath H L X) (s : X) : H := x.left.toFun s

/-- What one sees at the place `p` if one stands at `x`. -/
def look (x : Wreath H L X) (p : X) : H := (place x (x.right • p))⁻¹

theorem place_mul (x y : Wreath H L X) (s : X) : place (x * y) s = place x s * place y (x.right⁻¹ • s) := rfl

theorem look_mul (x t : Wreath H L X) (p : X) :
    look (x * t) p = (place t (t.right • p))⁻¹ * look x (t.right • p) := by
  have h : look (x * t) p =
      (place x ((x.right * t.right) • p) * place t (x.right⁻¹ • (x.right * t.right) • p))⁻¹ := rfl
  rw [h, mul_smul, inv_smul_smul, mul_inv_rev]
  exact rfl

theorem look_inv_smul (x : Wreath H L X) (s : X) : look x (x.right⁻¹ • s) = (place x s)⁻¹ := by
  unfold look
  rw [smul_inv_smul]

open Classical in
/-- The element that has `z p` at the places `p ∈ P`, and nothing else. -/
noncomputable def atPlaces (P : Finset X) (z : P → H) : Wreath H L X :=
  ⟨⟨fun s => if h : s ∈ P then z ⟨s, h⟩ else 1, by
    have h : {s : X | (if h : s ∈ P then z ⟨s, h⟩ else 1) ≠ 1}.Finite := by
      refine P.finite_toSet.subset fun s hs => ?_
      by_contra hsP
      have hs' : (if h : s ∈ P then z ⟨s, h⟩ else 1) ≠ 1 := hs
      exact hs' (dif_neg fun h' => hsP (Finset.mem_coe.2 h'))
    exact h⟩, 1⟩

theorem place_atPlaces (P : Finset X) (z : P → H) (p : P) : place (atPlaces (L := L) P z) p = z p := dif_pos p.2

theorem place_atPlaces_of_notMem (P : Finset X) (z : P → H) {s : X} (hs : s ∉ P) : place (atPlaces (L := L) P z) s = 1 :=
  dif_neg hs

theorem atPlaces_right (P : Finset X) (z : P → H) : (atPlaces (L := L) P z).right = 1 := rfl

theorem look_mul_atPlaces (x : Wreath H L X) (P : Finset X) (z : P → H) (p : P) :
    look (x * atPlaces (L := L) P z) p = (z p)⁻¹ * look x p := by
  rw [look_mul, atPlaces_right, one_smul, place_atPlaces]

theorem look_mul_atPlaces_inv (x : Wreath H L X) (P : Finset X) (z : P → H) (p : P) :
    look (x * (atPlaces (L := L) P z)⁻¹) p = z p * look x p := by
  have h := look_mul_atPlaces (x * (atPlaces (L := L) P z)⁻¹) P z p
  rw [inv_mul_cancel_right] at h
  rw [h, mul_inv_cancel_left]

/-! ### The length of an element -/

section Weight

variable (len : H → ℕ)

/-- The sum of the lengths at all places. -/
noncomputable def weight (x : Wreath H L X) : ℕ := ∑ᶠ s, len (place x s)

variable {len} (h1 : len 1 = 0)
include h1

theorem finite_support (x : Wreath H L X) : (support fun s => len (place x s)).Finite := by
  have h : {s : X | place x s ≠ 1}.Finite := x.left.2
  refine h.subset fun s hs => ?_
  have hs' : len (place x s) ≠ 0 := hs
  show place x s ≠ 1
  intro h'
  rw [h', h1] at hs'
  exact hs' rfl

theorem weight_add_le {x y : Wreath H L X} {K : ℕ} (h : ∀ s, len (place x s) ≤ len (place y s)) (s₀ : X)
    (h₀ : len (place x s₀) + K ≤ len (place y s₀)) : weight len x + K ≤ weight len y := by
  classical
  let S : Finset X := insert s₀ ((finite_support h1 x).toFinset ∪ (finite_support h1 y).toFinset)
  have hs₀ : s₀ ∈ S := Finset.mem_insert_self _ _
  have hx : weight len x = ∑ s ∈ S, len (place x s) := by
    refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ((finite_support h1 x).mem_toFinset.2 hs)))
  have hy : weight len y = ∑ s ∈ S, len (place y s) := by
    refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ ((finite_support h1 y).mem_toFinset.2 hs)))
  have e1 : len (place x s₀) + ∑ s ∈ S.erase s₀, len (place x s) = ∑ s ∈ S, len (place x s) :=
    Finset.add_sum_erase S (fun s => len (place x s)) hs₀
  have e2 : len (place y s₀) + ∑ s ∈ S.erase s₀, len (place y s) = ∑ s ∈ S, len (place y s) :=
    Finset.add_sum_erase S (fun s => len (place y s)) hs₀
  have e3 : ∑ s ∈ S.erase s₀, len (place x s) ≤ ∑ s ∈ S.erase s₀, len (place y s) := Finset.sum_le_sum fun s _ => h s
  omega

/-- The length drops by at most the length of `t` if one multiplies by `t`. -/
theorem weight_le_mul (h2 : ∀ g h, len (g * h) ≤ len g + len h) (h3 : ∀ g, len g⁻¹ = len g) (x t : Wreath H L X) :
    weight len x ≤ weight len (x * t) + weight len t := by
  have e : weight len t = ∑ᶠ s, len (place t (x.right⁻¹ • s)) :=
    (finsum_comp_equiv (MulAction.toPerm x.right⁻¹) (f := fun s => len (place t s))).symm
  have hf : (support fun s => len (place t (x.right⁻¹ • s))).Finite :=
    (finite_support h1 t).preimage (MulAction.injective x.right⁻¹).injOn
  have e' : weight len (x * t) + weight len t = ∑ᶠ s, (len (place (x * t) s) + len (place t (x.right⁻¹ • s))) := by
    rw [e]
    exact (finsum_add_distrib (finite_support h1 (x * t)) hf).symm
  rw [e']
  refine finsum_le_finsum' (finite_support h1 x)
    (((finite_support h1 (x * t)).union hf).subset (support_add _ _)) fun s => ?_
  show len (place x s) ≤ len (place (x * t) s) + len (place t (x.right⁻¹ • s))
  have e6 : place x s = place (x * t) s * (place t (x.right⁻¹ • s))⁻¹ := by rw [place_mul, mul_inv_cancel_right]
  calc len (place x s) = len (place (x * t) s * (place t (x.right⁻¹ • s))⁻¹) := congrArg len e6
    _ ≤ len (place (x * t) s) + len (place t (x.right⁻¹ • s))⁻¹ := h2 _ _
    _ = len (place (x * t) s) + len (place t (x.right⁻¹ • s)) := by rw [h3]

/-- If `x` and `y` differ only at places in the window, and `y` is longer at each of these places, then `y` is longer. -/
theorem weight_window (h3 : ∀ g, len g⁻¹ = len g) {P : Finset X} (hP : P.Nonempty) {x y : Wreath H L X} {K : ℕ}
    (hr : y.right = x.right) (h : ∀ s, x.right⁻¹ • s ∉ P → place x s = place y s)
    (hK : ∀ p : P, len (look x p) + K ≤ len (look y p)) : weight len x + K ≤ weight len y := by
  have key : ∀ s, x.right⁻¹ • s ∈ P → len (place x s) + K ≤ len (place y s) := by
    intro s hs
    have h4 := hK ⟨x.right⁻¹ • s, hs⟩
    have e1 : look x (x.right⁻¹ • s) = (place x s)⁻¹ := look_inv_smul x s
    have e2 : look y (x.right⁻¹ • s) = (place y s)⁻¹ := by rw [← hr]; exact look_inv_smul y s
    have h5 : len (look x (x.right⁻¹ • s)) + K ≤ len (look y (x.right⁻¹ • s)) := h4
    rwa [e1, e2, h3, h3] at h5
  obtain ⟨p, hp⟩ := hP
  refine weight_add_le h1 (fun s => ?_) (x.right • p) (key _ (by rwa [inv_smul_smul]))
  by_cases hs : x.right⁻¹ • s ∈ P
  · exact (Nat.le_add_right _ _).trans (key s hs)
  · exact (congrArg len (h s hs)).le

end Weight

/-! ### The window -/

/-- `P` is a *window* for `F`: for any two different `f, f' ∈ F` something that `f * f'⁻¹` does is visible in `P`. -/
structure IsWindow (F : Finset (Wreath H L X)) (P : Finset X) : Prop where
  nonempty : P.Nonempty
  sees : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → ∃ p ∈ P, (f * f'⁻¹).right • p ∈ P ∧
    ((f * f'⁻¹).right • p ≠ p ∨ place (f * f'⁻¹) ((f * f'⁻¹).right • p) ≠ 1)

section Tile

variable {len : H → ℕ} {F : Finset (Wreath H L X)} {P : Finset X} {B : Set H} {K : ℕ}
  (D : Directions len B K (P × P))

variable (L) in
/-- The new element with the number `i`. -/
noncomputable def extra (i : P) : Wreath H L X := atPlaces P fun p => D.z (i, p)

theorem mul_extra_right (c : Wreath H L X) (j : P) : (c * extra L D j).right = c.right := by
  rw [SemidirectProduct.mul_right]
  exact mul_one _

/-- `i` is bad for `x` at `p`. -/
def Bad (x : Wreath H L X) (i p : P) : Prop := look x p ∈ D.V (i, p) false

/-- Some `i` is bad for `x` nowhere. -/
def Good (x : Wreath H L X) : Prop := ∃ i, ∀ p, ¬ Bad D x i p

/-- `c` is the base point of the translate that is chosen for `x`. -/
def IsBase (x c : Wreath H L X) : Prop :=
  (∃ i, (∀ p, ¬ Bad D x i p) ∧ c = x * (extra L D i)⁻¹) ∨ (¬ Good D x ∧ c = x)

theorem exists_isBase (x : Wreath H L X) : ∃ c, IsBase D x c := by
  by_cases h : Good D x
  · obtain ⟨i, hi⟩ := h
    exact ⟨_, Or.inl ⟨i, hi, rfl⟩⟩
  · exact ⟨x, Or.inr ⟨h, rfl⟩⟩

variable {D}

/-- If `x` is not good, then at every place some `i` is bad: there are as many `i` as places. -/
theorem exists_bad (hB : (1 : H) ∈ B) {x : Wreath H L X} (hx : ¬ Good D x) (p : P) : ∃ i, Bad D x i p := by
  have h : ∀ i, ∃ q, Bad D x i q := fun i => by
    by_contra hn
    exact hx ⟨i, fun q hq => hn ⟨q, hq⟩⟩
  choose q hq using h
  have hinj : Injective q := by
    intro i j hij
    have h1 : look x (q i) ∈ D.V (i, q i) false := hq i
    have h2 : look x (q j) ∈ D.V (j, q j) false := hq j
    rw [← hij] at h2
    exact congrArg Prod.fst (D.eq_of_mem hB h1 h2).1
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj p
  exact ⟨i, hi ▸ hq i⟩

/-- The base point looks in a chosen direction at every place of the window. -/
theorem IsBase.look_mem (hB : (1 : H) ∈ B) {x c : Wreath H L X} (h : IsBase D x c) :
    (∃ i, c * extra L D i = x ∧ ∀ p : P, look c p ∈ D.V (i, p) true) ∨
      (c = x ∧ ¬ Good D x ∧ ∀ p : P, ∃ i, look c p ∈ D.V (i, p) false) := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨hx, rfl⟩
  · refine Or.inl ⟨i, inv_mul_cancel_right _ _, fun p => ?_⟩
    have h1 : look (x * (extra L D i)⁻¹) p = D.z (i, p) * look x p := look_mul_atPlaces_inv x P _ p
    rw [h1]
    exact (D.push (i, p) _ (hi p)).1
  · exact Or.inr ⟨rfl, hx, exists_bad hB hx⟩

theorem IsBase.look_mem' (hB : (1 : H) ∈ B) {x c : Wreath H L X} (h : IsBase D x c) (p : P) :
    ∃ i e, look c p ∈ D.V (i, p) e := by
  rcases h.look_mem hB with ⟨i, -, hi⟩ | ⟨-, -, hi⟩
  · exact ⟨i, true, hi p⟩
  · obtain ⟨i, hi'⟩ := hi p
    exact ⟨i, false, hi'⟩

/-- A new element in the translate, other than `x`, looks in its own direction, and is longer than the base point. -/
theorem IsBase.look_extra (hB : (1 : H) ∈ B) {x c : Wreath H L X} (h : IsBase D x c) {j : P}
    (hj : c * extra L D j ≠ x) (p : P) :
    look (c * extra L D j) p ∈ D.V (j, p) false ∧ len (look c p) + K ≤ len (look (c * extra L D j) p) := by
  have h1 : look c p ∉ D.V (j, p) true := by
    intro hp
    rcases h.look_mem hB with ⟨i, hix, hi⟩ | ⟨-, -, hi⟩
    · have hij : i = j := congrArg Prod.fst (D.eq_of_mem hB (hi p) hp).1
      exact hj (hij ▸ hix)
    · obtain ⟨i, hi'⟩ := hi p
      exact Bool.false_ne_true (D.eq_of_mem hB hi' hp).2
  have h2 : look (c * extra L D j) p = (D.z (j, p))⁻¹ * look c p := look_mul_atPlaces c P _ p
  rw [h2]
  exact D.pull (j, p) _ h1

/-- The set `B` contains the inverses of all elements of `H` that the elements of `F * F⁻¹` have in the window. -/
def Shown (F : Finset (Wreath H L X)) (P : Finset X) (B : Set H) : Prop :=
  ∀ f ∈ F, ∀ f' ∈ F, ∀ p ∈ P, (place (f * f'⁻¹) ((f * f'⁻¹).right • p))⁻¹ ∈ B

/-- **Two directions that do not fit together.**  If `x` looks in one of the directions at every place of the window, then
`x * (f * f'⁻¹)` does not. -/
theorem clash (W : IsWindow F P) (hS : Shown F P B) {x f f' : Wreath H L X} (hf : f ∈ F) (hf' : f' ∈ F)
    (hne : f ≠ f') (h : ∀ p : P, ∃ i e, look x p ∈ D.V (i, p) e)
    (h' : ∀ p : P, ∃ i e, look (x * (f * f'⁻¹)) p ∈ D.V (i, p) e) : False := by
  obtain ⟨p, hp, hkp, hb⟩ := W.sees f hf f' hf' hne
  obtain ⟨i, e, hi⟩ := h ⟨_, hkp⟩
  obtain ⟨j, e', hj⟩ := h' ⟨p, hp⟩
  have hj' : (place (f * f'⁻¹) ((f * f'⁻¹).right • p))⁻¹ * look x ((f * f'⁻¹).right • p) ∈ D.V (j, ⟨p, hp⟩) e' := by
    rw [← look_mul]
    exact hj
  refine D.apart _ (hS f hf f' hf' p hp) _ _ e e' ?_ _ hi hj'
  rcases hb with hb | hb
  · exact Or.inr (Or.inl fun h1 => hb (congrArg (fun q : P × P => (q.2 : X)) h1))
  · exact Or.inl (inv_ne_one.2 hb)

/-- An old and a new element of two chosen translates are different, if none of them is the lowest one. -/
theorem old_ne_new (hB : (1 : H) ∈ B) (W : IsWindow F P) (hS : Shown F P B) (hF : 1 ∈ F) {x x' c c' : Wreath H L X}
    (h : IsBase D x c) (h' : IsBase D x' c') {t : Wreath H L X} (ht : t ∈ F) {j : P} (hx : c * t ≠ x)
    (hx' : c' * extra L D j ≠ x') : c * t ≠ c' * extra L D j := by
  intro e
  have h1 : ∀ p : P, look (c * t) p ∈ D.V (j, p) false := fun p => by
    rw [e]
    exact (h'.look_extra hB hx' p).1
  by_cases ht1 : t = 1
  · rw [ht1, mul_one] at h1 hx
    rcases h.look_mem hB with ⟨i, -, hi⟩ | ⟨hcx, -, -⟩
    · obtain ⟨p, hp⟩ := W.nonempty
      exact Bool.false_ne_true (D.eq_of_mem hB (hi ⟨p, hp⟩) (h1 ⟨p, hp⟩)).2.symm
    · exact hx hcx
  · refine clash W hS ht hF ht1 (h.look_mem' hB) fun p => ⟨j, false, ?_⟩
    rw [inv_one, mul_one]
    exact h1 p

variable (len F P) in
/-- **A window gives a tile.** -/
theorem exists_tile_of_window (h1 : len 1 = 0) (h2 : ∀ g h, len (g * h) ≤ len g + len h) (h3 : ∀ g, len g⁻¹ = len g)
    (hD : ∀ B : Set H, B.Finite → ∀ K, Nonempty (Directions len B K (P × P))) (hF : 1 ∈ F) (W : IsWindow F P) :
    ∃ T : Finset (Wreath H L X), F ⊆ T ∧ T.card ≤ F.card + P.card ∧ IsTile T := by
  classical
  -- the finite set of elements of `H` that count, and a bound for the lengths in `F`
  let B' : Finset H := insert 1 (((F ×ˢ F) ×ˢ P).image fun q =>
    (place (q.1.1 * q.1.2⁻¹) ((q.1.1 * q.1.2⁻¹).right • q.2))⁻¹)
  obtain ⟨B, hBfin, hB, hS⟩ : ∃ B : Set H, B.Finite ∧ (1 : H) ∈ B ∧ Shown F P B :=
    ⟨B', B'.finite_toSet, Finset.mem_coe.2 (Finset.mem_insert_self _ _), fun f hf f' hf' p hp =>
      Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨((f, f'), p), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hf, hf'⟩, hp⟩, rfl⟩))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ F, weight len t ≤ M :=
    ⟨F.sup (weight len), fun t ht => Finset.le_sup (f := weight len) ht⟩
  obtain ⟨D⟩ := hD B hBfin (2 * M + 2)
  have hex : ∀ x : Wreath H L X, ∃ c, IsBase D x c := exists_isBase D
  choose c hc using hex
  let N : Finset (Wreath H L X) := Finset.univ.image fun j : P => extra L D j
  have hN : N.card ≤ P.card := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_coe]
  let T : Finset (Wreath H L X) := F ∪ N
  have hT : ∀ t ∈ T, t ∈ F ∨ ∃ j, extra L D j = t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact Or.inl h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨j, hj⟩
  -- a new element is longer than the base point
  have hnew : ∀ x j, c x * extra L D j ≠ x →
      weight len (c x) + (2 * M + 2) ≤ weight len (c x * extra L D j) := by
    intro x j hj
    refine weight_window h1 h3 W.nonempty (mul_extra_right D (c x) j) (fun s hs => ?_) fun p =>
      ((hc x).look_extra hB hj p).2
    have h4 : place (c x * extra L D j) s = place (c x) s * place (extra L D j) ((c x).right⁻¹ • s) :=
      place_mul _ _ _
    have h5 : place (extra L D j) ((c x).right⁻¹ • s) = 1 := place_atPlaces_of_notMem P _ hs
    rw [h4, h5, mul_one]
  have hold : ∀ x, ∀ t ∈ F, weight len x ≤ weight len (x * t) + M := fun x t ht =>
    (weight_le_mul h1 h2 h3 x t).trans (Nat.add_le_add_left (hM t ht) _)
  -- the height
  let h : Wreath H L X → ℕ := fun x => weight len x + if Good D x then M + 1 else 0
  have hle : ∀ x, weight len x ≤ h x := fun x => Nat.le_add_right _ _
  have hpos : ∀ x, Good D x → h x = weight len x + (M + 1) := by
    intro x hx
    show weight len x + (if Good D x then M + 1 else 0) = weight len x + (M + 1)
    rw [if_pos hx]
  have hneg : ∀ x, ¬ Good D x → h x = weight len x := by
    intro x hx
    show weight len x + (if Good D x then M + 1 else 0) = weight len x
    rw [if_neg hx, add_zero]
  refine ⟨T, Finset.subset_union_left, ?_, isTile_of_copies c h ?_ ?_ ?_⟩
  · exact (Finset.card_union_le F N).trans (Nat.add_le_add_left hN _)
  · intro x
    rcases (hc x).look_mem hB with ⟨i, hi, -⟩ | ⟨hx, -, -⟩
    · exact ⟨extra L D i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
    · exact ⟨1, Finset.mem_union_left _ hF, by rw [mul_one, hx]⟩
  · -- all other elements of the translate are higher
    intro x t ht hne
    rcases hc x with ⟨i, hi, hci⟩ | ⟨hx, hcx⟩
    · have hgood : h x = weight len x + (M + 1) := hpos x ⟨i, hi⟩
      have hcw : weight len x + (2 * M + 2) ≤ weight len (c x) := by
        have hxc : c x * extra L D i = x := by rw [hci, inv_mul_cancel_right]
        refine weight_window h1 h3 W.nonempty ?_ (fun s hs => ?_) fun p => ?_
        · have h4 : (c x * extra L D i).right = (c x).right := mul_extra_right D (c x) i
          rw [← h4, hxc]
        · have h4 : (c x * extra L D i).right = (c x).right := mul_extra_right D (c x) i
          rw [hxc] at h4
          have h5 : place (extra L D i) ((c x).right⁻¹ • s) = 1 := place_atPlaces_of_notMem P _ (by rwa [← h4])
          have h6 : place (c x * extra L D i) s = place (c x) s * place (extra L D i) ((c x).right⁻¹ • s) :=
            place_mul _ _ _
          rw [h5, mul_one, hxc] at h6
          exact h6
        · have h4 : look (c x) p = D.z (i, p) * look x p := by
            rw [hci]
            exact look_mul_atPlaces_inv x P _ p
          rw [h4]
          exact (D.push (i, p) _ (hi p)).2
      have hlt : weight len x + (M + 1) < weight len (c x * t) := by
        rcases hT t ht with htF | ⟨j, rfl⟩
        · have := hold (c x) t htF
          omega
        · have := hnew x j hne
          omega
      rw [hgood]
      exact lt_of_lt_of_le hlt (hle _)
    · have h7 : weight len (c x) = weight len x := by rw [hcx]
      rw [hneg x hx]
      rcases hT t ht with htF | ⟨j, rfl⟩
      · have ht1 : t ≠ 1 := fun h' => hne (by rw [h', mul_one, hcx])
        have hgood : Good D (c x * t) := by
          by_contra hng
          have hbase : IsBase D (c x * t) (c x * t) := Or.inr ⟨hng, rfl⟩
          refine clash W hS htF hF ht1 ((hc x).look_mem' hB) fun p => ?_
          rw [inv_one, mul_one]
          exact hbase.look_mem' hB p
        have h5 := hold (c x) t htF
        rw [hpos _ hgood]
        omega
      · have h5 := hnew x j hne
        exact lt_of_lt_of_le (by omega) (hle (c x * extra L D j))
  · -- two translates that meet are equal
    intro x x' t ht t' ht' e hx hx'
    rcases hT t ht with htF | ⟨j, rfl⟩
    · rcases hT t' ht' with htF' | ⟨j', rfl⟩
      · by_cases htt : t = t'
        · rw [htt] at e
          exact mul_right_cancel e
        · refine (clash W hS htF' htF (Ne.symm htt) ((hc x').look_mem' hB) fun p => ?_).elim
          have h4 : c x' * (t' * t⁻¹) = c x := by rw [← mul_assoc, ← e, mul_inv_cancel_right]
          rw [h4]
          exact (hc x).look_mem' hB p
      · exact (old_ne_new hB W hS hF (hc x) (hc x') htF hx hx' e).elim
    · rcases hT t' ht' with htF' | ⟨j', rfl⟩
      · exact (old_ne_new hB W hS hF (hc x') (hc x) htF' hx' hx e.symm).elim
      · obtain ⟨p, hp⟩ := W.nonempty
        have h4 := ((hc x).look_extra hB hx ⟨p, hp⟩).1
        have h5 := ((hc x').look_extra hB hx' ⟨p, hp⟩).1
        rw [e] at h4
        have hjj : j = j' := congrArg Prod.fst (D.eq_of_mem hB h4 h5).1
        rw [hjj] at e
        exact mul_right_cancel e

end Tile

end GroupApproximation.Tiles

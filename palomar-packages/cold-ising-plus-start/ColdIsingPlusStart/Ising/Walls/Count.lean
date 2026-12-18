/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.ClusterExpansion.LinkedSets
public import ColdIsingPlusStart.Ising.Walls.Connected
public import ColdIsingPlusStart.Ising.Walls.Decompose
public import ColdIsingPlusStart.Ising.Walls.Energy

/-!
# The number of standard walls

* `exists_count`: **for each `k ≥ 2` there is a number `c₀` such that at most `exp (c₀ * m)`
  standard walls that are connected interfaces have `m` plaquettes over their bad pieces and stand
  near a given cell.**  `card_walls_le` has an explicit number.
* `core_connected`: the plaquettes of such a wall over the cells near its bad pieces are connected
  among themselves (`core b`).
* `ncard_core_le`: there are at most `(3 ^ k + 1) * size b` of them.
* `eq_of_core`: they determine the wall.

To count, shift each wall vertically so that a plaquette over the given cell has height `0`.  Then
the walls become different connected sets of plaquettes that contain one fixed plaquette, and a
plaquette has at most `8 * k + 8` neighbours.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls

variable {k : ℕ}

noncomputable instance : DecidableEq (Plaq k) := Classical.decEq _

/-! ## The neighbours of a plaquette -/

section Around

/-- The four plaquettes of `flatEdge`. -/
noncomputable def flatFour (x : Cell k) (i : Fin k) (z : ℤ) : Finset (Plaq k) :=
  {Plaq.hor x z, Plaq.hor (x + dir i) z, Plaq.ver x i (z - 1), Plaq.ver x i z}

/-- The four plaquettes of `uprightEdge`. -/
noncomputable def uprightFour (x : Cell k) (i j : Fin k) (z : ℤ) : Finset (Plaq k) :=
  {Plaq.ver x i z, Plaq.ver (x + dir i) j z, Plaq.ver x j z, Plaq.ver (x + dir j) i z}

theorem mem_flatFour {x : Cell k} {i : Fin k} {z : ℤ} {p : Plaq k} :
    p ∈ flatFour x i z ↔ p ∈ flatEdge x i z := by
  unfold flatFour
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  exact Iff.rfl

theorem mem_uprightFour {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k} :
    p ∈ uprightFour x i j z ↔ p ∈ uprightEdge x i j z := by
  unfold uprightFour
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  exact Iff.rfl

theorem uprightEdge_comm {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ uprightEdge x i j z) : p ∈ uprightEdge x j i z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- A finite set that contains all plaquettes adjacent to `p`. -/
noncomputable def around : Plaq k → Finset (Plaq k)
  | .hor x z => Finset.univ.biUnion fun i ↦ flatFour x i z ∪ flatFour (x - dir i) i z
  | .ver x i z => (flatFour x i z ∪ flatFour x i (z + 1)) ∪
      Finset.univ.biUnion fun j ↦ uprightFour x i j z ∪ uprightFour (x - dir j) i j z

theorem mem_around {p q : Plaq k} (h : Adjacent p q) : q ∈ around p := by
  rcases h with ⟨x, i, z, hp, hq⟩ | ⟨x, i, j, z, _, hp, hq⟩
  · have hq' := mem_flatFour.2 hq
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hq'⟩
    · have h₁ : q ∈ flatFour (x + dir i - dir i) i z := by
        rw [add_sub_cancel_right]
        exact hq'
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h₁⟩
    · have h₁ : q ∈ flatFour x i (z - 1 + 1) := by
        rw [sub_add_cancel]
        exact hq'
      exact Finset.mem_union_left _ (Finset.mem_union_right _ h₁)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq')
  · have hq' := mem_uprightFour.2 hq
    have hq'' := mem_uprightFour.2 (uprightEdge_comm hq)
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hq'⟩)
    · have h₁ : q ∈ uprightFour (x + dir i - dir i) j i z := by
        rw [add_sub_cancel_right]
        exact hq''
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h₁⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hq''⟩)
    · have h₁ : q ∈ uprightFour (x + dir j - dir j) i j z := by
        rw [add_sub_cancel_right]
        exact hq'
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_union_right _ h₁⟩)

theorem card_flatFour_le (x : Cell k) (i : Fin k) (z : ℤ) : (flatFour x i z).card ≤ 4 := by
  unfold flatFour
  exact Finset.card_le_four

theorem card_uprightFour_le (x : Cell k) (i j : Fin k) (z : ℤ) :
    (uprightFour x i j z).card ≤ 4 := by
  unfold uprightFour
  exact Finset.card_le_four

theorem card_around_le (p : Plaq k) : (around p).card ≤ 8 * k + 8 := by
  have h₁ : ∀ s t : Finset (Plaq k), s.card ≤ 4 → t.card ≤ 4 → (s ∪ t).card ≤ 8 :=
    fun s t hs ht ↦ (Finset.card_union_le s t).trans (Nat.add_le_add hs ht)
  have h₂ : ∀ t : Fin k → Finset (Plaq k), (∀ i, (t i).card ≤ 8) →
      (Finset.univ.biUnion t).card ≤ 8 * k := by
    intro t ht
    refine (Finset.card_biUnion_le_card_mul _ _ 8 fun i _ ↦ ht i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  cases p with
  | hor x z =>
    have h₃ := h₂ (fun i ↦ flatFour x i z ∪ flatFour (x - dir i) i z)
      fun _ ↦ h₁ _ _ (card_flatFour_le _ _ _) (card_flatFour_le _ _ _)
    exact h₃.trans (Nat.le_add_right _ _)
  | ver x i z =>
    have h₃ := h₁ (flatFour x i z) (flatFour x i (z + 1)) (card_flatFour_le _ _ _)
      (card_flatFour_le _ _ _)
    have h₄ := h₂ (fun j ↦ uprightFour x i j z ∪ uprightFour (x - dir j) i j z)
      fun _ ↦ h₁ _ _ (card_uprightFour_le _ _ _ _) (card_uprightFour_le _ _ _ _)
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add h₃ h₄)).trans (by omega)

end Around

/-! ## The core of a wall is connected -/

section Core

/-- The plaquettes over the cells near the bad pieces of `b` and over its bad faces. -/
def core (b : Cell k → Col) : Set (Plaq k) := {p | p ∈ surface b ∧ Over b p}

/-- A wall stays a wall if pieces are added that do not touch it. -/
theorem extend_wall {S w : Set (Piece k)} (hw : IsWall w w) (hS : w ⊆ S)
    (h : ∀ p ∈ S, ∀ v ∈ p.verts, v ∈ vset w → p ∈ w) : IsWall S w := by
  obtain ⟨p, hp, e⟩ := hw
  have h₁ : ∀ q, Relation.ReflTransGen (Linked S) p q → q ∈ w := by
    intro q hq
    induction hq with
    | refl => exact hp
    | tail _ h₂ ih =>
      obtain ⟨_, hr, v, hv, hv'⟩ := h₂
      exact h _ hr v hv' ⟨_, ih, hv⟩
  have h₂ : ∀ q, Relation.ReflTransGen (Linked w) p q → Relation.ReflTransGen (Linked S) p q := by
    intro q hq
    induction hq with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h₃ ih => exact ih.tail ⟨hS h₃.1, hS h₃.2.1, h₃.2.2⟩
  exact ⟨p, hS hp, Set.ext fun q ↦ ⟨fun hq ↦ h₂ q ((Set.ext_iff.1 e q).1 hq), h₁ q⟩⟩

variable {b : Cell k → Col}

/-- **The core of a connected wall has only one colour.** -/
theorem core_connected (hk : 2 ≤ k) (hw : IsWall (bad b) (bad b)) (hfin : (bad b).Finite)
    (hcol : ∀ x, IsColumn (b x)) (hb : IsInterface b) {χ : Plaq k → ZMod 2}
    (hχ : ∀ p ∈ core b, ∀ q ∈ core b, Adjacent p q → χ p = χ q) :
    ∀ p ∈ core b, ∀ q ∈ core b, χ p = χ q := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have P : Facts k := Decompose.facts
  obtain ⟨τ, hτ⟩ := exists_choice hcol
  obtain ⟨c, hc⟩ : ∃ c : Cell k → ZMod 2, ∀ x, c x = χ (.hor x (τ (b x))) := ⟨_, fun _ ↦ rfl⟩
  -- Far from the wall the colour may change anywhere.  We add the faces where it does.
  obtain ⟨S, hS⟩ : ∃ S : Set (Piece k),
      S = bad b ∪ {p | ∃ x i, p = .face x i ∧ c x ≠ c (x + dir i)} := ⟨_, rfl⟩
  have hcS : ∀ x i, Piece.face x i ∉ S → c x = c (x + dir i) := by
    intro x i hx
    by_contra h'
    refine hx ?_
    rw [hS]
    exact Or.inr ⟨x, i, rfl, h'⟩
  have hsub : bad b ⊆ S := by
    rw [hS]
    exact Set.subset_union_left
  have hwS : IsWall S (bad b) := by
    refine extend_wall hw hsub fun p hp v hv hvw ↦ ?_
    rw [hS] at hp
    rcases hp with hp | ⟨x, i, rfl, hne⟩
    · exact hp
    · by_contra hx
      have h₁ : x ∈ near (bad b) := ⟨v, hvw, (P.mem_face.1 hv).1⟩
      have h₂ : x + dir i ∈ near (bad b) := ⟨v, hvw, (P.mem_face.1 hv).2⟩
      have e : τ (b (x + dir i)) = τ (b x) := by rw [eq_of_notMem hx]
      refine hne ?_
      rw [hc, hc]
      exact hχ _ ⟨hτ x, h₁⟩ _ ⟨hτ (x + dir i), h₂⟩ (Or.inl ⟨x, i, τ (b x), Or.inl rfl,
        Or.inr (Or.inl (congrArg (Plaq.hor (x + dir i)) e))⟩)
  have hself : Fits b b 0 :=
    ⟨fun x _ ↦ funext fun z ↦ congrArg (b x) (sub_zero z).symm, fun _ hp _ _ _ ↦ hp⟩
  obtain ⟨s, hs⟩ := hself.colour_finite P hwS hfin rfl hb
    (fun p hp hp' q hq hq' had ↦ hχ p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ had) hcS
    (fun x z hz hr ↦ (congrArg (fun y ↦ χ (.hor x y)) (eq_choice hτ hz hr)).trans (hc x).symm)
  exact fun p hp q hq ↦ (hs p hp.1 hp.2).trans (hs q hq.1 hq.2).symm

/-- The core of a connected wall, as a finite set, is connected in the sense of `LinkedSets`. -/
theorem linked_core (hk : 2 ≤ k) (hw : IsWall (bad b) (bad b)) (hfin : (bad b).Finite)
    (hcol : ∀ x, IsColumn (b x)) (hb : IsInterface b) {A : Finset (Plaq k)}
    (hA : ∀ p, p ∈ A ↔ p ∈ core b) : LinkedSets.Linked around A := by
  intro B hB hne hne'
  by_contra hcon
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq⟩ := hne'
  have hq' := Finset.mem_sdiff.1 hq
  have h₁ : ∀ r r', r' ∈ core b → Adjacent r r' → r ∈ B → r' ∈ B := by
    intro r r' hr' had hrB
    by_contra hr'B
    exact hcon ⟨r', Finset.mem_sdiff.2 ⟨(hA r').2 hr', hr'B⟩, r, hrB,
      mem_around (adjacent_symm had)⟩
  have h₂ : (if p ∈ B then (1 : ZMod 2) else 0) = if q ∈ B then 1 else 0 :=
    core_connected hk hw hfin hcol hb (χ := fun r ↦ if r ∈ B then 1 else 0)
      (fun r hr r' hr' had ↦
        if_congr ⟨h₁ r r' hr' had, h₁ r' r hr (adjacent_symm had)⟩ rfl rfl)
      p ((hA p).1 (hB hp)) q ((hA q).1 hq'.1)
  rw [ite_eq_left hp, ite_eq_right hq'.2] at h₂
  exact absurd h₂ (by decide)

end Core

/-! ## The size of the core -/

section Size

/-- A cell next to all vertices of a piece. -/
def base : Piece k → Cell k
  | .cell x => x
  | .face x _ => x

theorem base_le {p : Piece k} {v : Cell k} (h : v ∈ p.verts) (j : Fin k) :
    base p j ≤ v j ∧ v j ≤ base p j + 1 := by
  cases p with
  | cell x =>
    have h' : ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := h
    exact h' j
  | face x i =>
    have h' : v i = x i + 1 ∧ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := h
    exact h'.2 j

/-- The `3 ^ k` cells around `y`. -/
noncomputable def block (y : Cell k) : Finset (Cell k) :=
  Fintype.piFinset fun j ↦ Finset.Icc (y j - 1) (y j + 1)

theorem card_block (y : Cell k) : (block y).card = 3 ^ k := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin k)), (Finset.Icc (y j - 1) (y j + 1)).card = 3 := by
    intro j _
    rw [Int.card_Icc]
    omega
  unfold block
  rw [Fintype.card_piFinset, Finset.prod_congr rfl h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem ncard_near_le {w : Set (Piece k)} (hw : w.Finite) :
    (near w).Finite ∧ (near w).ncard ≤ w.ncard * 3 ^ k := by
  have h : near w ⊆ ↑(hw.toFinset.biUnion fun p ↦ block (base p)) := by
    rintro x ⟨v, ⟨p, hp, hvp⟩, hvx⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p, hw.mem_toFinset.2 hp,
      Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_⟩)
    have h₁ := base_le hvp j
    have h₂ : x j ≤ v j ∧ v j ≤ x j + 1 := hvx j
    omega
  have h' := Finset.finite_toSet (hw.toFinset.biUnion fun p ↦ block (base p))
  refine ⟨h'.subset h, (Set.ncard_le_ncard h h').trans ?_⟩
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card w hw]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun _ _ ↦ (card_block _).le

/-- **The core of a wall is not much larger than the wall.** -/
theorem ncard_core_le {b : Cell k → Col} (hb : IsConfig 0 b) :
    (core b).Finite ∧ (core b).ncard ≤ (3 ^ k + 1) * size b := by
  have hB := Compose.finite_bad hb
  have hN := ncard_near_le hB
  obtain ⟨H, hH⟩ := exists_flat b
  have hfin : {q ∈ surface b | q.under ∈ bad b}.Finite :=
    (hB.biUnion fun p _ ↦ Compose.finite_fiber hb.column p).subset fun _ hq ↦
      Set.mem_biUnion hq.2 ⟨hq.1, rfl⟩
  have hsub : core b ⊆ {q ∈ surface b | q.under ∈ bad b} ∪
      (fun x ↦ Plaq.hor x (H x)) '' near (bad b) := by
    rintro p ⟨hp, hN⟩
    cases p with
    | hor x z =>
      by_cases hx : Regular (b x)
      · have h₁ : b x (z - 1) ≠ b x z := hp
        rw [hH x hx] at h₁
        exact Or.inr ⟨x, hN, congrArg (Plaq.hor x) (flat_change.1 h₁).symm⟩
      · exact Or.inl ⟨hp, hx⟩
    | ver x i z => exact Or.inl ⟨hp, hN⟩
  have hfin' := hfin.union (hN.1.image fun x ↦ Plaq.hor x (H x))
  refine ⟨hfin'.subset hsub, (Set.ncard_le_ncard hsub hfin').trans ?_⟩
  have h₁ := Set.ncard_union_le {q ∈ surface b | q.under ∈ bad b}
    ((fun x ↦ Plaq.hor x (H x)) '' near (bad b))
  have h₂ : ((fun x ↦ Plaq.hor x (H x)) '' near (bad b)).ncard ≤ (near (bad b)).ncard :=
    Set.ncard_image_le hN.1
  have h₃ : (bad b).ncard * 3 ^ k ≤ size b * 3 ^ k :=
    Nat.mul_le_mul_right _ (Compose.ncard_bad_le_size hb)
  have h₄ : (3 ^ k + 1) * size b = size b + size b * 3 ^ k := by ring
  have h₅ : {q ∈ surface b | q.under ∈ bad b}.ncard = size b := rfl
  rw [h₅] at h₁
  rw [h₄]
  exact h₁.trans (Nat.add_le_add_left (h₂.trans (hN.2.trans h₃)) _)

end Size

/-! ## The core determines the wall -/

section Determines

theorem agree_iff {p q r s : ℤ} (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hr : r = 0 ∨ r = 1)
    (hs : s = 0 ∨ s = 1) (h : p ≠ q ↔ r ≠ s) : p = r ↔ q = s := by
  omega

theorem eq_of_agree {p r s : ℤ} (hp : p = 0 ∨ p = 1) (hr : r = 0 ∨ r = 1) (hs : s = 0 ∨ s = 1)
    (h : p = r ↔ p = s) : r = s := by
  omega

/-- Near a finite wall, some column is that of the ground state. -/
theorem exists_top (hk : 2 ≤ k) {h : ℤ} {g : Cell k → Col} (hg : IsConfig (fun _ ↦ h) g)
    (hw : IsWall (bad g) (bad g)) (hfin : (bad g).Finite) :
    ∃ v ∈ near (bad g), g v = flat h := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have P : Facts k := Decompose.facts
  obtain ⟨f, hf⟩ : ∃ f : Cell k → Col, ∀ x, f x = g x - flat h :=
    ⟨fun x ↦ g x - flat h, fun _ ↦ rfl⟩
  have hq : ∀ x i, Piece.face x i ∉ bad g → f x = f (x + dir i) := by
    intro x i hx
    rw [hf, hf, eq_of_notMem hx]
  have hsupp : (Function.support f).Finite := by
    refine hg.finite.subset fun x hx ↦ ?_
    have hx' : f x ≠ 0 := hx
    change g x ≠ flat h
    intro e
    exact hx' (by rw [hf, e, sub_self])
  have hdiff : diff (part (bad g) f) = diff f := by
    rw [P.diff_part hw hfin hq]
    funext x i
    by_cases hx : Piece.face x i ∈ bad g
    · exact Decompose.cut_of_mem hx
    · rw [Decompose.cut_of_notMem hx]
      change (0 : Col) = f (x + dir i) - f x
      rw [← hq x i hx, sub_self]
  have he : part (bad g) f = f := P.eq_of_diff (P.part_finite hw hfin hq) hsupp hdiff
  refine ⟨top (bad g), P.top_near hw hfin, ?_⟩
  have h₁ : part (bad g) f (top (bad g)) = 0 := P.part_top hw hfin hq
  rw [he, hf] at h₁
  exact sub_eq_zero.1 h₁

/-- **Two connected walls with the same core are equal**, whatever the heights of their ground
states are. -/
theorem eq_of_core (hk : 2 ≤ k) {h h' : ℤ} {g g' : Cell k → Col} (hg : IsConfig (fun _ ↦ h) g)
    (hg' : IsConfig (fun _ ↦ h') g') (hw : IsWall (bad g) (bad g)) (hfin : (bad g).Finite)
    (hcore : core g = core g') : g = g' ∧ h = h' := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have P : Facts k := Decompose.facts
  have hver : ∀ x i z, g x z ≠ g (x + dir i) z ↔ g' x z ≠ g' (x + dir i) z := by
    intro x i z
    constructor
    · intro h₁
      have h₂ : Plaq.ver x i z ∈ surface g := h₁
      have h₃ : Plaq.ver x i z ∈ core g := ⟨h₂, face_mem_bad h₂⟩
      rw [hcore] at h₃
      exact h₃.1
    · intro h₁
      have h₂ : Plaq.ver x i z ∈ surface g' := h₁
      have h₃ : Plaq.ver x i z ∈ core g' := ⟨h₂, face_mem_bad h₂⟩
      rw [← hcore] at h₃
      exact h₃.1
  -- where the two agree is the same set of heights over all cells
  have hstep : ∀ x i z, g x z = g' x z ↔ g (x + dir i) z = g' (x + dir i) z := fun x i z ↦
    agree_iff ((hg.column x).zero_or_one z) ((hg.column (x + dir i)).zero_or_one z)
      ((hg'.column x).zero_or_one z) ((hg'.column (x + dir i)).zero_or_one z) (hver x i z)
  have hconst : ∀ x y z, g x z = g' x z ↔ g y z = g' y z := fun x y z ↦
    iff_of_eq (congrFun (P.const (f := fun (x : Cell k) (z : ℤ) ↦ g x z = g' x z)
      (fun x i ↦ funext fun z ↦ propext (hstep x i z)) x y) z)
  obtain ⟨x₀, hx₀⟩ := Decompose.exists_far (hg.finite.union hg'.finite)
  have e₀ : g x₀ = flat h := by
    by_contra e
    exact hx₀ (Or.inl e)
  have e₀' : g' x₀ = flat h' := by
    by_contra e
    exact hx₀ (Or.inr e)
  have hflat : ∀ x z, g x z = g' x z ↔ flat h z = flat h' z := by
    intro x z
    have h₁ := hconst x x₀ z
    rw [e₀, e₀'] at h₁
    exact h₁
  -- near the wall there is a column of the ground state
  obtain ⟨v, hv, hgv⟩ := exists_top hk hg hw hfin
  have hgv' : g' v = flat h' := by
    funext z
    have h₁ := hflat v z
    rw [hgv] at h₁
    exact eq_of_agree ((P.column_flat h).zero_or_one z) ((hg'.column v).zero_or_one z)
      ((P.column_flat h').zero_or_one z) h₁
  have hh : h = h' := by
    have h₁ : Plaq.hor v h ∈ core g := by
      refine ⟨?_, hv⟩
      change g v (h - 1) ≠ g v h
      rw [hgv]
      exact flat_change.2 rfl
    rw [hcore] at h₁
    have h₂ : g' v (h - 1) ≠ g' v h := h₁.1
    rw [hgv'] at h₂
    exact flat_change.1 h₂
  exact ⟨funext fun x ↦ funext fun z ↦ (hflat x z).2 (by rw [hh]), hh⟩

end Determines

/-! ## Counting -/

section Counting

/-- **At most `(3 * Δ) ^ M` connected sets with at most `M` vertices contain `v`.** -/
theorem card_upto_le {V : Type*} [DecidableEq V] {nb : V → Finset V} {Δ : ℕ}
    (hΔ : ∀ v, (nb v).card ≤ Δ) (hpos : 1 ≤ Δ) (v : V) (M : ℕ) (𝒜 : Finset (Finset V))
    (h𝒜 : ∀ A ∈ 𝒜, (v ∈ A ∧ LinkedSets.Linked nb A) ∧ A.card ≤ M) :
    (𝒜.card : ℝ) ≤ (3 * (Δ : ℝ)) ^ M := by
  classical
  have hD : (1 : ℝ) ≤ Δ := by exact_mod_cast hpos
  have hD0 : (0 : ℝ) < Δ := zero_lt_one.trans_le hD
  have h3 : (0 : ℝ) < 3 * Δ := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = (3 * (Δ : ℝ))⁻¹ := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by
    rw [hξ]
    exact inv_pos.2 h3
  have hξ1 : ξ ≤ 1 := by
    rw [hξ]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hxy : ξ * (1 + (Δ : ℝ)⁻¹) ^ Δ ≤ (Δ : ℝ)⁻¹ := by
    have h₁ : 1 + (Δ : ℝ)⁻¹ ≤ Real.exp ((Δ : ℝ)⁻¹) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ Δ
    rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hD0.ne'] at h₂
    refine (mul_le_mul_of_nonneg_left (h₂.trans Real.exp_one_lt_three.le) hξ0.le).trans
      (le_of_eq ?_)
    rw [hξ, mul_inv]
    ring
  have h₁ := LinkedSets.sum_linked_le hξ0.le (inv_nonneg.2 hD0.le) hxy hΔ (𝒜.biUnion id) v
  have h₂ : ∑ A ∈ 𝒜, ξ ^ A.card ≤ (Δ : ℝ)⁻¹ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_)
      fun _ _ _ ↦ pow_nonneg hξ0.le _) h₁
    exact Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem id hA), (h𝒜 A hA).1⟩
  have h₃ : (𝒜.card : ℝ) * ξ ^ M ≤ ∑ A ∈ 𝒜, ξ ^ A.card := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun A hA ↦
      pow_le_pow_of_le_one hξ0.le hξ1 (h𝒜 A hA).2
  have h₄ : (𝒜.card : ℝ) * ξ ^ M ≤ 1 := (h₃.trans h₂).trans (inv_le_one_of_one_le₀ hD)
  rw [hξ, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos h3 M)] at h₄
  exact h₄

/-- A vertical shift does not change the bad pieces. -/
theorem bad_shift (t : ℤ) (b : Cell k → Col) : bad (fun x ↦ shift t (b x)) = bad b := by
  ext p
  cases p with
  | cell x =>
    have h : Regular (shift t (b x)) ↔ Regular (b x) := Decompose.regular_shift t
    exact not_congr h
  | face x i =>
    have h : shift t (b x) = shift t (b (x + dir i)) ↔ b x = b (x + dir i) :=
      ⟨fun e ↦ Decompose.shift_injective t e, fun e ↦ congrArg (shift t) e⟩
    exact not_congr h

theorem over_congr {b b' : Cell k → Col} (h : bad b = bad b') {p : Plaq k} (hp : Over b p) :
    Over b' p := by
  cases p with
  | hor x z =>
    have h₁ : x ∈ near (bad b) := hp
    rw [h] at h₁
    exact h₁
  | ver x i z =>
    have h₁ : Piece.face x i ∈ bad b := hp
    rw [h] at h₁
    exact h₁

/-- **The number of standard walls.**  A finite set of standard walls that are connected interfaces,
all of size `m` and all near the cell `y`, has at most `(3 * (8 * k + 8)) ^ ((3 ^ k + 1) * m)`
elements. -/
theorem card_walls_le (hk : 2 ≤ k) (F : Finset (Cell k → Col)) (y : Cell k) (m : ℕ)
    (hF : ∀ b ∈ F, (IsStandard b ∧ IsInterface b) ∧ size b = m ∧ y ∈ near (bad b)) :
    (F.card : ℝ) ≤ (3 * ((8 * k + 8 : ℕ) : ℝ)) ^ ((3 ^ k + 1) * m) := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have P : Facts k := Decompose.facts
  -- the height of one plaquette over `y`
  have hheight : ∀ b : Cell k → Col, ∃ z : ℤ, b ∈ F → Plaq.hor y z ∈ surface b := by
    intro b
    by_cases hb : b ∈ F
    · obtain ⟨z, hz⟩ := ((hF b hb).1.1.config.column y).exists_change
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  choose z hz using hheight
  -- the walls, shifted so that this height is zero
  obtain ⟨g, hg⟩ : ∃ g : (Cell k → Col) → Cell k → Col, ∀ b x, g b x = shift (-z b) (b x) :=
    ⟨fun b x ↦ shift (-z b) (b x), fun _ _ ↦ rfl⟩
  have hbad : ∀ b, bad (g b) = bad b := by
    intro b
    have e : g b = fun x ↦ shift (-z b) (b x) := funext (hg b)
    rw [e]
    exact bad_shift _ b
  have hconf : ∀ b ∈ F, IsConfig (fun _ ↦ -z b) (g b) := by
    intro b hb
    have hc := (hF b hb).1.1.config
    refine ⟨fun x ↦ ?_, hc.finite.subset fun x hx ↦ ?_⟩
    · rw [hg]
      exact Decompose.column_shift _ (hc.column x)
    · have hx' : g b x ≠ flat (-z b) := hx
      change b x ≠ flat 0
      intro e
      refine hx' ?_
      rw [hg, e, P.shift_flat, zero_add]
  have hfits : ∀ b, Fits b (g b) (z b) := by
    intro b
    refine ⟨fun x _ ↦ ?_, fun _ hp _ _ _ ↦ ?_⟩
    · funext w
      rw [hg]
      change b x w = b x (w - z b - -z b)
      exact congrArg (b x) (by ring)
    · rw [hbad]
      exact hp
  have hint : ∀ b ∈ F, IsInterface (g b) := fun b hb ↦
    (hfits b).isInterface hk P (hF b hb).1.1.config.column (hF b hb).1.2
  have hbf : ∀ b ∈ F, (bad (g b)).Finite := by
    intro b hb
    rw [hbad]
    exact Compose.finite_bad (hF b hb).1.1.config
  have hwall : ∀ b ∈ F, IsWall (bad (g b)) (bad (g b)) := by
    intro b hb
    rw [hbad]
    exact (hF b hb).1.1.wall
  -- their cores
  have hsub : ∀ b, core (g b) ⊆ lift (-z b) '' core b := by
    rintro b p ⟨hp, hN⟩
    exact ⟨lift (z b) p, ⟨((hfits b).lift_mem P hN).2 hp,
      over_lift _ (over_congr (hbad b) hN)⟩, lift_neg_lift _ p⟩
  have hcard : ∀ b ∈ F, (core (g b)).Finite ∧ (core (g b)).ncard ≤ (3 ^ k + 1) * m := by
    intro b hb
    have h₁ := ncard_core_le (hF b hb).1.1.config
    have h₂ := h₁.1.image (lift (-z b))
    refine ⟨h₂.subset (hsub b),
      (Set.ncard_le_ncard (hsub b) h₂).trans ((Set.ncard_image_le h₁.1).trans ?_)⟩
    rw [← (hF b hb).2.1]
    exact h₁.2
  have hfinset : ∀ b, ∃ A : Finset (Plaq k), b ∈ F → ∀ p, p ∈ A ↔ p ∈ core (g b) := by
    intro b
    by_cases hb : b ∈ F
    · exact ⟨(hcard b hb).1.toFinset, fun _ _ ↦ Set.Finite.mem_toFinset _⟩
    · exact ⟨∅, fun h ↦ (hb h).elim⟩
  choose A hA using hfinset
  have hinj : Set.InjOn A (F : Set (Cell k → Col)) := by
    intro b hb b' hb' e
    have hb₁ := Finset.mem_coe.1 hb
    have hb₂ := Finset.mem_coe.1 hb'
    have hcore : core (g b) = core (g b') := by
      ext p
      rw [← hA b hb₁ p, e, hA b' hb₂ p]
    obtain ⟨h₁, h₂⟩ := eq_of_core hk (hconf b hb₁) (hconf b' hb₂) (hwall b hb₁) (hbf b hb₁) hcore
    funext x
    have h₃ := congrFun h₁ x
    rw [hg, hg, ← h₂] at h₃
    exact Decompose.shift_injective _ h₃
  rw [← Finset.card_image_of_injOn hinj]
  refine card_upto_le card_around_le (by omega) (Plaq.hor y 0) _ _ fun B hB ↦ ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
  have hN : Over (g b) (.hor y 0) := by
    change y ∈ near (bad (g b))
    rw [hbad]
    exact (hF b hb).2.2
  have h₁ : lift (z b) (Plaq.hor y 0) ∈ surface b := by
    change Plaq.hor y (0 + z b) ∈ surface b
    rw [zero_add]
    exact hz b hb
  have h₂ : Plaq.hor y 0 ∈ surface (g b) := ((hfits b).lift_mem P hN).1 h₁
  have hcoe : (A b : Set (Plaq k)) = core (g b) := Set.ext (hA b hb)
  refine ⟨⟨(hA b hb _).2 ⟨h₂, hN⟩, linked_core hk (hwall b hb) (hbf b hb) (hconf b hb).column
    (hint b hb) (hA b hb)⟩, ?_⟩
  rw [← Set.ncard_coe_finset, hcoe]
  exact (hcard b hb).2

/-- **The number of standard walls grows at most exponentially with their size.** -/
theorem exists_count (hk : 2 ≤ k) : ∃ c₀ : ℝ, 0 ≤ c₀ ∧
    ∀ (F : Finset (Cell k → Col)) (y : Cell k) (m : ℕ),
      (∀ b ∈ F, (IsStandard b ∧ IsInterface b) ∧ size b = m ∧ y ∈ near (bad b)) →
        (F.card : ℝ) ≤ Real.exp (c₀ * m) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 3 * ((8 * k + 8 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hD]
    push_cast
    linarith
  refine ⟨((3 ^ k + 1 : ℕ) : ℝ) * Real.log D,
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hD1), fun F y m hF ↦ ?_⟩
  refine (card_walls_le hk F y m hF).trans (le_of_eq ?_)
  have e : ((3 ^ k + 1 : ℕ) : ℝ) * Real.log D * m = (((3 ^ k + 1) * m : ℕ) : ℝ) * Real.log D := by
    push_cast
    ring
  rw [e, Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hD1), hD]

end Counting

end ColdIsing.Walls

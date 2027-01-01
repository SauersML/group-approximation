/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockData
public import ColdIsingBox.Stepped.Anchored

/-!
# The code of the base of a normal block

The plaquettes of the core of the base in a window around the block.  Each of them is joined inside
the window to one of boundedly many plaquettes next to the tails, and they fix the base.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s} {c₁ c₂ K R : ℤ}

/-- The neighbours of a plaquette. -/
noncomputable def nbP (p : Plaq 2) : Finset (Plaq 2) := (Walls.around p).filter (Adjacent p)

theorem mem_nbP {p q : Plaq 2} : q ∈ nbP p ↔ Adjacent p q := by
  unfold nbP
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Walls.mem_around h, h⟩⟩

theorem card_nbP (p : Plaq 2) : (nbP p).card ≤ 24 :=
  (card_filter_le _ _).trans (Walls.card_around_le p)

theorem nbP_symm (p q : Plaq 2) (h : q ∈ nbP p) : p ∈ nbP q :=
  mem_nbP.2 (adjacent_symm (mem_nbP.1 h))

/-- The times of adjacent plaquettes differ by at most two. -/
theorem ptime_adjacent {p q : Plaq 2} (h : Adjacent p q) :
    |ptime s p.under - ptime s q.under| ≤ 2 := by
  have sh : ∀ (x : Cell 2) (i : Fin 2),
      (tm s (x + dir i) = tm s x + 1 ∨ tm s (x + dir i) = tm s x - 1) := by
    intro x i
    fin_cases i
    · exact Or.inl (tm_add_dir_zero x)
    · exact Or.inr (tm_add_dir_one x)
  have fc : ∀ (x : Cell 2) (i : Fin 2),
      ptime s (.face x i) = tm s x - (if i = 0 then 0 else 1) := fun _ _ ↦ rfl
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by omega
  rcases h with ⟨x, i, z, hp, hq⟩ | ⟨x, i, j, z, ne, hp, hq⟩
  · have key : ∀ p ∈ flatEdge x i z, tm s x - 1 ≤ ptime s p.under ∧
        ptime s p.under ≤ tm s x + 1 := by
      intro p hp
      have u := sh x i
      rcases hp with rfl | rfl | rfl | rfl
      · change tm s x - 1 ≤ tm s x ∧ tm s x ≤ tm s x + 1
        omega
      · change tm s x - 1 ≤ tm s (x + dir i) ∧ tm s (x + dir i) ≤ tm s x + 1
        omega
      all_goals
        change tm s x - 1 ≤ ptime s (.face x i) ∧ ptime s (.face x i) ≤ tm s x + 1
        rw [fc]
        split_ifs <;> omega
    have a := key p hp
    have b := key q hq
    rw [abs_le]
    omega
  · have key : ∀ p ∈ uprightEdge x i j z, tm s x - 2 ≤ ptime s p.under ∧
        ptime s p.under ≤ tm s x := by
      intro p hp
      have z0 : tm s (x + dir 0) = tm s x + 1 := tm_add_dir_zero x
      have z1 : tm s (x + dir 1) = tm s x - 1 := tm_add_dir_one x
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
        first
          | exact absurd rfl ne
          | (rcases hp with rfl | rfl | rfl | rfl <;> simp only [Plaq.under, fc] <;>
              simp <;> omega)
    have a := key p hp
    have b := key q hq
    rw [abs_le]
    omega

/-- The plaquettes next to a tail, at the times in `I`. -/
noncomputable def side (s c : ℤ) (I : Finset ℤ) : Finset (Plaq 2) :=
  (I ×ˢ Icc (-3 : ℤ) 3 ×ˢ Icc (-2 : ℤ) 2).biUnion fun q ↦
    {.hor (tcell s q.1 (c + q.2.1)) q.2.2, .ver (tcell s q.1 (c + q.2.1)) 0 q.2.2,
      .ver (tcell s q.1 (c + q.2.1)) 1 q.2.2}

theorem card_side_le (s c : ℤ) (I : Finset ℤ) : (side s c I).card ≤ I.card * 105 := by
  unfold side
  refine (card_biUnion_le_card_mul _ _ 3 fun q _ ↦ card_le_three).trans_eq ?_
  rw [card_product, card_product, Int.card_Icc, Int.card_Icc]
  norm_num
  ring

theorem mem_side {c : ℤ} {I : Finset ℤ} {x : Cell 2} {z : ℤ} {q : Plaq 2}
    (t : tm s x ∈ I) (d : c - 3 ≤ x 1 ∧ x 1 ≤ c + 3) (h : -2 ≤ z ∧ z ≤ 2)
    (e : q = .hor x z ∨ q = .ver x 0 z ∨ q = .ver x 1 z) : q ∈ side s c I := by
  unfold side
  rw [mem_biUnion]
  refine ⟨(tm s x, x 1 - c, z), ?_, ?_⟩
  · rw [mem_product, mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨t, by dsimp only; omega, by dsimp only; omega⟩
  · dsimp only
    rw [show c + (x 1 - c) = x 1 by ring, ← eq_tcell]
    rcases e with rfl | rfl | rfl <;> simp

/-- The plaquettes which every code of a base starts from. -/
noncomputable def slabP (s c₁ c₂ : ℤ) (n : ℕ) : Finset (Plaq 2) :=
  side s c₁ (Icc (-12) (-2)) ∪ side s c₂ (Icc ((n : ℤ) + 2) ((n : ℤ) + 12))

theorem card_slabP_le (s c₁ c₂ : ℤ) (n : ℕ) : (slabP s c₁ c₂ n).card ≤ 2310 := by
  have a := card_side_le s c₁ (Icc (-12) (-2))
  have b := card_side_le s c₂ (Icc ((n : ℤ) + 2) ((n : ℤ) + 12))
  have c : (Icc (-12 : ℤ) (-2)).card = 11 := by rw [Int.card_Icc]; rfl
  have d : (Icc ((n : ℤ) + 2) ((n : ℤ) + 12)).card = 11 := by
    rw [Int.card_Icc]
    omega
  have e := card_union_le (side s c₁ (Icc (-12) (-2)))
    (side s c₂ (Icc ((n : ℤ) + 2) ((n : ℤ) + 12)))
  unfold slabP
  omega

/-- The code of the base: the plaquettes of its core from eight steps before the start to eight
steps after the end. -/
def InCode (B : Block r N₀ s) (p : Plaq 2) : Prop :=
  p ∈ Walls.core (rest B.b) ∧ -8 ≤ ptime s p.under ∧ ptime s p.under < B.n + 8

/-- The plaquettes which can be in the code. -/
noncomputable def codeBound (B : Block r N₀ s) : Finset (Plaq 2) :=
  (winP B (-16) (B.n + 16)).biUnion fun q ↦
    ((finite_fiber B.good.near.column q).toFinset ∪
      (Groups.cube (Walls.base q) 1).image fun x ↦
        Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0))

theorem finite_fiber_mem {q : Piece 2} {p : Plaq 2} :
    p ∈ (finite_fiber B.good.near.column q).toFinset ↔ p ∈ surface B.b ∧ p.under = q := by
  rw [Set.Finite.mem_toFinset]
  rfl

theorem near_base_cube {q : Piece 2} {x : Cell 2} (h : x ∈ near {q}) :
    x ∈ Groups.cube (Walls.base q) 1 := by
  obtain ⟨v, ⟨p, hp, hv⟩, hx⟩ := h
  rw [Set.mem_singleton_iff.1 hp] at hv
  rw [Groups.mem_cube, Groups.gap_le_iff]
  intro i
  have a := Walls.base_le hv i
  have b : x i ≤ v i ∧ v i ≤ x i + 1 := hx i
  omega

/-- The code is inside its bound. -/
theorem inCode_mem (h : B.Normal) (F : Frame B c₁ c₂ K R) {p : Plaq 2} (hp : InCode B p) :
    p ∈ codeBound B := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨⟨ps, ov⟩, l, u⟩ := hp
  obtain ⟨W, -, -, -⟩ := base_wall h F
  have sub : bad (rest B.b) ⊆ bad B.b := P.subset W
  unfold codeBound
  rw [mem_biUnion]
  cases p with
  | hor x z =>
    change x ∈ near (bad (rest B.b)) at ov
    change -8 ≤ tm s x at l
    change tm s x < B.n + 8 at u
    have e := near_base h F ov
    have ps' : Plaq.hor x z ∈ surface B.b := by
      change B.b x (z - 1) ≠ B.b x z
      rw [e]
      exact ps
    by_cases irr : Regular (B.b x)
    · obtain ⟨q, hq, hx⟩ := Groups.mem_near_iff.1 ov
      have t := ptime_near (s := s) hx
      refine ⟨q, mem_winP.2 ⟨sub hq, by omega, by omega⟩, mem_union_right _ ?_⟩
      refine mem_image.2 ⟨x, near_base_cube hx, ?_⟩
      have ex : ∃ z, Plaq.hor x z ∈ surface B.b := ⟨z, ps'⟩
      rw [dif_pos ex]
      have uniq : ∀ a, Plaq.hor x a ∈ surface B.b → ∀ b, Plaq.hor x b ∈ surface B.b → a = b := by
        obtain ⟨t, ht⟩ := irr
        have at_t : ∀ a, Plaq.hor x a ∈ surface B.b → a = t := by
          intro a ha
          change B.b x (a - 1) ≠ B.b x a at ha
          rw [ht] at ha
          unfold flat at ha
          by_contra c
          refine ha (if_congr ?_ rfl rfl)
          omega
        exact fun a ha b hb ↦ (at_t a ha).trans (at_t b hb).symm
      exact congrArg _ (uniq _ ex.choose_spec _ ps')
    · refine ⟨.cell x, mem_winP.2 ⟨irr, ?_, ?_⟩, mem_union_left _ (finite_fiber_mem.2 ⟨ps', rfl⟩)⟩
      · change -16 ≤ tm s x
        omega
      · change tm s x < B.n + 16
        omega
  | ver x i z =>
    change Piece.face x i ∈ bad (rest B.b) at ov
    change -8 ≤ ptime s (.face x i) at l
    change ptime s (.face x i) < B.n + 8 at u
    obtain ⟨n1, n2⟩ := P.near_face ov
    have ps' : Plaq.ver x i z ∈ surface B.b := by
      change B.b x z ≠ B.b (x + dir i) z
      rw [near_base h F n1, near_base h F n2]
      exact ps
    exact ⟨.face x i, mem_winP.2 ⟨sub ov, by omega, by omega⟩,
      mem_union_left _ (finite_fiber_mem.2 ⟨ps', rfl⟩)⟩

/-- The code as a finite set. -/
noncomputable def codeP (B : Block r N₀ s) : Finset (Plaq 2) := (codeBound B).filter (InCode B)

theorem mem_codeP (h : B.Normal) (F : Frame B c₁ c₂ K R) {p : Plaq 2} :
    p ∈ codeP B ↔ InCode B p := by
  unfold codeP
  rw [mem_filter]
  exact ⟨fun q ↦ q.2, fun q ↦ ⟨inCode_mem h F q, q⟩⟩

theorem card_codeP_le (B : Block r N₀ s) : ((codeP B).card : ℤ) ≤ 22 * (B.exc + B.n + 32) := by
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have each : ∀ q ∈ winP B (-16) (B.n + 16),
      (((finite_fiber B.good.near.column q).toFinset ∪
        (Groups.cube (Walls.base q) 1).image fun x ↦
          Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0)).card : ℤ) ≤
        (platesOver B.b q : ℤ) + 9 := by
    intro q _
    have a : (finite_fiber B.good.near.column q).toFinset.card = platesOver B.b q := by
      unfold platesOver
      rw [Set.ncard_eq_toFinset_card _ (finite_fiber B.good.near.column q)]
    have b : ((Groups.cube (Walls.base q) 1).image fun x ↦
        Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0)).card ≤ 9 := by
      refine card_image_le.trans ?_
      rw [Groups.card_cube]
      norm_num
    have c := card_union_le (finite_fiber B.good.near.column q).toFinset
      ((Groups.cube (Walls.base q) 1).image fun x ↦
        Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0))
    omega
  have total : ((codeP B).card : ℤ) ≤
      ∑ q ∈ winP B (-16) (B.n + 16), ((platesOver B.b q : ℤ) + 9) := by
    have a : (codeP B).card ≤ (codeBound B).card := card_filter_le _ _
    have b := card_biUnion_le (s := winP B (-16) (B.n + 16)) (t := fun q ↦
      ((finite_fiber B.good.near.column q).toFinset ∪
        (Groups.cube (Walls.base q) 1).image fun x ↦
          Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0)))
    have c : ((codeP B).card : ℤ) ≤ ∑ q ∈ winP B (-16) (B.n + 16),
        (((finite_fiber B.good.near.column q).toFinset ∪
          (Groups.cube (Walls.base q) 1).image fun x ↦
            Plaq.hor x (if h : ∃ z, Plaq.hor x z ∈ surface B.b then h.choose else 0)).card : ℤ) := by
      exact_mod_cast a.trans b
    exact c.trans (sum_le_sum each)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have p := sum_plates_winP (B := B) (a := -16) (b := B.n + 16) (by omega) (by omega)
  have q := card_winP (B := B) (a := -16) (b := B.n + 16) (by omega) (by omega)
  omega

set_option maxRecDepth 8000 in
/-- **Each plaquette of the code is joined inside it to the slab next to the tails.** -/
theorem codeP_anchored (h : B.Normal) (F : Frame B c₁ c₂ K R) :
    ∀ p ∈ codeP B, ∃ z ∈ slabP s c₁ c₂ B.n, z ∈ codeP B ∧
      Relation.ReflTransGen (Inside nbP (codeP B)) z p := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have fw := B.good.few
  obtain ⟨W, -, tl, tr⟩ := base_wall h F
  have sub : bad (rest B.b) ⊆ bad B.b := P.subset W
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have col : ∀ x, IsColumn (rest B.b x) := (P.config_rest ha fw).column
  have int : IsInterface (rest B.b) := ((isInterface_iff le_rfl P ha fw).1 B.good.interface).1
  have mem := fun p ↦ mem_codeP (p := p) h F
  -- a plaquette near the end of the window is in the slab
  have slab : ∀ p ∈ Walls.core (rest B.b),
      (-8 ≤ ptime s p.under ∧ ptime s p.under ≤ -6) ∨
        (B.n + 5 ≤ ptime s p.under ∧ ptime s p.under ≤ B.n + 7) → p ∈ slabP s c₁ c₂ B.n := by
    rintro p ⟨ps, ov⟩ t
    unfold slabP
    rw [mem_union]
    cases p with
    | hor x z =>
      change x ∈ near (bad (rest B.b)) at ov
      change (-8 ≤ tm s x ∧ tm s x ≤ -6) ∨ (B.n + 5 ≤ tm s x ∧ tm s x ≤ B.n + 7) at t
      have e := near_base h F ov
      have ps' : B.b x (z - 1) ≠ B.b x z := by
        rw [e]
        exact ps
      obtain ⟨q, hq, hx⟩ := Groups.mem_near_iff.1 ov
      have tq := ptime_near (s := s) hx
      have cube := near_base_cube hx
      rw [Groups.mem_cube, Groups.gap_le_iff] at cube
      have c1 := cube 1
      have height : ∀ c : ℤ, B.b x = flat (if c ≤ x 1 then 0 else 1) → -2 ≤ z ∧ z ≤ 2 := by
        intro c e
        rw [e] at ps'
        unfold flat at ps'
        by_contra n
        refine ps' (if_congr ?_ rfl rfl)
        split_ifs <;> omega
      rcases t with t | t
      · obtain ⟨m, -, rfl⟩ := left_piece F (sub hq) (by omega)
        have y : (Walls.base (lface c₁ m)) 1 = c₁ - 1 := rfl
        rw [y] at c1
        refine Or.inl (mem_side (Finset.mem_Icc.2 (by omega)) (by omega)
          (height c₁ (F.left x (by omega))) (Or.inl rfl))
      · obtain ⟨m, -, rfl⟩ := right_piece F (sub hq) (by omega)
        have y : (Walls.base (lface c₂ m)) 1 = c₂ - 1 := rfl
        rw [y] at c1
        refine Or.inr (mem_side (Finset.mem_Icc.2 (by omega)) (by omega)
          (height c₂ (F.right x (by omega))) (Or.inl rfl))
    | ver x i z =>
      change Piece.face x i ∈ bad (rest B.b) at ov
      change (-8 ≤ ptime s (.face x i) ∧ ptime s (.face x i) ≤ -6) ∨
        (B.n + 5 ≤ ptime s (.face x i) ∧ ptime s (.face x i) ≤ B.n + 7) at t
      obtain ⟨n1, n2⟩ := P.near_face ov
      have ps' : B.b x z ≠ B.b (x + dir i) z := by
        rw [near_base h F n1, near_base h F n2]
        exact ps
      have pt := abs_le.1 (abs_ptime_base (s := s) (.face x i))
      change -1 ≤ tm s x - ptime s (.face x i) ∧ tm s x - ptime s (.face x i) ≤ 1 at pt
      have dir01 : i = 0 ∨ i = 1 := by omega
      have e : Plaq.ver x i z = .hor x z ∨ Plaq.ver x i z = .ver x 0 z ∨
          Plaq.ver x i z = .ver x 1 z := by
        rcases dir01 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have height : ∀ c y : ℤ, B.b x = flat (if c ≤ x 1 then 0 else 1) →
          B.b (x + dir i) = flat (if c ≤ y then 0 else 1) → -2 ≤ z ∧ z ≤ 2 := by
        intro c y e1 e2
        rw [e1, e2] at ps'
        unfold flat at ps'
        by_contra n
        refine ps' (if_congr ?_ rfl rfl)
        split_ifs <;> omega
      have step : tm s (x + dir i) = tm s x + 1 ∨ tm s (x + dir i) = tm s x - 1 := by
        rcases dir01 with rfl | rfl
        · exact Or.inl (tm_add_dir_zero x)
        · exact Or.inr (tm_add_dir_one x)
      rcases t with t | t
      · obtain ⟨m, -, q⟩ := left_piece F (sub ov) (by omega)
        have y : x 1 = c₁ - 1 := by
          unfold lface at q
          injection q with q
          rw [q]
          rfl
        refine Or.inl (mem_side (Finset.mem_Icc.2 (by omega)) (by omega)
          (height c₁ _ (F.left x (by omega)) (F.left _ (by omega))) e)
      · obtain ⟨m, -, q⟩ := right_piece F (sub ov) (by omega)
        have y : x 1 = c₂ - 1 := by
          unfold lface at q
          injection q with q
          rw [q]
          rfl
        refine Or.inr (mem_side (Finset.mem_Icc.2 (by omega)) (by omega)
          (height c₂ _ (F.right x (by omega)) (F.right _ (by omega))) e)
  intro p₀ hp₀
  by_contra no
  have inside_symm : ∀ a b, a ∈ codeP B → Relation.ReflTransGen (Inside nbP (codeP B)) a b →
      Relation.ReflTransGen (Inside nbP (codeP B)) b a ∧ b ∈ codeP B := by
    intro a b am path
    induction path with
    | refl => exact ⟨.refl, am⟩
    | tail _ l ih => exact ⟨.head ⟨nbP_symm _ _ l.1, ih.2⟩ ih.1, l.2⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Plaq 2 → ZMod 2, ∀ q, χ q =
      if Relation.ReflTransGen (Inside nbP (codeP B)) p₀ q then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  have step : ∀ a ∈ Walls.core (rest B.b), ∀ b ∈ Walls.core (rest B.b), Adjacent a b →
      Relation.ReflTransGen (Inside nbP (codeP B)) p₀ a →
        Relation.ReflTransGen (Inside nbP (codeP B)) p₀ b := by
    intro a ac b bc adj path
    obtain ⟨back, am⟩ := inside_symm _ _ hp₀ path
    have a' := (mem a).1 am
    by_cases bm : b ∈ codeP B
    · exact path.tail ⟨mem_nbP.2 adj, bm⟩
    exfalso
    have t := abs_le.1 (ptime_adjacent (s := s) adj)
    have out : ¬(-8 ≤ ptime s b.under ∧ ptime s b.under < B.n + 8) :=
      fun q ↦ bm ((mem b).2 ⟨bc, q⟩)
    have := a'.2
    exact no ⟨a, slab a ac (by omega), am, back⟩
  have same : ∀ a ∈ Walls.core (rest B.b), ∀ b ∈ Walls.core (rest B.b), Adjacent a b → χ a = χ b := by
    intro a ac b bc adj
    rw [hχ, hχ]
    exact if_congr ⟨step a ac b bc adj, step b bc a ac (adjacent_symm adj)⟩ rfl rfl
  -- a plaquette of the left tail, far before the start
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = c₁ + s - 20 := ⟨_, rfl⟩
  have tmm : tm s ![m, c₁ - 1] = -19 := by
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have far : Piece.face ![m, c₁ - 1] 1 ∈ bad (rest B.b) := tl m (by omega)
  have farc : Plaq.ver ![m, c₁ - 1] 1 0 ∈ Walls.core (rest B.b) := by
    obtain ⟨n1, n2⟩ := P.near_face far
    refine ⟨?_, far⟩
    change rest B.b ![m, c₁ - 1] 0 ≠ rest B.b (![m, c₁ - 1] + dir 1) 0
    rw [← near_base h F n1, ← near_base h F n2]
    have t1 : tm s (![m, c₁ - 1] + dir 1) = -20 := by
      rw [tm_add_dir_one, tmm]
      rfl
    rw [F.left _ (by omega), F.left _ (by omega), pair_add_dir_one, sub_add_cancel]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have a : ¬c₁ ≤ c₁ - 1 := by omega
    simp [a, flat]
  have p₀c : p₀ ∈ Walls.core (rest B.b) := ((mem p₀).1 hp₀).1
  have wall := isWall_rest h far
  have eq := core_connected' wall col int same p₀ p₀c _ farc
  rw [hχ, hχ, if_pos Relation.ReflTransGen.refl] at eq
  have notin : Plaq.ver ![m, c₁ - 1] 1 0 ∉ codeP B := by
    intro c
    have t := ((mem _).1 c).2.1
    change -8 ≤ tm s ![m, c₁ - 1] - 1 at t
    omega
  have nr : ¬Relation.ReflTransGen (Inside nbP (codeP B)) p₀ (.ver ![m, c₁ - 1] 1 0) :=
    fun q ↦ notin (inside_symm _ _ hp₀ q).2
  rw [if_neg nr] at eq
  exact one_ne_zero eq

end ColdIsing.Stepped

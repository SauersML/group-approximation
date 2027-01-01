/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BaseCode
public import ColdIsingBox.Stepped.CellCode
public import ColdIsingBox.Stepped.CodeCount

/-!
# The number of normal blocks

Lemma L11 of `DESIGN-P7.md` without decorations: the normal blocks with a given start, whose
excess and duration are at most `E`, are at most `exp (c (E + 1))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B B' : Block r N₀ s} {c₁ c₂ K R c₁' c₂' K' R' : ℤ}

/-- A wall has a plate over each of its bad pieces, so the base cell of that piece is loaded. -/
theorem plaqs_base {b : Cell 2 → Col} (hc : ∀ x, IsColumn (b x)) {p : Piece 2} (hp : p ∈ bad b) :
    Groups.plaqs b (Walls.base p) ≠ 0 := by
  have m : p ∈ badAround b (Walls.base p) := mem_badAround.2 ⟨hp, base_near p⟩
  have one : 1 ≤ platesOver b p := by
    cases p with
    | cell x =>
      have irr : ¬Regular (b x) := hp
      have := three_le_jumps (hc x) irr
      rw [over_cell]
      omega
    | face x i => exact one_le_over hc hp
  rw [plaqs_eq_sum' hc]
  have le := single_le_sum (f := platesOver b) (fun _ _ ↦ Nat.zero_le _) m
  omega

/-- The frames of two blocks with the same ends agree. -/
theorem frame_eq (F : Frame B c₁ c₂ K R) (F' : Frame B' c₁' c₂' K' R') (h : B.Normal)
    (h' : B'.Normal) (en : B.n = B'.n) (eu : B.u = B'.u) (ev : B.v = B'.v) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  have flat_inj : ∀ a b : ℤ, flat a = flat b → a = b := by
    intro a b e
    by_contra ne
    have h1 := congrFun e (min a b)
    unfold flat at h1
    rcases lt_or_gt_of_ne ne with c | c
    · rw [min_eq_left c.le, if_neg (lt_irrefl _), if_pos c] at h1
      exact zero_ne_one h1
    · rw [min_eq_right c.le, if_pos c, if_neg (lt_irrefl _)] at h1
      exact one_ne_zero h1
  have step : ∀ a b : ℤ, (∀ y : ℤ, flat (if a ≤ y then 0 else 1) =
      flat (if b ≤ y then 0 else 1)) → a = b := by
    intro a b q
    have h1 := flat_inj _ _ (q a)
    have h2 := flat_inj _ _ (q b)
    rw [if_pos le_rfl] at h1 h2
    split_ifs at h1 h2 <;> omega
  constructor
  · refine step _ _ fun y ↦ ?_
    have t : tm s (tcell s 0 y) = 0 := tm_tcell 0 y
    have a := F.left (tcell s 0 y) t.le
    have b := F'.left (tcell s 0 y) t.le
    rw [h.left _ t.le, eu] at a
    rw [h'.left _ t.le] at b
    exact a.symm.trans b
  · refine step _ _ fun y ↦ ?_
    have t : tm s (tcell s B.n y) = B.n := tm_tcell _ y
    have a := F.right (tcell s B.n y) t.ge
    have b := F'.right (tcell s B.n y) (by rw [t, en])
    rw [h.right _ t.ge, en, ev] at a
    rw [h'.right _ (by rw [t, en])] at b
    exact a.symm.trans b

/-- **The base of a normal block is fixed by its ends and its code.** -/
theorem rest_eq (h : B.Normal) (h' : B'.Normal) (en : B.n = B'.n) (eu : B.u = B'.u)
    (ev : B.v = B'.v) (code : codeP B = codeP B') : rest B.b = rest B'.b := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨c₁, c₂, K, R, F⟩ := exists_frame h
  obtain ⟨c₁', c₂', K', R', F'⟩ := exists_frame h'
  obtain ⟨rfl, rfl⟩ := frame_eq F F' h h' en eu ev
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have cols : ∀ C : Block r N₀ s, ∀ x z, rest C.b x z = 0 ∨ rest C.b x z = 1 := by
    intro C x z
    have ha : IsConfig (diagH s C.σ) C.b := ⟨C.good.near.column, C.good.near.finite⟩
    exact ((P.config_rest ha C.good.few).column x).zero_or_one z
  have tails : ∀ x, tm s x ≤ 0 ∨ (B.n : ℤ) ≤ tm s x → B.b x = B'.b x := by
    rintro x (c | c)
    · rw [h.left x c, h'.left x c, eu]
    · rw [h.right x c, h'.right x (by omega), en, ev]
  -- one direction of the plaquettes
  have one : ∀ (C C' : Block r N₀ s), C.Normal → C'.Normal → Frame C c₁ c₂ K R →
      Frame C' c₁ c₂ K' R' ∨ Frame C' c₁ c₂ K R → C'.n = C.n → codeP C = codeP C' →
      (∀ x, tm s x ≤ 0 ∨ (C.n : ℤ) ≤ tm s x → C.b x = C'.b x) →
      ∀ x i z, rest C.b x z ≠ rest C.b (x + dir i) z →
        rest C'.b x z ≠ rest C'.b (x + dir i) z := by
    intro C C' hC hC' FC FC'' en' code' tails' x i z ne
    obtain ⟨K2, R2, FC'⟩ : ∃ K2 R2, Frame C' c₁ c₂ K2 R2 := by
      rcases FC'' with q | q
      · exact ⟨_, _, q⟩
      · exact ⟨_, _, q⟩
    have fc : Piece.face x i ∈ bad (rest C.b) := fun e ↦ ne (congrFun e z)
    obtain ⟨W, -, -, -⟩ := base_wall hC FC
    have sub : bad (rest C.b) ⊆ bad C.b := P.subset W
    by_cases win : -8 ≤ ptime s (.face x i) ∧ ptime s (.face x i) < C.n + 8
    · have m : Plaq.ver x i z ∈ codeP C := (mem_codeP hC FC).2 ⟨⟨ne, fc⟩, win⟩
      rw [code'] at m
      exact ((mem_codeP hC' FC').1 m).1.1
    obtain ⟨-, -, tl, tr⟩ := base_wall hC' FC'
    obtain ⟨n1, n2⟩ := P.near_face fc
    have same : ∀ y, y ∈ near (bad (rest C.b)) → y ∈ near (bad (rest C'.b)) → C.b y = C'.b y →
        rest C.b y = rest C'.b y := fun y a b e ↦ by
      rw [← near_base hC FC a, ← near_base hC' FC' b, e]
    have finish : Piece.face x i ∈ bad (rest C'.b) → (tm s x ≤ 0 ∨ (C.n : ℤ) ≤ tm s x) →
        (tm s (x + dir i) ≤ 0 ∨ (C.n : ℤ) ≤ tm s (x + dir i)) →
        rest C'.b x z ≠ rest C'.b (x + dir i) z := by
      intro fc' t1 t2
      obtain ⟨m1, m2⟩ := P.near_face fc'
      rw [← same x n1 m1 (tails' x t1), ← same _ n2 m2 (tails' _ t2)]
      exact ne
    have pt := abs_le.1 (abs_ptime_base (s := s) (.face x i))
    change -1 ≤ tm s x - ptime s (.face x i) ∧ tm s x - ptime s (.face x i) ≤ 1 at pt
    have step : tm s (x + dir i) = tm s x + 1 ∨ tm s (x + dir i) = tm s x - 1 := by
      have two : i = 0 ∨ i = 1 := by omega
      rcases two with rfl | rfl
      · exact Or.inl (tm_add_dir_zero x)
      · exact Or.inr (tm_add_dir_one x)
    have n0 : (0 : ℤ) ≤ C.n := Nat.cast_nonneg _
    rcases (by omega : ptime s (.face x i) < -8 ∨ (C.n : ℤ) + 8 ≤ ptime s (.face x i))
      with t | t
    · obtain ⟨m, hm, e⟩ := left_piece FC (sub fc) (by omega)
      exact finish (e ▸ tl m hm) (Or.inl (by omega)) (Or.inl (by omega))
    · obtain ⟨m, hm, e⟩ := right_piece FC (sub fc) (by omega)
      exact finish (e ▸ tr m (by rw [en']; exact hm)) (Or.inr (by omega)) (Or.inr (by omega))
  have ver : ∀ x i z, rest B.b x z ≠ rest B.b (x + dir i) z ↔
      rest B'.b x z ≠ rest B'.b (x + dir i) z := fun x i z ↦
    ⟨one B B' h h' F (Or.inl F') en.symm code tails x i z,
      one B' B h' h F' (Or.inr F) en code.symm
        (fun y c ↦ (tails y (by rw [en]; exact c)).symm) x i z⟩
  -- one column
  obtain ⟨W, -, tl, -⟩ := base_wall h F
  obtain ⟨-, -, tl', -⟩ := base_wall h' F'
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Cell 2, x₀ = ![c₁ + s - 20, c₁ - 1] := ⟨_, rfl⟩
  have t0 : tm s x₀ ≤ 0 := by
    rw [hx₀]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have far : Piece.face x₀ 1 ∈ bad (rest B.b) := by
    rw [hx₀]
    exact tl _ (by omega)
  have far' : Piece.face x₀ 1 ∈ bad (rest B'.b) := by
    rw [hx₀]
    exact tl' _ (by omega)
  have col : rest B.b x₀ = rest B'.b x₀ := by
    rw [← near_base h F (P.near_face far).1, ← near_base h' F' (P.near_face far').1,
      tails x₀ (Or.inl t0)]
  exact eq_of_ver (cols B) (cols B') ver col

/-- The loads of the cells around a block add up to at most a linear amount. -/
theorem sum_loaded_le {E : ℕ} (hE : B.exc + B.n ≤ E) :
    ∑ u ∈ loaded B E, Groups.plaqs B.b u ≤ 18 * (9 * E + 332) := by
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have hw0 : halfWin E = 4 * E + 150 := rfl
  obtain ⟨T, hT⟩ : ∃ T, T = halfWin E + 16 := ⟨_, rfl⟩
  have around : ∀ u ∈ loaded B E, badAround B.b u ⊆
      (winP B (-T) (B.n + T)).filter fun q ↦ u ∈ near {q} := by
    intro u hu q hq
    obtain ⟨-, p, hp, hn⟩ := mem_loaded.1 hu
    rw [mem_badAround] at hq
    have a := ptime_near (s := s) hn
    have b := ptime_near (s := s) hq.2
    have c := mem_winP.1 hp
    exact mem_filter.2 ⟨mem_winP.2 ⟨hq.1, by omega, by omega⟩, hq.2⟩
  have swap : ∑ u ∈ loaded B E, Groups.plaqs B.b u ≤
      9 * ∑ q ∈ winP B (-T) (B.n + T), platesOver B.b q := by
    have a : ∀ u ∈ loaded B E, Groups.plaqs B.b u ≤
        ∑ q ∈ winP B (-T) (B.n + T), if u ∈ near {q} then platesOver B.b q else 0 := by
      intro u hu
      rw [plaqs_eq_sum B.good.near, ← sum_filter]
      exact sum_le_sum_of_subset (around u hu)
    refine (sum_le_sum a).trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have sub : (loaded B E).filter (fun u ↦ u ∈ near {q}) ⊆ Groups.cube (Walls.base q) 1 :=
      fun u hu ↦ near_base_cube (mem_filter.1 hu).2
    refine (card_le_card sub).trans ?_
    rw [Groups.card_cube]
    norm_num
  have plates := sum_plates_winP (B := B) (a := -T) (b := B.n + T) (by omega) (by omega)
  have last : ∑ q ∈ winP B (-T) (B.n + T), platesOver B.b q ≤ 2 * (9 * E + 332) := by
    have : ∑ q ∈ winP B (-T) (B.n + T), (platesOver B.b q : ℤ) ≤ 2 * (9 * E + 332) := by
      omega
    exact_mod_cast this
  omega

/-- The number of cells around a block is linear in the excess and the duration. -/
theorem card_cellsU_le {E : ℕ} (hE : B.exc + B.n ≤ E) :
    (cellsU B E).card ≤ 882 * (9 * E + 332) := by
  have square : ∀ u ∈ loaded B E, (Groups.cube u (rad B u)).card ≤ 49 * Groups.plaqs B.b u := by
    intro u hu
    have pos : 1 ≤ Groups.plaqs B.b u := Nat.one_le_iff_ne_zero.2 (mem_loaded.1 hu).1
    have a := Nat.sqrt_le_self (Groups.plaqs B.b u)
    have b := Nat.sqrt_le' (Groups.plaqs B.b u)
    rw [Groups.card_cube]
    unfold rad
    nlinarith
  have total : (cellsU B E).card ≤ ∑ u ∈ loaded B E, 49 * Groups.plaqs B.b u :=
    card_biUnion_le.trans (sum_le_sum square)
  rw [← mul_sum] at total
  have := sum_loaded_le hE
  omega

/-- The cells around a block are joined to the slab. -/
theorem cellsU_anchored (h : B.Normal) (F : Frame B c₁ c₂ K R) {E : ℕ}
    (hE : B.exc + B.n ≤ E) :
    ∀ x ∈ cellsU B E, ∃ z ∈ slabC s c₁ c₂ B.n E, z ∈ cellsU B E ∧
      Relation.ReflTransGen (Inside nbC (cellsU B E)) z x := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  intro x hx
  unfold cellsU at hx
  obtain ⟨u, hu, xu⟩ := mem_biUnion.1 hx
  obtain ⟨-, q, hq, hn⟩ := mem_loaded.1 hu
  have bq := (mem_winP.1 hq).1
  have jq : Joined B E c₁ c₂ (Walls.base q) := by
    obtain ⟨w, hw, qw⟩ := P.exists_wall bq
    by_cases fin : w.Finite
    · have wm : w ∈ finWalls B.b := (P.mem_finWalls fw).2 ⟨hw, fin⟩
      have e : bad (single B.b w) = w := P.bad_single ha hw fin
      have column : ∀ y, IsColumn (single B.b w y) := by
        have m : single B.b w ∈ family B.b := by
          unfold family
          exact mem_image_of_mem _ wm
        exact ((isFamily_family P ha fw).standard _ m).config.column
      exact joined_finite h F hE wm _ (plaqs_base column (e.symm ▸ qw))
    · have m := (P.wall_rest ha fw).2 ⟨hw, fin⟩
      exact joined_rest h F (P.subset m qw) hq
  have ju : Joined B E c₁ c₂ u :=
    joined_of_close jq (base_loaded hq) hu fun i ↦ by
      rw [abs_sub_comm]
      exact (abs_near_base hn i).trans (by omega)
  exact joined_trans ju (inside_square (square_sub_cellsU hu) xu)

/-- The plates over a piece of a finite wall are those of its standard wall. -/
theorem plates_single {w : Set (Piece 2)} (hw : IsWall (bad B.b) w) (fin : w.Finite)
    {p : Piece 2} (hp : p ∈ w) : platesOver (single B.b w) p = platesOver B.b p := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have fit := fits_single P ha hw fin
  have e : bad (single B.b w) = w := P.bad_single ha hw fin
  have pb : p ∈ bad (single B.b w) := e.symm ▸ hp
  have over : ∀ q : Plaq 2, q.under = p → Over (single B.b w) q := by
    intro q hq
    cases q with
    | hor x z =>
      subst hq
      exact P.near_cell pb
    | ver x i z =>
      subst hq
      exact pb
  have under : ∀ (t : ℤ) (q : Plaq 2), (Walls.lift t q).under = q.under := by
    intro t q
    cases q <;> rfl
  have img : {q ∈ surface B.b | q.under = p} =
      Walls.lift (level B.b w) '' {q ∈ surface (single B.b w) | q.under = p} := by
    ext q
    constructor
    · rintro ⟨hq, hu⟩
      obtain ⟨q', e'⟩ : ∃ q', Walls.lift (level B.b w) q' = q :=
        ⟨_, by rw [← neg_neg (level B.b w)]; simpa using lift_neg_lift (-level B.b w) q⟩
      have hu' : q'.under = p := by rwa [← e', under] at hu
      exact ⟨q', ⟨(fit.lift_mem P (over q' hu')).1 (e' ▸ hq), hu'⟩, e'⟩
    · rintro ⟨q', ⟨hq, hu⟩, rfl⟩
      exact ⟨(fit.lift_mem P (over q' hu)).2 hq, (under _ _).trans hu⟩
  have inj : Function.Injective (Walls.lift (k := 2) (level B.b w)) :=
    Function.LeftInverse.injective (g := Walls.lift (-level B.b w))
      fun q ↦ by simpa using lift_neg_lift (-level B.b w) q
  unfold platesOver
  rw [img, Set.ncard_image_of_injective _ inj]

/-- The standard walls of a block are small. -/
theorem sum_size_le : ((∑ b ∈ family B.b, Walls.size b : ℕ) : ℤ) ≤ 2 * (B.exc + B.n) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  obtain ⟨f, hf⟩ : ∃ f : Set (Piece 2) → Finset (Piece 2),
      ∀ w, f w = (winP B 0 B.n).filter (· ∈ w) := ⟨_, fun _ ↦ rfl⟩
  have each : ∀ w ∈ finWalls B.b, Walls.size (single B.b w) = ∑ p ∈ f w, platesOver B.b p := by
    intro w hw
    have hw' := (P.mem_finWalls fw).1 hw
    have e : bad (single B.b w) = w := P.bad_single ha hw'.1 hw'.2
    have column : ∀ y, IsColumn (single B.b w y) := by
      have m : single B.b w ∈ family B.b := by
        unfold family
        exact mem_image_of_mem _ hw
      exact ((isFamily_family P ha fw).standard _ m).config.column
    have set : {q ∈ surface (single B.b w) | q.under ∈ bad (single B.b w)} =
        {q ∈ surface (single B.b w) | q.under ∈ f w} := by
      ext q
      refine and_congr_right fun _ ↦ ?_
      rw [e, hf, mem_filter]
      exact ⟨fun a ↦ ⟨finite_window hw'.1 hw'.2 a, a⟩, fun a ↦ a.2⟩
    unfold Walls.size
    rw [set, ncard_eq_sum_over column]
    refine sum_congr rfl fun p hp ↦ plates_single hw'.1 hw'.2 ?_
    rw [hf, mem_filter] at hp
    exact hp.2
  have disj : ((finWalls B.b : Finset (Set (Piece 2))) : Set (Set (Piece 2))).PairwiseDisjoint
      f := by
    intro w hw w' hw' ne
    change Disjoint (f w) (f w')
    rw [disjoint_left]
    intro p hp hp'
    rw [hf, mem_filter] at hp hp'
    have a := (P.mem_finWalls fw).1 hw
    have b := (P.mem_finWalls fw).1 hw'
    have v : Walls.base p ∈ near {p} := base_near p
    obtain ⟨z, ⟨q, hq, hz⟩, -⟩ := v
    rw [Set.mem_singleton_iff.1 hq] at hz
    exact Set.disjoint_left.1 (P.disjoint a.1 b.1 ne) ⟨p, hp.2, hz⟩ ⟨p, hp'.2, hz⟩
  have le : ∑ b ∈ family B.b, Walls.size b ≤ ∑ p ∈ winP B 0 B.n, platesOver B.b p := by
    have a : ∑ b ∈ family B.b, Walls.size b ≤ ∑ w ∈ finWalls B.b, Walls.size (single B.b w) := by
      unfold family
      exact sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
    rw [sum_congr rfl each, ← sum_biUnion disj] at a
    refine a.trans (sum_le_sum_of_subset fun p hp ↦ ?_)
    obtain ⟨w, -, hp⟩ := mem_biUnion.1 hp
    rw [hf] at hp
    exact (mem_filter.1 hp).1
  have plates := sum_plates_winP (B := B) (a := 0) (b := B.n) le_rfl le_rfl
  have cast : ((∑ b ∈ family B.b, Walls.size b : ℕ) : ℤ) ≤
      ∑ p ∈ winP B 0 B.n, (platesOver B.b p : ℤ) := by exact_mod_cast le
  omega

/-- The standard walls of a block have anchors in the cells around it. -/
theorem family_anchored {E : ℕ} :
    (∀ b ∈ family B.b, IsStandard b ∧ IsInterface b) ∧
      ∃ anc : (Cell 2 → Col) → Cell 2, Set.InjOn anc (family B.b) ∧
        ∀ b ∈ family B.b, anc b ∈ cellsU B E ∧ anc b ∈ near (bad b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have hw0 : halfWin E = 4 * E + 150 := rfl
  have int := ((isInterface_iff le_rfl P ha fw).1 B.good.interface).2
  have wall : ∀ b ∈ family B.b, ∃ w, IsWall (bad B.b) w ∧ w.Finite ∧ bad b = w := by
    intro b hb
    unfold family at hb
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    have hw' := (P.mem_finWalls fw).1 hw
    exact ⟨w, hw'.1, hw'.2, P.bad_single ha hw'.1 hw'.2⟩
  have same : ∀ b ∈ family B.b, b = single B.b (bad b) := by
    intro b hb
    unfold family at hb
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    have hw' := (P.mem_finWalls fw).1 hw
    rw [P.bad_single ha hw'.1 hw'.2]
  obtain ⟨anc, hanc⟩ : ∃ anc : (Cell 2 → Col) → Cell 2, ∀ b,
      (vset (bad b)).Nonempty → anc b ∈ vset (bad b) := by
    refine ⟨fun b ↦ if h : (vset (bad b)).Nonempty then h.choose else 0, fun b h ↦ ?_⟩
    simp only [dif_pos h]
    exact h.choose_spec
  have has : ∀ b ∈ family B.b, anc b ∈ vset (bad b) := by
    intro b hb
    obtain ⟨w, hw, -, e⟩ := wall b hb
    obtain ⟨p, hp⟩ := P.nonempty hw
    obtain ⟨z, ⟨q, hq, hz⟩, -⟩ := base_near p
    rw [Set.mem_singleton_iff.1 hq] at hz
    exact hanc b ⟨z, p, e.symm ▸ hp, hz⟩
  refine ⟨fun b hb ↦ ⟨(isFamily_family P ha fw).standard b hb, int b hb⟩, anc, ?_, ?_⟩
  · intro b hb b' hb' e
    obtain ⟨w, hw, -, eb⟩ := wall b hb
    obtain ⟨w', hw', -, eb'⟩ := wall b' hb'
    have a := has b hb
    have c := has b' hb'
    rw [eb] at a
    rw [eb', ← e] at c
    have ww : w = w' := by
      by_contra ne
      exact Set.disjoint_left.1 (P.disjoint hw hw' ne) a c
    rw [same b hb, same b' hb', eb, eb', ww]
  · intro b hb
    obtain ⟨w, hw, fin, eb⟩ := wall b hb
    have a := has b hb
    refine ⟨?_, ⟨_, a, fun i ↦ ⟨le_rfl, by omega⟩⟩⟩
    rw [eb] at a
    obtain ⟨p, hp, hv⟩ := a
    have m := mem_winP.1 (finite_window hw fin hp)
    have wp : p ∈ winP B (-halfWin E) (B.n + halfWin E) :=
      mem_winP.2 ⟨m.1, by omega, by omega⟩
    refine square_sub_cellsU (base_loaded wp) ?_
    rw [mem_square]
    intro i
    have q := Walls.base_le hv i
    have two : 2 ≤ rad B (Walls.base p) := Nat.le_add_left _ _
    omega

/-- **The number of normal blocks grows at most exponentially with excess and duration.** -/
theorem exists_card_blocks : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (r N₀ : ℕ) (s u₀ : ℤ) (E : ℕ) (𝔅 : Finset (Block r N₀ s)),
      (∀ B ∈ 𝔅, B.Normal ∧ B.u = u₀ ∧ B.exc + B.n ≤ E) →
        Set.InjOn (fun B : Block r N₀ s ↦ (B.n, B.v, B.b)) 𝔅 →
          (𝔅.card : ℝ) ≤ Real.exp (c * (E + 1)) := by
  obtain ⟨cf, cf0, families⟩ := exists_count_families
  obtain ⟨la, hla⟩ : ∃ la : ℝ, la = Real.log (4 * 24) := ⟨_, rfl⟩
  obtain ⟨lu, hlu⟩ : ∃ lu : ℝ, lu = Real.log (4 * 9) := ⟨_, rfl⟩
  have la0 : 0 ≤ la := hla ▸ Real.log_nonneg (by norm_num)
  have lu0 : 0 ≤ lu := hlu ▸ Real.log_nonneg (by norm_num)
  refine ⟨7 + la * (2310 * 705) + lu * (18 * (882 * 341 + 1)) + cf * (882 * 341 + 2),
    by positivity, fun r N₀ s u₀ E 𝔅 h inj ↦ ?_⟩
  have e0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  -- the keys
  obtain ⟨key, hkey⟩ : ∃ key : Block r N₀ s → ℕ × ℤ, ∀ B, key B = (B.n, B.v) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨keys, hkeys⟩ : ∃ keys : Finset (ℕ × ℤ),
      keys = range (E + 1) ×ˢ Icc (u₀ - 3 * E) (u₀ + 3 * E) := ⟨_, rfl⟩
  have maps : ∀ B ∈ 𝔅, key B ∈ keys := by
    intro B hB
    obtain ⟨-, eu, le⟩ := h B hB
    have ex := B.exc_nonneg
    have d := abs_le.1 (abs_disp_le B)
    rw [hkey, hkeys, mem_product, mem_range, Finset.mem_Icc]
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have nkeys : (keys.card : ℝ) ≤ Real.exp (7 * (E + 1)) := by
    have a : keys.card = (E + 1) * (6 * E + 1) := by
      rw [hkeys, card_product, card_range, Int.card_Icc]
      congr 1
      omega
    have x := Real.add_one_le_exp (E : ℝ)
    have y := Real.add_one_le_exp (6 * E : ℝ)
    rw [a]
    push_cast
    refine (mul_le_mul x y (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  -- one key
  have one : ∀ k ∈ keys, ((𝔅.filter fun B ↦ key B = k).card : ℝ) ≤
      Real.exp ((la * (2310 * 705) + lu * (18 * (882 * 341 + 1)) + cf * (882 * 341 + 2)) *
        (E + 1)) := by
    intro k _
    obtain ⟨G, hG⟩ : ∃ G, G = 𝔅.filter fun B ↦ key B = k := ⟨_, rfl⟩
    rw [← hG]
    have inG : ∀ B ∈ G, B ∈ 𝔅 ∧ B.n = k.1 ∧ B.v = k.2 := by
      intro B hB
      rw [hG, mem_filter, hkey] at hB
      exact ⟨hB.1, by rw [← hB.2], by rw [← hB.2]⟩
    rcases G.eq_empty_or_nonempty with em | ⟨B₀, hB₀⟩
    · rw [em, card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    obtain ⟨m₀, n₀, v₀⟩ := inG B₀ hB₀
    obtain ⟨nm₀, u₀', -⟩ := h B₀ m₀
    obtain ⟨c₁, c₂, K, R, F₀⟩ := exists_frame nm₀
    have agree : ∀ B ∈ G, B.Normal ∧ B.n = B₀.n ∧ B.exc + B.n ≤ E ∧
        ∃ K R, Frame B c₁ c₂ K R := by
      intro B hB
      obtain ⟨m, en, ev⟩ := inG B hB
      obtain ⟨nm, eu, le⟩ := h B m
      obtain ⟨d₁, d₂, K', R', F⟩ := exists_frame nm
      obtain ⟨a, b⟩ := frame_eq F F₀ nm nm₀ (by rw [en, n₀]) (by rw [eu, u₀']) (by rw [ev, v₀])
      exact ⟨nm, by rw [en, n₀], le, K', R', a ▸ b ▸ F⟩
    obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜, 𝒜 = G.image fun B ↦ codeP B := ⟨_, rfl⟩
    obtain ⟨𝔘, h𝔘⟩ : ∃ 𝔘, 𝔘 = G.image fun B ↦ cellsU B E := ⟨_, rfl⟩
    obtain ⟨fam, hfam⟩ : ∃ fam : Finset (Cell 2) → Finset (Finset (Cell 2 → Col)), ∀ U,
        fam U = (G.filter fun B ↦ cellsU B E = U).image fun B ↦ family B.b :=
      ⟨_, fun _ ↦ rfl⟩
    -- the code is injective
    have code : G.card ≤ (𝒜 ×ˢ 𝔘.sigma fam).card := by
      refine card_le_card_of_injOn (fun B ↦ (codeP B, ⟨cellsU B E, family B.b⟩))
        (fun B hB ↦ ?_) fun B hB B' hB' e ↦ ?_
      · rw [mem_coe] at hB
        rw [mem_coe, mem_product, mem_sigma, h𝒜, h𝔘, hfam]
        exact ⟨mem_image_of_mem (fun B ↦ codeP B) hB,
          mem_image_of_mem (fun B ↦ cellsU B E) hB,
          mem_image_of_mem (fun B ↦ family B.b) (mem_filter.2 ⟨hB, rfl⟩)⟩
      · rw [mem_coe] at hB hB'
        have ec : codeP B = codeP B' := congrArg Prod.fst e
        have ef : family B.b = family B'.b :=
          congrArg (fun q : Finset (Plaq 2) × Σ _ : Finset (Cell 2),
            Finset (Cell 2 → Col) ↦ q.2.2) e
        obtain ⟨m, en, ev⟩ := inG B hB
        obtain ⟨m', en', ev'⟩ := inG B' hB'
        have nm := h B m
        have nm' := h B' m'
        have er : rest B.b = rest B'.b :=
          rest_eq nm.1 nm'.1 (by rw [en, en']) (by rw [nm.2.1, nm'.2.1]) (by rw [ev, ev']) ec
        have P : Facts 2 := facts_of_two_le le_rfl
        have a := compose_family P (a := B.b) (g := diagH s B.σ)
          ⟨B.good.near.column, B.good.near.finite⟩ B.good.few
        have a' := compose_family P (a := B'.b) (g := diagH s B'.σ)
          ⟨B'.good.near.column, B'.good.near.finite⟩ B'.good.few
        have eb : B.b = B'.b := by rw [← a, ← a', er, ef]
        refine inj m m' ?_
        change (B.n, B.v, B.b) = (B'.n, B'.v, B'.b)
        rw [en, en', ev, ev', eb]
    rw [card_product, card_sigma] at code
    -- the three counts
    have nA : (𝒜.card : ℝ) ≤ Real.exp (la * (2310 * 705) * (E + 1)) := by
      have c := card_anchored_le (nb := nbP) (Δ := 24) card_nbP (by norm_num) nbP_symm
        (slabP s c₁ c₂ B₀.n) (22 * (E + 32)) 𝒜 fun A hA ↦ by
          rw [h𝒜, mem_image] at hA
          obtain ⟨B, hB, rfl⟩ := hA
          obtain ⟨nm, en, le, K', R', F⟩ := agree B hB
          refine ⟨?_, fun p hp ↦ en ▸ codeP_anchored nm F p hp⟩
          have := card_codeP_le B
          omega
      have z := card_slabP_le s c₁ c₂ B₀.n
      have p : (22 * (E + 32) + 1) * (slabP s c₁ c₂ B₀.n).card ≤ 2310 * (705 * (E + 1)) := by
        refine (Nat.mul_le_mul (show 22 * (E + 32) + 1 ≤ 705 * (E + 1) by omega) z).trans_eq ?_
        ring
      refine c.trans ((pow_le_pow_right₀ (by norm_num) p).trans_eq ?_)
      rw [hla, show (4 * ((24 : ℕ) : ℝ)) = 4 * 24 by norm_num]
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 4 * 24 by norm_num)]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have nU : (𝔘.card : ℝ) ≤ Real.exp (lu * (18 * (882 * 341 + 1)) * (E + 1)) := by
      have c := card_anchored_le (nb := nbC) (Δ := 9) card_nbC (by norm_num) nbC_symm
        (slabC s c₁ c₂ B₀.n E) (882 * (9 * E + 332)) 𝔘 fun U hU ↦ by
          rw [h𝔘, mem_image] at hU
          obtain ⟨B, hB, rfl⟩ := hU
          obtain ⟨nm, en, le, K', R', F⟩ := agree B hB
          exact ⟨card_cellsU_le le, fun x hx ↦ en ▸ cellsU_anchored nm F le x hx⟩
      have z := card_slabC_le s c₁ c₂ B₀.n E
      have p : (882 * (9 * E + 332) + 1) * (slabC s c₁ c₂ B₀.n E).card ≤
          18 * ((882 * 341 + 1) * (E + 1)) := by
        refine (Nat.mul_le_mul
          (show 882 * (9 * E + 332) + 1 ≤ (882 * 341 + 1) * (E + 1) by omega) z).trans_eq ?_
        ring
      refine c.trans ((pow_le_pow_right₀ (by norm_num) p).trans_eq ?_)
      rw [hlu, show (4 * ((9 : ℕ) : ℝ)) = 4 * 9 by norm_num]
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 4 * 9 by norm_num)]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have nF : ∀ U ∈ 𝔘, ((fam U).card : ℝ) ≤
        Real.exp (cf * (882 * 341 + 2) * (E + 1)) := by
      intro U hU
      rw [h𝔘, mem_image] at hU
      obtain ⟨B₁, hB₁, e₁⟩ := hU
      have size : U.card ≤ 882 * (9 * E + 332) :=
        e₁ ▸ card_cellsU_le (agree B₁ hB₁).2.2.1
      have c := families (fam U) U (2 * E) fun Fm hF ↦ by
        rw [hfam, mem_image] at hF
        obtain ⟨B, hB, rfl⟩ := hF
        rw [mem_filter] at hB
        obtain ⟨hB, eU⟩ := hB
        obtain ⟨std, anc⟩ := family_anchored (B := B) (E := E)
        refine ⟨std, ?_, eU ▸ anc⟩
        have a := sum_size_le (B := B)
        have le := (agree B hB).2.2.1
        omega
      refine c.trans (Real.exp_le_exp.2 ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ cf0
      have : 2 * E + U.card ≤ (882 * 341 + 2) * (E + 1) := by omega
      exact_mod_cast this
    have total : (G.card : ℝ) ≤ (𝒜.card : ℝ) *
        ((𝔘.card : ℝ) * Real.exp (cf * (882 * 341 + 2) * (E + 1))) := by
      have a : (G.card : ℝ) ≤ (𝒜.card : ℝ) * ∑ U ∈ 𝔘, ((fam U).card : ℝ) := by
        exact_mod_cast code
      refine a.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine (sum_le_sum nF).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    refine total.trans ((mul_le_mul nA (mul_le_mul_of_nonneg_right nU (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have split := card_eq_sum_card_fiberwise maps
  have bound : (𝔅.card : ℝ) ≤ (keys.card : ℝ) *
      Real.exp ((la * (2310 * 705) + lu * (18 * (882 * 341 + 1)) + cf * (882 * 341 + 2)) *
        (E + 1)) := by
    rw [split, Nat.cast_sum]
    refine (sum_le_sum one).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine bound.trans ((mul_le_mul_of_nonneg_right nkeys (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end ColdIsing.Stepped

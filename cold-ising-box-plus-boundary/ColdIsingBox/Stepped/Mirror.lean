/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Stepped.Flip

/-!
# The mirror image of a block

The mirror image of the cells keeps the time and reverses the position.  So the mirror image of
a block is a block with the same excess and the opposite displacement.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}

/-- The mirror image of a field. -/
noncomputable abbrev mir : CellSym 2 := CellSym.mirror 1

theorem tm_mirrorCell (x : Cell 2) : tm s (mirrorCell x) = tm s x := by
  simp only [tm, mirrorCell_apply, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  ring

theorem sm_mirrorCell (x : Cell 2) : sm (mirrorCell x) = -sm x := by
  simp only [sm, mirrorCell_apply, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  ring

theorem mir_apply (x : Cell 2) : mir.map a x = mirrorCol 1 (a (mirrorCell x)) := by
  have e : mir.ρ (mirrorCell x) = x := mirrorCell_mirrorCell x
  conv_lhs => rw [← e]
  rw [CellSym.map_apply]
  rfl

theorem ptime_mirror (p : Piece 2) : ptime s (mirrorPiece p) = ptime s p := by
  cases p with
  | cell x => exact tm_mirrorCell x
  | face x i =>
    change tm s (mirrorCell (x + dir i)) - (if i.rev = 0 then 0 else 1) =
      tm s x - (if i = 0 then 0 else 1)
    rw [tm_mirrorCell]
    fin_cases i
    · change tm s (x + dir 0) - (if (0 : Fin 2).rev = 0 then 0 else 1) = tm s x - _
      rw [tm_add_dir_zero, if_neg (by decide), if_pos (show (⟨0, _⟩ : Fin 2) = 0 from rfl)]
      ring
    · change tm s (x + dir 1) - (if (1 : Fin 2).rev = 0 then 0 else 1) = tm s x - _
      rw [tm_add_dir_one, if_pos (by decide), if_neg (by decide)]
      ring

/-- The flat configuration of the mirror image. -/
theorem mir_flat (h : ℤ) : mirrorCol 1 (flat h) = flat (1 - h) := mirrorCol_flat 1 h

theorem mir_column (even : ∀ t, (σ t + t + s) % 2 = 0) (x : Cell 2) :
    mirrorCol 1 (diag s σ (mirrorCell x)) = diag s (fun t ↦ -σ t) x := by
  change mirrorCol 1 (flat (diagH s σ (mirrorCell x))) = flat (diagH s _ x)
  rw [mir_flat]
  congr 1
  unfold diagH
  rw [tm_mirrorCell, sm_mirrorCell]
  have : sm x + σ (tm s x) ≠ 0 := by
    have := even (tm s x)
    unfold sm tm at *
    omega
  split_ifs <;> omega

theorem nearPath_mir (even : ∀ t, (σ t + t + s) % 2 = 0) (h : NearPath s σ a) :
    NearPath s (fun t ↦ -σ t) (mir.map a) := by
  constructor
  · intro x
    rw [mir_apply]
    exact isColumn_mirrorCol 1 _ (h.column _)
  · refine (h.finite.image mirrorCell).subset fun x hx ↦
      ⟨mirrorCell x, fun e ↦ hx ?_, mirrorCell_mirrorCell x⟩
    rw [mir_apply, e, mir_column even]

theorem atTime_mir {t u : ℤ} (h : AtTime s a t u) : AtTime s (mir.map a) t (-u) := by
  refine ⟨by have := h.1; omega, fun x hx ↦ ?_⟩
  rw [mir_apply, h.2 (mirrorCell x) (by rw [tm_mirrorCell]; exact hx), mir_flat,
    sm_mirrorCell]
  congr 1
  have : sm x + u ≠ 0 := by
    have := h.1
    unfold sm tm at *
    omega
  split_ifs <;> omega

theorem plates_mir (p : Piece 2) : platesOver (mir.map a) (mirrorPiece p) = platesOver a p := by
  unfold platesOver
  have e : {q ∈ surface (mir.map a) | q.under = mirrorPiece p} =
      mir.μ '' {q ∈ surface a | q.under = p} := by
    ext q
    obtain ⟨q', rfl⟩ := mir.μ.surjective q
    rw [mir.μ.injective.mem_set_image]
    change (mir.μ q' ∈ surface (mir.map a) ∧ (mir.μ q').under = mir.π p) ↔
      (q' ∈ surface a ∧ q'.under = p)
    rw [mir.surface_map, mir.under, mir.μ.injective.mem_set_image, mir.π.injective.eq_iff]
  rw [e, Set.ncard_image_of_injective _ mir.μ.injective]

theorem pexc_mir (p : Piece 2) : pexc (mir.map a) (mirrorPiece p) = pexc a p := by
  unfold pexc
  rw [plates_mir]
  cases p <;> rfl

theorem texc_mir (t : ℤ) : texc s (mir.map a) t = texc s a t := by
  have set : tpieces s (mir.map a) t = mirrorPiece '' tpieces s a t := by
    ext q
    obtain ⟨p, rfl⟩ := (mirrorPiece (k := 2)).surjective q
    rw [(mirrorPiece (k := 2)).injective.mem_set_image]
    change (mirrorPiece p ∈ bad (mir.map a) ∧ ptime s (mirrorPiece p) = t) ↔
      (p ∈ bad a ∧ ptime s p = t)
    rw [mir.bad_map, ptime_mirror]
    change (mir.π p ∈ mir.π '' bad a ∧ _) ↔ _
    rw [mir.π.injective.mem_set_image]
  unfold texc
  rw [set, finsum_mem_image (mirrorPiece (k := 2)).injective.injOn]
  congr 1
  exact finsum_mem_congr rfl fun p _ ↦ pexc_mir p

theorem clear_mir (h : Clear r N₀ s a ∅ j) : Clear r N₀ s (mir.map a) ∅ j := by
  refine ⟨fun t h1 h2 ↦ ?_, fun u v hu hv g ↦ ?_, fun R hR ↦ absurd hR (notMem_empty R)⟩
  · rw [texc_mir]
    exact h.straight t h1 h2
  · have eu : mir.ρ (mirrorCell u) = u := mirrorCell_mirrorCell u
    have ev : mir.ρ (mirrorCell v) = v := mirrorCell_mirrorCell v
    have pu : Groups.plaqs (mir.map a) u = Groups.plaqs a (mirrorCell u) := by
      conv_lhs => rw [← eu]
      exact mir.plaqs_map a (mirrorCell u)
    have gp : Groups.gap u v = Groups.gap (mirrorCell u) (mirrorCell v) :=
      (gap_mirrorCell u v).symm
    rw [pu] at hu g
    rw [gp] at g
    refine h.quiet (mirrorCell u) (mirrorCell v) hu ?_ g
    rwa [tm_mirrorCell]

theorem tail_mir (h : Tail s a) : Tail s (mir.map a) := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, fun t ht ↦ by rw [texc_mir]; exact hT t ht⟩

/-- The base and the standard walls of the mirror image. -/
theorem family_mir (even : ∀ t, (σ t + t + s) % 2 = 0) (h : NearPath s σ a) (fw : FewWalls a) :
    rest (mir.map a) = mir.map (rest a) ∧
      family (mir.map a) = (family a).image (CellSym.mirror 0).map := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s σ) a := ⟨h.column, h.finite⟩
  have fam := isFamily_family P ha fw
  have fam' := (mirrorBase (k := 2)).isFamily_map
    (g' := fun x ↦ diagH s (fun t ↦ -σ t) x) (fun x ↦ by
      change mirrorCol 1 (flat (diagH s σ x)) = flat (diagH s _ (mirrorCell x))
      have e := mir_column (s := s) even (mirrorCell x)
      rw [mirrorCell_mirrorCell] at e
      exact e) fam
  have comp : compose (mir.map (rest a)) ((family a).image (CellSym.mirror 0).map) =
      mir.map a := by
    funext x
    obtain ⟨y, rfl⟩ := (mirrorCell (k := 2)).surjective x
    have c := (mirrorBase (k := 2)).compose_map le_rfl fam y
    refine c.trans ?_
    rw [compose_family P ha fw]
    exact ((mirrorBase (k := 2)).base_map_apply a y).symm
  have back := config_of_family P fam'
  change rest (compose (mir.map (rest a)) ((family a).image (CellSym.mirror 0).map)) = _ ∧
    family (compose (mir.map (rest a)) ((family a).image (CellSym.mirror 0).map)) = _ at
    back
  rw [comp] at back
  exact back

/-- The loads do not see the height of the ground. -/
theorem plaqs_shift (t : ℤ) (c : Cell 2 → Col) (u : Cell 2) :
    Groups.plaqs (fun x ↦ shift t (c x)) u = Groups.plaqs c u := by
  have e : {q ∈ surface (fun x ↦ shift t (c x)) | q.under ∈ bad (fun x ↦ shift t (c x)) ∧
      u ∈ Walls.near {q.under}} =
      lift t '' {q ∈ surface c | q.under ∈ bad c ∧ u ∈ Walls.near {q.under}} := by
    ext q
    obtain ⟨p, rfl⟩ : ∃ p, q = lift t p := ⟨lift (-t) q, (lift_lift_neg t q).symm⟩
    have inj : Function.Injective (lift (k := 2) t) :=
      Function.LeftInverse.injective (lift_neg_lift t)
    rw [inj.mem_set_image]
    have su : lift t p ∈ surface (fun x ↦ shift t (c x)) ↔ p ∈ surface c := by
      cases p with
      | hor x z =>
        change c x (z + t - 1 - t) ≠ c x (z + t - t) ↔ c x (z - 1) ≠ c x z
        rw [show z + t - 1 - t = z - 1 by ring, add_sub_cancel_right]
      | ver x i z =>
        change c x (z + t - t) ≠ c (x + dir i) (z + t - t) ↔ c x z ≠ c (x + dir i) z
        rw [add_sub_cancel_right]
    have un : (lift t p).under = p.under := by cases p <;> rfl
    change (lift t p ∈ surface (fun x ↦ shift t (c x)) ∧
        (lift t p).under ∈ bad (fun x ↦ shift t (c x)) ∧ u ∈ Walls.near {(lift t p).under}) ↔
      (p ∈ surface c ∧ p.under ∈ bad c ∧ u ∈ Walls.near {p.under})
    rw [su, un, bad_shift]
  unfold Groups.plaqs
  rw [e, Set.ncard_image_of_injective _ (Function.LeftInverse.injective (lift_neg_lift t))]

/-- A group stays a group under a map which translates the loads. -/
theorem isStd_image {G : Finset (Cell 2 → Col)} (f : (Cell 2 → Col) → (Cell 2 → Col))
    (inj : Set.InjOn f G) (ρ : Cell 2 ≃ Cell 2) (hd : ∀ u v, dist (ρ u) (ρ v) = dist u v)
    (pl : ∀ b ∈ G, ∀ u, Groups.plaqs (f b) (ρ u) = Groups.plaqs b u)
    (h : Groups.IsStd Groups.plaqs (Groups.root 2) G) :
    Groups.IsStd Groups.plaqs (Groups.root 2) (G.image f) := by
  have load : ∀ u, Groups.load Groups.plaqs (G.image f) (ρ u) =
      Groups.load Groups.plaqs G u := by
    intro u
    unfold Groups.load
    rw [sum_image inj]
    exact sum_congr rfl fun b hb ↦ pl b hb u
  have link : ∀ b ∈ G, ∀ c ∈ G,
      (Groups.Link Groups.plaqs (Groups.root 2) (G.image f) (f b) (f c) ↔
        Groups.Link Groups.plaqs (Groups.root 2) G b c) := by
    intro b hb c hc
    unfold Groups.Link Groups.Close
    refine ⟨fun h ↦ ⟨hb, hc, ?_⟩, fun h ↦ ⟨mem_image_of_mem _ hb, mem_image_of_mem _ hc, ?_⟩⟩
    · obtain ⟨-, -, u, u', hu, hu', d⟩ := h
      obtain ⟨v, rfl⟩ := ρ.surjective u
      obtain ⟨v', rfl⟩ := ρ.surjective u'
      rw [pl b hb] at hu
      rw [pl c hc] at hu'
      rw [load, load, hd] at d
      exact ⟨v, v', hu, hu', d⟩
    · obtain ⟨-, -, u, u', hu, hu', d⟩ := h
      refine ⟨ρ u, ρ u', ?_, ?_, ?_⟩
      · rwa [pl b hb]
      · rwa [pl c hc]
      · rwa [load, load, hd]
  obtain ⟨b, hb, hG⟩ := h
  have mem : ∀ c, Relation.ReflTransGen (Groups.Link Groups.plaqs (Groups.root 2) G) b c →
      c ∈ G := fun c p ↦ (hG c).2 p
  refine ⟨f b, mem_image_of_mem _ hb, fun d ↦ ⟨fun hd' ↦ ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hd'
    have path := (hG c).1 hc
    clear hc hd'
    induction path with
    | refl => exact .refl
    | @tail c e p l ih =>
      exact ih.tail ((link c (mem c p) e l.2.1).2 l)
  · induction p with
    | refl => exact mem_image_of_mem _ hb
    | tail _ l _ => exact l.2.1

theorem oneGroup_mir (even : ∀ t, (σ t + t + s) % 2 = 0) (h : NearPath s σ a) (fw : FewWalls a)
    (g : OneGroup a) : OneGroup (mir.map a) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s σ) a := ⟨h.column, h.finite⟩
  have n₀ : rest a ∉ family a := notMem_base P (isFamily_family P ha fw)
  unfold OneGroup at g ⊢
  obtain ⟨e1, e2⟩ := family_mir even h fw
  rw [e1, e2]
  have down : ∀ b : Cell 2 → Col,
      (CellSym.mirror 0).map b = fun x ↦ shift (-1) (mir.map b x) := by
    intro b
    funext x z
    have e : mir.map b x = mirrorCol 1 (b (mirrorCell x)) := mir_apply x
    have e0 : (CellSym.mirror 0).map b x = mirrorCol 0 (b (mirrorCell x)) := by
      have e : (CellSym.mirror (k := 2) 0).ρ (mirrorCell x) = x := mirrorCell_mirrorCell x
      conv_lhs => rw [← e]
      rw [CellSym.map_apply]
      rfl
    unfold Walls.shift
    rw [e, e0, mirrorCol_apply, mirrorCol_apply]
    congr 2
    ring
  have same : ∀ b : Cell 2 → Col, ∀ u,
      Groups.plaqs ((CellSym.mirror 0).map b) (mirrorCell u) = Groups.plaqs b u := by
    intro b u
    rw [down, plaqs_shift]
    exact mir.plaqs_map b u
  obtain ⟨f, hf⟩ : ∃ f : (Cell 2 → Col) → (Cell 2 → Col),
      f = Function.update (CellSym.mirror 0).map (rest a) (mir.map (rest a)) := ⟨_, rfl⟩
  have f₀ : f (rest a) = mir.map (rest a) := by rw [hf, Function.update_self]
  have f₁ : ∀ c ∈ family a, f c = (CellSym.mirror 0).map c := fun c hc ↦ by
    rw [hf, Function.update_of_ne]
    exact fun e ↦ n₀ (e ▸ hc)
  have img : insert (mir.map (rest a)) ((family a).image (CellSym.mirror 0).map) =
      (insert (rest a) (family a)).image f := by
    rw [image_insert, f₀]
    exact congrArg _ (image_congr fun c hc ↦ (f₁ c hc).symm)
  have pl : ∀ b ∈ insert (rest a) (family a), ∀ u,
      Groups.plaqs (f b) (mirrorCell u) = Groups.plaqs b u := by
    intro b hb u
    rcases mem_insert.1 hb with e | e
    · rw [e, f₀]
      exact mir.plaqs_map _ u
    · rw [f₁ b e, same]
  have fresh : mir.map (rest a) ∉ (family a).image (CellSym.mirror 0).map := by
    have := (mirrorBase (k := 2)).base_notMem (isFamily_family P ha fw)
    exact this
  have inj : Set.InjOn f ↑(insert (rest a) (family a)) := by
    intro b hb c hc e
    rcases mem_insert.1 (mem_coe.1 hb) with hb | hb <;>
      rcases mem_insert.1 (mem_coe.1 hc) with hc | hc
    · rw [hb, hc]
    · rw [hb, f₀, f₁ c hc] at e
      exact absurd (e ▸ mem_image_of_mem _ hc) fresh
    · rw [hc, f₀, f₁ b hb] at e
      exact absurd (e ▸ mem_image_of_mem _ hb) fresh
    · rw [f₁ b hb, f₁ c hc] at e
      exact (CellSym.mirror 0).map.injective e
  rw [img]
  exact isStd_image f inj mirrorCell dist_mirrorCell pl g

theorem good_mir (h : Good s σ a) : Good s (fun t ↦ -σ t) (mir.map a) :=
  ⟨nearPath_mir h.even h.near, tail_mir h.tail, mir.isInterface_map h.interface,
    oneGroup_mir h.even h.near h.few h.group, fun t ↦ by
      have := h.even t
      omega⟩

/-- The mirror image of a block. -/
noncomputable def Block.mirror (B : Block r N₀ s) : Block r N₀ s where
  n := B.n
  u := -B.u
  v := -B.v
  σ := fun t ↦ -B.σ t
  b := mir.map B.b
  good := good_mir B.good
  straight t ht := by
    rw [texc_mir]
    exact B.straight t ht
  clear_start := clear_mir B.clear_start
  clear_end := clear_mir B.clear_end
  at_start := atTime_mir B.at_start
  at_end := atTime_mir B.at_end

end ColdIsing.Stepped

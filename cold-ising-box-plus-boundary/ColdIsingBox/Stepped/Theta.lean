/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaBounds
public import ColdIsingBox.Stepped.Removal
public import ColdIsingBox.ClusterExpansion.Interaction

/-!
# The standard groups summed out: the second polymer expansion

For a class of stepped interfaces (base `b₀`, special walls `S`) the sum of the weights is

`const * exp (-β * cost (b₀, S) + ∑ R, Θ R (b₀, S))`

(`sum_stepWeight_eq`).  `Θ R` is small (`exists_theta_bound`) and depends only on what the class
does near `R` (`theta_congr`).  The standard groups are a gas of particles whose interactions, the
clusters with a foot `F`, involve many of them; `ClusterExpansion/Interaction` turns this into a
polymer gas.  The interactions are compared with flat ground without special walls.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site Bond bd spins cost contours mem_contours Escapes)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)
open ColdIsing.InterfaceWeight (nearSum)

variable {k H L M R Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {T : Finset (Finset (Cell k → Col))}
  {G : Finset (Cell k → Col)} {β : ℝ}

/-- What is assumed about a class. -/
structure Env (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Prop where
  data : StepData g Q H
  sizes : Sizes k L H M Q
  room : Room H Rm
  special : Special g Q b₀ S
  low : Low g Rm (compose b₀ S)

/-- The columns of the flat ground state. -/
def flatB : Cell k → Col := fun _ ↦ flat 0

theorem bad_flatB : bad (flatB : Cell k → Col) = ∅ := by
  have h := Set.eq_empty_iff_forall_notMem (s := bad (flatB : Cell k → Col))
  refine h.2 fun p hp ↦ ?_
  cases p with
  | cell x => exact hp ⟨0, rfl⟩
  | face x i => exact hp rfl

theorem plaqs_flatB (u : Cell k) : Groups.plaqs (flatB : Cell k → Col) u = 0 := by
  unfold Groups.plaqs
  rw [Set.ncard_eq_zero ((Set.finite_empty).subset fun q hq ↦ ?_), Set.eq_empty_iff_forall_notMem]
  · intro q hq
    have h := hq.2.1
    rw [bad_flatB] at h
    exact h
  · have h := hq.2.1
    rw [bad_flatB] at h
    exact h

/-- Flat ground without special walls satisfies what is assumed. -/
theorem flat_env (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) :
    Env (fun _ ↦ 0) Q H L M 1 (flatB : Cell k → Col) ∅ := by
  have P := facts_of_two_le hk
  have hsep : Groups.Separate (∅ : Finset (Cell k → Col)) :=
    ⟨fun b hb ↦ absurd hb (notMem_empty b), fun b hb ↦ absurd hb (notMem_empty b)⟩
  have hfam : IsFamily (fun _ ↦ 0) (flatB : Cell k → Col) ∅ := hsep.isFamily
  have hcomp : compose (flatB : Cell k → Col) ∅ = flatB := by
    funext x
    rw [compose_of_regular fun b hb ↦ ?_]
    · rw [sum_insert (notMem_empty _), sum_empty, add_zero]
      change flat (height (flat 0)) = flat 0
      rw [height_flat]
    · rcases mem_insert.1 hb with e | e
      · rw [e]
        exact ⟨0, rfl⟩
      · exact absurd e (notMem_empty b)
  have h8 := h.data.high
  refine ⟨⟨P.tame_zero, fun _ ↦ Or.inl rfl, ?_, h8⟩, h.sizes, ⟨le_rfl, by omega⟩,
    ⟨hfam, ?_, fun b hb ↦ absurd hb (notMem_empty b), ?_,
      fun _ _ ↦ ⟨rfl, fun b hb ↦ absurd hb (notMem_empty b)⟩⟩, ?_⟩
  · have e : (fun _ : Site k ↦ (((0 : ℤ)) : ZMod 2)) = (0 : Site k → ZMod 2) := by
      funext x
      exact Int.cast_zero
    rw [e]
    exact h.sizes.outside
  · exact isInterface_flat P 0
  · refine ⟨flatB, mem_insert_self _ _, fun b' ↦ ?_⟩
    constructor
    · intro hb
      rcases mem_insert.1 hb with e | e
      · rw [e]
      · exact absurd e (notMem_empty b')
    · intro hb
      exact Groups.mem_of_chain (mem_insert_self _ _) hb
  · rw [hcomp]
    exact fun _ _ _ ↦ rfl

/-! ## The particles -/

/-- The standard groups that occur in the class. -/
noncomputable def pool (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Finset (Finset (Cell k → Col)) :=
  (stepClass g Q H M b₀ S).biUnion (stdGroups g)

/-- Two groups that may not both be present. -/
def Close (G G' : Finset (Cell k → Col)) : Prop :=
  ¬ Groups.FarApart Groups.plaqs (Groups.root k) G G'

/-- The foot `F` comes near the group. -/
def Meets (F : Finset (Site k)) (G : Finset (Cell k → Col)) : Prop := ¬ Disjoint F (thick G)

theorem farApart_symm {A B : Finset (Cell k → Col)}
    (h : Groups.FarApart Groups.plaqs (Groups.root k) A B) :
    Groups.FarApart Groups.plaqs (Groups.root k) B A := by
  intro b hb a ha u u' hu hu'
  have h₁ := h a ha b hb u' u hu' hu
  rw [dist_comm, add_comm] at h₁
  exact h₁

theorem close_symm (A B : Finset (Cell k → Col)) (h : Close A B) : Close B A :=
  fun h' ↦ h (farApart_symm h')

theorem allowed_config (hG : IsAllowed Q M G) : ∀ b ∈ G, IsConfig 0 b :=
  fun b hb ↦ (hG.separate.1 b hb).config

theorem exists_plaqs (hk : 2 ≤ k) {b : Cell k → Col} (hb : IsStandard b) :
    ∃ u, Groups.plaqs b u ≠ 0 := by
  have P := facts_of_two_le hk
  obtain ⟨p, hp⟩ := P.nonempty hb.wall
  obtain ⟨v, hv⟩ : ∃ v, v ∈ p.verts := by
    cases p with
    | cell x => exact ⟨x, fun j ↦ ⟨le_rfl, by omega⟩⟩
    | face x i =>
      refine ⟨x + dir i, (P.mem_face).2 ⟨?_, ?_⟩⟩
      all_goals
        intro j
        rw [dir, Pi.add_apply, Pi.single_apply]
        split_ifs <;> omega
  refine ⟨v, (Groups.plaqs_ne_zero hb.config).2 ⟨v, ⟨p, hp, hv⟩, fun j ↦ ⟨le_rfl, by omega⟩⟩⟩

/-- Groups that are far from each other have no common wall. -/
theorem notMem_of_far (hk : 2 ≤ k) {A B : Finset (Cell k → Col)}
    (h : Groups.FarApart Groups.plaqs (Groups.root k) A B) {b : Cell k → Col} (hb : IsStandard b)
    (ha : b ∈ A) : b ∉ B := by
  intro hb'
  obtain ⟨u, hu⟩ := exists_plaqs hk hb
  have h₁ := h b ha b hb' u u hu hu
  rw [dist_self] at h₁
  have h₂ : ∀ m : ℕ, 0 ≤ Groups.root k m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith [h₂ (Groups.load Groups.plaqs A u), h₂ (Groups.load Groups.plaqs B u)]

theorem admissible_iff (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) :
    Admissible Q M b₀ S T ↔ T ⊆ pool g Q H M b₀ S ∧ Spread Close T := by
  constructor
  · intro hT
    constructor
    · intro G hG
      obtain ⟨V, hV, e, -⟩ := exists_config hk h.data h.sizes h.room h.special h.low hT
      exact mem_biUnion.2 ⟨V, hV, e ▸ hG⟩
    · exact fun G hG G' hG' hne hc ↦ hc (hT.apart G hG G' hG' hne)
  · rintro ⟨hT, hs⟩
    have key : ∀ G ∈ T, IsAllowed Q M G ∧
        Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G := by
      intro G hG
      obtain ⟨V, hV, hGV⟩ := mem_biUnion.1 (hT hG)
      have hA := admissible_of_mem hk h.data hV
      exact ⟨hA.allowed G hGV, hA.special G hGV⟩
    refine ⟨fun G hG ↦ (key G hG).1, fun G hG G' hG' hne ↦ ?_, fun G hG ↦ (key G hG).2⟩
    by_contra hc
    exact hs G hG G' hG' hne hc

/-- The spins of the configuration with the standard groups `T`. -/
noncomputable def spinC (b₀ : Cell k → Col) (S : Finset (Cell k → Col))
    (T : Finset (Finset (Cell k → Col))) : Site (k + 1) → ZMod 2 :=
  spinsOf (compose b₀ (S ∪ T.biUnion id))

/-- **The configuration with given groups.** -/
theorem exists_interface (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hT : Admissible Q M b₀ S T) :
    ∃ V ∈ stepClass g Q H M b₀ S, stdGroups g V = T ∧ baseWall g V = b₀ ∧
      walls g V = S ∪ T.biUnion id ∧ spins (ground g) V = spinC b₀ S T ∧
      IsFamily g b₀ (S ∪ T.biUnion id) ∧ InSlab ((H : ℝ) / 2 + 1) V := by
  obtain ⟨V, hV, e, hs⟩ := exists_config hk h.data h.sizes h.room h.special h.low hT
  obtain ⟨-, hb, hS, -⟩ := mem_stepClass.1 hV
  have hw : walls g V = S ∪ T.biUnion id := by
    rw [← sdiff_union_of_subset (biUnion_std_subset (g := g) (U := V)), hS, e]
  refine ⟨V, hV, e, hb, hw, ?_, ?_, hs⟩
  · rw [spins_eq_compose hk h.data.tame, hb, hw]
    rfl
  · rw [← hw, ← hb]
    exact isFamily_walls hk h.data.tame V

theorem separate_union (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T) :
    Groups.Separate (T.biUnion id) ∧ Disjoint (insert b₀ S) (T.biUnion id) := by
  refine ⟨(allowed_union hk h.sizes hT.allowed hT.apart).1, disjoint_left.2 fun b hb hbT ↦ ?_⟩
  obtain ⟨G, hG, hbG⟩ := mem_biUnion.1 hbT
  exact notMem_of_far hk (farApart_symm (hT.special G hG))
    ((hT.allowed G hG).separate.1 b hbG) hbG hb

theorem spinC_low (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T) :
    ∀ b, bd (spinC b₀ S T) b ≠ 0 →
      -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1 := by
  obtain ⟨V, -, -, -, -, e, -, hs⟩ := exists_interface hk h hT
  intro b hb
  rw [← e] at hb
  exact low_of_slab h.data hs b hb

theorem room_cut (h8 : 8 ≤ H) :
    ((H / 2 : ℕ) : ℤ) + 1 + 1 + ((H / 4 : ℕ) : ℤ) ≤ (H : ℤ) := by omega

theorem admissible_subset (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    {T' : Finset (Finset (Cell k → Col))} (hs : T' ⊆ T) : Admissible Q M b₀ S T' :=
  ⟨fun G hG ↦ hT.allowed G (hs hG), fun G hG G' hG' ↦ hT.apart G (hs hG) G' (hs hG'),
    fun G hG ↦ hT.special G (hs hG)⟩

theorem walls_erase (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (hG : G ∈ T) : (S ∪ T.biUnion id) \ G = S ∪ (T.erase G).biUnion id := by
  ext b
  simp only [mem_sdiff, mem_union, mem_biUnion, mem_erase, id_eq]
  constructor
  · rintro ⟨h₁ | ⟨G', hG', hb⟩, h₂⟩
    · exact Or.inl h₁
    · exact Or.inr ⟨G', ⟨fun e ↦ h₂ (e ▸ hb), hG'⟩, hb⟩
  · rintro (h₁ | ⟨G', ⟨hne, hG'⟩, hb⟩)
    · refine ⟨Or.inl h₁, fun h₂ ↦ ?_⟩
      exact notMem_of_far hk (hT.special G hG) ((hT.allowed G hG).separate.1 b h₂)
        (mem_insert_of_mem h₁) h₂
    · exact ⟨Or.inr ⟨G', hG', hb⟩, notMem_of_far hk (hT.apart G' hG' G hG hne)
        ((hT.allowed G' hG').separate.1 b hb) hb⟩

/-- The clusters with the foot `F` in the configuration with the groups `T`. -/
noncomputable def fC (H : ℕ) (Q : Finset (Site k)) (β : ℝ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) (F : Finset (Site k))
    (T : Finset (Finset (Cell k → Col))) : ℝ :=
  fval β (cylinder Q H H) (H / 4) (spinC b₀ S T) F

/-- A group that the foot does not come near can be left out. -/
theorem fC_erase (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (hG : G ∈ T) {F : Finset (Site k)} (hF : ¬ Meets F G) :
    fC H Q β b₀ S F T = fC H Q β b₀ S F (T.erase G) := by
  have P := facts_of_two_le hk
  obtain ⟨V, -, -, -, -, -, hfam, -⟩ := exists_interface hk h hT
  have hsub : G ⊆ S ∪ T.biUnion id := fun b hb ↦
    mem_union_right _ (mem_biUnion.2 ⟨G, hG, hb⟩)
  have hs := shifted_group P hfam hsub
  rw [walls_erase hk h hT hG] at hs
  have hF' : ∀ x ∈ F, x ∉ (↑(thick G) : Set (Site k)) := by
    intro x hx hx'
    exact hF fun hd ↦ disjoint_left.1 hd hx (mem_coe.1 hx')
  have h8 := h.data.high
  exact (fval_shift (by omega) hs (spinC_low hk h (admissible_subset hk h hT (erase_subset _ _)))
    (spinC_low hk h hT) (room_cut h8) hF').symm

/-- **The interaction with one foot sees only the groups that the foot comes near.** -/
theorem fC_local (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (F : Finset (Site k)) : fC H Q β b₀ S F T = fC H Q β b₀ S F (T.filter (Meets F)) := by
  have key : ∀ D : Finset (Finset (Cell k → Col)), D ⊆ T → (∀ G ∈ D, ¬ Meets F G) →
      fC H Q β b₀ S F T = fC H Q β b₀ S F (T \ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      rw [sdiff_empty]
    | insert G D hG ih =>
      intro hs hm
      have hGT : G ∈ T \ D := mem_sdiff.2 ⟨hs (mem_insert_self _ _), hG⟩
      rw [ih ((subset_insert _ _).trans hs) fun G' hG' ↦ hm G' (mem_insert_of_mem hG'),
        fC_erase hk h (admissible_subset hk h hT sdiff_subset) hGT (hm G (mem_insert_self _ _)),
        sdiff_insert]
  have e : T \ T.filter (fun G ↦ ¬ Meets F G) = T.filter (Meets F) := by
    rw [← filter_not]
    exact filter_congr fun G _ ↦ not_not
  rw [← e]
  exact key _ (filter_subset _ _) fun G hG ↦ (mem_filter.1 hG).2

/-- The foot comes near a cell near the base or the special walls. -/
def MeetsS (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (F : Finset (Site k)) : Prop :=
  ∃ x ∈ F, Near (insert b₀ S) x

/-- **A foot that stays away from the special walls sees flat ground.** -/
theorem fC_flat (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (hT₀ : Admissible Q M (flatB : Cell k → Col) ∅ T) {F : Finset (Site k)}
    (hF : ¬ MeetsS b₀ S F) : fC H Q β b₀ S F T = fC H Q β flatB ∅ F T := by
  have P := facts_of_two_le hk
  obtain ⟨V, -, -, -, -, -, hfam, -⟩ := exists_interface hk h hT
  obtain ⟨hsep, hdis⟩ := separate_union hk h hT
  have hs := shifted_special P hfam hsep hdis
  have e : spinsOf (Groups.conf (T.biUnion id)) = spinC (flatB : Cell k → Col) ∅ T := by
    unfold spinC
    rw [empty_union]
    rfl
  rw [e] at hs
  have h8 := h.data.high
  exact (fval_shift (by omega) hs (spinC_low hk (flat_env hk h) hT₀) (spinC_low hk h hT)
    (room_cut h8) fun x hx hx' ↦ hF ⟨x, hx, hx'⟩).symm

/-! ## The energy -/

/-- The energy of the configuration with the groups `T` is that without groups plus their
excesses. -/
theorem cost_interface (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) {V₀ : Finset (Site (k + 1))}
    (hV₀ : V₀ ∈ stepClass g Q H M b₀ S) (e₀ : stdGroups g V₀ = ∅) :
    ∀ T, Admissible Q M b₀ S T → ∀ V ∈ stepClass g Q H M b₀ S, stdGroups g V = T →
      (cost (ground g) (cylinder Q H H) V : ℤ) =
        cost (ground g) (cylinder Q H H) V₀ + ∑ G ∈ T, groupExcess G := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ V hV e
    rw [eq_of_stdGroups_eq hk h.data.tame hV hV₀ (e.trans e₀.symm), sum_empty, add_zero]
  | insert G T hG ih =>
    intro hT V hV e
    have hT' := admissible_subset hk h hT (subset_insert G T)
    obtain ⟨W, hW, eW, hbW, hwW, -⟩ := exists_interface hk h hT'
    obtain ⟨-, hbV, hSV, -⟩ := mem_stepClass.1 hV
    have hwV : walls g V = S ∪ (insert G T).biUnion id := by
      rw [← sdiff_union_of_subset (biUnion_std_subset (g := g) (U := V)), hSV, e]
    have hGV : G ⊆ walls g V := by
      rw [hwV]
      exact fun b hb ↦ mem_union_right _ (mem_biUnion.2 ⟨G, mem_insert_self _ _, hb⟩)
    have hsdiff : walls g V \ G = walls g W := by
      rw [hwV, hwW, walls_erase hk h hT (mem_insert_self _ _), erase_insert hG]
    have hWV : removeW g V G = W := by
      refine eq_of_cols_eq (g := g) ?_
      rw [cols_remove hk h.data.tame, hsdiff, hbV, ← hbW, cols_eq_compose hk h.data.tame]
    have hVsub := ((mem_stepInterfaces hk).1 (mem_stepClass.1 hV).1).1
    have hWsub := ((mem_stepInterfaces hk).1 (mem_stepClass.1 hW).1).1
    have hc := cost_remove hk h.data.tame hVsub hGV (by rw [hWV]; exact hWsub)
    rw [hWV] at hc
    have h₁ := ih hT' W hW eW
    rw [sum_insert hG]
    unfold groupExcess at h₁ ⊢
    omega

/-! ## The sum over the class -/

/-- The connected nonempty feet. -/
noncomputable def Phi (Q : Finset (Site k)) (H : ℕ) : Finset (Finset (Site k)) :=
  (feet (cylinder Q H H)).filter fun F ↦ F.Nonempty ∧ FootLinked F

theorem fval_eq_zero {Λ : Finset (Site (k + 1))} {n : ℕ} {τ : Site (k + 1) → ZMod 2}
    {F : Finset (Site k)} (hF : ¬ (F.Nonempty ∧ FootLinked F)) : fval β Λ n τ F = 0 := by
  unfold fval cutSum
  refine sum_eq_zero fun K hK ↦ ?_
  obtain ⟨hK, -, hsee, hfoot⟩ := mem_cut.1 hK
  by_contra hne
  refine hF ⟨?_, ?_⟩
  · obtain ⟨Γ, hΓ, a, ha, -⟩ := hsee
    rw [← hfoot]
    exact ⟨_, mem_image_of_mem _ (mem_biUnion.2 ⟨Γ, hΓ, ha⟩)⟩
  · have hlink := TrueLaw.linked_of_cluster_ne_zero
      (fun Γ hΓ ↦ linked_of_mem Γ (mem_powerset.1 hK hΓ)) hne
    rw [← hfoot]
    exact LinkedSets.linked_image (f := fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k))
      (fun a b hb ↦ Groups.mem_cube.2 (near_tail hb)) hlink

theorem nearSum_eq_sum_Phi (β : ℝ) (Q : Finset (Site k)) (H n : ℕ) (τ : Site (k + 1) → ZMod 2) :
    nearSum β (cylinder Q H H) n (bd τ) = ∑ F ∈ Phi Q H, fval β (cylinder Q H H) n τ F := by
  rw [nearSum_eq_sum_foot]
  unfold Phi
  refine (sum_subset (filter_subset _ _) fun F hF hF' ↦ fval_eq_zero fun h ↦
    hF' (mem_filter.2 ⟨hF, h⟩)).symm

/-- The interaction of one group alone on flat ground. -/
noncomputable def DC (H : ℕ) (Q : Finset (Site k)) (β : ℝ) (F : Finset (Site k))
    (G : Finset (Cell k → Col)) : ℝ :=
  fC H Q β flatB ∅ F {G} - fC H Q β flatB ∅ F ∅

/-- The energy factor of a group. -/
noncomputable def zC (β : ℝ) (G : Finset (Cell k → Col)) : ℝ :=
  Real.exp (-β * (groupExcess G : ℝ))

theorem admissible_empty (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) :
    Admissible Q M b₀ S ∅ :=
  ⟨fun G hG ↦ absurd hG (notMem_empty G), fun G hG ↦ absurd hG (notMem_empty G),
    fun G hG ↦ absurd hG (notMem_empty G)⟩

theorem admissible_flat_single (hG : IsAllowed Q M G) :
    Admissible Q M (flatB : Cell k → Col) ∅ {G} := by
  refine ⟨fun G' hG' ↦ ?_, fun G' hG' G'' hG'' hne ↦ ?_, fun G' _ a ha b _ u u' hu _ ↦ ?_⟩
  · rw [mem_singleton.1 hG']
    exact hG
  · exact absurd ((mem_singleton.1 hG').trans (mem_singleton.1 hG'').symm) hne
  · rcases mem_insert.1 ha with e | e
    · rw [e, plaqs_flatB] at hu
      exact absurd rfl hu
    · exact absurd e (notMem_empty a)

theorem allowed_of_pool (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hG : G ∈ pool g Q H M b₀ S) :
    IsAllowed Q M G := by
  obtain ⟨V, hV, hGV⟩ := mem_biUnion.1 hG
  exact (admissible_of_mem hk h.data hV).allowed G hGV

theorem DC_eq_zero (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hG : G ∈ pool g Q H M b₀ S)
    {F : Finset (Site k)} (hF : ¬ Meets F G) : DC H Q β F G = 0 := by
  have hA := admissible_flat_single (allowed_of_pool hk h hG)
  have h₁ := fC_erase (β := β) hk (flat_env hk h) hA (mem_singleton_self G) hF
  unfold DC
  rw [h₁, erase_singleton, sub_self]

/-- The polymers of the class. -/
noncomputable def polyC (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) :
    Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k))) :=
  polys (pool g Q H M b₀ S) (Phi Q H) Close Meets

/-- The weights of the polymers. -/
noncomputable def wC (H : ℕ) (Q : Finset (Site k)) (β : ℝ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) :
    Finset (Finset (Cell k → Col) ⊕ Finset (Site k)) → ℝ :=
  wgt Meets (act (Phi Q H) (zC β) (DC H Q β)) (rest (fC H Q β b₀ S) (DC H Q β))

/-- **The sum over the class is the partition function of a polymer gas.** -/
theorem sum_stepWeight_eq_Z (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (β : ℝ)
    {V₀ : Finset (Site (k + 1))} (hV₀ : V₀ ∈ stepClass g Q H M b₀ S) (e₀ : stdGroups g V₀ = ∅) :
    ∑ U ∈ stepClass g Q H M b₀ S, stepWeight g β Q H U =
      Real.exp (-β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
          cost (ground g) (cylinder Q H H) ∅)) *
        (Real.exp (-∑ F ∈ Phi Q H, fC H Q β b₀ S F ∅) *
          Z (Inc Close Meets) (wC H Q β b₀ S) (polyC g Q H M b₀ S)) := by
  have hsum := sum_eq_Z (P := pool g Q H M b₀ S) (Φ := Phi Q H) (close := Close) (meets := Meets)
    (zC β) (fC H Q β b₀ S) (DC H Q β) (fun F _ G hG hm ↦ DC_eq_zero hk h hG hm)
    (fun T hT hs F _ ↦ fC_local hk h ((admissible_iff hk h).2 ⟨hT, hs⟩) F)
  unfold wC polyC
  rw [← hsum, mul_sum]
  refine sum_bij (fun U _ ↦ stdGroups g U) (fun U hU ↦ ?_)
    (fun U hU V hV e ↦ eq_of_stdGroups_eq hk h.data.tame hU hV e) (fun T hT ↦ ?_) fun U hU ↦ ?_
  · have hA := (admissible_iff hk h).1 (admissible_of_mem hk h.data hU)
    exact mem_filter.2 ⟨mem_powerset.2 hA.1, hA.2⟩
  · obtain ⟨hT, hs⟩ := mem_filter.1 hT
    obtain ⟨V, hV, e, -⟩ := exists_interface hk h
      ((admissible_iff hk h).2 ⟨mem_powerset.1 hT, hs⟩)
    exact ⟨V, hV, e⟩
  · have hA := admissible_of_mem hk h.data hU
    have hc := cost_interface hk h hV₀ e₀ _ hA U hU rfl
    obtain ⟨W, hW, eW, -, -, hspin, -⟩ := exists_interface hk h hA
    have hWU : W = U := eq_of_stdGroups_eq hk h.data.tame hW hU eW
    rw [hWU] at hspin
    have hc' : (cost (ground g) (cylinder Q H H) U : ℝ) =
        cost (ground g) (cylinder Q H H) V₀ + ∑ G ∈ stdGroups g U, (groupExcess G : ℝ) := by
      exact_mod_cast hc
    unfold stepWeight stepEnergy
    rw [hspin, nearSum_eq_sum_Phi]
    unfold zC fC
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← mul_sum]
    refine congrArg Real.exp ?_
    rw [hc']
    ring

end ColdIsing.Stepped

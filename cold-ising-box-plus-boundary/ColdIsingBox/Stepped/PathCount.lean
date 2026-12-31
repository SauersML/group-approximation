/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Paths

/-!
# The carried paths satisfy the conditions on paths with labels

The label of a step is the group together with the label of the flat step.

* `moved_lift`, `few_lift`: what is known of a flat state is known of the carried state.
* `card_carried`: a configuration contains only few of the states with a given label.
* `stepLabelled`: **the carried paths form a family of paths with labels**, if the condition on
  the masses holds.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd bdry spins ind cost touching NoBubble Isolated Escapes)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder mem_cylinder InSlab groupsOf groupExcess)
open ColdIsing.GroupSetting (nearCells covered)
open ColdIsing.Removal (Known Trace)
open Stack (stack up Moved Around)
open Pieces (Over Of Inside)
open Bubbles (Labelled Carries massOf)

variable {k : ℕ} {g : Cell k → ℤ} {G : Finset (Cell k → Col)} {U W : Finset (Site (k + 1))}

/-! ## 1. Moving the sites inside the columns -/

theorem moved_lift (hk : 2 ≤ k) (hg : Tame g) (hA : Apart g (baseWall g U) (walls g U) G)
    (haway : Away g U G W) {C K : Set (Cell k)} {θ : Cell k → ℤ → ℤ}
    (h : Moved C K (fun v z ↦ spins (Frame.ground k) (flatOf g U) (up v z))
      (fun v z ↦ spins (Frame.ground k) W (up v z)) θ) :
    ∃ θ', Moved C K (fun v z ↦ spins (ground g) U (up v z))
      (fun v z ↦ spins (ground g) (liftState g U W) (up v z)) θ' := by
  obtain ⟨b, hb⟩ : ∃ b, b = baseWall g U := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ' : Cell k → ℤ → ℤ, ∀ v z, θ' v z =
      if Regular (b v) then θ v (z - height (b v)) + height (b v) else z :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hU : ∀ v : Cell k, Regular (b v) → ∀ z, spins (ground g) U (up v z) =
      spins (Frame.ground k) (flatOf g U) (up v (z - height (b v))) := fun v hv z ↦ by
    rw [hb] at hv ⊢
    exact spins_regular hk hg hv z
  have hW : ∀ v : Cell k, Regular (b v) → ∀ z, spins (ground g) (liftState g U W) (up v z) =
      spins (Frame.ground k) W (up v (z - height (b v))) := fun v hv z ↦ by
    rw [hb] at hv ⊢
    exact spins_liftState hk hg hv W z
  have hunc : ∀ v : Cell k, ¬ Regular (b v) → v ∉ covered G := fun v hv hc ↦ by
    rw [hb] at hv
    exact hv (regular_covered hk hA hc)
  have hsame : ∀ v : Cell k, ¬ Regular (b v) → ∀ z,
      spins (ground g) (liftState g U W) (up v z) = spins (ground g) U (up v z) :=
    fun v hv z ↦ spins_liftState_same (haway.column (hunc v hv)) z
  have hflat : ∀ v : Cell k, ¬ Regular (b v) → ∀ z,
      spins (Frame.ground k) W (up v z) = spins (Frame.ground k) (flatOf g U) (up v z) := by
    intro v hv z
    change _ + ind W (site v z) = _ + ind (flatOf g U) (site v z)
    unfold ind
    exact congrArg _ (ite_congr (propext (haway.column (hunc v hv) z)) (fun _ ↦ rfl)
      fun _ ↦ rfl)
  obtain ⟨M, hM⟩ := h.bound
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  refine ⟨θ', ⟨M, fun v z ↦ ?_⟩, fun v y ↦ ?_, fun u ↦ ?_⟩
  · rw [hθ']
    split_ifs
    · have e : θ v (z - height (b v)) + height (b v) - z =
          θ v (z - height (b v)) - (z - height (b v)) := by omega
      rw [e]
      exact hM _ _
    · rw [sub_self, abs_zero]
      exact hM₀
  · by_cases hv : Regular (b v)
    · rcases h.onto v (y - height (b v)) with ⟨z, hz⟩ | ⟨h₁, z, hz⟩
      · refine Or.inl ⟨z + height (b v), ?_⟩
        rw [hθ', if_pos hv, add_sub_cancel_right, hz]
        omega
      · refine Or.inr ⟨?_, z + height (b v), ?_⟩
        · change spins (ground g) (liftState g U W) (up v y) =
            spins (ground g) (liftState g U W) (up v (y + 1))
          rw [hW v hv, hW v hv, show y + 1 - height (b v) = y - height (b v) + 1 by omega]
          exact h₁
        · rw [hθ', if_pos hv, add_sub_cancel_right, hz]
          omega
    · exact Or.inl ⟨y, by rw [hθ', if_neg hv]⟩
  · rcases h.around u with hc | ⟨hst, m, hm⟩
    · exact Or.inl hc
    have hzero : (∀ v, Around u v → ∀ z, θ v z = z + m) → ∀ v, Around u v → ¬ Regular (b v) →
        m = 0 := by
      intro hm' v hv hr
      obtain ⟨ρ, hρ⟩ := flat_column (flatOf g U)
      refine exact_shift_eq_zero (f := fun z ↦ spins (Frame.ground k) (flatOf g U) (up v z))
        (fun z ↦ ?_) (hρ v).1 (hρ v).2
      have e : spins (Frame.ground k) (flatOf g U) (up v z) =
          spins (Frame.ground k) W (up v (θ v z)) := hst v hv z
      rw [hm' v hv, hflat v hr] at e
      exact e
    have hone : (∀ v, Around u v → ∀ z, z + m - 1 ≤ θ v z ∧ θ v z ≤ z + m + 1) →
        ∀ v, Around u v → ¬ Regular (b v) → -1 ≤ m ∧ m ≤ 1 := by
      intro hm' v hv hr
      obtain ⟨ρ, hρ⟩ := flat_column (flatOf g U)
      refine shift_eq_zero (f := fun z ↦ spins (Frame.ground k) (flatOf g U) (up v z))
        (θ := θ v) (fun z ↦ ?_) (hρ v).1 (hρ v).2 (hm' v hv)
      have e : spins (Frame.ground k) (flatOf g U) (up v z) =
          spins (Frame.ground k) W (up v (θ v z)) := hst v hv z
      rw [hflat v hr] at e
      exact e
    refine Or.inr ⟨fun v hv z ↦ ?_, m, ?_⟩
    · change spins (ground g) U (up v z) = spins (ground g) (liftState g U W) (up v (θ' v z))
      by_cases hr : Regular (b v)
      · rw [hθ', if_pos hr, hU v hr, hW v hr, add_sub_cancel_right]
        exact hst v hv _
      · rw [hθ', if_neg hr, hsame v hr]
    · rcases hm with hm | ⟨hK, hm⟩
      · refine Or.inl fun v hv z ↦ ?_
        by_cases hr : Regular (b v)
        · rw [hθ', if_pos hr, hm v hv]
          omega
        · rw [hθ', if_neg hr, hzero hm v hv hr, add_zero]
      · refine Or.inr ⟨hK, fun v hv z ↦ ?_⟩
        by_cases hr : Regular (b v)
        · rw [hθ', if_pos hr]
          have h' := hm v hv (z - height (b v))
          omega
        · rw [hθ', if_neg hr]
          have h' := hone hm v hv hr
          omega

/-! ## 2. Plaquettes -/

theorem within_two {y y' : Cell k} (h : Within G 1 y) (h' : ∀ j, |y' j - y j| ≤ 1) :
    Within G 2 y' := by
  obtain ⟨w, hw, hd⟩ := h
  refine ⟨w, hw, fun j ↦ ?_⟩
  have h₁ := abs_le.1 (hd j)
  have h₂ := abs_le.1 (h' j)
  rw [abs_le]
  constructor <;> omega

/-- Both sites of a plaquette with one site next to the group are within distance two. -/
theorem within_of_of {p : Bond (k + 1)} {y : Site (k + 1)} (hy : Of p y)
    (h : Within G 1 (Fin.tail y)) : Within G 2 (Fin.tail p.1) ∧
      Within G 2 (Fin.tail (p.1 + (Pi.single p.2 1 : Site (k + 1)))) := by
  have hstep := fun j : Fin k ↦ Stack.step_le p.2 j.succ
  have e : ∀ j : Fin k, (Fin.tail (p.1 + (Pi.single p.2 1 : Site (k + 1))) : Cell k) j =
      (Fin.tail p.1 : Cell k) j + (Pi.single p.2 1 : Site (k + 1)) j.succ := fun _ ↦ rfl
  have key : ∀ y' : Site (k + 1), Of p y' → ∀ j : Fin k,
      |(Fin.tail y' : Cell k) j - (Fin.tail y : Cell k) j| ≤ 1 := by
    intro y' hy' j
    have h₁ := hstep j
    have h₂ := e j
    rcases hy with a | a <;> rcases hy' with a' | a' <;> subst a <;> subst a' <;> rw [abs_le] <;>
      constructor <;> omega
  exact ⟨within_two h (key _ (Or.inl rfl)), within_two h (key _ (Or.inr rfl))⟩

theorem few_lift (hk : 2 ≤ k) (hg : Tame g) (hA : Apart g (baseWall g U) (walls g U) G)
    (W : Finset (Site (k + 1))) {Y : Set (Cell k)} (hY : ∀ x ∈ Y, Within G 1 x) {N : ℕ}
    (h : ∀ A : Finset (Bond (k + 1)),
      (∀ p ∈ A, Over Y p ∧ bd (spins (Frame.ground k) W) p ≠ 0) → A.card ≤ N)
    (A : Finset (Bond (k + 1)))
    (hAY : ∀ p ∈ A, Over Y p ∧ bd (spins (ground g) (liftState g U W)) p ≠ 0) : A.card ≤ N := by
  obtain ⟨down, hdown⟩ : ∃ down : Bond (k + 1) → Bond (k + 1), ∀ q,
      down q = (downSite (baseWall g U) q.1, q.2) := ⟨_, fun _ ↦ rfl⟩
  have hup : ∀ q, (upSite (baseWall g U) (down q).1, (down q).2) = q := fun q ↦ by
    rw [hdown]
    change (upSite (baseWall g U) (downSite (baseWall g U) q.1), q.2) = q
    rw [upSite_downSite]
  have hinj : Function.Injective down := fun q q' e ↦ by
    rw [← hup q, ← hup q', e]
  rw [← Finset.card_image_of_injective A hinj]
  refine h _ fun p hp ↦ ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨⟨y, hy, hyY⟩, hne⟩ := hAY q hq
  obtain ⟨y', hy', ey⟩ : ∃ y', Of (down q) y' ∧ (Fin.tail y' : Cell k) = Fin.tail y := by
    rcases hy with e | e
    · refine ⟨(down q).1, Or.inl rfl, ?_⟩
      rw [hdown, e]
      exact tail_downSite _ _
    · refine ⟨(down q).1 + (Pi.single (down q).2 1 : Site (k + 1)), Or.inr rfl, ?_⟩
      rw [hdown, e]
      funext j
      rfl
  have hw : Within G 1 (Fin.tail y') := by
    rw [ey]
    exact hY _ hyY
  have h₂ := within_of_of hy' hw
  refine ⟨⟨y', hy', by rw [ey]; exact hyY⟩, ?_⟩
  rw [← bd_lift hk hg hA W h₂.1 h₂.2, hup]
  exact hne

/-! ## 3. A configuration contains only few of the states -/

theorem constant_far (h01 : ∀ x, g x = 0 ∨ g x = 1) (V : Finset (Site (k + 1))) :
    ∃ ρ : ℤ, ∀ y : Site (k + 1),
      (y 0 < -ρ → spins (ground g) V y = 1) ∧ (ρ ≤ y 0 → spins (ground g) V y = 0) := by
  obtain ⟨ρ, hρ₀, hρ⟩ : ∃ ρ : ℤ, 0 ≤ ρ ∧ ∀ y ∈ V, |y 0| ≤ ρ :=
    ⟨∑ y ∈ V, |y 0|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun y hy ↦
      Finset.single_le_sum (f := fun y : Site (k + 1) ↦ |y 0|) (fun _ _ ↦ abs_nonneg _) hy⟩
  refine ⟨ρ + 2, fun y ↦ ?_⟩
  have h : ρ < |y 0| → spins (ground g) V y =
      ((Walls.flat (g (Fin.tail y)) (y 0) : ℤ) : ZMod 2) := by
    intro h
    have hy : y ∉ V := fun hy ↦ absurd (hρ y hy) (not_le.2 h)
    unfold spins
    rw [Contours.ind_of_notMem hy, add_zero]
    rfl
  have hg := h01 (Fin.tail y)
  constructor
  · intro hy
    rw [h (lt_abs.2 (Or.inr (by omega))), Walls.Compose.flat_of_lt (by omega), Int.cast_one]
  · intro hy
    rw [h (lt_abs.2 (Or.inl (by omega))), Walls.Compose.flat_of_le (by omega), Int.cast_zero]

theorem card_carried (hk : 2 ≤ k) (h01 : ∀ x, g x = 0 ∨ g x = 1) {C K : Set (Cell k)}
    (hfin : (C ∪ K).Finite) (τ : Cell k → ℤ → ZMod 2) {N K' : ℕ} (V : Finset (Site (k + 1)))
    (F : Finset (Finset (Site (k + 1))))
    (hcar : ∀ S ∈ F, Carries (ground g) V S)
    (hmoved : ∀ S ∈ F, ∃ s θ, Moved C K s (fun v z ↦ spins (ground g) S (up v z)) θ ∧
      NoBubble (bd (stack s)))
    (hknown : ∀ S ∈ F, ∀ S' ∈ F, ∀ x ∈ C, ∀ z,
      spins (ground g) S (up x z) = spins (ground g) S' (up x z))
    (hfew : K.Nonempty → ∀ S ∈ F, ∀ A : Finset (Bond (k + 1)),
      (∀ p ∈ A, Over (C ∪ K) p ∧ bd (spins (ground g) S) p ≠ 0) → A.card ≤ N)
    (h₁ : 1 ≤ K') (hN : (2 ^ (Pieces.degree k + 1)) ^ N ≤ K') : F.card ≤ K' := by
  have hd : 2 ≤ k + 1 := by omega
  have hiso : ∀ S ∈ F, Isolated (bd (spins (ground g) V)) (bdry (symmDiff S V)) := by
    intro S hS
    have e : spins (spins (ground g) S) (symmDiff S V) = spins (ground g) V := by
      rw [Contours.spins_spins, symmDiff_symmDiff_cancel_left]
    rw [← e]
    exact (Contours.far_iff hd).1 (hcar S hS)
  have hback : ∀ S : Finset (Site (k + 1)),
      spins (spins (ground g) V) (symmDiff S V) = spins (ground g) S := by
    intro S
    rw [Contours.spins_spins, symmDiff_comm S V, symmDiff_symmDiff_cancel_left]
  have hm : ∀ S ∈ F, ∃ s t θ, Moved C K s t θ ∧ NoBubble (bd (stack s)) ∧
      spins (spins (ground g) V) (symmDiff S V) = stack t := by
    intro S hS
    obtain ⟨s, θ, h, hs⟩ := hmoved S hS
    refine ⟨s, _, θ, h, hs, ?_⟩
    rw [hback]
    exact (RearrangePaths.stack_up _).symm
  have hagree : ∀ S ∈ F, ∀ S' ∈ F, ∀ b, Inside C b → b ∈ bdry (symmDiff S V) →
      b ∈ bdry (symmDiff S' V) := by
    intro S hS S' hS' b hb hbS
    have h₃ : bd (spins (ground g) S) b = bd (spins (ground g) S') b := by
      refine Pieces.bd_congr fun y hy ↦ ?_
      have h := hknown S hS S' hS' _ (hb y hy) (y 0)
      have e : up (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
      rwa [e] at h
    rw [← hback S, ← hback S', Contours.bd_spins (spins (ground g) V),
      Contours.bd_spins (spins (ground g) V)] at h₃
    have h₄ := add_left_cancel h₃
    rw [Contours.ind_of_mem hbS] at h₄
    exact Contours.ind_ne_zero.1 (by rw [← h₄]; exact one_ne_zero)
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine (Finset.card_le_one.2 fun S hS S' hS' ↦ ?_).trans h₁
    refine symmDiff_left_injective V (RearrangePaths.eq_of_isolated (by omega) (C := C)
      (hiso S hS) (hiso S' hS') (hK ▸ hm S hS) (hK ▸ hm S' hS') fun b hb ↦
        ⟨hagree S hS S' hS' b hb, hagree S' hS' S hS b hb⟩)
  · obtain ⟨ρ, hρ⟩ := constant_far h01 V
    obtain ⟨B, hB⟩ := SweepPaths.exists_plaquettes hfin.toFinset hρ
    rw [hfin.coe_toFinset] at hB
    have h := Pieces.card_states_le (D := k) (by omega) (C := C) (K := K) (spins (ground g) V)
      (F.image fun S ↦ symmDiff S V) B hB (fun W hW ↦ ?_) (fun W hW ↦ ?_)
      (fun W hW W' hW' b hb hbW ↦ ?_) (N := N) (fun W hW ↦ ?_)
    · rw [Finset.card_image_of_injective _ (symmDiff_left_injective V)] at h
      have h' : (((2 ^ (Pieces.degree k + 1)) ^ N : ℕ) : ℝ) ≤ K' := Nat.cast_le.2 hN
      push_cast at h'
      exact Nat.cast_le.1 (h.trans h')
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hW
      exact hiso S hS
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hW
      exact hm S hS
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hW
      obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 hW'
      exact hagree S hS S' hS' b hb hbW
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hW
      refine hfew hK S hS _ fun p hp ↦ ?_
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.1 hp
      obtain ⟨h₃, h₄⟩ := (hB p).1 hp₁
      refine ⟨h₃, ?_⟩
      rw [← hback S, Contours.bd_spins, Contours.ind_of_notMem hp₂, add_zero]
      exact h₄

/-! ## 4. The family of the carried paths -/

variable {m : ℕ}

/-- What is used of the flat paths. -/
structure FlatPaths (β : ℝ) (D : Finset (Site (m + 1 + 1)))
    (T : Finset (Finset (Site (m + 1 + 1)))) (K : ℕ) {Lab : Type}
    (len : Frame.Pairs (m + 1) → ℕ) (W : Frame.Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1)))
    (v : Frame.Pairs (m + 1) → ℕ → Site (m + 1 + 1)) (label : Frame.Pairs (m + 1) → ℕ → Lab)
    (r M N : ℕ) (𝒥 : Finset (Finset (Cell (m + 1)))) (C₀ C₁ : Lab → Set (Cell (m + 1)))
    (τ : Lab → Bool → Cell (m + 1) → ℤ → ZMod 2) : Prop where
  labelled : Labelled β (Frame.ground (m + 1)) D (T.sigma groupsOf) K len W v label
  first : ∀ V ∈ T, ∀ G ∈ groupsOf V, W ⟨V, G⟩ 0 = V
  last : ∀ V ∈ T, ∀ G ∈ groupsOf V, W ⟨V, G⟩ (len ⟨V, G⟩) = Frame.remove V G
  trace : ∀ V ∈ T, ∀ G ∈ groupsOf V, ∀ j ≤ len ⟨V, G⟩, Trace r M N 𝒥 D V G (W ⟨V, G⟩ j)
  known : ∀ V ∈ T, ∀ G ∈ groupsOf V, ∀ j < len ⟨V, G⟩, ∀ b : Bool,
    Known (C₀ (label ⟨V, G⟩ j)) (C₁ (label ⟨V, G⟩ j)) (τ (label ⟨V, G⟩ j) b)
      ((2 * (m + 1) + 1) * N) V G (W ⟨V, G⟩ (j + b.toNat))
  count : (2 ^ (Pieces.degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤ K

variable {g : Cell (m + 1) → ℤ} {b₀ : Cell (m + 1) → Col} {β : ℝ}
  {D Ds : Finset (Site (m + 1 + 1))} {T Ts : Finset (Finset (Site (m + 1 + 1)))} {K K' NG : ℕ}
  {Lab : Type} {len : Frame.Pairs (m + 1) → ℕ}
  {W : Frame.Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1))}
  {v : Frame.Pairs (m + 1) → ℕ → Site (m + 1 + 1)} {label : Frame.Pairs (m + 1) → ℕ → Lab}
  {r M N : ℕ} {𝒥 : Finset (Finset (Cell (m + 1)))} {C₀ C₁ : Lab → Set (Cell (m + 1))}
  {τ : Lab → Bool → Cell (m + 1) → ℤ → ZMod 2}

/-- The stepped interfaces whose paths are carried over. -/
structure Carried (g : Cell (m + 1) → ℤ) (b₀ : Cell (m + 1) → Col)
    (T Ts : Finset (Finset (Site (m + 1 + 1)))) (D Ds : Finset (Site (m + 1 + 1))) : Prop where
  two : 2 ≤ m + 1
  tame : Tame g
  zero_or_one : ∀ x, g x = 0 ∨ g x = 1
  base : ∀ U ∈ Ts, baseWall g U = b₀
  interface : ∀ U ∈ Ts, IsInterface (cols g U) ∧ NoBubble (bd (spins (ground g) U))
  flat : ∀ U ∈ Ts, flatOf g U ∈ T
  apart : ∀ U ∈ Ts, ∀ G ∈ stdGroups g U, Apart g (baseWall g U) (walls g U) G
  inside : ∀ U ∈ Ts, U ⊆ Ds
  room : ∀ U ∈ Ts, ∀ G ∈ stdGroups g U, ∀ w ∈ D, (Fin.tail w : Cell (m + 1)) ∈ covered G →
    upSite (baseWall g U) w ∈ Ds

/-- The flat pair that belongs to a stepped one. -/
noncomputable def flatPair (g : Cell (m + 1) → ℤ) (i : Frame.Pairs (m + 1)) :
    Frame.Pairs (m + 1) :=
  ⟨flatOf g i.1, i.2⟩

/-- The states of the carried paths. -/
noncomputable def upPath (g : Cell (m + 1) → ℤ)
    (W : Frame.Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1))) (i : Frame.Pairs (m + 1)) (j : ℕ) :
    Finset (Site (m + 1 + 1)) :=
  liftState g i.1 (W (flatPair g i) j)

theorem Carried.pair (h : Carried g b₀ T Ts D Ds) {i : Frame.Pairs (m + 1)}
    (hi : i ∈ Ts.sigma fun U ↦ stdGroups g U) :
    i.1 ∈ Ts ∧ i.2 ∈ stdGroups g i.1 ∧ flatOf g i.1 ∈ T ∧ i.2 ∈ groupsOf (flatOf g i.1) ∧
      flatPair g i ∈ T.sigma groupsOf := by
  obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
  have h₁ := mem_groupsOf_flatOf h.two h.tame hG
  exact ⟨hU, hG, h.flat _ hU, h₁, Finset.mem_sigma.2 ⟨h.flat _ hU, h₁⟩⟩

theorem Carried.injective (h : Carried g b₀ T Ts D Ds) {i i' : Frame.Pairs (m + 1)}
    (hi : i ∈ Ts.sigma fun U ↦ stdGroups g U) (hi' : i' ∈ Ts.sigma fun U ↦ stdGroups g U)
    (e : flatPair g i = flatPair g i') : i = i' := by
  have hk : 2 ≤ m + 1 := h.two
  obtain ⟨hU, -⟩ := h.pair hi
  obtain ⟨hU', -⟩ := h.pair hi'
  obtain ⟨U, G⟩ := i
  obtain ⟨U', G'⟩ := i'
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
  have e₃ : U = U' := by
    have a := lift_flatOf hk h.tame U
    have a' := lift_flatOf hk h.tame U'
    change U ∈ Ts at hU
    change U' ∈ Ts at hU'
    change flatOf g U = flatOf g U' at e₁
    rw [h.base U hU] at a
    rw [h.base U' hU', ← e₁] at a'
    exact a.symm.trans a'
  subst e₃
  cases e₂
  rfl

/-- The flat states are as the flat interface away from the group. -/
theorem Carried.away (h : Carried g b₀ T Ts D Ds)
    (f : FlatPaths β D T K len W v label r M N 𝒥 C₀ C₁ τ) {i : Frame.Pairs (m + 1)}
    (hi : i ∈ Ts.sigma fun U ↦ stdGroups g U) {j : ℕ} (hj : j ≤ len (flatPair g i)) :
    Away g i.1 i.2 (W (flatPair g i) j) ∧ W (flatPair g i) j ⊆ D := by
  obtain ⟨-, -, hV, hG, hp⟩ := h.pair hi
  exact ⟨(f.trace _ hV _ hG j hj).away, f.labelled.inside _ hp j hj⟩

/-- **The carried paths satisfy the conditions on paths with labels.** -/
theorem stepLabelled (h : Carried g b₀ T Ts D Ds)
    (f : FlatPaths β D T K len W v label r M N 𝒥 C₀ C₁ τ)
    (hNG : ∀ (y : Cell (m + 1)) (𝒢 : Finset (Finset (Cell (m + 1) → Col))),
      (∀ G ∈ 𝒢, ∃ U ∈ Ts, G ∈ stdGroups g U ∧ y ∈ covered G) → 𝒢.card ≤ NG)
    (hK : K ≤ K') (hKG : NG * K ≤ K')
    (hmass : ∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, ∀ j ≤ len (flatPair g i),
      massOf β (ground g) Ds (upPath g W i 0) ≤
        K' * massOf β (ground g) Ds (upPath g W i j)) :
    Labelled β (ground g) Ds (Ts.sigma fun U ↦ stdGroups g U) K'
      (fun i ↦ len (flatPair g i)) (upPath g W)
      (fun i j ↦ upSite b₀ (v (flatPair g i) j))
      (fun i j ↦ (i.2, label (flatPair g i) j)) := by
  have hk : 2 ≤ m + 1 := h.two
  have hK₁ : 1 ≤ K' :=
    (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))).trans (f.count.trans hK)
  -- a step which changes the state
  have hchange : ∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, ∀ j < len (flatPair g i),
      upPath g W i (j + 1) ≠ upPath g W i j →
        v (flatPair g i) j ∈ D ∧ (Fin.tail (v (flatPair g i) j) : Cell (m + 1)) ∈ covered i.2 ∧
          upPath g W i (j + 1) = symmDiff (upPath g W i j) {upSite b₀ (v (flatPair g i) j)} := by
    intro i hi j hj hne
    obtain ⟨hU, -, -, -, hp⟩ := h.pair hi
    rcases f.labelled.step _ hp j hj with e | ⟨hv, e⟩
    · exact absurd (congrArg (liftState g i.1) e) hne
    have ha := (h.away f hi hj.le).1
    have ha' := (h.away f hi (Nat.succ_le_of_lt hj)).1
    refine ⟨hv, ?_, ?_⟩
    · refine tail_mem_covered ha' ha fun hiff ↦ ?_
      rw [e, Finset.mem_symmDiff, Finset.mem_singleton] at hiff
      tauto
    · unfold upPath liftState
      rw [e, ← symmDiff_assoc (flatOf g i.1), Finset.image_symmDiff _ _ (upSite_injective _),
        Finset.image_singleton, symmDiff_assoc, h.base _ hU]
  have hinside : ∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, ∀ j ≤ len (flatPair g i),
      upPath g W i j ⊆ Ds := by
    intro i hi j hj y hy
    obtain ⟨hU, hG, -⟩ := h.pair hi
    rcases Finset.mem_symmDiff.1 hy with ⟨hy, -⟩ | ⟨hy, -⟩
    · exact h.inside _ hU hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hWD⟩ := h.away f hi hj
    obtain ⟨ha₀, hFD⟩ := h.away f hi (Nat.zero_le _)
    have e₀ : W (flatPair g i) 0 = flatOf g i.1 := by
      obtain ⟨-, -, hV, hG', -⟩ := h.pair hi
      exact f.first _ hV _ hG'
    rw [e₀] at hFD
    have hwD : w ∈ D := by
      rcases Finset.mem_symmDiff.1 hw with ⟨hw, -⟩ | ⟨hw, -⟩
      · exact hFD hw
      · exact hWD hw
    refine h.room _ hU _ hG w hwD (tail_mem_covered (g := g) (U := i.1)
      (W₁ := flatOf g i.1) (fun _ _ ↦ Iff.rfl) ha fun hiff ↦ ?_)
    rw [Finset.mem_symmDiff] at hw
    tauto
  refine
    { short := fun i hi ↦ (f.labelled.short _ (h.pair hi).2.2.2.2).trans hK
      inside := hinside
      step := fun i hi j hj ↦ ?_
      mass := hmass
      starts := fun r' hr' l V ↦ ?_
      labels := fun y _ ↦ ?_
      sets := fun r' hr' V _ l ↦ ?_ }
  · by_cases hne : upPath g W i (j + 1) = upPath g W i j
    · exact Or.inl hne
    obtain ⟨-, -, e⟩ := hchange i hi j hj hne
    refine Or.inr ⟨?_, e⟩
    have hmem : upSite b₀ (v (flatPair g i) j) ∈ upPath g W i (j + 1) ∨
        upSite b₀ (v (flatPair g i) j) ∈ upPath g W i j := by
      rw [e, Finset.mem_symmDiff, Finset.mem_singleton]
      tauto
    rcases hmem with a | a
    · exact hinside i hi _ (Nat.succ_le_of_lt hj) a
    · exact hinside i hi _ hj.le a
  · -- the steps with a given label that begin at a given set
    set F := ((Ts.sigma fun U ↦ stdGroups g U).sigma fun i ↦
      Finset.range (len (flatPair g i))).filter fun q ↦
        (q.1.2, label (flatPair g q.1) q.2) = l ∧ upPath g W q.1 (q.2 + r') = V with hF
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.ext fun x ↦ ?_)))
      (show F.card ≤ K' from ?_)
    · simp only [hF, Finset.mem_filter, Finset.mem_image, Finset.mem_sigma]
    rcases F.eq_empty_or_nonempty with e | ⟨q₀, hq₀⟩
    · rw [e, Finset.card_empty]
      exact Nat.zero_le _
    have hmem : ∀ q ∈ F, q.1 ∈ (Ts.sigma fun U ↦ stdGroups g U) ∧
        q.2 < len (flatPair g q.1) ∧ q.1.2 = l.1 ∧ label (flatPair g q.1) q.2 = l.2 ∧
          upPath g W q.1 (q.2 + r') = V := by
      intro q hq
      rw [hF] at hq
      obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.1 hq
      obtain ⟨h₄, h₅⟩ := Finset.mem_sigma.1 h₁
      exact ⟨h₄, Finset.mem_range.1 h₅, congrArg Prod.fst h₂, congrArg Prod.snd h₂, h₃⟩
    -- all these steps have the same flat state
    have hsame : ∀ q ∈ F, W (flatPair g q.1) (q.2 + r') = W (flatPair g q₀.1) (q₀.2 + r') := by
      intro q hq
      obtain ⟨hi, hj, hG, -, hV⟩ := hmem q hq
      obtain ⟨hi₀, hj₀, hG₀, -, hV₀⟩ := hmem q₀ hq₀
      have ha := (h.away f hi (show q.2 + r' ≤ _ by omega)).1
      have ha₀ := (h.away f hi₀ (show q₀.2 + r' ≤ _ by omega)).1
      have hU := (h.pair hi).1
      have hU₀ := (h.pair hi₀).1
      refine GroupSetting.spins_injective (η := Frame.ground (m + 1)) (funext fun y ↦ ?_)
      obtain ⟨x, hx⟩ : ∃ x : Cell (m + 1), x = Fin.tail y := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = y 0 := ⟨_, rfl⟩
      have ey : y = site x z := by rw [hx, hz, site_tail]
      rw [ey]
      have eV : upPath g W q.1 (q.2 + r') = upPath g W q₀.1 (q₀.2 + r') := hV.trans hV₀.symm
      by_cases hc : x ∈ covered q.1.2
      · have hc₀ : x ∈ covered q₀.1.2 := by rwa [hG₀, ← hG]
        have hr := regular_covered hk (h.apart _ hU _ (h.pair hi).2.1) hc
        have hr₀ := regular_covered hk (h.apart _ hU₀ _ (h.pair hi₀).2.1) hc₀
        have a := spins_liftState hk h.tame hr (W (flatPair g q.1) (q.2 + r'))
          (z + height (b₀ x))
        have a₀ := spins_liftState hk h.tame hr₀ (W (flatPair g q₀.1) (q₀.2 + r'))
          (z + height (b₀ x))
        rw [h.base _ hU, add_sub_cancel_right] at a
        rw [h.base _ hU₀, add_sub_cancel_right] at a₀
        rw [← a, ← a₀]
        exact congrArg (fun S ↦ spins (ground g) S (site x (z + height (b₀ x)))) eV
      · have hc₀ : x ∉ covered q₀.1.2 := by rwa [hG₀, ← hG]
        have hUx : cols g q.1.1 x = cols g q₀.1.1 x := by
          funext z'
          have a := spins_liftState_same (ha.column hc) z'
          have a₀ := spins_liftState_same (ha₀.column hc₀) z'
          refine (cols_eq_iff_mem g _ _ x z').2 ?_
          have e : spins (ground g) q.1.1 (site x z') = spins (ground g) q₀.1.1 (site x z') :=
            a.symm.trans ((congrArg (fun S ↦ spins (ground g) S (site x z')) eV).trans a₀)
          have e' : ind q.1.1 (site x z') = ind q₀.1.1 (site x z') := add_left_cancel e
          change site x z' ∈ q.1.1 ↔ site x z' ∈ q₀.1.1
          by_cases a₁ : site x z' ∈ q.1.1 <;> by_cases a₂ : site x z' ∈ q₀.1.1 <;>
            simp_all [ind]
        have hflat : cols 0 (flatOf g q.1.1) x = cols 0 (flatOf g q₀.1.1) x := by
          have key : ∀ U ∈ Ts, Compatible b₀ (cols 0 (flatOf g U)) ∧
              cols g U = graft b₀ (cols 0 (flatOf g U)) := by
            intro U hU
            have h' := graft_conf hk (isFamily_walls hk h.tame U)
            rw [cols_eq_compose hk h.tame, ← cols_flatOf hk h.tame U, h.base U hU] at h'
            exact h'
          obtain ⟨c₁, e₁⟩ := key _ hU
          obtain ⟨c₂, e₂⟩ := key _ hU₀
          obtain ⟨a₁, ha₁⟩ : ∃ a : Cell (m + 1) → Col, ∀ y, a y =
              if y = x then cols 0 (flatOf g q.1.1) x else Walls.flat 0 := ⟨_, fun _ ↦ rfl⟩
          obtain ⟨a₂, ha₂⟩ : ∃ a : Cell (m + 1) → Col, ∀ y, a y =
              if y = x then cols 0 (flatOf g q₀.1.1) x else Walls.flat 0 := ⟨_, fun _ ↦ rfl⟩
          have hbase : ∀ y, IsColumn (b₀ y) := fun y ↦ by
            rw [← h.base _ hU]
            exact (isFamily_walls hk h.tame q.1.1).config.column y
          have hcomp : ∀ (a : Cell (m + 1) → Col) (c : Col), (∀ y, a y =
              if y = x then c else Walls.flat 0) → (Regular (b₀ x) ∨ Regular c) →
              Compatible b₀ a := by
            intro a c ha hc y
            rw [ha]
            split_ifs with e
            · rw [e]
              exact hc
            · exact Or.inr ⟨0, rfl⟩
          have e : graft b₀ a₁ = graft b₀ a₂ := by
            funext y
            by_cases e : y = x
            · have g₁ : graft b₀ a₁ x = graft b₀ (cols 0 (flatOf g q.1.1)) x := by
                unfold graft
                rw [ha₁, if_pos rfl]
              have g₂ : graft b₀ a₂ x = graft b₀ (cols 0 (flatOf g q₀.1.1)) x := by
                unfold graft
                rw [ha₂, if_pos rfl]
              rw [e, g₁, g₂, ← e₁, ← e₂]
              exact hUx
            · unfold graft
              rw [ha₁, ha₂, if_neg e, if_neg e]
          have h' := congrFun (graft_injective hbase (hcomp a₁ _ ha₁ (c₁ x))
            (hcomp a₂ _ ha₂ (c₂ x)) e) x
          rwa [ha₁, ha₂, if_pos rfl, if_pos rfl] at h'
        have hm : (site x z ∈ flatOf g q.1.1 ↔ site x z ∈ flatOf g q₀.1.1) :=
          (cols_eq_iff_mem 0 _ _ x z).1 (congrFun hflat z)
        have hm' := (ha.column hc z).trans (hm.trans (ha₀.column hc₀ z).symm)
        unfold spins ind
        exact congrArg _ (ite_congr (propext hm') (fun _ ↦ rfl) fun _ ↦ rfl)
    have hflatK := f.labelled.starts r' hr' l.2 (W (flatPair g q₀.1) (q₀.2 + r'))
    refine le_trans ?_ (hflatK.trans hK)
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨flatPair g q.1, q.2⟩) (fun q hq ↦ ?_)
      fun q hq q' hq' e ↦ ?_
    · have hq' := Finset.mem_coe.1 hq
      obtain ⟨hi, hj, -, hl, -⟩ := hmem q hq'
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_sigma.2
        ⟨(h.pair hi).2.2.2.2, Finset.mem_range.2 hj⟩, hl, hsame q hq'⟩)
    · obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
      have e₃ := h.injective (hmem q (Finset.mem_coe.1 hq)).1
        (hmem q' (Finset.mem_coe.1 hq')).1 e₁
      exact Sigma.ext e₃ e₂
  · -- the labels of the steps in which a given site changes
    set L := (((Ts.sigma fun U ↦ stdGroups g U).sigma fun i ↦
      Finset.range (len (flatPair g i))).filter fun q ↦
        upPath g W q.1 (q.2 + 1) ≠ upPath g W q.1 q.2 ∧
          upSite b₀ (v (flatPair g q.1) q.2) = y).image
      fun q ↦ (q.1.2, label (flatPair g q.1) q.2) with hL
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.ext fun x ↦ ?_)))
      (show L.card ≤ K' from ?_)
    · simp only [hL, Finset.mem_filter, Finset.mem_image, Finset.mem_sigma]
    have hmem : ∀ l ∈ L, ∃ i ∈ Ts.sigma fun U ↦ stdGroups g U, ∃ j < len (flatPair g i),
        W (flatPair g i) (j + 1) ≠ W (flatPair g i) j ∧ v (flatPair g i) j = downSite b₀ y ∧
          v (flatPair g i) j ∈ D ∧ (Fin.tail y : Cell (m + 1)) ∈ covered i.2 ∧
            (i.2, label (flatPair g i) j) = l := by
      intro l hl
      rw [hL] at hl
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hl
      obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.1 hq
      obtain ⟨h₄, h₅⟩ := Finset.mem_sigma.1 h₁
      have h₆ := hchange q.1 h₄ q.2 (Finset.mem_range.1 h₅) h₂
      refine ⟨q.1, h₄, q.2, Finset.mem_range.1 h₅,
        fun e' ↦ h₂ (congrArg (liftState g q.1.1) e'), ?_, h₆.1, ?_, e⟩
      · rw [← h₃, downSite_upSite]
      · rw [← h₃, tail_upSite]
        exact h₆.2.1
    rcases L.eq_empty_or_nonempty with e | ⟨l₀, hl₀⟩
    · rw [e, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨-, -, -, -, -, e₀, hD₀, -⟩ := hmem l₀ hl₀
    rw [e₀] at hD₀
    have hflatK := f.labelled.labels (downSite b₀ y) hD₀
    set 𝒢 := L.image Prod.fst with h𝒢
    set Lf := (((T.sigma groupsOf).sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      W q.1 (q.2 + 1) ≠ W q.1 q.2 ∧ v q.1 q.2 = downSite b₀ y).image
        fun q ↦ label q.1 q.2 with hLf
    have hsub : L ⊆ 𝒢 ×ˢ Lf := by
      intro l hl
      refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hl, ?_⟩
      obtain ⟨i, hi, j, hj, hne, hv, -, -, e⟩ := hmem l hl
      rw [hLf]
      refine Finset.mem_image.2 ⟨⟨flatPair g i, j⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2
        ⟨(h.pair hi).2.2.2.2, Finset.mem_range.2 hj⟩, hne, hv⟩, ?_⟩
      exact congrArg Prod.snd e
    have h𝒢le : 𝒢.card ≤ NG := by
      refine hNG (Fin.tail y) 𝒢 fun G hG ↦ ?_
      rw [h𝒢] at hG
      obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hG
      obtain ⟨i, hi, -, -, -, -, -, hc, e'⟩ := hmem l hl
      have e'' : i.2 = G := (congrArg Prod.fst e').trans e
      exact ⟨i.1, (h.pair hi).1, e'' ▸ (h.pair hi).2.1, e'' ▸ hc⟩
    have hLfle : Lf.card ≤ K := by
      rw [hLf]
      exact hflatK
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact (Nat.mul_le_mul h𝒢le hLfle).trans hKG
  · -- the states that a configuration contains
    set F := (((Ts.sigma fun U ↦ stdGroups g U).sigma fun i ↦
      Finset.range (len (flatPair g i))).filter fun q ↦
        (q.1.2, label (flatPair g q.1) q.2) = l ∧
          Carries (ground g) V (upPath g W q.1 (q.2 + r'))).image
      fun q ↦ upPath g W q.1 (q.2 + r') with hF
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.ext fun x ↦ ?_)))
      (show F.card ≤ K' from ?_)
    · simp only [hF, Finset.mem_filter, Finset.mem_image, Finset.mem_sigma]
    obtain ⟨b, hb⟩ : ∃ b : Bool, b.toNat = r' := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr' with e | e
      · exact ⟨false, e.symm⟩
      · exact ⟨true, e.symm⟩
    -- what is known of these states
    have hmem : ∀ S ∈ F, Carries (ground g) V S ∧ ∃ i ∈ Ts.sigma fun U ↦ stdGroups g U,
        i.2 = l.1 ∧ ∃ X : Finset (Site (m + 1 + 1)), S = liftState g i.1 X ∧ Away g i.1 i.2 X ∧
          Known (C₀ l.2) (C₁ l.2) (τ l.2 b) ((2 * (m + 1) + 1) * N) (flatOf g i.1) i.2 X := by
      intro S hS
      rw [hF] at hS
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hS
      obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.1 hq
      obtain ⟨h₄, h₅⟩ := Finset.mem_sigma.1 h₁
      have hj := Finset.mem_range.1 h₅
      obtain ⟨-, -, hV, hG, -⟩ := h.pair h₄
      have hbr : q.2 + r' ≤ len (flatPair g q.1) := by omega
      have hkn := f.known _ hV _ hG q.2 hj b
      have el : label (flatPair g q.1) q.2 = l.2 := congrArg Prod.snd h₂
      change Known (C₀ (label (flatPair g q.1) q.2)) (C₁ (label (flatPair g q.1) q.2))
        (τ (label (flatPair g q.1) q.2) b) _ (flatOf g q.1.1) q.1.2
        (W (flatPair g q.1) (q.2 + b.toNat)) at hkn
      rw [el, hb] at hkn
      exact ⟨e ▸ h₃, q.1, h₄, congrArg Prod.fst h₂, _, e.symm, (h.away f h₄ hbr).1, hkn⟩
    rcases F.eq_empty_or_nonempty with e | ⟨S₀, hS₀⟩
    · rw [e, Finset.card_empty]
      exact Nat.zero_le _
    have hnear : ∀ x ∈ C₀ l.2 ∪ C₁ l.2, Within l.1 1 x := by
      intro x hx
      obtain ⟨-, i, -, hG, X, -, -, hkn⟩ := hmem S₀ hS₀
      rw [← hG]
      exact hkn.near x hx
    have hfin : (C₀ l.2 ∪ C₁ l.2).Finite := by
      refine ((SweepPaths.nearby (nearCells l.1 ∪ covered l.1) 1).finite_toSet).subset
        fun x hx ↦ ?_
      obtain ⟨w, hw, hd⟩ := hnear x hx
      exact Finset.mem_coe.2 (SweepPaths.mem_nearby.2 ⟨w, Finset.mem_union.2 hw, hd⟩)
    refine card_carried hk h.zero_or_one (C := C₀ l.2) (K := C₁ l.2) hfin
      (fun x z ↦ τ l.2 b x (z - height (b₀ x))) (N := (2 * (m + 1) + 1) * N) V F
      (fun S hS ↦ (hmem S hS).1) (fun S hS ↦ ?_) (fun S hS S' hS' x hx z ↦ ?_)
      (fun hne S hS A hA ↦ ?_) hK₁ (f.count.trans hK)
    · obtain ⟨-, i, hi, -, X, rfl, ha, hkn⟩ := hmem S hS
      obtain ⟨hU, hG, -⟩ := h.pair hi
      obtain ⟨θ, hθ⟩ := hkn.moved
      obtain ⟨θ', hθ'⟩ := moved_lift hk h.tame (h.apart _ hU _ hG) ha hθ
      refine ⟨_, θ', hθ', ?_⟩
      rw [RearrangePaths.stack_up]
      exact (h.interface _ hU).2
    · have key : ∀ S ∈ F, spins (ground g) S (up x z) = τ l.2 b x (z - height (b₀ x)) := by
        intro S hS
        obtain ⟨-, i, hi, hG, X, rfl, -, hkn⟩ := hmem S hS
        obtain ⟨hU, hG', -⟩ := h.pair hi
        have hw : Within i.2 1 x := by
          rw [hG]
          exact hnear x (Or.inl hx)
        have hr := regular_of_clear hk (clear_within hk (h.apart _ hU _ hG')
          (within_two hw (y' := x) (fun j ↦ by rw [sub_self, abs_zero]; exact zero_le_one)))
        have a := spins_liftState hk h.tame hr X z
        rw [h.base _ hU] at a
        exact a.trans (hkn.known x hx _)
      rw [key S hS, key S' hS']
    · obtain ⟨-, i, hi, hG, X, rfl, -, hkn⟩ := hmem S hS
      obtain ⟨hU, hG', -⟩ := h.pair hi
      refine few_lift hk h.tame (h.apart _ hU _ hG') X (Y := C₀ l.2 ∪ C₁ l.2) (fun x hx ↦ ?_)
        (fun A' hA' ↦ hkn.few hne A' hA') A hA
      rw [hG]
      exact hnear x hx

end ColdIsing.Stepped

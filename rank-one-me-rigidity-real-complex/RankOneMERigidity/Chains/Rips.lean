/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Ordered chains and the acyclicity of the Rips complex of a hyperbolic set

`Ch S j` is the space of real chains on `j`-tuples of points of `S` (so `j = q + 1` in degree `q`,
and `j = 0` carries the augmentation). The main result is `exists_filling`: if `d` satisfies the four
point inequality, has finite balls and coarse geodesics, then every cycle of the Rips complex at a
large scale bounds there.
-/

set_option autoImplicit false

@[expose] public section

namespace RankOneMERigidity.Lib.Chains

open Finsupp Finset

variable {S T : Type*}

/-- Real chains on tuples of `j` points. -/
abbrev Ch (S : Type*) (j : ℕ) := (Fin j → S) →₀ ℝ

/-- The cone from `v`. -/
noncomputable def cone (v : S) (j : ℕ) : Ch S j →ₗ[ℝ] Ch S (j + 1) :=
  lmapDomain ℝ ℝ fun x => Fin.cons v x

/-- The boundary. -/
noncomputable def bd (j : ℕ) : Ch S (j + 1) →ₗ[ℝ] Ch S j :=
  linearCombination ℝ fun x => ∑ i : Fin (j + 1), (-1 : ℝ) ^ (i : ℕ) • single (x ∘ i.succAbove) 1

/-- The chain map of a map of points. -/
noncomputable def push (f : S → T) (j : ℕ) : Ch S j →ₗ[ℝ] Ch T j :=
  lmapDomain ℝ ℝ fun x => f ∘ x

@[simp] theorem cone_single (v : S) {j : ℕ} (x : Fin j → S) (r : ℝ) :
    cone v j (single x r) = single (Fin.cons v x) r := by
  simp [cone]

@[simp] theorem push_single (f : S → T) {j : ℕ} (x : Fin j → S) (r : ℝ) :
    push f j (single x r) = single (f ∘ x) r := by
  simp [push]

theorem bd_single {j : ℕ} (x : Fin (j + 1) → S) :
    bd j (single x 1) = ∑ i : Fin (j + 1), (-1 : ℝ) ^ (i : ℕ) • single (x ∘ i.succAbove) 1 := by
  simp [bd]

theorem push_cone (f : S → T) (v : S) {j : ℕ} (z : Ch S j) :
    push f (j + 1) (cone v j z) = cone (f v) j (push f j z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    have h : f ∘ (Fin.cons v x : Fin (j + 1) → S) = Fin.cons (f v) (f ∘ x) := Fin.comp_cons _ _ _
    simp [h]

theorem bd_cone_zero (v : S) (z : Ch S 0) : bd 0 (cone v 0 z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    rw [← smul_single_one x r, map_smul, map_smul, cone_single, bd_single]
    congr 1
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    exact congrArg (single · (1 : ℝ)) (Subsingleton.elim _ _)

/-- `∂ (v * z) = z - v * ∂ z`. -/
theorem bd_cone (v : S) {j : ℕ} (z : Ch S (j + 1)) :
    bd (j + 1) (cone v (j + 1) z) = z - cone v j (bd j z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single x r =>
    rw [← smul_single_one x r]
    simp only [map_smul, cone_single, ← smul_sub]
    congr 1
    rw [bd_single, bd_single, Fin.sum_univ_succ, map_sum]
    have h0 : (Fin.cons v x : Fin (j + 2) → S) ∘ (0 : Fin (j + 2)).succAbove = x := by
      funext a
      simp
    have h1 : ∀ i : Fin (j + 1), (Fin.cons v x : Fin (j + 2) → S) ∘ i.succ.succAbove =
        Fin.cons v (x ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp
      | succ a => simp
    simp only [Fin.val_zero, pow_zero, one_smul, h0, h1, Fin.val_succ, pow_succ, mul_neg_one,
      neg_smul, sum_neg_distrib, map_smul, cone_single, sub_eq_add_neg]

theorem bd_bd {j : ℕ} (z : Ch S (j + 2)) : bd j (bd (j + 1) z) = 0 := by
  induction j with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single x r =>
      have h : single x r = cone (x 0) 1 (single (Fin.tail x) r) := by
        rw [cone_single, Fin.cons_self_tail]
      rw [h, bd_cone, map_sub, bd_cone_zero, sub_self]
  | succ j ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single x r =>
      have h : single x r = cone (x 0) (j + 2) (single (Fin.tail x) r) := by
        rw [cone_single, Fin.cons_self_tail]
      rw [h, bd_cone, map_sub, bd_cone, ih, map_zero, sub_zero, sub_self]

theorem bd_push (f : S → T) {j : ℕ} (z : Ch S (j + 1)) :
    bd j (push f (j + 1) z) = push f j (bd j z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    rw [← smul_single_one x r]
    simp only [map_smul, push_single, bd_single, map_sum]
    congr 1

/-- The prism between the chain maps of two maps of points. -/
noncomputable def prism (f g : S → T) : (j : ℕ) → Ch S j →ₗ[ℝ] Ch T (j + 1)
  | 0 => 0
  | j + 1 => linearCombination ℝ fun x =>
      cone (f (x 0)) (j + 1) (cone (g (x 0)) j (single (g ∘ Fin.tail x) 1) -
        prism f g j (single (Fin.tail x) 1))

theorem prism_cone (f g : S → T) (v : S) {j : ℕ} (z : Ch S j) :
    prism f g (j + 1) (cone v j z) =
      cone (f v) (j + 1) (cone (g v) j (push g j z) - prism f g j z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, map_sub] at ha hb ⊢; rw [ha, hb]; abel
  | single x r =>
    rw [← smul_single_one x r]
    simp only [map_smul, ← smul_sub]
    congr 1
    rw [cone_single, prism, linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons,
      push_single]

theorem prism_zero (f g : S → T) (z : Ch S 0) : prism f g 0 z = 0 := rfl

theorem bd_prism (f g : S → T) {j : ℕ} (z : Ch S (j + 1)) :
    bd (j + 1) (prism f g (j + 1) z) + prism f g j (bd j z) =
      push g (j + 1) z - push f (j + 1) z := by
  induction j with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
      abel
    | single x r =>
      have h : single x r = cone (x 0) 0 (single (Fin.tail x) r) := by
        rw [cone_single, Fin.cons_self_tail]
      rw [h]
      generalize single (Fin.tail x) r = w
      have e : push f 0 w = push g 0 w := by
        unfold push
        congr 2
        funext x
        exact Subsingleton.elim _ _
      rw [prism_cone, prism_zero, sub_zero, bd_cone, bd_cone_zero, prism_zero, add_zero,
        push_cone, push_cone, e]
  | succ j ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
      abel
    | single x r =>
      have h : single x r = cone (x 0) (j + 1) (single (Fin.tail x) r) := by
        rw [cone_single, Fin.cons_self_tail]
      rw [h]
      generalize single (Fin.tail x) r = w
      have h1 : bd (j + 1) (prism f g (j + 1) w) =
          push g (j + 1) w - push f (j + 1) w - prism f g j (bd j w) := eq_sub_of_add_eq (ih w)
      rw [prism_cone f g, bd_cone, bd_cone, map_sub (bd (j + 1)), bd_cone, bd_push, h1,
        map_sub (prism f g (j + 1)), prism_cone f g, push_cone, push_cone]
      simp only [map_sub]
      abel

/-! ### The Rips complex -/

variable (d : S → S → ℝ) (R : ℝ)

/-- The chain lives on tuples of points pairwise within `R`. -/
def IsRips {j : ℕ} (z : Ch S j) : Prop := ∀ x ∈ z.support, ∀ a b, d (x a) (x b) ≤ R

variable {d R}

theorem isRips_cone {j : ℕ} {z : Ch S j} {o : S} (hz : IsRips d R z) (ho : d o o ≤ R)
    (h : ∀ x ∈ z.support, ∀ a, d o (x a) ≤ R ∧ d (x a) o ≤ R) : IsRips d R (cone o j z) := by
  classical
  intro y hy a b
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mapDomain_support hy)
  cases a using Fin.cases <;> cases b using Fin.cases
  · simpa using ho
  · simpa using (h x hx _).1
  · simpa using (h x hx _).2
  · simpa using hz x hx _ _

/-- The prism of two contiguous maps stays in the Rips complex. -/
theorem prism_support (f g : S → T) {j : ℕ} (z : Ch S j) :
    ∀ y ∈ (prism f g j z).support, ∃ x ∈ z.support, ∀ a, ∃ b, y a = f (x b) ∨ y a = g (x b) := by
  classical
  induction j with
  | zero => intro y hy; simp [prism_zero] at hy
  | succ j ih =>
    intro y hy
    rw [prism, linearCombination_apply] at hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.1 (support_sum hy)
    refine ⟨x, hx, ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mapDomain_support (support_smul hy))
    have h1 : ∀ a, ∃ b, w a = f (x b) ∨ w a = g (x b) := by
      rcases mem_union.1 (support_sub hw) with hw | hw
      · rw [cone_single] at hw
        replace hw := mem_singleton.1 (support_single_subset hw)
        intro a
        subst hw
        cases a using Fin.cases with
        | zero => exact ⟨0, Or.inr rfl⟩
        | succ a => exact ⟨a.succ, Or.inr rfl⟩
      · obtain ⟨x', hx', h⟩ := ih (single (Fin.tail x) 1) w hw
        replace hx' := mem_singleton.1 (support_single_subset hx')
        subst hx'
        intro a
        obtain ⟨b, hb⟩ := h a
        exact ⟨b.succ, hb⟩
    intro a
    cases a using Fin.cases with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ a => simpa using h1 a

/-- The hypotheses on a hyperbolic set. -/
structure IsHyperbolicSet (d : S → S → ℝ) (δ c : ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 0 ≤ d x y
  four : ∀ u v o w, d u w + d o v ≤ max (d u v + d o w) (d u o + d v w) + 2 * δ
  finite : ∀ o r, {x | d o x ≤ r}.Finite
  geodesic : ∀ o v r, 0 ≤ r → r ≤ d o v → ∃ w, d v w ≤ r + c ∧ d o w ≤ d o v - r + c

/-- **Rips.** A cycle of the Rips complex at a large scale bounds in it. -/
theorem exists_filling {δ c : ℝ} (H : IsHyperbolicSet d δ c) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hR : 4 * δ + 2 * c + 2 ≤ R) (o : S) {j : ℕ} (z : Ch S (j + 1)) (hz : IsRips d R z)
    (hbd : bd j z = 0) : ∃ u : Ch S (j + 2), IsRips d R u ∧ bd (j + 1) u = z := by
  classical
  have hR0 : (0 : ℝ) ≤ R := by linarith
  -- the number of points at most as far as `v`
  set rk : S → ℕ := fun v => (H.finite o (d o v)).toFinset.card with hrk
  have hrk_lt : ∀ {v w}, d o w < d o v → rk w < rk v := by
    intro v w h
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Set.Finite.mem_toFinset] at hx ⊢
      exact le_trans hx h.le
    · have : v ∈ (H.finite o (d o w)).toFinset := hsub (by simp)
      rw [Set.Finite.mem_toFinset] at this
      exact absurd (show d o v ≤ d o w from this) (not_le.2 h)
  let verts : Ch S (j + 1) → Finset S := fun z => z.support.biUnion fun x => univ.image x
  have mem_verts : ∀ (z : Ch S (j + 1)) x, x ∈ z.support → ∀ a, x a ∈ verts z := fun z x hx a =>
    mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_univ _)⟩
  -- induction on the total rank of the vertices
  suffices h : ∀ N (z : Ch S (j + 1)), ∑ v ∈ verts z, rk v = N → IsRips d R z → bd j z = 0 →
      ∃ u : Ch S (j + 2), IsRips d R u ∧ bd (j + 1) u = z from h _ z rfl hz hbd
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro z hN hz hbd
    by_cases hfar : ∀ v ∈ verts z, d o v ≤ R / 2
    · refine ⟨cone o (j + 1) z, isRips_cone hz (by rw [H.self]; exact hR0) fun x hx a => ?_, ?_⟩
      · have := hfar _ (mem_verts z x hx a)
        refine ⟨by linarith, ?_⟩
        rw [H.symm]
        linarith
      · rw [bd_cone, hbd, map_zero, sub_zero]
    · push Not at hfar
      obtain ⟨v₀, hv₀, hfar⟩ := hfar
      obtain ⟨v, hv, hmax⟩ := exists_max_image (verts z) (d o) ⟨v₀, hv₀⟩
      have hvR : R / 2 < d o v := lt_of_lt_of_le hfar (hmax _ hv₀)
      obtain ⟨w, hvw, how⟩ := H.geodesic o v (R / 2) (by linarith) hvR.le
      have hlt : d o w < d o v := by linarith
      set g : S → S := fun x => if x = v then w else x with hg
      -- the points of a simplex through `v` are within `R` of `w`
      have key : ∀ x ∈ z.support, ∀ a b, x b = v → d (x a) w ≤ R := by
        intro x hx a b hb
        have h1 : d (x a) v ≤ R := hb ▸ hz x hx a b
        have h2 : d (x a) o ≤ d o v := by
          rw [H.symm]
          exact hmax _ (mem_verts z x hx a)
        have h3 := H.four (x a) v o w
        have h4 : max (d (x a) v + d o w) (d (x a) o + d v w) ≤ d o v + R / 2 + c :=
          max_le (by linarith) (by linarith)
        linarith
      have hpair : ∀ x ∈ z.support, ∀ a b, ∀ p q, (p = x a ∨ p = g (x a)) →
          (q = x b ∨ q = g (x b)) → d p q ≤ R := by
        intro x hx a b p q hp hq
        have hgx : ∀ e, g (x e) ≠ x e → x e = v ∧ g (x e) = w := by
          intro e he
          by_cases h : x e = v
          · exact ⟨h, by simp [hg, h]⟩
          · exact absurd (by simp [hg, h]) he
        have hcase : ∀ e r, (r = x e ∨ r = g (x e)) → r = x e ∨ (r = w ∧ x e = v) := by
          intro e r hr
          rcases hr with hr | hr
          · exact Or.inl hr
          by_cases h : g (x e) = x e
          · exact Or.inl (hr.trans h)
          · exact Or.inr ⟨hr.trans (hgx e h).2, (hgx e h).1⟩
        rcases hcase a p hp with rfl | ⟨rfl, ha⟩ <;> rcases hcase b q hq with rfl | ⟨rfl, hb⟩
        · exact hz x hx a b
        · exact key x hx a b hb
        · rw [H.symm]
          exact key x hx b a ha
        · rw [H.self]
          exact hR0
      -- the pushed chain
      have hsupp : ∀ y ∈ (push g (j + 1) z).support, ∃ x ∈ z.support, g ∘ x = y := by
        intro y hy
        exact mem_image.1 (mapDomain_support hy)
      have hz' : IsRips d R (push g (j + 1) z) := by
        intro y hy a b
        obtain ⟨x, hx, rfl⟩ := hsupp y hy
        exact hpair x hx a b _ _ (Or.inr rfl) (Or.inr rfl)
      have hbd' : bd j (push g (j + 1) z) = 0 := by rw [bd_push, hbd, map_zero]
      have hverts : verts (push g (j + 1) z) ⊆ insert w ((verts z).erase v) := by
        intro p hp
        obtain ⟨y, hy, hp⟩ := mem_biUnion.1 hp
        obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        obtain ⟨x, hx, rfl⟩ := hsupp y hy
        by_cases h : x a = v
        · exact mem_insert.2 (Or.inl (by simp [hg, h]))
        · refine mem_insert_of_mem (mem_erase.2 ⟨by simpa [hg, h] using h, ?_⟩)
          simpa [hg, h] using mem_verts z x hx a
      have hsum : ∑ p ∈ verts (push g (j + 1) z), rk p < N := by
        have h1 : ∑ p ∈ insert w ((verts z).erase v), rk p ≤
            rk w + ∑ p ∈ (verts z).erase v, rk p := by
          by_cases hw : w ∈ (verts z).erase v
          · rw [insert_eq_of_mem hw]
            omega
          · rw [sum_insert hw]
        have h2 := add_sum_erase (verts z) rk hv
        have h3 := hrk_lt hlt
        have h4 := sum_le_sum_of_subset (f := rk) hverts
        omega
      obtain ⟨u, hu, hbu⟩ := ih _ hsum _ rfl hz' hbd'
      have hP := bd_prism (fun x => x) g z
      rw [hbd, map_zero, add_zero] at hP
      have hid : push (fun x : S => x) (j + 1) z = z := by
        unfold push
        exact mapDomain_id
      rw [hid] at hP
      refine ⟨u - prism (fun x => x) g (j + 1) z, fun y hy a b => ?_, ?_⟩
      · rcases mem_union.1 (support_sub hy) with hy | hy
        · exact hu y hy a b
        obtain ⟨x, hx, h⟩ := prism_support _ _ z y hy
        obtain ⟨a', ha'⟩ := h a
        obtain ⟨b', hb'⟩ := h b
        exact hpair x hx a' b' _ _ ha' hb'
      · rw [map_sub, hbu, hP]
        abel

end RankOneMERigidity.Lib.Chains

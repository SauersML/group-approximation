/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Groups
public import ColdIsingPlusStart.MarkovChain.BirthDeath

/-!
# The gas of the groups of walls relaxes

An interface of the Ising model at low temperature is given by a finite set of groups of walls, no
two of which are close to each other.  So its law is a law on families of groups.  Such a law is
described here by a finite set `F` of families and by weights `w`, which need not add up to one.

Suppose that a further group `G` costs a factor that is exponentially small in its size, and that
this factor depends on the other groups only through terms that decay exponentially with the
distance.  Then a function `g` of the family has a variance that is at most twice the mean of the
sum over all groups `G` of the family of the squares of the change of `g` when `G` is removed.

* `variance_le`: a general form for families of objects from a finite set, by
  `FiniteMarkov.variance_le_of_family`: removing objects one at a time, and adding them at the right
  rates.
* `gas_relaxes`: objects with a size and a finite set of cells.  Two objects can only exclude each
  other if they have a common cell, and objects with a given cell are rare.
* `groups_relax`: the case of groups of walls.  The cells of a group are those of the fat group; the
  number of groups is bounded by `Groups.card_groups_le`.
* `sum_containing_le`: the weight of the families that contain some given groups.

The description of interfaces by walls and groups of walls is due to R. L. Dobrushin (1972).  For
contours of the Ising model, births and deaths are used by R. Fernández, P. A. Ferrari and
N. L. Garcia, *Loss network representation of Peierls contours*, Ann. Probab. 29 (2001), 902-937.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupRelax

open Finset FiniteMarkov

/-! ## Families of objects from a finite set -/

section Family

variable {Γ : Type*} {𝒞 : Finset Γ}

/-- A set of elements of `𝒞`, as a set of objects. -/
def incl (𝒞 : Finset Γ) (S : Finset {G // G ∈ 𝒞}) : Finset Γ :=
  S.map (Function.Embedding.subtype _)

theorem mem_incl {S : Finset {G // G ∈ 𝒞}} {a : {G // G ∈ 𝒞}} : a.1 ∈ incl 𝒞 S ↔ a ∈ S :=
  mem_map' (Function.Embedding.subtype _)

theorem incl_injective : Function.Injective (incl 𝒞) :=
  map_injective _

theorem sum_incl_eq (S : Finset {G // G ∈ 𝒞}) (φ : Γ → ℝ) :
    ∑ G ∈ incl 𝒞 S, φ G = ∑ a ∈ S, φ a.1 :=
  sum_map S (Function.Embedding.subtype _) φ

variable [DecidableEq Γ]

theorem incl_insert (S : Finset {G // G ∈ 𝒞}) (a : {G // G ∈ 𝒞}) :
    incl 𝒞 (insert a S) = insert a.1 (incl 𝒞 S) :=
  map_insert (Function.Embedding.subtype _) a S

theorem incl_erase (S : Finset {G // G ∈ 𝒞}) (a : {G // G ∈ 𝒞}) :
    incl 𝒞 (S.erase a) = (incl 𝒞 S).erase a.1 :=
  map_erase (Function.Embedding.subtype _) S a

theorem exists_incl {S : Finset Γ} (h : S ⊆ 𝒞) : ∃ S', incl 𝒞 S' = S :=
  ⟨S.subtype fun G ↦ G ∈ 𝒞, subtype_map_of_mem fun _ hx ↦ h hx⟩

/-- **Removing objects one at a time.**  `F` is a finite set of families of objects from `𝒞` that
contains with a family all its parts, and `w` is a positive weight on `F`. -/
theorem variance_le {F : Finset (Finset Γ)} (hsub : ∀ S ∈ F, S ⊆ 𝒞)
    (herase : ∀ S ∈ F, ∀ G ∈ S, S.erase G ∈ F) {w : Finset Γ → ℝ} (hw : ∀ S ∈ F, 0 < w S)
    {size : Γ → ℝ} (hsize : ∀ G ∈ 𝒞, 0 < size G) {κ : ℝ}
    (hκ : ∀ S ∈ F, ∀ b, b ∉ S → insert b S ∈ F →
      ∑ a ∈ 𝒞, size a * |birthRate F w (insert b S) a - birthRate F w S a| ≤ (1 - κ) * size b)
    (g : Finset Γ → ℝ) :
    κ * ∑ S ∈ F, w S * (g S - (∑ R ∈ F, w R * g R) / ∑ R ∈ F, w R) ^ 2 ≤
      ∑ S ∈ F, ∑ G ∈ S, w S * (g S - g (S.erase G)) ^ 2 := by
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ R ∈ F, w R := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    exact sum_pos hw hne
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Finset {G // G ∈ 𝒞}), ∀ S, S ∈ F' ↔ incl 𝒞 S ∈ F :=
    ⟨univ.filter fun S ↦ incl 𝒞 S ∈ F, fun S ↦ by
      rw [mem_filter]
      exact and_iff_right (mem_univ S)⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Finset {G // G ∈ 𝒞} → ℝ, ∀ S, w' S = w (incl 𝒞 S) / Z :=
    ⟨_, fun _ ↦ rfl⟩
  have hsum : ∀ φ : Finset Γ → ℝ, ∑ S ∈ F', φ (incl 𝒞 S) = ∑ S ∈ F, φ S := fun φ ↦
    sum_bij (fun S _ ↦ incl 𝒞 S) (fun S hS ↦ (hF' S).1 hS) (fun _ _ _ _ h ↦ incl_injective h)
      (fun S hS ↦ by
        obtain ⟨S', h⟩ := exists_incl (hsub S hS)
        exact ⟨S', (hF' S').2 (by rw [h]; exact hS), h⟩)
      fun _ _ ↦ rfl
  have hrate : ∀ S a, birthRate F' w' S a = birthRate F w (incl 𝒞 S) a.1 := by
    intro S a
    have h1 : (a ∉ S ∧ insert a S ∈ F') ↔
        (a.1 ∉ incl 𝒞 S ∧ insert a.1 (incl 𝒞 S) ∈ F) := by
      rw [mem_incl, hF', incl_insert]
    unfold birthRate
    by_cases h : a ∉ S ∧ insert a S ∈ F'
    · rw [ite_eq_left h, ite_eq_left (h1.1 h), hw', hw', incl_insert, div_div_div_cancel_right₀ hZ0.ne']
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (h1.2 h')]
  have key : κ * ∑ S ∈ F', w' S * (g (incl 𝒞 S) - ∑ R ∈ F', w' R * g (incl 𝒞 R)) ^ 2 ≤
      ∑ S ∈ F', ∑ a ∈ S, w' S * (g (incl 𝒞 S) - g (incl 𝒞 (S.erase a))) ^ 2 :=
    variance_le_of_family (F := F') (w := w')
    (size := fun a : {G // G ∈ 𝒞} ↦ size a.1) (κ := κ)
    (fun S hS a ha ↦ by
      rw [hF', incl_erase]
      exact herase _ ((hF' S).1 hS) _ (mem_incl.2 ha))
    (fun S hS ↦ by
      rw [hw']
      exact div_pos (hw _ ((hF' S).1 hS)) hZ0)
    (by
      have h1 : ∑ S ∈ F', w (incl 𝒞 S) / Z = ∑ S ∈ F, w S / Z := hsum fun S ↦ w S / Z
      have h2 : ∑ S ∈ F, w S / Z = 1 := by rw [← sum_div, ← hZ, div_self hZ0.ne']
      exact (sum_congr rfl fun S _ ↦ hw' S).trans (h1.trans h2))
    (fun a ↦ hsize a.1 a.2)
    (fun S hS b hb hbS ↦ by
      rw [hF', incl_insert] at hbS
      have h1 := hκ _ ((hF' S).1 hS) b.1 (fun h ↦ hb (mem_incl.1 h)) hbS
      have h2 : ∑ a : {G // G ∈ 𝒞}, size a.1 *
          |birthRate F' w' (insert b S) a - birthRate F' w' S a| =
          ∑ a : {G // G ∈ 𝒞}, size a.1 * |birthRate F w (insert b.1 (incl 𝒞 S)) a.1 -
            birthRate F w (incl 𝒞 S) a.1| :=
        sum_congr rfl fun a _ ↦ by rw [hrate, hrate, incl_insert]
      have h3 : ∑ a : {G // G ∈ 𝒞}, size a.1 * |birthRate F w (insert b.1 (incl 𝒞 S)) a.1 -
            birthRate F w (incl 𝒞 S) a.1| =
          ∑ a ∈ 𝒞, size a * |birthRate F w (insert b.1 (incl 𝒞 S)) a -
            birthRate F w (incl 𝒞 S) a| :=
        sum_coe_sort 𝒞 fun a ↦ size a * |birthRate F w (insert b.1 (incl 𝒞 S)) a -
          birthRate F w (incl 𝒞 S) a|
      exact (h2.trans h3).le.trans h1)
    fun S ↦ g (incl 𝒞 S)
  obtain ⟨M, hM⟩ : ∃ M, M = (∑ R ∈ F, w R * g R) / Z := ⟨_, rfl⟩
  have hmean : ∑ R ∈ F', w' R * g (incl 𝒞 R) = M := by
    have h1 : ∑ R ∈ F', w' R * g (incl 𝒞 R) = ∑ R ∈ F', w (incl 𝒞 R) / Z * g (incl 𝒞 R) :=
      sum_congr rfl fun R _ ↦ by rw [hw']
    have h2 : ∑ R ∈ F', w (incl 𝒞 R) / Z * g (incl 𝒞 R) = ∑ R ∈ F, w R / Z * g R :=
      hsum fun R ↦ w R / Z * g R
    rw [h1, h2, hM, sum_div]
    exact sum_congr rfl fun R _ ↦ by rw [div_mul_eq_mul_div]
  have hleft : ∑ S ∈ F', w' S * (g (incl 𝒞 S) - M) ^ 2 =
      (∑ S ∈ F, w S * (g S - M) ^ 2) / Z := by
    have h1 : ∑ S ∈ F', w' S * (g (incl 𝒞 S) - M) ^ 2 =
        ∑ S ∈ F', w (incl 𝒞 S) * (g (incl 𝒞 S) - M) ^ 2 / Z :=
      sum_congr rfl fun S _ ↦ by rw [hw', div_mul_eq_mul_div]
    have h2 : ∑ S ∈ F', w (incl 𝒞 S) * (g (incl 𝒞 S) - M) ^ 2 / Z =
        ∑ S ∈ F, w S * (g S - M) ^ 2 / Z := hsum fun S ↦ w S * (g S - M) ^ 2 / Z
    rw [h1, h2, sum_div]
  have hright : ∑ S ∈ F', ∑ a ∈ S, w' S * (g (incl 𝒞 S) - g (incl 𝒞 (S.erase a))) ^ 2 =
      (∑ S ∈ F, ∑ G ∈ S, w S * (g S - g (S.erase G)) ^ 2) / Z := by
    have h1 : ∀ S ∈ F', ∑ a ∈ S, w' S * (g (incl 𝒞 S) - g (incl 𝒞 (S.erase a))) ^ 2 =
        (∑ G ∈ incl 𝒞 S, w (incl 𝒞 S) * (g (incl 𝒞 S) - g ((incl 𝒞 S).erase G)) ^ 2) / Z := by
      intro S _
      rw [sum_incl_eq, sum_div]
      exact sum_congr rfl fun a _ ↦ by rw [hw', incl_erase, div_mul_eq_mul_div]
    have h2 : ∑ S ∈ F',
        (∑ G ∈ incl 𝒞 S, w (incl 𝒞 S) * (g (incl 𝒞 S) - g ((incl 𝒞 S).erase G)) ^ 2) / Z =
        ∑ S ∈ F, (∑ G ∈ S, w S * (g S - g (S.erase G)) ^ 2) / Z :=
      hsum fun S ↦ (∑ G ∈ S, w S * (g S - g (S.erase G)) ^ 2) / Z
    rw [sum_congr rfl h1, h2, sum_div]
  rw [hmean, hleft, hright, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ0] at key
  rw [← hZ, ← hM]
  exact key

/-- **The weight of the families that contain given objects.**  If adding `G` multiplies the weight
by at most `q G`, then the families that contain `R` have at most the part `∏ G ∈ R, q G` of the
whole weight. -/
theorem sum_containing_le {F : Finset (Finset Γ)} (herase : ∀ S ∈ F, ∀ G ∈ S, S.erase G ∈ F)
    {w : Finset Γ → ℝ} (hw : ∀ S ∈ F, 0 ≤ w S) {q : Γ → ℝ} (hq : ∀ G, 0 ≤ q G)
    (hone : ∀ S G, G ∉ S → insert G S ∈ F → w (insert G S) ≤ q G * w S) (R : Finset Γ) :
    ∑ S ∈ F with R ⊆ S, w S ≤ (∏ G ∈ R, q G) * ∑ S ∈ F, w S := by
  induction R using Finset.induction_on with
  | empty =>
    rw [prod_empty, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ ↦ hw S hS
  | insert G R hG ih =>
    have h1 : ∀ S ∈ F.filter fun S ↦ insert G R ⊆ S, w S ≤ q G * w (S.erase G) := by
      intro S hS
      obtain ⟨hSF, hGS⟩ := mem_filter.1 hS
      have hG' : G ∈ S := hGS (mem_insert_self G R)
      have h2 := hone (S.erase G) G (notMem_erase G S) (by rw [insert_erase hG']; exact hSF)
      rwa [insert_erase hG'] at h2
    have h2 : ∑ S ∈ F with insert G R ⊆ S, w (S.erase G) ≤ ∑ S ∈ F with R ⊆ S, w S := by
      have h3 : ∑ S ∈ (F.filter fun S ↦ insert G R ⊆ S).image fun S ↦ S.erase G, w S =
          ∑ S ∈ F with insert G R ⊆ S, w (S.erase G) := by
        refine sum_image fun S hS S' hS' h ↦ ?_
        have hS₁ : S ∈ F.filter fun S ↦ insert G R ⊆ S := hS
        have hS₂ : S' ∈ F.filter fun S ↦ insert G R ⊆ S := hS'
        have h4 : G ∈ S := (mem_filter.1 hS₁).2 (mem_insert_self G R)
        have h5 : G ∈ S' := (mem_filter.1 hS₂).2 (mem_insert_self G R)
        exact (insert_erase h4).symm.trans ((congrArg (insert G) h).trans (insert_erase h5))
      rw [← h3]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun S hS _ ↦ hw S (mem_filter.1 hS).1
      obtain ⟨S', hS', e⟩ := mem_image.1 hS
      obtain ⟨h4, h5⟩ := mem_filter.1 hS'
      rw [← e]
      refine mem_filter.2 ⟨herase S' h4 G (h5 (mem_insert_self G R)), fun x hx ↦ ?_⟩
      exact mem_erase.2 ⟨fun h6 ↦ hG (by rw [← h6]; exact hx), h5 (mem_insert_of_mem hx)⟩
    calc ∑ S ∈ F with insert G R ⊆ S, w S
        ≤ ∑ S ∈ F with insert G R ⊆ S, q G * w (S.erase G) := sum_le_sum h1
      _ = q G * ∑ S ∈ F with insert G R ⊆ S, w (S.erase G) := (mul_sum _ _ _).symm
      _ ≤ q G * ((∏ G ∈ R, q G) * ∑ S ∈ F, w S) :=
          mul_le_mul_of_nonneg_left (h2.trans ih) (hq G)
      _ = (∏ G ∈ insert G R, q G) * ∑ S ∈ F, w S := by rw [prod_insert hG, mul_assoc]

end Family

/-! ## A gas whose objects are rare and hardly influence each other -/

section Gas

theorem abs_sub_le_mul_log {x y E : ℝ} (hx : 0 < x) (hy : 0 < y) (hxE : x ≤ E) (hyE : y ≤ E) :
    |x - y| ≤ E * |Real.log x - Real.log y| := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ E → x - y ≤ E * |Real.log x - Real.log y| := by
    intro x y hx hy hxE
    have h1 := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy, le_div_iff₀ hx] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log x - Real.log y)) hx.le
    have h3 := mul_le_mul_of_nonneg_right hxE (abs_nonneg (Real.log x - Real.log y))
    linarith
  have h1 := key x y hx hy hxE
  have h2 := key y x hy hx hyE
  rw [abs_sub_comm (Real.log y)] at h2
  rw [abs_le]
  constructor <;> linarith

variable {Γ X : Type*} [DecidableEq Γ] [DecidableEq X]

/-- **A gas relaxes if its objects are rare and hardly influence each other.**  The object `G` has
the size `s G` and the finite set `D G` of cells.

* Two objects can be together in a family if they have no common cell (`hjoin`).
* The objects with a given cell have a small weight in total (`hsmall`).
* An object costs a factor that is exponentially small in its size (`hone`).
* This factor hardly depends on the other objects (`htwo`). -/
theorem gas_relaxes {𝒞 : Finset Γ} {F : Finset (Finset Γ)} {w : Finset Γ → ℝ} {s : Γ → ℕ}
    {D : Γ → Finset X} {J : X → X → ℝ} {A C ε rate : ℝ} (hsub : ∀ S ∈ F, S ⊆ 𝒞)
    (herase : ∀ S ∈ F, ∀ G ∈ S, S.erase G ∈ F)
    (hjoin : ∀ S G G', insert G S ∈ F → insert G' S ∈ F → G ≠ G' → Disjoint (D G) (D G') →
      insert G (insert G' S) ∈ F)
    (hw : ∀ S ∈ F, 0 < w S) (hs : ∀ G ∈ 𝒞, 1 ≤ s G) (hD : ∀ G ∈ 𝒞, (D G).Nonempty)
    (hcard : ∀ G ∈ 𝒞, ((D G).card : ℝ) ≤ C * s G)
    (hsmall : ∀ x, ∑ G ∈ 𝒞 with x ∈ D G, (s G : ℝ) * Real.exp (-(rate * s G)) ≤ ε)
    (hJ : ∀ x y, 0 ≤ J x y) (hJA : ∀ y (T : Finset X), ∑ x ∈ T, J x y ≤ A)
    (hone : ∀ S G, G ∉ S → insert G S ∈ F →
      w (insert G S) ≤ Real.exp (-(rate * s G)) * w S)
    (htwo : ∀ S G G', G ∉ S → G' ∉ S → G ≠ G' → insert G (insert G' S) ∈ F →
      |Real.log (w (insert G (insert G' S)) / w (insert G' S)) -
        Real.log (w (insert G S) / w S)| ≤ ∑ x ∈ D G, ∑ y ∈ D G', J x y)
    (hε : (1 + A) * C * ε ≤ 1 / 2) (g : Finset Γ → ℝ) :
    ∑ S ∈ F, w S * (g S - (∑ R ∈ F, w R * g R) / ∑ R ∈ F, w R) ^ 2 ≤
      2 * ∑ S ∈ F, ∑ G ∈ S, w S * (g S - g (S.erase G)) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : Γ → ℝ, ∀ G, t G = (s G : ℝ) * Real.exp (-(rate * s G)) :=
    ⟨_, fun _ ↦ rfl⟩
  have ht0 : ∀ G, 0 ≤ t G := fun G ↦ by
    rw [ht]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hsmall' : ∀ x, ∑ G ∈ 𝒞 with x ∈ D G, t G ≤ ε := fun x ↦
    (sum_congr rfl fun G _ ↦ ht G).le.trans (hsmall x)
  have hκ : ∀ S ∈ F, ∀ b, b ∉ S → insert b S ∈ F →
      ∑ a ∈ 𝒞, (s a : ℝ) * |birthRate F w (insert b S) a - birthRate F w S a| ≤
        (1 - 1 / 2) * s b := by
    intro S hS b hb hbS
    have hb𝒞 : b ∈ 𝒞 := hsub _ hbS (mem_insert_self b S)
    -- the two reasons for a change of the rate of `a`
    have hterm : ∀ a ∈ 𝒞, (s a : ℝ) * |birthRate F w (insert b S) a - birthRate F w S a| ≤
        ∑ y ∈ D b, (if y ∈ D a then t a else 0) + ∑ y ∈ D b, ∑ x ∈ D a, t a * J x y := by
      intro a ha
      have hs0 : (0 : ℝ) ≤ s a := Nat.cast_nonneg _
      have hite : ∀ y, 0 ≤ if y ∈ D a then t a else 0 := fun y ↦ by
        split_ifs
        · exact ht0 a
        · exact le_rfl
      have hfirst : 0 ≤ ∑ y ∈ D b, (if y ∈ D a then t a else 0) := sum_nonneg fun y _ ↦ hite y
      have hsecond : 0 ≤ ∑ y ∈ D b, ∑ x ∈ D a, t a * J x y :=
        sum_nonneg fun y _ ↦ sum_nonneg fun x _ ↦ mul_nonneg (ht0 a) (hJ x y)
      -- the rate of `a` over `S` alone
      have hrate : insert a S ∈ F → a ∉ S → 0 < w (insert a S) / w S ∧
          w (insert a S) / w S ≤ Real.exp (-(rate * s a)) := fun h1 h2 ↦
        ⟨div_pos (hw _ h1) (hw S hS), (div_le_iff₀ (hw S hS)).2 (hone S a h2 h1)⟩
      -- the first reason: `a` and `b` have a common cell
      have hnear : (∃ y ∈ D b, y ∈ D a) → insert a S ∈ F → a ∉ S →
          birthRate F w (insert b S) a = 0 →
          (s a : ℝ) * |birthRate F w (insert b S) a - birthRate F w S a| ≤
            ∑ y ∈ D b, (if y ∈ D a then t a else 0) + ∑ y ∈ D b, ∑ x ∈ D a, t a * J x y := by
        rintro ⟨y, hy, hya⟩ h1 h2 h3
        have h4 : birthRate F w S a = w (insert a S) / w S := ite_eq_left ⟨h2, h1⟩
        obtain ⟨h5, h6⟩ := hrate h1 h2
        have h7 : (if y ∈ D a then t a else 0) ≤ ∑ y ∈ D b, (if y ∈ D a then t a else 0) :=
          single_le_sum (f := fun y ↦ if y ∈ D a then t a else 0) (fun z _ ↦ hite z) hy
        rw [ite_eq_left hya] at h7
        rw [h3, h4, zero_sub, abs_neg, abs_of_pos h5]
        have h8 := mul_le_mul_of_nonneg_left h6 hs0
        rw [← ht] at h8
        linarith
      by_cases haS : a ∈ S
      · have h1 : birthRate F w S a = 0 := ite_eq_right fun h ↦ h.1 haS
        have h2 : birthRate F w (insert b S) a = 0 :=
          ite_eq_right fun h ↦ h.1 (mem_insert_of_mem haS)
        rw [h1, h2, sub_zero, abs_zero, mul_zero]
        exact add_nonneg hfirst hsecond
      by_cases hab : a = b
      · obtain ⟨y, hy⟩ := hD b hb𝒞
        refine hnear ⟨y, hy, by rw [hab]; exact hy⟩ (by rw [hab]; exact hbS) haS
          (ite_eq_right fun h ↦ h.1 ?_)
        rw [hab]
        exact mem_insert_self b S
      have habS : a ∉ insert b S := fun h ↦ (mem_insert.1 h).elim hab haS
      by_cases h1 : insert a S ∈ F
      · by_cases h2 : insert a (insert b S) ∈ F
        · -- the second reason: the factor of `a` depends a little on `b`
          have h3 : birthRate F w (insert b S) a = w (insert a (insert b S)) / w (insert b S) :=
            ite_eq_left ⟨habS, h2⟩
          have h4 : birthRate F w S a = w (insert a S) / w S := ite_eq_left ⟨haS, h1⟩
          obtain ⟨h5, h6⟩ := hrate h1 haS
          have h7 : 0 < w (insert a (insert b S)) / w (insert b S) := div_pos (hw _ h2) (hw _ hbS)
          have h8 : w (insert a (insert b S)) / w (insert b S) ≤ Real.exp (-(rate * s a)) :=
            (div_le_iff₀ (hw _ hbS)).2 (hone _ a habS h2)
          have h9 := (abs_sub_le_mul_log h7 h5 h8 h6).trans
            (mul_le_mul_of_nonneg_left (htwo S a b haS hb hab h2) (Real.exp_pos _).le)
          have h10 := mul_le_mul_of_nonneg_left h9 hs0
          have h11 : ∑ y ∈ D b, ∑ x ∈ D a, t a * J x y = t a * ∑ x ∈ D a, ∑ y ∈ D b, J x y := by
            rw [sum_comm, mul_sum]
            exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
          rw [h3, h4, h11]
          rw [← mul_assoc, ← ht] at h10
          linarith
        · -- the first reason
          have h3 : ¬Disjoint (D a) (D b) := fun h ↦ h2 (hjoin S a b h1 hbS hab h)
          obtain ⟨y, hya, hyb⟩ := Finset.not_disjoint_iff.1 h3
          exact hnear ⟨y, hyb, hya⟩ h1 haS (ite_eq_right fun h ↦ h2 h.2)
      · have h2 : insert a (insert b S) ∉ F := by
          intro h2
          have h3 := herase _ h2 b (mem_insert_of_mem (mem_insert_self b S))
          rw [erase_insert_of_ne hab, erase_insert hb] at h3
          exact h1 h3
        have h3 : birthRate F w S a = 0 := ite_eq_right fun h ↦ h1 h.2
        have h4 : birthRate F w (insert b S) a = 0 := ite_eq_right fun h ↦ h2 h.2
        rw [h3, h4, sub_zero, abs_zero, mul_zero]
        exact add_nonneg hfirst hsecond
    -- the sum over `a`
    obtain ⟨x₀, _⟩ := hD b hb𝒞
    have hε0 : 0 ≤ ε := (sum_nonneg fun G _ ↦ ht0 G).trans (hsmall' x₀)
    have hA0 : 0 ≤ A := by
      have h1 := hJA x₀ ∅
      rwa [sum_empty] at h1
    have hsum1 : ∑ a ∈ 𝒞, ∑ y ∈ D b, (if y ∈ D a then t a else 0) ≤ (D b).card * ε := by
      rw [sum_comm]
      calc ∑ y ∈ D b, ∑ a ∈ 𝒞, (if y ∈ D a then t a else 0) ≤ ∑ _y ∈ D b, ε :=
            sum_le_sum fun y _ ↦ by
              rw [← sum_filter]
              exact hsmall' y
        _ = (D b).card * ε := by rw [sum_const, nsmul_eq_mul]
    have hsum2 : ∑ a ∈ 𝒞, ∑ y ∈ D b, ∑ x ∈ D a, t a * J x y ≤ (D b).card * (ε * A) := by
      have h1 : ∀ y, ∑ a ∈ 𝒞, ∑ x ∈ D a, t a * J x y ≤ ε * A := by
        intro y
        have h2 : ∑ a ∈ 𝒞, ∑ x ∈ D a, t a * J x y =
            ∑ x ∈ 𝒞.biUnion D, ∑ a ∈ 𝒞 with x ∈ D a, t a * J x y := by
          exact sum_comm' fun a x ↦ ⟨fun h ↦ ⟨mem_filter.2 h, mem_biUnion.2 ⟨a, h⟩⟩,
            fun h ↦ mem_filter.1 h.1⟩
        rw [h2]
        calc ∑ x ∈ 𝒞.biUnion D, ∑ a ∈ 𝒞 with x ∈ D a, t a * J x y
            ≤ ∑ x ∈ 𝒞.biUnion D, ε * J x y := sum_le_sum fun x _ ↦ by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (hsmall' x) (hJ x y)
          _ = ε * ∑ x ∈ 𝒞.biUnion D, J x y := (mul_sum _ _ _).symm
          _ ≤ ε * A := mul_le_mul_of_nonneg_left (hJA y _) hε0
      rw [sum_comm]
      calc ∑ y ∈ D b, ∑ a ∈ 𝒞, ∑ x ∈ D a, t a * J x y ≤ ∑ _y ∈ D b, ε * A :=
            sum_le_sum fun y _ ↦ h1 y
        _ = (D b).card * (ε * A) := by rw [sum_const, nsmul_eq_mul]
    have h1 := sum_le_sum hterm
    rw [sum_add_distrib] at h1
    have h2 : ((D b).card : ℝ) * ((1 + A) * ε) ≤ C * s b * ((1 + A) * ε) :=
      mul_le_mul_of_nonneg_right (hcard b hb𝒞) (mul_nonneg (by linarith) hε0)
    have h3 : (1 + A) * C * ε * s b ≤ 1 / 2 * s b :=
      mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
    linarith
  have key := variance_le hsub herase hw (size := fun G ↦ (s G : ℝ))
    (fun G hG ↦ Nat.cast_pos.2 (hs G hG)) (κ := 1 / 2) hκ g
  linarith

end Gas

/-! ## Two sums -/

/-- If at most `exp (c * L)` objects have a size of at most `L`, then large objects do not count. -/
theorem sum_size_exp_le {Γ : Type*} (𝒬 : Finset Γ) (s : Γ → ℕ) (hs : ∀ G ∈ 𝒬, 1 ≤ s G)
    {c rate : ℝ} (hcount : ∀ L : ℕ, ((𝒬.filter fun G ↦ s G ≤ L).card : ℝ) ≤ Real.exp (c * L))
    (hrate : c + 2 ≤ rate) :
    ∑ G ∈ 𝒬, (s G : ℝ) * Real.exp (-(rate * s G)) ≤ Real.exp (-(rate - c - 2)) := by
  have h1 : ∀ L ∈ 𝒬.image s, ∑ G ∈ 𝒬 with s G = L, (s G : ℝ) * Real.exp (-(rate * s G)) ≤
      Real.exp (-(rate - c - 2)) * Real.exp (-(L : ℝ)) := by
    intro L hL
    obtain ⟨G₀, hG₀, e₀⟩ := mem_image.1 hL
    have hL1 : (1 : ℝ) ≤ L := by
      rw [← e₀]
      exact Nat.one_le_cast.2 (hs G₀ hG₀)
    have h2 : ∑ G ∈ 𝒬 with s G = L, (s G : ℝ) * Real.exp (-(rate * s G)) =
        ((𝒬.filter fun G ↦ s G = L).card : ℝ) * ((L : ℝ) * Real.exp (-(rate * L))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun G hG ↦ by rw [(mem_filter.1 hG).2]
    have h3 : ((𝒬.filter fun G ↦ s G = L).card : ℝ) ≤ Real.exp (c * L) := by
      refine le_trans (Nat.cast_le.2 (card_le_card fun G hG ↦ ?_)) (hcount L)
      exact mem_filter.2 ⟨(mem_filter.1 hG).1, (mem_filter.1 hG).2.le⟩
    have h4 : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
    rw [h2]
    calc ((𝒬.filter fun G ↦ s G = L).card : ℝ) * ((L : ℝ) * Real.exp (-(rate * L)))
        ≤ Real.exp (c * L) * (Real.exp L * Real.exp (-(rate * L))) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
            (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (c * L + (L + -(rate * L))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(rate - c - 2) + -(L : ℝ)) := by
          refine Real.exp_le_exp.2 ?_
          have h5 : (rate - c - 2) * 1 ≤ (rate - c - 2) * L :=
            mul_le_mul_of_nonneg_left hL1 (by linarith)
          linarith
      _ = Real.exp (-(rate - c - 2)) * Real.exp (-(L : ℝ)) := Real.exp_add _ _
  calc ∑ G ∈ 𝒬, (s G : ℝ) * Real.exp (-(rate * s G))
      = ∑ L ∈ 𝒬.image s, ∑ G ∈ 𝒬 with s G = L, (s G : ℝ) * Real.exp (-(rate * s G)) :=
        (sum_fiberwise_of_maps_to (fun G hG ↦ mem_image_of_mem s hG) _).symm
    _ ≤ ∑ L ∈ 𝒬.image s, Real.exp (-(rate - c - 2)) * Real.exp (-(L : ℝ)) := sum_le_sum h1
    _ = Real.exp (-(rate - c - 2)) * ∑ L ∈ 𝒬.image s, Real.exp (-(L : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ Real.exp (-(rate - c - 2)) := by
        refine mul_le_of_le_one_right (Real.exp_pos _).le (Groups.sum_exp_neg_le _ fun m hm ↦ ?_)
        obtain ⟨G, hG, e⟩ := mem_image.1 hm
        rw [← e]
        exact hs G hG

/-- The sum of `exp (-|z - y|)` over different integers `z`. -/
theorem sum_line_le (y : ℤ) (T : Finset ℤ) :
    ∑ z ∈ T, Real.exp (-((z - y).natAbs : ℝ)) ≤ 3 := by
  have h1 : ∑ z ∈ T with y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) ≤ 2 := by
    have h2 : ∑ m ∈ (T.filter fun z ↦ y ≤ z).image fun z ↦ (z - y).natAbs,
        Real.exp (-(m : ℝ)) = ∑ z ∈ T with y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) := by
      refine sum_image fun z hz z' hz' h ↦ ?_
      have hz₁ : z ∈ T.filter fun z ↦ y ≤ z := hz
      have hz₂ : z' ∈ T.filter fun z ↦ y ≤ z := hz'
      have h3 := (mem_filter.1 hz₁).2
      have h4 := (mem_filter.1 hz₂).2
      have h5 : (z - y).natAbs = (z' - y).natAbs := h
      omega
    rw [← h2]
    obtain ⟨U, hU⟩ : ∃ U, U = (T.filter fun z ↦ y ≤ z).image fun z ↦ (z - y).natAbs := ⟨_, rfl⟩
    rw [← hU]
    have h3 : ∑ m ∈ U, Real.exp (-(m : ℝ)) ≤ ∑ m ∈ insert 0 (U.erase 0), Real.exp (-(m : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ (Real.exp_pos _).le
      by_cases h : m = 0
      · rw [h]
        exact mem_insert_self 0 _
      · exact mem_insert_of_mem (mem_erase.2 ⟨h, hm⟩)
    have h4 := Groups.sum_exp_neg_le (U.erase 0) fun m hm ↦
      Nat.one_le_iff_ne_zero.2 (mem_erase.1 hm).1
    rw [sum_insert (notMem_erase 0 U), Nat.cast_zero, neg_zero, Real.exp_zero] at h3
    linarith
  have h2 : ∑ z ∈ T with ¬y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) ≤ 1 := by
    have h3 : ∑ m ∈ (T.filter fun z ↦ ¬y ≤ z).image fun z ↦ (z - y).natAbs,
        Real.exp (-(m : ℝ)) = ∑ z ∈ T with ¬y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) := by
      refine sum_image fun z hz z' hz' h ↦ ?_
      have hz₁ : z ∈ T.filter fun z ↦ ¬y ≤ z := hz
      have hz₂ : z' ∈ T.filter fun z ↦ ¬y ≤ z := hz'
      have h4 := (mem_filter.1 hz₁).2
      have h5 := (mem_filter.1 hz₂).2
      have h6 : (z - y).natAbs = (z' - y).natAbs := h
      omega
    rw [← h3]
    refine Groups.sum_exp_neg_le _ fun m hm ↦ ?_
    obtain ⟨z, hz, e⟩ := mem_image.1 hm
    have h4 := (mem_filter.1 hz).2
    have h5 : (z - y).natAbs = m := e
    omega
  calc ∑ z ∈ T, Real.exp (-((z - y).natAbs : ℝ))
      = ∑ z ∈ T with y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) +
          ∑ z ∈ T with ¬y ≤ z, Real.exp (-((z - y).natAbs : ℝ)) :=
        (sum_filter_add_sum_filter_not T (fun z ↦ y ≤ z) _).symm
    _ ≤ 2 + 1 := add_le_add h1 h2
    _ = 3 := by norm_num

/-- The sum of `exp (-(a * dist x y))` over different cells `x`. -/
theorem sum_dist_le {k : ℕ} {a : ℝ} (ha : (k : ℝ) ≤ a) (y : Groups.Cell k)
    (T : Finset (Groups.Cell k)) : ∑ x ∈ T, Real.exp (-(a * dist x y)) ≤ 3 ^ k := by
  have h1 : ∀ x : Groups.Cell k, Real.exp (-(a * dist x y)) ≤
      ∏ i, Real.exp (-((x i - y i).natAbs : ℝ)) := by
    intro x
    rw [← Real.exp_sum, Groups.dist_eq_gap, sum_neg_distrib]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h2 : ∑ i, ((x i - y i).natAbs : ℝ) ≤ k * (Groups.gap x y : ℝ) := by
      calc ∑ i, ((x i - y i).natAbs : ℝ) ≤ ∑ _i : Fin k, (Groups.gap x y : ℝ) :=
            sum_le_sum fun i _ ↦ Nat.cast_le.2 (Groups.natAbs_le_gap x y i)
        _ = k * (Groups.gap x y : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact h2.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have h2 : T ⊆ Fintype.piFinset fun i ↦ T.image fun x ↦ x i := fun x hx ↦
    Fintype.mem_piFinset.2 fun i ↦ mem_image_of_mem (fun x : Groups.Cell k ↦ x i) hx
  calc ∑ x ∈ T, Real.exp (-(a * dist x y))
      ≤ ∑ x ∈ T, ∏ i, Real.exp (-((x i - y i).natAbs : ℝ)) := sum_le_sum fun x _ ↦ h1 x
    _ ≤ ∑ x ∈ Fintype.piFinset fun i ↦ T.image fun x ↦ x i,
          ∏ i, Real.exp (-((x i - y i).natAbs : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg h2 fun x _ _ ↦ prod_nonneg fun i _ ↦ (Real.exp_pos _).le
    _ = ∏ i, ∑ z ∈ T.image fun x ↦ x i, Real.exp (-((z - y i).natAbs : ℝ)) :=
        (prod_univ_sum (fun i ↦ T.image fun x ↦ x i)
          fun i z ↦ Real.exp (-((z - y i).natAbs : ℝ))).symm
    _ ≤ ∏ _i : Fin k, (3 : ℝ) := prod_le_prod₀
        (fun i _ ↦ sum_nonneg fun z _ ↦ (Real.exp_pos _).le) fun i _ ↦ sum_line_le (y i) _
    _ = 3 ^ k := by rw [prod_const, card_univ, Fintype.card_fin]

/-! ## Groups of walls -/

section Groups

open Groups

/-- If the weight of a group falls at least at this rate with its size, then the gas relaxes.  The
numbers `c₀`, `C` and `K` are those of `Groups.CountData`. -/
noncomputable def threshold (k : ℕ) (c₀ C K : ℝ) : ℝ :=
  c₀ + 1 + C * K * (1 + Real.log (3 * 3 ^ k)) + 2 + 2 * ((1 + 3 ^ k) * (C * K))

variable {k : ℕ} {ι : Type*} [DecidableEq ι] {n : ι → Cell k → ℕ} {r : ℕ → ℝ}
  {S : ι → Finset (Cell k)} {size : ι → ℕ} {P : ι → Prop} {c₀ C K rate a : ℝ}

/-- **The gas of the groups of walls relaxes.**  By `hd` there are not too many walls of each size.
`F` is a finite set of families of groups from `𝒞` with positive weights `w`.  With a family it
contains all its parts, and it is closed under adding groups that are not close to each other.

By `hone` a group costs a factor that is exponentially small in its size.  By `htwo` this factor
depends little on any other group.  Then the variance of `g` is at most twice the mean of the sum of
the squares of the changes of `g` when one group is removed. -/
theorem groups_relax (hd : CountData n r S size P c₀ C K)
    {𝒞 : Finset (Finset ι)} (h𝒞 : ∀ G ∈ 𝒞, IsStd n r G ∧ ∀ b ∈ G, P b)
    {F : Finset (Finset (Finset ι))} (hsub : ∀ 𝒮 ∈ F, 𝒮 ⊆ 𝒞)
    (herase : ∀ 𝒮 ∈ F, ∀ G ∈ 𝒮, 𝒮.erase G ∈ F)
    (hjoin : ∀ 𝒮 G G', insert G 𝒮 ∈ F → insert G' 𝒮 ∈ F → G ≠ G' → FarApart n r G G' →
      insert G (insert G' 𝒮) ∈ F)
    {w : Finset (Finset ι) → ℝ} (hw : ∀ 𝒮 ∈ F, 0 < w 𝒮)
    (hone : ∀ 𝒮 G, G ∉ 𝒮 → insert G 𝒮 ∈ F →
      w (insert G 𝒮) ≤ Real.exp (-(rate * ((∑ b ∈ G, size b : ℕ) : ℝ))) * w 𝒮)
    (htwo : ∀ 𝒮 G G', G ∉ 𝒮 → G' ∉ 𝒮 → G ≠ G' → insert G (insert G' 𝒮) ∈ F →
      |Real.log (w (insert G (insert G' 𝒮)) / w (insert G' 𝒮)) -
        Real.log (w (insert G 𝒮) / w 𝒮)| ≤
        ∑ u ∈ G.biUnion S, ∑ u' ∈ G'.biUnion S, Real.exp (-(a * dist u u')))
    (ha : (k : ℝ) ≤ a) (hrate : threshold k c₀ C K ≤ rate) (g : Finset (Finset ι) → ℝ) :
    ∑ 𝒮 ∈ F, w 𝒮 * (g 𝒮 - (∑ ℛ ∈ F, w ℛ * g ℛ) / ∑ ℛ ∈ F, w ℛ) ^ 2 ≤
      2 * ∑ 𝒮 ∈ F, ∑ G ∈ 𝒮, w 𝒮 * (g 𝒮 - g (𝒮.erase G)) ^ 2 := by
  have hC : 0 ≤ C := by
    have h1 := hd.one_le_r 1 le_rfl
    have h2 := (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * r 1 + 3) k).trans (hd.pow_r_le 1 le_rfl)
    rwa [Nat.cast_one, mul_one] at h2
  have hCK : 0 ≤ C * K := mul_nonneg hC hd.K_nonneg
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = c₀ + 1 + C * K * (1 + Real.log (3 * 3 ^ k)) := ⟨_, rfl⟩
  have hgap : 2 * ((1 + 3 ^ k) * (C * K)) ≤ rate - c - 2 := by
    rw [threshold, ← hc] at hrate
    linarith
  have hprod : 0 ≤ (1 + 3 ^ k) * (C * K) := mul_nonneg (by linarith) hCK
  have hstd : ∀ G ∈ 𝒞, G.Nonempty := fun G hG ↦ IsGroup.nonempty (h𝒞 G hG).1
  have hs1 : ∀ G ∈ 𝒞, 1 ≤ ∑ b ∈ G, size b := by
    intro G hG
    obtain ⟨b, hb⟩ := hstd G hG
    exact (hd.one_le_size b ((h𝒞 G hG).2 b hb)).trans
      (single_le_sum (f := size) (fun _ _ ↦ Nat.zero_le _) hb)
  refine gas_relaxes (𝒞 := 𝒞) (s := fun G ↦ ∑ b ∈ G, size b) (D := fat n r S)
    (J := fun u u' ↦ Real.exp (-(a * dist u u'))) (A := 3 ^ k) (C := C * K)
    (ε := Real.exp (-(rate - c - 2))) (rate := rate) hsub herase ?_ hw hs1 ?_ ?_ ?_
    (fun _ _ ↦ (Real.exp_pos _).le) (fun y T ↦ sum_dist_le ha y T) hone ?_ ?_ g
  · -- groups whose fat groups have no common cell are not close
    intro 𝒮 G G' hG hG' hGG' hdisj
    refine hjoin 𝒮 G G' hG hG' hGG' ?_
    intro b hb b' hb' u u' hu hu'
    by_contra h
    have hP := (h𝒞 G (hsub _ hG (mem_insert_self G 𝒮))).2 b hb
    have hP' := (h𝒞 G' (hsub _ hG' (mem_insert_self G' 𝒮))).2 b' hb'
    obtain ⟨y, hy, hy'⟩ := exists_mem_fat (n := n) (r := r) (S := S) hb hb'
      ((hd.mem_S b hP u).2 hu) ((hd.mem_S b' hP' u').2 hu') (not_lt.1 h)
    exact Finset.disjoint_left.1 hdisj hy hy'
  · intro G hG
    obtain ⟨b, hb⟩ := hstd G hG
    exact (hd.nonempty b ((h𝒞 G hG).2 b hb)).mono (subset_fat hb)
  · intro G hG
    exact card_fat_le hC hd.one_le_r hd.pow_r_le (fun b hb ↦ hd.mem_S b ((h𝒞 G hG).2 b hb))
      fun b hb ↦ hd.sum_le b ((h𝒞 G hG).2 b hb)
  · intro x
    refine sum_size_exp_le _ (fun G ↦ ∑ b ∈ G, size b) (fun G hG ↦ hs1 G (mem_filter.1 hG).1)
      (fun L ↦ ?_) (by linarith)
    rw [hc]
    refine card_groups_le hd x L _ fun G hG ↦ ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 hG
    obtain ⟨h6, h7⟩ := mem_filter.1 h4
    exact ⟨(h𝒞 G h6).1, (h𝒞 G h6).2, h5, h7⟩
  · intro 𝒮 G G' hG hG' hGG' h
    refine (htwo 𝒮 G G' hG hG' hGG' h).trans ?_
    have hfat : ∀ G : Finset ι, G.biUnion S ⊆ fat n r S G := fun G ↦
      biUnion_subset.2 fun b hb ↦ subset_fat hb
    calc ∑ u ∈ G.biUnion S, ∑ u' ∈ G'.biUnion S, Real.exp (-(a * dist u u'))
        ≤ ∑ u ∈ G.biUnion S, ∑ u' ∈ fat n r S G', Real.exp (-(a * dist u u')) :=
          sum_le_sum fun u _ ↦ sum_le_sum_of_subset_of_nonneg (hfat G') fun u' _ _ ↦
            (Real.exp_pos _).le
      _ ≤ ∑ u ∈ fat n r S G, ∑ u' ∈ fat n r S G', Real.exp (-(a * dist u u')) :=
          sum_le_sum_of_subset_of_nonneg (hfat G) fun u _ _ ↦
            sum_nonneg fun u' _ ↦ (Real.exp_pos _).le
  · -- the constants
    obtain ⟨t, ht⟩ : ∃ t, t = rate - c - 2 := ⟨_, rfl⟩
    rw [← ht] at hgap ⊢
    have h4 : t * Real.exp (-t) ≤ 1 := by
      have h5 := mul_le_mul_of_nonneg_right
        (show t ≤ Real.exp t by linarith [Real.add_one_le_exp t]) (Real.exp_pos (-t)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
    have h6 := mul_le_mul_of_nonneg_right hgap (Real.exp_pos (-t)).le
    linarith

end Groups

end ColdIsing.GroupRelax

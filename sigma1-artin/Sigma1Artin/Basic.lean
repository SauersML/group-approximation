/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Tactic.Linarith
public import Sigma1Artin.Defs

/-!
# Basic facts about `Σ¹`

* `characterClass_mem_Sigma1_iff`: `[χ] ∈ Σ¹(G)` if and only if `InSigma1 χ`, so the definition does
  not depend on the character chosen in the class.
* `inSigma1_iff`: the definition does not depend on the finite generating set.
* `inSigma1_iff_exists_level`: the form with a level `-d`. For every finite generating set, `[χ]`
  lies in `Σ¹(G)` if and only if there is a `d > 0` such that any two elements with `0 ≤ χ` are
  joined by a path in the part of the Cayley graph where `-d ≤ χ`. This is the definition of `Σⁿ` in
  Section 2 of arXiv:2501.08692v3, for `n = 1`.
* `inSigma1_of_ker_fg`: the half of the theorem of Bieri, Neumann and Strebel that says when a
  character lies in `Σ¹`. Let `q : G →* A` be a homomorphism to a commutative group whose kernel is
  finitely generated. Then every character of `G` that is trivial on the kernel of `q` lies in
  `Σ¹(G)`.
* `inSigma1_of_surjective`: `Σ¹` passes to quotients.
* `characterClass_mem_Sigma1_of_ker_fg`: in particular, if the kernel of a nonzero character `χ` is
  finitely generated, then `[χ]` and `[-χ]` lie in `Σ¹(G)`.

## The proof of the statements on kernels

Take generators `X` of `G` and `S` of the kernel of `q`. A product of letters of `X` and their
inverses, all with `0 ≤ χ`, gives a path that never goes down. Every `g` has such products `P` and
`Q` with `q P = q (g * Q)`. For `0 ≤ χ g` walk up from `1` to `P`, then from `P` to `g * Q` with
letters of `S`, where `χ` does not change, and then down from `g * Q` to `g`.
-/

@[expose] public section

set_option autoImplicit false

namespace Sigma1Artin

variable {G : Type*} [Group G]

/-! ### Values of a character -/

theorem value_one (χ : G →* Multiplicative ℝ) : value χ 1 = 0 := by
  simp [value]

theorem value_mul (χ : G →* Multiplicative ℝ) (g h : G) :
    value χ (g * h) = value χ g + value χ h := by
  simp [value]

theorem value_inv (χ : G →* Multiplicative ℝ) (g : G) : value χ g⁻¹ = -value χ g := by
  simp [value]

theorem value_pow (χ : G →* Multiplicative ℝ) (g : G) (n : ℕ) :
    value χ (g ^ n) = n * value χ g := by
  simp [value]

theorem value_one_character (g : G) : value (1 : G →* Multiplicative ℝ) g = 0 := by
  simp [value]

theorem value_inv_character (χ : G →* Multiplicative ℝ) (g : G) :
    value χ⁻¹ g = -value χ g := by
  simp [value]

theorem value_eq_zero_iff (χ : G →* Multiplicative ℝ) (g : G) : value χ g = 0 ↔ g ∈ χ.ker := by
  rw [MonoidHom.mem_ker, value, toAdd_eq_zero]

/-- A nonzero character is nonzero on some element of a generating set. -/
theorem exists_value_ne_zero {X : Set G} (hgen : Subgroup.closure X = ⊤)
    {χ : G →* Multiplicative ℝ} (hχ : χ ≠ 1) : ∃ x ∈ X, value χ x ≠ 0 := by
  by_contra hall
  apply hχ
  have hle : Subgroup.closure X ≤ χ.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    exact (value_eq_zero_iff χ x).mp (by_contra fun h => hall ⟨x, hx, h⟩)
  rw [hgen] at hle
  exact MonoidHom.ext fun g => MonoidHom.mem_ker.mp (hle (Subgroup.mem_top g))

/-! ### Paths above a level -/

/-- An edge of the Cayley graph (or a loop) with both ends at a height of at least `c`. -/
def Step (X : Set G) (χ : G →* Multiplicative ℝ) (c : ℝ) (g h : G) : Prop :=
  c ≤ value χ g ∧ c ≤ value χ h ∧ ∃ x ∈ X, g * x = h ∨ g = h * x

/-- A path in the Cayley graph whose vertices all have a height of at least `c`. -/
abbrev Joined (X : Set G) (χ : G →* Multiplicative ℝ) (c : ℝ) : G → G → Prop :=
  Relation.ReflTransGen (Step X χ c)

variable {X Y : Set G} {χ : G →* Multiplicative ℝ} {c c' : ℝ} {g h k : G}

theorem Step.symm (hs : Step X χ c g h) : Step X χ c h g := by
  obtain ⟨h1, h2, x, hx, h3⟩ := hs
  exact ⟨h2, h1, x, hx, h3.symm.imp Eq.symm Eq.symm⟩

theorem joined_of_eq (hgh : g = h) : Joined X χ c g h := by
  subst hgh
  exact Relation.ReflTransGen.refl

theorem joined_symm (hj : Joined X χ c g h) : Joined X χ c h g := by
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

theorem joined_mono (hc : c' ≤ c) (hj : Joined X χ c g h) : Joined X χ c' g h := by
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail ⟨hc.trans hs.1, hc.trans hs.2.1, hs.2.2⟩

/-- Left translation by `k` moves paths up by `χ k`. -/
theorem joined_translate (k : G) (hj : Joined X χ c g h) :
    Joined X χ (c + value χ k) (k * g) (k * h) := by
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨h1, h2, x, hx, h3⟩ := hs
    refine ih.tail ⟨?_, ?_, x, hx, ?_⟩
    · rw [value_mul]
      linarith
    · rw [value_mul]
      linarith
    · rcases h3 with h3 | h3
      · exact Or.inl (by rw [mul_assoc, h3])
      · exact Or.inr (by rw [mul_assoc, ← h3])

/-- The upper part of the Cayley graph is connected if and only if `1` is joined to all its
elements. -/
theorem connected_iff (X : Set G) (χ : G →* Multiplicative ℝ) :
    (upperCayleyGraph X χ).Connected ↔ ∀ g, 0 ≤ value χ g → Joined X χ 0 1 g := by
  have h1 : (0 : ℝ) ≤ value χ 1 := (value_one χ).ge
  constructor
  · intro hc g hg
    have key : ∀ a b : {g : G | 0 ≤ value χ g},
        Relation.ReflTransGen (upperCayleyGraph X χ).Adj a b → Joined X χ 0 a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b d _ hs ih =>
        have hs' : (SimpleGraph.mulCayley X).Adj b.1 d.1 := hs
        rw [SimpleGraph.mulCayley_adj'] at hs'
        exact ih.tail ⟨b.2, d.2, hs'.2⟩
    exact key ⟨1, h1⟩ ⟨g, hg⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc.preconnected _ _))
  · intro hall
    have key : ∀ g, Joined X χ 0 1 g → ∀ hg : 0 ≤ value χ g,
        (upperCayleyGraph X χ).Reachable ⟨1, h1⟩ ⟨g, hg⟩ := by
      intro g hj
      induction hj with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail b d _ hs ih =>
        intro hd
        by_cases hbd : b = d
        · subst hbd
          exact ih hd
        · have hadj : (SimpleGraph.mulCayley X).Adj b d := by
            rw [SimpleGraph.mulCayley_adj']
            exact ⟨hbd, hs.2.2⟩
          have hadj' : (upperCayleyGraph X χ).Adj ⟨b, hs.1⟩ ⟨d, hd⟩ := hadj
          exact (ih hs.1).trans hadj'.reachable
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨1, h1⟩, fun g => key g.1 (hall g.1 g.2) g.2⟩

/-! ### The class of a character -/

/-- Two characters with the same class are positive multiples of each other. -/
theorem exists_pos_mul_of_characterClass_eq {χ ψ : G →* Multiplicative ℝ} {hχ : χ ≠ 1} {hψ : ψ ≠ 1}
    (heq : characterClass χ hχ = characterClass ψ hψ) :
    ∃ t : ℝ, 0 < t ∧ ∀ g, value χ g = t * value ψ g := by
  have h : (characterSetoid G).r ⟨χ, hχ⟩ ⟨ψ, hψ⟩ :=
    (Quotient.eq (r := characterSetoid G)).mp heq
  exact h

/-- Every point of the character sphere is the class of a character. -/
theorem exists_characterClass_eq (x : CharacterSphere G) :
    ∃ (χ : G →* Multiplicative ℝ) (hχ : χ ≠ 1), characterClass χ hχ = x := by
  obtain ⟨χ, h⟩ := Quotient.exists_rep x
  exact ⟨χ.1, χ.2, h⟩

/-- `[χ] ∈ Σ¹(G)` can be tested on `χ` itself. -/
theorem characterClass_mem_Sigma1_iff (χ : G →* Multiplicative ℝ) (hχ : χ ≠ 1) :
    characterClass χ hχ ∈ Sigma1 G ↔ InSigma1 χ := by
  constructor
  · rintro ⟨ψ, hψ, heq, X, hfin, hgen, hcon⟩
    obtain ⟨t, ht, hval⟩ := exists_pos_mul_of_characterClass_eq heq
    refine ⟨X, hfin, hgen, ?_⟩
    rw [connected_iff] at hcon ⊢
    intro g hg
    rw [hval g] at hg
    have hj := hcon g ((mul_nonneg_iff_of_pos_left ht).mp hg)
    clear hg
    induction hj with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine ih.tail ⟨?_, ?_, hs.2.2⟩
      · rw [hval]
        exact mul_nonneg ht.le hs.1
      · rw [hval]
        exact mul_nonneg ht.le hs.2.1
  · intro h
    exact ⟨χ, hχ, rfl, h⟩

/-! ### Another generating set -/

/-- Multiplication by a fixed element is a path in the letters of `Y` that goes down by a bounded
amount only. -/
theorem exists_dip (hgen : Subgroup.closure Y = ⊤) (χ : G →* Multiplicative ℝ) (x : G) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ) (g : G), c + D ≤ value χ g → Joined Y χ c g (g * x) := by
  have hx : x ∈ Subgroup.closure Y := by
    rw [hgen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    refine ⟨|value χ y|, abs_nonneg _, fun c g hg => ?_⟩
    have h1 := abs_nonneg (value χ y)
    have h2 := neg_abs_le (value χ y)
    refine Relation.ReflTransGen.single ⟨by linarith, ?_, y, hy, Or.inl rfl⟩
    rw [value_mul]
    linarith
  | one => exact ⟨0, le_rfl, fun _ g _ => joined_of_eq (mul_one g).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨D, h0, hD⟩ := hx
    obtain ⟨E, h0', hE⟩ := hy
    have h1 := abs_nonneg (value χ x)
    have h2 := neg_abs_le (value χ x)
    refine ⟨D + E + |value χ x|, by linarith, fun c g hg => ?_⟩
    rw [← mul_assoc]
    refine (hD c g (by linarith)).trans (hE c (g * x) ?_)
    rw [value_mul]
    linarith
  | inv x _ hx =>
    obtain ⟨D, h0, hD⟩ := hx
    have h1 := abs_nonneg (value χ x)
    have h2 := le_abs_self (value χ x)
    refine ⟨D + |value χ x|, by linarith, fun c g hg => ?_⟩
    have h3 := hD c (g * x⁻¹) (by rw [value_mul, value_inv]; linarith)
    rw [inv_mul_cancel_right] at h3
    exact joined_symm h3

/-- If `X` is finite, then every path in the letters of `X` can be replaced by a path in the letters
of `Y`, at the price of a constant. -/
theorem exists_replace (hX : X.Finite) (hgen : Subgroup.closure Y = ⊤)
    (χ : G →* Multiplicative ℝ) :
    ∃ D : ℝ, ∀ (c : ℝ) (g h : G), Joined X χ (c + D) g h → Joined Y χ c g h := by
  choose D hD using exists_dip hgen χ
  obtain ⟨B, hB⟩ := (hX.image D).bddAbove
  refine ⟨B, fun c g h hj => ?_⟩
  have hstep : ∀ x ∈ X, ∀ k, c + B ≤ value χ k → Joined Y χ c k (k * x) := by
    intro x hx k hk
    have h1 : D x ≤ B := hB (Set.mem_image_of_mem D hx)
    exact (hD x).2 c k (by linarith)
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d _ hs ih =>
    obtain ⟨h1, h2, x, hx, h3⟩ := hs
    refine ih.trans ?_
    rcases h3 with h3 | h3
    · rw [← h3]
      exact hstep x hx b h1
    · rw [h3]
      exact joined_symm (hstep x hx d h2)

/-- A generating set has, for a nonzero character, a letter or an inverse of a letter that goes
up. -/
theorem exists_up (hgen : Subgroup.closure Y = ⊤) (hχ : χ ≠ 1) :
    ∃ t : G, 0 < value χ t ∧ ∀ (n : ℕ) (g : G), 0 ≤ value χ g → Joined Y χ 0 g (g * t ^ n) := by
  suffices hs : ∃ t : G, 0 < value χ t ∧ ∀ g : G, 0 ≤ value χ g → Step Y χ 0 g (g * t) by
    obtain ⟨t, ht, hstep⟩ := hs
    refine ⟨t, ht, fun n g hg => ?_⟩
    induction n with
    | zero => exact joined_of_eq (by rw [pow_zero, mul_one])
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      refine ih.tail (hstep _ ?_)
      rw [value_mul, value_pow]
      exact add_nonneg hg (mul_nonneg n.cast_nonneg ht.le)
  obtain ⟨y, hy, hne⟩ := exists_value_ne_zero hgen hχ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < value χ y⁻¹ := by
      rw [value_inv]
      linarith
    refine ⟨y⁻¹, hpos, fun g hg => ⟨hg, ?_, y, hy, Or.inr (inv_mul_cancel_right g y).symm⟩⟩
    rw [value_mul]
    linarith
  · refine ⟨y, hgt, fun g hg => ⟨hg, ?_, y, hy, Or.inl rfl⟩⟩
    rw [value_mul]
    linarith

/-- The main step for the independence of the generating set: a finite set `X` whose paths join the
elements with `0 ≤ χ` above some level `-d` may be replaced by any generating set `Y`, and then
the level is `0`. -/
theorem joined_of_level (hX : X.Finite) (hgen : Subgroup.closure Y = ⊤) (hχ : χ ≠ 1) {d : ℝ}
    (hd : ∀ g, 0 ≤ value χ g → Joined X χ (-d) 1 g) (g : G) (hg : 0 ≤ value χ g) :
    Joined Y χ 0 1 g := by
  obtain ⟨D, hD⟩ := exists_replace hX hgen χ
  obtain ⟨t, ht, hup⟩ := exists_up hgen hχ
  obtain ⟨n, hn⟩ := exists_nat_ge ((D + d) / value χ t)
  have hn' : D + d ≤ n * value χ t := (div_le_iff₀ ht).mp hn
  have h1 : 0 ≤ value χ ((t ^ n)⁻¹ * g * t ^ n) := by
    rw [value_mul, value_mul, value_inv]
    linarith
  have h2 := joined_translate (t ^ n) (hd _ h1)
  rw [mul_one, mul_assoc, mul_inv_cancel_left] at h2
  have h3 : Joined Y χ 0 (t ^ n) (g * t ^ n) := by
    refine hD 0 _ _ (joined_mono ?_ h2)
    rw [value_pow]
    linarith
  have h4 := hup n 1 (value_one χ).ge
  rw [one_mul] at h4
  exact (h4.trans h3).trans (joined_symm (hup n g hg))

/-- **`Σ¹` does not depend on the finite generating set.** -/
theorem inSigma1_iff (hχ : χ ≠ 1) (hY : Y.Finite) (hgen : Subgroup.closure Y = ⊤) :
    InSigma1 χ ↔ (upperCayleyGraph Y χ).Connected := by
  constructor
  · rintro ⟨X, hX, -, hcon⟩
    rw [connected_iff] at hcon ⊢
    refine joined_of_level (d := 0) hX hgen hχ fun g hg => ?_
    rw [neg_zero]
    exact hcon g hg
  · intro hcon
    exact ⟨Y, hY, hgen, hcon⟩

/-! ### The form with a level `-d` -/

theorem joined_of_walk (p : (SimpleGraph.mulCayley X).Walk g h)
    (hp : ∀ k ∈ p.support, c ≤ value χ k) : Joined X χ c g h := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj q ih =>
    rw [SimpleGraph.mulCayley_adj'] at hadj
    refine Relation.ReflTransGen.head ⟨hp _ (by simp), hp _ (by simp), hadj.2⟩ (ih fun k hk => ?_)
    exact hp k (by simp [hk])

theorem exists_walk_of_joined (hg : c ≤ value χ g) (hj : Joined X χ c g h) :
    ∃ p : (SimpleGraph.mulCayley X).Walk g h, ∀ k ∈ p.support, c ≤ value χ k := by
  induction hj with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using hg⟩
  | @tail b d _ hs ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases hbd : b = d
    · subst hbd
      exact ⟨p, hp⟩
    · have hadj : (SimpleGraph.mulCayley X).Adj b d := by
        rw [SimpleGraph.mulCayley_adj']
        exact ⟨hbd, hs.2.2⟩
      refine ⟨p.concat hadj, fun k hk => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | hk
      · exact hp k hk
      · rw [hk]
        exact hs.2.1

/-- `[χ] ∈ Σ¹(G)` if and only if, for some `d > 0`, any two elements with `0 ≤ χ` are joined by a
path of the Cayley graph on which `-d ≤ χ`. -/
theorem inSigma1_iff_exists_level (hχ : χ ≠ 1) (hY : Y.Finite) (hgen : Subgroup.closure Y = ⊤) :
    InSigma1 χ ↔ ∃ d : ℝ, 0 < d ∧ ∀ g h : G, 0 ≤ value χ g → 0 ≤ value χ h →
      ∃ p : (SimpleGraph.mulCayley Y).Walk g h, ∀ k ∈ p.support, -d ≤ value χ k := by
  rw [inSigma1_iff hχ hY hgen, connected_iff]
  constructor
  · intro hall
    refine ⟨1, one_pos, fun g h hg hh => ?_⟩
    have hj : Joined Y χ 0 g h := (joined_symm (hall g hg)).trans (hall h hh)
    have h1 : (-1 : ℝ) ≤ 0 := by linarith
    exact exists_walk_of_joined (h1.trans hg) (joined_mono h1 hj)
  · rintro ⟨d, -, hd⟩
    refine joined_of_level (d := d) hY hgen hχ fun g hg => ?_
    obtain ⟨p, hp⟩ := hd 1 g (value_one χ).ge hg
    exact joined_of_walk p hp

/-! ### Quotients -/

/-- If the pullback of `χ` along a surjective homomorphism lies in `Σ¹`, then so does `χ`. -/
theorem inSigma1_of_surjective {G H : Type*} [Group G] [Group H] (p : G →* H)
    (hp : Function.Surjective p) (χ : H →* Multiplicative ℝ) (h : InSigma1 (χ.comp p)) :
    InSigma1 χ := by
  obtain ⟨X, hfin, hgen, hcon⟩ := h
  refine ⟨p '' X, hfin.image p, ?_, ?_⟩
  · rw [← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective p hp
  · rw [connected_iff] at hcon ⊢
    have key : ∀ g, Joined X (χ.comp p) 0 1 g → Joined (p '' X) χ 0 1 (p g) := by
      intro g hj
      induction hj with
      | refl => exact joined_of_eq (map_one p).symm
      | tail _ hs ih =>
        obtain ⟨h1, h2, x, hx, h3⟩ := hs
        refine ih.tail ⟨h1, h2, p x, Set.mem_image_of_mem p hx, ?_⟩
        rcases h3 with h3 | h3
        · exact Or.inl (by rw [← h3, map_mul])
        · exact Or.inr (by rw [h3, map_mul])
    intro k hk
    obtain ⟨g, rfl⟩ := hp k
    exact key g (hcon g hk)

/-! ### Kernels that are finitely generated -/

/-- Multiplication by `P` is a path that never goes below its start. -/
def Rises (X : Set G) (χ : G →* Multiplicative ℝ) (P : G) : Prop :=
  0 ≤ value χ P ∧ ∀ (c : ℝ) (k : G), c ≤ value χ k → Joined X χ c k (k * P)

theorem rises_one (X : Set G) (χ : G →* Multiplicative ℝ) : Rises X χ 1 :=
  ⟨(value_one χ).ge, fun _ k _ => joined_of_eq (mul_one k).symm⟩

theorem Rises.mul {P Q : G} (hP : Rises X χ P) (hQ : Rises X χ Q) : Rises X χ (P * Q) := by
  refine ⟨?_, fun c k hk => ?_⟩
  · rw [value_mul]
    exact add_nonneg hP.1 hQ.1
  · rw [← mul_assoc]
    refine (hP.2 c k hk).trans (hQ.2 c (k * P) ?_)
    rw [value_mul]
    linarith [hP.1]

theorem rises_letter {x : G} (hx : x ∈ X) (h0 : 0 ≤ value χ x) : Rises X χ x := by
  refine ⟨h0, fun c k hk => Relation.ReflTransGen.single ⟨hk, ?_, x, hx, Or.inl rfl⟩⟩
  rw [value_mul]
  linarith

theorem rises_letter_inv {x : G} (hx : x ∈ X) (h0 : value χ x ≤ 0) : Rises X χ x⁻¹ := by
  have h1 : 0 ≤ value χ x⁻¹ := by
    rw [value_inv]
    linarith
  refine ⟨h1, fun c k hk =>
    Relation.ReflTransGen.single ⟨hk, ?_, x, hx, Or.inr (inv_mul_cancel_right k x).symm⟩⟩
  rw [value_mul]
  linarith

/-- Modulo the kernel of a homomorphism to a commutative group, every element is a quotient of two
elements that rise. -/
theorem exists_rises {A : Type*} [CommGroup A] (q : G →* A) (hgen : Subgroup.closure Y = ⊤)
    (hYX : Y ⊆ X) (χ : G →* Multiplicative ℝ) (g : G) :
    ∃ P Q : G, Rises X χ P ∧ Rises X χ Q ∧ q P = q g * q Q := by
  have hg : g ∈ Subgroup.closure Y := by
    rw [hgen]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases le_total 0 (value χ y) with h0 | h0
    · exact ⟨y, 1, rises_letter (hYX hy) h0, rises_one X χ, by rw [map_one, mul_one]⟩
    · exact ⟨1, y⁻¹, rises_one X χ, rises_letter_inv (hYX hy) h0,
        by rw [map_one, map_inv, mul_inv_cancel]⟩
  | one => exact ⟨1, 1, rises_one X χ, rises_one X χ, by rw [map_one, mul_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hP, hQ, h⟩ := hx
    obtain ⟨P', Q', hP', hQ', h'⟩ := hy
    refine ⟨P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_⟩
    rw [map_mul, map_mul, map_mul, h, h', mul_mul_mul_comm]
  | inv x _ hx =>
    obtain ⟨P, Q, hP, hQ, h⟩ := hx
    exact ⟨Q, P, hQ, hP, by rw [h, map_inv, inv_mul_cancel_left]⟩

/-- **The easy half of the theorem of Bieri, Neumann and Strebel.** Let `G` be finitely generated,
and let `q` be a homomorphism from `G` to a commutative group whose kernel is finitely generated.
Then every character that is trivial on the kernel of `q` lies in `Σ¹(G)`. -/
theorem inSigma1_of_ker_fg {A : Type*} [CommGroup A] (hG : Group.FG G) (q : G →* A)
    (hq : q.ker.FG) (χ : G →* Multiplicative ℝ) (hle : q.ker ≤ χ.ker) : InSigma1 χ := by
  obtain ⟨X, hX, hXfin⟩ := Group.fg_iff.mp hG
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp hq
  have hker : ∀ s ∈ Subgroup.closure S, Rises (X ∪ S) χ s ∧ Rises (X ∪ S) χ s⁻¹ := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      have h0 : value χ x = 0 := by
        rw [value_eq_zero_iff]
        apply hle
        rw [← hS]
        exact Subgroup.subset_closure hx
      exact ⟨rises_letter (Or.inr hx) h0.ge, rises_letter_inv (Or.inr hx) h0.le⟩
    | one =>
      rw [inv_one]
      exact ⟨rises_one _ χ, rises_one _ χ⟩
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev]
      exact ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
    | inv x _ hx =>
      rw [inv_inv]
      exact ⟨hx.2, hx.1⟩
  refine ⟨X ∪ S, hXfin.union hSfin, ?_, ?_⟩
  · rw [eq_top_iff, ← hX]
    exact Subgroup.closure_mono Set.subset_union_left
  rw [connected_iff]
  intro g hg
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_rises q hX (Set.subset_union_left (t := S)) χ g
  have hs : P⁻¹ * (g * Q) ∈ Subgroup.closure S := by
    rw [hS, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hPQ, inv_mul_cancel]
  have h1 := hP.2 0 1 (value_one χ).ge
  rw [one_mul] at h1
  have h2 := (hker _ hs).1.2 0 P hP.1
  rw [mul_inv_cancel_left] at h2
  exact (h1.trans h2).trans (joined_symm (hQ.2 0 g hg))

/-- **The half that is needed for the conjecture.** Let `G` be finitely generated and let `χ` be a
nonzero character whose kernel is finitely generated. Then `[χ]` and `[-χ]` lie in `Σ¹(G)`. (The
group of characters is written multiplicatively, so `-χ` is `χ⁻¹` here.) -/
theorem characterClass_mem_Sigma1_of_ker_fg (hG : Group.FG G) (χ : G →* Multiplicative ℝ)
    (hχ : χ ≠ 1) (hker : χ.ker.FG) :
    characterClass χ hχ ∈ Sigma1 G ∧
      characterClass χ⁻¹ (inv_ne_one.mpr hχ) ∈ Sigma1 G := by
  rw [characterClass_mem_Sigma1_iff, characterClass_mem_Sigma1_iff]
  refine ⟨inSigma1_of_ker_fg hG χ hker χ le_rfl, inSigma1_of_ker_fg hG χ hker χ⁻¹ fun g hg => ?_⟩
  rw [← value_eq_zero_iff] at hg ⊢
  rw [value_inv_character, hg, neg_zero]

/-- If any two elements of a finitely generated group commute, then all its characters lie
in `Σ¹`. -/
theorem inSigma1_of_commute {G : Type*} [Group G] (hG : Group.FG G)
    (hcomm : ∀ g h : G, g * h = h * g) (χ : G →* Multiplicative ℝ) : InSigma1 χ := by
  have hbot : (Group.Abelianization.of : G →* Group.Abelianization G).ker = ⊥ := by
    rw [Group.Abelianization.ker_of, eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm g h
  refine inSigma1_of_ker_fg hG Group.Abelianization.of ?_ χ ?_
  · rw [hbot]
    exact Subgroup.FG.bot
  · rw [hbot]
    exact bot_le

end Sigma1Artin

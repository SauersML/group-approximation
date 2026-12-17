import Mathlib

/-!
# Patterns with few common letters

`exists_patterns`: for `q = 2 ^ k` there are `4 q ^ 2` families of permutations of the numbers below
`q`, one permutation for each column `a < q`, such that rows of two different families agree in at
most three columns.  The rows are the graphs of the polynomials `t + c₁ a + c₂ a ^ 2 + c₃ a ^ 3`
over the field with `q` elements, and the difference of two of them has at most three roots.
-/

open Finset

namespace NoQuantitativeDye

/-- A cubic polynomial that is not constant has at most three roots.  Here the roots are the values
of an injective function `x` on `s`. -/
theorem card_le_three_of_cubic {F ι : Type} [Field F] {s : Finset ι} {x : ι → F} {c₀ c₁ c₂ c₃ : F}
    (hc : ¬ (c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0)) (hx : Set.InjOn x s)
    (hs : ∀ a ∈ s, c₃ * x a ^ 3 + c₂ * x a ^ 2 + c₁ * x a + c₀ = 0) : #s ≤ 3 := by
  classical
  let P : Cubic F := ⟨c₃, c₂, c₁, c₀⟩
  have h0 : P.toPoly ≠ 0 := by
    intro h
    have h1 : P = 0 := (Cubic.toPoly_eq_zero_iff P).1 h
    have h2 := congrArg Cubic.c h1
    have h3 := congrArg Cubic.b h1
    have h4 := congrArg Cubic.a h1
    exact hc ⟨h2, h3, h4⟩
  refine (card_le_card_of_injOn (t := P.roots.toFinset) x (fun a ha ↦ ?_) hx).trans
    (Cubic.card_roots_le (P := P))
  rw [Finset.mem_coe, Multiset.mem_toFinset, Cubic.mem_roots_iff h0]
  exact hs a (Finset.mem_coe.1 ha)

/-- The patterns over a field with `q` elements: there are `N` of them if `N ≤ q ^ 3`. -/
theorem exists_patterns_of_field {F : Type} [Field F] [Finite F] {q N : ℕ} (hF : Nat.card F = q)
    (hN : N ≤ q ^ 3) :
    ∃ g : ℕ → ℕ → Equiv.Perm ℕ, (∀ f a t, g f a t < q ↔ t < q) ∧
      ∀ f f', f < N → f' < N → f ≠ f' →
        ∀ t t', t < q → t' < q → #{a ∈ range q | g f a t = g f' a t'} ≤ 3 := by
  -- the letters and the columns are elements of `F`
  obtain ⟨e⟩ : Nonempty (F ≃ {n : ℕ // n < q}) :=
    ⟨(Finite.equivFinOfCardEq hF).trans
      ⟨fun i ↦ ⟨i.1, i.2⟩, fun i ↦ ⟨i.1, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → F, ∀ a b, a < q → b < q → x a = x b → a = b := by
    refine ⟨fun a ↦ if h : a < q then e.symm ⟨a, h⟩ else 0, fun a b ha hb h ↦ ?_⟩
    have h1 : e.symm ⟨a, ha⟩ = e.symm ⟨b, hb⟩ := by simpa only [dif_pos ha, dif_pos hb] using h
    exact congrArg Subtype.val (e.symm.injective h1)
  -- the coefficients of the pattern `f`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → F × F × F, ∀ f f', f < N → f' < N → c f = c f' → f = f' := by
    have := Fintype.ofFinite F
    have hF' : Fintype.card F = q := by rw [← hF, Nat.card_eq_fintype_card]
    have hle : Fintype.card (Fin N) ≤ Fintype.card (F × F × F) := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, hF']
      calc N ≤ q ^ 3 := hN
        _ = q * (q * q) := by ring
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun f ↦ if h : f < N then i ⟨f, h⟩ else (0, 0, 0), fun f f' hf hf' h ↦ ?_⟩
    have h1 : i ⟨f, hf⟩ = i ⟨f', hf'⟩ := by simpa only [dif_pos hf, dif_pos hf'] using h
    exact congrArg Fin.val (i.injective h1)
  obtain ⟨g, hg, hg'⟩ : ∃ g : ℕ → ℕ → Equiv.Perm ℕ,
      (∀ f a t (ht : t < q), g f a t = (e (e.symm ⟨t, ht⟩ +
        ((c f).2.2 * x a ^ 3 + (c f).2.1 * x a ^ 2 + (c f).1 * x a)) : ℕ)) ∧
      ∀ f a t, ¬ t < q → g f a t = t :=
    ⟨fun f a ↦ (Equiv.addRight
        ((c f).2.2 * x a ^ 3 + (c f).2.1 * x a ^ 2 + (c f).1 * x a)).extendDomain e,
      fun _ _ _ ht ↦ Equiv.Perm.extendDomain_apply_subtype _ e ht,
      fun _ _ _ ht ↦ Equiv.Perm.extendDomain_apply_not_subtype _ e ht⟩
  refine ⟨g, fun f a t ↦ ?_, fun f f' hf hf' hne t t' ht ht' ↦ ?_⟩
  · by_cases ht : t < q
    · rw [hg f a t ht]
      exact ⟨fun _ ↦ ht, fun _ ↦ (e _).2⟩
    · rw [hg' f a t ht]
  · refine card_le_three_of_cubic (x := x) (c₀ := e.symm ⟨t, ht⟩ - e.symm ⟨t', ht'⟩)
      (c₁ := (c f).1 - (c f').1) (c₂ := (c f).2.1 - (c f').2.1) (c₃ := (c f).2.2 - (c f').2.2)
      ?_ ?_ ?_
    · rintro ⟨h1, h2, h3⟩
      exact hne (hc f f' hf hf' (Prod.ext (sub_eq_zero.1 h1)
        (Prod.ext (sub_eq_zero.1 h2) (sub_eq_zero.1 h3))))
    · intro a ha b hb h
      exact hx a b (mem_range.1 (mem_filter.1 (Finset.mem_coe.1 ha)).1)
        (mem_range.1 (mem_filter.1 (Finset.mem_coe.1 hb)).1) h
    · intro a ha
      have h1 : g f a t = g f' a t' := (mem_filter.1 ha).2
      rw [hg f a t ht, hg f' a t' ht'] at h1
      have h2 := e.injective (Subtype.ext h1)
      linear_combination h2

/-- Let `q = 2 ^ k`.  There are `4 q ^ 2` patterns `f`, each with `q` rows `t`: the row `t` of `f`
has the letter `g f a t` in the column `a`.  In each column of a pattern the `q` letters are all
different, and rows of two different patterns agree in at most three columns. -/
theorem exists_patterns {k : ℕ} (hk : 2 ≤ k) :
    ∃ g : ℕ → ℕ → Equiv.Perm ℕ, (∀ f a t, g f a t < 2 ^ k ↔ t < 2 ^ k) ∧
      ∀ f f', f < 2 ^ (2 * k + 2) → f' < 2 ^ (2 * k + 2) → f ≠ f' →
        ∀ t t', t < 2 ^ k → t' < 2 ^ k → #{a ∈ range (2 ^ k) | g f a t = g f' a t'} ≤ 3 := by
  have h : 2 ^ (2 * k + 2) ≤ 2 ^ (k * 3) := Nat.pow_le_pow_right two_pos (by omega)
  exact exists_patterns_of_field (GaloisField.card 2 k (by omega)) (h.trans_eq (pow_mul 2 k 3))

end NoQuantitativeDye

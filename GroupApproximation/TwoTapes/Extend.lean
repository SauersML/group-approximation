import GroupApproximation.TwoTapes.Rect
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Extending a partial table

`exists_extension`: finitely many replacements `(p i, q i) ↦ (a i, b i)` with pairwise disjoint inputs,
pairwise disjoint outputs, and neither family covering the square, are all performed by one element of `2V`.

The complements are tiled by grid cells (`exists_hasTiling_compl`), a tiling by `n ≥ 1` rectangles can be
refined to one by `n + 1` (`HasTiling.succ`), and so the two complements have tilings of equal size.
-/

namespace GroupApproximation
namespace TwoTapes

open BooneHigman

/-! ### Tilings -/

/-- The rectangles `(p k, q k)` lie in `C` and every point of `C` is in exactly one of them. -/
def Tiles {κ : Type*} (p q : κ → List Bool) (C : Set Square) : Prop :=
  (∀ k, rect (p k) (q k) ⊆ C) ∧ ∀ x ∈ C, ∃ k, x ∈ rect (p k) (q k) ∧
    ∀ l, x ∈ rect (p l) (q l) → l = k

/-- `C` is tiled by `n` rectangles. -/
def HasTiling (n : ℕ) (C : Set Square) : Prop := ∃ p q : Fin n → List Bool, Tiles p q C

theorem Tiles.comp_equiv {κ κ' : Type*} {p q : κ → List Bool} {C : Set Square} (h : Tiles p q C)
    (e : κ' ≃ κ) : Tiles (p ∘ e) (q ∘ e) C := by
  refine ⟨fun k ↦ h.1 (e k), fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hu⟩ := h.2 x hx
  refine ⟨e.symm k, ?_, fun l hl ↦ ?_⟩
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hk
  · rw [← hu (e l) hl, Equiv.symm_apply_apply]

theorem Tiles.hasTiling {κ : Type*} [Finite κ] {p q : κ → List Bool} {C : Set Square}
    (h : Tiles p q C) : ∃ n, HasTiling n C := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨n, _, _, h.comp_equiv e.symm⟩

theorem HasTiling.pos {n : ℕ} {C : Set Square} (h : HasTiling n C) (hC : C.Nonempty) : 0 < n := by
  obtain ⟨p, q, -, h2⟩ := h
  obtain ⟨x, hx⟩ := hC
  obtain ⟨k, -⟩ := h2 x hx
  exact Fin.pos k

theorem isStreamPrefix_concat {p : List Bool} {c : Bool} {y : Tape} :
    IsStreamPrefix (p ++ [c]) y ↔ IsStreamPrefix p y ∧ y p.length = c := by
  constructor
  · intro h
    refine ⟨IsStreamPrefix.of_prefix (List.prefix_append p [c]) h, ?_⟩
    have h1 := h p.length (by simp)
    simpa using h1
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkp : k < p.length
    · rw [List.getElem_append_left hkp]
      exact h1 k hkp
    · obtain rfl : k = p.length := by
        rw [List.length_append, List.length_singleton] at hk
        omega
      simpa using h2

theorem mem_rect_concat {p q : List Bool} {c : Bool} {x : Square} :
    x ∈ rect (p ++ [c]) q ↔ x ∈ rect p q ∧ x.1 p.length = c := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := isStreamPrefix_concat.1 h1
    exact ⟨⟨h3, h2⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isStreamPrefix_concat.2 ⟨h1, h3⟩, h2⟩

/-- Cut one tile into two halves. -/
theorem Tiles.split {κ : Type*} [DecidableEq κ] {p q : κ → List Bool} {C : Set Square}
    (h : Tiles p q C) (k₀ : κ) :
    Tiles (fun k : Option κ ↦ k.elim (p k₀ ++ [true]) fun k ↦
        if k = k₀ then p k₀ ++ [false] else p k)
      (fun k : Option κ ↦ k.elim (q k₀) q) C := by
  have hsub : ∀ c : Bool, rect (p k₀ ++ [c]) (q k₀) ⊆ rect (p k₀) (q k₀) := fun c ↦
    rect_subset_of_prefix (List.prefix_append _ _) (List.prefix_refl _)
  constructor
  · rintro (_ | k)
    · exact (hsub true).trans (h.1 k₀)
    · by_cases hk : k = k₀
      · subst hk
        simp only [Option.elim_some, if_true]
        exact (hsub false).trans (h.1 k)
      · simp only [Option.elim_some, if_neg hk]
        exact h.1 k
  · intro x hx
    obtain ⟨k, hk, hu⟩ := h.2 x hx
    by_cases hkk : k = k₀
    · subst hkk
      cases hc : x.1 (p k).length
      · refine ⟨some k, ?_, ?_⟩
        · simp only [Option.elim_some, if_true]
          exact mem_rect_concat.2 ⟨hk, hc⟩
        · rintro (_ | l) hl
          · have h1 := (mem_rect_concat.1 hl).2
            rw [hc] at h1
            exact absurd h1 Bool.false_ne_true
          · by_cases hlk : l = k
            · rw [hlk]
            · simp only [Option.elim_some, if_neg hlk] at hl
              exact absurd (hu l hl) hlk
      · refine ⟨none, mem_rect_concat.2 ⟨hk, hc⟩, ?_⟩
        rintro (_ | l) hl
        · rfl
        · by_cases hlk : l = k
          · subst hlk
            simp only [Option.elim_some, if_true] at hl
            have h1 := (mem_rect_concat.1 hl).2
            rw [hc] at h1
            exact absurd h1.symm Bool.false_ne_true
          · simp only [Option.elim_some, if_neg hlk] at hl
            exact absurd (hu l hl) hlk
    · refine ⟨some k, ?_, ?_⟩
      · simp only [Option.elim_some, if_neg hkk]
        exact hk
      · rintro (_ | l) hl
        · exact absurd (hu k₀ (hsub true hl)).symm hkk
        · by_cases hlk : l = k₀
          · subst hlk
            simp only [Option.elim_some, if_true] at hl
            exact absurd (hu l (hsub false hl)).symm hkk
          · simp only [Option.elim_some, if_neg hlk] at hl
            rw [hu l hl]

theorem HasTiling.succ {n : ℕ} {C : Set Square} (h : HasTiling n C) (hn : 0 < n) :
    HasTiling (n + 1) C := by
  obtain ⟨p, q, hpq⟩ := h
  exact ⟨_, _, (hpq.split ⟨0, hn⟩).comp_equiv (finSuccEquiv n)⟩

theorem HasTiling.mono {n m : ℕ} {C : Set Square} (h : HasTiling n C) (hn : 0 < n) (hnm : n ≤ m) :
    HasTiling m C := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih.succ (hn.trans_le hm)

/-- The complement of finitely many rectangles is tiled by finitely many grid cells. -/
theorem exists_hasTiling_compl {ι : Type*} [Finite ι] (p q : ι → List Bool) :
    ∃ n, HasTiling n (⋃ i, rect (p i) (q i))ᶜ := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun i ↦ max (p i).length (q i).length).bddAbove
  have hp : ∀ i, (p i).length ≤ N := fun i ↦ (le_max_left _ _).trans (hN (Set.mem_range_self i))
  have hq : ∀ i, (q i).length ≤ N := fun i ↦ (le_max_right _ _).trans (hN (Set.mem_range_self i))
  let κ := {r : (Fin N → Bool) × (Fin N → Bool) //
    rect (List.ofFn r.1) (List.ofFn r.2) ⊆ (⋃ i, rect (p i) (q i))ᶜ}
  have h : Tiles (fun k : κ ↦ List.ofFn k.1.1) (fun k : κ ↦ List.ofFn k.1.2)
      (⋃ i, rect (p i) (q i))ᶜ := by
    refine ⟨fun k ↦ k.2, fun x hx ↦ ?_⟩
    have hcell : x ∈ rect (firstWord N x.1) (firstWord N x.2) :=
      ⟨isStreamPrefix_firstWord N x.1, isStreamPrefix_firstWord N x.2⟩
    refine ⟨⟨(fun i ↦ x.1 i, fun i ↦ x.2 i), fun y hy hy' ↦ hx ?_⟩, hcell, ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy'
      refine Set.mem_iUnion.2 ⟨i, mem_rect_of_mem hy hcell ?_ ?_ hi⟩
      · rw [List.length_ofFn]; exact hp i
      · rw [List.length_ofFn]; exact hq i
    · rintro ⟨⟨r, s⟩, hrs⟩ hl
      obtain ⟨h1, h2⟩ := prefix_of_mem_rect hl hcell
        (by rw [List.length_ofFn, length_firstWord]) (by rw [List.length_ofFn, length_firstWord])
      have h3 := List.ofFn_injective (h1.eq_of_length (by rw [List.length_ofFn, length_firstWord]))
      have h4 := List.ofFn_injective (h2.eq_of_length (by rw [List.length_ofFn, length_firstWord]))
      exact Subtype.ext (Prod.ext h3 h4)
  exact h.hasTiling

/-! ### Extension -/

/-- Disjoint rectangles together with a tiling of their complement tile the square. -/
theorem existsUnique_sum {ι κ : Type*} {p q : ι → List Bool} {P Q : κ → List Bool}
    (hd : Pairwise fun i j ↦ Disjoint (rect (p i) (q i)) (rect (p j) (q j)))
    (h : Tiles P Q (⋃ i, rect (p i) (q i))ᶜ) (x : Square) :
    ∃! i : ι ⊕ κ, x ∈ rect (Sum.elim p P i) (Sum.elim q Q i) := by
  by_cases hx : x ∈ ⋃ i, rect (p i) (q i)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    refine ⟨Sum.inl i, hi, ?_⟩
    rintro (j | k) hj
    · by_contra hne
      exact Set.disjoint_left.1 (hd fun hij : j = i ↦ hne (congrArg Sum.inl hij)) hj hi
    · exact absurd hx (h.1 k hj)
  · obtain ⟨k, hk, hu⟩ := h.2 x hx
    refine ⟨Sum.inr k, hk, ?_⟩
    rintro (j | l) hl
    · exact absurd (Set.mem_iUnion.2 ⟨j, hl⟩) hx
    · exact congrArg Sum.inr (hu l hl)

/-- **Extension of a partial table.** -/
theorem exists_extension {ι : Type*} [Finite ι] (p q a b : ι → List Bool)
    (hin : Pairwise fun i j ↦ Disjoint (rect (p i) (q i)) (rect (p j) (q j)))
    (hout : Pairwise fun i j ↦ Disjoint (rect (a i) (b i)) (rect (a j) (b j)))
    (hinc : (⋃ i, rect (p i) (q i)) ≠ Set.univ) (houtc : (⋃ i, rect (a i) (b i)) ≠ Set.univ) :
    ∃ f : brinTwoV, ∀ i, MapsRect f.1 (p i) (q i) (a i) (b i) := by
  obtain ⟨n, hn⟩ := exists_hasTiling_compl p q
  obtain ⟨m, hm⟩ := exists_hasTiling_compl a b
  have hn0 := hn.pos (Set.nonempty_compl.2 hinc)
  have hm0 := hm.pos (Set.nonempty_compl.2 houtc)
  obtain ⟨P, Q, hPQ⟩ := hn.mono hn0 (le_max_left n m)
  obtain ⟨A, B, hAB⟩ := hm.mono hm0 (le_max_right n m)
  obtain ⟨f, hf⟩ := exists_of_table (Sum.elim p P) (Sum.elim q Q) (Sum.elim a A) (Sum.elim b B)
    (existsUnique_sum hin hPQ) (existsUnique_sum hout hAB)
  exact ⟨f, fun i ↦ hf (Sum.inl i)⟩

theorem rect_ne_univ {p q : List Bool} (h : p ≠ [] ∨ q ≠ []) : rect p q ≠ Set.univ := by
  intro hu
  rcases h with h | h
  · obtain ⟨c, p, rfl⟩ := List.exists_cons_of_ne_nil h
    have h1 : ((fun _ ↦ !c, fun _ ↦ false) : Square) ∈ rect (c :: p) q := by
      rw [hu]; exact Set.mem_univ _
    have h2 : (!c) = c := h1.1 0 (Nat.succ_pos _)
    cases c <;> exact absurd h2 (by decide)
  · obtain ⟨c, q, rfl⟩ := List.exists_cons_of_ne_nil h
    have h1 : ((fun _ ↦ false, fun _ ↦ !c) : Square) ∈ rect p (c :: q) := by
      rw [hu]; exact Set.mem_univ _
    have h2 : (!c) = c := h1.2 0 (Nat.succ_pos _)
    cases c <;> exact absurd h2 (by decide)

/-- `2V` moves any proper rectangle to any other proper rectangle by prefix replacement. -/
theorem exists_mapsRect_of_ne {p q a b : List Bool} (h : p ≠ [] ∨ q ≠ []) (h' : a ≠ [] ∨ b ≠ []) :
    ∃ f : brinTwoV, MapsRect f.1 p q a b := by
  obtain ⟨f, hf⟩ := exists_extension (fun _ : Unit ↦ p) (fun _ ↦ q) (fun _ ↦ a) (fun _ ↦ b)
    (fun i j hij ↦ absurd rfl hij) (fun i j hij ↦ absurd rfl hij)
    (by rw [Set.iUnion_const]; exact rect_ne_univ h) (by rw [Set.iUnion_const]; exact rect_ne_univ h')
  exact ⟨f, hf ()⟩

end TwoTapes
end GroupApproximation

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Rotate
public import FreeActionsGeometricDimension.FixedPrice.Picture

/-!
# Sums over faces, and more on runs

Tools for the count of corners in `Greendlinger.lean`:

* `face_sum`: a function on the points of a permutation `ψ` whose sum over each cycle of length `n` is at
  most `6 (n - 2)`, for the reasons that occur there, has a sum of at most `6 |D| - 12 nc ψ`;
* `run_back`: a chain of linked neighbours gives a run in the opposite direction;
* `exists_linked`: where a chain of linked neighbours ends;
* `IsPic.dipole`: two vertices with inverse words that are joined by an edge can be removed.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv

/-! ### Sums over lists -/

section Sums

variable {β : Type*}

theorem lsum_nonneg (f : β → ℤ) : ∀ l : List β, (∀ a ∈ l, 0 ≤ f a) → 0 ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self)
      (lsum_nonneg f l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lsum_zero (f : β → ℤ) : ∀ l : List β, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact lsum_zero f l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem le_lsum (f : β → ℤ) {l : List β} (h : ∀ a ∈ l, 0 ≤ f a) {a : β} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have h1 := lsum_nonneg f s fun b hb => h b (List.mem_append_left _ hb)
  have h2 := lsum_nonneg f t fun b hb =>
    h b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem length_le_lsum (f : β → ℤ) : ∀ l : List β, (∀ a ∈ l, 1 ≤ f a) →
    (l.length : ℤ) ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := length_le_lsum f l fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    omega

theorem twelve_length_le_lsum (f : β → ℤ) : ∀ l : List β, (∀ a ∈ l, 12 ≤ f a) →
    12 * (l.length : ℤ) ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := twelve_length_le_lsum f l fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    omega

theorem lsum_flatten (f : β → ℤ) : ∀ l : List (List β),
    (l.flatten.map f).sum = (l.map fun r => (r.map f).sum).sum
  | [] => by simp
  | r :: l => by
    rw [List.flatten_cons, List.map_append, List.sum_append, lsum_flatten f l, List.map_cons,
      List.sum_cons]

/-- The sums that occur in the count of the corners of one vertex. -/
theorem row_sums (n s e b g g' w : β → ℤ) : ∀ l : List β,
    (∀ y ∈ l, 2 * n y + s y + e y + 2 * b y ≤ w y ∧ s y + e y ≤ n y + b y ∧
      s y + g y = e y + g' y) →
    2 * (l.map n).sum + (l.map s).sum + (l.map e).sum + 2 * (l.map b).sum ≤ (l.map w).sum ∧
      (l.map s).sum + (l.map e).sum ≤ (l.map n).sum + (l.map b).sum ∧
      (l.map s).sum + (l.map g).sum = (l.map e).sum + (l.map g').sum
  | [], _ => by simp
  | y :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h y List.mem_cons_self
    obtain ⟨h4, h5, h6⟩ := row_sums n s e b g g' w l fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, by omega, by omega⟩

/-- The indicator function of a property. -/
theorem exists_indicator (P : β → Prop) :
    ∃ f : β → ℤ, (∀ y, P y → f y = 1) ∧ ∀ y, ¬ P y → f y = 0 := by
  classical
  exact ⟨fun y => if P y then 1 else 0, fun y h => ite_eq_left h, fun y h => ite_eq_right h⟩

theorem split_unique {b : β} : ∀ {l₁ l₂ m₁ m₂ : List β},
    l₁ ++ b :: l₂ = m₁ ++ b :: m₂ → b ∉ l₁ → b ∉ m₁ → l₁ = m₁ ∧ l₂ = m₂
  | [], _, [], _, h, _, _ => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, _ :: _, _, h, _, h2 => by
    have h3 := (List.cons.inj h).1
    rw [← h3] at h2
    exact absurd List.mem_cons_self h2
  | _ :: _, _, [], _, h, h1, _ => by
    have h3 := (List.cons.inj h).1
    rw [h3] at h1
    exact absurd List.mem_cons_self h1
  | _ :: _, _, _ :: _, _, h, h1, h2 => by
    have h3 := List.cons.inj h
    have h4 := split_unique h3.2 (fun e => h1 (List.mem_cons_of_mem _ e))
      fun e => h2 (List.mem_cons_of_mem _ e)
    exact ⟨by rw [h3.1, h4.1], h4.2⟩

theorem notMem_of_nodup_append_cons' {a : β} {l₁ l₂ : List β} (h : (l₁ ++ a :: l₂).Nodup) :
    a ∉ l₁ ∧ a ∉ l₂ := by
  have h1 := (List.nodup_cons.1 (List.nodup_middle.1 h)).1
  rw [List.mem_append, not_or] at h1
  exact h1

theorem exists_perm_pair {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l) (hab : b ≠ a) :
    ∃ t, l.Perm (a :: b :: t) := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem ha
  have h1 : b ∈ X ++ Y := by
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hab
      · exact List.mem_append_right _ h
  obtain ⟨X', Y', h2⟩ := List.append_of_mem h1
  refine ⟨X' ++ Y', List.perm_middle.trans ?_⟩
  rw [h2]
  exact List.perm_middle.cons a

end Sums

/-! ### More on runs -/

section Runs

variable {D : Type} {σ : Perm D}

/-- A property that `p` keeps holds on the whole cycle. -/
theorem of_sameCycle [Finite D] (p : Perm D) (P : D → Prop) (h : ∀ z, P z → P (p z)) {a b : D}
    (hab : p.SameCycle a b) (ha : P a) : P b := by
  have key : ∀ n : ℕ, P ((p ^ n) a) := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact h _ ih
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  rw [← hn]
  exact key n

theorem Cyc.exists_cons {r : List D} (h : Cyc σ r) {a : D} (ha : a ∈ r) :
    ∃ t, Cyc σ (a :: t) ∧ (a :: t).IsRotated r := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  exact ⟨v ++ u, h.rot, List.isRotated_append (l := a :: v) (l' := u)⟩

theorem Cyc.exists_concat {r : List D} (h : Cyc σ r) {a : D} (ha : a ∈ r) :
    ∃ l, Cyc σ (l ++ [a]) ∧ (l ++ [a]).IsRotated r := by
  obtain ⟨t, h1, h2⟩ := h.exists_cons ha
  exact ⟨t, Cyc.rot (u := [a]) h1, (List.isRotated_append (l := t) (l' := [a])).trans h2⟩

theorem run_map : ∀ (l : List D) (x y : D), Run σ x l y → x :: l.map σ = l ++ [y]
  | [], x, y, h => by
    have h1 : x = y := h
    subst h1
    rfl
  | a :: l, x, y, h => by
    obtain ⟨h1, h2⟩ := run_cons.1 h
    rw [List.map_cons, h1, List.cons_append, ← run_map l (σ x) y h2]

theorem Cyc.map_perm {r : List D} (h : Cyc σ r) : (r.map σ).Perm r := by
  rcases h with rfl | ⟨x, h⟩
  · exact List.Perm.refl _
  · have h1 := run_map r x x h
    have h2 : (x :: r.map σ).Perm (x :: r) := by
      rw [h1]
      exact List.perm_append_comm (l₁ := r) (l₂ := [x])
    exact (List.perm_cons x).1 h2

theorem Cyc.apply_ne {r : List D} (h : Cyc σ r) (hn : r.Nodup) (h2 : 2 ≤ r.length) {a : D}
    (ha : a ∈ r) : σ a ≠ a := by
  obtain ⟨t, h3, h4⟩ := h.exists_cons ha
  have h5 := h4.perm.length_eq
  have h6 := h4.nodup_iff.2 hn
  cases t with
  | nil =>
    rw [← h5] at h2
    exact absurd h2 (by simp)
  | cons b t =>
    obtain ⟨-, h7, -⟩ := h3.head
    rw [← h7]
    intro e
    exact (List.nodup_cons.1 h6).1 (by rw [e]; exact List.mem_cons_self)

/-- If neighbours are linked by `σ (α (σ a)) = α a`, their partners form a run in the other direction. -/
theorem run_back (α : Perm D) : ∀ (l : List D) (q s y : D), Run σ s (l ++ [q]) y →
    (∀ a ∈ l, σ (α (σ a)) = α a) →
    Run σ (α q) ((l ++ [q]).reverse.map α) (σ (α s))
  | [], q, s, y, h, _ => by
    rw [List.nil_append] at h
    have h1 : q = s := (run_cons.1 h).1
    rw [h1]
    exact ⟨rfl, rfl⟩
  | a :: l, q, s, y, h, hl => by
    rw [List.cons_append] at h
    obtain ⟨h1, h2⟩ := run_cons.1 h
    have h3 := run_back α l q (σ s) y h2 fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have h4 := hl a List.mem_cons_self
    rw [h1] at h4 ⊢
    rw [h4] at h3
    rw [List.cons_append, List.reverse_cons, List.map_append]
    exact (run_concat _ (α s) _ _).2 ⟨h3, rfl⟩

/-- A run that does not meet the end `z` of another run from the same point is its beginning. -/
theorem run_prefix : ∀ (P V : List D) (x y z : D), Run σ x P y → Run σ x V z → z ∉ P → P <+: V
  | [], V, _, _, _, _, _, _ => ⟨V, rfl⟩
  | _ :: _, [], x, _, z, h1, h2, h3 => by
    have h4 : x = z := h2
    rw [(run_cons.1 h1).1, h4] at h3
    exact absurd List.mem_cons_self h3
  | _ :: P, _ :: V, x, y, z, h1, h2, h3 => by
    obtain ⟨h4, h5⟩ := run_cons.1 h1
    obtain ⟨h6, h7⟩ := run_cons.1 h2
    obtain ⟨W, hW⟩ := run_prefix P V (σ x) y z h5 h7 fun h => h3 (List.mem_cons_of_mem _ h)
    exact ⟨W, by rw [List.cons_append, hW, h4, h6]⟩

/-- If a point that is not linked is always followed by one that is not linked, up to the last point `t`,
then the linked points form the beginning of the run. -/
theorem exists_linked (Lk : D → Prop) : ∀ (l : List D) (t x y : D), Run σ x (l ++ [t]) y →
    (∀ a ∈ l, ¬ Lk a → ¬ Lk (σ a)) → ¬ Lk t →
    ∃ L₁ q L₂, l ++ [t] = L₁ ++ q :: L₂ ∧ (∀ a ∈ L₁, Lk a) ∧ ∀ a ∈ q :: L₂, ¬ Lk a
  | [], t, _, _, _, _, ht => by
    refine ⟨[], t, [], rfl, fun _ h => absurd h List.not_mem_nil, fun a ha => ?_⟩
    rw [List.mem_singleton.1 ha]
    exact ht
  | a :: l, t, x, y, h, hl, ht => by
    rw [List.cons_append] at h
    obtain ⟨h1, h2⟩ := run_cons.1 h
    obtain ⟨L₁, q, L₂, h3, h4, h5⟩ := exists_linked Lk l t (σ x) y h2
      (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ht
    by_cases ha : Lk a
    · refine ⟨a :: L₁, q, L₂, by rw [List.cons_append, h3, List.cons_append], ?_, h5⟩
      intro b hb
      rcases List.mem_cons.1 hb with hb | hb
      · rw [hb]
        exact ha
      · exact h4 b hb
    · cases L₁ with
      | nil =>
        refine ⟨[], a, q :: L₂, by rw [List.cons_append, h3]; rfl, h4, ?_⟩
        intro b hb
        rcases List.mem_cons.1 hb with hb | hb
        · rw [hb]
          exact ha
        · exact h5 b hb
      | cons b L₁ =>
        exfalso
        rw [h3, List.cons_append] at h2
        have h6 : b = σ x := (run_cons.1 h2).1
        refine hl a List.mem_cons_self ha ?_
        rw [h1, ← h6]
        exact h4 b List.mem_cons_self

end Runs

/-! ### The sum over the faces -/

section Faces

variable {D : Type} [Fintype D]

/-- Think of `g` as the indicator function of a set of corners, and of `g'` as the same for the corner
before.  Then the conditions say that the sum of `wt` over a cycle of `ψ` of length `n` is at most
`6 (n - 2)`. -/
theorem face_sum (ψ : Perm D) (g g' wt : D → ℤ) (hg : ∀ y, 0 ≤ g y)
    (hg' : ∀ y, g' (ψ y) = g y)
    (h1 : ∀ y, ψ y = y → wt y ≤ -6)
    (h2 : ∀ y, ψ y ≠ y → ψ (ψ y) = y → wt y ≤ 0)
    (h3 : ∀ y, ψ (ψ y) ≠ y → wt y ≤ 6 - 6 * g y)
    (h4 : ∀ y, ψ (ψ y) ≠ y → g' y + g (ψ y) ≤ 1 → wt y ≤ 2 - 2 * g y + g' y + g (ψ y)) :
    ∑ y, wt y ≤ 6 * (Fintype.card D : ℤ) - 12 * (nc ψ : ℤ) := by
  classical
  letI : Fintype (Quotient (Perm.SameCycle.setoid ψ)) := Fintype.ofFinite _
  have key : ∀ q : Quotient (Perm.SameCycle.setoid ψ),
      ∑ y ∈ Finset.univ.filter (fun y => cyc ψ y = q), wt y ≤
        ∑ y ∈ Finset.univ.filter (fun y => cyc ψ y = q), (6 : ℤ) - 12 := by
    intro q
    obtain ⟨y₀, rfl⟩ : ∃ y, cyc ψ y = q := Quotient.exists_rep q
    obtain ⟨F, hF⟩ : ∃ F : Finset D, F = Finset.univ.filter fun y => cyc ψ y = cyc ψ y₀ :=
      ⟨_, rfl⟩
    rw [← hF]
    have hm : ∀ y, y ∈ F ↔ ψ.SameCycle y y₀ := fun y => by
      rw [hF, Finset.mem_filter, cyc_eq]
      exact and_iff_right (Finset.mem_univ _)
    have hψ : ∀ y, ψ y ∈ F ↔ y ∈ F := fun y => by
      rw [hm, hm, Perm.sameCycle_apply_left]
    have hy₀ : y₀ ∈ F := (hm y₀).2 (Perm.SameCycle.refl ψ y₀)
    have hclosed : ∀ P : D → Prop, (∀ z, P z → P (ψ z)) → ∀ y ∈ F, P y → ∀ z ∈ F, P z :=
      fun P hP y hy hy' z hz =>
        of_sameCycle ψ P hP (((hm y).1 hy).trans ((hm z).1 hz).symm) hy'
    by_cases hb : ∃ y ∈ F, ψ (ψ y) = y
    · obtain ⟨y, hy, hyy⟩ := hb
      by_cases hy1 : ψ y = y
      · have hF1 : F = {y} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hy, ?_⟩
          exact hclosed (fun z => z = y) (fun z hz => by rw [hz]; exact hy1) y hy rfl
        rw [hF1, Finset.sum_singleton, Finset.sum_singleton]
        have h5 := h1 y hy1
        omega
      · have hF1 : F = {y, ψ y} := by
          ext z
          rw [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact hclosed (fun z => z = y ∨ z = ψ y) (fun z hz => by
              rcases hz with hz | hz
              · exact Or.inr (by rw [hz])
              · exact Or.inl (by rw [hz]; exact hyy)) y hy (Or.inl rfl) z
          · rintro (hz | hz)
            · rw [hz]
              exact hy
            · rw [hz]
              exact (hψ y).2 hy
        rw [hF1, Finset.sum_pair (Ne.symm hy1), Finset.sum_pair (Ne.symm hy1)]
        have h5 := h2 y hy1 hyy
        have h6 := h2 (ψ y) (fun e => hy1 (ψ.injective e)) (by rw [hyy])
        omega
    · have hb' : ∀ y ∈ F, ψ (ψ y) ≠ y := fun y hy e => hb ⟨y, hy, e⟩
      have hc : (3 : ℤ) ≤ F.card := by
        have hsub : ({y₀, ψ y₀, ψ (ψ y₀)} : Finset D) ⊆ F := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]
            exact hy₀
          · rw [hz]
            exact (hψ _).2 hy₀
          · rw [hz]
            exact (hψ _).2 ((hψ _).2 hy₀)
        have hne := hb' y₀ hy₀
        have hne1 : y₀ ≠ ψ y₀ := fun e => hne (by rw [← e, ← e])
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_eq_three.2 ⟨y₀, ψ y₀, ψ (ψ y₀), hne1, hne.symm,
          fun e => hne1 (ψ.injective e), rfl⟩] at hcard
        exact_mod_cast hcard
      have hconst : ∀ k : ℤ, ∑ _y ∈ F, k = k * F.card := fun k => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      have hshift : ∑ y ∈ F, g (ψ y) = ∑ y ∈ F, g y :=
        Finset.sum_equiv ψ (fun y => (hψ y).symm) fun y _ => rfl
      have hshift' : ∑ y ∈ F, g y = ∑ y ∈ F, g' y :=
        Finset.sum_equiv ψ (fun y => (hψ y).symm) fun y _ => (hg' y).symm
      by_cases ho : 2 ≤ ∑ y ∈ F, g y
      · have h5 : ∑ y ∈ F, wt y ≤ ∑ y ∈ F, (6 - 6 * g y) :=
          Finset.sum_le_sum fun y hy => h3 y (hb' y hy)
        rw [Finset.sum_sub_distrib, hconst, ← Finset.mul_sum] at h5
        omega
      · have h5 : ∀ y ∈ F, wt y ≤ 2 - 2 * g y + g' y + g (ψ y) := by
          intro y hy
          refine h4 y (hb' y hy) ?_
          obtain ⟨x, rfl⟩ := ψ.surjective y
          rw [hg']
          have hx := (hψ x).1 hy
          have h6 : ∑ y ∈ ({x, ψ (ψ x)} : Finset D), g y ≤ ∑ y ∈ F, g y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hg y
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]
              exact hx
            · rw [hz]
              exact (hψ _).2 hy
          rw [Finset.sum_pair (hb' x hx).symm] at h6
          omega
        have h6 := Finset.sum_le_sum h5
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst,
          ← Finset.mul_sum, hshift, ← hshift'] at h6
        omega
  have e1 : ∑ q, ∑ y ∈ Finset.univ.filter (fun y => cyc ψ y = q), wt y = ∑ y, wt y :=
    Finset.sum_fiberwise _ _ _
  have e2 : ∑ q, ∑ y ∈ Finset.univ.filter (fun y => cyc ψ y = q), (6 : ℤ) = ∑ _y : D, (6 : ℤ) :=
    Finset.sum_fiberwise _ _ _
  have e3 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => key q
  rw [e1, Finset.sum_sub_distrib, e2] at e3
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e3
  rw [nc, Nat.card_eq_fintype_card]
  omega

end Faces

/-! ### Dipoles -/

section Dipoles

universe u

variable {A : Type u} {D : Type} [Fintype D] {lab : D → A × Bool} {σ α : Perm D}
  {vs : List (List D)}

theorem IsPic.permute (h : IsPic lab σ α vs) {vs' : List (List D)} (hp : vs'.Perm vs) :
    IsPic lab σ α vs' :=
  h.reshape hp.flatten fun r hr => h.cyc r (hp.mem_iff.1 hr)

theorem IsPic.rotate {u v : List D} {rest : List (List D)}
    (h : IsPic lab σ α ((u ++ v) :: rest)) : IsPic lab σ α ((v ++ u) :: rest) := by
  refine h.reshape ?_ ?_
  · simp only [List.flatten_cons]
    exact List.Perm.append_right _ List.perm_append_comm
  · intro r hr
    rcases List.mem_cons.1 hr with hr | hr
    · rw [hr]
      exact (h.cyc _ List.mem_cons_self).rot
    · exact h.cyc r (List.mem_cons_of_mem _ hr)

theorem bar_injective : Function.Injective (bar : A × Bool → A × Bool) := fun x _ h => by
  rw [← bar_bar x, h, bar_bar]

theorem invRev_eq (l : List (A × Bool)) : FreeGroup.invRev l = (l.map bar).reverse := rfl

theorem invRev_mid (X Y : List (A × Bool)) (x : A × Bool) :
    FreeGroup.invRev (X ++ x :: Y) = FreeGroup.invRev Y ++ bar x :: FreeGroup.invRev X := by
  simp only [invRev_eq, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.cons_append, List.nil_append]

theorem nodup_invRev {l : List (A × Bool)} (h : l.Nodup) : (FreeGroup.invRev l).Nodup := by
  rw [invRev_eq, List.nodup_reverse]
  exact h.map bar_injective

/-- Two vertices with inverse words that are joined by an edge can be removed. -/
theorem IsPic.dipole {O r r' : List D} {rest : List (List D)}
    (h : IsPic lab σ α (O :: r :: r' :: rest)) {a : D} (ha : a ∈ r) (hb : α a ∈ r')
    (hl : r'.map lab = FreeGroup.invRev (r.map lab)) (hn : (r.map lab).Nodup) :
    Fill (O.map lab :: rest.map (List.map lab)) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  obtain ⟨u', v', rfl⟩ := List.append_of_mem hb
  have h1 : IsPic lab σ α ((u ++ a :: v) :: (u' ++ α a :: v') :: O :: rest) :=
    h.permute (List.perm_middle (l₁ := [u ++ a :: v, u' ++ α a :: v']) (a := O) (l₂ := rest))
  have h2 : IsPic lab σ α ((u' ++ α a :: v') :: (a :: (v ++ u)) :: O :: rest) :=
    h1.rotate.permute (List.Perm.swap _ _ _)
  have h3 : IsPic lab σ α ((a :: (v ++ u)) :: (α a :: (v' ++ u')) :: O :: rest) :=
    h2.rotate.permute (List.Perm.swap _ _ _)
  obtain ⟨σ', α', h4⟩ := h3.contract rfl
  have h5 : Fill (((v ++ u) ++ (v' ++ u')).map lab :: O.map lab :: rest.map (List.map lab)) :=
    ⟨D, inferInstance, lab, σ', α', _, h4, rfl⟩
  have hN := nodup_invRev hn
  have hN' := hN
  rw [← hl, List.map_append, List.map_cons, h.lab_inv] at hN'
  rw [List.map_append, List.map_cons, invRev_mid] at hN
  rw [List.map_append, List.map_cons, List.map_append, List.map_cons, invRev_mid, h.lab_inv] at hl
  obtain ⟨h6, h7⟩ := split_unique hl (notMem_of_nodup_append_cons' hN').1
    (notMem_of_nodup_append_cons' hN).1
  refine (h5.congr (o' := []) ?_).of_nil_cons
  rw [List.map_append, List.map_append, List.map_append, h6, h7]
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.one_eq_mk]
  group

end Dipoles

end FreeActionsGeometricDimension.FixedPrice

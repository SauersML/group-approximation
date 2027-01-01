/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.GlueGroup

/-!
# The glued field is an interface

Gluing two interfaces at a straight stretch gives an interface: every plaquette is joined to the
plaquettes of the straight stretch inside its own side.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {a d e f : Cell 2 → Col} {σ τ : ℤ → ℤ} {b : Cell 2 → Col} {r N₀ : ℕ}
  {g : Cell 2 → ℤ}

/-- The plaquettes of `a` are joined by a common edge. -/
def PAdj (a : Cell 2 → Col) (p q : Plaq 2) : Prop := p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q

theorem isInterface_iff_padj : IsInterface a ↔
    ∀ p ∈ surface a, ∀ q ∈ surface a, Relation.ReflTransGen (PAdj a) p q := Iff.rfl

theorem PAdj.symm {p q : Plaq 2} (h : PAdj a p q) : PAdj a q p := by
  obtain ⟨m₁, m₂, adj⟩ := h
  refine ⟨m₂, m₁, ?_⟩
  rcases adj with ⟨x, i, z, u, v⟩ | ⟨x, i, j, z, ne, u, v⟩
  · exact Or.inl ⟨x, i, z, v, u⟩
  · exact Or.inr ⟨x, i, j, z, ne, v, u⟩

theorem padj_back {p q : Plaq 2} (h : Relation.ReflTransGen (PAdj a) p q) :
    Relation.ReflTransGen (PAdj a) q p := by
  induction h with
  | refl => exact .refl
  | tail _ l ih => exact .head l.symm ih

/-- The time of a plaquette. -/
def qtime (s : ℤ) (p : Plaq 2) : ℤ := ptime s p.under

theorem mem_surface_congr {p : Plaq 2} (h : ∀ x ∈ cellsOf p.under, a x = d x) :
    p ∈ surface a ↔ p ∈ surface d := by
  cases p with
  | hor x z =>
    have ex := h x (mem_singleton_self x)
    change a x (z - 1) ≠ a x z ↔ d x (z - 1) ≠ d x z
    rw [ex]
  | ver x i z =>
    have ex := h x (mem_insert_self _ _)
    have ey := h _ (mem_insert_of_mem (mem_singleton_self (x + dir i)))
    change a x z ≠ a (x + dir i) z ↔ d x z ≠ d (x + dir i) z
    rw [ex, ey]

/-- Adjacent plaquettes are close in time. -/
theorem qtime_close {p q : Plaq 2} (h : Adjacent p q) : qtime s q ≤ qtime s p + 3 := by
  have flat : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), ∀ y ∈ flatEdge x i z,
      tm s x - 1 ≤ qtime s y ∧ qtime s y ≤ tm s x + 1 := by
    intro x i z y hy
    unfold flatEdge at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    unfold qtime
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [Plaq.under, ptime_cell, ptime_zero, tm_add_dir_zero] <;> omega
    · rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [Plaq.under, ptime_cell, ptime_one, tm_add_dir_one] <;> omega
  have up : ∀ (x : Cell 2) (i k : Fin 2) (z : ℤ), i ≠ k → ∀ y ∈ uprightEdge x i k z,
      tm s x - 1 ≤ qtime s y ∧ qtime s y ≤ tm s x := by
    intro x i k z ne y hy
    unfold uprightEdge at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    unfold qtime
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by omega
    all_goals
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [Plaq.under, ptime_zero, ptime_one, tm_add_dir_zero, tm_add_dir_one] <;> omega
  rcases h with ⟨x, i, z, u, v⟩ | ⟨x, i, k, z, ne, u, v⟩
  · have := flat x i z p u
    have := flat x i z q v
    omega
  · have := up x i k z ne p u
    have := up x i k z ne q v
    omega

/-! ## The straight stretch -/

/-- The field is `0` or `1` high at the cells of the times `[j - 5, j + 5]`, and has no cells with
other columns there. -/
def Flat01 (s j : ℤ) (a : Cell 2 → Col) : Prop :=
  ∀ x, j - 5 ≤ tm s x → tm s x ≤ j + 5 → ∃ h : ℤ, (h = 0 ∨ h = 1) ∧ a x = flat h

theorem flat01_of_atTime
    (h : ∀ t, j - 5 ≤ t → t ≤ j + 5 → ∃ u, AtTime s a t u) : Flat01 s j a := by
  intro x h1 h2
  obtain ⟨u, hu⟩ := h _ h1 h2
  refine ⟨if u < sm x then 0 else 1, ?_, hu.2 x rfl⟩
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hor_mem {x : Cell 2} {h : ℤ} (e : a x = flat h) : Plaq.hor x h ∈ surface a := by
  change a x (h - 1) ≠ a x h
  rw [e]
  unfold flat
  rw [if_pos (by omega), if_neg (lt_irrefl _)]
  decide

theorem hor_eq {x : Cell 2} {h z : ℤ} (e : a x = flat h) (m : Plaq.hor x z ∈ surface a) :
    z = h := by
  have c : a x (z - 1) ≠ a x z := m
  rw [e] at c
  unfold flat at c
  by_contra ne
  refine c (if_congr ?_ rfl rfl)
  omega

/-- The horizontal plaquettes of two neighbouring cells with heights `0` or `1` are joined. -/
theorem hor_step {x : Cell 2} {i : Fin 2} {h h' : ℤ} (h01 : h = 0 ∨ h = 1) (h01' : h' = 0 ∨ h' = 1)
    (e : a x = flat h) (e' : a (x + dir i) = flat h') :
    Relation.ReflTransGen (PAdj a) (.hor x h) (.hor (x + dir i) h') := by
  have top := hor_mem e
  have top' := hor_mem e'
  have edge : ∀ (z : ℤ) (p q : Plaq 2), p ∈ surface a → q ∈ surface a → p ∈ flatEdge x i z →
      q ∈ flatEdge x i z → PAdj a p q := fun z p q hp hq u v ↦
    ⟨hp, hq, Or.inl ⟨x, i, z, u, v⟩⟩
  have m₁ : ∀ z : ℤ, Plaq.hor x z ∈ flatEdge x i z := fun _ ↦ Or.inl rfl
  have m₂ : ∀ z : ℤ, Plaq.hor (x + dir i) z ∈ flatEdge x i z := fun _ ↦ Or.inr (Or.inl rfl)
  have m₃ : ∀ z : ℤ, Plaq.ver x i (z - 1) ∈ flatEdge x i z :=
    fun _ ↦ Or.inr (Or.inr (Or.inl rfl))
  have m₄ : ∀ z : ℤ, Plaq.ver x i z ∈ flatEdge x i z := fun _ ↦ Or.inr (Or.inr (Or.inr rfl))
  have ver : ∀ z : ℤ, (z = 0 ∨ z = 1) → Plaq.ver x i 0 ∈ flatEdge x i z := by
    rintro z (rfl | rfl)
    · exact m₄ 0
    · exact m₃ 1
  by_cases c : h = h'
  · refine .single (edge h _ _ top top' (m₁ _) ?_)
    rw [c]
    exact m₂ _
  · have v : Plaq.ver x i 0 ∈ surface a := by
      change a x 0 ≠ a (x + dir i) 0
      rw [e, e']
      unfold flat
      rcases h01 with rfl | rfl <;> rcases h01' with rfl | rfl
      · exact absurd rfl c
      · rw [if_neg (lt_irrefl _), if_pos zero_lt_one]
        decide
      · rw [if_pos zero_lt_one, if_neg (lt_irrefl _)]
        decide
      · exact absurd rfl c
    exact (Relation.ReflTransGen.single (edge h _ _ top v (m₁ _) (ver h h01))).tail
      (edge h' _ _ v top' (ver h' h01') (m₂ _))

/-- The horizontal plaquettes over all cells of the straight stretch are joined. -/
theorem hor_joined (hf : Flat01 s j a) {x y : Cell 2} {h h' : ℤ}
    (hx : j - 5 ≤ tm s x ∧ tm s x ≤ j + 5) (hy : j - 5 ≤ tm s y ∧ tm s y ≤ j + 5)
    (m : Plaq.hor x h ∈ surface a) (m' : Plaq.hor y h' ∈ surface a) :
    Relation.ReflTransGen (PAdj a) (.hor x h) (.hor y h') := by
  -- `x₀` is a cell of the time `j` to which every cell of the stretch is joined
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Cell 2, x₀ = ![j + s, 0] := ⟨_, rfl⟩
  have key : ∀ (x : Cell 2) (h : ℤ), j - 5 ≤ tm s x → tm s x ≤ j + 5 →
      Plaq.hor x h ∈ surface a → ∀ h₀, Plaq.hor x₀ h₀ ∈ surface a →
        Relation.ReflTransGen (PAdj a) (.hor x₀ h₀) (.hor x h) := by
    intro x h h1 h2 m h₀ m₀
    obtain ⟨c, hc⟩ : ∃ c : ℤ → ℤ → Cell 2, ∀ t n, c t n = ![t + s + n, n] :=
      ⟨_, fun _ _ ↦ rfl⟩
    have tc : ∀ t n, tm s (c t n) = t := fun t n ↦ by
      rw [hc]
      simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have c0 : ∀ t n, c t n + dir 0 = c (t + 1) n := fun t n ↦ by
      rw [hc, hc, add_dir_zero]
      congr 1
      ring
    have c1 : ∀ t n, c (t + 1) n + dir 1 = c t (n + 1) := fun t n ↦ by
      rw [hc, hc, add_dir_one]
      congr 1
      ring
    -- the chosen height of a cell of the stretch
    have val : ∀ t n, j - 5 ≤ t → t ≤ j + 5 → ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ a (c t n) = flat k :=
      fun t n l u ↦ hf _ (by rw [tc]; exact l) (by rw [tc]; exact u)
    have R : ∀ t n t' n', j - 5 ≤ t → t ≤ j + 5 → j - 5 ≤ t' → t' ≤ j + 5 → Prop :=
      fun _ _ _ _ _ _ _ _ ↦ True
    -- joined cells
    obtain ⟨J, hJ⟩ : ∃ J : Cell 2 → Cell 2 → Prop, ∀ y z, J y z ↔ ∀ k k', a y = flat k →
        a z = flat k' → Relation.ReflTransGen (PAdj a) (.hor y k) (.hor z k') :=
      ⟨_, fun _ _ ↦ Iff.rfl⟩
    have trans : ∀ t n y z, j - 5 ≤ t → t ≤ j + 5 → J y (c t n) → J (c t n) z → J y z := by
      intro t n y z l u p q
      obtain ⟨k, -, ek⟩ := val t n l u
      rw [hJ] at p q ⊢
      exact fun k₁ k₂ e1 e2 ↦ (p k₁ k e1 ek).trans (q k k₂ ek e2)
    have sym : ∀ y z, J y z → J z y := by
      intro y z p
      rw [hJ] at p ⊢
      exact fun k k' e e' ↦ padj_back (p k' k e' e)
    have refl : ∀ t n, j - 5 ≤ t → t ≤ j + 5 → J (c t n) (c t n) := by
      intro t n l u
      rw [hJ]
      intro k k' e e'
      rw [facts.flat_inj (e.symm.trans e')]
    have step0 : ∀ t n, j - 5 ≤ t → t + 1 ≤ j + 5 → J (c t n) (c (t + 1) n) := by
      intro t n l u
      obtain ⟨k, k01, ek⟩ := val t n l (by omega)
      obtain ⟨k', k01', ek'⟩ := val (t + 1) n (by omega) u
      rw [hJ]
      intro m m' e e'
      rw [facts.flat_inj (e.symm.trans ek), facts.flat_inj (e'.symm.trans ek'), ← c0]
      exact hor_step k01 k01' ek (by rw [c0]; exact ek')
    have step1 : ∀ t n, j - 5 ≤ t → t + 1 ≤ j + 5 → J (c (t + 1) n) (c t (n + 1)) := by
      intro t n l u
      obtain ⟨k, k01, ek⟩ := val (t + 1) n (by omega) u
      obtain ⟨k', k01', ek'⟩ := val t (n + 1) l (by omega)
      rw [hJ]
      intro m m' e e'
      rw [facts.flat_inj (e.symm.trans ek), facts.flat_inj (e'.symm.trans ek'), ← c1]
      exact hor_step k01 k01' ek (by rw [c1]; exact ek')
    have along : ∀ t, j - 5 ≤ t → t + 1 ≤ j + 5 → ∀ n : ℤ, J (c t 0) (c t n) := by
      intro t l u
      have one : ∀ n : ℤ, J (c t n) (c t (n + 1)) := fun n ↦
        trans (t + 1) n _ _ (by omega) u (step0 t n l u) (step1 t n l u)
      intro n
      induction n using Int.induction_on with
      | zero => exact refl t 0 l (by omega)
      | succ n ih => exact trans t _ _ _ l (by omega) ih (one _)
      | pred n ih =>
        have back := sym _ _ (one (-(n : ℤ) - 1))
        rw [sub_add_cancel] at back
        exact trans t _ _ _ l (by omega) ih back
    have up : ∀ k : ℕ, (k : ℤ) ≤ 5 → J (c j 0) (c (j + k) 0) ∧ J (c j 0) (c (j - k) 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.cast_zero, add_zero, sub_zero]
        exact ⟨refl j 0 (by omega) (by omega), refl j 0 (by omega) (by omega)⟩
      | succ k ih =>
        intro hk
        push_cast at hk ⊢
        obtain ⟨p, q⟩ := ih (by omega)
        refine ⟨?_, ?_⟩
        · rw [← add_assoc]
          exact trans (j + k) 0 _ _ (by omega) (by omega) p
            (step0 (j + k) 0 (by omega) (by omega))
        · have st := sym _ _ (step0 (j - (k + 1)) 0 (by omega) (by omega))
          rw [show j - ((k : ℤ) + 1) + 1 = j - k by ring] at st
          exact trans (j - k) 0 _ _ (by omega) (by omega) q st
    have time : ∀ t n, j - 5 ≤ t → t ≤ j + 5 → J (c j 0) (c t n) := by
      intro t n l u
      have base : J (c j 0) (c t 0) := by
        have := up (t - j).natAbs (by omega)
        rcases le_total j t with c' | c'
        · rw [show j + ((t - j).natAbs : ℤ) = t by omega] at this
          exact this.1
        · rw [show j - ((t - j).natAbs : ℤ) = t by omega] at this
          exact this.2
      by_cases top : t + 1 ≤ j + 5
      · exact trans t 0 _ _ l u base (along t l top n)
      · -- the last time: go through the one before
        have et : t = (t - 1) + 1 := by ring
        have l' : j - 5 ≤ t - 1 := by omega
        have u' : t - 1 + 1 ≤ j + 5 := by omega
        have q1 : J (c (t - 1) n) (c t n) := by
          have := step0 (t - 1) n l' u'
          rwa [← et] at this
        have q0 : J (c t 0) (c (t - 1) 0) := by
          have := sym _ _ (step0 (t - 1) 0 l' u')
          rwa [← et] at this
        exact trans (t - 1) n _ _ l' (by omega)
          (trans (t - 1) 0 _ _ l' (by omega)
            (trans t 0 _ _ l u base q0) (along (t - 1) l' u' n)) q1
    have e0 : x₀ = c j 0 := by
      rw [hx₀, hc, add_zero]
    have ex : x = c (tm s x) (x 1) := by
      rw [hc]
      conv_lhs => rw [cell_eta x]
      unfold tm
      congr 1
      ring
    have fin := time (tm s x) (x 1) h1 h2
    rw [← ex, ← e0, hJ] at fin
    have tx₀ : tm s x₀ = j := by rw [e0, tc]
    obtain ⟨k, -, ek⟩ := hf x₀ (by omega) (by omega)
    obtain ⟨k', -, ek'⟩ := hf x h1 h2
    rw [hor_eq ek m₀, hor_eq ek' m]
    exact fin k k' ek ek'
  have t₀ : tm s x₀ = j := by
    rw [hx₀]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨k, -, ek⟩ := hf x₀ (by omega) (by omega)
  have m₀ := hor_mem ek
  exact (padj_back (key x h hx.1 hx.2 m k m₀)).trans (key y h' hy.1 hy.2 m' k m₀)

/-- Every plaquette of the times `[j - 4, j + 4]` is joined to a horizontal one of the stretch. -/
theorem joined_hor (hf : Flat01 s j a) {p : Plaq 2} (hp : p ∈ surface a)
    (l : j - 4 ≤ qtime s p) (u : qtime s p ≤ j + 4) :
    ∃ x h, (j - 5 ≤ tm s x ∧ tm s x ≤ j + 5) ∧ Plaq.hor x h ∈ surface a ∧
      Relation.ReflTransGen (PAdj a) p (.hor x h) := by
  cases p with
  | hor x z =>
    have e : qtime s (.hor x z) = tm s x := rfl
    exact ⟨x, z, by omega, hp, .refl⟩
  | ver x i z =>
    have e : qtime s (.ver x i z) = ptime s (.face x i) := rfl
    have tx : j - 5 ≤ tm s x ∧ tm s x ≤ j + 5 := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [ptime_zero] at e
        omega
      · rw [ptime_one] at e
        omega
    have ty : j - 5 ≤ tm s (x + dir i) ∧ tm s (x + dir i) ≤ j + 5 := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [ptime_zero] at e
        rw [tm_add_dir_zero]
        omega
      · rw [ptime_one] at e
        rw [tm_add_dir_one]
        omega
    obtain ⟨k, k01, ek⟩ := hf x (by omega) (by omega)
    obtain ⟨k', k01', ek'⟩ := hf _ ty.1 ty.2
    have c : a x z ≠ a (x + dir i) z := hp
    have z0 : z = 0 := by
      rw [ek, ek'] at c
      unfold flat at c
      by_contra ne
      refine c (if_congr ?_ rfl rfl)
      omega
    have m := hor_mem ek
    refine ⟨x, k, by omega, m, .single ⟨hp, m, Or.inl ⟨x, i, k, ?_, Or.inl rfl⟩⟩⟩
    subst z0
    rcases k01 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- **Gluing two interfaces at a straight stretch gives an interface.** -/
theorem isInterface_glue_flat (hf : Flat01 s j f) (hd : IsInterface d) (he : IsInterface e)
    (hfd : ∀ x, tm s x ≤ j → f x = d x) (hfe : ∀ x, j ≤ tm s x → f x = e x) :
    IsInterface f := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Cell 2, x₀ = ![j + s, 0] := ⟨_, rfl⟩
  have t₀ : tm s x₀ = j := by
    rw [hx₀]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨k, -, ek⟩ := hf x₀ (by omega) (by omega)
  have m₀ := hor_mem ek
  -- every plaquette of `f` is joined to the one over `x₀`
  have near : ∀ p ∈ surface f, j - 4 ≤ qtime s p → qtime s p ≤ j + 4 →
      Relation.ReflTransGen (PAdj f) p (.hor x₀ k) := by
    intro p hp l u
    obtain ⟨x, h, tx, m, path⟩ := joined_hor hf hp l u
    exact path.trans (hor_joined hf tx (by omega) m m₀)
  -- a plaquette on one side is joined, on that side, to the stretch
  have side : ∀ (d : Cell 2 → Col), IsInterface d → ∀ (good : ℤ → Prop),
      (∀ p : Plaq 2, good (qtime s p) → ∀ x ∈ cellsOf p.under, f x = d x) →
      (∀ p q : Plaq 2, Adjacent p q → good (qtime s p) →
        ¬(j - 4 ≤ qtime s p ∧ qtime s p ≤ j + 4) → good (qtime s q)) →
      Plaq.hor x₀ k ∈ surface d → ∀ p ∈ surface f, good (qtime s p) →
        Relation.ReflTransGen (PAdj f) p (.hor x₀ k) := by
    intro d hd good agree next q₀d p hp gp
    have pd : p ∈ surface d := (mem_surface_congr (agree p gp)).1 hp
    have path := hd p pd _ q₀d
    change Relation.ReflTransGen (PAdj d) p (.hor x₀ k) at path
    revert gp hp pd
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ _ ↦ .refl
    | @head p q l _ ih =>
      intro hp pd gp
      by_cases c : j - 4 ≤ qtime s p ∧ qtime s p ≤ j + 4
      · exact near p hp c.1 c.2
      have gq := next p q l.2.2 gp c
      have qf : q ∈ surface f := (mem_surface_congr (agree q gq)).2 l.2.1
      exact .head ⟨hp, qf, l.2.2⟩ (ih qf l.2.1 gq)
  have q₀ : ∀ c : Cell 2 → Col, f x₀ = c x₀ → Plaq.hor x₀ k ∈ surface c := by
    intro c ec
    refine (mem_surface_congr (a := f) fun x hx ↦ ?_).1 m₀
    rw [mem_singleton.1 hx]
    exact ec
  have all : ∀ p ∈ surface f, Relation.ReflTransGen (PAdj f) p (.hor x₀ k) := by
    intro p hp
    by_cases c : j - 4 ≤ qtime s p ∧ qtime s p ≤ j + 4
    · exact near p hp c.1 c.2
    rcases lt_or_ge (qtime s p) j with lt | ge
    · refine side d hd (fun t ↦ t ≤ j - 1) (fun q hq x hx ↦ hfd x ?_) (fun p q adj gp c ↦ ?_)
        (q₀ d (hfd x₀ (by omega))) p hp (by omega)
      · have := tm_cellsOf (s := s) hx
        unfold qtime at hq
        omega
      · have := qtime_close (s := s) adj
        omega
    · refine side e he (fun t ↦ j ≤ t) (fun q hq x hx ↦ hfe x ?_) (fun p q adj gp c ↦ ?_)
        (q₀ e (hfe x₀ (by omega))) p hp (by omega)
      · have := tm_cellsOf (s := s) hx
        unfold qtime at hq
        omega
      · have := qtime_close (s := s) (p := q) (q := p) (by
          rcases adj with ⟨x, i, z, u, v⟩ | ⟨x, i, n, z, ne, u, v⟩
          · exact Or.inl ⟨x, i, z, v, u⟩
          · exact Or.inr ⟨x, i, n, z, ne, v, u⟩)
        omega
  exact fun p hp q hq ↦ (all p hp).trans (padj_back (all q hq))

namespace Joint

variable (h : Joint g r N₀ s j σ τ a b)
include h

/-- Near the junction a field is its base. -/
theorem rest_left_self {x : Cell 2} (l : j - r + 1 ≤ tm s x) (u : tm s x ≤ j + r - 1) :
    rest a x = a x := by
  change a x - ∑ w ∈ finWalls a, part w a x = a x
  have split : ∑ w ∈ finWalls a, part w a x =
      ∑ w ∈ lwalls s j a, part w a x + ∑ w ∈ rwalls s j a, part w a x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [split, sum_eq_zero fun w hw ↦ (h.left_data hw).2.2 x l, zero_add, sum_eq_zero, sub_zero]
  intro w hw
  obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_left h.left h.clear_left hw
  exact part_zero_right h.config_left w1 fin side u

theorem rest_right_self {x : Cell 2} (l : j - r + 1 ≤ tm s x) (u : tm s x ≤ j + r - 1) :
    rest b x = b x := by
  change b x - ∑ w ∈ finWalls b, part w b x = b x
  have split : ∑ w ∈ finWalls b, part w b x =
      ∑ w ∈ lwalls s j b, part w b x + ∑ w ∈ rwalls s j b, part w b x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [split, sum_eq_zero fun w hw ↦ (h.right_data hw).2.2 x u, add_zero, sum_eq_zero, sub_zero]
  intro w hw
  obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_right h.right h.clear_right hw
  exact part_zero_left h.config_right w1 fin side l

/-- **The glued field of two interfaces is an interface.** -/
theorem isInterface (ia : IsInterface a) (ib : IsInterface b) : IsInterface (glue s j a b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  have iff : ∀ c : Cell 2 → Col, IsConfig g c →
      (IsInterface c ↔ IsInterface (rest c) ∧ ∀ w ∈ family c, IsInterface w) :=
    fun c hc ↦ isInterface_iff le_rfl P hc (h.tame c hc)
  have ra := (iff a h.config_left).1 ia
  have rb := (iff b h.config_right).1 ib
  refine (iff _ h.config).2 ⟨?_, fun w hw ↦ ?_⟩
  swap
  · rw [h.family_glue, mem_union, mem_image, mem_image] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ra.2 _ (mem_image_of_mem _ (mem_filter.1 hv).1)
    · exact rb.2 _ (mem_image_of_mem _ (mem_filter.1 hv).1)
  -- the base on each side of the junction
  have left : ∀ x, tm s x ≤ j → rest (glue s j a b) x = rest a x := by
    intro x hx
    rcases lt_or_eq_of_le hx with c | c
    · exact h.rest_lt c
    · rw [h.rest_ge c.ge, h.rest_left_self (by omega) (by omega),
        h.rest_right_self (by omega) (by omega)]
      exact (h.agree x c).symm
  have right : ∀ x, j ≤ tm s x → rest (glue s j a b) x = rest b x := fun x hx ↦ h.rest_ge hx
  have straight : Flat01 s j (rest (glue s j a b)) := by
    intro x h1 h2
    have val : ∀ (c : Cell 2 → Col) (σ : ℤ → ℤ), NearPath s σ c → Clear r N₀ s c ∅ j →
        ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ c x = flat k := by
      intro c σ hn cl
      have z : texc s c (tm s x) = 0 := cl.straight _ (by omega) (by omega)
      obtain ⟨u, v, -, hu, -⟩ := straight_of_texc hn z
      refine ⟨if u < sm x then 0 else 1, ?_, hu.2 x rfl⟩
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases lt_or_ge (tm s x) j with c | c
    · rw [h.rest_lt c, h.rest_left_self (by omega) (by omega)]
      exact val a σ h.left h.clear_left
    · rw [h.rest_ge c, h.rest_right_self (by omega) (by omega)]
      exact val b τ h.right h.clear_right
  exact isInterface_glue_flat straight ra.1 rb.1 left right

end Joint

end ColdIsing.Stepped

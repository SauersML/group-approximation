/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Split

/-!
# Steiner's Theorem 5.7: an arrow of `νK` can be built from the atoms in one way only

Let `C` be an infinity-category with an arrow `g b` for every basis element `b`, and `θ` a functor
from `C` to `νK` that takes `g b` to the atom of `b`. Then every arrow of `νK` is `θ x` for exactly
one arrow `x` that is built from the `g b` by composing (`Cover.lifts`).

This is R. Steiner, *Omega-categories and chain complexes*, arXiv:math/0403237, Theorem 5.7, for
finite, unital, strongly loop-free bases. The induction is his, on the decomposition index and then
on the number of atoms, but all decompositions here have two factors: instead of permuting a list of
atoms, one atom that comes first in the order is brought to the front (`Cover.pull`). `Cover.swap`
is his Lemma 5.10.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace DirCx

variable {K : DirCx}

theorem Few.mono {s : ℕ} {m m' : K.B → ℕ} (h : Few s m) (hle : ∀ b, m' b ≤ m b) : Few s m' := by
  have h1 : m = m' + fun b => m b - m' b := by
    funext b
    have := hle b
    simp only [Pi.add_apply]
    omega
  rw [h1] at h
  exact h.left

theorem exists_min (r : K.B → ℕ) {m : K.B → ℕ} (h : m ≠ 0) :
    ∃ a, m a ≠ 0 ∧ ∀ b, m b ≠ 0 → r a ≤ r b := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun b => m b ≠ 0) r
    ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩⟩
  exact ⟨a, (Finset.mem_filter.1 ha).2,
    fun b hb => hmin b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)⟩

theorem eq_of_single_ne_zero {a b : K.B} (h : (Pi.single b 1 : K.B → ℕ) a ≠ 0) : a = b := by
  by_contra hne
  exact h (Pi.single_eq_of_ne hne 1)

/-- An infinity-category over `νK`, with a chosen arrow over every atom. -/
structure Cover {X : Type u} (hK : K.Good) (C : InfCat X) (g : K.B → X) (θ : X → K.Cell) :
    Prop where
  src : ∀ n x, θ (C.src n x) = (θ x).cut false n
  tgt : ∀ n x, θ (C.tgt n x) = (θ x).cut true n
  comp : ∀ {n x y z}, C.Is n x y z → ∃ h, (θ x).comp n (θ y) h = θ z
  gen : ∀ b, θ (g b) = atom hK b
  gen_src : ∀ n x, C.Gen g x → C.Gen g (C.src n x)
  gen_tgt : ∀ n x, C.Gen g x → C.Gen g (C.tgt n x)
  ident : ∀ n x, C.Gen g x → (∀ e a, n < K.dim a → (θ x).x e a = 0) →
    C.src n x = x ∧ C.tgt n x = x

/-- `c` comes from exactly one arrow that is built from the `g b`. -/
def Lifts {X : Type u} (C : InfCat X) (g : K.B → X) (θ : X → K.Cell) (c : K.Cell) : Prop :=
  ∃! x, C.Gen g x ∧ θ x = c

/-- The induction hypothesis: fewer than `k` atoms above dimension `s`. -/
def LiftsBelow {X : Type u} (C : InfCat X) (g : K.B → X) (θ : X → K.Cell) (s k : ℕ) : Prop :=
  ∀ c m, Above (s + 1) c m → Few (s + 1) m → ∑ b, m b < k → Lifts C g θ c

namespace Cover

variable {X : Type u} {hK : K.Good} {C : InfCat X} {g : K.B → X} {θ : X → K.Cell}

theorem above_comp (hC : Cover hK C g θ) {s k : ℕ} {x y z : X} {m m' : K.B → ℕ}
    (h : C.Is k x y z) (hk : k < s) (hx : Above s (θ x) m) (hy : Above s (θ y) m') :
    Above s (θ z) (m + m') := by
  obtain ⟨hc, ec⟩ := hC.comp h
  rw [← ec]
  exact hx.comp hy hk hc

theorem above_src (hC : Cover hK C g θ) {s k : ℕ} (x : X) (hk : k < s) :
    Above s (θ (C.src k x)) 0 := by
  rw [hC.src]
  exact above_cut false (θ x) hk

theorem above_tgt (hC : Cover hK C g θ) {s k : ℕ} (x : X) (hk : k < s) :
    Above s (θ (C.tgt k x)) 0 := by
  rw [hC.tgt]
  exact above_cut true (θ x) hk

/-- Nothing above dimension `s`: composing in dimension `s` changes nothing. -/
theorem is_self (hC : Cover hK C g θ) {s : ℕ} {x : X} (hx : C.Gen g x)
    (h : Above (s + 1) (θ x) 0) : C.Is s x x x :=
  InfCat.is_left (hC.ident s x hx fun e _ ha => h.eq_zero e ha).1

/-- An atom has one lift only. -/
theorem atom_lift (hC : Cover hK C g θ) {x : X} (hx : C.Gen g x) :
    ∀ b, θ x = atom hK b → x = g b := by
  induction hx with
  | gen b' =>
    intro b hb
    rw [hC.gen b'] at hb
    rw [atom_injective hK hb]
  | @comp j y z x h hy hz ihy ihz =>
    intro b hb
    obtain ⟨hc, ec⟩ := hC.comp h
    have h1 : ∀ e c, j < K.dim c → (θ y).x e c + (θ z).x e c = K.atomX b e c := by
      intro e c hd
      rw [← Cell.comp_gt hc e hd, ec, hb]
      rfl
    rcases atom_split h1 with h2 | h2
    · have h3 : C.Is j y z z := InfCat.is_left (h.glue.symm.trans (hC.ident j y hy h2).2)
      have h4 := h.unique h3
      rw [h4]
      exact ihz b (by rw [← h4, hb])
    · have h3 : C.Is j y z y := InfCat.is_right (h.glue.trans (hC.ident j z hz h2).1)
      have h4 := h.unique h3
      rw [h4]
      exact ihy b (by rw [← h4, hb])

/-- Two lifts whose images can be composed can be composed. -/
theorem join (hC : Cover hK C g θ) {n : ℕ} {x₁ x₂ : X} {c₁ c₂ c : K.Cell} {h}
    (e : Cell.comp n c₁ c₂ h = c) (hl : Lifts C g θ (c₁.cut true n)) (h₁ : C.Gen g x₁)
    (h₂ : C.Gen g x₂) (e₁ : θ x₁ = c₁) (e₂ : θ x₂ = c₂) :
    ∃ x, C.Is n x₁ x₂ x ∧ C.Gen g x ∧ θ x = c := by
  have hg : C.tgt n x₁ = C.src n x₂ := by
    refine hl.unique ⟨hC.gen_tgt n x₁ h₁, ?_⟩ ⟨hC.gen_src n x₂ h₂, ?_⟩
    · rw [hC.tgt, e₁]
    · rw [hC.src, e₂, h]
  obtain ⟨x, hx⟩ := InfCat.exists_is hg
  refine ⟨x, hx, .comp hx h₁ h₂, ?_⟩
  obtain ⟨hc, ec⟩ := hC.comp hx
  subst e₁ e₂
  exact ec.symm.trans e

/-- An arrow that comes later in the order gives nothing to one that comes earlier. -/
theorem no_flow {r : K.B → ℕ} (hr : K.IsOrder r) {s : ℕ} {m₁ m₂ : K.B → ℕ}
    (h₁ : ∀ b, m₁ b ≠ 0 → s + 1 ≤ K.dim b) (h₂ : ∀ b, m₂ b ≠ 0 → s + 1 ≤ K.dim b)
    (ho : ∀ a b, m₁ a ≠ 0 → m₂ b ≠ 0 → r a ≤ r b) (a b c : K.B) (ha : m₁ a ≠ 0) (hb : m₂ b ≠ 0)
    (hc : K.dim c = s) : K.atomX b true c = 0 ∨ K.atomX a false c = 0 := by
  by_contra hcon
  obtain ⟨h3, h4⟩ := not_or.1 hcon
  have := h₁ a ha
  have := h₂ b hb
  have h5 := atomX_true_lt hr (by omega) h3
  have h6 := atomX_false_lt hr (by omega) h4
  have := ho a b ha hb
  omega

/-- A cut along the order can be lifted. -/
theorem exists_lift_cut (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) {s k : ℕ}
    (ih : LiftsBelow C g θ s k) {c : K.Cell} {m₁ m₂ : K.B → ℕ} (hA : Above (s + 1) c (m₁ + m₂))
    (hf : Few (s + 1) (m₁ + m₂)) (hk₁ : ∑ b, m₁ b < k) (hk₂ : ∑ b, m₂ b < k)
    (ho : ∀ a b, m₁ a ≠ 0 → m₂ b ≠ 0 → r a ≤ r b) :
    ∃ x₁ x₂ x, C.Gen g x₁ ∧ C.Gen g x₂ ∧ C.Gen g x ∧ C.Is s x₁ x₂ x ∧ θ x = c ∧
      Above (s + 1) (θ x₁) m₁ ∧ Above (s + 1) (θ x₂) m₂ := by
  have hd₁ : ∀ b, m₁ b ≠ 0 → s + 1 ≤ K.dim b := fun b hb => hA.dim_le b fun h0 => hb (by
    rw [Pi.add_apply] at h0
    omega)
  have hd₂ : ∀ b, m₂ b ≠ 0 → s + 1 ≤ K.dim b := fun b hb => hA.dim_le b fun h0 => hb (by
    rw [Pi.add_apply] at h0
    omega)
  obtain ⟨c₁, c₂, h, e, h₁, h₂⟩ := exists_cut hK hA (no_flow hr hd₁ hd₂ ho)
  obtain ⟨x₁, ⟨g₁, e₁⟩, -⟩ := ih c₁ m₁ h₁ hf.left hk₁
  obtain ⟨x₂, ⟨g₂, e₂⟩, -⟩ := ih c₂ m₂ h₂ hf.right hk₂
  have hl : Lifts C g θ (c₁.cut true s) :=
    ih _ 0 (above_cut true c₁ (Nat.lt_succ_self s)) (few_zero _) (by
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      omega)
  obtain ⟨x, hx, gx, ex⟩ := hC.join e hl g₁ g₂ e₁ e₂
  exact ⟨x₁, x₂, x, g₁, g₂, gx, hx, ex, e₁.symm ▸ h₁, e₂.symm ▸ h₂⟩

/-- The same for a given lift with fewer than `k` atoms. -/
theorem lift_cut (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) {s k : ℕ}
    (ih : LiftsBelow C g θ s k) {x : X} {m₁ m₂ : K.B → ℕ} (hx : C.Gen g x)
    (hA : Above (s + 1) (θ x) (m₁ + m₂)) (hf : Few (s + 1) (m₁ + m₂))
    (hk : ∑ b, (m₁ + m₂) b < k) (ho : ∀ a b, m₁ a ≠ 0 → m₂ b ≠ 0 → r a ≤ r b) :
    ∃ x₁ x₂, C.Gen g x₁ ∧ C.Gen g x₂ ∧ C.Is s x₁ x₂ x ∧
      Above (s + 1) (θ x₁) m₁ ∧ Above (s + 1) (θ x₂) m₂ := by
  have hk' := hk
  rw [size_add] at hk'
  obtain ⟨x₁, x₂, x', g₁, g₂, g', h, e, h₁, h₂⟩ :=
    hC.exists_lift_cut hr ih hA hf (by omega) (by omega) ho
  have hxx : x' = x := (ih _ _ hA hf hk).unique ⟨g', e⟩ ⟨hx, rfl⟩
  exact ⟨x₁, x₂, g₁, g₂, hxx ▸ h, h₁, h₂⟩

/-- **Steiner's Lemma 5.10**: two neighbouring atoms in the wrong order change places. -/
theorem swap (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) {s k : ℕ} (hk : 2 ≤ k)
    (ih : LiftsBelow C g θ s k) {x y z : X} {a b : K.B} (hy : C.Gen g y) (hz : C.Gen g z)
    (h : C.Is s y z x) (ay : Above (s + 1) (θ y) (Pi.single a 1))
    (az : Above (s + 1) (θ z) (Pi.single b 1)) (hab : r b ≤ r a) :
    ∃ z' y', C.Gen g z' ∧ C.Gen g y' ∧ C.Is s z' y' x ∧
      Above (s + 1) (θ z') (Pi.single b 1) ∧ Above (s + 1) (θ y') (Pi.single a 1) := by
  obtain ⟨hc, ec⟩ := hC.comp h
  have ha : (Pi.single a 1 : K.B → ℕ) a ≠ 0 := by
    rw [Pi.single_eq_same]
    exact one_ne_zero
  have hb : (Pi.single b 1 : K.B → ℕ) b ≠ 0 := by
    rw [Pi.single_eq_same]
    exact one_ne_zero
  obtain ⟨w, hw, hA⟩ := above_swap (h := hc) ay az fun c hd =>
    no_flow hr az.dim_le ay.dim_le (fun i j hi hj => by
      rw [eq_of_single_ne_zero hi, eq_of_single_ne_zero hj]
      exact hab) b a c hb ha hd
  rw [ec] at hA
  cases s with
  | zero =>
    exfalso
    have h1 := (θ x).aug true
    rw [Finset.sum_congr rfl fun c _ => hA.eq true c (Nat.zero_le _), comb_aug hK, size_add,
      size_add, size_single, size_single] at h1
    omega
  | succ n =>
    -- the atoms of dimension `n + 1` go to the side where the order wants them
    let w₁ : K.B → ℕ := fun c => if r c ≤ r b then w c else 0
    let w₂ : K.B → ℕ := fun c => if r c ≤ r b then 0 else w c
    have hw₁ : ∀ c, w₁ c ≠ 0 → w c ≠ 0 ∧ r c ≤ r b := by
      intro c h0
      by_cases hrc : r c ≤ r b
      · exact ⟨fun h1 => h0 ((ite_eq_left hrc).trans h1), hrc⟩
      · exact absurd (ite_eq_right hrc) h0
    have hw₂ : ∀ c, w₂ c ≠ 0 → w c ≠ 0 ∧ r b < r c := by
      intro c h0
      by_cases hrc : r c ≤ r b
      · exact absurd (ite_eq_left hrc) h0
      · exact ⟨fun h1 => h0 ((ite_eq_right hrc).trans h1), not_le.1 hrc⟩
    have hsum : (Pi.single b 1 + (Pi.single a 1 + w) : K.B → ℕ) =
        (Pi.single b 1 + w₁) + (Pi.single a 1 + w₂) := by
      funext c
      have h1 : w c = w₁ c + w₂ c := by
        change w c = (if r c ≤ r b then w c else 0) + (if r c ≤ r b then 0 else w c)
        split_ifs <;> simp
      simp only [Pi.add_apply]
      omega
    rw [hsum] at hA
    have hd : ∀ c, (Pi.single b 1 + w₁ : K.B → ℕ) c + (Pi.single a 1 + w₂ : K.B → ℕ) c ≠ 0 →
        n + 1 ≤ K.dim c := hA.dim_le
    have hd₁ : ∀ c, (Pi.single b 1 + w₁ : K.B → ℕ) c ≠ 0 → n + 1 ≤ K.dim c :=
      fun c h0 => hd c fun h1 => h0 (Nat.eq_zero_of_add_eq_zero_right h1)
    have hd₂ : ∀ c, (Pi.single a 1 + w₂ : K.B → ℕ) c ≠ 0 → n + 1 ≤ K.dim c :=
      fun c h0 => hd c fun h1 => h0 (Nat.eq_zero_of_add_eq_zero_left h1)
    have ho : ∀ i j, (Pi.single b 1 + w₁ : K.B → ℕ) i ≠ 0 →
        (Pi.single a 1 + w₂ : K.B → ℕ) j ≠ 0 → r i ≤ r j := by
      intro i j hi hj
      have h1 : r i ≤ r b := by
        by_cases h0 : w₁ i = 0
        · rw [Pi.add_apply, h0, add_zero] at hi
          rw [eq_of_single_ne_zero hi]
        · exact (hw₁ i h0).2
      have h2 : r b ≤ r j := by
        by_cases h0 : w₂ j = 0
        · rw [Pi.add_apply, h0, add_zero] at hj
          rw [eq_of_single_ne_zero hj]
          exact hab
        · exact (hw₂ j h0).2.le
      exact h1.trans h2
    obtain ⟨c₁, c₂, h₁₂, e₁₂, A₁, A₂⟩ := exists_cut hK hA (no_flow hr hd₁ hd₂ ho)
    have B₁ : Above (n + 1 + 1) c₁ (Pi.single b 1) :=
      A₁.mono (Nat.le_succ _) az.dim_le fun c h0 => by
        rw [hw c (hw₁ c h0).1]
        exact Nat.lt_succ_self _
    have B₂ : Above (n + 1 + 1) c₂ (Pi.single a 1) :=
      A₂.mono (Nat.le_succ _) ay.dim_le fun c h0 => by
        rw [hw c (hw₂ c h0).1]
        exact Nat.lt_succ_self _
    have one : ∀ (c : K.Cell) (i : K.B), Above (n + 1 + 1) c (Pi.single i 1) → Lifts C g θ c :=
      fun c i hi => ih c _ hi (few_single _ i) (by
        rw [size_single]
        omega)
    obtain ⟨v₁, ⟨g₁, e₁⟩, -⟩ := one c₁ b B₁
    obtain ⟨v₂, ⟨g₂, e₂⟩, -⟩ := one c₂ a B₂
    have hl : Lifts C g θ (c₁.cut true n) :=
      ih _ 0 (above_cut true c₁ (by omega)) (few_zero _) (by
        simp only [Pi.zero_apply, Finset.sum_const_zero]
        omega)
    obtain ⟨t, ht, gt, et⟩ := hC.join e₁₂ hl g₁ g₂ e₁ e₂
    rw [← e₁] at B₁
    rw [← e₂] at B₂
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hn' : n < n + 1 + 1 := by omega
    -- the old order of the two factors: it is the given composite
    obtain ⟨p, q, hp, hq, hpq⟩ := ht.first_right hn
    have gp : C.Gen g p := .comp hp (hC.gen_src _ _ g₁) g₂
    have gq : C.Gen g q := .comp hq g₁ (hC.gen_tgt _ _ g₂)
    have Ap := hC.above_comp hp hn' (hC.above_src v₁ (Nat.lt_succ_self _)) B₂
    have Aq := hC.above_comp hq hn' B₁ (hC.above_tgt v₂ (Nat.lt_succ_self _))
    rw [zero_add] at Ap
    rw [add_zero] at Aq
    obtain ⟨hc', ec'⟩ := hC.comp hpq
    obtain ⟨epy, eqz⟩ := comp_unique (ec'.trans et) ec
      (fun e c hd => by rw [Ap.eq e c hd, ay.eq e c hd])
      (fun e c hd => by rw [Aq.eq e c hd, az.eq e c hd])
    have hpy : p = y := (one _ a ay).unique ⟨gp, epy⟩ ⟨hy, rfl⟩
    have hqz : q = z := (one _ b az).unique ⟨gq, eqz⟩ ⟨hz, rfl⟩
    rw [hpy, hqz] at hpq
    have htx : t = x := hpq.unique h
    -- the new order
    obtain ⟨p', q', hp', hq', hpq'⟩ := ht.first_left hn
    have Ap' := hC.above_comp hp' hn' B₁ (hC.above_src v₂ (Nat.lt_succ_self _))
    have Aq' := hC.above_comp hq' hn' (hC.above_tgt v₁ (Nat.lt_succ_self _)) B₂
    rw [add_zero] at Ap'
    rw [zero_add] at Aq'
    exact ⟨p', q', .comp hp' g₁ (hC.gen_src _ _ g₂), .comp hq' (hC.gen_tgt _ _ g₁) g₂,
      htx ▸ hpq', Ap', Aq'⟩

/-- An arrow with at least two atoms above dimension `s` is a composite in dimension `s`, however it
was built (Steiner's Proposition 4.2 for the arrows over `νK`). -/
theorem exists_factors (hC : Cover hK C g θ) {s : ℕ} {x : X} (hx : C.Gen g x) :
    ∀ m, Above (s + 1) (θ x) m → Few (s + 1) m → 2 ≤ ∑ b, m b →
      ∃ y z p q, C.Gen g y ∧ C.Gen g z ∧ C.Is s y z x ∧ Above (s + 1) (θ y) p ∧
        Above (s + 1) (θ z) q ∧ m = p + q ∧ p ≠ 0 ∧ q ≠ 0 := by
  induction hx with
  | gen b =>
    intro m hA _ h2
    exfalso
    rw [hC.gen b] at hA
    by_cases hb : s + 1 ≤ K.dim b
    · rw [hA.unique (above_atom hK hb), size_single] at h2
      omega
    · have h0 : Above (s + 1) (atom hK b) 0 :=
        above_zero fun e a ha => atomX_gt e (by omega)
      rw [hA.unique h0] at h2
      simp at h2
  | @comp j y z x h hy hz ihy ihz =>
    intro m hA hf h2
    by_cases ty : ∀ e c, j < K.dim c → (θ y).x e c = 0
    · have h3 : C.Is j y z z := InfCat.is_left (h.glue.symm.trans (hC.ident j y hy ty).2)
      have h4 := h.unique h3
      rw [h4] at hA ⊢
      exact ihz m hA hf h2
    by_cases tz : ∀ e c, j < K.dim c → (θ z).x e c = 0
    · have h3 : C.Is j y z y := InfCat.is_right (h.glue.trans (hC.ident j z hz tz).1)
      have h4 := h.unique h3
      rw [h4] at hA ⊢
      exact ihy m hA hf h2
    obtain ⟨hc, ec⟩ := hC.comp h
    rw [← ec] at hA
    have hj : j < s + 1 := le_of_not_trivial hf hA ty tz
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_split hj hf hA
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjs | hjs
    · subst hjs
      refine ⟨y, z, p, q, hy, hz, h, hp, hq, hpq, ?_, ?_⟩
      · rintro rfl
        exact ty fun e c hd => hp.eq_zero e hd
      · rintro rfl
        exact tz fun e c hd => hq.eq_zero e hd
    · by_cases hp0 : p = 0
      · rw [hp0] at hp
        rw [hp0, zero_add] at hpq
        rw [← hpq] at hq
        obtain ⟨z₁, z₂, p', q', g₁, g₂, h', a₁, a₂, e', n₁, n₂⟩ := ihz m hq hf h2
        obtain ⟨u, v, hu, hv, huv⟩ := InfCat.Is.inter hjs (hC.is_self hy hp) h' h
        have b₁ := hC.above_comp hu hj hp a₁
        have b₂ := hC.above_comp hv hj hp a₂
        rw [zero_add] at b₁ b₂
        exact ⟨u, v, p', q', .comp hu hy g₁, .comp hv hy g₂, huv, b₁, b₂, e', n₁, n₂⟩
      by_cases hq0 : q = 0
      · rw [hq0] at hq
        rw [hq0, add_zero] at hpq
        rw [← hpq] at hp
        obtain ⟨y₁, y₂, p', q', g₁, g₂, h', a₁, a₂, e', n₁, n₂⟩ := ihy m hp hf h2
        obtain ⟨u, v, hu, hv, huv⟩ := InfCat.Is.inter hjs h' (hC.is_self hz hq) h
        have b₁ := hC.above_comp hu hj a₁ hq
        have b₂ := hC.above_comp hv hj a₂ hq
        rw [add_zero] at b₁ b₂
        exact ⟨u, v, p', q', .comp hu g₁ hz, .comp hv g₂ hz, huv, b₁, b₂, e', n₁, n₂⟩
      obtain ⟨u, v, hu, hv, huv⟩ := h.first_left hjs
      have b₁ := hC.above_comp hu hj hp (hC.above_src z (Nat.lt_succ_self s))
      have b₂ := hC.above_comp hv hj (hC.above_tgt y (Nat.lt_succ_self s)) hq
      rw [add_zero] at b₁
      rw [zero_add] at b₂
      exact ⟨u, v, p, q, .comp hu hy (hC.gen_src _ _ hz), .comp hv (hC.gen_tgt _ _ hy) hz, huv,
        b₁, b₂, hpq, hp0, hq0⟩

/-- An atom that comes first in the order can be brought to the front of a composite `y #_s z` in
which it is the second factor. -/
theorem bring_front (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) {s k : ℕ} (hk : 2 ≤ k)
    (ih : LiftsBelow C g θ s k) {x y z : X} {i : K.B} {p : K.B → ℕ} (hy : C.Gen g y)
    (hz : C.Gen g z) (h : C.Is s y z x) (ay : Above (s + 1) (θ y) p)
    (az : Above (s + 1) (θ z) (Pi.single i 1)) (hf : Few (s + 1) (p + Pi.single i 1)) (hp : p ≠ 0)
    (hpk : ∑ b, p b < k) (hi : ∀ b, p b ≠ 0 → r i ≤ r b) :
    ∃ z' y', C.Gen g z' ∧ C.Gen g y' ∧ C.Is s z' y' x ∧
      Above (s + 1) (θ z') (Pi.single i 1) ∧ Above (s + 1) (θ y') p := by
  obtain ⟨a, ha, hmin⟩ := exists_min r hp
  have hia := hi a ha
  obtain ⟨p', rfl⟩ := exists_single_add ha
  by_cases hp' : p' = 0
  · rw [hp', add_zero] at ay ⊢
    exact hC.swap hr hk ih hy hz h ay az hia
  have hp'0 : ∀ b, p' b ≠ 0 → (Pi.single a 1 + p' : K.B → ℕ) b ≠ 0 := by
    intro b hb h0
    rw [Pi.add_apply] at h0
    omega
  -- `y = a y'`
  obtain ⟨ya, y', ga, gy', hay, Aa, Ay'⟩ := hC.lift_cut hr ih hy ay hf.left hpk
    fun c b hc hb => by
      rw [eq_of_single_ne_zero hc]
      exact hmin b (hp'0 b hb)
  -- `y' z = i₁ y''`
  obtain ⟨t, ht, hat⟩ := h.assoc_right hay
  have gt : C.Gen g t := .comp ht gy' hz
  have At := hC.above_comp ht (Nat.lt_succ_self s) Ay' az
  rw [add_comm p'] at At
  have hsz : ∑ b, (Pi.single i 1 + p' : K.B → ℕ) b < k := by
    rw [size_add, size_single] at hpk ⊢
    exact hpk
  have hf' : Few (s + 1) (Pi.single i 1 + p' : K.B → ℕ) := hf.mono fun b => by
    simp only [Pi.add_apply]
    omega
  obtain ⟨i₁, y₂, gi, gy₂, hiy, Ai, Ay₂⟩ := hC.lift_cut hr ih gt At hf' hsz
    fun c b hc hb => by
      rw [eq_of_single_ne_zero hc]
      exact hi b (hp'0 b hb)
  -- `a i₁ = i₂ a'`
  obtain ⟨t', ht', hty⟩ := hat.assoc_left hiy
  obtain ⟨i₂, a', gi₂, ga', hia', Ai₂, Aa'⟩ := hC.swap hr hk ih ga gi ht' Aa Ai hia
  obtain ⟨y₃, hy₃, hiy₃⟩ := hty.assoc_right hia'
  exact ⟨i₂, y₃, gi₂, .comp hy₃ ga' gy₂, hiy₃, Ai₂,
    hC.above_comp hy₃ (Nat.lt_succ_self s) Aa' Ay₂⟩

/-- However an arrow was built, an atom that comes first in the order can be split off. -/
theorem pull (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) {s k : ℕ}
    (ih : LiftsBelow C g θ s k) {x : X} {i : K.B} {m : K.B → ℕ} (hx : C.Gen g x)
    (hA : Above (s + 1) (θ x) (Pi.single i 1 + m)) (hf : Few (s + 1) (Pi.single i 1 + m))
    (hk : ∑ b, (Pi.single i 1 + m : K.B → ℕ) b = k) (hm : m ≠ 0) (hi : ∀ b, m b ≠ 0 → r i ≤ r b) :
    ∃ x₁ x₂, C.Gen g x₁ ∧ C.Gen g x₂ ∧ C.Is s x₁ x₂ x ∧
      Above (s + 1) (θ x₁) (Pi.single i 1) ∧ Above (s + 1) (θ x₂) m := by
  have hm' := size_pos hm
  have hk' := hk
  rw [size_add, size_single] at hk'
  obtain ⟨y, z, p, q, gy, gz, h, Ay, Az, epq, hp, hq⟩ :=
    hC.exists_factors hx _ hA hf (by omega)
  have hp' := size_pos hp
  have hq' := size_pos hq
  have hs := hk
  rw [epq, size_add] at hs
  have ev : ∀ b, (Pi.single i 1 : K.B → ℕ) b + m b = p b + q b := fun b => congrFun epq b
  have hmin : ∀ b, p b + q b ≠ 0 → r i ≤ r b := by
    intro b hb
    by_cases h0 : m b = 0
    · rw [← ev b, h0, add_zero] at hb
      rw [eq_of_single_ne_zero hb]
    · exact hi b h0
  have hfp : Few (s + 1) p := hf.mono fun b => by
    have := ev b
    simp only [Pi.add_apply]
    omega
  have hfq : Few (s + 1) q := hf.mono fun b => by
    have := ev b
    simp only [Pi.add_apply]
    omega
  by_cases hpi : p i = 0
  · -- the atom is in the second factor
    have hqi : q i ≠ 0 := by
      have := ev i
      rw [Pi.single_eq_same] at this
      omega
    obtain ⟨q', rfl⟩ := exists_single_add hqi
    have hq'0 : ∀ b, q' b ≠ 0 → p b + (Pi.single i 1 + q' : K.B → ℕ) b ≠ 0 := by
      intro b hb h0
      rw [Pi.add_apply] at h0
      omega
    obtain ⟨z₁, z₂, g₁, g₂, hz, A₁, A₂⟩ := hC.lift_cut hr ih gz Az hfq (by omega)
      fun c b hc hb => by
        rw [eq_of_single_ne_zero hc]
        exact hmin b (hq'0 b hb)
    obtain ⟨t, ht, htx⟩ := h.assoc_left hz
    have hfi : Few (s + 1) (p + Pi.single i 1) := hf.mono fun b => by
      have := ev b
      simp only [Pi.add_apply] at this ⊢
      omega
    obtain ⟨i₁, y', gi, gy', hiy, Ai, Ay'⟩ := hC.bring_front hr (by omega) ih gy g₁ ht Ay A₁ hfi hp
      (by omega) fun b hb => hmin b (by omega)
    obtain ⟨t', ht', hit⟩ := htx.assoc_right hiy
    refine ⟨i₁, t', gi, .comp ht' gy' g₂, hit, Ai, ?_⟩
    have hmq : m = p + q' := by
      funext b
      have := ev b
      simp only [Pi.add_apply] at this ⊢
      omega
    rw [hmq]
    exact hC.above_comp ht' (Nat.lt_succ_self s) Ay' A₂
  · -- the atom is in the first factor
    obtain ⟨p', rfl⟩ := exists_single_add hpi
    have hp'0 : ∀ b, p' b ≠ 0 → (Pi.single i 1 + p' : K.B → ℕ) b + q b ≠ 0 := by
      intro b hb h0
      rw [Pi.add_apply] at h0
      omega
    obtain ⟨y₁, y₂, g₁, g₂, hy, A₁, A₂⟩ := hC.lift_cut hr ih gy Ay hfp (by omega)
      fun c b hc hb => by
        rw [eq_of_single_ne_zero hc]
        exact hmin b (hp'0 b hb)
    obtain ⟨t, ht, hyt⟩ := h.assoc_right hy
    refine ⟨y₁, t, g₁, .comp ht g₂ gz, hyt, A₁, ?_⟩
    have hmq : m = p' + q := by
      funext b
      have := ev b
      simp only [Pi.add_apply] at this ⊢
      omega
    rw [hmq]
    exact hC.above_comp ht (Nat.lt_succ_self s) A₂ Az

/-- The induction: first on the level, then on the number of atoms above it. -/
theorem lifts_of_above (hC : Cover hK C g θ) {r : K.B → ℕ} (hr : K.IsOrder r) (s : ℕ) :
    ∀ c m, Above s c m → Few s m → Lifts C g θ c := by
  induction s with
  | zero =>
    intro c m hA _
    have h1 := c.aug true
    rw [Finset.sum_congr rfl fun a _ => hA.eq true a (Nat.zero_le _), comb_aug hK] at h1
    obtain ⟨b, rfl⟩ := eq_single_of_size h1
    have hcb : c = atom hK b := by
      ext e a
      exact (hA.eq e a (Nat.zero_le _)).trans (comb_single b e a)
    rw [hcb]
    exact ⟨g b, ⟨.gen b, hC.gen b⟩, fun x hx => hC.atom_lift hx.1 b hx.2⟩
  | succ s ihs =>
    have main : ∀ k c m, Above (s + 1) c m → Few (s + 1) m → ∑ b, m b = k → Lifts C g θ c := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro c m hA hf hk
        have ih : LiftsBelow C g θ s k := fun c' m' hA' hf' hk' => ihk _ hk' c' m' hA' hf' rfl
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · by_cases h0 : ∑ b, m b = 0
          · rw [eq_zero_of_size h0] at hA
            obtain ⟨w, hw, hA'⟩ := above_of_zero fun e a ha => hA.eq_zero e ha
            exact ihs c w hA' (Or.inl fun b hb => (hw b hb).le)
          · obtain ⟨a, rfl⟩ := eq_single_of_size (m := m) (by omega)
            have ha : s < K.dim a := hA.dim_le a (by
              rw [Pi.single_eq_same]
              exact one_ne_zero)
            obtain ⟨w, hw, hA'⟩ := above_of_atom ha fun e b hb =>
              (hA.eq e b hb).trans (comb_single a e b)
            exact ihs c _ hA' (few_single_add ha hw)
        · have hm0 : m ≠ 0 := by
            rintro rfl
            simp at hk
            omega
          obtain ⟨i, hi, hmin⟩ := exists_min r hm0
          obtain ⟨m', rfl⟩ := exists_single_add hi
          have hk' := hk
          rw [size_add, size_single] at hk'
          have hm' : m' ≠ 0 := by
            rintro rfl
            simp at hk'
            omega
          have hmin' : ∀ b, m' b ≠ 0 → r i ≤ r b := fun b hb => hmin b fun h0 => hb (by
            rw [Pi.add_apply] at h0
            omega)
          obtain ⟨x₁, x₂, x, g₁, g₂, gx, h, ex, A₁, A₂⟩ :=
            hC.exists_lift_cut hr ih hA hf (by rw [size_single]; omega) (by omega)
              fun a b ha hb => by
                rw [eq_of_single_ne_zero ha]
                exact hmin' b hb
          refine ⟨x, ⟨gx, ex⟩, ?_⟩
          rintro x' ⟨gx', ex'⟩
          rw [← ex'] at hA
          obtain ⟨x₁', x₂', g₁', g₂', h', A₁', A₂'⟩ := hC.pull hr ih gx' hA hf hk hm' hmin'
          obtain ⟨_, e⟩ := hC.comp h
          obtain ⟨_, e'⟩ := hC.comp h'
          obtain ⟨e₁, e₂⟩ := comp_unique (e'.trans ex') (e.trans ex)
            (fun e c hd => by rw [A₁'.eq e c hd, A₁.eq e c hd])
            (fun e c hd => by rw [A₂'.eq e c hd, A₂.eq e c hd])
          have l₁ : Lifts C g θ (θ x₁) :=
            ih _ _ A₁ hf.left (by rw [size_single]; omega)
          have l₂ : Lifts C g θ (θ x₂) := ih _ _ A₂ hf.right (by omega)
          have h₁ : x₁' = x₁ := l₁.unique ⟨g₁', e₁⟩ ⟨g₁, rfl⟩
          have h₂ : x₂' = x₂ := l₂.unique ⟨g₂', e₂⟩ ⟨g₂, rfl⟩
          rw [h₁, h₂] at h'
          exact h'.unique h
    exact fun c m hA hf => main _ c m hA hf rfl

/-- **Steiner's Theorem 5.7.** Every arrow of `νK` comes from exactly one arrow that is built from
the chosen arrows over the atoms. -/
theorem lifts (hC : Cover hK C g θ) (c : K.Cell) : Lifts C g θ c := by
  obtain ⟨r, hr⟩ := hK.order
  exact hC.lifts_of_above hr K.top c 0
    (above_zero fun _ a ha => absurd (dim_lt_top a) (not_lt.2 ha)) (few_zero _)

end Cover

end DirCx

end HenryConjecture641.Lib

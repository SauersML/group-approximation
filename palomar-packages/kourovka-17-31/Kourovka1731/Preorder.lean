/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Total left-invariant preorders on finitely generated groups

Let `H` be a finitely generated group with a total left-invariant preorder that is not trivial, and
suppose that some term of the derived series of `H` is trivial for the preorder. Then there is a
nonzero additive map from `H` to the real numbers (`hasHom_of_preorder`).

This is a special case of Theorem 3.1 of Y. Antolín and C. Rivas, arXiv:1802.05217. For
right-orderable soluble groups it is older: V. M. Tararin announced a result in 1991 from which it
follows, and I. M. Chiswell and P. H. Kropholler published a proof in 1993. The proof here
starts from the definitions. It is an induction on the number of the term. With `A` the last term
that may be nontrivial, there are three cases.

1. The preorder "`g ≤ a h` for some `a` in `A`" is not trivial. Then `A` is trivial for it.
2. For no `b` in `A` do the powers of `b` reach above and below every element. Then an ultrafilter
   on the intervals spanned by powers of such `b` gives a new preorder for which `A` is trivial.
3. The powers of some `a` in `A` reach above and below every element. Then counting powers of `a`
   gives a translation number `t` on `A`, conjugation multiplies `t` by a positive factor, and
   either this factor or `t` itself gives the additive map.
-/

@[expose] public section

set_option autoImplicit false

namespace Kourovka1731

open scoped commutatorElement

/-- The derived series of a subgroup `K`, written out as subgroups of the whole group. It starts
with `K` itself. -/
def der {G : Type*} [Group G] (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | n + 1 => ⁅der K n, der K n⁆

theorem der_normal {G : Type*} [Group G] (K : Subgroup G) [hK : K.Normal] (n : ℕ) :
    (der K n).Normal := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have := ih
    change (⁅der K n, der K n⁆ : Subgroup G).Normal
    infer_instance

theorem der_cases (G : Type*) [Group G] (n : ℕ) :
    der (⊤ : Subgroup G) n = ⊤ ∨ ∃ L : Subgroup G, der (⊤ : Subgroup G) n = ⁅L, L⁆ := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨der ⊤ n, rfl⟩

variable {H : Type*} [Group H]

/-- A total preorder that is invariant under left multiplication. -/
structure LeftPreorder (le : H → H → Prop) : Prop where
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  total : ∀ a b, le a b ∨ le b a
  mul : ∀ g a b, le a b → le (g * a) (g * b)

/-- The element `k` is equivalent to `1`. -/
def Triv (le : H → H → Prop) (k : H) : Prop := le k 1 ∧ le 1 k

/-- There is a nonzero additive map to the real numbers. -/
def HasHom (H : Type*) [Group H] : Prop :=
  ∃ φ : H → ℝ, (∀ g h, φ (g * h) = φ g + φ h) ∧ ∃ h, φ h ≠ 0

/-- The elements of `A` commute up to equivalence, as left multiplications. -/
def Commutes (le : H → H → Prop) (A : Subgroup H) : Prop :=
  ∀ b ∈ A, ∀ c ∈ A, ∀ y, le (b * (c * y)) (c * (b * y))

/-- `z` lies between two of the elements `b ^ n * y`. -/
def Iv (le : H → H → Prop) (b y z : H) : Prop :=
  ∃ m n : ℤ, le (b ^ m * y) z ∧ le z (b ^ n * y)

/-! ### Two facts about numbers -/

theorem nonpos_of_mul_le {x C : ℝ} (h : ∀ n : ℕ, (n : ℝ) * x ≤ C) : x ≤ 0 := by
  by_contra hx
  have hx' : 0 < x := lt_of_not_ge hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  have h1 : C < n * x := (div_lt_iff₀ hx').1 hn
  exact absurd (h n) (not_le.2 h1)

/-- A sequence of integers that is additive up to an error in `[0, 1]` has a slope. -/
theorem exists_slope (u : ℕ → ℤ) (h0 : u 0 = 0) (h1 : ∀ m n, u m + u n ≤ u (m + n))
    (h2 : ∀ m n, u (m + n) ≤ u m + u n + 1) :
    ∃ t : ℝ, ∀ n : ℕ, (u n : ℝ) ≤ n * t ∧ n * t ≤ u n + 1 := by
  have low : ∀ m k : ℕ, (k : ℤ) * u m ≤ u (k * m) := by
    intro m k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h := h1 (k * m) m
      have e : (k + 1) * m = k * m + m := by ring
      rw [e]
      push_cast
      linarith
  have upp : ∀ n k : ℕ, u (k * n) ≤ (k : ℤ) * u n + k := by
    intro n k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h := h2 (k * n) n
      have e : (k + 1) * n = k * n + n := by ring
      rw [e]
      push_cast
      linarith
  have key : ∀ m n : ℕ, 0 < m → 0 < n → (u m : ℝ) / m ≤ (u n + 1) / n := by
    intro m n hm hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hm' hn']
    have a1 := low m n
    have a2 := upp n m
    rw [Nat.mul_comm m n] at a2
    have a3 : (n : ℤ) * u m ≤ (m : ℤ) * u n + m := le_trans a1 a2
    have a4 : (n : ℝ) * u m ≤ (m : ℝ) * u n + m := by exact_mod_cast a3
    linarith
  let T : Set ℝ := Set.range (fun m : ℕ => (u (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hT : T.Nonempty := Set.range_nonempty _
  have hub : ∀ n : ℕ, 0 < n → ∀ x ∈ T, x ≤ (u n + 1 : ℝ) / n := by
    rintro n hn x ⟨m, rfl⟩
    exact key (m + 1) n (Nat.succ_pos m) hn
  have hbdd : BddAbove T := ⟨_, mem_upperBounds.2 (hub 1 Nat.one_pos)⟩
  refine ⟨sSup T, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [h0]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    constructor
    · have hmem : (u n : ℝ) / n ∈ T := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact ⟨m, rfl⟩
      have h := (div_le_iff₀ hn').1 (le_csSup hbdd hmem)
      linarith
    · have h := (le_div_iff₀ hn').1 (csSup_le hT (hub n hn))
      linarith

/-! ### Additive maps on a subgroup -/

theorem additive_one {A : Subgroup H} {f : H → ℝ}
    (hf : ∀ b ∈ A, ∀ c ∈ A, f (b * c) = f b + f c) : f 1 = 0 := by
  have h := hf 1 A.one_mem 1 A.one_mem
  rw [mul_one] at h
  linarith

theorem additive_inv {A : Subgroup H} {f : H → ℝ}
    (hf : ∀ b ∈ A, ∀ c ∈ A, f (b * c) = f b + f c) {b : H} (hb : b ∈ A) : f b⁻¹ = -f b := by
  have h := hf b hb b⁻¹ (A.inv_mem hb)
  rw [mul_inv_cancel, additive_one hf] at h
  linarith

theorem additive_pow {A : Subgroup H} {f : H → ℝ}
    (hf : ∀ b ∈ A, ∀ c ∈ A, f (b * c) = f b + f c) {b : H} (hb : b ∈ A) (n : ℕ) :
    f (b ^ n) = n * f b := by
  induction n with
  | zero => rw [pow_zero, additive_one hf, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hf _ (A.pow_mem hb n) _ hb, ih]
    push_cast
    ring

theorem additive_zpow {A : Subgroup H} {f : H → ℝ}
    (hf : ∀ b ∈ A, ∀ c ∈ A, f (b * c) = f b + f c) {b : H} (hb : b ∈ A) (n : ℤ) :
    f (b ^ n) = n * f b := by
  obtain ⟨k, hk | hk⟩ := n.eq_nat_or_neg
  · rw [hk, zpow_natCast, additive_pow hf hb, Int.cast_natCast]
  · rw [hk, zpow_neg, zpow_natCast, additive_inv hf (A.pow_mem hb k), additive_pow hf hb,
      Int.cast_neg, Int.cast_natCast, neg_mul]

namespace LeftPreorder

variable {le : H → H → Prop} (P : LeftPreorder le)

include P

theorem cancel {g a b : H} (h : le (g * a) (g * b)) : le a b := by
  have h' := P.mul g⁻¹ _ _ h
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h'

theorem inv_le {g a b : H} (h : le a (g * b)) : le (g⁻¹ * a) b := by
  have h' := P.mul g⁻¹ _ _ h
  rwa [inv_mul_cancel_left] at h'

theorem le_inv {g a b : H} (h : le (g * a) b) : le a (g⁻¹ * b) := by
  have h' := P.mul g⁻¹ _ _ h
  rwa [inv_mul_cancel_left] at h'

/-! ### Intervals spanned by the powers of one element -/

theorem iv_refl (b y : H) : Iv le b y y := by
  refine ⟨0, 0, ?_, ?_⟩
  · rw [zpow_zero, one_mul]
    exact P.refl y
  · rw [zpow_zero, one_mul]
    exact P.refl y

theorem iv_symm {b y z : H} (h : Iv le b y z) : Iv le b z y := by
  obtain ⟨m, n, h1, h2⟩ := h
  refine ⟨-n, -m, ?_, ?_⟩
  · rw [zpow_neg]
    exact P.inv_le h2
  · rw [zpow_neg]
    exact P.le_inv h1

theorem iv_trans {b y z w : H} (h : Iv le b y z) (h' : Iv le b z w) : Iv le b y w := by
  obtain ⟨m, n, h1, h2⟩ := h
  obtain ⟨p, r, h3, h4⟩ := h'
  refine ⟨p + m, r + n, ?_, ?_⟩
  · rw [zpow_add, mul_assoc]
    exact P.trans _ _ _ (P.mul _ _ _ h1) h3
  · rw [zpow_add, mul_assoc]
    exact P.trans _ _ _ h4 (P.mul _ _ _ h2)

omit P in
theorem conj_zpow_mul (g b y : H) (k : ℤ) :
    (g * b * g⁻¹) ^ k * (g * y) = g * (b ^ k * y) := by
  rw [conj_zpow, mul_assoc (g * b ^ k), inv_mul_cancel_left, mul_assoc]

theorem iv_conj (g : H) {b y z : H} (h : Iv le b y z) :
    Iv le (g * b * g⁻¹) (g * y) (g * z) := by
  obtain ⟨m, n, h1, h2⟩ := h
  refine ⟨m, n, ?_, ?_⟩
  · rw [conj_zpow_mul]
    exact P.mul _ _ _ h1
  · rw [conj_zpow_mul]
    exact P.mul _ _ _ h2

theorem iv_of_conj (g : H) {b y z : H} (h : Iv le (g * b * g⁻¹) (g * y) (g * z)) :
    Iv le b y z := by
  obtain ⟨m, n, h1, h2⟩ := h
  rw [conj_zpow_mul] at h1 h2
  exact ⟨m, n, P.cancel h1, P.cancel h2⟩

section Abelian

variable {A : Subgroup H} (hc : Commutes le A)

include hc

theorem iv_smul {b c : H} (hb : b ∈ A) (hcA : c ∈ A) {y z : H} (h : Iv le b y (c * y))
    (hz : Iv le b y z) : Iv le b y (c * z) := by
  obtain ⟨p, q, h1, h2⟩ := h
  obtain ⟨m, n, h3, h4⟩ := hz
  refine ⟨m + p, n + q, ?_, ?_⟩
  · rw [zpow_add, mul_assoc]
    exact P.trans _ _ _ (P.mul _ _ _ h1)
      (P.trans _ _ _ (hc _ (A.zpow_mem hb m) _ hcA y) (P.mul _ _ _ h3))
  · rw [zpow_add, mul_assoc]
    exact P.trans _ _ _ (P.mul _ _ _ h4)
      (P.trans _ _ _ (hc _ hcA _ (A.zpow_mem hb n) y) (P.mul _ _ _ h2))

theorem iv_inv {b c : H} (hb : b ∈ A) (hcA : c ∈ A) {y : H} (h : Iv le b y (c * y)) :
    Iv le b y (c⁻¹ * y) := by
  obtain ⟨p, q, h1, h2⟩ := h
  refine ⟨-q, -p, ?_, ?_⟩
  · apply P.le_inv
    refine P.trans _ _ _ (hc _ hcA _ (A.zpow_mem hb (-q)) y) ?_
    rw [zpow_neg]
    exact P.inv_le h2
  · apply P.inv_le
    refine P.trans _ _ _ ?_ (hc _ (A.zpow_mem hb (-p)) _ hcA y)
    rw [zpow_neg]
    exact P.le_inv h1

theorem iv_pow {b c : H} (hb : b ∈ A) (hcA : c ∈ A) {y : H} (h : Iv le b y (c * y)) (k : ℕ) :
    Iv le b y (c ^ k * y) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact P.iv_refl b y
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact P.iv_smul hc hb hcA h ih

theorem iv_zpow {b c : H} (hb : b ∈ A) (hcA : c ∈ A) {y : H} (h : Iv le b y (c * y)) (n : ℤ) :
    Iv le b y (c ^ n * y) := by
  obtain ⟨k, hk | hk⟩ := n.eq_nat_or_neg
  · rw [hk, zpow_natCast]
    exact P.iv_pow hc hb hcA h k
  · rw [hk, zpow_neg, zpow_natCast, ← inv_pow]
    exact P.iv_pow hc hb (A.inv_mem hcA) (P.iv_inv hc hb hcA h) k

theorem iv_sub {b c : H} (hb : b ∈ A) (hcA : c ∈ A) {y : H} (h : Iv le b y (c * y)) {z : H}
    (hz : Iv le c y z) : Iv le b y z := by
  obtain ⟨m, n, h1, h2⟩ := hz
  obtain ⟨p, _, h3, _⟩ := P.iv_zpow hc hb hcA h m
  obtain ⟨_, q, _, h4⟩ := P.iv_zpow hc hb hcA h n
  exact ⟨p, q, P.trans _ _ _ h3 h1, P.trans _ _ _ h2 h4⟩

/-- Of two intervals around the same element one contains the other. -/
theorem iv_chain {b c : H} (hb : b ∈ A) (hcA : c ∈ A) (y : H) :
    (∀ z, Iv le b y z → Iv le c y z) ∨ (∀ z, Iv le c y z → Iv le b y z) := by
  by_cases h : Iv le b y (c * y)
  · exact Or.inr (fun z hz => P.iv_sub hc hb hcA h hz)
  · left
    have hcb : Iv le c y (b * y) := by
      by_cases h1 : ∃ m : ℤ, le (b ^ m * y) (c * y)
      · have h3 : ∀ n : ℤ, le (b ^ n * y) (c * y) := by
          intro n
          refine (P.total _ _).resolve_right (fun h4 => h ?_)
          obtain ⟨m, hm⟩ := h1
          exact ⟨m, n, hm, h4⟩
        refine ⟨-1, 1, ?_, ?_⟩
        · have h5 := h3 (-1)
          rw [zpow_neg_one] at h5 ⊢
          have h6 := P.mul b _ _ h5
          rw [mul_inv_cancel_left] at h6
          exact P.inv_le (P.trans _ _ _ h6 (hc _ hb _ hcA y))
        · have h5 := h3 1
          rw [zpow_one] at h5 ⊢ <;> assumption
      · have h3 : ∀ n : ℤ, le (c * y) (b ^ n * y) := by
          intro n
          exact (P.total _ _).resolve_right (fun h4 => h1 ⟨n, h4⟩)
        refine ⟨1, -1, ?_, ?_⟩
        · have h5 := h3 1
          rw [zpow_one] at h5 ⊢ <;> assumption
        · have h5 := h3 (-1)
          rw [zpow_neg_one] at h5 ⊢
          have h6 := P.mul b _ _ h5
          rw [mul_inv_cancel_left] at h6
          exact P.le_inv (P.trans _ _ _ (hc _ hcA _ hb y) h6)
    exact fun z hz => P.iv_sub hc hcA hb hcb hz

end Abelian

/-! ### First new preorder: forget the subgroup `A` -/

theorem step_one {A : Subgroup H} (hA : A.Normal) :
    LeftPreorder (fun g h : H => ∃ a ∈ A, le g (a * h)) where
  refl g := ⟨1, A.one_mem, by rw [one_mul]; exact P.refl g⟩
  trans g h k := by
    rintro ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    refine ⟨a * b, A.mul_mem ha hb, ?_⟩
    rw [mul_assoc]
    exact P.trans _ _ _ h1 (P.mul _ _ _ h2)
  total g h := by
    rcases P.total g h with h1 | h1
    · exact Or.inl ⟨1, A.one_mem, by rw [one_mul]; exact h1⟩
    · exact Or.inr ⟨1, A.one_mem, by rw [one_mul]; exact h1⟩
  mul x g h := by
    rintro ⟨a, ha, h1⟩
    refine ⟨x * a * x⁻¹, hA.conj_mem a ha x, ?_⟩
    have e : x * a * x⁻¹ * (x * h) = x * (a * h) := by
      rw [mul_assoc (x * a), inv_mul_cancel_left, mul_assoc]
    rw [e]
    exact P.mul _ _ _ h1

omit P in
theorem step_one_triv (P : LeftPreorder le) {A : Subgroup H} {k : H} (hk : k ∈ A) :
    Triv (fun g h : H => ∃ a ∈ A, le g (a * h)) k := by
  constructor
  · exact ⟨k, hk, by rw [mul_one]; exact P.refl k⟩
  · exact ⟨k⁻¹, A.inv_mem hk, by rw [inv_mul_cancel]; exact P.refl 1⟩

/-! ### Second new preorder: compare intervals along an ultrafilter -/

/-- `g` is at most `h` if, for most `c`, translation by `g` sends the interval of `c` into its
translate by `h`. -/
def Rel (le : H → H → Prop) (U : Ultrafilter H) (g h : H) : Prop :=
  ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (h⁻¹ * g * z)

theorem exists_ultrafilter {A : Subgroup H} (hc : Commutes le A)
    (h1 : ∀ z, ∃ b ∈ A, Iv le b 1 z) :
    ∃ U : Ultrafilter H, ∀ z, ∀ᶠ c in (U : Filter H), c ∈ A ∧ Iv le c 1 z := by
  let f : A → Filter H := fun b =>
    Filter.principal {c : H | c ∈ A ∧ ∀ z, Iv le (b : H) 1 z → Iv le c 1 z}
  have hd : Directed (· ≥ ·) f := by
    intro b c
    rcases P.iv_chain hc b.2 c.2 1 with h | h
    · refine ⟨c, ?_, le_refl _⟩
      apply Filter.principal_mono.2
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx1, fun z hz => hx2 z (h z hz)⟩
    · refine ⟨b, le_refl _, ?_⟩
      apply Filter.principal_mono.2
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx1, fun z hz => hx2 z (h z hz)⟩
  have : Nonempty A := ⟨1⟩
  have hne : (⨅ b, f b).NeBot := by
    refine Filter.iInf_neBot_of_directed' hd (fun b => ?_)
    exact Filter.principal_neBot_iff.2 ⟨b, b.2, fun z hz => hz⟩
  refine ⟨Ultrafilter.of (⨅ b, f b), fun z => ?_⟩
  obtain ⟨b, hb, hbz⟩ := h1 z
  have h3 : {c : H | c ∈ A ∧ ∀ w, Iv le b 1 w → Iv le c 1 w} ∈ ⨅ b, f b :=
    Filter.mem_iInf_of_mem (⟨b, hb⟩ : A) (Filter.mem_principal_self _)
  have h2 : ∀ᶠ c in (Ultrafilter.of (⨅ b, f b) : Filter H),
      c ∈ A ∧ ∀ w, Iv le b 1 w → Iv le c 1 w := Ultrafilter.of_le (⨅ b, f b) h3
  exact h2.mono (fun c hcc => ⟨hcc.1, hcc.2 z hbz⟩)

section Second

variable {A : Subgroup H} (hA : A.Normal) (hc : Commutes le A) {U : Ultrafilter H}
  (hU : ∀ z, ∀ᶠ c in (U : Filter H), c ∈ A ∧ Iv le c 1 z)

include hc hU

include hA in
theorem rel_total_aux (k : H) : ∀ᶠ c in (U : Filter H),
    (∀ z, Iv le c 1 z → Iv le c 1 (k * z)) ∨ (∀ z, Iv le c 1 z → Iv le c 1 (k⁻¹ * z)) := by
  filter_upwards [hU k⁻¹] with c hck
  obtain ⟨hcA, hk⟩ := hck
  have hb : k * c * k⁻¹ ∈ A := hA.conj_mem c hcA k
  have hk1 : Iv le (k * c * k⁻¹) (k * 1) 1 := by
    have h := P.iv_conj k hk
    rwa [mul_inv_cancel] at h
  rcases P.iv_chain hc hb hcA 1 with h | h
  · left
    intro z hz
    exact h _ (P.iv_trans (P.iv_symm hk1) (P.iv_conj k hz))
  · right
    intro z hz
    apply P.iv_of_conj k
    rw [mul_inv_cancel_left]
    exact P.iv_trans hk1 (h z hz)

include hA in
theorem step_two : LeftPreorder (Rel le U) where
  refl g := by
    change ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (g⁻¹ * g * z)
    rw [inv_mul_cancel]
    refine Filter.Eventually.of_forall (fun c z hz => ?_)
    rwa [one_mul]
  trans a b c hab hbc := by
    change ∀ᶠ e in (U : Filter H), ∀ z, Iv le e 1 z → Iv le e 1 (b⁻¹ * a * z) at hab
    change ∀ᶠ e in (U : Filter H), ∀ z, Iv le e 1 z → Iv le e 1 (c⁻¹ * b * z) at hbc
    change ∀ᶠ e in (U : Filter H), ∀ z, Iv le e 1 z → Iv le e 1 (c⁻¹ * a * z)
    filter_upwards [hab, hbc] with e h1 h2 z hz
    have h3 := h2 _ (h1 z hz)
    have e1 : c⁻¹ * b * (b⁻¹ * a * z) = c⁻¹ * a * z := by group
    rwa [e1] at h3
  total a b := by
    have h := Ultrafilter.eventually_or.1 (P.rel_total_aux hA hc hU (b⁻¹ * a))
    have e1 : (b⁻¹ * a)⁻¹ = a⁻¹ * b := by group
    rw [e1] at h
    exact h
  mul g a b h := by
    change ∀ᶠ e in (U : Filter H), ∀ z, Iv le e 1 z → Iv le e 1 ((g * b)⁻¹ * (g * a) * z)
    have e1 : (g * b)⁻¹ * (g * a) = b⁻¹ * a := by group
    rw [e1]
    exact h

theorem step_two_triv {k : H} (hk : k ∈ A) : Triv (Rel le U) k := by
  have key : ∀ a ∈ A, ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (a * z) := by
    intro a ha
    filter_upwards [hU a] with c hca z hz
    refine P.iv_smul hc hca.1 ha ?_ hz
    rw [mul_one]
    exact hca.2
  constructor
  · change ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (1⁻¹ * k * z)
    rw [inv_one, one_mul]
    exact key k hk
  · change ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (k⁻¹ * 1 * z)
    rw [mul_one]
    exact key k⁻¹ (A.inv_mem hk)

omit hc in
theorem step_two_nontrivial {S : Set H} (hS : S.Finite) (hcl : Subgroup.closure S = ⊤)
    (hno : ¬ ∃ c ∈ A, ∀ z, Iv le c 1 z) : ∃ h, ¬ Triv (Rel le U) h := by
  by_contra hall
  have hall' : ∀ h, Triv (Rel le U) h := fun h => Classical.byContradiction (fun h' => hall ⟨h, h'⟩)
  have h1 : ∀ᶠ c in (U : Filter H), ∀ s ∈ S, (∀ z, Iv le c 1 z → Iv le c 1 (s * z)) ∧
      ∀ z, Iv le c 1 z → Iv le c 1 (s⁻¹ * z) := by
    refine (Filter.eventually_all_finite hS).2 (fun s _ => ?_)
    have h2 : ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (1⁻¹ * s * z) := (hall' s).1
    have h3 : ∀ᶠ c in (U : Filter H), ∀ z, Iv le c 1 z → Iv le c 1 (s⁻¹ * 1 * z) := (hall' s).2
    rw [inv_one, one_mul] at h2
    rw [mul_one] at h3
    exact h2.and h3
  obtain ⟨c, ⟨hcA, _⟩, hcS⟩ := ((hU 1).and h1).exists
  let K : Subgroup H :=
    { carrier := {k : H | (∀ z, Iv le c 1 z → Iv le c 1 (k * z)) ∧
        ∀ z, Iv le c 1 z → Iv le c 1 (k⁻¹ * z)}
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rw [mul_assoc]
          exact ha1 _ (hb1 z hz)
        · rw [mul_inv_rev, mul_assoc]
          exact hb2 _ (ha2 z hz)
      one_mem' := by
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rwa [one_mul]
        · rwa [inv_one, one_mul]
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        refine ⟨ha2, fun z hz => ?_⟩
        rw [inv_inv]
        exact ha1 z hz }
  have hK : Subgroup.closure S ≤ K := by
    rw [Subgroup.closure_le]
    intro s hs
    exact hcS s hs
  refine hno ⟨c, hcA, fun z => ?_⟩
  have hz : (∀ w, Iv le c 1 w → Iv le c 1 (z * w)) ∧ ∀ w, Iv le c 1 w → Iv le c 1 (z⁻¹ * w) :=
    hK (by rw [hcl]; exact Subgroup.mem_top z)
  have h4 := hz.1 1 (P.iv_refl c 1)
  rwa [mul_one] at h4

end Second

/-! ### The powers of one element of `A` reach everywhere -/

theorem one_le_pow {a : H} (h : le 1 a) (k : ℕ) : le 1 (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact P.refl 1
  | succ k ih =>
    have h1 := P.mul (a ^ k) _ _ h
    rw [mul_one] at h1
    rw [pow_succ]
    exact P.trans _ _ _ ih h1

theorem zpow_le_iff {a : H} (h : le 1 a) (h' : ¬ le a 1) (m n : ℤ) :
    le (a ^ m) (a ^ n) ↔ m ≤ n := by
  have up : ∀ p q : ℤ, p ≤ q → le (a ^ p) (a ^ q) := by
    intro p q hpq
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hpq)
    have e : q = p + (k : ℤ) := by omega
    have h1 := P.mul (a ^ p) _ _ (P.one_le_pow h k)
    rw [mul_one] at h1
    rw [e, zpow_add, zpow_natCast]
    exact h1
  refine ⟨fun h1 => ?_, up m n⟩
  by_contra h2
  have h3 : n + 1 ≤ m := by omega
  have h4 := P.trans _ _ _ (up _ _ h3) h1
  rw [zpow_add_one] at h4
  apply h'
  apply P.cancel (g := a ^ n)
  rwa [mul_one]

/-- Counting powers of `a`: the integer `N h` is the largest `n` with `a ^ n` at most `h`. -/
theorem exists_count {a : H} (h : le 1 a) (h' : ¬ le a 1) (hI : ∀ z, Iv le a 1 z) :
    ∃ N : H → ℤ, ∀ g n, le (a ^ n) g ↔ n ≤ N g := by
  have h1 : ∀ g, ∃ N : ℤ, ∀ n, le (a ^ n) g ↔ n ≤ N := by
    intro g
    obtain ⟨p, q, hp, hq⟩ := hI g
    rw [mul_one] at hp hq
    obtain ⟨N, hN1, hN2⟩ := Int.exists_greatest_of_bdd (P := fun n : ℤ => le (a ^ n) g)
      ⟨q, fun n hn => (P.zpow_le_iff h h' n q).1 (P.trans _ _ _ hn hq)⟩ ⟨p, hp⟩
    exact ⟨N, fun n => ⟨hN2 n, fun hn => P.trans _ _ _ ((P.zpow_le_iff h h' n N).2 hn) hN1⟩⟩
  choose N hN using h1
  exact ⟨N, hN⟩

theorem step_three {A : Subgroup H} (hA : A.Normal) (hc : Commutes le A) {a : H} (ha : a ∈ A)
    (hpos : le 1 a) (hneg : ¬ le a 1) (hI : ∀ z, Iv le a 1 z)
    (hL : A = ⊤ ∨ ∃ L : Subgroup H, A = ⁅L, L⁆) : HasHom H := by
  obtain ⟨N, hN⟩ := P.exists_count hpos hneg hI
  have zle : ∀ m n : ℤ, le (a ^ m) (a ^ n) ↔ m ≤ n := P.zpow_le_iff hpos hneg
  have Nle : ∀ h, le (a ^ N h) h := fun h => (hN h _).2 (le_refl _)
  have Nlt : ∀ h, le h (a ^ (N h + 1)) := by
    intro h
    refine (P.total _ _).resolve_right (fun h' => ?_)
    have h1 := (hN h _).1 h'
    omega
  have Nmono : ∀ g h, le g h → N g ≤ N h := fun g h hgh =>
    (hN h _).1 (P.trans _ _ _ (Nle g) hgh)
  have hc1 : ∀ b ∈ A, ∀ c ∈ A, le (b * c) (c * b) := by
    intro b hb c hcA
    have h := hc b hb c hcA 1
    rwa [mul_one, mul_one] at h
  have haz : ∀ n : ℤ, a ^ n ∈ A := fun n => A.zpow_mem ha n
  -- `N` is almost additive on `A`
  have A1 : ∀ b ∈ A, ∀ c ∈ A, N b + N c ≤ N (b * c) := by
    intro b hb c hcA
    apply (hN _ _).1
    rw [zpow_add]
    exact P.trans _ _ _ (P.mul _ _ _ (Nle c)) (P.trans _ _ _ (hc1 _ (haz _) _ hcA)
      (P.trans _ _ _ (P.mul _ _ _ (Nle b)) (hc1 _ hcA _ hb)))
  have A2 : ∀ b ∈ A, ∀ c ∈ A, N (b * c) ≤ N b + N c + 1 := by
    intro b hb c hcA
    by_contra h
    have h1 : le (a ^ (N c + 1 + (N b + 1))) (b * c) := (hN _ _).2 (by omega)
    have h2 : le (b * c) (a ^ (N c + 1) * b) :=
      P.trans _ _ _ (P.mul _ _ _ (Nlt c)) (hc1 _ hb _ (haz _))
    rw [zpow_add] at h1
    have h3 := (hN b _).1 (P.cancel (P.trans _ _ _ h1 h2))
    omega
  have N1 : N 1 = 0 := by
    apply le_antisymm
    · apply (zle _ _).1
      rw [zpow_zero]
      exact Nle 1
    · apply (hN _ _).1
      rw [zpow_zero]
      exact P.refl 1
  have slope : ∀ b ∈ A, ∃ t : ℝ, ∀ n : ℕ, (N (b ^ n) : ℝ) ≤ n * t ∧ n * t ≤ N (b ^ n) + 1 := by
    intro b hb
    refine exists_slope (fun n => N (b ^ n)) ?_ (fun m n => ?_) (fun m n => ?_)
    · rw [pow_zero, N1]
    · rw [pow_add]
      exact A1 _ (A.pow_mem hb m) _ (A.pow_mem hb n)
    · rw [pow_add]
      exact A2 _ (A.pow_mem hb m) _ (A.pow_mem hb n)
  choose! t ht using slope
  have tN : ∀ b ∈ A, (N b : ℝ) ≤ t b ∧ t b ≤ N b + 1 := by
    intro b hb
    have h := ht b hb 1
    rwa [pow_one, Nat.cast_one, one_mul] at h
  have powmul : ∀ b ∈ A, ∀ c ∈ A, ∀ n : ℕ,
      le ((b * c) ^ n) (b ^ n * c ^ n) ∧ le (b ^ n * c ^ n) ((b * c) ^ n) := by
    intro b hb c hcA n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, mul_one]
      exact ⟨P.refl 1, P.refl 1⟩
    | succ n ih =>
      have e1 : (b * c) ^ (n + 1) = b * c * (b * c) ^ n := pow_succ' _ _
      have e2 : b * c * (b ^ n * c ^ n) = b * (c * (b ^ n * c ^ n)) := mul_assoc _ _ _
      have e3 : b ^ (n + 1) * c ^ (n + 1) = b * (b ^ n * (c * c ^ n)) := by
        rw [pow_succ', pow_succ', mul_assoc]
      rw [e1, e3]
      constructor
      · refine P.trans _ _ _ (P.mul _ _ _ ih.1) ?_
        rw [e2]
        exact P.mul _ _ _ (hc _ hcA _ (A.pow_mem hb n) _)
      · refine P.trans _ _ _ ?_ (P.mul _ _ _ ih.2)
        rw [e2]
        exact P.mul _ _ _ (hc _ (A.pow_mem hb n) _ hcA _)
  -- so the slope `t` is additive on `A`
  have tadd : ∀ b ∈ A, ∀ c ∈ A, t (b * c) = t b + t c := by
    intro b hb c hcA
    have e : ∀ n : ℕ, N ((b * c) ^ n) = N (b ^ n * c ^ n) := fun n =>
      le_antisymm (Nmono _ _ (powmul b hb c hcA n).1) (Nmono _ _ (powmul b hb c hcA n).2)
    have h1 : t (b * c) - (t b + t c) ≤ 0 := by
      refine nonpos_of_mul_le (C := 2) (fun n => ?_)
      have i1 := (ht _ (A.mul_mem hb hcA) n).2
      have i2 := (ht b hb n).1
      have i3 := (ht c hcA n).1
      have i4 := A2 _ (A.pow_mem hb n) _ (A.pow_mem hcA n)
      rw [← e n] at i4
      have i5 : (N ((b * c) ^ n) : ℝ) ≤ N (b ^ n) + N (c ^ n) + 1 := by exact_mod_cast i4
      have i6 : (n : ℝ) * (t (b * c) - (t b + t c)) = n * t (b * c) - n * t b - n * t c := by ring
      rw [i6]
      linarith
    have h2 : t b + t c - t (b * c) ≤ 0 := by
      refine nonpos_of_mul_le (C := 2) (fun n => ?_)
      have i1 := (ht _ (A.mul_mem hb hcA) n).1
      have i2 := (ht b hb n).2
      have i3 := (ht c hcA n).2
      have i4 := A1 _ (A.pow_mem hb n) _ (A.pow_mem hcA n)
      rw [← e n] at i4
      have i5 : (N (b ^ n) : ℝ) + N (c ^ n) ≤ N ((b * c) ^ n) := by exact_mod_cast i4
      have i6 : (n : ℝ) * (t b + t c - t (b * c)) = n * t b + n * t c - n * t (b * c) := by ring
      rw [i6]
      linarith
    linarith
  have Na : ∀ n : ℕ, N (a ^ n) = n := by
    intro n
    apply le_antisymm
    · apply (zle _ _).1
      rw [zpow_natCast]
      exact Nle _
    · apply (hN _ _).1
      rw [zpow_natCast]
      exact P.refl _
  have ta : t a = 1 := by
    have h1 : t a - 1 ≤ 0 := by
      refine nonpos_of_mul_le (C := 1) (fun n => ?_)
      have i := (ht a ha n).2
      rw [Na n, Int.cast_natCast] at i
      have i6 : (n : ℝ) * (t a - 1) = n * t a - n := by ring
      rw [i6]
      linarith
    have h2 := (ht a ha 1).1
    rw [Na 1, Int.cast_natCast, Nat.cast_one, one_mul] at h2
    linarith
  -- an element of `A` that moves one point down has slope at most zero
  have Z0 : ∀ b ∈ A, ∀ g, le (b * g) g → t b ≤ 0 := by
    intro b hb g hbg
    have h1 : ∀ k : ℕ, le (b ^ k * g) g := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_mul]
        exact P.refl g
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact P.trans _ _ _ (P.mul _ _ _ ih) hbg
    have h2 : le 1 (a ^ (-N g) * g) := by
      rw [zpow_neg]
      apply P.le_inv
      rw [mul_one]
      exact Nle g
    have h3 : le (a ^ (-N g) * g) (a ^ (1 : ℤ)) := by
      have h := P.mul (a ^ (-N g)) _ _ (Nlt g)
      have e : a ^ (-N g) * a ^ (N g + 1) = a ^ (1 : ℤ) := by
        rw [← zpow_add, neg_add_cancel_left]
      rwa [e] at h
    refine nonpos_of_mul_le (C := 2) (fun k => ?_)
    have h4 : le (b ^ k) (b ^ k * (a ^ (-N g) * g)) := by
      have h := P.mul (b ^ k) _ _ h2
      rwa [mul_one] at h
    have h5 : le (b ^ k) (a ^ (1 : ℤ)) :=
      P.trans _ _ _ h4 (P.trans _ _ _ (hc _ (A.pow_mem hb k) _ (haz _) g)
        (P.trans _ _ _ (P.mul _ _ _ (h1 k)) h3))
    have h6 : N (b ^ k) ≤ 1 := (zle _ _).1 (P.trans _ _ _ (Nle _) h5)
    have h7 : (N (b ^ k) : ℝ) ≤ 1 := by exact_mod_cast h6
    have h8 := (ht b hb k).2
    linarith
  have Zup : ∀ b ∈ A, t b ≤ 0 → ∀ g, le (b * g) (a * g) := by
    intro b hb htb g
    refine (P.total _ _).resolve_right (fun h => ?_)
    have h1 : le (b⁻¹ * a * g) g := by
      rw [mul_assoc]
      exact P.inv_le h
    have h2 := Z0 _ (A.mul_mem (A.inv_mem hb) ha) g h1
    rw [tadd _ (A.inv_mem hb) _ ha, additive_inv tadd hb, ta] at h2
    linarith
  have Zlow : ∀ b ∈ A, 0 ≤ t b → ∀ g, le g (a * (b * g)) := by
    intro b hb htb g
    have h := Zup b⁻¹ (A.inv_mem hb) (by rw [additive_inv tadd hb]; linarith) (b * g)
    rwa [inv_mul_cancel_left] at h
  have conjA : ∀ b ∈ A, ∀ h : H, h * b * h⁻¹ ∈ A := fun b hb h => hA.conj_mem b hb h
  have tpos : ∀ b ∈ A, 0 < t b → ∀ h : H, 0 ≤ t (h * b * h⁻¹) := by
    intro b hb htb h
    have h1 : le h⁻¹ (b * h⁻¹) :=
      (P.total _ _).resolve_right (fun h' => absurd (Z0 b hb h⁻¹ h') (not_le.2 htb))
    have h2 := P.mul h _ _ h1
    rw [mul_inv_cancel, ← mul_assoc] at h2
    have h3 : (0 : ℤ) ≤ N (h * b * h⁻¹) := by
      apply (hN _ _).1
      rw [zpow_zero]
      exact h2
    have h4 : (0 : ℝ) ≤ N (h * b * h⁻¹) := by exact_mod_cast h3
    exact le_trans h4 (tN _ (conjA b hb h)).1
  -- conjugation multiplies `t` by a factor
  have scale : ∀ h : H, ∀ b ∈ A, t (h * b * h⁻¹) = t b * t (h * a * h⁻¹) := by
    intro h
    have sadd : ∀ b ∈ A, ∀ c ∈ A, t (h * (b * c) * h⁻¹) = t (h * b * h⁻¹) + t (h * c * h⁻¹) := by
      intro b hb c hcA
      have e : h * (b * c) * h⁻¹ = h * b * h⁻¹ * (h * c * h⁻¹) := by group
      rw [e]
      exact tadd _ (conjA b hb h) _ (conjA c hcA h)
    have sa : 0 ≤ t (h * a * h⁻¹) := tpos a ha (by rw [ta]; exact one_pos) h
    have half : ∀ b ∈ A, t b * t (h * a * h⁻¹) - t (h * b * h⁻¹) ≤ 0 := by
      intro b hb
      refine nonpos_of_mul_le (C := t (h * a * h⁻¹)) (fun n => ?_)
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (m : ℝ) < n * t b ∧ (n : ℝ) * t b - 1 ≤ m := by
        refine ⟨⌈(n : ℝ) * t b⌉ - 1, ?_, ?_⟩
        · have i := Int.ceil_lt_add_one ((n : ℝ) * t b)
          rw [Int.cast_sub, Int.cast_one]
          linarith
        · have i := Int.le_ceil ((n : ℝ) * t b)
          rw [Int.cast_sub, Int.cast_one]
          linarith
      have hx : b ^ n * a ^ (-m) ∈ A := A.mul_mem (A.pow_mem hb n) (haz _)
      have i1 : t (b ^ n * a ^ (-m)) = n * t b - m := by
        rw [tadd _ (A.pow_mem hb n) _ (haz _), additive_pow tadd hb, additive_zpow tadd ha, ta,
          Int.cast_neg]
        ring
      have i2 := tpos _ hx (by rw [i1]; linarith) h
      have i3 : t (h * (b ^ n * a ^ (-m)) * h⁻¹) = n * t (h * b * h⁻¹) - m * t (h * a * h⁻¹) := by
        rw [sadd _ (A.pow_mem hb n) _ (haz _)]
        have j1 := additive_pow (f := fun x => t (h * x * h⁻¹)) sadd hb n
        have j2 := additive_zpow (f := fun x => t (h * x * h⁻¹)) sadd ha (-m)
        change t (h * b ^ n * h⁻¹) = n * t (h * b * h⁻¹) at j1
        change t (h * a ^ (-m) * h⁻¹) = ((-m : ℤ) : ℝ) * t (h * a * h⁻¹) at j2
        rw [j1, j2, Int.cast_neg]
        ring
      rw [i3] at i2
      have i4 := mul_le_mul_of_nonneg_right hm2 sa
      have i5 : (n : ℝ) * (t b * t (h * a * h⁻¹) - t (h * b * h⁻¹)) =
          (n * t b - 1) * t (h * a * h⁻¹) + t (h * a * h⁻¹) - n * t (h * b * h⁻¹) := by ring
      rw [i5]
      linarith
    intro b hb
    have h1 := half b hb
    have h2 := half b⁻¹ (A.inv_mem hb)
    have h3 := additive_inv (f := fun x => t (h * x * h⁻¹)) sadd hb
    change t (h * b⁻¹ * h⁻¹) = -t (h * b * h⁻¹) at h3
    rw [additive_inv tadd hb, h3, neg_mul] at h2
    linarith
  rcases hL with hL | ⟨L, hL⟩
  · -- `A` is everything
    have hall : ∀ g : H, g ∈ A := fun g => by rw [hL]; exact Subgroup.mem_top g
    exact ⟨t, fun g h => tadd g (hall g) h (hall h), a, by rw [ta]; exact one_ne_zero⟩
  have cmul : ∀ g h : H, t (g * h * a * (g * h)⁻¹) = t (g * a * g⁻¹) * t (h * a * h⁻¹) := by
    intro g h
    have e : g * h * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹ := by group
    rw [e]
    exact (scale g _ (conjA a ha h)).trans (mul_comm _ _)
  have c1 : t (1 * a * 1⁻¹) = 1 := by rw [inv_one, mul_one, one_mul, ta]
  have cpos : ∀ h : H, 0 < t (h * a * h⁻¹) := by
    intro h
    refine lt_of_le_of_ne (tpos a ha (by rw [ta]; exact one_pos) h) (fun h0 => ?_)
    have i := cmul h h⁻¹
    rw [mul_inv_cancel, c1, ← h0, zero_mul] at i
    exact one_ne_zero i
  by_cases hone : ∀ h : H, t (h * a * h⁻¹) = 1
  swap
  · -- the factor is not constant, and its logarithm is the additive map
    obtain ⟨h, hh⟩ := not_forall.1 hone
    refine ⟨fun g => Real.log (t (g * a * g⁻¹)), fun g k => ?_, h,
      Real.log_ne_zero_of_pos_of_ne_one (cpos h) hh⟩
    change Real.log (t (g * k * a * (g * k)⁻¹)) =
      Real.log (t (g * a * g⁻¹)) + Real.log (t (k * a * k⁻¹))
    rw [cmul, Real.log_mul (cpos g).ne' (cpos k).ne']
  -- the factor is constant; this is impossible
  exfalso
  have inv : ∀ h : H, ∀ b ∈ A, t (h * b * h⁻¹) = t b := by
    intro h b hb
    rw [scale h b hb, hone, mul_one]
  have shift : ∀ (g : H) (n : ℤ),
      le (a ^ (n - 1) * g) (g * a ^ n) ∧ le (g * a ^ n) (a ^ (n + 1) * g) := by
    intro g n
    have hb : a ^ (-n) * (g * a ^ n * g⁻¹) ∈ A := A.mul_mem (haz _) (conjA _ (haz n) g)
    have tb : t (a ^ (-n) * (g * a ^ n * g⁻¹)) = 0 := by
      rw [tadd _ (haz _) _ (conjA _ (haz n) g), inv g _ (haz n), additive_zpow tadd ha,
        additive_zpow tadd ha, Int.cast_neg]
      ring
    have e : a ^ n * (a ^ (-n) * (g * a ^ n * g⁻¹) * g) = g * a ^ n := by
      rw [zpow_neg, mul_assoc (a ^ n)⁻¹, mul_inv_cancel_left, inv_mul_cancel_right]
    constructor
    · have h := P.mul (a ^ (n - 1)) _ _ (Zlow _ hb (le_of_eq tb.symm) g)
      rwa [← mul_assoc (a ^ (n - 1)) a, ← zpow_add_one, sub_add_cancel, e] at h
    · have h := P.mul (a ^ n) _ _ (Zup _ hb (le_of_eq tb) g)
      rwa [e, ← mul_assoc (a ^ n) a, ← zpow_add_one] at h
  have Nlow : ∀ g h : H, N g + N h - 1 ≤ N (g * h) := by
    intro g h
    apply (hN _ _).1
    have e : N g + N h - 1 = N h - 1 + N g := by ring
    rw [e, zpow_add]
    exact P.trans _ _ _ (P.mul _ _ _ (Nle g))
      (P.trans _ _ _ (shift g (N h)).1 (P.mul _ _ _ (Nle h)))
  have Nupp : ∀ g h : H, N (g * h) ≤ N g + N h + 2 := by
    intro g h
    by_contra hlt
    have h1 : le (a ^ (N h + 1 + 1 + (N g + 1))) (g * h) := (hN _ _).2 (by omega)
    have h2 : le (g * h) (a ^ (N h + 1 + 1) * g) :=
      P.trans _ _ _ (P.mul _ _ _ (Nlt h)) (shift g (N h + 1)).2
    rw [zpow_add _ (N h + 1 + 1)] at h1
    have h3 := (hN g _).1 (P.cancel (P.trans _ _ _ h1 h2))
    omega
  have Ncomm : ∀ u h : H, -5 ≤ N (u * h * u⁻¹ * h⁻¹) ∧ N (u * h * u⁻¹ * h⁻¹) ≤ 4 := by
    intro u h
    have e : u * h * u⁻¹ * h⁻¹ * (h * u) = u * h := by group
    have i1 := Nlow (u * h * u⁻¹ * h⁻¹) (h * u)
    have i2 := Nupp (u * h * u⁻¹ * h⁻¹) (h * u)
    rw [e] at i1 i2
    have i3 := Nlow u h
    have i4 := Nupp u h
    have i5 := Nlow h u
    have i6 := Nupp h u
    constructor <;> omega
  have memA : ∀ g ∈ L, ∀ h ∈ L, g * h * g⁻¹ * h⁻¹ ∈ A := by
    intro g hg h hh
    rw [hL, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator hg hh
  have tcomm : ∀ g ∈ L, ∀ h ∈ L, t (g * h * g⁻¹ * h⁻¹) = 0 := by
    intro g hg h hh
    have e : ∀ n : ℕ, t (g ^ n * h * (g ^ n)⁻¹ * h⁻¹) = n * t (g * h * g⁻¹ * h⁻¹) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, one_mul, inv_one, mul_one, mul_inv_cancel, additive_one tadd,
          Nat.cast_zero, zero_mul]
      | succ n ih =>
        have e1 : g ^ (n + 1) * h * (g ^ (n + 1))⁻¹ * h⁻¹ =
            g * (g ^ n * h * (g ^ n)⁻¹ * h⁻¹) * g⁻¹ * (g * h * g⁻¹ * h⁻¹) := by
          rw [pow_succ']
          group
        have hm := memA _ (L.pow_mem hg n) h hh
        rw [e1, tadd _ (conjA _ hm g) _ (memA g hg h hh), inv g _ hm, ih, Nat.cast_add,
          Nat.cast_one]
        ring
    have h1 : t (g * h * g⁻¹ * h⁻¹) ≤ 0 := by
      refine nonpos_of_mul_le (C := 5) (fun n => ?_)
      rw [← e n]
      have i1 := (tN _ (memA _ (L.pow_mem hg n) h hh)).2
      have i2 : (N (g ^ n * h * (g ^ n)⁻¹ * h⁻¹) : ℝ) ≤ 4 := by
        exact_mod_cast (Ncomm (g ^ n) h).2
      linarith
    have h2 : -t (g * h * g⁻¹ * h⁻¹) ≤ 0 := by
      refine nonpos_of_mul_le (C := 5) (fun n => ?_)
      rw [mul_neg, ← e n]
      have i1 := (tN _ (memA _ (L.pow_mem hg n) h hh)).1
      have i2 : (-5 : ℝ) ≤ N (g ^ n * h * (g ^ n)⁻¹ * h⁻¹) := by
        exact_mod_cast (Ncomm (g ^ n) h).1
      linarith
    linarith
  let K : Subgroup H :=
    { carrier := {b : H | b ∈ A ∧ t b = 0}
      mul_mem' := by
        rintro b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩
        exact ⟨A.mul_mem hb1 hc1, by rw [tadd b hb1 c hc1, hb2, hc2, add_zero]⟩
      one_mem' := ⟨A.one_mem, additive_one tadd⟩
      inv_mem' := by
        rintro b ⟨hb1, hb2⟩
        exact ⟨A.inv_mem hb1, by rw [additive_inv tadd hb1, hb2, neg_zero]⟩ }
  have hK : ⁅L, L⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro g hg h hh
    rw [commutatorElement_def]
    change g * h * g⁻¹ * h⁻¹ ∈ A ∧ t (g * h * g⁻¹ * h⁻¹) = 0
    exact ⟨memA g hg h hh, tcomm g hg h hh⟩
  have haK : a ∈ A ∧ t a = 0 := hK (by rw [← hL]; exact ha)
  have h0 : t a = 0 := haK.2
  rw [ta] at h0
  exact one_ne_zero h0

theorem triv_pow {a : H} (h : Triv le a) (k : ℕ) : Triv le (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨P.refl 1, P.refl 1⟩
  | succ k ih =>
    have h1 := P.mul (a ^ k) _ _ h.1
    have h2 := P.mul (a ^ k) _ _ h.2
    rw [mul_one] at h1 h2
    rw [pow_succ]
    exact ⟨P.trans _ _ _ h1 ih.1, P.trans _ _ _ ih.2 h2⟩

theorem triv_inv {a : H} (h : Triv le a) : Triv le a⁻¹ := by
  have h1 := P.mul a⁻¹ _ _ h.1
  have h2 := P.mul a⁻¹ _ _ h.2
  rw [inv_mul_cancel, mul_one] at h1 h2
  exact ⟨h2, h1⟩

theorem triv_zpow {a : H} (h : Triv le a) (n : ℤ) : Triv le (a ^ n) := by
  obtain ⟨k, hk | hk⟩ := n.eq_nat_or_neg
  · rw [hk, zpow_natCast]
    exact P.triv_pow h k
  · rw [hk, zpow_neg, zpow_natCast]
    exact P.triv_inv (P.triv_pow h k)

theorem commutes_of_triv {d : ℕ} (htr : ∀ k ∈ der (⊤ : Subgroup H) (d + 1), Triv le k) :
    Commutes le (der (⊤ : Subgroup H) d) := by
  intro b hb c hc y
  have hk : ⁅b⁻¹, c⁻¹⁆ ∈ der (⊤ : Subgroup H) (d + 1) :=
    Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hb) (Subgroup.inv_mem _ hc)
  have hk' := (der_normal (⊤ : Subgroup H) (d + 1)).conj_mem _ hk y⁻¹
  have h1 := P.mul c _ _ (P.mul b _ _ (P.mul y _ _ (htr _ hk').1))
  have e : c * (b * (y * (y⁻¹ * ⁅b⁻¹, c⁻¹⁆ * y⁻¹⁻¹))) = b * (c * y) := by
    rw [commutatorElement_def]
    group
  rwa [e, mul_one] at h1

end LeftPreorder

/-- A finitely generated group with a nontrivial total left-invariant preorder, for
which some term of the derived series is trivial, has a nonzero additive map to the reals. -/
theorem hasHom_of_preorder {S : Set H} (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) (d : ℕ) :
    ∀ le : H → H → Prop, LeftPreorder le → (∃ h, ¬ Triv le h) →
      (∀ k ∈ der (⊤ : Subgroup H) d, Triv le k) → HasHom H := by
  induction d with
  | zero =>
    rintro le _ ⟨h, hh⟩ htr
    exact absurd (htr h (Subgroup.mem_top h)) hh
  | succ d ih =>
    intro le P hnt htr
    have hA : (der (⊤ : Subgroup H) d).Normal := der_normal (⊤ : Subgroup H) d
    have hc : Commutes le (der (⊤ : Subgroup H) d) := P.commutes_of_triv htr
    by_cases h1 : ∃ h, ¬ Triv (fun g h : H => ∃ a ∈ der (⊤ : Subgroup H) d, le g (a * h)) h
    · exact ih _ (P.step_one hA) h1 (fun k hk => LeftPreorder.step_one_triv P hk)
    have hall : ∀ h, Triv (fun g h : H => ∃ a ∈ der (⊤ : Subgroup H) d, le g (a * h)) h :=
      fun h => Classical.byContradiction (fun h' => h1 ⟨h, h'⟩)
    have hub : ∀ z, ∃ b ∈ der (⊤ : Subgroup H) d, Iv le b 1 z := by
      intro z
      rcases P.total 1 z with hz | hz
      · obtain ⟨a, ha, h2⟩ := (hall z).1
        exact ⟨a, ha, 0, 1, by rw [zpow_zero, mul_one]; exact hz, by rw [zpow_one]; exact h2⟩
      · obtain ⟨a, ha, h2⟩ := (hall z).2
        exact ⟨a, ha, -1, 0, by rw [zpow_neg_one]; exact P.inv_le h2,
          by rw [zpow_zero, mul_one]; exact hz⟩
    by_cases h2 : ∃ c ∈ der (⊤ : Subgroup H) d, ∀ z, Iv le c 1 z
    swap
    · obtain ⟨U, hU⟩ := P.exists_ultrafilter hc hub
      exact ih _ (P.step_two hA hc hU) (P.step_two_nontrivial hU hS hcl h2)
        (fun k hk => P.step_two_triv hc hU hk)
    obtain ⟨c, hcA, hcI⟩ := h2
    obtain ⟨a, ha, hpos, hI⟩ : ∃ a ∈ der (⊤ : Subgroup H) d, le 1 a ∧ ∀ z, Iv le a 1 z := by
      rcases P.total 1 c with h3 | h3
      · exact ⟨c, hcA, h3, hcI⟩
      · refine ⟨c⁻¹, (der (⊤ : Subgroup H) d).inv_mem hcA, ?_, fun z => ?_⟩
        · have h4 := P.mul c⁻¹ _ _ h3
          rwa [inv_mul_cancel, mul_one] at h4
        · obtain ⟨m, n, h4, h5⟩ := hcI z
          exact ⟨-m, -n, by rw [inv_zpow', neg_neg]; exact h4,
            by rw [inv_zpow', neg_neg]; exact h5⟩
    refine P.step_three hA hc ha hpos (fun hneg => ?_) hI (der_cases H d)
    obtain ⟨h, hh⟩ := hnt
    obtain ⟨m, n, h4, h5⟩ := hI h
    rw [mul_one] at h4 h5
    exact hh ⟨P.trans _ _ _ h5 (P.triv_zpow ⟨hneg, hpos⟩ n).1,
      P.trans _ _ _ (P.triv_zpow ⟨hneg, hpos⟩ m).2 h4⟩

end Kourovka1731

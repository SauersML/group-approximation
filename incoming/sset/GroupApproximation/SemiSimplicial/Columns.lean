import GroupApproximation.SemiSimplicial.Cochains
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two

/-!
# Complexes over a partially ordered set, and cochains on its nerve

Let `P` be a partially ordered set with a finite complex over each element, everything modulo 2,
and with maps along the order. A cochain `x` on the strictly increasing chains `t` of `P` may be
regarded as an element of the total complex: it is `x t` on every element of dimension 0 over `t 0`.
If all these complexes have the cohomology of a point, then a cochain that becomes a coboundary in
the total complex is a coboundary already on the chains (`Columns.exists_eq_sum_of_total`).

This is the standard comparison of a double complex that has exact columns with its first row, here
with explicit elements. All dimensions are treated at once: if `u` is the element whose coboundary
is `x`, then `u k = faces (v (k - 1)) + d (v k) + y k` for some `v` and some `y`, where `y k` is
constant over each chain, and `x (k + 1)` is the coboundary of `y k`.
-/

set_option autoImplicit false

namespace Simpson

/-- Finite complexes modulo 2 over the elements of `P`, given by a basis `B p` and by matrices: `d`
for the boundary and `F p r` for the map from `p` to `r`. The maps are compatible with the boundary,
with the augmentation and with composition; nothing is said about `F p p`. In `acyclic` constant
functions on the elements of dimension 0 count as coboundaries. -/
structure Columns (P : Type*) [PartialOrder P] where
  B : P → Type
  [fin : ∀ p, Fintype (B p)]
  dim : ∀ {p : P}, B p → ℕ
  d : ∀ {p : P}, B p → B p → ZMod 2
  F : ∀ p r : P, B p → B r → ZMod 2
  d_dim : ∀ {p : P} {b a : B p}, d b a ≠ 0 → dim a + 1 = dim b
  F_dim : ∀ {p r : P} {b : B p} {a : B r}, p < r → F p r b a ≠ 0 → dim a = dim b
  chain : ∀ {p r : P}, p < r → ∀ (b : B p) (c : B r),
    ∑ a, F p r b a * d a c = ∑ a, d b a * F p r a c
  aug : ∀ {p r : P}, p < r → ∀ b : B p, dim b = 0 → ∑ a, F p r b a = 1
  comp : ∀ {p r s : P}, p < r → r < s → ∀ (b : B p) (c : B s),
    ∑ a, F p r b a * F r s a c = F p s b c
  point : ∀ p : P, ∃ b : B p, dim b = 0
  acyclic : ∀ (p : P) (c : B p → ZMod 2), (∀ e, ∑ b, d e b * c b = 0) →
    ∃ (w : B p → ZMod 2) (y : ZMod 2), ∀ b, c b = ∑ a, d b a * w a + if dim b = 0 then y else 0

attribute [instance] Columns.fin

namespace Columns

/-! ## Finite sums modulo 2 -/

theorem mul_sum_mul {α β : Type*} [Fintype α] [Fintype β] (m : α → ZMod 2) (n : α → β → ZMod 2)
    (w : β → ZMod 2) : ∑ a, m a * ∑ c, n a c * w c = ∑ c, (∑ a, m a * n a c) * w c := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem sum_ite_zero {α : Type*} [Fintype α] (C : Prop) [Decidable C] (f : α → ZMod 2) :
    ∑ i, (if C then f i else 0) = if C then ∑ i, f i else 0 := by
  by_cases h : C
  · simp only [if_pos h]
  · simp only [if_neg h, Finset.sum_const_zero]

theorem mul_ite_of {C C' : Prop} [Decidable C] [Decidable C'] {r a : ZMod 2}
    (h : r ≠ 0 → (C ↔ C')) : r * (if C then a else 0) = if C' then r * a else 0 := by
  by_cases hr : r = 0
  · rw [hr, zero_mul, zero_mul, ite_self]
  · rw [mul_ite, mul_zero]
    exact if_congr (h hr) rfl rfl

theorem sign_smul {A : Type*} [AddCommGroup A] (h : ∀ x : A, -x = x) (n : ℕ) (x : A) :
    (-1 : ℤ) ^ n • x = x := by
  rcases neg_one_pow_eq_or ℤ n with e | e
  · rw [e, one_smul]
  · rw [e, neg_smul, one_smul, h]

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < p
  · have h' : i.val < p.val := h
    rw [Fin.succAbove_of_castSucc_lt p i h]
    exact (if_pos h').symm
  · have h' : ¬ i.val < p.val := h
    rw [Fin.succAbove_of_le_castSucc p i (not_lt.1 h)]
    exact (if_neg h').symm

theorem succAbove_comm {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (x : Fin n) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  have h' : i.val ≤ j.val := h
  refine Fin.ext ?_
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

variable {P : Type*}

/-- Leaving out two elements of a chain, in both orders. -/
theorem sum_sum_succAbove {k : ℕ} (h : (Fin (k + 1) → P) → ZMod 2) (t : Fin (k + 3) → P) :
    ∑ j : Fin (k + 3), ∑ i : Fin (k + 2), h ((t ∘ j.succAbove) ∘ i.succAbove) = 0 := by
  refine Eq.trans ?_ (SSSet.alternating_sum_eq_zero
    (fun (j : Fin (k + 3)) (i : Fin (k + 2)) => h ((t ∘ j.succAbove) ∘ i.succAbove))
    fun i j hij => congrArg h (funext fun x => congrArg t (succAbove_comm hij x)))
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact ((sign_smul (A := ZMod 2) ZMod.neg_eq_self_mod_two _ _).trans
    (sign_smul (A := ZMod 2) ZMod.neg_eq_self_mod_two _ _)).symm

/-! ## Cochains with values in the complexes -/

variable [PartialOrder P] (K : Columns P)

/-- Cochains on the chains `t 0 < ... < t k` with values over `t 0`. The value `v t p b` matters
only for `p = t 0`; the freedom in `p` avoids transport between equal elements of `P`. -/
abbrev Cochain (k : ℕ) : Type _ := (Fin (k + 1) → P) → ∀ p : P, K.B p → ZMod 2

open Classical in
/-- The value of `v` on the chain `s`, pulled back to an element `p` that is not above `s 0`. -/
noncomputable def val {k : ℕ} (v : K.Cochain k) (s : Fin (k + 1) → P) (p : P) (b : K.B p) :
    ZMod 2 :=
  if s 0 = p then v s p b else ∑ a, K.F p (s 0) b a * v s (s 0) a

/-- The part of the coboundary that comes from the faces of the chains. -/
noncomputable def faces {k : ℕ} (v : K.Cochain k) : K.Cochain (k + 1) :=
  fun t p b => ∑ i : Fin (k + 2), K.val v (t ∘ i.succAbove) p b

variable {K} {k : ℕ}

theorem val_eq (v : K.Cochain k) {s : Fin (k + 1) → P} {p : P} (h : s 0 = p) (b : K.B p) :
    K.val v s p b = v s p b := if_pos h

theorem val_self (v : K.Cochain k) (s : Fin (k + 1) → P) (b : K.B (s 0)) :
    K.val v s (s 0) b = v s (s 0) b := if_pos rfl

theorem val_ne (v : K.Cochain k) {s : Fin (k + 1) → P} {p : P} (h : s 0 ≠ p) (b : K.B p) :
    K.val v s p b = ∑ a, K.F p (s 0) b a * v s (s 0) a := if_neg h

theorem sum_F_val (v : K.Cochain k) {s : Fin (k + 1) → P} {p q : P} (h : p < q) (hq : q ≤ s 0)
    (b : K.B p) : ∑ a, K.F p q b a * K.val v s q a = K.val v s p b := by
  rw [val_ne v (h.trans_le hq).ne' b]
  by_cases hs : s 0 = q
  · subst hs
    simp only [val_self]
  · simp only [val_ne v hs]
    rw [mul_sum_mul]
    exact Finset.sum_congr rfl fun c _ => by
      rw [K.comp h (lt_of_le_of_ne hq (Ne.symm hs)) b c]

theorem val_faces (v : K.Cochain k) {s : Fin (k + 2) → P} (hs : StrictMono s) {p : P}
    (hp : p ≤ s 0) (b : K.B p) :
    K.val (K.faces v) s p b = ∑ i : Fin (k + 2), K.val v (s ∘ i.succAbove) p b := by
  by_cases h : s 0 = p
  · exact val_eq (K.faces v) h b
  · have hp' : p < s 0 := lt_of_le_of_ne hp (Ne.symm h)
    rw [val_ne (K.faces v) h b]
    simp only [faces, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      sum_F_val v hp' (hs.monotone (Fin.zero_le (i.succAbove 0))) b

theorem faces_faces (v : K.Cochain k) {t : Fin (k + 3) → P} (ht : StrictMono t) {p : P}
    (hp : p ≤ t 0) (b : K.B p) : K.faces (K.faces v) t p b = 0 := by
  change ∑ i : Fin (k + 3), K.val (K.faces v) (t ∘ i.succAbove) p b = 0
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_sum_succAbove (fun s => K.val v s p b) t)
  exact val_faces v (ht.comp (Fin.strictMono_succAbove i))
    (hp.trans (ht.monotone (Fin.zero_le (i.succAbove 0)))) b

theorem faces_zero (t : Fin (k + 2) → P) (p : P) (b : K.B p) :
    K.faces (0 : K.Cochain k) t p b = 0 := by
  change ∑ i : Fin (k + 2), K.val (0 : K.Cochain k) (t ∘ i.succAbove) p b = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : (t ∘ i.succAbove) 0 = p
  · exact val_eq (0 : K.Cochain k) h b
  · exact (val_ne (0 : K.Cochain k) h b).trans (Finset.sum_eq_zero fun a _ => mul_zero _)

/-- The faces of a cochain, written out. -/
theorem faces_eq (v : K.Cochain k) {t : Fin (k + 2) → P} (ht : StrictMono t) (b : K.B (t 0)) :
    K.faces v t (t 0) b = ∑ i : Fin (k + 1), v (t ∘ i.succ.succAbove) (t 0) b +
      ∑ a, K.F (t 0) (t 1) b a * v (t ∘ Fin.succ) (t 1) a := by
  have h : (t ∘ (0 : Fin (k + 2)).succAbove) 0 ≠ t 0 := (ht (Fin.succ_pos 0)).ne'
  change ∑ i : Fin (k + 2), K.val v (t ∘ i.succAbove) (t 0) b = _
  rw [Fin.sum_univ_succ, add_comm, val_ne v h b]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  exact val_eq v (congrArg t (Fin.succ_succAbove_zero i)) b

/-! ## A sum of a cochain, a boundary and a constant -/

theorem sum_d_eq_zero {p : P} {b : K.B p} (hb : K.dim b = 0) (c : K.B p → ZMod 2) :
    ∑ a, K.d b a * c a = 0 :=
  Finset.sum_eq_zero fun a _ => by
    have h : K.d b a = 0 := by
      by_contra h
      have := K.d_dim h
      omega
    rw [h, zero_mul]

theorem val_split {u g w : K.Cochain k} {y : (Fin (k + 1) → P) → ZMod 2} {s : Fin (k + 1) → P}
    (h : ∀ b : K.B (s 0), u s (s 0) b =
      g s (s 0) b + ∑ a, K.d b a * w s (s 0) a + if K.dim b = 0 then y s else 0)
    {p : P} (hp : p ≤ s 0) (b : K.B p) :
    K.val u s p b =
      K.val g s p b + ∑ a, K.d b a * K.val w s p a + if K.dim b = 0 then y s else 0 := by
  by_cases hs : s 0 = p
  · subst hs
    simp only [val_self]
    exact h b
  · have hp' : p < s 0 := lt_of_le_of_ne hp (Ne.symm hs)
    simp only [val_ne _ hs, h, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [mul_sum_mul, mul_sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [K.chain hp' b c]
    · have e : ∀ a, K.F p (s 0) b a * (if K.dim a = 0 then y s else 0) =
          if K.dim b = 0 then K.F p (s 0) b a * y s else 0 := fun a =>
        mul_ite_of fun h' => by rw [K.F_dim hp' h']
      rw [Finset.sum_congr rfl fun a _ => e a, sum_ite_zero]
      by_cases hb : K.dim b = 0
      · rw [if_pos hb, if_pos hb, ← Finset.sum_mul, K.aug hp' b hb, one_mul]
      · rw [if_neg hb, if_neg hb]

theorem faces_split {u g w : K.Cochain k} {y : (Fin (k + 1) → P) → ZMod 2}
    (h : ∀ s : Fin (k + 1) → P, StrictMono s → ∀ b : K.B (s 0), u s (s 0) b =
      g s (s 0) b + ∑ a, K.d b a * w s (s 0) a + if K.dim b = 0 then y s else 0)
    {t : Fin (k + 2) → P} (ht : StrictMono t) {p : P} (hp : p ≤ t 0) (b : K.B p) :
    K.faces u t p b = K.faces g t p b + ∑ a, K.d b a * K.faces w t p a +
      if K.dim b = 0 then ∑ i : Fin (k + 2), y (t ∘ i.succAbove) else 0 := by
  have e : ∀ i : Fin (k + 2), K.val u (t ∘ i.succAbove) p b =
      K.val g (t ∘ i.succAbove) p b + ∑ a, K.d b a * K.val w (t ∘ i.succAbove) p a +
        if K.dim b = 0 then y (t ∘ i.succAbove) else 0 := fun i =>
    val_split (h _ (ht.comp (Fin.strictMono_succAbove i)))
      (hp.trans (ht.monotone (Fin.zero_le (i.succAbove 0)))) b
  simp only [faces, e, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl Finset.sum_comm) (sum_ite_zero _ _)

/-- If `u + g` is a cocycle over each chain and the faces of `g` vanish, then the faces of `u` are a
boundary and a constant. Here the complexes have to be acyclic. -/
theorem exists_faces_eq {u g : K.Cochain k}
    (hg : ∀ t : Fin (k + 2) → P, StrictMono t → ∀ b : K.B (t 0), K.faces g t (t 0) b = 0)
    (hc : ∀ s : Fin (k + 1) → P, StrictMono s → ∀ e : K.B (s 0),
      ∑ b, K.d e b * (u s (s 0) b + g s (s 0) b) = 0) :
    ∃ (w : K.Cochain k) (y : (Fin (k + 1) → P) → ZMod 2), ∀ t : Fin (k + 2) → P, StrictMono t →
      ∀ b : K.B (t 0), K.faces u t (t 0) b = ∑ a, K.d b a * K.faces w t (t 0) a +
        if K.dim b = 0 then ∑ i : Fin (k + 2), y (t ∘ i.succAbove) else 0 := by
  have ex : ∀ (p : P) (c : K.B p → ZMod 2), ∃ (w : K.B p → ZMod 2) (y : ZMod 2),
      (∀ e, ∑ b, K.d e b * c b = 0) →
        ∀ b, c b = ∑ a, K.d b a * w a + if K.dim b = 0 then y else 0 := by
    intro p c
    by_cases h : ∀ e, ∑ b, K.d e b * c b = 0
    · obtain ⟨w, y, h'⟩ := K.acyclic p c h
      exact ⟨w, y, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose W Y hWY using ex
  have h : ∀ s : Fin (k + 1) → P, StrictMono s → ∀ b : K.B (s 0), u s (s 0) b =
      g s (s 0) b + ∑ a, K.d b a * W (s 0) (fun b => u s (s 0) b + g s (s 0) b) a +
        if K.dim b = 0 then Y (s 0) (fun b => u s (s 0) b + g s (s 0) b) else 0 := by
    intro s hs b
    have e : u s (s 0) b + g s (s 0) b = _ :=
      hWY (s 0) (fun b => u s (s 0) b + g s (s 0) b) (hc s hs) b
    rw [add_assoc, ← e, add_left_comm, CharTwo.add_self_eq_zero (g s (s 0) b), add_zero]
  refine ⟨fun s p => W p fun b => u s p b + g s p b,
    fun s => Y (s 0) fun b => u s (s 0) b + g s (s 0) b, fun t ht b => ?_⟩
  refine (faces_split (g := g) (w := fun s p => W p fun b => u s p b + g s p b)
    (y := fun s => Y (s 0) fun b => u s (s 0) b + g s (s 0) b) h ht le_rfl b).trans ?_
  rw [hg t ht b, zero_add]

/-! ## The comparison -/

/-- The comparison for all dimensions at once. -/
theorem exists_eq_sum (x : ∀ k, (Fin (k + 1) → P) → ZMod 2) (u : ∀ k, K.Cochain k)
    (h₀ : ∀ (t : Fin 1 → P) (b : K.B (t 0)),
      (if K.dim b = 0 then x 0 t else 0) = ∑ a, K.d b a * u 0 t (t 0) a)
    (h₁ : ∀ (k : ℕ) (t : Fin (k + 2) → P), StrictMono t → ∀ b : K.B (t 0),
      (if K.dim b = 0 then x (k + 1) t else 0) =
        ∑ a, K.d b a * u (k + 1) t (t 0) a + K.faces (u k) t (t 0) b) (k : ℕ) :
    ∃ y : (Fin (k + 1) → P) → ZMod 2, ∀ t : Fin (k + 2) → P, StrictMono t →
      x (k + 1) t = ∑ i : Fin (k + 2), y (t ∘ i.succAbove) := by
  have key : ∀ k : ℕ, ∃ (w : K.Cochain k) (y : (Fin (k + 1) → P) → ZMod 2),
      ∀ t : Fin (k + 2) → P, StrictMono t → ∀ b : K.B (t 0),
        K.faces (u k) t (t 0) b = ∑ a, K.d b a * K.faces w t (t 0) a +
          if K.dim b = 0 then ∑ i : Fin (k + 2), y (t ∘ i.succAbove) else 0 := by
    intro k
    induction k with
    | zero =>
      refine exists_faces_eq (g := 0) (fun t _ b => faces_zero t (t 0) b) fun s _ e => ?_
      by_cases he : K.dim e = 0
      · exact sum_d_eq_zero he _
      · have e₀ := h₀ s e
        rw [if_neg he] at e₀
        refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) e₀.symm
        exact congrArg (K.d e b * ·) (add_zero _)
    | succ k ih =>
      obtain ⟨v, y, h⟩ := ih
      refine exists_faces_eq (g := K.faces v) (fun t ht b => faces_faces v ht le_rfl b)
        fun s hs e => ?_
      by_cases he : K.dim e = 0
      · exact sum_d_eq_zero he _
      · have e₁ := h₁ k s hs e
        rw [h s hs e] at e₁
        simp only [if_neg he, add_zero] at e₁
        simp only [mul_add, Finset.sum_add_distrib]
        exact e₁.symm
  obtain ⟨v, y, h⟩ := key k
  refine ⟨y, fun t ht => ?_⟩
  obtain ⟨b, hb⟩ := K.point (t 0)
  have e := h₁ k t ht b
  rw [h t ht b] at e
  simpa only [if_pos hb, sum_d_eq_zero hb, zero_add] using e

/-- A cochain `x` of degree `m + 1` on the strictly increasing chains of `P` that is a coboundary in
the total complex, namely that of `u`, is a coboundary on the chains. The two hypotheses are the
equations of the total complex in degree `m + 1`, for chains of one element and for longer ones. -/
theorem exists_eq_sum_of_total (m : ℕ) (x : ∀ k, (Fin (k + 1) → P) → ZMod 2)
    (u : ∀ k, K.Cochain k)
    (h₀ : ∀ (t : Fin 1 → P) (b : K.B (t 0)), K.dim b = m + 1 →
      (if K.dim b = 0 then x 0 t else 0) = ∑ a, K.d b a * u 0 t (t 0) a)
    (h₁ : ∀ (k : ℕ) (t : Fin (k + 2) → P), StrictMono t → ∀ b : K.B (t 0),
      k + 1 + K.dim b = m + 1 → (if K.dim b = 0 then x (k + 1) t else 0) =
        ∑ a, K.d b a * u (k + 1) t (t 0) a +
        ∑ i : Fin (k + 1), u k (t ∘ i.succ.succAbove) (t 0) b +
        ∑ a, K.F (t 0) (t 1) b a * u k (t ∘ Fin.succ) (t 1) a) :
    ∃ w : (Fin (m + 1) → P) → ZMod 2, ∀ t : Fin (m + 2) → P, StrictMono t →
      x (m + 1) t = ∑ i : Fin (m + 2), w (t ∘ i.succAbove) := by
  suffices H : ∃ w : (Fin (m + 1) → P) → ZMod 2, ∀ t : Fin (m + 2) → P, StrictMono t →
      (if m + 1 = m + 1 then x (m + 1) t else 0) = ∑ i : Fin (m + 2), w (t ∘ i.succAbove) by
    obtain ⟨w, hw⟩ := H
    exact ⟨w, fun t ht => (if_pos (rfl : m + 1 = m + 1)).symm.trans (hw t ht)⟩
  refine exists_eq_sum (K := K) (fun k t => if k = m + 1 then x k t else 0)
    (fun k t p b => if k + K.dim b = m then u k t p b else 0) (fun t b => ?_)
    (fun k t ht b => ?_) m
  · change (if K.dim b = 0 then (if 0 = m + 1 then x 0 t else 0) else 0) =
      ∑ a, K.d b a * (if 0 + K.dim a = m then u 0 t (t 0) a else 0)
    have hm : ¬ 0 = m + 1 := by omega
    have e : ∀ a, K.d b a * (if 0 + K.dim a = m then u 0 t (t 0) a else 0) =
        if K.dim b = m + 1 then K.d b a * u 0 t (t 0) a else 0 := fun a =>
      mul_ite_of fun ha => by
        have := K.d_dim ha
        omega
    rw [if_neg hm, ite_self, Finset.sum_congr rfl fun a _ => e a, sum_ite_zero]
    by_cases hb : K.dim b = m + 1
    · have hb' : ¬ K.dim b = 0 := by omega
      have h := h₀ t b hb
      rw [if_neg hb'] at h
      rw [if_pos hb]
      exact h
    · rw [if_neg hb]
  · change (if K.dim b = 0 then (if k + 1 = m + 1 then x (k + 1) t else 0) else 0) =
      ∑ a, K.d b a * (if k + 1 + K.dim a = m then u (k + 1) t (t 0) a else 0) +
        K.faces (fun t p b => if k + K.dim b = m then u k t p b else 0) t (t 0) b
    have h01 : t 0 < t 1 := ht (Fin.succ_pos 0)
    have e₁ : ∀ a, K.d b a * (if k + 1 + K.dim a = m then u (k + 1) t (t 0) a else 0) =
        if k + 1 + K.dim b = m + 1 then K.d b a * u (k + 1) t (t 0) a else 0 := fun a =>
      mul_ite_of fun ha => by
        have := K.d_dim ha
        omega
    have e₂ : ∀ i : Fin (k + 1),
        (if k + K.dim b = m then u k (t ∘ i.succ.succAbove) (t 0) b else 0) =
          if k + 1 + K.dim b = m + 1 then u k (t ∘ i.succ.succAbove) (t 0) b else 0 := fun i =>
      if_congr (by omega) rfl rfl
    have e₃ : ∀ a, K.F (t 0) (t 1) b a *
        (if k + K.dim a = m then u k (t ∘ Fin.succ) (t 1) a else 0) =
          if k + 1 + K.dim b = m + 1 then K.F (t 0) (t 1) b a * u k (t ∘ Fin.succ) (t 1) a
          else 0 := fun a =>
      mul_ite_of fun ha => by
        have := K.F_dim h01 ha
        omega
    rw [faces_eq _ ht b, ← add_assoc]
    simp only [e₁, e₂, e₃, sum_ite_zero]
    by_cases hb : k + 1 + K.dim b = m + 1
    · simp only [if_pos hb]
      refine Eq.trans ?_ (h₁ k t ht b hb)
      by_cases h : K.dim b = 0
      · have hk : k + 1 = m + 1 := by omega
        rw [if_pos h, if_pos h, if_pos hk]
      · rw [if_neg h, if_neg h]
    · simp only [if_neg hb, add_zero]
      by_cases h : K.dim b = 0
      · have hk : ¬ k + 1 = m + 1 := by omega
        rw [if_pos h, if_neg hk]
      · rw [if_neg h]

end Columns

end Simpson

import GroupApproximation.TwoTapes.CovSet
import GroupApproximation.TwoTapes.Labels.Honest
import Mathlib.Topology.Sion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The game of the labels, and a list that no list beats

Every member `u` of a list has a label `j(u)`, an integer from `-7` to `L`.  Here the labels are the numbers `0, …, M` with
`M = L + 7`: the number `a` stands for the label `a - 7`, and its weight is `2 ^ (a - 7) = 2 ^ a / 128`.

A list is *quiet* if it is full, symmetric with its labels, honest, and has energy at most `α`.  Two players hold quiet
lists `X` and `Z`.  A pair `v ∈ X`, `u ∈ Z` is drawn with probability `|(σ u) v|²`, and the higher label wins.
`duel` is what `Z` gains on average.

* `forms l Z a` is the covariance of the members with the label `a`.  A list matters only through these forms:
  `quiet_iff` and `duel_eq`;
* `duelC_swap`: the game is fair;
* `quietSet_convex`, `quietSet_compact`, `quietSet_nonempty`: the forms of the quiet lists;
* `exists_unbeaten_list`: by the minimax theorem of von Neumann and Sion, some quiet list is beaten by no quiet list.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-! ### Labels -/

/-- The weight `2 ^ j` of the label `j = a - 7`. -/
def weight (a : Fin (M + 1)) : ℝ := 2 ^ (a : ℕ) / 128

theorem weight_nonneg (a : Fin (M + 1)) : 0 ≤ weight a := by
  unfold weight
  positivity

/-- What the label `b` gains against the label `a`: the higher label wins. -/
def win (a b : Fin (M + 1)) : ℝ := if a < b then 1 else if b < a then -1 else 0

theorem win_swap (a b : Fin (M + 1)) : win b a = -win a b := by
  unfold win
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h, if_neg h.asymm, if_pos h]
  · subst h
    rw [if_neg (lt_irrefl a), if_neg (lt_irrefl a), neg_zero]
  · rw [if_pos h, if_neg h.asymm, if_pos h, neg_neg]

theorem abs_win_le (a b : Fin (M + 1)) : |win a b| ≤ 1 := by
  unfold win
  split_ifs <;> norm_num

section Pick

variable {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']

/-- The members with the label `a`; the other members are replaced by `0`. -/
def pick (l : ι → Λ) (a : Λ) (Z : ι → Mat d) (i : ι) : Mat d := if l i = a then Z i else 0

theorem pick_self {l : ι → Λ} {a : Λ} {Z : ι → Mat d} {i : ι} (h : l i = a) :
    pick l a Z i = Z i := if_pos h

theorem pick_ne {l : ι → Λ} {a : Λ} {Z : ι → Mat d} {i : ι} (h : l i ≠ a) :
    pick l a Z i = 0 := if_neg h

theorem ladj_pick (l : ι → Λ) (a : Λ) (Z : ι → Mat d) : ladj (pick l a Z) = pick l a (ladj Z) := by
  funext i
  by_cases h : l i = a
  · rw [pick_self h]
    show (pick l a Z i)ᴴ = (Z i)ᴴ
    rw [pick_self h]
  · rw [pick_ne h]
    show (pick l a Z i)ᴴ = 0
    rw [pick_ne h, conjTranspose_zero]

/-- In a product, each pair of labels picks its members in the two factors. -/
theorem pick_lmul (l : ι → Λ) (l' : κ → Λ') (c : Λ × Λ') (X : ι → Mat d) (Y : κ → Mat d) :
    pick (Prod.map l l') c (lmul X Y) = lmul (pick l c.1 X) (pick l' c.2 Y) := by
  funext p
  by_cases h : Prod.map l l' p = c
  · have h1 : l p.1 = c.1 := congrArg Prod.fst h
    have h2 : l' p.2 = c.2 := congrArg Prod.snd h
    rw [pick_self h]
    show X p.1 * Y p.2 = pick l c.1 X p.1 * pick l' c.2 Y p.2
    rw [pick_self h1, pick_self h2]
  · rw [pick_ne h]
    show 0 = pick l c.1 X p.1 * pick l' c.2 Y p.2
    by_cases h1 : l p.1 = c.1
    · have h2 : l' p.2 ≠ c.2 := fun h2 => h (Prod.ext h1 h2)
      rw [pick_ne h2, Matrix.mul_zero]
    · rw [pick_ne h1, Matrix.zero_mul]

/-- A sum over the members of a list is a sum over the labels, and over the members with each label. -/
theorem sum_pick [Fintype Λ] (l : ι → Λ) (Z : ι → Mat d) {f : Mat d → ℝ} (h0 : f 0 = 0) (g : Λ → ℝ) :
    ∑ a, g a * ∑ i, f (pick l a Z i) = ∑ i, g (l i) * f (Z i) := by
  calc ∑ a, g a * ∑ i, f (pick l a Z i) = ∑ a, ∑ i, g a * f (pick l a Z i) :=
        Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ a, g a * f (pick l a Z i) := Finset.sum_comm
    _ = ∑ i, g (l i) * f (Z i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (l i)]
        · rw [pick_self rfl]
        · intro a _ ha
          rw [pick_ne ha.symm, h0, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h

theorem sum_cov_pick [Fintype Λ] (l : ι → Λ) (Z : ι → Mat d) : ∑ a, cov (pick l a Z) = cov Z := by
  ext p q
  rw [Matrix.sum_apply]
  show ∑ a, ∑ i, pick l a Z i p.1 p.2 * star (pick l a Z i q.1 q.2) = ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (l i)]
  · rw [pick_self rfl]
  · intro a _ ha
    rw [pick_ne ha.symm, Matrix.zero_apply, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Pick

/-! ### Quiet lists -/

/-- With `u` the list contains also `u*`, equally often and with the same label. -/
def LabSym (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Prop := ∀ a, LSym (pick l a Z)

theorem LabSym.lsym {l : ι → Fin (M + 1)} {Z : ι → Mat d} (h : LabSym l Z) : LSym Z := by
  have h1 : ∀ a, cov (pick l a (ladj Z)) = cov (pick l a Z) := fun a => by
    rw [← ladj_pick]
    exact h a
  show cov (ladj Z) = cov Z
  rw [← sum_cov_pick l (ladj Z), ← sum_cov_pick l Z]
  exact Finset.sum_congr rfl fun a _ => h1 a

/-- A quiet list: full, symmetric, honest, and of energy at most `α`. -/
structure Quiet (g : σ → UMat d) (α : ℝ) (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Prop where
  full : Full Z
  symm : LabSym l Z
  honest : Honest Z fun i => weight (l i)
  still : energy g Z ≤ α

/-- What `Z` gains on average against `X`: the pair `v ∈ X`, `u ∈ Z` is drawn with probability `|(σ u) v|²`, and the
higher label wins.  Here `s` is the matrix of `σ`. -/
def duel (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) : ℝ :=
  ∑ i, ∑ j, win (l i) (l' j) * msq (lconj s Z j * X i)

/-! ### Forms -/

/-- The covariances of the members with each label. -/
def forms (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ := fun a => cov (pick l a Z)

/-- The sum of `|⟨u, r⟩|²` over the members of a list, as a linear function of the covariance. -/
def hitC (r : Mat d) : Matrix (Vx d) (Vx d) ℂ →ₗ[ℝ] ℝ where
  toFun C := (∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * C p q * r q.1 q.2).re / (d : ℝ) ^ 2
  map_add' C C' := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re, add_div]
  map_smul' c C := by
    simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Complex.smul_re, smul_eq_mul,
      mul_div_assoc, RingHom.id_apply]

theorem hitC_cov (Z : ι → Mat d) (r : Mat d) : hitC r (cov Z) = ∑ i, hit (Z i) r := by
  have e1 : ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2
      = ∑ i, star (∑ q : Vx d, star (Z i q.1 q.2) * r q.1 q.2) * ∑ q : Vx d, star (Z i q.1 q.2) * r q.1 q.2 := by
    calc ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2
        = ∑ p : Vx d, ∑ q : Vx d, ∑ i, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have h : cov Z p q = ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2) := rfl
          rw [h, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ p : Vx d, ∑ i, ∑ q : Vx d, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ i, ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [star_mul', star_star]
          ring
  show (∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2).re / (d : ℝ) ^ 2 = _
  rw [e1, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hit, trace_eq, norm_div, div_pow, Complex.norm_natCast, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem sum_hitC (l : ι → Fin (M + 1)) (Z : ι → Mat d) (r : Mat d) :
    ∑ a, weight a * hitC r (forms l Z a) = ∑ i, weight (l i) * hit (Z i) r := by
  have h : ∑ a, weight a * ∑ i, hit (pick l a Z i) r = ∑ i, weight (l i) * hit (Z i) r :=
    sum_pick l Z (f := fun u => hit u r) (hit_zero_left r) weight
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  show weight a * hitC r (cov (pick l a Z)) = _
  rw [hitC_cov]

/-- The marginal `∑ u u*` as a linear function of the covariance. -/
def marg : Matrix (Vx d) (Vx d) ℂ →ₗ[ℝ] Mat d where
  toFun C := Matrix.of fun a b => ∑ c, C (a, c) (b, c)
  map_add' C C' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' t C := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem marg_cov (Z : ι → Mat d) : marg (cov Z) = gramL Z := by
  ext a b
  rw [gramL_eq_cov]
  rfl

/-- The average gain, computed from the forms `Q` of `X` and the forms `P` of `Z`. -/
def duelC (s : UMat d) (Q P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  ∑ a, ∑ b, win a b * ntr ((s : Mat d) * marg (P b) * (s : Mat d)ᴴ * marg (Q a))

theorem lsq_lmul (A : ι → Mat d) (B : κ → Mat d) : lsq (lmul A B) = ntr (gramR A * gramL B) := by
  rw [lsq_eq_gramL, gramL_lmul, map_sum, gramR, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ntr_mul_comm, Matrix.mul_assoc]

theorem duel_eq (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) {l' : κ → Fin (M + 1)} {Z : κ → Mat d}
    (hZ : LabSym l' Z) : duel s l X l' Z = duelC s (forms l X) (forms l' Z) := by
  have h1 : ∀ a b, ntr ((s : Mat d) * marg (forms l' Z b) * (s : Mat d)ᴴ * marg (forms l X a))
      = ∑ j, ∑ i, msq ((s : Mat d) * pick l' b Z j * (s : Mat d)ᴴ * pick l a X i) := fun a b => by
    have e1 : forms l' Z b = cov (pick l' b Z) := rfl
    have e2 : forms l X a = cov (pick l a X) := rfl
    rw [e1, e2, marg_cov, marg_cov, (hZ b).gram_eq, ← gramR_lconj, ← lsq_lmul, lsq, Fintype.sum_prod_type]
    rfl
  have h2 : ∀ a, ∑ b, win a b * ∑ j, ∑ i, msq ((s : Mat d) * pick l' b Z j * (s : Mat d)ᴴ * pick l a X i)
      = ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := fun a =>
    sum_pick l' Z (f := fun z => ∑ i, msq ((s : Mat d) * z * (s : Mat d)ᴴ * pick l a X i))
      (Finset.sum_eq_zero fun i _ => by
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        exact msq_zero) (win a)
  have h3 : ∀ j, ∑ a, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i)
      = ∑ i, win (l i) (l' j) * msq (lconj s Z j * X i) := fun j =>
    sum_pick l X (f := fun x => msq (lconj s Z j * x))
      (by
        show msq (lconj s Z j * 0) = 0
        rw [Matrix.mul_zero]
        exact msq_zero) fun a => win a (l' j)
  have h4 : duelC s (forms l X) (forms l' Z)
      = ∑ a, ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := by
    unfold duelC
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h2 a]
    exact Finset.sum_congr rfl fun b _ => by rw [h1]
  calc duel s l X l' Z = ∑ j, ∑ i, win (l i) (l' j) * msq (lconj s Z j * X i) := Finset.sum_comm
    _ = ∑ j, ∑ a, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) :=
        Finset.sum_congr rfl fun j _ => (h3 j).symm
    _ = ∑ a, ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := Finset.sum_comm
    _ = duelC s (forms l X) (forms l' Z) := h4.symm

/-- **The game is fair.** -/
theorem duelC_swap {s : UMat d} (hs : s * s = 1) (Q P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) :
    duelC s P Q = -duelC s Q P := by
  have h1 : (s : Mat d)ᴴ = (s : Mat d) := by
    rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hs]
  have h2 : ∀ x y : Mat d, ntr ((s : Mat d) * x * (s : Mat d)ᴴ * y) = ntr ((s : Mat d) * y * (s : Mat d)ᴴ * x) := by
    intro x y
    rw [h1]
    calc ntr ((s : Mat d) * x * (s : Mat d) * y) = ntr ((s : Mat d) * x * ((s : Mat d) * y)) := by
          rw [Matrix.mul_assoc ((s : Mat d) * x)]
      _ = ntr ((s : Mat d) * y * ((s : Mat d) * x)) := ntr_mul_comm _ _
      _ = ntr ((s : Mat d) * y * (s : Mat d) * x) := by rw [Matrix.mul_assoc ((s : Mat d) * y)]
  unfold duelC
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [win_swap a b, h2 (marg (Q a)) (marg (P b))]
  ring

/-- The average gain is linear in the forms of each player. -/
def duelL (s : UMat d) : (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) →ₗ[ℝ] (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (duelC s)
    (fun Q Q' P => by
      simp only [duelC, Pi.add_apply, map_add, Matrix.mul_add, mul_add, Finset.sum_add_distrib])
    (fun c Q P => by
      simp only [duelC, Pi.smul_apply, map_smul, Matrix.mul_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
    (fun Q P P' => by
      simp only [duelC, Pi.add_apply, map_add, Matrix.mul_add, Matrix.add_mul, mul_add, Finset.sum_add_distrib])
    (fun c Q P => by
      simp only [duelC, Pi.smul_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

/-! ### The set of the forms of quiet lists -/

/-- The forms of quiet lists. -/
def quietSet (g : σ → UMat d) (α : ℝ) (M : ℕ) : Set (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) :=
  {Q | (∀ a, (Q a).PosSemidef) ∧ (∀ a, ∀ p q : Vx d, Q a q.swap p.swap = Q a p q) ∧ ∑ a, Q a ∈ covSet g α ∧
    ∀ r : Mat d, ∑ a, weight a * hitC r (Q a) ≤ msq r}

/-- Whether a list is quiet can be seen from its forms. -/
theorem quiet_iff {g : σ → UMat d} {α : ℝ} (hα : 0 ≤ α) {l : ι → Fin (M + 1)} {Z : ι → Mat d} :
    Quiet g α l Z ↔ forms l Z ∈ quietSet g α M := by
  have hsum : ∑ a, forms l Z a = cov Z := sum_cov_pick l Z
  constructor
  · intro h
    refine ⟨fun a => cov_posSemidef _, fun a p q => ?_, ?_, fun r => ?_⟩
    · have h1 : cov (ladj (pick l a Z)) = cov (pick l a Z) := h.symm a
      show cov (pick l a Z) q.swap p.swap = cov (pick l a Z) p q
      rw [← cov_ladj, h1]
    · rw [hsum]
      exact (good_iff hα).1 ⟨h.symm.lsym, h.full, h.still⟩
    · rw [sum_hitC]
      exact h.honest r
  · rintro ⟨-, h2, h3, h4⟩
    rw [hsum] at h3
    have h5 : Good g α Z := (good_iff hα).2 h3
    refine ⟨h5.2.1, fun a => ?_, fun r => ?_, h5.2.2⟩
    · show cov (ladj (pick l a Z)) = cov (pick l a Z)
      ext p q
      rw [cov_ladj]
      exact h2 a p q
    · have h6 := h4 r
      rwa [sum_hitC] at h6

/-- All nonnegative forms are the forms of a list. -/
theorem exists_forms {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ} (hQ : ∀ a, (Q a).PosSemidef) :
    ∃ Z : Fin (M + 1) × Vx d → Mat d, forms Prod.fst Z = Q := by
  choose X hX using fun a => exists_cov (hQ a)
  refine ⟨fun p => X p.1 p.2, funext fun a => ?_⟩
  rw [← hX a]
  ext p q
  show ∑ r : Fin (M + 1) × Vx d, pick Prod.fst a (fun p => X p.1 p.2) r p.1 p.2
      * star (pick Prod.fst a (fun p => X p.1 p.2) r q.1 q.2) = ∑ i, X a i p.1 p.2 * star (X a i q.1 q.2)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : pick Prod.fst a (fun p : Fin (M + 1) × Vx d => X p.1 p.2) (a, i) = X a i :=
      pick_self (l := Prod.fst) (i := (a, i)) rfl
    rw [e]
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : pick Prod.fst a (fun p : Fin (M + 1) × Vx d => X p.1 p.2) (b, i) = 0 :=
      pick_ne (l := Prod.fst) (i := (b, i)) hb
    rw [e, Matrix.zero_apply, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem quietSet_convex (g : σ → UMat d) (α : ℝ) (M : ℕ) : Convex ℝ (quietSet g α M) := by
  rintro Q ⟨h1, h2, h3, h4⟩ Q' ⟨h1', h2', h3', h4'⟩ s t hs ht hst
  refine ⟨fun a => posSemidef_combo (h1 a) (h1' a) hs ht, fun a p q => ?_, ?_, fun r => ?_⟩
  · show s • Q a q.swap p.swap + t • Q' a q.swap p.swap = s • Q a p q + t • Q' a p q
    rw [h2, h2']
  · have e : ∑ a, (s • Q + t • Q') a = s • ∑ a, Q a + t • ∑ a, Q' a := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [e]
    exact covSet_convex g α h3 h3' hs ht hst
  · have e : ∑ a, weight a * hitC r ((s • Q + t • Q') a)
        = s * ∑ a, weight a * hitC r (Q a) + t * ∑ a, weight a * hitC r (Q' a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    calc s * ∑ a, weight a * hitC r (Q a) + t * ∑ a, weight a * hitC r (Q' a) ≤ s * msq r + t * msq r :=
          add_le_add (mul_le_mul_of_nonneg_left (h4 r) hs) (mul_le_mul_of_nonneg_left (h4' r) ht)
      _ = msq r := by rw [← add_mul, hst, one_mul]

theorem quietSet_bounded {g : σ → UMat d} {α : ℝ} {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ} (hQ : Q ∈ quietSet g α M)
    (a : Fin (M + 1)) (p q : Vx d) : ‖Q a p q‖ ≤ d := by
  obtain ⟨Z, rfl⟩ := exists_forms hQ.1
  have hfull : Full Z := by
    have h := hQ.2.2.1.1
    rw [show ∑ a, forms Prod.fst Z a = cov Z from sum_cov_pick _ Z] at h
    exact (mem_fullSet.1 h).2
  have hent : ∀ (x : Mat d) (r : Vx d), ‖x r.1 r.2‖ ^ 2 ≤ fsq x := fun x r =>
    (Finset.single_le_sum (f := fun b => ‖x r.1 b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r.2)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r.1))
  calc ‖forms Prod.fst Z a p q‖
      ≤ ∑ i, ‖pick Prod.fst a Z i p.1 p.2 * star (pick Prod.fst a Z i q.1 q.2)‖ := norm_sum_le _ _
    _ ≤ ∑ i, fsq (Z i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : i.1 = a
        · rw [pick_self h, norm_mul, norm_star]
          nlinarith [hent (Z i) p, hent (Z i) q, sq_nonneg (‖Z i p.1 p.2‖ - ‖Z i q.1 q.2‖)]
        · rw [pick_ne h, Matrix.zero_apply, zero_mul, norm_zero]
          exact (sq_nonneg _).trans (hent (Z i) p)
    _ = d := hfull.sum_fsq

theorem quietSet_closed (g : σ → UMat d) (α : ℝ) (M : ℕ) : IsClosed (quietSet g α M) := by
  have hc : ∀ a : Fin (M + 1), Continuous fun Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ => Q a := fun a =>
    continuous_apply a
  have h1 : ∀ a : Fin (M + 1), IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | (Q a).PosSemidef} := fun a =>
    isClosed_posSemidef.preimage (hc a)
  have h2 : ∀ (a : Fin (M + 1)) (p q : Vx d),
      IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | Q a q.swap p.swap = Q a p q} := fun a p q =>
    isClosed_eq ((hc a).matrix_elem _ _) ((hc a).matrix_elem _ _)
  have h3 : IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | ∑ a, Q a ∈ covSet g α} :=
    (covSet_compact g α).isClosed.preimage (continuous_finsetSum _ fun a _ => hc a)
  have h4 : ∀ r : Mat d,
      IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | ∑ a, weight a * hitC r (Q a) ≤ msq r} := fun r =>
    isClosed_le (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((hitC r).continuous_of_finiteDimensional.comp (hc a))) continuous_const
  have e : quietSet g α M = (⋂ a, {Q | (Q a).PosSemidef}) ∩ ((⋂ a, ⋂ p : Vx d, ⋂ q : Vx d,
      {Q | Q a q.swap p.swap = Q a p q}) ∩ ({Q | ∑ a, Q a ∈ covSet g α} ∩
        ⋂ r : Mat d, {Q | ∑ a, weight a * hitC r (Q a) ≤ msq r})) := by
    ext Q
    simp only [quietSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact (isClosed_iInter h1).inter ((isClosed_iInter fun a => isClosed_iInter fun p => isClosed_iInter fun q =>
    h2 a p q).inter (h3.inter (isClosed_iInter h4)))

theorem quietSet_compact (g : σ → UMat d) (α : ℝ) (M : ℕ) : IsCompact (quietSet g α M) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin (M + 1) => Set.pi Set.univ fun _ : Vx d =>
      Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) _ (Set.pi Set.univ fun _ : Fin (M + 1) =>
      Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox (quietSet_closed g α M) ?_
  intro Q hQ a _ p _ q _
  exact mem_closedBall_zero_iff.2 (quietSet_bounded hQ a p q)

/-- The matrix `1` alone, with the label `0`, is a quiet list. -/
theorem quiet_one (g : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) {a : Fin (M + 1)} (ha : (a : ℕ) = 7) :
    Quiet g α (fun _ : Unit => a) fun _ : Unit => (1 : Mat d) := by
  have h := Good.one g hα
  refine ⟨h.2.1, fun b => ?_, fun r => ?_, h.2.2⟩
  · have e : ladj (pick (fun _ : Unit => a) b fun _ : Unit => (1 : Mat d)) = pick (fun _ : Unit => a) b fun _ => 1 := by
      rw [ladj_pick]
      congr 1
      funext i
      exact conjTranspose_one
    show cov (ladj (pick (fun _ : Unit => a) b fun _ : Unit => (1 : Mat d))) = _
    rw [e]
  · have h1 : weight a = 1 := by
      rw [weight, ha]
      norm_num
    have h2 : msq (1 : Mat d) ≤ 1 := by
      have h3 := h.2.1.lsq_le
      rwa [lsq, Fintype.sum_unique] at h3
    show ∑ _i : Unit, weight a * hit (1 : Mat d) r ≤ msq r
    rw [Fintype.sum_unique, h1, one_mul]
    exact (hit_le 1 r).trans (mul_le_of_le_one_left (msq_nonneg r) h2)

theorem quietSet_nonempty (g : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) (hM : 7 ≤ M) : (quietSet g α M).Nonempty :=
  ⟨_, (quiet_iff hα).1 (quiet_one g hα (a := ⟨7, by omega⟩) rfl)⟩

/-- **An unbeaten list.**  Some quiet list is beaten by no quiet list. -/
theorem exists_unbeaten_list (g : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) (hM : 7 ≤ M) {s : UMat d} (hs : s * s = 1) :
    ∃ (l : Fin (M + 1) × Vx d → Fin (M + 1)) (X : Fin (M + 1) × Vx d → Mat d), Quiet g α l X ∧
      ∀ {κ : Type} [Fintype κ] (l' : κ → Fin (M + 1)) (Z : κ → Mat d), Quiet g α l' Z → duel s l X l' Z ≤ 0 := by
  have hconv := quietSet_convex g α M
  have hcomp := quietSet_compact g α M
  have hne := quietSet_nonempty g hα hM
  have cl : ∀ P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, Continuous fun Q => duelC s Q P := fun P =>
    ((duelL s).flip P).continuous_of_finiteDimensional
  have vl : ∀ P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, ConvexOn ℝ (quietSet g α M) fun Q => duelC s Q P := fun P =>
    ((duelL s).flip P).convexOn hconv
  have cr : ∀ Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, Continuous fun P => duelC s Q P := fun Q =>
    (duelL s Q).continuous_of_finiteDimensional
  have vr : ∀ Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, ConcaveOn ℝ (quietSet g α M) fun P => duelC s Q P := fun Q =>
    (duelL s Q).concaveOn hconv
  obtain ⟨Q, hQ, P, hP, h⟩ := Sion.exists_isSaddlePointOn (X := quietSet g α M) (Y := quietSet g α M) (f := duelC s)
    (ne_X := hne) (cX := hconv) (kX := hcomp)
    (hfy := fun P _ => (cl P).lowerSemicontinuous.lowerSemicontinuousOn _) (hfy' := fun P _ => (vl P).quasiconvexOn)
    (cY := hconv) (ne_Y := hne) (kY := hcomp)
    (hfx := fun Q _ => (cr Q).upperSemicontinuous.upperSemicontinuousOn _) (hfx' := fun Q _ => (vr Q).quasiconcaveOn)
  obtain ⟨X, hX⟩ := exists_forms hQ.1
  refine ⟨Prod.fst, X, (quiet_iff hα).2 (by rw [hX]; exact hQ), fun {κ} _ l' Z hZ => ?_⟩
  have h1 : duelC s Q (forms l' Z) ≤ duelC s P P := h P hP _ ((quiet_iff hα).1 hZ)
  have h2 : duelC s P P = -duelC s P P := duelC_swap hs P P
  rw [duel_eq s _ X hZ.symm, hX]
  linarith

end

end GroupApproximation.TwoTapes.Labels

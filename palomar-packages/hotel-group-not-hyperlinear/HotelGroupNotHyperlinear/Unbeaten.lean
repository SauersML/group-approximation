/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Corner
public import HotelGroupNotHyperlinear.Models
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Rules
public import HotelGroupNotHyperlinear.OneRoom
public import HotelGroupNotHyperlinear.SilentRooms

/-!
# A player whom nobody beats

The players are the quiet families.  Two of them draw one member each, and the later generation wins; `Labels.duel` is what the
second player gains on average.  The game is fair.  So some quiet family is beaten by no quiet family (`exists_unbeaten_family`).
This is the theorem of von Neumann on fair games, in the form of Sion for compact convex sets, which is in Mathlib.

* `Labels.forms l Z a` is the covariance of the members of generation `a`.  A family matters in the game only through these forms;
* `familySet`: the forms of the quiet families.  For each `m ≥ 1` there is one inequality about the generations from `m` on;
* `Family.forms_mem` and `exists_family`: these are exactly the forms of the quiet families.  A list with given forms gets its pairs
  `u`, `u*` by `lsymm`, which puts the adjoint of each member beside it;
* `familySet_convex`, `familySet_compact`, `familySet_nonempty`.

As the generations stop at `M`, for the best family and for all its opponents, the set is compact, and none of them beats the best
family even by a little.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Symmetric lists -/

section

open Matrix

open scoped ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Mixtures, and parts of lists -/

section Lists

variable {d : ℕ} {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem lsym_of_star {Y : κ → Mat d} {e : κ ≃ κ} (hs : ∀ i, Y (e i) = (Y i)ᴴ) : LSym Y := by
  have h : ladj Y = fun i => Y (e i) := funext fun i => (hs i).symm
  rw [LSym, h]
  exact cov_comp_equiv e Y

/-- A symmetrised list contains the adjoint of each member. -/
theorem lsymm_star (Z : κ → Mat d) (i : κ ⊕ κ) : lsymm Z (Equiv.sumComm κ κ i) = (lsymm Z i)ᴴ := by
  rcases i with i | i
  · show (√2 : ℝ)⁻¹ • (Z i)ᴴ = ((√2 : ℝ)⁻¹ • Z i)ᴴ
    rw [conjTranspose_smul, star_trivial]
  · show (√2 : ℝ)⁻¹ • Z i = ((√2 : ℝ)⁻¹ • (Z i)ᴴ)ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_conjTranspose]

end Lists

end

end HotelGroupNotHyperlinear.Proof.Crew

end

/-! ## The best family -/

section

set_option autoImplicit false

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Silent

open Labels

open Crew (lsymm_star lsym_of_star)

noncomputable section

variable {d M : ℕ} {S ι : Type*} [Fintype S] [Fintype ι]

/-! ### Forms -/

/-- The sums in the condition "thin", computed from the forms. -/
theorem sum_mul_hitC (w : Fin (M + 1) → ℝ) (l : ι → Fin (M + 1)) (Z : ι → Mat d) (r : Mat d) :
    ∑ a, w a * hitC r (forms l Z a) = ∑ i, w (l i) * hit (Z i) r := by
  have h : ∑ a, w a * ∑ i, hit (pick l a Z i) r = ∑ i, w (l i) * hit (Z i) r :=
    sum_pick l Z (f := fun u => hit u r) (hit_zero_left r) w
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  show w a * hitC r (cov (pick l a Z)) = _
  rw [hitC_cov]

/-- If the members come in pairs `u`, `u*` of the same generation, then each generation is symmetric. -/
theorem labSym_of_pairs {l : ι → Fin (M + 1)} {Z : ι → Mat d} {e : ι ≃ ι} (he : ∀ i, Z (e i) = (Z i)ᴴ ∧ l (e i) = l i) :
    LabSym l Z := fun a =>
  lsym_of_star (e := e) fun i => by
    by_cases h : l i = a
    · have h1 : l (e i) = a := (he i).2.trans h
      rw [pick_self h1, pick_self h, (he i).1]
    · have h1 : l (e i) ≠ a := fun h2 => h ((he i).2.symm.trans h2)
      rw [pick_ne h1, pick_ne h, conjTranspose_zero]

/-- The members of generation `a` in the symmetrised list. -/
theorem pick_lsymm {J : Type*} (l : J → Fin (M + 1)) (a : Fin (M + 1)) (Z : J → Mat d) :
    pick (Sum.elim l l) a (lsymm Z) = lsymm (pick l a Z) := by
  funext i
  rcases i with i | i
  · show (if l i = a then (√2 : ℝ)⁻¹ • Z i else 0) = (√2 : ℝ)⁻¹ • (if l i = a then Z i else 0)
    by_cases h : l i = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, smul_zero]
  · show (if l i = a then (√2 : ℝ)⁻¹ • (Z i)ᴴ else 0) = (√2 : ℝ)⁻¹ • (if l i = a then Z i else 0)ᴴ
    by_cases h : l i = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, conjTranspose_zero, smul_zero]

/-! ### The set of the forms of quiet families -/

/-- The forms of the quiet families. -/
def familySet (g : S → UMat d) (α h : ℝ) (M : ℕ) : Set (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) :=
  {Q | (∀ a, (Q a).PosSemidef) ∧ (∀ a, ∀ p q : Vx d, Q a q.swap p.swap = Q a p q) ∧ ∑ a, Q a ∈ covSet g α ∧
    ∀ m : ℕ, 1 ≤ m → ∀ r : Mat d, ∑ a, thinWeight h m a * hitC r (Q a) ≤ msq r}

/-- The forms of a quiet family are in the set. -/
theorem Family.forms_mem {g : S → UMat d} {α h : ℝ} {l : ι → Fin (M + 1)} {Z : ι → Mat d} (hZ : Family g α h l Z)
    (hα : 0 ≤ α) : forms l Z ∈ familySet g α h M := by
  obtain ⟨e, he⟩ := hZ.pairs
  have hsym := labSym_of_pairs he
  have hsum : ∑ a, forms l Z a = cov Z := sum_cov_pick l Z
  refine ⟨fun a => cov_posSemidef _, fun a p q => ?_, ?_, fun m hm r => ?_⟩
  · have h1 : cov (ladj (pick l a Z)) = cov (pick l a Z) := hsym a
    show cov (pick l a Z) q.swap p.swap = cov (pick l a Z) p q
    rw [← cov_ladj, h1]
  · rw [hsum]
    exact (good_iff hα).1 ⟨hsym.lsym, hZ.full, hZ.still⟩
  · rw [sum_mul_hitC (thinWeight h m) l Z r]
    exact hZ.thin m hm r

/-- Everything in the set comes from a quiet family. -/
theorem exists_family {g : S → UMat d} {α h : ℝ} (hα : 0 ≤ α) {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ}
    (hQ : Q ∈ familySet g α h M) : ∃ X : (Fin (M + 1) × Vx d) ⊕ (Fin (M + 1) × Vx d) → Mat d,
      Family g α h (Sum.elim Prod.fst Prod.fst) X ∧ forms (Sum.elim Prod.fst Prod.fst) X = Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ
  obtain ⟨Y, hY⟩ := exists_forms h1
  have h5 : forms (Sum.elim Prod.fst Prod.fst) (lsymm Y) = Q := by
    funext a
    have h6 : cov (pick Prod.fst a Y) = Q a := congrFun hY a
    have h7 : LSym (pick Prod.fst a Y) := by
      show cov (ladj (pick Prod.fst a Y)) = cov (pick Prod.fst a Y)
      ext p q
      rw [cov_ladj, h6]
      exact h2 a p q
    show cov (pick (Sum.elim Prod.fst Prod.fst) a (lsymm Y)) = Q a
    rw [pick_lsymm, cov_lsymm h7, h6]
  have hsum : ∑ a, forms (Sum.elim Prod.fst Prod.fst) (lsymm Y) a = cov (lsymm Y) := sum_cov_pick _ _
  rw [h5] at hsum
  rw [hsum] at h3
  have h6 : Good g α (lsymm Y) := (good_iff hα).2 h3
  refine ⟨lsymm Y, ⟨h6.2.1, ⟨Equiv.sumComm _ _, fun i => ⟨lsymm_star Y i, ?_⟩⟩, fun m hm r => ?_, h6.2.2⟩, h5⟩
  · rcases i with i | i <;> rfl
  · have h7 := h4 m hm r
    rw [← h5, sum_mul_hitC (thinWeight h m) _ (lsymm Y) r] at h7
    exact h7

theorem familySet_convex (g : S → UMat d) (α h : ℝ) (M : ℕ) : Convex ℝ (familySet g α h M) := by
  rintro Q ⟨h1, h2, h3, h4⟩ Q' ⟨h1', h2', h3', h4'⟩ s t hs ht hst
  refine ⟨fun a => posSemidef_combo (h1 a) (h1' a) hs ht, fun a p q => ?_, ?_, fun m hm r => ?_⟩
  · show s • Q a q.swap p.swap + t • Q' a q.swap p.swap = s • Q a p q + t • Q' a p q
    rw [h2, h2']
  · have e : ∑ a, (s • Q + t • Q') a = s • ∑ a, Q a + t • ∑ a, Q' a := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [e]
    exact covSet_convex g α h3 h3' hs ht hst
  · have e : ∑ a, thinWeight h m a * hitC r ((s • Q + t • Q') a)
        = s * ∑ a, thinWeight h m a * hitC r (Q a) + t * ∑ a, thinWeight h m a * hitC r (Q' a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    calc s * ∑ a, thinWeight h m a * hitC r (Q a) + t * ∑ a, thinWeight h m a * hitC r (Q' a) ≤ s * msq r + t * msq r :=
          add_le_add (mul_le_mul_of_nonneg_left (h4 m hm r) hs) (mul_le_mul_of_nonneg_left (h4' m hm r) ht)
      _ = msq r := by rw [← add_mul, hst, one_mul]

theorem familySet_bounded {g : S → UMat d} {α h : ℝ} {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ}
    (hQ : Q ∈ familySet g α h M) (a : Fin (M + 1)) (p q : Vx d) : ‖Q a p q‖ ≤ d := by
  obtain ⟨hpos, -, ⟨hsum, -⟩, -⟩ := hQ
  obtain ⟨Z, rfl⟩ := exists_forms hpos
  have hfull : Full Z := by
    rw [show ∑ a, forms Prod.fst Z a = cov Z from sum_cov_pick _ Z] at hsum
    exact (mem_fullSet.1 hsum).2
  have hent : ∀ (x : Mat d) (r : Vx d), ‖x r.1 r.2‖ ^ 2 ≤ fsq x := fun x r =>
    (Finset.single_le_sum (f := fun b => ‖x r.1 b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r.2)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r.1))
  calc ‖forms Prod.fst Z a p q‖
      ≤ ∑ i, ‖pick Prod.fst a Z i p.1 p.2 * star (pick Prod.fst a Z i q.1 q.2)‖ := norm_sum_le _ _
    _ ≤ ∑ i, fsq (Z i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h1 : i.1 = a
        · rw [pick_self h1, norm_mul, norm_star]
          nlinarith [hent (Z i) p, hent (Z i) q, sq_nonneg (‖Z i p.1 p.2‖ - ‖Z i q.1 q.2‖)]
        · rw [pick_ne h1, Matrix.zero_apply, zero_mul, norm_zero]
          exact (sq_nonneg _).trans (hent (Z i) p)
    _ = d := hfull.sum_fsq

theorem familySet_closed (g : S → UMat d) (α h : ℝ) (M : ℕ) : IsClosed (familySet g α h M) := by
  have hc : ∀ a : Fin (M + 1), Continuous fun Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ => Q a := fun a =>
    continuous_apply a
  have h1 : ∀ a : Fin (M + 1), IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | (Q a).PosSemidef} := fun a =>
    isClosed_posSemidef.preimage (hc a)
  have h2 : ∀ (a : Fin (M + 1)) (p q : Vx d),
      IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | Q a q.swap p.swap = Q a p q} := fun a p q =>
    isClosed_eq ((hc a).matrix_elem _ _) ((hc a).matrix_elem _ _)
  have h3 : IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | ∑ a, Q a ∈ covSet g α} :=
    (covSet_compact g α).isClosed.preimage (continuous_finsetSum _ fun a _ => hc a)
  have h4 : ∀ (m : ℕ) (r : Mat d),
      IsClosed {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ | ∑ a, thinWeight h m a * hitC r (Q a) ≤ msq r} := fun m r =>
    isClosed_le (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((hitC r).continuous_of_finiteDimensional.comp (hc a))) continuous_const
  have e : familySet g α h M = (⋂ a, {Q | (Q a).PosSemidef}) ∩ ((⋂ a, ⋂ p : Vx d, ⋂ q : Vx d,
      {Q | Q a q.swap p.swap = Q a p q}) ∩ ({Q | ∑ a, Q a ∈ covSet g α} ∩
        ⋂ m : ℕ, ⋂ _ : 1 ≤ m, ⋂ r : Mat d, {Q | ∑ a, thinWeight h m a * hitC r (Q a) ≤ msq r})) := by
    ext Q
    simp only [familySet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact (isClosed_iInter h1).inter ((isClosed_iInter fun a => isClosed_iInter fun p => isClosed_iInter fun q =>
    h2 a p q).inter (h3.inter (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter (h4 m))))

theorem familySet_compact (g : S → UMat d) (α h : ℝ) (M : ℕ) : IsCompact (familySet g α h M) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin (M + 1) => Set.pi Set.univ fun _ : Vx d =>
      Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) _ (Set.pi Set.univ fun _ : Fin (M + 1) =>
      Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox (familySet_closed g α h M) ?_
  intro Q hQ a _ p _ q _
  exact mem_closedBall_zero_iff.2 (familySet_bounded hQ a p q)

/-- The matrix `1` alone, of generation `0`, is a quiet family. -/
theorem family_one (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) (h : ℝ) (M : ℕ) :
    Family g α h (fun _ : Unit => (⟨0, M.succ_pos⟩ : Fin (M + 1))) fun _ : Unit => (1 : Mat d) := by
  have h1 := Good.one g hα
  refine ⟨h1.2.1, ⟨Equiv.refl _, fun _ => ⟨conjTranspose_one.symm, rfl⟩⟩, fun m hm r => ?_, h1.2.2⟩
  have h2 : thinWeight h m (⟨0, M.succ_pos⟩ : Fin (M + 1)) = 0 :=
    if_neg fun h3 : m ≤ 0 => Nat.not_succ_le_zero 0 (hm.trans h3)
  show ∑ _i : Unit, thinWeight h m (⟨0, M.succ_pos⟩ : Fin (M + 1)) * hit (1 : Mat d) r ≤ msq r
  rw [Fintype.sum_unique, h2, zero_mul]
  exact msq_nonneg r

theorem familySet_nonempty (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) (h : ℝ) (M : ℕ) : (familySet g α h M).Nonempty :=
  ⟨_, (family_one g hα h M).forms_mem hα⟩

/-! ### The player whom nobody beats -/

/-- **A player whom nobody beats.**  Some quiet family is beaten by no quiet family with generations up to the same `M`. -/
theorem exists_unbeaten_family {d M : ℕ} {S : Type*} [Fintype S] (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) (h : ℝ) {u : UMat d}
    (hu : u * u = 1) : ∃ (J : Type) (_ : Fintype J) (l : J → Fin (M + 1)) (X : J → Mat d), Family g α h l X ∧
      ∀ {κ : Type} [Fintype κ] (l' : κ → Fin (M + 1)) (Z : κ → Mat d), Family g α h l' Z → duel u l X l' Z ≤ 0 := by
  have hconv := familySet_convex g α h M
  have hcomp := familySet_compact g α h M
  have hne := familySet_nonempty g hα h M
  have cl : ∀ P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, Continuous fun Q => duelC u Q P := fun P =>
    ((duelL u).flip P).continuous_of_finiteDimensional
  have vl : ∀ P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, ConvexOn ℝ (familySet g α h M) fun Q => duelC u Q P := fun P =>
    ((duelL u).flip P).convexOn hconv
  have cr : ∀ Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, Continuous fun P => duelC u Q P := fun Q =>
    (duelL u Q).continuous_of_finiteDimensional
  have vr : ∀ Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ, ConcaveOn ℝ (familySet g α h M) fun P => duelC u Q P := fun Q =>
    (duelL u Q).concaveOn hconv
  obtain ⟨Q, hQ, P, hP, hsaddle⟩ := Sion.exists_isSaddlePointOn (X := familySet g α h M) (Y := familySet g α h M)
    (f := duelC u) (ne_X := hne) (cX := hconv) (kX := hcomp)
    (hfy := fun P _ => (cl P).lowerSemicontinuous.lowerSemicontinuousOn _) (hfy' := fun P _ => (vl P).quasiconvexOn)
    (cY := hconv) (ne_Y := hne) (kY := hcomp)
    (hfx := fun Q _ => (cr Q).upperSemicontinuous.upperSemicontinuousOn _) (hfx' := fun Q _ => (vr Q).quasiconcaveOn)
  obtain ⟨X, hX, hXQ⟩ := exists_family hα hQ
  refine ⟨(Fin (M + 1) × Vx d) ⊕ (Fin (M + 1) × Vx d), inferInstance, Sum.elim Prod.fst Prod.fst, X, hX,
    fun {κ} _ l' Z hZ => ?_⟩
  obtain ⟨e, he⟩ := hZ.pairs
  have h1 : duelC u Q (forms l' Z) ≤ duelC u P P := hsaddle P hP _ (hZ.forms_mem hα)
  have h2 : duelC u P P = -duelC u P P := duelC_swap hu P P
  rw [duel_eq u _ X (labSym_of_pairs he), hXQ]
  linarith

end

end HotelGroupNotHyperlinear.Proof.Silent

end

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Sasamoto

/-!
# The sum of Schütz's determinant is one determinant
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace FiniteRangeExclusion.Tasep

/-- The indicator of the cell of `u` between `w i` and the next point. -/
noncomputable def cell {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (u : ℕ) : ℝ :=
  if w i ≤ u ∧ ∀ j, i < j → u < w j then 1 else 0

theorem abs_cell_le {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (u : ℕ) : |cell w i u| ≤ 1 := by
  unfold cell
  split_ifs <;> simp

theorem sum_cell {n : ℕ} {w : Fin n → ℕ} (hw : StrictMono w) (i : Fin n) (u : ℕ) :
    ∑ j ∈ Ici i, cell w j u = if w i ≤ u then 1 else 0 := by
  split_ifs with h
  · set s : Finset (Fin n) := univ.filter fun j => w j ≤ u with hs
    have hne : s.Nonempty := ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩
    set M := s.max' hne with hM
    have hMs : w M ≤ u := (mem_filter.1 (s.max'_mem hne)).2
    have hiM : i ≤ M := s.le_max' i (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [sum_eq_single M]
    · refine if_pos ⟨hMs, fun j hj => ?_⟩
      by_contra hc
      exact (not_le.2 hj) (s.le_max' j (mem_filter.2 ⟨mem_univ _, not_lt.1 hc⟩))
    · intro j _ hj
      refine if_neg fun hc => ?_
      have h1 : j ≤ M := s.le_max' j (mem_filter.2 ⟨mem_univ _, hc.1⟩)
      have h2 := hc.2 M (lt_of_le_of_ne h1 hj)
      omega
    · exact fun hc => absurd (mem_Ici.2 hiM) hc
  · refine sum_eq_zero fun j hj => if_neg fun hc => h ?_
    exact (hw.monotone (mem_Ici.1 hj)).trans hc.1

theorem sumFrom_eq_tsum_ite (f : ℕ → ℝ) (m : ℕ) :
    sumFrom f m = ∑' u : ℕ, if m ≤ u then f u else 0 := by
  have h : Function.support (fun u => if m ≤ u then f u else 0) ⊆ Set.range (m + ·) := by
    intro u hu
    have : m ≤ u := by
      by_contra hc
      exact hu (if_neg hc)
    exact ⟨u - m, by simp only; omega⟩
  rw [← (add_right_injective m).tsum_eq h]
  exact tsum_congr fun j => (if_pos (Nat.le_add_right m j)).symm

theorem summable_cell_mul {n : ℕ} (w : Fin n → ℕ) (i : Fin n) {f : ℕ → ℝ} (hf : Rapid f) :
    Summable fun u => |cell w i u * f u| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_) hf.summable_abs
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cell_le _ _ _)

set_option maxHeartbeats 1600000 in
/-- The determinant of the mixed matrix as a sum over the cells. -/
theorem det_mixMatrix_eq_tsum (n : ℕ) (f : Fin (n + 1) → ℕ → ℝ) (hf : ∀ l, Rapid (f l))
    {w : Fin n → ℕ} (hw : StrictMono w) (t : ℕ) :
    (mixMatrix n f w t).det = ∑' u : Fin n → ℕ, (∏ i, cell w i (u i))
      * ((-1) ^ n * (Matrix.of fun i l => f l ((Fin.cons t u : Fin (n + 1) → ℕ) i)).det) := by
  set M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ)
      (fun i l => ∑' u, cell w i u * f l u) (fun l => f l t)) with hM'
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    if i = j ∨ (i < j ∧ j < Fin.last n) then 1 else 0 with hU
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine prod_eq_one fun i _ => ?_
      simp [hU]
    · intro i j hij
      change j < i at hij
      rw [hU, Matrix.of_apply, if_neg]
      rintro (h | ⟨h, _⟩)
      · exact absurd (h ▸ hij) (lt_irrefl _)
      · exact absurd (h.trans hij) (lt_irrefl _)
  have hmul : mixMatrix n f w t = U * M' := by
    ext i l
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      have h1 : ∀ j : Fin n, U (Fin.last n) j.castSucc = 0 := by
        intro j
        rw [hU, Matrix.of_apply, if_neg]
        rintro (h | ⟨h, _⟩)
        · exact (Fin.castSucc_lt_last j).ne' h
        · exact absurd h (not_lt.2 (Fin.le_last _))
      have h2 : U (Fin.last n) (Fin.last n) = 1 := by simp [hU]
      simp only [h1, zero_mul, sum_const_zero, zero_add, h2, one_mul]
      simp [mixMatrix, hM']
    | cast i =>
      have h1 : ∀ j : Fin n, U i.castSucc j.castSucc = if i ≤ j then 1 else 0 := by
        intro j
        rw [hU, Matrix.of_apply]
        refine if_congr ?_ rfl rfl
        rw [Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]
        constructor
        · rintro (h | ⟨h, _⟩)
          exacts [h.le, h.le]
        · intro h
          rcases eq_or_lt_of_le h with h | h
          exacts [Or.inl h, Or.inr ⟨h, Fin.castSucc_lt_last j⟩]
      have h2 : U i.castSucc (Fin.last n) = 0 := by
        rw [hU, Matrix.of_apply, if_neg]
        rintro (h | ⟨_, h⟩)
        · exact (Fin.castSucc_lt_last i).ne h
        · exact lt_irrefl _ h
      have h3 : ∀ j : Fin n, M' j.castSucc l = ∑' u, cell w j u * f l u := by
        intro j
        simp [hM']
      simp only [h1, h2, h3, zero_mul, add_zero, ite_mul, one_mul]
      have h4 : (mixMatrix n f w t) i.castSucc l = sumFrom (f l) (w i) := by
        simp [mixMatrix]
      have h5 : univ.filter (fun j => i ≤ j) = Ici i := by
        ext j
        simp
      rw [h4, ← sum_filter, h5, sumFrom_eq_tsum_ite,
        ← Summable.tsum_finsetSum fun j _ => (summable_cell_mul w j (hf l)).of_abs]
      refine tsum_congr fun u => ?_
      rw [← sum_mul, sum_cell hw, ite_mul, one_mul, zero_mul]
  rw [hmul, Matrix.det_mul, hUdet, one_mul]
  have hterm : ∀ σ : Perm (Fin (n + 1)), Summable fun u : Fin n → ℕ =>
      ∏ i : Fin n, cell w i (u i) * f (σ i.castSucc) (u i) := by
    intro σ
    refine Summable.of_norm ?_
    simp only [Real.norm_eq_abs, Finset.abs_prod]
    exact summable_pi_prod (fun i z => |cell w i z * f (σ i.castSucc) z|)
      (fun _ _ => abs_nonneg _) fun i => summable_cell_mul w i (hf _)
  have hrot : ∀ u : Fin n → ℕ,
      (-1) ^ n * (Matrix.of fun i l => f l ((Fin.cons t u : Fin (n + 1) → ℕ) i)).det
        = ∑ σ : Perm (Fin (n + 1)), ((Perm.sign σ : ℤ) : ℝ)
          * ((∏ i : Fin n, f (σ i.castSucc) (u i)) * f (σ (Fin.last n)) t) := by
    intro u
    have h1 : (Matrix.of fun i l => f l ((Fin.cons t u : Fin (n + 1) → ℕ) i)).submatrix
        (finRotate (n + 1)) id
        = Matrix.of fun i l => f l ((Fin.snoc u t : Fin (n + 1) → ℕ) i) := by
      ext i l
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id,
        Fin.snoc_eq_cons_rotate (α := ℕ)]
    have h2 := Matrix.det_permute (finRotate (n + 1))
      (Matrix.of fun i l => f l ((Fin.cons t u : Fin (n + 1) → ℕ) i))
    rw [h1, sign_finRotate, Nat.add_sub_cancel] at h2
    have h3 : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = (-1) ^ n := by
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [h3, Int.cast_pow, Int.cast_neg, Int.cast_one] at h2
    rw [← h2, det_rows]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have hM'det : M'.det = ∑ σ : Perm (Fin (n + 1)), ((Perm.sign σ : ℤ) : ℝ)
      * ((∏ i : Fin n, ∑' u, cell w i u * f (σ i.castSucc) u) * f (σ (Fin.last n)) t) := by
    rw [det_rows]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [hM', Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have hpt : ∀ u : Fin n → ℕ, (∏ i, cell w i (u i))
      * ((-1) ^ n * (Matrix.of fun i l => f l ((Fin.cons t u : Fin (n + 1) → ℕ) i)).det)
      = ∑ σ : Perm (Fin (n + 1)), ((Perm.sign σ : ℤ) : ℝ)
        * ((∏ i : Fin n, cell w i (u i) * f (σ i.castSucc) (u i)) * f (σ (Fin.last n)) t) := by
    intro u
    rw [hrot, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_mul_distrib]
    ring
  rw [hM'det, tsum_congr hpt,
    Summable.tsum_finsetSum fun σ _ => ((hterm σ).mul_right _).mul_left _]
  refine sum_congr rfl fun σ _ => ?_
  rw [tsum_mul_left, tsum_mul_right,
    tsum_pi_prod (fun i z => cell w i z * f (σ i.castSucc) z) fun i => summable_cell_mul w i (hf _)]

open scoped Classical in
/-- The weight `V` on the increasing configurations. -/
noncomputable def Vm (a : ℕ → ℕ) (n : ℕ) (z : Fin n → ℕ) : ℝ :=
  if StrictMono z then V a n z else 0

theorem abs_Vm_le (a : ℕ → ℕ) (n : ℕ) (w : Fin n → ℕ) :
    |Vm a n w| ≤ n.factorial * ∏ i, ((w i : ℝ) + 1) ^ n := by
  unfold Vm
  split_ifs with h
  · exact abs_V_le a n w h
  · rw [abs_zero]
    positivity

theorem abs_Vm_le_prod (a : ℕ → ℕ) (n : ℕ) (w : Fin n → ℕ) :
    |Vm a n w| ≤ ∏ i, (n.factorial : ℝ) * ((w i : ℝ) + 1) ^ n := by
  refine (abs_Vm_le a n w).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · exact le_self_pow₀ (by exact_mod_cast n.factorial_pos) h.ne'

theorem summable_right (a : ℕ → ℕ) (n : ℕ) (f : Fin n → ℕ → ℝ) (hf : ∀ l, Rapid (f l)) :
    Summable fun z => Vm a n z * (Matrix.of fun i l => f l (z i)).det := by
  refine summable_det_mul _ (fun _ z => (n.factorial : ℝ) * ((z : ℝ) + 1) ^ n)
    (fun _ _ => by positivity) (fun _ l => ?_) (abs_Vm_le_prod a n)
  exact ((hf l n).mul_left (n.factorial : ℝ)).congr fun z => (mul_assoc _ _ _).symm

open scoped Classical in
theorem V_max_eq (a : ℕ → ℕ) (t n : ℕ) (w : Fin n → ℕ) :
    Vm (fun k => max (a k) (t + 1)) n w = if ∀ i, t < w i then Vm a n w else 0 := by
  unfold Vm
  by_cases hw : StrictMono w
  swap
  · simp only [if_neg hw, ite_self]
  simp only [if_pos hw]
  split_ifs with h
  · exact V_max a t n w hw h
  · cases n with
    | zero => exact absurd (fun i : Fin 0 => i.elim0) h
    | succ n =>
      refine V_max_eq_zero a t n w ?_
      by_contra hc
      exact h fun i => (not_le.1 hc).trans_le (hw.monotone (Fin.zero_le _))

open scoped Classical in
/-- The pointwise identity behind the change from `(t, w, u)` to interlacing levels. -/
theorem interlace_eq (a : ℕ → ℕ) (n t : ℕ) (w u : Fin n → ℕ) :
    (if a n ≤ t then 1 else 0)
        * (Vm (fun k => max (a k) (t + 1)) n w * ∏ i, cell w i (u i))
      = if StrictMono (Fin.cons t u : Fin (n + 1) → ℕ) ∧ a n ≤ t ∧ w ∈ Fintype.piFinset
          (fun i : Fin n => Ioc ((Fin.cons t u : Fin (n + 1) → ℕ) i.castSucc)
            ((Fin.cons t u : Fin (n + 1) → ℕ) i.succ))
        then V a n w else 0 := by
  set z : Fin (n + 1) → ℕ := Fin.cons t u with hz
  have hzs : ∀ i : Fin n, z i.succ = u i := fun i => by simp [hz]
  have hz0 : z 0 = t := rfl
  have hcell : ∏ i, cell w i (u i)
      = if ∀ i, w i ≤ u i ∧ ∀ j, i < j → u i < w j then 1 else 0 := by
    unfold cell
    rw [prod_boole]
    simp
  have key : (StrictMono w ∧ (∀ i, t < w i) ∧ ∀ i, w i ≤ u i ∧ ∀ j, i < j → u i < w j)
      ↔ (StrictMono z ∧ ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ) := by
    constructor
    · rintro ⟨_, ht, hc⟩
      have hint : ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ := by
        intro i
        refine ⟨?_, (hc i).1.trans_eq (hzs i).symm⟩
        obtain ⟨m, hm⟩ := i
        cases m with
        | zero => exact ht _
        | succ m =>
          have e : (⟨m + 1, hm⟩ : Fin n).castSucc = (⟨m, by omega⟩ : Fin n).succ := by
            ext
            simp
          rw [e, hzs]
          exact (hc _).2 _ (Fin.lt_def.2 (Nat.lt_succ_self m))
      exact ⟨Fin.strictMono_iff_lt_succ.2 fun i => (hint i).1.trans_le (hint i).2, hint⟩
    · rintro ⟨hsz, hint⟩
      refine ⟨strictMono_of_interlace hsz hint, fun i => ?_, fun i => ?_⟩
      · exact (hz0 ▸ hsz.monotone (Fin.zero_le i.castSucc)).trans_lt (hint i).1
      · refine ⟨(hint i).2.trans_eq (hzs i), fun j hij => ?_⟩
        have h1 : z i.succ ≤ z j.castSucc := by
          refine hsz.monotone ?_
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt hij
        rw [hzs] at h1
        exact h1.trans_lt (hint j).1
  have hmem : w ∈ Fintype.piFinset (fun i : Fin n => Ioc (z i.castSucc) (z i.succ))
      ↔ ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ := by
    simp [Fintype.mem_piFinset]
  rw [V_max_eq, hcell]
  unfold Vm
  by_cases ha : a n ≤ t
  swap
  · rw [if_neg ha, zero_mul, if_neg fun h => ha h.2.1]
  rw [if_pos ha, one_mul]
  by_cases h : StrictMono z ∧ ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ
  · obtain ⟨h1, h2, h3⟩ := key.2 h
    rw [if_pos h2, if_pos h1, if_pos h3, mul_one, if_pos ⟨h.1, ha, hmem.2 h.2⟩]
  · rw [if_neg (fun h' : StrictMono z ∧ a n ≤ t ∧ _ => h ⟨h'.1, hmem.1 h'.2.2⟩)]
    split_ifs with h2 h1 h3
    · exact absurd (key.1 ⟨h1, h2, h3⟩) h
    all_goals simp

open scoped Classical in
set_option maxHeartbeats 6000000 in
/-- **Sasamoto's identity.** -/
theorem tsum_W_det : ∀ (n : ℕ) (a : ℕ → ℕ) (f : Fin n → ℕ → ℝ), (∀ l, Rapid (f l)) →
    ∑' x, W a n x * (tailMatrix n f x).det
      = ∑' z, Vm a n z * (Matrix.of fun i l => f l (z i)).det := by
  intro n
  induction n with
  | zero =>
    intro a f _
    refine tsum_congr fun x => ?_
    have h1 : StrictAnti x := fun i => i.elim0
    have h2 : StrictMono x := fun i => i.elim0
    simp [W, Vm, V, h1, h2]
  | succ n ih =>
    intro a f hf
    set F : (Fin (n + 1) → ℕ) → ℝ := fun z => (Matrix.of fun i l => f l (z i)).det with hF
    set P : ℕ → (Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun t w u =>
      (if a n ≤ t then 1 else 0) * (Vm (fun k => max (a k) (t + 1)) n w * ∏ i, cell w i (u i))
        * ((-1) ^ n * F (Fin.cons t u)) with hP
    -- absolute convergence of the sum over `(t, u, w)`
    have hsumF : Summable fun p : ℕ × (Fin n → ℕ) =>
        (n.factorial : ℝ) * (∏ i, ((p.2 i : ℝ) + 1) ^ (n + 1))
          * |F (Fin.cons p.1 p.2)| := by
      set M : (Fin (n + 1) → ℕ) → ℝ := fun z =>
        (n.factorial : ℝ) * ∏ i : Fin n, ((z i.succ : ℝ) + 1) ^ (n + 1) with hM
      have hMle : ∀ z, |M z| ≤ ∏ i : Fin (n + 1), (n.factorial : ℝ) * ((z i : ℝ) + 1) ^ (n + 1) := by
        intro z
        have h0 : 0 ≤ M z := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => by positivity)
        have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
        have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) * ((z 0 : ℝ) + 1) ^ (n + 1) := by
          refine one_le_mul_of_one_le_of_one_le hfac (one_le_pow₀ ?_)
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        rw [abs_of_nonneg h0, Fin.prod_univ_succ, hM]
        have h2 : (n.factorial : ℝ) * ∏ i : Fin n, ((z i.succ : ℝ) + 1) ^ (n + 1)
            ≤ ∏ i : Fin n, (n.factorial : ℝ) * ((z i.succ : ℝ) + 1) ^ (n + 1) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            simp
          · exact mul_le_mul_of_nonneg_right (le_self_pow₀ hfac h.ne')
              (prod_nonneg fun _ _ => by positivity)
        exact h2.trans (le_mul_of_one_le_left (prod_nonneg fun _ _ => by positivity) h1)
      have h := summable_det_mul (u := f) M
        (fun _ z => (n.factorial : ℝ) * ((z : ℝ) + 1) ^ (n + 1)) (fun _ _ => by positivity)
        (fun _ l => ((hf l (n + 1)).mul_left (n.factorial : ℝ)).congr
          fun z => (mul_assoc _ _ _).symm) hMle
      have h' := h.abs.comp_injective (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).injective
      refine h'.congr fun p => ?_
      have h0 : 0 ≤ (n.factorial : ℝ) * ∏ i, ((p.2 i : ℝ) + 1) ^ (n + 1) :=
        mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => by positivity)
      change |M (Fin.cons p.1 p.2) * F (Fin.cons p.1 p.2)| = _
      rw [abs_mul]
      simp only [hM, Fin.cons_succ]
      rw [abs_of_nonneg h0]
    have hsum : Summable fun q : (ℕ × (Fin n → ℕ)) × (Fin n → ℕ) => P q.1.1 q.2 q.1.2 := by
      set box : (Fin n → ℕ) → Finset (Fin n → ℕ) := fun u =>
        Fintype.piFinset fun i => range (u i + 1) with hbox
      set R : (ℕ × (Fin n → ℕ)) × (Fin n → ℕ) → ℝ := fun q =>
        if q.2 ∈ box q.1.2 then (n.factorial : ℝ) * (∏ i, ((q.2 i : ℝ) + 1) ^ n)
          * |F (Fin.cons q.1.1 q.1.2)| else 0 with hR
      have hR0 : ∀ q, 0 ≤ R q := by
        intro q
        simp only [hR]
        split_ifs
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (prod_nonneg fun _ _ => by positivity)) (abs_nonneg _)
        · exact le_rfl
      have hRsum : Summable R := by
        refine (summable_prod_of_nonneg hR0).2 ⟨fun p => ?_, ?_⟩
        · exact summable_of_ne_finset_zero (s := box p.2) fun w hw => if_neg hw
        refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun w => hR0 _) (fun p => ?_) hsumF
        have h1 : ∑' w, R (p, w) = ∑ w ∈ box p.2, (n.factorial : ℝ)
            * (∏ i, ((w i : ℝ) + 1) ^ n) * |F (Fin.cons p.1 p.2)| := by
          rw [tsum_eq_sum (s := box p.2) fun w hw => if_neg hw]
          exact sum_congr rfl fun w hw => if_pos hw
        rw [h1, ← sum_mul, ← mul_sum]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (abs_nonneg _)
        rw [hbox, ← prod_univ_sum (fun i => range (p.2 i + 1)) fun _ v => ((v : ℝ) + 1) ^ n]
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
        have : ∀ v ∈ range (p.2 i + 1), ((v : ℝ) + 1) ^ n ≤ ((p.2 i : ℝ) + 1) ^ n := by
          intro v hv
          refine pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.2 ?_) 1) _
          exact Nat.lt_succ_iff.1 (mem_range.1 hv)
        refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
        rw [card_range, nsmul_eq_mul, pow_succ']
        push_cast
        ring
      refine Summable.of_norm_bounded hRsum fun q => ?_
      rw [Real.norm_eq_abs]
      by_cases hc : ∀ i, q.2 i ≤ q.1.2 i
      swap
      · have : ∏ i, cell q.2 i (q.1.2 i) = 0 := by
          obtain ⟨i, hi⟩ := not_forall.1 hc
          exact prod_eq_zero (mem_univ i) (if_neg fun h => hi h.1)
        simp only [hP, this, mul_zero, zero_mul, abs_zero]
        exact hR0 q
      have hmem : q.2 ∈ box q.1.2 :=
        Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (hc i))
      have h1 : |(if a n ≤ q.1.1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h2 : |∏ i, cell q.2 i (q.1.2 i)| ≤ 1 := by
        rw [abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cell_le _ _ _
      have h3 : |((-1 : ℝ)) ^ n| = 1 := by simp
      simp only [hP, hR, if_pos hmem, abs_mul, h3, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
      refine (mul_le_of_le_one_right (abs_nonneg _) h2).trans ?_
      exact abs_Vm_le _ n q.2
    -- the left side
    have hL : ∑' x, W a (n + 1) x * (tailMatrix (n + 1) f x).det
        = ∑' t, ∑' w, ∑' u, P t w u := by
      rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq]
      have hs := (summable_left a (n + 1) f hf).comp_injective
        (Fin.snocEquiv fun _ : Fin (n + 1) => ℕ).injective
      change ∑' c, ((fun x => W a (n + 1) x * (tailMatrix (n + 1) f x).det) ∘
        (Fin.snocEquiv fun _ : Fin (n + 1) => ℕ)) c = _
      rw [hs.tsum_prod]
      refine tsum_congr fun t => ?_
      set a' : ℕ → ℕ := fun k => max (a k) (t + 1) with ha'
      set ind : ℝ := if a n ≤ t then 1 else 0 with hind
      set c : Fin (n + 1) → ℝ := fun j => (-1) ^ (n + (j : ℕ)) * f j t with hc
      set f' : Fin (n + 1) → Fin n → ℕ → ℝ := fun j l => sumFrom (f (j.succAbove l)) with hf'
      have hf'r : ∀ j l, Rapid (f' j l) := fun j l => (hf _).sumFrom
      have h1 : ∀ x : Fin n → ℕ, W a (n + 1) (Fin.snoc x t)
          * (tailMatrix (n + 1) f (Fin.snoc x t)).det
          = ∑ j, ind * c j * (W a' n x * (tailMatrix n (f' j) x).det) := by
        intro x
        rw [W_snoc, det_tailMatrix_snoc, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [hind, hc, hf', ha']
        ring
      change ∑' x : Fin n → ℕ, W a (n + 1) (Fin.snoc x t)
        * (tailMatrix (n + 1) f (Fin.snoc x t)).det = _
      have h2 : ∀ j, Summable fun w =>
          ind * c j * (Vm a' n w * (Matrix.of fun i l => f' j l (w i)).det) := fun j =>
        (summable_right a' n (f' j) (hf'r j)).mul_left _
      rw [tsum_congr h1, Summable.tsum_finsetSum fun j _ =>
        (summable_left a' n (f' j) (hf'r j)).mul_left _]
      have h3 : ∀ j, ∑' x, ind * c j * (W a' n x * (tailMatrix n (f' j) x).det)
          = ∑' w, ind * c j * (Vm a' n w * (Matrix.of fun i l => f' j l (w i)).det) := by
        intro j
        rw [tsum_mul_left, tsum_mul_left, ih a' (f' j) (hf'r j)]
      rw [sum_congr rfl fun j _ => h3 j, ← Summable.tsum_finsetSum fun j _ => h2 j]
      refine tsum_congr fun w => ?_
      have h4 : ∑ j, ind * c j * (Vm a' n w * (Matrix.of fun i l => f' j l (w i)).det)
          = ind * Vm a' n w * (mixMatrix n f w t).det := by
        rw [det_mixMatrix, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [hc, hf']
        ring
      rw [h4]
      by_cases hw : StrictMono w
      swap
      · have : Vm a' n w = 0 := if_neg hw
        simp only [this, mul_zero, zero_mul, hP, ← ha', tsum_zero]
      rw [det_mixMatrix_eq_tsum n f hf hw, ← tsum_mul_left]
      refine tsum_congr fun u => ?_
      simp only [hP, hF, ← ha', ← hind]
      ring
    -- the right side
    have hR : ∑' z, Vm a (n + 1) z * F z = ∑' p : ℕ × (Fin n → ℕ), ∑' w, P p.1 w p.2 := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq]
      refine tsum_congr fun p => ?_
      change Vm a (n + 1) (Fin.cons p.1 p.2) * F (Fin.cons p.1 p.2) = _
      set z : Fin (n + 1) → ℕ := Fin.cons p.1 p.2 with hz
      set box : Finset (Fin n → ℕ) :=
        Fintype.piFinset fun i : Fin n => Ioc (z i.castSucc) (z i.succ) with hbox
      have h1 : ∀ w, P p.1 w p.2 = (if StrictMono z ∧ a n ≤ p.1 ∧ w ∈ box then V a n w else 0)
          * ((-1) ^ n * F z) := by
        intro w
        simp only [hP]
        rw [interlace_eq]
      have h2 : ∑' w, P p.1 w p.2
          = (∑ w ∈ box, if StrictMono z ∧ a n ≤ p.1 ∧ w ∈ box then V a n w else 0)
            * ((-1) ^ n * F z) := by
        rw [tsum_congr h1, tsum_mul_right, tsum_eq_sum (s := box)]
        exact fun w hw => if_neg fun h => hw h.2.2
      have hz0 : z 0 = p.1 := rfl
      rw [h2]
      unfold Vm
      by_cases hsz : StrictMono z
      swap
      · rw [if_neg hsz, zero_mul, sum_eq_zero fun w _ => if_neg fun h => hsz h.1, zero_mul]
      rw [if_pos hsz]
      have hV : V a (n + 1) z = if a n ≤ z 0 then (-1) ^ n * ∑ w ∈ box, V a n w else 0 := by
        rw [V]
      rw [hV, hz0]
      by_cases ha : a n ≤ p.1
      swap
      · rw [if_neg ha, zero_mul, sum_eq_zero fun w _ => if_neg fun h => ha h.2.1, zero_mul]
      rw [if_pos ha, sum_congr rfl fun w hw =>
        if_pos (⟨hsz, ha, hw⟩ : StrictMono z ∧ a n ≤ p.1 ∧ w ∈ box)]
      ring
    change _ = ∑' z, Vm a (n + 1) z * F z
    clear_value P F
    rw [hL, hR, Summable.tsum_prod (f := fun p : ℕ × (Fin n → ℕ) => ∑' w, P p.1 w p.2)
      hsum.prod]
    · refine tsum_congr fun t => ?_
      have ht : Summable fun q : (Fin n → ℕ) × (Fin n → ℕ) => P t q.2 q.1 := by
        have hinj : Function.Injective fun q : (Fin n → ℕ) × (Fin n → ℕ) => ((t, q.1), q.2) := by
          intro q q' h
          simp only [Prod.mk.injEq, true_and] at h
          exact Prod.ext h.1 h.2
        exact hsum.comp_injective hinj
      exact Summable.tsum_comm (f := fun u w => P t w u) ht

/-- **The sum of Schütz's determinant is one determinant.** -/
theorem tsum_W_det_eq_det (n : ℕ) (a : ℕ → ℕ) (f : Fin n → ℕ → ℝ) (hf : ∀ l, Rapid (f l)) :
    ∑' x, W a n x * (tailMatrix n f x).det
      = (Matrix.of fun k l => ∑' z, g a n k z * f l z).det := by
  classical
  rw [tsum_W_det n a f hf,
    ← andreief (g a n) f (fun z => ((z : ℝ) + 1) ^ n) (fun _ => by positivity)
      (fun k z => abs_g_le a n k z) (fun l => hf l n)]
  refine tsum_congr fun z => ?_
  unfold Vm
  by_cases h : StrictMono z
  · rw [if_pos h, if_pos h, V_eq_det a n z h]
  · rw [if_neg h, if_neg h, zero_mul]

end FiniteRangeExclusion.Tasep

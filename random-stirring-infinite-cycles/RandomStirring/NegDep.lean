/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# The product inequality for adaptive readers of independent coins

Coins `ω : K → Bool` are independent. Reader `t` looks at coins one after the other, each at most
once, the next one chosen from what it has seen, and then knows a number `v t ω ≥ 0`. If flipping a
coin that two readers have seen leaves `∏ t, v t` unchanged, then `E ∏ v ≤ ∏ E v`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace RandomStirring.NegDep

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Flip coin `k`. -/
def flip (k : K) (ω : K → Bool) : K → Bool := Function.update ω k (!ω k)

/-- The pictures that agree with `ω` on the coins in `A`. -/
def cyl (A : Finset K) (ω : K → Bool) : Finset (K → Bool) :=
  univ.filter fun ω' => ∀ k ∈ A, ω' k = ω k

lemma mem_cyl {A : Finset K} {ω ω' : K → Bool} : ω' ∈ cyl A ω ↔ ∀ k ∈ A, ω' k = ω k := by
  simp [cyl]

lemma self_mem_cyl (A : Finset K) (ω : K → Bool) : ω ∈ cyl A ω := mem_cyl.2 fun _ _ => rfl

lemma cyl_congr {A : Finset K} {ω ω' : K → Bool} (h : ∀ k ∈ A, ω' k = ω k) :
    cyl A ω' = cyl A ω := by
  ext x
  simp only [mem_cyl]
  exact forall₂_congr fun k hk => by rw [h k hk]

@[simp] lemma flip_apply_self (k : K) (ω : K → Bool) : flip k ω k = !ω k := by simp [flip]

lemma flip_apply_ne {k j : K} (h : j ≠ k) (ω : K → Bool) : flip k ω j = ω j := by
  simp [flip, h]

lemma flip_flip (k : K) (ω : K → Bool) : flip k (flip k ω) = ω := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [flip_apply_ne h]

variable (w : K → Bool → ℝ)

/-- The probability of a picture. -/
def prob (ω : K → Bool) : ℝ := ∏ k, w k (ω k)

lemma sum_cyl_prob (hsum : ∀ k, w k true + w k false = 1) (A : Finset K) (ω : K → Bool) :
    ∑ ω' ∈ cyl A ω, prob w ω' = ∏ k ∈ A, w k (ω k) := by
  have h : cyl A ω = Fintype.piFinset fun k => if k ∈ A then {ω k} else univ := by
    ext x
    rw [mem_cyl, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    by_cases hk : k ∈ A <;> simp [hk]
  rw [h]
  unfold prob
  rw [← Finset.prod_univ_sum (fun k => if k ∈ A then ({ω k} : Finset Bool) else univ)
    (fun k b => w k b)]
  have h2 : ∀ k, (∑ b ∈ if k ∈ A then ({ω k} : Finset Bool) else univ, w k b)
      = if k ∈ A then w k (ω k) else 1 := by
    intro k
    by_cases hk : k ∈ A
    · simp [hk]
    · simp [hk, hsum k]
  rw [Finset.prod_congr rfl fun k _ => h2 k, Fintype.prod_ite_mem]

/-- Averaging over the cylinders of a stopping set. -/
lemma tower (hpos : ∀ k b, 0 < w k b) (hsum : ∀ k, w k true + w k false = 1)
    (B : (K → Bool) → Finset K) (hB : ∀ ω ω', (∀ k ∈ B ω, ω' k = ω k) → B ω' = B ω)
    (a : (K → Bool) → ℝ) :
    ∑ ω, a ω = ∑ ω, prob w ω / (∏ k ∈ B ω, w k (ω k)) * ∑ ω' ∈ cyl (B ω) ω, a ω' := by
  have key : ∀ ω ω', ω' ∈ cyl (B ω) ω ↔ ω ∈ cyl (B ω') ω' := by
    intro ω ω'
    constructor
    · intro h
      rw [mem_cyl] at h ⊢
      rw [hB ω ω' h]
      exact fun k hk => (h k hk).symm
    · intro h
      rw [mem_cyl] at h ⊢
      rw [hB ω' ω h]
      exact fun k hk => (h k hk).symm
  calc ∑ ω', a ω'
      = ∑ ω', ∑ ω ∈ cyl (B ω') ω', prob w ω / (∏ k ∈ B ω', w k (ω' k)) * a ω' := by
        refine sum_congr rfl fun ω' _ => ?_
        rw [← sum_mul, ← sum_div, sum_cyl_prob w hsum,
          div_self (prod_pos fun k _ => hpos _ _).ne', one_mul]
    _ = ∑ ω, ∑ ω' ∈ cyl (B ω) ω, prob w ω / (∏ k ∈ B ω, w k (ω k)) * a ω' := by
        rw [sum_comm' (t' := univ) (s' := fun ω => cyl (B ω) ω)]
        · refine sum_congr rfl fun ω _ => sum_congr rfl fun ω' hω' => ?_
          have h := mem_cyl.1 hω'
          rw [hB ω ω' h]
          congr 2
          exact prod_congr rfl fun k hk => by rw [h k hk]
        · intro ω' ω
          simp only [mem_univ, true_and, and_true]
          exact (key ω ω').symm
    _ = _ := sum_congr rfl fun ω _ => (mul_sum _ _ _).symm

/-- The readers: their reading lists and their numbers. -/
structure Readers (K : Type*) [DecidableEq K] (m : ℕ) where
  rd : Fin m → (K → Bool) → List K
  v : Fin m → (K → Bool) → ℝ
  nodup : ∀ t ω, (rd t ω).Nodup
  stop : ∀ t ω ω' j, (∀ k ∈ (rd t ω).take j, ω' k = ω k) →
    (rd t ω').take (j + 1) = (rd t ω).take (j + 1)
  v_nonneg : ∀ t ω, 0 ≤ v t ω
  det : ∀ t ω ω', (∀ k ∈ rd t ω, ω' k = ω k) → v t ω' = v t ω
  exch : ∀ ω k s t, s ≠ t → k ∈ rd s ω → k ∈ rd t ω →
    ∏ u, v u (flip k ω) = ∏ u, v u ω

namespace Readers

variable {m : ℕ} (R : Readers K m)

lemma rd_eq {t : Fin m} {ω ω' : K → Bool} (h : ∀ k ∈ R.rd t ω, ω' k = ω k) :
    R.rd t ω' = R.rd t ω := by
  have := R.stop t ω ω' (R.rd t ω).length (by rwa [List.take_length])
  rw [List.take_of_length_le (Nat.le_succ (R.rd t ω).length)] at this
  have hl : (R.rd t ω').length ≤ (R.rd t ω).length := by
    have := congrArg List.length this
    rw [List.length_take] at this
    omega
  rwa [List.take_of_length_le (by omega)] at this

lemma notMem_take {t : Fin m} {ω : K → Bool} {j : ℕ} (h : j < (R.rd t ω).length) :
    (R.rd t ω)[j] ∉ (R.rd t ω).take j := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_take] at he
  rw [List.length_take] at hi
  have := (R.nodup t ω).getElem_inj_iff.1 he
  omega

/-- Flipping the next coin keeps the list up to it. -/
lemma take_flip {t : Fin m} {ω : K → Bool} {j : ℕ} (h : j < (R.rd t ω).length) :
    (R.rd t (flip (R.rd t ω)[j] ω)).take (j + 1) = (R.rd t ω).take (j + 1) :=
  R.stop t ω _ j fun k hk =>
    flip_apply_ne (fun e => R.notMem_take h (by rw [← e]; exact hk)) ω

lemma mem_rd_flip {t : Fin m} {ω : K → Bool} {k : K} (h : k ∈ R.rd t ω) :
    k ∈ R.rd t (flip k ω) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  have h1 := R.take_flip hj
  have h2 : (R.rd t ω)[j] ∈ (R.rd t ω).take (j + 1) :=
    List.mem_iff_getElem.2 ⟨j, by rw [List.length_take]; omega, List.getElem_take⟩
  rw [← h1] at h2
  exact List.mem_of_mem_take h2

/-- The coins read by the readers before number `n`. -/
def seen (n : ℕ) (ω : K → Bool) : Finset K :=
  (univ.filter fun s : Fin m => s.val < n).biUnion fun s => (R.rd s ω).toFinset

lemma mem_seen {n : ℕ} {ω : K → Bool} {k : K} :
    k ∈ R.seen n ω ↔ ∃ s : Fin m, s.val < n ∧ k ∈ R.rd s ω := by
  simp [seen]

@[simp] lemma seen_zero (ω : K → Bool) : R.seen 0 ω = ∅ := by
  ext k; simp [mem_seen]

lemma seen_succ {n : ℕ} (hn : n < m) (ω : K → Bool) :
    R.seen (n + 1) ω = R.seen n ω ∪ (R.rd ⟨n, hn⟩ ω).toFinset := by
  ext k
  simp only [mem_union, mem_seen, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
    · exact Or.inl ⟨s, h, hk⟩
    · have : s = ⟨n, hn⟩ := Fin.ext h
      exact Or.inr (this ▸ hk)
  · rintro (⟨s, hs, hk⟩ | hk)
    · exact ⟨s, by omega, hk⟩
    · exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, hk⟩

lemma seen_eq {n : ℕ} {ω ω' : K → Bool} (h : ∀ k ∈ R.seen n ω, ω' k = ω k) :
    R.seen n ω' = R.seen n ω := by
  unfold seen
  refine biUnion_congr rfl fun s hs => ?_
  have hs' : s.val < n := (mem_filter.1 hs).2
  rw [R.rd_eq fun k hk => h k (R.mem_seen.2 ⟨s, hs', hk⟩)]

variable (w : K → Bool → ℝ)

/-- The product of the numbers. -/
def total (ω : K → Bool) : ℝ := ∏ u, R.v u ω

lemma total_nonneg (ω : K → Bool) : 0 ≤ R.total ω := prod_nonneg fun t _ => R.v_nonneg t ω

/-- The mean of the product. -/
def Z : ℝ := ∑ ω, prob w ω * R.total ω

/-- The law with density `total / Z`. -/
noncomputable def μ (ω : K → Bool) : ℝ := prob w ω * R.total ω / R.Z w

/-- The mass of a cylinder under `μ`. -/
noncomputable def mm (A : Finset K) (ω : K → Bool) : ℝ := ∑ ω' ∈ cyl A ω, R.μ w ω'

/-- The density of `μ` against the coins on a cylinder. -/
noncomputable def ratio (A : Finset K) (ω : K → Bool) : ℝ := R.mm w A ω / ∏ k ∈ A, w k (ω k)

variable {w}

lemma prob_pos (hpos : ∀ k b, 0 < w k b) (ω : K → Bool) : 0 < prob w ω :=
  prod_pos fun _ _ => hpos _ _

lemma μ_nonneg (hpos : ∀ k b, 0 < w k b) (hZ : 0 < R.Z w) (ω : K → Bool) : 0 ≤ R.μ w ω :=
  div_nonneg (mul_nonneg (prob_pos hpos ω).le (R.total_nonneg ω)) hZ.le

lemma sum_μ (hZ : 0 < R.Z w) : ∑ ω, R.μ w ω = 1 := by
  unfold μ
  rw [← sum_div]
  exact div_self hZ.ne'

lemma mm_nonneg (hpos : ∀ k b, 0 < w k b) (hZ : 0 < R.Z w) (A : Finset K) (ω : K → Bool) :
    0 ≤ R.mm w A ω := sum_nonneg fun _ _ => R.μ_nonneg hpos hZ _

lemma mm_pos (hpos : ∀ k b, 0 < w k b) (hZ : 0 < R.Z w) (A : Finset K) {ω : K → Bool}
    (h : 0 < R.μ w ω) : 0 < R.mm w A ω :=
  lt_of_lt_of_le h (single_le_sum (f := R.μ w) (fun x _ => R.μ_nonneg hpos hZ x) (self_mem_cyl A ω))

lemma mm_congr {A : Finset K} {ω ω' : K → Bool} (h : ∀ k ∈ A, ω' k = ω k) :
    R.mm w A ω' = R.mm w A ω := by
  unfold mm; rw [cyl_congr h]

lemma mm_empty (hZ : 0 < R.Z w) (ω : K → Bool) : R.mm w ∅ ω = 1 := by
  have : cyl (∅ : Finset K) ω = univ := by ext; simp [mem_cyl]
  unfold mm
  rw [this, R.sum_μ hZ]

/-- A cylinder splits according to one further coin. -/
lemma cyl_split {A : Finset K} {k : K} (hk : k ∉ A) (ω : K → Bool) (b : Bool) :
    (cyl A ω).filter (fun ω' => ω' k = b) = cyl (insert k A) (Function.update ω k b) := by
  ext x
  simp only [mem_filter, mem_cyl, forall_mem_insert, Function.update_self]
  rw [and_comm]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne (fun e => hk (by rw [← e]; exact hj))]

lemma mm_split {A : Finset K} {k : K} (hk : k ∉ A) (ω : K → Bool) :
    ∑ b, R.mm w (insert k A) (Function.update ω k b) = R.mm w A ω := by
  unfold mm
  rw [← sum_fiberwise (cyl A ω) (fun ω' => ω' k)]
  exact sum_congr rfl fun b _ => by rw [cyl_split hk]

/-- The conditional probability of the value of coin number `j` of reader `t`. -/
noncomputable def cnd (t : Fin m) (j : ℕ) (k : K) (ω : K → Bool) : ℝ :=
  R.mm w (insert k ((R.rd t ω).take j).toFinset) ω / R.mm w ((R.rd t ω).take j).toFinset ω

lemma toFinset_take_succ {l : List K} {j : ℕ} (h : j < l.length) :
    (l.take (j + 1)).toFinset = insert l[j] (l.take j).toFinset := by
  rw [List.take_succ_eq_append_getElem h, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.union_comm, ← Finset.insert_eq]

/-- Coins that another reader has seen: their conditional law is, on average, the coin itself. -/
lemma sum_seen (hpos : ∀ k b, 0 < w k b) (hsum : ∀ k, w k true + w k false = 1)
    (hZ : 0 < R.Z w) (t : Fin m) (j : ℕ) (k0 : K) :
    ∑ ω ∈ univ.filter (fun ω => ∃ h : j < (R.rd t ω).length,
        (R.rd t ω)[j] ∈ R.seen t.val ω ∧ (R.rd t ω)[j] = k0),
      R.μ w ω * (R.cnd (w := w) t j k0 ω / w k0 (ω k0) - 1) ≤ 0 := by
  set H := univ.filter (fun ω => ∃ h : j < (R.rd t ω).length,
    (R.rd t ω)[j] ∈ R.seen t.val ω ∧ (R.rd t ω)[j] = k0) with hH
  set φ := fun ω => R.μ w ω * (R.cnd (w := w) t j k0 ω / w k0 (ω k0) - 1) with hφ
  have take_eq : ∀ ω ∈ H, (R.rd t (flip k0 ω)).take (j + 1) = (R.rd t ω).take (j + 1) := by
    intro ω hω
    obtain ⟨h, _, hk⟩ := (mem_filter.1 hω).2
    subst hk
    exact R.take_flip h
  have mem_flip : ∀ ω ∈ H, flip k0 ω ∈ H := by
    intro ω hω
    have hte := take_eq ω hω
    obtain ⟨h, hs, hk⟩ := (mem_filter.1 hω).2
    have h' : j < (R.rd t (flip k0 ω)).length := by
      have := congrArg List.length hte
      simp only [List.length_take] at this
      omega
    have hk' : (R.rd t (flip k0 ω))[j] = k0 := by
      have h1 := List.getElem_take (xs := R.rd t (flip k0 ω)) (j := j + 1) (i := j)
        (h := by rw [List.length_take]; omega)
      have h2 := List.getElem_take (xs := R.rd t ω) (j := j + 1) (i := j)
        (h := by rw [List.length_take]; omega)
      exact h1.symm.trans ((List.getElem_of_eq hte _).trans (h2.trans hk))
    refine mem_filter.2 ⟨mem_univ _, h', ?_, hk'⟩
    rw [hk', R.mem_seen]
    rw [hk, R.mem_seen] at hs
    obtain ⟨s, hs1, hs2⟩ := hs
    exact ⟨s, hs1, R.mem_rd_flip hs2⟩
  have pair : ∀ ω ∈ H, φ ω + φ (flip k0 ω) ≤ 0 := by
    intro ω hω
    obtain ⟨h, hs, hk⟩ := (mem_filter.1 hω).2
    have hnot : k0 ∉ ((R.rd t ω).take j).toFinset := by
      rw [List.mem_toFinset, ← hk]; exact R.notMem_take h
    have hA : (R.rd t (flip k0 ω)).take j = (R.rd t ω).take j := by
      have := congrArg (List.take j) (take_eq ω hω)
      simpa [List.take_take] using this
    have hagree : ∀ i ∈ ((R.rd t ω).take j).toFinset, flip k0 ω i = ω i := fun i hi =>
      flip_apply_ne (fun e => hnot (by rw [← e]; exact hi)) ω
    have htot : R.total (flip k0 ω) = R.total ω := by
      rw [hk, R.mem_seen] at hs
      obtain ⟨s, hs1, hs2⟩ := hs
      refine R.exch ω k0 s t (fun e => ?_) hs2 (hk ▸ List.getElem_mem h)
      rw [e] at hs1
      exact lt_irrefl _ hs1
    set Q := ∏ i ∈ univ.erase k0, w i (ω i) with hQ
    have hQ0 : 0 ≤ Q := prod_nonneg fun _ _ => (hpos _ _).le
    have p1 : prob w ω = w k0 (ω k0) * Q :=
      (mul_prod_erase univ (fun i => w i (ω i)) (mem_univ k0)).symm
    have p2 : prob w (flip k0 ω) = w k0 (!ω k0) * Q := by
      unfold prob
      rw [← mul_prod_erase univ (fun i => w i (flip k0 ω i)) (mem_univ k0), flip_apply_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [flip_apply_ne (ne_of_mem_erase hi)]
    have c2 : R.cnd (w := w) t j k0 (flip k0 ω)
        = R.mm w (insert k0 ((R.rd t ω).take j).toFinset) (flip k0 ω)
          / R.mm w ((R.rd t ω).take j).toFinset ω := by
      unfold cnd
      rw [hA, R.mm_congr hagree]
    have hcc : R.cnd (w := w) t j k0 ω + R.cnd (w := w) t j k0 (flip k0 ω) ≤ 1 := by
      rw [c2]
      unfold cnd
      rw [← add_div]
      refine div_le_one_of_le₀ (le_of_eq ?_) (R.mm_nonneg hpos hZ _ _)
      rw [← R.mm_split hnot ω, Fintype.sum_bool]
      have e1 : Function.update ω k0 (ω k0) = ω := Function.update_eq_self _ _
      have e2 : flip k0 ω = Function.update ω k0 (!ω k0) := rfl
      rw [e2]
      cases hb : ω k0
      · rw [hb] at e1
        rw [e1, add_comm]; rfl
      · rw [hb] at e1
        rw [e1]; rfl
    have hw1 := (hpos k0 (ω k0)).ne'
    have hw2 := (hpos k0 (!ω k0)).ne'
    have hww : w k0 (ω k0) + w k0 (!ω k0) = 1 := by
      cases ω k0
      · rw [add_comm]; exact hsum k0
      · exact hsum k0
    have key : φ ω + φ (flip k0 ω) = R.total ω * Q / R.Z w *
        (R.cnd (w := w) t j k0 ω + R.cnd (w := w) t j k0 (flip k0 ω)
          - (w k0 (ω k0) + w k0 (!ω k0))) := by
      simp only [hφ, μ, flip_apply_self, htot, p1, p2]
      field_simp
      ring
    rw [key, hww]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (R.total_nonneg _) hQ0) hZ.le) (by linarith)
  have hinv : ∑ ω ∈ H, φ (flip k0 ω) = ∑ ω ∈ H, φ ω :=
    sum_bij' (fun ω _ => flip k0 ω) (fun ω _ => flip k0 ω) mem_flip mem_flip
      (fun ω _ => flip_flip _ _) (fun ω _ => flip_flip _ _) (fun _ _ => rfl)
  have := sum_nonpos pair
  rw [sum_add_distrib, hinv] at this
  show ∑ ω ∈ H, φ ω ≤ 0
  linarith

/-- Coins that nobody has seen yet. -/
lemma sum_fresh (hpos : ∀ k b, 0 < w k b) (hsum : ∀ k, w k true + w k false = 1)
    (hZ : 0 < R.Z w) (t : Fin m) (j : ℕ) (a : (K → Bool) → ℝ)
    (ha : ∀ ω (h : j < (R.rd t ω).length), (R.rd t ω)[j] ∉ R.seen t.val ω →
      a ω = R.μ w ω * (R.cnd (w := w) t j (R.rd t ω)[j] ω /
        (R.mm w (insert (R.rd t ω)[j] (R.seen t.val ω ∪ ((R.rd t ω).take j).toFinset)) ω /
          R.mm w (R.seen t.val ω ∪ ((R.rd t ω).take j).toFinset) ω) - 1))
    (ha0 : ∀ ω, (∀ h : j < (R.rd t ω).length, (R.rd t ω)[j] ∈ R.seen t.val ω) → a ω = 0) :
    ∑ ω, a ω ≤ 0 := by
  set B := fun ω => R.seen t.val ω ∪ ((R.rd t ω).take j).toFinset with hBdef
  have hstable : ∀ ω ω', (∀ k ∈ B ω, ω' k = ω k) →
      R.seen t.val ω' = R.seen t.val ω ∧ (R.rd t ω').take (j + 1) = (R.rd t ω).take (j + 1) := by
    intro ω ω' h
    refine ⟨R.seen_eq fun k hk => h k (mem_union_left _ hk), R.stop t ω ω' j fun k hk => ?_⟩
    exact h k (mem_union_right _ (List.mem_toFinset.2 hk))
  have htake : ∀ ω ω', (∀ k ∈ B ω, ω' k = ω k) →
      (R.rd t ω').take j = (R.rd t ω).take j := by
    intro ω ω' h
    have := congrArg (List.take j) (hstable ω ω' h).2
    simpa [List.take_take] using this
  have hB : ∀ ω ω', (∀ k ∈ B ω, ω' k = ω k) → B ω' = B ω := by
    intro ω ω' h
    simp only [hBdef]
    rw [(hstable ω ω' h).1, htake ω ω' h]
  rw [tower w hpos hsum B hB]
  refine sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (prob_pos hpos ω).le (prod_nonneg fun _ _ => (hpos _ _).le)) ?_
  have hlen : ∀ ω' ∈ cyl (B ω) ω, (j < (R.rd t ω').length ↔ j < (R.rd t ω).length) := by
    intro ω' hω'
    have := congrArg List.length (hstable ω ω' (mem_cyl.1 hω')).2
    simp only [List.length_take] at this
    omega
  have hget : ∀ ω' ∈ cyl (B ω) ω, ∀ (h : j < (R.rd t ω).length)
      (h' : j < (R.rd t ω').length), (R.rd t ω')[j] = (R.rd t ω)[j] := by
    intro ω' hω' h h'
    have e := (hstable ω ω' (mem_cyl.1 hω')).2
    have h1 := List.getElem_take (xs := R.rd t ω') (j := j + 1) (i := j)
      (h := by rw [List.length_take]; omega)
    have h2 := List.getElem_take (xs := R.rd t ω) (j := j + 1) (i := j)
      (h := by rw [List.length_take]; omega)
    rw [← h1, ← h2]
    exact List.getElem_of_eq e _
  by_cases hfresh : ∃ h : j < (R.rd t ω).length, (R.rd t ω)[j] ∉ R.seen t.val ω
  swap
  · push Not at hfresh
    refine le_of_eq (sum_eq_zero fun ω' hω' => ha0 ω' fun h' => ?_)
    have h := (hlen ω' hω').1 h'
    rw [hget ω' hω' h h', (hstable ω ω' (mem_cyl.1 hω')).1]
    exact hfresh h
  obtain ⟨h, hns⟩ := hfresh
  set k := (R.rd t ω)[j] with hk
  set A := ((R.rd t ω).take j).toFinset with hA
  have hkA : k ∉ A := by rw [hA, List.mem_toFinset]; exact R.notMem_take h
  have hkB : k ∉ B ω := by
    simp only [hBdef, mem_union, not_or]
    exact ⟨hns, hkA⟩
  set cb := fun b => R.mm w (insert k A) (Function.update ω k b) / R.mm w A ω with hcb
  set mb := fun b => R.mm w (insert k (B ω)) (Function.update ω k b) with hmb
  have hfib : ∀ b, ∑ ω' ∈ (cyl (B ω) ω).filter (fun ω' => ω' k = b), a ω'
      ≤ cb b * R.mm w (B ω) ω - mb b := by
    intro b
    have hmbsum : ∑ ω' ∈ (cyl (B ω) ω).filter (fun ω' => ω' k = b), R.μ w ω' = mb b := by
      rw [cyl_split hkB]; rfl
    have hval : ∀ ω' ∈ (cyl (B ω) ω).filter (fun ω' => ω' k = b),
        a ω' = R.μ w ω' * (cb b / (mb b / R.mm w (B ω) ω) - 1) := by
      intro ω' hω'
      obtain ⟨hc, hb⟩ := mem_filter.1 hω'
      have hag := mem_cyl.1 hc
      have h' := (hlen ω' hc).2 h
      have hk' : (R.rd t ω')[j] = k := hget ω' hc h h'
      have hs' := (hstable ω ω' hag).1
      rw [ha ω' h' (by rw [hk', hs']; exact hns), hk']
      have hagA : ∀ i ∈ insert k A, ω' i = Function.update ω k b i := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact hb
        · rw [Function.update_of_ne (fun e => hkA (by rw [← e]; exact hi))]
          exact hag i (mem_union_right _ hi)
      have hagB : ∀ i ∈ insert k (B ω), ω' i = Function.update ω k b i := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact hb
        · rw [Function.update_of_ne (fun e => hkB (by rw [← e]; exact hi))]
          exact hag i hi
      have e1 : R.cnd (w := w) t j k ω' = cb b := by
        unfold cnd
        rw [htake ω ω' hag]
        rw [R.mm_congr hagA, R.mm_congr fun i hi => hag i (mem_union_right _ hi)]
      have e2 : R.seen t.val ω' ∪ ((R.rd t ω').take j).toFinset = B ω := by
        rw [hs', htake ω ω' hag]
      rw [e1, e2, R.mm_congr hagB, R.mm_congr hag]
    rw [sum_congr rfl hval, ← sum_mul, hmbsum]
    have hmb0 : 0 ≤ mb b := R.mm_nonneg hpos hZ _ _
    have hcb0 : 0 ≤ cb b := div_nonneg (R.mm_nonneg hpos hZ _ _) (R.mm_nonneg hpos hZ _ _)
    have hM0 : 0 ≤ R.mm w (B ω) ω := R.mm_nonneg hpos hZ _ _
    rcases hmb0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, sub_zero]
      exact mul_nonneg hcb0 hM0
    · apply le_of_eq
      rw [mul_sub, mul_one]
      congr 1
      rw [div_div_eq_mul_div, mul_div_assoc', mul_comm, mul_div_assoc, div_self h0.ne', mul_one]
  have hsplit : R.mm w (B ω) ω = ∑ b, mb b := (R.mm_split hkB ω).symm
  have hcsum : ∑ b, cb b ≤ 1 := by
    simp only [hcb]
    rw [← sum_div, R.mm_split hkA ω]
    exact div_self_le_one _
  rw [← sum_fiberwise (cyl (B ω) ω) (fun ω' => ω' k)]
  refine (sum_le_sum fun b _ => hfib b).trans ?_
  rw [sum_sub_distrib, ← sum_mul, ← hsplit]
  have := mul_le_mul_of_nonneg_right hcsum (R.mm_nonneg hpos hZ (B ω) ω)
  linarith

/-- **The product inequality.** -/
theorem sum_prob_total_le (hpos : ∀ k b, 0 < w k b) (hsum : ∀ k, w k true + w k false = 1) :
    R.Z w ≤ ∏ t, ∑ ω, prob w ω * R.v t ω := by
  have hE0 : ∀ t, 0 ≤ ∑ ω, prob w ω * R.v t ω := fun t =>
    sum_nonneg fun ω _ => mul_nonneg (prob_pos hpos ω).le (R.v_nonneg t ω)
  rcases (show 0 ≤ R.Z w from
    sum_nonneg fun ω _ => mul_nonneg (prob_pos hpos ω).le (R.total_nonneg ω)).eq_or_lt
    with h0 | hZ
  · rw [← h0]; exact prod_nonneg fun t _ => hE0 t
  set f := fun t ω => R.ratio w (R.rd t ω).toFinset ω with hf
  -- facts at a picture of positive weight
  have hXpos : ∀ ω, 0 < R.μ w ω → 0 < R.total ω := by
    intro ω h
    rcases (R.total_nonneg ω).eq_or_lt with h0 | h0
    · simp [μ, ← h0] at h
    · exact h0
  have hvpos : ∀ ω, 0 < R.μ w ω → ∀ t, 0 < R.v t ω := by
    intro ω h t
    refine (R.v_nonneg t ω).lt_of_ne fun e => ?_
    have : R.total ω = 0 := prod_eq_zero (mem_univ t) e.symm
    exact (hXpos ω h).ne' this
  have hrpos : ∀ ω, 0 < R.μ w ω → ∀ A, 0 < R.ratio w A ω := fun ω h A =>
    div_pos (R.mm_pos hpos hZ A h) (prod_pos fun _ _ => hpos _ _)
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < R.μ w ω := by
    by_contra h
    push Not at h
    have := sum_nonpos (s := univ) fun ω _ => h ω
    rw [R.sum_μ hZ] at this
    linarith
  have hEpos : ∀ t, 0 < ∑ ω, prob w ω * R.v t ω := fun t =>
    lt_of_lt_of_le (mul_pos (prob_pos hpos ω₀) (hvpos ω₀ hω₀ t))
      (single_le_sum (fun ω _ => mul_nonneg (prob_pos hpos ω).le (R.v_nonneg t ω))
        (mem_univ ω₀))
  -- the last step: Gibbs' inequality for each reader
  have gibbs : ∀ t, ∑ ω, R.μ w ω * (Real.log (R.v t ω) - Real.log (f t ω))
      ≤ Real.log (∑ ω, prob w ω * R.v t ω) := by
    intro t
    set E := ∑ ω, prob w ω * R.v t ω with hE
    have hmain : ∑ ω, R.μ w ω * R.v t ω / f t ω ≤ E := by
      have hB : ∀ ω ω', (∀ k ∈ (R.rd t ω).toFinset, ω' k = ω k) →
          (R.rd t ω').toFinset = (R.rd t ω).toFinset := by
        intro ω ω' h
        rw [R.rd_eq fun k hk => h k (List.mem_toFinset.2 hk)]
      rw [tower w hpos hsum _ hB, hE]
      refine sum_le_sum fun ω _ => ?_
      set A := (R.rd t ω).toFinset with hA
      set p := ∏ k ∈ A, w k (ω k) with hp
      have hp0 : 0 < p := prod_pos fun _ _ => hpos _ _
      have hin : ∑ ω' ∈ cyl A ω, R.μ w ω' * R.v t ω' / f t ω'
          = R.mm w A ω * (R.v t ω / (R.mm w A ω / p)) := by
        unfold mm
        rw [sum_mul]
        refine sum_congr rfl fun ω' hω' => ?_
        have hag := mem_cyl.1 hω'
        have h1 : R.v t ω' = R.v t ω := R.det t ω ω' fun k hk => hag k (List.mem_toFinset.2 hk)
        have h2 : f t ω' = R.mm w A ω / p := by
          simp only [hf, ratio]
          rw [hB ω ω' hag, R.mm_congr hag]
          congr 1
          exact prod_congr rfl fun k hk => by rw [hag k hk]
        rw [h1, h2, mul_div_assoc]
        rfl
      have hle : R.mm w A ω * (R.v t ω / (R.mm w A ω / p)) ≤ R.v t ω * p := by
        rcases (R.mm_nonneg hpos hZ A ω).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
          exact mul_nonneg (R.v_nonneg t ω) hp0.le
        · apply le_of_eq
          field_simp
      rw [hin]
      calc prob w ω / p * (R.mm w A ω * (R.v t ω / (R.mm w A ω / p)))
          ≤ prob w ω / p * (R.v t ω * p) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (prob_pos hpos ω).le hp0.le)
        _ = prob w ω * R.v t ω := by field_simp
    have hpt : ∀ ω, R.μ w ω * (Real.log (R.v t ω) - Real.log (f t ω))
        ≤ R.μ w ω * Real.log E + (R.μ w ω * R.v t ω / f t ω / E - R.μ w ω) := by
      intro ω
      rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
      · simp [← h0]
      have hv := hvpos ω h0 t
      have hfp : 0 < f t ω := hrpos ω h0 _
      have hl := Real.log_le_sub_one_of_pos (show 0 < R.v t ω / f t ω / E from
        div_pos (div_pos hv hfp) (hEpos t))
      rw [Real.log_div (div_pos hv hfp).ne' (hEpos t).ne', Real.log_div hv.ne' hfp.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl h0.le
      have e : R.μ w ω * R.v t ω / f t ω / E = R.μ w ω * (R.v t ω / f t ω / E) := by ring
      rw [e]
      nlinarith
    refine (sum_le_sum fun ω _ => hpt ω).trans ?_
    rw [sum_add_distrib, ← sum_mul, R.sum_μ hZ, one_mul, sum_sub_distrib, ← sum_div,
      R.sum_μ hZ]
    have : (∑ ω, R.μ w ω * R.v t ω / f t ω) / E ≤ 1 := (div_le_one (hEpos t)).2 hmain
    linarith
  -- the main step: the readers one by one cost no more than all together
  have main : ∑ ω, R.μ w ω * ∑ t, Real.log (f t ω)
      ≤ ∑ ω, R.μ w ω * Real.log (R.total ω / R.Z w) := by
    set A := fun (t : Fin m) (j : ℕ) (ω : K → Bool) => ((R.rd t ω).take j).toFinset with hA
    set c := fun (t : Fin m) (j : ℕ) (ω : K → Bool) =>
      Real.log (R.ratio w (A t (j + 1) ω) ω) - Real.log (R.ratio w (A t j ω) ω) with hc
    set g := fun (t : Fin m) (j : ℕ) (ω : K → Bool) =>
      Real.log (R.ratio w (R.seen t.val ω ∪ A t (j + 1) ω) ω)
        - Real.log (R.ratio w (R.seen t.val ω ∪ A t j ω) ω) with hg
    have hlen : ∀ t ω, (R.rd t ω).length ≤ Fintype.card K := fun t ω =>
      (R.nodup t ω).length_le_card
    have hratio0 : ∀ ω, R.ratio w ∅ ω = 1 := by
      intro ω
      simp [ratio, R.mm_empty hZ]
    have hfull : ∀ t ω, A t (Fintype.card K) ω = (R.rd t ω).toFinset := by
      intro t ω
      simp only [hA]
      rw [List.take_of_length_le (hlen t ω)]
    have h1 : ∀ t ω, Real.log (f t ω) = ∑ j ∈ range (Fintype.card K), c t j ω := by
      intro t ω
      simp only [hc]
      rw [sum_range_sub (fun j => Real.log (R.ratio w (A t j ω) ω))]
      have : A t 0 ω = ∅ := by simp [hA]
      rw [this, hratio0, Real.log_one, sub_zero, hfull]
    have h2 : ∀ ω, 0 < R.μ w ω → Real.log (R.total ω / R.Z w)
        = ∑ t : Fin m, ∑ j ∈ range (Fintype.card K), g t j ω := by
      intro ω hω
      have hstep : ∀ t : Fin m, ∑ j ∈ range (Fintype.card K), g t j ω
          = Real.log (R.ratio w (R.seen (t.val + 1) ω) ω)
            - Real.log (R.ratio w (R.seen t.val ω) ω) := by
        intro t
        simp only [hg]
        rw [sum_range_sub (fun j => Real.log (R.ratio w (R.seen t.val ω ∪ A t j ω) ω))]
        have : A t 0 ω = ∅ := by simp [hA]
        rw [this, union_empty, hfull, R.seen_succ t.isLt]
      rw [sum_congr rfl fun t _ => hstep t,
        Fin.sum_univ_eq_sum_range (fun n => Real.log (R.ratio w (R.seen (n + 1) ω) ω)
          - Real.log (R.ratio w (R.seen n ω) ω)),
        sum_range_sub (fun n => Real.log (R.ratio w (R.seen n ω) ω)),
        R.seen_zero, hratio0, Real.log_one, sub_zero]
      congr 1
      have hconst : ∀ ω' ∈ cyl (R.seen m ω) ω, R.total ω' = R.total ω := by
        intro ω' hω'
        refine prod_congr rfl fun t _ => R.det t ω ω' fun k hk => ?_
        exact mem_cyl.1 hω' k (R.mem_seen.2 ⟨t, t.isLt, hk⟩)
      have hmm : R.mm w (R.seen m ω) ω
          = R.total ω / R.Z w * ∏ k ∈ R.seen m ω, w k (ω k) := by
        unfold mm
        rw [← sum_cyl_prob w hsum, mul_sum]
        refine sum_congr rfl fun ω' hω' => ?_
        unfold μ
        rw [hconst ω' hω']
        ring
      unfold ratio
      rw [hmm, mul_div_assoc, div_self (prod_pos fun _ _ => hpos _ _).ne', mul_one]
    have step : ∀ (t : Fin m) (j : ℕ), ∑ ω, R.μ w ω * (c t j ω - g t j ω) ≤ 0 := by
      intro t j
      -- the logarithm of a conditional probability over the coin
      have hcl : ∀ ω, 0 < R.μ w ω → ∀ (h : j < (R.rd t ω).length) (S : Finset K),
          (R.rd t ω)[j] ∉ S ∪ A t j ω →
          Real.log (R.ratio w (S ∪ A t (j + 1) ω) ω) - Real.log (R.ratio w (S ∪ A t j ω) ω)
            = Real.log (R.mm w (insert (R.rd t ω)[j] (S ∪ A t j ω)) ω
                / R.mm w (S ∪ A t j ω) ω) - Real.log (w (R.rd t ω)[j] (ω (R.rd t ω)[j])) := by
        intro ω hω h S hk
        have e : S ∪ A t (j + 1) ω = insert (R.rd t ω)[j] (S ∪ A t j ω) := by
          simp only [hA]
          rw [toFinset_take_succ h, union_insert]
        rw [e]
        unfold ratio
        rw [prod_insert hk]
        have m1 := R.mm_pos hpos hZ (insert (R.rd t ω)[j] (S ∪ A t j ω)) hω
        have m2 := R.mm_pos hpos hZ (S ∪ A t j ω) hω
        have p2 : 0 < ∏ k ∈ S ∪ A t j ω, w k (ω k) := prod_pos fun _ _ => hpos _ _
        have q := hpos (R.rd t ω)[j] (ω (R.rd t ω)[j])
        rw [Real.log_div m1.ne' (mul_pos q p2).ne', Real.log_div m2.ne' p2.ne',
          Real.log_div m1.ne' m2.ne', Real.log_mul q.ne' p2.ne']
        ring
      have hkA : ∀ ω (h : j < (R.rd t ω).length), (R.rd t ω)[j] ∉ A t j ω := by
        intro ω h
        simp only [hA, List.mem_toFinset]
        exact R.notMem_take h
      have hshort : ∀ ω, ¬ j < (R.rd t ω).length → A t (j + 1) ω = A t j ω := by
        intro ω h
        simp only [hA]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      set P1 := fun ω => ∃ h : j < (R.rd t ω).length, (R.rd t ω)[j] ∈ R.seen t.val ω with hP1
      rw [← sum_filter_add_sum_filter_not univ P1]
      refine add_nonpos ?_ ?_
      · -- coins already seen
        have hbound : ∀ ω ∈ univ.filter P1, R.μ w ω * (c t j ω - g t j ω)
            ≤ ∑ k0, if (∃ h : j < (R.rd t ω).length,
                (R.rd t ω)[j] ∈ R.seen t.val ω ∧ (R.rd t ω)[j] = k0)
              then R.μ w ω * (R.cnd (w := w) t j k0 ω / w k0 (ω k0) - 1) else 0 := by
          intro ω hω
          obtain ⟨h, hs⟩ := (mem_filter.1 hω).2
          rw [sum_eq_single (R.rd t ω)[j]]
          rotate_left
          · intro k0 _ hk0
            exact if_neg fun ⟨_, _, e⟩ => hk0 e.symm
          · exact fun h => absurd (mem_univ _) h
          rw [if_pos ⟨h, hs, rfl⟩]
          rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
          · simp [← h0]
          refine mul_le_mul_of_nonneg_left ?_ h0.le
          have hg0 : g t j ω = 0 := by
            have : R.seen t.val ω ∪ A t (j + 1) ω = R.seen t.val ω ∪ A t j ω := by
              simp only [hA]
              rw [toFinset_take_succ h, union_insert,
                insert_eq_of_mem (mem_union_left _ hs)]
            simp only [hg, this, sub_self]
          have hc' := hcl ω h0 h ∅ (by rw [empty_union]; exact hkA ω h)
          simp only [empty_union] at hc'
          have hcn : R.cnd (w := w) t j (R.rd t ω)[j] ω
              = R.mm w (insert (R.rd t ω)[j] (A t j ω)) ω / R.mm w (A t j ω) ω := rfl
          have hcpos : 0 < R.cnd (w := w) t j (R.rd t ω)[j] ω := by
            rw [hcn]; exact div_pos (R.mm_pos hpos hZ _ h0) (R.mm_pos hpos hZ _ h0)
          have q := hpos (R.rd t ω)[j] (ω (R.rd t ω)[j])
          rw [hg0, sub_zero]
          simp only [hc]
          rw [hc', ← hcn, ← Real.log_div hcpos.ne' q.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hcpos q)
        refine (sum_le_sum hbound).trans ?_
        rw [sum_comm]
        refine sum_nonpos fun k0 _ => ?_
        rw [← sum_filter]
        have e : (univ.filter P1).filter (fun ω => ∃ h : j < (R.rd t ω).length,
              (R.rd t ω)[j] ∈ R.seen t.val ω ∧ (R.rd t ω)[j] = k0)
            = univ.filter (fun ω => ∃ h : j < (R.rd t ω).length,
              (R.rd t ω)[j] ∈ R.seen t.val ω ∧ (R.rd t ω)[j] = k0) := by
          rw [filter_filter]
          exact filter_congr fun ω _ => ⟨fun h => h.2, fun ⟨h, hs, e⟩ => ⟨⟨h, hs⟩, h, hs, e⟩⟩
        rw [e]
        exact R.sum_seen hpos hsum hZ t j k0
      · -- fresh coins
        set a := fun ω => if h : j < (R.rd t ω).length then
            (if (R.rd t ω)[j] ∈ R.seen t.val ω then 0 else
              R.μ w ω * (R.cnd (w := w) t j (R.rd t ω)[j] ω /
                (R.mm w (insert (R.rd t ω)[j] (R.seen t.val ω ∪ A t j ω)) ω /
                  R.mm w (R.seen t.val ω ∪ A t j ω) ω) - 1))
          else 0 with ha
        have hbound : ∀ ω ∈ univ.filter (fun ω => ¬ P1 ω),
            R.μ w ω * (c t j ω - g t j ω) ≤ a ω := by
          intro ω hω
          have hn := (mem_filter.1 hω).2
          by_cases h : j < (R.rd t ω).length
          swap
          · have : c t j ω - g t j ω = 0 := by
              simp only [hc, hg, hshort ω h, sub_self]
            simp [this, ha, h]
          have hs : (R.rd t ω)[j] ∉ R.seen t.val ω := fun hs => hn ⟨h, hs⟩
          simp only [ha, dif_pos h, if_neg hs]
          rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
          · simp [← h0]
          refine mul_le_mul_of_nonneg_left ?_ h0.le
          have hc' := hcl ω h0 h ∅ (by rw [empty_union]; exact hkA ω h)
          simp only [empty_union] at hc'
          have hg' := hcl ω h0 h (R.seen t.val ω) (by
            rw [mem_union, not_or]; exact ⟨hs, hkA ω h⟩)
          have hcn : R.cnd (w := w) t j (R.rd t ω)[j] ω
              = R.mm w (insert (R.rd t ω)[j] (A t j ω)) ω / R.mm w (A t j ω) ω := rfl
          have hcpos : 0 < R.cnd (w := w) t j (R.rd t ω)[j] ω := by
            rw [hcn]; exact div_pos (R.mm_pos hpos hZ _ h0) (R.mm_pos hpos hZ _ h0)
          have hgpos : 0 < R.mm w (insert (R.rd t ω)[j] (R.seen t.val ω ∪ A t j ω)) ω /
              R.mm w (R.seen t.val ω ∪ A t j ω) ω :=
            div_pos (R.mm_pos hpos hZ _ h0) (R.mm_pos hpos hZ _ h0)
          simp only [hc, hg]
          rw [hc', hg', ← hcn, sub_sub_sub_cancel_right, ← Real.log_div hcpos.ne' hgpos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hcpos hgpos)
        refine (sum_le_sum hbound).trans ?_
        have hsub : ∑ ω ∈ univ.filter (fun ω => ¬ P1 ω), a ω = ∑ ω, a ω := by
          refine sum_subset (filter_subset _ _) fun ω _ hω => ?_
          have : P1 ω := by
            by_contra h
            exact hω (mem_filter.2 ⟨mem_univ _, h⟩)
          obtain ⟨h, hs⟩ := this
          simp [ha, h, hs]
        rw [hsub]
        refine R.sum_fresh hpos hsum hZ t j a (fun ω h hs => ?_) (fun ω h => ?_)
        · simp only [ha, dif_pos h, if_neg hs, hA]
        · simp only [ha]
          split_ifs with h1 h2
          · rfl
          · exact absurd (h h1) h2
          · rfl
    have hL : ∑ ω, R.μ w ω * ∑ t, Real.log (f t ω)
        = ∑ t, ∑ j ∈ range (Fintype.card K), ∑ ω, R.μ w ω * c t j ω := by
      simp only [h1, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_comm
    have hR : ∑ ω, R.μ w ω * Real.log (R.total ω / R.Z w)
        = ∑ t, ∑ j ∈ range (Fintype.card K), ∑ ω, R.μ w ω * g t j ω := by
      have : ∀ ω, R.μ w ω * Real.log (R.total ω / R.Z w)
          = ∑ t : Fin m, ∑ j ∈ range (Fintype.card K), R.μ w ω * g t j ω := by
        intro ω
        rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
        · simp [← h0]
        rw [h2 ω h0, mul_sum]
        simp only [mul_sum]
      simp only [this]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_comm
    rw [hL, hR]
    refine sum_le_sum fun t _ => sum_le_sum fun j _ => ?_
    have := step t j
    simp only [mul_sub, sum_sub_distrib] at this
    linarith
  -- put together
  have hlog : Real.log (R.Z w) ≤ Real.log (∏ t, ∑ ω, prob w ω * R.v t ω) := by
    rw [Real.log_prod fun t _ => (hEpos t).ne']
    have g := sum_le_sum (s := univ) fun t _ => gibbs t
    have e1 : ∑ t, ∑ ω, R.μ w ω * (Real.log (R.v t ω) - Real.log (f t ω))
        = ∑ ω, R.μ w ω * Real.log (R.total ω)
          - ∑ ω, R.μ w ω * ∑ t, Real.log (f t ω) := by
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
      · simp [← h0]
      rw [← mul_sum, sum_sub_distrib, mul_sub]
      congr 2
      exact (Real.log_prod fun t _ => (hvpos ω h0 t).ne').symm
    have e2 : ∑ ω, R.μ w ω * Real.log (R.total ω / R.Z w)
        = ∑ ω, R.μ w ω * Real.log (R.total ω) - Real.log (R.Z w) := by
      have : ∀ ω, R.μ w ω * Real.log (R.total ω / R.Z w)
          = R.μ w ω * Real.log (R.total ω) - R.μ w ω * Real.log (R.Z w) := by
        intro ω
        rcases (R.μ_nonneg hpos hZ ω).eq_or_lt with h0 | h0
        · simp [← h0]
        rw [Real.log_div (hXpos ω h0).ne' hZ.ne', mul_sub]
      simp only [this]
      rw [sum_sub_distrib, ← sum_mul, R.sum_μ hZ, one_mul]
    rw [e1] at g
    rw [e2] at main
    linarith
  exact (Real.log_le_log_iff hZ (prod_pos fun t _ => hEpos t)).1 hlog

end Readers

end RandomStirring.NegDep

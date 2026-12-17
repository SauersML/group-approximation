import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Binary witnesses for long crossings

A path with steps of length at most `8` that reaches a large distance contains a binary tree of points:
at each scale the two halves of the tree are far apart (`crossing_witness`).  The leaves of such a tree
are a sparse set: a ball of radius `r` has at most `(1 + r) ^ α` of them (`admissible_sparse`).  There are
at most `K ^ (2 ^ n)` trees of depth `n` with a given root (`geometric_candidates_count`).
This is the deterministic half of Lemma 5.2 of
OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026).

This file is adapted from OpenAI's Lean proof of the theorem, <https://github.com/openai/math>,
folder `lean/OAI/MathematicalPhysics/Heisenberg`, commit `d8a83e95`, licensed under the Apache
License, Version 2.0. Source: `SpatialClocks`, last part, and `SparseCrossings`, first two parts.
Changes: other division into files, names adjusted to Mathlib v4.32, outer namespace.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace Stirring

namespace Heisenberg.SparseWitness

variable (V : Type*)
def Tree : ℕ → Type _
  | 0 => V
  | n+1 => Tree n × Tree n
variable {V}

def root : {n : ℕ} → Tree V n → V
  | 0, t => t
  | _+1, t => root t.1

def leaves [DecidableEq V] : {n : ℕ} → Tree V n → Finset V
  | 0, t => {t}
  | _+1, t => leaves t.1 ∪ leaves t.2

lemma root_mem [DecidableEq V] {n : ℕ} (t : Tree V n) : root t ∈ leaves t := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih => exact Finset.mem_union_left _ (ih t.1)

variable [PseudoMetricSpace V]

def Admissible (h : ℕ → ℝ) : {n : ℕ} → Tree V n → Prop
  | 0, _ => True
  | n+1, t => Admissible h t.1 ∧ Admissible h t.2 ∧
      dist (root t.1) (root t.2) ≤ h (n+1) + 8 ∧
      ∀ a ∈ leaves t.1, ∀ b ∈ leaves t.2, h (n+1)/4 ≤ dist a b

lemma leaves_disjoint (h : ℕ → ℝ) (hp : ∀ n, 0 < h (n+1))
    {n : ℕ} (t : Tree V (n+1)) (ht : Admissible h t) :
    Disjoint (leaves t.1) (leaves t.2) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hh := ht.2.2.2 a ha a hb
  simp only [dist_self] at hh
  linarith [hp n]

lemma card_leaves (h : ℕ → ℝ) (hp : ∀ n, 0 < h (n+1))
    {n : ℕ} (t : Tree V n) (ht : Admissible h t) : (leaves t).card = 2^n := by
  induction n with
  | zero =>
    change ({(show V from t)} : Finset V).card = 1
    exact Finset.card_singleton _
  | succ n ih =>
    rw [leaves,Finset.card_union_of_disjoint (leaves_disjoint h hp t ht),
      ih t.1 ht.1,ih t.2 ht.2.1,pow_succ]
    omega

lemma small_diameter_count (h : ℕ → ℝ) (hm : Monotone h)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n+1) (t : Tree V n) (ht : Admissible h t)
    (A : Set V) (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b < h k/4) :
    ((leaves t).filter (fun a => a ∈ A)).card ≤ 2^(k-1) := by
  induction n with
  | zero =>
    have hk1 : k = 1 := by omega
    subst k
    change ({a ∈ ({(show V from t)} : Finset V) | a ∈ A}).card ≤ 1
    exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_singleton _))
  | succ n ih =>
    by_cases hk' : k = n+2
    · subst k
      calc
        _ ≤ (leaves t).card := Finset.card_filter_le _ _
        _ ≤ 2^(n+1) := by
          have hc : ∀ {j} (s : Tree V j), (leaves s).card ≤ 2^j := by
            intro j
            induction j with
            | zero =>
              intro s
              change ({(show V from s)} : Finset V).card ≤ 1
              exact le_of_eq (Finset.card_singleton _)
            | succ j hj =>
              intro s
              exact (Finset.card_union_le _ _).trans (by
                rw [pow_succ]
                linarith [hj s.1,hj s.2])
          exact hc t
        _ = 2^(n+2-1) := by congr 1
    · have hkn' : k ≤ n+1 := by omega
      let L := (leaves t.1).filter (fun a => a ∈ A)
      let R := (leaves t.2).filter (fun a => a ∈ A)
      have hone : L = ∅ ∨ R = ∅ := by
        by_cases hL : L = ∅
        · exact Or.inl hL
        · right
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro b hb
          obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hL
          obtain ⟨hal,haA⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbr,hbA⟩ := Finset.mem_filter.mp hb
          have hs := ht.2.2.2 a hal b hbr
          have hlt := hA a haA b hbA
          have hm' := hm (show k ≤ n+1 by omega)
          linarith
      rw [leaves,Finset.filter_union]
      change (L ∪ R).card ≤ _
      rcases hone with hL | hR
      · rw [hL,Finset.empty_union]
        exact ih hkn' t.2 ht.2.1
      · rw [hR,Finset.union_empty]
        exact ih hkn' t.1 ht.1

lemma ball_count (h : ℕ → ℝ) (hm : Monotone h)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n+1) (t : Tree V n) (ht : Admissible h t)
    (z : V) (r : ℝ) (hr : r < h k/8) :
    ((leaves t).filter (fun a => dist a z ≤ r)).card ≤ 2^(k-1) := by
  apply small_diameter_count h hm hk hkn t ht {a | dist a z ≤ r}
  intro a ha b hb
  calc
    dist a b ≤ dist a z + dist b z := dist_triangle_right a b z
    _ < h k/4 := by dsimp at ha hb; linarith

lemma ball_meets_one_child (h : ℕ → ℝ) {n : ℕ} (t : Tree V (n+1))
    (ht : Admissible h t) (z : V) (r : ℝ) (hr : r < h (n+1)/8) :
    ((leaves t).filter (fun a => dist a z ≤ r)) =
      ((leaves t.1).filter (fun a => dist a z ≤ r)) ∨
    ((leaves t).filter (fun a => dist a z ≤ r)) =
      ((leaves t.2).filter (fun a => dist a z ≤ r)) := by
  let L := (leaves t.1).filter (fun a => dist a z ≤ r)
  let R := (leaves t.2).filter (fun a => dist a z ≤ r)
  rw [leaves,Finset.filter_union]
  change L ∪ R = L ∨ L ∪ R = R
  by_cases hL : L = ∅
  · exact Or.inr (by rw [hL,Finset.empty_union])
  · left
    have hR : R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hL
      obtain ⟨ha,har⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb,hbr⟩ := Finset.mem_filter.mp hb
      have hs := ht.2.2.2 a ha b hb
      have hd := dist_triangle_right a b z
      linarith
    rw [hR,Finset.union_empty]

def Sparse (α L : ℝ) (F : Finset V) : Prop :=
  ∀ z r, 0 ≤ r → (((F.filter (fun a => dist a z ≤ r)).card : ℕ) : ℝ) ≤ L*(1+r)^α

theorem admissible_sparse (h : ℕ → ℝ) (hp : ∀ n, 0 < h (n+1))
    (α : ℝ) (hα : 0 ≤ α)
    (hg : ∀ n, (2:ℝ)^(n+1) ≤ (1+h (n+1)/8)^α)
    {n : ℕ} (t : Tree V n) (ht : Admissible h t) : Sparse α 1 (leaves t) := by
  intro z r hr
  simp only [one_mul]
  induction n with
  | zero =>
    have hc : ((leaves t).filter (fun a => dist a z ≤ r)).card ≤ 1 := by
      exact (Finset.card_filter_le _ _).trans (le_of_eq (card_leaves h hp t ht))
    calc
      _ ≤ (1:ℝ) := by exact_mod_cast hc
      _ ≤ (1+r)^α := Real.one_le_rpow (by linarith) hα
  | succ n ih =>
    by_cases hh : r < h (n+1)/8
    · rcases ball_meets_one_child h t ht z r hh with he | he
      · rw [he]; exact ih t.1 ht.1
      · rw [he]; exact ih t.2 ht.2.1
    · calc
        _ ≤ ((leaves t).card:ℝ) := by
          exact_mod_cast (Finset.card_filter_le (leaves t) (fun a => dist a z ≤ r))
        _ = (2:ℝ)^(n+1) := by rw [card_leaves h hp t ht]; norm_cast
        _ ≤ (1+h (n+1)/8)^α := hg n
        _ ≤ (1+r)^α := Real.rpow_le_rpow (by linarith [hp n]) (by linarith) hα

lemma geometric_scale_growth (b α : ℝ) (hb : 1 ≤ b) (hα : 0 ≤ α)
    (hba : 2 ≤ b^α) (n : ℕ) :
    (2:ℝ)^(n+1) ≤ (1+(16*b^(n+1))/8)^α := by
  calc
    _ ≤ (b^α)^(n+1) := pow_le_pow_left₀ (by positivity) hba _
    _ = (b^(n+1))^α := by rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),
      mul_comm,Real.rpow_mul (by linarith),Real.rpow_natCast]
    _ ≤ (1+(16*b^(n+1))/8)^α := by
      apply Real.rpow_le_rpow (by positivity) _ hα
      have : 0 ≤ b^(n+1) := by positivity
      linarith

end Heisenberg.SparseWitness

namespace Heisenberg.SparseWitness

section
variable {V : Type*} [PseudoMetricSpace V]

lemma first_crossing (p : ℕ → V) (m : ℕ) (hstep : ∀ i < m, dist (p i) (p (i+1)) ≤ 8)
    (r : ℝ) (hr : 0 < r) (hend : r ≤ dist (p 0) (p m)) :
    ∃ k ≤ m, r ≤ dist (p 0) (p k) ∧ dist (p 0) (p k) ≤ r+8 := by
  have hex : ∃ k : ℕ, k ≤ m ∧ r ≤ dist (p 0) (p k) := ⟨m,le_rfl,hend⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k ≤ m ∧ r ≤ dist (p 0) (p k) at hk
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    rw [he,dist_self] at hk
    linarith
  have hpre : dist (p 0) (p (k-1)) < r := by
    by_contra hn
    have hmin := Nat.find_min' hex (show k-1 ≤ m ∧ r ≤ dist (p 0) (p (k-1)) from
      ⟨by omega,by linarith⟩)
    change k ≤ k-1 at hmin
    omega
  refine ⟨k,hk.1,hk.2,?_⟩
  have hs := hstep (k-1) (by omega)
  have he : k-1+1 = k := by omega
  rw [he] at hs
  have ht := dist_triangle (p 0) (p (k-1)) (p k)
  linarith

theorem crossing_witness (h : ℕ → ℝ) (hp : ∀ n, 0 < h n)
    (hg : ∀ n, 8*h n+64 ≤ h (n+1)) (n : ℕ)
    (p : ℕ → V) (m : ℕ) (hstep : ∀ i < m, dist (p i) (p (i+1)) ≤ 8)
    (hend : h n ≤ dist (p 0) (p m)) :
    ∃ t : Tree V n, Admissible h t ∧ root t = p 0 ∧
      (∀ a ∈ leaves t, ∃ i ≤ m, p i = a) ∧
      (∀ a ∈ leaves t, dist (p 0) a ≤ h n+8) := by
  induction n generalizing p m with
  | zero =>
    refine ⟨p 0,True.intro,rfl,?_,?_⟩
    · intro a ha
      change a ∈ ({p 0} : Finset V) at ha
      have he := Finset.mem_singleton.mp ha
      exact ⟨0,Nat.zero_le _,he.symm⟩
    · intro a ha
      change a ∈ ({p 0} : Finset V) at ha
      rw [Finset.mem_singleton.mp ha,dist_self]
      linarith [hp 0]
  | succ n ih =>
    obtain ⟨k,hkm,hklo,hkhi⟩ := first_crossing p m hstep (h (n+1)/2)
      (by linarith [hp (n+1)]) (by linarith [hp (n+1)])
    obtain ⟨l,hl,hlroot,hlpath,hlball⟩ := ih p m hstep (by linarith [hg n,hp n])
    let q : ℕ → V := fun j => p (j+k)
    have hqstep : ∀ j < m-k, dist (q j) (q (j+1)) ≤ 8 := by
      intro j hj
      simpa [q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hstep (j+k) (by omega)
    have hqend : h n ≤ dist (q 0) (q (m-k)) := by
      have he : m-k+k = m := by omega
      simp only [q,zero_add,he]
      have htri := dist_triangle (p 0) (p k) (p m)
      linarith [hg n,hp n]
    obtain ⟨r,hr,hrroot,hrpath,hrball⟩ := ih q (m-k) hqstep hqend
    have hrroot' : root r = p k := by simpa [q] using hrroot
    have hsep : ∀ a ∈ leaves l, ∀ b ∈ leaves r, h (n+1)/4 ≤ dist a b := by
      intro a ha b hb
      have hla := hlball a ha
      have hrb := hrball b hb
      simp only [q,zero_add] at hrb
      have ht₁ := dist_triangle (p 0) a (p k)
      have ht₂ := dist_triangle a b (p k)
      rw [dist_comm b (p k)] at ht₂
      linarith [hg n]
    refine ⟨(l,r),⟨hl,hr,?_,hsep⟩,hlroot,?_,?_⟩
    · rw [hlroot,hrroot']
      linarith [hp (n+1)]
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hlpath a ha
      · obtain ⟨j,hj,hja⟩ := hrpath a ha
        exact ⟨j+k,by omega,hja⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · have hh := hlball a ha
        linarith [hg n,hp n]
      · have hh := hrball a ha
        simp only [q,zero_add] at hh
        have htri := dist_triangle (p 0) (p k) a
        linarith [hg n,hp n]

lemma geometric_scale_gap (b : ℝ) (hb : 100 ≤ b) (n : ℕ) :
    8*(16*b^n)+64 ≤ 16*b^(n+1) := by
  rw [pow_succ]
  have hn : 1 ≤ b^n := one_le_pow₀ (by linarith)
  nlinarith

end

section
variable {V : Type*}

def candidates (B : ℕ → V → Finset V) : (n : ℕ) → V → Finset (Tree V n)
  | 0, z => {z}
  | n+1, z => (B (n+1) z).biUnion (fun y => (candidates B n z).product (candidates B n y))

lemma mem_candidates_root (B : ℕ → V → Finset V) {n : ℕ} {z : V} {t : Tree V n}
    (ht : t ∈ candidates B n z) : root t = z := by
  induction n with
  | zero => exact Finset.mem_singleton.mp ht
  | succ n ih =>
    obtain ⟨y,_,h⟩ := Finset.mem_biUnion.mp ht
    exact ih (Finset.mem_product.mp h).1

variable [PseudoMetricSpace V]
lemma admissible_mem_candidates (h : ℕ → ℝ) (B : ℕ → V → Finset V)
    (hB : ∀ n z y, dist z y ≤ h (n+1)+8 → y ∈ B (n+1) z)
    {n : ℕ} (t : Tree V n) (ht : Admissible h t) : t ∈ candidates B n (root t) := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    apply Finset.mem_biUnion.mpr
    refine ⟨root t.2,hB n (root t.1) (root t.2) ht.2.2.1,?_⟩
    exact Finset.mem_product.mpr ⟨ih t.1 ht.1,ih t.2 ht.2.1⟩

omit [PseudoMetricSpace V] in
lemma card_candidates_le (B : ℕ → V → Finset V) (M A : ℕ → ℕ)
    (hB : ∀ n z, (B (n+1) z).card ≤ M (n+1)) (hA0 : 1 ≤ A 0)
    (hA : ∀ n, M (n+1)*A n^2 ≤ A (n+1)) (n : ℕ) (z : V) :
    (candidates B n z).card ≤ A n := by
  induction n generalizing z with
  | zero =>
    change ({(show V from z)} : Finset V).card ≤ _
    simpa only [Finset.card_singleton] using hA0
  | succ n ih =>
    simp only [candidates]
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _y ∈ B (n+1) z, A n^2 := by
        apply Finset.sum_le_sum
        intro y _
        exact (Finset.card_product (candidates B n z) (candidates B n y)).le.trans
          (by simpa only [pow_two] using Nat.mul_le_mul (ih z) (ih y))
      _ ≤ M (n+1)*A n^2 := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (hB n z)
      _ ≤ A (n+1) := hA n

def assignmentBound (a c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (a*c^(n+1))*assignmentBound a c n^2

lemma assignmentBound_formula (a c n : ℕ) :
    assignmentBound a c n * a*c^(n+2) = (a*c^2)^(2^n) := by
  induction n with
  | zero => simp [assignmentBound]
  | succ n ih =>
    calc
      _ = (assignmentBound a c n*a*c^(n+2))^2 := by
        simp only [assignmentBound,pow_succ]
        ring
      _ = ((a*c^2)^(2^n))^2 := by rw [ih]
      _ = (a*c^2)^(2^(n+1)) := by rw [← pow_mul,pow_succ 2 n]

lemma assignmentBound_le (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (n : ℕ) :
    assignmentBound a c n ≤ (a*c^2)^(2^n) := by
  rw [← assignmentBound_formula]
  have hp : 1 ≤ c^(n+2) := one_le_pow₀ hc
  calc
    _ ≤ assignmentBound a c n*a := by simpa using Nat.mul_le_mul_left (assignmentBound a c n) ha
    _ ≤ assignmentBound a c n*a*c^(n+2) := by
      simpa using Nat.mul_le_mul_left (assignmentBound a c n*a) hp

omit [PseudoMetricSpace V] in

theorem geometric_candidates_count (B : ℕ → V → Finset V) (a c : ℕ)
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hB : ∀ n z, (B (n+1) z).card ≤ a*c^(n+1)) (n : ℕ) (z : V) :
    (candidates B n z).card ≤ (a*c^2)^(2^n) := by
  apply (card_candidates_le B (fun j => a*c^j) (assignmentBound a c) hB
    le_rfl (fun _ => le_rfl) n z).trans
  exact assignmentBound_le a c ha hc n

end

end Heisenberg.SparseWitness

end Stirring

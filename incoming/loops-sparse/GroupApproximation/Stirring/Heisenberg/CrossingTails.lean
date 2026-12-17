import GroupApproximation.Stirring.Heisenberg.SparseWitness
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Long crossings of a random set are rare

Let `Z` be a random set on a finite probability space such that each prescribed sparse set `F` lies in
`Z` with probability at most `q ^ #F`.  If `q` is small enough, then a path in `Z` with steps of length at
most `8` leads from a given point to distance `r` with probability at most `C * exp (-c * r ^ γ)`
(`crossing_mass_bound`, `stretched_tail_of_scales`).
This is the probabilistic half of Lemma 5.2 of
OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026).

This file is adapted from OpenAI's Lean proof of the theorem, <https://github.com/openai/math>,
folder `lean/OAI/MathematicalPhysics/Heisenberg`, commit `d8a83e95`, licensed under the Apache
License, Version 2.0. Source: `SparseCrossings`, last part, and `CrossingTails`, without the parts
on the lattice. Changes: other division into files, names adjusted to Mathlib v4.32, outer
namespace.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace Stirring

namespace Heisenberg.SparseWitness

variable {V Ω : Type*} [PseudoMetricSpace V] [Fintype Ω]

lemma Sparse.mono_constant {α L L' : ℝ} {F : Finset V}
    (hF : Sparse α L F) (hL : L ≤ L') : Sparse α L' F := by
  intro z r hr
  exact (hF z r hr).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by linarith) _))

def Crosses (Z : Set V) (z : V) (r : ℝ) : Prop :=
  ∃ (p : ℕ → V) (m : ℕ), p 0 = z ∧ (∀ i ≤ m, p i ∈ Z) ∧
    (∀ i < m, dist (p i) (p (i+1)) ≤ 8) ∧ r ≤ dist (p 0) (p m)

lemma finite_union_mass {W : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (F : Finset W) (E : W → Ω → Prop) (A : Ω → Prop)
    (hA : ∀ ω, A ω → ∃ t ∈ F, E t ω) :
    (∑ ω, if A ω then μ ω else 0) ≤ ∑ t ∈ F, ∑ ω, if E t ω then μ ω else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · rw [if_pos ha]
    obtain ⟨t,ht,he⟩ := hA ω ha
    have h := Finset.single_le_sum (f:=fun t => if E t ω then μ ω else 0)
      (fun i _ => by split_ifs <;> simp [hμ]) ht
    simpa only [if_pos he] using h
  · rw [if_neg ha]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hμ])

theorem crossing_mass_bound (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (Z : Ω → Set V)
    (h : ℕ → ℝ) (hp : ∀ n, 0 < h n) (hg : ∀ n, 8*h n+64 ≤ h (n+1))
    (α L : ℝ) (hα : 0 ≤ α) (hL : 1 ≤ L)
    (hscale : ∀ n, (2:ℝ)^(n+1) ≤ (1+h (n+1)/8)^α)
    (B : ℕ → V → Finset V)
    (hB : ∀ n z y, dist z y ≤ h (n+1)+8 → y ∈ B (n+1) z)
    (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hcard : ∀ n z, (B (n+1) z).card ≤ a*c^(n+1))
    (q : ℝ) (hq : 0 ≤ q)
    (htest : ∀ F : Finset V, Sparse α L F →
      (∑ ω, if (F:Set V) ⊆ Z ω then μ ω else 0) ≤ q^F.card)
    (n : ℕ) (z : V) :
    (∑ ω, if Crosses (Z ω) z (h n) then μ ω else 0) ≤
      ((a*c^2:ℕ)*q)^(2^n) := by
  let F := (candidates B n z).filter (Admissible h)
  have hcover : ∀ ω, Crosses (Z ω) z (h n) →
      ∃ t ∈ F, (leaves t : Set V) ⊆ Z ω := by
    intro ω hω
    obtain ⟨p,m,hp0,hpz,hps,hpe⟩ := hω
    obtain ⟨t,ht,htroot,htpath,_⟩ := crossing_witness h hp hg n p m hps hpe
    refine ⟨t,?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨?_,ht⟩
      rw [← hp0,← htroot]
      exact admissible_mem_candidates h B hB t ht
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := htpath v hv
      exact hpz i hi
  calc
    _ ≤ ∑ t ∈ F, ∑ ω, if (leaves t:Set V) ⊆ Z ω then μ ω else 0 :=
      finite_union_mass μ hμ F _ _ hcover
    _ ≤ ∑ _t ∈ F, q^(2^n) := by
      apply Finset.sum_le_sum
      intro t ht
      have had := (Finset.mem_filter.mp ht).2
      have hsp := (admissible_sparse h (fun i => hp (i+1)) α hα hscale t had).mono_constant hL
      simpa only [card_leaves h (fun i => hp (i+1)) t had] using htest (leaves t) hsp
    _ = (F.card:ℝ)*q^(2^n) := by simp
    _ ≤ ((a*c^2:ℕ):ℝ)^(2^n)*q^(2^n) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
      exact_mod_cast ((Finset.card_filter_le _ _).trans (geometric_candidates_count B a c ha hc hcard n z))
    _ = _ := (mul_pow ..).symm

end Heisenberg.SparseWitness

namespace Heisenberg.SparseWitness
variable {V Ω : Type*} [PseudoMetricSpace V] [Fintype Ω]

lemma Crosses.mono_radius {Z : Set V} {z : V} {r s : ℝ} (h : Crosses Z z r)
    (hs : s ≤ r) : Crosses Z z s := by
  obtain ⟨p,m,hp,hz,hstep,hr⟩ := h
  exact ⟨p,m,hp,hz,hstep,hs.trans hr⟩

lemma event_mass_mono (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    {A B : Ω → Prop} (hAB : ∀ ω, A ω → B ω) :
    (∑ ω, if A ω then μ ω else 0) ≤ ∑ ω, if B ω then μ ω else 0 := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · rw [if_pos ha,if_pos (hAB ω ha)]
  · rw [if_neg ha]
    split_ifs <;> simp [hμ]

theorem stretched_tail_of_scales (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hprob : ∑ ω, μ ω ≤ 1) (Z : Ω → Set V) (b γ : ℝ)
    (hb : 1 < b) (hγ : 0 < γ) (hbγ : b^γ = 2)
    (htail : ∀ n z, (∑ ω, if Crosses (Z ω) z (16*b^n) then μ ω else 0) ≤
      Real.exp (-2*(2:ℝ)^n)) (z : V) (r : ℝ) (hr : 0 ≤ r) :
    (∑ ω, if Crosses (Z ω) z r then μ ω else 0) ≤
      Real.exp 1 * Real.exp (-((r/(16*b))^γ)) := by
  by_cases hrs : r < 16
  · have hbase : r/(16*b) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hpow : (r/(16*b))^γ ≤ 1 := Real.rpow_le_one (by positivity) hbase hγ.le
    calc
      _ ≤ ∑ ω, μ ω := Finset.sum_le_sum (fun ω _ => by split_ifs <;> simp [hμ])
      _ ≤ 1 := hprob
      _ ≤ Real.exp 1*Real.exp (-((r/(16*b))^γ)) := by
        rw [←Real.exp_add]
        exact Real.one_le_exp (by linarith)
  · obtain ⟨n,hnl,hnr⟩ := exists_nat_pow_near (x:=r/16) (by linarith) hb
    have hnr' : r/(16*b) ≤ b^n := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [pow_succ] at hnr
      nlinarith
    have hp : (r/(16*b))^γ ≤ (2:ℝ)^n := by
      calc
        _ ≤ (b^n)^γ := Real.rpow_le_rpow (by positivity) hnr' hγ.le
        _ = (b^γ)^n := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),mul_comm,
            Real.rpow_mul (by linarith),Real.rpow_natCast]
        _ = _ := by rw [hbγ]
    calc
      _ ≤ ∑ ω, if Crosses (Z ω) z (16*b^n) then μ ω else 0 :=
        event_mass_mono μ hμ (fun _ h => h.mono_radius (by linarith))
      _ ≤ Real.exp (-2*(2:ℝ)^n) := htail n z
      _ ≤ Real.exp (-((r/(16*b))^γ)) := Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) n])
      _ ≤ Real.exp 1 * Real.exp (-((r/(16*b))^γ)) := by
        simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))
          (Real.exp_nonneg (-((r/(16*b))^γ)))

lemma exists_scale_exponent {b : ℝ} (hb : 1 < b) :
    ∃ γ : ℝ, 0 < γ ∧ b^γ = 2 := by
  refine ⟨Real.log 2/Real.log b,div_pos (Real.log_pos (by norm_num)) (Real.log_pos hb),?_⟩
  rw [Real.rpow_def_of_pos (by linarith)]
  have hlog : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  rw [mul_div_cancel₀ _ hlog,Real.exp_log (by norm_num : (0:ℝ) < 2)]

lemma sparse_of_card_le {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (F : Finset V)
    (hF : (F.card:ℝ) ≤ L) : Sparse α L F := by
  intro z r hr
  calc
    _ ≤ (F.card:ℝ) := by exact_mod_cast Finset.card_filter_le F _
    _ ≤ L := hF
    _ ≤ L*(1+r)^α := by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith) hα) hL

lemma countable_union_mass {W : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (E : W → Ω → Prop) (A : Ω → Prop) (g : W → ℝ)
    (hg : ∀ w, 0 ≤ g w) (hs : Summable g)
    (hE : ∀ w, (∑ ω, if E w ω then μ ω else 0) ≤ g w)
    (hA : ∀ ω, A ω → ∃ w, E w ω) :
    (∑ ω, if A ω then μ ω else 0) ≤ ∑' w, g w := by
  let S := Finset.univ.filter A
  let pick (ω : S) : W := Classical.choose (hA ω (Finset.mem_filter.mp ω.property).2)
  let F : Finset W := S.attach.image pick
  have hcover : ∀ ω, A ω → ∃ w ∈ F, E w ω := by
    intro ω hω
    let a : S := ⟨ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hω⟩⟩
    refine ⟨pick a, Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,?_⟩
    exact Classical.choose_spec (hA ω hω)
  calc
    _ ≤ ∑ w ∈ F, ∑ ω, if E w ω then μ ω else 0 := finite_union_mass μ hμ F E A hcover
    _ ≤ ∑ w ∈ F, g w := Finset.sum_le_sum (fun w _ => hE w)
    _ ≤ ∑' w, g w := hs.sum_le_tsum F (fun w _ => hg w)

theorem bad_count_mass (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (Z : Ω → Set V)
    (α L p : ℝ) (hα : 0 ≤ α) (hL : 0 ≤ L) (k : ℕ) (hk : (k:ℝ) ≤ L)
    (htest : ∀ F : Finset V, Sparse α L F →
      (∑ ω, if (F:Set V) ⊆ Z ω then μ ω else 0) ≤ p^F.card)
    (B : Finset V) :
    (∑ ω, if k ≤ (B.filter (· ∈ Z ω)).card then μ ω else 0) ≤
      (B.card.choose k:ℝ)*p^k := by
  have hcover : ∀ ω, k ≤ (B.filter (· ∈ Z ω)).card →
      ∃ F ∈ B.powersetCard k, (F:Set V) ⊆ Z ω := by
    intro ω hω
    obtain ⟨F,hF,hcard⟩ := Finset.exists_subset_card_eq hω
    refine ⟨F,Finset.mem_powersetCard.mpr ⟨hF.trans (Finset.filter_subset ..),hcard⟩,?_⟩
    intro v hv
    exact (Finset.mem_filter.mp (hF hv)).2
  calc
    _ ≤ ∑ F ∈ B.powersetCard k, ∑ ω, if (F:Set V) ⊆ Z ω then μ ω else 0 :=
      by
        convert finite_union_mass μ hμ (B.powersetCard k) (fun F ω => (F:Set V) ⊆ Z ω) (fun ω => k ≤ (B.filter (· ∈ Z ω)).card) hcover using 1
        apply Finset.sum_congr rfl
        intro ω _
        split_ifs <;> rfl
    _ ≤ ∑ _F ∈ B.powersetCard k, p^k := by
      apply Finset.sum_le_sum
      intro F hF
      have hc := (Finset.mem_powersetCard.mp hF).2
      simpa only [hc] using htest F (sparse_of_card_le hα hL F (by simpa only [hc] using hk))
    _ = _ := by simp

end Heisenberg.SparseWitness

namespace Heisenberg.Stretched

lemma exp_power_bound (c ξ t : ℝ) (hc : 0 < c) (ht : 0 < t) (n : ℕ) :
    Real.exp (-c*t^ξ) ≤ (n.factorial:ℝ)/c^n * t^(-ξ*(n:ℝ)) := by
  have hct : 0 < c*t^ξ := mul_pos hc (Real.rpow_pos_of_pos ht ξ)
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hh := Real.pow_div_factorial_le_exp (c*t^ξ) hct.le n
  have hi := (one_div_le_one_div_of_le (div_pos (pow_pos hct n) hf) hh)
  have he : (1:ℝ) / ((c*t^ξ)^n/(n.factorial:ℝ)) =
      (n.factorial:ℝ)/c^n * t^(-ξ*(n:ℝ)) := by
    rw [mul_pow]
    rw [← Real.rpow_natCast (t^ξ) n, ← Real.rpow_mul ht.le]
    rw [neg_mul,Real.rpow_neg ht.le]
    field_simp
  rw [he] at hi
  simpa only [one_div,←Real.exp_neg,neg_mul] using hi

theorem exists_polynomial_envelope (c ξ r : ℝ) (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → Real.exp (-c*t^ξ) ≤ C*t^(-r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r/ξ)
  have hnr : r ≤ ξ*(n:ℝ) := by
    have := (div_lt_iff₀ hξ).mp hn
    nlinarith
  refine ⟨(n.factorial:ℝ)/c^n,div_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos hc n),?_⟩
  intro t ht
  exact (exp_power_bound c ξ t hc (by linarith) n).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity))

end Heisenberg.Stretched

end Stirring

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LateHeights
public import FiniteRangeExclusion.Growth.Window.RingsConverge

/-!
# Exclusion of finite range and growth have the same late heights: the line

`lineProduct q R P` is the mean of a product of looks at the height (`Look`) for the exclusion process
with jump law `q` on the whole line, started in equilibrium at density `1 / 2`, with the height `0` at the
site `0`.  It is the limit of the means on the rings of even length; the limit exists by
`ringsConverge_holds` (`lineProduct_spec`).  This limit is the definition here.  The process on the line is
not constructed for general jump laws; that its means are these limits is classical and not proved in
Lean.

* `late_heights_agree`: let `p` be a jump law of finite range with positive drift whose symmetrised law is
  irreducible.  Look at the height finitely many times, at times of the order `R ^ 3` and at sites at a distance of
  the order `R ^ 2`, each time through a bounded Lipschitz function of the height minus its mean, divided by
  `R`.  Then the mean of the product for the exclusion process with jump law `p`, with the time divided by
  its drift, minus that for the totally asymmetric process goes to zero as `R` grows.  Nothing is assumed about
  the limit of either process.
* `late_limit_given_growth_limit`: so if the means for the totally asymmetric process converge, those for `p` converge
  to the same number.

The limit of the totally asymmetric process is known.  It follows from Theorems 3.13 and 3.9 of
K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115-203 (numbers of
arXiv:1701.00018), by small steps that are not in Lean.  It is not used here.
For the history of this limit for exclusion processes with finite jumps see
`FiniteRangeExclusion.Growth.Window.RuleStatement`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

/-- **A product of looks is a chain** of functions of finitely many heights. -/
theorem exists_links {B R : ℝ} (hR : 0 ≤ R) {S : Finset ℤ} : ∀ (P : List Look) (r : Look) (s : ℝ),
    (∀ r' ∈ r :: P, (0 ≤ r'.wait ∧ ∀ u, |r'.test u| ≤ B) ∧ r'.site R ∈ S) →
      ∃ (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), ((∀ f, |G f| ≤ B) ∧ Sees S G) ∧
        (∀ g ∈ l, ((∀ f, |g.1 f| ≤ B) ∧ Sees S g.1) ∧ 0 ≤ g.2) ∧
          ∀ (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ), ∀ h : RingHeight N,
            Sign.chain (exclusionRings N q).gen (pull N l) (fun h ↦ G (unroll h)) h =
              r.value R s (unroll h) * (exclusionRings N q).later (plan N R s P) 1 h := by
  have one : ∀ (r : Look) (s : ℝ), (∀ u, |r.test u| ≤ B) → r.site R ∈ S →
      (∀ f, |r.value R s f| ≤ B) ∧ Sees S (r.value R s) := fun r s h1 h2 ↦
    ⟨fun f ↦ h1 _, fun f g e ↦
      congrArg (fun z : ℤ ↦ r.test (((z : ℝ) - s * R ^ 3 / 2) / R)) (e (r.site R) h2)⟩
  intro P
  induction P with
  | nil =>
    intro r s hP
    obtain ⟨⟨-, h1⟩, h2⟩ := hP r List.mem_cons_self
    refine ⟨[], r.value R s, one r s h1 h2, fun g hg ↦ absurd hg List.not_mem_nil, fun N _ q h ↦ ?_⟩
    change r.value R s (unroll h) = r.value R s (unroll h) * 1
    rw [mul_one]
  | cons r' P ih =>
    intro r s hP
    obtain ⟨⟨-, h1⟩, h2⟩ := hP r List.mem_cons_self
    obtain ⟨⟨w', -⟩, -⟩ := hP r' (List.mem_cons_of_mem r List.mem_cons_self)
    obtain ⟨l, G, h3, h4, h5⟩ := ih r' (s + r'.wait) fun r'' h ↦ hP r'' (List.mem_cons_of_mem r h)
    refine ⟨(r.value R s, r'.wait * R ^ 3) :: l, G, h3, fun g hg ↦ ?_, fun N _ q h ↦ ?_⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨one r s h1 h2, mul_nonneg w' (pow_nonneg hR 3)⟩
      · exact h4 g hg
    · have h6 := Rings.chain_cons (R := exclusionRings N q) (G := fun h : RingHeight N ↦ G (unroll h))
        (Rings.tame_of_bounded fun h ↦ h3.1 (unroll h))
        (fun h : RingHeight N ↦ r.value R s (unroll h), r'.wait * R ^ 3) (pull N l) (fun e he ↦ by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
          exact ⟨B, fun h ↦ (h4 g hg).1.1 (unroll h)⟩) h
      have h7 : Sign.chain (exclusionRings N q).gen (pull N l) (fun h ↦ G (unroll h)) =
          fun g ↦ r'.value R (s + r'.wait) (unroll g) *
            (exclusionRings N q).later (plan N R (s + r'.wait) P) 1 g := funext (h5 N q)
      rw [h7] at h6
      exact h6

/-- **The means on the rings converge.** -/
theorem exists_line_mean {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {B : ℝ} {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ y : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → |ringMean N q R P - y| ≤ ε := by
  rcases P with _ | ⟨r, P⟩
  · refine ⟨1, fun ε hε ↦ ⟨0, fun N _ _ he ↦ ?_⟩⟩
    have e : ringMean N q R [] = 1 := by
      change (shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then (1 : ℝ) else 0) = 1
      rw [tsum_shapes, inv_mul_cancel₀ (shapes_pos he).ne']
    rw [e, sub_self, abs_zero]
    exact hε.le
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = insert 0 ((r :: P).map fun r ↦ r.site R).toFinset := ⟨_, rfl⟩
  have S0 : 0 ∈ S := by
    rw [hS]
    exact mem_insert_self _ _
  have sites : ∀ r' ∈ r :: P, r'.site R ∈ S := fun r' h ↦ by
    rw [hS]
    exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨r', h, rfl⟩))
  have w := (hP r List.mem_cons_self).1
  obtain ⟨l, G, h1, h2, h3⟩ := exists_links hR P r (0 + r.wait) fun r' h ↦ ⟨hP r' h, sites r' h⟩
  obtain ⟨F, hF⟩ : ∃ F : Front → ℝ, ∀ f, F f = if f 0 = 0 then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  have F1 : ∀ f, |F f| ≤ max B 1 := by
    intro f
    rw [hF]
    split_ifs
    · rw [abs_one]
      exact le_max_right _ _
    · rw [abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
  have wide : ∀ {E : Front → ℝ}, (∀ f, |E f| ≤ B) ∧ Sees S E → (∀ f, |E f| ≤ max B 1) ∧ Sees S E :=
    fun h ↦ ⟨fun f ↦ (h.1 f).trans (le_max_left _ _), h.2⟩
  obtain ⟨y, hy⟩ := ringsConverge_holds q hq S 0 (max B 1) F G (r.wait * R ^ 3) l (fun E hE ↦ by
      rcases List.mem_cons.1 hE with rfl | hE
      · exact ⟨F1, fun f g e ↦ by rw [hF, hF, e 0 S0]⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact wide h1
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hE
        exact wide (h2 g hg).1)
    (fun f hf ↦ by
      have h0 : f 0 ≠ 0 := fun a ↦ by
        rw [a, Int.cast_zero, abs_zero] at hf
        exact lt_irrefl _ hf
      rw [hF, if_neg h0])
    (mul_nonneg w (pow_nonneg hR 3)) fun g hg ↦ (h2 g hg).2
  refine ⟨y, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, h4⟩ := hy ε hε
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  have h5 := h4 N hN he
  have e : ∀ h : RingHeight N, Sign.chain (exclusionRings N q).gen (pull N ((F, r.wait * R ^ 3) :: l))
      (fun h ↦ G (unroll h)) h =
        if h.1 0 = 0 then (exclusionRings N q).later (plan N R 0 (r :: P)) 1 h else 0 := by
    intro h
    have h6 := Rings.chain_cons (R := exclusionRings N q) (G := fun h : RingHeight N ↦ G (unroll h))
      (Rings.tame_of_bounded fun h ↦ h1.1 (unroll h))
      (fun h : RingHeight N ↦ F (unroll h), r.wait * R ^ 3) (pull N l) (fun e he ↦ by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
        exact ⟨B, fun h ↦ (h2 g hg).1.1 (unroll h)⟩) h
    have h7 : Sign.chain (exclusionRings N q).gen (pull N l) (fun h ↦ G (unroll h)) =
        fun g ↦ r.value R (0 + r.wait) (unroll g) *
          (exclusionRings N q).later (plan N R (0 + r.wait) P) 1 g := funext (h3 N q)
    rw [h7] at h6
    refine Eq.trans h6 ?_
    change F (unroll h) * (exclusionRings N q).later (plan N R 0 (r :: P)) 1 h = _
    rw [hF, unroll_zero]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  rw [tsum_congr e] at h5
  exact h5

/-- **The mean of a product of looks on the line**, for the exclusion process with jump law `q` in
equilibrium at density `1 / 2`: the limit of the means on the rings of length `2 M + 2`.  The limit exists
if the rates `q`, the scale `R` and the waiting times are not negative and the functions are bounded
(`lineProduct_spec`); otherwise the value means nothing. -/
noncomputable def lineProduct (q : ℤ →₀ ℝ) (R : ℝ) (P : List Look) : ℝ :=
  limUnder atTop fun M : ℕ ↦
    haveI : NeZero (2 * M + 2) := ⟨by omega⟩
    ringMean (2 * M + 2) q R P

/-- **The means on large rings are close to the mean on the line.** -/
theorem lineProduct_spec {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {B : ℝ} {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → |ringMean N q R P - lineProduct q R P| ≤ ε := by
  obtain ⟨y, hy⟩ := exists_line_mean hq hP hR
  have e : lineProduct q R P = y := by
    refine Tendsto.limUnder_eq (Metric.tendsto_atTop.2 fun δ hδ ↦ ?_)
    obtain ⟨N₀, h⟩ := hy (δ / 2) (half_pos hδ)
    refine ⟨N₀, fun M hM ↦ ?_⟩
    haveI : NeZero (2 * M + 2) := ⟨by omega⟩
    rw [Real.dist_eq]
    exact (h (2 * M + 2) (by omega) ⟨M + 1, by omega⟩).trans_lt (half_lt_self hδ)
  rw [e]
  exact hy ε hε

/-- **Exclusion of finite range has the late heights of the totally asymmetric process.**

`p` is a jump law of finite range with positive drift, irreducible when it is symmetrised, and both processes start in
equilibrium at density `1 / 2`.  `P` is a list of looks at the height, at times of the order `R ^ 3` and at sites
at a distance of at most `A * R ^ 2`, each through a bounded Lipschitz function of the height minus its mean, divided
by `R`.  As `R` grows, the means of the product of these functions for the exclusion process with jump law `p`, with
the time divided by the drift, and for the totally asymmetric process differ by something that goes to zero.

Both means are those of `lineProduct`, that is, limits over rings of even length for fixed `R`.  The totally
asymmetric process is the jump law `Finsupp.single 1 1`.  Each function sees one height; a function of several
heights at once is not covered directly. -/
theorem late_heights_agree {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) :
    Tendsto (fun R ↦ lineProduct ((Loops.drift p)⁻¹ • p) R P - lineProduct (Finsupp.single 1 1) R P)
      atTop (𝓝 0) := by
  have hq : ∀ v, 0 ≤ ((Loops.drift p)⁻¹ • p) v := fun v ↦ by
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  have hP' : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B := fun r h ↦
    ⟨(hP r h).wait_nonneg, (hP r h).bound⟩
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R₀, h1, h2⟩ := ring_heights_agree hp hd hirr hP hA (by positivity : 0 < ε / 4)
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have R0 : 0 ≤ R := zero_le_one.trans (h1.trans hR)
  obtain ⟨N₁, h3⟩ := h2 R hR
  obtain ⟨N₂, h4⟩ := lineProduct_spec hq hP' R0 (by positivity : 0 < ε / 4)
  obtain ⟨N₃, h5⟩ := lineProduct_spec (q := Finsupp.single 1 1) single_nonneg hP' R0
    (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (N₁ + N₂ + N₃ + 1) := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by omega⟩
  have he : Even N := ⟨N₁ + N₂ + N₃ + 1, by omega⟩
  have a1 := abs_le.1 (h3 N (by omega) he)
  have a2 := abs_le.1 (h4 N (by omega) he)
  have a3 := abs_le.1 (h5 N (by omega) he)
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

/-- **The limit for growth is the limit for exclusion of finite range**: a conditional statement.  If the
mean of a product of looks converges for the totally asymmetric process, it converges to the same
number for the exclusion process with jump law `p`. -/
theorem late_limit_given_growth_limit {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) {y : ℝ}
    (hy : Tendsto (fun R ↦ lineProduct (Finsupp.single 1 1) R P) atTop (𝓝 y)) :
    Tendsto (fun R ↦ lineProduct ((Loops.drift p)⁻¹ • p) R P) atTop (𝓝 y) := by
  have h := (late_heights_agree hp hd hirr hP hA).add hy
  rw [zero_add] at h
  exact h.congr fun R ↦ sub_add_cancel _ _

end FiniteRangeExclusion.Growth.Window

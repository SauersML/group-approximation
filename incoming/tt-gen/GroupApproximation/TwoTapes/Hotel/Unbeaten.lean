import GroupApproximation.TwoTapes.Hotel.Calm
import GroupApproximation.TwoTapes.Hotel.FairGame
import GroupApproximation.TwoTapes.Hotel.Winner
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# An unbeaten list, by a game between finitely many lists

This is the lemma "An unbeaten list" of the paper `notes/short-proof/lamps.tex` with the proof that it has since version
14: there is a quiet list that no quiet list beats.  A list is quiet if it is full and symmetric and has energy at most
`α` (`α ^ 2` is the `λ` of the text).

* Step 1, the game is fair: `game_fair` in `Winner.lean`;
* Step 2, finitely many lists: `exists_mixture`.  Some mixture of them is beaten by none of them.  This is Detail E,
  `exists_fair` in `FairGame.lean`, together with property (c), which is `game_concave` in `Winner.lean`;
* Step 3, all lists: `exists_quiet_unbeaten`.  Up to rotation a quiet list has exactly `d ^ 2` members, all of them
  self-adjoint: its pieces, and zeros (`exists_quietList`).  These lists form the compact set `quietLists g α`.  The
  lists in it that a given quiet list does not beat form a closed set, by property (d), which is `abs_sc_sub_le` in
  `Calm.lean`; and by Step 2 any finitely many of these closed sets have a common member.

As elsewhere in the Lean proof, a list up to rotation is given by its covariance `cov X`; mixtures of lists are convex
combinations of covariances.  `exists_quiet_winner` in `Winner.lean` is the same statement with an older proof.

`Thirteen.paperGroup_theorem_as_in_text` in `PaperWeigh.lean` uses this file.  `Thirteen.paperGroup_theorem` does
not: its proof follows version 13 of the paper.
-/

open Matrix Filter Topology
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Step 2. Finitely many lists -/

/-- **Finitely many players.**  `f X Z > 0` says that `Z` beats `X`.  In a fair game some mixture of finitely many
players is beaten by none of them. -/
theorem exists_mixture {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hconv : Convex ℝ K) {f : E → E → ℝ}
    (fair : ∀ X ∈ K, ∀ Z ∈ K, f Z X = -f X Z) (conc : ∀ X ∈ K, ConcaveOn ℝ K (f X)) {ι : Type*} [Fintype ι]
    [Nonempty ι] (Z : ι → E) (hZ : ∀ i, Z i ∈ K) : ∃ X ∈ K, ∀ j, f X (Z j) ≤ 0 := by
  obtain ⟨q, hq, hwin⟩ := exists_fair (a := fun i j => f (Z i) (Z j)) fun i j => fair _ (hZ i) _ (hZ j)
  have hX : ∑ i, q i • Z i ∈ K := hconv.sum_mem (fun i _ => hq.1 i) hq.2 fun i _ => hZ i
  refine ⟨_, hX, fun j => ?_⟩
  have h1 := (conc (Z j) (hZ j)).le_map_sum (fun i _ => hq.1 i) hq.2 fun i _ => hZ i
  have h2 : ∑ i, q i • f (Z j) (Z i) = -∑ i, q i * f (Z i) (Z j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, fair _ (hZ i) _ (hZ j), mul_neg]
  have h3 : ∑ i, q i * f (Z i) (Z j) ≤ 0 := hwin j
  rw [h2] at h1
  rw [fair _ (hZ j) _ hX]
  linarith

/-! ### Step 3. The compact set of quiet lists -/

variable {d : ℕ} {ι κ S : Type*} [Fintype ι] [Fintype κ] [Fintype S]

theorem continuous_msq : Continuous fun x : Mat d => msq x := by
  unfold msq
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).norm.pow 2)).div_const _

theorem continuous_lsq : Continuous fun X : κ → Mat d => lsq X := by
  unfold lsq
  exact continuous_finsetSum _ fun i _ => continuous_msq.comp (continuous_apply i)

theorem continuous_lnorm : Continuous fun X : κ → Mat d => lnorm X := by
  unfold lnorm
  exact Real.continuous_sqrt.comp continuous_lsq

theorem continuous_lconj (u : UMat d) : Continuous fun X : κ → Mat d => lconj u X :=
  continuous_pi fun i => (continuous_const.matrix_mul (continuous_apply i)).matrix_mul continuous_const

theorem continuous_energy (g : S → UMat d) : Continuous fun X : κ → Mat d => energy g X := by
  unfold energy esq
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun s _ => continuous_lsq.comp ((continuous_lconj (g s)).sub continuous_id))

/-- By property (d) the score of a list `X` against fixed pieces is continuous in `X`. -/
theorem continuousOn_sc {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) :
    ContinuousOn (fun X : κ → Mat d => sc v a (cov X)) {X | lnorm X ≤ 1} := by
  intro X hX
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun X' : κ → Mat d => (d : ℝ) * (6 * √(lnorm (X' - X))) :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_lnorm.comp (continuous_id.sub continuous_const))))
  have h1 : Tendsto (fun X' : κ → Mat d => (d : ℝ) * (6 * √(lnorm (X' - X)))) (𝓝 X)
      (𝓝 ((d : ℝ) * (6 * √(lnorm (X - X))))) := hc.tendsto X
  rw [sub_self, lnorm_zero, Real.sqrt_zero, mul_zero, mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (h1.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with X' hX'
  rw [Real.dist_eq]
  exact abs_sc_sub_le hv hX' hX

/-- The quiet lists with exactly `d ^ 2` members, all of them self-adjoint. -/
def quietLists (g : S → UMat d) (α : ℝ) : Set (Vx d → Mat d) :=
  {X | (∀ i, (X i)ᴴ = X i) ∧ ∑ i, X i * X i = 1 ∧ energy g X ≤ α}

theorem good_of_mem {g : S → UMat d} {α : ℝ} {X : Vx d → Mat d} (hX : X ∈ quietLists g α) : Good g α X := by
  have h : ladj X = X := funext hX.1
  refine ⟨?_, ⟨?_, ?_⟩, hX.2.2⟩
  · rw [LSym, h]
  · show ∑ i, (X i)ᴴ * X i = 1
    simp only [hX.1]
    exact hX.2.1
  · show ∑ i, X i * (X i)ᴴ = 1
    simp only [hX.1]
    exact hX.2.1

/-- A list has at most `d ^ 2` pieces, since they are perpendicular and not zero. -/
theorem card_le_of_isOrth {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) :
    Fintype.card ι ≤ Fintype.card (Vx d) := by
  classical
  have h1 : (diagonal fun i => (a i : ℂ)).rank = Fintype.card ι := by
    rw [Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => Complex.ofReal_ne_zero.2 (hv.pos i).ne')
  rw [← h1, ← hv.gram]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

/-- Every quiet list can be rotated so that it has exactly `d ^ 2` members, all of them self-adjoint: its pieces, and
zeros. -/
theorem exists_quietList {g : S → UMat d} {α : ℝ} (hα : 0 ≤ α) {C : Matrix (Vx d) (Vx d) ℂ}
    (hC : C ∈ covSet g α) : ∃ X ∈ quietLists g α, cov X = C := by
  classical
  obtain ⟨μ, _, v, a, hv, hvC⟩ := fullSet_rep hC.1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (card_le_of_isOrth hv)
  obtain ⟨X, hX⟩ : ∃ X : Vx d → Mat d, X = Function.extend e v (0 : Vx d → Mat d) := ⟨_, rfl⟩
  have h1 : ∀ k, X (e k) = v k := fun k => by
    rw [hX]
    exact e.injective.extend_apply v (0 : Vx d → Mat d) k
  have h2 : ∀ i, i ∉ Set.range e → X i = 0 := fun i hi => by
    rw [hX]
    exact Function.extend_apply' v (0 : Vx d → Mat d) i hi
  have hcov : cov X = cov v := by
    ext p q
    refine (Fintype.sum_of_injective e e.injective (fun k => v k p.1 p.2 * star (v k q.1 q.2))
      (fun i => X i p.1 p.2 * star (X i q.1 q.2)) (fun i hi => ?_) fun k => ?_).symm
    · show X i p.1 p.2 * star (X i q.1 q.2) = 0
      rw [h2 i hi, Matrix.zero_apply, zero_mul]
    · show v k p.1 p.2 * star (v k q.1 q.2) = X (e k) p.1 p.2 * star (X (e k) q.1 q.2)
      rw [h1]
  have hherm : ∀ i, (X i)ᴴ = X i := fun i => by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      rw [h1, hv.herm]
    · rw [h2 i hi, conjTranspose_zero]
  have hg : Good g α X := (good_iff hα).2 (by rw [hcov, hvC]; exact hC)
  refine ⟨X, ⟨hherm, ?_, hg.2.2⟩, hcov.trans hvC⟩
  have h3 : ∑ i, (X i)ᴴ * X i = 1 := hg.2.1.1
  simp only [hherm] at h3
  exact h3

/-- The quiet lists with `d ^ 2` self-adjoint members form a closed set. -/
theorem isClosed_quietLists (g : S → UMat d) (α : ℝ) : IsClosed (quietLists g α) := by
  have e : quietLists g α = (⋂ i, {X : Vx d → Mat d | (X i)ᴴ = X i}) ∩
      ({X | ∑ i, X i * X i = 1} ∩ {X | energy g X ≤ α}) := by
    ext X
    simp only [quietLists, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).matrix_conjTranspose (continuous_apply i)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).matrix_mul (continuous_apply i))
      continuous_const
  · exact isClosed_le (continuous_energy g) continuous_const

/-- They form a closed and bounded set in a space of finite dimension, so a compact set. -/
theorem isCompact_quietLists (g : S → UMat d) (α : ℝ) : IsCompact (quietLists g α) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Vx d → Mat d) _ (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox (isClosed_quietLists g α) ?_
  intro X hX i _ p _ q _
  refine mem_closedBall_zero_iff.2 ?_
  have h2 : ‖X i p q‖ ^ 2 ≤ fsq (X i) :=
    (Finset.single_le_sum (f := fun b => ‖X i p b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖X i a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))
  have h3 : fsq (X i) ≤ d :=
    (Finset.single_le_sum (f := fun i => fsq (X i)) (fun _ _ => fsq_nonneg _) (Finset.mem_univ i)).trans_eq
      (good_of_mem hX).2.1.sum_fsq
  have h4 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg d) two_ne_zero).1 (by linarith)

/-- **An unbeaten list.**  There is a quiet list `x` with `m_x(u D) ≤ 1/2` for all quiet lists `D`.  It is given by its
pieces, with squared norms `a`. -/
theorem exists_quiet_unbeaten (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) {u : UMat d} (hu : u * u = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ Good g α x ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good g α D → sc x a (cov (lconj u D)) ≤ d / 2 := by
  have hsub : covSet g α ⊆ fullSet d := fun C hC => hC.1
  have hne : (quietLists g α).Nonempty := by
    obtain ⟨C, hC⟩ := covSet_nonempty g hα
    obtain ⟨X, hX, -⟩ := exists_quietList hα hC
    exact ⟨X, hX⟩
  -- the lists that a quiet list does not beat form a closed set
  have hclosed : ∀ D : covSet g α,
      IsClosed {X ∈ quietLists g α | (0 : ℝ) ≤ game u (D : Matrix (Vx d) (Vx d) ℂ) (cov X)} := by
    intro D
    obtain ⟨ν, _, w, b, hw, -, hsw⟩ := covScore_spec D.2.1
    have e : (fun X : Vx d → Mat d => game u (D : Matrix (Vx d) (Vx d) ℂ) (cov X))
        = fun X => sc w b (cov (lconj u X)) - d / 2 := funext fun X => by rw [game, hsw, ← cov_lconj]
    have hcont : ContinuousOn (fun X : Vx d → Mat d => game u (D : Matrix (Vx d) (Vx d) ℂ) (cov X))
        (quietLists g α) := by
      rw [e]
      refine ContinuousOn.sub ?_ continuousOn_const
      refine (continuousOn_sc hw).comp (continuous_lconj u).continuousOn fun X hX => ?_
      show lnorm (lconj u X) ≤ 1
      rw [lnorm_lconj]
      exact (good_of_mem hX).2.1.bdd.lnorm_le
    exact (isClosed_quietLists g α).isClosed_le continuousOn_const hcont
  -- any finitely many of these sets have a common member
  have hfin : ∀ F : Finset (covSet g α), (quietLists g α ∩ ⋂ D ∈ F,
      {X ∈ quietLists g α | (0 : ℝ) ≤ game u (D : Matrix (Vx d) (Vx d) ℂ) (cov X)}).Nonempty := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using hne
    · haveI : Nonempty F := hF.to_subtype
      obtain ⟨C, hC, hwin⟩ := exists_mixture (covSet_convex g α) (f := game u)
        (fun C hC D hD => game_fair hu hC.1 hD.1) (fun C hC => game_concave u hC.1 (covSet_convex g α) hsub)
        (fun D : F => (D.1 : Matrix (Vx d) (Vx d) ℂ)) fun D => D.1.2
      obtain ⟨X, hX, hXC⟩ := exists_quietList hα hC
      refine ⟨X, hX, Set.mem_iInter₂.2 fun D hD => ⟨hX, ?_⟩⟩
      show (0 : ℝ) ≤ game u (D : Matrix (Vx d) (Vx d) ℂ) (cov X)
      have h1 : game u C (D : Matrix (Vx d) (Vx d) ℂ) ≤ 0 := hwin ⟨D, hD⟩
      rw [hXC, game_fair hu hC.1 D.2.1]
      linarith
  -- so all of them have a common member
  obtain ⟨X, hX, hall⟩ := (isCompact_quietLists g α).inter_iInter_nonempty _ hclosed hfin
  have hC : cov X ∈ covSet g α := (good_iff hα).1 (good_of_mem hX)
  obtain ⟨ι, _, x, a, hx, hxC, hsx⟩ := covScore_spec hC.1
  refine ⟨ι, inferInstance, x, a, hx, (good_iff hα).2 (by rw [hxC]; exact hC), fun {μ} _ D hD => ?_⟩
  have hD' : cov D ∈ covSet g α := (good_iff hα).1 hD
  have h1 : (0 : ℝ) ≤ game u (cov D) (cov X) := (Set.mem_iInter.1 hall ⟨cov D, hD'⟩).2
  rw [game_fair hu hC.1 hD'.1, game, hsx, ← cov_lconj] at h1
  linarith

end

end GroupApproximation.TwoTapes.Hotel

import GroupApproximation.TwoTapes.Lamps.Late

/-!
# From exact actions to models, for both norms at once

In a model of the group the identities of the group hold up to small errors.  For the average norm the errors
are small on *bounded lists* of matrices; for the operator norm they are small on *all* lists of length at most
`1`, for example on every single matrix.  The proofs use nothing else, so they are the same.

`Approx G` is what they use: a filter `F` on the models and a class `P` of lists of length at most `1` on which
`conj (g * h)` and `conj g ∘ conj h` differ by at most `ε` in every good enough model.

* `boundedLists`: the average norm;
* `Approx.transfer`: an inequality between sums of squares that holds in every action by isometries holds in
  the models up to `ε`;
* `Approx.of_exact`, `Approx.near_le`, `Approx.ctl`: the same with the energy of the list on the right side;
* `Approx.eq_of_mul_eq`: products that are equal in the group act nearly equally.
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- Models of a group, and lists on which their errors are small. -/
structure Approx (G : Type) [Group G] where
  F : Filter (Model G)
  P : ∀ (M : Model G) (ι : Type) [Fintype ι], (ι → Mat M.1) → Prop
  zero : ∀ M : Model G, P M Unit 0
  le_one : ∀ (M : Model G) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), P M ι Z → lnorm Z ≤ 1
  mul : ∀ (g h : G) (ε : ℝ), 0 < ε → ∀ᶠ M in F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), P M ι Z →
    lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ ε

/-- The average norm: the errors are small on bounded lists. -/
abbrev boundedLists (G : Type) [Group G] : Approx G where
  F := late G
  P := fun _ _ _ Z => Bdd Z
  zero := fun _ => Bdd.zero
  le_one := fun _ _ _ _ h => Bdd.lnorm_le h
  mul := fun g h _ hε => late_lconj_mul g h hε

theorem lnorm_act_le_wt {G : Type} [Group G] {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d)
    (a : MonoidAlgebra ℝ G) : lnorm (act φ Z a) ≤ wt a * lnorm Z := by
  rw [act_apply, wt, Finset.sum_mul]
  exact (lnorm_sum_le _).trans (Finset.sum_le_sum fun g _ => le_of_eq (by rw [lnorm_rsmul, lnorm_lconj]))

namespace Approx

variable {G : Type} [Group G] (T : Approx G)

theorem one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
    lnorm (lconj (M.2 1) Z - Z) ≤ ε := by
  filter_upwards [T.mul (1 : G) 1 ε hε] with M hM ι _ Z hZ
  have h1 := hM ι Z hZ
  rwa [mul_one, ← lconj_sub, lnorm_lconj, lnorm_sub_rev] at h1

/-- Products that are equal in the group act nearly equally. -/
theorem eq_of_mul_eq {g k g' k' : G} (h : g * k = g' * k') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lconj (M.2 g) (lconj (M.2 k) Z) - lconj (M.2 g') (lconj (M.2 k') Z)) ≤ ε := by
  filter_upwards [T.mul g k _ (half_pos hε), T.mul g' k' _ (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [lnorm_sub_rev, h] at h3
  linarith [lnorm_sub_le (lconj (M.2 g) (lconj (M.2 k) Z)) (lconj (M.2 (g' * k')) Z)
    (lconj (M.2 g') (lconj (M.2 k') Z)), h2 ι Z hZ]

/-- Left multiplication in the group algebra is nearly conjugation. -/
theorem act_mul (g : G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z (MonoidAlgebra.single g 1 * a) - lconj (M.2 g) (act M.2 Z a)) ≤ ε := by
  induction a using MonoidAlgebra.induction_linear generalizing ε with
  | zero =>
    refine Eventually.of_forall fun M ι _ Z _ => ?_
    rw [mul_zero, map_zero, lconj_zero, sub_zero, lnorm_zero]; exact hε.le
  | add x y hx hy =>
    filter_upwards [hx (half_pos hε), hy (half_pos hε)] with M h1 h2 ι _ Z hZ
    rw [mul_add, map_add, map_add, lconj_add, add_sub_add_comm]
    linarith [lnorm_add_le (act M.2 Z (MonoidAlgebra.single g 1 * x) - lconj (M.2 g) (act M.2 Z x))
      (act M.2 Z (MonoidAlgebra.single g 1 * y) - lconj (M.2 g) (act M.2 Z y)), h1 ι Z hZ, h2 ι Z hZ]
  | single h r =>
    have hr : 0 < |r| + 1 := by positivity
    filter_upwards [T.mul g h _ (div_pos hε hr)] with M h1 ι _ Z hZ
    rw [MonoidAlgebra.single_mul_single, one_mul, act_single, act_single, lconj_rsmul, ← smul_sub, lnorm_rsmul]
    calc |r| * lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ |r| * (ε / (|r| + 1)) := by
          gcongr; exact h1 ι Z hZ
      _ ≤ (|r| + 1) * (ε / (|r| + 1)) := by gcongr; linarith
      _ = ε := by field_simp

theorem act_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z (1 : MonoidAlgebra ℝ G) - Z) ≤ ε := by
  filter_upwards [T.one hε] with M h1 ι _ Z hZ
  rw [MonoidAlgebra.one_def, act_single, one_smul]; exact h1 ι Z hZ

/-- **Transfer.**  A limit of the pairings `⟨a Z, b Z⟩` along an ultrafilter is an action by isometries. -/
theorem transfer {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → MonoidAlgebra ℝ G) (b : μ → MonoidAlgebra ℝ G)
    (c : ℝ) (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ c * ∑ l, ‖Φ (b l) v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε := by
  by_contra hcon
  rw [not_eventually, frequently_iff_neBot] at hcon
  set S : Set (Model G) := {M | ¬ ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε} with hS
  have hdata : ∀ M : Model G, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat M.1), T.P M ι Z ∧
      (M ∈ S → c * ∑ l, lsq (act M.2 Z (b l)) + ε < ∑ k, lsq (act M.2 Z (a k))) := by
    intro M
    by_cases hM : M ∈ S
    · have hM' := hM
      simp only [hS, Set.mem_setOf_eq, not_forall, not_le] at hM'
      obtain ⟨ι, _, Z, hZ, h1⟩ := hM'
      exact ⟨ι, _, Z, hZ, fun _ => h1⟩
    · exact ⟨Unit, inferInstance, 0, T.zero M, fun h1 => absurd h1 hM⟩
  choose ι inst Z hZ hbad using hdata
  have hle : ∀ M x, lnorm (act M.2 (Z M) x) ≤ wt x := fun M x =>
    (lnorm_act_le_wt _ _ _).trans (mul_le_of_le_one_right (wt_nonneg _) (T.le_one M (ι M) (Z M) (hZ M)))
  let Q : FormFamily G (Model G) :=
    { q := fun M x y => lip (act M.2 (Z M) x) (act M.2 (Z M) y)
      symm := fun M x y => lip_comm _ _
      add := fun M x y z => by rw [map_add, lip_add_left]
      smul := fun M r x z => by rw [map_smul, lip_smul_left]
      nonneg := fun M x => by rw [lip_self]; exact lsq_nonneg _
      bound := fun x y => ⟨wt x * wt y, fun M => (abs_lip_le _ _).trans
        (mul_le_mul (hle M x) (hle M y) (lnorm_nonneg _) (wt_nonneg _))⟩ }
  have hq : ∀ M x, Q.q M x x = lsq (act M.2 (Z M) x) := fun M x => lip_self _
  have hq' : ∀ M x, √(Q.q M x x) = lnorm (act M.2 (Z M) x) := fun M x => by rw [hq, lnorm]
  haveI := hcon
  let U : Ultrafilter (Model G) := Ultrafilter.of (T.F ⊓ 𝓟 S)
  have hU : (U : Filter (Model G)) ≤ T.F ⊓ 𝓟 S := Ultrafilter.of_le _
  have hUl : (U : Filter (Model G)) ≤ T.F := hU.trans inf_le_left
  have hUS : ∀ᶠ M in (U : Filter (Model G)), M ∈ S := hU (mem_inf_of_right (mem_principal_self S))
  obtain ⟨H, i1, i2, Φ, v, hΦ, hlim⟩ := Q.exists_limit U (by
    intro g x
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hUl (T.act_mul g x (half_pos hη))] with M hM
    have h1 := hM (ι M) (Z M) (hZ M)
    rw [hq', hq', dist_zero_right, Real.norm_eq_abs, abs_lt]
    have h2 := lnorm_le_add (act M.2 (Z M) (MonoidAlgebra.single g 1 * x)) (lconj (M.2 g) (act M.2 (Z M) x))
    have h3 := lnorm_le_add (lconj (M.2 g) (act M.2 (Z M) x)) (act M.2 (Z M) (MonoidAlgebra.single g 1 * x))
    rw [lnorm_sub_rev] at h3
    rw [lnorm_lconj] at h2 h3
    constructor <;> linarith)
  have hA : Tendsto (fun M => ∑ k, lsq (act M.2 (Z M) (a k))) U (𝓝 (∑ k, ‖Φ (a k) v‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ => by simpa only [hq] using hlim (a k)
  have hB : Tendsto (fun M => c * ∑ l, lsq (act M.2 (Z M) (b l)) + ε) U (𝓝 (c * ∑ l, ‖Φ (b l) v‖ ^ 2 + ε)) :=
    ((tendsto_finsetSum _ fun l _ => by simpa only [hq] using hlim (b l)).const_mul c).add_const ε
  have h1 := le_of_tendsto_of_tendsto hB hA (hUS.mono fun M hM => (hbad M hM).le)
  have h2 := h H Φ hΦ v
  linarith

/-! ### With the energy of the list -/

/-- Formal and literal energies agree up to `ε`. -/
theorem energy_act {σ : Type} [Fintype σ] (u : σ → G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (edisp (Lamps.fam M u) (act M.2 Z a) - lcat fun x => act M.2 Z (Lamps.fdisp u a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => T.act_mul (u x) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (Lamps.fam M u) (act M.2 Z a) - (lcat fun x => act M.2 Z (Lamps.fdisp u a x))
      = lcat fun x => lconj (M.2 (u x)) (act M.2 Z a) - act M.2 Z (gl (u x) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, Lamps.fdisp, map_sub, Lamps.fam]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem energy_one {σ : Type} [Fintype σ] (u : σ → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lcat fun x => act M.2 Z (Lamps.fdisp u 1 x)) ≤ energy (Lamps.fam M u) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [T.energy_act u 1 (half_pos hε), T.act_one (div_pos (half_pos hε) hc)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (Lamps.fdisp u 1 x)) (edisp (Lamps.fam M u) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (Lamps.fam M u) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-- An estimate by the energy in all actions by isometries passes to the models. -/
theorem of_exact {κ σ : Type} [Fintype κ] [Fintype σ] (u : σ → G) (a : κ → MonoidAlgebra ℝ G) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * Lamps.en u Φ v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (Lamps.fam M u) Z + ε := by
  have h1 := T.transfer a (Lamps.fdisp u 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [Lamps.en_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, T.energy_one u (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (Lamps.fdisp u 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (Lamps.fdisp u 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (Lamps.fam M u) Z + ε / 2 := by
    calc C * x ≤ C * (energy (Lamps.fam M u) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (Lamps.fam M u) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (Lamps.fam M u) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

/-- An element of the group algebra that moves vectors little moves lists little. -/
theorem near_le {σ : Type} [Fintype σ] {u : σ → G} {a : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C)
    (h : Lamps.Ctl u a C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z a - Z) ≤ C * energy (Lamps.fam M u) Z + ε := by
  filter_upwards [T.of_exact u (fun _ : Unit => a - 1) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply]
      exact h.sq_le Φ hΦ v) (half_pos hε), T.act_one (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [lnorm_lcat_unit, map_sub] at h3
  linarith [lnorm_sub_le (act M.2 Z a) (act M.2 Z 1) Z, h2 ι Z hZ]

/-- The same for a group element. -/
theorem ctl {σ : Type} [Fintype σ] {u : σ → G} {g : G} {C : ℝ} (hC : 0 ≤ C) (h : Lamps.Ctl u (gl g) C) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lconj (M.2 g) Z - Z) ≤ C * energy (Lamps.fam M u) Z + ε := by
  filter_upwards [T.near_le hC h hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [gl, act_single, one_smul] at h2

end Approx

end

end GroupApproximation.TwoTapes.Hotel

import GroupApproximation.KExclusion.Price.Balance
import GroupApproximation.KExclusion.Price.Cells
import GroupApproximation.KExclusion.Price.Dip
import GroupApproximation.KExclusion.Price.Regions

/-!
# A way through two tubes, and two such ways that do not meet

Let `[lo, hi]` be a cone of directions with the same price.  To come from `0` to a place `y` in a
direction inside the cone one may first go along `hi` and then along `lo`, or first along `lo` and
then along `hi`.  Both ways consist of two long tubes and of five short pieces that connect them
(`excess_le_joints`).

* `disjoint_ways`: the two tubes of the first way are disjoint from the two tubes of the second.
* `integral_joints_le`: the short pieces cost little.
* `Cone.tube_facts`: what is known about the least excess of a tube, in the unit of the whole way.

Going around in two ways that do not meet is an idea of OpenAI, "Strict convexity and
differentiability of the planar exponential first-passage limit shape" (24 September 2026), and of
S. Armstrong and A. Bou-Rabee, "Geodesics and the limit shape in planar first-passage percolation"
(28 November 2026), Part V, for first passage percolation.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace GroupApproximation.KExclusion.Price

variable {a b w lo hi : ℝ} {g : ℝ → ℝ}

theorem HasMoments.div_const {f : Blocks → ℝ} (hf : HasMoments f) (c : ℝ) :
    HasMoments fun ω ↦ f ω / c :=
  ⟨hf.1.div_const c, fun q ↦ by
    have h := (hf.2 q).div_const (|c| ^ q)
    simpa only [abs_div, div_pow] using h⟩

/-! ### Functions of disjoint sets of clocks -/

theorem indepFun_of_disjoint {A B : Set (ℤ × ℕ)} (hAB : Disjoint A B) {U V : Blocks → ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (cU : ∀ ω ω' : Blocks, (∀ p ∈ A, ω p = ω' p) → U ω = U ω')
    (cV : ∀ ω ω' : Blocks, (∀ p ∈ B, ω p = ω' p) → V ω = V ω') : IndepFun U V blockLaw := by
  have h : iIndepFun (fun i : Bool ↦ cond i U V) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun i : Bool ↦ cond i A B) ?_ ?_ ?_
    · intro i j hij
      cases i <;> cases j
      · exact absurd rfl hij
      · exact hAB.symm
      · exact hAB
      · exact absurd rfl hij
    · intro i
      cases i
      · exact hV
      · exact hU
    · intro i
      cases i
      · exact cV
      · exact cU
  exact h.indepFun (i := true) (j := false) (by decide)

/-- The clocks of a tube between the times `m` and `m + n`. -/
def tubeBlock (e : ℝ) (ρ : ℕ) (x₀ : ℤ) (m n : ℕ) : Set (ℤ × ℕ) :=
  {p | p ∈ tube e ρ x₀ m ∧ m ≤ p.2 ∧ p.2 < m + n}

theorem disjoint_tubeBlock {e e' : ℝ} {ρ : ℕ} {x₀ x₀' : ℤ} {m m' n n' : ℕ}
    (h : ∀ k : ℕ, m ≤ k → k < m + n → m' ≤ k → k < m' + n' →
      4 * (ρ : ℝ) < x₀ + e * ((k : ℝ) - m) - (x₀' + e' * ((k : ℝ) - m'))) :
    Disjoint (tubeBlock e ρ x₀ m n) (tubeBlock e' ρ x₀' m' n') := by
  refine Set.disjoint_left.2 fun p h₁ h₂ ↦ ?_
  obtain ⟨a₁, a₂, a₃⟩ := h₁
  obtain ⟨b₁, b₂, b₃⟩ := h₂
  have h₃ := h p.2 a₂ a₃ b₂ b₃
  have a₄ : |(p.1 : ℝ) - x₀ - e * ((p.2 : ℝ) - m)| ≤ 2 * ρ := a₁
  have b₄ : |(p.1 : ℝ) - x₀' - e' * ((p.2 : ℝ) - m')| ≤ 2 * ρ := b₁
  have a₅ := (abs_le.1 a₄).1
  have b₅ := (abs_le.1 b₄).2
  linarith

/-- **The two ways do not meet.**  The first one begins in the direction `(lo + hi) / 2 +
(hi - lo) / 16`, goes along `hi`, then along `lo`, and ends in the direction `(lo + hi) / 2 -
(hi - lo) / 16`; the second one takes the same pieces in the opposite order. -/
theorem disjoint_ways (hD : lo < hi) (hD₂ : hi - lo ≤ 2) {ρ τ n₁ n₂ ν : ℕ} {y p p' : ℤ}
    (hρ : 1 ≤ ρ) (hτ : 64 * (ρ : ℝ) ≤ (hi - lo) * τ) (hτ' : 2 * ρ ≤ τ)
    (hp : p = ⌊((lo + hi) / 2 + (hi - lo) / 16) * τ⌋)
    (hp' : p' = ⌊((lo + hi) / 2 - (hi - lo) / 16) * τ⌋)
    (hy : |(y : ℝ) - (lo + hi) / 2 * (τ + n₁ + τ + ν + τ + n₂ + τ : ℕ)| ≤
      (hi - lo) / 4 * (τ + n₁ + τ + ν + τ + n₂ + τ : ℕ))
    (hl : 64 * (τ : ℝ) ≤ (hi - lo) * (τ + n₁ + τ + ν + τ + n₂ + τ : ℕ)) :
    Disjoint
      (tubeBlock hi ρ p τ n₁ ∪ tubeBlock lo ρ (y - p' - ⌊lo * n₂⌋) (τ + n₁ + τ + ν + τ) n₂)
      (tubeBlock lo ρ p' τ n₂ ∪ tubeBlock hi ρ (y - p - ⌊hi * n₁⌋) (τ + n₂ + τ + ν + τ) n₁) := by
  have r₁ : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have r₂ : 2 * (ρ : ℝ) ≤ τ := by exact_mod_cast hτ'
  have p₁ := Int.floor_le (((lo + hi) / 2 + (hi - lo) / 16) * (τ : ℝ))
  have p₂ := Int.lt_floor_add_one (((lo + hi) / 2 + (hi - lo) / 16) * (τ : ℝ))
  have q₁ := Int.floor_le (((lo + hi) / 2 - (hi - lo) / 16) * (τ : ℝ))
  have q₂ := Int.lt_floor_add_one (((lo + hi) / 2 - (hi - lo) / 16) * (τ : ℝ))
  rw [← hp] at p₁ p₂
  rw [← hp'] at q₁ q₂
  have f₁ := Int.floor_le (hi * (n₁ : ℝ))
  have f₂ := Int.lt_floor_add_one (hi * (n₁ : ℝ))
  have g₁ := Int.floor_le (lo * (n₂ : ℝ))
  have g₂ := Int.lt_floor_add_one (lo * (n₂ : ℝ))
  push_cast at hy hl
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  have t₁ : (hi - lo) * (τ : ℝ) ≤ 2 * τ := mul_le_mul_of_nonneg_right hD₂ (Nat.cast_nonneg τ)
  have d₀ : 0 ≤ hi - lo := (sub_pos.2 hD).le
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨disjoint_tubeBlock fun k h₁ _ _ _ ↦ ?_, disjoint_tubeBlock fun k _ _ _ _ ↦ ?_⟩,
    disjoint_tubeBlock fun k _ _ _ _ ↦ ?_, disjoint_tubeBlock fun k _ h₂ _ _ ↦ ?_⟩
  · -- both ways begin
    have k₁ : (τ : ℝ) ≤ k := by exact_mod_cast h₁
    have k₂ := mul_nonneg d₀ (sub_nonneg.2 k₁)
    linarith
  · -- two parallel tubes
    push_cast
    linarith
  · push_cast
    linarith
  · -- both ways end
    have k₁ : (k : ℝ) ≤ (τ + n₁ + τ + ν + τ + n₂ : ℕ) := by exact_mod_cast h₂.le
    push_cast at k₁ ⊢
    have k₂ := mul_nonneg d₀ (sub_nonneg.2 k₁)
    linarith

/-! ### The short pieces -/

/-- The cost of the short pieces of a way: from `0` to the cell around `c`, where the first tube
begins; from the cell around `c₁`, where it ends, to `z`; from `z` to `z'`; from `z'` to the cell
around `c'`, where the second tube begins; from the cell around `c₁'`, where it ends, to `y`. -/
noncomputable def joints (a b w : ℝ) (P τ n₁ ν n₂ : ℕ) (c c₁ z z' c' c₁' y : ℤ) (ω : Blocks) : ℝ :=
  cellMax (fun u ↦ excess a b w ω 0 τ 0 u) c P +
    cellMax (fun u ↦ excess a b w ω (τ + n₁) τ u z) c₁ P +
    max (excess a b w ω (τ + n₁ + τ) ν z z') 0 +
    cellMax (fun u ↦ excess a b w ω (τ + n₁ + τ + ν) τ z' u) c' P +
    cellMax (fun u ↦ excess a b w ω (τ + n₁ + τ + ν + τ + n₂) τ u y) c₁' P

theorem joints_nonneg (a b w : ℝ) (P τ n₁ ν n₂ : ℕ) (c c₁ z z' c' c₁' y : ℤ) (ω : Blocks) :
    0 ≤ joints a b w P τ n₁ ν n₂ c c₁ z z' c' c₁' y ω :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (cellMax_nonneg _ _ _) (cellMax_nonneg _ _ _))
    (le_max_right _ _)) (cellMax_nonneg _ _ _)) (cellMax_nonneg _ _ _)

/-- **A way through two tubes.** -/
theorem excess_le_joints (ha : 0 ≤ a) (hb : 0 ≤ b) (w e e' : ℝ) {ρ P : ℕ} (hρ : 1 ≤ ρ)
    (hP : 2 * ρ ≤ P) (τ n₁ ν n₂ : ℕ) (c z z' c' y : ℤ) (ω : Blocks) :
    excess a b w ω 0 (τ + n₁ + τ + ν + τ + n₂ + τ) 0 y ≤
      -depth a b w e ρ c τ n₁ ω + -depth a b w e' ρ c' (τ + n₁ + τ + ν + τ) n₂ ω +
        joints a b w P τ n₁ ν n₂ c (c + ⌊e * n₁⌋) z z' c' (c' + ⌊e' * n₂⌋) y ω := by
  have hP' : 2 * (ρ : ℤ) ≤ P := by exact_mod_cast hP
  obtain ⟨x₁, y₁, a₁, a₂, a₃⟩ := exists_excess_le (a := a) (b := b) w e hρ c τ n₁ ω
  obtain ⟨x₂, y₂, b₁, b₂, b₃⟩ :=
    exists_excess_le (a := a) (b := b) w e' hρ c' (τ + n₁ + τ + ν + τ) n₂ ω
  have h₁ := excess_add_le ha hb w ω 0 (τ + n₁ + τ + ν + τ + n₂) τ 0 y₂ y
  have h₂ := excess_add_le ha hb w ω 0 (τ + n₁ + τ + ν + τ) n₂ 0 x₂ y₂
  have h₃ := excess_add_le ha hb w ω 0 (τ + n₁ + τ + ν) τ 0 z' x₂
  have h₄ := excess_add_le ha hb w ω 0 (τ + n₁ + τ) ν 0 z z'
  have h₅ := excess_add_le ha hb w ω 0 (τ + n₁) τ 0 y₁ z
  have h₆ := excess_add_le ha hb w ω 0 τ n₁ 0 x₁ y₁
  rw [Nat.zero_add] at h₁ h₂ h₃ h₄ h₅ h₆
  have k₁ := le_cellMax (fun u ↦ excess a b w ω 0 τ 0 u) (a₁.trans hP')
  have k₂ := le_cellMax (fun u ↦ excess a b w ω (τ + n₁) τ u z) (a₂.trans hP')
  have k₃ := le_max_left (excess a b w ω (τ + n₁ + τ) ν z z') 0
  have k₄ := le_cellMax (fun u ↦ excess a b w ω (τ + n₁ + τ + ν) τ z' u) (b₁.trans hP')
  have k₅ := le_cellMax (fun u ↦ excess a b w ω (τ + n₁ + τ + ν + τ + n₂) τ u y) (b₂.trans hP')
  unfold joints
  linarith

theorem hasMoments_joints (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (P τ n₁ ν n₂ : ℕ)
    (c c₁ z z' c' c₁' y : ℤ) :
    HasMoments (joints a b w P τ n₁ ν n₂ c c₁ z z' c' c₁' y) :=
  ((((hasMoments_cellMax (X := fun u ω ↦ excess a b w ω 0 τ 0 u)
    (fun u ↦ hasMoments_excess ha hb w _ _ _ _) c P).add
      (hasMoments_cellMax (X := fun u ω ↦ excess a b w ω (τ + n₁) τ u z)
        (fun u ↦ hasMoments_excess ha hb w _ _ _ _) c₁ P)).add
      (hasMoments_excess ha hb w (τ + n₁ + τ) ν z z').max_zero).add
      (hasMoments_cellMax (X := fun u ω ↦ excess a b w ω (τ + n₁ + τ + ν) τ z' u)
        (fun u ↦ hasMoments_excess ha hb w _ _ _ _) c' P)).add
      (hasMoments_cellMax (X := fun u ω ↦ excess a b w ω (τ + n₁ + τ + ν + τ + n₂) τ u y)
        (fun u ↦ hasMoments_excess ha hb w _ _ _ _) c₁' P)

/-- **The short pieces cost little,** if the moments of order `k + 1` for the short times are small.
Here `p` and `p'` are the numbers of steps before the first tube and after the second one, and `o`
is that between a tube and the piece in the middle. -/
theorem integral_joints_le (ha : 0 ≤ a) (hb : 0 ≤ b) {v D I l : ℝ} {P τ n₁ ν n₂ k : ℕ}
    {p p' o y F F' : ℤ} (hl : 0 < l)
    (h₁ : ∀ (s : ℕ) (x c : ℤ), |(c : ℝ) - x - v * τ| ≤ D / 8 * τ →
      ∫ ω, cellMax (fun u ↦ excess a b w ω s τ x u) c P ^ (k + 1) ∂blockLaw ≤ I)
    (h₂ : ∀ (s : ℕ) (x c : ℤ), |(x : ℝ) - c - v * τ| ≤ D / 8 * τ →
      ∫ ω, cellMax (fun u ↦ excess a b w ω s τ u x) c P ^ (k + 1) ∂blockLaw ≤ I)
    (h₃ : ∀ (s : ℕ) (x x' : ℤ), |(x' : ℝ) - x - v * ν| ≤ D / 4 * ν →
      ∫ ω, max (excess a b w ω s ν x x') 0 ^ (k + 1) ∂blockLaw ≤ I)
    (hp : |(p : ℝ) - v * τ| ≤ D / 8 * τ) (hp' : |(p' : ℝ) - v * τ| ≤ D / 8 * τ)
    (ho : |(o : ℝ) - v * τ| ≤ D / 8 * τ)
    (hm : |(y : ℝ) - p - p' - F - F' - 2 * o - v * ν| ≤ D / 4 * ν) :
    ∫ ω, joints a b w P τ n₁ ν n₂ p (p + F) (p + F + o) (y - p' - F' - o) (y - p' - F')
      (y - p' - F' + F') y ω ∂blockLaw ≤ 5 * (l + I / l ^ k) := by
  have m₁ := hasMoments_cellMax (X := fun u ω ↦ excess a b w ω 0 τ 0 u)
    (fun u ↦ hasMoments_excess ha hb w _ _ _ _) p P
  have m₂ := hasMoments_cellMax (X := fun u ω ↦ excess a b w ω (τ + n₁) τ u (p + F + o))
    (fun u ↦ hasMoments_excess ha hb w _ _ _ _) (p + F) P
  have m₃ := (hasMoments_excess ha hb w (τ + n₁ + τ) ν (p + F + o) (y - p' - F' - o)).max_zero
  have m₄ := hasMoments_cellMax
    (X := fun u ω ↦ excess a b w ω (τ + n₁ + τ + ν) τ (y - p' - F' - o) u)
    (fun u ↦ hasMoments_excess ha hb w _ _ _ _) (y - p' - F') P
  have m₅ := hasMoments_cellMax (X := fun u ω ↦ excess a b w ω (τ + n₁ + τ + ν + τ + n₂) τ u y)
    (fun u ↦ hasMoments_excess ha hb w _ _ _ _) (y - p' - F' + F') P
  have b₁ := integral_le_of_pow m₁ (fun ω ↦ cellMax_nonneg _ _ _) hl (h₁ 0 0 p (by
    rwa [Int.cast_zero, sub_zero]))
  have b₂ := integral_le_of_pow m₂ (fun ω ↦ cellMax_nonneg _ _ _) hl
    (h₂ (τ + n₁) (p + F + o) (p + F) (by
      have e : ((p + F + o : ℤ) : ℝ) - ((p + F : ℤ) : ℝ) - v * τ = o - v * τ := by
        push_cast
        ring
      rwa [e]))
  have b₃ := integral_le_of_pow m₃ (fun ω ↦ le_max_right _ _) hl
    (h₃ (τ + n₁ + τ) (p + F + o) (y - p' - F' - o) (by
      have e : ((y - p' - F' - o : ℤ) : ℝ) - ((p + F + o : ℤ) : ℝ) - v * ν =
          y - p - p' - F - F' - 2 * o - v * ν := by
        push_cast
        ring
      rwa [e]))
  have b₄ := integral_le_of_pow m₄ (fun ω ↦ cellMax_nonneg _ _ _) hl
    (h₁ (τ + n₁ + τ + ν) (y - p' - F' - o) (y - p' - F') (by
      have e : ((y - p' - F' : ℤ) : ℝ) - ((y - p' - F' - o : ℤ) : ℝ) - v * τ = o - v * τ := by
        push_cast
        ring
      rwa [e]))
  have b₅ := integral_le_of_pow m₅ (fun ω ↦ cellMax_nonneg _ _ _) hl
    (h₂ (τ + n₁ + τ + ν + τ + n₂) y (y - p' - F' + F') (by
      have e : (y : ℝ) - ((y - p' - F' + F' : ℤ) : ℝ) - v * τ = p' - v * τ := by
        push_cast
        ring
      rwa [e]))
  unfold joints
  rw [integral_add (((m₁.add m₂).add m₃).add m₄).integrable m₅.integrable,
    integral_add ((m₁.add m₂).add m₃).integrable m₄.integrable,
    integral_add (m₁.add m₂).integrable m₃.integrable,
    integral_add m₁.integrable m₂.integrable]
  linarith

/-! ### The tubes -/

/-- **What is known about a tube,** in the unit `S` of a longer time.  The number `R₁` is the unit
for the length of the tube. -/
theorem Cone.tube_facts (h : Cone a b w lo hi g) {κ C R₁ S s η : ℝ} {ρ n : ℕ} (hκ : 2 < κ)
    (hC : 0 ≤ C) (hR₁ : 0 < R₁) (hS : R₁ ≤ S) (hS' : S ≤ 8 * R₁)
    (hdip : ∀ (m : ℕ) (c : ℤ) (u : ℝ), 0 < u →
      blockLaw.real {ω | u * R₁ ≤ dip a b w m n c ω} ≤ C * u ^ (-κ))
    (e : ℝ) (hρ : 1 ≤ ρ) (hn : 1 ≤ n) (hρn : 2 * ρ ≤ n) (hs : 0 < s) (hη : 0 ≤ η)
    (hsl : ∫ ω, clip (8 * s) (-depth a b w e ρ 0 0 n ω / R₁) ∂blockLaw ≤ η) (x₀ : ℤ) (m : ℕ) :
    HasMoments (fun ω ↦ -depth a b w e ρ x₀ m n ω / S) ∧
      ∫ ω, clip s (-depth a b w e ρ x₀ m n ω / S) ∂blockLaw ≤
        η + (1 + 4 * C / (1 - 2 ^ (2 - κ))) / (2 * s) ∧
      ∫ ω, max (-(-depth a b w e ρ x₀ m n ω / S)) 0 ^ 2 ∂blockLaw ≤
        1 + 4 * C / (1 - 2 ^ (2 - κ)) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have S₀ : 0 < S := hR₁.trans_le hS
  have hd := hasMoments_depth ha hb w e hρ x₀ m n
  have hv := hd.neg.div_const R₁
  have hy := hd.neg.div_const S
  -- the dip bounds the tube from below
  have hf := (hasMoments_dip ha hb w m n x₀).div_const R₁
  have f₀ : ∀ ω, 0 ≤ dip a b w m n x₀ ω / R₁ := fun ω ↦ div_nonneg (dip_nonneg _ _ _ _ _ _ _) hR₁.le
  have h₁ := integral_sq_le_of_tail hf f₀ hκ hC fun u hu ↦ by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hdip m x₀ u hu)
    have h₂ : u ≤ dip a b w m n x₀ ω / R₁ := hω
    exact (le_div_iff₀ hR₁).1 h₂
  have pv : ∀ ω, max (-(-depth a b w e ρ x₀ m n ω / R₁)) 0 ≤ dip a b w m n x₀ ω / R₁ := by
    intro ω
    refine max_le ?_ (f₀ ω)
    rw [neg_div, neg_neg]
    exact div_le_div_of_nonneg_right (h.depth_le_dip e hρ hn hρn x₀ m ω) hR₁.le
  have h₂ : ∫ ω, max (-(-depth a b w e ρ x₀ m n ω / R₁)) 0 ^ 2 ∂blockLaw ≤
      1 + 4 * C / (1 - 2 ^ (2 - κ)) :=
    (integral_mono (hv.neg.max_zero.integrable_pow 2) (hf.integrable_pow 2)
      fun ω ↦ pow_le_pow_left₀ (le_max_right _ _) (pv ω) 2).trans h₁
  -- the change of the unit
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = R₁ / S := ⟨_, rfl⟩
  have l₀ : 0 < l := by
    rw [hl]
    exact div_pos hR₁ S₀
  have l₁ : l ≤ 1 := by
    rw [hl]
    exact (div_le_one S₀).2 hS
  have l₂ : 1 ≤ l * 8 := by
    rw [hl, div_mul_eq_mul_div, le_div_iff₀ S₀]
    linarith
  have unit : ∀ ω, -depth a b w e ρ x₀ m n ω / S = l * (-depth a b w e ρ x₀ m n ω / R₁) := by
    intro ω
    rw [hl, div_mul_div_comm, mul_comm R₁, mul_div_mul_right _ _ hR₁.ne']
  have h₃ : ∫ ω, clip (8 * s) (-depth a b w e ρ x₀ m n ω / R₁) ∂blockLaw ≤ η :=
    (((identDistrib_depth ha hb w e hρ x₀ m n).comp (u := fun x ↦ clip (8 * s) (-x / R₁))
      ((measurable_clip (8 * s)).comp (measurable_neg.div_const _))).integral_eq).le.trans hsl
  refine ⟨hy, ?_, ?_⟩
  · have h₄ := integral_clip_mul_le hv (s := s) (s' := 8 * s) hs l₀ l₁ (by
      have h₅ := mul_le_mul_of_nonneg_right l₂ hs.le
      linarith) hη h₃ h₂
    simp only [unit]
    exact h₄
  · refine le_trans (integral_mono (hy.neg.max_zero.integrable_pow 2)
      (hv.neg.max_zero.integrable_pow 2) fun ω ↦ ?_) h₂
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (le_max_right _ _)) 2
    rw [unit, ← mul_neg]
    refine (mul_le_mul_of_nonneg_left (le_max_left _ 0) l₀.le).trans ?_
    exact mul_le_of_le_one_left (le_max_right _ _) l₁

/-- The pair of tubes of one way depends only on their clocks. -/
theorem clip_depth_congr {e e' s S : ℝ} {ρ : ℕ} {x₀ x₀' : ℤ} {m m' n n' : ℕ} (ω ω' : Blocks)
    (h : ∀ p ∈ tubeBlock e ρ x₀ m n ∪ tubeBlock e' ρ x₀' m' n', ω p = ω' p) :
    clip s (-depth a b w e ρ x₀ m n ω / S) + clip s (-depth a b w e' ρ x₀' m' n' ω / S) =
      clip s (-depth a b w e ρ x₀ m n ω' / S) + clip s (-depth a b w e' ρ x₀' m' n' ω' / S) := by
  have h₁ : depth a b w e ρ x₀ m n ω = depth a b w e ρ x₀ m n ω' :=
    depth_congr fun p k₁ k₂ k₃ ↦ h p (Or.inl ⟨k₁, k₂, k₃⟩)
  have h₂ : depth a b w e' ρ x₀' m' n' ω = depth a b w e' ρ x₀' m' n' ω' :=
    depth_congr fun p k₁ k₂ k₃ ↦ h p (Or.inr ⟨k₁, k₂, k₃⟩)
  rw [h₁, h₂]

end GroupApproximation.KExclusion.Price

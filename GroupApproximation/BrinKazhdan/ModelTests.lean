import GroupApproximation.BooneHigman.V.Group
import GroupApproximation.BrinKazhdan.Exchange
import GroupApproximation.TwoTapes.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests of the definitions

* `prepend` puts a word in front of a sequence;
* the elements of `brinV n` are the permutations of the cube given by a table on a finite grid; an exchange of two
  bricks is one, and flipping every letter of one tape is not;
* `brinV 1` is Thompson's group `V`, and `brinV 2` is Brin's group `2V`, as they are defined elsewhere in this
  library;
* finite groups have property (T), and the infinite cyclic group does not.

That `brinV n` agrees with Brin's own definition by pairs of patterns is shown in `BrinKazhdan/Patterns.lean`.
-/

set_option autoImplicit false

namespace GroupApproximation
namespace BrinKazhdan

/-! ### Prefixes -/

example (x : Tape) : prepend [true, false] x 0 = true := rfl

example (x : Tape) : prepend [true, false] x 1 = false := rfl

example (x : Tape) : prepend [true, false] x 2 = x 0 := rfl

/-! ### The groups `nV` -/

/-- **The local definition agrees with the definition by finite tables**: a permutation of the cube belongs to
`brinV n` exactly when, for some `N`, it moves each cell of the grid with words of length `N` by one prefix
replacement. -/
theorem mem_brinV_iff_grid {n : ℕ} (f : Equiv.Perm (Cube n)) : f ∈ brinV n ↔
    ∃ N : ℕ, ∀ p : Address n, (∀ i, (p i).length = N) → ∃ a, ReplacesPrefixes f p a := by
  constructor
  · intro hf
    obtain ⟨N, hN⟩ := exists_depth ⟨f, hf⟩
    exact ⟨N, fun p hp ↦ hN p fun i ↦ (hp i).ge⟩
  · rintro ⟨N, h⟩
    refine mem_brinV_of_local fun x ↦ ?_
    obtain ⟨p, u, hp, hx⟩ := exists_fill (fun _ ↦ N) x
    obtain ⟨a, ha⟩ := h p hp
    exact ⟨p, a, ⟨u, hx.symm⟩, ha⟩

/-- The exchange of the two halves of the cube on tape `i` is a nontrivial element. -/
example {n : ℕ} (i : Fin n) :
    ∃ f ∈ brinV n, f ≠ 1 ∧ ReplacesPrefixes f (one i [false]) (one i [true]) := by
  have hd : Disjoint (brick (one i [false])) (brick (one i [true])) := disjoint_one i (by decide)
  have h := exch_left hd
  refine ⟨(exch (one i [false]) (one i [true])).1, (exch (one i [false]) (one i [true])).2, ?_, h⟩
  intro h1
  rw [h1] at h
  refine Set.disjoint_left.1 hd (fill_mem_brick _ fun _ _ ↦ false) ?_
  exact ⟨fun _ _ ↦ false, (h _).symm⟩

/-- Flip every letter of tape `i`. -/
def flipTape {n : ℕ} (i : Fin n) : Equiv.Perm (Cube n) where
  toFun x j k := if j = i then !x j k else x j k
  invFun x j k := if j = i then !x j k else x j k
  left_inv x := by
    funext j k
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    funext j k
    by_cases h : j = i <;> simp [h]

/-- Flipping every letter of a tape is a homeomorphism of the cube, but not an element of `nV`. -/
theorem flipTape_notMem {n : ℕ} (i : Fin n) : flipTape i ∉ brinV n := by
  intro h
  have h' : IsLocalReplacement (flipTape i) := h
  obtain ⟨p, a, _, -, hf⟩ := h' fun _ _ ↦ false
  have h1 : (if i = i then !prepend (p i) (fun _ ↦ true) ((p i).length + (a i).length)
      else prepend (p i) (fun _ ↦ true) ((p i).length + (a i).length)) =
        prepend (a i) (fun _ ↦ true) ((p i).length + (a i).length) :=
    congrFun (congrFun (hf fun _ _ ↦ true) i) ((p i).length + (a i).length)
  rw [if_pos rfl, prepend_of_not_lt (p i) _ (by omega), prepend_of_not_lt (a i) _ (by omega)] at h1
  exact Bool.false_ne_true h1

/-- On one tape the group is Thompson's group `V`. -/
theorem mem_brinV_one_iff (f : Equiv.Perm (Cube 1)) : f ∈ brinV 1 ↔
    (Equiv.funUnique (Fin 1) Tape).permCongr f ∈ BooneHigman.higmanThompsonV Bool := by
  rw [mem_brinV_iff_grid, BooneHigman.mem_higmanThompsonV]
  refine exists_congr fun N ↦ ⟨fun h w hw ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (fun _ ↦ w) fun _ ↦ hw
    refine ⟨a 0, fun x ↦ ?_⟩
    have h1 : (Equiv.funUnique (Fin 1) Tape).symm (BooneHigman.prepend w x) =
        fill (fun _ ↦ w) fun _ ↦ x := funext fun i ↦ by
      rw [Subsingleton.elim i 0]
      rfl
    show (Equiv.funUnique (Fin 1) Tape)
      (f ((Equiv.funUnique (Fin 1) Tape).symm (BooneHigman.prepend w x))) = _
    rw [h1, ha fun _ ↦ x]
    rfl
  · obtain ⟨v, hv⟩ := h (p 0) (hp 0)
    refine ⟨fun _ ↦ v, fun u ↦ ?_⟩
    have h1 : (Equiv.funUnique (Fin 1) Tape).symm (BooneHigman.prepend (p 0) (u 0)) = fill p u :=
      funext fun i ↦ by
        rw [Subsingleton.elim i 0]
        rfl
    have h2 : (Equiv.funUnique (Fin 1) Tape)
        (f ((Equiv.funUnique (Fin 1) Tape).symm (BooneHigman.prepend (p 0) (u 0)))) =
          BooneHigman.prepend v (u 0) := hv (u 0)
    rw [h1] at h2
    exact (Equiv.funUnique (Fin 1) Tape).injective h2

/-- On two tapes the group is Brin's group `2V`, for which points of the square are pairs of tapes. -/
theorem mem_brinV_two_iff (f : Equiv.Perm (Cube 2)) : f ∈ brinV 2 ↔
    (finTwoArrowEquiv Tape).permCongr f ∈ TwoTapes.brinTwoV := by
  rw [mem_brinV_iff_grid, TwoTapes.mem_brinTwoV]
  refine exists_congr fun N ↦ ⟨fun h p q hp hq ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h ![p, q] (Fin.forall_fin_two.2 ⟨hp, hq⟩)
    refine ⟨a 0, a 1, fun u v ↦ ?_⟩
    have h1 : (finTwoArrowEquiv Tape).symm (BooneHigman.prepend p u, BooneHigman.prepend q v) =
        fill ![p, q] ![u, v] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    show (finTwoArrowEquiv Tape)
      (f ((finTwoArrowEquiv Tape).symm (BooneHigman.prepend p u, BooneHigman.prepend q v))) = _
    rw [h1, ha ![u, v]]
    rfl
  · obtain ⟨a, b, hab⟩ := h (p 0) (p 1) (hp 0) (hp 1)
    refine ⟨![a, b], fun u ↦ ?_⟩
    have h1 : (finTwoArrowEquiv Tape).symm
        (BooneHigman.prepend (p 0) (u 0), BooneHigman.prepend (p 1) (u 1)) = fill p u :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have h2 : (finTwoArrowEquiv Tape) (f ((finTwoArrowEquiv Tape).symm
        (BooneHigman.prepend (p 0) (u 0), BooneHigman.prepend (p 1) (u 1)))) =
          (BooneHigman.prepend a (u 0), BooneHigman.prepend b (u 1)) := hab (u 0) (u 1)
    rw [h1] at h2
    exact (finTwoArrowEquiv Tape).injective h2

/-! ### Property (T) -/

/-- Finite groups have property (T). -/
theorem hasPropertyT_of_fintype (G : Type) [Group G] [Fintype G] : HasPropertyT G := by
  refine ⟨Finset.univ, 1, one_pos, fun E _ _ _ ρ x hx hQ ↦ ⟨∑ g, ρ g x, fun h0 ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 : ‖∑ g, (ρ g x - x)‖ < Fintype.card G := by
      refine lt_of_le_of_lt (norm_sum_le _ _) ?_
      refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun g hg ↦ hQ g hg) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, hx, mul_one, Complex.norm_natCast] at h1
    exact lt_irrefl _ h1
  · have h1 : ∀ g, ρ h (ρ g x) = ρ (h * g) x := by
      intro g
      rw [map_mul]
      rfl
    rw [map_sum, Finset.sum_congr rfl fun g _ ↦ h1 g]
    exact Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ ρ g x

/-- The number `exp (i θ n)`. -/
noncomputable def phase (θ : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((θ * n : ℝ) : ℂ))

theorem phase_zero (θ : ℝ) : phase θ 0 = 1 := by
  rw [phase, Int.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem phase_add (θ : ℝ) (m n : ℤ) : phase θ (m + n) = phase θ m * phase θ n := by
  rw [phase, phase, phase, ← Complex.exp_add, Int.cast_add, mul_add, Complex.ofReal_add, mul_add]

theorem norm_phase (θ : ℝ) (n : ℤ) : ‖phase θ n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_neg_mul (θ : ℝ) (n : ℤ) : phase θ (-n) * phase θ n = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

/-- The representation of the infinite cyclic group on `ℂ` in which the generator turns by the angle `θ`. -/
noncomputable def turn (θ : ℝ) : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun n :=
    { toFun := fun y ↦ phase θ n.toAdd * y
      map_add' := fun y z ↦ mul_add _ y z
      map_smul' := fun r y ↦ mul_left_comm _ r y
      invFun := fun y ↦ phase θ (-n.toAdd) * y
      left_inv := fun y ↦ by
        show phase θ (-n.toAdd) * (phase θ n.toAdd * y) = y
        rw [← mul_assoc, phase_neg_mul, one_mul]
      right_inv := fun y ↦ by
        show phase θ n.toAdd * (phase θ (-n.toAdd) * y) = y
        rw [← mul_assoc, mul_comm (phase θ n.toAdd), phase_neg_mul, one_mul]
      norm_map' := fun y ↦ by
        show ‖phase θ n.toAdd * y‖ = ‖y‖
        rw [norm_mul, norm_phase, one_mul] }
  map_one' := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ 0 * y = y
    rw [phase_zero, one_mul]
  map_mul' m n := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ (m.toAdd + n.toAdd) * y = phase θ m.toAdd * (phase θ n.toAdd * y)
    rw [phase_add, mul_assoc]

/-- The infinite cyclic group does not have property (T): turning by a small angle moves a unit vector a little, and
fixes no nonzero vector. -/
theorem not_hasPropertyT_int : ¬ HasPropertyT (Multiplicative ℤ) := by
  rintro ⟨Q, ε, hε, h⟩
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ q ∈ Q, |((q.toAdd : ℤ) : ℝ)| ≤ N :=
    ⟨∑ q ∈ Q, |((q.toAdd : ℤ) : ℝ)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun q hq ↦
      Finset.single_le_sum (f := fun q : Multiplicative ℤ ↦ |((q.toAdd : ℤ) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hq⟩
  have hN1 : 0 < N + 1 := by linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * N < ε := by
    refine ⟨min 1 (ε / (N + 1)), lt_min one_pos (div_pos hε hN1), min_le_left _ _, ?_⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1]
    nlinarith
  obtain ⟨y, hy, hfix⟩ := h ℂ (turn θ) 1 norm_one fun q hq ↦ by
    show ‖phase θ q.toAdd * 1 - 1‖ < ε
    rw [mul_one]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hN q hq) hθ0.le) hθ
  have h1 : phase θ 1 * y = y := hfix (Multiplicative.ofAdd 1)
  have h2 : phase θ 1 = 1 := mul_right_cancel₀ hy (by rw [h1, one_mul])
  have h3 : Real.sin θ = 0 := by
    rw [phase, Int.cast_one, mul_one, mul_comm] at h2
    rw [← Complex.exp_ofReal_mul_I_im, h2, Complex.one_im]
  have h4 := Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθ1 (by linarith [Real.two_le_pi]))
  exact h4.ne' h3

end BrinKazhdan
end GroupApproximation

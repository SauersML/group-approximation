import GroupApproximation.TwoTapes.Lamps.Usual
import GroupApproximation.TwoTapes.Silent.ChildFamily
import GroupApproximation.TwoTapes.Silent.ChildWins
import GroupApproximation.TwoTapes.Silent.Lot
import GroupApproximation.TwoTapes.Silent.Rooms
import GroupApproximation.TwoTapes.Silent.TenLetters
import GroupApproximation.TwoTapes.Silent.Unbeaten

/-!
# A finitely presented group that is not sofic, not hyperlinear and not MF

In a hotel in which every room looks like the whole hotel, two parents fit where one fits, and two are better than one.  So
every quiet family is beaten by its child.  But matrices of a finite size have a quiet family that nobody beats.

* `no_silentRooms`: no matrices of a size `d > 0` deliver what a good model of the group would deliver, with 64 rooms and small
  errors.  The bound for the errors does not depend on `d`;
* `ManyRooms.away`: so in every good model of a group with 64 rooms, `c` keeps a fixed distance from `-1`;
* `tenGroup_theorem`: the group `Ten.TenGroup 64`, given by ten letters and finitely many relations, is not sofic, not hyperlinear
  and not MF, for the definitions in `Lamps/Text.lean`, by sequences of matrices;
* `tenGroup_usual`: the same for the usual definitions.

The numbers are chosen in this order: first the number `C` of the averages, then the bound `α` for quiet families, then the error
`ε` of the model, and for each size `d` the highest generation.  The number `1 / 40` for the noise of one room is small enough; the
text of the proof has `1 / 30` in its place.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix

namespace GroupApproximation.TwoTapes.Silent

open Labels

noncomputable section

/-! ### The last generation -/

section Late

variable {d M : ℕ} {ι : Type*} [Fintype ι]

theorem thinWeight_nonneg {h : ℝ} (h1 : h < 1) (m : ℕ) (a : Fin (M + 1)) : 0 ≤ thinWeight h m a := by
  have h2 : 0 < 1 - h := sub_pos.2 h1
  unfold thinWeight
  split_ifs
  · exact inv_nonneg.2 (pow_nonneg h2.le m)
  · exact le_rfl

/-- The last generation `M` has at most the weight `(1 - h) ^ M d ^ 2`.  Here we use that the size `d` is finite. -/
theorem late_share_le (hd : 0 < d) (hM : 1 ≤ M) {h : ℝ} (h1 : h < 1) {l : ι → Fin (M + 1)} {X : ι → Mat d}
    (hX : Thin h l X) : ∑ j, (if l j = Fin.last M then msq (X j) else 0) ≤ (1 - h) ^ M * (d : ℝ) ^ 2 := by
  have h2 : 0 < (1 - h) ^ M := pow_pos (sub_pos.2 h1) M
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_weight_le hd (hX M hM)) h2.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h3 : l j = Fin.last M
  · have h4 : thinWeight h M (l j) = ((1 - h) ^ M)⁻¹ := by
      rw [h3]
      exact if_pos le_rfl
    rw [if_pos h3, h4, mul_inv_cancel_left₀ h2.ne']
  · rw [if_neg h3]
    exact mul_nonneg h2.le (mul_nonneg (thinWeight_nonneg h1 M _) (msq_nonneg _))

end Late

/-! ### The parents -/

section Parents

variable {S : Type} [Fintype S] {d n M : ℕ} {η C ε : ℝ} (R : SilentRooms S d n η C ε) {ι : Type} [Fintype ι]
  {X : ι → Mat d}

theorem bdd_parent (hX : Bdd X) (i k : Fin n) : Bdd (R.parent i k X) := (R.L_bdd i ι X hX).lconj _

omit [Fintype ι] in
theorem parent_pairs {e : ι ≃ ι} (he : ∀ j, X (e j) = (X j)ᴴ) (i k : Fin n) (j : ι) :
    R.parent i k X (e j) = (R.parent i k X j)ᴴ := by
  show (R.r k : Mat d) * R.L i (X (e j)) * (R.r k : Mat d)ᴴ = ((R.r k : Mat d) * R.L i (X j) * (R.r k : Mat d)ᴴ)ᴴ
  rw [he, ← R.L_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem thin_parent {h : ℝ} (h1 : h < 1) {l : ι → Fin (M + 1)} (hX : Thin h l X) (i k : Fin n) :
    Thin h l (R.parent i k X) := fun m hm =>
  honest_lconj (R.L_honest i ι X _ (fun j => thinWeight_nonneg h1 m (l j)) (hX m hm)) _

end Parents

/-! ### The contradiction -/

/-- **Nobody is the best, but somebody is.**  With 64 rooms and small errors there are no such matrices, whatever their size. -/
theorem no_silentRooms (S : Type) [Fintype S] {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → IsEmpty (SilentRooms S d 64 (1 / 40) C ε) := by
  -- the bound for quiet families
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / 10000 * (C + 1)⁻¹ := ⟨_, rfl⟩
  have hC1 : 0 < C + 1 := by linarith
  have hα0 : 0 < α := by
    rw [hα]
    positivity
  have hα1 : (C + 1) * α = 1 / 10000 := by
    rw [hα, mul_left_comm, mul_inv_cancel₀ hC1.ne', mul_one]
  have hα2 : α ≤ 1 / 10000 := by
    have h := mul_nonneg hC hα0.le
    linarith
  -- the error of the model
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 * (Fintype.card S + 1) := ⟨_, rfl⟩
  have hK10 : 10 ≤ K := by
    have h : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
    rw [hK]
    linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = α / (20 * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hKε : K * ε = α / 20 := by
    calc K * ε = K / K * (α / 20) := by
          rw [hε]
          ring
      _ = α / 20 := by rw [div_self hK0.ne', one_mul]
  have hε1 : 10 * ε ≤ α / 20 := (mul_le_mul_of_nonneg_right hK10 hε0.le).trans_eq hKε
  refine ⟨ε, hε0, fun d hd => ⟨fun R => ?_⟩⟩
  -- the highest generation
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hd) 2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 1000 / (d : ℝ) ^ 2 from div_pos (by norm_num) hd0)
    (show (1 - 1 / 100 : ℝ) < 1 by norm_num)
  have hN1 : (1 - 1 / 100 : ℝ) ^ (N + 1) * (d : ℝ) ^ 2 ≤ 1 / 1000 := by
    have h2 : (0 : ℝ) < (1 - 1 / 100 : ℝ) ^ N := pow_pos (by norm_num) N
    have h3 : (1 - 1 / 100 : ℝ) ^ (N + 1) ≤ (1 - 1 / 100 : ℝ) ^ N := by
      rw [pow_succ]
      linarith
    exact (mul_le_mul_of_nonneg_right (h3.trans hN.le) hd0.le).trans_eq (div_mul_cancel₀ _ hd0.ne')
  -- a quiet family that nobody beats
  obtain ⟨J, _, l, X, hX, hbest⟩ := exists_unbeaten_family (M := N + 1) R.g hα0.le (1 / 100) R.u_sq
  obtain ⟨e, he⟩ := hX.pairs
  have h0 : (0 : ℝ) < 1 / 100 := by norm_num
  have h1 : (1 / 100 : ℝ) < 1 := by norm_num
  have hlate := (late_share_le hd (Nat.le_add_left 1 N) h1 hX.thin).trans hN1
  -- the rooms
  have hcast : ((64 : ℕ) : ℝ) = 64 := by norm_num
  obtain ⟨i, k, k', hk, hk', hW⟩ := exists_good_rooms (n := 64) hd (by norm_num) hX.full (fun j => (he j).1)
    (fun j => (he j).2) R.r R.x (by
      rw [hcast]
      linarith)
  rw [hcast] at hW
  -- the child is a quiet family
  have hA := bdd_parent R hX.full.bdd i k
  have hB := bdd_parent R hX.full.bdd i k'
  have hAe := parent_pairs R (fun j => (he j).1) i k
  have hBe := parent_pairs R (fun j => (he j).1) i k'
  have hbrood := bdd_brood hA hB R.w R.x
  have hstill := energy_child_le R hε0.le hk hk' hX.full.bdd h0 h1.le hbrood (lsym_brood R.x_sq hAe hBe R.w)
  have hsqrt : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsqrt, ← hK, hKε] at hstill
  have hchild : Family R.g α (1 / 100) (fillLab (litterGen l))
      (child (1 / 100) (R.u * R.r i) R.w R.x (R.parent i k X) (R.parent i k' X)) :=
    { full := full_child h0 h1 R.x_sq hA hB hAe hBe _ _
      pairs := child_pairs h0 h1 R.x_sq hA hB hAe hBe (fun j => (he j).2) _ _
      thin := thin_child h0 h1 R.w_sq hA hB (thin_parent R h1 hX.thin i k) (thin_parent R h1 hX.thin i k') _
      still := hstill.trans (by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 10)]
        linarith [hX.still]) }
  -- the child beats the family that nobody beats
  have h2 := hbest _ _ hchild
  have h3 := le_duel_child R (k := k) (k' := k') (i := i) hd hC hε0.le (l := l) hX.full h0 h1.le hbrood
  have h4 : C * energy R.g X ≤ C * α := mul_le_mul_of_nonneg_left hX.still hC
  linarith

/-! ### The theorem -/

/-- **In every good model of a group with 64 rooms, `c` keeps a fixed distance from `-1`.** -/
theorem ManyRooms.away {S G : Type} [Fintype S] [Nonempty S] [Group G] (D : ManyRooms S G 64) :
    Lamps.AwayFromMinusOne D.c where
  sq := D.c_sq
  comm g := (D.c_comm g).eq
  away := by
    obtain ⟨C, hC, h⟩ := D.exists_silentRooms inferInstance (η := 1 / 40) (by norm_num)
    obtain ⟨ε, hε, hno⟩ := no_silentRooms S hC
    refine ⟨ε / 2, half_pos hε, ?_⟩
    filter_upwards [h ε hε] with M hM hd
    by_contra hcon
    exact (hno M.1 (Nat.pos_of_ne_zero hd)).false (hM (not_lt.1 hcon)).some

instance : Nonempty Unseen.Seven := ⟨.f⟩

/-- **The theorem.**  The group with ten letters and finitely many relations is not sofic, not hyperlinear and not MF. -/
theorem tenGroup_theorem : Group.IsFinitelyPresented (Ten.TenGroup 64) ∧ ¬ Text.Sofic (Ten.TenGroup 64) ∧
    ¬ Text.Hyperlinear (Ten.TenGroup 64) ∧ ¬ Text.MF (Ten.TenGroup 64) :=
  ⟨Ten.tenGroup_finitely_presented 64, Text.not_sofic (Ten.tenRooms 64).away (Ten.tenRooms_c_ne_one 64),
    Text.not_hyperlinear (Ten.tenRooms 64).away (Ten.tenRooms_c_ne_one 64),
    Text.not_mf (Ten.tenRooms 64).away.awayOp (Ten.tenRooms_c_ne_one 64)⟩

/-- **The theorem, for the usual definitions.** -/
theorem tenGroup_usual : (∀ δ : ℝ, 0 < δ → ¬ IsSoficWeak (Ten.TenGroup 64) δ) ∧
    (∀ δ : ℝ, 0 < δ → ¬ IsHyperlinearWeak (Ten.TenGroup 64) δ) ∧ ¬ IsCDEOperatorMF (Ten.TenGroup 64) :=
  ⟨fun _ hδ h => tenGroup_theorem.2.1 (Text.Sofic.of_isSoficWeak hδ h),
    fun _ hδ h => tenGroup_theorem.2.2.1 (Text.Hyperlinear.of_isHyperlinearWeak hδ h),
    fun h => tenGroup_theorem.2.2.2 (Text.MF.of_isCDEOperatorMF h)⟩

end

end GroupApproximation.TwoTapes.Silent

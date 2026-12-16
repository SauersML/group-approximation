import GroupApproximation.LochNess.FreeAction
import GroupApproximation.LochNess.EvenHom

/-!
# Temporary copy

Parts of `InnerGroup.lean` and `Cocompact.lean`, copied so that the files in `HalfPlane/` can be checked before the
originals are ready. This copy goes away when they land.
-/

noncomputable section

namespace GroupApproximation.LochNess.PingPong

open Set

/-- The class of a list of even length. -/
noncomputable def evenElt (l : List Letter) (h : Even l.length) : surfaceGroup :=
  ⟨wordProd letters l, wordProd_mem h⟩

/-- Homomorphisms on the surface group. -/
theorem exists_surfaceHom {K : Type*} [Group K] (R : Letter → K) (hR : ∀ i, R i.inv = (R i)⁻¹) :
    ∃ η : surfaceGroup →* K, ∀ l h, η (evenElt l h) = (l.map R).prod := by
  have h1 : (1 : ℤ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℤ) ≠ 0 := two_ne_zero
  have : Nontrivial {i : Letter // i ≠ Letter.turn 1 h1} :=
    ⟨⟨⟨.par, par_ne_turn 1 h1⟩, ⟨.turn 2 h2, fun e => by
      have e' := Letter.turn.inj e
      omega⟩, fun e => par_ne_turn 2 h2 (congrArg Subtype.val e)⟩⟩
  exact exists_evenHom (L := letters) (o := .turn 1 h1) rfl outerPoint_not_mem R hR

/-- The loop around the point `p`: the square of the parabolic letter. -/
noncomputable def loop : surfaceGroup := evenElt [.par, .par] ⟨1, rfl⟩

theorem isMob_loop : IsMob loop.1 1 0 (-8) 1 := by
  have h := isMob_mob (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num)
  have h1 : IsMob (parabolic * parabolic) 1 0 (-8) 1 :=
    (h.comp h).congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : loop.1 = parabolic * parabolic := by
    change letterMap .par * (letterMap .par * 1) = parabolic * parabolic
    rw [mul_one]
    rfl
  rw [e]
  exact h1

theorem isMob_loop_inv : IsMob loop.1⁻¹ 1 0 8 1 := by
  have h := isMob_inv (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num)
  have h1 : IsMob (parabolic⁻¹ * parabolic⁻¹) 1 0 8 1 :=
    (h.comp h).congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : loop.1⁻¹ = parabolic⁻¹ * parabolic⁻¹ := by
    change (letterMap .par * (letterMap .par * 1))⁻¹ = parabolic⁻¹ * parabolic⁻¹
    rw [mul_one, mul_inv_rev]
    rfl
  rw [e]
  exact h1

theorem isMob_loop_zpow (i : ℤ) : IsMob (loop.1 ^ i) 1 0 (-8 * i) 1 := by
  induction i using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact isMob_one.congr rfl rfl (by norm_num) rfl
  | succ i ih =>
    rw [zpow_add_one]
    exact (ih.comp isMob_loop).congr (by ring) (by ring) (by push_cast; ring) (by ring)
  | pred i ih =>
    rw [zpow_sub_one]
    exact (ih.comp isMob_loop_inv).congr (by ring) (by ring) (by push_cast; ring) (by ring)

/-- The horoball at `0`. -/
def horoball : Set Plane := {z | 2 * (z.1.1 ^ 2 + z.1.2 ^ 2) < z.1.2}

/-- The size of the image point under the parabolic letter. -/
theorem parabolic_mem_horoball {z : Plane} (hz : z ∈ horoball) : parabolic z ∈ horoball := by
  have hd : (1 : ℝ) * 1 - 0 * -4 = 1 := by norm_num
  have h := isMob_mob hd
  have hM := den_pos hd z.1.1 z.2
  have h1 := norm_aux hd rfl hM.ne' (h.re z) (h.im z)
  have h2 := h.im z
  have hz' : 2 * (z.1.1 ^ 2 + z.1.2 ^ 2) < z.1.2 := hz
  change 2 * ((parabolic z).1.1 ^ 2 + (parabolic z).1.2 ^ 2) < (parabolic z).1.2
  have e : parabolic z = mob 1 0 (-4) 1 hd z := rfl
  rw [e]
  by_contra h3
  have h4 := mul_le_mul_of_nonneg_right (not_lt.1 h3) hM.le
  rw [h2, mul_assoc, h1] at h4
  linarith

theorem isOpen_horoball : IsOpen horoball := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtype_val
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtype_val
  exact isOpen_lt (continuous_const.mul ((hu.pow 2).add (hv.pow 2))) hv

theorem IsMob.neg {γ : Plane ≃ₜ Plane} {a b c d : ℝ} (h : IsMob γ a b c d) :
    IsMob γ (-a) (-b) (-c) (-d) := by
  refine ⟨by linear_combination h.det, fun z => ?_, fun z => ?_⟩
  · linear_combination h.im z
  · linear_combination h.re z

/-- The upper right entry is small if two points of the horoball correspond. -/
theorem entry_small {a b c d u v U V M : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : 0 < M)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v) (hv : 0 < v)
    (h1 : 2 * (u ^ 2 + v ^ 2) < v) (h2 : 2 * (U ^ 2 + V ^ 2) < V) : 4 * b ^ 2 < 1 := by
  have h3 := norm_aux h hM hM0.ne' hU hV
  have h4 : 2 * ((a * u + b) ^ 2 + (a * v) ^ 2) < v := by
    have h5 := mul_lt_mul_of_pos_right h2 hM0
    rw [hV, mul_assoc, h3] at h5
    exact h5
  have p1 : 0 ≤ (a * u + b) ^ 2 + (a * v) ^ 2 := by positivity
  have p2 : 0 < u ^ 2 + v ^ 2 := by positivity
  have h6 : (u ^ 2 + v ^ 2) * ((a * u + b) ^ 2 + (a * v) ^ 2) =
      (a * (u ^ 2 + v ^ 2) + b * u) ^ 2 + (b * v) ^ 2 := by ring
  have h7 : 2 * (u ^ 2 + v ^ 2) * (2 * ((a * u + b) ^ 2 + (a * v) ^ 2)) < v * v :=
    mul_lt_mul'' h1 h4 (by positivity) (by positivity)
  have h8 : 4 * b ^ 2 * (v * v) < 1 * (v * v) := by
    nlinarith [sq_nonneg (a * (u ^ 2 + v ^ 2) + b * u)]
  exact lt_of_mul_lt_mul_right h8 (mul_pos hv hv).le

/-- **The horoball is embedded.** -/
theorem mem_zpowers_loop {γ : surfaceGroup} {z : Plane} (hz : z ∈ horoball)
    (hz' : γ • z ∈ horoball) : γ ∈ Subgroup.zpowers loop := by
  obtain ⟨k, hk⟩ := γ.2
  obtain ⟨r, t, s, q, h⟩ := entries_of_word hk
  have hb := entry_small h.det rfl (den_pos h.det z.1.1 z.2) (h.re z) (h.im z) z.2 hz hz'
  have hdet := h.det
  push_cast at hb hdet
  -- the upper right entry is zero
  have e1 : 4 * t + 4 * k + 2 * (r - q) - s = 0 := by
    have h1 : ((4 * t + 4 * k + 2 * (r - q) - s : ℤ) : ℝ) ^ 2 < 1 := by
      push_cast
      nlinarith
    have h2 : (4 * t + 4 * k + 2 * (r - q) - s) ^ 2 < 1 := by exact_mod_cast h1
    have h3 := sq_nonneg (4 * t + 4 * k + 2 * (r - q) - s)
    have h4 : (4 * t + 4 * k + 2 * (r - q) - s) ^ 2 = 0 :=
      le_antisymm (by linarith) h3
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  have e1' : 4 * (t : ℝ) + 4 * k + 2 * (r - q) - s = 0 := by exact_mod_cast e1
  -- the diagonal entries are both `1` or both `-1`
  have e2 : (2 * r + 1 - s) * (2 * q + 1 + s) = 1 := by
    have h1 : (2 * (r : ℝ) + 1 - s) * (2 * q + 1 + s) = 1 := by
      linear_combination hdet + (s : ℝ) * e1'
    exact_mod_cast h1
  have h' := h
  push_cast at h'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' e2 with ⟨a1, d1⟩ | ⟨a1, d1⟩
  · have a1' : 2 * (r : ℝ) + 1 - s = 1 := by exact_mod_cast a1
    have d1' : 2 * (q : ℝ) + 1 + s = 1 := by exact_mod_cast d1
    refine Subgroup.mem_zpowers_iff.2 ⟨t + k, Subtype.ext ?_⟩
    refine (isMob_loop_zpow (t + k)).unique (h'.congr a1' ?_ ?_ d1')
    · linear_combination (1 / 2 : ℝ) * e1'
    · push_cast
      linear_combination (2 : ℝ) * e1' - 2 * a1' + 2 * d1'
  · have a1' : 2 * (r : ℝ) + 1 - s = -1 := by exact_mod_cast a1
    have d1' : 2 * (q : ℝ) + 1 + s = -1 := by exact_mod_cast d1
    refine Subgroup.mem_zpowers_iff.2 ⟨-(t + k), Subtype.ext ?_⟩
    refine (isMob_loop_zpow (-(t + k))).unique (h'.neg.congr ?_ ?_ ?_ ?_)
    · linear_combination -a1'
    · linear_combination (-1 / 2 : ℝ) * e1'
    · push_cast
      linear_combination (-2 : ℝ) * e1' + 2 * a1' - 2 * d1'
    · linear_combination -d1'

end GroupApproximation.LochNess.PingPong

end

import GroupApproximation.Kazhdan.DelormeFixedPoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# One of many copies is calmer

Let a group `G` act on a real Hilbert space by affine isometries `x ↦ π g x + b g`.  Let `s i`, `i ∈ I`, be
finitely many elements of `G` of finite order, and let `G` contain commuting copies of these elements, one
for every place `u` of a finite set `U`.  The element `D i` that runs the copies of `s i` at all places
at once is supposed to be short: it moves the point `0` by at most `R E`, if every `s i` moves it by at
most `E`.  Suppose also that every product of these copies, for one `i`, moves `0` by at most `L E`.

**`calm_copy`.**  If there are at least `16 |I| R ^ 2` places, then there are a place `u` and a point `y` such
that the copies of all `s i` at the place `u` move `y` by at most `E / 2`.  The distance from `0` to `y` is
at most `m L E`, for any `m` with `16 |I| L ^ 2 ≤ 2 m + 1`.  In `SpectralGap.lean` the numbers `R` and `L` are
lengths of words, so `m L` does not depend on the action.

The proof.  Let `proj u` be the average, over everything that the copies of one `s i` can do at the places other
than `u`, of the linear parts `π g`.  It is a projection.  Let `T` be the average of these projections over all
`i`.  Take the same average of the affine isometries themselves, and apply it `m` times to the point `0`.  This
gives the point `y` (`walk`).  Let `σ` be the copy of `s i` at the place `u`.  It commutes with everything that
happens at the other places.  So it moves `y` by `T ^ m (b σ)`, where `b σ` is what it did to `0` (`move_walk`).

* `family_gap'`: `T ^ m` nearly kills everything that one of the projections kills, since the numbers
  `⟨T ^ j x, x⟩` decrease and are convex in `j`.  So only `proj u (b σ)` counts.
* `proj_const`: `proj u (b σ) = proj u (b (D i))`.  The vectors on the right are orthogonal for different
  places (`proj_orth`), so their squares add up to at most `R ^ 2 E ^ 2` (`bessel`).  One of many is small.

The files `Average.lean`, `Places.lean` and `Calm.lean` in this folder carry out the same idea by themselves for the
groups in `Tree.lean`.  There two finite groups take the place of the elements `s i`, the action is linear,
and the constants are different.  So `Answer.lean` is a second proof that such a group need not be amenable.  It
needs 18432 places, and `not_isAmenable_grp_of_le` in `Gap.lean` needs 82.  The page
`notes/one-of-many-places-is-calm.md` tells the proof on paper.
-/

open scoped InnerProductSpace
open GroupApproximation.Delorme (IsCocycle)

namespace GroupApproximation.Contracting

noncomputable section

/-! ### Powers of an average of projections -/

section Powers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  not_lt.mp fun hlt => by nlinarith

theorem iter_symm {T : H →ₗ[ℝ] H} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (m : ℕ) (x y : H) :
    ⟪T^[m] x, y⟫_ℝ = ⟪x, T^[m] y⟫_ℝ := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hT, ih, Function.iterate_succ_apply]

theorem iter_sub (T : H →ₗ[ℝ] H) (m : ℕ) (x y : H) : T^[m] (x - y) = T^[m] x - T^[m] y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, map_sub, ih, Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem norm_iter_le {T : H →ₗ[ℝ] H} (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (m : ℕ) (x : H) : ‖T^[m] x‖ ≤ ‖x‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (hT _).trans ih

/-- In the sequence of the numbers `⟨T ^ j x, x⟩` every step down is at most as large as the step before it, and
the numbers with odd `j` are not negative.  So the step from `2 m` to `2 m + 1` is at most `|x| ^ 2 / (2 m + 1)`. -/
theorem pow_gap {T : H →ₗ[ℝ] H} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (m : ℕ) (x : H) :
    (2 * (m : ℝ) + 1) * (⟪T^[m] x, T^[m] x⟫_ℝ - ⟪T (T^[m] x), T^[m] x⟫_ℝ) + ⟪T (T^[m] x), T^[m] x⟫_ℝ
      ≤ ⟪x, x⟫_ℝ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[m] x = z at ih ⊢
    have h1 : 0 ≤ ⟪z - T z, z - T z⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪T (z - T z), z - T z⟫_ℝ := hpos _
    have e1 : ⟪z, T z⟫_ℝ = ⟪T z, z⟫_ℝ := (hT z z).symm
    have e2 : ⟪T (T z), z⟫_ℝ = ⟪T z, T z⟫_ℝ := hT (T z) z
    rw [inner_sub_sub_self, e1] at h1
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, e2] at h2
    have h3 : ⟪T z, T z⟫_ℝ - ⟪T (T z), T z⟫_ℝ ≤ ⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
    push_cast
    nlinarith [h4, ih, h2, h1]

variable {I : Type*} [Fintype I]

/-- `T` is the average of the projections `p i`.  Then `T ^ m x` is nearly in the image of every `p i`. -/
theorem family_gap {p : I → H →ₗ[ℝ] H} (hs : ∀ i x y, ⟪p i x, y⟫_ℝ = ⟪x, p i y⟫_ℝ)
    (hp : ∀ i x, p i (p i x) = p i x) {T : H →ₗ[ℝ] H} (hT : ∀ x, (Fintype.card I : ℝ) • T x = ∑ i, p i x)
    (m : ℕ) (i : I) (x : H) :
    (2 * (m : ℝ) + 1) * ‖T^[m] x - p i (T^[m] x)‖ ^ 2 ≤ Fintype.card I * ‖x‖ ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hin : ∀ x y, (Fintype.card I : ℝ) * ⟪T x, y⟫_ℝ = ∑ j, ⟪p j x, y⟫_ℝ := by
    intro x y
    rw [← real_inner_smul_left, hT, sum_inner]
  have hq : ∀ j z, ⟪p j z, p j z⟫_ℝ = ⟪p j z, z⟫_ℝ := by
    intro j z
    rw [hs j z (p j z), hp, ← hs j z z]
  have hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    intro x y
    apply mul_left_cancel₀ hpos.ne'
    rw [hin, real_inner_comm (T y) x, hin]
    exact Finset.sum_congr rfl fun j _ => by rw [hs j x y]; exact real_inner_comm _ _
  have hnn : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ := by
    intro z
    refine (mul_nonneg_iff_of_pos_left hpos).mp ?_
    rw [hin]
    exact Finset.sum_nonneg fun j _ => by rw [← hq]; exact real_inner_self_nonneg
  have hd : ∀ j z, ‖z - p j z‖ ^ 2 = ⟪z, z⟫_ℝ - ⟪p j z, z⟫_ℝ := by
    intro j z
    rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self]
    linarith [hq j z, hs j z z]
  have hgap := pow_gap hsym hnn m x
  have hz := hnn (T^[m] x)
  generalize T^[m] x = z at hgap hz ⊢
  have h1 : ‖z - p i z‖ ^ 2 ≤ Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) := by
    calc ‖z - p i z‖ ^ 2 ≤ ∑ j, ‖z - p j z‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖z - p j z‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) := by
          rw [mul_sub, hin]
          simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (2 * (m : ℝ) + 1) * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x]
    linarith
  calc (2 * (m : ℝ) + 1) * ‖z - p i z‖ ^ 2
      ≤ (2 * (m : ℝ) + 1) * (Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Fintype.card I * ((2 * (m : ℝ) + 1) * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ)) := by ring
    _ ≤ Fintype.card I * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos.le

/-- The adjoint form: `T ^ m` nearly kills what a single `p i` kills. -/
theorem family_gap' {p : I → H →ₗ[ℝ] H} (hs : ∀ i x y, ⟪p i x, y⟫_ℝ = ⟪x, p i y⟫_ℝ)
    (hp : ∀ i x, p i (p i x) = p i x) {T : H →ₗ[ℝ] H} (hT : ∀ x, (Fintype.card I : ℝ) • T x = ∑ i, p i x)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (m : ℕ) (i : I) (x : H) :
    (2 * (m : ℝ) + 1) * ‖T^[m] (x - p i x)‖ ^ 2 ≤ Fintype.card I * ‖x‖ ^ 2 := by
  have hr : (0 : ℝ) ≤ Fintype.card I * ‖x‖ ^ 2 := by positivity
  have hw : ‖T^[m] (x - p i x)‖ ^ 2 ≤ ‖x‖ * ‖T^[m] (T^[m] (x - p i x)) - p i (T^[m] (T^[m] (x - p i x)))‖ := by
    rw [← real_inner_self_eq_norm_sq, iter_symm hsym]
    refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
    rw [inner_sub_left, inner_sub_right, hs]
  have hg := family_gap hs hp hT m i (T^[m] (x - p i x))
  generalize T^[m] (T^[m] (x - p i x)) - p i (T^[m] (T^[m] (x - p i x))) = y at hw hg
  generalize T^[m] (x - p i x) = w at hw hg ⊢
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hr
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖w‖ ^ 2 * ((2 * (m : ℝ) + 1) * ‖w‖ ^ 2) = (2 * (m : ℝ) + 1) * (‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * (m : ℝ) + 1) * (‖x‖ * ‖y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hw 2) (by positivity)
      _ = ‖x‖ ^ 2 * ((2 * (m : ℝ) + 1) * ‖y‖ ^ 2) := by ring
      _ ≤ ‖x‖ ^ 2 * (Fintype.card I * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = ‖w‖ ^ 2 * (Fintype.card I * ‖x‖ ^ 2) := by ring

/-- Bessel's inequality for the orthogonal parts `f u` of a vector `x`. -/
theorem bessel {U : Type*} [Fintype U] (f : U → H) (x : H) (h1 : ∀ u, ⟪f u, x⟫_ℝ = ‖f u‖ ^ 2)
    (h2 : ∀ u u', u ≠ u' → ⟪f u, f u'⟫_ℝ = 0) : ∑ u, ‖f u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hy : ⟪∑ u, f u, x⟫_ℝ = ∑ u, ‖f u‖ ^ 2 := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun u _ => h1 u
  have hyy : ⟪∑ u, f u, ∑ u, f u⟫_ℝ = ∑ u, ‖f u‖ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_sum, Finset.sum_eq_single u (fun u' _ h => h2 u u' h.symm)
      (fun h => absurd (Finset.mem_univ u) h), real_inner_self_eq_norm_sq]
  have h := norm_sub_sq_real x (∑ u, f u)
  rw [real_inner_comm (∑ u, f u) x, hy, ← real_inner_self_eq_norm_sq (∑ u, f u), hyy] at h
  linarith [sq_nonneg ‖x - ∑ u, f u‖]

end Powers

/-! ### Averages over finite families of elements of the group -/

section Averages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  (π : G →* (H ≃ₗᵢ[ℝ] H)) {J : Type*} [Fintype J]

theorem act_mul (a b : G) (x : H) : π (a * b) x = π a (π b x) := by
  rw [map_mul]
  rfl

theorem act_one (x : H) : π 1 x = x := by
  rw [map_one]
  rfl

theorem norm_avg_le [Nonempty J] {f : J → H} {r : ℝ} (h : ∀ j, ‖f j‖ ≤ r) :
    ‖(Fintype.card J : ℝ)⁻¹ • ∑ j, f j‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc]
  calc ‖∑ j, f j‖ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, r := Finset.sum_le_sum fun j _ => h j
    _ = Fintype.card J * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem avg_const [Nonempty J] (y : H) : (Fintype.card J : ℝ)⁻¹ • ∑ _j : J, y = y := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The average of the maps `π (g j)`. -/
def av (g : J → G) : H →ₗ[ℝ] H where
  toFun x := (Fintype.card J : ℝ)⁻¹ • ∑ j, π (g j) x
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r x := by
    have h : ∀ j, π (g j) (r • x) = r • π (g j) x := fun j => (π (g j)).map_smul r x
    simp only [h, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem av_apply (g : J → G) (x : H) : av π g x = (Fintype.card J : ℝ)⁻¹ • ∑ j, π (g j) x := rfl

theorem norm_av_le [Nonempty J] (g : J → G) (x : H) : ‖av π g x‖ ≤ ‖x‖ := by
  rw [av_apply]
  exact norm_avg_le fun j => ((π (g j)).norm_map x).le

theorem av_fixed [Nonempty J] {g : J → G} {y : H} (h : ∀ j, π (g j) y = y) : av π g y = y := by
  rw [av_apply, Finset.sum_congr rfl fun j _ => h j, avg_const]

theorem av_absorb {g : J → G} (e : J ≃ J) {a : G} (h : ∀ j, a * g j = g (e j)) (x : H) :
    π a (av π g x) = av π g x := by
  have h1 : ∑ j, π a (π (g j) x) = ∑ j, π (g j) x := by
    rw [← Equiv.sum_comp e fun j => π (g j) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    show π a (π (g j) x) = π (g (e j)) x
    rw [← h j, act_mul]
  rw [av_apply, (π a).map_smul, map_sum, h1]

theorem av_comm {g : J → G} {a : G} (h : ∀ j, a * g j = g j * a) (x : H) :
    π a (av π g x) = av π g (π a x) := by
  have h1 : ∑ j, π a (π (g j) x) = ∑ j, π (g j) (π a x) :=
    Finset.sum_congr rfl fun j _ => by rw [← act_mul, ← act_mul, h j]
  rw [av_apply, av_apply, (π a).map_smul, map_sum, h1]

theorem av_symm {g : J → G} (e : J ≃ J) (h : ∀ j, (g j)⁻¹ = g (e j)) (x y : H) :
    ⟪av π g x, y⟫_ℝ = ⟪x, av π g y⟫_ℝ := by
  have h1 : ∑ j, ⟪π (g j) x, y⟫_ℝ = ∑ j, ⟪x, π (g j) y⟫_ℝ := by
    rw [← Equiv.sum_comp e fun j => ⟪x, π (g j) y⟫_ℝ]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ⟪π (g j) x, y⟫_ℝ = ⟪x, π (g (e j)) y⟫_ℝ
    have h2 : π (g j) (π (g j)⁻¹ y) = y := by rw [← act_mul, mul_inv_cancel, act_one]
    calc ⟪π (g j) x, y⟫_ℝ = ⟪π (g j) x, π (g j) (π (g j)⁻¹ y)⟫_ℝ := by rw [h2]
      _ = ⟪x, π (g j)⁻¹ y⟫_ℝ := (π (g j)).inner_map_map _ _
      _ = ⟪x, π (g (e j)) y⟫_ℝ := by rw [h j]
  rw [av_apply, av_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, h1]

end Averages

/-! ### Places -/

section Places

variable {U : Type*} [DecidableEq U]

/-- `a` at the place `u`, and `1` at all other places. -/
def spot {M : Type*} [One M] (u : U) (a : M) : U → M := fun w => if w = u then a else 1

/-- Forget what `k` does at the place `u`. -/
def cut {M : Type*} [One M] (u : U) (k : U → M) : U → M := fun w => if w = u then 1 else k w

variable {F : Type*} [Group F]

theorem spot_mul (u : U) (a b : F) : spot u (a * b) = spot u a * spot u b := by
  funext w
  by_cases h : w = u <;> simp [spot, h]

theorem cut_mul (u : U) (k k' : U → F) : cut u k * cut u k' = cut u (k * k') := by
  funext w
  by_cases h : w = u <;> simp [cut, h]

theorem cut_inv (u : U) (k : U → F) : (cut u k)⁻¹ = cut u k⁻¹ := by
  funext w
  by_cases h : w = u <;> simp [cut, h]

theorem cut_mul_spot (u : U) (k : U → F) : cut u k * spot u (k u) = k := by
  funext w
  by_cases h : w = u <;> simp [cut, spot, h]

theorem cut_mul_const (u : U) (k : U → F) (t : F) :
    cut u k * (fun _ => t) = cut u (k * fun _ => t) * spot u t := by
  funext w
  by_cases h : w = u <;> simp [cut, spot, h]

theorem cut_spot {u u' : U} (h : u ≠ u') (a : F) : cut u' (spot u a) = spot u a := by
  funext w
  by_cases hw : w = u'
  · simp [cut, spot, hw, h.symm]
  · simp [cut, hw]

end Places

/-! ### The projection that forgets the other places -/

section Proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  (π : G →* (H ≃ₗᵢ[ℝ] H)) {U : Type*} [DecidableEq U] [Fintype U] {F : Type*} [CommGroup F] [Fintype F]
  (θ : (U → F) →* G)

/-- The average over everything that `θ` can do at the places other than `u`. -/
def proj (u : U) : H →ₗ[ℝ] H := av π fun k : U → F => θ (cut u k)

theorem proj_cut (u : U) (c : U → F) (x : H) : π (θ (cut u c)) (proj π θ u x) = proj π θ u x := by
  refine av_absorb π (Equiv.mulLeft c) (fun k => ?_) x
  show θ (cut u c) * θ (cut u k) = θ (cut u (c * k))
  rw [← map_mul, cut_mul]

theorem proj_comm (u : U) (a : U → F) (x : H) : π (θ a) (proj π θ u x) = proj π θ u (π (θ a) x) := by
  refine av_comm π (fun k => ?_) x
  show θ a * θ (cut u k) = θ (cut u k) * θ a
  exact (map_mul θ a (cut u k)).symm.trans
    ((congrArg θ (mul_comm a (cut u k))).trans (map_mul θ (cut u k) a))

theorem proj_symm (u : U) (x y : H) : ⟪proj π θ u x, y⟫_ℝ = ⟪x, proj π θ u y⟫_ℝ := by
  refine av_symm π (Equiv.inv (U → F)) (fun k => ?_) x y
  show (θ (cut u k))⁻¹ = θ (cut u k⁻¹)
  rw [← map_inv, cut_inv]

theorem proj_idem (u : U) (x : H) : proj π θ u (proj π θ u x) = proj π θ u x :=
  av_fixed π fun k => proj_cut π θ u k x

/-- If `x` has no part that is fixed by everything `θ` can do, then the projections for two different places
send `x` to orthogonal vectors. -/
theorem proj_orth {x : H} (hx : ∑ a, π (θ a) x = 0) {u u' : U} (h : u ≠ u') :
    ⟪proj π θ u x, proj π θ u' x⟫_ℝ = 0 := by
  have key : ∀ a, π (θ a) (proj π θ u (proj π θ u' x)) = proj π θ u (proj π θ u' x) := by
    intro a
    have h1 : π (θ (spot u (a u))) (proj π θ u (proj π θ u' x)) = proj π θ u (proj π θ u' x) := by
      rw [proj_comm]
      have h2 := proj_cut π θ u' (spot u (a u)) x
      rw [cut_spot h] at h2
      rw [h2]
    calc π (θ a) (proj π θ u (proj π θ u' x))
        = π (θ (cut u a * spot u (a u))) (proj π θ u (proj π θ u' x)) := by rw [cut_mul_spot]
      _ = π (θ (cut u a)) (π (θ (spot u (a u))) (proj π θ u (proj π θ u' x))) := by rw [map_mul θ, act_mul]
      _ = proj π θ u (proj π θ u' x) := by rw [h1, proj_cut]
  have hs : ∑ a, π (θ a) (proj π θ u (proj π θ u' x)) = 0 := by
    calc ∑ a, π (θ a) (proj π θ u (proj π θ u' x)) = ∑ a, proj π θ u (proj π θ u' (π (θ a) x)) :=
          Finset.sum_congr rfl fun a _ => by rw [proj_comm, proj_comm]
      _ = proj π θ u (proj π θ u' (∑ a, π (θ a) x)) := by rw [map_sum, map_sum]
      _ = 0 := by rw [hx, map_zero, map_zero]
  have hz : proj π θ u (proj π θ u' x) = 0 := by
    rw [← avg_const (J := U → F) (proj π θ u (proj π θ u' x)),
      ← Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => key a, hs, smul_zero]
  rw [proj_symm, hz, inner_zero_right]

variable {π} {b : G → H} (hb : IsCocycle π b)

include hb

theorem act_cocycle (g h : G) : π g (b h) = b (g * h) - b g := by
  rw [hb g h, add_sub_cancel_left]

/-- Running `t` at all places leaves no part that is fixed by everything `θ` can do. -/
theorem sum_const (t : F) : ∑ a, π (θ a) (b (θ fun _ => t)) = 0 := by
  have h1 : ∀ a, π (θ a) (b (θ fun _ => t)) = b (θ (a * fun _ => t)) - b (θ a) := by
    intro a
    rw [act_cocycle hb, map_mul]
  have h2 : ∑ a, b (θ (a * fun _ => t)) = ∑ a, b (θ a) :=
    Equiv.sum_comp (Equiv.mulRight fun _ : U => t) fun a => b (θ a)
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, h2, sub_self]

/-- After forgetting the other places, running `t` everywhere looks like running `t` at the place `u`. -/
theorem proj_const (u : U) (t : F) : proj π θ u (b (θ fun _ => t)) = proj π θ u (b (θ (spot u t))) := by
  have h1 : ∑ k, b (θ (cut u k * fun _ => t)) = ∑ k, b (θ (cut u k * spot u t)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight fun _ : U => t) fun k => b (θ (cut u k * spot u t))]
    refine Finset.sum_congr rfl fun k _ => ?_
    show b (θ (cut u k * fun _ => t)) = b (θ (cut u (k * fun _ => t) * spot u t))
    rw [cut_mul_const]
  have h2 : ∀ a : U → F, ∑ k, π (θ (cut u k)) (b (θ a)) = ∑ k, b (θ (cut u k * a)) - ∑ k, b (θ (cut u k)) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [act_cocycle hb, map_mul]
  show (Fintype.card (U → F) : ℝ)⁻¹ • ∑ k, π (θ (cut u k)) (b (θ fun _ => t))
    = (Fintype.card (U → F) : ℝ)⁻¹ • ∑ k, π (θ (cut u k)) (b (θ (spot u t)))
  rw [h2, h2, h1]

/-- The squares of the parts at the single places add up to at most the square of the whole. -/
theorem sum_proj_le (t : F) :
    ∑ u, ‖proj π θ u (b (θ fun _ => t))‖ ^ 2 ≤ ‖b (θ fun _ => t)‖ ^ 2 := by
  refine bessel _ _ (fun u => ?_) fun u u' h => proj_orth π θ (sum_const θ hb t) h
  rw [← real_inner_self_eq_norm_sq, proj_symm π θ u _ (proj π θ u _), proj_idem, ← proj_symm]

end Proj

/-! ### The calm copy -/

section Calm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} (hb : IsCocycle π b)

/-- Start at `0` and take averages `n` times. -/
def walk {J : Type*} [Fintype J] (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) (g : J → G) : ℕ → H
  | 0 => 0
  | n + 1 => av π g (walk π b g n) + (Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)

theorem norm_walk_le {J : Type*} [Fintype J] [Nonempty J] {g : J → G} {r : ℝ} (h : ∀ j, ‖b (g j)‖ ≤ r) (n : ℕ) :
    ‖walk π b g n‖ ≤ n * r := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h1 : ‖walk π b g (n + 1)‖ ≤ ‖av π g (walk π b g n)‖ + ‖(Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)‖ := by
      simp only [walk]
      exact norm_add_le _ _
    have h2 := norm_av_le π g (walk π b g n)
    have h3 := norm_avg_le h
    push_cast
    linarith

include hb

/-- If `σ` commutes with all `g j`, then it moves the point `walk n` by `T ^ n (b σ)`, where `T` is the average
of the `g j`. -/
theorem move_walk {J : Type*} [Fintype J] [Nonempty J] {g : J → G} {σ : G} (h : ∀ j, σ * g j = g j * σ) (n : ℕ) :
    b σ + π σ (walk π b g n) - walk π b g n = (av π g)^[n] (b σ) := by
  have h1 : av π g (b σ)
      = b σ + π σ ((Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)) - (Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j) := by
    have h2 : ∑ j, π (g j) (b σ) = ∑ _j : J, b σ + π σ (∑ j, b (g j)) - ∑ j, b (g j) := by
      rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [act_cocycle hb (g j) σ, ← h j, hb σ (g j)]
    rw [av_apply, h2, smul_sub, smul_add, avg_const, (π σ).map_smul]
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, map_sub, map_add, h1, ← av_comm π h]
    simp only [walk, map_add]
    abel

variable {U : Type*} [DecidableEq U] [Fintype U] [Nonempty U] {F : Type*} [CommGroup F] [Fintype F]
  {I : Type*} [Fintype I] [Nonempty I]

/-- **One of many copies is calmer.**  `θ i` runs copies of the `i`-th element at the places in `U`; the element
itself is `t` in all cases.  What `θ i` does at one place commutes with what `θ i'` does at other places.  If
`θ i` moves `0` by at most `R E` when it runs `t` at all places, and by at most `L E` whatever it runs, and if there
are at least `16 |I| R ^ 2` places, then there is a place `u` such that all `θ i (spot u t)` move a common point `y`
by at most `E / 2`.  The distance from `0` to `y` is at most `m L E`, for any `m` with `16 |I| L ^ 2 ≤ 2 m + 1`. -/
theorem calm_copy (θ : I → (U → F) →* G) (t : F)
    (hc : ∀ i i' u a k, θ i (spot u a) * θ i' (cut u k) = θ i' (cut u k) * θ i (spot u a))
    {m : ℕ} {L R E : ℝ} (hE : 0 ≤ E) (hm : 16 * Fintype.card I * L ^ 2 ≤ 2 * (m : ℝ) + 1)
    (hU : 16 * Fintype.card I * R ^ 2 ≤ Fintype.card U) (hD : ∀ i, ‖b (θ i fun _ => t)‖ ≤ R * E)
    (hL : ∀ i k, ‖b (θ i k)‖ ≤ L * E) :
    ∃ u : U, ∃ y : H, ‖y‖ ≤ m * (L * E) ∧
      ∀ i, ‖b (θ i (spot u t)) + π (θ i (spot u t)) y - y‖ ≤ E / 2 := by
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- the place `u`
  obtain ⟨u, -, hu⟩ : ∃ u ∈ (Finset.univ : Finset U),
      ∑ i, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2 ≤ (E / 4) ^ 2 := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    calc ∑ u, ∑ i, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2
        = ∑ i, ∑ u, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : I, (R * E) ^ 2 := Finset.sum_le_sum fun i _ =>
          (sum_proj_le (θ i) hb t).trans (pow_le_pow_left₀ (norm_nonneg _) (hD i) 2)
      _ = 16 * Fintype.card I * R ^ 2 * (E / 4) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ Fintype.card U * (E / 4) ^ 2 := mul_le_mul_of_nonneg_right hU (sq_nonneg _)
      _ = ∑ _u : U, (E / 4) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the average over all `i` and over the other places
  let g : I × (U → F) → G := fun j => θ j.1 (cut u j.2)
  have hT : ∀ x, (Fintype.card I : ℝ) • av π g x = ∑ i, proj π (θ i) u x := by
    intro x
    rw [av_apply, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, smul_smul, mul_inv,
      mul_inv_cancel_left₀ hI, Finset.smul_sum]
    rfl
  have hsym : ∀ x y, ⟪av π g x, y⟫_ℝ = ⟪x, av π g y⟫_ℝ := by
    intro x y
    refine av_symm π ((Equiv.refl I).prodCongr (Equiv.inv (U → F))) (fun j : I × (U → F) => ?_) x y
    show (θ j.1 (cut u j.2))⁻¹ = θ j.1 (cut u j.2⁻¹)
    rw [← map_inv, cut_inv]
  refine ⟨u, walk π b g m, norm_walk_le (g := g) (fun j => hL j.1 (cut u j.2)) m, fun i => ?_⟩
  rw [move_walk hb (g := g) (fun j => hc i j.1 u t j.2) m]
  -- the part that the projection kills
  have h1 : ‖(av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t))))‖ ≤ E / 4 := by
    refine le_of_sq_le (by positivity) (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1))
    calc (2 * (m : ℝ) + 1) * ‖(av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t))))‖ ^ 2
        ≤ Fintype.card I * ‖b (θ i (spot u t))‖ ^ 2 :=
          family_gap' (p := fun i => proj π (θ i) u) (fun i => proj_symm π (θ i) u)
            (fun i => proj_idem π (θ i) u) hT hsym m i _
      _ ≤ Fintype.card I * (L * E) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL i _) 2) (Nat.cast_nonneg _)
      _ = 16 * Fintype.card I * L ^ 2 * (E / 4) ^ 2 := by ring
      _ ≤ (2 * (m : ℝ) + 1) * (E / 4) ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  -- the part that the projection keeps
  have h2 : ‖(av π g)^[m] (proj π (θ i) u (b (θ i (spot u t))))‖ ≤ E / 4 := by
    refine (norm_iter_le (norm_av_le π g) m _).trans (le_of_sq_le (by positivity) ?_)
    rw [← proj_const (θ i) hb u t]
    exact (Finset.single_le_sum (f := fun i => ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hu
  have h3 := norm_add_le ((av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t)))))
    ((av π g)^[m] (proj π (θ i) u (b (θ i (spot u t)))))
  rw [iter_sub, sub_add_cancel, ← iter_sub] at h3
  linarith

end Calm

end

end GroupApproximation.Contracting

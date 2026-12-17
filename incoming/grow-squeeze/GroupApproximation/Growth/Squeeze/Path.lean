import GroupApproximation.Growth.Squeeze.Statement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The squeeze at a fixed time

`squeezeOnRing` proves `SqueezeOnRing`: one goes along the straight path from `(0, c + C * k₁)` to
`(k₁, c)`. On it the derivative of `J` is `Jk - C * Jc`, which is at least `- η * (κ + w) - e`.
The same inequality for the function `A` that measures `w` gives, with Gronwall's lemma, a bound
for `w` along the path, and then the bound for `J`. `falls_of_deriv` gets `Falls` from the signs
of the two partial derivatives.
-/

set_option autoImplicit false

open Set

namespace GroupApproximation.Growth.Squeeze

/-- Gronwall's lemma in the form used here. -/
theorem le_mul_exp_of_deriv_le {a b k₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {B B' : ℝ → ℝ}
    (hB : ∀ i ∈ Icc 0 k₁, HasDerivWithinAt B (B' i) (Icc 0 k₁) i)
    (h : ∀ i ∈ Icc 0 k₁, B' i ≤ a + b * B i) {j : ℝ} (hj : j ∈ Icc 0 k₁) :
    B j ≤ (B 0 + a * j) * Real.exp (b * j) := by
  have hφ : ∀ i ∈ Icc 0 k₁, HasDerivWithinAt (fun i ↦ B i * Real.exp (-(b * i)) - a * i)
      (B' i * Real.exp (-(b * i)) + B i * (Real.exp (-(b * i)) * -b) - a) (Icc 0 k₁) i := by
    intro i hi
    have h0 : HasDerivAt (fun i : ℝ ↦ -(b * i)) (-b) i :=
      (((hasDerivAt_id' i).const_mul b).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun i : ℝ ↦ a * i) a i :=
      ((hasDerivAt_id' i).const_mul a).congr_deriv (by ring)
    exact ((hB i hi).mul h0.exp.hasDerivWithinAt).sub h2.hasDerivWithinAt
  have hanti : AntitoneOn (fun i ↦ B i * Real.exp (-(b * i)) - a * i) (Icc 0 k₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 k₁)
      (fun i hi ↦ (hφ i hi).continuousWithinAt)
      (fun i hi ↦ (hφ i (interior_subset hi)).mono interior_subset) fun i hi ↦ ?_
    have hi' : i ∈ Icc 0 k₁ := interior_subset hi
    have h1 : Real.exp (-(b * i)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb hi'.1))
    have h4 := mul_le_mul_of_nonneg_right (h i hi') (Real.exp_pos (-(b * i))).le
    have h5 := mul_le_mul_of_nonneg_left h1 ha
    linarith
  have h1 : B j * Real.exp (-(b * j)) - a * j ≤ B 0 := by
    simpa using hanti ⟨le_rfl, hj.1.trans hj.2⟩ hj hj.1
  calc B j = B j * Real.exp (-(b * j)) * Real.exp (b * j) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (B 0 + a * j) * Real.exp (b * j) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The straight path stays in the strip. -/
theorem path_mem {k₁ c₀ C c : ℝ} (hC : 0 ≤ C) (hc : c ∈ Ici c₀) {i : ℝ} (hi : i ∈ Icc 0 k₁) :
    c + C * (k₁ - i) ∈ Ici c₀ := by
  have h1 := mul_nonneg hC (sub_nonneg.2 hi.2)
  have h2 : c₀ ≤ c := hc
  exact mem_Ici.2 (by linarith)

/-- The derivative of `J` along the straight path. -/
theorem hasDerivWithinAt_path {J : ℝ → ℝ → ℝ} {p q k₁ c₀ C c : ℝ} (hC : 0 ≤ C) (hc : c ∈ Ici c₀)
    {j : ℝ} (hj : j ∈ Icc 0 k₁)
    (h : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ J p.1 p.2)
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 k₁ ×ˢ Ici c₀) (j, c + C * (k₁ - j))) :
    HasDerivWithinAt (fun i ↦ J i (c + C * (k₁ - i))) (p - C * q) (Icc 0 k₁) j := by
  have hmaps : MapsTo (fun i : ℝ ↦ (i, c + C * (k₁ - i))) (Icc 0 k₁) (Icc 0 k₁ ×ˢ Ici c₀) :=
    fun i hi ↦ ⟨hi, path_mem hC hc hi⟩
  have h1 : HasDerivAt (fun i : ℝ ↦ c + C * (k₁ - i)) (-C) j :=
    ((((hasDerivAt_id' j).const_sub k₁).const_mul C).const_add c).congr_deriv (by ring)
  have hpath : HasDerivWithinAt (fun i : ℝ ↦ (i, c + C * (k₁ - i))) (1, -C) (Icc 0 k₁) j :=
    ((hasDerivAt_id' j).prodMk h1).hasDerivWithinAt
  have h2 := HasFDerivWithinAt.comp_hasDerivWithinAt j h hpath hmaps
  refine HasDerivWithinAt.congr_deriv h2 ?_
  change p * 1 + q * -C = p - C * q
  ring

/-- **The squeeze at a fixed time**, without any hypothesis from the literature. -/
theorem squeezeOnRing : SqueezeOnRing := by
  rintro k₁ c₀ C η κ κ₀ e w A J hk₁ hc₀ hC hη hκ₀ he hA ⟨Ak, Ac, hA'⟩ ⟨Jk, Jc, hJ'⟩ hJ c hc
  have hc' : c₀ ≤ c := hc
  have h0 : (0 : ℝ) ∈ Icc 0 k₁ := ⟨le_rfl, hk₁⟩
  have h1 : k₁ ∈ Icc 0 k₁ := ⟨hk₁, le_rfl⟩
  have hw0 : 0 ≤ w 0 (c + C * k₁) := by simpa using (hA 0 h0 _ (path_mem hC hc h0)).1
  have ha : 0 ≤ η * κ₀ + e := by positivity
  -- the size along the path
  have hsize : ∀ k ∈ Icc 0 k₁,
      w k (c + C * (k₁ - k)) ≤ sizeBound k₁ η κ₀ e (w 0 (c + C * k₁)) := by
    intro j hj
    have key := le_mul_exp_of_deriv_le (a := η * κ₀ + e) (b := 4 * η) (k₁ := k₁) ha
      (by positivity) (B := fun i ↦ -A i (c + C * (k₁ - i)))
      (B' := fun i ↦ -(Ak i (c + C * (k₁ - i)) - C * Ac i (c + C * (k₁ - i))))
      (fun i hi ↦ (hasDerivWithinAt_path hC hc hi (hA' i hi _ (path_mem hC hc hi)).1).neg)
      (fun i hi ↦ by
        change -(Ak i _ - C * Ac i _) ≤ η * κ₀ + e + 4 * η * -A i _
        have h2 := (hA' i hi _ (path_mem hC hc hi)).2
        have h3 := (hA i hi _ (path_mem hC hc hi)).2.2
        have h4 : η * w i (c + C * (k₁ - i)) ≤ η * (4 * -A i (c + C * (k₁ - i))) :=
          mul_le_mul_of_nonneg_left (by linarith) hη
        linarith) hj
    have h2 := (hA j hj _ (path_mem hC hc hj)).2.2
    have h3 := (hA 0 h0 _ (path_mem hC hc h0)).2.1
    simp only [sub_zero] at key h3
    have h4 : (η * κ₀ + e) * j ≤ (η * κ₀ + e) * k₁ := mul_le_mul_of_nonneg_left hj.2 ha
    have h5 : 0 ≤ (η * κ₀ + e) * k₁ := mul_nonneg ha hk₁
    have h6 : Real.exp (4 * η * j) ≤ Real.exp (4 * k₁ * η) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hj.2 (by positivity : 0 ≤ 4 * η)
      linarith
    have h7 : (-A 0 (c + C * k₁) + (η * κ₀ + e) * j) * Real.exp (4 * η * j) ≤
        (w 0 (c + C * k₁) / 4 + 1 + (η * κ₀ + e) * k₁) * Real.exp (4 * k₁ * η) :=
      mul_le_mul (by linarith) h6 (Real.exp_pos _).le (by linarith)
    unfold sizeBound
    linarith
  refine ⟨hsize, hJ le_rfl hk₁ (hc₀.trans hc') le_rfl, ?_⟩
  -- `J` along the path
  set W := sizeBound k₁ η κ₀ e (w 0 (c + C * k₁))
  have hd : ∀ i ∈ Icc 0 k₁, HasDerivWithinAt
      (fun i ↦ J i (c + C * (k₁ - i)) + (η * (κ + W) + e) * i)
      (Jk i (c + C * (k₁ - i)) - C * Jc i (c + C * (k₁ - i)) + (η * (κ + W) + e))
      (Icc 0 k₁) i := by
    intro i hi
    have h2 : HasDerivAt (fun i : ℝ ↦ (η * (κ + W) + e) * i) (η * (κ + W) + e) i :=
      ((hasDerivAt_id' i).const_mul _).congr_deriv (by ring)
    exact (hasDerivWithinAt_path hC hc hi (hJ' i hi _ (path_mem hC hc hi)).1).add
      h2.hasDerivWithinAt
  have hmono : MonotoneOn (fun i ↦ J i (c + C * (k₁ - i)) + (η * (κ + W) + e) * i)
      (Icc 0 k₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 k₁)
      (fun i hi ↦ (hd i hi).continuousWithinAt)
      (fun i hi ↦ (hd i (interior_subset hi)).mono interior_subset) fun i hi ↦ ?_
    have hi' : i ∈ Icc 0 k₁ := interior_subset hi
    have h2 := (hJ' i hi' _ (path_mem hC hc hi')).2
    have h3 := mul_le_mul_of_nonneg_left (hsize i hi') hη
    linarith
  have h2 := hmono h0 h1 hk₁
  simp only [sub_zero, sub_self, mul_zero, add_zero] at h2
  linarith

/-- `Falls` from the signs of the partial derivatives for all nonnegative rates. -/
theorem falls_of_deriv {J Jk Jc : ℝ → ℝ → ℝ}
    (hk : ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → HasDerivWithinAt (fun k ↦ J k c) (Jk k c) (Ici 0) k)
    (hc : ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → HasDerivWithinAt (fun c ↦ J k c) (Jc k c) (Ici 0) c)
    (hk' : ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → Jk k c ≤ 0) (hc' : ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → Jc k c ≤ 0) :
    Falls J := by
  intro k k' c c' h0 h1 h2 h3
  have hanti : ∀ f f' : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici 0) x) →
      (∀ x, 0 ≤ x → f' x ≤ 0) → AntitoneOn f (Ici 0) := fun f f' hf hf' ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun x hx ↦ (hf x hx).continuousWithinAt)
      (fun x hx ↦ (hf x (mem_Ici.1 (interior_subset hx))).mono interior_subset)
      fun x hx ↦ hf' x (mem_Ici.1 (interior_subset hx))
  calc J k' c' ≤ J k' c := hanti (fun c ↦ J k' c) (fun c ↦ Jc k' c)
        (fun x hx ↦ hc k' (h0.trans h1) x hx) (fun x hx ↦ hc' k' (h0.trans h1) x hx)
        (mem_Ici.2 h2) (mem_Ici.2 (h2.trans h3)) h3
    _ ≤ J k c := hanti (fun k ↦ J k c) (fun k ↦ Jk k c) (fun x hx ↦ hk x hx c h2)
        (fun x hx ↦ hk' x hx c h2) (mem_Ici.2 h0) (mem_Ici.2 (h0.trans h1)) h1

end GroupApproximation.Growth.Squeeze

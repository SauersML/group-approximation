import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# One room is silent: the lemma for affine isometries

A group acts on a Hilbert space by affine isometries `a g`.  For each of finitely many programs `s` it has three elements of
square `1`: `room s`, which works in room `1` alone, `rest s`, which works in the rooms `2, 3, …`, and
`corr s = room s * rest s`, which works in the corridor of all these rooms.  Every `room s` commutes with every `rest t`, and
one step `τ` along the corridor carries every `corr s` to `rest s`.

`exists_silent_point`: then for every `ε > 0` there is a point `v` with `∑ s, ‖a (room s) v - v‖ ^ 2 < ε`.

`push a u v` is the list of the vectors `a (u s) v - v`.

The proof.  Let `p` be the shortest vector in the closure of all lists `push a room v`, and `q` the shortest one for `rest`.
Every `rest t` commutes with room `1`, so its linear part keeps `p`, because there is only one shortest vector.  In the same
way the linear part of every `room t` keeps `q`.  An isometry of square `1` reverses its own push.  So `p` is perpendicular to
`q` and to every `push a rest v`, and `q` is perpendicular to every `push a room v`.  Hence
`‖push a corr v‖ ^ 2 ≥ ‖p‖ ^ 2 + ‖q‖ ^ 2` for every `v`.  But `rest` is as loud as the corridor, one step further.  So
`‖q‖ ^ 2 ≥ ‖p‖ ^ 2 + ‖q‖ ^ 2`, and `p = 0`.
-/

set_option autoImplicit false

namespace GroupApproximation.TwoTapes.Silent

open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine isometry respects weighted means of two points. -/
theorem apply_combo (e : E ≃ᵃⁱ[ℝ] E) {α β : ℝ} (h : α + β = 1) (v w : E) :
    e (α • v + β • w) = α • e v + β • e w := by
  have h0 : ∀ u, e u = e.linearIsometryEquiv u + e 0 := fun u => by
    have h1 := e.map_vsub u 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at h1
    rw [h1, sub_add_cancel]
  rw [h0, h0 v, h0 w, map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, h, one_smul]

variable {A S : Type*} [Group A] (a : A →* E ≃ᵃⁱ[ℝ] E)

/-- The linear part of the isometry `a g`. -/
def lin (g : A) : E ≃ₗᵢ[ℝ] E := (a g).linearIsometryEquiv

theorem lin_sub (g : A) (v w : E) : lin a g (v - w) = a g v - a g w := (a g).map_vsub v w

theorem apply_mul (g k : A) (v : E) : a (g * k) v = a g (a k v) := by
  rw [map_mul, AffineIsometryEquiv.coe_mul, Function.comp_apply]

/-- An isometry of square `1` brings every point back. -/
theorem apply_sq {g : A} (hg : g * g = 1) (v : E) : a g (a g v) = v :=
  (apply_mul a g g v).symm.trans (congrArg (fun e : E ≃ᵃⁱ[ℝ] E => e v) ((congrArg a hg).trans (map_one a)))

/-- An isometry of square `1` reverses its own push. -/
theorem lin_push {g : A} (hg : g * g = 1) (v : E) : lin a g (a g v - v) = -(a g v - v) := by
  rw [lin_sub, apply_sq a hg, neg_sub]

/-- So its push is perpendicular to every vector that its linear part keeps. -/
theorem inner_push {g : A} (hg : g * g = 1) (v : E) {y : E} (hy : lin a g y = y) : ⟪a g v - v, y⟫_ℝ = 0 := by
  have h := (lin a g).inner_map_map (a g v - v) y
  rw [lin_push a hg, hy, inner_neg_left] at h
  linarith

variable [Fintype S]

/-- The list of the vectors by which the elements `u s` push the point `v`. -/
def push (u : S → A) (v : E) : PiLp 2 fun _ : S => E := WithLp.toLp 2 fun s => a (u s) v - v

omit [Fintype S] in
theorem push_apply (u : S → A) (v : E) (s : S) : push a u v s = a (u s) v - v := rfl

theorem push_sq (u : S → A) (v : E) : ‖push a u v‖ ^ 2 = ∑ s, ‖a (u s) v - v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- The closure of the set of all these lists. -/
def pushes (u : S → A) : Set (PiLp 2 fun _ : S => E) := closure (Set.range (push a u))

omit [Fintype S] in
theorem push_mem (u : S → A) (v : E) : push a u v ∈ pushes a u := subset_closure ⟨v, rfl⟩

theorem convex_pushes (u : S → A) : Convex ℝ (pushes a u) := by
  refine Convex.closure ?_
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ α β _ _ h
  refine ⟨α • v + β • w, PiLp.ext fun s => ?_⟩
  show a (u s) (α • v + β • w) - (α • v + β • w) = α • (a (u s) v - v) + β • (a (u s) w - w)
  rw [apply_combo _ h, smul_sub, smul_sub]
  abel

/-- The shortest vector. -/
theorem exists_shortest [CompleteSpace E] (u : S → A) :
    ∃ p ∈ pushes a u, ∀ w ∈ pushes a u, ‖p‖ ^ 2 ≤ ⟪w, p⟫_ℝ := by
  obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex (K := pushes a u) ⟨push a u 0, push_mem a u 0⟩
    (isClosed_closure.isComplete) (convex_pushes a u) 0
  refine ⟨p, hp, fun w hw => ?_⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero (convex_pushes a u) hp).1 h w hw
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  rw [real_inner_comm]
  linarith

/-- There is only one shortest vector.  So it is kept by the linear part of everything that commutes with all `u s`. -/
theorem lin_shortest {u : S → A} {g : A} (hg : ∀ s, g * u s = u s * g) {p : PiLp 2 fun _ : S => E}
    (hp : p ∈ pushes a u) (hmin : ∀ w ∈ pushes a u, ‖p‖ ^ 2 ≤ ⟪w, p⟫_ℝ) (s : S) : lin a g (p s) = p s := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (PiLp 2 fun _ : S => E) ≃ₗᵢ[ℝ] PiLp 2 fun _ : S => E, ∀ w s, ρ w s = lin a g (w s) :=
    ⟨LinearIsometryEquiv.piLpCongrRight 2 fun _ => lin a g, fun _ _ => rfl⟩
  have h1 : ρ p ∈ pushes a u := map_mem_closure ρ.continuous hp (by
    rintro _ ⟨v, rfl⟩
    refine ⟨a g v, PiLp.ext fun s => ?_⟩
    rw [hρ, push_apply, push_apply, lin_sub, ← apply_mul, ← apply_mul, hg])
  have h2 := hmin _ h1
  have h3 := norm_sub_sq_real (ρ p) p
  rw [ρ.norm_map] at h3
  have h4 : ‖ρ p - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h5 : ρ p = p := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  rw [← hρ, h5]

/-- Let `y` be perpendicular to every push of `g`, and let the linear parts of all `g s` keep `y`.  Then `y` does not see
whether `g` runs in addition to `k`. -/
theorem inner_corr {g k corr : S → A} (hc : ∀ s, corr s = g s * k s) {y : PiLp 2 fun _ : S => E}
    (hy : ∀ s, lin a (g s) (y s) = y s) (h0 : ∀ v, ⟪push a g v, y⟫_ℝ = 0) (v : E) :
    ⟪push a corr v, y⟫_ℝ = ⟪push a k v, y⟫_ℝ := by
  rw [← zero_add ⟪push a k v, y⟫_ℝ, ← h0 v, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [push_apply, push_apply, push_apply]
  have h1 : a (corr s) v - v = (a (g s) v - v) + lin a (g s) (a (k s) v - v) := by
    rw [lin_sub, ← apply_mul, hc]
    abel
  have h2 := (lin a (g s)).inner_map_map (a (k s) v - v) (y s)
  rw [hy] at h2
  rw [h1, inner_add_left, h2]

/-- **One room is silent.** -/
theorem exists_silent_point [CompleteSpace E] {room rest corr : S → A} {τ : A} (hroom : ∀ s, room s * room s = 1)
    (hrest : ∀ s, rest s * rest s = 1) (hcomm : ∀ s t, room s * rest t = rest t * room s)
    (hcorr : ∀ s, corr s = room s * rest s) (hτ : ∀ s, rest s * τ = τ * corr s) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, ∑ s, ‖a (room s) v - v‖ ^ 2 < ε := by
  obtain ⟨p, hp, hp'⟩ := exists_shortest a room
  obtain ⟨q, hq, hq'⟩ := exists_shortest a rest
  have kp : ∀ s, lin a (rest s) (p s) = p s := fun s => lin_shortest a (fun t => (hcomm t s).symm) hp hp' s
  have kq : ∀ s, lin a (room s) (q s) = q s := fun s => lin_shortest a (fun t => hcomm s t) hq hq' s
  -- the right angles
  have h1 : ∀ v, ⟪push a rest v, p⟫_ℝ = 0 := fun v => by
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun s _ => inner_push a (hrest s) v (kp s)
  have h2 : ∀ v, ⟪push a room v, q⟫_ℝ = 0 := fun v => by
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun s _ => inner_push a (hroom s) v (kq s)
  have h3 : ⟪q, p⟫_ℝ = 0 := by
    have hcl : IsClosed {w : PiLp 2 fun _ : S => E | ⟪w, p⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal (by rintro _ ⟨v, rfl⟩; exact h1 v) hcl hq
  -- the corridor is at least as loud as the two together
  have h4 : ∀ v, ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖push a corr v‖ ^ 2 := fun v => by
    have i1 := hp' _ (push_mem a room v)
    have i2 := hq' _ (push_mem a rest v)
    have i3 := sq_nonneg ‖push a corr v - (p + q)‖
    have i4 : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm, h3]
      ring
    have i5 := inner_corr a (fun s => (hcorr s).trans (hcomm s s)) kp h1 v
    have i6 := inner_corr a hcorr kq h2 v
    rw [norm_sub_sq_real, inner_add_right, i4, i5, i6] at i3
    linarith
  -- one step along the corridor
  have h5 : ∀ v, ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖push a rest v‖ ^ 2 := fun v => by
    refine (h4 (a τ⁻¹ v)).trans_eq ?_
    rw [push_sq, push_sq]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : corr s * τ⁻¹ = τ⁻¹ * rest s := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hτ, inv_mul_cancel_left]
    rw [← apply_mul, e, apply_mul, ← lin_sub, LinearIsometryEquiv.norm_map]
  have h6 : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    have hcl : IsClosed {w : PiLp 2 fun _ : S => E | ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖w‖ ^ 2} :=
      isClosed_le continuous_const (continuous_norm.pow 2)
    exact closure_minimal (by rintro _ ⟨v, rfl⟩; exact h5 v) hcl hq
  have h7 : ‖p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h8 : p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
  rw [h8] at hp
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 hp (√ε) (Real.sqrt_pos.2 hε)
  rw [dist_zero_left] at hv
  refine ⟨v, ?_⟩
  rw [← push_sq]
  exact (Real.lt_sqrt (norm_nonneg _)).1 hv

end

end GroupApproximation.TwoTapes.Silent

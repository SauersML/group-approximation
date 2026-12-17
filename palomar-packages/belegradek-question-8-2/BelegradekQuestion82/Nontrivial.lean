/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.Extension
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A cocycle that extends over a free product with `ℤ` is not a coboundary

Let `K` act on a tree with trivial edge stabilizers, for example `K = A * ⟨t⟩`, and let `F` be a
bounded cocycle of `K` that vanishes on all triples that do not branch at a vertex, as the one of
`TreeData.extend` does. If the powers of `t` move all vectors weakly to zero, and if `F` is the
coboundary of a bounded cochain, then `F` is zero on `A` (`TreeData.eq_zero_of_coboundary`). So
*every* non-zero bounded cocycle of `A`, even one that is a coboundary on `A`, gives a non-zero class
of `K`.

The idea. Let `F` be the coboundary of `b`. On the powers of `t` the cochain `g ↦ b(1, g)` is a
bounded cocycle in the usual sense, so it is `m - g m` there; subtract this everywhere, and call the
result `z`. Along words `w = a t^{n₁} a t^{n₂} …` without cancellation `z` is a sum of translates of
`z(a)`. If the `nᵢ` grow fast, these are almost orthogonal, so `z` is unbounded unless `z(a) = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

namespace TreeData

open Filter Topology

variable {A K 𝓔 : Type*} [Group A] [Group K] {ι : A →* K} [MulAction A 𝓔] (T : TreeData ι 𝓔)

/-- If the way from `v` through `u v` to `u w v` does not turn at `u v`, and if the first steps at
`u v` are not three different ones, then no vertex sees three different first steps. -/
theorem deg_of_straight (hs : ∀ g i j, T.s g i = T.s g j) {u w : K} (hE : T.E u⁻¹ ≠ T.E w)
    (h1 : T.s u⁻¹ = T.s 1 ∨ T.s 1 = T.s w) (h : K) : T.Deg h 1 u (u * w) := by
  by_cases hh : u⁻¹ * h ∈ ι.range
  · obtain ⟨a, ha⟩ := hh
    have hmul : ∀ g g' : K, T.s g = T.s g' → T.s (ι a⁻¹ * g) = T.s (ι a⁻¹ * g') := by
      intro g g' e
      obtain ⟨m, hm⟩ := T.s_smul a⁻¹ g
      obtain ⟨m', hm'⟩ := T.s_smul a⁻¹ g'
      funext i
      rw [hm, hm', hs g (i + m) i, hs g' (i + m') i, e]
    have hh' : h = u * ι a := by rw [ha, mul_inv_cancel_left]
    have e₀ : h⁻¹ * 1 = ι a⁻¹ * u⁻¹ := by rw [hh', map_inv]; group
    have e₁ : h⁻¹ * u = ι a⁻¹ * 1 := by rw [hh', map_inv]; group
    have e₂ : h⁻¹ * (u * w) = ι a⁻¹ * w := by rw [hh', map_inv]; group
    rw [Deg, e₀, e₁, e₂]
    rcases h1 with h1 | h1
    · exact Or.inl (hmul _ _ h1)
    · exact Or.inr (Or.inr (hmul _ _ h1))
  · have e₀ : (u⁻¹ * h)⁻¹ * u⁻¹ = h⁻¹ * 1 := by group
    have e₁ : (u⁻¹ * h)⁻¹ = h⁻¹ * u := by group
    have e₂ : (u⁻¹ * h)⁻¹ * w = h⁻¹ * (u * w) := by group
    rcases T.tree (u⁻¹ * h) u⁻¹ hh with e | e
    · rcases T.tree (u⁻¹ * h) w hh with e' | e'
      · exact absurd (e.trans e'.symm) hE
      · rw [e₂, e₁] at e'
        exact Or.inr (Or.inr (T.s_congr e'.symm))
    · rw [e₀, e₁] at e
      exact Or.inl (T.s_congr e)

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- A bounded cocycle, in the usual sense, on the powers of one element is a coboundary. -/
theorem exists_fixed_vector (ρ : K →* (V ≃ₗᵢ[𝕜] V)) (t : K) {β : K → V} {C : ℝ}
    (hC : ∀ g, ‖β g‖ ≤ C)
    (hβ : ∀ n m : ℕ, β (t ^ n * t ^ m) = β (t ^ n) + ρ (t ^ n) (β (t ^ m))) :
    ∃ m : V, ∀ n : ℕ, β (t ^ n) = m - ρ (t ^ n) m := by
  obtain ⟨m, -, hm⟩ := exists_weakLim 𝕜 (s := fun N => avg 𝕜 N fun i : ℤ => β (t ^ i))
    (fun N => norm_avg_le (fun i => hC _) N)
  refine ⟨m, fun n => ?_⟩
  obtain ⟨D, hD⟩ := avg_shift 𝕜 V C n
  have h1 : WeakLim 𝕜 (fun N => avg 𝕜 N fun i : ℤ => β (t ^ (i + (n : ℤ)))) m :=
    hm.congr_sub (squeeze_zero_norm (fun N => hD (fun i => β (t ^ i)) (fun i => hC _) N)
      (tendsto_div_succ D))
  have h2 : WeakLim 𝕜 (fun N => avg 𝕜 N fun i : ℤ => β (t ^ (i + (n : ℤ))))
      (β (t ^ n) + ρ (t ^ n) m) := by
    refine ((WeakLim.const (β (t ^ n))).add (hm.map (ρ (t ^ n)))).congr fun N => ?_
    have h3 : avg 𝕜 N (fun i : ℤ => β (t ^ (i + (n : ℤ)))) =
        avg 𝕜 N fun i : ℤ => β (t ^ n) + ρ (t ^ n) (β (t ^ i)) := by
      rw [avg, avg]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [add_comm, zpow_add, zpow_natCast, zpow_natCast, hβ]
    rw [h3, avg_add, avg_const, avg_map]
  exact eq_sub_of_add_eq (h2.unique h1)

omit [CompleteSpace V] in
/-- If the powers of `t` move all vectors weakly to zero, then far translates of `u` are almost
orthogonal to a given vector. -/
theorem exists_norm_sq_ge (ρ : K →* (V ≃ₗᵢ[𝕜] V)) {t : K}
    (hmix : ∀ u v : V, Tendsto (fun n : ℕ => inner 𝕜 u (ρ (t ^ (n + 1)) v)) atTop (𝓝 0))
    (p u : V) (hu : u ≠ 0) (g : K) :
    ∃ n : ℕ, ‖p‖ ^ 2 + ‖u‖ ^ 2 / 2 ≤ ‖p + ρ (g * t ^ (n + 1)) u‖ ^ 2 := by
  have hpos : 0 < ‖u‖ ^ 2 / 4 := by
    have := norm_pos_iff.2 hu
    positivity
  have h1 := (hmix ((ρ g).symm p) u).norm
  rw [norm_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hpos)).exists
  refine ⟨n, ?_⟩
  have h2 : inner 𝕜 p (ρ (g * t ^ (n + 1)) u) =
      inner 𝕜 ((ρ g).symm p) (ρ (t ^ (n + 1)) u) := by
    rw [rho_mul ρ, ← LinearIsometryEquiv.inner_map_map (ρ g) ((ρ g).symm p),
      LinearIsometryEquiv.apply_symm_apply]
  have h3 := norm_add_sq (𝕜 := 𝕜) p (ρ (g * t ^ (n + 1)) u)
  rw [LinearIsometryEquiv.norm_map, h2] at h3
  have h4 := RCLike.abs_re_le_norm (inner 𝕜 ((ρ g).symm p) (ρ (t ^ (n + 1)) u))
  have h5 := neg_le_of_abs_le (h4.trans hn.le)
  rw [h3]
  linarith

/-- **Non-triviality.** Let the edge stabilizers be trivial (`hs`), and let `t` run along the edges
`e₁` and `e₂` in both directions. If a cocycle of `K` that vanishes on triples without a branching
vertex is the coboundary of a bounded cochain, then it is zero on `A`. -/
theorem eq_zero_of_coboundary (hs : ∀ g i j, T.s g i = T.s g j) {t : K} {e₁ e₂ : 𝓔}
    (hp : ∀ n : ℕ, T.E (t ^ (n + 1)) = Sum.inr e₁) (hm : ∀ n : ℕ, T.E (t ^ (n + 1))⁻¹ = Sum.inr e₂)
    (hne : ∀ a : A, e₂ ≠ a • e₁) (hsp : ∀ n : ℕ, T.s (t ^ (n + 1)) = T.s 1)
    (hsm : ∀ n : ℕ, T.s (t ^ (n + 1))⁻¹ = T.s 1)
    (ρ : K →* (V ≃ₗᵢ[𝕜] V)) {B : ℝ} {F : K → K → K → V} (hF : IsCoc ρ B F)
    (hvan : ∀ g₀ g₁ g₂, (∀ h, T.Deg h g₀ g₁ g₂) → F g₀ g₁ g₂ = 0)
    (hmix : ∀ u v : V, Tendsto (fun n : ℕ => inner 𝕜 u (ρ (t ^ (n + 1)) v)) atTop (𝓝 0))
    {b : K → K → V} {C : ℝ} (hbC : ∀ x y, ‖b x y‖ ≤ C)
    (hbeq : ∀ k x y, b (k * x) (k * y) = ρ k (b x y))
    (hb : ∀ x y z, F x y z = b y z - b x z + b x y) (x y z : A) : F (ι x) (ι y) (ι z) = 0 := by
  have hβ : ∀ g h, b 1 (g * h) = b 1 g + ρ g (b 1 h) - F 1 g (g * h) := by
    intro g h
    have h1 := hbeq g 1 h
    rw [mul_one] at h1
    rw [hb, h1]
    abel
  have hinl : T.E 1 = Sum.inl 1 := by
    have h1 := T.E_base 1
    rwa [map_one] at h1
  -- `b 1` is a cocycle on the powers of `t`
  have ht0 : ∀ n m : ℕ, F 1 (t ^ n) (t ^ n * t ^ m) = 0 := by
    intro n m
    refine hvan _ _ _ ?_
    cases n with
    | zero =>
      intro h
      rw [pow_zero]
      exact Or.inl rfl
    | succ n =>
      cases m with
      | zero =>
        intro h
        rw [pow_zero, mul_one]
        exact Or.inr (Or.inr rfl)
      | succ m =>
        refine T.deg_of_straight hs ?_ (Or.inl (hsm n))
        rw [hp, hm]
        intro h
        have h1 := hne 1
        rw [one_smul] at h1
        exact h1 (Sum.inr.inj h)
  obtain ⟨m, hmt⟩ := exists_fixed_vector ρ t (β := b 1) (hbC 1) (fun n m => by
    rw [hβ, ht0, sub_zero])
  -- subtract the coboundary of `m`
  let ζ : K → V := fun g => b 1 g - (m - ρ g m)
  have hζ : ∀ g h, F 1 g (g * h) = 0 → ζ (g * h) = ζ g + ρ g (ζ h) := by
    intro g h h0
    change b 1 (g * h) - (m - ρ (g * h) m) = b 1 g - (m - ρ g m) + ρ g (b 1 h - (m - ρ h m))
    rw [hβ, h0, rho_mul ρ, map_sub, map_sub]
    abel
  have hζt : ∀ n : ℕ, ζ (t ^ n) = 0 := fun n => sub_eq_zero.2 (hmt n)
  have hζC : ∀ g, ‖ζ g‖ ≤ C + (‖m‖ + ‖m‖) := by
    intro g
    refine (norm_sub_le _ _).trans (add_le_add (hbC _ _) ((norm_sub_le _ _).trans ?_))
    rw [LinearIsometryEquiv.norm_map]
  -- `ζ` vanishes on `A`
  have key : ∀ a : A, ζ (ι a) = 0 := by
    intro a
    by_contra hu
    set u := ζ (ι a)
    let X : ℕ → K := fun n => ι a * t ^ (n + 1)
    have hXE : ∀ n, T.E (X n) = Sum.inr (a • e₁) := fun n => by
      change T.E (ι a * t ^ (n + 1)) = _
      rw [T.E_smul, hp]
      rfl
    have hXr : ∀ n, X n ∉ ι.range := by
      rintro n ⟨c, hc⟩
      have h1 := hXE n
      rw [← hc, T.E_base] at h1
      exact absurd h1 (by simp)
    have htr : ∀ n, (t ^ (n + 1))⁻¹ ∉ ι.range := by
      rintro n ⟨c, hc⟩
      have h1 := hm n
      rw [← hc, T.E_base] at h1
      exact absurd h1 (by simp)
    have hXinv : ∀ n, T.E (X n)⁻¹ = Sum.inr e₂ := fun n => by
      change T.E (ι a * t ^ (n + 1))⁻¹ = _
      rw [mul_inv_rev, ← map_inv, T.E_mul_base (htr n), hm]
    have hζX : ∀ n, ζ (X n) = u := by
      intro n
      have h1 : F 1 (ι a) (ι a * t ^ (n + 1)) = 0 := by
        refine hvan _ _ _ (T.deg_of_straight hs ?_ (Or.inr (hsp n).symm))
        rw [← map_inv, T.E_base, hp]
        simp
      have h2 := hζ _ _ h1
      rw [hζt, map_zero, add_zero] at h2
      exact h2
    -- the words without cancellation
    let P : K → Prop := fun w => T.E w⁻¹ ≠ Sum.inr (a • e₁) ∧ T.s w⁻¹ = T.s 1
    have hP1 : P 1 := by
      refine ⟨?_, by rw [inv_one]⟩
      rw [inv_one, hinl]
      simp
    have hPX : ∀ w, P w → ∀ n, P (w * X n) := by
      intro w hw n
      have h1 : T.E (w * X n)⁻¹ = Sum.inr e₂ := by
        rw [mul_inv_rev, ← hXinv n]
        refine (T.tree (X n) w⁻¹ (hXr n)).resolve_left ?_
        rw [hXE]
        exact hw.1
      refine ⟨?_, ?_⟩
      · rw [h1]
        exact fun h => hne a (Sum.inr.inj h)
      · rw [← hsm 0]
        exact T.s_congr (h1.trans (hm 0).symm)
    have hζP : ∀ w, P w → ∀ n, ζ (w * X n) = ζ w + ρ w u := by
      intro w hw n
      rw [hζ w (X n), hζX]
      refine hvan _ _ _ (T.deg_of_straight hs ?_ (Or.inl hw.2))
      rw [hXE]
      exact hw.1
    have grow : ∀ k : ℕ, ∃ w, P w ∧ k * (‖u‖ ^ 2 / 2) ≤ ‖ζ (w * X 0)‖ ^ 2 := by
      intro k
      induction k with
      | zero =>
        refine ⟨1, hP1, ?_⟩
        rw [Nat.cast_zero, zero_mul]
        positivity
      | succ k ih =>
        obtain ⟨w, hw, hk⟩ := ih
        obtain ⟨n, hn⟩ := exists_norm_sq_ge ρ hmix (ζ (w * X 0)) u hu (w * ι a)
        refine ⟨w * X n, hPX w hw n, ?_⟩
        rw [hζP _ (hPX w hw n) 0, hζP w hw n, ← hζP w hw 0]
        have e : w * X n = w * ι a * t ^ (n + 1) := (mul_assoc _ _ _).symm
        rw [e]
        push_cast
        linarith
    have hpos : 0 < ‖u‖ ^ 2 / 2 := by
      have := norm_pos_iff.2 hu
      positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + (‖m‖ + ‖m‖)) ^ 2 / (‖u‖ ^ 2 / 2))
    obtain ⟨w, -, hw⟩ := grow k
    have h1 := (div_lt_iff₀ hpos).1 hk
    have h2 : ‖ζ (w * X 0)‖ ^ 2 ≤ (C + (‖m‖ + ‖m‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hζC _) 2
    linarith
  have h1 : ∀ p q : A, F 1 (ι p) (ι q) = 0 := by
    intro p q
    have e : ι q = ι p * ι (p⁻¹ * q) := by rw [← map_mul, mul_inv_cancel_left]
    have h2 : ζ (ι p * ι (p⁻¹ * q)) =
        ζ (ι p) + ρ (ι p) (ζ (ι (p⁻¹ * q))) - F 1 (ι p) (ι p * ι (p⁻¹ * q)) := by
      change b 1 (ι p * ι (p⁻¹ * q)) - (m - ρ (ι p * ι (p⁻¹ * q)) m) =
        b 1 (ι p) - (m - ρ (ι p) m) + ρ (ι p) (b 1 (ι (p⁻¹ * q)) - (m - ρ (ι (p⁻¹ * q)) m)) - _
      rw [hβ, rho_mul ρ, map_sub, map_sub]
      abel
    rw [← e, key, key, key, map_zero, add_zero, zero_sub] at h2
    exact neg_eq_zero.1 h2.symm
  have h2 := hF.equiv (ι x) 1 (ι (x⁻¹ * y)) (ι (x⁻¹ * z))
  rw [h1, map_zero, mul_one, ← map_mul, ← map_mul, mul_inv_cancel_left, mul_inv_cancel_left] at h2
  exact h2

end TreeData

end BelegradekQuestion82

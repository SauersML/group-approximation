import Mathlib

/-!
# A bipartite graph with a large spectral gap: points and lines of an affine space

Let `F` be a finite field with `q` elements, `q` odd. The points of `F³` and the lines with a
direction `(1, 2T, T²)`, where `T` is in `F`, form a bipartite graph: a point is joined to the
lines that contain it. Each line of direction `(1, 2T, T²)` has exactly one point with first
coordinate `T`, so the lines are also numbered by `F³`, and the points of the line `y` are
`y + t • dir y.1`.

`AffineLines.gap`: if `2 q ≤ c²`, then the first positive eigenvalue of the normalized Laplace
operator of this graph is at least `1 - c / q`. For `q = 11` and `c = 5` this is `6 / 11 > 1 / 2`.

The proof uses no characters. The averages over the lines of the different directions are commuting
projections, and any three different directions are a basis of `F³`, so the product of three
different averages is the average over the whole space. Hence on functions with mean zero at most
two of the projections are nonzero at the same time, and their sum is at most `2`.
-/

open scoped BigOperators

namespace SmoothCAT

namespace AffineLines

section Projections

variable {X τ : Type*} [Fintype X] [Fintype τ] [DecidableEq τ]

theorem dotProduct_self_nonneg' (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)

/-- If the products of three different commuting projections vanish on `v`, then the sum of all
projections is at most `2` on `v`. -/
theorem sum_dotProduct_le (P : τ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (comm : ∀ s t v, P s (P t v) = P t (P s v)) (idem : ∀ t v, P t (P t v) = P t v)
    (symm : ∀ t v w, P t v ⬝ᵥ w = v ⬝ᵥ P t w) (v : X → ℝ)
    (triple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → P r (P s (P t v)) = 0) :
    ∑ t, P t v ⬝ᵥ v ≤ 2 * (v ⬝ᵥ v) := by
  obtain ⟨A, hA⟩ : ∃ A : (X → ℝ) →ₗ[ℝ] (X → ℝ), A = ∑ t, P t := ⟨_, rfl⟩
  have Aw : ∀ w, A w = ∑ t, P t w := fun w => by rw [hA, LinearMap.sum_apply]
  have As : ∀ w z, A w ⬝ᵥ z = w ⬝ᵥ A z := fun w z => by
    rw [Aw, Aw, sum_dotProduct, dotProduct_sum]
    exact Finset.sum_congr rfl fun t _ => symm t w z
  have two : ∀ s t, s ≠ t → A (P s (P t v)) = (2 : ℝ) • P s (P t v) := by
    intro s t hst
    have rest : ∑ r ∈ (Finset.univ.erase s).erase t, P r (P s (P t v)) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have h1 := Finset.mem_erase.1 hr
        have h2 := Finset.mem_erase.1 h1.2
        exact triple r s t h2.1 h1.1 hst
    rw [Aw, ← Finset.add_sum_erase Finset.univ (fun r => P r (P s (P t v))) (Finset.mem_univ s),
      ← Finset.add_sum_erase (Finset.univ.erase s) (fun r => P r (P s (P t v)))
        (Finset.mem_erase.2 ⟨hst.symm, Finset.mem_univ t⟩), rest, idem s, comm t s, idem t,
      add_zero, two_smul]
  have sq : A (A v) - A v = ∑ s, ∑ t ∈ Finset.univ.erase s, P s (P t v) := by
    rw [Aw (A v), Aw v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, ← Finset.add_sum_erase Finset.univ (fun t => P s (P t v)) (Finset.mem_univ s),
      idem, add_sub_cancel_left]
  have u2 : A (A (A v) - A v) = (2 : ℝ) • (A (A v) - A v) := by
    rw [sq, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t ht => two s t (Finset.ne_of_mem_erase ht).symm
  have cube : A (A (A v)) = (3 : ℝ) • A (A v) - (2 : ℝ) • A v := by
    rw [map_sub] at u2
    rw [sub_eq_iff_eq_add.1 u2]
    module
  have e2 : A (A v) ⬝ᵥ v = A v ⬝ᵥ A v := As (A v) v
  have e3 : A (A v) ⬝ᵥ A v = 3 * (A v ⬝ᵥ A v) - 2 * (A v ⬝ᵥ v) := by
    rw [← As (A (A v)) v, cube, sub_dotProduct, smul_dotProduct, smul_dotProduct, e2, smul_eq_mul,
      smul_eq_mul]
  have e4 : A (A v) ⬝ᵥ A (A v) = 3 * (A (A v) ⬝ᵥ A v) - 2 * (A v ⬝ᵥ A v) := by
    rw [← As (A (A v)) (A v), cube, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
  have q1 : ((2 : ℝ) • v - A v) ⬝ᵥ ((2 : ℝ) • v - A v) =
      4 * (v ⬝ᵥ v) - 4 * (A v ⬝ᵥ v) + A v ⬝ᵥ A v := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v (A v)]
    ring
  have q2 : ((2 : ℝ) • A v - A (A v)) ⬝ᵥ ((2 : ℝ) • A v - A (A v)) =
      4 * (A v ⬝ᵥ A v) - 4 * (A (A v) ⬝ᵥ A v) + A (A v) ⬝ᵥ A (A v) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A v) (A (A v))]
    ring
  have n1 := dotProduct_self_nonneg' ((2 : ℝ) • v - A v)
  have n2 := dotProduct_self_nonneg' ((2 : ℝ) • A v - A (A v))
  have goal : ∑ t, P t v ⬝ᵥ v = A v ⬝ᵥ v := by rw [Aw, sum_dotProduct]
  rw [goal]
  rw [q1] at n1
  rw [q2] at n2
  linarith

end Projections

variable {F : Type*} [Field F]

/-- The directions of the lines. -/
def dir (T : F) : F × F × F := (1, 2 * T, T ^ 2)

/-- Three different directions are linearly independent. -/
theorem dir_injective (h2 : (2 : F) ≠ 0) {R S T : F} (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (x : F × F × F) :
    Function.Injective fun p : F × F × F => x + p.1 • dir R + p.2.1 • dir S + p.2.2 • dir T := by
  intro p p' h
  have h1 := congrArg Prod.fst h
  have k2 := congrArg (fun z : F × F × F => z.2.1) h
  have h3 := congrArg (fun z : F × F × F => z.2.2) h
  simp only [dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    at h1 k2 h3
  have h2' : p.1 * R + p.2.1 * S + p.2.2 * T = p'.1 * R + p'.2.1 * S + p'.2.2 * T :=
    mul_left_cancel₀ h2 (by linear_combination k2)
  have e1 : p.1 = p'.1 := by
    have k : (p.1 - p'.1) * ((R - S) * (R - T)) = 0 := by
      linear_combination h3 - (S + T) * h2' + S * T * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right
      (mul_ne_zero (sub_ne_zero.2 hRS) (sub_ne_zero.2 hRT)))
  have e2 : p.2.1 = p'.2.1 := by
    have k : (p.2.1 - p'.2.1) * ((S - R) * (S - T)) = 0 := by
      linear_combination h3 - (R + T) * h2' + R * T * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right
      (mul_ne_zero (sub_ne_zero.2 hRS.symm) (sub_ne_zero.2 hST)))
  have e3 : p.2.2 = p'.2.2 := by
    have k : (p.2.2 - p'.2.2) * ((T - R) * (T - S)) = 0 := by
      linear_combination h3 - (R + S) * h2' + R * S * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right
      (mul_ne_zero (sub_ne_zero.2 hRT.symm) (sub_ne_zero.2 hST.symm)))
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem fst_add_smul_dir (y : F × F × F) (t T : F) : (y + t • dir T).1 = y.1 + t := by
  simp [dir]

/-- The points of the line `y` are `y + t • dir y.1`. For fixed `t` this is a bijection from lines
to points. -/
def shift (t : F) : F × F × F ≃ F × F × F where
  toFun y := y + t • dir y.1
  invFun x := x - t • dir (x.1 - t)
  left_inv y := by
    have k : (y + t • dir y.1).1 - t = y.1 := by rw [fst_add_smul_dir, add_sub_cancel_right]
    show y + t • dir y.1 - t • dir ((y + t • dir y.1).1 - t) = y
    rw [k, add_sub_cancel_right]
  right_inv x := by
    have k : (x - t • dir (x.1 - t)).1 = x.1 - t := by simp [dir]
    show x - t • dir (x.1 - t) + t • dir (x - t • dir (x.1 - t)).1 = x
    rw [k, sub_add_cancel]

theorem shift_apply (t : F) (y : F × F × F) : shift t y = y + t • dir y.1 := rfl

variable [Fintype F]

theorem card_ne_zero' : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem sum_shift (t : F) (G : F × F × F → ℝ) : ∑ y : F × F × F, G (y + t • dir y.1) = ∑ x, G x :=
  Equiv.sum_comp (shift t) G

/-- The average of `f` over the line through `x` of direction `dir T`. -/
noncomputable def avg (T : F) : (F × F × F → ℝ) →ₗ[ℝ] (F × F × F → ℝ) where
  toFun f x := (Fintype.card F : ℝ)⁻¹ * ∑ t : F, f (x + t • dir T)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem avg_apply (T : F) (f : F × F × F → ℝ) (x : F × F × F) :
    avg T f x = (Fintype.card F : ℝ)⁻¹ * ∑ t : F, f (x + t • dir T) := rfl

theorem avg_idem (T : F) (f : F × F × F → ℝ) : avg T (avg T f) = avg T f := by
  funext x
  have k : ∀ s : F, avg T f (x + s • dir T) = avg T f x := by
    intro s
    rw [avg_apply, avg_apply, ← Equiv.sum_comp (Equiv.addLeft s) fun t => f (x + t • dir T)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [Equiv.coe_addLeft, add_smul, add_assoc]
  rw [avg_apply, Finset.sum_congr rfl fun s _ => k s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ card_ne_zero', one_mul]

theorem avg_comm (S T : F) (f : F × F × F → ℝ) : avg S (avg T f) = avg T (avg S f) := by
  funext x
  simp only [avg_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_))
  rw [add_right_comm]

theorem avg_symm (T : F) (f g : F × F × F → ℝ) : avg T f ⬝ᵥ g = f ⬝ᵥ avg T g := by
  have l : avg T f ⬝ᵥ g =
      (Fintype.card F : ℝ)⁻¹ * ∑ t : F, ∑ x : F × F × F, f (x + t • dir T) * g x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg_apply, mul_assoc, Finset.sum_mul]
  have r : f ⬝ᵥ avg T g =
      (Fintype.card F : ℝ)⁻¹ * ∑ t : F, ∑ x : F × F × F, f x * g (x + t • dir T) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg_apply, ← Finset.mul_sum]
    ring
  rw [l, r]
  refine congrArg _ ?_
  calc ∑ t : F, ∑ x : F × F × F, f (x + t • dir T) * g x
      = ∑ t : F, ∑ x : F × F × F, f x * g (x + -t • dir T) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight (t • dir T)) fun x => f x * g (x + -t • dir T)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Equiv.coe_addRight, neg_smul, add_neg_cancel_right]
    _ = ∑ t : F, ∑ x : F × F × F, f x * g (x + t • dir T) :=
        Equiv.sum_comp (Equiv.neg F) fun t => ∑ x : F × F × F, f x * g (x + t • dir T)

theorem avg_triple (h2 : (2 : F) ≠ 0) {f : F × F × F → ℝ} (hf : ∑ x, f x = 0) (R S T : F)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T) : avg R (avg S (avg T f)) = 0 := by
  funext x
  have b := Finite.injective_iff_bijective.1 (dir_injective h2 hRS hRT hST x)
  have z : ∑ r : F, ∑ s : F, ∑ t : F, f (x + r • dir R + s • dir S + t • dir T) = 0 := by
    calc ∑ r : F, ∑ s : F, ∑ t : F, f (x + r • dir R + s • dir S + t • dir T)
        = ∑ p : F × F × F, f (x + p.1 • dir R + p.2.1 • dir S + p.2.2 • dir T) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ y, f y := b.sum_comp f
      _ = 0 := hf
  simp only [avg_apply, ← Finset.mul_sum, z, mul_zero, Pi.zero_apply]

/-- On functions with mean zero the sum of the averages is at most `2`. -/
theorem sum_avg_le [DecidableEq F] (h2 : (2 : F) ≠ 0) {f : F × F × F → ℝ} (hf : ∑ x, f x = 0) :
    ∑ T : F, avg T f ⬝ᵥ f ≤ 2 * (f ⬝ᵥ f) :=
  sum_dotProduct_le avg avg_comm avg_idem avg_symm f fun R S T => avg_triple h2 hf R S T

/-- The sum of `f` over the points of the line `y`. -/
def lineSum (f : F × F × F → ℝ) (y : F × F × F) : ℝ := ∑ t : F, f (y + t • dir y.1)

theorem sum_lineSum_sq (f : F × F × F → ℝ) :
    ∑ y, lineSum f y ^ 2 = Fintype.card F * ∑ T : F, avg T f ⬝ᵥ f := by
  have e : ∀ t : F, ∑ y : F × F × F, f (y + t • dir y.1) * lineSum f y =
      ∑ x : F × F × F, f x * ∑ u : F, f (x + u • dir (x.1 - t)) := by
    intro t
    rw [← Equiv.sum_comp (shift t) fun x => f x * ∑ u : F, f (x + u • dir (x.1 - t))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have k : (y + t • dir y.1).1 - t = y.1 := by rw [fst_add_smul_dir, add_sub_cancel_right]
    rw [shift_apply, k]
    refine congrArg _ ?_
    unfold lineSum
    rw [← Equiv.sum_comp (Equiv.addLeft t) fun s => f (y + s • dir y.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Equiv.coe_addLeft, add_smul, add_assoc]
  calc ∑ y, lineSum f y ^ 2
      = ∑ t : F, ∑ y : F × F × F, f (y + t • dir y.1) * lineSum f y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, sq]
        rfl
    _ = ∑ t : F, ∑ x : F × F × F, f x * ∑ u : F, f (x + u • dir (x.1 - t)) :=
        Finset.sum_congr rfl fun t _ => e t
    _ = ∑ x : F × F × F, ∑ t : F, f x * ∑ u : F, f (x + u • dir (x.1 - t)) := Finset.sum_comm
    _ = ∑ x : F × F × F, ∑ T : F, f x * ∑ u : F, f (x + u • dir T) :=
        Finset.sum_congr rfl fun x _ =>
          Equiv.sum_comp (Equiv.subLeft x.1) fun T => f x * ∑ u : F, f (x + u • dir T)
    _ = Fintype.card F * ∑ T : F, avg T f ⬝ᵥ f := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [avg_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ card_ne_zero', one_mul, mul_comm]

/-- **The spectral gap.** Let `f` be a function on the points and `g` a function on the lines, with
total sum `0`, and let `2 q ≤ c²`. Then `(q - c) (∑ f² + ∑ g²)` is at most the sum of
`(f(x) - g(y))²` over all pairs of a line `y` and a point `x` on it. Every point is on `q` lines and
every line has `q` points, so the first positive eigenvalue is at least `(q - c) / q`. -/
theorem gap [DecidableEq F] (h2 : (2 : F) ≠ 0) {c : ℝ} (hc : 0 < c)
    (hc2 : 2 * (Fintype.card F : ℝ) ≤ c ^ 2) (f g : F × F × F → ℝ)
    (h : ∑ x, f x + ∑ y, g y = 0) :
    (Fintype.card F - c) * (∑ x, f x ^ 2 + ∑ y, g y ^ 2) ≤
      ∑ y : F × F × F, ∑ t : F, (f (y + t • dir y.1) - g y) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (F × F × F) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  have N0 : 0 < N := by rw [hN]; exact Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ x, f x = N * m :=
    ⟨(∑ x, f x) / N, (mul_div_cancel₀ _ N0.ne').symm⟩
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : F × F × F → ℝ, ∀ x, f x = f₀ x + m := ⟨fun x => f x - m, fun x => by ring⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : F × F × F → ℝ, ∀ x, g x = g₀ x - m := ⟨fun x => g x + m, fun x => by ring⟩
  have const : ∀ a : ℝ, ∑ _x : F × F × F, a = N * a := fun a => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have sf : ∑ x, f₀ x = 0 := by
    have k : ∑ x, f x = ∑ x, f₀ x + N * m := by
      rw [← const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hf₀ x
    linarith
  have sg : ∑ x, g₀ x = 0 := by
    have k : ∑ x, g x = ∑ x, g₀ x - N * m := by
      rw [← const, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => hg₀ x
    linarith
  have ff : ∑ x, f x ^ 2 = ∑ x, f₀ x ^ 2 + N * m ^ 2 := by
    have k : ∑ x, f x ^ 2 = ∑ x, f₀ x ^ 2 + 2 * m * ∑ x, f₀ x + N * m ^ 2 := by
      rw [← const, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hf₀ x]; ring
    rw [k, sf]
    ring
  have gg : ∑ x, g x ^ 2 = ∑ x, g₀ x ^ 2 + N * m ^ 2 := by
    have k : ∑ x, g x ^ 2 = ∑ x, g₀ x ^ 2 - 2 * m * ∑ x, g₀ x + N * m ^ 2 := by
      rw [← const, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hg₀ x]; ring
    rw [k, sg]
    ring
  -- sums over the pairs of a line and a point on it
  have S1 : ∀ G : F × F × F → ℝ, ∑ y : F × F × F, ∑ t : F, G (y + t • dir y.1) = q * ∑ x, G x := by
    intro G
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => sum_shift t G, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hq]
  have S2 : ∀ G : F × F × F → ℝ, ∑ y : F × F × F, ∑ _t : F, G y = q * ∑ y, G y := by
    intro G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq]
  have S3 : ∑ y : F × F × F, ∑ t : F, 2 * (f₀ (y + t • dir y.1) * g₀ y) =
      2 * ∑ y, lineSum f₀ y * g₀ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have total : ∑ y : F × F × F, ∑ t : F, (f (y + t • dir y.1) - g y) ^ 2 =
      q * ∑ x, f₀ x ^ 2 + q * ∑ y, g₀ y ^ 2 + q * (N * (4 * m ^ 2)) -
        2 * ∑ y, lineSum f₀ y * g₀ y := by
    have ex : ∀ (y : F × F × F) (t : F), (f (y + t • dir y.1) - g y) ^ 2 =
        f₀ (y + t • dir y.1) ^ 2 + g₀ y ^ 2 + 4 * m ^ 2 - 2 * (f₀ (y + t • dir y.1) * g₀ y) +
          4 * m * f₀ (y + t • dir y.1) - 4 * m * g₀ y := by
      intro y t
      rw [hf₀, hg₀]
      ring
    have t1 := S1 fun x => f₀ x ^ 2
    have t2 := S2 fun y => g₀ y ^ 2
    have t3 := (S2 fun _ => 4 * m ^ 2).trans (congrArg (q * ·) (const (4 * m ^ 2)))
    have t4 := S1 fun x => 4 * m * f₀ x
    have t5 := S2 fun y => 4 * m * g₀ y
    rw [← Finset.mul_sum, sf] at t4
    rw [← Finset.mul_sum, sg] at t5
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ex y t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at t1 t2 t3 t4 t5 S3 ⊢
    rw [t1, t2, t3, t4, t5, S3]
    ring
  -- the mixed term
  have L : ∑ y, lineSum f₀ y ^ 2 ≤ c ^ 2 * ∑ x, f₀ x ^ 2 := by
    have k := sum_avg_le h2 sf
    have e : f₀ ⬝ᵥ f₀ = ∑ x, f₀ x ^ 2 := Finset.sum_congr rfl fun x _ => (sq (f₀ x)).symm
    rw [e] at k
    rw [sum_lineSum_sq, ← hq]
    rw [← hq] at hc2
    calc q * ∑ T : F, avg T f₀ ⬝ᵥ f₀ ≤ q * (2 * ∑ x, f₀ x ^ 2) := mul_le_mul_of_nonneg_left k q0
      _ = 2 * q * ∑ x, f₀ x ^ 2 := by ring
      _ ≤ c ^ 2 * ∑ x, f₀ x ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have mixed : 2 * ∑ y, lineSum f₀ y * g₀ y ≤ c * (∑ x, f₀ x ^ 2 + ∑ y, g₀ y ^ 2) := by
    have k : c * (2 * ∑ y, lineSum f₀ y * g₀ y) ≤
        ∑ y, lineSum f₀ y ^ 2 + c ^ 2 * ∑ y, g₀ y ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (lineSum f₀ y - c * g₀ y)]
    refine le_of_mul_le_mul_left (k.trans ?_) hc
    calc ∑ y, lineSum f₀ y ^ 2 + c ^ 2 * ∑ y, g₀ y ^ 2
        ≤ c ^ 2 * ∑ x, f₀ x ^ 2 + c ^ 2 * ∑ y, g₀ y ^ 2 := by linarith
      _ = c * (c * (∑ x, f₀ x ^ 2 + ∑ y, g₀ y ^ 2)) := by ring
  have p : 0 ≤ (2 * q + 2 * c) * (N * m ^ 2) :=
    mul_nonneg (by linarith) (mul_nonneg N0.le (sq_nonneg m))
  rw [total, ff, gg, ← hq]
  linarith

end AffineLines

end SmoothCAT

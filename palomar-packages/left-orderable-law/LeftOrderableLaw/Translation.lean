/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.Finiteness

/-!
# A finitely generated group with a two-sided preorder maps onto the integers

Let `K` be a finitely generated group with a total preorder that is invariant under multiplication
from both sides, and in which some element is strictly larger than `1`.  Then `K` maps onto the
integers (`exists_surjective_int`).  For orders this is classical: it follows from convex subgroups
and Hölder's theorem.  The proof here is direct.

* Some `f > 1` is an upper bound of finitely many generators and their inverses.  So every element
  lies below a power of `f` (`exists_cofinal`).
* Let `F x` be the largest integer `m` with `f ^ m ≤ x` (`Count`).  Then
  `F x + F y ≤ F (x * y) ≤ F x + F y + 2`.
* The numbers `F (a ^ n) / n` converge to a real number `φ a`, by Fekete's lemma.
* If `a * b ≤ b * a`, then `a ^ n * b ^ n ≤ (a * b) ^ n ≤ b ^ n * a ^ n`
  (`pow_mul_bounds_of_le`), and there is a similar statement if `b * a ≤ a * b`
  (`pow_mul_bounds_of_ge`).  So `F ((a * b) ^ n)` differs from `F (a ^ n) + F (b ^ n)` by at most
  `2`, and `φ (a * b) = φ a + φ b` (`exists_additive`).
* The image of `φ` is a finitely generated subgroup of the real numbers, and it is not `0`, because
  `φ f ≥ 1`.  So it is a free module over the integers, and a coordinate is the homomorphism that we
  want.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace LeftOrderableLaw

section Preorder

variable {K : Type*} [Group K] [Preorder K]

/-! ## Bounds and counting, for any total preorder -/

/-- Finitely many elements and their inverses have an upper bound `f ≥ 1`. -/
theorem exists_bound (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (T : Finset K) :
    ∃ f : K, 1 ≤ f ∧ ∀ x ∈ T, x ≤ f ∧ x⁻¹ ≤ f := by
  classical
  have hmax : ∀ x y : K, ∃ z, x ≤ z ∧ y ≤ z := fun x y ↦
    (htotal x y).elim (fun h ↦ ⟨y, h, le_rfl⟩) (fun h ↦ ⟨x, le_rfl, h⟩)
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨f, hf, hT⟩ := ih
    obtain ⟨g, hg1, hg2⟩ := hmax a a⁻¹
    obtain ⟨k, hk1, hk2⟩ := hmax f g
    refine ⟨k, hf.trans hk1, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]
      exact ⟨hg1.trans hk2, hg2.trans hk2⟩
    · exact ⟨(hT x h).1.trans hk1, (hT x h).2.trans hk1⟩

/-- The number `F x` is the largest integer `m` with `f ^ m ≤ x`. -/
structure Count (f : K) (F : K → ℤ) : Prop where
  /-- The power with exponent `F x` lies below `x`. -/
  le : ∀ x, f ^ F x ≤ x
  /-- No larger exponent has this property. -/
  greatest : ∀ (x : K) (m : ℤ), f ^ m ≤ x → m ≤ F x

theorem Count.mono {f : K} {F : K → ℤ} (H : Count f F) {x y : K} (h : x ≤ y) : F x ≤ F y :=
  H.greatest y (F x) ((H.le x).trans h)

theorem Count.le_succ {f : K} {F : K → ℤ} (H : Count f F)
    (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (x : K) : x ≤ f ^ (F x + 1) := by
  rcases htotal x (f ^ (F x + 1)) with h | h
  · exact h
  · have h1 := H.greatest x _ h
    omega

/-! From here on the preorder is invariant from both sides. -/

variable [MulLeftMono K] [MulRightMono K]

/-! ## Powers of a product -/

theorem mul_pow_le_pow_mul {x y : K} (h : x * y ≤ y * x) (n : ℕ) : x * y ^ n ≤ y ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x * y ^ (n + 1) = x * y ^ n * y := by rw [pow_succ, mul_assoc]
      _ ≤ y ^ n * x * y := mul_le_mul' ih le_rfl
      _ = y ^ n * (x * y) := mul_assoc _ _ _
      _ ≤ y ^ n * (y * x) := mul_le_mul' le_rfl h
      _ = y ^ (n + 1) * x := by rw [pow_succ, mul_assoc]

theorem pow_mul_le_mul_pow {x y : K} (h : x * y ≤ y * x) (n : ℕ) : x ^ n * y ≤ y * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
      _ ≤ x ^ n * (y * x) := mul_le_mul' le_rfl h
      _ = x ^ n * y * x := (mul_assoc _ _ _).symm
      _ ≤ y * x ^ n * x := mul_le_mul' ih le_rfl
      _ = y * x ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- If `a * b ≤ b * a`, the power `(a * b) ^ n` lies between `a ^ n * b ^ n` and `b ^ n * a ^ n`. -/
theorem pow_mul_bounds_of_le {a b : K} (h : a * b ≤ b * a) (n : ℕ) :
    a ^ n * b ^ n ≤ (a * b) ^ n ∧ (a * b) ^ n ≤ b ^ n * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · calc a ^ (n + 1) * b ^ (n + 1) = a ^ n * (a * b ^ n) * b := by
            rw [pow_succ a, pow_succ b]
            simp only [mul_assoc]
        _ ≤ a ^ n * (b ^ n * a) * b :=
            mul_le_mul' (mul_le_mul' le_rfl (mul_pow_le_pow_mul h n)) le_rfl
        _ = a ^ n * b ^ n * (a * b) := by simp only [mul_assoc]
        _ ≤ (a * b) ^ n * (a * b) := mul_le_mul' ih.1 le_rfl
        _ = (a * b) ^ (n + 1) := (pow_succ _ _).symm
    · calc (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := pow_succ _ _
        _ ≤ b ^ n * a ^ n * (a * b) := mul_le_mul' ih.2 le_rfl
        _ = b ^ n * (a ^ (n + 1) * b) := by
            rw [pow_succ a]
            simp only [mul_assoc]
        _ ≤ b ^ n * (b * a ^ (n + 1)) := mul_le_mul' le_rfl (pow_mul_le_mul_pow h (n + 1))
        _ = b ^ (n + 1) * a ^ (n + 1) := by rw [pow_succ b, mul_assoc]

/-- If `b * a ≤ a * b`, the power `(a * b) ^ n` lies between `b ^ n * a ^ n` and `a ^ n * b ^ n`. -/
theorem pow_mul_bounds_of_ge {a b : K} (h : b * a ≤ a * b) (n : ℕ) :
    b ^ n * a ^ n ≤ (a * b) ^ n ∧ (a * b) ^ n ≤ a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · calc b ^ (n + 1) * a ^ (n + 1) = b ^ n * (b * a ^ n) * a := by
            rw [pow_succ a, pow_succ b]
            simp only [mul_assoc]
        _ ≤ b ^ n * (a ^ n * b) * a :=
            mul_le_mul' (mul_le_mul' le_rfl (mul_pow_le_pow_mul h n)) le_rfl
        _ = b ^ n * a ^ n * (b * a) := by simp only [mul_assoc]
        _ ≤ (a * b) ^ n * (a * b) := mul_le_mul' ih.1 h
        _ = (a * b) ^ (n + 1) := (pow_succ _ _).symm
    · calc (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := pow_succ _ _
        _ ≤ a ^ n * b ^ n * (a * b) := mul_le_mul' ih.2 le_rfl
        _ = a ^ n * (b ^ n * a) * b := by simp only [mul_assoc]
        _ ≤ a ^ n * (a * b ^ n) * b :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_mul_le_mul_pow h n)) le_rfl
        _ = a ^ (n + 1) * b ^ (n + 1) := by
            rw [pow_succ a, pow_succ b]
            simp only [mul_assoc]

/-! ## Powers of one element -/

theorem zpow_le_zpow_of_one_le {f : K} (hf : 1 ≤ f) {m n : ℤ} (h : m ≤ n) : f ^ m ≤ f ^ n := by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  calc f ^ m = f ^ m * 1 := (mul_one _).symm
    _ ≤ f ^ m * f ^ k := mul_le_mul' le_rfl (one_le_pow_of_one_le hf k)
    _ = f ^ (m + k) := by rw [zpow_add, zpow_natCast]

theorem le_of_zpow_le_zpow {f : K} (hf : 1 < f) {m n : ℤ} (h : f ^ m ≤ f ^ n) : m ≤ n := by
  by_contra hlt
  have h1 : n + 1 ≤ m := by omega
  have h2 : f ^ (n + 1) ≤ f ^ n := (zpow_le_zpow_of_one_le hf.le h1).trans h
  have h3 : f ^ (-n) * f ^ (n + 1) ≤ f ^ (-n) * f ^ n := mul_le_mul' le_rfl h2
  rw [← zpow_add, ← zpow_add, neg_add_cancel_left, neg_add_cancel, zpow_one, zpow_zero] at h3
  exact lt_irrefl _ (hf.trans_le h3)

/-! ## An element whose powers are cofinal -/

/-- In a finitely generated group every element and its inverse lie below a power of one `f > 1`. -/
theorem exists_cofinal [Group.FG K] (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (hpos : ∃ g : K, 1 < g) :
    ∃ f : K, 1 < f ∧ ∀ x : K, ∃ n : ℕ, x ≤ f ^ n ∧ x⁻¹ ≤ f ^ n := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG K
  obtain ⟨g, hg⟩ := hpos
  obtain ⟨f, _, hT⟩ := exists_bound htotal (insert g S)
  refine ⟨f, hg.trans_le (hT g (Finset.mem_insert_self g S)).1, fun x ↦ ?_⟩
  have hx : x ∈ Subgroup.closure (S : Set K) := by
    rw [hS]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact hT y (Finset.mem_insert_of_mem hy)
  | one => exact ⟨0, by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨n, h1, h2⟩ := hy
    obtain ⟨m, h3, h4⟩ := hz
    refine ⟨n + m, ?_, ?_⟩
    · rw [pow_add]
      exact mul_le_mul' h1 h3
    · rw [mul_inv_rev, add_comm, pow_add]
      exact mul_le_mul' h4 h2
  | inv y _ hy =>
    obtain ⟨n, h1, h2⟩ := hy
    exact ⟨n, h2, by rwa [inv_inv]⟩

/-! ## Counting powers -/

theorem exists_count {f : K} (hf : 1 < f) (hcof : ∀ x : K, ∃ n : ℕ, x ≤ f ^ n ∧ x⁻¹ ≤ f ^ n) :
    ∃ F : K → ℤ, Count f F := by
  have h : ∀ x : K, ∃ m : ℤ, f ^ m ≤ x ∧ ∀ z : ℤ, f ^ z ≤ x → z ≤ m := by
    intro x
    obtain ⟨n, h1, h2⟩ := hcof x
    have hup : ∀ z : ℤ, f ^ z ≤ x → z ≤ n := fun z hz ↦ by
      refine le_of_zpow_le_zpow hf ?_
      rw [zpow_natCast]
      exact hz.trans h1
    have hlow : f ^ (-(n : ℤ)) ≤ x := by
      have h3 : f ^ (-(n : ℤ)) * x⁻¹ * x ≤ f ^ (-(n : ℤ)) * f ^ (n : ℤ) * x := by
        rw [zpow_natCast]
        exact mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl
      rwa [inv_mul_cancel_right, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h3
    exact Int.exists_greatest_of_bdd ⟨n, hup⟩ ⟨-(n : ℤ), hlow⟩
  choose F hF using h
  exact ⟨F, fun x ↦ (hF x).1, fun x ↦ (hF x).2⟩

namespace Count

variable {f : K} {F : K → ℤ}

theorem add_le (H : Count f F) (x y : K) : F x + F y ≤ F (x * y) := by
  refine H.greatest _ _ ?_
  rw [zpow_add]
  exact mul_le_mul' (H.le x) (H.le y)

theorem le_add (H : Count f F) (hf : 1 < f) (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (x y : K) :
    F (x * y) ≤ F x + F y + 2 := by
  refine le_of_zpow_le_zpow hf ((H.le (x * y)).trans ?_)
  calc x * y ≤ f ^ (F x + 1) * f ^ (F y + 1) :=
        mul_le_mul' (H.le_succ htotal x) (H.le_succ htotal y)
    _ = f ^ (F x + F y + 2) := by
        rw [← zpow_add]
        congr 1
        ring

/-- The function `F` is additive on the powers of `a` and `b`, up to `2`. -/
theorem pow_bounds (H : Count f F) (hf : 1 < f) (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (a b : K)
    (n : ℕ) : F (a ^ n) + F (b ^ n) ≤ F ((a * b) ^ n) ∧
      F ((a * b) ^ n) ≤ F (a ^ n) + F (b ^ n) + 2 := by
  have h1 := H.add_le (a ^ n) (b ^ n)
  have h2 := H.add_le (b ^ n) (a ^ n)
  have h3 := H.le_add hf htotal (a ^ n) (b ^ n)
  have h4 := H.le_add hf htotal (b ^ n) (a ^ n)
  rcases htotal (a * b) (b * a) with h | h
  · have h5 := H.mono (pow_mul_bounds_of_le h n).1
    have h6 := H.mono (pow_mul_bounds_of_le h n).2
    constructor <;> omega
  · have h5 := H.mono (pow_mul_bounds_of_ge h n).1
    have h6 := H.mono (pow_mul_bounds_of_ge h n).2
    constructor <;> omega

/-- The numbers `F (a ^ n) / n` converge. -/
theorem exists_limit (H : Count f F) (hf : 1 < f)
    (hcof : ∀ x : K, ∃ n : ℕ, x ≤ f ^ n ∧ x⁻¹ ≤ f ^ n) (a : K) :
    ∃ r : ℝ, Tendsto (fun n : ℕ ↦ (F (a ^ n) : ℝ) / n) atTop (𝓝 r) := by
  have hsub : Subadditive fun n : ℕ ↦ -(F (a ^ n) : ℝ) := by
    intro m n
    have h := H.add_le (a ^ m) (a ^ n)
    rw [← pow_add] at h
    have h' : (F (a ^ m) : ℝ) + (F (a ^ n) : ℝ) ≤ (F (a ^ (m + n)) : ℝ) := by exact_mod_cast h
    change -(F (a ^ (m + n)) : ℝ) ≤ -(F (a ^ m) : ℝ) + -(F (a ^ n) : ℝ)
    linarith
  obtain ⟨C, hC, _⟩ := hcof a
  have hle : ∀ n : ℕ, F (a ^ n) ≤ ((C * n : ℕ) : ℤ) := fun n ↦ by
    refine le_of_zpow_le_zpow hf ((H.le (a ^ n)).trans ?_)
    rw [zpow_natCast, pow_mul]
    exact pow_le_pow_left hC n
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ -(F (a ^ n) : ℝ) / n) := by
    refine ⟨-(C : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    change -(C : ℝ) ≤ -(F (a ^ n) : ℝ) / n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact neg_nonpos.2 (Nat.cast_nonneg C)
    · have hn : (0 : ℝ) < n := Nat.cast_pos.2 h0
      have h1 : (F (a ^ n) : ℝ) ≤ C * n := by exact_mod_cast hle n
      rw [le_div_iff₀ hn]
      linarith
  refine ⟨-hsub.lim, (hsub.tendsto_lim hbdd).neg.congr fun n ↦ ?_⟩
  ring

end Count

/-! ## The homomorphism -/

/-- A finitely generated group with a total two-sided preorder, not all of whose elements are
equivalent, has a homomorphism to the real numbers that is not zero. -/
theorem exists_additive [Group.FG K] (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (hpos : ∃ g : K, 1 < g) :
    ∃ φ : K → ℝ, (∀ a b, φ (a * b) = φ a + φ b) ∧ ∃ f, φ f ≠ 0 := by
  obtain ⟨f, hf, hcof⟩ := exists_cofinal htotal hpos
  obtain ⟨F, H⟩ := exists_count hf hcof
  choose φ hφ using H.exists_limit hf hcof
  refine ⟨φ, fun a b ↦ ?_, f, ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have hlow : Tendsto (fun n : ℕ ↦ (F (a ^ n) : ℝ) / n + (F (b ^ n) : ℝ) / n) atTop
        (𝓝 (φ a + φ b)) := (hφ a).add (hφ b)
    have hup : Tendsto (fun n : ℕ ↦ (F (a ^ n) : ℝ) / n + (F (b ^ n) : ℝ) / n + 2 / n) atTop
        (𝓝 (φ a + φ b)) := by
      have h := hlow.add h0
      rwa [add_zero] at h
    refine tendsto_nhds_unique (hφ (a * b))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n ↦ ?_) fun n ↦ ?_)
    · have h : (F (a ^ n) : ℝ) + (F (b ^ n) : ℝ) ≤ (F ((a * b) ^ n) : ℝ) := by
        exact_mod_cast (H.pow_bounds hf htotal a b n).1
      change (F (a ^ n) : ℝ) / n + (F (b ^ n) : ℝ) / n ≤ (F ((a * b) ^ n) : ℝ) / n
      rw [← add_div]
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
    · have h : (F ((a * b) ^ n) : ℝ) ≤ (F (a ^ n) : ℝ) + (F (b ^ n) : ℝ) + 2 := by
        exact_mod_cast (H.pow_bounds hf htotal a b n).2
      change (F ((a * b) ^ n) : ℝ) / n ≤ (F (a ^ n) : ℝ) / n + (F (b ^ n) : ℝ) / n + 2 / n
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  · have h1 : (1 : ℝ) ≤ φ f := by
      refine ge_of_tendsto (hφ f) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h2 : (n : ℤ) ≤ F (f ^ n) := H.greatest _ _ (zpow_natCast f n).le
      have h3 : (n : ℝ) ≤ (F (f ^ n) : ℝ) := by exact_mod_cast h2
      change (1 : ℝ) ≤ (F (f ^ n) : ℝ) / n
      rw [le_div_iff₀ hn', one_mul]
      exact h3
    exact (zero_lt_one.trans_le h1).ne'

end Preorder

/-- **A finitely generated group with a total preorder that is invariant from both sides, and with
an element strictly larger than `1`, maps onto the integers.** -/
theorem exists_surjective_int {K : Type*} [Group K] [Group.FG K] [Preorder K] [MulLeftMono K]
    [MulRightMono K] (htotal : ∀ a b : K, a ≤ b ∨ b ≤ a) (hpos : ∃ g : K, 1 < g) :
    ∃ φ : K →* Multiplicative ℤ, Function.Surjective φ := by
  obtain ⟨φ, hφ, f, hf⟩ := exists_additive htotal hpos
  let Φ : Additive K →+ ℝ :=
    AddMonoidHom.mk' (fun x ↦ φ (Additive.toMul x)) fun x y ↦
      hφ (Additive.toMul x) (Additive.toMul y)
  -- the image is a finitely generated subgroup of the real numbers, so it is free
  let ψ : Additive K →+ Φ.range := Φ.rangeRestrict
  have hψ : Function.Surjective ψ := Φ.rangeRestrict_surjective
  have hfg : AddGroup.FG Φ.range := AddGroup.fg_of_surjective hψ
  have hfin : Module.Finite ℤ Φ.range := Module.Finite.iff_addGroup_fg.2 hfg
  have hnt : Nontrivial Φ.range :=
    ⟨⟨⟨φ f, AddMonoidHom.mem_range.2 ⟨Additive.ofMul f, rfl⟩⟩, 0,
      fun h ↦ hf (congrArg (fun z : Φ.range ↦ (z : ℝ)) h)⟩⟩
  obtain ⟨_, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Φ.range)
  obtain ⟨i⟩ := b.index_nonempty
  -- a coordinate
  let c : Φ.range →ₗ[ℤ] ℤ := b.coord i
  have hc : c (b i) = 1 := by
    change b.repr (b i) i = 1
    rw [b.repr_self, Finsupp.single_eq_same]
  have hsmul : ∀ k : ℤ, c (k • b i) = k := fun k ↦
    (map_smul c k (b i)).trans (by rw [hc, smul_eq_mul, mul_one])
  have hmul : ∀ x y : K, c (ψ (Additive.ofMul (x * y))) =
      c (ψ (Additive.ofMul x)) + c (ψ (Additive.ofMul y)) := fun x y ↦ by
    rw [ofMul_mul, map_add, map_add]
  refine ⟨MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (c (ψ (Additive.ofMul x)))) fun x y ↦
    (congrArg Multiplicative.ofAdd (hmul x y)).trans (ofAdd_add _ _), fun m ↦ ?_⟩
  obtain ⟨x, hx⟩ := hψ (Multiplicative.toAdd m • b i)
  exact ⟨Additive.toMul x,
    congrArg Multiplicative.ofAdd ((congrArg c hx).trans (hsmul (Multiplicative.toAdd m)))⟩

end LeftOrderableLaw

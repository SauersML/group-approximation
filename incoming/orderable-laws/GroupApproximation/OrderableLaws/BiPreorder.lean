import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Int.LeastGreatest
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Total preorders that are invariant from both sides

Let `G` be a finitely generated group with a preorder that is total and invariant under multiplication from both sides.  If not all
elements are equivalent, then `G` has a homomorphism to `ℤ` that is not zero (`exists_hom_int`).

This is a form of Hölder's theorem.  Take `c` above all generators and their inverses, and let `e g` be the largest `k` with
`c ^ k ≤ g`.  Then `e` is additive up to a bounded error, and the limit of `e (g ^ n) / n` is a homomorphism to `ℝ`, because
`(g * h) ^ n` lies between `g ^ n * h ^ n` and `h ^ n * g ^ n`.
-/

namespace GroupApproximation.OrderableLaws

open Filter Topology

/-- A homomorphism from a finitely generated group to `ℝ` that is not zero gives one to `ℤ` that is not zero. -/
theorem exists_hom_int_of_real {G : Type*} [Group G] [Group.FG G] (ρ : G →* Multiplicative ℝ) {c : G} (hc : ρ c ≠ 1) :
    ∃ χ : G →* Multiplicative ℤ, χ ≠ 1 := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG G)
  let A : Submodule ℤ ℝ := Submodule.span ℤ ((fun g => Multiplicative.toAdd (ρ g)) '' S)
  have hA : ∀ g : G, Multiplicative.toAdd (ρ g) ∈ A := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | one => rw [map_one]; exact A.zero_mem
    | mul x y _ _ hx hy => rw [map_mul]; exact A.add_mem hx hy
    | inv x _ hx => rw [map_inv]; exact A.neg_mem hx
  haveI : Module.Finite ℤ A := Module.Finite.span_of_finite ℤ (hfin.image _)
  haveI : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ A
  have hne : (⟨Multiplicative.toAdd (ρ c), hA c⟩ : A) ≠ 0 := fun h => hc (by
    have h1 := congrArg Subtype.val h
    exact Multiplicative.toAdd.injective h1)
  obtain ⟨i, hi⟩ : ∃ i, b.repr ⟨Multiplicative.toAdd (ρ c), hA c⟩ i ≠ 0 := by
    by_contra hno
    apply hne
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun i => not_not.1 fun h => hno ⟨i, h⟩
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (b.repr ⟨Multiplicative.toAdd (ρ g), hA g⟩ i)) fun g h => ?_, fun h => ?_⟩
  · have h1 : (⟨Multiplicative.toAdd (ρ (g * h)), hA (g * h)⟩ : A)
        = ⟨Multiplicative.toAdd (ρ g), hA g⟩ + ⟨Multiplicative.toAdd (ρ h), hA h⟩ :=
      Subtype.ext (by rw [map_mul]; rfl)
    exact (congrArg (fun z : A => Multiplicative.ofAdd (b.repr z i)) h1).trans (by simp only [map_add, Finsupp.add_apply, ofAdd_add])
  · exact hi (Multiplicative.ofAdd.injective (DFunLike.congr_fun h c))

theorem mul_pow_succ_eq {G : Type*} [Group G] (a b : G) (n : ℕ) : (a * b) ^ (n + 1) = a * (b * a) ^ n * b := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, mul_one]
  | succ n ih => rw [pow_succ, ih, pow_succ (b * a) n]; simp only [mul_assoc]

/-- One element lies above finitely many given ones and their inverses. -/
theorem exists_upper {G : Type*} [Group G] [Preorder G] (htot : ∀ a b : G, a ≤ b ∨ b ≤ a) (s : Finset G) : ∃ c : G, 1 ≤ c ∧ ∀ x ∈ s, x ≤ c ∧ x⁻¹ ≤ c := by
  classical
  have hsup : ∀ a b : G, ∃ c, a ≤ c ∧ b ≤ c := fun a b => by
    rcases htot a b with h | h
    · exact ⟨b, h, le_rfl⟩
    · exact ⟨a, le_rfl, h⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y s _ ih =>
    obtain ⟨c, hc1, hc⟩ := ih
    obtain ⟨d, hd1, hd2⟩ := hsup y y⁻¹
    obtain ⟨c', h1, h2⟩ := hsup c d
    refine ⟨c', le_trans hc1 h1, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨le_trans hd1 h2, le_trans hd2 h2⟩
    · exact ⟨le_trans (hc x hx).1 h1, le_trans (hc x hx).2 h1⟩

variable {G : Type*} [Group G] [Preorder G] [MulLeftMono G] [MulRightMono G]

theorem mul_pow_le {a b : G} (h : b * a ≤ a * b) (n : ℕ) : (a * b) ^ n ≤ a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a * b) ^ (n + 1) = a * (b * a) ^ n * b := mul_pow_succ_eq a b n
      _ ≤ a * (a ^ n * b ^ n) * b := mul_le_mul' (mul_le_mul' le_rfl (le_trans (pow_le_pow_left' h n) ih)) le_rfl
      _ = a ^ (n + 1) * b ^ (n + 1) := by rw [pow_succ' a, pow_succ b]; simp only [mul_assoc]

theorem le_mul_pow {a b : G} (h : b * a ≤ a * b) (n : ℕ) : b ^ n * a ^ n ≤ (b * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * a ^ (n + 1) = b * (b ^ n * a ^ n) * a := by rw [pow_succ' b, pow_succ a]; simp only [mul_assoc]
      _ ≤ b * (a * b) ^ n * a := mul_le_mul' (mul_le_mul' le_rfl (le_trans ih (pow_le_pow_left' h n))) le_rfl
      _ = (b * a) ^ (n + 1) := (mul_pow_succ_eq b a n).symm

theorem one_le_pow_of {c : G} (hc : 1 ≤ c) (n : ℕ) : 1 ≤ c ^ n := by
  have h := pow_le_pow_left' hc n
  rwa [one_pow] at h

theorem zpow_mono_of {c : G} (hc : 1 ≤ c) {k l : ℤ} (h : k ≤ l) : c ^ k ≤ c ^ l := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  rw [zpow_add, zpow_natCast]
  exact le_mul_of_one_le_right' (one_le_pow_of hc n)

theorem le_of_zpow_le {c : G} (hc : 1 ≤ c) (hc' : ¬ c ≤ 1) {k l : ℤ} (h : c ^ k ≤ c ^ l) : k ≤ l := by
  by_contra hlt
  have h1 : c ^ (l + 1) ≤ c ^ l := le_trans (zpow_mono_of hc (by omega)) h
  have h2 : c ^ (-l) * c ^ (l + 1) ≤ c ^ (-l) * c ^ l := mul_le_mul' le_rfl h1
  rw [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, neg_add_cancel_left, zpow_one] at h2
  exact hc' h2

/-- Every element lies below a power of an element that lies above the generators and their inverses. -/
theorem exists_pow_bound {S : Set G} (hS : Subgroup.closure S = ⊤) {c : G} (hc : ∀ x ∈ S, x ≤ c ∧ x⁻¹ ≤ c) (g : G) :
    ∃ n : ℕ, g ≤ c ^ n ∧ g⁻¹ ≤ c ^ n := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact (hc x hx).1, by rw [pow_one]; exact (hc x hx).2⟩
  | one => exact ⟨0, by rw [pow_zero], by rw [pow_zero, inv_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, h1, h2⟩ := hx
    obtain ⟨m, h3, h4⟩ := hy
    refine ⟨n + m, ?_, ?_⟩
    · rw [pow_add]; exact mul_le_mul' h1 h3
    · rw [mul_inv_rev, add_comm, pow_add]; exact mul_le_mul' h4 h2
  | inv x _ hx =>
    obtain ⟨n, h1, h2⟩ := hx
    exact ⟨n, h2, by rw [inv_inv]; exact h1⟩

/-- The largest exponent `k` with `c ^ k ≤ g`, with its properties. -/
theorem exists_exponent (htot : ∀ a b : G, a ≤ b ∨ b ≤ a) {c : G} (hc : 1 ≤ c) (hc' : ¬ c ≤ 1)
    (hb : ∀ g : G, ∃ n : ℕ, g ≤ c ^ n ∧ g⁻¹ ≤ c ^ n) :
    ∃ e : G → ℤ, (∀ g h, g ≤ h → e g ≤ e h) ∧ (∀ g h, e g + e h ≤ e (g * h)) ∧ (∀ g h, e (g * h) ≤ e g + e h + 2) ∧
      ∀ k : ℤ, e (c ^ k) = k := by
  have h : ∀ g : G, ∃ k : ℤ, c ^ k ≤ g ∧ ∀ l : ℤ, c ^ l ≤ g → l ≤ k := by
    intro g
    obtain ⟨n, h1, h2⟩ := hb g
    refine Int.exists_greatest_of_bdd (P := fun k : ℤ => c ^ k ≤ g) ⟨n, fun k hk => ?_⟩ ⟨-n, ?_⟩
    · apply le_of_zpow_le hc hc'
      rw [zpow_natCast]
      exact le_trans hk h1
    · have h3 := mul_le_mul' (mul_le_mul' (le_refl g) h2) (le_refl (c ^ (-(n : ℤ))))
      rw [mul_inv_cancel, one_mul, mul_assoc, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at h3
      exact h3
  choose e he1 he2 using h
  have hup : ∀ g, g ≤ c ^ (e g + 1) := fun g => by
    rcases htot g (c ^ (e g + 1)) with h1 | h1
    · exact h1
    · have h2 := he2 g _ h1
      omega
  refine ⟨e, fun g h hgh => he2 h _ (le_trans (he1 g) hgh), fun g h => he2 _ _ ?_, fun g h => ?_, fun k => ?_⟩
  · rw [zpow_add]; exact mul_le_mul' (he1 g) (he1 h)
  · apply le_of_zpow_le hc hc'
    have h1 := le_trans (he1 (g * h)) (mul_le_mul' (hup g) (hup h))
    have h2 : e g + 1 + (e h + 1) = e g + e h + 2 := by ring
    rwa [← zpow_add, h2] at h1
  · exact le_antisymm (le_of_zpow_le hc hc' (he1 _)) (he2 _ _ le_rfl)

theorem tendsto_div_of_bounded {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, |u n| ≤ C) : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n)

/-- **A finitely generated group with a total preorder that is invariant from both sides and not trivial maps onto `ℤ`.** -/
theorem exists_hom_int [Group.FG G] (htot : ∀ a b : G, a ≤ b ∨ b ≤ a) (hne : ∃ g : G, ¬ g ≤ 1) :
    ∃ χ : G →* Multiplicative ℤ, χ ≠ 1 := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG G)
  obtain ⟨c, hc, hcS⟩ := exists_upper htot hfin.toFinset
  have hb := exists_pow_bound hS (c := c) fun x hx => hcS x (hfin.mem_toFinset.2 hx)
  have hc' : ¬ c ≤ 1 := by
    intro h
    obtain ⟨g, hg⟩ := hne
    obtain ⟨n, h1, _⟩ := hb g
    have h2 := pow_le_pow_left' h n
    rw [one_pow] at h2
    exact hg (le_trans h1 h2)
  obtain ⟨e, hmono, hsuper, hsub, hpow⟩ := exists_exponent htot hc hc' hb
  have he1 : e 1 = 0 := by
    have h := hpow 0
    rwa [zpow_zero] at h
  -- the limit of `e (g ^ n) / n`
  have hlim : ∀ g : G, ∃ r : ℝ, Tendsto (fun n : ℕ => (e (g ^ n) : ℝ) / n) atTop (𝓝 r) := by
    intro g
    have hs : Subadditive fun n : ℕ => -(e (g ^ n) : ℝ) := by
      intro m n
      have h := hsuper (g ^ m) (g ^ n)
      rw [← pow_add] at h
      have h' : (e (g ^ m) : ℝ) + e (g ^ n) ≤ e (g ^ (m + n)) := by exact_mod_cast h
      dsimp only
      linarith
    have hlin : ∀ n : ℕ, e (g ^ n) ≤ n * (|e g| + 2) := by
      intro n
      induction n with
      | zero => rw [pow_zero, he1]; simp
      | succ n ih =>
        have h := hsub (g ^ n) g
        rw [← pow_succ] at h
        have h2 := le_abs_self (e g)
        push_cast
        linarith
    have hbdd : BddBelow (Set.range fun n : ℕ => -(e (g ^ n) : ℝ) / n) := by
      refine ⟨-(|(e g : ℝ)| + 2), ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have h0 := abs_nonneg (e g : ℝ)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, div_zero]
        linarith
      · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have h : (e (g ^ n) : ℝ) ≤ n * (|(e g : ℝ)| + 2) := by exact_mod_cast hlin n
        rw [le_div_iff₀ hn']
        linarith
    refine ⟨-hs.lim, ?_⟩
    have h := (hs.tendsto_lim hbdd).neg
    refine h.congr fun n => ?_
    show -(-(e (g ^ n) : ℝ) / n) = (e (g ^ n) : ℝ) / n
    rw [neg_div, neg_neg]
  choose ρ hρ using hlim
  have hnear : ∀ (g h : G) (n : ℕ), |(e ((g * h) ^ n) : ℝ) - (e (g ^ n) + e (h ^ n))| ≤ 2 := by
    intro g h n
    have key : e (g ^ n) + e (h ^ n) ≤ e ((g * h) ^ n) ∧ e ((g * h) ^ n) ≤ e (g ^ n) + e (h ^ n) + 2 := by
      rcases htot (h * g) (g * h) with h1 | h1
      · have h2 := hsuper (h ^ n) (g ^ n)
        have h3 := hmono _ _ (le_trans (le_mul_pow h1 n) (pow_le_pow_left' h1 n))
        have h4 := hmono _ _ (mul_pow_le h1 n)
        have h5 := hsub (g ^ n) (h ^ n)
        omega
      · have h2 := hsuper (g ^ n) (h ^ n)
        have h3 := hmono _ _ (le_mul_pow h1 n)
        have h4 := hmono _ _ (le_trans (pow_le_pow_left' h1 n) (mul_pow_le h1 n))
        have h5 := hsub (h ^ n) (g ^ n)
        omega
    have k1 : (e (g ^ n) : ℝ) + e (h ^ n) ≤ e ((g * h) ^ n) := by exact_mod_cast key.1
    have k2 : (e ((g * h) ^ n) : ℝ) ≤ e (g ^ n) + e (h ^ n) + 2 := by exact_mod_cast key.2
    rw [abs_le]
    constructor <;> linarith
  have hadd : ∀ g h, ρ (g * h) = ρ g + ρ h := by
    intro g h
    have h1 := tendsto_div_of_bounded (hnear g h)
    have h2 := (hρ (g * h)).sub ((hρ g).add (hρ h))
    have h3 : ρ (g * h) - (ρ g + ρ h) = 0 := by
      refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
      simp only [sub_div, add_div]
    linarith
  have hρc : ρ c = 1 := by
    refine tendsto_nhds_unique (hρ c) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := hpow n
    rw [zpow_natCast] at h
    rw [h, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 hn.ne')]
  let R : G →* Multiplicative ℝ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (ρ g)) fun g h => by
    rw [hadd, ofAdd_add]
  refine exists_hom_int_of_real R (c := c) fun h => ?_
  have h1 : ρ c = 0 := Multiplicative.ofAdd.injective h
  rw [hρc] at h1
  exact one_ne_zero h1

end GroupApproximation.OrderableLaws

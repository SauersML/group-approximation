/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.ClosedPaths
public import FiniteRangeExclusion.Growth.Window.Unroll

/-!
# A uniform closed path near the site `0`

* `exists_mean`: let `E` be a bounded function of the heights in `[-L, L]` that vanishes if the height at
  `0` is larger than `D`, up or down.  The sum of `E` over all closed paths, divided by the number of
  shapes, converges as the ring grows, uniformly in `E`.  In the limit the steps are independent and fair.
* `card_heights_le`: there are at most `(2 D + 1) * shapes N` closed paths whose height at `0` is at most
  `D`, up or down.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

/-! ### What a front looks like near `0` -/

/-- The steps up between the sites `-L` and `L`. -/
noncomputable def upsIn (L : ℕ) (f : Front) : Finset ℤ :=
  (Ico (-(L : ℤ)) L).filter fun x ↦ f (x + 1) = f x + 1

/-- The height at `0` and the steps up near `0` determine the heights near `0`. -/
theorem eq_of_upsIn {L : ℕ} {f g : Front} (h0 : f 0 = g 0) (e : upsIn L f = upsIn L g) :
    ∀ x ∈ Icc (-(L : ℤ)) L, f x = g x := by
  have hs : ∀ x : ℤ, -(L : ℤ) ≤ x → x < L → f (x + 1) - f x = g (x + 1) - g x := by
    intro x h1 h2
    have a : x ∈ upsIn L f ↔ x ∈ upsIn L g := by rw [e]
    have b : ∀ f : Front, x ∈ upsIn L f ↔ f (x + 1) = f x + 1 := fun f ↦
      ⟨fun c ↦ (mem_filter.1 c).2, fun c ↦ mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, c⟩⟩
    have b1 := b f
    have b2 := b g
    have c1 := f.step x
    have c2 := g.step x
    by_cases a1 : x ∈ upsIn L f
    · have d1 := b1.1 a1
      have d2 := b2.1 (a.1 a1)
      omega
    · have d1 : ¬ f (x + 1) = f x + 1 := fun d ↦ a1 (b1.2 d)
      have d2 : ¬ g (x + 1) = g x + 1 := fun d ↦ a1 (a.2 (b2.2 d))
      omega
  have up : ∀ n : ℕ, n ≤ L → f (n : ℤ) = g (n : ℤ) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ h0
    | succ n ih =>
      intro hn
      have h1 := hs n (by omega) (by omega)
      have h2 := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      omega
  have down : ∀ n : ℕ, n ≤ L → f (-(n : ℤ)) = g (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, neg_zero]
      exact h0
    | succ n ih =>
      intro hn
      have h1 := hs (-((n + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have h2 := ih (by omega)
      have h3 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [h3] at h1
      omega
  intro x hx
  have hx' := mem_Icc.1 hx
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x
  · exact up n (by omega)
  · exact down n (by omega)

/-- The height at `0` and the steps up near `0`. -/
noncomputable def code (L : ℕ) (f : Front) : ℤ × Finset ℤ :=
  (f 0, upsIn L f)

open Classical in
/-- The value of `E` at the fronts with this code. -/
noncomputable def readOff (L : ℕ) (E : Front → ℝ) (c : ℤ × Finset ℤ) : ℝ :=
  if e : ∃ f : Front, code L f = c then E e.choose else 0

theorem readOff_code {L : ℕ} {E : Front → ℝ} (hE : Sees (Icc (-(L : ℤ)) L) E) (f : Front) :
    readOff L E (code L f) = E f := by
  have e : ∃ g : Front, code L g = code L f := ⟨f, rfl⟩
  have h1 : readOff L E (code L f) = E e.choose := dif_pos e
  rw [h1]
  exact hE _ _ (eq_of_upsIn (congrArg Prod.fst e.choose_spec) (congrArg Prod.snd e.choose_spec))

theorem abs_readOff_le {L : ℕ} {E : Front → ℝ} {B : ℝ} (h0 : 0 ≤ B) (hB : ∀ f, |E f| ≤ B)
    (c : ℤ × Finset ℤ) : |readOff L E c| ≤ B := by
  by_cases e : ∃ f : Front, code L f = c
  · have h1 : readOff L E c = E e.choose := dif_pos e
    rw [h1]
    exact hB _
  · have h1 : readOff L E c = 0 := dif_neg e
    rw [h1, abs_zero]
    exact h0

/-! ### The number of closed paths with a given code -/

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem unroll_zero (h : RingHeight N) : unroll h 0 = h.1 0 := by
  rw [unroll_apply, Int.cast_zero]

/-- The code of a closed path in terms of its steps on the ring. -/
theorem code_unroll_iff {L : ℕ} (hL : 2 * L ≤ N) {u : ℤ} {Q : Finset ℤ}
    (hQ : Q ⊆ Ico (-(L : ℤ)) L) (h : RingHeight N) :
    code L (unroll h) = (u, Q) ↔
      h.1 0 = u ∧ ups h ∩ (Ico (-(L : ℤ)) L).image (fun x : ℤ ↦ (x : ZMod N)) =
        Q.image fun x : ℤ ↦ (x : ZMod N) := by
  have m1 : ∀ x ∈ Ico (-(L : ℤ)) L, (x ∈ upsIn L (unroll h) ↔ (x : ZMod N) ∈ ups h) := by
    intro x hx
    have a1 : ((x + 1 : ℤ) : ZMod N) = (x : ZMod N) + 1 := by rw [Int.cast_add, Int.cast_one]
    have a2 : (h.1 ((x + 1 : ℤ) : ZMod N) = h.1 (x : ZMod N) + 1) = Loops.Up h.1 (x : ZMod N) :=
      congrArg (fun j ↦ h.1 j = h.1 (x : ZMod N) + 1) a1
    exact ⟨fun c ↦ mem_filter.2 ⟨mem_univ _, a2.mp (mem_filter.1 c).2⟩,
      fun c ↦ mem_filter.2 ⟨hx, a2.mpr (mem_filter.1 c).2⟩⟩
  have m2 : ups h ∩ (Ico (-(L : ℤ)) L).image (fun x : ℤ ↦ (x : ZMod N)) =
      (upsIn L (unroll h)).image fun x : ℤ ↦ (x : ZMod N) := by
    ext i
    rw [mem_inter]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 b
      exact mem_image.2 ⟨x, (m1 x hx).2 a, rfl⟩
    · intro b
      obtain ⟨x, hx, rfl⟩ := mem_image.1 b
      have hx' := (mem_filter.1 hx).1
      exact ⟨(m1 x hx').1 hx, mem_image.2 ⟨x, hx', rfl⟩⟩
  have m3 : ∀ Q₁ Q₂ : Finset ℤ, Q₁ ⊆ Ico (-(L : ℤ)) L → Q₂ ⊆ Ico (-(L : ℤ)) L →
      (Q₁.image fun x : ℤ ↦ (x : ZMod N)) = (Q₂.image fun x : ℤ ↦ (x : ZMod N)) → Q₁ ⊆ Q₂ := by
    intro Q₁ Q₂ h1 h2 e x hx
    have b : (x : ZMod N) ∈ Q₁.image fun x : ℤ ↦ (x : ZMod N) := mem_image.2 ⟨x, hx, rfl⟩
    rw [e] at b
    obtain ⟨y, hy, hxy⟩ := mem_image.1 b
    have h3 := mem_Ico.1 (h1 hx)
    have h4 := mem_Ico.1 (h2 hy)
    have h5 : y = x := (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 hxy
    rwa [← h5]
  have m4 : upsIn L (unroll h) ⊆ Ico (-(L : ℤ)) L := filter_subset _ _
  rw [m2]
  constructor
  · intro e
    have e1 : unroll h 0 = u := congrArg Prod.fst e
    have e2 : upsIn L (unroll h) = Q := congrArg Prod.snd e
    exact ⟨(unroll_zero h).symm.trans e1, by rw [e2]⟩
  · rintro ⟨e1, e2⟩
    exact Prod.ext ((unroll_zero h).trans e1)
      (Subset.antisymm (m3 _ _ m4 hQ e2) (m3 _ _ hQ m4 e2.symm))

theorem card_code {L M : ℕ} (hM : N = 2 * M) (hL : 2 * L ≤ M) {u : ℤ} (hu : Even u) {Q : Finset ℤ}
    (hQ : Q ⊆ Ico (-(L : ℤ)) L) :
    Nat.card {h : RingHeight N // code L (unroll h) = (u, Q)} =
      (2 * M - 2 * L).choose (M - #Q) := by
  have hL' : 2 * L ≤ N := by omega
  have inj : Set.InjOn (fun x : ℤ ↦ (x : ZMod N)) (Ico (-(L : ℤ)) L : Finset ℤ) := by
    intro a ha b hb e
    have h3 := mem_Ico.1 (mem_coe.1 ha)
    have h4 := mem_Ico.1 (mem_coe.1 hb)
    exact (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 e
  have c0 : #(Ico (-(L : ℤ)) L) = 2 * L := by
    rw [Int.card_Ico]
    omega
  have c1 : #((Ico (-(L : ℤ)) L).image fun x : ℤ ↦ (x : ZMod N)) = 2 * L := by
    rw [card_image_of_injOn inj, c0]
  have c2 : #(Q.image fun x : ℤ ↦ (x : ZMod N)) = #Q :=
    card_image_of_injOn (inj.mono (coe_subset.2 hQ))
  have c3 : #Q ≤ 2 * L := c0 ▸ card_le_card hQ
  have h1 := card_paths hu hM (image_subset_image (f := fun x : ℤ ↦ (x : ZMod N)) hQ)
    (by rw [c2]; omega)
  rw [c1, c2] at h1
  rw [Nat.card_congr (Equiv.subtypeEquivRight (code_unroll_iff hL' hQ)), h1, ← hM]

omit [NeZero N] in
/-- There is no closed path with an odd height at `0`. -/
theorem card_odd {u : ℤ} (hu : ¬ Even u) (p : RingHeight N → Prop) (hp : ∀ h, p h → h.1 0 = u) :
    Nat.card {h : RingHeight N // p h} = 0 :=
  Nat.card_eq_zero.2 (Or.inl ⟨fun h ↦ hu (hp h.1 h.2 ▸ h.1.2.1)⟩)

/-! ### The limit -/

/-- The share of the closed paths with a given code converges, uniformly in the code. -/
theorem exists_share (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → ∀ (u : ℤ) (Q : Finset ℤ),
      Q ⊆ Ico (-(L : ℤ)) L →
        |(shapes N)⁻¹ * (Nat.card {h : RingHeight N // code L (unroll h) = (u, Q)} : ℝ) -
          if Even u then (1 / 2) ^ (2 * L) else 0| ≤ δ := by
  have h1 : ∀ p : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, p ≤ 2 * L →
      |(((2 * M).choose M : ℕ) : ℝ)⁻¹ * (((2 * M - 2 * L).choose (M - p) : ℕ) : ℝ) -
        (1 / 2) ^ (2 * L)| ≤ δ := by
    intro p
    by_cases hp : p ≤ 2 * L
    · obtain ⟨M₀, h2⟩ := Metric.tendsto_atTop.1 (tendsto_ratio hp) δ hδ
      refine ⟨M₀, fun M hM _ ↦ ?_⟩
      have h3 := h2 M hM
      rw [Real.dist_eq] at h3
      exact h3.le
    · exact ⟨0, fun _ _ h2 ↦ absurd h2 hp⟩
  choose m hm using h1
  refine ⟨2 * max (2 * L) ((range (2 * L + 1)).sup m), fun N _ hN he u Q hQ ↦ ?_⟩
  obtain ⟨M, hM⟩ := he
  have hM' : N = 2 * M := by omega
  have h2 : max (2 * L) ((range (2 * L + 1)).sup m) ≤ M := by omega
  have h3 : 2 * L ≤ M := (le_max_left _ _).trans h2
  have h4 : #Q ≤ 2 * L := by
    have h5 := card_le_card hQ
    rw [Int.card_Ico] at h5
    omega
  by_cases hu : Even u
  · rw [if_pos hu, card_code hM' h3 hu hQ, shapes_eq hM', hM']
    exact hm (#Q) M ((le_sup (mem_range.2 (Nat.lt_succ_of_le h4))).trans
      ((le_max_right _ _).trans h2)) h4
  · have h5 : Nat.card {h : RingHeight N // code L (unroll h) = (u, Q)} = 0 :=
      card_odd hu _ fun h e ↦ (unroll_zero h).symm.trans (congrArg Prod.fst e)
    rw [if_neg hu, h5, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    exact hδ.le

theorem not_mem_heights {D : ℕ} {h : RingHeight N} (hh : h ∉ (finite_heights (N := N) D).toFinset) :
    (D : ℤ) < |unroll h 0| := by
  rw [unroll_zero]
  by_contra a
  exact hh ((finite_heights (N := N) D).mem_toFinset.2 (not_lt.1 a))

theorem mem_heights {D : ℕ} {h : RingHeight N} :
    h ∈ (finite_heights (N := N) D).toFinset ↔ |h.1 0| ≤ (D : ℤ) :=
  (finite_heights (N := N) D).mem_toFinset

/-- The sum over the closed paths, sorted by the code. -/
theorem tsum_eq_codes {L D : ℕ} {E : Front → ℝ} (hE : Sees (Icc (-(L : ℤ)) L) E)
    (hD : ∀ f : Front, (D : ℤ) < |f 0| → E f = 0) :
    ∑' h : RingHeight N, E (unroll h) =
      ∑ c ∈ Icc (-(D : ℤ)) D ×ˢ (Ico (-(L : ℤ)) L).powerset,
        (Nat.card {h : RingHeight N // code L (unroll h) = c} : ℝ) * readOff L E c := by
  have h0 : ∀ h ∉ (finite_heights (N := N) D).toFinset, E (unroll h) = 0 := fun h hh ↦
    hD _ (not_mem_heights hh)
  have maps : ∀ h ∈ (finite_heights (N := N) D).toFinset, code L (unroll h) ∈
      Icc (-(D : ℤ)) D ×ˢ (Ico (-(L : ℤ)) L).powerset := by
    intro h hh
    refine mem_product.2 ⟨mem_Icc.2 ?_, mem_powerset.2 (filter_subset _ _)⟩
    change -(D : ℤ) ≤ unroll h 0 ∧ unroll h 0 ≤ D
    rw [unroll_zero]
    exact abs_le.1 (mem_heights.1 hh)
  rw [tsum_eq_sum h0, sum_congr rfl fun h _ ↦ (readOff_code hE (unroll h)).symm,
    ← sum_fiberwise_of_maps_to' maps]
  refine sum_congr rfl fun c hc ↦ ?_
  have h1 : Nat.card {h : RingHeight N // code L (unroll h) = c} =
      #{h ∈ (finite_heights (N := N) D).toFinset | code L (unroll h) = c} := by
    refine Nat.subtype_card _ fun h ↦ ⟨fun a ↦ (mem_filter.1 a).2, fun a ↦ mem_filter.2 ⟨?_, a⟩⟩
    have h2 := mem_Icc.1 (mem_product.1 hc).1
    rw [← a] at h2
    have h3 : -(D : ℤ) ≤ unroll h 0 ∧ unroll h 0 ≤ D := h2
    rw [unroll_zero] at h3
    exact mem_heights.2 (abs_le.2 h3)
  rw [sum_const, nsmul_eq_mul, h1]

/-- The sum of `E` over all even heights at `0`, for independent fair steps near `0`.  Here `E` depends on the
heights in `[-L, L]` and vanishes if the height at `0` is larger than `D`, up or down. -/
noncomputable def limitMean (L D : ℕ) (E : Front → ℝ) : ℝ :=
  ∑ c ∈ Icc (-(D : ℤ)) D ×ˢ (Ico (-(L : ℤ)) L).powerset,
    (if Even c.1 then (1 / 2) ^ (2 * L) else 0) * readOff L E c

/-- **A uniform closed path near `0` converges as the ring grows**, uniformly in the function `E`. -/
theorem near_mean (L D : ℕ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → ∀ E : Front → ℝ,
      Sees (Icc (-(L : ℤ)) L) E → (∀ f, |E f| ≤ B) → (∀ f : Front, (D : ℤ) < |f 0| → E f = 0) →
        |(shapes N)⁻¹ * ∑' h : RingHeight N, E (unroll h) - limitMean L D E| ≤ ε := by
  obtain ⟨T, hT⟩ : ∃ T, T = Icc (-(D : ℤ)) D ×ˢ (Ico (-(L : ℤ)) L).powerset := ⟨_, rfl⟩
  have h0 : 0 < (#T : ℝ) * B + 1 := by positivity
  obtain ⟨N₀, h1⟩ := exists_share L (div_pos hε h0)
  refine ⟨N₀, fun N _ hN he E hE hb hD ↦ ?_⟩
  rw [limitMean, tsum_eq_codes hE hD, ← hT, mul_sum, ← sum_sub_distrib]
  have h2 : ∀ c ∈ T, |(shapes N)⁻¹ *
      ((Nat.card {h : RingHeight N // code L (unroll h) = c} : ℝ) * readOff L E c) -
        (if Even c.1 then (1 / 2) ^ (2 * L) else 0) * readOff L E c| ≤
          ε / ((#T : ℝ) * B + 1) * B := by
    intro c hc
    rw [hT] at hc
    have h3 := h1 N hN he c.1 c.2 (mem_powerset.1 (mem_product.1 hc).2)
    rw [← mul_assoc, ← sub_mul, abs_mul]
    exact mul_le_mul h3 (abs_readOff_le hB hb c) (abs_nonneg _) (div_pos hε h0).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have h4 : (#T : ℝ) * (ε / ((#T : ℝ) * B + 1) * B) = ε * ((#T : ℝ) * B) / ((#T : ℝ) * B + 1) := by
    ring
  rw [h4, div_le_iff₀ h0]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- The same without a name for the limit. -/
theorem exists_mean (L D : ℕ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (Λ : (Front → ℝ) → ℝ) (N₀ : ℕ), ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → ∀ E : Front → ℝ,
      Sees (Icc (-(L : ℤ)) L) E → (∀ f, |E f| ≤ B) → (∀ f : Front, (D : ℤ) < |f 0| → E f = 0) →
        |(shapes N)⁻¹ * ∑' h : RingHeight N, E (unroll h) - Λ E| ≤ ε := by
  obtain ⟨N₀, h⟩ := near_mean L D hB hε
  exact ⟨limitMean L D, N₀, h⟩

/-- **The number of closed paths of bounded height at `0`.** -/
theorem card_heights_le (he : Even N) (D : ℕ) :
    (#(finite_heights (N := N) D).toFinset : ℝ) ≤ (2 * D + 1) * shapes N := by
  obtain ⟨M, hM⟩ := he
  have hM' : N = 2 * M := by omega
  have maps : Set.MapsTo (fun h : RingHeight N ↦ h.1 0)
      ((finite_heights (N := N) D).toFinset : Set (RingHeight N)) (Icc (-(D : ℤ)) D : Finset ℤ) :=
    fun h hh ↦ mem_coe.2 (mem_Icc.2 (abs_le.1 (mem_heights.1 (mem_coe.1 hh))))
  have h1 : ∀ u ∈ Icc (-(D : ℤ)) D,
      #{h ∈ (finite_heights (N := N) D).toFinset | h.1 0 = u} ≤ N.choose M := by
    intro u hu
    have h2 : Nat.card {h : RingHeight N // h.1 0 = u} =
        #{h ∈ (finite_heights (N := N) D).toFinset | h.1 0 = u} := by
      refine Nat.subtype_card _ fun h ↦ ⟨fun a ↦ (mem_filter.1 a).2, fun a ↦ mem_filter.2 ⟨?_, a⟩⟩
      refine mem_heights.2 ?_
      rw [a]
      exact abs_le.2 (mem_Icc.1 hu)
    rw [← h2]
    by_cases hu' : Even u
    · exact (card_height hu' hM').le
    · rw [card_odd hu' _ fun _ e ↦ e]
      exact Nat.zero_le _
  have h3 : #(finite_heights (N := N) D).toFinset ≤ (2 * D + 1) * N.choose M := by
    rw [card_eq_sum_card_fiberwise maps]
    refine (sum_le_sum h1).trans ?_
    have h4 : #(Icc (-(D : ℤ)) D) = 2 * D + 1 := by
      rw [Int.card_Icc]
      omega
    rw [sum_const, h4, smul_eq_mul]
  rw [shapes_eq hM']
  exact_mod_cast h3

end FiniteRangeExclusion.Growth.Window

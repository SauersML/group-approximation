import GroupApproximation.Taut.Cusp.Deep

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The length of the elements that lead back to the fundamental domain

Let `Γ` be a discrete subgroup without torsion of a group of rank one with a `CuspFrame`, such that
the points without short elements lie over a compact set, and let `C` be compact. The points of
depth at most `t` are those of `C` and the points `b a(-s) k`, where `b` is a gate in `C`,
`0 ≤ s ≤ t` and `k ∈ K` (`layer`).

Let `ℓ` be a subadditive function on `Γ`, and fix `k₀` in `G`. If `x` has depth at most `t`, `x'`
has any depth, and `η x' = x k₀` with `η` in `Γ`, then `ℓ η ≤ M exp t`
(`IsTight.exists_length_le`).

Deep in the cusps `x` and `x'` belong to the same cusp, and `η` is nearly a translation of length
`exp t` along a horosphere through a gate. This horosphere lies over a compact set. So `η` is a
product of at most `C exp t` elements of a finite set. The estimate by `exp t` is the one that
R. Schwartz uses for the integrability of these lattices, in the appendix of Y. Shalom, Ann. of
Math. 152 (2000).
-/

open Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem Sparse.exists_le {Γ : Subgroup G} (hΓ : Sparse Γ) {J : Set G} (hJ : IsCompact J)
    (ℓ : G → ℝ) : ∃ M, 0 ≤ M ∧ ∀ γ ∈ Γ, γ ∈ J → ℓ γ ≤ M := by
  obtain ⟨M, h0, hM⟩ := exists_forall_le (hΓ J hJ) (φ := fun γ R => ℓ γ ≤ R)
    (fun _ _ _ h1 h2 => h2.trans h1) fun γ _ => ⟨ℓ γ, le_rfl⟩
  exact ⟨M, h0, fun γ h1 h2 => hM γ ⟨h1, h2⟩⟩

namespace CuspFrame

/-- The points of depth at most `t`. -/
def layer (F : CuspFrame G) (Γ : Subgroup G) (c : ℝ) (C : Set G) (t : ℝ) : Set G :=
  C ∪ {x | ∃ b ∈ C, F.IsGate Γ c b ∧ ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ k ∈ F.K, x = b * F.a (-s) * k}

variable {F : CuspFrame G} {Γ : Subgroup G}

theorem layer_mono {c : ℝ} {C : Set G} {t t' : ℝ} (h : t ≤ t') :
    F.layer Γ c C t ⊆ F.layer Γ c C t' := by
  rintro x (hx | ⟨b, hb, hg, s, h0, h1, k, hk, e⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, hb, hg, s, h0, h1.trans h, k, hk, e⟩

variable [IsTopologicalGroup G]

/-- The gates in a compact set form a compact set. -/
theorem isCompact_gates (hΓ : Sparse Γ) {C : Set G} (hC : IsCompact C) (c : ℝ) :
    IsCompact {b | b ∈ C ∧ F.IsGate Γ c b} := by
  have h1 := (hΓ.finite_near hC (F.isCompact_size c)).subset (Set.sdiff_subset (t := {1}))
  have h2 : {b | b ∈ C ∧ F.IsGate Γ c b} = ⋃ γ ∈ {γ | γ ∈ Γ ∧ ∃ y ∈ C, y⁻¹ * γ * y ∈
      {g | F.size g ≤ c}} \ {1}, C ∩ {b | b⁻¹ * γ * b ∈ (F.flat : Set G) ∩ {g | F.size g ≤ c}} := by
    ext b
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨hb, γ, k1, k2, k3, k4⟩
      exact ⟨γ, ⟨⟨k1, b, hb, k4⟩, k2⟩, hb, k3, k4⟩
    · rintro ⟨γ, ⟨⟨k1, -⟩, k2⟩, hb, k3, k4⟩
      exact ⟨hb, γ, k1, k2, k3, k4⟩
  rw [h2]
  refine h1.isCompact_biUnion fun γ _ => hC.inter_right ?_
  exact (F.isClosed_flat.inter (isClosed_le F.continuous_size continuous_const)).preimage
    ((continuous_inv.mul continuous_const).mul continuous_id)

theorem isCompact_layer (hΓ : Sparse Γ) {c : ℝ} {C : Set G} (hC : IsCompact C) (t : ℝ) :
    IsCompact (F.layer Γ c C t) := by
  have h1 : F.layer Γ c C t = C ∪ {b | b ∈ C ∧ F.IsGate Γ c b} * F.a '' Icc (-t) 0 * F.K := by
    refine congrArg (C ∪ ·) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨b, hb, hg, s, h0, h1, k, hk, rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul ⟨hb, hg⟩ (mem_image_of_mem F.a
        ⟨neg_le_neg h1, neg_nonpos.2 h0⟩)) hk
    · rintro ⟨_, ⟨b, ⟨hb, hg⟩, _, ⟨s, hs, rfl⟩, rfl⟩, k, hk, rfl⟩
      exact ⟨b, hb, hg, -s, neg_nonneg.2 hs.2, neg_le.1 hs.1, k, hk, by rw [neg_neg]⟩
  rw [h1]
  exact hC.union (((isCompact_gates hΓ hC c).mul (isCompact_Icc.image F.continuous_a)).mul
    F.isCompact_K)

/-- **Along a horosphere** the length grows at most linearly in the gauge. -/
theorem IsTight.exists_chain_le (h : F.IsTight Γ) {ℓ : G → ℝ}
    (hℓ : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ℓ (γ * δ) ≤ ℓ γ + ℓ δ) {C : Set G} (hC : IsCompact C) {c : ℝ}
    (hc : c ≤ F.ε) (hrot : F.Rotates c F.ε) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ b ∈ C, F.IsGate Γ c b → ∀ u ∈ F.flat, ∀ t, |t| ≤ R → ∀ b' ∈ C, ∀ η ∈ Γ,
      η * b' = b * u * F.a t → ℓ η ≤ M * (1 + F.gauge u) := by
  obtain ⟨H, hH, hHor⟩ := h.exists_horosphere hC hc F.isSize.pos le_rfl hrot
  obtain ⟨A, hA, hlist⟩ := F.exists_list
  obtain ⟨M₁, h0₁, hM₁⟩ := h.sparse.exists_le ((hH.mul (F.isCompact_ball 1)).mul hH.inv) ℓ
  obtain ⟨M₂, h0₂, hM₂⟩ := h.sparse.exists_le (hC.mul hH.inv) ℓ
  obtain ⟨M₃, h0₃, hM₃⟩ := h.sparse.exists_le
    ((hH.mul ((isCompact_Icc (a := -R) (b := R)).image F.continuous_a)).mul hC.inv) ℓ
  have h1mem : (1 : G) ∈ {u | u ∈ F.flat ∧ F.gauge u ≤ 1} :=
    ⟨F.flat.one_mem, F.gauge_one.trans_le zero_le_one⟩
  have key : ∀ b ∈ C, F.IsGate Γ c b → ∀ l : List G, (∀ v ∈ l, v ∈ F.flat ∧ F.gauge v ≤ 1) →
      ∀ u ∈ F.flat, ∀ δ₀ ∈ Γ, δ₀ * (b * u) ∈ H → ∀ δ ∈ Γ, δ * (b * (u * l.prod)) ∈ H →
        ℓ (δ₀ * δ⁻¹) ≤ M₁ * (1 + l.length) := by
    intro b hb hg l
    induction l with
    | nil =>
      intro _ u _ δ₀ hδ₀ h₀ δ hδ h₁
      rw [List.prod_nil, mul_one] at h₁
      rw [List.length_nil, Nat.cast_zero, add_zero, mul_one]
      refine hM₁ _ (Γ.mul_mem hδ₀ (Γ.inv_mem hδ)) ?_
      have e : δ₀ * δ⁻¹ = δ₀ * (b * u) * 1 * (δ * (b * u))⁻¹ := by group
      rw [e]
      exact Set.mul_mem_mul (Set.mul_mem_mul h₀ h1mem) (Set.inv_mem_inv.2 h₁)
    | cons v l ih =>
      intro hl u hu δ₀ hδ₀ h₀ δ hδ h₁
      have hv := hl v List.mem_cons_self
      have huv := F.flat.mul_mem hu hv.1
      obtain ⟨δ₁, hδ₁, h₂⟩ := hHor b hb hg (u * v) huv
      rw [List.prod_cons, ← mul_assoc u v] at h₁
      have h3 := ih (fun w hw => hl w (List.mem_cons_of_mem v hw)) (u * v) huv δ₁ hδ₁ h₂ δ hδ h₁
      have h4 : ℓ (δ₀ * δ₁⁻¹) ≤ M₁ := by
        refine hM₁ _ (Γ.mul_mem hδ₀ (Γ.inv_mem hδ₁)) ?_
        have e : δ₀ * δ₁⁻¹ = δ₀ * (b * u) * v * (δ₁ * (b * (u * v)))⁻¹ := by group
        rw [e]
        exact Set.mul_mem_mul (Set.mul_mem_mul h₀ hv) (Set.inv_mem_inv.2 h₂)
      have h5 := hℓ _ (Γ.mul_mem hδ₀ (Γ.inv_mem hδ₁)) _ (Γ.mul_mem hδ₁ (Γ.inv_mem hδ))
      have e : δ₀ * δ₁⁻¹ * (δ₁ * δ⁻¹) = δ₀ * δ⁻¹ := by group
      rw [e] at h5
      rw [List.length_cons]
      push_cast
      linarith
  refine ⟨M₁ * (1 + A) + M₂ + M₃, by positivity, fun b hb hg u hu t ht b' hb' η hη e => ?_⟩
  obtain ⟨l, hl, hl1, rfl⟩ := hlist u hu.1 hu.2
  obtain ⟨δ₀, hδ₀, h₀⟩ := hHor b hb hg 1 F.flat.one_mem
  obtain ⟨δ, hδ, h₁⟩ := hHor b hb hg l.prod hu
  have h2 := key b hb hg l hl1 1 F.flat.one_mem δ₀ hδ₀ h₀ δ hδ (by rwa [one_mul])
  have h3 : ℓ δ₀⁻¹ ≤ M₂ := by
    refine hM₂ _ (Γ.inv_mem hδ₀) ?_
    have e1 : δ₀⁻¹ = b * (δ₀ * (b * 1))⁻¹ := by group
    rw [e1]
    exact Set.mul_mem_mul hb (Set.inv_mem_inv.2 h₀)
  have h4 : ℓ (δ * η) ≤ M₃ := by
    refine hM₃ _ (Γ.mul_mem hδ hη) ?_
    have e1 : δ * η = δ * (b * l.prod) * F.a t * b'⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, e]
      group
    rw [e1]
    exact Set.mul_mem_mul (Set.mul_mem_mul h₁ (mem_image_of_mem F.a (abs_le.1 ht)))
      (Set.inv_mem_inv.2 hb')
  have h5 := hℓ _ (Γ.inv_mem hδ₀) _ (Γ.mul_mem hδ₀ (Γ.inv_mem hδ))
  have h6 := hℓ _ (Γ.mul_mem (Γ.inv_mem hδ₀) (Γ.mul_mem hδ₀ (Γ.inv_mem hδ))) _ (Γ.mul_mem hδ hη)
  have e2 : δ₀⁻¹ * (δ₀ * δ⁻¹) * (δ * η) = η := by group
  rw [e2] at h6
  have h7 := F.gauge_nonneg l.prod
  have h8 := mul_le_mul_of_nonneg_left hl h0₁
  have h9 : 0 ≤ (M₁ + M₂ + M₃) * F.gauge l.prod := by positivity
  linarith

/-- **The length of the elements that lead back to the fundamental domain.** -/
theorem IsTight.exists_length_le (h : F.IsTight Γ) {ℓ : G → ℝ}
    (hℓ : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ℓ (γ * δ) ≤ ℓ γ + ℓ δ) {C : Set G} (hC : IsCompact C) {c : ℝ}
    (hc : c ≤ F.ε) (hrot : F.Rotates c F.ε) (k₀ : G) :
    ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t → ∀ x ∈ F.layer Γ c C t, ∀ t', ∀ x' ∈ F.layer Γ c C t', ∀ η ∈ Γ,
      η * x' = x * k₀ → ℓ η ≤ M * Real.exp t := by
  obtain ⟨c₁, hc₁, hk₀⟩ := F.exists_size_conj_le (isCompact_singleton (x := k₀⁻¹)) F.isSize.pos
  obtain ⟨R, hR⟩ := exists_gauge_gate_le (F := F) c
  obtain ⟨s₁, h0₁, hs₁⟩ := F.exists_deep R (lt_min hc₁ F.isSize.pos)
  obtain ⟨E, hE, hsubE⟩ : ∃ E, IsCompact E ∧ F.layer Γ c C s₁ ⊆ E :=
    ⟨_, isCompact_layer h.sparse hC s₁, subset_rfl⟩
  obtain ⟨s₂, h0₂, hs₂⟩ := exists_depth_le (F := F) h.sparse h.wild
    ((hE.mul (isCompact_singleton (x := k₀))).union (hE.mul (isCompact_singleton (x := k₀⁻¹)))) c
  obtain ⟨E', hE', hsubE'⟩ : ∃ E, IsCompact E ∧ F.layer Γ c C (max s₁ s₂) ⊆ E :=
    ⟨_, isCompact_layer h.sparse hC _, subset_rfl⟩
  obtain ⟨M₁, h0M₁, hM₁⟩ := h.sparse.exists_le
    ((hE'.mul (isCompact_singleton (x := k₀))).mul hE'.inv) ℓ
  obtain ⟨T, hT⟩ := F.exists_lev_le ((F.isCompact_K.mul (isCompact_singleton (x := k₀))).mul
    F.isCompact_K.inv)
  obtain ⟨R₁, hR₁⟩ := F.exists_gauge_le _ (((F.isCompact_K.mul
    (isCompact_singleton (x := k₀))).mul F.isCompact_K.inv).mul
      ((isCompact_Icc (a := -T) (b := T)).image F.continuous_a))
  obtain ⟨R₂, -, hR₂⟩ := F.exists_lev_gate_le h.sparse h.wild hC c
  obtain ⟨M₂, h0M₂, hM₂⟩ := h.exists_chain_le hℓ hC hc hrot R₂
  refine ⟨M₁ + M₂ * (1 + max R₁ 0), by positivity, fun t ht x hx t' x' hx' η hη e => ?_⟩
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hpos : 0 ≤ M₂ * (1 + max R₁ 0) := by positivity
  -- if both points are not deep, there are only finitely many `η`
  have hfin : x ∈ E' → x' ∈ E' → ℓ η ≤ (M₁ + M₂ * (1 + max R₁ 0)) * Real.exp t := fun h1 h2 => by
    have h3 : ℓ η ≤ M₁ := by
      refine hM₁ η hη ?_
      have e1 : η = x * k₀ * x'⁻¹ := by rw [← e, mul_inv_cancel_right]
      rw [e1]
      exact Set.mul_mem_mul (Set.mul_mem_mul h1 rfl) (Set.inv_mem_inv.2 h2)
    refine h3.trans ((le_mul_of_one_le_right h0M₁ hexp).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos t).le
  have hE_E' : ∀ y ∈ F.layer Γ c C s₁, y ∈ E' := fun y hy =>
    hsubE' (layer_mono (le_max_left _ _) hy)
  by_cases hxs : x ∈ F.layer Γ c C s₁
  · refine hfin (hE_E' x hxs) ?_
    rcases hx' with h1 | ⟨b, hb, hg, s, h0, -, k, hk, e1⟩
    · exact hsubE' (Or.inl h1)
    · refine hsubE' (Or.inr ⟨b, hb, hg, s, h0, le_max_of_le_right (hs₂ b hg s k hk η hη ?_), k, hk,
        e1⟩)
      rw [← e1, e]
      exact Or.inl (Set.mul_mem_mul (hsubE hxs) rfl)
  by_cases hxs' : x' ∈ F.layer Γ c C s₁
  · refine hfin ?_ (hE_E' x' hxs')
    rcases hx with h1 | ⟨b, hb, hg, s, h0, -, k, hk, e1⟩
    · exact hsubE' (Or.inl h1)
    · refine hsubE' (Or.inr ⟨b, hb, hg, s, h0, le_max_of_le_right
        (hs₂ b hg s k hk η⁻¹ (Γ.inv_mem hη) ?_), k, hk, e1⟩)
      have e2 : η⁻¹ * x = x' * k₀⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]
      rw [← e1, e2]
      exact Or.inr (Set.mul_mem_mul (hsubE hxs') rfl)
  -- both points are deep
  rcases hx with h1 | ⟨b, hb, hg, s, h0, hst, k, hk, e1⟩
  · exact absurd (Or.inl h1) hxs
  rcases hx' with h1 | ⟨b', hb', hg', s', h0', -, k', hk', e1'⟩
  · exact absurd (Or.inl h1) hxs'
  have hs : s₁ ≤ s := by
    by_contra h1
    exact hxs (Or.inr ⟨b, hb, hg, s, h0, (not_le.1 h1).le, k, hk, e1⟩)
  have hs' : s₁ ≤ s' := by
    by_contra h1
    exact hxs' (Or.inr ⟨b', hb', hg', s', h0', (not_le.1 h1).le, k', hk', e1'⟩)
  obtain ⟨γ, hγ, hγ1, hf, hsz⟩ := hg.exists_short h.wild hR hs₁ hs hk
  obtain ⟨γ', hγ', hγ1', hf', hsz'⟩ := hg'.exists_short h.wild hR hs₁ hs' hk'
  rw [← e1] at hsz
  rw [← e1'] at hsz'
  have hp : b⁻¹ * (η * b') ∈ F.P := by
    refine h.mem_P_of_short (x := x) hγ hγ1 hf (hsz.trans_le (min_le_right _ _)).le
      (γ' := η * γ' * η⁻¹) (Γ.mul_mem (Γ.mul_mem hη hγ') (Γ.inv_mem hη)) (fun h1 => hγ1' ?_) ?_ ?_
    · rwa [mul_inv_eq_one, mul_eq_left] at h1
    · have e2 : (η * b')⁻¹ * (η * γ' * η⁻¹) * (η * b') = b'⁻¹ * γ' * b' := by group
      rwa [e2]
    · have e2 : x⁻¹ * (η * γ' * η⁻¹) * x = (k₀⁻¹)⁻¹ * (x'⁻¹ * γ' * x') * k₀⁻¹ := by
        have e3 : x = η * x' * k₀⁻¹ := by rw [e, mul_inv_cancel_right]
        rw [e3]
        group
      rw [e2]
      exact hk₀ _ (hsz'.trans_le (min_le_left _ _)).le _ rfl
  have hlev := hR₂ b hb hg b' hb' hg' η hη (by rwa [mul_assoc])
  rw [mul_assoc] at hlev
  -- `p` is a translation along the horosphere, up to a bounded change of the level
  obtain ⟨p, hpdef⟩ : ∃ p, p = b⁻¹ * (η * b') := ⟨_, rfl⟩
  rw [← hpdef] at hp hlev
  obtain ⟨m, hm⟩ : ∃ m, m = k * k₀ * k'⁻¹ := ⟨_, rfl⟩
  have hpm : p = F.a (-s) * m * F.a s' := by
    have e2 : η * (b' * F.a (-s') * k') = b * F.a (-s) * k * k₀ := by rw [← e1', e, e1]
    have e3 : η * b' = b * F.a (-s) * k * k₀ * k'⁻¹ * F.a s' := by
      rw [← e2, F.a_neg]
      group
    rw [hpdef, e3, hm]
    group
  have hmp : m = F.a s * p * F.a (-s') := by
    rw [hpm, F.a_neg, F.a_neg]
    group
  have hmP : m ∈ F.P := hmp ▸ F.P.mul_mem (F.P.mul_mem (F.a_mem s) hp) (F.a_mem _)
  have hmJ : m ∈ F.K * {k₀} * F.K⁻¹ :=
    hm ▸ Set.mul_mem_mul (Set.mul_mem_mul hk rfl) (Set.inv_mem_inv.2 hk')
  have hmT := abs_le.1 (hT m hmJ hmP)
  have hm₀ := F.mul_a_mem_flat hmP
  have hmg := hR₁ _ (Set.mul_mem_mul hmJ (mem_image_of_mem F.a
    (show -F.lev m ∈ Icc (-T) T from ⟨neg_le_neg hmT.2, by linarith [hmT.1]⟩))) hm₀.1 hm₀.2
  have hlp : F.lev p = -s + F.lev m + s' := by
    rw [hpm, F.lev_mul _ (F.P.mul_mem (F.a_mem _) hmP) _ (F.a_mem _), F.lev_mul _ (F.a_mem _) _ hmP,
      F.lev_a, F.lev_a]
  have hu : F.a (-s) * (m * F.a (-F.lev m)) * F.a s = p * F.a (-F.lev p) := by
    have e2 : F.a (-F.lev p) = F.a (-s') * (F.a (-F.lev m) * F.a s) := by
      rw [← F.a_add, ← F.a_add, hlp]
      congr 1
      ring
    rw [e2, hpm, F.a_neg s']
    group
  have hgu := F.gauge_conj _ hm₀.1 hm₀.2 (-s)
  rw [neg_neg, hu] at hgu
  have h2 := hM₂ b hb hg _ (F.mul_a_mem_flat hp) (F.lev p) hlev b' hb' η hη (by
    have e2 : b * (p * F.a (-F.lev p)) * F.a (F.lev p) = b * p := by
      rw [mul_assoc, mul_assoc p, F.a_neg_mul, mul_one]
    rw [e2, hpdef, mul_inv_cancel_left])
  rw [hgu] at h2
  have h3 : Real.exp s * F.gauge (m * F.a (-F.lev m)) ≤ Real.exp t * max R₁ 0 :=
    mul_le_mul (Real.exp_le_exp.2 hst) (hmg.trans (le_max_left _ _)) (F.gauge_nonneg _)
      (Real.exp_pos t).le
  refine h2.trans ((mul_le_mul_of_nonneg_left (add_le_add hexp h3) h0M₂).trans ?_)
  have h4 : 0 ≤ M₁ * Real.exp t := mul_nonneg h0M₁ (Real.exp_pos t).le
  linarith

end CuspFrame

end GroupApproximation.Taut.Cusp

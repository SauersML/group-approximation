import GroupApproximation.Taut.Cusp.Level
import Mathlib.Data.Set.Countable

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The quotient is a compact set and finitely many cusps

Let `Γ` be a discrete subgroup without torsion of a group of rank one with a `CuspFrame`, such that
the points without short elements lie over a compact set (`IsTight`; for lattices this is the file
`Thick`). Then every `x` in `G` is, modulo `Γ`, in a compact set or of the form `b a(-s) k`, where
`b` is a gate in the compact set, `s ≥ 0` and `k ∈ K` (`exists_cover`). And the horospheres through
the gates of a compact set lie over a compact set (`exists_horosphere`).

These are well-known facts on lattices in groups of rank one, due to H. Garland and
M. S. Raghunathan (1970).
-/

open Filter Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp.CuspFrame

variable {G : Type*} [Group G] [TopologicalSpace G] (F : CuspFrame G)

/-- `Γ` is discrete and without torsion, and the points without short elements lie over a compact
set. -/
structure IsTight (Γ : Subgroup G) : Prop where
  sparse : Sparse Γ
  wild : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ
  thick : ∀ c, 0 < c → ∃ C, IsCompact C ∧
    ∀ g, IsThick Γ {x | F.size x < c} g → ∃ γ ∈ Γ, γ * g ∈ C

variable {F} [IsTopologicalGroup G] {Γ : Subgroup G}

/-- From a gate the way out leads to a gate in the compact set. -/
theorem IsTight.exists_exit_flat (h : F.IsTight Γ) {c : ℝ} (hcε : c ≤ F.ε) {C : Set G}
    (hC : ∀ g, IsThick Γ {x | F.size x < c} g → ∃ γ ∈ Γ, γ * g ∈ C) {z : G}
    (hz : F.IsGate Γ c z) :
    ∃ s, 0 ≤ s ∧ ∃ δ ∈ Γ, δ * (z * F.a s) ∈ C ∧ F.IsGate Γ c (δ * (z * F.a s)) := by
  obtain ⟨γ₀, h₀, h₁, h₂, h₃⟩ := hz
  have hflat : ∀ γ ∈ Γ, z⁻¹ * γ * z ∈ F.P → z⁻¹ * γ * z ∈ F.flat := fun γ hγ hP =>
    F.flat_of_flat h.sparse h₀ (h.wild γ₀ h₀ h₁) h₂ hγ hP
  obtain ⟨s, hs, hthick, γ₁, k₁, k₂, k₃, k₄⟩ := F.exists_exit h.sparse h.wild hcε h₀ h₁ h₂.1 h₃
    fun γ hγ hγ1 hP => F.tendsto_size_of_flat (hflat γ hγ hP) ((h.wild γ hγ hγ1).conj z)
  obtain ⟨δ, hδ, hδC⟩ := hC _ hthick
  refine ⟨s, hs, δ, hδ, hδC, IsGate.smul hδ ⟨γ₁, k₁, k₂, ?_, k₄⟩⟩
  have h4 := F.conj_a_mem_flat (hflat γ₁ k₁ (F.conj_mul_a_mem.1 k₃)) (-s)
  rw [neg_neg] at h4
  rwa [F.conj_mul_a]

/-- **Along an element with an axis** the points stay over a compact set. -/
theorem IsTight.exists_compact_axis (h : F.IsTight Γ) {C : Set G} (hC : IsCompact C) (c : ℝ) :
    ∃ C', IsCompact C' ∧ ∀ b ∈ C, ∀ γ ∈ Γ, b⁻¹ * γ * b ∈ F.P → F.size (b⁻¹ * γ * b) ≤ c →
      F.lev (b⁻¹ * γ * b) ≠ 0 → ∀ s, 0 ≤ s → ∃ δ ∈ Γ, δ * (b * F.a (-s)) ∈ C' := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set G, Q = {g | F.size g ≤ c} ∪ {g | F.size g ≤ c}⁻¹ := ⟨_, rfl⟩
  have hQc : IsCompact Q := hQ ▸ (F.isCompact_size c).union (F.isCompact_size c).inv
  obtain ⟨T, hT⟩ := F.exists_lev_le hQc
  obtain ⟨R, hR⟩ := F.exists_gauge_le _
    (hQc.mul ((isCompact_Icc (a := -T) (b := T)).image F.continuous_a))
  obtain ⟨R₀, hR₀, hlow⟩ := exists_forall_le (h.sparse.finite_near hC (F.isCompact_size c))
    (φ := fun γ R => ∀ b ∈ C, b⁻¹ * γ * b ∈ F.P → F.lev (b⁻¹ * γ * b) ≠ 0 →
      1 ≤ R * |F.lev (b⁻¹ * γ * b)|)
    (fun γ R R' hRR h1 b hb hP hl => (h1 b hb hP hl).trans
      (mul_le_mul_of_nonneg_right hRR (abs_nonneg _))) (by
    intro γ hγ
    by_cases hex : ∃ b ∈ C, b⁻¹ * γ * b ∈ F.P ∧ F.lev (b⁻¹ * γ * b) ≠ 0
    · obtain ⟨b₀, hb₀, hP₀, hl₀⟩ := hex
      have hγ1 : γ ≠ 1 := fun h1 => hl₀ (by rw [h1, mul_one, inv_mul_cancel, F.lev_one])
      have hcont : Continuous fun b : G => b⁻¹ * γ * b :=
        (continuous_inv.mul continuous_const).mul continuous_id
      obtain ⟨b₁, ⟨hb₁, hP₁⟩, hmin⟩ := (hC.inter_right
        (F.isClosed_P.preimage hcont)).exists_isMinOn ⟨b₀, hb₀, hP₀⟩
          (f := fun b => |F.lev (b⁻¹ * γ * b)|)
          ((F.continuousOn_lev.comp hcont.continuousOn fun b hb => hb.2).abs)
      have hP₁' : b₁⁻¹ * γ * b₁ ∈ F.P := hP₁
      have hpos : 0 < |F.lev (b₁⁻¹ * γ * b₁)| := by
        refine abs_pos.2 fun h1 => hl₀ ?_
        have h2 := F.mem_P_of_flat (h.wild γ hγ.1 hγ1) ⟨hP₁', h1⟩ hP₀
        have e : b₀⁻¹ * γ * b₀ = (b₁⁻¹ * b₀)⁻¹ * (b₁⁻¹ * γ * b₁) * (b₁⁻¹ * b₀) := by group
        rw [e, F.lev_conj h2 hP₁', h1]
      refine ⟨|F.lev (b₁⁻¹ * γ * b₁)|⁻¹, fun b hb hP _ => ?_⟩
      have h3 : |F.lev (b₁⁻¹ * γ * b₁)| ≤ |F.lev (b⁻¹ * γ * b)| := hmin ⟨hb, hP⟩
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at h4
    · exact ⟨0, fun b hb hP hl => absurd ⟨b, hb, hP, hl⟩ hex⟩)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 1 / (R₀ + 1) := ⟨_, rfl⟩
  have hR₁ : 0 < R₀ + 1 := by linarith
  have ht₀pos : 0 < t₀ := ht₀ ▸ one_div_pos.2 hR₁
  refine ⟨C * {u | u ∈ F.flat ∧ F.gauge u ≤ R / (1 - Real.exp (-t₀))} * F.a '' Icc 0 T,
    (hC.mul (F.isCompact_ball _)).mul (isCompact_Icc.image F.continuous_a), ?_⟩
  have key : ∀ b ∈ C, ∀ γ ∈ Γ, b⁻¹ * γ * b ∈ F.P → b⁻¹ * γ * b ∈ Q → t₀ ≤ F.lev (b⁻¹ * γ * b) →
      ∀ s, 0 ≤ s → ∃ δ ∈ Γ, δ * (b * F.a (-s)) ∈
        C * {u | u ∈ F.flat ∧ F.gauge u ≤ R / (1 - Real.exp (-t₀))} * F.a '' Icc 0 T := by
    intro b hb γ hγ hP hbQ ht s hs
    have h1 := abs_le.1 (hT _ hbQ hP)
    have h2 := F.mul_a_mem_flat hP
    have h3 := hR _ (Set.mul_mem_mul hbQ (mem_image_of_mem F.a
      (show -F.lev (b⁻¹ * γ * b) ∈ Icc (-T) T from ⟨neg_le_neg h1.2, by linarith [h1.1]⟩)))
      h2.1 h2.2
    obtain ⟨j, u, hu, t, htT, e⟩ := F.exists_pow_mem ht₀pos hP ht h1.2 h3 hs
    refine ⟨γ ^ j, Γ.pow_mem hγ j, ?_⟩
    have h4 := conj_zpow' b γ (j : ℤ)
    rw [zpow_natCast, zpow_natCast] at h4
    have e2 : γ ^ j * (b * F.a (-s)) = b * u * F.a t := by
      rw [mul_assoc b u, ← e, h4]
      group
    rw [e2]
    exact Set.mul_mem_mul (Set.mul_mem_mul hb hu) (mem_image_of_mem F.a htT)
  intro b hb γ hγ hP hsz hl s hs
  have h1 := hlow γ ⟨hγ, b, hb, hsz⟩ b hb hP hl
  have h2 : t₀ ≤ |F.lev (b⁻¹ * γ * b)| := by
    rw [ht₀, div_le_iff₀ hR₁]
    linarith [abs_nonneg (F.lev (b⁻¹ * γ * b))]
  rcases le_or_gt 0 (F.lev (b⁻¹ * γ * b)) with h3 | h3
  · rw [abs_of_nonneg h3] at h2
    exact key b hb γ hγ hP (hQ ▸ Or.inl hsz) h2 s hs
  · rw [abs_of_neg h3] at h2
    have e : b⁻¹ * γ⁻¹ * b = (b⁻¹ * γ * b)⁻¹ := by group
    refine key b hb γ⁻¹ (Γ.inv_mem hγ) ?_ ?_ ?_ s hs
    · rw [e]
      exact F.P.inv_mem hP
    · rw [e, hQ]
      exact Or.inr (Set.inv_mem_inv.2 hsz)
    · rwa [e, F.lev_inv hP]

/-- **The quotient is a compact set and finitely many cusps.** -/
theorem IsTight.exists_cover [Countable Γ] (h : F.IsTight Γ) {c : ℝ} (hc : 0 < c)
    (hcε : c ≤ F.ε) :
    ∃ C, IsCompact C ∧ ∀ x, (∃ γ ∈ Γ, γ * x ∈ C) ∨ ∃ γ ∈ Γ, ∃ b ∈ C, F.IsGate Γ c b ∧
      ∃ s, 0 ≤ s ∧ ∃ k ∈ F.K, γ * x = b * F.a (-s) * k := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := h.thick c hc
  obtain ⟨L, hL, hLP, hesc⟩ := F.exists_escape
  obtain ⟨c', hc', hcc⟩ := F.exists_size_conj_le hL hc
  obtain ⟨c₂, hc₂, hcK⟩ := F.exists_size_conj_le F.isCompact_K.inv (lt_min hc' hc)
  obtain ⟨C₂, hC₂, hC₂'⟩ := h.thick c₂ hc₂
  obtain ⟨C₃, hC₃, hax⟩ := h.exists_compact_axis hC₁ c
  refine ⟨C₁ ∪ C₂ ∪ C₃ * (L⁻¹ * F.K), (hC₁.union hC₂).union (hC₃.mul (hL.inv.mul F.isCompact_K)),
    fun x => ?_⟩
  by_cases hx : IsThick Γ {x | F.size x < c₂} x
  · obtain ⟨γ, hγ, hγC⟩ := hC₂' x hx
    exact Or.inl ⟨γ, hγ, Or.inl (Or.inr hγC)⟩
  obtain ⟨α, hα, hαs, hα1⟩ : ∃ α ∈ Γ, F.size (x⁻¹ * α * x) < c₂ ∧ α ≠ 1 := by
    by_contra hno
    refine hx fun γ hγ hlt => ?_
    by_contra hγ1
    exact hno ⟨γ, hγ, hlt, hγ1⟩
  obtain ⟨k, hk, hP⟩ := F.exists_turn (h.wild α hα hα1) x
  obtain ⟨z, hz⟩ : ∃ z, z = x * k⁻¹ := ⟨_, rfl⟩
  have hsz : F.size (z⁻¹ * α * z) ≤ min c' c := by
    have e : z⁻¹ * α * z = (k⁻¹)⁻¹ * (x⁻¹ * α * x) * k⁻¹ := by
      rw [hz]
      group
    rw [e]
    exact hcK _ hαs.le _ (Set.inv_mem_inv.2 hk)
  rw [← hz] at hP
  have hxz : x = z * k := by rw [hz, inv_mul_cancel_right]
  by_cases hflat : ∀ γ ∈ Γ, z⁻¹ * γ * z ∈ F.P → F.lev (z⁻¹ * γ * z) = 0
  · obtain ⟨s, hs, δ, hδ, hδC, hgate⟩ := h.exists_exit_flat hcε hC₁'
      ⟨α, hα, hα1, ⟨hP, hflat α hα hP⟩, hsz.trans (min_le_right _ _)⟩
    refine Or.inr ⟨δ, hδ, _, Or.inl (Or.inl hδC), hgate, s, hs, k, hk, ?_⟩
    rw [hxz, F.a_neg]
    group
  · left
    obtain ⟨γ₂, hγ₂, hP₂, hl₂⟩ : ∃ γ ∈ Γ, z⁻¹ * γ * z ∈ F.P ∧ F.lev (z⁻¹ * γ * z) ≠ 0 := by
      by_contra hno
      refine hflat fun γ hγ hγP => ?_
      by_contra hγl
      exact hno ⟨γ, hγ, hγP, hγl⟩
    obtain ⟨l, hl, hlesc⟩ := hesc ((fun γ => z⁻¹ * γ * z) '' {γ | γ ∈ Γ ∧ γ ≠ 1 ∧
      z⁻¹ * γ * z ∈ F.P}) (((Set.to_countable (Γ : Set G)).mono fun γ hγ => hγ.1).image _) (by
        rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨hγ.2.2, (h.wild γ hγ.1 hγ.2.1).conj z⟩)
    have hlP := hLP l hl
    have e : ∀ γ, (z * l)⁻¹ * γ * (z * l) = l⁻¹ * (z⁻¹ * γ * z) * l := fun γ => by group
    obtain ⟨s, hs, hthick, γ₁, k₁, k₂, k₃, k₄⟩ := F.exists_exit (z := z * l) h.sparse h.wild hcε
      hα hα1 (by rw [e]; exact (F.conj_mem_P _ hlP).2 hP)
      (by rw [e]; exact hcc _ (hsz.trans (min_le_left _ _)) l hl)
      (fun γ hγ hγ1 hγP => by
        rw [e] at hγP ⊢
        exact hlesc _ ⟨γ, ⟨hγ, hγ1, (F.conj_mem_P _ hlP).1 hγP⟩, rfl⟩)
    have hlev : F.lev ((z * l * F.a s)⁻¹ * γ₁ * (z * l * F.a s)) ≠ 0 := fun h0 => by
      have hp : l * F.a s ∈ F.P := F.P.mul_mem hlP (F.a_mem s)
      have e1 : (z * l * F.a s)⁻¹ * γ₂ * (z * l * F.a s) =
          (l * F.a s)⁻¹ * (z⁻¹ * γ₂ * z) * (l * F.a s) := by group
      have h1 := F.flat_of_flat h.sparse k₁ (h.wild γ₁ k₁ k₂) ⟨k₃, h0⟩ hγ₂
        (by rw [e1]; exact (F.conj_mem_P _ hp).2 hP₂)
      rw [e1] at h1
      exact hl₂ ((F.lev_conj hp hP₂).symm.trans h1.2)
    obtain ⟨δ, hδ, hδC⟩ := hC₁' _ hthick
    have e2 : (δ * (z * l * F.a s))⁻¹ * (δ * γ₁ * δ⁻¹) * (δ * (z * l * F.a s)) =
        (z * l * F.a s)⁻¹ * γ₁ * (z * l * F.a s) := by group
    obtain ⟨δ', hδ', hδC'⟩ := hax _ hδC (δ * γ₁ * δ⁻¹)
      (Γ.mul_mem (Γ.mul_mem hδ k₁) (Γ.inv_mem hδ)) (by rwa [e2]) (by rwa [e2]) (by rwa [e2]) s hs
    refine ⟨δ' * δ, Γ.mul_mem hδ' hδ, Or.inr ?_⟩
    have e3 : δ' * δ * x = δ' * (δ * (z * l * F.a s) * F.a (-s)) * (l⁻¹ * k) := by
      rw [hxz, F.a_neg]
      group
    rw [e3]
    exact Set.mul_mem_mul hδC' (Set.mul_mem_mul (Set.inv_mem_inv.2 hl) hk)

/-- **The horospheres through the gates** of a compact set lie over a compact set. -/
theorem IsTight.exists_horosphere (h : F.IsTight Γ) {B : Set G} (hB : IsCompact B) {c c' : ℝ}
    (hc : c ≤ c') (hc' : 0 < c') (hcε : c' ≤ F.ε) (hrot : F.Rotates c c') :
    ∃ C, IsCompact C ∧ ∀ b ∈ B, F.IsGate Γ c b → ∀ u ∈ F.flat, ∃ δ ∈ Γ, δ * (b * u) ∈ C := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := h.thick c' hc'
  obtain ⟨R, -, hR⟩ := F.exists_lev_gate_le h.sparse h.wild (hB.union hC₁) c'
  refine ⟨C₁ * F.a '' Icc (-R) R, hC₁.mul (isCompact_Icc.image F.continuous_a),
    fun b hb hbg u hu => ?_⟩
  have hbg' := hbg.mono hc
  obtain ⟨γ, hγ, hγ1, hf, hsz⟩ := hbg
  obtain ⟨s₁, -, hs₁⟩ := hrot u hu _ hf hsz
  have e : (b * u * F.a (-s₁))⁻¹ * γ * (b * u * F.a (-s₁)) =
      F.a s₁ * (u⁻¹ * (b⁻¹ * γ * b) * u) * F.a (-s₁) := by
    rw [F.a_neg]
    group
  obtain ⟨s₂, -, δ, hδ, hδC, hgate⟩ := h.exists_exit_flat hcε hC₁'
    (z := b * u * F.a (-s₁)) ⟨γ, hγ, hγ1, by
      rw [e]
      exact F.conj_a_mem_flat (F.flat.mul_mem (F.flat.mul_mem (F.flat.inv_mem hu) hf) hu) s₁, by
      rwa [e]⟩
  have e1 : b⁻¹ * δ⁻¹ * (δ * (b * u * F.a (-s₁) * F.a s₂)) = u * F.a (-s₁ + s₂) := by
    rw [F.a_add]
    group
  have h1 := hR b (Or.inl hb) hbg' _ (Or.inr hδC) hgate δ⁻¹ (Γ.inv_mem hδ) (by
    rw [e1]
    exact F.P.mul_mem hu.1 (F.a_mem _))
  rw [e1, F.lev_mul _ hu.1 _ (F.a_mem _), hu.2, F.lev_a, zero_add] at h1
  have h2 := abs_le.1 h1
  refine ⟨δ, hδ, ?_⟩
  have e2 : δ * (b * u) = δ * (b * u * F.a (-s₁) * F.a s₂) * F.a (s₁ - s₂) := by
    rw [mul_assoc δ, mul_assoc (b * u * F.a (-s₁)), ← F.a_add, mul_assoc (b * u), ← F.a_add,
      show -s₁ + (s₂ + (s₁ - s₂)) = 0 by ring, F.a_zero, mul_one]
  rw [e2]
  exact Set.mul_mem_mul hδC (mem_image_of_mem F.a ⟨by linarith [h2.2], by linarith [h2.1]⟩)

end GroupApproximation.Taut.Cusp.CuspFrame

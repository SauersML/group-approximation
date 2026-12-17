import GroupApproximation.PrimeGroups.Groups

/-!
# Addresses from pieces

Let `H` and `G` be groups with metrics, `i : H → G` and `r : G → H` coarsely Lipschitz maps such
that `r ∘ i` is close to the identity; for example `H` is a subgroup of `G` and `i` the inclusion.
The map `r` is *contracting* if it takes every set of bounded diameter that is far from the image of
`i` to a set of diameter at most `C`, where `C` does not depend on the bound (`Contracting`).

`hasAddresses_of_piece`: if the holes of `H` have addresses, `r` is contracting, and cycles of
smaller dimension can be filled in `G`, then the holes of `G` have addresses.

The counter of `G` is the counter of `H` after `r`.  A cycle of bounded size far from `H` becomes
so small that it can be filled.  A cycle of bounded size near `H` does not move far under `r`; so if
it is far from the point `1`, then so is its image.

This is part 8 of the page `research/holes-with-addresses-make-a-group-prime.md`.

No human expert has reviewed this.
-/

universe u v

namespace GroupApproximation.PrimeGroups

noncomputable section

/-- Two points at distance at most `t` that are both far from the image of `i` have images under `r`
at distance at most `C`.  How far depends on `t`, but `C` does not. -/
def Contracting {H : Type*} {G : Type*} [PseudoMetricSpace H] [PseudoMetricSpace G] (i : H → G)
    (r : G → H) (C : ℝ) : Prop :=
  ∀ t : ℝ, ∃ D : ℝ, ∀ x y : G, dist x y ≤ t → (∀ h, D < dist x (i h)) → (∀ h, D < dist y (i h)) →
    dist (r x) (r y) ≤ C

variable {R : Type u} [CommRing R] {H : Type v} [Group H] [PseudoMetricSpace H] {G : Type v}
  [Group G] [PseudoMetricSpace G]

/-- **Addresses from a piece**, at the point `1`. -/
theorem groupHasAddresses_of_piece {k : ℕ} (hH : GroupHasAddresses R H k)
    (hG : CoarselyAcyclic R G k) {i : H → G} {r : G → H} (hi : CoarseLip i) (hr : CoarseLip r)
    (hri : Close (r ∘ i) id) {C : ℝ} (hC : Contracting i r C) : GroupHasAddresses R G k := by
  obtain ⟨hk1, _, s₀, hs₀⟩ := hH
  obtain ⟨L₁, hL₁⟩ := hi
  obtain ⟨L₂, hL₂⟩ := hr
  obtain ⟨C₁, hC₁⟩ := hri
  have hri' : ∀ h, dist (r (i h)) h ≤ C₁ := hC₁
  -- one constant for both maps
  obtain ⟨L, hL⟩ : ∃ L, L = max 0 (max L₁ L₂) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact le_max_left _ _
  have hi' : LipBy L i := hL₁.mono (by
    rw [hL]
    exact (le_max_left _ _).trans (le_max_right _ _))
  have hr' : LipBy L r := hL₂.mono (by
    rw [hL]
    exact (le_max_right _ _).trans (le_max_right _ _))
  have hM0 : 0 ≤ L * L + L := add_nonneg (mul_nonneg hL0 hL0) hL0
  choose E hE using hC
  refine ⟨hk1, hG, L * s₀ + L, fun s hs ↦ ?_⟩
  -- the scale in `H`
  obtain ⟨s', hs'⟩ : ∃ s', s' = max (max s₀ C)
    (max (L * s + L) ((L * L + L) * s₀ + (L * L + L) + 2 * C₁)) := ⟨_, rfl⟩
  have b₁ : s₀ ≤ s' := by
    rw [hs']
    exact (le_max_left _ _).trans (le_max_left _ _)
  have b₂ : C ≤ s' := by
    rw [hs']
    exact (le_max_right _ _).trans (le_max_left _ _)
  have b₃ : L * s + L ≤ s' := by
    rw [hs']
    exact (le_max_left _ _).trans (le_max_right _ _)
  have b₄ : (L * L + L) * s₀ + (L * L + L) + 2 * C₁ ≤ s' := by
    rw [hs']
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, _, φ, D, z, hφ, hz, hne⟩ := hs₀ s' b₁
  -- the counter in `G`: go to `H` and count there
  let τ : cycles R G s k →ₗ[R] cycles R H s' k :=
    (push r).restrict fun _ hc ↦ cycles_mono b₃ k (push_mem_cycles hL0 hr' hc)
  have hz' : push i (z : Chain R H) ∈ cycles R G (L * s₀ + L) k := push_mem_cycles hL0 hi' hz
  refine ⟨A, inferInstance, φ.comp τ.toAddMonoidHom, fun t ↦ t + E t
      + (L * (L * (t + E t) + L + C₁) + L) + (L * D (L * t + L) + L) + dist (i 1) 1,
    ⟨push i (z : Chain R H), cycles_mono hs k hz'⟩, ⟨fun w hw ↦ ?_, fun t w ht hw ↦ ?_⟩, hz',
    fun h0 ↦ hne ?_⟩
  · exact hφ.boundary (τ w) (bounds_mono b₃ k (push_mem_bounds hL0 hr' hw))
  · change φ (τ w) = 0
    have hv : ∀ y ∈ verts (τ w : Chain R H), ∃ x ∈ verts (w : Chain R G), r x = y :=
      fun y hy ↦ verts_push r (w : Chain R G) hy
    by_cases hfar : ∀ x ∈ verts (w : Chain R G), ∀ h, E t < dist x (i h)
    · -- far from the piece, the image is so small that it can be filled
      have hd : ∀ y ∈ verts (τ w : Chain R H), ∀ y' ∈ verts (τ w : Chain R H),
          dist y y' ≤ s' := by
        intro y hy y' hy'
        obtain ⟨x, hx, rfl⟩ := hv y hy
        obtain ⟨x', hx', rfl⟩ := hv y' hy'
        exact (hE t x x' (ht x hx x' hx') (hfar x hx) (hfar x' hx')).trans b₂
      rcases (verts (τ w : Chain R H)).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
      · exact hφ.elsewhere 0 (τ w) (fun y hy ↦ absurd (h0.subset hy) (Set.notMem_empty y))
          fun y hy ↦ absurd (h0.subset hy) (Set.notMem_empty y)
      · exact hφ.boundary (τ w) (mem_bounds_of_verts (τ w).2 hy hd)
    · -- near the piece, the points do not move far
      obtain ⟨x₀, hx₀, h, hh⟩ : ∃ x₀ ∈ verts (w : Chain R G), ∃ h, dist x₀ (i h) ≤ E t := by
        by_contra hn
        exact hfar fun x hx h ↦ not_le.1 fun hle ↦ hn ⟨x, hx, h, hle⟩
      have hnear : ∀ x ∈ verts (w : Chain R G), dist x (i h) ≤ t + E t := fun x hx ↦
        (dist_triangle x x₀ (i h)).trans (add_le_add (ht x hx x₀ hx₀) hh)
      refine hφ.elsewhere (L * t + L) (τ w) ?_ ?_
      · intro y hy y' hy'
        obtain ⟨x, hx, rfl⟩ := hv y hy
        obtain ⟨x', hx', rfl⟩ := hv y' hy'
        have a₁ := mul_le_mul_of_nonneg_left (ht x hx x' hx') hL0
        have a₂ := hr' x x'
        linarith
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hv y hy
        by_contra hn
        rw [not_lt] at hn
        have a₁ : t + E t + (L * (L * (t + E t) + L + C₁) + L) + (L * D (L * t + L) + L)
            + dist (i 1) 1 < dist x 1 := hw x hx
        have a₂ := hnear x hx
        have a₃ : dist (r x) h ≤ L * (t + E t) + L + C₁ := by
          have c₁ := mul_le_mul_of_nonneg_left a₂ hL0
          have c₂ := hr' x (i h)
          have c₃ := hri' h
          have c₄ := dist_triangle (r x) (r (i h)) h
          linarith
        have a₄ := mul_le_mul_of_nonneg_left a₃ hL0
        have a₅ := hi' h (r x)
        have a₆ := mul_le_mul_of_nonneg_left hn hL0
        have a₇ := hi' (r x) 1
        have a₈ := dist_triangle4 x (i h) (i (r x)) (i 1)
        have a₉ := dist_triangle x (i 1) 1
        rw [dist_comm h (r x)] at a₅
        linarith
  · have h₁ : φ (τ ⟨push i (z : Chain R H), cycles_mono hs k hz'⟩) = 0 := h0
    have h₂ : push (r ∘ i) (z : Chain R H) - push id (z : Chain R H) ∈ bounds R H s' k :=
      bounds_mono b₄ k (push_sub_push_mem_bounds hM0 (LipBy.comp hL0 hr' hi') hri' hz)
    rw [push_id, ← push_push] at h₂
    have h₃ := hφ.boundary (τ ⟨push i (z : Chain R H), cycles_mono hs k hz'⟩ - z) h₂
    rw [map_sub, h₁, zero_sub, neg_eq_zero] at h₃
    exact h₃

/-- **Addresses from a piece**, at all points.  The metric of `G` is left invariant. -/
theorem hasAddresses_of_piece [IsIsometricSMul G G] {k : ℕ} (hH : GroupHasAddresses R H k)
    (hG : CoarselyAcyclic R G k) {i : H → G} {r : G → H} (hi : CoarseLip i) (hr : CoarseLip r)
    (hri : Close (r ∘ i) id) {C : ℝ} (hC : Contracting i r C) : HasAddresses R G k :=
  hasAddresses_of_group (groupHasAddresses_of_piece hH hG hi hr hri hC)

end

end GroupApproximation.PrimeGroups

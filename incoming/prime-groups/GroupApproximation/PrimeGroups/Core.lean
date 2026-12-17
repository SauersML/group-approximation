import GroupApproximation.PrimeGroups.Factorization

/-!
# The core, and invariance under quasi-isometries

* `core`: let the holes of `G` have addresses, and let `V p : G → G` be a family of maps, one for
  each point `p` of a connected network, such that neighbours give maps at bounded distance.  If one
  of the maps is near the identity, then all of them are, with one bound for all `p`.  It is not
  needed that cycles of smaller dimension can be filled; so the hypothesis is only `Holes`, the
  second half of `HasAddresses`.
* `hasAddresses_of_quasiIsometric`: if the holes of `G` have addresses, then so have those of every
  metric space that is quasi-isometric to `G`, in the same dimension and over the same ring.

**Earlier work.**  For lamplighter groups over `ℤ` the argument of `core`, with a winding number as
counter, is due to Z. He, *Euclidean cancellation and cardinality rigidity for stabilised
lamplighters*, 2026, doi:10.5281/zenodo.25038293.

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [PseudoMetricSpace G]

/-! ## 1. The core -/

variable (R G) in
/-- The second half of the definition of `HasAddresses`: there are holes, and they have addresses.
Nothing is asked about cycles of smaller dimension. -/
def Holes (k : ℕ) : Prop :=
  ∃ s₀ : ℝ, ∀ s ≥ s₀, ∃ (ρ : ℝ) (D : ℝ → ℝ), ∀ g : G,
    ∃ (A : Type (max u v)) (_ : AddCommGroup A) (φ : cycles R G s k →+ A) (z : cycles R G s k),
      IsAddress φ g D ∧ (z : Chain R G) ∈ cycles R G s₀ k ∧
        (∀ x ∈ verts (z : Chain R G), dist x g ≤ ρ) ∧ φ z ≠ 0

theorem HasAddresses.holes {k : ℕ} (hG : HasAddresses R G k) : Holes R G k := hG.2.2.2

/-- **The core.**  The bound `D` depends only on `G` and `L`, not on the network or on the maps. -/
theorem core {k : ℕ} (hG : Holes R G k) {L : ℝ} (hL : 0 ≤ L) : ∃ D : ℝ, ∀ (P : Type w)
    (E : P → P → Prop) (V : P → G → G) (o : P), (∀ p, Relation.ReflTransGen E o p) →
      (∀ p, LipBy L (V p)) → (∀ p p', E p p' → ∀ x, dist (V p x) (V p' x) ≤ L) →
        (∀ x, dist (V o x) x ≤ L) → ∀ p g, dist (V p g) g ≤ D := by
  obtain ⟨s₀, hs₀⟩ := hG
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ (L * s₀ + L + 2 * L) := ⟨_, rfl⟩
  have hs1 : s₀ ≤ s := by
    rw [hs]
    exact le_max_left _ _
  have hs2 : L * s₀ + L + 2 * L ≤ s := by
    rw [hs]
    exact le_max_right _ _
  obtain ⟨ρ, D, hD⟩ := hs₀ s hs1
  refine ⟨L * ρ + L + D (L * (2 * ρ) + L), ?_⟩
  intro P E V o hconn hV hE ho p g
  obtain ⟨A, _, φ, z, hφ, hz, hρ, hne⟩ := hD g
  -- the image under `V p` is homologous to `z`, for every `p`
  have key : ∀ p, push (V p) (z : Chain R G) - z ∈ bounds R G s k := by
    intro p
    induction hconn p with
    | refl =>
      have h := push_sub_push_mem_bounds (g := id) hL (hV o) ho hz
      rw [push_id] at h
      exact bounds_mono hs2 k h
    | tail _ h ih =>
      have h' := Submodule.sub_mem _ ih
        (bounds_mono hs2 k (push_sub_push_mem_bounds hL (hV _) (hE _ _ h) hz))
      rwa [sub_sub_sub_cancel_left] at h'
  have hw : push (V p) (z : Chain R G) ∈ cycles R G s k :=
    cycles_mono (by linarith) k (push_mem_cycles hL (hV p) hz)
  refine near_of_seen hφ hL hρ (hV p) hw fun h0 ↦ hne ?_
  have h := hφ.boundary (⟨push (V p) (z : Chain R G), hw⟩ - z) (key p)
  rw [map_sub, h0, zero_sub, neg_eq_zero] at h
  exact h

/-! ## 2. Invariance under quasi-isometries -/

theorem hasAddresses_of_quasiIsometric {k : ℕ} (hG : HasAddresses R G k) {H : Type w}
    [PseudoMetricSpace H] (hGH : QuasiIsometric G H) : HasAddresses R H k := by
  obtain ⟨hk1, ⟨g₀⟩, hk, s₀, hs₀⟩ := hG
  obtain ⟨f, hf⟩ := hGH
  obtain ⟨e, N, hN, hfN, heN, hef, hfe⟩ := hf.exists_inverse
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hM0 : 0 ≤ N * N + N := add_nonneg (mul_nonneg hN0 hN0) hN0
  refine ⟨hk1, ⟨f g₀⟩, fun s ↦ ?_, N * s₀ + N, fun s hs ↦ ?_⟩
  · -- fill the image of a cycle in `G`, and go back
    obtain ⟨t, ht⟩ := hk (N * s + N)
    refine ⟨max (N * t + N) ((N * N + N) * s + (N * N + N) + 2 * N), fun j hj z hz ↦ ?_⟩
    have h₁ : push f (push e z) ∈ bounds R H (N * t + N) j :=
      push_mem_bounds hN0 hfN (ht j hj (push_mem_cycles hN0 heN hz))
    have h₂ : push (f ∘ e) z - push id z
        ∈ bounds R H ((N * N + N) * s + (N * N + N) + 2 * N) j :=
      push_sub_push_mem_bounds hM0 (LipBy.comp hN0 hfN heN) hfe hz
    rw [push_push] at h₁
    rw [push_id] at h₂
    have h₃ := Submodule.sub_mem _ (bounds_mono (le_max_left _ _) j h₁)
      (bounds_mono (le_max_right _ _) j h₂)
    rwa [sub_sub_cancel] at h₃
  · -- the scale in `G`
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = max (max s₀ (N * s + N))
      ((N * N + N) * s₀ + (N * N + N) + 2 * N) := ⟨_, rfl⟩
    have b₁ : s₀ ≤ s₁ := by
      rw [hs₁]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have b₂ : N * s + N ≤ s₁ := by
      rw [hs₁]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have b₃ : (N * N + N) * s₀ + (N * N + N) + 2 * N ≤ s₁ := by
      rw [hs₁]
      exact le_max_right _ _
    obtain ⟨ρ, D, hD⟩ := hs₀ s₁ b₁
    refine ⟨N * ρ + N + N, fun r ↦ N + (N * D (N * r + N) + N) + N, fun h ↦ ?_⟩
    obtain ⟨A, _, φ, z, hφ, hz, hρ, hne⟩ := hD (e h)
    -- the counter in `H`: go to `G` and count there
    let τ : cycles R H s k →ₗ[R] cycles R G s₁ k :=
      (push e).restrict fun _ hc ↦ cycles_mono b₂ k (push_mem_cycles hN0 heN hc)
    have hτ : ∀ w, (τ w : Chain R G) = push e (w : Chain R H) := fun _ ↦ rfl
    let ψ : cycles R H s k →+ A := φ.comp τ.toAddMonoidHom
    have hψ : ∀ w, ψ w = φ (τ w) := fun _ ↦ rfl
    -- its values are taken in a quotient of the cycles of `H`, because of the universe
    have hq : ∀ w, QuotientAddGroup.mk' ψ.ker w = 0 ↔ φ (τ w) = 0 := fun w ↦ by
      rw [← hψ, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk', AddMonoidHom.mem_ker]
    have hz' : push f (z : Chain R G) ∈ cycles R H (N * s₀ + N) k := push_mem_cycles hN0 hfN hz
    refine ⟨cycles R H s k ⧸ ψ.ker, inferInstance, QuotientAddGroup.mk' ψ.ker,
      ⟨push f (z : Chain R G), cycles_mono hs k hz'⟩, ⟨fun w hw ↦ ?_, fun r w hr hw ↦ ?_⟩, hz',
      fun x hx ↦ ?_, fun h0 ↦ hne ?_⟩
    · exact (hq w).2 (hφ.boundary (τ w) (bounds_mono b₂ k (push_mem_bounds hN0 heN hw)))
    · refine (hq w).2 (hφ.elsewhere (N * r + N) (τ w) ?_ ?_)
      · intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
        obtain ⟨y', hy', rfl⟩ := verts_push _ _ hy
        have a₁ := mul_le_mul_of_nonneg_left (hr x' hx' y' hy') hN0
        have a₂ := heN x' y'
        linarith
      · intro x hx
        obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
        by_contra hn
        rw [not_lt] at hn
        have a₁ := hw x' hx'
        have a₂ := mul_le_mul_of_nonneg_left hn hN0
        have a₃ := hfN (e x') (e h)
        have a₄ := hfe x'
        have a₅ := hfe h
        have a₆ := dist_triangle4 x' (f (e x')) (f (e h)) h
        rw [dist_comm] at a₄
        linarith
    · obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
      have a₁ := mul_le_mul_of_nonneg_left (hρ x' hx') hN0
      have a₂ := hfN x' (e h)
      have a₃ := hfe h
      have a₄ := dist_triangle (f x') (f (e h)) h
      linarith
    · have h₁ := (hq _).1 h0
      have h₂ : push (e ∘ f) (z : Chain R G) - push id (z : Chain R G) ∈ bounds R G s₁ k :=
        bounds_mono b₃ k (push_sub_push_mem_bounds hM0 (LipBy.comp hN0 heN hfN) hef hz)
      rw [push_id, ← push_push] at h₂
      have h₃ := hφ.boundary (τ ⟨push f (z : Chain R G), cycles_mono hs k hz'⟩ - z) h₂
      rw [map_sub, h₁, zero_sub, neg_eq_zero] at h₃
      exact h₃

end

end GroupApproximation.PrimeGroups

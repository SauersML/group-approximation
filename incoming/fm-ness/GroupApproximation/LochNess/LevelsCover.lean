import GroupApproximation.LochNess.HalfPlane.TwistClasses
import GroupApproximation.LochNess.Isotopy
import GroupApproximation.LochNess.Moved
import GroupApproximation.LochNess.Rings

/-!
# All levels together, by lifts to the plane

Here nothing about annular projections is assumed. For every level `n` the images of the `n`-th
circle are the cosets `Classes orientationPreserving (circleGen n)`. Let there be for every `n` a
system with projections on them for which the powers of a twist about the `n`-th circle move every
other class arbitrarily far. Then the mapping class group of the surface has a subgroup of index 2
(`exists_index_two_of_systems`).

At level `k` we take the ring `B k` of `exists_rings`, the twist `t` about the circle in it, and the
conjugate of `t` by the square of the twist about the bridge.
-/

noncomputable section

namespace GroupApproximation.LochNess.HalfPlane

open Set Filter PingPong

local notation "Γ₀" => fixing orientationPreserving basePoint

/-- The powers of a twist about the `n`-th circle move every other class arbitrarily far. -/
def Unbounded {n : ℕ} (hn : 1 ≤ n)
    (W : Twist.WeakSystem Γ₀ (Classes orientationPreserving (circleGen n))) : Prop :=
  ∀ (t : Γ₀) (ε c : ℝ) (θ : ℝ → ℝ) (k : Plane ≃ₜ Plane),
    IsTwistLift puncturedCover (circleLine n hn) ε c θ
      (restrictPunctured (toHomeo t) (toHomeo_fix t)) k 0 1 →
    ∀ A, A ≠ baseClass orientationPreserving (circleGen n) → ∀ R, ∃ m : ℕ,
      R < W.d (baseClass orientationPreserving (circleGen n)) A (t ^ m • A)

/-- **The mapping class group has a subgroup of index 2**, if the images of every circle are a
system with projections and the twists about the circle are unbounded on it. -/
theorem exists_index_two_of_systems
    (W : ∀ n, 1 ≤ n → Twist.WeakSystem Γ₀ (Classes orientationPreserving (circleGen n)))
    (hW : ∀ n (hn : 1 ≤ n), Unbounded hn (W n hn)) :
    ∃ K : Subgroup MappingClassGroup, K.index = 2 := by
  obtain ⟨n, B, -, b1, b2, b3, hB⟩ := exists_rings
  choose hn b4 C D using hB
  unfold HasTwist at C D
  choose T T1 ε c θ k T2 T3 T4 using C
  choose S S1 ε' c' θ' k' S2 S3 S4 using D
  let t : ℕ → Γ₀ := fun i => ⟨⟨T i, T2 i⟩, T1 i⟩
  let s : ℕ → Γ₀ := fun i => ⟨⟨S i, S2 i⟩, S1 i⟩
  let g : ℕ → Γ₀ := fun i => s i ^ 2
  let b : ∀ i : ℕ, Classes orientationPreserving (circleGen (n i)) := fun i =>
    baseClass orientationPreserving (circleGen (n i))
  have g2 : ∀ i, toHomeo (g i) = S i ^ 2 := fun i =>
    (congrArg toHomeo (pow_two (s i))).trans (pow_two (S i)).symm
  -- the line of the circle, a connected set in the plane over `B i`
  have line : ∀ i, ∃ (L : Set Plane) (z₀ : Plane), IsPreconnected L ∧ z₀ ∈ L ∧
      circleGen (n i) • z₀ ∈ L ∧ ∀ z ∈ L, (puncturedCover z).1 ∈ B i := fun i => by
    obtain ⟨z₀, h0⟩ := (circleLine (n i) (hn i)).exists_height 0
    exact ⟨_, z₀, isPreconnected_height (circleLine (n i) (hn i)) 0, h0,
      ((circleLine (n i) (hn i)).height_of_mem (Subgroup.mem_zpowers _) z₀).trans h0,
      fun z hz => b4 i z ((circleLine_zero (hn i) z).1 hz)⟩
  choose L z₀ L1 L2 L3 L4 using line
  have hb : ∀ i, t i • b i = b i := fun i =>
    (smul_baseClass_eq_base_iff (t i)).2
      (mem_classGroup_of_twist (l := circleLine (n i) (hn i)) (h := t i) (T4 i))
  have hgb : ∀ i, g i • b i ≠ b i := fun i => bridge_moves (hn i) (S4 i) le_rfl (g2 i)
  have hgb' : ∀ i, (g i)⁻¹ • b i ≠ b i := fun i h => hgb i (inv_smul_eq_iff.1 h).symm
  have ts : ∀ i, toHomeo (t i) ∈ supportedIn (B i) := T3
  have gs : ∀ i, toHomeo (g i) ∈ supportedIn (B i) := fun i => by
    rw [g2]
    exact Subgroup.pow_mem _ (S3 i) 2
  have cs : ∀ i, toHomeo (g i * t i * (g i)⁻¹) ∈ supportedIn (B i) := fun i => by
    rw [toHomeo_mul, toHomeo_mul, toHomeo_inv]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (gs i) (ts i)) (Subgroup.inv_mem _ (gs i))
  have hub : ∀ i, ∀ A, A ≠ b i → ∀ R, ∃ m : ℕ, R < (W (n i) (hn i)).d (b i) A (t i ^ m • A) :=
    fun i => hW (n i) (hn i) (t i) (ε i) (c i) (θ i) (k i) (T4 i)
  refine exists_index_two_of_surface (p := basePoint) isotopic_le_orientationPreserving
    (W := fun i => Classes orientationPreserving (circleGen (n i))) (fun i => W (n i) (hn i))
    (fun i => g i • b i) b hgb (fun i => g i * t i * (g i)⁻¹) t (fun i => ?_) hb (fun i R => ?_)
    (fun i R => hub i _ (hgb i) R) (fun f hf => ?_) (fun h hh => ?_)
    fun h hh i => smul_eq_of_isotopic_one hh (b i)
  · have h1 : (g i * t i * (g i)⁻¹) • g i • b i = g i • b i := by
      rw [mul_smul, inv_smul_smul, mul_smul, hb]
    exact h1
  · obtain ⟨m, hm⟩ := hub i ((g i)⁻¹ • b i) (hgb' i) R
    refine ⟨m, ?_⟩
    have h1 := (W (n i) (hn i)).equiv (g i) (b i) ((g i)⁻¹ • b i) (t i ^ m • (g i)⁻¹ • b i)
    rw [smul_inv_smul] at h1
    have h2 : (g i * t i * (g i)⁻¹) ^ m • b i = g i • t i ^ m • (g i)⁻¹ • b i := by
      rw [conj_pow, mul_smul, mul_smul]
    have h3 : R < (W (n i) (hn i)).d (g i • b i) (b i) ((g i * t i * (g i)⁻¹) ^ m • b i) := by
      rw [h2, h1]
      exact hm
    exact h3
  · obtain ⟨F, hF⟩ := exists_product_closure isLocal_orientationPreserving
      (fun i => (b1 i).isClosed) b2 b3 cs ts f hf
    exact ⟨F, fun i => smul_baseClass_congr (L1 i) (L2 i) (L3 i) fun z hz => hF i _ (L4 i z hz)⟩
  · obtain ⟨K, hK, hK'⟩ := hh
    obtain ⟨N, hN⟩ := fixed_of_compact (h := toHomeo h) b3 hK hK'
    exact ⟨N, fun i hi => (smul_baseClass_eq_base_iff h).2
      (mem_classGroup_of_fix (L1 i) (L2 i) (L3 i) fun z hz => hN i hi _ (L4 i z hz))⟩

end GroupApproximation.LochNess.HalfPlane

end

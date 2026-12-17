import GroupApproximation.LochNess.HalfPlane.TwistClasses
import GroupApproximation.LochNess.HomSurface
import GroupApproximation.LochNess.Isotopy
import GroupApproximation.LochNess.Moved
import GroupApproximation.LochNess.Rings

/-!
# All levels together, by lifts to the plane

`Γ` is a group of homeomorphisms of the surface that contains all those that preserve the
orientation, for example the group of all homeomorphisms. Here nothing about annular projections is
assumed. For every level `n` the images of the `n`-th circle are the cosets
`Classes Γ (circleGen n)`. Let there be for every `n` a system with projections on them for which
the powers of a twist about the `n`-th circle move every other class arbitrarily far (`Unbounded`).

* `exists_levels`: the classes, the twists and the infinite products that the abstract theorems
  need. At level `k` we take the ring `B k` of `exists_rings`, the twist `t` about the circle in it,
  and the conjugate of `t` by the square of the twist about the bridge. All these homeomorphisms
  preserve the orientation, and so do their infinite products (`exists_product_of_le`).
* `exists_hom_of_systems`: let `Q` be a finite group, and let every system have labels for a set of
  generators of `Q` (`Twist.WeakSystem.Labels`). Then `Γ` modulo isotopy has a homomorphism to `Q`
  that is trivial on the homeomorphisms with compact support and takes every value on a
  homeomorphism that preserves the orientation.
* `exists_index_two_of_systems`: the mapping class group of the surface has a subgroup of index 2.
-/

noncomputable section

namespace GroupApproximation.LochNess

open Set Filter PingPong

/-- **Infinite products in a smaller group.** Let `Γ₁ ≤ Γ` be given by a local condition, and let
`a n` and `b n` be elements of `fixing Γ p` that lie in `Γ₁` and are the identity outside `R n`. If
every `f n` is a product of `a n`, `b n` and their inverses, then some element of `fixing Γ p` that
lies in `Γ₁` agrees on every `R n` with `f n`. -/
theorem exists_product_of_le {X : Type*} [TopologicalSpace X] {R : ℕ → Set X}
    {Γ₁ Γ : Subgroup (X ≃ₜ X)} (h₁ : IsLocal Γ₁) (h : Γ₁ ≤ Γ) {p : X} (hc : ∀ n, IsClosed (R n))
    (hd : Pairwise fun m n => Disjoint (R m) (R n)) (hl : LocallyFinite R) {a b : ℕ → fixing Γ p}
    (ha : ∀ n, toHomeo (a n) ∈ Γ₁ ⊓ supportedIn (R n))
    (hb : ∀ n, toHomeo (b n) ∈ Γ₁ ⊓ supportedIn (R n)) (f : ℕ → fixing Γ p)
    (hf : ∀ n, f n ∈ Subgroup.closure ({a n, b n} : Set (fixing Γ p))) :
    ∃ F : fixing Γ p, toHomeo F ∈ Γ₁ ∧ ∀ n, ∀ x ∈ R n, toHomeo F x = toHomeo (f n) x := by
  let φ : fixing Γ p →* (X ≃ₜ X) := Γ.subtype.comp (fixing Γ p).subtype
  have h1 : ∀ n, toHomeo (f n) ∈ Γ₁ ⊓ supportedIn (R n) := fun n => by
    have h2 : Subgroup.closure ({a n, b n} : Set (fixing Γ p)) ≤
        (Γ₁ ⊓ supportedIn (R n)).comap φ := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ha n
      · exact hb n
    exact h2 (hf n)
  let f' : ℕ → fixing Γ₁ p := fun n =>
    ⟨⟨toHomeo (f n), (Subgroup.mem_inf.1 (h1 n)).1⟩, toHomeo_fix (f n)⟩
  obtain ⟨F, hF⟩ := exists_product_fixing h₁ hc hd hl f' fun n => (Subgroup.mem_inf.1 (h1 n)).2
  exact ⟨⟨⟨toHomeo F, h F.1.2⟩, toHomeo_fix F⟩, F.1.2, hF⟩

namespace HalfPlane

variable {Γ : Subgroup (Surface ≃ₜ Surface)}

/-- The powers of a twist about the `n`-th circle move every other class arbitrarily far, measured
by the projection distance at the circle itself. -/
def Unbounded {n : ℕ} (hn : 1 ≤ n)
    (W : Twist.WeakSystem (fixing Γ basePoint) (Classes Γ (circleGen n))) : Prop :=
  ∀ (t : fixing Γ basePoint) (ε c : ℝ) (θ : ℝ → ℝ) (k : Plane ≃ₜ Plane),
    IsTwistLift puncturedCover (circleLine n hn) ε c θ
      (restrictPunctured (toHomeo t) (toHomeo_fix t)) k 0 1 →
    ∀ A, A ≠ baseClass Γ (circleGen n) → ∀ R, ∃ m : ℕ,
      R < W.d (baseClass Γ (circleGen n)) A (t ^ m • A)

theorem Unbounded.raise {n : ℕ} {hn : 1 ≤ n}
    {W : Twist.WeakSystem (fixing Γ basePoint) (Classes Γ (circleGen n))} (h : Unbounded hn W)
    (r : ℕ) : Unbounded hn (W.raise r) := fun t ε c θ k H A hA R => h t ε c θ k H A hA R

/-- **What the levels give.** There are levels `n i`, a second class `a i` at each of them, and two
elements `Ta i`, `Tb i` that fix `a i` and the class of the circle, and whose powers move the other
one of these two classes arbitrarily far. Infinite products of them exist and preserve the
orientation, and an element with compact support fixes the class of the circle at almost all of
these levels. -/
theorem exists_levels (hΓ : orientationPreserving ≤ Γ)
    (W : ∀ n, 1 ≤ n → Twist.WeakSystem (fixing Γ basePoint) (Classes Γ (circleGen n)))
    (hW : ∀ n (hn : 1 ≤ n), Unbounded hn (W n hn)) :
    ∃ (n : ℕ → ℕ) (hn : ∀ i, 1 ≤ n i) (a : ∀ i, Classes Γ (circleGen (n i)))
      (Ta Tb : ℕ → fixing Γ basePoint),
      (∀ i, a i ≠ baseClass Γ (circleGen (n i))) ∧ (∀ i, Ta i • a i = a i) ∧
      (∀ i, Tb i • baseClass Γ (circleGen (n i)) = baseClass Γ (circleGen (n i))) ∧
      (∀ i (R : ℕ), ∃ m : ℕ, R < (W (n i) (hn i)).d (a i) (baseClass Γ (circleGen (n i)))
        (Ta i ^ m • baseClass Γ (circleGen (n i)))) ∧
      (∀ i (R : ℕ), ∃ m : ℕ, R < (W (n i) (hn i)).d (baseClass Γ (circleGen (n i))) (a i)
        (Tb i ^ m • a i)) ∧
      (∀ f : ℕ → fixing Γ basePoint,
        (∀ i, f i ∈ Subgroup.closure ({Ta i, Tb i} : Set (fixing Γ basePoint))) →
          ∃ F : fixing Γ basePoint, ((F : Γ) : Surface ≃ₜ Surface) ∈ orientationPreserving ∧
            ∀ i, F • baseClass Γ (circleGen (n i)) = f i • baseClass Γ (circleGen (n i))) ∧
      ∀ h : fixing Γ basePoint, ((h : Γ) : Surface ≃ₜ Surface) ∈ compactSupport Surface →
        ∃ N : ℕ, ∀ i, N ≤ i →
          h • baseClass Γ (circleGen (n i)) = baseClass Γ (circleGen (n i)) := by
  obtain ⟨n, B, -, b1, b2, b3, hB⟩ := exists_rings
  choose hn b4 C D using hB
  unfold HasTwist at C D
  choose T T1 ε c θ k T2 T3 T4 using C
  choose S S1 ε' c' θ' k' S2 S3 S4 using D
  let t : ℕ → fixing Γ basePoint := fun i => ⟨⟨T i, hΓ (T2 i)⟩, T1 i⟩
  let s : ℕ → fixing Γ basePoint := fun i => ⟨⟨S i, hΓ (S2 i)⟩, S1 i⟩
  let g : ℕ → fixing Γ basePoint := fun i => s i ^ 2
  let b : ∀ i : ℕ, Classes Γ (circleGen (n i)) := fun i => baseClass Γ (circleGen (n i))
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
  have ts : ∀ i, toHomeo (t i) ∈ orientationPreserving ⊓ supportedIn (B i) := fun i =>
    Subgroup.mem_inf.2 ⟨T2 i, T3 i⟩
  have gs : ∀ i, toHomeo (g i) ∈ orientationPreserving ⊓ supportedIn (B i) := fun i => by
    rw [g2]
    exact Subgroup.pow_mem _ (Subgroup.mem_inf.2 ⟨S2 i, S3 i⟩) 2
  have cs : ∀ i, toHomeo (g i * t i * (g i)⁻¹) ∈ orientationPreserving ⊓ supportedIn (B i) :=
    fun i => by
      rw [toHomeo_mul, toHomeo_mul, toHomeo_inv]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (gs i) (ts i)) (Subgroup.inv_mem _ (gs i))
  have hub : ∀ i, ∀ A, A ≠ b i → ∀ R, ∃ m : ℕ, R < (W (n i) (hn i)).d (b i) A (t i ^ m • A) :=
    fun i => hW (n i) (hn i) (t i) (ε i) (c i) (θ i) (k i) (T4 i)
  refine ⟨n, hn, fun i => g i • b i, fun i => g i * t i * (g i)⁻¹, t, hgb, fun i => ?_, hb,
    fun i R => ?_, fun i R => hub i _ (hgb i) R, fun f hf => ?_, fun h hh => ?_⟩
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
  · obtain ⟨F, hF, hF'⟩ := exists_product_of_le isLocal_orientationPreserving hΓ
      (fun i => (b1 i).isClosed) b2 b3 cs ts f hf
    exact ⟨F, hF, fun i =>
      smul_baseClass_congr (L1 i) (L2 i) (L3 i) fun z hz => hF' i _ (L4 i z hz)⟩
  · obtain ⟨K, hK, hK'⟩ := hh
    obtain ⟨N, hN⟩ := fixed_of_compact (h := toHomeo h) b3 hK hK'
    exact ⟨N, fun i hi => (smul_baseClass_eq_base_iff h).2
      (mem_classGroup_of_fix (L1 i) (L2 i) (L3 i) fun z hz => hN i hi _ (L4 i z hz))⟩

/-- **Homomorphisms to finite groups**, if the images of every circle are a system with projections
and the twists about the circle are unbounded on it. The finite group `Q` is generated by the
elements `s i`, and there are labels for each of them. The homomorphism is trivial on compact
support, and it takes every value on a homeomorphism that preserves the orientation. -/
theorem exists_hom_of_systems (hΓ : orientationPreserving ≤ Γ)
    (W : ∀ n, 1 ≤ n → Twist.WeakSystem (fixing Γ basePoint) (Classes Γ (circleGen n)))
    (hW : ∀ n (hn : 1 ≤ n), Unbounded hn (W n hn)) {Q : Type*} [Group Q] [Finite Q] {m : ℕ}
    (s : Fin m → Q) (hs : ∀ n (hn : 1 ≤ n) (i : Fin m), ∃ c, (W n hn).Labels (s i) c)
    (hQ : Subgroup.closure (Set.range s) = ⊤) :
    ∃ ρ : (Γ ⧸ (isotopic (∅ : Set Surface)).subgroupOf Γ) →* Q,
      (∀ c : Γ, (c : Surface ≃ₜ Surface) ∈ compactSupport Surface →
        ρ (QuotientGroup.mk c) = 1) ∧
      ∀ q, ∃ f : Γ, (f : Surface ≃ₜ Surface) ∈ orientationPreserving ∧
        ρ (QuotientGroup.mk f) = q := by
  obtain ⟨n, hn, a, Ta, Tb, hab, ha, hb, ua, ub, hprod, hC⟩ := exists_levels hΓ W hW
  exact exists_hom_of_surface (hΓ := isotopic_le_orientationPreserving.trans hΓ) (p := basePoint)
    (W := fun i => Classes Γ (circleGen (n i))) (P := fun i => W (n i) (hn i)) (a := a)
    (b := fun i => baseClass Γ (circleGen (n i))) (hab := hab) (Ta := Ta) (Tb := Tb) (ha := ha)
    (hb := hb) (ua := ua) (ub := ub) (N := orientationPreserving) (hprod := hprod) (hC := hC)
    (hI := fun _ hh i => smul_eq_of_isotopic_one hh (baseClass Γ (circleGen (n i)))) (s := s)
    (hs := fun k i => hs (n k) (hn k) i) (hQ := hQ)

/-- **The mapping class group has a subgroup of index 2**, if the images of every circle are a
system with projections and the twists about the circle are unbounded on it. -/
theorem exists_index_two_of_systems
    (W : ∀ n, 1 ≤ n → Twist.WeakSystem (fixing orientationPreserving basePoint)
      (Classes orientationPreserving (circleGen n)))
    (hW : ∀ n (hn : 1 ≤ n), Unbounded hn (W n hn)) :
    ∃ K : Subgroup MappingClassGroup, K.index = 2 := by
  obtain ⟨n, hn, a, Ta, Tb, hab, ha, hb, ua, ub, hprod, hC⟩ := exists_levels le_rfl W hW
  refine exists_index_two_of_surface (p := basePoint) isotopic_le_orientationPreserving
    (W := fun i => Classes orientationPreserving (circleGen (n i))) (fun i => W (n i) (hn i)) a
    (fun i => baseClass orientationPreserving (circleGen (n i))) hab Ta Tb ha hb ua ub
    (fun f hf => ?_) hC fun _ hh i =>
      smul_eq_of_isotopic_one hh (baseClass orientationPreserving (circleGen (n i)))
  obtain ⟨F, -, hF⟩ := hprod f hf
  exact ⟨F, hF⟩

end HalfPlane

end GroupApproximation.LochNess

end

import GroupApproximation.Aspherical.Exchange
import GroupApproximation.Aspherical.Extension

/-!
# Homotopies that are fixed on a closed set

Let `X` be a compact neighbourhood retract of some `ℝ^ι`, and `A` a closed subset that is a
neighbourhood retract in `X`.

* `exists_push`: the identity of `X` can be deformed, with `A` fixed, to a map that sends a
  neighbourhood of `A` to `A`.
* `WeaklyContractible.homotopicRel`: two maps from `X` to a weakly contractible space that agree on
  `A` are homotopic by a homotopy that is fixed on `A`.
* `homotopicRel_of_loops`: the same for maps to a space `Z` with a surjective covering map `T → Z`
  from a weakly contractible space `T`, if `X` is path connected and locally path connected, both
  maps make all loops contractible, and `A` is connected and not empty.

First push a neighbourhood of `A` to `A`.  Then the two maps agree near `A`, and the homotopy is
given near the closed set `{0, 1} × X ∪ I × A`; the extension theorem does the rest.
-/

namespace GroupApproximation.Aspherical

open Set Metric Topology
open scoped unitInterval

section Push

variable {X T : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace T]

/-- **Pushing a neighbourhood of `A` to `A`.**  Near `A` go from `x` to `r x` along the straight
line in `ℝ^ι`, and retract it to `X`. -/
theorem exists_push (hX : IsEuclideanRetract X) {A : Set X} (hA : IsClosed A)
    (hA' : IsNbhdRetract A) : ∃ (K : C(I × X, X)) (O : Set X), IsOpen O ∧ A ⊆ O ∧
      (∀ x, K (0, x) = x) ∧ (∀ t, ∀ a ∈ A, K (t, a) = a) ∧ ∀ x ∈ O, K (1, x) ∈ A := by
  classical
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  obtain ⟨O, r, hO, hAO, hr, hrA, hr1⟩ := hA'
  have hinj : Function.Injective e := fun x y h ↦
    (he x).2.symm.trans ((congrArg R h).trans (he y).2)
  have : T2Space X := T2Space.of_injective_continuous hinj e.continuous
  -- the straight line from `x` to `r x`
  let l : I × X → (ι → ℝ) := fun p ↦ e p.2 + (p.1 : ℝ) • (e (r p.2) - e p.2)
  have l0 : ∀ (s : I) (x : X), (s : ℝ) = 0 → R (l (s, x)) = x := by
    intro s x hs
    have h : l (s, x) = e x := by
      change e x + (s : ℝ) • (e (r x) - e x) = e x
      rw [hs, zero_smul, add_zero]
    rw [h, (he x).2]
  have l1 : ∀ (s : I) (x : X), (s : ℝ) = 1 → R (l (s, x)) = r x := by
    intro s x hs
    have h : l (s, x) = e (r x) := by
      change e x + (s : ℝ) • (e (r x) - e x) = e (r x)
      rw [hs, one_smul, add_sub_cancel]
    rw [h, (he (r x)).2]
  have lA : ∀ (s : I), ∀ a ∈ A, l (s, a) = e a := by
    intro s a ha
    change e a + (s : ℝ) • (e (r a) - e a) = e a
    rw [hr1 a ha, sub_self, smul_zero, add_zero]
  have hl : ContinuousOn l (Prod.snd ⁻¹' O) := by
    have c0 : MapsTo Prod.snd (Prod.snd ⁻¹' O : Set (I × X)) O := fun _ hp ↦ hp
    have c1 : ContinuousOn (fun p : I × X ↦ r p.2) (Prod.snd ⁻¹' O) :=
      hr.comp continuous_snd.continuousOn c0
    have c2 : Continuous fun p : I × X ↦ e p.2 := e.continuous.comp continuous_snd
    have c3 : Continuous fun p : I × X ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact c2.continuousOn.add
      (c3.continuousOn.smul ((e.continuous.comp_continuousOn c1).sub c2.continuousOn))
  -- the points whose whole line lies in `U`
  let W : Set (I × X) := Prod.snd ⁻¹' O ∩ l ⁻¹' U
  have hW : IsOpen W := hl.isOpen_inter_preimage (hO.preimage continuous_snd) hU
  let N : Set X := (Prod.snd '' Wᶜ)ᶜ
  have hN : IsOpen N := (isClosedMap_snd_of_compactSpace _ hW.isClosed_compl).isOpen_compl
  have hNW : ∀ x ∈ N, ∀ s : I, (s, x) ∈ W := fun x hx s ↦
    by_contra fun h ↦ hx ⟨(s, x), h, rfl⟩
  have hAN : A ⊆ N := by
    rintro a ha ⟨⟨s, x⟩, h, hx⟩
    have hx' : x = a := hx
    have hxA : x ∈ A := by
      rw [hx']
      exact ha
    refine h ⟨hAO hxA, ?_⟩
    change l (s, x) ∈ U
    rw [lA s x hxA]
    exact (he x).1
  -- how far to go along the line
  obtain ⟨τ, O', hO', hAO', h0, h1⟩ := exists_bump hN hA hAN
  let w : X → I := fun x ↦ projIcc 0 1 zero_le_one (1 - τ x)
  have hw : Continuous w := continuous_projIcc.comp (continuous_const.sub τ.continuous)
  have w1 : ∀ x ∈ O', (w x : ℝ) = 1 := by
    intro x hx
    have h : w x = projIcc (0 : ℝ) 1 zero_le_one 1 :=
      congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by rw [h0 x hx, sub_zero])
    exact congrArg Subtype.val (h.trans (projIcc_right zero_le_one))
  have w0 : ∀ x, τ x = 1 → (w x : ℝ) = 0 := by
    intro x hx
    have h : w x = projIcc (0 : ℝ) 1 zero_le_one 0 :=
      congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by rw [hx, sub_self])
    exact congrArg Subtype.val (h.trans (projIcc_left zero_le_one))
  have hO'N : ∀ x ∈ O', x ∈ N := by
    intro x hx
    by_contra hxN
    have h2 : τ x = 1 := (h1 x hxN).self_of_nhds
    exact zero_ne_one ((h0 x hx).symm.trans h2)
  let m : I × X → I × X := fun p ↦
    (⟨(p.1 : ℝ) * (w p.2 : ℝ), unitInterval.mul_mem p.1.2 (w p.2).2⟩, p.2)
  have hm : Continuous m := by
    have c : Continuous fun p : I × X ↦ (p.1 : ℝ) * (w p.2 : ℝ) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (hw.comp continuous_snd))
    exact (c.subtype_mk fun p ↦ unitInterval.mul_mem p.1.2 (w p.2).2).prodMk continuous_snd
  let K : I × X → X := fun p ↦ if p.2 ∈ N then R (l (m p)) else p.2
  have K1 : ∀ p : I × X, p.2 ∈ N → K p = R (l (m p)) := fun p hp ↦ if_pos hp
  have K2 : ∀ p : I × X, (p.1 : ℝ) * (w p.2 : ℝ) = 0 → K p = p.2 := by
    intro p hp
    by_cases h : p.2 ∈ N
    · exact (K1 p h).trans (l0 (m p).1 p.2 hp)
    · exact if_neg h
  have hK : Continuous K := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.2 ∈ N
    · have d1 : MapsTo m (Prod.snd ⁻¹' N) (Prod.snd ⁻¹' O) := fun p hp ↦ (hNW p.2 hp 0).1
      have d2 : MapsTo (fun p ↦ l (m p)) (Prod.snd ⁻¹' N) U :=
        fun p hp ↦ (hNW p.2 hp (m p).1).2
      have c1 : ContinuousOn (fun p ↦ R (l (m p))) (Prod.snd ⁻¹' N) :=
        hR.comp (hl.comp hm.continuousOn d1) d2
      have c3 : Prod.snd ⁻¹' N ∈ 𝓝 p := (hN.preimage continuous_snd).mem_nhds hp
      have c4 : K =ᶠ[𝓝 p] fun p ↦ R (l (m p)) := Filter.mem_of_superset c3 K1
      exact (c1.continuousAt c3).congr c4.symm
    · have c1 : ∀ᶠ p' : I × X in 𝓝 p, τ p'.2 = 1 :=
        (continuous_snd.tendsto p).eventually (h1 p.2 hp)
      have c2 : K =ᶠ[𝓝 p] Prod.snd := c1.mono fun p' hp' ↦ K2 p' (by rw [w0 p'.2 hp', mul_zero])
      exact continuous_snd.continuousAt.congr c2.symm
  refine ⟨⟨K, hK⟩, O', hO', hAO', fun x ↦ ?_, fun t a ha ↦ ?_, fun x hx ↦ ?_⟩
  · have h5 : ((0 : I) : ℝ) = 0 := rfl
    have h6 : ((0 : I) : ℝ) * (w x : ℝ) = 0 := by rw [h5, zero_mul]
    exact K2 (0, x) h6
  · have h : K (t, a) = R (l (m (t, a))) := K1 (t, a) (hAN ha)
    exact h.trans ((congrArg R (lA (m (t, a)).1 a ha)).trans (he a).2)
  · have h : K (1, x) = R (l (m (1, x))) := K1 (1, x) (hO'N x hx)
    have h5 : ((1 : I) : ℝ) = 1 := rfl
    have h6 : ((1 : I) : ℝ) * (w x : ℝ) = 1 := by rw [h5, w1 x hx, one_mul]
    have h2 : R (l (m (1, x))) = r x := l1 (m (1, x)).1 x h6
    have h3 : K (1, x) ∈ A := by
      rw [h, h2]
      exact hrA (hNW x (hO'N x hx) 0).1
    exact h3

/-- The extension theorem for a map that is given over a neighbourhood of `A`. -/
theorem WeaklyContractible.exists_extension_of_nbhd (hX : IsEuclideanRetract X) {A O : Set X}
    (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) {s : Set T} (hs : WeaklyContractible s)
    {f : X → T} (hf : ContinuousOn f O) (hfs : MapsTo f O s) :
    ∃ g : C(X, T), (∀ x, g x ∈ s) ∧ ∀ a ∈ A, g a = f a := by
  obtain ⟨ι, _, K, L, j, ρ, hK, hLK, hL, hρ, hρO, hj, hjA⟩ := exists_grid hX hA hO hAO
  have hsub : (⋃ c ∈ L, cell c) ⊆ ⋃ c ∈ K, cell c := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨c, hLK hc, hzc⟩
  have hO' : MapsTo ρ (⋃ c ∈ L, cell c) O := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    exact hρO c hc hzc
  obtain ⟨g, hg, hgs, hgf⟩ := exists_carried (fun _ ↦ s) (fun _ _ _ ↦ Subset.rfl) K hK
    (fun _ _ ↦ hs) _ L (fun z ↦ f (ρ z)) rfl hLK hL (hf.comp (hρ.mono hsub) hO')
    fun c hc z hz ↦ hfs (hρO c hc hz)
  have hmaps : ∀ x, j x ∈ ⋃ c ∈ K, cell c := by
    intro x
    obtain ⟨-, c, hc, h⟩ := hj x
    exact mem_iUnion₂.2 ⟨c, hc, h⟩
  have hG : Continuous fun x ↦ g (j x) := hg.comp_continuous j.continuous hmaps
  refine ⟨⟨_, hG⟩, fun x ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨-, c, hc, h⟩ := hj x
    exact hgs c hc h
  · obtain ⟨c, hc, h⟩ := hjA a ha
    have h5 : g (j a) = f (ρ (j a)) := hgf (mem_iUnion₂.2 ⟨c, hc, h⟩)
    exact h5.trans (congrArg f (hj a).1)

/-- Two maps to a weakly contractible space that agree near `A` are homotopic relative to `A`. -/
theorem WeaklyContractible.homotopicRel_of_nbhd (hX : IsEuclideanRetract X) {A O : Set X}
    (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) (hT : WeaklyContractible (univ : Set T))
    (f₀ f₁ : C(X, T)) (h : ∀ x ∈ O, f₀ x = f₁ x) : f₀.HomotopicRel f₁ A := by
  have h0 : Continuous fun p : I × X ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have e0 : ((0 : I) : ℝ) < 1 / 2 := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have e1 : (1 / 2 : ℝ) < ((1 : I) : ℝ) := by
    change (1 / 2 : ℝ) < 1
    norm_num
  let g : I × X → T := fun p ↦ if (p.1 : ℝ) < 1 / 2 then f₀ p.2 else f₁ p.2
  have hgO : ∀ p : I × X, p.2 ∈ O → g p = f₀ p.2 := by
    intro p hp
    by_cases h' : (p.1 : ℝ) < 1 / 2
    · exact if_pos h'
    · exact (if_neg h').trans (h p.2 hp).symm
  -- the ends of the cylinder and the part over `A`, and a neighbourhood
  let B : Set (I × X) := ({p | p.1 = 0} ∪ {p | p.1 = 1}) ∪ Prod.snd ⁻¹' A
  have hB : IsClosed B := ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)).union (hA.preimage continuous_snd)
  have hP1 : IsOpen {p : I × X | (p.1 : ℝ) ≠ 1 / 2} := isOpen_ne_fun h0 continuous_const
  have hP2 : IsOpen (Prod.snd ⁻¹' O : Set (I × X)) := hO.preimage continuous_snd
  have hBP : B ⊆ {p : I × X | (p.1 : ℝ) ≠ 1 / 2} ∪ Prod.snd ⁻¹' O := by
    rintro ⟨t, x⟩ ((ht | ht) | hx)
    · have ht' : t = 0 := ht
      subst ht'
      exact Or.inl e0.ne
    · have ht' : t = 1 := ht
      subst ht'
      exact Or.inl e1.ne'
    · exact Or.inr (hAO hx)
  have hg1 : ContinuousOn g {p : I × X | (p.1 : ℝ) ≠ 1 / 2} :=
    continuousOn_halves (f₀.continuous.comp continuous_snd) (f₁.continuous.comp continuous_snd)
  have hg2 : ContinuousOn g (Prod.snd ⁻¹' O) :=
    (f₀.continuous.comp continuous_snd).continuousOn.congr hgO
  obtain ⟨H, -, hH⟩ := WeaklyContractible.exists_extension_of_nbhd
    (isEuclideanRetract_interval.prod hX) hB (hP1.union hP2) hBP hT
    (hg1.union_of_isOpen hg2 hP1 hP2) fun _ _ ↦ mem_univ _
  exact ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun x ↦ (hH (0, x) (Or.inl (Or.inl rfl))).trans (if_pos e0)
    map_one_left := fun x ↦ (hH (1, x) (Or.inl (Or.inr rfl))).trans (if_neg (not_lt.2 e1.le))
    prop' := fun t a ha ↦ (hH (t, a) (Or.inr ha)).trans (hgO (t, a) (hAO ha)) }⟩

/-- **Two maps to a weakly contractible space that agree on `A` are homotopic relative to `A`.** -/
theorem WeaklyContractible.homotopicRel (hX : IsEuclideanRetract X) {A : Set X} (hA : IsClosed A)
    (hA' : IsNbhdRetract A) (hT : WeaklyContractible (univ : Set T)) (f₀ f₁ : C(X, T))
    (h : ∀ a ∈ A, f₀ a = f₁ a) : f₀.HomotopicRel f₁ A := by
  obtain ⟨K, O, hO, hAO, K0, KA, K1⟩ := exists_push hX hA hA'
  let φ : C(X, X) :=
    ⟨fun x ↦ K (1, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h0 : ∀ f : C(X, T), f.HomotopicRel (f.comp φ) A := fun f ↦ ⟨{
    toFun := fun p ↦ f (K p)
    continuous_toFun := f.continuous.comp K.continuous
    map_zero_left := fun x ↦ congrArg f (K0 x)
    map_one_left := fun _ ↦ rfl
    prop' := fun t a ha ↦ congrArg f (KA t a ha) }⟩
  have h1 : (f₀.comp φ).HomotopicRel (f₁.comp φ) A :=
    WeaklyContractible.homotopicRel_of_nbhd hX hA hO hAO hT _ _ fun x hx ↦ h _ (K1 x hx)
  exact (h0 f₀).trans (h1.trans (h0 f₁).symm)

end Push

section Loops

variable {X T Z : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [TopologicalSpace T] [TopologicalSpace Z] {q : T → Z}

/-- Let `X` be path connected and locally path connected.  A map `f` that makes all loops at `x₀`
contractible lifts to every covering space that has a point `t₀` over `f x₀`, and the lift sends
`x₀` to `t₀`. -/
theorem exists_lift_of_null (hq : IsCoveringMap q) (f : C(X, Z)) {x₀ : X} {t₀ : T}
    (ht₀ : q t₀ = f x₀)
    (hf : ∀ γ : Path x₀ x₀, (γ.map f.continuous).Homotopic (Path.refl (f x₀))) :
    ∃ F : C(X, T), F x₀ = t₀ ∧ ∀ x, q (F x) = f x := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := x₀)
    (e₀ := t₀) ht₀ (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
        Path.Homotopic.Quotient.mk_surjective g.toPath
      subst hγ
      have h1 : FundamentalGroup.map f x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
        Path.Homotopic.Quotient.eq.mpr (hf γ)
      rw [h1]
      exact one_mem _)
  exact ⟨F, hF0, fun x ↦ congrFun hF x⟩

/-- **Maps to a space with a weakly contractible covering space.**  Let `X` be path connected and
locally path connected, and let `x₀` be a point of the connected set `A`.  Two maps that agree on
`A` and make all loops at `x₀` contractible are homotopic relative to `A`. -/
theorem homotopicRel_of_loops [CompactSpace X] (hX : IsEuclideanRetract X) (hq : IsCoveringMap q)
    (hq' : Function.Surjective q) (hT : WeaklyContractible (univ : Set T)) {A : Set X}
    (hA : IsClosed A) (hA' : IsNbhdRetract A) (hAc : IsPreconnected A) {x₀ : X} (hx₀ : x₀ ∈ A)
    (f₀ f₁ : C(X, Z)) (h : ∀ a ∈ A, f₀ a = f₁ a)
    (h0 : ∀ γ : Path x₀ x₀, (γ.map f₀.continuous).Homotopic (Path.refl (f₀ x₀)))
    (h1 : ∀ γ : Path x₀ x₀, (γ.map f₁.continuous).Homotopic (Path.refl (f₁ x₀))) :
    f₀.HomotopicRel f₁ A := by
  obtain ⟨t₀, ht₀⟩ := hq' (f₀ x₀)
  obtain ⟨F₀, a0, b0⟩ := exists_lift_of_null hq f₀ ht₀ h0
  obtain ⟨F₁, a1, b1⟩ := exists_lift_of_null hq f₁ (ht₀.trans (h x₀ hx₀)) h1
  have h2 : EqOn F₀ F₁ A := hq.eqOn_of_comp_eqOn hAc F₀.continuous.continuousOn
    F₁.continuous.continuousOn (fun a ha ↦ (b0 a).trans ((h a ha).trans (b1 a).symm)) hx₀
    (a0.trans a1.symm)
  have h3 := (WeaklyContractible.homotopicRel hX hA hA' hT F₀ F₁ h2).comp_continuousMap
    (⟨q, hq.continuous⟩ : C(T, Z))
  have c0 : (⟨q, hq.continuous⟩ : C(T, Z)).comp F₀ = f₀ := ContinuousMap.ext b0
  have c1 : (⟨q, hq.continuous⟩ : C(T, Z)).comp F₁ = f₁ := ContinuousMap.ext b1
  rw [c0, c1] at h3
  exact h3

end Loops

end GroupApproximation.Aspherical

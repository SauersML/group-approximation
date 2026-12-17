/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GroupApproximation.BieriCentre.CubeAct
import GroupApproximation.BieriCentre.CubeTop
import GroupApproximation.BieriCentre.FPGroup

/-!
# The groups `Gam P F Ω S S` are of type `FP_n` for all `n`

* `GroupFP.of_pred`: the criterion for type `FP_n`, for one set of cells with a boundary map.
* `stab_fp`: the stabilizer of a cell is of type `FP_n` for all `n`, if all groups `Tri P T` are;
  the proof shows that it is isomorphic to one of them.
* `exists_reps`: the cells whose tops have at most `r` breakpoints form finitely many orbits.
* `gam_diag_fp`: let `F` and `Ω` have marked partitions with the properties `Marks`, and let `S` be
  a finite subset of `Ω`. Then `Gam P F Ω S S` is of type `FP_n` for all `n`, if all groups
  `Tri P T` are.
-/

set_option autoImplicit false

namespace BieriCentre

open Finsupp

/-! ## The criterion -/

section Criterion

variable {W : Type}

lemma sum_singles (z : W →₀ ℤ) : z = ∑ c ∈ z.support, z c • single c (1 : ℤ) := by
  have h : ∑ c ∈ z.support, single c (z c) = z := Finsupp.sum_single z
  conv_lhs => rw [← h]
  exact Finset.sum_congr rfl fun c _ => by simp

lemma lin_supp {W' : Type} {Q : W → Prop} {Q' : W' → Prop} (f : (W →₀ ℤ) →ₗ[ℤ] (W' →₀ ℤ))
    (h : ∀ w, Q w → ∀ c ∈ (f (single w 1)).support, Q' c) {z : W →₀ ℤ}
    (hz : ∀ w ∈ z.support, Q w) : ∀ c ∈ (f z).support, Q' c := by
  have h1 : f z ∈ Finsupp.supported ℤ ℤ {c | Q' c} := by
    rw [sum_singles z, map_sum]
    refine Submodule.sum_mem _ fun c hc => ?_
    rw [map_zsmul]
    exact zsmul_mem ((Finsupp.mem_supported ℤ _).2 fun c' hc' =>
      h c (hz c hc) c' (Finset.mem_coe.1 hc')) _
  exact fun c hc => (Finsupp.mem_supported ℤ _).1 h1 (Finset.mem_coe.2 hc)

lemma lin_congr {A : Type} [AddCommGroup A] {Q : W → Prop} {f g : (W →₀ ℤ) →+ A}
    (h : ∀ w, Q w → f (single w 1) = g (single w 1)) {z : W →₀ ℤ}
    (hz : ∀ w ∈ z.support, Q w) : f z = g z := by
  rw [sum_singles z, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [map_zsmul, map_zsmul, h c (hz c hc)]

/-- **The criterion.** The cells of dimension `i` are the members `w` of `W` with `Q i w`. All
conditions on the boundary map `D` concern such cells only. -/
theorem GroupFP.of_pred {G : Type} [Group G] (n : ℕ) [MulAction G W] (Q : ℕ → W → Prop)
    (hQG : ∀ i (g : G) w, Q i w → Q i (g • w)) (D : (W →₀ ℤ) →ₗ[ℤ] (W →₀ ℤ))
    (hDG : ∀ i (g : G) w, Q (i + 1) w →
      D (single (g • w) 1) = (D (single w 1)).mapDomain (g • ·))
    (hDQ : ∀ i w, Q (i + 1) w → ∀ c ∈ (D (single w 1)).support, Q i c)
    (hD1 : ∀ w, Q 1 w → aug W (D (single w 1)) = 0)
    (hDD : ∀ i w, Q (i + 1 + 1) w → D (D (single w 1)) = 0)
    (orb : ∀ i ≤ n, ∃ E : Set W, E.Finite ∧ ∀ w, Q i w → ∃ g : G, ∃ e ∈ E, g • e = w)
    (stab : ∀ i ≤ n, ∀ w, Q i w → GroupFP (n - i) (MulAction.stabilizer G w))
    (ne : ∃ w, Q 0 w)
    (ex0 : 0 < n → ∀ z : W →₀ ℤ, (∀ c ∈ z.support, Q 0 c) → aug W z = 0 →
      ∃ c : W →₀ ℤ, (∀ w ∈ c.support, Q 1 w) ∧ D c = z)
    (ex : ∀ i, i + 1 < n → ∀ z : W →₀ ℤ, (∀ c ∈ z.support, Q (i + 1) c) → D z = 0 →
      ∃ c : W →₀ ℤ, (∀ w ∈ c.support, Q (i + 1 + 1) w) ∧ D c = z) : GroupFP n G := by
  classical
  let X : ℕ → SubMulAction G W := fun i =>
    { carrier := {w | Q i w}
      smul_mem' := by
        intro g w h
        exact hQG i g w h }
  let inc : ∀ i, (X i →₀ ℤ) →ₗ[ℤ] (W →₀ ℤ) := fun i =>
    Finsupp.lmapDomain ℤ ℤ (Subtype.val : X i → W)
  let res : ∀ i, (W →₀ ℤ) →+ (X i →₀ ℤ) := fun i =>
    Finsupp.subtypeDomainAddMonoidHom (p := fun w => w ∈ X i)
  have inc_supp : ∀ i c, ∀ w ∈ (inc i c).support, Q i w := by
    intro i c w hw
    change w ∈ (Finsupp.mapDomain (Subtype.val : X i → W) c).support at hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact x.2
  have inc_inj : ∀ i, Function.Injective (inc i) := fun i =>
    Finsupp.mapDomain_injective Subtype.val_injective
  have inc_res : ∀ i, ∀ c : W →₀ ℤ, (∀ w ∈ c.support, Q i w) → inc i (res i c) = c := by
    intro i c hc
    refine Finsupp.ext fun w => ?_
    change Finsupp.mapDomain (Subtype.val : X i → W) (res i c) w = c w
    by_cases hw : Q i w
    · exact Finsupp.mapDomain_apply Subtype.val_injective (res i c) ⟨w, hw⟩
    · refine (Finsupp.mapDomain_notin_range (res i c) w ?_).trans ?_
      · rintro ⟨x, rfl⟩
        exact hw x.2
      · by_contra h
        exact hw (hc w (Finsupp.mem_support_iff.2 (Ne.symm h)))
  have inc_smul : ∀ i (g : G) (c : X i →₀ ℤ), inc i (c.mapDomain (g • ·)) =
      (inc i c).mapDomain (g • ·) := by
    intro i g c
    exact (Finsupp.mapDomain_comp (f := fun x : X i => g • x) (g := (Subtype.val : X i → W))
      (v := c)).symm.trans
      (Finsupp.mapDomain_comp (f := (Subtype.val : X i → W)) (g := fun x : W => g • x) (v := c))
  let d : ∀ i, (X (i + 1) →₀ ℤ) →+ (X i →₀ ℤ) := fun i =>
    (res i).comp (D.toAddMonoidHom.comp (inc (i + 1)).toAddMonoidHom)
  have hd : ∀ i c, inc i (d i c) = D (inc (i + 1) c) := fun i c =>
    inc_res i _ (lin_supp D (hDQ i) (inc_supp (i + 1) c))
  have aug_inc : ∀ i (c : X i →₀ ℤ), aug W (inc i c) = aug (X i) c := fun i c =>
    aug_mapDomain _ c
  refine GroupFP.of_exact n (fun i => X i) ?_ ?_ d ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨E, hE, hE'⟩ := orb i hi
    have : Finite {e : E // Q i e.1} := by
      have := hE.to_subtype
      infer_instance
    refine Finite.of_surjective (fun e : {e : E // Q i e.1} =>
      (Quotient.mk'' (⟨e.1.1, e.2⟩ : X i) : MulAction.orbitRel.Quotient G (X i))) ?_
    intro q
    induction q using Quotient.inductionOn' with
    | h w =>
      obtain ⟨g, e, he, hw⟩ := hE' w.1 w.2
      have he' : e = g⁻¹ • w.1 := by rw [← hw, inv_smul_smul]
      have hQe : Q i e := by
        rw [he']
        exact hQG i g⁻¹ w.1 w.2
      refine ⟨⟨⟨e, he⟩, hQe⟩, Quotient.sound' ?_⟩
      exact MulAction.orbitRel_apply.2 ⟨g⁻¹, Subtype.ext he'.symm⟩
  · intro i hi x
    rw [SubMulAction.stabilizer_of_subMul]
    exact stab i hi x.1 x.2
  · intro i g c
    apply inc_inj i
    rw [hd, inc_smul, inc_smul, hd]
    refine lin_congr (Q := Q (i + 1))
      (f := D.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom (g • · : W → W)))
      (g := (Finsupp.mapDomain.addMonoidHom (g • · : W → W)).comp D.toAddMonoidHom)
      (fun w hw => ?_) (inc_supp (i + 1) c)
    change D (Finsupp.mapDomain _ (single w 1)) = Finsupp.mapDomain _ (D (single w 1))
    rw [Finsupp.mapDomain_single]
    exact hDG i g w hw
  · obtain ⟨w, hw⟩ := ne
    exact ⟨⟨w, hw⟩⟩
  · intro c
    rw [← aug_inc, hd]
    exact lin_congr (Q := Q 1) (f := (aug W).comp D.toAddMonoidHom) (g := 0)
      (fun w hw => hD1 w hw) (inc_supp 1 c)
  · intro i c
    apply inc_inj i
    rw [hd, hd, map_zero]
    exact lin_congr (Q := Q (i + 1 + 1)) (f := D.toAddMonoidHom.comp D.toAddMonoidHom) (g := 0)
      (fun w hw => hDD i w hw) (inc_supp (i + 1 + 1) c)
  · intro hn z hz
    obtain ⟨c, hc, h⟩ := ex0 hn (inc 0 z) (inc_supp 0 z) (by rw [aug_inc, hz])
    refine ⟨res 1 c, inc_inj 0 ?_⟩
    exact (hd 0 _).trans ((congrArg D (inc_res 1 c hc)).trans h)
  · intro i hi z hz
    obtain ⟨c, hc, h⟩ := ex i hi (inc (i + 1) z) (inc_supp (i + 1) z) (by
      rw [← hd, hz, map_zero])
    refine ⟨res (i + 1 + 1) c, inc_inj (i + 1) ?_⟩
    rw [hd, inc_res (i + 1 + 1) c hc, h]

/-- Finitely many values of a function have finitely many representatives. -/
lemma exists_finite_reps {γ : Type} (f : W → γ) (E : Finset γ) :
    ∀ Q : W → Prop, (∀ w, Q w → f w ∈ E) →
      ∃ E' : Set W, E'.Finite ∧ ∀ w, Q w → ∃ e ∈ E', Q e ∧ f e = f w := by
  classical
  induction E using Finset.induction_on with
  | empty => exact fun Q h => ⟨∅, Set.finite_empty, fun w hw => absurd (h w hw) (by simp)⟩
  | insert k E _ ih =>
    intro Q h
    obtain ⟨E₁, h1, h2⟩ := ih (fun w => Q w ∧ f w ≠ k) fun w hw =>
      (Finset.mem_insert.1 (h w hw.1)).resolve_left hw.2
    by_cases hk : ∃ w, Q w ∧ f w = k
    · obtain ⟨w₀, h3, h4⟩ := hk
      refine ⟨insert w₀ E₁, h1.insert w₀, fun w hw => ?_⟩
      by_cases h5 : f w = k
      · exact ⟨w₀, Set.mem_insert _ _, h3, h4.trans h5.symm⟩
      · obtain ⟨e, he, h6, h7⟩ := h2 w ⟨hw, h5⟩
        exact ⟨e, Set.mem_insert_of_mem _ he, h6.1, h7⟩
    · refine ⟨E₁, h1, fun w hw => ?_⟩
      obtain ⟨e, he, h6, h7⟩ := h2 w ⟨hw, fun h5 => hk ⟨w, hw, h5⟩⟩
      exact ⟨e, he, h6.1, h7⟩

end Criterion

section Cells

variable {ι R H : Type} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}
  {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω}
  {K : Marks F Ω H} {S : Finset ι}

/-! ## Stabilizers -/

lemma mvC_one_fix (g : Amb ι R) {y : Pt ι R H} (hy : GoodPt P K S y) {u : Amb ι R}
    (hu : u ∈ y.2) (L : List ι) :
    mvC K g 1 (y, L) = (y, L) ↔ u⁻¹ * g * u ∈ (Tri P (Tt K S y.1) : Subgroup (Amb ι R)) := by
  have h0 : (perm (1 : F).1 : Amb ι R) = 1 := perm_one
  constructor
  · intro h
    have h1 : mv g (1 : F).1 y.2 = y.2 := congrArg (fun c : Cell ι R H => c.1.2) h
    have h2 : g⁻¹ * u * perm (1 : F).1 ∈ y.2 := by
      have h3 : u ∈ mv g (1 : F).1 y.2 := by rw [h1]; exact hu
      exact h3
    have h3 := Subgroup.inv_mem _ (hy.inv_mul hu h2)
    have h4 : (u⁻¹ * (g⁻¹ * u * perm (1 : F).1))⁻¹ = u⁻¹ * g * u := by
      rw [h0]
      group
    rwa [h4] at h3
  · intro h
    refine Prod.ext (Prod.ext ?_ ?_) (List.map_id L)
    · exact congrArg (fun p : Equiv.Perm H => p y.1) (map_one K.act)
    · change mv g (1 : F).1 y.2 = y.2
      rw [hy.eq_co hu]
      ext w
      change u⁻¹ * (g⁻¹ * w * perm (1 : F).1) ∈ Tri P _ ↔ u⁻¹ * w ∈ Tri P _
      have h1 : u⁻¹ * (g⁻¹ * w * perm (1 : F).1) = (u⁻¹ * g * u)⁻¹ * (u⁻¹ * w) := by
        rw [h0]
        group
      rw [h1]
      exact Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ h)

/-- If all groups `Tri P T` are of type `FP_n` for all `n`, so is the stabilizer of a cell: it is
isomorphic to one of them. -/
lemma stab_fp [Nontrivial R]
    (hT : ∀ (T : Finset ι) (n : ℕ), GroupFP n (Tri P T : Subgroup (Amb ι R)))
    {c : Cell ι R H} (hc : GoodCell P K S c)
    (St : Subgroup (Gam P F Ω hΩ S S : Subgroup (Amb ι R)))
    (hSt : ∀ g, g ∈ St ↔ mvC K g.1 (prj P F Ω hΩ S g) c = c) (n : ℕ) : GroupFP n St := by
  classical
  obtain ⟨y, L⟩ := c
  have hy : GoodPt P K S y := hc.1
  obtain ⟨u, hu⟩ := hy.nonempty
  obtain ⟨T₀, hT₀, hu₀⟩ := hy.mem_tri hu
  have hAct : ∀ t ∈ (Tri P (Tt K S y.1) : Subgroup (Amb ι R)),
      Act P Ω S (u * t * u⁻¹) (1 : F) := by
    intro t ht
    refine ⟨fun _ _ => rfl, T₀ ∪ Tt K S y.1, fun x hx =>
      (Finset.mem_union.1 hx).elim (hT₀ x) Tt_mem, u * t * u⁻¹, ?_, ?_⟩
    · have h1 := tri_mono (P := P) (R := R) (T := T₀) (T' := T₀ ∪ Tt K S y.1)
        Finset.subset_union_left hu₀
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1
        (tri_mono Finset.subset_union_right ht)) (Subgroup.inv_mem _ h1)
    · have h0 : (perm (1 : F).1 : Amb ι R) = 1 := perm_one
      rw [h0, mul_one]
  have hmem : ∀ t (ht : t ∈ (Tri P (Tt K S y.1) : Subgroup (Amb ι R))),
      (⟨u * t * u⁻¹, (hAct t ht).mem⟩ : (Gam P F Ω hΩ S S : Subgroup (Amb ι R))) ∈ St := by
    intro t ht
    have h1 : u⁻¹ * (u * t * u⁻¹) * u = t := by group
    have h2 : prj P F Ω hΩ S ⟨u * t * u⁻¹, (hAct t ht).mem⟩ = 1 :=
      (prj_spec (hΩ := hΩ) (⟨u * t * u⁻¹, (hAct t ht).mem⟩ :
        (Gam P F Ω hΩ S S : Subgroup (Amb ι R)))).unique (hAct t ht)
    rw [hSt, h2, mvC_one_fix _ hy hu]
    change u⁻¹ * (u * t * u⁻¹) * u ∈ Tri P (Tt K S y.1)
    rw [h1]
    exact ht
  let φ : (Tri P (Tt K S y.1) : Subgroup (Amb ι R)) →* St :=
    { toFun := fun t => ⟨⟨u * t.1 * u⁻¹, (hAct t.1 t.2).mem⟩, hmem t.1 t.2⟩
      map_one' := Subtype.ext (Subtype.ext (by
        change u * 1 * u⁻¹ = 1
        group))
      map_mul' := fun t t' => Subtype.ext (Subtype.ext (by
        change u * (t.1 * t'.1) * u⁻¹ = u * t.1 * u⁻¹ * (u * t'.1 * u⁻¹)
        group)) }
  have hφ : Function.Bijective φ := by
    constructor
    · intro t t' h
      have h1 : u * t.1 * u⁻¹ = u * t'.1 * u⁻¹ :=
        congrArg (fun g : St => (g.1.1 : Amb ι R)) h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    · rintro ⟨g, hg⟩
      have h1 := (hSt g).1 hg
      have h2 : K.act (prj P F Ω hΩ S g) y.1 = y.1 :=
        congrArg (fun c : Cell ι R H => c.1.1) h1
      rw [K.free _ _ h2, mvC_one_fix _ hy hu] at h1
      refine ⟨⟨u⁻¹ * g.1 * u, h1⟩, Subtype.ext (Subtype.ext ?_)⟩
      change u * (u⁻¹ * g.1 * u) * u⁻¹ = g.1
      group
  exact GroupFP.of_mulEquiv (MulEquiv.ofBijective φ hφ).symm (hT _ n)

/-! ## Orbits -/

/-- Two cells that look the same on a common partition lie in one orbit. -/
lemma same_orbit (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) {c c' : Cell ι R H} (hc : GoodCell P K S c)
    (hc' : GoodCell P K S c') {k : H} {b b' : F} (hk : K.act b c.1.1 = k)
    (hk' : K.act b' c'.1.1 = k) (hS : ∀ x ∈ S, ∃ x' ∈ S, b'.1 x' = b.1 x)
    (h1 : ∀ m ∈ c.2, ∃ m' ∈ c'.2, b'.1 m' = b.1 m)
    (h2 : ∀ m' ∈ c'.2, ∃ m ∈ c.2, b.1 m = b'.1 m') :
    ∃ (g : Amb ι R) (a : F), Act P Ω S g a ∧ mvC K g a c = c' := by
  classical
  obtain ⟨⟨h, D⟩, L⟩ := c
  obtain ⟨⟨h', D'⟩, L'⟩ := c'
  replace hk : K.act b h = k := hk
  replace hk' : K.act b' h' = k := hk'
  replace h1 : ∀ m ∈ L, ∃ m' ∈ L', b'.1 m' = b.1 m := h1
  replace h2 : ∀ m' ∈ L', ∃ m ∈ L, b.1 m = b'.1 m' := h2
  obtain ⟨u, hu⟩ := hc.1.nonempty
  obtain ⟨u', hu'⟩ := hc'.1.nonempty
  obtain ⟨T, hT, huT⟩ := hc.1.mem_tri hu
  obtain ⟨T', hT', huT'⟩ := hc'.1.mem_tri hu'
  have ha : ∀ x x', b'.1 x' = b.1 x → (b'⁻¹ * b).1 x = x' := by
    intro x x' h3
    change b'.1.symm (b.1 x) = x'
    rw [← h3]
    exact b'.1.symm_apply_apply x'
  have haS : ∀ x ∈ S, (b'⁻¹ * b).1 x = x := by
    refine fix_of_maps _ S fun x hx => ?_
    obtain ⟨x', hx', h3⟩ := hS x hx
    rw [ha x x' h3]
    exact hx'
  have hah : K.act (b'⁻¹ * b) h = h' := by
    rw [map_mul, map_inv]
    change (K.act b').symm (K.act b h) = h'
    rw [hk, ← hk']
    exact (K.act b').symm_apply_apply h'
  have haL : L.map (b'⁻¹ * b).1 = L' := by
    refine Cliques.sorted_ext (ty := fun x : ι => x) _ _
      (List.pairwise_map.2 (hc.2.2.imp fun h => (b'⁻¹ * b).1.lt_iff_lt.2 h)) hc'.2.2 fun w => ?_
    constructor
    · intro hw
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw
      obtain ⟨m', hm', h3⟩ := h1 m hm
      have h4 := ha m m' h3
      rw [h4]
      exact hm'
    · intro hw
      obtain ⟨m, hm, h3⟩ := h2 w hw
      exact List.mem_map.2 ⟨m, hm, ha m w h3.symm⟩
  refine ⟨u' * perm (b'⁻¹ * b).1 * u⁻¹, b'⁻¹ * b, ⟨haS,
    T' ∪ T.map (b'⁻¹ * b).1.toEquiv.toEmbedding, fun x hx =>
      (Finset.mem_union.1 hx).elim (hT' x) (map_out hΩ haS hT x),
    u' * (perm (b'⁻¹ * b).1 * u⁻¹ * (perm (b'⁻¹ * b).1)⁻¹),
    Subgroup.mul_mem _ (tri_mono Finset.subset_union_left huT')
      (tri_mono Finset.subset_union_right (perm_conj _ (Subgroup.inv_mem _ huT))), by group⟩, ?_⟩
  refine Prod.ext (Prod.ext hah ?_) haL
  have h3 : D = co P u (Tt K S h) := hc.1.eq_co hu
  have h4 : D' = co P u' (Tt K S h') := hc'.1.eq_co hu'
  change mv _ (b'⁻¹ * b).1 D = D'
  have h5 : u' * perm (b'⁻¹ * b).1 * u⁻¹ * u * (perm (b'⁻¹ * b).1)⁻¹ = u' := by group
  rw [h3, h4, mv_co, h5, ← Tt_act haS, hah]

/-- The cells whose tops have at most `r` breakpoints form finitely many orbits. -/
lemma exists_reps (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) (r q : ℕ) :
    ∃ E : Set (Cell ι R H), E.Finite ∧ ∀ c, Low' P K S r q c →
      ∃ (g : Amb ι R) (a : F), Act P Ω S g a ∧ ∃ e ∈ E, mvC K g a e = c := by
  classical
  obtain ⟨k₀, _⟩ := K.cover ∅ (by simp)
  -- one partition for each number of breakpoints
  have h1 : ∀ n : ℕ, ∃ k : H, ∀ h, (K.B h).card = n → ∃ b : F, K.act b h = k := by
    intro n
    by_cases hn : ∃ k, (K.B k).card = n
    · obtain ⟨k, hk⟩ := hn
      exact ⟨k, fun h hh => K.orbit h k (hh.trans hk.symm)⟩
    · exact ⟨k₀, fun h hh => absurd ⟨h, hh⟩ hn⟩
  choose kk hkk using h1
  have h2 : ∀ c : Cell ι R H, ∃ b : F, K.act b c.1.1 = kk (K.B c.1.1).card :=
    fun c => hkk _ _ rfl
  choose β hβ using h2
  let U : Finset ι := (Finset.range (r + 1)).biUnion fun n => K.B (kk n) ∪ K.M (kk n)
  let f : Cell ι R H → ℕ × Finset ι × Finset ι := fun c =>
    ((K.B c.1.1).card, S.image (β c).1, (c.2.map (β c).1).toFinset)
  obtain ⟨E, hE, hE'⟩ := exists_finite_reps f
    (Finset.range (r + 1) ×ˢ U.powerset ×ˢ U.powerset) (Low' P K S r q) (fun c hc => by
      obtain ⟨h3, _, h5⟩ := hc
      have h6 : (K.B c.1.1).card ∈ Finset.range (r + 1) := by
        have h7 : (K.B c.1.1).card + c.2.length ≤ r := h5
        rw [Finset.mem_range]
        omega
      refine Finset.mem_product.2 ⟨h6, Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_,
        Finset.mem_powerset.2 ?_⟩⟩
      · intro x hx
        change x ∈ S.image (β c).1 at hx
        change x ∈ (Finset.range (r + 1)).biUnion fun n => K.B (kk n) ∪ K.M (kk n)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_biUnion.2 ⟨_, h6, Finset.mem_union_left _ ?_⟩
        rw [← hβ c]
        exact (K.B_act (β c) c.1.1 s).2 (h3.1.1 hs)
      · intro x hx
        change x ∈ (c.2.map (β c).1).toFinset at hx
        change x ∈ (Finset.range (r + 1)).biUnion fun n => K.B (kk n) ∪ K.M (kk n)
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        refine Finset.mem_biUnion.2 ⟨_, h6, Finset.mem_union_right _ ?_⟩
        rw [← hβ c]
        exact (K.M_act (β c) c.1.1 m).2 (h3.2.1.1 m hm))
  refine ⟨E, hE, fun c hc => ?_⟩
  obtain ⟨e, he, h3, h4⟩ := hE' c hc
  have h5 : (K.B e.1.1).card = (K.B c.1.1).card := congrArg Prod.fst h4
  have h6 : S.image (β e).1 = S.image (β c).1 :=
    congrArg (fun p : ℕ × Finset ι × Finset ι => p.2.1) h4
  have h7 : (e.2.map (β e).1).toFinset = (c.2.map (β c).1).toFinset :=
    congrArg (fun p : ℕ × Finset ι × Finset ι => p.2.2) h4
  obtain ⟨g, a, h8, h9⟩ := same_orbit hΩ h3.1 hc.1 (k := kk (K.B c.1.1).card) (b := β e)
    (b' := β c) (by rw [hβ e, h5]) (hβ c) (fun x hx => by
      have h10 : (β e).1 x ∈ S.image (β c).1 := by
        rw [← h6]
        exact Finset.mem_image_of_mem _ hx
      obtain ⟨x', hx', h11⟩ := Finset.mem_image.1 h10
      exact ⟨x', hx', h11⟩) (fun m hm => by
      have h10 : (β e).1 m ∈ (c.2.map (β c).1).toFinset := by
        rw [← h7]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)
      obtain ⟨m', hm', h11⟩ := List.mem_map.1 (List.mem_toFinset.1 h10)
      exact ⟨m', hm', h11⟩) (fun m hm => by
      have h10 : (β c).1 m ∈ (e.2.map (β e).1).toFinset := by
        rw [h7]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)
      obtain ⟨m', hm', h11⟩ := List.mem_map.1 (List.mem_toFinset.1 h10)
      exact ⟨m', hm', h11⟩)
  exact ⟨g, a, h8, e, he, h9⟩

/-! ## The end -/

omit [LinearOrder ι] in
lemma aug_eq_augc (z : Ch ι R H) : aug (Cell ι R H) z = augc z :=
  lin_congr (Q := fun _ => True) (f := aug (Cell ι R H))
    (g := (augc : Ch ι R H →ₗ[ℤ] ℤ).toAddMonoidHom)
    (fun w _ => (aug_single w 1).trans (augc_single w 1).symm) fun _ _ => trivial

/-- **The groups `Gam P F Ω S S` are `FP_n` for all `n`.** -/
theorem gam_diag_fp [Nontrivial R] (K : Marks F Ω H)
    (hT : ∀ (T : Finset ι) (n : ℕ), GroupFP n (Tri P T : Subgroup (Amb ι R)))
    (hS : ∀ x ∈ S, x ∈ Ω) (n : ℕ) :
    GroupFP n (Gam P F Ω hΩ S S : Subgroup (Amb ι R)) := by
  classical
  letI : MulAction (Gam P F Ω hΩ S S : Subgroup (Amb ι R)) (Cell ι R H) :=
    { smul := fun g c => mvC K g.1 (prj P F Ω hΩ S g) c
      one_smul := fun c => by
        change mvC K 1 (prj P F Ω hΩ S 1) c = c
        rw [map_one]
        exact mvC_one K c
      mul_smul := fun g g' c => by
        change mvC K (g.1 * g'.1) (prj P F Ω hΩ S (g * g')) c = _
        rw [map_mul]
        exact mvC_mul K g.1 g'.1 _ _ c }
  have hsm : ∀ (g : (Gam P F Ω hΩ S S : Subgroup (Amb ι R))) (c : Cell ι R H),
      g • c = mvC K g.1 (prj P F Ω hΩ S g) c := fun _ _ => rfl
  have hlen : ∀ q (c : Cell ι R H), Low' P K S (4 * n + 4 + S.card) q c → c.2.Nodup :=
    fun q c hc => hc.1.2.1.2
  refine GroupFP.of_pred n (Low' P K S (4 * n + 4 + S.card)) (fun i g c hc => ?_) (dd P K S)
    (fun i g c hc => ?_) (fun i c hc => ?_) (fun c hc => ?_) (fun i c hc => dd_dd_single hc.1)
    (fun i _ => ?_) (fun i _ c hc => ?_) ?_ (fun hn z hz h0 => ?_) (fun i hi z hz h0 => ?_)
  · rw [hsm]
    have h1 := prj_spec g
    refine ⟨good_mv hΩ h1 hc.1, (List.length_map _).trans hc.2.1, ?_⟩
    have h2 : tc K (mvC K g.1 (prj P F Ω hΩ S g) c) = tc K c := by
      change lev K (mvC K g.1 (prj P F Ω hΩ S g) c) + (c.2.map _).length = lev K c + c.2.length
      rw [lev_mv, List.length_map]
    rw [h2]
    exact hc.2.2
  · rw [hsm]
    exact Sm_dd (prj_spec g).1 g.1 hc.1
  · change All (Low' P K S (4 * n + 4 + S.card) i) (dd P K S (single c 1))
    rw [dd_apply]
    have h1 : All (fun c' => c' = c) (single c (1 : ℤ)) :=
      All.single (Q := fun c' : Cell ι R H => c' = c) rfl 1
    have h2 : ∀ c' : Cell ι R H, c' = c → c'.2.Nodup := fun c' h => by
      rw [h]
      exact hlen _ c hc
    refine All.sub (D1_all h1 h2 fun c' h m hm => ?_) (D2_all h1 h2 fun c' h m hm => ?_)
    · replace h : c' = c := h
      subst h
      have h2 := List.length_erase_of_mem hm
      have h3 := hc.2.1
      refine ⟨hc.1.d1 hm, ?_, ?_⟩
      · change (c'.2.erase m).length = i
        omega
      · rw [tc_d1 hc.1 hm]
        exact hc.2.2
    · replace h : c' = c := h
      subst h
      have h2 := List.length_erase_of_mem hm
      have h3 := hc.2.1
      have h4 := tc_d2 (K := K) hm
      have h5 := hc.2.2
      refine ⟨hc.1.d2 m, ?_, by omega⟩
      change (c'.2.erase m).length = i
      omega
  · rw [aug_eq_augc]
    exact augc_dd (All.single (Q := fun c' : Cell ι R H => c'.2.length = 1) hc.2.1 1)
  · obtain ⟨E, hE, h1⟩ := exists_reps (P := P) (R := R) (K := K) (S := S) hΩ
      (4 * n + 4 + S.card) i
    refine ⟨E, hE, fun c hc => ?_⟩
    obtain ⟨g, a, h2, e, he, h3⟩ := h1 c hc
    refine ⟨⟨g, h2.mem⟩, e, he, ?_⟩
    have h4 : prj P F Ω hΩ S ⟨g, h2.mem⟩ = a :=
      (prj_spec (hΩ := hΩ) (⟨g, h2.mem⟩ :
        (Gam P F Ω hΩ S S : Subgroup (Amb ι R)))).unique h2
    rw [hsm, h4]
    exact h3
  · refine stab_fp hT hc.1 _ (fun g => ?_) _
    rw [MulAction.mem_stabilizer_iff, hsm]
  · obtain ⟨h, hh⟩ := K.exists_B_eq S hS
    have h1 : S ⊆ K.B h := hh.ge
    refine ⟨((h, co P 1 (Tt K S h)), []), ⟨⟨h1, ∅, by simp, 1,
      Subgroup.one_mem _, rfl⟩, ⟨fun m hm => absurd hm List.not_mem_nil, List.nodup_nil⟩,
      List.Pairwise.nil⟩, rfl, ?_⟩
    change (K.B h).card + 0 ≤ _
    rw [hh]
    omega
  · replace hz : All (Low' P K S (4 * n + 4 + S.card) 0) z := hz
    obtain ⟨w, hw, h1⟩ := exact_le (q := 0) (by omega) z hz (by
      -- cells of dimension 0 have no boundary
      have h2 := All.congr (f := dd P K S) (g := 0) hz fun c hc => by
        obtain ⟨y, L⟩ := c
        have h3 : L = [] := List.length_eq_zero_iff.1 hc.2.1
        rw [h3, dd_nil, LinearMap.zero_apply]
      rw [h2, LinearMap.zero_apply]) fun _ => by rw [← aug_eq_augc, h0]
    exact ⟨w, hw, h1⟩
  · obtain ⟨w, hw, h1⟩ := exact_le (q := i + 1) (by omega) z hz h0
      fun h => absurd h (Nat.succ_ne_zero i)
    exact ⟨w, hw, h1⟩

end Cells

end BieriCentre

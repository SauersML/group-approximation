/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Match

/-!
# Subgroups of an HNN extension over an infinite cyclic group: homology in degree two and more

Let `Γ = ⟨G, t | t p t⁻¹ = φ p⟩` and `θ : G → ℤ` with `θ p = 1` and `θ (φ p) = m`.  This file proves
that `H₁(Q, ℤ[E]) → H₁(Q, ℤ[V])` is injective in the two cases announced in `Match.lean`
(`mono_edgeMap`, `mono_edgeMap_top`), and the consequence for the homology of `Q`
(`isZero_add_two`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.Match

open CategoryTheory CategoryTheory.Limits Finsupp PermHomology HNNTree groupHomology MulAction

noncomputable section

/-! ## 1. Free actions, and groups that embed in `ℤ` -/

theorem isZero_of_free {Q X : Type} [Group Q] [MulAction Q X] (h : ∀ (g : Q) (x : X), g • x = x → g = 1)
    (n : ℕ) : IsZero (groupHomology (perm Q X) (n + 1)) :=
  isZero_perm (n + 1) fun x ↦ by
    haveI : Subsingleton (stabilizer Q x) :=
      ⟨fun a b ↦ Subtype.ext ((h a x a.2).trans (h b x b.2).symm)⟩
    exact isZero_groupHomology_succ_of_subsingleton _ n

/-- A point. -/
inductive Pt : Type
  | pt

instance (Q : Type) [Group Q] : MulAction Q Pt where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem isZero_trivial_of_pt {Q : Type} [Group Q] (n : ℕ) (h : IsZero (groupHomology (perm Q Pt) n)) :
    IsZero (groupHomology (Rep.trivial ℤ Q ℤ) n) := by
  refine isZero_of_retract n (Rep.ofHom ⟨Finsupp.lsingle Pt.pt, fun g ↦ LinearMap.ext_ring ?_⟩)
    (augment Q Pt) ?_ h
  · change (single Pt.pt (1 : ℤ) : Pt →₀ ℤ) = permRho Q Pt g (single Pt.pt 1)
    rw [permRho_single]
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
    change (augment Q Pt).hom (single Pt.pt 1 : Pt →₀ ℤ) = (1 : ℤ)
    rw [augment, permLin_single]

/-- **A group that embeds in `ℤ` has no homology in degree two or more.** -/
theorem isZero_of_injective_int {Q : Type} [Group Q] (f : Q →* Multiplicative ℤ)
    (hf : Function.Injective f) (n : ℕ) : IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 2)) := by
  letI : MulAction Q (Multiplicative ℤ) := MulAction.compHom (Multiplicative ℤ) f
  have hfree : ∀ (g : Q) (x : Multiplicative ℤ), g • x = x → g = 1 := fun g x hg ↦ by
    have h1 : f g * x = x := hg
    exact hf ((mul_eq_right.1 h1).trans (map_one f).symm)
  have hc : IsCyclicCover (fun (n : ℤ) (x : Multiplicative ℤ) ↦ x * Multiplicative.ofAdd n)
      (fun _ ↦ Pt.pt) :=
    { zero := fun x ↦ by rw [ofAdd_zero, mul_one]
      add := fun m n x ↦ by rw [add_comm, ofAdd_add, mul_assoc]
      inv := fun _ _ ↦ rfl
      surj := fun ⟨⟩ ↦ ⟨1, rfl⟩
      fiber := fun x y _ ↦ ⟨Multiplicative.toAdd (x⁻¹ * y), by
        rw [ofAdd_toAdd, mul_inv_cancel_left]⟩
      free := fun x n h ↦ by
        have h1 : Multiplicative.ofAdd n = 1 := mul_eq_left.1 h
        exact ofAdd_eq_one.1 h1 }
  refine isZero_trivial_of_pt (n + 2) ?_
  exact isZero_third (coverComplex_shortExact (Q := Q) hc (fun g n x ↦ mul_assoc (f g) x _)
    fun _ _ ↦ rfl) (n + 1) (isZero_of_free hfree (n + 1))
    (IsZero.mono (isZero_of_free hfree n) _)

/-! ## 2. The two coverings -/

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) (θ : G →* Multiplicative ℤ) (p : A)

/-- The inclusion of the kernel of `θ`. -/
def ofK : θ.ker →* HNNExtension G A B φ := HNNExtension.of.comp θ.ker.subtype

/-- Cosets of the kernel of `θ`: an infinite cyclic covering of the vertices. -/
abbrev Cov : Type := HNNExtension G A B φ ⧸ (ofK φ θ).range

variable {θ p}

theorem theta_zpow (h1 : θ (p : G) = Multiplicative.ofAdd 1) (n : ℤ) :
    θ ((p : G) ^ n) = Multiplicative.ofAdd n := by
  rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one]

theorem eq_zero_of_mem_ker (h1 : θ (p : G) = Multiplicative.ofAdd 1) {n : ℤ}
    (h : (p : G) ^ n ∈ θ.ker) : n = 0 := by
  rw [MonoidHom.mem_ker, theta_zpow h1] at h
  exact ofAdd_eq_one.1 h

theorem ofA_zpow (n : ℤ) :
    ofA φ p ^ n = (HNNExtension.of ((p : G) ^ n) : HNNExtension G A B φ) := by
  rw [map_zpow]
  rfl

theorem edgeCover (h1 : θ (p : G) = Multiplicative.ofAdd 1) (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a) :
    IsCyclicCover (fun (n : ℤ) (g : HNNExtension G A B φ) ↦ g * ofA φ p ^ n)
      (QuotientGroup.mk : HNNExtension G A B φ → Edge φ) where
  zero x := by rw [zpow_zero, mul_one]
  add m n x := by rw [add_comm m n, zpow_add, mul_assoc]
  inv n x := QuotientGroup.eq.2 ⟨p ^ (-n), by rw [map_zpow]; group⟩
  surj := QuotientGroup.mk_surjective
  fiber x y h := by
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h
    obtain ⟨n, rfl⟩ := hp a
    refine ⟨n, ?_⟩
    rw [map_zpow] at ha
    rw [ha, mul_inv_cancel_left]
  free x n h := by
    have h2 : ofA φ p ^ n = 1 := mul_eq_left.1 h
    rw [ofA_zpow, ← map_one (HNNExtension.of (φ := φ))] at h2
    refine eq_zero_of_mem_ker h1 ?_
    rw [HNNExtension.of_injective φ h2]
    exact one_mem _

variable (θ p)

/-- Right multiplication by powers of `p` on the cosets of `ker θ`. -/
def covT (n : ℤ) (c : Cov φ θ) : Cov φ θ :=
  Quotient.liftOn' c (fun g ↦ (QuotientGroup.mk (g * ofA φ p ^ n) : Cov φ θ)) fun a b h ↦ by
    obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.1 h
    have hk' : (HNNExtension.of (k : G) : HNNExtension G A B φ) = a⁻¹ * b := hk
    refine QuotientGroup.eq.2 ⟨⟨(p : G) ^ (-n) * k * (p : G) ^ n, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 k.2, mul_one, ← map_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, map_one]
    · change (HNNExtension.of ((p : G) ^ (-n) * k * (p : G) ^ n) : HNNExtension G A B φ) = _
      rw [map_mul, map_mul, ← ofA_zpow, ← ofA_zpow, hk']
      group

/-- From cosets of `ker θ` to cosets of `G`. -/
def covQ (c : Cov φ θ) : Vert φ :=
  Quotient.liftOn' c (fun g ↦ (QuotientGroup.mk g : Vert φ)) fun a b h ↦ by
    obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.1 h
    exact QuotientGroup.eq.2 ⟨(k : G), hk⟩

variable {θ p}

/-- Two cosets of `ker θ` agree when the quotient lies in `ker θ`. -/
theorem cov_eq {a b : HNNExtension G A B φ} (u : G) (hu : θ u = 1)
    (h : (HNNExtension.of u : HNNExtension G A B φ) = a⁻¹ * b) :
    (QuotientGroup.mk a : Cov φ θ) = QuotientGroup.mk b :=
  QuotientGroup.eq.2 ⟨⟨u, MonoidHom.mem_ker.2 hu⟩, h⟩

theorem vertCover (h1 : θ (p : G) = Multiplicative.ofAdd 1) :
    IsCyclicCover (covT φ θ p) (covQ φ θ) where
  zero x := Quotient.inductionOn' x fun g ↦
    congrArg (QuotientGroup.mk : _ → Cov φ θ) (by rw [zpow_zero, mul_one])
  add m n x := Quotient.inductionOn' x fun g ↦
    congrArg (QuotientGroup.mk : _ → Cov φ θ) (by rw [add_comm m n, zpow_add, mul_assoc])
  inv n x := Quotient.inductionOn' x fun g ↦
    QuotientGroup.eq.2 ⟨(p : G) ^ (-n), by rw [← ofA_zpow]; group⟩
  surj v := Quotient.inductionOn' v fun g ↦ ⟨QuotientGroup.mk g, rfl⟩
  fiber x y := Quotient.inductionOn₂' x y fun a b h ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.eq.1 h
    refine ⟨Multiplicative.toAdd (θ u), cov_eq φ ((p : G) ^ (-Multiplicative.toAdd (θ u)) * u) ?_ ?_⟩
    · rw [map_mul, theta_zpow h1, ofAdd_neg, ofAdd_toAdd, inv_mul_cancel]
    · rw [map_mul, ← ofA_zpow, hu]
      group
  free x n := Quotient.inductionOn' x fun a h ↦ by
    obtain ⟨k, hk⟩ := QuotientGroup.eq.1 h
    have h2 : (HNNExtension.of ((p : G) ^ (-n)) : HNNExtension G A B φ) = HNNExtension.of (k : G) := by
      refine Eq.trans ?_ hk.symm
      rw [← ofA_zpow]
      group
    have h3 := eq_zero_of_mem_ker h1 (n := -n) (by
      rw [HNNExtension.of_injective φ h2]
      exact k.2)
    omega

/-! ## 3. The map between the two resolutions -/

section Map

variable (Q : Subgroup (HNNExtension G A B φ))

theorem covT_smul (q : Q) (n : ℤ) (c : Cov φ θ) : covT φ θ p n (q • c) = q • covT φ θ p n c :=
  Quotient.inductionOn' c fun g ↦
    congrArg (QuotientGroup.mk : _ → Cov φ θ) (mul_assoc (q : HNNExtension G A B φ) g _)

theorem covQ_smul (q : Q) (c : Cov φ θ) : covQ φ θ (q • c) = q • covQ φ θ c :=
  Quotient.inductionOn' c fun _ ↦ rfl

theorem edgeT_smul (q : Q) (n : ℤ) (x : HNNExtension G A B φ) :
    (q • x) * ofA φ p ^ n = q • (x * ofA φ p ^ n) :=
  mul_assoc (q : HNNExtension G A B φ) x _

theorem edgeQ_smul (q : Q) (x : HNNExtension G A B φ) :
    (QuotientGroup.mk (q • x) : Edge φ) = q • (QuotientGroup.mk x : Edge φ) := rfl

/-- The resolution of `ℤ[E]`. -/
def edgeRes (h1 : θ (p : G) = Multiplicative.ofAdd 1) (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a) :
    ShortComplex (Rep.{0} ℤ Q) :=
  coverComplex (Q := Q) (edgeCover φ h1 hp) (edgeT_smul φ Q) (edgeQ_smul φ Q)

/-- The resolution of `ℤ[V]`. -/
def vertRes (h1 : θ (p : G) = Multiplicative.ofAdd 1) : ShortComplex (Rep.{0} ℤ Q) :=
  coverComplex (Q := Q) (vertCover φ h1) (covT_smul φ Q) (covQ_smul φ Q)

variable (θ p)

/-- The point `g t⁻¹ pⁱ` of the covering of the vertices. -/
def low (g : HNNExtension G A B φ) (i : ℕ) : Cov φ θ :=
  QuotientGroup.mk (g * HNNExtension.t⁻¹ * ofA φ p ^ (i : ℤ))

/-- The first map, `g ↦ g - g t⁻¹ (1 + p + ... + pᵐ⁻¹)`. -/
def firstFun (m : ℕ) (g : HNNExtension G A B φ) : Cov φ θ →₀ ℤ :=
  single (QuotientGroup.mk g) 1 - ∑ i ∈ Finset.range m, single (low φ θ p g i) 1

/-- The second map, `g ↦ g - g t⁻¹`. -/
def secondFun (g : HNNExtension G A B φ) : Cov φ θ →₀ ℤ :=
  single (QuotientGroup.mk g) 1 - single (QuotientGroup.mk (g * HNNExtension.t⁻¹)) 1

theorem firstFun_smul (m : ℕ) (q : Q) (g : HNNExtension G A B φ) :
    firstFun φ θ p m (q • g) = permRho Q (Cov φ θ) q (firstFun φ θ p m g) := by
  have h : ∀ i, low φ θ p (q • g) i = q • low φ θ p g i := fun i ↦
    congrArg (QuotientGroup.mk : _ → Cov φ θ)
      ((congrArg (· * _) (mul_assoc (q : HNNExtension G A B φ) g _)).trans (mul_assoc _ _ _))
  rw [firstFun, firstFun, map_sub, map_sum, permRho_single]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [permRho_single, h]

theorem secondFun_smul (q : Q) (g : HNNExtension G A B φ) :
    secondFun φ θ (q • g) = permRho Q (Cov φ θ) q (secondFun φ θ g) := by
  have h : (QuotientGroup.mk ((q • g) * HNNExtension.t⁻¹) : Cov φ θ) =
      q • QuotientGroup.mk (g * HNNExtension.t⁻¹) :=
    congrArg (QuotientGroup.mk : _ → Cov φ θ) (mul_assoc (q : HNNExtension G A B φ) g _)
  rw [secondFun, secondFun, map_sub, permRho_single, permRho_single, h]
  rfl

variable {θ p}

theorem covT_low (g : HNNExtension G A B φ) (i : ℕ) :
    covT φ θ p 1 (low φ θ p g i) = low φ θ p g (i + 1) := by
  refine congrArg (QuotientGroup.mk : _ → Cov φ θ) ?_
  rw [mul_assoc (g * HNNExtension.t⁻¹), ← zpow_add]
  norm_num

/-- `p t⁻¹ = t⁻¹ φ(p)`, and `φ(p)` is `pᵐ` up to the kernel of `θ`. -/
theorem low_eq {m : ℕ} (h1 : θ (p : G) = Multiplicative.ofAdd 1)
    (hm : θ (φ p : G) = Multiplicative.ofAdd (m : ℤ)) (g : HNNExtension G A B φ) :
    (QuotientGroup.mk (g * ofA φ p ^ (1 : ℤ) * HNNExtension.t⁻¹) : Cov φ θ) = low φ θ p g m := by
  refine cov_eq φ ((φ p : G)⁻¹ * (p : G) ^ (m : ℤ)) ?_ ?_
  · rw [map_mul, map_inv, hm, theta_zpow h1, inv_mul_cancel]
  · rw [map_mul, map_inv, ← ofA_zpow, HNNExtension.equiv_eq_conj]
    change (HNNExtension.t * ofA φ p * HNNExtension.t⁻¹)⁻¹ * _ = _
    group

/-- The map of short exact sequences over `ℤ[E] → ℤ[V]`. -/
def resMap {m : ℕ} (h1 : θ (p : G) = Multiplicative.ofAdd 1) (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a)
    (hm : θ (φ p : G) = Multiplicative.ofAdd (m : ℤ)) : edgeRes φ Q h1 hp ⟶ vertRes φ Q h1 where
  τ₁ := permLin (M := perm Q (Cov φ θ)) (firstFun φ θ p m) (firstFun_smul φ θ p Q m)
  τ₂ := permLin (M := perm Q (Cov φ θ)) (secondFun φ θ) (secondFun_smul φ θ Q)
  τ₃ := edgeMap (G := Q) (fun q e ↦ src_smul φ q e) (fun q e ↦ tgt_smul φ q e)
  comm₁₂ := perm_hom_ext fun g ↦ by
    change (vertRes φ Q h1).f.hom ((permLin (M := perm Q (Cov φ θ)) (firstFun φ θ p m)
        (firstFun_smul φ θ p Q m)).hom
        (single g 1 : _ →₀ ℤ)) =
      (permLin (M := perm Q (Cov φ θ)) (secondFun φ θ)
        (secondFun_smul φ θ Q)).hom
        ((edgeRes φ Q h1 hp).f.hom (single g 1 : _ →₀ ℤ))
    let F : (Cov φ θ →₀ ℤ) →+ (Cov φ θ →₀ ℤ) :=
      AddMonoidHom.mk' (fun x ↦ (vertRes φ Q h1).f.hom x) fun x y ↦ map_add (vertRes φ Q h1).f.hom x y
    have hf : ∀ c : Cov φ θ, F (single c 1) = single (covT φ θ p 1 c) 1 - single c 1 :=
      coverComplex_f_single (Q := Q) (vertCover φ h1) (covT_smul φ Q) (covQ_smul φ Q)
    have he : (edgeRes φ Q h1 hp).f.hom (single g 1 : _ →₀ ℤ) =
        (single (g * ofA φ p ^ (1 : ℤ)) 1 - single g 1 : HNNExtension G A B φ →₀ ℤ) :=
      coverComplex_f_single (Q := Q) (edgeCover φ h1 hp) (edgeT_smul φ Q) (edgeQ_smul φ Q) g
    have h0 : (QuotientGroup.mk (g * HNNExtension.t⁻¹) : Cov φ θ) = low φ θ p g 0 :=
      congrArg (QuotientGroup.mk : _ → Cov φ θ) (by simp)
    have hsum : F (∑ i ∈ Finset.range m, single (low φ θ p g i) 1) =
        single (low φ θ p g m) 1 - single (low φ θ p g 0) 1 := by
      rw [map_sum, ← Finset.sum_range_sub fun i ↦ (single (low φ θ p g i) 1 : Cov φ θ →₀ ℤ)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hf, covT_low]
    rw [permLin_single, he, map_sub, permLin_single, permLin_single, firstFun]
    change F (single (QuotientGroup.mk g) 1 - ∑ i ∈ Finset.range m, single (low φ θ p g i) 1) =
      (secondFun φ θ (g * ofA φ p ^ (1 : ℤ)) - secondFun φ θ g : Cov φ θ →₀ ℤ)
    rw [map_sub, hf, hsum, secondFun, secondFun, low_eq φ h1 hm, h0]
    change _ = (single (QuotientGroup.mk (g * ofA φ p ^ (1 : ℤ))) 1 - single (low φ θ p g m) 1) -
      (single (QuotientGroup.mk g) 1 - single (low φ θ p g 0) 1 : Cov φ θ →₀ ℤ)
    change (single (QuotientGroup.mk (g * ofA φ p ^ (1 : ℤ))) 1 - single (QuotientGroup.mk g) 1) -
      (single (low φ θ p g m) 1 - single (low φ θ p g 0) 1 : Cov φ θ →₀ ℤ) = _
    abel
  comm₂₃ := perm_hom_ext fun g ↦ by
    change (vertRes φ Q h1).g.hom ((permLin (M := perm Q (Cov φ θ)) (secondFun φ θ)
        (secondFun_smul φ θ Q)).hom
        (single g 1 : _ →₀ ℤ)) =
      (edgeMap (G := Q) (src := src φ) (tgt := tgt φ) (fun q e ↦ src_smul φ q e)
        fun q e ↦ tgt_smul φ q e).hom
        ((edgeRes φ Q h1 hp).g.hom (single g 1 : _ →₀ ℤ))
    let F : (Cov φ θ →₀ ℤ) →+ (Vert φ →₀ ℤ) :=
      AddMonoidHom.mk' (fun x ↦ (vertRes φ Q h1).g.hom x) fun x y ↦ map_add (vertRes φ Q h1).g.hom x y
    have hf : ∀ c : Cov φ θ, F (single c 1) = single (covQ φ θ c) 1 :=
      coverComplex_g_single (Q := Q) (vertCover φ h1) (covT_smul φ Q) (covQ_smul φ Q)
    have he : (edgeRes φ Q h1 hp).g.hom (single g 1 : _ →₀ ℤ) =
        (single (QuotientGroup.mk g) 1 : Edge φ →₀ ℤ) :=
      coverComplex_g_single (Q := Q) (edgeCover φ h1 hp) (edgeT_smul φ Q) (edgeQ_smul φ Q) g
    rw [permLin_single, he, secondFun, edgeMap, permLin_single]
    exact (map_sub F (single (QuotientGroup.mk g) 1) (single (QuotientGroup.mk (g * HNNExtension.t⁻¹)) 1)).trans
      (congrArg₂ (fun x y : Vert φ →₀ ℤ ↦ x - y) (hf _) (hf _))

end Map

/-! ## 4. Counting -/

section Counting

variable (Q : Subgroup (HNNExtension G A B φ))

theorem mem_orbit_group (g h : HNNExtension G A B φ) : h ∈ orbit Q g ↔ h * g⁻¹ ∈ Q := by
  constructor
  · rintro ⟨q, rfl⟩
    change (q : HNNExtension G A B φ) * g * g⁻¹ ∈ Q
    rw [mul_inv_cancel_right]
    exact q.2
  · intro hq
    exact ⟨⟨h * g⁻¹, hq⟩, inv_mul_cancel_right h g⟩

/-- A finite chain that is invariant under `p` in the count, and dies in the cosets of `ker θ`, is
zero in the count. -/
theorem count_eq_zero
    (hQ : ∀ g : HNNExtension G A B φ, (∀ k : θ.ker, g * ofK φ θ k * g⁻¹ ∈ Q) ∨
      ∀ n : ℤ, g * ofA φ p ^ n * g⁻¹ ∈ Q → n = 0)
    (a : HNNExtension G A B φ →₀ ℤ)
    (h1 : ∀ g, cnt (orbit Q g) (Finsupp.lmapDomain ℤ ℤ (fun x ↦ x * ofA φ p ^ (1 : ℤ)) a) =
      cnt (orbit Q g) a)
    (h2 : ∀ c : Cov φ θ, cnt (orbit Q c)
      (Finsupp.lmapDomain ℤ ℤ (QuotientGroup.mk : _ → Cov φ θ) a) = 0)
    (g : HNNExtension G A B φ) : cnt (orbit Q g) a = 0 := by
  rcases hQ g with hK | hP
  · rw [← h2 (QuotientGroup.mk g), cnt_mapDomain]
    refine congrArg (fun U ↦ cnt U a) (Set.ext fun h ↦ ?_)
    rw [Set.mem_preimage]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    · rintro ⟨q, hq⟩
      have hq' : (QuotientGroup.mk ((q : HNNExtension G A B φ) * g) : Cov φ θ) =
        QuotientGroup.mk h := hq
      obtain ⟨k, hk⟩ := QuotientGroup.eq.1 hq'
      rw [mem_orbit_group]
      have e : h * g⁻¹ = (q : HNNExtension G A B φ) * (g * ofK φ θ k * g⁻¹) := by
        rw [hk]
        group
      rw [e]
      exact mul_mem q.2 (hK k)
  · have step : ∀ h, cnt (orbit Q (h * ofA φ p)) a = cnt (orbit Q h) a := fun h ↦ by
      rw [← h1 (h * ofA φ p), cnt_mapDomain]
      refine congrArg (fun U ↦ cnt U a) (Set.ext fun x ↦ ?_)
      rw [Set.mem_preimage, mem_orbit_group, mem_orbit_group]
      have e : x * ofA φ p ^ (1 : ℤ) * (h * ofA φ p)⁻¹ = x * h⁻¹ := by group
      rw [e]
    have all : ∀ n : ℤ, cnt (orbit Q (g * ofA φ p ^ n)) a = cnt (orbit Q g) a := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, mul_one]
      | succ i hi => rw [zpow_add_one, ← mul_assoc, step, hi]
      | pred i hi => rw [← step, mul_assoc, ← zpow_add_one, sub_add_cancel, hi]
    by_contra hne
    have h3 : ∀ n : ℤ, ∃ x ∈ a.support, x ∈ orbit Q (g * ofA φ p ^ n) := fun n ↦
      exists_mem_support (by rw [all n]; exact hne)
    choose x hx hxo using h3
    refine Set.infinite_of_injective_forall_mem (f := x) (s := (a.support : Set _))
      (fun m n hmn ↦ ?_) (fun n ↦ Finset.mem_coe.2 (hx n)) a.support.finite_toSet
    have hm := (mem_orbit_group φ Q _ _).1 (hxo m)
    have hn := (mem_orbit_group φ Q _ _).1 (hxo n)
    rw [hmn] at hm
    have e : g * ofA φ p ^ (m - n) * g⁻¹ =
        (x n * (g * ofA φ p ^ m)⁻¹)⁻¹ * (x n * (g * ofA φ p ^ n)⁻¹) := by
      rw [zpow_sub]
      group
    have := hP (m - n) (e ▸ mul_mem (inv_mem hm) hn)
    omega

end Counting

/-! ## 5. The edge classes inject -/

section Mono

variable (Q : Subgroup (HNNExtension G A B φ))

theorem isZero_group (n : ℕ) :
    IsZero (groupHomology (perm Q (HNNExtension G A B φ)) (n + 1)) :=
  isZero_of_free (fun q x h ↦ by
    have h1 : (q : HNNExtension G A B φ) * x = x := h
    exact Subtype.ext (mul_eq_right.1 h1)) n

/-- **The classes of the edges stay independent**, when `φ p` dies in `G/ker θ`. -/
theorem mono_edgeMap (h1 : θ (p : G) = Multiplicative.ofAdd 1) (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a)
    (hm : θ (φ p : G) = 1)
    (hQ : ∀ g : HNNExtension G A B φ, (∀ k : θ.ker, g * ofK φ θ k * g⁻¹ ∈ Q) ∨
      ∀ n : ℤ, g * ofA φ p ^ n * g⁻¹ ∈ Q → n = 0) :
    Mono ((groupHomology.functor ℤ Q 1).map (edgeMap (G := Q) (src := src φ) (tgt := tgt φ)
      (fun q e ↦ src_smul φ q e) (fun q e ↦ tgt_smul φ q e))) := by
  have hm' : θ (φ p : G) = Multiplicative.ofAdd ((0 : ℕ) : ℤ) := hm
  refine mono_third
    (coverComplex_shortExact (Q := Q) (edgeCover φ h1 hp) (edgeT_smul φ Q) (edgeQ_smul φ Q))
    (coverComplex_shortExact (Q := Q) (vertCover φ h1) (covT_smul φ Q) (covQ_smul φ Q))
    (resMap φ Q h1 hp hm') (isZero_group φ Q 0) fun a ha hb ↦ ?_
  have ha' : H0π (perm Q (HNNExtension G A B φ))
      (shiftLin (fun (n : ℤ) (g : HNNExtension G A B φ) ↦ g * ofA φ p ^ n) a) = 0 := ha
  have hb' : H0π (perm Q (Cov φ θ)) (Finsupp.linearCombination ℤ (firstFun φ θ p 0) a) = 0 := hb
  refine (H0π_eq_zero_iff (Q := Q) a).2 (count_eq_zero φ Q (p := p) hQ a (fun g ↦ ?_) fun c ↦ ?_)
  · have := (H0π_eq_zero_iff (Q := Q) _).1 ha' g
    rw [shiftLin_eq, map_sub, sub_eq_zero] at this
    exact this
  · have e : Finsupp.linearCombination ℤ (firstFun φ θ p 0) =
        Finsupp.lmapDomain ℤ ℤ (QuotientGroup.mk : _ → Cov φ θ) :=
      Finsupp.lhom_ext fun x n ↦ by simp [firstFun]
    rw [← e]
    exact (H0π_eq_zero_iff (Q := Q) _).1 hb' c

/-- The same for the whole group, when `φ p` is `pᵐ` in `G/ker θ` with `m ≠ 1`. -/
theorem mono_edgeMap_top {m : ℕ} (h1 : θ (p : G) = Multiplicative.ofAdd 1)
    (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a) (hm : θ (φ p : G) = Multiplicative.ofAdd (m : ℤ))
    (hm1 : m ≠ 1) :
    Mono ((groupHomology.functor ℤ (⊤ : Subgroup (HNNExtension G A B φ)) 1).map
      (edgeMap (G := (⊤ : Subgroup (HNNExtension G A B φ))) (src := src φ) (tgt := tgt φ)
        (fun q e ↦ src_smul φ q e) (fun q e ↦ tgt_smul φ q e))) := by
  refine mono_third (coverComplex_shortExact (Q := (⊤ : Subgroup (HNNExtension G A B φ)))
      (edgeCover φ h1 hp) (edgeT_smul φ ⊤) (edgeQ_smul φ ⊤))
    (coverComplex_shortExact (Q := (⊤ : Subgroup (HNNExtension G A B φ))) (vertCover φ h1)
      (covT_smul φ ⊤) (covQ_smul φ ⊤))
    (resMap φ ⊤ h1 hp hm) (isZero_group φ ⊤ 0) fun a _ hb ↦ ?_
  have hb' : H0π (perm (⊤ : Subgroup (HNNExtension G A B φ)) (Cov φ θ))
      (Finsupp.linearCombination ℤ (firstFun φ θ p m) a) = 0 := hb
  have hU : ∀ g : HNNExtension G A B φ,
      orbit (⊤ : Subgroup (HNNExtension G A B φ)) g = Set.univ := fun g ↦
    Set.eq_univ_of_forall fun x ↦ (mem_orbit_group φ ⊤ g x).2 (Subgroup.mem_top _)
  have hU' : orbit (⊤ : Subgroup (HNNExtension G A B φ)) (QuotientGroup.mk 1 : Cov φ θ) =
      Set.univ := Set.eq_univ_of_forall fun c ↦ Quotient.inductionOn' c fun x ↦
    ⟨⟨x, Subgroup.mem_top x⟩, congrArg (QuotientGroup.mk : _ → Cov φ θ) (mul_one x)⟩
  have e : ∀ b : HNNExtension G A B φ →₀ ℤ,
      cnt (Set.univ : Set (Cov φ θ)) (Finsupp.linearCombination ℤ (firstFun φ θ p m) b) =
        (1 - (m : ℤ)) * cnt (Set.univ : Set (HNNExtension G A B φ)) b := fun b ↦ by
    refine Finsupp.induction_linear b ?_ (fun f g hf hg ↦ ?_) fun x n ↦ ?_
    · rw [map_zero, map_zero, map_zero, mul_zero]
    · rw [map_add, map_add, map_add, hf, hg, mul_add]
    · rw [Finsupp.linearCombination_single, map_smul, firstFun, map_sub, map_sum,
        cnt_single_mem (Set.mem_univ _), cnt_single_mem (Set.mem_univ _),
        Finset.sum_congr rfl fun i _ ↦ cnt_single_mem (Set.mem_univ (low φ θ p x i)) 1]
      simp [mul_comm]
  refine (H0π_eq_zero_iff (Q := (⊤ : Subgroup (HNNExtension G A B φ))) a).2 fun g ↦ ?_
  have h2 := (H0π_eq_zero_iff (Q := (⊤ : Subgroup (HNNExtension G A B φ))) _).1 hb'
    (QuotientGroup.mk 1)
  have h3 := e a
  rw [hU'] at h2
  rw [h2] at h3
  rw [hU]
  refine (mul_eq_zero.1 h3.symm).resolve_left fun h ↦ hm1 ?_
  omega

/-- **Homology of a subgroup `Q` of the HNN extension in degree two and more.**  It vanishes when that
of the intersections with the conjugates of `G` does, and the edge classes inject. -/
theorem isZero_add_two (h1 : θ (p : G) = Multiplicative.ofAdd 1) (hp : ∀ a : A, ∃ n : ℤ, p ^ n = a)
    (hV : ∀ g (n : ℕ),
      IsZero (groupHomology (Rep.trivial ℤ (trace HNNExtension.of Q g) ℤ) (n + 2)))
    (hE : Mono ((groupHomology.functor ℤ Q 1).map (edgeMap (G := Q) (src := src φ) (tgt := tgt φ)
      (fun q e ↦ src_smul φ q e) (fun q e ↦ tgt_smul φ q e)))) (n : ℕ) :
    IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 2)) := by
  have hinj : Function.Injective (θ.comp A.subtype) := by
    refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
    obtain ⟨k, rfl⟩ := hp a
    have : k = 0 := eq_zero_of_mem_ker h1 (MonoidHom.mem_ker.2 ha)
    rw [this, zpow_zero]
  cases n with
  | zero =>
    exact isZero_of_tree (G := Q) (isTree φ) (fun q e ↦ src_smul φ q e)
      (fun q e ↦ tgt_smul φ q e) 1
      (fun v ↦ Quotient.inductionOn' v fun g ↦
        isZero_stabilizer HNNExtension.of Q g (HNNExtension.of_injective φ) 2 (hV g 0)) hE
  | succ k =>
    exact isZero_of_hnn φ Q (k + 2) (fun g ↦ hV g (k + 1)) fun g ↦
      isZero_of_injective_int ((θ.comp A.subtype).comp (trace (ofA φ) Q g).subtype)
        (hinj.comp Subtype.val_injective) k

end Mono

end

end AsphericalHopfQuestion.Aspherical.Match

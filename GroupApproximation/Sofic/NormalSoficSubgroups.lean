import GroupApproximation.Algebra.WreathFunctor
import GroupApproximation.Sofic.HyperlinearReduction
import GroupApproximation.Sofic.WreathCentralizerNormalization
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Order.Zorn

/-!
# Products of two normal residually finite subgroups

Let `Γ` be a subgroup of a residually finite group `G`, and let `G × G` act on the cosets of the
diagonal copy of `Γ`.  Form the wreath product `P = (ℤ/2) ≀ (G × G)` over this action.

* The preimages `N₁`, `N₂` of the two factors of `G × G` are normal in `P`, and `P = N₁ N₂`.
* Each factor acts freely on the cosets, so `N₁` and `N₂` are residually finite
  (`leftFactor_residuallyFinite`, `rightFactor_residuallyFinite`).
* The diagonal copy of `G` does not act freely.  Its orbit of the base coset is `G ⧸ Γ`, so `P`
  contains `(ℤ/2) ≀_{G ⧸ Γ} G`.  If that group is not sofic, then `P` is not sofic
  (`not_isSofic_doubleWreath`).

The last part of the file is about any group.  Every normal sofic subgroup lies in a maximal one
(`exists_maximal_normal_sofic`), but if two normal sofic subgroups generate a group that is not
sofic, then there is no largest one, and there are two different maximal ones
(`no_largest_normal_sofic`).

`SurjunctiveNonsofic/NoSoficRadical` applies this to the pair of Kun and Thom.
-/

namespace GroupApproximation

namespace NormalSoficSubgroups

open SemidirectProduct (inl inr rightHom)
open WreathLampPushforward

/-! ## Wreath products over free actions -/

/-- Finitely many nontrivial elements of a residually finite group stay nontrivial in one finite
quotient. -/
theorem exists_finite_quotient_avoiding {H : Type} [Group H] [Group.ResiduallyFinite H]
    (E : Finset H) (hE : ∀ x ∈ E, x ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : H →* Q), ∀ x ∈ E, π x ≠ 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨PUnit, inferInstance, inferInstance, 1, by simp⟩
  | insert x E _ ih =>
      obtain ⟨Q, _, _, π, hπ⟩ := ih fun y hy => hE y (Finset.mem_insert_of_mem hy)
      obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x
        (hE x (Finset.mem_insert_self x E))
      haveI := N.isNormal'
      haveI := N.isFiniteIndex'
      refine ⟨Q × (H ⧸ N.toSubgroup), inferInstance, inferInstance,
        π.prod (QuotientGroup.mk' N.toSubgroup), fun y hy hone => ?_⟩
      rcases Finset.mem_insert.mp hy with hyx | hyE
      · rw [hyx] at hone
        exact hN ((QuotientGroup.eq_one_iff x).mp (congrArg Prod.snd hone))
      · exact hπ y hyE (congrArg Prod.fst hone)

section OrbitSite

variable {H Q X : Type} [Group H] [Group Q] [MulAction H X]

open scoped Classical in
/-- For a free action of `H`, the orbit of `x₀` is a copy of `H`.  This map sends the point `h • x₀`
of that orbit to `π h`, and all points outside the orbit to one extra point. -/
noncomputable def orbitSite (π : H →* Q) (x₀ x : X) : Option Q :=
  if hx : ∃ h : H, h • x₀ = x then some (π hx.choose) else none

theorem orbitSite_of_not (π : H →* Q) {x₀ x : X} (hx : ¬ ∃ h : H, h • x₀ = x) :
    orbitSite π x₀ x = none :=
  dif_neg hx

theorem orbitSite_smul_base (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) (π : H →* Q) (x₀ : X)
    (h : H) : orbitSite π x₀ (h • x₀) = some (π h) := by
  have hx : ∃ k : H, k • x₀ = h • x₀ := ⟨h, rfl⟩
  have hk : hx.choose = h := by
    have hfix : (h⁻¹ * hx.choose) • x₀ = x₀ := by
      rw [mul_smul, hx.choose_spec, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ _ hfix)).symm
  have hval : orbitSite π x₀ (h • x₀) = some (π hx.choose) := dif_pos hx
  rw [hval, hk]

/-- The site map intertwines the action of `H` with the action of `Q` on itself. -/
theorem orbitSite_smul (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) (π : H →* Q) (x₀ : X)
    (g : H) (x : X) : orbitSite π x₀ (g • x) = π g • orbitSite π x₀ x := by
  by_cases hx : ∃ h : H, h • x₀ = x
  · obtain ⟨h, rfl⟩ := hx
    rw [← mul_smul g h x₀, orbitSite_smul_base hfree, orbitSite_smul_base hfree, map_mul,
      Option.smul_some, smul_eq_mul]
  · have hgx : ¬ ∃ h : H, h • x₀ = g • x := by
      rintro ⟨h, hh⟩
      exact hx ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
    rw [orbitSite_of_not π hx, orbitSite_of_not π hgx, Option.smul_none]

end OrbitSite

open scoped Classical in
/-- If no other lamp that is on goes to the site of `x₀`, then the pushforward has there the value
of the lamp at `x₀`. -/
theorem pushFun_eq_of_unique {K X Y : Type} [CommGroup K] (q : X → Y) (f : Lamp K X) {x₀ : X}
    (h : ∀ x, f.toFun x ≠ 1 → q x = q x₀ → x = x₀) : pushFun q f (q x₀) = f.toFun x₀ := by
  rw [WreathLampPushforward.pushFun]
  by_cases hx : f.toFun x₀ = 1
  · rw [hx]
    refine Finset.prod_eq_one fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    rw [h z (mem_supp.mp hz1) hz2, hx]
  · refine Finset.prod_eq_single_of_mem x₀
      (Finset.mem_filter.mpr ⟨mem_supp.mpr hx, rfl⟩) fun z hz hne => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    exact absurd (h z (mem_supp.mp hz1) hz2) hne

/-- **Free actions.**  If a residually finite group acts freely on the sites, then the wreath
product with a finite abelian lamp group is residually finite. -/
theorem residuallyFinite_wreath_of_free {H X K : Type} [Group H] [MulAction H X] [CommGroup K]
    [Finite K] [Group.ResiduallyFinite H] (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) :
    Group.ResiduallyFinite (Wreath K H X) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro w hw
  by_cases hr : w.right = 1
  · have hl : ∃ x₀, w.left.toFun x₀ ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hw (SemidirectProduct.ext (Lamp.ext hcon) hr)
    obtain ⟨x₀, hx₀⟩ := hl
    have hinj : Function.Injective fun h : H => h • x₀ := by
      intro h k hhk
      have hhk' : h • x₀ = k • x₀ := hhk
      have hfix : (k⁻¹ * h) • x₀ = x₀ := by rw [mul_smul, hhk', inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree _ _ hfix)).symm
    obtain ⟨Q, _, _, π, hπ⟩ := exists_finite_quotient_avoiding
      (((supp w.left).preimage (fun h : H => h • x₀) hinj.injOn).erase 1)
      fun h hh => (Finset.mem_erase.mp hh).1
    have hfin : Finite (Wreath K Q (Option Q)) :=
      Finite.of_injective (fun v : Wreath K Q (Option Q) => (v.left, v.right)) fun _ _ h =>
        SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    refine ⟨Wreath K Q (Option Q), inferInstance, hfin,
      wreathMap π (orbitSite π x₀) (orbitSite_smul hfree π x₀), fun hone => hx₀ ?_⟩
    have hval : pushFun (orbitSite π x₀) w.left (some 1) = 1 :=
      congrArg (fun v : Wreath K Q (Option Q) => v.left.toFun (some 1)) hone
    have hbase : orbitSite π x₀ x₀ = some 1 := by
      have h1 := orbitSite_smul_base hfree π x₀ 1
      rwa [one_smul, map_one] at h1
    have hkey : ∀ x, w.left.toFun x ≠ 1 → orbitSite π x₀ x = orbitSite π x₀ x₀ → x = x₀ := by
      intro x hxs hxq
      rw [hbase] at hxq
      by_cases hor : ∃ h : H, h • x₀ = x
      · obtain ⟨h, rfl⟩ := hor
        rw [orbitSite_smul_base hfree] at hxq
        by_contra hne
        have h1 : h ≠ 1 := fun h1 => hne (by rw [h1, one_smul])
        exact hπ h (Finset.mem_erase.mpr ⟨h1, Finset.mem_preimage.mpr (mem_supp.mpr hxs)⟩)
          (Option.some.inj hxq)
      · rw [orbitSite_of_not π hor] at hxq
        exact absurd hxq.symm (Option.some_ne_none _)
    have hsum := pushFun_eq_of_unique (orbitSite π x₀) w.left hkey
    rw [hbase] at hsum
    exact hsum.symm.trans hval
  · obtain ⟨Q, _, _, π, hπ⟩ := exists_finite_quotient_avoiding {w.right}
      fun _ hx => by
        rw [Finset.mem_singleton.mp hx]
        exact hr
    exact ⟨Q, inferInstance, inferInstance, π.comp rightHom,
      hπ w.right (Finset.mem_singleton_self _)⟩

/-- If a subgroup `A` of the acting group acts freely on the sites, then its preimage in the wreath
product is residually finite. -/
theorem residuallyFinite_comap_rightHom {H X K : Type} [Group H] [MulAction H X] [CommGroup K]
    [Finite K] [Group.ResiduallyFinite H] (A : Subgroup H)
    (hfree : ∀ a ∈ A, ∀ x : X, a • x = x → a = 1) :
    Group.ResiduallyFinite ↥(A.comap (rightHom : Wreath K H X →* H)) := by
  haveI : Group.ResiduallyFinite (Wreath K ↥A X) :=
    residuallyFinite_wreath_of_free fun a x hax => Subtype.ext (hfree a a.2 x hax)
  let ψ : ↥(A.comap (rightHom : Wreath K H X →* H)) →* Wreath K ↥A X :=
    { toFun := fun w => ⟨w.1.left, ⟨w.1.right, w.2⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => SemidirectProduct.ext (Lamp.ext fun _ => rfl) rfl }
  refine residuallyFinite_of_injective ψ fun v w h => ?_
  have hleft : v.1.left = w.1.left := congrArg (fun z : Wreath K ↥A X => z.left) h
  have hright : v.1.right = w.1.right := congrArg (fun z : Wreath K ↥A X => (z.right : H)) h
  exact Subtype.ext (SemidirectProduct.ext hleft hright)

/-! ## The group -/

section DoubleWreath

variable {G : Type} [Group G]

/-- The diagonal copy of `Γ` in `G × G`. -/
def diagonal (Γ : Subgroup G) : Subgroup (G × G) where
  carrier := {p | p.1 ∈ Γ ∧ p.2 = p.1}
  one_mem' := ⟨Γ.one_mem, rfl⟩
  mul_mem' := fun ha hb => ⟨Γ.mul_mem ha.1 hb.1, congrArg₂ (fun x y : G => x * y) ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨Γ.inv_mem ha.1, congrArg (fun x : G => x⁻¹) ha.2⟩

theorem mem_diagonal {Γ : Subgroup G} {p : G × G} : p ∈ diagonal Γ ↔ p.1 ∈ Γ ∧ p.2 = p.1 :=
  Iff.rfl

/-- The wreath product of `ℤ/2` with `G × G` over the cosets of the diagonal copy of `Γ`. -/
abbrev DoubleWreath (Γ : Subgroup G) : Type :=
  Wreath (Multiplicative (ZMod 2)) (G × G) ((G × G) ⧸ diagonal Γ)

/-- The preimage of `G × 1` in `DoubleWreath Γ`. -/
def leftFactor (Γ : Subgroup G) : Subgroup (DoubleWreath Γ) :=
  (MonoidHom.snd G G).ker.comap rightHom

/-- The preimage of `1 × G` in `DoubleWreath Γ`. -/
def rightFactor (Γ : Subgroup G) : Subgroup (DoubleWreath Γ) :=
  (MonoidHom.fst G G).ker.comap rightHom

theorem mem_leftFactor {Γ : Subgroup G} {w : DoubleWreath Γ} :
    w ∈ leftFactor Γ ↔ w.right.2 = 1 :=
  Iff.rfl

theorem mem_rightFactor {Γ : Subgroup G} {w : DoubleWreath Γ} :
    w ∈ rightFactor Γ ↔ w.right.1 = 1 :=
  Iff.rfl

theorem leftFactor_normal (Γ : Subgroup G) : (leftFactor Γ).Normal :=
  (MonoidHom.normal_ker (MonoidHom.snd G G)).comap rightHom

theorem rightFactor_normal (Γ : Subgroup G) : (rightFactor Γ).Normal :=
  (MonoidHom.normal_ker (MonoidHom.fst G G)).comap rightHom

/-- `P = N₁ N₂`. -/
theorem exists_mul_eq (Γ : Subgroup G) (w : DoubleWreath Γ) :
    ∃ a ∈ leftFactor Γ, ∃ b ∈ rightFactor Γ, a * b = w := by
  let b : DoubleWreath Γ := inr (1, w.right.2)
  exact ⟨w * b⁻¹, mem_leftFactor.mpr (mul_inv_cancel w.right.2), b, mem_rightFactor.mpr rfl,
    inv_mul_cancel_right w b⟩

theorem leftFactor_sup_rightFactor (Γ : Subgroup G) : leftFactor Γ ⊔ rightFactor Γ = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_eq Γ w
  rw [← hab]
  exact Subgroup.mul_mem_sup ha hb

/-- Every element of the intersection has order at most two, so the intersection is an elementary
abelian 2-group. -/
theorem mul_self_of_mem_inf (Γ : Subgroup G) (w : DoubleWreath Γ)
    (hw : w ∈ leftFactor Γ ⊓ rightFactor Γ) : w * w = 1 := by
  have hr : w.right = 1 := Prod.ext (mem_rightFactor.mp hw.2) (mem_leftFactor.mp hw.1)
  have htwo : ∀ c : ZMod 2, c + c = 0 := by decide
  refine SemidirectProduct.ext (Lamp.ext fun x => ?_) ?_
  · rw [SemidirectProduct.mul_left, hr, map_one]
    change w.left.toFun x * w.left.toFun x = 1
    exact congrArg Multiplicative.ofAdd (htwo (Multiplicative.toAdd (w.left.toFun x)))
  · show w.right * w.right = 1
    rw [hr, mul_one]

/-- An element of `G × G` that fixes a coset of the diagonal copy of `Γ` is trivial as soon as one
of its coordinates is trivial. -/
theorem snd_eq_one_iff_of_smul_eq {Γ : Subgroup G} {p : G × G} {x : (G × G) ⧸ diagonal Γ}
    (hx : p • x = x) : p.2 = 1 ↔ p.1 = 1 := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective x
  have hx' : (QuotientGroup.mk (p * r) : (G × G) ⧸ diagonal Γ) = QuotientGroup.mk r := hx
  have hmem : (p.2 * r.2)⁻¹ * r.2 = (p.1 * r.1)⁻¹ * r.1 :=
    (mem_diagonal.mp (QuotientGroup.eq.mp hx')).2
  have haux : ∀ a b : G, (a * b)⁻¹ * b = 1 ↔ a = 1 := fun a b => by
    rw [inv_mul_eq_one, mul_eq_right]
  rw [← haux p.2 r.2, hmem, haux]

theorem leftFactor_residuallyFinite [Group.ResiduallyFinite G] (Γ : Subgroup G) :
    Group.ResiduallyFinite ↥(leftFactor Γ) :=
  residuallyFinite_comap_rightHom (K := Multiplicative (ZMod 2)) (MonoidHom.snd G G).ker
    fun a ha _ hx => by
      have h2 : a.2 = 1 := ha
      exact Prod.ext ((snd_eq_one_iff_of_smul_eq hx).mp h2) h2

theorem rightFactor_residuallyFinite [Group.ResiduallyFinite G] (Γ : Subgroup G) :
    Group.ResiduallyFinite ↥(rightFactor Γ) :=
  residuallyFinite_comap_rightHom (K := Multiplicative (ZMod 2)) (MonoidHom.fst G G).ker
    fun a ha _ hx => by
      have h1 : a.1 = 1 := ha
      exact Prod.ext h1 ((snd_eq_one_iff_of_smul_eq hx).mpr h1)

theorem doubleWreath_fg (hG : Group.FG G) (Γ : Subgroup G) : Group.FG (DoubleWreath Γ) :=
  wreath_quotient_fg (diagonal Γ) inferInstance inferInstance

/-! ## The diagonal orbit -/

/-- The orbit of the base coset under the diagonal copy of `G` is a copy of `G ⧸ Γ`. -/
def diagSite (Γ : Subgroup G) : G ⧸ Γ → (G × G) ⧸ diagonal Γ :=
  Quotient.map' (fun g => (g, g)) fun _ _ hab =>
    QuotientGroup.leftRel_apply.mpr
      (mem_diagonal.mpr ⟨QuotientGroup.leftRel_apply.mp hab, rfl⟩)

theorem diagSite_injective (Γ : Subgroup G) : Function.Injective (diagSite Γ) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have hxy' : (QuotientGroup.mk (a, a) : (G × G) ⧸ diagonal Γ) = QuotientGroup.mk (b, b) := hxy
  exact QuotientGroup.eq.mpr (mem_diagonal.mp (QuotientGroup.eq.mp hxy')).1

theorem diagSite_smul (Γ : Subgroup G) (g : G) (x : G ⧸ Γ) :
    diagSite Γ (g • x) = (MonoidHom.id G).prod (MonoidHom.id G) g • diagSite Γ x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Pushing lamps forward along an injective map of sites is injective. -/
theorem push_injective {K X Y : Type} [CommGroup K] {q : X → Y} (hq : Function.Injective q) :
    Function.Injective (push (K := K) q) := by
  have key : ∀ (f : Lamp K X) (x : X), pushFun q f (q x) = f.toFun x := fun f x =>
    pushFun_eq_of_unique q f fun _ _ hz => hq hz
  intro f g hfg
  refine Lamp.ext fun x => ?_
  exact (key f x).symm.trans
    ((congrArg (fun l : Lamp K Y => l.toFun (q x)) hfg).trans (key g x))

/-- `DoubleWreath Γ` contains the wreath product over `G ⧸ Γ`, so it is not sofic if that one is
not. -/
theorem not_isSofic_doubleWreath {Γ : Subgroup G}
    (h : ¬ IsSofic (Wreath (Multiplicative (ZMod 2)) G (G ⧸ Γ))) :
    ¬ IsSofic (DoubleWreath Γ) := by
  classical
  intro hP
  refine h (isSofic_of_injective
    (wreathMap ((MonoidHom.id G).prod (MonoidHom.id G)) (diagSite Γ) (diagSite_smul Γ)) ?_ hP)
  intro v w hvw
  refine SemidirectProduct.ext (push_injective (diagSite_injective Γ) ?_) ?_
  · exact congrArg SemidirectProduct.left hvw
  · exact congrArg (fun z : DoubleWreath Γ => z.right.1) hvw

end DoubleWreath

/-! ## Maximal normal sofic subgroups -/

section Maximal

variable {P : Type} [Group P]

/-- The union of a nonempty chain of sofic subgroups is sofic. -/
theorem isSofic_sSup_of_isChain {c : Set (Subgroup P)} (hne : c.Nonempty)
    (hc : IsChain (· ≤ ·) c) (hs : ∀ N ∈ c, IsSofic ↥N) : IsSofic ↥(sSup c) := by
  classical
  have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
  have hcover : ∀ F : Finset ↥(sSup c), ∃ N ∈ c, ∀ g ∈ F, (g : P) ∈ N := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
        obtain ⟨N, hN⟩ := hne
        exact ⟨N, hN, by simp⟩
    | insert g F _ ih =>
        obtain ⟨N, hN, hF⟩ := ih
        obtain ⟨L, hL, hg⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp g.2
        obtain ⟨U, hU, hNU, hLU⟩ := hdir N hN L hL
        refine ⟨U, hU, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with hxg | hxF
        · rw [hxg]
          exact hLU hg
        · exact hNU (hF x hxF)
  refine isSofic_of_local fun F => ?_
  obtain ⟨N, hN, hF⟩ := hcover F
  exact ⟨↥N, inferInstance, Subgroup.inclusion (le_sSup hN), Subgroup.inclusion_injective _,
    hs N hN, fun g hg => ⟨⟨(g : P), hF g hg⟩, rfl⟩⟩

/-- Every normal sofic subgroup lies in a maximal normal sofic subgroup. -/
theorem exists_maximal_normal_sofic {N : Subgroup P} (hN : N.Normal) (hs : IsSofic ↥N) :
    ∃ M : Subgroup P, N ≤ M ∧ Maximal (fun L : Subgroup P => L.Normal ∧ IsSofic ↥L) M := by
  refine zorn_le_nonempty₀ {L : Subgroup P | L.Normal ∧ IsSofic ↥L} ?_ N ⟨hN, hs⟩
  intro c hcs hc y hy
  have hne : c.Nonempty := ⟨y, hy⟩
  refine ⟨sSup c, ⟨⟨fun x hx g => ?_⟩, isSofic_sSup_of_isChain hne hc fun L hL => (hcs hL).2⟩,
    fun _ hz => le_sSup hz⟩
  obtain ⟨L, hL, hxL⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hx
  exact (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mpr
    ⟨L, hL, (hcs hL).1.conj_mem x hxL g⟩

/-- **No largest normal sofic subgroup.**  Suppose that two normal sofic subgroups generate a group
that is not sofic.  Then the group has no largest normal sofic subgroup, and it has two different
maximal ones. -/
theorem no_largest_normal_sofic {N₁ N₂ : Subgroup P} (h₁ : N₁.Normal) (h₂ : N₂.Normal)
    (hs₁ : IsSofic ↥N₁) (hs₂ : IsSofic ↥N₂) (hsup : N₁ ⊔ N₂ = ⊤) (hP : ¬ IsSofic P) :
    (¬ ∃ R : Subgroup P, IsGreatest {N : Subgroup P | N.Normal ∧ IsSofic ↥N} R) ∧
      ∃ M₁ M₂ : Subgroup P, M₁ ≠ M₂ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₁ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₂ := by
  have key : ∀ M : Subgroup P, N₁ ≤ M → N₂ ≤ M → ¬ IsSofic ↥M := by
    intro M hM₁ hM₂ hM
    have htop : M = ⊤ := top_le_iff.mp (hsup.symm.le.trans (sup_le hM₁ hM₂))
    subst htop
    exact hP ((isSofic_mulEquiv_iff Subgroup.topEquiv).mp hM)
  constructor
  · rintro ⟨R, hR, hub⟩
    exact key R (hub ⟨h₁, hs₁⟩) (hub ⟨h₂, hs₂⟩) hR.2
  · obtain ⟨M₁, hle₁, hmax₁⟩ := exists_maximal_normal_sofic h₁ hs₁
    obtain ⟨M₂, hle₂, hmax₂⟩ := exists_maximal_normal_sofic h₂ hs₂
    refine ⟨M₁, M₂, fun heq => ?_, hmax₁, hmax₂⟩
    exact key M₁ hle₁ (heq ▸ hle₂) hmax₁.prop.2

end Maximal

end NormalSoficSubgroups

end GroupApproximation

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Groups.KervaireSteinberg

/-!
# Hopf's formula for a superperfect group

For a perfect group all of whose central extensions split, and a free group `F` that maps onto it
with kernel `N`, every element of `N ∩ [F, F]` lies in `[F, N]`.
-/

@[expose] public section

set_option autoImplicit false

section

namespace BorsukMutualDomination.HopfFormula

open scoped commutatorElement

universe u v w

section Quotients

variable {F : Type u} [Group F]

/-- `x` maps to `1` in `F ⧸ N` iff `x ∈ N`. -/
theorem mk'_eq_one_iff (N : Subgroup F) [N.Normal] (x : F) :
    QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

/-- For a normal subgroup `N` (e.g. the relators `R`), the image of `N` in `F ⧸ [F, N]` is
central. -/
theorem mk'_mem_center_of_mem (N : Subgroup F) [N.Normal] {r : F} (hr : r ∈ N) :
    QuotientGroup.mk' ⁅(⊤ : Subgroup F), N⁆ r ∈
      Subgroup.center (F ⧸ ⁅(⊤ : Subgroup F), N⁆) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⁅(⊤ : Subgroup F), N⁆ g
  have h1 : ⁅x, r⁆ ∈ ⁅(⊤ : Subgroup F), N⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hr
  have h2 := (mk'_eq_one_iff ⁅(⊤ : Subgroup F), N⁆ ⁅x, r⁆).mpr h1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
  exact h2

/-- The commutator bracket ignores central factors: `⁅a c, b d⁆ = ⁅a, b⁆` for central `c, d`. -/
theorem commutatorElement_mul_mul_of_mem_center (a b c d : F) (hc : c ∈ Subgroup.center F)
    (hd : d ∈ Subgroup.center F) : ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
  have hc' := Subgroup.mem_center_iff.mp hc
  have hd' := Subgroup.mem_center_iff.mp hd
  calc ⁅a * c, b * d⁆ = a * (c * (b * d)) * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by group
    _ = a * (b * d * c) * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [hc' (b * d)]
    _ = a * b * (d * a⁻¹) * d⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * d) * d⁻¹ * b⁻¹ := by rw [hd' a⁻¹]
    _ = ⁅a, b⁆ := by group

end Quotients

/-- **Two lifts agree on `[F,F]` modulo `[F', ker g]`.**  If `φ ψ : F →* F'` satisfy
`g ∘ φ = g ∘ ψ`, then `φ x ≡ ψ x` modulo `⁅⊤, ker g⁆` for every `x ∈ [F, F]`.  The defect
`(φ a)⁻¹ ψ a` lies in `ker g`, whose image in `F' ⧸ [F', ker g]` is central, and the bracket
ignores central factors.  This yields independence of the Hopf multiplier from the presentation. -/
theorem mk'_comp_eq_of_mem_commutator {F : Type u} {F' : Type v} {G : Type w} [Group F]
    [Group F'] [Group G] (g : F' →* G) (φ ψ : F →* F') (h : g.comp φ = g.comp ψ) {x : F}
    (hx : x ∈ commutator F) :
    QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ (φ x) =
      QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ (ψ x) := by
  have hker : ∀ a : F, (φ a)⁻¹ * ψ a ∈ g.ker := by
    intro a
    have ha : g (φ a) = g (ψ a) := DFunLike.congr_fun h a
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
  have hc : ∀ a : F, QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ ((φ a)⁻¹ * ψ a) ∈
      Subgroup.center (F' ⧸ ⁅(⊤ : Subgroup F'), g.ker⁆) :=
    fun a => mk'_mem_center_of_mem g.ker (hker a)
  have hψ : ∀ a : F, QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ (ψ a) =
      QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ (φ a) *
        QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ ((φ a)⁻¹ * ψ a) := by
    intro a
    rw [← map_mul, mul_inv_cancel_left]
  have hEq : Set.EqOn ((QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆).comp φ)
      ((QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆).comp ψ)
      {y : F | ∃ g₁ ∈ (⊤ : Subgroup F), ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = y} := by
    rintro y ⟨a, -, b, -, rfl⟩
    simp only [MonoidHom.comp_apply, map_commutatorElement]
    rw [hψ a, hψ b]
    exact (commutatorElement_mul_mul_of_mem_center _ _ _ _ (hc a) (hc b)).symm
  have hx' : x ∈ Subgroup.closure
      {y : F | ∃ g₁ ∈ (⊤ : Subgroup F), ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = y} := by
    rw [_root_.commutator_def, Subgroup.commutator_def] at hx
    exact hx
  exact MonoidHom.eqOn_closure hEq hx'

/-- **Free groups lift through surjections.** -/
theorem exists_freeGroup_lift {α : Type u} {G : Type v} {H : Type w} [Group G] [Group H]
    (f : FreeGroup α →* G) (p : H →* G) (hp : Function.Surjective p) :
    ∃ φ : FreeGroup α →* H, p.comp φ = f := by
  choose s hs using fun a : α => hp (f (FreeGroup.of a))
  refine ⟨FreeGroup.lift s, FreeGroup.ext_hom _ _ fun a => ?_⟩
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hs a]

/-- A homomorphism carries `[F, F]` into `[F', F']`. -/
theorem map_commutator_le {F : Type u} {F' : Type v} [Group F] [Group F'] (φ : F →* F') :
    (commutator F).map φ ≤ commutator F' := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top le_top

/-- A surjection carries `[F, F]` onto `[F', F']`. -/
theorem map_commutator_of_surjective {F : Type u} {F' : Type v} [Group F] [Group F']
    (φ : F →* F') (hφ : Function.Surjective φ) : (commutator F).map φ = commutator F' := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective φ hφ]

end BorsukMutualDomination.HopfFormula

end

section

namespace BorsukMutualDomination.HopfFormula

open scoped commutatorElement

universe u v w u' v'

section Multiplier

variable {F : Type u} {G : Type v} [Group F] [Group G]

/-- **Hopf multiplier** of a surjection `f : F ↠ G` with kernel `R`: the image of `R ∩ [F,F]` in
`F ⧸ [F, R]`, i.e. `(R ∩ [F,F]) / [F,R]` (Hopf's formula for `H₂(G; ℤ)` when `F` is free). -/
def hopfMultiplier (f : F →* G) : Subgroup (F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆) :=
  (f.ker ⊓ commutator F).map (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆)

theorem mem_hopfMultiplier (f : F →* G) {y : F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆} :
    y ∈ hopfMultiplier f ↔
      ∃ x ∈ f.ker ⊓ commutator F, QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x = y :=
  Subgroup.mem_map

/-- The Hopf multiplier vanishes iff `R ∩ [F,F] ≤ [F,R]`. -/
theorem hopfMultiplier_eq_bot_iff (f : F →* G) :
    hopfMultiplier f = ⊥ ↔ f.ker ⊓ commutator F ≤ ⁅(⊤ : Subgroup F), f.ker⁆ := by
  rw [hopfMultiplier, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end Multiplier

section Functoriality

variable {F : Type u} {G : Type v} {F' : Type u'} {G' : Type v'} [Group F] [Group G] [Group F']
  [Group G']

/-- A map of presentations `φ : F → F'` with `φ (ker f) ≤ ker g` maps `[F, ker f]` into
`[F', ker g]`. -/
theorem commutator_ker_le_comap (f : F →* G) (g : F' →* G') (φ : F →* F')
    (hker : f.ker ≤ g.ker.comap φ) :
    ⁅(⊤ : Subgroup F), f.ker⁆ ≤ ⁅(⊤ : Subgroup F'), g.ker⁆.comap φ := by
  rw [Subgroup.commutator_le]
  intro a _ b hb
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (φ a))
    (Subgroup.mem_comap.mp (hker hb))

/-- The induced map `F ⧸ [F, ker f] → F' ⧸ [F', ker g]`. -/
def hopfQuotientMap (f : F →* G) (g : F' →* G') (φ : F →* F') (hker : f.ker ≤ g.ker.comap φ) :
    F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆ →* F' ⧸ ⁅(⊤ : Subgroup F'), g.ker⁆ :=
  QuotientGroup.map ⁅(⊤ : Subgroup F), f.ker⁆ ⁅(⊤ : Subgroup F'), g.ker⁆ φ
    (commutator_ker_le_comap f g φ hker)

theorem hopfQuotientMap_mk' (f : F →* G) (g : F' →* G') (φ : F →* F')
    (hker : f.ker ≤ g.ker.comap φ) (x : F) :
    hopfQuotientMap f g φ hker (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x) =
      QuotientGroup.mk' ⁅(⊤ : Subgroup F'), g.ker⁆ (φ x) :=
  rfl

/-- The induced map carries the Hopf multiplier of `f` into that of `g`. -/
theorem map_hopfMultiplier_le (f : F →* G) (g : F' →* G') (φ : F →* F')
    (hker : f.ker ≤ g.ker.comap φ) :
    (hopfMultiplier f).map (hopfQuotientMap f g φ hker) ≤ hopfMultiplier g := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨x, hx, rfl⟩ := (mem_hopfMultiplier f).mp hz
  obtain ⟨hxk, hxc⟩ := Subgroup.mem_inf.mp hx
  refine (mem_hopfMultiplier g).mpr ⟨φ x, Subgroup.mem_inf.mpr ⟨Subgroup.mem_comap.mp (hker hxk),
    map_commutator_le φ (Subgroup.mem_map_of_mem φ hxc)⟩, ?_⟩
  exact (hopfQuotientMap_mk' f g φ hker x).symm

/-- **Functoriality of the Hopf multiplier** along a map of presentations. -/
def hopfMultiplierMap (f : F →* G) (g : F' →* G') (φ : F →* F')
    (hker : f.ker ≤ g.ker.comap φ) : hopfMultiplier f →* hopfMultiplier g where
  toFun y := ⟨hopfQuotientMap f g φ hker y,
    map_hopfMultiplier_le f g φ hker (Subgroup.mem_map_of_mem _ y.2)⟩
  map_one' := Subtype.ext (map_one (hopfQuotientMap f g φ hker))
  map_mul' y z := Subtype.ext (map_mul (hopfQuotientMap f g φ hker) y.1 z.1)

end Functoriality

section Independence

variable {F : Type u} {F' : Type v} {G : Type w} [Group F] [Group F'] [Group G]

/-- If `g ∘ φ = f`, then `φ (ker f) ≤ ker g`. -/
theorem ker_le_comap_ker_of_comp_eq (f : F →* G) (g : F' →* G) (φ : F →* F')
    (hφ : g.comp φ = f) : f.ker ≤ g.ker.comap φ := by
  intro x hx
  rw [Subgroup.mem_comap, MonoidHom.mem_ker]
  have h1 : g (φ x) = f x := DFunLike.congr_fun hφ x
  rw [h1]
  exact MonoidHom.mem_ker.mp hx

/-- Round trip of lifts is the identity on the Hopf multiplier. -/
theorem hopfQuotientMap_comp_eq_self (f : F →* G) (g : F' →* G) (φ : F →* F') (ψ : F' →* F)
    (hφ : g.comp φ = f) (hψ : f.comp ψ = g) {z : F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆}
    (hz : z ∈ hopfMultiplier f) :
    hopfQuotientMap g f ψ (ker_le_comap_ker_of_comp_eq g f ψ hψ)
      (hopfQuotientMap f g φ (ker_le_comap_ker_of_comp_eq f g φ hφ) z) = z := by
  have hcomp : f.comp (ψ.comp φ) = f.comp (MonoidHom.id F) := by
    refine MonoidHom.ext fun x => ?_
    have h1 : f (ψ (φ x)) = g (φ x) := DFunLike.congr_fun hψ (φ x)
    have h2 : g (φ x) = f x := DFunLike.congr_fun hφ x
    exact h1.trans h2
  obtain ⟨x, hx, rfl⟩ := (mem_hopfMultiplier f).mp hz
  exact mk'_comp_eq_of_mem_commutator f (ψ.comp φ) (MonoidHom.id F) hcomp
    (Subgroup.mem_inf.mp hx).2

/-- **Independence of presentation.**  If `f : F ↠ G` and `g : F' ↠ G` admit lifts `φ : F → F'`
and `ψ : F' → F` over `G`, then their Hopf multipliers are isomorphic.  (Hopf 1942; Brown,
*Cohomology of Groups*, II.5.) -/
def hopfMultiplierEquivOfLifts (f : F →* G) (g : F' →* G) (φ : F →* F') (ψ : F' →* F)
    (hφ : g.comp φ = f) (hψ : f.comp ψ = g) : hopfMultiplier f ≃* hopfMultiplier g :=
  MonoidHom.toMulEquiv
    (hopfMultiplierMap f g φ (ker_le_comap_ker_of_comp_eq f g φ hφ))
    (hopfMultiplierMap g f ψ (ker_le_comap_ker_of_comp_eq g f ψ hψ))
    (MonoidHom.ext fun y => Subtype.ext (hopfQuotientMap_comp_eq_self f g φ ψ hφ hψ y.2))
    (MonoidHom.ext fun y => Subtype.ext (hopfQuotientMap_comp_eq_self g f ψ φ hψ hφ y.2))

end Independence

/-- **Independence of presentation for free presentations**: any two free presentations of `G`, in
any universes, have isomorphic Hopf multipliers. -/
noncomputable def hopfMultiplierEquiv {α : Type u} {β : Type v} {G : Type w} [Group G]
    (f : FreeGroup α →* G) (g : FreeGroup β →* G) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : hopfMultiplier f ≃* hopfMultiplier g :=
  hopfMultiplierEquivOfLifts f g (Classical.choose (exists_freeGroup_lift f g hg))
    (Classical.choose (exists_freeGroup_lift g f hf))
    (Classical.choose_spec (exists_freeGroup_lift f g hg))
    (Classical.choose_spec (exists_freeGroup_lift g f hf))

/-- A subgroup isomorphic to the trivial subgroup is trivial. -/
theorem eq_bot_of_mulEquiv {M : Type u} {N : Type v} [Group M] [Group N] {H : Subgroup M}
    {K : Subgroup N} (e : H ≃* K) (hH : H = ⊥) : K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  have h1 : ((e.symm ⟨y, hy⟩ : H) : M) = 1 := Subgroup.mem_bot.mp (hH.le (e.symm ⟨y, hy⟩).2)
  have h2 : e.symm ⟨y, hy⟩ = 1 := Subtype.ext h1
  have h3 : (⟨y, hy⟩ : K) = 1 := by
    rw [← e.apply_symm_apply ⟨y, hy⟩, h2, map_one]
  exact congrArg Subtype.val h3

/-- **Trivial Schur multiplier** (`H₂(G; ℤ) = 0`) in Hopf form: for every free presentation
`R ↪ F ↠ G` (with `F = FreeGroup α`, `α : Type u`), `R ∩ [F,F] ≤ [F,R]`. -/
def HopfMultiplierTrivial (G : Type u) [Group G] : Prop :=
  ∀ (α : Type u) (f : FreeGroup α →* G), Function.Surjective f →
    f.ker ⊓ commutator (FreeGroup α) ≤ ⁅(⊤ : Subgroup (FreeGroup α)), f.ker⁆

/-- One free presentation (in any universe) suffices to check `HopfMultiplierTrivial`. -/
theorem hopfMultiplierTrivial_iff {G : Type u} [Group G] {β : Type v} (f₀ : FreeGroup β →* G)
    (hf₀ : Function.Surjective f₀) :
    HopfMultiplierTrivial G ↔
      f₀.ker ⊓ commutator (FreeGroup β) ≤ ⁅(⊤ : Subgroup (FreeGroup β)), f₀.ker⁆ := by
  constructor
  · intro h
    have h1 : hopfMultiplier (FreeGroup.prod : FreeGroup G →* G) = ⊥ :=
      (hopfMultiplier_eq_bot_iff _).mpr (h G FreeGroup.prod FreeGroup.prod_surjective)
    exact (hopfMultiplier_eq_bot_iff f₀).mp
      (eq_bot_of_mulEquiv (hopfMultiplierEquiv FreeGroup.prod f₀ FreeGroup.prod_surjective hf₀) h1)
  · intro h α f hf
    exact (hopfMultiplier_eq_bot_iff f).mp
      (eq_bot_of_mulEquiv (hopfMultiplierEquiv f₀ f hf₀ hf) ((hopfMultiplier_eq_bot_iff f₀).mpr h))

end BorsukMutualDomination.HopfFormula

end

section

namespace BorsukMutualDomination.Superperfect

universe u v

/-- A group `G` is **superperfect** (in central-extension form) if every central extension
`E ↠ G` with `E` perfect is injective.  For perfect `G` this says `H₂(G; ℤ) = 0`. -/
def IsSuperperfect (G : Type u) [Group G] : Prop :=
  ∀ (E : Type) [Group E] (P : CentralExtension E G),
    _root_.commutator E = ⊤ → Function.Injective P.projection

/-- **Formal splitting.**  A central extension `π : E ↠ G` with a homomorphic section `s` and
perfect `E` is injective: `ψ(x) = x · s(π x)⁻¹` is a homomorphism into the centre, so it kills
`[E, E] = E`, whence `x = s(π x)`. -/
theorem projection_injective_of_section {E : Type u} {G : Type v} [Group E] [Group G]
    (P : CentralExtension E G) (s : G →* E) (hs : P.projection.comp s = MonoidHom.id G)
    (hE : _root_.commutator E = ⊤) : Function.Injective P.projection := by
  have hsg : ∀ g : G, P.projection (s g) = g := fun g => DFunLike.congr_fun hs g
  have hcen : ∀ x : E, x * (s (P.projection x))⁻¹ ∈ Subgroup.center E := fun x => by
    apply P.ker_le_center
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsg, mul_inv_cancel]
  let ψ : E →* E := MonoidHom.mk' (fun x => x * (s (P.projection x))⁻¹) (fun x y => by
    have ha := Subgroup.mem_center_iff.mp (hcen y)
    show x * y * (s (P.projection (x * y)))⁻¹ =
      x * (s (P.projection x))⁻¹ * (y * (s (P.projection y))⁻¹)
    rw [map_mul, map_mul, mul_inv_rev, ha (x * (s (P.projection x))⁻¹)]
    calc x * y * ((s (P.projection y))⁻¹ * (s (P.projection x))⁻¹)
        = x * (y * (s (P.projection y))⁻¹) * (s (P.projection x))⁻¹ := by
          simp only [mul_assoc]
      _ = y * (s (P.projection y))⁻¹ * x * (s (P.projection x))⁻¹ := by rw [ha x]
      _ = y * (s (P.projection y))⁻¹ * (x * (s (P.projection x))⁻¹) := mul_assoc _ _ _)
  have hψ : ∀ x : E, ψ x = x * (s (P.projection x))⁻¹ := fun _ => rfl
  have hle : _root_.commutator E ≤ ψ.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    have h₂ : ψ g₂ ∈ Subgroup.center E := by
      rw [hψ]
      exact hcen g₂
    exact (Subgroup.mem_center_iff.mp h₂ (ψ g₁))
  have hfix : ∀ x : E, x = s (P.projection x) := fun x => by
    have hmem : x ∈ _root_.commutator E := by
      rw [hE]
      exact Subgroup.mem_top x
    have h₁ : ψ x = 1 := MonoidHom.mem_ker.mp (hle hmem)
    rw [hψ] at h₁
    exact mul_inv_eq_one.mp h₁
  intro x y hxy
  calc x = s (P.projection x) := hfix x
    _ = s (P.projection y) := by rw [hxy]
    _ = y := (hfix y).symm

/-- If every central extension of `G` (with total group in `Type`) has a homomorphic section,
then `G` is superperfect. -/
theorem isSuperperfect_of_forall_section {G : Type u} [Group G]
    (h : ∀ (E : Type) [Group E] (P : CentralExtension E G),
      ∃ s : G →* E, P.projection.comp s = MonoidHom.id G) :
    IsSuperperfect G := by
  intro E _ P hE
  obtain ⟨s, hs⟩ := h E P
  exact projection_injective_of_section P s hs hE

/-- **Kervaire–Steinberg.**  For `n ≥ 5` every central extension of `Stₙ(R)` splits, so the
Steinberg group is superperfect. -/
theorem isSuperperfect_steinberg {R : Type u} [Ring R] {n : ℕ} (hn : 5 ≤ n) :
    IsSuperperfect (SteinbergGroup (Fin n) R) := by
  apply isSuperperfect_of_forall_section
  intro E _ P
  exact KervaireSteinberg.every_centralExtension_splits hn P

end BorsukMutualDomination.Superperfect

end

section

namespace BorsukMutualDomination.HopfFormula

open scoped commutatorElement

universe u v w

section Cover

variable {F : Type u} {G : Type v} [Group F] [Group G]

/-- The map `F ⧸ [F, ker f] → G` induced by `f`. -/
def hopfLift (f : F →* G) : F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆ →* G :=
  QuotientGroup.lift ⁅(⊤ : Subgroup F), f.ker⁆ f
    (Subgroup.commutator_le_right (⊤ : Subgroup F) f.ker)

/-- The **Hopf cover** `[F,F]/[F,R]`, as the image of `[F,F]` in `F ⧸ [F,R]`. -/
def hopfCover (f : F →* G) : Subgroup (F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆) :=
  (commutator F).map (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆)

theorem mk'_mem_hopfCover (f : F →* G) {x : F} (hx : x ∈ commutator F) :
    QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x ∈ hopfCover f :=
  Subgroup.mem_map_of_mem _ hx

/-- The projection `[F,F]/[F,R] → G`. -/
def hopfCoverProjection (f : F →* G) : hopfCover f →* G :=
  (hopfLift f).comp (hopfCover f).subtype

theorem hopfCoverProjection_mk' (f : F →* G) (x : F)
    (hx : QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x ∈ hopfCover f) :
    hopfCoverProjection f ⟨QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x, hx⟩ = f x :=
  rfl

/-- For perfect `G`, the projection of the Hopf cover is surjective. -/
theorem hopfCoverProjection_surjective (f : F →* G) (hf : Function.Surjective f)
    (hGp : commutator G = ⊤) : Function.Surjective (hopfCoverProjection f) := by
  intro g
  have hg : g ∈ commutator G := by
    rw [hGp]
    exact Subgroup.mem_top g
  rw [← map_commutator_of_surjective f hf] at hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨⟨QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x, mk'_mem_hopfCover f hx⟩,
    hopfCoverProjection_mk' f x (mk'_mem_hopfCover f hx)⟩

/-- The kernel of the Hopf cover projection is central. -/
theorem hopfCoverProjection_ker_le_center (f : F →* G) :
    (hopfCoverProjection f).ker ≤ Subgroup.center (hopfCover f) := by
  intro e he
  obtain ⟨x, hxc, hxe⟩ := Subgroup.mem_map.mp e.2
  have h2 : hopfCoverProjection f e = f x := by
    have h3 : e = ⟨QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x, mk'_mem_hopfCover f hxc⟩ :=
      Subtype.ext hxe.symm
    rw [h3, hopfCoverProjection_mk']
  have hfx : x ∈ f.ker := by
    rw [MonoidHom.mem_ker, ← h2]
    exact MonoidHom.mem_ker.mp he
  have hc : (e : F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆) ∈
      Subgroup.center (F ⧸ ⁅(⊤ : Subgroup F), f.ker⁆) := by
    rw [← hxe]
    exact mk'_mem_center_of_mem f.ker hfx
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  exact Subgroup.mem_center_iff.mp hc g

/-- For perfect `G`, the Hopf cover is contained in its own commutator. -/
theorem hopfCover_le_commutator (f : F →* G) (hf : Function.Surjective f)
    (hGp : commutator G = ⊤) : hopfCover f ≤ ⁅hopfCover f, hopfCover f⁆ := by
  have hdec : ∀ a : F, ∃ y ∈ commutator F, y⁻¹ * a ∈ f.ker := by
    intro a
    have ha : f a ∈ commutator G := by
      rw [hGp]
      exact Subgroup.mem_top _
    rw [← map_commutator_of_surjective f hf] at ha
    obtain ⟨y, hy, hya⟩ := Subgroup.mem_map.mp ha
    refine ⟨y, hy, ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hya, inv_mul_cancel]
  have hle : commutator F ≤
      ⁅hopfCover f, hopfCover f⁆.comap (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆) := by
    rw [_root_.commutator_def F, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨y, hy, hyr⟩ := hdec a
    obtain ⟨z, hz, hzr⟩ := hdec b
    have key := commutatorElement_mul_mul_of_mem_center
      (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ y)
      (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ z)
      _ _ (mk'_mem_center_of_mem f.ker hyr) (mk'_mem_center_of_mem f.ker hzr)
    rw [← map_mul (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆) y (y⁻¹ * a),
      ← map_mul (QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆) z (z⁻¹ * b),
      mul_inv_cancel_left, mul_inv_cancel_left] at key
    rw [Subgroup.mem_comap, map_commutatorElement, key]
    exact Subgroup.commutator_mem_commutator (mk'_mem_hopfCover f hy) (mk'_mem_hopfCover f hz)
  exact Subgroup.map_le_iff_le_comap.mpr hle

/-- For perfect `G`, the Hopf cover is perfect. -/
theorem commutator_hopfCover_eq_top (f : F →* G) (hf : Function.Surjective f)
    (hGp : commutator G = ⊤) : commutator (hopfCover f) = ⊤ := by
  rw [eq_top_iff]
  intro e _
  have h1 : (hopfCover f).subtype e ∈ ⁅hopfCover f, hopfCover f⁆ :=
    hopfCover_le_commutator f hf hGp e.2
  rw [← Subgroup.map_subtype_commutator (hopfCover f)] at h1
  exact (Subgroup.mem_map_iff_mem (hopfCover f).subtype_injective).mp h1

/-- **The Hopf cover `[F,F]/[F,R] ↠ G` is a perfect central extension** of a perfect group `G`. -/
def hopfCoverExtension (f : F →* G) (hf : Function.Surjective f) (hGp : commutator G = ⊤) :
    BorsukMutualDomination.CentralExtension (hopfCover f) G where
  projection := hopfCoverProjection f
  surjective := hopfCoverProjection_surjective f hf hGp
  ker_le_center := hopfCoverProjection_ker_le_center f

/-- If the Hopf cover projection is injective, then `R ∩ [F,F] ≤ [F,R]`. -/
theorem ker_inf_commutator_le_of_hopfCoverProjection_injective (f : F →* G)
    (hinj : Function.Injective (hopfCoverProjection f)) :
    f.ker ⊓ commutator F ≤ ⁅(⊤ : Subgroup F), f.ker⁆ := by
  intro x hx
  obtain ⟨hxk, hxc⟩ := Subgroup.mem_inf.mp hx
  have h2 : hopfCoverProjection f
      ⟨QuotientGroup.mk' ⁅(⊤ : Subgroup F), f.ker⁆ x, mk'_mem_hopfCover f hxc⟩ =
      hopfCoverProjection f 1 := by
    rw [map_one, hopfCoverProjection_mk']
    exact MonoidHom.mem_ker.mp hxk
  exact (mk'_eq_one_iff ⁅(⊤ : Subgroup F), f.ker⁆ x).mp (congrArg Subtype.val (hinj h2))

end Cover

/-- **Superperfect implies trivial Hopf multiplier** for perfect `G : Type`: apply
superperfectness to the Hopf cover of `FreeGroup.prod : FreeGroup G ↠ G`. -/
theorem hopfMultiplierTrivial_of_isSuperperfect {G : Type} [Group G] (hGp : commutator G = ⊤)
    (h : Superperfect.IsSuperperfect G) : HopfMultiplierTrivial G :=
  (hopfMultiplierTrivial_iff (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective).mpr
    (ker_inf_commutator_le_of_hopfCoverProjection_injective (FreeGroup.prod : FreeGroup G →* G)
      (h ↥(hopfCover (FreeGroup.prod : FreeGroup G →* G))
        (hopfCoverExtension (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective hGp)
        (commutator_hopfCover_eq_top (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective hGp)))

end BorsukMutualDomination.HopfFormula

end

import GroupApproximation.Manuscript.NonMFNotes.Full.TWWKK.QalgStabMuCore

/-!
# Laws of Cuntz's comparison map `μ : q(𝒦 ⊗ B) → 𝒦 ⊗ qB`

For an abstract entrywise functor `S` (`QalgStabMuCore`):

* `map_pi_comp_mu`: `(id_𝒦 ⊗ π_B) ∘ μ_B = π_{𝒦 ⊗ B}`;
* `mu_comp_map_map`: naturality, `μ_C ∘ q(id_𝒦 ⊗ f) = (id_𝒦 ⊗ q f) ∘ μ_B`.

Both are proved by embedding into unitizations and using the uniqueness part of the universal
property of the full free product (`FreeProd.hom_ext`).

Source: J. Cuntz, *A new look at KK-theory*, K-Theory 1 (1987) 31--51, §1 (proof of
Proposition 1.6); arXiv:2404.06840, §3.
Manuscript: `non_mf_group_notes.tex`, UCT hypothesis of `thm:fixed-radical-membership`
(lane TWWKK-C2b-2, work order WO-TWWKK-C2b-2).
-/

namespace GroupApproximation.Full.TWWKK

universe u

noncomputable section

open FreeProd

namespace MuAux

/-! ### Steps for arbitrary algebras

The steps of the calculations below, each for arbitrary algebras.  In `Unitization ℂ (Stab _)`
itself, Lean unfolds the algebra structures at every step and runs into its limit. -/

section Comp

variable {A E E' F : Type*}
  [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [Star A]
  [NonUnitalNonAssocSemiring E] [DistribMulAction ℂ E] [Star E]
  [NonUnitalNonAssocSemiring E'] [DistribMulAction ℂ E'] [Star E']
  [NonUnitalNonAssocSemiring F] [DistribMulAction ℂ F] [Star F]

theorem apply_of_comp_eq {f : E →⋆ₙₐ[ℂ] F} {g : A →⋆ₙₐ[ℂ] E} {k : A →⋆ₙₐ[ℂ] F}
    (h : f.comp g = k) (a : A) : f (g a) = k a :=
  DFunLike.congr_fun h a

theorem apply_of_comp_eq_comp {f : E →⋆ₙₐ[ℂ] F} {g : A →⋆ₙₐ[ℂ] E} {f' : E' →⋆ₙₐ[ℂ] F}
    {g' : A →⋆ₙₐ[ℂ] E'} (h : f.comp g = f'.comp g') (a : A) : f (g a) = f' (g' a) :=
  DFunLike.congr_fun h a

theorem comp_eq_of_apply {f : E →⋆ₙₐ[ℂ] F} {g : A →⋆ₙₐ[ℂ] E} {k : A →⋆ₙₐ[ℂ] F}
    (h : ∀ a, f (g a) = k a) : f.comp g = k :=
  NonUnitalStarAlgHom.ext h

theorem comp_eq_comp_of_apply {f : E →⋆ₙₐ[ℂ] F} {g : A →⋆ₙₐ[ℂ] E} {f' : E' →⋆ₙₐ[ℂ] F}
    {g' : A →⋆ₙₐ[ℂ] E'} (h : ∀ a, f (g a) = f' (g' a)) : f.comp g = f'.comp g' :=
  NonUnitalStarAlgHom.ext h

end Comp

section UnitalComp

variable {E E' : Type*} [Semiring E] [Algebra ℂ E] [Star E] [Semiring E'] [Algebra ℂ E'] [Star E']

theorem unital_apply_of_comp_eq_comp {A F : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    [Semiring F] [Algebra ℂ F] [Star F] {f : E →⋆ₐ[ℂ] F} {g : A →⋆ₐ[ℂ] E} {f' : E' →⋆ₐ[ℂ] F}
    {g' : A →⋆ₐ[ℂ] E'} (h : f.comp g = f'.comp g') (a : A) : f (g a) = f' (g' a) :=
  DFunLike.congr_fun h a

/-- Two composites out of `A * A` agree if they agree on both copies of `A`. -/
theorem freeUnital_comp_ext {A : Type u} [NonUnitalCStarAlgebra A] {D : Type*} [CStarAlgebra D]
    {f : E →⋆ₐ[ℂ] D} {g : FreeUnital A →⋆ₐ[ℂ] E} {f' : E' →⋆ₐ[ℂ] D}
    {g' : FreeUnital A →⋆ₐ[ℂ] E'} (h₁ : ∀ a, f (g (ι₁ A a)) = f' (g' (ι₁ A a)))
    (h₂ : ∀ a, f (g (ι₂ A a)) = f' (g' (ι₂ A a))) : f.comp g = f'.comp g' :=
  FreeProd.hom_ext h₁ h₂

end UnitalComp

section StarMap

variable {E E' F : Type*}
  [NonUnitalSemiring E] [StarRing E] [Module ℂ E] [SMulCommClass ℂ E E] [IsScalarTower ℂ E E]
  [NonUnitalSemiring E'] [StarRing E'] [Module ℂ E'] [SMulCommClass ℂ E' E']
  [IsScalarTower ℂ E' E']
  [NonUnitalSemiring F] [StarRing F] [Module ℂ F] [SMulCommClass ℂ F F] [IsScalarTower ℂ F F]
  [StarModule ℂ F]

theorem starMap_of_eq_inr (p : E →⋆ₙₐ[ℂ] F) {y : Unitization ℂ E} {e : E}
    (hy : y = (e : Unitization ℂ E)) :
    Unitization.starMap p y = ((p e : F) : Unitization ℂ F) :=
  (congrArg (Unitization.starMap p) hy).trans (Unitization.starMap_inr p e)

theorem starMap_eq_starMap (p : E →⋆ₙₐ[ℂ] F) (q : E' →⋆ₙₐ[ℂ] F) {y : Unitization ℂ E}
    {y' : Unitization ℂ E'} {e : E} {e' : E'} (hy : y = (e : Unitization ℂ E))
    (hy' : y' = (e' : Unitization ℂ E')) (h : p e = q e') :
    Unitization.starMap p y = Unitization.starMap q y' :=
  (starMap_of_eq_inr p hy).trans
    ((congrArg (fun w : F => (w : Unitization ℂ F)) h).trans (starMap_of_eq_inr q hy').symm)

theorem eq_of_starMap_eq_starMap (p : E →⋆ₙₐ[ℂ] F) (q : E' →⋆ₙₐ[ℂ] F) {y : Unitization ℂ E}
    {y' : Unitization ℂ E'} {e : E} {e' : E'} (hy : y = (e : Unitization ℂ E))
    (hy' : y' = (e' : Unitization ℂ E'))
    (h : Unitization.starMap p y = Unitization.starMap q y') : p e = q e' :=
  Unitization.inr_injective (R := ℂ)
    ((starMap_of_eq_inr p hy).symm.trans (h.trans (starMap_of_eq_inr q hy')))

theorem eq_starMap (p : E →⋆ₙₐ[ℂ] F) {y : Unitization ℂ E} {z : Unitization ℂ F} {e : E}
    {e' : F} (hy : y = (e : Unitization ℂ E)) (hz : z = (e' : Unitization ℂ F))
    (h : e' = p e) : z = Unitization.starMap p y :=
  hz.trans
    ((congrArg (fun w : F => (w : Unitization ℂ F)) h).trans (starMap_of_eq_inr p hy).symm)

theorem eq_of_eq_starMap (p : E →⋆ₙₐ[ℂ] F) {y : Unitization ℂ E} {z : Unitization ℂ F} {e : E}
    {e' : F} (hy : y = (e : Unitization ℂ E)) (hz : z = (e' : Unitization ℂ F))
    (h : z = Unitization.starMap p y) : e' = p e :=
  Unitization.inr_injective (R := ℂ) (hz.symm.trans (h.trans (starMap_of_eq_inr p hy)))

end StarMap

/-! ### The laws of `μ` -/

/-- `π̃ : A * A → Ã` as a non-unital `⋆`-homomorphism. -/
abbrev piPreNU (A : Type u) [NonUnitalCStarAlgebra A] : FreeUnital A →⋆ₙₐ[ℂ] Unitization ℂ A :=
  (Qalg.piPre A).toNonUnitalStarAlgHom

/-- The inclusion `A ↪ Ã`. -/
abbrev inrNU (A : Type u) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] Unitization ℂ A :=
  Unitization.inrNonUnitalStarAlgHom ℂ A

theorem piPre_eq_inr {A : Type u} [NonUnitalCStarAlgebra A] (x : Qalg A) :
    Qalg.piPre A (x : FreeUnital A) = ((Qalg.pi A x : A) : Unitization ℂ A) :=
  Unitization.ext ((Qalg.fst_piPre_of_mem x.2).trans (Unitization.fst_inr ℂ _).symm) rfl

theorem piPre_ι₂_eq_inr {A : Type u} [NonUnitalCStarAlgebra A] (a : A) :
    Qalg.piPre A (ι₂ A a) = ((0 : A) : Unitization ℂ A) :=
  (Qalg.piPre_ι₂ a).trans (Unitization.inr_zero ℂ).symm

theorem inr_comp_pi (A : Type u) [NonUnitalCStarAlgebra A] :
    (inrNU A).comp (Qalg.pi A) = (piPreNU A).comp (jq A) :=
  NonUnitalStarAlgHom.ext fun x => (piPre_eq_inr x).symm

theorem piPre_comp_ι₁ (A : Type u) [NonUnitalCStarAlgebra A] :
    (piPreNU A).comp (ι₁ A) = inrNU A :=
  NonUnitalStarAlgHom.ext fun a => Qalg.piPre_ι₁ a

theorem piPre_comp_ι₂ (A : Type u) [NonUnitalCStarAlgebra A] : (piPreNU A).comp (ι₂ A) = 0 :=
  NonUnitalStarAlgHom.ext fun a =>
    (Qalg.piPre_ι₂ a).trans (NonUnitalStarAlgHom.zero_apply (R := ℂ) a).symm

section Nat

variable {B C : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

theorem jq_comp_map (f : B →⋆ₙₐ[ℂ] C) :
    (FreeProd.freeMap f).toNonUnitalStarAlgHom.comp (jq B) = (jq C).comp (Qalg.map f) :=
  NonUnitalStarAlgHom.ext fun _ => rfl

theorem freeMap_comp_ι₁ (f : B →⋆ₙₐ[ℂ] C) :
    (FreeProd.freeMap f).toNonUnitalStarAlgHom.comp (ι₁ B) = (ι₁ C).comp f :=
  NonUnitalStarAlgHom.ext fun a => FreeProd.freeMap_ι₁ f a

theorem freeMap_comp_ι₂ (f : B →⋆ₙₐ[ℂ] C) :
    (FreeProd.freeMap f).toNonUnitalStarAlgHom.comp (ι₂ B) = (ι₂ C).comp f :=
  NonUnitalStarAlgHom.ext fun a => FreeProd.freeMap_ι₂ f a

end Nat

namespace StabFunctor

variable (S : StabFunctor.{u})

section Pi

variable (B : Type u) [NonUnitalCStarAlgebra B]

theorem map_piPre_ι₁ : (S.map (piPreNU B)).comp (S.map (ι₁ B)) = S.map (inrNU B) := by
  rw [← S.map_comp, piPre_comp_ι₁]

theorem map_piPre_ι₂ : (S.map (piPreNU B)).comp (S.map (ι₂ B)) = 0 := by
  rw [← S.map_comp, piPre_comp_ι₂, S.map_zero_hom]

theorem map_inr_pi :
    (S.map (inrNU B)).comp (S.map (Qalg.pi B)) = (S.map (piPreNU B)).comp (S.map (jq B)) := by
  rw [← S.map_comp, ← S.map_comp, inr_comp_pi]

theorem mapInr_injective : Function.Injective (S.map (inrNU B)) :=
  injective_of_single (inrNU B)
    (fun a b h => Unitization.inr_injective (R := ℂ) (h : (a : Unitization ℂ B) = b))
    (S.map (inrNU B)) (S.map_single (inrNU B))

theorem map_piPre_ι₁_apply (a : Stab B) :
    S.map (piPreNU B) (S.map (ι₁ B) a) = S.map (inrNU B) a :=
  apply_of_comp_eq (S.map_piPre_ι₁ B) a

theorem map_piPre_ι₂_apply (a : Stab B) :
    S.map (piPreNU B) (S.map (ι₂ B) a) = S.map (inrNU B) 0 :=
  (apply_of_comp_eq (S.map_piPre_ι₂ B) a).trans
    ((NonUnitalStarAlgHom.zero_apply (R := ℂ) (B := Stab (Unitization ℂ B)) a).trans
      (map_zero (S.map (inrNU B))).symm)

theorem map_inr_pi_apply (y : Stab (Qalg B)) :
    S.map (inrNU B) (S.map (Qalg.pi B) y) = S.map (piPreNU B) (S.map (jq B) y) :=
  apply_of_comp_eq_comp (S.map_inr_pi B) y

/-- `emb_mu`, with the embedding `emb` written out. -/
theorem pre_eq_inr (x : Qalg (Stab B)) :
    S.pre B (x : FreeUnital (Stab B)) =
      ((S.map (jq B) (S.mu B x) : Stab (FreeUnital B)) : Unitization ℂ (Stab (FreeUnital B))) :=
  (S.emb_mu B x).symm.trans (S.emb_apply B (S.mu B x))

theorem starMap_comp_pre :
    (Unitization.starMap (S.map (piPreNU B))).comp (S.pre B) =
      (Unitization.starMap (S.map (inrNU B))).comp (Qalg.piPre (Stab B)) :=
  freeUnital_comp_ext
    (fun a => starMap_eq_starMap (S.map (piPreNU B)) (S.map (inrNU B)) (S.pre_ι₁ B a)
      (Qalg.piPre_ι₁ a) (S.map_piPre_ι₁_apply B a))
    (fun a => starMap_eq_starMap (S.map (piPreNU B)) (S.map (inrNU B)) (S.pre_ι₂ B a)
      (piPre_ι₂_eq_inr a) (S.map_piPre_ι₂_apply B a))

theorem starMap_pre_apply (y : FreeUnital (Stab B)) :
    Unitization.starMap (S.map (piPreNU B)) (S.pre B y) =
      Unitization.starMap (S.map (inrNU B)) (Qalg.piPre (Stab B) y) :=
  unital_apply_of_comp_eq_comp (S.starMap_comp_pre B) y

/-- `map_pi_comp_mu` at one element, after the embedding `id_𝒦 ⊗ (B ↪ B^+)`. -/
theorem map_inr_pi_mu (x : Qalg (Stab B)) :
    S.map (inrNU B) (S.map (Qalg.pi B) (S.mu B x)) = S.map (inrNU B) (Qalg.pi (Stab B) x) :=
  (S.map_inr_pi_apply B (S.mu B x)).trans
    (eq_of_starMap_eq_starMap (S.map (piPreNU B)) (S.map (inrNU B)) (S.pre_eq_inr B x)
      (piPre_eq_inr x) (S.starMap_pre_apply B (x : FreeUnital (Stab B))))

/-- **Compatibility of `μ` with `π`**: `(id_𝒦 ⊗ π_B) ∘ μ_B = π_{𝒦 ⊗ B}`. -/
theorem map_pi_comp_mu : (S.map (Qalg.pi B)).comp (S.mu B) = Qalg.pi (Stab B) :=
  comp_eq_of_apply fun x => S.mapInr_injective B (S.map_inr_pi_mu B x)

end Pi

section Nat

variable {B C : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

theorem map_jq_nat (f : B →⋆ₙₐ[ℂ] C) :
    (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom).comp (S.map (jq B)) =
      (S.map (jq C)).comp (S.map (Qalg.map (A := B) (B := C) f)) := by
  rw [← S.map_comp, ← S.map_comp, jq_comp_map]

theorem map_ι₁_nat (f : B →⋆ₙₐ[ℂ] C) :
    (S.map (ι₁ C)).comp (S.map f) =
      (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom).comp (S.map (ι₁ B)) := by
  rw [← S.map_comp, ← S.map_comp, freeMap_comp_ι₁]

theorem map_ι₂_nat (f : B →⋆ₙₐ[ℂ] C) :
    (S.map (ι₂ C)).comp (S.map f) =
      (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom).comp (S.map (ι₂ B)) := by
  rw [← S.map_comp, ← S.map_comp, freeMap_comp_ι₂]

theorem map_jq_nat_apply (f : B →⋆ₙₐ[ℂ] C) (y : Stab (Qalg B)) :
    S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom (S.map (jq B) y) =
      S.map (jq C) (S.map (Qalg.map (A := B) (B := C) f) y) :=
  apply_of_comp_eq_comp (S.map_jq_nat f) y

theorem map_ι₁_nat_apply (f : B →⋆ₙₐ[ℂ] C) (a : Stab B) :
    S.map (ι₁ C) (S.map f a) = S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom (S.map (ι₁ B) a) :=
  apply_of_comp_eq_comp (S.map_ι₁_nat f) a

theorem map_ι₂_nat_apply (f : B →⋆ₙₐ[ℂ] C) (a : Stab B) :
    S.map (ι₂ C) (S.map f a) = S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom (S.map (ι₂ B) a) :=
  apply_of_comp_eq_comp (S.map_ι₂_nat f) a

theorem pre_freeMap_ι₁ (f : B →⋆ₙₐ[ℂ] C) (a : Stab B) :
    S.pre C (FreeProd.freeMap (S.map f) (ι₁ (Stab B) a)) =
      ((S.map (ι₁ C) (S.map f a) : Stab (FreeUnital C)) :
        Unitization ℂ (Stab (FreeUnital C))) :=
  (congrArg (S.pre C) (FreeProd.freeMap_ι₁ (S.map f) a)).trans (S.pre_ι₁ C (S.map f a))

theorem pre_freeMap_ι₂ (f : B →⋆ₙₐ[ℂ] C) (a : Stab B) :
    S.pre C (FreeProd.freeMap (S.map f) (ι₂ (Stab B) a)) =
      ((S.map (ι₂ C) (S.map f a) : Stab (FreeUnital C)) :
        Unitization ℂ (Stab (FreeUnital C))) :=
  (congrArg (S.pre C) (FreeProd.freeMap_ι₂ (S.map f) a)).trans (S.pre_ι₂ C (S.map f a))

theorem pre_comp_freeMap (f : B →⋆ₙₐ[ℂ] C) :
    (S.pre C).comp (FreeProd.freeMap (S.map f)) =
      (Unitization.starMap (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom)).comp (S.pre B) :=
  freeUnital_comp_ext
    (fun a => eq_starMap (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom) (S.pre_ι₁ B a)
      (S.pre_freeMap_ι₁ f a) (S.map_ι₁_nat_apply f a))
    (fun a => eq_starMap (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom) (S.pre_ι₂ B a)
      (S.pre_freeMap_ι₂ f a) (S.map_ι₂_nat_apply f a))

theorem pre_freeMap_apply (f : B →⋆ₙₐ[ℂ] C) (y : FreeUnital (Stab B)) :
    S.pre C (FreeProd.freeMap (S.map f) y) =
      Unitization.starMap (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom) (S.pre B y) :=
  unital_apply_of_comp_eq_comp (S.pre_comp_freeMap f) y

theorem pre_freeMap_eq_inr (f : B →⋆ₙₐ[ℂ] C) (x : Qalg (Stab B)) :
    S.pre C (FreeProd.freeMap (S.map f) (x : FreeUnital (Stab B))) =
      ((S.map (jq C) (S.mu C (Qalg.map (A := Stab B) (B := Stab C) (S.map f) x)) :
        Stab (FreeUnital C)) : Unitization ℂ (Stab (FreeUnital C))) :=
  (congrArg (S.pre C) (Qalg.coe_map (A := Stab B) (B := Stab C) (S.map f) x)).symm.trans
    (S.pre_eq_inr C (Qalg.map (A := Stab B) (B := Stab C) (S.map f) x))

/-- `mu_comp_map_map` at one element, after the embedding `id_𝒦 ⊗ (qC ↪ C * C)`. -/
theorem map_jq_mu_map (f : B →⋆ₙₐ[ℂ] C) (x : Qalg (Stab B)) :
    S.map (jq C) (S.mu C (Qalg.map (A := Stab B) (B := Stab C) (S.map f) x)) =
      S.map (jq C) (S.map (Qalg.map (A := B) (B := C) f) (S.mu B x)) :=
  (eq_of_eq_starMap (S.map (FreeProd.freeMap f).toNonUnitalStarAlgHom) (S.pre_eq_inr B x)
    (S.pre_freeMap_eq_inr f x) (S.pre_freeMap_apply f (x : FreeUnital (Stab B)))).trans
    (S.map_jq_nat_apply f (S.mu B x))

/-- **Naturality of `μ`**: `μ_C ∘ q(id_𝒦 ⊗ f) = (id_𝒦 ⊗ q f) ∘ μ_B`. -/
theorem mu_comp_map_map (f : B →⋆ₙₐ[ℂ] C) :
    (S.mu C).comp (Qalg.map (A := Stab B) (B := Stab C) (S.map f)) =
      (S.map (Qalg.map (A := B) (B := C) f)).comp (S.mu B) :=
  comp_eq_comp_of_apply fun x => S.mapJq_injective C (S.map_jq_mu_map f x)

end Nat

end StabFunctor

end MuAux

end

end GroupApproximation.Full.TWWKK

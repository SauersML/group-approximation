/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Defs
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Modules of type `FP_n`

`FP S n M`: the `S`-module `M` has a partial resolution of length `n` by free
modules of finite rank. Main results:

* `FP.extension`: extensions of modules of type `FP_n` are of type `FP_n`;
* `FP.of_ker`: a quotient of a module of type `FP_{n+1}` by a submodule of type
  `FP_n` is of type `FP_{n+1}`;
* `FP.of_exact`: the criterion with an exact sequence;
* `exists_resolution`: a module that is of type `FP_n` for all `n` has a
  resolution by free modules of finite rank.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Function

/-- The `S`-module `M` is of type `FP_n`: it has a partial resolution of length
`n` by free modules of finite rank. -/
def FP (S : Type) [Ring S] :
    ℕ → (M : Type) → [AddCommGroup M] → [Module S M] → Prop
  | 0, M, _, _ => Module.Finite S M
  | n + 1, M, _, _ => ∃ (k : ℕ) (f : (Fin k → S) →ₗ[S] M),
      Surjective f ∧ FP S n (LinearMap.ker f)

section Modules

variable {S : Type} [Ring S]

theorem FP.of_equiv (n : ℕ) {M M' : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') (h : FP S n M) :
    FP S n M' := by
  cases n with
  | zero =>
    have h' : Module.Finite S M := h
    exact Module.Finite.equiv e
  | succ n =>
    obtain ⟨k, f, hf, hk⟩ := h
    refine ⟨k, e.toLinearMap ∘ₗ f, e.surjective.comp hf, ?_⟩
    rw [LinearEquiv.ker_comp]
    exact hk

theorem FP.finite (n : ℕ) {M : Type} [AddCommGroup M] [Module S M]
    (h : FP S n M) : Module.Finite S M := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨k, f, hf, -⟩ := h
    exact Module.Finite.of_surjective f hf

theorem FP.pred (n : ℕ) : ∀ {M : Type} [AddCommGroup M] [Module S M],
    FP S (n + 1) M → FP S n M := by
  induction n with
  | zero => intro M _ _ h; exact FP.finite 1 h
  | succ n ih =>
    intro M _ _ h
    obtain ⟨k, f, hf, hk⟩ := h
    exact ⟨k, f, hf, ih hk⟩

theorem FP.mono {m n : ℕ} (hmn : m ≤ n) {M : Type} [AddCommGroup M]
    [Module S M] (h : FP S n M) : FP S m M := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (FP.pred _ h)

theorem FP.of_subsingleton (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module S M]
    [Subsingleton M], FP S n M := by
  induction n with
  | zero =>
    intro M _ _ _
    exact Module.Finite.of_surjective (0 : (Fin 0 → S) →ₗ[S] M)
      (fun m => ⟨0, Subsingleton.elim _ _⟩)
  | succ n ih =>
    intro M _ _ _
    exact ⟨0, 0, fun m => ⟨0, Subsingleton.elim _ _⟩, ih _⟩

theorem FP.free (n k : ℕ) : FP S n (Fin k → S) := by
  cases n with
  | zero =>
    exact (inferInstance : Module.Finite S (Fin k → S))
  | succ n =>
    refine ⟨k, LinearMap.id, surjective_id, ?_⟩
    rw [LinearMap.ker_id]
    exact FP.of_subsingleton n _

/-- A cover by any module that is isomorphic to a free module of finite rank. -/
theorem FP.succ_of_cover {n k : ℕ} {E M : Type} [AddCommGroup E] [Module S E]
    [AddCommGroup M] [Module S M] (e : (Fin k → S) ≃ₗ[S] E) (f : E →ₗ[S] M)
    (hf : Surjective f) (h : FP S n (LinearMap.ker f)) : FP S (n + 1) M := by
  refine ⟨k, f ∘ₗ e.toLinearMap, hf.comp e.surjective, ?_⟩
  rw [LinearMap.ker_comp]
  exact FP.of_equiv n (e.ofSubmodule' (LinearMap.ker f)).symm h

/-- `S^(a+c)` is `S^a × S^c`. -/
noncomputable def splitFin (S : Type) [Ring S] (a c : ℕ) :
    (Fin (a + c) → S) ≃ₗ[S] (Fin a → S) × (Fin c → S) :=
  (LinearEquiv.funCongrLeft S S finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin c) S S)

theorem FP.prod_free (n a c : ℕ) : FP S n ((Fin a → S) × (Fin c → S)) :=
  FP.of_equiv n (splitFin S a c) (FP.free n (a + c))

/-- The first step of the horseshoe lemma. -/
theorem horseshoe {A B C : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    (i : A →ₗ[S] B) (p : B →ₗ[S] C) (hp : Surjective p)
    (hex : ∀ b, p b = 0 → ∃ a, i a = b) {a c : ℕ}
    (fA : (Fin a → S) →ₗ[S] A) (hA : Surjective fA)
    (fC : (Fin c → S) →ₗ[S] C) (hC : Surjective fC) :
    ∃ g : (Fin c → S) →ₗ[S] B, p ∘ₗ g = fC ∧
      Surjective ((i ∘ₗ fA).coprod g) := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p fC hp
  refine ⟨g, hg, fun b => ?_⟩
  obtain ⟨y, hy⟩ := hC (p b)
  have h1 : p (b - g y) = 0 := by
    have h2 : p (g y) = fC y := LinearMap.congr_fun hg y
    rw [map_sub, h2, hy, sub_self]
  obtain ⟨a', ha'⟩ := hex _ h1
  obtain ⟨x, hx⟩ := hA a'
  refine ⟨(x, y), ?_⟩
  rw [LinearMap.coprod_apply, LinearMap.comp_apply, hx, ha', sub_add_cancel]

/-- An extension of modules of type `FP_n` is of type `FP_n`. -/
theorem FP.extension (n : ℕ) : ∀ {A B C : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    (i : A →ₗ[S] B) (p : B →ₗ[S] C), Injective i → Surjective p →
    (∀ a, p (i a) = 0) → (∀ b, p b = 0 → ∃ a, i a = b) →
    FP S n A → FP S n C → FP S n B := by
  induction n with
  | zero =>
    intro A B C _ _ _ _ _ _ i p _ hp _ hex hA hC
    have hA' : Module.Finite S A := hA
    have hC' : Module.Finite S C := hC
    obtain ⟨a, fA, hfA⟩ := Module.Finite.exists_fin' S A
    obtain ⟨c, fC, hfC⟩ := Module.Finite.exists_fin' S C
    obtain ⟨g, -, hs⟩ := horseshoe i p hp hex fA hfA fC hfC
    have hP : Module.Finite S ((Fin a → S) × (Fin c → S)) :=
      FP.prod_free 0 a c
    exact Module.Finite.of_surjective _ hs
  | succ n ih =>
    intro A B C _ _ _ _ _ _ i p hi hp hpi hex hA hC
    obtain ⟨a, fA, hfA, kA⟩ := hA
    obtain ⟨c, fC, hfC, kC⟩ := hC
    obtain ⟨g, hg, hs⟩ := horseshoe i p hp hex fA hfA fC hfC
    have hg' : ∀ y, p (g y) = fC y := fun y => LinearMap.congr_fun hg y
    refine FP.succ_of_cover (splitFin S a c) ((i ∘ₗ fA).coprod g) hs ?_
    have hj : ∀ x : LinearMap.ker fA,
        ((LinearMap.inl S (Fin a → S) (Fin c → S)) ∘ₗ
          (LinearMap.ker fA).subtype) x ∈
          LinearMap.ker ((i ∘ₗ fA).coprod g) := by
      intro x
      have hx : fA x.1 = 0 := x.2
      simp [LinearMap.mem_ker, hx]
    have hq : ∀ x : LinearMap.ker ((i ∘ₗ fA).coprod g),
        ((LinearMap.snd S (Fin a → S) (Fin c → S)) ∘ₗ
          (LinearMap.ker ((i ∘ₗ fA).coprod g)).subtype) x ∈
          LinearMap.ker fC := by
      intro x
      have hx : i (fA x.1.1) + g x.1.2 = 0 := x.2
      have hx' := congrArg p hx
      rw [map_add, hpi, zero_add, map_zero, hg'] at hx'
      exact hx'
    refine ih (LinearMap.codRestrict _ _ hj) (LinearMap.codRestrict _ _ hq)
      ?_ ?_ ?_ ?_ kA kC
    · intro x y hxy
      have h1 := congrArg (fun z => (Subtype.val z).1) hxy
      exact Subtype.ext h1
    · rintro ⟨y, hy⟩
      have hy' : fC y = 0 := hy
      obtain ⟨a', ha'⟩ := hex (g y) (by rw [hg', hy'])
      obtain ⟨x, hx⟩ := hfA a'
      refine ⟨⟨(-x, y), ?_⟩, Subtype.ext rfl⟩
      change i (fA (-x)) + g y = 0
      rw [map_neg, map_neg, hx, ha', neg_add_cancel]
    · intro x
      exact Subtype.ext rfl
    · rintro ⟨⟨x, y⟩, hxy⟩ h0
      have hy : y = 0 := congrArg Subtype.val h0
      subst hy
      have hx : i (fA x) + g 0 = 0 := hxy
      rw [map_zero, add_zero] at hx
      have hx' : fA x = 0 := hi (by rw [hx, map_zero])
      exact ⟨⟨x, hx'⟩, Subtype.ext rfl⟩

/-- If `B` is of type `FP_{n+1}` and the kernel of the surjection `p : B → M`
is of type `FP_n`, then `M` is of type `FP_{n+1}`. -/
theorem FP.of_ker {n : ℕ} {B M : Type} [AddCommGroup B] [Module S B]
    [AddCommGroup M] [Module S M] (p : B →ₗ[S] M) (hp : Surjective p)
    (hB : FP S (n + 1) B) (hK : FP S n (LinearMap.ker p)) :
    FP S (n + 1) M := by
  obtain ⟨k, f, hf, hk⟩ := hB
  refine ⟨k, p ∘ₗ f, hp.comp hf, ?_⟩
  have hj : LinearMap.ker f ≤ LinearMap.ker (p ∘ₗ f) :=
    LinearMap.ker_le_ker_comp f p
  have hq : ∀ x : LinearMap.ker (p ∘ₗ f),
      (f ∘ₗ (LinearMap.ker (p ∘ₗ f)).subtype) x ∈ LinearMap.ker p :=
    fun x => x.2
  refine FP.extension n (Submodule.inclusion hj)
    (LinearMap.codRestrict _ _ hq) (Submodule.inclusion_injective hj)
    ?_ ?_ ?_ hk hK
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx⟩ := hf b
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change p (f x) = 0
    rw [hx]
    exact hb
  · intro x
    exact Subtype.ext x.2
  · rintro ⟨x, hx⟩ h0
    have h1 : f x = 0 := congrArg Subtype.val h0
    exact ⟨⟨x, h1⟩, Subtype.ext rfl⟩

/-- The criterion: if `C_n → ⋯ → C_0 → M → 0` is exact at `C_{n-1}, …, C_0`
and `M`, and `C_i` is of type `FP_{n-i}`, then `M` is of type `FP_n`. -/
theorem FP.of_exact (n : ℕ) : ∀ {M : Type} [AddCommGroup M] [Module S M]
    (C : ℕ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module S (C i)]
    (d : ∀ i, C (i + 1) →ₗ[S] C i) (ε : C 0 →ₗ[S] M), Surjective ε →
    (0 < n → ∀ z, ε z = 0 ↔ ∃ c, d 0 c = z) →
    (∀ i, i + 1 < n → ∀ z, d i z = 0 ↔ ∃ c, d (i + 1) c = z) →
    (∀ i, i ≤ n → FP S (n - i) (C i)) → FP S n M := by
  induction n with
  | zero =>
    intro M _ _ C _ _ d ε hε _ _ hC
    have h0 : Module.Finite S (C 0) := hC 0 le_rfl
    exact Module.Finite.of_surjective ε hε
  | succ n ih =>
    intro M _ _ C _ _ d ε hε h0 h hC
    refine FP.of_ker ε hε (hC 0 (Nat.zero_le _)) ?_
    have hd : ∀ c, d 0 c ∈ LinearMap.ker ε :=
      fun c => (h0 (Nat.succ_pos n) _).2 ⟨c, rfl⟩
    refine ih (fun i => C (i + 1)) (fun i => d (i + 1))
      (LinearMap.codRestrict _ (d 0) hd) ?_ ?_ ?_ ?_
    · rintro ⟨z, hz⟩
      obtain ⟨c, hc⟩ := (h0 (Nat.succ_pos n) z).1 hz
      exact ⟨c, Subtype.ext hc⟩
    · intro hn z
      rw [← h 0 (by omega) z]
      exact ⟨fun h1 => congrArg Subtype.val h1, fun h1 => Subtype.ext h1⟩
    · intro i hi z
      exact h (i + 1) (by omega) z
    · intro i hi
      have h1 := hC (i + 1) (by omega)
      rwa [Nat.add_sub_add_right] at h1

/-- If `M` is of type `FP_n` for all `n`, then so is the kernel of every
surjection from a free module of finite rank onto `M`. -/
theorem FP.ker_of_forall {M : Type} [AddCommGroup M] [Module S M]
    (hM : ∀ n, FP S n M) {k : ℕ} (f : (Fin k → S) →ₗ[S] M)
    (hf : Surjective f) (n : ℕ) : FP S n (LinearMap.ker f) := by
  obtain ⟨k', f', hf', hk'⟩ := hM (n + 1)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f f' hf
  have hs' : ∀ y, f (s y) = f' y := fun y => LinearMap.congr_fun hs y
  -- the pullback of `f` and `f'`
  let D : (Fin k → S) × (Fin k' → S) →ₗ[S] M :=
    f ∘ₗ LinearMap.fst S _ _ - f' ∘ₗ LinearMap.snd S _ _
  have hD : ∀ z, D z = f z.1 - f' z.2 := fun z => rfl
  have hE : FP S n (LinearMap.ker D) := by
    have hj : ∀ y : LinearMap.ker f',
        ((LinearMap.inr S (Fin k → S) (Fin k' → S)) ∘ₗ
          (LinearMap.ker f').subtype) y ∈ LinearMap.ker D := by
      intro y
      have hy : f' y.1 = 0 := y.2
      rw [LinearMap.mem_ker, hD]
      change f 0 - f' y.1 = 0
      rw [map_zero, hy, sub_zero]
    refine FP.extension n (LinearMap.codRestrict _ _ hj)
      (LinearMap.fst S _ _ ∘ₗ (LinearMap.ker D).subtype) ?_ ?_ ?_ ?_ hk'
      (FP.free n k)
    · intro x y hxy
      exact Subtype.ext (congrArg (fun z => (Subtype.val z).2) hxy)
    · intro x
      obtain ⟨y, hy⟩ := hf' (f x)
      refine ⟨⟨(x, y), ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hD, hy, sub_self]
    · intro y
      rfl
    · rintro ⟨⟨x, y⟩, hxy⟩ h0
      have hx : x = 0 := h0
      subst hx
      have h1 : f 0 - f' y = 0 := hxy
      rw [map_zero, zero_sub, neg_eq_zero] at h1
      exact ⟨⟨y, h1⟩, Subtype.ext rfl⟩
  have hq : ∀ z : LinearMap.ker D,
      ((LinearMap.fst S (Fin k → S) (Fin k' → S) -
        s ∘ₗ LinearMap.snd S _ _) ∘ₗ (LinearMap.ker D).subtype) z ∈
        LinearMap.ker f := by
    intro z
    have hz : f z.1.1 - f' z.1.2 = 0 := z.2
    change f (z.1.1 - s z.1.2) = 0
    rw [map_sub, hs', hz]
  have hqs : Surjective (LinearMap.codRestrict _ _ hq) := by
    rintro ⟨x, hx⟩
    have hx' : f x = 0 := hx
    refine ⟨⟨(x, 0), ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, hD, map_zero, hx', sub_zero]
    · change x - s 0 = x
      rw [map_zero, sub_zero]
  cases n with
  | zero =>
    have hE' : Module.Finite S (LinearMap.ker D) := hE
    exact Module.Finite.of_surjective _ hqs
  | succ n =>
    refine FP.of_ker _ hqs hE ?_
    -- the kernel is the graph of `s`
    have hg : ∀ y : Fin k' → S, (s y, y) ∈ LinearMap.ker D := by
      intro y
      rw [LinearMap.mem_ker, hD, hs', sub_self]
    let G : (Fin k' → S) →ₗ[S] LinearMap.ker D :=
      LinearMap.codRestrict _ (s.prod LinearMap.id) hg
    have hG : ∀ y, G y ∈ LinearMap.ker (LinearMap.codRestrict _ _ hq) := by
      intro y
      refine Subtype.ext ?_
      change s y - s y = 0
      rw [sub_self]
    refine FP.of_equiv n (LinearEquiv.ofBijective
      (LinearMap.codRestrict _ G hG) ⟨?_, ?_⟩) (FP.free n k')
    · intro y y' h
      exact congrArg (fun z => (Subtype.val (Subtype.val z)).2) h
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, h0⟩
      have h1 : x - s y = 0 := congrArg Subtype.val h0
      have h2 : s y = x := (sub_eq_zero.1 h1).symm
      exact ⟨y, Subtype.ext (Subtype.ext (Prod.ext h2 rfl))⟩

end Modules

section Resolution

open CategoryTheory

variable (S : Type) [Ring S]

/-- The modules that are of type `FP_n` for all `n`. -/
def Good : Type 1 := {M : ModuleCat.{0} S // ∀ n, FP S n M}

variable {S}

theorem Good.exists_cover (M : Good S) :
    ∃ (k : ℕ) (f : (Fin k → S) →ₗ[S] M.1), Surjective f := by
  obtain ⟨k, f, hf, -⟩ := M.2 1
  exact ⟨k, f, hf⟩

/-- The rank of the chosen cover. -/
noncomputable def Good.rk (M : Good S) : ℕ := M.exists_cover.choose

/-- The chosen cover. -/
noncomputable def Good.cover (M : Good S) : (Fin M.rk → S) →ₗ[S] M.1 :=
  M.exists_cover.choose_spec.choose

theorem Good.cover_surjective (M : Good S) : Surjective M.cover :=
  M.exists_cover.choose_spec.choose_spec

/-- The kernel of the chosen cover. -/
noncomputable def Good.syz (M : Good S) : Good S :=
  ⟨ModuleCat.of S (LinearMap.ker M.cover),
    fun n => FP.ker_of_forall M.2 M.cover M.cover_surjective n⟩

/-- The iterated kernels. -/
noncomputable def Good.seq (M : Good S) : ℕ → Good S
  | 0 => M
  | n + 1 => (M.seq n).syz

/-- The free modules of the resolution. -/
noncomputable def Good.obj (M : Good S) (n : ℕ) : ModuleCat.{0} S :=
  ModuleCat.of S (Fin (M.seq n).rk → S)

/-- The maps of the resolution, as linear maps. -/
noncomputable def Good.dl (M : Good S) (n : ℕ) :
    (Fin (M.seq (n + 1)).rk → S) →ₗ[S] (Fin (M.seq n).rk → S) :=
  (LinearMap.ker (M.seq n).cover).subtype ∘ₗ (M.seq (n + 1)).cover

theorem Good.dl_eq_zero_iff (M : Good S) (n : ℕ)
    (x : Fin (M.seq (n + 1)).rk → S) :
    M.dl n x = 0 ↔ (M.seq (n + 1)).cover x = 0 :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem Good.cover_dl (M : Good S) (n : ℕ)
    (x : Fin (M.seq (n + 1)).rk → S) : (M.seq n).cover (M.dl n x) = 0 :=
  ((M.seq (n + 1)).cover x).2

theorem Good.exists_dl (M : Good S) (n : ℕ) (y : Fin (M.seq n).rk → S)
    (hy : (M.seq n).cover y = 0) : ∃ x, M.dl n x = y := by
  obtain ⟨x, hx⟩ := (M.seq (n + 1)).cover_surjective ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The maps of the resolution. -/
noncomputable def Good.d (M : Good S) (n : ℕ) : M.obj (n + 1) ⟶ M.obj n :=
  ModuleCat.ofHom (M.dl n)

theorem Good.d_comp_d (M : Good S) (n : ℕ) : M.d (n + 1) ≫ M.d n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (M.dl_eq_zero_iff n _).2 (M.cover_dl (n + 1) x)

/-- The complex of the resolution. -/
noncomputable def Good.complex (M : Good S) : ChainComplex (ModuleCat.{0} S) ℕ :=
  ChainComplex.of M.obj M.d M.d_comp_d

theorem Good.complex_d (M : Good S) (n : ℕ) :
    M.complex.d (n + 1) n = M.d n :=
  ChainComplex.of_d M.obj M.d n

theorem Good.exactAt_succ (M : Good S) (n : ℕ) :
    M.complex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp)
    (by simp), ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (M.complex.d (n + 1) n).hom x = 0 at hx
  rw [M.complex_d] at hx
  obtain ⟨y, hy⟩ := M.exists_dl (n + 1) x ((M.dl_eq_zero_iff n x).1 hx)
  refine ⟨y, ?_⟩
  change (M.complex.d (n + 1 + 1) (n + 1)).hom y = x
  rw [M.complex_d]
  exact hy

instance (M : Good S) (n : ℕ) : Projective (M.complex.X n) :=
  (IsProjective.iff_projective (Fin (M.seq n).rk → S)).1 inferInstance

/-- The augmentation of the resolution. -/
noncomputable def Good.aug (M : Good S) : M.complex.X 0 ⟶ M.1 :=
  ModuleCat.ofHom M.cover

theorem Good.d_aug (M : Good S) : M.complex.d 1 0 ≫ M.aug = 0 := by
  rw [M.complex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => M.cover_dl 0 x)

theorem Good.exact_aug (M : Good S) :
    (ShortComplex.mk (M.complex.d 1 0) M.aug M.d_aug).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := M.exists_dl 0 x hx
  refine ⟨y, ?_⟩
  change (M.complex.d 1 0).hom y = x
  rw [M.complex_d]
  exact hy

instance (M : Good S) : Epi M.aug :=
  (ModuleCat.epi_iff_surjective _).2 M.cover_surjective

/-- A module that is of type `FP_n` for all `n` has a resolution by free
modules of finite rank. -/
noncomputable def Good.resolution (M : Good S) : ProjectiveResolution M.1 where
  complex := M.complex
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨M.aug, M.d_aug⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨M.exact_aug, (inferInstance : Epi M.aug)⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact M.exactAt_succ n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

end Resolution

section Groups

/-- The group `G` is of type `FP_n` (over the integers). -/
def GroupFP (n : ℕ) (G : Type) [Group G] : Prop :=
  FP (MonoidAlgebra ℤ G) n (Representation.trivial ℤ G ℤ).asModule

/-- A group that is of type `FP_n` for all `n` is of type (FP)_∞. -/
theorem isFPInfinity_of_forall {G : Type} [Group G] (h : ∀ n, GroupFP n G) :
    IsFPInfinity G := by
  let M : Good (MonoidAlgebra ℤ G) := ⟨trivialModule G, h⟩
  refine ⟨M.resolution, fun n => ?_⟩
  exact (inferInstance :
    Module.Finite (MonoidAlgebra ℤ G) (Fin (M.seq n).rk → MonoidAlgebra ℤ G))

end Groups

end BieriCentre

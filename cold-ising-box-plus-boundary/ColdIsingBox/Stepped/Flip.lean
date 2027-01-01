/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Shift
public import ColdIsingBox.Stepped.Reverse

/-!
# The mirror image of a class, and `Θ` made symmetric

Lemma L5 (ii) of `DESIGN-P7.md` (section 10).  `flip c` is the mirror image of the cells followed by
the translation by `(c, c)`; it is an involution.  The image of a class has the same weight, so the
sum of `Θ` over the image differs from the sum over the class by a constant.  The average `Θsym` of
`Θ` and of `Θ` of the image is exactly symmetric.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond bd spins cost contours touching mem_touching)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)
open ColdIsing.InterfaceWeight (nearSum)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ}

/-- One symmetry after another. -/
def CellSym.trans (σ τ : CellSym k) : CellSym k where
  ρ := σ.ρ.trans τ.ρ
  π := σ.π.trans τ.π
  ν := σ.ν.trans τ.ν
  μ := σ.μ.trans τ.μ
  κ := σ.κ.trans τ.κ
  verts p v := (τ.verts (σ.π p) (σ.ν v)).trans (σ.verts p v)
  cell x := by
    change τ.π (σ.π (.cell x)) = .cell (τ.ρ (σ.ρ x))
    rw [σ.cell, τ.cell]
  under q := by
    change (τ.μ (σ.μ q)).under = τ.π (σ.π q.under)
    rw [τ.under, σ.under]
  adj p q := (τ.adj (σ.μ p) (σ.μ q)).trans (σ.adj p q)
  gap u v := (τ.gap (σ.ρ u) (σ.ρ v)).trans (σ.gap u v)
  dist u v := (τ.dist (σ.ρ u) (σ.ρ v)).trans (σ.dist u v)
  regular a := (τ.regular (σ.κ a)).trans (σ.regular a)
  column a h := τ.column _ (σ.column a h)
  surf a p := (τ.surf (σ.map a) (σ.μ p)).trans (σ.surf a p)
  isBad a p := (τ.isBad (σ.map a) (σ.π p)).trans (σ.isBad a p)

/-- One symmetry of walls and base after another. -/
def BaseSym.trans (a b : BaseSym k) : BaseSym k where
  σ := a.σ.trans b.σ
  τ := a.τ.trans b.τ
  ε := b.ε.comp a.ε
  d := b.ε a.d + b.d
  ρ_eq := by
    change a.τ.ρ.trans b.τ.ρ = a.σ.ρ.trans b.σ.ρ
    rw [a.ρ_eq, b.ρ_eq]
  π_eq := by
    change a.τ.π.trans b.τ.π = a.σ.π.trans b.σ.π
    rw [a.π_eq, b.π_eq]
  ν_eq := by
    change a.τ.ν.trans b.τ.ν = a.σ.ν.trans b.σ.ν
    rw [a.ν_eq, b.ν_eq]
  flat_eq h := by
    change b.σ.κ (a.σ.κ (flat h)) = flat (b.ε (a.ε h))
    rw [a.flat_eq, b.flat_eq]
  shift_eq t c := by
    change b.σ.κ (a.σ.κ (shift t c)) = shift (b.ε (a.ε t)) (b.σ.κ (a.σ.κ c))
    rw [a.shift_eq, b.shift_eq]
  height_eq c hc := by
    change Walls.height (b.σ.κ (a.σ.κ c)) = b.ε (a.ε (Walls.height c))
    rw [b.height_eq _ (a.σ.column c hc), a.height_eq c hc]
  base_eq c := by
    change b.τ.κ (a.τ.κ c) = shift (b.ε a.d + b.d) (b.σ.κ (a.σ.κ c))
    rw [a.base_eq, b.base_eq, b.shift_eq, BaseSym.shift_shift]

theorem height_mirrorCol (a : Col) : Walls.height (mirrorCol 0 a) = -Walls.height a := by
  have e : ∀ z : ℤ, mirrorCol 0 a z - flat 0 z =
      -(a (Equiv.subLeft (-1 : ℤ) z) - flat 0 (Equiv.subLeft (-1 : ℤ) z)) := by
    intro z
    rw [mirrorCol_apply]
    change 1 - a (0 - 1 - z) - flat 0 z = -(a (-1 - z) - flat 0 (-1 - z))
    rw [show (0 : ℤ) - 1 - z = -1 - z by ring]
    unfold flat
    split_ifs <;> omega
  change ∑ᶠ z, (mirrorCol 0 a z - flat 0 z) = -∑ᶠ z, (a z - flat 0 z)
  rw [finsum_congr e, finsum_neg_distrib,
    finsum_comp_equiv (Equiv.subLeft (-1 : ℤ)) (f := fun z ↦ a z - flat 0 z)]

theorem mirrorCol_mirrorCol (c : ℤ) (a : Col) : mirrorCol c (mirrorCol c a) = a := by
  funext z
  rw [mirrorCol_apply, mirrorCol_apply, show c - 1 - (c - 1 - z) = z by ring]
  ring

/-- The mirror image: heights `h ↦ -h` for the walls and `h ↦ 1 - h` for the base. -/
def mirrorBase : BaseSym k where
  σ := CellSym.mirror 0
  τ := CellSym.mirror 1
  ε := -AddMonoidHom.id ℤ
  d := 1
  ρ_eq := rfl
  π_eq := rfl
  ν_eq := rfl
  flat_eq h := by
    change mirrorCol 0 (flat h) = flat (-h)
    rw [mirrorCol_flat, zero_sub]
  shift_eq t a := by
    funext z
    change mirrorCol 0 (shift t a) z = shift (-t) (mirrorCol 0 a) z
    unfold Walls.shift
    rw [mirrorCol_apply, mirrorCol_apply,
      show (0 : ℤ) - 1 - (z - -t) = 0 - 1 - z - t by ring]
  height_eq a _ := height_mirrorCol a
  base_eq a := by
    funext z
    change mirrorCol 1 a z = shift 1 (mirrorCol 0 a) z
    unfold Walls.shift
    rw [mirrorCol_apply, mirrorCol_apply, show (0 : ℤ) - 1 - (z - 1) = 1 - 1 - z by ring]

/-- The mirror image followed by the translation by `(c, ..., c)`. -/
def flipB (c : ℤ) : BaseSym k := mirrorBase.trans (shiftBase fun _ ↦ c)

variable (c : ℤ)

theorem flip_rho_apply (x : Cell k) (i : Fin k) :
    (flipB c).σ.ρ x i = -x i.rev - 1 + c := rfl

theorem flip_rho_rho (x : Cell k) : (flipB c).σ.ρ ((flipB c).σ.ρ x) = x := by
  funext i
  rw [flip_rho_apply, flip_rho_apply, Fin.rev_rev]
  ring

theorem flip_rho_symm (x : Cell k) : (flipB c).σ.ρ.symm x = (flipB c).σ.ρ x := by
  rw [Equiv.symm_apply_eq, flip_rho_rho]

theorem flip_base_rho (x : Cell k) : (flipB c).τ.ρ x = (flipB c).σ.ρ x := by
  rw [(flipB (k := k) c).ρ_eq]

theorem flip_rho_add (x : Cell k) (i : Fin k) (n : ℤ) :
    (flipB c).σ.ρ (x + Pi.single i n) = (flipB c).σ.ρ x + Pi.single i.rev (-n) := by
  funext j
  rw [Pi.add_apply, flip_rho_apply, flip_rho_apply, Pi.add_apply, Pi.single_apply,
    Pi.single_apply]
  have e : j.rev = i ↔ j = i.rev := Fin.rev_eq_iff
  by_cases h : j = i.rev
  · rw [if_pos h, if_pos (e.2 h)]
    ring
  · rw [if_neg h, if_neg (mt e.1 h)]
    ring

theorem flip_walls_kappa (a : Col) : (flipB (k := k) c).σ.κ a = mirrorCol 0 a := rfl

theorem flip_base_kappa (a : Col) : (flipB (k := k) c).τ.κ a = mirrorCol 1 a := rfl

theorem flip_map_map (a : Cell k → Col) : (flipB c).σ.map ((flipB c).σ.map a) = a := by
  funext x
  change mirrorCol 0 (mirrorCol 0 (a ((flipB c).σ.ρ.symm ((flipB c).σ.ρ.symm x)))) = a x
  rw [mirrorCol_mirrorCol, flip_rho_symm, flip_rho_symm, flip_rho_rho]

theorem flip_base_map_map (a : Cell k → Col) : (flipB c).τ.map ((flipB c).τ.map a) = a := by
  funext x
  change mirrorCol 1 (mirrorCol 1 (a ((flipB c).τ.ρ.symm ((flipB c).τ.ρ.symm x)))) = a x
  rw [(flipB (k := k) c).ρ_eq, mirrorCol_mirrorCol, flip_rho_symm, flip_rho_symm, flip_rho_rho]

theorem flip_image_image (Q : Finset (Site k)) :
    (Q.image (flipB c).σ.ρ).image (flipB c).σ.ρ = Q := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := Q)]
  exact image_congr fun x _ ↦ flip_rho_rho c x

theorem flip_walls_walls (S : Finset (Cell k → Col)) :
    (S.image (flipB c).σ.map).image (flipB c).σ.map = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  exact image_congr fun a _ ↦ flip_map_map c a

/-- The ground state of the image. -/
def flipG (g : Cell k → ℤ) : Cell k → ℤ := fun x ↦ 1 - g ((flipB c).σ.ρ x)

theorem flip_base_flat (x : Cell k) :
    (flipB (k := k) c).τ.κ (flat (g x)) = flat (flipG c g ((flipB c).σ.ρ x)) := by
  rw [flip_base_kappa, mirrorCol_flat]
  unfold flipG
  rw [flip_rho_rho]

theorem flip_base_flat' (x : Cell k) :
    (flipB (k := k) c).τ.κ (flat (flipG c g x)) = flat (g ((flipB c).σ.ρ x)) := by
  rw [flip_base_kappa, mirrorCol_flat]
  unfold flipG
  rw [sub_sub_cancel]

theorem flip_escapes {α : Type*} {η η' : Site k → α} (f : α → α)
    (hη : ∀ x, η' ((flipB c).σ.ρ x) = f (η x)) {Q : Finset (Site k)} (h : Contours.Escapes η Q) :
    Contours.Escapes η' (Q.image (flipB c).σ.ρ) := by
  intro y hy
  obtain ⟨x, rfl⟩ := (flipB (k := k) c).σ.ρ.surjective y
  rw [(flipB (k := k) c).σ.ρ.injective.mem_finset_image] at hy
  obtain ⟨i, h₁⟩ := h x hy
  refine ⟨i.rev, ?_⟩
  have line : ∀ n : ℤ, x + Pi.single i n ∉ Q ∧ η (x + Pi.single i n) = η x →
      (flipB c).σ.ρ x + Pi.single i.rev (-n) ∉ Q.image (flipB c).σ.ρ ∧
        η' ((flipB c).σ.ρ x + Pi.single i.rev (-n)) = η' ((flipB c).σ.ρ x) := by
    intro n hn
    rw [← flip_rho_add, (flipB (k := k) c).σ.ρ.injective.mem_finset_image, hη, hη, hn.2]
    exact ⟨hn.1, rfl⟩
  rcases h₁ with h₁ | h₁
  · exact Or.inr fun n ↦ line n (h₁ n)
  · refine Or.inl fun n ↦ ?_
    have := line (-n) (h₁ n)
    rwa [neg_neg] at this

theorem flip_tame (h : Tame g) : Tame (flipG c g) := by
  intro a ha
  have hb : IsConfig g ((flipB c).τ.map a) := by
    refine (flipB c).τ.isConfig_map (g := flipG c g) (g' := g) (fun x ↦ ?_) ha
    rw [flip_base_rho]
    exact flip_base_flat' c x
  have few := h _ hb
  refine (few.preimage (Set.image_injective.2
    (flipB (k := k) c).τ.π.injective).injOn).subset fun w hw ↦ ?_
  refine ⟨?_, hw.2.image _⟩
  rw [(flipB c).τ.bad_map]
  exact (flipB c).τ.isWall_image hw.1

theorem flip_stepData (h : StepData g Q H) :
    StepData (flipG c g) (Q.image (flipB c).σ.ρ) H where
  tame := flip_tame c h.tame
  zero_or_one x := by
    unfold flipG
    rcases h.zero_or_one ((flipB c).σ.ρ x) with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  out := by
    refine flip_escapes c (fun t ↦ 1 - t) (fun x ↦ ?_) h.out
    unfold flipG
    rw [flip_rho_rho, Int.cast_sub, Int.cast_one]
  high := h.high

/-- The mirror image of the box `{1..L}^k`. -/
theorem flip_sizes (h : Sizes k L H M Q) :
    Sizes k L H M (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) where
  base := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have b := ColdIsing.Frame.mem_cube.1 (h.base hx)
    refine ColdIsing.Frame.mem_cube.2 fun i ↦ ?_
    rw [flip_rho_apply]
    have := b i.rev
    omega
  outside := flip_escapes _ (fun t ↦ t) (fun _ ↦ rfl) h.outside
  side := h.side
  cap := h.cap
  long := h.long
  room := h.room

/-! ## Walls with the same plaquette counts -/

theorem load_image_of {f : (Cell k → Col) → (Cell k → Col)} {ρ : Cell k ≃ Cell k}
    {A : Finset (Cell k → Col)} (inj : Set.InjOn f A)
    (p : ∀ b ∈ A, ∀ u, Groups.plaqs (f b) (ρ u) = Groups.plaqs b u) (u : Cell k) :
    Groups.load Groups.plaqs (A.image f) (ρ u) = Groups.load Groups.plaqs A u := by
  unfold Groups.load
  rw [sum_image inj]
  exact sum_congr rfl fun b hb ↦ p b hb u

theorem farApart_image {f f' : (Cell k → Col) → (Cell k → Col)} {ρ : Cell k ≃ Cell k}
    (hd : ∀ u v : Cell k, dist (ρ u) (ρ v) = dist u v) {A B : Finset (Cell k → Col)}
    (iA : Set.InjOn f A) (iB : Set.InjOn f' B)
    (pA : ∀ b ∈ A, ∀ u, Groups.plaqs (f b) (ρ u) = Groups.plaqs b u)
    (pB : ∀ b ∈ B, ∀ u, Groups.plaqs (f' b) (ρ u) = Groups.plaqs b u)
    (h : Groups.FarApart Groups.plaqs (Groups.root k) A B) :
    Groups.FarApart Groups.plaqs (Groups.root k) (A.image f) (B.image f') := by
  intro a ha b hb u v hu hv
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  obtain ⟨u, rfl⟩ := ρ.surjective u
  obtain ⟨v, rfl⟩ := ρ.surjective v
  rw [pA a ha'] at hu
  rw [pB b hb'] at hv
  rw [load_image_of iA pA, load_image_of iB pB, hd]
  exact h a ha' b hb' u v hu hv

theorem isStd_image {f : (Cell k → Col) → (Cell k → Col)} {ρ : Cell k ≃ Cell k}
    (hd : ∀ u v : Cell k, dist (ρ u) (ρ v) = dist u v) {A : Finset (Cell k → Col)}
    (iA : Set.InjOn f A) (pA : ∀ b ∈ A, ∀ u, Groups.plaqs (f b) (ρ u) = Groups.plaqs b u)
    (h : Groups.IsStd Groups.plaqs (Groups.root k) A) :
    Groups.IsStd Groups.plaqs (Groups.root k) (A.image f) := by
  obtain ⟨b, hb, hA⟩ := h
  have link : ∀ x y, Groups.Link Groups.plaqs (Groups.root k) A x y →
      Groups.Link Groups.plaqs (Groups.root k) (A.image f) (f x) (f y) := by
    rintro x y ⟨hx, hy, u, v, hu, hv, huv⟩
    refine ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, ρ u, ρ v, ?_, ?_, ?_⟩
    · rwa [pA x hx]
    · rwa [pA y hy]
    · rwa [load_image_of iA pA, load_image_of iA pA, hd]
  refine ⟨f b, mem_image_of_mem _ hb, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact Relation.ReflTransGen.lift f link _ _ ((hA y).1 hy)
  · induction hx with
    | refl => exact mem_image_of_mem _ hb
    | tail _ h _ => exact h.2.1

/-! ## The image of a class -/

/-- The map of the base and the special walls together. -/
noncomputable def flipF (b₀ : Cell k → Col) : (Cell k → Col) → (Cell k → Col) :=
  Function.update (flipB c).σ.map b₀ ((flipB c).τ.map b₀)

theorem flipF_spec (hk : 2 ≤ k) (h : IsFamily g b₀ S) :
    insert ((flipB c).τ.map b₀) (S.image (flipB c).σ.map) = (insert b₀ S).image (flipF c b₀) ∧
      Set.InjOn (flipF c b₀) ↑(insert b₀ S) ∧
      ∀ a ∈ insert b₀ S, ∀ u,
        Groups.plaqs (flipF c b₀ a) ((flipB c).σ.ρ u) = Groups.plaqs a u := by
  have n₀ : b₀ ∉ S := notMem_base (facts_of_two_le hk) h
  have n₀' := (flipB c).base_notMem h
  have f₀ : flipF c b₀ b₀ = (flipB c).τ.map b₀ := by
    unfold flipF
    rw [Function.update_self]
  have f₁ : ∀ a ∈ S, flipF c b₀ a = (flipB c).σ.map a := fun a ha ↦ by
    unfold flipF
    rw [Function.update_of_ne]
    exact fun e ↦ n₀ (e ▸ ha)
  refine ⟨?_, ?_, fun a ha u ↦ ?_⟩
  · rw [image_insert, f₀]
    exact congrArg _ (image_congr fun a ha ↦ (f₁ a ha).symm)
  · intro a ha b hb e
    rcases mem_insert.1 (mem_coe.1 ha) with ha | ha <;>
      rcases mem_insert.1 (mem_coe.1 hb) with hb | hb
    · rw [ha, hb]
    · rw [ha, f₀, f₁ b hb] at e
      exact absurd (mem_image_of_mem (flipB c).σ.map hb) (e ▸ n₀')
    · rw [hb, f₀, f₁ a ha] at e
      exact absurd (mem_image_of_mem (flipB c).σ.map ha) (e.symm ▸ n₀')
    · rw [f₁ a ha, f₁ b hb] at e
      exact (flipB c).σ.map.injective e
  · rcases mem_insert.1 ha with e | ha
    · rw [e, f₀, ← flip_base_rho]
      exact (flipB c).τ.plaqs_map b₀ u
    · rw [f₁ a ha]
      exact (flipB c).σ.plaqs_map a u

theorem flip_special (hk : 2 ≤ k) (h : Special g Q b₀ S) :
    Special (flipG c g) (Q.image (flipB c).σ.ρ) ((flipB c).τ.map b₀)
      (S.image (flipB c).σ.map) where
  family := (flipB c).isFamily_map (flip_base_flat c) h.family
  base := (flipB c).τ.isInterface_map h.base
  walls := by
    rw [forall_mem_image]
    exact fun b hb ↦ (flipB c).σ.isInterface_map (h.walls b hb)
  std := by
    obtain ⟨e, inj, p⟩ := flipF_spec c hk h.family
    rw [e]
    exact isStd_image (flipB c).σ.dist inj p h.std
  outside := by
    intro y hy
    obtain ⟨x, rfl⟩ := (flipB (k := k) c).σ.ρ.surjective y
    rw [(flipB (k := k) c).σ.ρ.injective.mem_finset_image] at hy
    obtain ⟨h₁, h₂⟩ := h.outside x hy
    refine ⟨?_, ?_⟩
    · rw [(flipB c).base_map_apply, h₁, flip_base_flat]
    · rw [forall_mem_image]
      intro b hb
      rw [(flipB c).σ.map_apply, h₂ b hb, flip_walls_kappa, mirrorCol_flat, sub_zero]

theorem flip_low (hk : 2 ≤ k) (h : IsFamily g b₀ S) (low : Low g Rm (compose b₀ S)) :
    Low (flipG c g) (Rm + 1) (compose ((flipB c).τ.map b₀) (S.image (flipB c).σ.map)) := by
  intro y z hz
  obtain ⟨x, rfl⟩ := (flipB (k := k) c).σ.ρ.surjective y
  rw [(flipB c).compose_map hk h, ← flip_base_flat, flip_base_kappa, flip_base_kappa,
    mirrorCol_apply, mirrorCol_apply, low x (1 - 1 - z) (by omega)]

theorem flip_env (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (room : Room H (Rm + 1)) :
    Env (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H L M (Rm + 1)
      ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map) :=
  ⟨flip_stepData _ h.data, flip_sizes h.sizes, room, flip_special _ hk h.special,
    flip_low _ hk h.special.family h.low⟩

theorem flip_admissible (hk : 2 ≤ k) (h : Special g Q b₀ S)
    {T : Finset (Finset (Cell k → Col))} (hT : Admissible Q M b₀ S T) :
    Admissible (Q.image (flipB c).σ.ρ) M ((flipB c).τ.map b₀) (S.image (flipB c).σ.map)
      (T.image (image (flipB c).σ.map)) := by
  have inj : ∀ G : Finset (Cell k → Col), Set.InjOn (flipB c).σ.map (G : Set (Cell k → Col)) :=
    fun G ↦ (flipB c).σ.map.injective.injOn
  have pl : ∀ G : Finset (Cell k → Col), ∀ b ∈ G, ∀ u,
      Groups.plaqs ((flipB c).σ.map b) ((flipB c).σ.ρ u) = Groups.plaqs b u :=
    fun _ b _ u ↦ (flipB c).σ.plaqs_map b u
  refine ⟨?_, ?_, ?_⟩
  · rw [forall_mem_image]
    exact fun G hG ↦ (flipB c).σ.isAllowed_map (flipB c).level_zero (hT.allowed G hG)
  · rw [forall_mem_image]
    intro G hG
    rw [forall_mem_image]
    intro G' hG' hne
    exact farApart_image (flipB c).σ.dist (inj G) (inj G') (pl G) (pl G')
      (hT.apart G hG G' hG' fun e ↦ hne (e ▸ rfl))
  · rw [forall_mem_image]
    intro G hG
    obtain ⟨e, i, p⟩ := flipF_spec c hk h.family
    rw [e]
    exact farApart_image (flipB c).σ.dist i (inj G) p (pl G) (hT.special G hG)

/-! ## The weight of an image -/

/-- The plaquettes of the spins that touch the long cylinder. -/
noncomputable def cnt (H : ℕ) (Q : Finset (Site k)) (τ : Site (k + 1) → ZMod 2) : ℕ :=
  ((touching (cylinder Q H H)).filter fun b ↦ bd τ b ≠ 0).card

/-- The reflection of the sites which keeps the long cylinder. -/
def flipSite (y : Site (k + 1)) : Site (k + 1) :=
  Fin.cons (-1 - y 0) ((flipB c).σ.ρ (Fin.tail y))

theorem flipSite_involutive : Function.Involutive (flipSite (k := k) c) := by
  intro y
  unfold flipSite
  rw [Fin.cons_zero, Fin.tail_cons, flip_rho_rho, show -1 - (-1 - y 0) = y 0 by ring,
    Fin.cons_self_tail]

/-- The permutation of the directions. -/
def flipDir : Fin (k + 1) → Fin (k + 1) := Fin.cons 0 fun j ↦ j.rev.succ

theorem flipDir_involutive : Function.Involutive (flipDir (k := k)) := by
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · unfold flipDir
    rw [Fin.cons_succ, Fin.cons_succ, Fin.rev_rev]

/-- The reversal of the lattice. -/
def flipRev : Reversal (k + 1) where
  r := (flipSite_involutive c).toPerm
  s := (flipDir_involutive (k := k)).toPerm
  step y i := by
    change flipSite c (y + Pi.single i 1) = flipSite c y - Pi.single (flipDir i) 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have t : Fin.tail (y + Pi.single 0 1 : Site (k + 1)) = Fin.tail y := by
        funext l
        simp [Fin.tail, Fin.succ_ne_zero]
      have z : (y + Pi.single 0 1 : Site (k + 1)) 0 = y 0 + 1 := by simp
      unfold flipSite flipDir
      rw [t, z, Fin.cons_zero]
      funext l
      refine Fin.cases ?_ (fun m ↦ ?_) l
      · simp
        ring
      · simp [Fin.succ_ne_zero]
    · have t : Fin.tail (y + Pi.single j.succ 1 : Site (k + 1)) =
          Fin.tail y + Pi.single j 1 := by
        funext l
        simp [Fin.tail, Pi.single_apply, Fin.succ_inj]
      have z : (y + Pi.single j.succ 1 : Site (k + 1)) 0 = y 0 := by
        simp [(Fin.succ_ne_zero j).symm]
      unfold flipSite flipDir
      rw [t, z, Fin.cons_succ, flip_rho_add]
      funext l
      refine Fin.cases ?_ (fun m ↦ ?_) l
      · simp [(Fin.succ_ne_zero j.rev).symm]
      · simp only [Fin.cons_succ, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.succ_inj]
        split_ifs <;> ring

theorem flipRev_apply (y : Site (k + 1)) : (flipRev c).r y = flipSite c y := rfl

theorem cylinder_flip (Q : Finset (Site k)) :
    (cylinder Q H H).image (flipRev c).r = cylinder (Q.image (flipB c).σ.ρ) H H := by
  have half : ∀ (P : Finset (Site k)) (y : Site (k + 1)), y ∈ cylinder P H H →
      flipSite c y ∈ cylinder (P.image (flipB c).σ.ρ) H H := by
    intro P y hy
    obtain ⟨h₁, h₂⟩ := mem_cylinder_iff.1 hy
    refine mem_cylinder_iff.2 ⟨?_, ?_⟩
    · unfold flipSite
      rw [Fin.cons_zero]
      omega
    · unfold flipSite
      rw [Fin.tail_cons]
      exact mem_image_of_mem _ h₂
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact half Q x hx
  · intro hy
    have := half _ y hy
    rw [flip_image_image] at this
    exact ⟨_, this, flipSite_involutive c y⟩

/-- The shift of a plaquette up by one. -/
def up (b : Bond (k + 1)) : Bond (k + 1) := (b.1 + Pi.single 0 1, b.2)

theorem up_injective : Function.Injective (up (k := k)) := by
  intro a b h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (congrArg Prod.snd h :)

theorem mem_touching_low (P : Finset (Site k)) {b : Bond (k + 1)}
    (h₁ : -(H : ℤ) ≤ b.1 0) (h₂ : b.1 0 + 1 < H) :
    b ∈ touching (cylinder P H H) ↔
      (Fin.tail b.1 : Site k) ∈ P ∨ Fin.tail (b.1 + Pi.single b.2 1 : Site (k + 1)) ∈ P := by
  have z : b.1 0 ≤ (b.1 + Pi.single b.2 1 : Site (k + 1)) 0 ∧
      (b.1 + Pi.single b.2 1 : Site (k + 1)) 0 ≤ b.1 0 + 1 := by
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  rw [mem_touching, mem_cylinder_iff, mem_cylinder_iff]
  exact or_congr (and_iff_right (by omega)) (and_iff_right (by omega))

section Weight

variable {c} {τ τ' : Site (k + 1) → ZMod 2}
  (rel : ∀ y : Site (k + 1), τ' (Fin.cons (-y 0) ((flipB c).σ.ρ (Fin.tail y))) = τ y + 1)
  (low : ∀ b, bd τ' b ≠ 0 →
    -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1)

include rel in
theorem shifted_rel (y : Site (k + 1)) :
    τ' ((flipRev c).r y + Pi.single 0 1) = τ y + 1 := by
  have e : (flipRev c).r y + Pi.single 0 1 =
      (Fin.cons (-y 0) ((flipB c).σ.ρ (Fin.tail y)) : Site (k + 1)) := by
    rw [flipRev_apply]
    unfold flipSite
    funext l
    refine Fin.cases ?_ (fun m ↦ ?_) l
    · simp
      ring
    · simp [Fin.succ_ne_zero]
  rw [e, rel]

theorem bd_up (τ : Site (k + 1) → ZMod 2) (b : Bond (k + 1)) :
    bd (fun y ↦ τ (y + Pi.single 0 1)) b = bd τ (up b) := by
  change τ (b.1 + Pi.single 0 1) + τ (b.1 + Pi.single b.2 1 + Pi.single 0 1) =
    τ (b.1 + Pi.single 0 1) + τ (b.1 + Pi.single 0 1 + Pi.single b.2 1)
  rw [add_right_comm b.1]

include rel low in
theorem cnt_flip (hH : 16 ≤ H) (Q : Finset (Site k)) :
    cnt H (Q.image (flipB c).σ.ρ) τ' = cnt H Q τ := by
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : Site (k + 1) → ZMod 2, τ₁ = fun y ↦ τ' (y + Pi.single 0 1) :=
    ⟨_, rfl⟩
  have rel₁ : ∀ y, τ₁ ((flipRev c).r y) = τ y + 1 := fun y ↦ by
    rw [hτ₁]
    exact shifted_rel rel y
  have one : cnt H (Q.image (flipB c).σ.ρ) τ₁ = cnt H Q τ := by
    unfold cnt
    rw [← cylinder_flip, (flipRev c).touching_image, filter_image,
      card_image_of_injective _ (flipRev c).bond.injective]
    exact congrArg card (filter_congr fun b _ ↦ by rw [(flipRev c).bd_bond rel₁])
  have two : cnt H (Q.image (flipB c).σ.ρ) τ₁ = cnt H (Q.image (flipB c).σ.ρ) τ' := by
    unfold cnt
    rw [← card_image_of_injective _ (up_injective (k := k))]
    have hb : ∀ b, bd τ₁ b = bd τ' (up b) := fun b ↦ by
      rw [hτ₁]
      exact bd_up τ' b
    have mem : ∀ b : Bond (k + 1), bd τ' (up b) ≠ 0 →
        (b ∈ touching (cylinder (Q.image (flipB c).σ.ρ) H H) ↔
          up b ∈ touching (cylinder (Q.image (flipB c).σ.ρ) H H)) := by
      intro b h
      have l := low _ h
      have z : (up b).1 0 = b.1 0 + 1 := by simp [up]
      rw [z] at l
      rw [mem_touching_low _ (by omega) (by omega), mem_touching_low _ (b := up b)
        (by rw [z]; omega) (by rw [z]; omega)]
      have t₁ : Fin.tail (up b).1 = Fin.tail b.1 := by
        funext l
        simp [up, Fin.tail, Fin.succ_ne_zero]
      have t₂ : Fin.tail ((up b).1 + Pi.single (up b).2 1 : Site (k + 1)) =
          Fin.tail (b.1 + Pi.single b.2 1 : Site (k + 1)) := by
        funext l
        simp [up, Fin.tail, Fin.succ_ne_zero]
      rw [t₁, t₂]
    refine congrArg card ?_
    ext b'
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨b, ⟨ht, hn⟩, rfl⟩
      rw [hb] at hn
      exact ⟨(mem b hn).1 ht, hn⟩
    · rintro ⟨ht, hn⟩
      have e : up (b'.1 - Pi.single 0 1, b'.2) = b' := by
        unfold up
        simp only [sub_add_cancel]
      rw [← e] at ht hn
      exact ⟨_, ⟨(mem _ hn).2 ht, by rwa [hb]⟩, e⟩
  rw [← two, one]

include rel low in
theorem nearSum_flip (hk : 1 ≤ k) (hH : 16 ≤ H) (β : ℝ) (Q : Finset (Site k)) :
    nearSum β (cylinder (Q.image (flipB c).σ.ρ) H H) (H / 4) (bd τ') =
      nearSum β (cylinder Q H H) (H / 4) (bd τ) := by
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : Site (k + 1) → ZMod 2, τ₁ = fun y ↦ τ' (y + Pi.single 0 1) :=
    ⟨_, rfl⟩
  have rel₁ : ∀ y, τ₁ ((flipRev c).r y) = τ y + 1 := fun y ↦ by
    rw [hτ₁]
    exact shifted_rel rel y
  have shifted : Compare.Shifted (∅ : Set (Site k)) (fun _ ↦ 1) τ₁ τ' :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ x _ ↦ by rw [hτ₁]⟩
  have low₁ : ∀ b, bd τ₁ b ≠ 0 →
      -(((H / 2 : ℕ) : ℤ) + 3) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 3 := by
    intro b hb
    rw [hτ₁, bd_up] at hb
    have l := low _ hb
    have z : (up b).1 0 = b.1 0 + 1 := by simp [up]
    rw [z] at l
    omega
  have e : nearSum β (cylinder (Q.image (flipB c).σ.ρ) H H) (H / 4) (bd τ') =
      nearSum β (cylinder (Q.image (flipB c).σ.ρ) H H) (H / 4) (bd τ₁) := by
    rw [nearSum_eq_sum_foot, nearSum_eq_sum_foot]
    refine sum_congr rfl fun F _ ↦ (fval_shift hk shifted low₁
      (R := ((H / 2 : ℕ) : ℤ) + 3) (fun b hb ↦ ?_) (by omega) fun x _ ↦
        Set.notMem_empty x).symm
    have l := low b hb
    omega
  rw [e, nearSum_eq_cutSum, nearSum_eq_cutSum, ← cylinder_flip]
  exact cutSum_reverse (flipRev c) β _ _ rel₁

end Weight

/-- The weight of a class member, as a function of its spins. -/
noncomputable def wSpin (g : Cell k → ℤ) (β : ℝ) (Q : Finset (Site k)) (H : ℕ)
    (τ : Site (k + 1) → ZMod 2) : ℝ :=
  Real.exp (-(β * ((cnt H Q τ : ℝ) - cnt H Q (ground g)) +
    nearSum β (cylinder Q H H) (H / 4) (bd τ)))

theorem spins_empty_eq (g : Cell k → ℤ) : spins (ground g) ∅ = (ground g : Site (k + 1) → ZMod 2) := by
  funext y
  unfold Contours.spins Contours.ind
  rw [if_neg (notMem_empty y), add_zero]

theorem stepWeight_eq_wSpin (U : Finset (Site (k + 1))) :
    stepWeight g β Q H U = wSpin g β Q H (spins (ground g) U) := by
  have e : ∀ V : Finset (Site (k + 1)),
      cost (ground g) (cylinder Q H H) V = cnt H Q (spins (ground g) V) := fun _ ↦ rfl
  unfold stepWeight stepEnergy wSpin
  rw [e, e, spins_empty_eq]

/-- The sets of standard groups of the class. -/
noncomputable def adm (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Finset (Finset (Finset (Cell k → Col))) :=
  (pool g Q H M b₀ S).powerset.filter (PolymerGas.Interaction.Spread Close)

theorem mem_adm (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    {T : Finset (Finset (Cell k → Col))} : T ∈ adm g Q H M b₀ S ↔ Admissible Q M b₀ S T := by
  rw [admissible_iff hk h]
  unfold adm
  rw [mem_filter, mem_powerset]

theorem sum_stepWeight_eq_adm (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (β : ℝ) :
    ∑ U ∈ stepClass g Q H M b₀ S, stepWeight g β Q H U =
      ∑ T ∈ adm g Q H M b₀ S, wSpin g β Q H (spinC b₀ S T) := by
  have key : ∀ U ∈ stepClass g Q H M b₀ S,
      spins (ground g) U = spinC b₀ S (stdGroups g U) := by
    intro U hU
    have hA := admissible_of_mem hk h.data hU
    obtain ⟨W, hW, eW, -, -, hspin, -⟩ := exists_interface hk h hA
    have hWU : W = U := eq_of_stdGroups_eq hk h.data.tame hW hU eW
    rwa [hWU] at hspin
  refine sum_bij (fun U _ ↦ stdGroups g U)
    (fun U hU ↦ (mem_adm hk h).2 (admissible_of_mem hk h.data hU))
    (fun U hU V hV e ↦ eq_of_stdGroups_eq hk h.data.tame hU hV e) (fun T hT ↦ ?_)
    fun U hU ↦ ?_
  · obtain ⟨V, hV, e, -⟩ := exists_interface hk h ((mem_adm hk h).1 hT)
    exact ⟨V, hV, e⟩
  · rw [stepWeight_eq_wSpin, key U hU]

/-- The spins of the image. -/
theorem flip_spinC (hk : 2 ≤ k) {T : Finset (Finset (Cell k → Col))}
    (h : IsFamily g b₀ (S ∪ T.biUnion id)) (y : Site (k + 1)) :
    spinC ((flipB c).τ.map b₀) (S.image (flipB c).σ.map) (T.image (image (flipB c).σ.map))
      (Fin.cons (-y 0) ((flipB c).σ.ρ (Fin.tail y))) = spinC b₀ S T y + 1 := by
  have e : S.image (flipB c).σ.map ∪ (T.image (image (flipB c).σ.map)).biUnion id =
      (S ∪ T.biUnion id).image (flipB c).σ.map := by
    rw [image_union, image_biUnion, biUnion_image]
    rfl
  unfold spinC spinsOf
  rw [Fin.tail_cons, Fin.cons_zero, e, (flipB c).compose_map hk h, flip_base_kappa,
    mirrorCol_apply, show (1 : ℤ) - 1 - -y 0 = y 0 by ring, Int.cast_sub, Int.cast_one]
  generalize ((compose b₀ (S ∪ T.biUnion id) (Fin.tail y) (y 0) : ℤ) : ZMod 2) = v
  revert v
  decide

theorem flip_ground (y : Site (k + 1)) :
    ground (flipG c g) (Fin.cons (-y 0) ((flipB c).σ.ρ (Fin.tail y))) = ground g y + 1 := by
  unfold ground spinsOf
  rw [Fin.tail_cons, Fin.cons_zero]
  have e : flipG c g ((flipB c).σ.ρ (Fin.tail y)) = 1 - g (Fin.tail y) := by
    unfold flipG
    rw [flip_rho_rho]
  have f : flat (flipG c g ((flipB c).σ.ρ (Fin.tail y))) (-y 0) =
      1 - flat (g (Fin.tail y)) (y 0) := by
    rw [e]
    unfold flat
    split_ifs <;> omega
  change ((flat (flipG c g ((flipB c).σ.ρ (Fin.tail y))) (-y 0) : ℤ) : ZMod 2) =
    ((flat (g (Fin.tail y)) (y 0) : ℤ) : ZMod 2) + 1
  rw [f, Int.cast_sub, Int.cast_one]
  generalize ((flat (g (Fin.tail y)) (y 0) : ℤ) : ZMod 2) = v
  revert v
  decide

/-- **The image of a class has the same weight.** -/
theorem sum_stepWeight_flip (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (room : Room H (Rm + 1))
    (hH : 16 ≤ H) (β : ℝ) :
    ∑ U ∈ stepClass (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M
        ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map),
        stepWeight (flipG ((L : ℤ) + 2) g) β (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H U =
      ∑ U ∈ stepClass g Q H M b₀ S, stepWeight g β Q H U := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (L : ℤ) + 2 := ⟨_, rfl⟩
  have h' := flip_env hk h room
  rw [← hc] at h' ⊢
  rw [sum_stepWeight_eq_adm hk h', sum_stepWeight_eq_adm hk h]
  have gi : ∀ T : Finset (Finset (Cell k → Col)),
      (T.image (image (flipB c).σ.map)).image (image (flipB c).σ.map) = T := by
    intro T
    rw [image_image]
    conv_rhs => rw [← image_id (s := T)]
    exact image_congr fun G _ ↦ flip_walls_walls c G
  have back : ∀ T' ∈ adm (flipG c g) (Q.image (flipB c).σ.ρ) H M ((flipB c).τ.map b₀)
      (S.image (flipB c).σ.map), T'.image (image (flipB c).σ.map) ∈ adm g Q H M b₀ S := by
    intro T' hT'
    have a := flip_admissible c hk h'.special ((mem_adm hk h').1 hT')
    rw [flip_image_image, flip_base_map_map, flip_walls_walls] at a
    exact (mem_adm hk h).2 a
  symm
  refine sum_bij' (fun T _ ↦ T.image (image (flipB c).σ.map))
    (fun T _ ↦ T.image (image (flipB c).σ.map))
    (fun T hT ↦ (mem_adm hk h').2 (flip_admissible c hk h.special ((mem_adm hk h).1 hT))) back
    (fun T _ ↦ gi T) (fun T _ ↦ gi T) fun T hT ↦ ?_
  have hA := (mem_adm hk h).1 hT
  have hA' := flip_admissible c hk h.special hA
  have f := isFamily_of_admissible hk h hA
  have low := spinC_low hk h' hA'
  have rel := flip_spinC c hk f
  have glow : ∀ b, bd (ground (flipG c g)) b ≠ 0 →
      -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1 := by
    intro b hb
    rw [← spins_empty_eq (flipG c g)] at hb
    have := bd_low h'.data.zero_or_one (R := 0) le_rfl (U := ∅)
      (fun y hy ↦ absurd hy (notMem_empty y)) hb
    omega
  unfold wSpin
  rw [cnt_flip rel low hH, cnt_flip (flip_ground c) glow hH, nearSum_flip rel low (by omega) hH]

end ColdIsing.Stepped

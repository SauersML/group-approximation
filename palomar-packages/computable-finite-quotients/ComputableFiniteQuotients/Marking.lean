/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.HNNCentralizer
public import ComputableFiniteQuotients.ProductFinitePresentation
public import ComputableFiniteQuotients.Shadow

/-!
# One list in `F₂ × F₂` and its question to every finite group

For a set `T` of natural numbers let

    S = ⟨ a, b, c | c commutes with bᵗ a b⁻ᵗ for all t in T ⟩        (`Secret T`).

Suppose that `S` lies in some finitely presented group `W`.  Then there is a finite list `g` in
`F₂ × F₂`, and for every group `D` with three elements `τ, σ, ρ` a choice of elements of `D`,
given by fixed words in `τ, σ, ρ`, with this property (`exists_marking`):

* if `ρ` fails to commute with some `σᵗ τ σ⁻ᵗ`, `t` in `T`, then the choice is no shadow of `g`;
* if `ρ` commutes with all of them, and lies in an abelian normal subgroup of `D`, then the choice
  is a shadow of `g`.

## The proof

Let `L` be free on `p, q`.  Add to `W × L` a letter `s` that commutes with `a p` and with `b q`.
The result `E` (`Side`) is finitely presented.  Put `δ = s c s⁻¹ c⁻¹`.  Write `E` as a quotient of a
free group `F` of finite rank by the normal closure of finitely many `r`.  The list consists of the
pairs `(y, y)` for the letters `y` of `F`, the pairs `(r, 1)`, and `(δ, 1)`.  The choice comes from
the homomorphism `E → D` with `p ↦ τ`, `q ↦ σ` and `W, s ↦ 1`: the pair `(y, y)` goes to the image
of `y`, the pairs `(r, 1)` go to `1`, and `(δ, 1)` goes to `ρ`.

*No.*  `X = (b q)ᵗ (a p) (b q)⁻ᵗ` commutes with `s`, and for `t` in `T` also with `c`.  So it
commutes with `δ`, and its image `σᵗ τ σ⁻ᵗ` has to commute with `ρ`.

*Yes.*  `S` has two homomorphisms to `D`: both send `a, b` to `τ, σ`, one sends `c` to `1` and the
other to `ρ`.  They agree modulo the abelian normal subgroup.  An HNN extension `Z` of `D × W` has a
letter `s` that turns the first into the second (`exists_twist`).  In `Z` the element `δ` is `ρ`.
The base of an HNN extension embeds, and so no pair `(1, x)` with `x ≠ 1` can arise.
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows

/-! ## The group `S` -/

/-- The element `bᵗ a b⁻ᵗ`. -/
def turn {G : Type} [Group G] (a b : G) (t : ℕ) : G := b ^ t * a * (b ^ t)⁻¹

theorem map_turn {G H : Type} [Group G] [Group H] (φ : G →* H) (a b : G) (t : ℕ) :
    φ (turn a b t) = turn (φ a) (φ b) t := by
  simp only [turn, map_mul, map_pow, map_inv]

/-- The relators `c x c⁻¹ x⁻¹`, where `x = bᵗ a b⁻ᵗ` and `t` is in `T`. -/
def rels (T : Set ℕ) : Set (FreeGroup (Fin 3)) :=
  {x | ∃ t ∈ T, x = FreeGroup.of 2 * turn (FreeGroup.of 0) (FreeGroup.of 1) t *
    (FreeGroup.of 2)⁻¹ * (turn (FreeGroup.of 0) (FreeGroup.of 1) t)⁻¹}

/-- The group with generators `a, b, c` in which `c` commutes with `bᵗ a b⁻ᵗ` for `t` in `T`. -/
abbrev Secret (T : Set ℕ) : Type := PresentedGroup (rels T)

namespace Secret

variable {T : Set ℕ} {D : Type} [Group D]

/-- The first generator. -/
abbrev a : Secret T := PresentedGroup.of 0

/-- The second generator. -/
abbrev b : Secret T := PresentedGroup.of 1

/-- The third generator. -/
abbrev c : Secret T := PresentedGroup.of 2

theorem commute {t : ℕ} (ht : t ∈ T) : Commute (c : Secret T) (turn a b t) := by
  have h : PresentedGroup.mk (rels T) (FreeGroup.of 2 *
      turn (FreeGroup.of 0) (FreeGroup.of 1) t * (FreeGroup.of 2)⁻¹ *
      (turn (FreeGroup.of 0) (FreeGroup.of 1) t)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨t, ht, rfl⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_turn] at h
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

/-- Three elements of a group that satisfy the relations give a homomorphism. -/
theorem exists_hom (A B C : D) (h : ∀ t ∈ T, Commute C (turn A B t)) :
    ∃ φ : Secret T →* D, φ a = A ∧ φ b = B ∧ φ c = C := by
  have h' : ∀ x ∈ rels T, FreeGroup.lift ![A, B, C] x = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have h0 : FreeGroup.lift ![A, B, C] (FreeGroup.of 0) = A := FreeGroup.lift_apply_of
    have h1 : FreeGroup.lift ![A, B, C] (FreeGroup.of 1) = B := FreeGroup.lift_apply_of
    have h2 : FreeGroup.lift ![A, B, C] (FreeGroup.of 2) = C := FreeGroup.lift_apply_of
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_turn, h0, h1, h2, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul]
    exact h t ht
  exact ⟨PresentedGroup.toGroup h', PresentedGroup.toGroup.of h', PresentedGroup.toGroup.of h',
    PresentedGroup.toGroup.of h'⟩

end Secret

/-! ## A letter that turns one homomorphism into another -/

/-- Let `S` lie in `W`, and let `α, β` be two homomorphisms from `S` to `D` that agree modulo an
abelian normal subgroup `V`.  Then `D × W` lies in a group with an element `z` that conjugates
`(d, x)` to `(d α(x)⁻¹ β(x), x)` whenever `x` is in `S` and `d` is `α(x)` modulo `V`. -/
theorem exists_twist {S W D : Type} [Group S] [Group W] [Group D] (i : S →* W)
    (hi : Function.Injective i) (V : Subgroup D) (hVn : V.Normal)
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (α β : S →* D) (hαβ : ∀ x, (α x)⁻¹ * β x ∈ V) :
    ∃ (Z : Type) (_ : Group Z) (κ : D × W →* Z) (z : Z), Function.Injective κ ∧
      ∀ (d : D) (x : S), d * (α x)⁻¹ ∈ V →
        z * κ (d, i x) * z⁻¹ = κ (d * ((α x)⁻¹ * β x), i x) := by
  let H : Subgroup (D × S) :=
    { carrier := {p | p.1 * (α p.2)⁻¹ ∈ V}
      one_mem' := by
        change (1 : D) * (α (1 : S))⁻¹ ∈ V
        rw [map_one, inv_one, mul_one]
        exact V.one_mem
      mul_mem' := by
        intro p q hp hq
        have hp' : p.1 * (α p.2)⁻¹ ∈ V := hp
        have hq' : q.1 * (α q.2)⁻¹ ∈ V := hq
        have h := V.mul_mem hp' (hVn.conj_mem _ hq' (α p.2))
        have e : p.1 * q.1 * (α (p.2 * q.2))⁻¹ =
            p.1 * (α p.2)⁻¹ * (α p.2 * (q.1 * (α q.2)⁻¹) * (α p.2)⁻¹) := by
          rw [map_mul]
          group
        change p.1 * q.1 * (α (p.2 * q.2))⁻¹ ∈ V
        rw [e]
        exact h
      inv_mem' := by
        intro p hp
        have hp' : p.1 * (α p.2)⁻¹ ∈ V := hp
        have h := hVn.conj_mem _ (V.inv_mem hp') (α p.2)⁻¹
        have e : p.1⁻¹ * (α p.2⁻¹)⁻¹ =
            (α p.2)⁻¹ * (p.1 * (α p.2)⁻¹)⁻¹ * ((α p.2)⁻¹)⁻¹ := by
          rw [map_inv]
          group
        change p.1⁻¹ * (α p.2⁻¹)⁻¹ ∈ V
        rw [e]
        exact h }
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : H →* D × W, ∀ p : H, j₁ p = (p.1.1, i p.1.2) :=
    ⟨((MonoidHom.id D).prodMap i).comp H.subtype, fun _ ↦ rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : H →* D × W,
      ∀ p : H, j₂ p = (p.1.1 * ((α p.1.2)⁻¹ * β p.1.2), i p.1.2) := by
    refine ⟨MonoidHom.mk' (fun p : H ↦ (p.1.1 * ((α p.1.2)⁻¹ * β p.1.2), i p.1.2)) ?_,
      fun _ ↦ rfl⟩
    rintro ⟨⟨d, x⟩, _⟩ ⟨⟨d', x'⟩, hq⟩
    have hq' : d' * (α x')⁻¹ ∈ V := hq
    have hc := hV _ hq' _ (hαβ x)
    refine Prod.ext ?_ (map_mul i x x')
    change d * d' * ((α (x * x'))⁻¹ * β (x * x')) =
      d * ((α x)⁻¹ * β x) * (d' * ((α x')⁻¹ * β x'))
    calc d * d' * ((α (x * x'))⁻¹ * β (x * x'))
        = d * (d' * (α x')⁻¹ * ((α x)⁻¹ * β x)) * β x' := by
          rw [map_mul, map_mul]
          group
      _ = d * ((α x)⁻¹ * β x * (d' * (α x')⁻¹)) * β x' := by rw [hc]
      _ = d * ((α x)⁻¹ * β x) * (d' * ((α x')⁻¹ * β x')) := by group
  have h₁ : Function.Injective j₁ := by
    rintro ⟨⟨d, x⟩, _⟩ ⟨⟨d', x'⟩, _⟩ h
    rw [hj₁, hj₁] at h
    obtain ⟨hd, hx⟩ := (Prod.mk.injEq _ _ _ _).mp h
    exact Subtype.ext (Prod.ext hd (hi hx))
  have h₂ : Function.Injective j₂ := by
    rintro ⟨⟨d, x⟩, _⟩ ⟨⟨d', x'⟩, _⟩ h
    rw [hj₂, hj₂] at h
    obtain ⟨hd, hx⟩ := (Prod.mk.injEq _ _ _ _).mp h
    have hx' : x = x' := hi hx
    subst hx'
    exact Subtype.ext (Prod.ext (mul_right_cancel hd) rfl)
  let φ : j₁.range ≃* j₂.range :=
    (MonoidHom.ofInjective h₁).symm.trans (MonoidHom.ofInjective h₂)
  refine ⟨HNNExtension (D × W) j₁.range j₂.range φ, inferInstance, HNNExtension.of,
    HNNExtension.t, HNNExtension.of_injective φ, fun d x hd ↦ ?_⟩
  have h := HNNExtension.equiv_eq_conj (φ := φ) (MonoidHom.ofInjective h₁ ⟨(d, x), hd⟩)
  have e₁ : ((MonoidHom.ofInjective h₁ ⟨(d, x), hd⟩ : j₁.range) : D × W) = (d, i x) :=
    hj₁ ⟨(d, x), hd⟩
  have e₂ : ((φ (MonoidHom.ofInjective h₁ ⟨(d, x), hd⟩) : j₂.range) : D × W) =
      (d * ((α x)⁻¹ * β x), i x) := by
    change ((MonoidHom.ofInjective h₂ ((MonoidHom.ofInjective h₁).symm
      (MonoidHom.ofInjective h₁ ⟨(d, x), hd⟩)) : j₂.range) : D × W) = _
    rw [MulEquiv.symm_apply_apply]
    exact hj₂ ⟨(d, x), hd⟩
  rw [e₁, e₂] at h
  exact h.symm

/-! ## The finitely presented group `E` -/

section Side

variable {T : Set ℕ} {W : Type} [Group W] (i : Secret T →* W)

/-- The element `a p` of `W × L`. -/
def ap : W × FreeGroup (Fin 2) := (i Secret.a, FreeGroup.of 0)

/-- The element `b q` of `W × L`. -/
def bq : W × FreeGroup (Fin 2) := (i Secret.b, FreeGroup.of 1)

/-- The subgroup of `W × L` generated by `a p` and `b q`. -/
def edge : Subgroup (W × FreeGroup (Fin 2)) := Subgroup.closure {ap i, bq i}

/-- The group `E`: the product `W × L` with one more letter `s` that commutes with `a p`
and `b q`. -/
abbrev Side : Type := Higman.CentHNN (edge i)

theorem side_isFinitelyPresented [Group.IsFinitelyPresented W] :
    Group.IsFinitelyPresented (Side i) := by
  have h : (edge i).FG := (Subgroup.fg_iff _).mpr
    ⟨{ap i, bq i}, rfl, Set.toFinite _⟩
  exact Higman.isFinitelyPresented_centHNN (edge i) h

/-- The map from `W × L` to `E`. -/
def base : W × FreeGroup (Fin 2) →* Side i := HNNExtension.of

/-- The letter `s`. -/
def letter : Side i := HNNExtension.t

/-- The element `δ = s c s⁻¹ c⁻¹`. -/
def delta : Side i :=
  letter i * base i (i Secret.c, 1) * (letter i)⁻¹ * (base i (i Secret.c, 1))⁻¹

theorem commute_letter {l : W × FreeGroup (Fin 2)} (hl : l ∈ edge i) :
    Commute (letter i) (base i l) :=
  HNNExtension.t_mul_of (φ := MulEquiv.refl (edge i)) ⟨l, hl⟩

/-- For `t` in `T` the element `(b q)ᵗ (a p) (b q)⁻ᵗ` commutes with `δ`. -/
theorem commute_delta {t : ℕ} (ht : t ∈ T) :
    Commute (delta i) (base i (turn (ap i) (bq i) t)) := by
  have ha : ap i ∈ edge i := Subgroup.subset_closure (by simp)
  have hb : bq i ∈ edge i := Subgroup.subset_closure (by simp)
  have h1 : Commute (letter i) (base i (turn (ap i) (bq i) t)) :=
    commute_letter i ((edge i).mul_mem ((edge i).mul_mem ((edge i).pow_mem hb t) ha)
      ((edge i).inv_mem ((edge i).pow_mem hb t)))
  have e : turn (ap i) (bq i) t =
      (i (turn Secret.a Secret.b t), turn (FreeGroup.of 0) (FreeGroup.of 1) t) :=
    Prod.ext
      ((map_turn (MonoidHom.fst W (FreeGroup (Fin 2))) (ap i) (bq i) t).trans
        (map_turn i _ _ t).symm)
      (map_turn (MonoidHom.snd W (FreeGroup (Fin 2))) (ap i) (bq i) t)
  have h2 : Commute ((i Secret.c, 1) : W × FreeGroup (Fin 2)) (turn (ap i) (bq i) t) := by
    rw [e, commute_iff_eq]
    exact Prod.ext ((Secret.commute ht).map i).eq ((one_mul _).trans (mul_one _).symm)
  have h3 := h2.map (base i)
  exact ((Commute.mul_left h1 h3).mul_left h1.inv_left).mul_left h3.inv_left

/-- The free group on two letters inside the free group on three letters. -/
def firstTwo : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1]

theorem firstTwo_zero : firstTwo (FreeGroup.of 0) = FreeGroup.of 0 := FreeGroup.lift_apply_of

theorem firstTwo_one : firstTwo (FreeGroup.of 1) = FreeGroup.of 1 := FreeGroup.lift_apply_of

/-- The homomorphism from `E` to the free group on `τ, σ, ρ` with `p ↦ τ`, `q ↦ σ`
and `W, s ↦ 1`. -/
def label : Side i →* FreeGroup (Fin 3) :=
  HNNExtension.lift (firstTwo.comp (MonoidHom.snd W (FreeGroup (Fin 2)))) 1
    fun _ ↦ (one_mul _).trans (mul_one _).symm

theorem label_base (x : W × FreeGroup (Fin 2)) : label i (base i x) = firstTwo x.2 :=
  HNNExtension.lift_of _ _ _ x

theorem label_letter : label i (letter i) = 1 := HNNExtension.lift_t _ _ _

theorem label_turn (t : ℕ) :
    label i (base i (turn (ap i) (bq i) t)) = turn (FreeGroup.of 0) (FreeGroup.of 1) t := by
  have e : (turn (ap i) (bq i) t).2 = turn (FreeGroup.of 0) (FreeGroup.of 1) t :=
    map_turn (MonoidHom.snd W (FreeGroup (Fin 2))) (ap i) (bq i) t
  rw [label_base, e, map_turn, firstTwo_zero, firstTwo_one]

/-- **The glued group.**  If `ρ` commutes with `σᵗ τ σ⁻ᵗ` for all `t` in `T` and lies in an
abelian normal subgroup `V` of `D`, then `D` lies in a group `Z` with a homomorphism `π` from `E`
such that `π δ = ρ`, and such that `π x` acts on `V` as the image of `x` in `D` does. -/
theorem exists_glued (hi : Function.Injective i) {D : Type} [Group D] (τ σ ρ : D)
    (V : Subgroup D) (hVn : V.Normal) (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hρ : ρ ∈ V)
    (hT : ∀ t ∈ T, Commute ρ (turn τ σ t)) :
    ∃ (Z : Type) (_ : Group Z) (π : Side i →* Z) (ι : D →* Z), Function.Injective ι ∧
      π (delta i) = ι ρ ∧ ∀ x : Side i, ∀ v ∈ V, π x * ι v * (π x)⁻¹ =
        ι (FreeGroup.lift ![τ, σ, ρ] (label i x) * v *
          (FreeGroup.lift ![τ, σ, ρ] (label i x))⁻¹) := by
  obtain ⟨α, hαa, hαb, hαc⟩ := Secret.exists_hom (T := T) τ σ 1 fun t _ ↦ Commute.one_left _
  obtain ⟨β, hβa, hβb, hβc⟩ := Secret.exists_hom (T := T) τ σ ρ hT
  have hαβ : ∀ x, (α x)⁻¹ * β x ∈ V := by
    have h : (QuotientGroup.mk' V).comp α = (QuotientGroup.mk' V).comp β := by
      refine PresentedGroup.ext fun k ↦ ?_
      match k with
      | 0 =>
        change QuotientGroup.mk' V (α Secret.a) = QuotientGroup.mk' V (β Secret.a)
        rw [hαa, hβa]
      | 1 =>
        change QuotientGroup.mk' V (α Secret.b) = QuotientGroup.mk' V (β Secret.b)
        rw [hαb, hβb]
      | 2 =>
        change QuotientGroup.mk' V (α Secret.c) = QuotientGroup.mk' V (β Secret.c)
        rw [hαc, hβc]
        have h2 : ((1 : D) : D ⧸ V) = (ρ : D ⧸ V) :=
          QuotientGroup.eq.mpr (by rw [inv_one, one_mul]; exact hρ)
        exact h2
    intro x
    have h' : ((α x : D) : D ⧸ V) = ((β x : D) : D ⧸ V) := DFunLike.congr_fun h x
    exact QuotientGroup.eq.mp h'
  obtain ⟨Z, hZ, κ, z, hκ, hz⟩ := exists_twist i hi V hVn hV α β hαβ
  obtain ⟨f, hf⟩ : ∃ f : W × FreeGroup (Fin 2) →* Z,
      ∀ g, f g = κ (FreeGroup.lift ![τ, σ] g.2, g.1) :=
    ⟨κ.comp (((FreeGroup.lift ![τ, σ]).comp (MonoidHom.snd W _)).prod (MonoidHom.fst W _)),
      fun _ ↦ rfl⟩
  have h0 : FreeGroup.lift ![τ, σ] (FreeGroup.of 0) = τ := FreeGroup.lift_apply_of
  have h1 : FreeGroup.lift ![τ, σ] (FreeGroup.of 1) = σ := FreeGroup.lift_apply_of
  have hza : Commute z (f (ap i)) := by
    have h := hz τ Secret.a (by rw [hαa, mul_inv_cancel]; exact V.one_mem)
    rw [hαa, hβa, inv_mul_cancel, mul_one] at h
    rw [hf]
    change Commute z (κ (FreeGroup.lift ![τ, σ] (FreeGroup.of 0), i Secret.a))
    rw [h0]
    exact mul_inv_eq_iff_eq_mul.mp h
  have hzb : Commute z (f (bq i)) := by
    have h := hz σ Secret.b (by rw [hαb, mul_inv_cancel]; exact V.one_mem)
    rw [hαb, hβb, inv_mul_cancel, mul_one] at h
    rw [hf]
    change Commute z (κ (FreeGroup.lift ![τ, σ] (FreeGroup.of 1), i Secret.b))
    rw [h1]
    exact mul_inv_eq_iff_eq_mul.mp h
  have hzL : ∀ l ∈ edge i, Commute z (f l) := by
    intro l hl
    unfold edge at hl
    induction hl using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact hza
      · exact hzb
    | one =>
      rw [map_one]
      exact Commute.one_right z
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact hx.mul_right hy
    | inv x _ hx =>
      rw [map_inv]
      exact hx.inv_right
  obtain ⟨π, hπb, hπs⟩ : ∃ π : Side i →* Z, (∀ g, π (base i g) = f g) ∧ π (letter i) = z :=
    ⟨HNNExtension.lift f z fun l ↦ hzL l.1 l.2, fun g ↦ HNNExtension.lift_of _ _ _ g,
      HNNExtension.lift_t _ _ _⟩
  obtain ⟨ι, hι⟩ : ∃ ι : D →* Z, ∀ v, ι v = κ (v, 1) :=
    ⟨κ.comp (MonoidHom.inl D W), fun _ ↦ rfl⟩
  have hlab : ∀ g : W × FreeGroup (Fin 2), FreeGroup.lift ![τ, σ, ρ] (label i (base i g)) =
      FreeGroup.lift ![τ, σ] g.2 := by
    intro g
    have h2 : FreeGroup.lift ![τ, σ, ρ] (firstTwo (FreeGroup.of 0)) = τ := by
      rw [firstTwo_zero]
      exact FreeGroup.lift_apply_of
    have h3 : FreeGroup.lift ![τ, σ, ρ] (firstTwo (FreeGroup.of 1)) = σ := by
      rw [firstTwo_one]
      exact FreeGroup.lift_apply_of
    have h : (FreeGroup.lift ![τ, σ, ρ]).comp firstTwo = FreeGroup.lift ![τ, σ] := by
      refine FreeGroup.ext_hom _ _ fun k ↦ ?_
      match k with
      | 0 => exact h2.trans h0.symm
      | 1 => exact h3.trans h1.symm
    rw [label_base]
    exact DFunLike.congr_fun h g.2
  refine ⟨Z, hZ, π, ι, ?_, ?_, ?_⟩
  · intro x y h
    rw [hι, hι] at h
    exact ((Prod.mk.injEq _ _ _ _).mp (hκ h)).1
  · have h := hz 1 Secret.c (by rw [hαc, mul_inv_cancel]; exact V.one_mem)
    rw [hαc, hβc, inv_one, one_mul, one_mul] at h
    have hc : π (base i (i Secret.c, 1)) = κ (1, i Secret.c) := by
      rw [hπb, hf]
      change κ (FreeGroup.lift ![τ, σ] 1, i Secret.c) = _
      rw [map_one]
    have e : ((ρ, i Secret.c) : D × W) = (ρ, 1) * (1, i Secret.c) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul]
    rw [delta, map_mul, map_mul, map_mul, map_inv, map_inv, hπs, hc, h, e, map_mul,
      mul_inv_cancel_right, hι]
  · intro x
    induction x using HNNExtension.induction_on with
    | of g =>
      intro v _
      change π (base i g) * ι v * (π (base i g))⁻¹ =
        ι (FreeGroup.lift ![τ, σ, ρ] (label i (base i g)) * v *
          (FreeGroup.lift ![τ, σ, ρ] (label i (base i g)))⁻¹)
      rw [hlab, hπb, hf, hι, hι]
      have h : κ (FreeGroup.lift ![τ, σ] g.2, g.1) * κ (v, 1) *
          (κ (FreeGroup.lift ![τ, σ] g.2, g.1))⁻¹ =
          κ ((FreeGroup.lift ![τ, σ] g.2, g.1) * (v, 1) *
            (FreeGroup.lift ![τ, σ] g.2, g.1)⁻¹) := by
        rw [map_mul κ, map_mul κ, map_inv κ]
      refine h.trans (congrArg κ (Prod.ext rfl ?_))
      change g.1 * 1 * g.1⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
    | t =>
      intro v hv
      change π (letter i) * ι v * (π (letter i))⁻¹ =
        ι (FreeGroup.lift ![τ, σ, ρ] (label i (letter i)) * v *
          (FreeGroup.lift ![τ, σ, ρ] (label i (letter i)))⁻¹)
      have h := hz v 1 (by rw [map_one, inv_one, mul_one]; exact hv)
      rw [map_one, map_one, map_one, inv_one, mul_one, mul_one] at h
      rw [label_letter, map_one, inv_one, mul_one, one_mul, hπs, hι]
      exact h
    | mul x y hx hy =>
      intro v hv
      have h2 := hy v hv
      have h3 := hx _ (hVn.conj_mem v hv (FreeGroup.lift ![τ, σ, ρ] (label i y)))
      calc π (x * y) * ι v * (π (x * y))⁻¹
          = π x * (π y * ι v * (π y)⁻¹) * (π x)⁻¹ := by
            rw [map_mul]
            group
        _ = _ := by
            rw [h2, h3]
            refine congrArg ι ?_
            rw [map_mul (label i), map_mul (FreeGroup.lift ![τ, σ, ρ])]
            group
    | inv x hx =>
      intro v hv
      have h := hx _ (hVn.conj_mem v hv (FreeGroup.lift ![τ, σ, ρ] (label i x))⁻¹)
      have e : FreeGroup.lift ![τ, σ, ρ] (label i x) *
          ((FreeGroup.lift ![τ, σ, ρ] (label i x))⁻¹ * v *
            ((FreeGroup.lift ![τ, σ, ρ] (label i x))⁻¹)⁻¹) *
          (FreeGroup.lift ![τ, σ, ρ] (label i x))⁻¹ = v := by group
      rw [e] at h
      rw [map_inv π, map_inv (label i), map_inv (FreeGroup.lift ![τ, σ, ρ]), ← h]
      group

end Side

/-! ## The two halves -/

section Halves

variable {F E D Z : Type} [Group F] [Group E] [Group D] [Group Z]

/-- **The half "no".**  Let `C` be a group of pairs that contains `((u, u), A u)` for all `u`,
`((k, 1), 1)` for the relators `k`, and `((δ, 1), ρ)`.  If it contains no `(1, d)` with `d ≠ 1`,
then `ρ` commutes with the image of everything that commutes with `δ`. -/
theorem commute_of_no_defect (e : F →* E) (he : Function.Surjective e) {R : Set F}
    (hR : Subgroup.normalClosure R = e.ker) (A : E →* D) (C : Subgroup ((F × F) × D))
    (hdiag : ∀ u : F, ((u, u), A (e u)) ∈ C) (hrel : ∀ k ∈ R, ((k, (1 : F)), (1 : D)) ∈ C)
    {δ : F} {ρ : D} (hδ : ((δ, (1 : F)), ρ) ∈ C)
    (hC : ∀ d : D, (((1 : F), (1 : F)), d) ∈ C → d = 1) {x : E} (hx : Commute (e δ) x) :
    Commute ρ (A x) := by
  let N : Subgroup F := C.comap ((MonoidHom.inl F F).prod 1)
  have hN : N.Normal := ⟨fun k hk u ↦ by
    have hk' : ((k, (1 : F)), (1 : D)) ∈ C := hk
    have h := C.mul_mem (C.mul_mem (hdiag u) hk') (C.inv_mem (hdiag u))
    have e' : ((u, u), A (e u)) * ((k, (1 : F)), (1 : D)) * ((u, u), A (e u))⁻¹ =
        ((u * k * u⁻¹, (1 : F)), (1 : D)) := by
      ext <;> simp
    rw [e'] at h
    exact h⟩
  have hker : ∀ k ∈ e.ker, ((k, (1 : F)), (1 : D)) ∈ C := by
    rw [← hR]
    intro k hk
    exact (Subgroup.normalClosure_le_normal (N := N) fun y hy ↦ hrel y hy) hk
  obtain ⟨X, rfl⟩ := he x
  have hc : δ * X * δ⁻¹ * X⁻¹ ∈ e.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul]
    exact hx
  have h := C.mul_mem (C.inv_mem (hker _ hc)) (C.mul_mem (C.mul_mem (C.mul_mem hδ (hdiag X))
    (C.inv_mem hδ)) (C.inv_mem (hdiag X)))
  have e' : ((δ * X * δ⁻¹ * X⁻¹, (1 : F)), (1 : D))⁻¹ *
      (((δ, (1 : F)), ρ) * ((X, X), A (e X)) * ((δ, (1 : F)), ρ)⁻¹ * ((X, X), A (e X))⁻¹) =
      (((1 : F), (1 : F)), ρ * A (e X) * ρ⁻¹ * (A (e X))⁻¹) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (δ * X * δ⁻¹ * X⁻¹)⁻¹ * (δ * X * δ⁻¹ * X⁻¹) = 1
      rw [inv_mul_cancel]
    · change (1 : F)⁻¹ * (1 * X * 1⁻¹ * X⁻¹) = 1
      group
    · change (1 : D)⁻¹ * (ρ * A (e X) * ρ⁻¹ * (A (e X))⁻¹) = ρ * A (e X) * ρ⁻¹ * (A (e X))⁻¹
      rw [inv_one, one_mul]
  rw [e'] at h
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (hC _ h))

/-- **The half "yes".**  Let `D` lie in `Z`, let `V` be a normal subgroup of `D`, and suppose that
`π x` acts on `V` as `A x` does.  If every generator `((u, v), d)` satisfies `d = w · A v` and
`π u = w · π v` for some `w` in `V`, then so does every product of generators, and the group that
they generate contains no `(1, d)` with `d ≠ 1`. -/
theorem no_defect_of_glued (e : F →* E) (A : E →* D) (π : E →* Z) (ι : D →* Z)
    (hι : Function.Injective ι) (V : Subgroup D) (hVn : V.Normal)
    (hconj : ∀ x : E, ∀ v ∈ V, π x * ι v * (π x)⁻¹ = ι (A x * v * (A x)⁻¹))
    (gens : Set ((F × F) × D))
    (hgens : ∀ p ∈ gens, ∃ w ∈ V, p.2 = w * A (e p.1.2) ∧ π (e p.1.1) = ι w * π (e p.1.2))
    {d : D} (hd : (((1 : F), (1 : F)), d) ∈ Subgroup.closure gens) : d = 1 := by
  have h : ∀ p ∈ Subgroup.closure gens,
      ∃ w ∈ V, p.2 = w * A (e p.1.2) ∧ π (e p.1.1) = ι w * π (e p.1.2) := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem p hp => exact hgens p hp
    | one => exact ⟨1, V.one_mem, by simp, by simp⟩
    | mul p q _ _ hp hq =>
      obtain ⟨v, hv, h1, h2⟩ := hp
      obtain ⟨u, hu, h3, h4⟩ := hq
      have hc := hconj (e p.1.2) u hu
      refine ⟨v * (A (e p.1.2) * u * (A (e p.1.2))⁻¹),
        V.mul_mem hv (hVn.conj_mem u hu _), ?_, ?_⟩
      · change p.2 * q.2 = _ * A (e (p.1.2 * q.1.2))
        rw [h1, h3, map_mul e, map_mul A]
        group
      · change π (e (p.1.1 * q.1.1)) = _ * π (e (p.1.2 * q.1.2))
        rw [map_mul e, map_mul e, map_mul π, map_mul π, map_mul ι, ← hc, h2, h4]
        group
    | inv p _ hp =>
      obtain ⟨v, hv, h1, h2⟩ := hp
      have hc := hconj (e p.1.2)⁻¹ v⁻¹ (V.inv_mem hv)
      refine ⟨A (e p.1.2)⁻¹ * v⁻¹ * (A (e p.1.2)⁻¹)⁻¹,
        hVn.conj_mem _ (V.inv_mem hv) _, ?_, ?_⟩
      · change p.2⁻¹ = _ * A (e p.1.2⁻¹)
        rw [h1, map_inv e, map_inv A]
        group
      · change π (e p.1.1⁻¹) = _ * π (e p.1.2⁻¹)
        rw [← hc, map_inv e, map_inv e, map_inv π, map_inv π, map_inv ι, h2]
        group
  obtain ⟨w, -, h1, h2⟩ := h _ hd
  have h1' : d = w * A (e 1) := h1
  have h2' : π (e 1) = ι w * π (e 1) := h2
  rw [map_one, map_one, mul_one] at h1'
  rw [map_one, map_one, mul_one] at h2'
  rw [h1']
  exact hι (h2'.symm.trans (map_one ι).symm)

end Halves

/-! ## The list -/

section List

variable {T : Set ℕ} {W : Type} [Group W] (i : Secret T →* W) {m n : ℕ}
  (e : FreeGroup (Fin m) →* Side i) (rel : Fin n → FreeGroup (Fin m)) (δ : FreeGroup (Fin m))

/-- The list in `F × F`: the pairs `(y, y)`, the pairs `(r, 1)`, and `(δ, 1)`. -/
def pairs : Option (Fin m ⊕ Fin n) → FreeGroup (Fin m) × FreeGroup (Fin m)
  | some (Sum.inl y) => (FreeGroup.of y, FreeGroup.of y)
  | some (Sum.inr q) => (rel q, 1)
  | none => (δ, 1)

/-- The words in `τ, σ, ρ` that give the choice. -/
def words : Option (Fin m ⊕ Fin n) → FreeGroup (Fin 3)
  | some (Sum.inl y) => label i (e (FreeGroup.of y))
  | some (Sum.inr _) => 1
  | none => FreeGroup.of 2

end List

/-- **The common theorem.**  Let `S = ⟨a, b, c | c commutes with bᵗ a b⁻ᵗ for t in T⟩` lie in a
finitely presented group.  Then there are a finite list `g` in `F₂ × F₂` and words `w k` in three
letters such that for every group `D` with elements `τ, σ, ρ` the choice `w k (τ, σ, ρ)`

* is no shadow of `g` if `ρ` does not commute with some `σᵗ τ σ⁻ᵗ`, `t` in `T`;
* is a shadow of `g` if `ρ` commutes with all of them and lies in an abelian normal subgroup. -/
theorem exists_marking {T : Set ℕ} {W : Type} [Group W] [Group.IsFinitelyPresented W]
    (i : Secret T →* W) (hi : Function.Injective i) :
    ∃ (r : ℕ) (g : Fin r → FreeGroup (Fin 2) × FreeGroup (Fin 2))
      (w : Fin r → FreeGroup (Fin 3)), ∀ (D : Type) [Group D] (τ σ ρ : D),
        ((∃ t ∈ T, ¬ Commute ρ (turn τ σ t)) →
          ¬ IsShadow g fun k ↦ FreeGroup.lift ![τ, σ, ρ] (w k)) ∧
        ((∀ t ∈ T, Commute ρ (turn τ σ t)) →
          (∃ V : Subgroup D, V.Normal ∧ (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ ρ ∈ V) →
          IsShadow g fun k ↦ FreeGroup.lift ![τ, σ, ρ] (w k)) := by
  obtain ⟨m, e, he, R, hRfin, hR⟩ := (side_isFinitelyPresented i).out
  obtain ⟨n, rel, -, hrel⟩ := hRfin.fin_param
  obtain ⟨δ, hδ⟩ := he (delta i)
  obtain ⟨j, hj⟩ := exists_free_embedding m
  have hJ : Function.Injective (j.prodMap j) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    exact Prod.ext (hj (congrArg Prod.fst h)) (hj (congrArg Prod.snd h))
  let ε : Fin (Fintype.card (Option (Fin m ⊕ Fin n))) ≃ Option (Fin m ⊕ Fin n) :=
    (Fintype.equivFin _).symm
  refine ⟨_, fun k ↦ j.prodMap j (pairs rel δ (ε k)), fun k ↦ words i e (ε k),
    fun D _ τ σ ρ ↦ ?_⟩
  have key := (isShadow_map (g := fun k ↦ pairs rel δ (ε k))
    (d := fun k ↦ FreeGroup.lift ![τ, σ, ρ] (words i e (ε k))) (j.prodMap j) hJ).trans
    (isShadow_iff_closure (pairs rel δ)
      (fun k ↦ FreeGroup.lift ![τ, σ, ρ] (words i e k)) ε)
  have hρ : FreeGroup.lift ![τ, σ, ρ] (FreeGroup.of 2) = ρ := FreeGroup.lift_apply_of
  constructor
  · rintro ⟨t, ht, hn⟩ hs
    refine hn ?_
    have hC := key.mp hs
    have hx := commute_delta i ht
    rw [← hδ] at hx
    have hdiag : ∀ u : FreeGroup (Fin m),
        ((u, u), ((FreeGroup.lift ![τ, σ, ρ]).comp (label i)) (e u)) ∈
          Subgroup.closure (Set.range fun k ↦ (pairs rel δ k,
            FreeGroup.lift ![τ, σ, ρ] (words i e k))) := by
      intro u
      let Δ : FreeGroup (Fin m) →* (FreeGroup (Fin m) × FreeGroup (Fin m)) × D :=
        ((MonoidHom.id _).prod (MonoidHom.id _)).prod
          (((FreeGroup.lift ![τ, σ, ρ]).comp (label i)).comp e)
      change Δ u ∈ _
      induction u using FreeGroup.induction_on with
      | one =>
        rw [map_one]
        exact Subgroup.one_mem _
      | of y => exact Subgroup.subset_closure ⟨some (Sum.inl y), rfl⟩
      | inv_of y h =>
        rw [map_inv]
        exact Subgroup.inv_mem _ h
      | mul x y hx hy =>
        rw [map_mul]
        exact Subgroup.mul_mem _ hx hy
    have hrels : ∀ k ∈ R, ((k, (1 : FreeGroup (Fin m))), (1 : D)) ∈
        Subgroup.closure (Set.range fun k ↦ (pairs rel δ k,
          FreeGroup.lift ![τ, σ, ρ] (words i e k))) := by
      intro k hk
      rw [← hrel] at hk
      obtain ⟨q, rfl⟩ := hk
      refine Subgroup.subset_closure ⟨some (Sum.inr q), ?_⟩
      change ((rel q, (1 : FreeGroup (Fin m))), FreeGroup.lift ![τ, σ, ρ] 1) = _
      rw [map_one]
    have hlast : ((δ, (1 : FreeGroup (Fin m))), ρ) ∈
        Subgroup.closure (Set.range fun k ↦ (pairs rel δ k,
          FreeGroup.lift ![τ, σ, ρ] (words i e k))) := by
      refine Subgroup.subset_closure ⟨none, ?_⟩
      change ((δ, (1 : FreeGroup (Fin m))), FreeGroup.lift ![τ, σ, ρ] (FreeGroup.of 2)) = _
      rw [hρ]
    have h := commute_of_no_defect e he hR ((FreeGroup.lift ![τ, σ, ρ]).comp (label i)) _
      hdiag hrels hlast hC hx
    have h0 : FreeGroup.lift ![τ, σ, ρ] (FreeGroup.of 0) = τ := FreeGroup.lift_apply_of
    have h1 : FreeGroup.lift ![τ, σ, ρ] (FreeGroup.of 1) = σ := FreeGroup.lift_apply_of
    rw [MonoidHom.comp_apply, label_turn, map_turn, h0, h1] at h
    exact h
  · rintro hT ⟨V, hVn, hV, hρV⟩
    obtain ⟨Z, hZ, π, ι, hι, hπ, hconj⟩ := exists_glued i hi τ σ ρ V hVn hV hρV hT
    refine key.mpr fun d hd ↦ ?_
    refine no_defect_of_glued e ((FreeGroup.lift ![τ, σ, ρ]).comp (label i)) π ι hι V hVn hconj
      _ ?_ hd
    rintro _ ⟨k, rfl⟩
    match k with
    | some (Sum.inl y) =>
      refine ⟨1, V.one_mem, (one_mul _).symm, ?_⟩
      change π (e (FreeGroup.of y)) = ι 1 * π (e (FreeGroup.of y))
      rw [map_one, one_mul]
    | some (Sum.inr q) =>
      have hq : e (rel q) = 1 := by
        have h : rel q ∈ e.ker := by
          rw [← hR]
          refine Subgroup.subset_normalClosure ?_
          rw [← hrel]
          exact ⟨q, rfl⟩
        exact h
      refine ⟨1, V.one_mem, ?_, ?_⟩
      · change FreeGroup.lift ![τ, σ, ρ] 1 =
          1 * ((FreeGroup.lift ![τ, σ, ρ]).comp (label i)) (e 1)
        simp only [map_one, mul_one]
      · change π (e (rel q)) = ι 1 * π (e 1)
        simp only [hq, map_one, mul_one]
    | none =>
      refine ⟨ρ, hρV, ?_, ?_⟩
      · change FreeGroup.lift ![τ, σ, ρ] (FreeGroup.of 2) =
          ρ * ((FreeGroup.lift ![τ, σ, ρ]).comp (label i)) (e 1)
        simp only [hρ, map_one, mul_one]
      · change π (e δ) = ι ρ * π (e 1)
        simp only [hδ, hπ, map_one, mul_one]

end FiniteShadows
end ComputableFiniteQuotients

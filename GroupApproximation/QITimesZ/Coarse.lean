import GroupApproximation.QITimesZ.Statement

/-!
# Bijections between groups that turn a step into one of finitely many steps

Let `f : G → H` be a map between groups.  Multiply `x` from the right by a fixed `s`.  Then `f x`
is multiplied from the right by `(f x)⁻¹ f (x s)`.  If for every `s` only finitely many elements
occur in this way, `f` is called `Controlled`.  No generating sets and no numbers are needed to say
this, and it is stable under composition and products.  For word metrics of finite generating sets
a controlled map is Lipschitz (`Controlled.lipschitz`).

`SameShape G H` says that there is a bijection that is controlled in both directions.  So it is
bilipschitz for all word metrics of finite generating sets (`SameShape.bilipschitz`).
-/

open scoped Pointwise

namespace QITimesZ

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]

/-! ## Controlled maps -/

/-- For every `s` the steps `x → x s` go to steps `f x → f x a` with only finitely many `a`. -/
def Controlled (f : G → H) : Prop :=
  ∀ s : G, (Set.range fun x ↦ (f x)⁻¹ * f (x * s)).Finite

theorem Controlled.of_hom (f : G →* H) : Controlled f := by
  intro s
  refine (Set.finite_singleton (f s)).subset ?_
  rintro _ ⟨x, rfl⟩
  change (f x)⁻¹ * f (x * s) = f s
  rw [map_mul, inv_mul_cancel_left]

theorem Controlled.comp {g : H → K} {f : G → H} (hg : Controlled g) (hf : Controlled f) :
    Controlled (g ∘ f) := by
  intro s
  refine ((hf s).biUnion fun a _ ↦ hg a).subset ?_
  rintro _ ⟨x, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨(f x)⁻¹ * f (x * s), ⟨x, rfl⟩, ⟨f x, ?_⟩⟩
  change (g (f x))⁻¹ * g (f x * ((f x)⁻¹ * f (x * s))) = (g (f x))⁻¹ * g (f (x * s))
  rw [mul_inv_cancel_left]

theorem Controlled.prodMap {f : G → H} {g : K → L} (hf : Controlled f) (hg : Controlled g) :
    Controlled (Prod.map f g) := by
  intro s
  refine ((hf s.1).prod (hg s.2)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mem_prod.2 ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩

/-! ## Groups of the same shape -/

/-- There is a bijection that is controlled in both directions. -/
def SameShape (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ e : G ≃ H, Controlled e ∧ Controlled e.symm

namespace SameShape

theorem of_mulEquiv (e : G ≃* H) : SameShape G H :=
  ⟨e.toEquiv, Controlled.of_hom e.toMonoidHom, Controlled.of_hom e.symm.toMonoidHom⟩

theorem refl (G : Type*) [Group G] : SameShape G G := of_mulEquiv (MulEquiv.refl G)

theorem symm (h : SameShape G H) : SameShape H G := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e.symm, h2, h1⟩

theorem trans (h : SameShape G H) (h' : SameShape H K) : SameShape G K := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨e.trans e', h1'.comp h1, h2.comp h2'⟩

theorem prod (h : SameShape G H) (h' : SameShape K L) : SameShape (G × K) (H × L) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨e.prodCongr e', h1.prodMap h1', h2.prodMap h2'⟩

end SameShape

/-! ## Word metrics -/

theorem exists_word {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length = wordLength S g := by
  have hg : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, hS]
    exact Subgroup.mem_top g
  obtain ⟨w, hw, hp⟩ := Submonoid.exists_list_of_mem_closure hg
  have hne : {n | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length = n}.Nonempty :=
    ⟨w.length, w, fun a ha ↦ hw a ha, hp, rfl⟩
  exact Nat.sInf_mem hne

theorem wordLength_prod_le {S : Set G} {w : List G} (hw : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) :
    wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

theorem wordLength_mul_le {S : Set G} (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨v, hv, hvp, hvl⟩ := exists_word hS g
  obtain ⟨w, hw, hwp, hwl⟩ := exists_word hS h
  have key : wordLength S (v ++ w).prod ≤ (v ++ w).length :=
    wordLength_prod_le fun a ha ↦ (List.mem_append.1 ha).elim (hv a) (hw a)
  rwa [List.prod_append, hvp, hwp, List.length_append, hvl, hwl] at key

theorem wordDist_self (S : Set G) (g : G) : wordDist S g g = 0 := by
  have h : wordLength S (1 : G) ≤ 0 :=
    Nat.sInf_le ⟨[], fun a ha ↦ absurd ha List.not_mem_nil, rfl, rfl⟩
  rw [wordDist, inv_mul_cancel]
  exact Nat.le_zero.1 h

theorem wordDist_triangle {S : Set G} (hS : Subgroup.closure S = ⊤) (x y z : G) :
    wordDist S x z ≤ wordDist S x y + wordDist S y z := by
  have h := wordLength_mul_le hS (x⁻¹ * y) (y⁻¹ * z)
  rwa [mul_assoc, mul_inv_cancel_left] at h

/-- A controlled map is Lipschitz for word metrics of finite generating sets. -/
theorem Controlled.lipschitz {f : G → H} (hf : Controlled f) (S : Finset G) {T : Set H}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure T = ⊤) :
    ∃ C : ℕ, ∀ x y, wordDist T (f x) (f y) ≤ C * wordDist (S : Set G) x y := by
  have hfin : (⋃ a ∈ (S : Set G) ∪ (S : Set G)⁻¹,
      Set.range fun x ↦ (f x)⁻¹ * f (x * a)).Finite :=
    (S.finite_toSet.union S.finite_toSet.inv).biUnion fun a _ ↦ hf a
  obtain ⟨C, hC⟩ := (hfin.image (wordLength T)).bddAbove
  have step : ∀ a, (a ∈ (S : Set G) ∨ a⁻¹ ∈ (S : Set G)) → ∀ x,
      wordDist T (f x) (f (x * a)) ≤ C := by
    intro a ha x
    exact hC ⟨(f x)⁻¹ * f (x * a), Set.mem_iUnion₂.2 ⟨a, ha, ⟨x, rfl⟩⟩, rfl⟩
  have words : ∀ w : List G, (∀ a ∈ w, a ∈ (S : Set G) ∨ a⁻¹ ∈ (S : Set G)) → ∀ x,
      wordDist T (f x) (f (x * w.prod)) ≤ C * w.length := by
    intro w
    induction w with
    | nil =>
      intro _ x
      rw [List.prod_nil, mul_one, wordDist_self]
      exact Nat.zero_le _
    | cons a w ih =>
      intro hw x
      have h1 := step a (hw a List.mem_cons_self) x
      have h2 := ih (fun b hb ↦ hw b (List.mem_cons_of_mem a hb)) (x * a)
      rw [List.prod_cons, List.length_cons, ← mul_assoc]
      calc wordDist T (f x) (f (x * a * w.prod))
          ≤ wordDist T (f x) (f (x * a)) + wordDist T (f (x * a)) (f (x * a * w.prod)) :=
            wordDist_triangle hT _ _ _
        _ ≤ C + C * w.length := add_le_add h1 h2
        _ = C * (w.length + 1) := by ring
  refine ⟨C, fun x y ↦ ?_⟩
  obtain ⟨w, hw, hp, hl⟩ := exists_word hS (x⁻¹ * y)
  have h := words w hw x
  rw [hp, hl, mul_inv_cancel_left] at h
  exact h

/-- Groups of the same shape are bilipschitz equivalent, for all finite generating sets. -/
theorem SameShape.bilipschitz (h : SameShape G H) (S : Finset G) (T : Finset H)
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set H) = ⊤) :
    ∃ (e : G ≃ H) (C : ℕ), ∀ x y,
      wordDist (T : Set H) (e x) (e y) ≤ C * wordDist (S : Set G) x y ∧
        wordDist (S : Set G) x y ≤ C * wordDist (T : Set H) (e x) (e y) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨A, hA⟩ := h1.lipschitz S hS hT
  obtain ⟨B, hB⟩ := h2.lipschitz T hT hS
  refine ⟨e, max A B, fun x y ↦
    ⟨(hA x y).trans (Nat.mul_le_mul_right _ (le_max_left A B)), ?_⟩⟩
  have h := hB (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h.trans (Nat.mul_le_mul_right _ (le_max_right A B))

/-- A bilipschitz bijection is a quasi-isometry. -/
theorem isQuasiIsometry_of_bilipschitz {X Y : Type*} {dX : X → X → ℕ} {dY : Y → Y → ℕ} (e : X ≃ Y)
    (C : ℕ) (h0 : ∀ y, dY y y = 0)
    (h : ∀ x y, dY (e x) (e y) ≤ C * dX x y ∧ dX x y ≤ C * dY (e x) (e y)) :
    IsQuasiIsometry dX dY e := by
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  refine ⟨C + 1, 0, by linarith, le_rfl, fun x y ↦ ⟨?_, ?_⟩, fun y ↦ ⟨e.symm y, ?_⟩⟩
  · have h1 : (dX x y : ℝ) ≤ C * dY (e x) (e y) := by exact_mod_cast (h x y).2
    have h2 : (0 : ℝ) ≤ dY (e x) (e y) := Nat.cast_nonneg _
    rw [sub_zero, div_le_iff₀ (by linarith)]
    linarith
  · have h1 : (dY (e x) (e y) : ℝ) ≤ C * dX x y := by exact_mod_cast (h x y).1
    have h2 : (0 : ℝ) ≤ dX x y := Nat.cast_nonneg _
    linarith
  · rw [e.apply_symm_apply, h0, Nat.cast_zero]

end QITimesZ

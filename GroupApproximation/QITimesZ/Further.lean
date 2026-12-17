import GroupApproximation.QITimesZ.Main

/-!
# Two additions to the answer

Two groups have the *same shape* (`SameShape`) if there is a bijection between them that
changes the word metrics at most by a constant factor, for all finite generating sets of both
groups (`SameShape.bilipschitz`).

* If a group has the shape of its product with the integers, it has the shape of its product with
  `ℤ^n` for every `n` (`SameShape.prod_int_pow`).
* No finitely generated group is isomorphic to its product with the integers
  (`isEmpty_mulEquiv_prod_int`), because it has only finitely many homomorphisms to a group with two
  elements.  So the groups `G` and `G × ℤ` of the answer look alike from far away, but algebra tells
  them apart (`exists_sameShape_not_isomorphic`).
-/

namespace QITimesZ

/-! ## Powers of the integers -/

/-- One more factor in front of a finite power. -/
def powSucc (G Z : Type*) [Group G] [Group Z] (n : ℕ) :
    (G × (Fin n → Z)) × Z ≃* G × (Fin (n + 1) → Z) where
  toFun x := (x.1.1, Fin.cons (α := fun _ ↦ Z) x.2 x.1.2)
  invFun y := ((y.1, Fin.tail y.2), y.2 0)
  left_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact Fin.tail_cons (α := fun _ ↦ Z) x.2 x.1.2
  right_inv y := Prod.ext rfl (Fin.cons_self_tail (α := fun _ ↦ Z) y.2)
  map_mul' x y := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rfl
    · rfl

/-- A group with the shape of its product with the integers has the shape of its product with every
finite power of them. -/
theorem SameShape.prod_int_pow {G : Type*} [Group G] (h : SameShape G (G × Multiplicative ℤ))
    (n : ℕ) : SameShape G (G × (Fin n → Multiplicative ℤ)) := by
  induction n with
  | zero => exact SameShape.of_mulEquiv (MulEquiv.prodUnique (M := G)).symm
  | succ n ih =>
    exact (h.trans (ih.prod (SameShape.refl _))).trans (SameShape.of_mulEquiv (powSucc G _ n))

/-! ## Algebra sees the factor -/

/-- A finitely generated group has only finitely many homomorphisms to a finite group. -/
theorem finite_hom (G C : Type*) [Group G] [Group.FG G] [Group C] [Finite C] :
    Finite (G →* C) := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := G)
  refine Finite.of_injective (fun (u : G →* C) (s : S) ↦ u s) fun u v h ↦ ?_
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs ↦ congrFun h ⟨s, hs⟩

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- **No finitely generated group is isomorphic to its product with the integers.** -/
theorem isEmpty_mulEquiv_prod_int (G : Type*) [Group G] [Group.FG G] :
    IsEmpty (G ≃* G × Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin : Finite (G →* Two) := finite_hom G Two
  let v : Multiplicative ℤ →* Two := zpowersHom Two (Multiplicative.ofAdd 1)
  let J : (G →* Two) → (G →* Two) :=
    fun u ↦ (u.coprod (1 : Multiplicative ℤ →* Two)).comp e.toMonoidHom
  have hJ : ∀ (u : G →* Two) (x : G), J u (e.symm (x, 1)) = u x := by
    intro u x
    change u (e (e.symm (x, 1))).1 * 1 = u x
    rw [e.apply_symm_apply, mul_one]
  have hinj : Function.Injective J := by
    refine fun u u' h ↦ MonoidHom.ext fun x ↦ ?_
    rw [← hJ u x, ← hJ u' x, h]
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 hinj
    (((1 : G →* Two).coprod v).comp e.toMonoidHom)
  have h1 : J u (e.symm (1, Multiplicative.ofAdd 1)) = 1 := by
    change u (e (e.symm (1, Multiplicative.ofAdd 1))).1 * 1 = 1
    rw [e.apply_symm_apply, mul_one]
    exact map_one u
  have h2 : (((1 : G →* Two).coprod v).comp e.toMonoidHom) (e.symm (1, Multiplicative.ofAdd 1)) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
    change 1 * v (e (e.symm (1, Multiplicative.ofAdd 1))).2 = _
    rw [e.apply_symm_apply, one_mul]
    change (Multiplicative.ofAdd (1 : ZMod 2)) ^ (1 : ℤ) = _
    rw [zpow_one]
  rw [hu, h2] at h1
  exact absurd (Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm)) (by decide)

/-- **The answer with both additions**: a finitely generated group that has the shape of its product
with every finite power of the integers, but is not isomorphic to its product with the integers. -/
theorem exists_sameShape_not_isomorphic :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      (∀ n : ℕ, SameShape G (G × (Fin n → Multiplicative ℤ))) ∧
        IsEmpty (G ≃* G × Multiplicative ℤ) := by
  obtain ⟨G, _, hG, h⟩ := exists_fg_sameShape_prod_int
  exact ⟨G, inferInstance, hG, h.prod_int_pow, isEmpty_mulEquiv_prod_int G⟩

end QITimesZ

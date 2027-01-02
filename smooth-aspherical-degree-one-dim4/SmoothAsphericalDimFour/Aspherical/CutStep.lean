module

public import SmoothAsphericalDimFour.Aspherical.Interface
public import SmoothAsphericalDimFour.Aspherical.LineGraph
public import SmoothAsphericalDimFour.Aspherical.TowerAspherical

/-!
# One cut with a circle as its wall

Let the edges that are cut form a circle, in the sense of `IsLine`.  Suppose the complex after the
cut is aspherical with the fundamental group `Γ`, and the two closed walks along the two sides of the
wall have the elements `A` and `B` of infinite order.  Then the complex before the cut is aspherical,
and its fundamental group is `⟨Γ, t | t B t⁻¹ = A⟩`.
-/

@[expose] public section

noncomputable section

open Set
open scoped unitInterval

namespace SmoothAsphericalDimFour.Aspherical

open IsCut (seamSet)

variable {U : Type} [Fintype U] [DecidableEq U] {H K : SimpleGraph U} {R R' : Set U}
  {Γ : Type} [Group Γ]

/-- The product of the elements along the first `k` steps of a walk. -/
def walkProd (g : U → U → Γ) (w : ℕ → U) : ℕ → Γ
  | 0 => 1
  | k + 1 => walkProd g w k * g (w k) (w (k + 1))

/-- A cyclic list of vertices as a function on `ℕ`. -/
def cyc {m : ℕ} [NeZero m] (a : Fin m → U) (k : ℕ) : U := a (Fin.ofNat m k)

theorem cut_step {m : ℕ} [NeZero m] (hm : 4 ≤ m) {a b : Fin m → U}
    (h : IsCut H K R R') (l : IsLine H R R' (necklace m) a b)
    (κ : Voltage K Γ) (hκ : κ.IsUniversal) {A B : Γ}
    (ha : Function.Injective (zpowersHom Γ A)) (hb : Function.Injective (zpowersHom Γ B))
    (eA : walkProd κ.g (cyc a) m = A) (eB : walkProd κ.g (cyc b) m = B)
    (τ : Voltage H (Letter hb ha))
    (old : ∀ u v, K.Adj u v → τ.g u v = (HNNExtension.of : Γ →* Letter hb ha) (κ.g u v))
    (new : τ.g (cyc a 0) (cyc b 0) = (HNNExtension.t : Letter hb ha)) : τ.IsUniversal := by
  obtain ⟨cfull, cfaith, casph⟩ := necklace_spec hm
  let W := IsLine.wall h l
  -- the wall is connected
  have joined : ∀ x y : seamSet H R R', Joined x y := by
    intro x y
    obtain ⟨p, -⟩ := cfull (W.r x) (W.r y) 1
    have e : ∀ z : seamSet H R R', W.i (W.r z) = z := fun z ↦ IsLine.spread_collect h l z
    have q : Joined (W.i (W.r x)) (W.i (W.r y)) := ⟨p.map W.i.continuous⟩
    rwa [e, e] at q
  -- the middles of the edges of the wall
  have hs : ∀ k : ℕ, H.Adj (cyc a k) (cyc b k) := fun k ↦ l.adj _
  have hm' : ∀ k : ℕ, ∃ v : seamSet H R R', ∀ w, v.1.1 w ≠ 0 → w = cyc a k ∨ w = cyc b k :=
    fun k ↦ h.exists_mid (l.left _) (l.right _) (hs k)
  choose mid hmid using hm'
  have bl : ∀ k, base (h.left (mid k)) = cyc a k := by
    intro k
    have e := base_spec (h.left (mid k))
    rcases hmid k _ (h.support_left _ e) with e' | e'
    · exact e'
    · have n : cyc b k ∉ R := h.symm.disjoint _ (l.right _)
      rw [h.left_apply, e', Set.indicator_of_notMem n, mul_zero] at e
      exact absurd rfl e
  have br : ∀ k, base (h.right (mid k)) = cyc b k := by
    intro k
    have e := base_spec (h.right (mid k))
    rcases hmid k _ (h.support_right _ e) with e' | e'
    · have n : cyc a k ∉ R' := h.disjoint _ (l.left _)
      rw [h.right_apply, e', Set.indicator_of_notMem n, mul_zero] at e
      exact absurd rfl e
    · exact e'
  -- consecutive edges of the circle
  have next : ∀ k : ℕ, Close (necklace m) (Fin.ofNat m k) (Fin.ofNat m (k + 1)) := by
    intro k
    rw [close_necklace hm]
    have e : (Fin.ofNat m (k + 1)).1 = (k % m + 1) % m := by
      change (k + 1) % m = (k % m + 1) % m
      rw [Nat.mod_add_mod]
    have e0 : (Fin.ofNat m k).1 = k % m := rfl
    have hk : k % m < m := Nat.mod_lt _ (by omega)
    by_cases c : k % m + 1 = m
    · rw [c, Nat.mod_self] at e
      exact Or.inr (Or.inr (Or.inl ⟨by omega, e⟩))
    · rw [Nat.mod_eq_of_lt (by omega)] at e
      exact Or.inr (Or.inl (Or.inl (by omega)))
  have near : ∀ k, Near (mid k).1 (mid (k + 1)).1 := by
    intro k p q hp hq
    have c := next k
    have s := (l.share _ _).1 c
    rcases hmid k p hp with rfl | rfl <;> rcases hmid (k + 1) q hq with rfl | rfl
    · exact s.2.1
    · exact l.close_ab c
    · exact (l.close_ab (c.imp Eq.symm fun k ↦ k.symm)).symm
    · exact s.2.2
  have step : ∀ k, ∃ p : Path (mid 0) (mid k),
      (κ.transport.comap h.left).hol p = walkProd κ.g (cyc a) k ∧
      (κ.transport.comap h.right).hol p = walkProd κ.g (cyc b) k := by
    intro k
    induction k with
    | zero =>
      exact ⟨Path.refl _, (κ.transport.comap h.left).hol_refl _,
        (κ.transport.comap h.right).hol_refl _⟩
    | succ k ih =>
      obtain ⟨p, p₁, p₂⟩ := ih
      have q₁ : (κ.transport.comap h.left).hol (IsCut.seamPath (near k)) =
          κ.g (cyc a k) (cyc a (k + 1)) := by
        refine (h.hol_side κ (Or.inl rfl) h.left h.left_apply (near k)).trans ?_
        rw [bl, bl]
      have q₂ : (κ.transport.comap h.right).hol (IsCut.seamPath (near k)) =
          κ.g (cyc b k) (cyc b (k + 1)) := by
        refine (h.hol_side κ (Or.inr rfl) h.right h.right_apply (near k)).trans ?_
        rw [br, br]
      refine ⟨p.trans (IsCut.seamPath (near k)), ?_, ?_⟩
      · rw [Transport.hol_trans, p₁, q₁]
        rfl
      · rw [Transport.hol_trans, p₂, q₂]
        rfl
  obtain ⟨p, p₁, p₂⟩ := step m
  have em : cyc a m = cyc a 0 ∧ cyc b m = cyc b 0 := by
    have e : Fin.ofNat m m = Fin.ofNat m 0 := Fin.ext (by
      change m % m = 0 % m
      rw [Nat.mod_self, Nat.zero_mod])
    exact ⟨congrArg a e, congrArg b e⟩
  -- close the loop
  have near₀ : Near (mid m).1 (mid 0).1 := by
    intro x y hx hy
    rcases hmid m x hx with rfl | rfl <;> rcases hmid 0 y hy with rfl | rfl
    · rw [em.1]
      exact Or.inl rfl
    · rw [em.1]
      exact Or.inr (hs 0)
    · rw [em.2]
      exact Or.inr (hs 0).symm
    · rw [em.2]
      exact Or.inl rfl
  have loop : ∃ p : Path (mid 0) (mid 0),
      (κ.transport.comap h.left).hol p = A ∧ (κ.transport.comap h.right).hol p = B := by
    refine ⟨p.trans (IsCut.seamPath near₀), ?_, ?_⟩
    · have q : (κ.transport.comap h.left).hol (IsCut.seamPath near₀) = 1 := by
        refine (h.hol_side κ (Or.inl rfl) h.left h.left_apply near₀).trans ?_
        rw [bl, bl, em.1]
        exact κ.self _
      rw [Transport.hol_trans, p₁, q, mul_one, eA]
    · have q : (κ.transport.comap h.right).hol (IsCut.seamPath near₀) = 1 := by
        refine (h.hol_side κ (Or.inr rfl) h.right h.right_apply near₀).trans ?_
        rw [br, br, em.2]
        exact κ.self _
      rw [Transport.hol_trans, p₂, q, mul_one, eB]
  obtain ⟨q, qa, qb⟩ := loop
  have : PathConnectedSpace (seamSet H R R') := ⟨⟨mid 0⟩, joined⟩
  refine ⟨h.full τ old hκ.full (mid 0) ?_, h.faithful τ old hκ.full hκ.faithful (mid 0) ?_, ?_⟩
  · intro S hS ht
    rw [bl, br, new] at ht
    exact letter_gen hb ha S hS ht
  · intro Λ _ φ x k
    have e := k q
    change φ ((κ.transport.comap h.left).hol q) * x =
      x * φ ((κ.transport.comap h.right).hol q) at e
    rw [qa, qb] at e
    rw [bl, br, new]
    refine letter_lift hb ha φ x fun z ↦ ?_
    have e' : SemiconjBy x (φ B) (φ A) := e.symm
    have e'' : x * φ B ^ z.toAdd = φ A ^ z.toAdd * x := e'.zpow_right z.toAdd
    rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow]
    exact e''.symm
  · have side : (κ.transport.comap h.right).Faithful :=
      Transport.faithful_of_power (W.faithful_comap cfaith) _ q (by rw [qb]; exact hb)
    exact h.isAsph (W.isAsph casph) hκ.asph
      (h.injective_incl τ old (HNNExtension.of_injective _) hκ.faithful)
      (InjectiveOnLoops.of_comp (g := h.retract) side.injectiveOnLoops)

end SmoothAsphericalDimFour.Aspherical

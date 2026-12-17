/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Retract
public import AsphericalHopfQuestion.Aspherical.Tower

/-!
# Asphericity along folds and cuts, and circles of any length

* `IsFold.deform`, `IsCut.deform`: a graph that folds onto another one, and the complement of the
  wall of a cut, deform to the smaller complex, and the smaller complex stays fixed.
* `IsFold.isAsph`, `IsCut.isAsph`: so asphericity carries over along a fold, and over a cut if the
  loops of the wall and of the complement inject.  `IsCut.injective_incl`: the loops of the
  complement do, if the group of the smaller graph is contained in the group of the larger one.
* `necklace_spec`: the circle with `N ≥ 4` edges is aspherical and has the fundamental group `ℤ`.
  A path folds up to a point, and the last edge closes it.  There the wall is a point.
* `Transport.faithful_of_power`: if the fundamental group is contained in `ℤ`, then a transport with
  any values is faithful as soon as one loop has a value of infinite order.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

open IsCut (seamSet)

/-! ## Folds and cuts as deformations -/

/-- The straight path from a point to itself is constant. -/
theorem straight_self {U : Type} {H : SimpleGraph U} {x y : Realization H} (h : Near x y)
    (e : y = x) (t : I) : straight h t = x := by
  refine Subtype.ext (funext fun v ↦ ?_)
  change (1 - (t : ℝ)) * x.1 v + t * y.1 v = x.1 v
  rw [e]
  ring

section Fold

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {H : SimpleGraph U}
  {G : SimpleGraph V} {ι : V → U} {r : U → V}

/-- **A fold is a deformation retraction.** -/
def IsFold.deform (h : IsFold H G ι r) : Retract (Realization H) (Realization G) where
  i := pushMap ι h.incl
  r := pushMap r h.back
  H := h.homotopy.toContinuousMap
  r_i := h.push_push
  H_zero y := (straight (h.near_push y)).source
  H_one y := (straight (h.near_push y)).target
  H_i t z := straight_self (h.near_push _) (congrArg (pushMap ι h.incl) (h.push_push z)) t

/-- A graph that folds onto an aspherical one is aspherical. -/
theorem IsFold.isAsph (h : IsFold H G ι r) (hG : IsAsph (Realization G)) :
    IsAsph (Realization H) :=
  h.deform.isAsph hG

end Fold

namespace IsCut

variable {U : Type} [Fintype U] {H K : SimpleGraph U} {R R' : Set U} (h : IsCut H K R R')

/-- **The complement of the wall deforms to the smaller complex**, and this stays fixed. -/
def deform : Retract h.wall.rest (Realization K) where
  i := h.incl
  r := h.retract
  H := h.homotopy.toContinuousMap
  r_i := h.retract_incl
  H_zero y := Subtype.ext (straight (h.near_retract y)).source
  H_one y := Subtype.ext (straight (h.near_retract y)).target
  H_i t z := Subtype.ext (straight_self (h.near_retract _)
    (congrArg (fun w ↦ (h.incl w).1) (h.retract_incl z)) t)

/-- The wall lemma for a cut. -/
theorem isAsph (hW : IsAsph (seamSet H R R')) (hK : IsAsph (Realization K))
    (h₁ : InjectiveOnLoops h.wall.incl) (h₂ : InjectiveOnLoops h.wall.after) :
    IsAsph (Realization H) :=
  asphericalOverWall _ _ h.wall hW (h.deform.isAsph hK) h₁ h₂

/-- Loops off the wall inject, if the group of the smaller graph is contained in the larger one. -/
theorem injective_incl {Γ Γ' : Type} [Group Γ] [Group Γ'] (τ : Voltage H Γ') {κ : Voltage K Γ}
    {ι : Γ →* Γ'} (ha : ∀ u v, K.Adj u v → τ.g u v = ι (κ.g u v)) (hι : Function.Injective ι)
    (hκ : κ.transport.Faithful) : InjectiveOnLoops h.wall.incl :=
  h.wall.injectiveOnLoops_incl (h.fixed_push τ ha) hι (h.deform.faithful_comap hκ)

include h in
/-- If there is one vertex on each side, then the wall is a point. -/
theorem seam_subsingleton (hR : R.Subsingleton) (hR' : R'.Subsingleton) :
    Subsingleton (seamSet H R R') := by
  have val : ∀ A : Set U, A.Subsingleton → ∀ (x : U → ℝ) (u : U), u ∈ A → mass A x = x u := by
    intro A hA x u hu
    have z : ∀ w, w ≠ u → A.indicator x w = 0 := fun w hw ↦
      Set.indicator_of_notMem (fun k ↦ hw (hA k hu)) x
    unfold mass
    rw [Fintype.sum_eq_single u z]
    exact Set.indicator_of_mem hu x
  refine ⟨fun v w ↦ Subtype.ext (Subtype.ext (funext fun u ↦ ?_))⟩
  by_cases hu : u ∈ R
  · exact (val R hR v.1.1 u hu).symm.trans
      (v.2.1.trans (w.2.1.symm.trans (val R hR w.1.1 u hu)))
  by_cases hu' : u ∈ R'
  · exact (val R' hR' v.1.1 u hu').symm.trans
      (v.2.2.trans (w.2.2.symm.trans (val R' hR' w.1.1 u hu')))
  · exact (h.seam_zero v hu hu').trans (h.seam_zero w hu hu').symm

end IsCut

/-! ## Spaces with one point, and values of infinite order -/

section Loops

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem injectiveOnLoops_of_subsingleton [Subsingleton X] (f : C(X, Y)) : InjectiveOnLoops f := by
  intro x p _
  obtain rfl : p = Path.refl x := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
  exact Path.Homotopic.refl _

/-- A map that can be followed by a faithful transport is injective on loops. -/
theorem Transport.Faithful.injectiveOnLoops {Γ : Type*} [Group Γ] {T : Transport Y Γ} {f : C(X, Y)}
    (h : (T.comap f).Faithful) : InjectiveOnLoops f :=
  fun x p hp ↦ h x p ((T.hol_congr hp).trans (T.hol_refl _))

theorem Transport.spec_of_subsingleton [Subsingleton X] (T : Transport X Unit) :
    T.Full ∧ T.Faithful := by
  constructor
  · intro x y g
    obtain rfl := Subsingleton.elim x y
    exact ⟨Path.refl _, Subsingleton.elim _ _⟩
  · intro x p _
    obtain rfl : p = Path.refl x := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
    exact Path.Homotopic.refl _

/-- **If the fundamental group is contained in `ℤ`, then a transport is faithful as soon as one loop
has a value of infinite order.** -/
theorem Transport.faithful_of_power [PathConnectedSpace X] {Γ : Type*} [Group Γ]
    {T : Transport X (Multiplicative ℤ)} (hT : T.Faithful) (S : Transport X Γ) {x₀ : X}
    (p : Path x₀ x₀) (hp : Function.Injective (zpowersHom Γ (S.hol p))) : S.Faithful := by
  -- the pairs of values of a loop at `x₀`
  let D : Subgroup (Multiplicative ℤ × Γ) :=
    { carrier := {c | ∃ q : Path x₀ x₀, T.hol q = c.1 ∧ S.hol q = c.2}
      mul_mem' := by
        rintro c d ⟨q, a, b⟩ ⟨q', a', b'⟩
        exact ⟨q.trans q', (T.hol_trans q q').trans (congrArg₂ (· * ·) a a'),
          (S.hol_trans q q').trans (congrArg₂ (· * ·) b b')⟩
      one_mem' := ⟨Path.refl _, T.hol_refl _, S.hol_refl _⟩
      inv_mem' := by
        rintro c ⟨q, a, b⟩
        exact ⟨q.symm, (T.hol_symm q).trans (congrArg Inv.inv a),
          (S.hol_symm q).trans (congrArg Inv.inv b)⟩ }
  intro x q hq
  obtain ⟨c⟩ := PathConnectedSpace.joined x₀ x
  have m₁ : (T.hol p, S.hol p) ∈ D := ⟨p, rfl, rfl⟩
  have m₂ : (T.hol q, (1 : Γ)) ∈ D := by
    refine ⟨(c.trans q).trans c.symm, ?_, ?_⟩
    · change T.hol ((c.trans q).trans c.symm) = T.hol q
      rw [T.hol_trans, T.hol_trans, T.hol_symm, mul_right_comm, mul_inv_cancel, one_mul]
    · change S.hol ((c.trans q).trans c.symm) = 1
      rw [S.hol_trans, S.hol_trans, S.hol_symm, hq, mul_one, mul_inv_cancel]
  -- the two loops have a common power
  obtain ⟨r, a, b⟩ : ∃ r : Path x₀ x₀, T.hol r = 1 ∧ S.hol r = S.hol p ^ (T.hol q).toAdd := by
    obtain ⟨r, a, b⟩ := D.mul_mem (D.zpow_mem m₁ (T.hol q).toAdd)
      (D.zpow_mem m₂ (-(T.hol p).toAdd))
    refine ⟨r, a.trans ?_, b.trans ?_⟩
    · change T.hol p ^ (T.hol q).toAdd * T.hol q ^ (-(T.hol p).toAdd) = 1
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_mul, toAdd_zpow, toAdd_zpow, toAdd_one, smul_eq_mul, smul_eq_mul]
      ring
    · change S.hol p ^ (T.hol q).toAdd * 1 ^ (-(T.hol p).toAdd) = _
      rw [one_zpow, mul_one]
  have e : S.hol p ^ (T.hol q).toAdd = 1 :=
    b.symm.trans ((S.hol_congr (hT x₀ r a)).trans (S.hol_refl x₀))
  exact hT x q (hp ((zpowersHom_apply _ _ _).trans (e.trans (map_one _).symm)))

end Loops

/-! ## Paths -/

/-- The trivial elements on the edges. -/
def oneVoltage {V : Type} (G : SimpleGraph V) (Γ : Type) [Group Γ] : Voltage G Γ where
  g _ _ := 1
  self _ := rfl
  symm _ _ _ := inv_one.symm
  tri _ _ _ _ _ _ := one_mul 1

/-- The path with `N` vertices. -/
def chain (N : ℕ) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v ↦ u.1 + 1 = v.1

theorem chain_adj {N : ℕ} {u v : Fin N} :
    (chain N).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  rw [chain, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  omega

theorem close_chain {N : ℕ} {u v : Fin N} :
    Close (chain N) u v ↔ u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 :=
  or_congr Fin.ext_iff chain_adj

/-- A path folds onto the path without the last vertex. -/
theorem chain_isFold (N : ℕ) : IsFold (chain (N + 2)) (chain (N + 1)) Fin.castSucc
    (fun u ↦ ⟨min u.1 N, by omega⟩) where
  retract v := by
    refine Fin.ext ?_
    change min v.1 N = v.1
    omega
  incl _ _ h := by
    have k := close_chain.1 h
    exact close_chain.2 k
  back u v h := by
    have k := close_chain.1 h
    refine close_chain.2 ?_
    change min u.1 N = min v.1 N ∨ min u.1 N + 1 = min v.1 N ∨ min v.1 N + 1 = min u.1 N
    omega
  near u v h := by
    have k := close_chain.1 h
    refine close_chain.2 ?_
    change u.1 = min v.1 N ∨ u.1 + 1 = min v.1 N ∨ min v.1 N + 1 = u.1
    omega

theorem chain_one : Subsingleton (Realization (chain 1)) := by
  have e : ∀ (x : Realization (chain 1)) (u : Fin 1), x.1 u = 1 := fun x u ↦ by
    rw [Subsingleton.elim u default]
    exact (Fintype.sum_unique x.1).symm.trans (sum_eq_one x.2)
  exact ⟨fun x y ↦ Subtype.ext (funext fun u ↦ (e x u).trans (e y u).symm)⟩

/-- A path is aspherical, and all its loops contract. -/
theorem chain_spec (N : ℕ) : (oneVoltage (chain (N + 1)) Unit).transport.Full ∧
    (oneVoltage (chain (N + 1)) Unit).transport.Faithful ∧
      IsAsph (Realization (chain (N + 1))) := by
  induction N with
  | zero =>
    have : Subsingleton (Realization (chain (0 + 1))) := chain_one
    have h := (oneVoltage (chain (0 + 1)) Unit).transport.spec_of_subsingleton
    exact ⟨h.1, h.2, isAsph_of_subsingleton _⟩
  | succ N ih =>
    exact ⟨(chain_isFold N).full ih.1, (chain_isFold N).faithful ih.1 ih.2.1,
      (chain_isFold N).isAsph ih.2.2⟩

/-! ## Circles -/

/-- The step from the last vertex to the first one. -/
def lastStep (N : ℕ) (u v : Fin N) : Prop := u.1 + 1 = N ∧ v.1 = 0

/-- The circle with `N` vertices. -/
def necklace (N : ℕ) : SimpleGraph (Fin N) := sew (chain N) (lastStep N)

variable {N : ℕ}

/-- The last edge gets the generator of `ℤ`. -/
def necklaceSeam (hN : 4 ≤ N) : Seam (oneVoltage (chain N) (Multiplicative ℤ)) (lastStep N)
    {u | u.1 + 1 = N} {u | u.1 = 0} where
  e _ _ := Multiplicative.ofAdd 1
  left _ _ h := h.1
  right _ _ h := h.2
  disjoint u h h' := by
    have a : u.1 + 1 = N := h
    have b : u.1 = 0 := h'
    omega
  apart u v h h' k := by
    have a : u.1 + 1 = N := h
    have b : v.1 = 0 := h'
    have c := chain_adj.1 k
    omega
  leftSide _ _ _ _ _ _ := one_mul _
  rightSide _ _ _ _ _ _ := mul_one _
  full u v w h k k' := by
    obtain ⟨a, b⟩ := h
    have c := chain_adj.1 k
    have d := chain_adj.1 k'
    omega

theorem necklace_adj (hN : 4 ≤ N) {u v : Fin N} : (necklace N).Adj u v ↔
    (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨ (u.1 + 1 = N ∧ v.1 = 0) ∨ (v.1 + 1 = N ∧ u.1 = 0) :=
  (necklaceSeam hN).adj_iff.trans (or_congr chain_adj Iff.rfl)

theorem close_necklace (hN : 4 ≤ N) {u v : Fin N} : Close (necklace N) u v ↔
    u.1 = v.1 ∨ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
      (u.1 + 1 = N ∧ v.1 = 0) ∨ (v.1 + 1 = N ∧ u.1 = 0) :=
  or_congr Fin.ext_iff (necklace_adj hN)

/-- The elements on the edges of the circle. -/
def necklaceVoltage (hN : 4 ≤ N) : Voltage (necklace N) (Multiplicative ℤ) :=
  (necklaceSeam hN).sew

/-- **A circle is aspherical and has the fundamental group `ℤ`.** -/
theorem necklace_spec (hN : 4 ≤ N) : (necklaceVoltage hN).transport.Full ∧
    (necklaceVoltage hN).transport.Faithful ∧ IsAsph (Realization (necklace N)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c₁, c₂, c₃⟩ := chain_spec M
  have hc := (necklaceSeam hN).isCut
  have hs : Subsingleton (seamSet (sew (chain (M + 1)) (lastStep (M + 1)))
      {u | u.1 + 1 = M + 1} {u | u.1 = 0}) := by
    refine hc.seam_subsingleton (fun u hu v hv ↦ Fin.ext ?_) fun u hu v hv ↦ Fin.ext ?_
    · exact Nat.succ.inj ((show u.1 + 1 = M + 1 from hu).trans (show v.1 + 1 = M + 1 from hv).symm)
    · exact (show u.1 = 0 from hu).trans (show v.1 = 0 from hv).symm
  obtain ⟨v₀, -⟩ := hc.exists_mid (u := Fin.last M) (u' := 0) rfl rfl
    ((necklaceSeam hN).adj_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have : PathConnectedSpace (seamSet (sew (chain (M + 1)) (lastStep (M + 1)))
      {u | u.1 + 1 = M + 1} {u | u.1 = 0}) :=
    ⟨⟨v₀⟩, fun v w ↦ (Subsingleton.elim v w) ▸ Joined.refl v⟩
  have old : ∀ u v, (chain (M + 1)).Adj u v → (necklaceVoltage hN).g u v =
      (1 : Unit →* Multiplicative ℤ) ((oneVoltage (chain (M + 1)) Unit).g u v) :=
    fun u v k ↦ (necklaceSeam hN).val_old k
  have l := base_spec (hc.left v₀)
  have r := base_spec (hc.right v₀)
  rw [hc.left_apply] at l
  rw [hc.right_apply] at r
  have l' : base (hc.left v₀) ∈ {u : Fin (M + 1) | u.1 + 1 = M + 1} :=
    Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul l)
  have r' : base (hc.right v₀) ∈ {u : Fin (M + 1) | u.1 = 0} :=
    Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul r)
  have cross : (necklaceVoltage hN).g (base (hc.left v₀)) (base (hc.right v₀)) =
      Multiplicative.ofAdd 1 := (necklaceSeam hN).val_new ⟨l', r'⟩
  refine ⟨?_, ?_, ?_⟩
  · refine hc.full _ old c₁ v₀ fun S _ h ↦ eq_top_iff.2 fun x _ ↦ ?_
    rw [cross] at h
    have e := S.zpow_mem h x.toAdd
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at e
    exact e
  · refine hc.faithful _ old c₁ c₂ v₀ fun Λ _ f s _ ↦
      ⟨zpowersHom Λ s, MonoidHom.ext fun x ↦ ?_, ?_⟩
    · rw [show x = 1 from rfl, map_one, map_one]
    · rw [cross, zpowersHom_one]
  · exact hc.isAsph (isAsph_of_subsingleton _) c₃
      (hc.injective_incl (necklaceVoltage hN) old (fun _ _ _ ↦ Subsingleton.elim _ _) c₂)
      (injectiveOnLoops_of_subsingleton _)

end

end AsphericalHopfQuestion.Aspherical

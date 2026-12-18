import GroupApproximation.Ising.GroupsOfWalls
import GroupApproximation.Ising.Frame.Laws

/-!
# The frame: the law of a flat interface, and what is proved about it

The boundary condition is flat of level `0`: minus at the heights below `0`, plus from `0` on.  The
sites are those of `ℤ^(k+1)`, the coordinate `x 0` is the height, and the *base* `ℤ^k` consists of
the other coordinates.  An interface is a finite set `U` of sites, those at which it differs from
the ground state.

## The laws

* `cylinder Q p q`: the sites over the base `Q` at the heights from `-p` to `q - 1`.  The *long*
  cylinder is `cylinder Q H H`, with `H` at least a fixed multiple of `L ^ k`.
* `mem_cylinder`, `card_cylinder_le`, `escapes_cylinder`: the sites of a cylinder, their number, and
  that from each site outside a vertical line leads away from the level and stays outside.
* In the long cylinder and in a smaller region `D` the interface has the law `massOf β (ground k)`.
* `surfaceWeight`: nearly the same law in the long cylinder, written with the clusters of contours
  that touch the interface.  Clusters with more than `H / 4` plaquettes are left out.  So the weight
  does not see the ends of the cylinder, and it does not change when parts are shifted vertically.
* `capped`: the interfaces in which each group of walls has excess at most `M`.  This is a condition
  on each single group and not on their sum, so groups can be added and removed freely.

## The statements

* `MassForm`, `Heights`: the two laws agree, and the interface seldom goes far.
* `Removal`, `Influence`, `GroupsRelax`: groups can be removed, hardly influence each other, relax.
* `SlabRemoval`: the change of the weight when a group of any size is removed.
* `RareGroups`: given groups are seldom all present.
* `TrueLaw`: from the long cylinder to a region in which far spins are frozen.
* `SurfaceRelaxes`: the conditional mean of a function of the spins, given the interface.
-/

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours Bubbles

variable {k : ℕ}

/-! ## 1. Sites, interfaces, columns -/

/-- The flat ground state of level `0`: minus, which is `1`, at the heights below `0`. -/
def ground (k : ℕ) (x : Site (k + 1)) : ZMod 2 :=
  if x 0 < 0 then 1 else 0

/-- The sites over `Q` at the heights `-p, …, q - 1`. -/
noncomputable def cylinder (Q : Finset (Site k)) (p q : ℕ) : Finset (Site (k + 1)) :=
  (Finset.Ico (-(p : ℤ)) (q : ℤ) ×ˢ Q).image fun y ↦ (Fin.cons y.1 y.2 : Site (k + 1))

theorem mem_cylinder {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ (Fin.tail x : Site k) ∈ Q := by
  unfold cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := Finset.mem_product.1 hy
    exact ⟨Finset.mem_Ico.1 h.1, h.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨(x 0, Fin.tail x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h, h'⟩,
      Fin.cons_self_tail x⟩

theorem card_cylinder_le (Q : Finset (Site k)) (p q : ℕ) :
    (cylinder Q p q).card ≤ (p + q) * Q.card := by
  unfold cylinder
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Ico]
  refine Nat.mul_le_mul_right _ ?_
  omega

/-- From each site outside a cylinder the vertical line that leads away from the level stays outside
the cylinder, and the ground state does not change on it. -/
theorem escapes_cylinder (Q : Finset (Site k)) (p q : ℕ) :
    Escapes (ground k) (cylinder Q p q) := by
  intro x hx
  refine ⟨0, ?_⟩
  have ht : ∀ n : ℤ, (Fin.tail (x + (Pi.single 0 n : Site (k + 1))) : Site k) = Fin.tail x := by
    intro n
    funext i
    exact add_single_ne x (Fin.succ_ne_zero i) n
  rcases lt_or_ge (x 0) 0 with h | h
  · right
    intro n
    have e := add_single_same x 0 (-(n : ℤ))
    constructor
    · intro hy
      have h' := mem_cylinder.1 hy
      rw [e, ht] at h'
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h'
      exact hx (mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩)
    · have h₁ : x 0 + -(n : ℤ) < 0 := by omega
      unfold ground
      rw [e, if_pos h₁, if_pos h]
  · left
    intro n
    have e := add_single_same x 0 (n : ℤ)
    constructor
    · intro hy
      have h' := mem_cylinder.1 hy
      rw [e, ht] at h'
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h'
      exact hx (mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩)
    · have h₁ : ¬ x 0 + (n : ℤ) < 0 := by omega
      have h₂ : ¬ x 0 < 0 := by omega
      unfold ground
      rw [e, if_neg h₁, if_neg h₂]

open scoped Classical in
/-- The interfaces in `Λ`: the configurations without bubbles. -/
noncomputable def flatInterfaces (Λ : Finset (Site (k + 1))) : Finset (Finset (Site (k + 1))) :=
  Λ.powerset.filter fun U ↦ NoBubble (bd (spins (ground k) U))

/-- The interface stays at distance at most `r` from the level.  The site at the height `z` lies
between the levels `z` and `z + 1`, so the condition is symmetric: `z` may be replaced by
`-1 - z`. -/
def InSlab (r : ℝ) (U : Finset (Site (k + 1))) : Prop :=
  ∀ x ∈ U, -r ≤ ((x 0 : ℤ) : ℝ) ∧ ((x 0 : ℤ) : ℝ) + 1 ≤ r

/-- The columns of an interface, as in `Ising/Walls/Defs`. -/
def columns (U : Finset (Site (k + 1))) : Walls.Cell k → Walls.Col :=
  fun u z ↦ ((ZMod.val (spins (ground k) U (Fin.cons z u : Site (k + 1))) : ℕ) : ℤ)

open scoped Classical in
/-- The sites at which the columns `a` differ from the ground state.  This is the inverse of
`columns`.  If there are infinitely many, the value is `∅`, which has no meaning. -/
noncomputable def changed (a : Walls.Cell k → Walls.Col) : Finset (Site (k + 1)) :=
  if h : {x : Site (k + 1) | a (Fin.tail x) (x 0) ≠ Walls.flat 0 (x 0)}.Finite then
    h.toFinset else ∅

/-! ## 2. Groups of walls -/

/-- The standard walls of an interface. -/
noncomputable def wallsOf (U : Finset (Site (k + 1))) : Finset (Walls.Cell k → Walls.Col) :=
  Walls.family (columns U)

open scoped Classical in
/-- The groups of walls of an interface. -/
noncomputable def groupsOf (U : Finset (Site (k + 1))) :
    Finset (Finset (Walls.Cell k → Walls.Col)) :=
  (wallsOf U).powerset.filter fun G ↦ Groups.IsGroup Groups.plaqs (Groups.root k) (wallsOf U) G

/-- The number of plaquettes by which the group raises the energy. -/
noncomputable def groupExcess (G : Finset (Walls.Cell k → Walls.Col)) : ℤ :=
  ∑ b ∈ G, Walls.excess b

open scoped Classical in
/-- The interface without the walls in `G`. -/
noncomputable def remove (U : Finset (Site (k + 1))) (G : Finset (Walls.Cell k → Walls.Col)) :
    Finset (Site (k + 1)) :=
  changed (Groups.conf (wallsOf U \ G))

open scoped Classical in
/-- The interfaces in which each group has excess at most `M`. -/
noncomputable def capped (M : ℕ) (Λ : Finset (Site (k + 1))) : Finset (Finset (Site (k + 1))) :=
  (flatInterfaces Λ).filter fun U ↦ ∀ G ∈ groupsOf U, groupExcess G ≤ M

/-! ## 3. The weight of an interface -/

/-- The number of plaquettes of the interface minus that of the flat one. -/
def gain (Λ U : Finset (Site (k + 1))) : ℤ :=
  (cost (ground k) Λ U : ℤ) - cost (ground k) Λ ∅

open scoped Classical in
/-- The sum of the cluster weights over the clusters of contours in `Λ` that touch the interface and
have at most `n` plaquettes. -/
noncomputable def clusterSum (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ (∑ Γ ∈ K, Γ.card) ≤ n ∧
      ∃ Γ ∈ K, ¬ Far (bd (spins (ground k) U)) Γ),
    PolymerGas.cluster Touch (fun Γ : Finset (Bond (k + 1)) ↦ Real.exp (-β * Γ.card)) K

/-- The energy of an interface together with the influence of the contours around it. -/
noncomputable def surfaceEnergy (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  β * gain Λ U + clusterSum β Λ n U

/-- The weight of an interface in the long cylinder over `Q`. -/
noncomputable def surfaceWeight (β : ℝ) (Q : Finset (Site k)) (H : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  Real.exp (-surfaceEnergy β (cylinder Q H H) (H / 4) U)

/-- Two cells outside `Q` with a common face. -/
def OutStep (Q : Finset (Site k)) (p q : Walls.Cell k) : Prop :=
  p ∉ Q ∧ q ∉ Q ∧ ∃ i, q = p + Walls.dir i ∨ p = q + Walls.dir i

/-- The sizes: a base in the box of side `L`, a long cylinder, and a cap `M` such that the
interfaces in `capped M` stay away from its ends.  From each cell outside the base a line leads to
infinity outside the base, so there are no holes (`Sizes.connected`).  With a hole, two groups
around it could cancel each other over the hole, and one of them could not be removed alone. -/
structure Sizes (k L H M : ℕ) (Q : Finset (Site k)) : Prop where
  base : Q ⊆ cube k L
  outside : Escapes (0 : Site k → ZMod 2) Q
  side : 1 ≤ L
  cap : 1 ≤ M
  long : L ^ k ≤ H
  room : 8 * L * M ≤ H

theorem OutStep.symm {Q : Finset (Site k)} {p q : Walls.Cell k} (h : OutStep Q p q) :
    OutStep Q q p :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ h' ↦ h'.symm⟩

/-- On a line outside `Q` each cell can be reached from each other one. -/
theorem outStep_line {Q : Finset (Site k)} (x : Walls.Cell k) (j : Fin k)
    (h : ∀ t : ℤ, Function.update x j t ∉ Q) (s t : ℤ) :
    Relation.ReflTransGen (OutStep Q) (Function.update x j s) (Function.update x j t) := by
  have hstep : ∀ u : ℤ, OutStep Q (Function.update x j u) (Function.update x j (u + 1)) := by
    intro u
    refine ⟨h u, h (u + 1), j, Or.inl ?_⟩
    funext i
    by_cases hi : i = j
    · rw [hi]
      simp [Walls.dir]
    · simp [Walls.dir, hi]
  have key : ∀ (n : ℕ) (u v : ℤ), v = u + n → Relation.ReflTransGen (OutStep Q)
      (Function.update x j u) (Function.update x j v) := by
    intro n u
    induction n with
    | zero =>
      intro v hv
      have e : v = u := by omega
      subst e
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro v hv
      have e : v = u + n + 1 := by omega
      rw [e]
      exact (ih _ rfl).tail (hstep (u + n))
  rcases le_total s t with hst | hst
  · exact key (t - s).toNat s t (by omega)
  · exact Groups.gen_symm (key (s - t).toNat t s (by omega)) fun _ _ h' ↦ OutStep.symm h'

theorem mem_cube {L : ℕ} {x : Site k} : x ∈ cube k L ↔ ∀ i, 1 ≤ x i ∧ x i ≤ (L : ℤ) := by
  unfold cube
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

theorem notMem_cube {L : ℕ} {x : Site k} {i : Fin k} (h : x i < 1 ∨ (L : ℤ) < x i) :
    x ∉ cube k L := by
  intro hx
  have h' := mem_cube.1 hx i
  omega

/-- From each cell outside the box a path outside the box leads to the cell `0`: first all
coordinates but one are changed to `0`, then the last one. -/
theorem cube_outside (hk : 2 ≤ k) {L : ℕ} {x : Walls.Cell k} (hx : x ∉ cube k L) :
    Relation.ReflTransGen (OutStep (cube k L)) x 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i < 1 ∨ (L : ℤ) < x i := by
    by_contra hcon
    refine hx (mem_cube.2 fun i ↦ ?_)
    by_contra h
    exact hcon ⟨i, by omega⟩
  have h₁ : ∀ S : Finset (Fin k), i ∉ S → Relation.ReflTransGen (OutStep (cube k L)) x
      (fun j ↦ if j ∈ S then 0 else x j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have e : (fun j ↦ if j ∈ (∅ : Finset (Fin k)) then 0 else x j) = x :=
        funext fun j ↦ if_neg (Finset.notMem_empty j)
      exact (congrArg (Relation.ReflTransGen (OutStep (cube k L)) x) e).mpr
        Relation.ReflTransGen.refl
    | insert a S ha ih =>
      intro hiS
      have hia : i ≠ a := by
        intro h
        rw [h] at hiS
        exact hiS (Finset.mem_insert_self a S)
      have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_insert_of_mem h)
      obtain ⟨y, hy⟩ : ∃ y : Walls.Cell k, y = fun j ↦ if j ∈ S then 0 else x j := ⟨_, rfl⟩
      have hyi : y i = x i := (congrFun hy i).trans (if_neg hiS')
      have h₂ : Relation.ReflTransGen (OutStep (cube k L)) x y :=
        (congrArg (Relation.ReflTransGen (OutStep (cube k L)) x) hy).mpr (ih hiS')
      have hout : ∀ t : ℤ, Function.update y a t ∉ cube k L := by
        intro t
        refine notMem_cube (i := i) ?_
        rw [Function.update_of_ne hia, hyi]
        exact hi
      have h₃ := outStep_line y a hout (y a) 0
      rw [Function.update_eq_self] at h₃
      have e : (fun j ↦ if j ∈ insert a S then 0 else x j) = Function.update y a 0 := by
        funext j
        by_cases hj : j = a
        · rw [hj, Function.update_self, if_pos (Finset.mem_insert_self a S)]
        · have hyj : y j = if j ∈ S then 0 else x j := congrFun hy j
          rw [Function.update_of_ne hj, hyj]
          exact if_congr (Finset.mem_insert.trans (or_iff_right hj)) rfl rfl
      exact (congrArg (Relation.ReflTransGen (OutStep (cube k L)) x) e).mpr (h₂.trans h₃)
  have e₁ : (fun j ↦ if j ∈ Finset.univ.erase i then 0 else x j) =
      Function.update (0 : Walls.Cell k) i (x i) := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self, if_neg (Finset.notMem_erase i _)]
    · exact (if_pos (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).trans
        (Function.update_of_ne hj (x i) (0 : Walls.Cell k)).symm
  have h₂ := (congrArg (Relation.ReflTransGen (OutStep (cube k L)) x) e₁).mp
    (h₁ (Finset.univ.erase i) (Finset.notMem_erase i _))
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨j, hj⟩ := exists_ne i
  have hout : ∀ t : ℤ, Function.update (0 : Walls.Cell k) i t ∉ cube k L := by
    intro t
    refine notMem_cube (i := j) (Or.inl ?_)
    rw [Function.update_of_ne hj]
    exact zero_lt_one
  have e₂ : Function.update (0 : Walls.Cell k) i 0 = 0 :=
    Function.update_eq_self i (0 : Walls.Cell k)
  exact h₂.trans ((congrArg (Relation.ReflTransGen (OutStep (cube k L))
    (Function.update (0 : Walls.Cell k) i (x i))) e₂).mp
      (outStep_line (0 : Walls.Cell k) i hout (x i) 0))

/-- A path outside `Q` in one direction. -/
theorem outStep_path {Q : Finset (Site k)} (i : Fin k) {p : ℕ → Walls.Cell k} (hp : ∀ n, p n ∉ Q)
    (h : ∀ n, p (n + 1) = p n + Walls.dir i ∨ p n = p (n + 1) + Walls.dir i) (n : ℕ) :
    Relation.ReflTransGen (OutStep Q) (p 0) (p n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨hp n, hp (n + 1), i, h n⟩

/-- **The complement of the base is connected** through common faces.  This is the form in which
`Ising/Walls/Energy` asks for it. -/
theorem Sizes.connected (hk : 2 ≤ k) {L H M : ℕ} {Q : Finset (Site k)} (hS : Sizes k L H M Q) :
    ∀ x, x ∉ Q → ∀ y, y ∉ Q → Relation.ReflTransGen (OutStep Q) x y := by
  have hout : ∀ z : Walls.Cell k, z ∉ cube k L → Relation.ReflTransGen (OutStep Q) z 0 :=
    fun z hz ↦ Groups.gen_mono (cube_outside hk hz) fun _ _ h ↦
      ⟨fun h' ↦ h.1 (hS.base h'), fun h' ↦ h.2.1 (hS.base h'), h.2.2⟩
  have key : ∀ x : Walls.Cell k, x ∉ Q → Relation.ReflTransGen (OutStep Q) x 0 := by
    intro x hx
    obtain ⟨i, h | h⟩ := hS.outside x hx
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, (L : ℤ) < x i + (N : ℤ) := ⟨((L : ℤ) - x i + 1).toNat, by omega⟩
      have h₀ : x + (Pi.single i ((0 : ℕ) : ℤ) : Site k) = x := by
        rw [Nat.cast_zero, Pi.single_zero, add_zero]
      have hs : ∀ n : ℕ, x + (Pi.single i ((n + 1 : ℕ) : ℤ) : Site k) =
          x + (Pi.single i (n : ℤ) : Site k) + Walls.dir i := by
        intro n
        have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        rw [add_assoc, Walls.dir, ← Pi.single_add, ← e]
      have h₁ := outStep_path (Q := Q) i (p := fun n : ℕ ↦ x + (Pi.single i (n : ℤ) : Site k))
        (fun n ↦ (h n).1) (fun n ↦ Or.inl (hs n)) N
      have h₂ : x + (Pi.single i (N : ℤ) : Site k) ∉ cube k L := by
        refine notMem_cube (i := i) (Or.inr ?_)
        rw [add_single_same]
        exact hN
      exact (congrArg (fun z ↦ Relation.ReflTransGen (OutStep Q) z 0) h₀).mp
        (h₁.trans (hout _ h₂))
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, x i + -(N : ℤ) < 1 := ⟨(x i).toNat, by omega⟩
      have h₀ : x + (Pi.single i (-((0 : ℕ) : ℤ)) : Site k) = x := by
        rw [Nat.cast_zero, neg_zero, Pi.single_zero, add_zero]
      have hs : ∀ n : ℕ, x + (Pi.single i (-(n : ℤ)) : Site k) =
          x + (Pi.single i (-((n + 1 : ℕ) : ℤ)) : Site k) + Walls.dir i := by
        intro n
        have e : -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 := by omega
        rw [add_assoc, Walls.dir, ← Pi.single_add, ← e]
      have h₁ := outStep_path (Q := Q) i (p := fun n : ℕ ↦ x + (Pi.single i (-(n : ℤ)) : Site k))
        (fun n ↦ (h n).1) (fun n ↦ Or.inr (hs n)) N
      have h₂ : x + (Pi.single i (-(N : ℤ)) : Site k) ∉ cube k L := by
        refine notMem_cube (i := i) (Or.inl ?_)
        rw [add_single_same]
        exact hN
      exact (congrArg (fun z ↦ Relation.ReflTransGen (OutStep Q) z 0) h₀).mp
        (h₁.trans (hout _ h₂))
  exact fun x hx y hy ↦ (key x hx).trans (Groups.gen_symm (key y hy) fun _ _ h ↦ OutStep.symm h)

/-- The sizes that are used for the plane: the base is the whole box. -/
theorem sizes_cube {L : ℕ} (hL : 1 ≤ L) : Sizes 2 L (8 * L ^ 2) L (cube 2 L) where
  base := Finset.Subset.refl _
  outside := escapes_box (0 : ZMod 2) 1 (L : ℤ)
  side := hL
  cap := hL
  long := by linarith [Nat.zero_le (L ^ 2)]
  room := le_of_eq (by ring)

/-! ## 4. B6: the groups -/

/-- **The two laws agree** up to a constant factor and a very small error. -/
def MassForm (k : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∃ A : ℝ, 0 < A ∧ ∀ U ∈ flatInterfaces (cylinder Q H H), InSlab ((H : ℝ) / 2 + 1) U →
      A * surfaceWeight β Q H U * Real.exp (-Real.exp (-(β * H / 8))) ≤
          massOf β (ground k) (cylinder Q H H) U ∧
        massOf β (ground k) (cylinder Q H H) U ≤
          A * surfaceWeight β Q H U * Real.exp (Real.exp (-(β * H / 8)))

/-- **The interface seldom goes far from its level, and seldom has a large group.**  The bounds do
not grow with the height `H` of the cylinder. -/
def Heights (k : ℕ) : Prop :=
  ∃ c β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    (∀ r : ℝ, 2 ≤ r →
      chance (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
          (fun U ↦ ¬ InSlab r U) ≤
        c * L ^ k * Real.exp (-((β - c) * (r - 1))) + Real.exp (-(β * H / 8))) ∧
      chance (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
          (fun U ↦ U ∉ capped M (cylinder Q H H)) ≤
        c * L ^ k * Real.exp (-((β - c) * M)) + Real.exp (-(β * H / 8))

/-- **Removing a group.**  The other groups stay as they are, and the weight changes by nearly
`exp (-β * m)`, where `m` is the excess of the group. -/
def Removal (k : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ U ∈ capped M (cylinder Q H H), InSlab ((H : ℝ) / 2 + 1) U ∧ ∀ G ∈ groupsOf U,
      1 ≤ groupExcess G ∧ remove U G ∈ capped M (cylinder Q H H) ∧
        (∀ G', G' ∈ groupsOf (remove U G) ↔ G' ∈ groupsOf U ∧ G' ≠ G) ∧
        Real.exp (-((β + 1) * groupExcess G)) * surfaceWeight β Q H (remove U G) ≤
          surfaceWeight β Q H U ∧
        surfaceWeight β Q H U ≤
          Real.exp (-((β - 1) * groupExcess G)) * surfaceWeight β Q H (remove U G)

/-- **Removing a group of any size.**  The weight changes as in `Removal`.  Here the groups need not
have excess at most `M`; instead the interface has to stay away from the ends of the cylinder, with
the group and without it.  `Heights` needs this for the groups with a larger excess. -/
def SlabRemoval (k : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ U ∈ flatInterfaces (cylinder Q H H), ∀ G ∈ groupsOf U,
      InSlab ((H : ℝ) / 2 + 1) U → InSlab ((H : ℝ) / 2 + 1) (remove U G) →
        Real.exp (-((β + 1) * groupExcess G)) * surfaceWeight β Q H (remove U G) ≤
          surfaceWeight β Q H U ∧
        surfaceWeight β Q H U ≤
          Real.exp (-((β - 1) * groupExcess G)) * surfaceWeight β Q H (remove U G)

/-- The sum of `exp (-(α * dist u u'))` over the cells `u` near `G` and `u'` near `G'`. -/
noncomputable def nearness (α : ℝ) (G G' : Finset (Walls.Cell k → Walls.Col)) : ℝ :=
  ∑ᶠ u : Site k, ∑ᶠ u' : Site k,
    if Groups.load Groups.plaqs G u ≠ 0 ∧ Groups.load Groups.plaqs G' u' ≠ 0 then
      Real.exp (-(α * dist u u')) else 0

open scoped Classical in
/-- **Two groups hardly influence each other.**  Without influence the left side would be zero. -/
def Influence (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ U ∈ capped M (cylinder Q H H), ∀ G ∈ groupsOf U, ∀ G' ∈ groupsOf U, G ≠ G' →
      |surfaceEnergy β (cylinder Q H H) (H / 4) U -
          surfaceEnergy β (cylinder Q H H) (H / 4) (remove U G) -
          surfaceEnergy β (cylinder Q H H) (H / 4) (remove U G') +
          surfaceEnergy β (cylinder Q H H) (H / 4) (remove U (G ∪ G'))| ≤
        nearness (β / c) G G'

/-- **The groups relax**, one at a time.  The constant `2` does not depend on the base. -/
def GroupsRelax (k : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ g : Finset (Site (k + 1)) → ℝ,
      vari (capped M (cylinder Q H H)) (surfaceWeight β Q H) g ≤
        2 * avg (capped M (cylinder Q H H)) (surfaceWeight β Q H)
          fun U ↦ ∑ G ∈ groupsOf U, (g U - g (remove U G)) ^ 2

/-- **Groups are rare.**  The probability that all groups in `T` are present is at most the product
of `exp (-(β - 1) * m)`, where `m` is the excess of a group.  This is the hypothesis `IsRare` of
`Ising/Typical`, where it is shown that the interface is rarely not typical. -/
def RareGroups (k : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ T : Finset (Finset (Walls.Cell k → Walls.Col)),
      chance (capped M (cylinder Q H H)) (surfaceWeight β Q H) (fun U ↦ T ⊆ groupsOf U) ≤
        ∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G))

/-! ## 5. B7: the true law -/

/-- `D` is a region of the cylinder in which only spins at distance at least `R` from the level are
frozen, and each frozen spin is joined to the outside by a line of equal frozen spins. -/
structure IsRegion (Q : Finset (Site k)) (H : ℕ) (R : ℝ) (D : Finset (Site (k + 1))) : Prop where
  inside : D ⊆ cylinder Q H H
  free : ∀ x ∈ cylinder Q H H, -R ≤ ((x 0 : ℤ) : ℝ) → ((x 0 : ℤ) : ℝ) + 1 ≤ R → x ∈ D
  escapes : Escapes (ground k) D

open scoped Classical in
/-- `g U` if the interface stays within `r` of its level, and the value at the flat interface
otherwise. -/
noncomputable def cutOff (r : ℝ) (g : Finset (Site (k + 1)) → ℝ) (U : Finset (Site (k + 1))) : ℝ :=
  if InSlab r U then g U else g ∅

/-- **From the long cylinder to the true law.**  In the long cylinder the interface leaves the slab
of height `r` with probability at most `δ`; this is the hypothesis, and `Heights` provides it.  If
the spins at distance at least `4 * r` from the level are frozen, then
(1) the interface seldom leaves the slab of height `2 * r`;
(2) in this slab the two laws differ by a factor of at most `2`;
(3) so a variance under the true law is bounded by one in the long cylinder. -/
def TrueLaw (k : ℕ) : Prop :=
  ∃ c β₀ : ℝ, ∀ β ≥ β₀, ∀ (Q : Finset (Site k)) (H : ℕ) (r δ δ' : ℝ) (D : Finset (Site (k + 1))),
    2 ≤ r → IsRegion Q H (4 * r) D →
    chance (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
      (fun U ↦ ¬ InSlab r U) ≤ δ →
    δ' = c * (δ + Q.card * Real.exp (-((β - c) * r / 2))) → δ' ≤ 1 →
      chance (flatInterfaces D) (massOf β (ground k) D) (fun U ↦ ¬ InSlab (2 * r) U) ≤ δ' ∧
      (∀ U ∈ flatInterfaces D, InSlab (2 * r) U →
        massOf β (ground k) (cylinder Q H H) U ≤ 2 * massOf β (ground k) D U ∧
          massOf β (ground k) D U ≤ 2 * massOf β (ground k) (cylinder Q H H) U) ∧
      ∀ (g : Finset (Site (k + 1)) → ℝ) (a b : ℝ), Within g a b →
        vari (flatInterfaces D) (massOf β (ground k) D) g ≤
          2 * vari (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
            (cutOff (2 * r) g) + δ' * (b - a) ^ 2

/-! ## 6. B8: removing a group, one site at a time -/

/-- **The conditional mean of `f`, given the interface, relaxes.**  The variance is taken in the
long cylinder, and the conditional mean and the energy belong to the true law in the region `D`, in
which the spins at distance less than `C * log L / 2` from the level are free. -/
def SurfaceRelaxes (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ AtScales fun C β L ↦ ∀ (Q : Finset (Site k)) (H : ℕ) (D : Finset (Site (k + 1))),
    Sizes k L H L Q → IsRegion Q H (C * Real.log L / 2) D → D.card ≤ L ^ (k + 2) →
      ∀ (f : Finset (Site (k + 1)) → ℝ) (a b : ℝ), Within f a b →
        vari (capped L (cylinder Q H H)) (surfaceWeight β Q H)
            (cutOff (C * Real.log L / 4) (meanOf β (ground k) D f)) ≤
          (L : ℝ) ^ (c * C * β) * flipEnergy β (ground k) D f +
            (L : ℝ) ^ (c - β / c) * (b - a) ^ 2

/-! ## 7. What is to be proved -/

/-- The statements about the groups, for a base of dimension at least two. -/
def B6 : Prop := ∀ k, 2 ≤ k →
  MassForm k ∧ Heights k ∧ Removal k ∧ Influence k ∧ GroupsRelax k ∧ RareGroups k ∧ SlabRemoval k

def B7 : Prop := ∀ k, 2 ≤ k → TrueLaw k

/-- Only over the plane: there a cut through a set of cells is a part of a row. -/
def B8 : Prop := SurfaceRelaxes 2

end ColdIsing.Frame

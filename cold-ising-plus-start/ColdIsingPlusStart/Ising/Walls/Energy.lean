/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Walls.Compose

/-!
# Interfaces and walls: the number of plaquettes

* `ncard_compose`: over each finite set `Q` of pieces of the base that contains the bad pieces of
  all standard walls of a family, the composition has as many plaquettes as the base, plus the sum
  of the excesses of the standard walls.  So the energy of an interface is a sum over its walls.
* `ncard_flat`: over the flat base there is one plaquette for each cell.
* `two_mul_size_le`: the excess of a standard wall is at least two thirds of its size, since an
  irregular column changes at least three times (`three_le_jumps`).
* `ncard_bad_le_size`: over each bad piece there is at least one plaquette.
* `compose_eq_flat_iff`: outside a finite set of cells whose complement is connected, a
  configuration is flat if and only if each of its standard walls is.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls.Compose

open scoped Classical

variable {k : ℕ}

/-! ## Jumps of a column -/

/-- The heights at which a column changes. -/
def jumps (a : Col) : Set ℤ := {z | a (z - 1) ≠ a z}

theorem ncard_shift (Z : Set ℤ) (t : ℤ) : {z : ℤ | z - t ∈ Z}.ncard = Z.ncard := by
  have h : {z : ℤ | z - t ∈ Z} = (fun z : ℤ ↦ z + t) '' Z := by
    ext z
    constructor
    · intro hz
      exact ⟨z - t, hz, sub_add_cancel z t⟩
    · rintro ⟨y, hy, rfl⟩
      show y + t - t ∈ Z
      rw [add_sub_cancel_right]
      exact hy
  rw [h]
  exact Set.ncard_image_of_injective _ (add_left_injective t)

theorem jumps_shift (t : ℤ) (a : Col) : jumps (shift t a) = {z | z - t ∈ jumps a} := by
  ext z
  show a (z - 1 - t) ≠ a (z - t) ↔ a (z - t - 1) ≠ a (z - t)
  have e : z - 1 - t = z - t - 1 := by ring
  rw [e]

theorem jumps_flat (h : ℤ) : jumps (flat h) = {h} := by
  ext z
  show flat h (z - 1) ≠ flat h z ↔ z = h
  constructor
  · intro hz
    by_contra hne
    refine hz ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [flat_of_lt hlt, flat_of_lt (by omega)]
    · rw [flat_of_le (by omega), flat_of_le (by omega)]
  · rintro rfl
    rw [flat_of_lt (by omega), flat_of_le le_rfl]
    exact one_ne_zero

theorem finite_jumps {a : Col} (ha : IsColumn a) : (jumps a).Finite := by
  obtain ⟨m, hm⟩ := ha.below
  obtain ⟨n, hn⟩ := ha.above
  refine (Set.finite_Icc m n).subset fun z hz ↦ ?_
  have hz' : a (z - 1) ≠ a z := hz
  rw [Set.mem_Icc]
  constructor
  · by_contra hcon
    exact hz' (by rw [hm z (by omega), hm (z - 1) (by omega)])
  · by_contra hcon
    exact hz' (by rw [hn z (by omega), hn (z - 1) (by omega)])

/-- **An irregular column changes at least three times.** -/
theorem three_le_jumps {a : Col} (ha : IsColumn a) (hreg : ¬ Regular a) : 3 ≤ (jumps a).ncard := by
  obtain ⟨m, hm⟩ := ha.below
  obtain ⟨n, hn⟩ := ha.above
  have hz1 : ∀ z, a z ≠ 0 → a z = 1 := fun z h ↦ (ha.zero_or_one z).resolve_left h
  -- the lowest zero
  obtain ⟨u, hu, hu'⟩ := Int.exists_least_of_bdd (P := fun z ↦ a z = 0)
    ⟨m, fun z hz ↦ by
      by_contra hcon
      have h1 := hm z (by omega)
      have h2 : a z = 0 := hz
      omega⟩ ⟨n, hn n le_rfl⟩
  have hu0 : a u = 0 := hu
  have hlow : ∀ z, z < u → a z = 1 := fun z hz ↦ hz1 z fun h ↦ by
    have h1 := hu' z h
    omega
  -- a one above it
  obtain ⟨y, hyu, hy1⟩ : ∃ y, u < y ∧ a y = 1 := by
    by_contra hcon
    refine hreg ⟨u, funext fun z ↦ ?_⟩
    rcases lt_or_ge z u with h | h
    · rw [hlow z h, flat_of_lt h]
    · rw [flat_of_le h]
      by_contra h1
      have h2 : z ≠ u := by
        intro e
        rw [e] at h1
        exact h1 hu0
      exact hcon ⟨z, by omega, hz1 z h1⟩
  -- the lowest one above it, and the highest one
  obtain ⟨v, hv, hv'⟩ := Int.exists_least_of_bdd (P := fun z ↦ u < z ∧ a z = 1)
    ⟨u, fun _ hz ↦ hz.1.le⟩ ⟨y, hyu, hy1⟩
  obtain ⟨w, hw, hw'⟩ := Int.exists_greatest_of_bdd (P := fun z ↦ a z = 1)
    ⟨n, fun z hz ↦ by
      by_contra hcon
      have h1 := hn z (by omega)
      have h2 : a z = 1 := hz
      omega⟩ ⟨y, hy1⟩
  have hv1 : u < v ∧ a v = 1 := hv
  have hw1 : a w = 1 := hw
  have hvw : v ≤ w := hw' v hv1.2
  have hv0 : a (v - 1) = 0 := by
    by_contra h
    have h1 := hz1 _ h
    have h2 : v - 1 ≠ u := by
      intro e
      rw [e, hu0] at h1
      exact zero_ne_one h1
    have h3 := hv' (v - 1) ⟨by omega, h1⟩
    omega
  have hw0 : a (w + 1) = 0 := by
    by_contra h
    have h1 := hw' (w + 1) (hz1 _ h)
    omega
  have j1 : u ∈ jumps a := by
    show a (u - 1) ≠ a u
    rw [hlow (u - 1) (by omega), hu0]
    exact one_ne_zero
  have j2 : v ∈ jumps a := by
    show a (v - 1) ≠ a v
    rw [hv0, hv1.2]
    exact zero_ne_one
  have j3 : w + 1 ∈ jumps a := by
    show a (w + 1 - 1) ≠ a (w + 1)
    rw [add_sub_cancel_right, hw0, hw1]
    exact one_ne_zero
  have huv := hv1.1
  exact (Set.two_lt_ncard (finite_jumps ha)).2
    ⟨u, j1, v, j2, w + 1, j3, by omega, by omega, by omega⟩

/-! ## The plaquettes over one piece -/

/-- The number of plaquettes of `c` over the piece `p`. -/
noncomputable def platesOver (c : Cell k → Col) (p : Piece k) : ℕ :=
  {q ∈ surface c | q.under = p}.ncard

/-- The number of plaquettes over `p` in the flat configuration: one for a cell, none for a face. -/
def flatCount : Piece k → ℤ
  | .cell _ => 1
  | .face _ _ => 0

theorem fiber_cell (c : Cell k → Col) (x : Cell k) :
    {q ∈ surface c | q.under = Piece.cell x} = Plaq.hor x '' jumps (c x) := by
  ext q
  constructor
  · rintro ⟨hq, e⟩
    cases q with
    | hor y z =>
      have e' : Piece.cell y = Piece.cell x := e
      cases e'
      exact ⟨z, hq, rfl⟩
    | ver y i z =>
      have e' : Piece.face y i = Piece.cell x := e
      cases e'
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem fiber_face (c : Cell k → Col) (x : Cell k) (i : Fin k) :
    {q ∈ surface c | q.under = Piece.face x i} =
      Plaq.ver x i '' {z | c x z ≠ c (x + dir i) z} := by
  ext q
  constructor
  · rintro ⟨hq, e⟩
    cases q with
    | hor y z =>
      have e' : Piece.cell y = Piece.face x i := e
      cases e'
    | ver y j z =>
      have e' : Piece.face y j = Piece.face x i := e
      cases e'
      exact ⟨z, hq, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem over_cell (c : Cell k → Col) (x : Cell k) :
    platesOver c (Piece.cell x) = (jumps (c x)).ncard := by
  rw [platesOver, fiber_cell]
  refine Set.ncard_image_of_injective _ fun z z' h ↦ ?_
  cases h
  rfl

theorem over_face (c : Cell k → Col) (x : Cell k) (i : Fin k) :
    platesOver c (Piece.face x i) = {z | c x z ≠ c (x + dir i) z}.ncard := by
  rw [platesOver, fiber_face]
  refine Set.ncard_image_of_injective _ fun z z' h ↦ ?_
  cases h
  rfl

theorem finite_gaps {a b : Col} (ha : IsColumn a) (hb : IsColumn b) : {z | a z ≠ b z}.Finite := by
  refine ((finite_support ha).union (finite_support hb)).subset fun z hz ↦ ?_
  have hz' : a z ≠ b z := hz
  by_contra hcon
  have h1 : a z - flat 0 z = 0 := not_not.1 fun h ↦ hcon (Or.inl (Function.mem_support.2 h))
  have h2 : b z - flat 0 z = 0 := not_not.1 fun h ↦ hcon (Or.inr (Function.mem_support.2 h))
  exact hz' (by omega)

theorem finite_fiber {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (p : Piece k) :
    {q ∈ surface c | q.under = p}.Finite := by
  cases p with
  | cell x =>
    rw [fiber_cell]
    exact (finite_jumps (hc x)).image _
  | face x i =>
    rw [fiber_face]
    exact (finite_gaps (hc x) (hc (x + dir i))).image _

/-- Over a good piece there are as many plaquettes as in the flat configuration. -/
theorem over_of_notMem {c : Cell k → Col} {p : Piece k} (hp : p ∉ bad c) :
    (platesOver c p : ℤ) = flatCount p := by
  cases p with
  | cell x =>
    have h : Regular (c x) := not_not.1 hp
    obtain ⟨m, hm⟩ := h
    rw [over_cell, hm, jumps_flat, Set.ncard_singleton]
    rfl
  | face x i =>
    have h : c x = c (x + dir i) := not_not.1 hp
    have h1 : {z | c x z ≠ c (x + dir i) z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun z (hz : c x z ≠ c (x + dir i) z) ↦ hz (congrFun h z)
    rw [over_face, h1, Set.ncard_empty]
    rfl

/-- If `c` is a vertical shift of `b` near a set that contains `p`, both have equally many
plaquettes over `p`. -/
theorem over_eq_of_shift (P : Facts k) {b c : Cell k → Col} {w : Set (Piece k)} {p : Piece k}
    (hp : p ∈ w) {t : ℤ} (h : ∀ x ∈ near w, c x = shift t (b x)) :
    platesOver c p = platesOver b p := by
  cases p with
  | cell x =>
    rw [over_cell, over_cell, h x (P.near_cell hp), jumps_shift, ncard_shift]
  | face x i =>
    have h1 := P.near_face hp
    rw [over_face, over_face, h _ h1.1, h _ h1.2]
    exact ncard_shift {z | b x z ≠ b (x + dir i) z} t

/-! ## The plaquettes over a finite set of pieces -/

theorem ncard_eq_sum_over {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (Q : Finset (Piece k)) :
    {q ∈ surface c | q.under ∈ Q}.ncard = ∑ p ∈ Q, platesOver c p := by
  have hfin : {q ∈ surface c | q.under ∈ Q}.Finite := by
    refine (Q.finite_toSet.biUnion fun p _ ↦ finite_fiber hc p).subset fun q hq ↦ ?_
    exact Set.mem_iUnion₂.2 ⟨q.under, Finset.mem_coe.2 hq.2, hq.1, rfl⟩
  have H : Set.MapsTo Plaq.under (hfin.toFinset : Set (Plaq k)) (Q : Set (Piece k)) :=
    fun _ hq ↦ Finset.mem_coe.2 (hfin.mem_toFinset.1 (Finset.mem_coe.1 hq)).2
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [platesOver, ← Set.ncard_coe_finset]
  refine congrArg Set.ncard ?_
  ext q
  rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    rw [h2]
    exact hp

/-- The number of irregular cells, written as a sum over a finite set that contains the bad
pieces. -/
theorem ncard_irregular {b : Cell k → Col} {Q : Finset (Piece k)} (hQ : ∀ p, p ∈ Q ↔ p ∈ bad b) :
    ({x | ¬ Regular (b x)}.ncard : ℤ) = ∑ p ∈ Q, flatCount p := by
  have hinj : Function.Injective (Piece.cell : Cell k → Piece k) := by
    intro x y h
    cases h
    rfl
  have hsub : Piece.cell '' {x | ¬ Regular (b x)} ⊆ (Q : Set (Piece k)) := by
    rintro p ⟨x, hx, rfl⟩
    exact Finset.mem_coe.2 ((hQ _).2 hx)
  have hfin : {x | ¬ Regular (b x)}.Finite :=
    (Q.finite_toSet.subset hsub).of_finite_image hinj.injOn
  have h1 : ∑ p ∈ hfin.toFinset.image Piece.cell, flatCount p = ∑ p ∈ Q, flatCount p := by
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact (hQ _).2 (hfin.mem_toFinset.1 hx)
    · intro p hp hp'
      cases p with
      | cell x =>
        exact (hp' (Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 ((hQ _).1 hp), rfl⟩)).elim
      | face x i => rfl
  have h2 : ∑ p ∈ hfin.toFinset.image Piece.cell, flatCount p =
      ∑ _p ∈ hfin.toFinset.image Piece.cell, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    rfl
  rw [← h1, h2, Finset.sum_const, Finset.card_image_of_injective _ hinj, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ hfin]

/-- The size of a standard wall is the sum over its bad pieces. -/
theorem size_eq {b : Cell k → Col} (hb : IsConfig 0 b) {Q : Finset (Piece k)}
    (hQ : ∀ p, p ∈ Q ↔ p ∈ bad b) : size b = ∑ p ∈ Q, platesOver b p := by
  rw [← ncard_eq_sum_over hb.column Q, size]
  refine congrArg Set.ncard ?_
  ext q
  exact ⟨fun h ↦ ⟨h.1, (hQ _).2 h.2⟩, fun h ↦ ⟨h.1, (hQ _).1 h.2⟩⟩

/-- **The excess as a sum.**  Over each finite set of pieces that contains the bad ones, the excess
of `b` is the number of plaquettes minus the number of cells. -/
theorem excess_eq {b : Cell k → Col} (hb : IsConfig 0 b) {Q : Finset (Piece k)}
    (hQ : bad b ⊆ ↑Q) : excess b = ∑ p ∈ Q, ((platesOver b p : ℤ) - flatCount p) := by
  have hB : ∀ p, p ∈ (finite_bad hb).toFinset ↔ p ∈ bad b := fun p ↦ (finite_bad hb).mem_toFinset
  have h1 : ∑ p ∈ (finite_bad hb).toFinset, ((platesOver b p : ℤ) - flatCount p) =
      ∑ p ∈ Q, ((platesOver b p : ℤ) - flatCount p) := by
    refine Finset.sum_subset (fun p hp ↦ Finset.mem_coe.1 (hQ ((hB p).1 hp))) fun p _ hp ↦ ?_
    rw [over_of_notMem fun h ↦ hp ((hB p).2 h), sub_self]
  rw [← h1, Finset.sum_sub_distrib, ← ncard_irregular hB, excess, size_eq hb hB, Nat.cast_sum]

/-- **The excess is at least two thirds of the size.** -/
theorem two_mul_size_le {b : Cell k → Col} (hb : IsConfig 0 b) :
    2 * (size b : ℤ) ≤ 3 * excess b := by
  have hB : ∀ p, p ∈ (finite_bad hb).toFinset ↔ p ∈ bad b := fun p ↦ (finite_bad hb).mem_toFinset
  rw [excess_eq hb (Q := (finite_bad hb).toFinset) fun p hp ↦ Finset.mem_coe.2 ((hB p).2 hp),
    size_eq hb hB, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  cases p with
  | cell x =>
    have h1 : ¬ Regular (b x) := (hB _).1 hp
    have h2 := three_le_jumps (hb.column x) h1
    have h3 : flatCount (Piece.cell x) = 1 := rfl
    rw [over_cell, h3]
    omega
  | face x i =>
    have h3 : flatCount (Piece.face x i) = 0 := rfl
    rw [h3]
    omega

/-- Over each bad piece there is a plaquette. -/
theorem one_le_over {b : Cell k → Col} (hb : ∀ x, IsColumn (b x)) {p : Piece k} (hp : p ∈ bad b) :
    1 ≤ platesOver b p := by
  cases p with
  | cell x =>
    have h1 : ¬ Regular (b x) := hp
    have h2 := three_le_jumps (hb x) h1
    rw [over_cell]
    omega
  | face x i =>
    have h1 : b x ≠ b (x + dir i) := hp
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h1
    rw [over_face]
    exact (Set.ncard_pos (finite_gaps (hb x) (hb (x + dir i)))).2 ⟨z, hz⟩

theorem ncard_bad_le_size {b : Cell k → Col} (hb : IsConfig 0 b) : (bad b).ncard ≤ size b := by
  have hB : ∀ p, p ∈ (finite_bad hb).toFinset ↔ p ∈ bad b := fun p ↦ (finite_bad hb).mem_toFinset
  rw [size_eq hb hB, Set.ncard_eq_toFinset_card _ (finite_bad hb), Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp ↦ one_le_over hb.column ((hB p).1 hp)

/-! ## The energy of a composition -/

section Energy

variable {g : Cell k → ℤ} {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}

theorem notMem_bad_other (P : Facts k) (hb : IsFamily g b₀ F) {b b' : Cell k → Col}
    (hbF : b ∈ insert b₀ F) (hbF' : b' ∈ insert b₀ F) (hne : b' ≠ b) {p : Piece k}
    (hp : p ∈ bad b) : p ∉ bad b' := fun hp' ↦
  Set.disjoint_left.1 (disjoint_of_vset P (apart_insert hb hbF' hbF hne)) hp' hp

/-- Over each piece the numbers of additional plaquettes add up. -/
theorem over_compose (P : Facts k) (hb : IsFamily g b₀ F) (p : Piece k) :
    (platesOver (compose b₀ F) p : ℤ) - flatCount p =
      ∑ b ∈ insert b₀ F, ((platesOver b p : ℤ) - flatCount p) := by
  by_cases h : ∃ b ∈ insert b₀ F, p ∈ bad b
  · obtain ⟨b, hbF, hp⟩ := h
    obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
    obtain ⟨t, ht⟩ := exists_shift_compose P hb hbF hw
    rw [over_eq_of_shift P hpw ht]
    symm
    refine Finset.sum_eq_single b (fun b' hbF' hne ↦ ?_) fun h ↦ absurd hbF h
    rw [over_of_notMem (notMem_bad_other P hb hbF hbF' hne hp), sub_self]
  · have h1 : p ∉ bad (compose b₀ F) := fun h2 ↦ h ((mem_bad_compose P hb).1 h2)
    rw [over_of_notMem h1, sub_self]
    symm
    exact Finset.sum_eq_zero fun b hbF ↦ by
      rw [over_of_notMem fun h2 ↦ h ⟨b, hbF, h2⟩, sub_self]

/-- **The energy is a sum over the walls.**  Let `Q` be a finite set of pieces that contains the bad
pieces of all standard walls of the family.  Then over `Q` the composition has as many plaquettes as
the base, plus the sum of the excesses of the standard walls. -/
theorem ncard_compose (P : Facts k) (hb : IsFamily g b₀ F) {Q : Finset (Piece k)}
    (hQ : ∀ b ∈ F, bad b ⊆ ↑Q) :
    ({q ∈ surface (compose b₀ F) | q.under ∈ Q}.ncard : ℤ) =
      ({q ∈ surface b₀ | q.under ∈ Q}.ncard : ℤ) + ∑ b ∈ F, excess b := by
  have h1 : ∑ p ∈ Q, ((platesOver (compose b₀ F) p : ℤ) - flatCount p) =
      ∑ p ∈ Q, ((platesOver b₀ p : ℤ) - flatCount p) + ∑ b ∈ F, excess b := by
    rw [Finset.sum_congr rfl fun p _ ↦ over_compose P hb p, Finset.sum_comm,
      Finset.sum_insert (notMem_base P hb)]
    refine congrArg (fun r : ℤ ↦ (∑ p ∈ Q, ((platesOver b₀ p : ℤ) - flatCount p)) + r)
      (Finset.sum_congr rfl fun b hbF ↦ ?_)
    exact (excess_eq (hb.standard b hbF).config (hQ b hbF)).symm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  rw [ncard_eq_sum_over (isConfig_compose P hb).column, ncard_eq_sum_over hb.config.column,
    Nat.cast_sum, Nat.cast_sum]
  linarith

/-- Over the flat base there is one plaquette for each cell in `Q`. -/
theorem ncard_flat (Q : Finset (Piece k)) :
    ({q ∈ surface (fun _ : Cell k ↦ flat 0) | q.under ∈ Q}.ncard : ℤ) = ∑ p ∈ Q, flatCount p := by
  rw [ncard_eq_sum_over fun _ ↦ isColumn_flat 0, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ over_of_notMem ?_
  rw [bad_const]
  exact Set.notMem_empty p

/-! ## Outside a finite set of cells -/

/-- If all members have their ground state at `x`, so has the composition. -/
theorem compose_eq_ground (P : Facts k) (hb : IsFamily g b₀ F) {x : Cell k}
    (h₀ : b₀ x = flat (g x)) (h : ∀ b ∈ F, b x = flat 0) : compose b₀ F x = flat (g x) := by
  have h1 : ∀ b ∈ insert b₀ F, Regular (b x) := by
    intro b hbF
    rcases Finset.mem_insert.1 hbF with e | hbF'
    · rw [e]
      exact ⟨_, h₀⟩
    · exact ⟨_, h b hbF'⟩
  have h2 : ∑ b ∈ F, height (b x) = 0 :=
    Finset.sum_eq_zero fun b hbF ↦ by rw [h b hbF, height_flat]
  rw [compose_of_regular h1, Finset.sum_insert (notMem_base P hb), h2, h₀, height_flat, add_zero]

/-- Let `Λ` be a finite set of cells whose complement is connected through common faces, and suppose
that the composition does not change across faces outside `Λ`.  Then outside `Λ` each standard wall
is flat, at height `0`. -/
theorem eq_flat_of_quiet [Nonempty (Fin k)] (P : Facts k) (hb : IsFamily g b₀ F) {Λ : Set (Cell k)}
    (hΛ : Λ.Finite)
    (hconn : ∀ x, x ∉ Λ → ∀ y, y ∉ Λ → Relation.ReflTransGen
      (fun p q ↦ p ∉ Λ ∧ q ∉ Λ ∧ ∃ i, q = p + dir i ∨ p = q + dir i) x y)
    (h : ∀ x i, x ∉ Λ → x + dir i ∉ Λ → compose b₀ F x = compose b₀ F (x + dir i))
    {b : Cell k → Col} (hbF : b ∈ F) {x : Cell k} (hx : x ∉ Λ) : b x = flat 0 := by
  have hstep : ∀ y i, y ∉ Λ → y + dir i ∉ Λ → b y = b (y + dir i) := by
    intro y i hy hy'
    by_contra hcon
    have h0 : Piece.face y i ∈ bad b := hcon
    have h1 : compose b₀ F y ≠ compose b₀ F (y + dir i) :=
      bad_subset_compose P hb (Finset.mem_insert_of_mem hbF) h0
    exact h1 (h y i hy hy')
  have hfin : {y | b y ≠ flat 0}.Finite := (hb.standard b hbF).config.finite
  obtain ⟨y, hy⟩ := (hΛ.union hfin).exists_notMem
  have hyΛ : y ∉ Λ := fun h1 ↦ hy (Or.inl h1)
  have hy0 : b y = flat 0 := not_not.1 fun h1 ↦ hy (Or.inr h1)
  have key : ∀ z, Relation.ReflTransGen
      (fun p q ↦ p ∉ Λ ∧ q ∉ Λ ∧ ∃ i, q = p + dir i ∨ p = q + dir i) y z → b y = b z := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ h1 ih =>
      obtain ⟨hp, hq, i, e | e⟩ := h1
      · rw [e] at hq ⊢
        exact ih.trans (hstep _ i hp hq)
      · rw [e] at hp ih
        exact ih.trans (hstep _ i hq hp).symm
  rw [← key x (hconn y hyΛ x hx), hy0]

/-- **The base `Λ`.**  With the flat ground state, let `Λ` be a finite set of cells whose complement
is connected through common faces.  Then a configuration is flat outside `Λ` if and only if each of
its standard walls is. -/
theorem compose_eq_flat_iff [Nonempty (Fin k)] (P : Facts k)
    (hb : IsFamily 0 (fun _ : Cell k ↦ flat 0) F) {Λ : Set (Cell k)} (hΛ : Λ.Finite)
    (hconn : ∀ x, x ∉ Λ → ∀ y, y ∉ Λ → Relation.ReflTransGen
      (fun p q ↦ p ∉ Λ ∧ q ∉ Λ ∧ ∃ i, q = p + dir i ∨ p = q + dir i) x y) :
    (∀ x, x ∉ Λ → compose (fun _ ↦ flat 0) F x = flat 0) ↔
      ∀ b ∈ F, ∀ x, x ∉ Λ → b x = flat 0 := by
  constructor
  · intro h b hbF x hx
    exact eq_flat_of_quiet P hb hΛ hconn (fun y _ hy hy' ↦ (h y hy).trans (h _ hy').symm) hbF hx
  · intro h x hx
    exact compose_eq_ground P hb rfl fun b hbF ↦ h b hbF x hx

end Energy

end ColdIsing.Walls.Compose

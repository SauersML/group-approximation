import GroupApproximation.AgentsInGroups.FreePair

/-!
# Two explicit permutations of the natural numbers

* `shift` moves along one line through all natural numbers: `... 5 → 3 → 1 → 0 → 2 → 4 → ...`.
* `jump` is built with squares. For every number `y` that is not a square it moves along the line
  `... cell y 3 → cell y 1 → y → cell y 0 → cell y 2 → ...`, where `cell y j` is the square of the
  code of the pair `(y, j)`. All other numbers are fixed.

Up to finitely many numbers, every nontrivial power of `shift` takes squares to nonsquares
(`finite_shift_sq`), because the gaps between squares grow. Every nontrivial power of `jump` takes
nonsquares to squares (`sq_jump_zpow`). So the two permutations play ping-pong, and they generate a
free group even if permutations that move only finitely many numbers are regarded as trivial. This
is `injective_far`. "Up to finitely many numbers" is made precise by the ultrafilters on `ℕ` that
contain no finite set.

The word problem for `shift`, `jump` and one transposition, and the use of these permutations for
agents in groups, are in the next file.
-/

namespace AgentsInGroups

open Filter

/-! ## Moving along a line -/

theorem zpow_chain {X : Type*} (f : Equiv.Perm X) (c : ℤ → X) (h : ∀ a, f (c a) = c (a + 1))
    (m a : ℤ) : (f ^ m) (c a) = c (a + m) := by
  revert a
  refine Int.induction_on m ?_ ?_ ?_
  · intro a
    simp
  · intro m ih a
    rw [zpow_add_one, Equiv.Perm.mul_apply, h, ih]
    congr 1
    ring
  · intro m ih a
    have h' : f⁻¹ (c a) = c (a - 1) := by
      rw [Equiv.Perm.inv_eq_iff_eq, h, sub_add_cancel]
    rw [zpow_sub_one, Equiv.Perm.mul_apply, h', ih]
    congr 1
    ring

/-! ## The shift -/

/-- `... 5 → 3 → 1 → 0 → 2 → 4 → ...` -/
def shiftFun (n : ℕ) : ℕ := if n % 2 = 0 then n + 2 else if n = 1 then 0 else n - 2

/-- `... 5 ← 3 ← 1 ← 0 ← 2 ← 4 ← ...` -/
def shiftInv (n : ℕ) : ℕ := if n % 2 = 1 then n + 2 else if n = 0 then 1 else n - 2

theorem shiftFun_even {n : ℕ} (h : n % 2 = 0) : shiftFun n = n + 2 := if_pos h

theorem shiftFun_odd {n : ℕ} (h : n % 2 = 1) (h₁ : n ≠ 1) : shiftFun n = n - 2 := by
  have h₂ : ¬ n % 2 = 0 := by omega
  rw [shiftFun, if_neg h₂, if_neg h₁]

theorem shiftInv_odd {n : ℕ} (h : n % 2 = 1) : shiftInv n = n + 2 := if_pos h

theorem shiftInv_even {n : ℕ} (h : n % 2 = 0) (h₁ : n ≠ 0) : shiftInv n = n - 2 := by
  have h₂ : ¬ n % 2 = 1 := by omega
  rw [shiftInv, if_neg h₂, if_neg h₁]

theorem shiftInv_shiftFun (n : ℕ) : shiftInv (shiftFun n) = n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h₁ : (n + 2) % 2 = 0 := by omega
    exact (congrArg shiftInv (shiftFun_even h)).trans
      ((shiftInv_even h₁ (Nat.succ_ne_zero _)).trans (by omega))
  · by_cases h₁ : n = 1
    · subst h₁
      rfl
    · have h₂ : (n - 2) % 2 = 1 := by omega
      exact (congrArg shiftInv (shiftFun_odd h h₁)).trans ((shiftInv_odd h₂).trans (by omega))

theorem shiftFun_shiftInv (n : ℕ) : shiftFun (shiftInv n) = n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · by_cases h₁ : n = 0
    · subst h₁
      rfl
    · have h₂ : (n - 2) % 2 = 0 := by omega
      exact (congrArg shiftFun (shiftInv_even h h₁)).trans ((shiftFun_even h₂).trans (by omega))
  · have h₁ : (n + 2) % 2 = 1 := by omega
    have h₂ : n + 2 ≠ 1 := by omega
    exact (congrArg shiftFun (shiftInv_odd h)).trans ((shiftFun_odd h₁ h₂).trans (by omega))

/-- The permutation `... 5 → 3 → 1 → 0 → 2 → 4 → ...` of the natural numbers. -/
def shift : Equiv.Perm ℕ where
  toFun := shiftFun
  invFun := shiftInv
  left_inv := shiftInv_shiftFun
  right_inv := shiftFun_shiftInv

/-- The number at the position `m` of the line `... 3, 1, 0, 2, 4, ...`; at the position `0` is
`0`. -/
def pos (m : ℤ) : ℕ := if 0 ≤ m then (2 * m).toNat else (-2 * m - 1).toNat

theorem shift_pos (m : ℤ) : shiftFun (pos m) = pos (m + 1) := by
  unfold shiftFun pos
  split_ifs <;> omega

theorem pos_injective : Function.Injective pos := by
  intro a b h
  unfold pos at h
  split_ifs at h <;> omega

theorem exists_pos (n : ℕ) : ∃ m, pos m = n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine ⟨k, ?_⟩
    unfold pos
    split_ifs <;> omega
  · refine ⟨-(k : ℤ) - 1, ?_⟩
    unfold pos
    split_ifs <;> omega

theorem shift_zpow_pos (m a : ℤ) : (shift ^ m) (pos a) = pos (a + m) :=
  zpow_chain shift pos shift_pos m a

theorem pos_near (a m : ℤ) (M : ℕ) (h₁ : -(M : ℤ) ≤ m) (h₂ : m ≤ M) :
    pos (a + m) ≤ pos a + 2 * M ∧ pos a ≤ pos (a + m) + 2 * M := by
  unfold pos
  split_ifs <;> omega

/-! ## Squares -/

/-- The number `z` is a square. -/
def Sq (z : ℕ) : Prop := Nat.sqrt z * Nat.sqrt z = z

instance : DecidablePred Sq := fun z => inferInstanceAs (Decidable (Nat.sqrt z * Nat.sqrt z = z))

theorem sq_mul_self (k : ℕ) : Sq (k * k) := by
  unfold Sq
  rw [Nat.sqrt_eq]

theorem infinite_sq : {z | Sq z}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => k * k)
    (fun _ _ h => Nat.mul_self_inj.1 h) sq_mul_self

theorem infinite_not_sq : {z | ¬ Sq z}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 1) * (k + 1) + 1) ?_ ?_
  · intro a b h
    have := Nat.mul_self_inj.1 (Nat.succ.inj h)
    omega
  · intro k h
    change Nat.sqrt ((k + 1) * (k + 1) + 1) * Nat.sqrt ((k + 1) * (k + 1) + 1) =
      (k + 1) * (k + 1) + 1 at h
    generalize Nat.sqrt ((k + 1) * (k + 1) + 1) = l at h
    rcases Nat.lt_or_ge (k + 1) l with hl | hl
    · have h₁ : (k + 2) * (k + 2) ≤ l * l := Nat.mul_self_le_mul_self hl
      have h₂ : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * k + 3 := by ring
      omega
    · have h₁ : l * l ≤ (k + 1) * (k + 1) := Nat.mul_self_le_mul_self hl
      omega

/-- Two different squares at a distance of at most `2 M` are small. -/
theorem sq_le_of_near {x y M : ℕ} (hx : Sq x) (hy : Sq y) (hne : y ≠ x) (h₁ : y ≤ x + 2 * M)
    (h₂ : x ≤ y + 2 * M) : x ≤ (M + 1) * (M + 1) := by
  unfold Sq at hx hy
  generalize Nat.sqrt x = k at hx
  generalize Nat.sqrt y = l at hy
  subst hx hy
  have e : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by ring
  rcases Nat.lt_trichotomy k l with h | h | h
  · have h₃ : (k + 1) * (k + 1) ≤ l * l := Nat.mul_self_le_mul_self h
    have h₄ : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    exact Nat.mul_self_le_mul_self (by omega)
  · exact absurd (by rw [h]) hne
  · have h₃ : (l + 1) * (l + 1) ≤ k * k := Nat.mul_self_le_mul_self h
    have h₄ : (l + 1) * (l + 1) = l * l + 2 * l + 1 := by ring
    have h₅ : l * l ≤ M * M := Nat.mul_self_le_mul_self (by omega)
    omega

/-- A nontrivial power of the shift takes only finitely many squares to squares. -/
theorem finite_shift_sq {m : ℤ} (hm : m ≠ 0) : {x | Sq x ∧ Sq ((shift ^ m) x)}.Finite := by
  obtain ⟨M, h₁, h₂⟩ : ∃ M : ℕ, -(M : ℤ) ≤ m ∧ m ≤ M :=
    ⟨m.natAbs, by omega, by omega⟩
  refine (Set.finite_Iic ((M + 1) * (M + 1))).subset ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, rfl⟩ := exists_pos x
  rw [shift_zpow_pos] at hx'
  have hne : pos (a + m) ≠ pos a := fun h => hm (by simpa using pos_injective h)
  have h := pos_near a m M h₁ h₂
  exact sq_le_of_near hx hx' hne h.1 h.2

/-! ## The jump -/

/-- The square of the code of the pair `(y, j)`. -/
def cell (y j : ℕ) : ℕ := Nat.pair y j * Nat.pair y j

theorem sq_cell (y j : ℕ) : Sq (cell y j) := sq_mul_self _

theorem unpair_sqrt_cell (y j : ℕ) : Nat.unpair (Nat.sqrt (cell y j)) = (y, j) := by
  rw [cell, Nat.sqrt_eq, Nat.unpair_pair]

theorem Sq.exists_cell {z : ℕ} (h : Sq z) : ∃ y j, z = cell y j := by
  refine ⟨(Nat.unpair (Nat.sqrt z)).1, (Nat.unpair (Nat.sqrt z)).2, ?_⟩
  rw [cell, Nat.pair_unpair]
  exact h.symm

/-- `... cell y 3 → cell y 1 → y → cell y 0 → cell y 2 → ...` for all `y` that are not squares. -/
def jumpFun (z : ℕ) : ℕ :=
  if Sq z then
    if Sq (Nat.unpair (Nat.sqrt z)).1 then z
    else if (Nat.unpair (Nat.sqrt z)).2 = 1 then (Nat.unpair (Nat.sqrt z)).1
    else cell (Nat.unpair (Nat.sqrt z)).1 (shiftFun (Nat.unpair (Nat.sqrt z)).2)
  else cell z 0

/-- `... cell y 3 ← cell y 1 ← y ← cell y 0 ← cell y 2 ← ...` for all `y` that are not squares. -/
def jumpInv (z : ℕ) : ℕ :=
  if Sq z then
    if Sq (Nat.unpair (Nat.sqrt z)).1 then z
    else if (Nat.unpair (Nat.sqrt z)).2 = 0 then (Nat.unpair (Nat.sqrt z)).1
    else cell (Nat.unpair (Nat.sqrt z)).1 (shiftInv (Nat.unpair (Nat.sqrt z)).2)
  else cell z 1

theorem jumpFun_cell (y j : ℕ) : jumpFun (cell y j) =
    if Sq y then cell y j else if j = 1 then y else cell y (shiftFun j) := by
  simp only [jumpFun, if_pos (sq_cell y j), unpair_sqrt_cell]

theorem jumpInv_cell (y j : ℕ) : jumpInv (cell y j) =
    if Sq y then cell y j else if j = 0 then y else cell y (shiftInv j) := by
  simp only [jumpInv, if_pos (sq_cell y j), unpair_sqrt_cell]

theorem jumpFun_base {y : ℕ} (hy : ¬ Sq y) : jumpFun y = cell y 0 := if_neg hy

theorem jumpInv_base {y : ℕ} (hy : ¬ Sq y) : jumpInv y = cell y 1 := if_neg hy

theorem jumpInv_jumpFun (z : ℕ) : jumpInv (jumpFun z) = z := by
  by_cases hz : Sq z
  · obtain ⟨y, j, rfl⟩ := hz.exists_cell
    by_cases hy : Sq y
    · rw [jumpFun_cell, if_pos hy, jumpInv_cell, if_pos hy]
    · by_cases hj : j = 1
      · rw [jumpFun_cell, if_neg hy, if_pos hj, jumpInv_base hy, hj]
      · have h : shiftFun j ≠ 0 := by
          unfold shiftFun
          split_ifs <;> omega
        rw [jumpFun_cell, if_neg hy, if_neg hj, jumpInv_cell, if_neg hy, if_neg h,
          shiftInv_shiftFun]
  · rw [jumpFun_base hz, jumpInv_cell, if_neg hz, if_pos rfl]

theorem jumpFun_jumpInv (z : ℕ) : jumpFun (jumpInv z) = z := by
  by_cases hz : Sq z
  · obtain ⟨y, j, rfl⟩ := hz.exists_cell
    by_cases hy : Sq y
    · rw [jumpInv_cell, if_pos hy, jumpFun_cell, if_pos hy]
    · by_cases hj : j = 0
      · rw [jumpInv_cell, if_neg hy, if_pos hj, jumpFun_base hy, hj]
      · have h : shiftInv j ≠ 1 := by
          unfold shiftInv
          split_ifs <;> omega
        rw [jumpInv_cell, if_neg hy, if_neg hj, jumpFun_cell, if_neg hy, if_neg h,
          shiftFun_shiftInv]
  · rw [jumpInv_base hz, jumpFun_cell, if_neg hz, if_pos rfl]

/-- The permutation `... cell y 3 → cell y 1 → y → cell y 0 → cell y 2 → ...`, for all `y` that are
not squares. -/
def jump : Equiv.Perm ℕ where
  toFun := jumpFun
  invFun := jumpInv
  left_inv := jumpInv_jumpFun
  right_inv := jumpFun_jumpInv

/-- The line of `y` under `jump`; at the position `0` is `y`. -/
def line (y : ℕ) (m : ℤ) : ℕ :=
  if m = 0 then y else if 0 < m then cell y (pos (m - 1)) else cell y (pos m)

theorem line_zero (y : ℕ) : line y 0 = y := if_pos rfl

theorem line_of_pos (y : ℕ) {m : ℤ} (h : 0 < m) : line y m = cell y (pos (m - 1)) := by
  rw [line, if_neg h.ne', if_pos h]

theorem line_of_neg (y : ℕ) {m : ℤ} (h : m < 0) : line y m = cell y (pos m) := by
  rw [line, if_neg h.ne, if_neg (not_lt.2 h.le)]

theorem jump_line {y : ℕ} (hy : ¬ Sq y) (m : ℤ) : jump (line y m) = line y (m + 1) := by
  change jumpFun (line y m) = line y (m + 1)
  rcases lt_trichotomy m 0 with h | rfl | h
  · by_cases hm : m = -1
    · subst hm
      have h₁ : pos (-1) = 1 := by decide
      rw [line_of_neg y h, jumpFun_cell, if_neg hy, if_pos h₁]
      exact (line_zero y).symm
    · have h₁ : pos m ≠ 1 := by
        unfold pos
        split_ifs <;> omega
      rw [line_of_neg y h, jumpFun_cell, if_neg hy, if_neg h₁, shift_pos,
        line_of_neg y (m := m + 1) (by omega)]
  · rw [line_zero, jumpFun_base hy, zero_add, line_of_pos y one_pos]
    have h₁ : pos (1 - 1) = 0 := by decide
    rw [h₁]
  · have h₁ : pos (m - 1) ≠ 1 := by
      unfold pos
      split_ifs <;> omega
    have h₂ : m - 1 + 1 = m + 1 - 1 := by ring
    rw [line_of_pos y h, jumpFun_cell, if_neg hy, if_neg h₁, shift_pos, h₂,
      line_of_pos y (m := m + 1) (by omega)]

/-- A nontrivial power of the jump takes every number that is not a square to a square. -/
theorem sq_jump_zpow {y : ℕ} (hy : ¬ Sq y) {n : ℤ} (hn : n ≠ 0) : Sq ((jump ^ n) y) := by
  have h := zpow_chain jump (line y) (jump_line hy) n 0
  rw [line_zero, zero_add] at h
  rw [h]
  rcases lt_or_gt_of_ne hn with h' | h'
  · rw [line_of_neg y h']
    exact sq_cell _ _
  · rw [line_of_pos y h']
    exact sq_cell _ _

/-! ## Ultrafilters that contain no finite set -/

/-- The ultrafilters on `ℕ` that contain all sets with finite complement. -/
def Far : Type := {U : Ultrafilter ℕ // (U : Filter ℕ) ≤ cofinite}

/-- Permutations act on these ultrafilters. -/
noncomputable instance : MulAction (Equiv.Perm ℕ) Far where
  smul p U := ⟨U.1.map p, (Filter.map_mono U.2).trans p.injective.tendsto_cofinite⟩
  one_smul U := Subtype.ext (Ultrafilter.map_id U.1)
  mul_smul p q U := Subtype.ext (Ultrafilter.map_map U.1 q p).symm

/-- What a permutation does to the ultrafilters that contain no finite set. -/
noncomputable def far : Equiv.Perm ℕ →* Equiv.Perm Far := MulAction.toPermHom (Equiv.Perm ℕ) Far

theorem exists_far {S : Set ℕ} (hS : S.Infinite) : ∃ U : Far, S ∈ (U.1 : Filter ℕ) := by
  haveI := hS.cofinite_inf_principal_neBot
  exact ⟨⟨Ultrafilter.of (cofinite ⊓ 𝓟 S), (Ultrafilter.of_le _).trans inf_le_left⟩,
    Ultrafilter.of_le (cofinite ⊓ 𝓟 S) (mem_inf_of_right (mem_principal_self S))⟩

/-- A permutation that moves only finitely many numbers does nothing far away. -/
theorem far_eq_one {p : Equiv.Perm ℕ} (hp : {n | p n ≠ n}.Finite) : far p = 1 := by
  refine Equiv.ext fun U => Subtype.ext (Ultrafilter.coe_injective ?_)
  change Filter.map p (U.1 : Filter ℕ) = (U.1 : Filter ℕ)
  have h : (p : ℕ → ℕ) =ᶠ[(U.1 : Filter ℕ)] id := by
    filter_upwards [U.2 hp.compl_mem_cofinite] with n hn
    exact by_contra fun h => hn h
  rw [Filter.map_congr h, Filter.map_id]

theorem far_swap : far (Equiv.swap 0 1) = 1 := by
  refine far_eq_one ((Set.toFinite {0, 1}).subset fun n hn => ?_)
  by_contra h
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

/-- Far away, `shift` and `jump` generate a free group. -/
theorem injective_far : Function.Injective (FreeGroup.lift ![far shift, far jump]) := by
  refine injective_lift_of_ping_pong (α := Far)
    (A := {U | {x | ¬ Sq x} ∈ (U.1 : Filter ℕ)}) (B := {U | {x | Sq x} ∈ (U.1 : Filter ℕ)})
    (exists_far infinite_not_sq) (exists_far infinite_sq)
    (Set.disjoint_left.2 fun U h h' => ?_) ?_ ?_
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (Filter.inter_mem h h')
    exact hx.1 hx.2
  · intro n hn U hU
    have hU' : {x | Sq x} ∈ (U.1 : Filter ℕ) := hU
    rw [← map_zpow]
    change (shift ^ n) ⁻¹' {x | ¬ Sq x} ∈ (U.1 : Filter ℕ)
    filter_upwards [hU', U.2 (finite_shift_sq hn).compl_mem_cofinite] with x hx hx' h
    exact hx' ⟨hx, h⟩
  · intro n hn U hU
    have hU' : {x | ¬ Sq x} ∈ (U.1 : Filter ℕ) := hU
    rw [← map_zpow]
    change (jump ^ n) ⁻¹' {x | Sq x} ∈ (U.1 : Filter ℕ)
    filter_upwards [hU'] with x hx
    exact sq_jump_zpow hx hn

end AgentsInGroups

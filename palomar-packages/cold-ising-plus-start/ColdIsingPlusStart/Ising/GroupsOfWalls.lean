/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Groups
public import ColdIsingPlusStart.Ising.Walls.Compose
public import ColdIsingPlusStart.Ising.Walls.Count
public import ColdIsingPlusStart.Ising.Walls.Energy
public import ColdIsingPlusStart.Ising.Walls.Interfaces

/-!
# Interfaces are the same as families of groups of walls

The base is `ℤ^k` with `k ≥ 2`, so the interfaces have dimension `k` and the lattice `k + 1`.  The
boundary condition is flat.  `plaqs b u` is the number of plaquettes of the standard wall `b` over
bad pieces that have a common vertex with the cell `u`.  Two walls are close if there are cells `u`,
`u'` near them with `dist u u' ≤ N(u)^(1/k) + N(u')^(1/k)`, where `N` is the sum of the `plaqs`.

* `groups_of_interface`, `existsUnique_of_groups`: a connected interface is the same thing as a
  finite set of groups of connected standard walls, no two of which are close.
* `exists_floor`: a group stands on one outer floor.  Over the group, and next to it, the
  configuration made of all other groups is flat, at one height `T`.
* `outside_group`, `outside_const`: away from the group, removing it shifts each column by the
  height of the inner floor of the group.
* `exists_card_groups_le`, `exists_sum_groups_le`: the number and the total weight of the groups
  near a given cell.
* `groupsIn`, `GroupAround`: the groups of a finite set of walls, and those around a given cell.

Walls and their groups go back to R. Dobrushin (1972).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Groups

open scoped Classical
open Relation ColdIsing.Walls ColdIsing.Walls.Compose

variable {k : ℕ}

/-- The `k`-th root, the radius that decides about closeness. -/
noncomputable def root (k : ℕ) (m : ℕ) : ℝ := (m : ℝ) ^ ((k : ℝ)⁻¹)

theorem one_le_root (hk : 2 ≤ k) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ root k m :=
  (root_pow_le (by omega) m hm).1

/-! ## The plaquettes near a cell -/

/-- The number of plaquettes of `b` over bad pieces that have a common vertex with the cell `u`. -/
noncomputable def plaqs (b : Cell k → Col) (u : Cell k) : ℕ :=
  {q ∈ surface b | q.under ∈ bad b ∧ u ∈ near {q.under}}.ncard

theorem mem_near_iff {w : Set (Piece k)} {u : Cell k} : u ∈ near w ↔ ∃ p ∈ w, u ∈ near {p} := by
  constructor
  · rintro ⟨v, ⟨p, hp, hvp⟩, hvu⟩
    exact ⟨p, hp, v, ⟨p, Set.mem_singleton p, hvp⟩, hvu⟩
  · rintro ⟨p, hp, v, ⟨q, hq, hvq⟩, hvu⟩
    have e : q = p := hq
    rw [e] at hvq
    exact ⟨v, ⟨p, hp, hvq⟩, hvu⟩

theorem finite_own {b : Cell k → Col} (hb : IsConfig 0 b) :
    {q ∈ surface b | q.under ∈ bad b}.Finite :=
  ((finite_bad hb).biUnion fun p _ ↦ finite_fiber hb.column p).subset fun _ hq ↦
    Set.mem_biUnion hq.2 ⟨hq.1, rfl⟩

theorem plaqs_ne_zero {b : Cell k → Col} (hb : IsConfig 0 b) {u : Cell k} :
    plaqs b u ≠ 0 ↔ u ∈ near (bad b) := by
  have hfin : {q ∈ surface b | q.under ∈ bad b ∧ u ∈ near {q.under}}.Finite :=
    (finite_own hb).subset fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero h
    exact mem_near_iff.2 ⟨q.under, hq.2.1, hq.2.2⟩
  · intro h
    obtain ⟨p, hp, hu⟩ := mem_near_iff.1 h
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.one_le_iff_ne_zero.1 (one_le_over hb.column hp))
    have e : q.under = p := hq.2
    refine Nat.one_le_iff_ne_zero.1 ((Set.ncard_pos hfin).2 ⟨q, hq.1, ?_, ?_⟩)
    · rw [e]
      exact hp
    · rw [e]
      exact hu

/-- Each plaquette is counted for at most `3 ^ k` cells. -/
theorem sum_plaqs_le {b : Cell k → Col} (hb : IsConfig 0 b) (U : Finset (Cell k)) :
    ∑ u ∈ U, plaqs b u ≤ size b * 3 ^ k := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (finite_own hb).toFinset := ⟨_, rfl⟩
  have hQ' : ∀ q, q ∈ Q ↔ q ∈ surface b ∧ q.under ∈ bad b := by
    intro q
    rw [hQ, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have h₁ : ∀ u, plaqs b u = (Q.filter fun q ↦ u ∈ near {q.under}).card := by
    intro u
    rw [plaqs, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_filter, hQ']
    exact and_assoc.symm
  have h₂ : ∀ q : Plaq k, (U.filter fun u ↦ u ∈ near {q.under}).card ≤ 3 ^ k := by
    intro q
    have h := ncard_near_le (Set.finite_singleton q.under)
    rw [Set.ncard_singleton, one_mul] at h
    refine le_trans ?_ h.2
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun u hu ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2) h.1
  have h₃ : Q.card = size b := by
    rw [hQ, ← Set.ncard_eq_toFinset_card _ (finite_own hb)]
    rfl
  calc ∑ u ∈ U, plaqs b u = ∑ u ∈ U, ∑ q ∈ Q, (if u ∈ near {q.under} then 1 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [h₁, Finset.card_filter]
    _ = ∑ q ∈ Q, ∑ u ∈ U, (if u ∈ near {q.under} then 1 else 0) := Finset.sum_comm
    _ = ∑ q ∈ Q, (U.filter fun u ↦ u ∈ near {q.under}).card :=
        Finset.sum_congr rfl fun q _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ _q ∈ Q, 3 ^ k := Finset.sum_le_sum fun q _ ↦ h₂ q
    _ = size b * 3 ^ k := by rw [Finset.sum_const, smul_eq_mul, h₃]

theorem step_dir (x : Cell k) (i : Fin k) : Step x (x + dir i) :=
  ⟨i, Or.inl (add_dir_same x i), fun _ hj ↦ add_dir_of_ne x hj⟩

theorem Step.symm {x y : Cell k} (h : Step x y) : Step y x := by
  obtain ⟨i, h₁, h₂⟩ := h
  exact ⟨i, by omega, fun j hj ↦ (h₂ j hj).symm⟩

theorem Step.exists_dir {x y : Cell k} (h : Step x y) : ∃ i, y = x + dir i ∨ x = y + dir i := by
  obtain ⟨i, h₁, h₂⟩ := h
  refine ⟨i, h₁.imp (fun h ↦ funext fun j ↦ ?_) fun h ↦ funext fun j ↦ ?_⟩
  · by_cases hj : j = i
    · rw [hj, add_dir_same, h]
    · rw [add_dir_of_ne x hj, h₂ j hj]
  · by_cases hj : j = i
    · rw [hj, add_dir_same, h, sub_add_cancel]
    · rw [add_dir_of_ne y hj, h₂ j hj]

/-- The cells near one wall are connected through common faces. -/
theorem near_chain (P : Facts k) {b : Cell k → Col} (hb : IsWall (bad b) (bad b)) {u v : Cell k}
    (hu : u ∈ near (bad b)) (hv : v ∈ near (bad b)) :
    ReflTransGen (fun x y ↦ Step x y ∧ y ∈ near (bad b)) u v := by
  obtain ⟨f, hf⟩ : ∃ f : Cell k → Prop, ∀ x, f x =
      ReflTransGen (fun x y ↦ Step x y ∧ y ∈ near (bad b)) u x := ⟨_, fun _ ↦ rfl⟩
  have h : f u = f v := by
    refine P.const_near hb (fun x i w hw hwb ↦ ?_) u hu v hv
    have hx := P.mem_face.1 hw
    have h₁ : x ∈ near (bad b) := ⟨w, hwb, hx.1⟩
    have h₂ : x + dir i ∈ near (bad b) := ⟨w, hwb, hx.2⟩
    rw [hf, hf]
    exact propext ⟨fun h ↦ h.tail ⟨step_dir x i, h₂⟩, fun h ↦ h.tail ⟨(step_dir x i).symm, h₁⟩⟩
  rw [hf, hf] at h
  exact h.mp ReflTransGen.refl

/-- The cells near `b`, as a finite set. -/
noncomputable def support (b : Cell k → Col) : Finset (Cell k) :=
  if h : (near (bad b)).Finite then h.toFinset else ∅

theorem mem_support {b : Cell k → Col} (hb : IsConfig 0 b) {u : Cell k} :
    u ∈ support b ↔ u ∈ near (bad b) := by
  rw [support, dite_eq_left (ncard_near_le (finite_bad hb)).1, Set.Finite.mem_toFinset]

theorem chain_plaqs (P : Facts k) {b : Cell k → Col} (hb : IsStandard b) (u v : Cell k)
    (hu : plaqs b u ≠ 0) (hv : plaqs b v ≠ 0) :
    ReflTransGen (fun x y ↦ Step x y ∧ plaqs b y ≠ 0) u v :=
  gen_mono (near_chain P hb.wall ((plaqs_ne_zero hb.config).1 hu) ((plaqs_ne_zero hb.config).1 hv))
    fun _ _ h ↦ ⟨h.1, (plaqs_ne_zero hb.config).2 h.2⟩

/-! ## The number of groups -/

/-- The standard walls of interfaces satisfy what the count of the groups needs. -/
theorem exists_countData (hk : 2 ≤ k) : ∃ c₀ : ℝ,
    CountData plaqs (root k) support size (fun b : Cell k → Col ↦ IsStandard b ∧ IsInterface b)
      c₀ (5 ^ k) (3 ^ k) := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨c₀, h₀, hc⟩ := exists_count hk
  refine ⟨c₀, h₀, by positivity, one_le_root hk, fun m hm ↦ (root_pow_le (by omega) m hm).2,
    fun b hb u ↦ (mem_support hb.1.config).trans (plaqs_ne_zero hb.1.config).symm,
    fun b hb ↦ chain_plaqs P hb.1, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb U ↦ ?_,
    fun F y m hF ↦ hc F y m fun b hb ↦
      ⟨(hF b hb).1, (hF b hb).2.1, (mem_support (hF b hb).1.1.config).1 (hF b hb).2.2⟩⟩
  · exact le_trans ((Set.ncard_pos (finite_bad hb.1.config)).2 (P.nonempty hb.1.wall))
      (ncard_bad_le_size hb.1.config)
  · obtain ⟨p, hp⟩ := P.nonempty hb.1.wall
    obtain ⟨x, hx⟩ := exists_near P hp
    exact ⟨x, (mem_support hb.1.config).2 hx⟩
  · calc ((∑ u ∈ U, plaqs b u : ℕ) : ℝ) ≤ ((size b * 3 ^ k : ℕ) : ℝ) :=
          Nat.cast_le.2 (sum_plaqs_le hb.1.config U)
      _ = 3 ^ k * (size b : ℝ) := by
          push_cast
          ring

/-- The size of a group is at most three halves of its excess. -/
theorem two_mul_sum_size_le {G : Finset (Cell k → Col)} (hG : ∀ b ∈ G, IsConfig 0 b) :
    2 * ((∑ b ∈ G, size b : ℕ) : ℤ) ≤ 3 * ∑ b ∈ G, excess b := by
  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb ↦ two_mul_size_le (hG b hb)

/-- **The number of groups.**  At most `exp (c * M)` groups of connected standard walls with excess
`M` have a given cell in their fat group, in particular near them. -/
theorem exists_card_groups_le (hk : 2 ≤ k) : ∃ c : ℝ, ∀ (x : Cell k) (M : ℕ)
    (𝒢 : Finset (Finset (Cell k → Col))),
      (∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
        ∑ b ∈ G, excess b = M ∧ x ∈ fat plaqs (root k) support G) →
      (𝒢.card : ℝ) ≤ Real.exp (c * M) := by
  obtain ⟨c₀, hd⟩ := exists_countData hk
  refine ⟨(c₀ + 1 + 5 ^ k * 3 ^ k * (1 + Real.log (3 * 3 ^ k))) * 2, fun x M 𝒢 h𝒢 ↦ ?_⟩
  have h := card_groups_le hd x (2 * M) 𝒢 fun G hG ↦ by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h𝒢 G hG
    refine ⟨h₁, h₂, ?_, h₄⟩
    have h₅ := two_mul_sum_size_le fun b hb ↦ (h₂ b hb).1.config
    rw [h₃] at h₅
    omega
  refine h.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc _ (2 : ℝ)]

/-- **The total weight of the groups.**  For large `μ` the sum of `exp (-(μ * excess))` over the
groups of connected standard walls near a given cell is at most `exp (-(μ - c))`. -/
theorem exists_sum_groups_le (hk : 2 ≤ k) : ∃ c : ℝ, ∀ μ : ℝ, c ≤ μ → ∀ (x : Cell k)
    (𝒢 : Finset (Finset (Cell k → Col))),
      (∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
        x ∈ fat plaqs (root k) support G) →
      ∑ G ∈ 𝒢, Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤ Real.exp (-(μ - c)) := by
  obtain ⟨c₀, hd⟩ := exists_countData hk
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = c₀ + 1 + 5 ^ k * 3 ^ k * (1 + Real.log (3 * 3 ^ k)) := ⟨_, rfl⟩
  have hc₁' : 0 ≤ c₁ := by
    have h₁ : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h₂ : 0 ≤ Real.log (3 * 3 ^ k) := Real.log_nonneg (by linarith)
    have h₃ : (0 : ℝ) ≤ 5 ^ k * 3 ^ k * (1 + Real.log (3 * 3 ^ k)) :=
      mul_nonneg (by positivity) (by linarith)
    have h₄ := hd.c₀_nonneg
    rw [hc₁]
    linarith
  refine ⟨3 / 2 * (c₁ + 1), fun μ hμ x 𝒢 h𝒢 ↦ ?_⟩
  have h₁ := sum_groups_le (μ := c₁ + 1) hd hc₁ le_rfl x 𝒢 h𝒢
  rw [sub_self, Real.exp_zero] at h₁
  have h₂ : ∀ G ∈ 𝒢, Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ))) ≤
      Real.exp (-(μ - 3 / 2 * (c₁ + 1))) *
        Real.exp (-((c₁ + 1) * ((∑ b ∈ G, size b : ℕ) : ℝ))) := by
    intro G hG
    obtain ⟨hstd, hb, -⟩ := h𝒢 G hG
    have h₃ := two_mul_sum_size_le fun b hbG ↦ (hb b hbG).1.config
    obtain ⟨b, hbG⟩ := hstd.nonempty
    have h₄ : 1 ≤ ∑ b ∈ G, size b := (hd.one_le_size b (hb b hbG)).trans
      (Finset.single_le_sum (f := size) (fun _ _ ↦ Nat.zero_le _) hbG)
    have h₅ : 1 ≤ ∑ b ∈ G, excess b := by omega
    have h₆ : (2 : ℝ) * ((∑ b ∈ G, size b : ℕ) : ℝ) ≤ 3 * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
      exact_mod_cast h₃
    have h₇ : (1 : ℝ) ≤ ((∑ b ∈ G, excess b : ℤ) : ℝ) := by exact_mod_cast h₅
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₈ := mul_nonneg (sub_nonneg.2 hμ) (sub_nonneg.2 h₇)
    have h₉ := mul_le_mul_of_nonneg_left h₆ (by linarith : 0 ≤ c₁ + 1)
    linarith
  calc ∑ G ∈ 𝒢, Real.exp (-(μ * ((∑ b ∈ G, excess b : ℤ) : ℝ)))
      ≤ ∑ G ∈ 𝒢, Real.exp (-(μ - 3 / 2 * (c₁ + 1))) *
          Real.exp (-((c₁ + 1) * ((∑ b ∈ G, size b : ℕ) : ℝ))) := Finset.sum_le_sum h₂
    _ = Real.exp (-(μ - 3 / 2 * (c₁ + 1))) *
          ∑ G ∈ 𝒢, Real.exp (-((c₁ + 1) * ((∑ b ∈ G, size b : ℕ) : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(μ - 3 / 2 * (c₁ + 1))) := mul_le_of_le_one_right (Real.exp_pos _).le h₁

/-! ## The configuration made of a set of walls -/

/-- Standard walls without common vertices. -/
def Separate (F : Finset (Cell k → Col)) : Prop :=
  (∀ b ∈ F, IsStandard b) ∧ ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b'))

/-- The configuration with flat boundary condition whose standard walls are those in `F`. -/
noncomputable def conf (F : Finset (Cell k → Col)) : Cell k → Col := compose (fun _ ↦ flat 0) F

variable {F G : Finset (Cell k → Col)}

theorem Separate.isFamily (hF : Separate F) : IsFamily 0 (fun _ ↦ flat 0) F :=
  isFamily_flat hF.1 hF.2

theorem Separate.subset (hF : Separate F) (h : G ⊆ F) : Separate G :=
  ⟨fun b hb ↦ hF.1 b (h hb), fun b hb b' hb' ↦ hF.2 b (h hb) b' (h hb')⟩

/-- Where all walls are regular, the heights add up. -/
theorem conf_of_regular (P : Facts k) (hF : Separate F) {x : Cell k}
    (hx : ∀ b ∈ F, Regular (b x)) : conf F x = flat (∑ b ∈ F, height (b x)) := by
  have h : ∀ b ∈ insert (fun _ : Cell k ↦ flat 0) F, Regular (b x) := by
    intro b hb
    rcases Finset.mem_insert.1 hb with e | hb
    · rw [e]
      exact ⟨0, rfl⟩
    · exact hx b hb
  rw [conf, compose_of_regular h, Finset.sum_insert (notMem_base P hF.isFamily), height_flat,
    zero_add]

/-- Removing a set of walls shifts the column at `x` by the sum of their heights there, if they are
regular at `x`. -/
theorem conf_sdiff (P : Facts k) (hF : Separate F) (D : Finset (Cell k → Col)) {x : Cell k} :
    D ⊆ F → (∀ b ∈ D, Regular (b x)) →
      conf F x = shift (∑ b ∈ D, height (b x)) (conf (F \ D) x) := by
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    rw [Finset.sum_empty, Finset.sdiff_empty, shift_zero]
  | insert c D hc ih =>
    intro hD hx
    have hcF : c ∈ F := hD (Finset.mem_insert_self c D)
    have h₁ := ih ((Finset.subset_insert c D).trans hD) fun b hb ↦
      hx b (Finset.mem_insert_of_mem hb)
    have h₂ : conf (F \ D) x = shift (height (c x)) (conf ((F \ D).erase c) x) :=
      compose_eq_shift_erase P (hF.subset Finset.sdiff_subset).isFamily
        (Finset.mem_sdiff.2 ⟨hcF, hc⟩) (hx c (Finset.mem_insert_self c D))
    have e : F \ insert c D = (F \ D).erase c := by
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [h₁, h₂, shift_shift, Finset.sum_insert hc, e]

theorem regular_of_notMem (P : Facts k) {b : Cell k → Col} {x : Cell k} (h : x ∉ near (bad b)) :
    Regular (b x) := by
  by_contra h'
  exact h (near_of_irregular P h')

theorem eq_of_step (P : Facts k) {b : Cell k → Col} {x y : Cell k} (h : Step x y)
    (hx : x ∉ near (bad b)) : b x = b y := by
  by_contra hne
  obtain ⟨i, e | e⟩ := h.exists_dir
  · rw [e] at hne
    exact hx (P.near_face (w := bad b) (x := x) (i := i) hne).1
  · rw [e] at hne hx
    exact hx (P.near_face (w := bad b) (x := y) (i := i) (Ne.symm hne)).2

/-! ## One outer floor -/

/-- Away from a group the configuration of the group is regular, and removing the group shifts the
column by its height. -/
theorem outside_group (P : Facts k) (hF : Separate F) (hG : G ⊆ F) {x : Cell k}
    (hx : ∀ b ∈ G, x ∉ near (bad b)) :
    Regular (conf G x) ∧ conf F x = shift (height (conf G x)) (conf (F \ G) x) := by
  have h : ∀ b ∈ G, Regular (b x) := fun b hb ↦ regular_of_notMem P (hx b hb)
  have h₁ := conf_of_regular P (hF.subset hG) h
  rw [h₁, height_flat]
  exact ⟨⟨_, rfl⟩, conf_sdiff P hF G hG h⟩

/-- On each component of the complement of a group, its height is constant: these are its floors. -/
theorem outside_const (P : Facts k) (hG : Separate G) {x y : Cell k} (h : Step x y)
    (hx : ∀ b ∈ G, x ∉ near (bad b)) : conf G x = conf G y := by
  refine compose_congr P hG.isFamily fun b hb ↦ ?_
  rcases Finset.mem_insert.1 hb with e | hb
  · subst e
    rfl
  · exact eq_of_step P h (hx b hb)

/-- **A group stands on one outer floor.**  There is one height `T` with the following properties.
Over the group, all other groups together are flat at the height `T`, and the configuration is that
of the group alone, shifted by `T`.  Next to the group there is no wall at all; the other groups are
flat at the height `T`, and the configuration is flat too. -/
theorem exists_floor (hk : 2 ≤ k) (hF : Separate F) (hG : IsGroup plaqs (root k) F G) :
    ∃ T : ℤ,
      (∀ b ∈ G, ∀ x ∈ near (bad b),
        conf (F \ G) x = flat T ∧ conf F x = shift T (conf G x)) ∧
      ∀ b ∈ G, ∀ y ∈ near (bad b), ∀ x, dist x y ≤ 1 → (∀ c ∈ G, x ∉ near (bad c)) →
        (∀ c ∈ F, x ∉ near (bad c)) ∧ conf (F \ G) x = flat T ∧
          conf F x = flat (height (conf G x) + T) := by
  have P : Facts k := facts_of_two_le hk
  have hr := one_le_root hk
  have hp : ∀ b ∈ F, ∀ u, plaqs b u ≠ 0 ↔ u ∈ near (bad b) := fun b hb _ ↦
    plaqs_ne_zero (hF.1 b hb).config
  have hsub := hG.subset
  obtain ⟨b₁, hb₁⟩ := hG.nonempty
  obtain ⟨p, hp₁⟩ := P.nonempty (hF.1 b₁ (hsub hb₁)).wall
  obtain ⟨x₁, hx₁⟩ := exists_near P hp₁
  -- the columns of the other walls over the group
  have h₁ : ∀ c ∈ F \ G, ∀ b ∈ G, ∀ x ∈ near (bad b), Regular (c x) ∧ c x = c x₁ := by
    intro c hc b hb x hx
    obtain ⟨hcF, hcG⟩ := Finset.mem_sdiff.1 hc
    have hx' := (hp b (hsub hb) x).2 hx
    refine ⟨regular_of_notMem P fun h ↦ (hp c hcF x).2 h (hG.eq_zero hr hb hx' hcF hcG), ?_⟩
    exact hG.const hr (fun d hd ↦ chain_plaqs P (hF.1 d hd)) (f := c) hcF hcG
      (fun y z hyz hy _ ↦ eq_of_step P hyz fun h ↦ (hp c hcF y).2 h hy) hb hb₁ hx'
      ((hp b₁ (hsub hb₁) x₁).2 hx₁)
  -- where they are the same as over the group
  have h₂ : ∀ x, (∀ c ∈ F \ G, Regular (c x) ∧ c x = c x₁) →
      conf (F \ G) x = flat (∑ c ∈ F \ G, height (c x₁)) ∧
        conf F x = shift (∑ c ∈ F \ G, height (c x₁)) (conf G x) := by
    intro x hx
    have e : ∑ c ∈ F \ G, height (c x) = ∑ c ∈ F \ G, height (c x₁) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [(hx c hc).2]
    have h₃ := conf_of_regular P (hF.subset Finset.sdiff_subset) fun c hc ↦ (hx c hc).1
    have h₄ := conf_sdiff P hF (F \ G) Finset.sdiff_subset fun c hc ↦ (hx c hc).1
    rw [Finset.sdiff_sdiff_eq_self hsub, e] at h₄
    rw [e] at h₃
    exact ⟨h₃, h₄⟩
  refine ⟨∑ c ∈ F \ G, height (c x₁), fun b hb x hx ↦ h₂ x fun c hc ↦ h₁ c hc b hb x hx,
    fun b hb y hy x hxy hx ↦ ?_⟩
  -- no other wall is within distance one of the group
  have h₃ : ∀ c ∈ F \ G, ∀ z, dist z y ≤ 1 → z ∉ near (bad c) := by
    intro c hc z hz hzc
    obtain ⟨hcF, hcG⟩ := Finset.mem_sdiff.1 hc
    have hy' := (hp b (hsub hb) y).2 hy
    have hz' := (hp c hcF z).2 hzc
    have h₄ := hG.far hb hcF hcG hy' hz'
    have h₅ := hr _ (one_le_load (hsub hb) hy')
    have h₆ := hr _ (one_le_load hcF hz')
    rw [dist_comm] at h₄
    linarith
  have h₄ : ∀ c ∈ F \ G, Regular (c x) ∧ c x = c x₁ := by
    intro c hc
    have hg : ∀ j, (x j - y j).natAbs ≤ 1 := by
      have h : (gap x y : ℝ) ≤ (1 : ℕ) := by
        rw [← dist_eq_gap, Nat.cast_one]
        exact hxy
      exact gap_le_iff.1 (Nat.cast_le.1 h)
    obtain ⟨v, hv⟩ : ∃ v : Cell k, ∀ j, v j = max (x j) (y j) := ⟨_, fun _ ↦ rfl⟩
    have hvx : v ∈ (Piece.cell x).verts := fun j ↦ by
      have h₇ := hg j
      have h₈ := hv j
      have h₉ : x j ≤ v j ∧ v j ≤ x j + 1 := by omega
      exact h₉
    have hvy : v ∈ (Piece.cell y).verts := fun j ↦ by
      have h₇ := hg j
      have h₈ := hv j
      have h₉ : y j ≤ v j ∧ v j ≤ y j + 1 := by omega
      exact h₉
    have hvv : v ∈ (Piece.cell v).verts := fun j ↦ ⟨le_rfl, by omega⟩
    have hd : dist v y ≤ 1 := by
      have h : gap v y ≤ 1 := gap_le_iff.2 fun j ↦ by
        have h₇ := hg j
        have h₈ := hv j
        omega
      rw [dist_eq_gap]
      exact_mod_cast h
    have hvc : v ∉ vset (bad c) := fun h ↦ h₃ c hc v hd ⟨v, h, hvv⟩
    have h := h₁ c hc b hb y hy
    have h' := (eq_of_common_vertex hvc hvx hvy).2
    rw [h']
    exact h
  have h₅ := h₂ x h₄
  refine ⟨fun c hc ↦ ?_, h₅.1, ?_⟩
  · by_cases hcG : c ∈ G
    · exact hx c hcG
    · exact h₃ c (Finset.mem_sdiff.2 ⟨hc, hcG⟩) x hxy
  · obtain ⟨m, hm⟩ := (outside_group P hF hsub hx).1
    rw [h₅.2, hm, height_flat, P.shift_flat]

/-! ## Interfaces and families of groups -/

/-- **From an interface to its groups.**  The groups of the standard walls of a connected interface
are groups of connected standard walls, and no two of them are close. -/
theorem groups_of_interface (hk : 2 ≤ k) {a : Cell k → Col} (ha : IsConfig 0 a)
    (hi : IsInterface a) :
    Separate (family a) ∧ conf (family a) = a ∧
      (∀ G, IsGroup plaqs (root k) (family a) G →
        IsStd plaqs (root k) G ∧ ∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
      ∀ G G', IsGroup plaqs (root k) (family a) G → IsGroup plaqs (root k) (family a) G' →
        G ≠ G' → FarApart plaqs (root k) G G' := by
  have P : Facts k := facts_of_two_le hk
  have h := interface_family hk ha hi
  have h' := compose_family P ha (P.tame_zero a ha)
  rw [P.rest_zero ha] at h'
  exact ⟨⟨fun b hb ↦ (h.1 b hb).1, h.2⟩, h',
    fun G hG ↦ ⟨hG.isStd (one_le_root hk), fun b hb ↦ h.1 b (hG.subset hb)⟩,
    fun G G' hG hG' hne ↦ hG.farApart (one_le_root hk) hG' hne⟩

/-- **From groups to exactly one interface.**  Take a finite set of groups of connected standard
walls.  If the walls of each group have no common vertices, and no two of the groups are close, then
it is the set of the groups of exactly one connected interface. -/
theorem existsUnique_of_groups (hk : 2 ≤ k) {𝒢 : Finset (Finset (Cell k → Col))}
    (h₁ : ∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ Separate G ∧ ∀ b ∈ G, IsInterface b)
    (h₂ : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ≠ G' → FarApart plaqs (root k) G G') :
    ∃! a : Cell k → Col, (IsConfig 0 a ∧ IsInterface a) ∧
      ∀ G, IsGroup plaqs (root k) (family a) G ↔ G ∈ 𝒢 := by
  have hr := one_le_root hk
  have hs : ∀ b ∈ 𝒢.biUnion id, IsStandard b ∧ IsInterface b := by
    intro b hb
    obtain ⟨G, hG, hbG⟩ := Finset.mem_biUnion.1 hb
    exact ⟨(h₁ G hG).2.1.1 b hbG, (h₁ G hG).2.2 b hbG⟩
  have hd : ∀ b ∈ 𝒢.biUnion id, ∀ b' ∈ 𝒢.biUnion id, b ≠ b' →
      Disjoint (vset (bad b)) (vset (bad b')) := by
    intro b hb b' hb' hne
    obtain ⟨G, hG, hbG⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨G', hG', hbG'⟩ := Finset.mem_biUnion.1 hb'
    by_cases e : G = G'
    · rw [← e] at hbG'
      exact (h₁ G hG).2.1.2 b hbG b' hbG' hne
    · refine Set.disjoint_left.2 fun v hv hv' ↦ ?_
      have hvv : v ∈ (Piece.cell v).verts := fun j ↦ ⟨le_rfl, by omega⟩
      have hn := (plaqs_ne_zero (hs b hb).1.config).2 ⟨v, hv, hvv⟩
      have hn' := (plaqs_ne_zero (hs b' hb').1.config).2 ⟨v, hv', hvv⟩
      have h₃ := h₂ G hG G' hG' e b hbG b' hbG' v v hn hn'
      have h₄ := hr _ (one_le_load (B := G) hbG hn)
      have h₅ := hr _ (one_le_load (B := G') hbG' hn')
      rw [dist_self] at h₃
      linarith
  have hiff := isGroup_biUnion hr (fun G hG ↦ (h₁ G hG).1) h₂
  obtain ⟨a, ⟨ha, hfam⟩, huniq⟩ := existsUnique_interface hk hs hd
  refine ⟨a, ⟨ha, fun G ↦ by rw [hfam]; exact hiff G⟩, ?_⟩
  rintro a' ⟨ha', h'⟩
  refine huniq a' ⟨ha', Finset.ext fun b ↦ ?_⟩
  rw [mem_iff_exists_group (n := plaqs) (r := root k) (B := family a'), Finset.mem_biUnion]
  exact ⟨fun ⟨G, hG, hb⟩ ↦ ⟨G, (h' G).1 hG, hb⟩, fun ⟨G, hG, hb⟩ ↦ ⟨G, (h' G).2 hG, hb⟩⟩

/-! ## The groups of a set of walls, and the groups around a cell -/

/-- The wall `b` is around the cell `u`: `u` is near `b`, or `b` changes the column over `u`. -/
def Around (b : Cell k → Col) (u : Cell k) : Prop := u ∈ near (bad b) ∨ b u ≠ flat 0

/-- One of the walls of `G` is around `u`, by itself. -/
def GroupAround (G : Finset (Cell k → Col)) (u : Cell k) : Prop := ∃ b ∈ G, Around b u

/-- The groups of a finite set of walls. -/
noncomputable def groupsIn (F : Finset (Cell k → Col)) : Finset (Finset (Cell k → Col)) :=
  F.powerset.filter fun G ↦ IsGroup plaqs (root k) F G

theorem mem_groupsIn : G ∈ groupsIn F ↔ IsGroup plaqs (root k) F G := by
  rw [groupsIn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset, h⟩⟩

end ColdIsing.Groups

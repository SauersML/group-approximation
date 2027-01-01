/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BoxEnv
public import ColdIsingBox.Stepped.Confine
public import ColdIsingBox.Stepped.Box
public import ColdIsingBox.Stepped.BlockCount
public import ColdIsingBox.Stepped.BlockData
public import ColdIsingBox.Stepped.Normal

/-!
# A normal block is the step outside a square, and low (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s}

/-- The step of the left tail. -/
def Block.c₁ (B : Block r N₀ s) : ℤ := (B.u - s) / 2

/-- The step of the right tail. -/
def Block.c₂ (B : Block r N₀ s) : ℤ := (B.v - B.n - s) / 2

theorem Block.tail_left (h : B.Normal) (x : Cell 2) (hx : tm s x ≤ 0) :
    B.b x = flat (if B.c₁ ≤ x 1 then 0 else 1) := by
  rw [h.left x hx]
  change flat (if lineP 0 B.u (tm s x) < sm x then 0 else 1) = _
  have p := B.at_start.1
  have key : lineP 0 B.u (tm s x) < sm x ↔ B.c₁ ≤ x 1 := by
    unfold lineP tm sm Block.c₁
    omega
  rw [if_congr key rfl rfl]

theorem Block.tail_right (h : B.Normal) (x : Cell 2) (hx : (B.n : ℤ) ≤ tm s x) :
    B.b x = flat (if B.c₂ ≤ x 1 then 0 else 1) := by
  rw [h.right x hx]
  change flat (if lineP B.n B.v (tm s x) < sm x then 0 else 1) = _
  have p := B.at_end.1
  have key : lineP B.n B.v (tm s x) < sm x ↔ B.c₂ ≤ x 1 := by
    unfold lineP tm sm Block.c₂
    omega
  rw [if_congr key rfl rfl]

/-- The bound on the positions of the bad pieces between the ends. -/
def Block.bd (B : Block r N₀ s) (E : ℕ) : ℤ :=
  |B.u| + |B.v| + 6 * E + 4 * (E * (E + 2 + 2 * (E + 33)) : ℕ) + 40

theorem Block.bad_bound (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {p : Piece 2}
    (hp : p ∈ bad B.b) (t0 : 0 ≤ ptime s p) (tn : ptime s p ≤ B.n) :
    |sm (Walls.base p)| ≤ B.bd E := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have au := abs_le.1 (le_refl |B.u|)
  have av := abs_le.1 (le_refl |B.v|)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = E * (E + 2 + 2 * (E + 33)) := ⟨_, rfl⟩
  have bd : B.bd E = |B.u| + |B.v| + 6 * E + 4 * (D : ℤ) + 40 := by
    unfold Block.bd
    rw [hD]
  rw [bd, abs_le]
  have D0 : (0 : ℤ) ≤ D := Nat.cast_nonneg _
  have E0 : (0 : ℤ) ≤ E := Nat.cast_nonneg _
  rcases eq_or_lt_of_le tn with e | lt
  · rcases sm_tail h hp (Or.inr e.ge) with ⟨a, -⟩ | ⟨-, a⟩
    · omega
    · rw [abs_le] at a
      omega
  obtain ⟨w, hw, pw⟩ := P.exists_wall hp
  by_cases fin : w.Finite
  swap
  · have a := abs_le.1 (near_infinite h hE hw fin pw t0 lt)
    omega
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have fw := B.good.few
  have mem : single B.b w ∈ family B.b := by
    unfold family
    exact mem_image_of_mem _ ((P.mem_finWalls fw).2 ⟨hw, fin⟩)
  have e : bad (single B.b w) = w := P.bad_single ha hw fin
  have column : ∀ x, IsColumn (single B.b w x) :=
    ((isFamily_family P ha fw).standard _ mem).config.column
  have load : Groups.plaqs (single B.b w) (Walls.base p) ≠ 0 :=
    plaqs_base column (e.symm ▸ pw)
  obtain ⟨u₀, hu₀, gap⟩ := block_confined' B E hE _ mem _ load
  obtain ⟨p', hp', close⟩ := near_rest_cell hu₀
  obtain ⟨cc₁, cc₂, K, R, F⟩ := exists_frame h
  obtain ⟨W, inf, -⟩ := base_wall h F
  have bp' : p' ∈ bad B.b := P.subset W hp'
  have g0 := Groups.natAbs_le_gap (Walls.base p) u₀ 0
  have g1 := Groups.natAbs_le_gap (Walls.base p) u₀ 1
  rw [← hD] at gap
  have c0 := abs_le.1 (close 0)
  have c1 := abs_le.1 (close 1)
  have smd : |sm (Walls.base p) - sm (Walls.base p')| ≤ 2 * (D : ℤ) + 2 := by
    rw [abs_le]
    unfold sm
    omega
  have tmd : |tm s (Walls.base p) - tm s (Walls.base p')| ≤ 2 * (D : ℤ) + 2 := by
    rw [abs_le]
    unfold tm
    omega
  have pt : ∀ q : Piece 2, ptime s q ≤ tm s (Walls.base q) ∧
      tm s (Walls.base q) ≤ ptime s q + 1 := by
    intro q
    cases q with
    | cell x =>
      rw [ptime_cell]
      exact ⟨le_rfl, by change tm s x ≤ tm s x + 1; omega⟩
    | face x i =>
      change tm s x - (if i = 0 then 0 else 1) ≤ tm s x ∧
        tm s x ≤ tm s x - (if i = 0 then 0 else 1) + 1
      split_ifs <;> omega
  have t1 := pt p
  have t2 := pt p'
  rw [abs_le] at smd tmd
  have pos : |sm (Walls.base p')| ≤ |B.u| + |B.v| + 6 * E + 2 * (D : ℤ) + 30 := by
    rw [abs_le]
    by_cases out : ptime s p' < 0 ∨ (B.n : ℤ) ≤ ptime s p'
    · rcases sm_tail h bp' out with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_le] at b
        omega
      · rw [abs_le] at b
        omega
    · have a := abs_le.1 (near_infinite h hE W inf hp' (by omega) (by omega))
      omega
  rw [abs_le] at pos
  omega

/-- Between the ends, far from the axis the block is flat. -/
theorem Block.far_flat (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) (x : Cell 2)
    (t0 : 0 ≤ tm s x) (tn : tm s x ≤ B.n) (far : B.bd E + 2 < |sm x|) :
    B.b x = flat (if 0 < sm x then 0 else 1) := by
  have good : ∀ p : Piece 2, ptime s p = tm s x → B.bd E < |sm (Walls.base p)| →
      p ∉ bad B.b := fun p pt f hp ↦ by
    have := B.bad_bound h hE hp (by omega) (by omega)
    omega
  have face : ∀ (y : Cell 2) (i : Fin 2), ptime s (.face y i) = tm s x →
      B.bd E < |sm y| → B.b y = B.b (y + dir i) := by
    intro y i pt f
    by_contra ne
    exact good (.face y i) pt f ne
  have bd0 : 0 ≤ B.bd E := by
    unfold Block.bd
    positivity
  have d0 : ∀ y : Cell 2, sm (y + dir 0) = sm y + 1 ∧ tm s (y + dir 0) = tm s y + 1 := by
    intro y
    refine ⟨?_, tm_add_dir_zero y⟩
    unfold sm dir
    simp
    ring
  have d1 : ∀ y : Cell 2, sm (y + dir 1) = sm y + 1 ∧ tm s (y + dir 1) = tm s y - 1 := by
    intro y
    refine ⟨?_, tm_add_dir_one y⟩
    unfold sm dir
    simp
    ring
  have pt0 : ∀ y : Cell 2, ptime s (.face y 0) = tm s y := fun y ↦ ptime_zero y
  have pt1 : ∀ y : Cell 2, ptime s (.face y 1) = tm s y - 1 := fun y ↦ rfl
  have end_ : ∀ y : Cell 2, B.b y = flat (diagH s B.σ y) ∨
      y ∈ {z | B.b z ≠ flat (diagH s B.σ z)} := fun y ↦ by
    by_cases e : B.b y = flat (diagH s B.σ y)
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨M, hM⟩ := (B.good.near.finite.image fun z : Cell 2 ↦ |sm z|).bddAbove
  change ∀ m ∈ (fun z : Cell 2 ↦ |sm z|) '' {z | B.b z ≠ flat (diagH s B.σ z)}, m ≤ M at hM
  have farσ : ∀ z : Cell 2, M < |sm z| → B.b z = flat (diagH s B.σ z) := by
    intro z hz
    rcases end_ z with e | e
    · exact e
    · have : |sm z| ≤ M := hM _ ⟨z, e, rfl⟩
      omega
  by_cases pos : 0 < sm x
  · rw [if_pos pos]
    rw [abs_of_pos pos] at far
    have walk : ∀ k : ℕ, ∃ y : Cell 2, B.b x = B.b y ∧ sm y = sm x + 2 * k ∧ tm s y = tm s x := by
      intro k
      induction k with
      | zero => exact ⟨x, rfl, by simp, rfl⟩
      | succ k ih =>
        obtain ⟨y, e, a, b⟩ := ih
        have k0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
        have one := face y 0 (by rw [pt0, b]) (by rw [abs_of_pos (by omega)]; omega)
        have two := face (y + dir 0) 1 (by rw [pt1, (d0 y).2, b]; omega)
          (by rw [(d0 y).1, abs_of_pos (by omega)]; omega)
        refine ⟨y + dir 0 + dir 1, e.trans (one.trans two), ?_, ?_⟩
        · rw [(d1 _).1, (d0 _).1, a]
          push_cast
          ring
        · rw [(d1 _).2, (d0 _).2, b]
          ring
    obtain ⟨y, e, a, b⟩ := walk (M.toNat + (|B.σ (tm s x)|).toNat + 1)
    have σb := abs_le.1 (le_refl |B.σ (tm s x)|)
    have σ0 := abs_nonneg (B.σ (tm s x))
    rw [e, farσ y (by rw [abs_of_pos (by omega)]; omega)]
    unfold diagH
    rw [b, if_pos (by omega)]
  · rw [if_neg pos]
    have neg : sm x < 0 := by
      rw [abs_of_nonpos (by omega)] at far
      omega
    rw [abs_of_neg neg] at far
    have walk : ∀ k : ℕ, ∃ y : Cell 2, B.b x = B.b y ∧ sm y = sm x - 2 * k ∧ tm s y = tm s x := by
      intro k
      induction k with
      | zero => exact ⟨x, rfl, by simp, rfl⟩
      | succ k ih =>
        obtain ⟨y, e, a, b⟩ := ih
        have k0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
        obtain ⟨z, hz⟩ : ∃ z : Cell 2, z = y - dir 1 := ⟨_, rfl⟩
        obtain ⟨w, hw⟩ : ∃ w : Cell 2, w = z - dir 0 := ⟨_, rfl⟩
        have yz : z + dir 1 = y := by rw [hz, sub_add_cancel]
        have zw : w + dir 0 = z := by rw [hw, sub_add_cancel]
        have zs : sm z = sm y - 1 ∧ tm s z = tm s y + 1 := by
          have := d1 z
          rw [yz] at this
          omega
        have ws : sm w = sm z - 1 ∧ tm s w = tm s z - 1 := by
          have := d0 w
          rw [zw] at this
          omega
        have one := face z 1 (by rw [pt1, zs.2, b]; omega)
          (by rw [abs_of_neg (by omega)]; omega)
        have two := face w 0 (by rw [pt0, ws.2, zs.2, b]; omega)
          (by rw [abs_of_neg (by omega)]; omega)
        rw [yz] at one
        rw [zw] at two
        refine ⟨w, e.trans (one.symm.trans two.symm), ?_, by omega⟩
        push_cast
        omega
    obtain ⟨y, e, a, b⟩ := walk (M.toNat + (|B.σ (tm s x)|).toNat + 1)
    have σb := abs_le.1 (le_refl |B.σ (tm s x)|)
    have σ0 := abs_nonneg (B.σ (tm s x))
    rw [e, farσ y (by rw [abs_of_neg (by omega)]; omega)]
    unfold diagH
    rw [b, if_neg (by omega)]

/-- The half side of a square outside which the block is the step. -/
def Block.side (B : Block r N₀ s) (E : ℕ) : ℤ :=
  B.bd E + 4 * (|B.u| + |B.v| + B.n + |s|) + 10

/-- **Outside the square the block is the step.** -/
theorem Block.eq_step (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {K : ℕ}
    (hK : B.side E ≤ K) (x : Cell 2) (out : x ∉ Groups.cube (0 : Cell 2) K) :
    B.b x = flat (stepG 0 B.c₁ B.c₂ x) := by
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have au := abs_le.1 (le_refl |B.u|)
  have av := abs_le.1 (le_refl |B.v|)
  have as := abs_le.1 (le_refl |s|)
  have u0 := abs_nonneg B.u
  have v0 := abs_nonneg B.v
  have s0 := abs_nonneg s
  have bd0 : 0 ≤ B.bd E := by
    unfold Block.bd
    positivity
  have big : K < |x 0| ∨ K < |x 1| := by
    by_contra q
    refine out (Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_))
    have a := abs_le.1 (show |x 0| ≤ K by omega)
    have b := abs_le.1 (show |x 1| ≤ K by omega)
    have t : i = 0 ∨ i = 1 :=
        (Fin.forall_fin_two (p := fun k : Fin 2 ↦ k = 0 ∨ k = 1)).2
          ⟨Or.inl rfl, Or.inr rfl⟩ i
    simp only [Pi.zero_apply]
    rcases t with rfl | rfl <;> omega
  unfold Block.side at hK
  have p1 := B.at_start.1
  have p2 := B.at_end.1
  have cb₁ : -(|B.u| + |s|) ≤ B.c₁ ∧ B.c₁ ≤ |B.u| + |s| := by
    unfold Block.c₁
    omega
  have cb₂ : -(|B.v| + B.n + |s|) ≤ B.c₂ ∧ B.c₂ ≤ |B.v| + B.n + |s| := by
    unfold Block.c₂
    omega
  have tx : tm s x = x 0 - x 1 - s := rfl
  have sx : sm x = x 0 + x 1 + 1 := rfl
  have l0 := le_abs.1 (le_refl |x 0|)
  have l1 := le_abs.1 (le_refl |x 1|)
  have g : ∀ c : ℤ, (c ≤ x 1 ↔ (if x 0 ≤ 0 then B.c₁ else B.c₂) ≤ x 1) →
      B.b x = flat (if c ≤ x 1 then 0 else 1) → B.b x = flat (stepG 0 B.c₁ B.c₂ x) := by
    intro c e q
    rw [q]
    unfold stepG
    rw [if_congr e rfl rfl]
  by_cases small : |x 1| ≤ |B.u| + |B.v| + B.n + |s| + 1
  · have x1 := abs_le.1 small
    have x0 : K < |x 0| := by omega
    rcases lt_abs.1 x0 with c | c
    · refine g B.c₂ (by rw [if_neg (by omega)]) (B.tail_right h x (by omega))
    · refine g B.c₁ (by rw [if_pos (by omega)]) (B.tail_left h x (by omega))
  have x1 : |B.u| + |B.v| + B.n + |s| + 1 < |x 1| := not_le.1 small
  have same : ∀ c : ℤ, -(|B.u| + |B.v| + B.n + |s|) ≤ c → c ≤ |B.u| + |B.v| + B.n + |s| →
      (c ≤ x 1 ↔ (if x 0 ≤ 0 then B.c₁ else B.c₂) ≤ x 1) := by
    intro c c1 c2
    rcases lt_abs.1 x1 with q | q <;> split_ifs <;> omega
  by_cases left : tm s x ≤ 0
  · exact g B.c₁ (same _ (by omega) (by omega)) (B.tail_left h x left)
  by_cases right : (B.n : ℤ) ≤ tm s x
  · exact g B.c₂ (same _ (by omega) (by omega)) (B.tail_right h x right)
  have far : B.bd E + 2 < |sm x| := by
    rcases lt_abs.1 x1 with q | q
    · have : B.bd E + 2 < sm x := by omega
      exact lt_of_lt_of_le this (le_abs_self _)
    · have : B.bd E + 2 < -sm x := by omega
      exact lt_of_lt_of_le this (neg_le_abs _)
  have q := B.far_flat h hE x (by omega) (by omega) far
  have e : (0 < sm x) ↔ (if x 0 ≤ 0 then B.c₁ else B.c₂) ≤ x 1 := by
    rcases lt_abs.1 x1 with q | q <;> split_ifs <;> omega
  rw [q]
  unfold stepG
  rw [if_congr e rfl rfl]

end ColdIsing.Stepped

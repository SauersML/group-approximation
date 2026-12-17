/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.Walk
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Logic.Function.Iterate

/-!
# Common fixed points near the top of a complete chain

A group `K` acts on a complete totally ordered set `X` and preserves the order.  For a subgroup `J`
let `NearTop X J` mean that `J` has common fixed points below `⊤` that are arbitrarily close to `⊤`.

Suppose that there is a number `n` such that any two elements of `K` satisfy a nontrivial relation
of length at most `n` (`HasShortRelations`).  If two subgroups `J` and `J'` have the property
`NearTop`, then so has the subgroup that they generate (`nearTop_sup`).

The proof.  Otherwise there is some `T < ⊤` such that `J` and `J'` have no common fixed point `z`
with `T ≤ z < ⊤`.  Start at a fixed point of `J` between `T` and `⊤`, take the next fixed point of
`J'`, the next one of `J`, and so on.  This never ends, since there are fixed points of both near
`⊤`.  Between these points lie intervals without a fixed point of `J` or of `J'` (`exists_next`,
`exists_points`), and so elements of `J` and of `J'` move as many of them as we like off themselves.
This is a row, and so these two elements satisfy no relation of length at most `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

/-- There is a bound `n` such that any two elements of the group satisfy a nontrivial relation of
length at most `n`. -/
def HasShortRelations (K : Type*) [Group K] : Prop :=
  ∃ n : ℕ, ∀ y : Fin 2 → K, ∃ w : FreeGroup (Fin 2), w ≠ 1 ∧ w.toWord.length ≤ n ∧
    FreeGroup.lift y w = 1

variable {K X : Type*} [Group K] [MulAction K X] [CompleteLinearOrder X]

variable (X) in
/-- The subgroup `J` has common fixed points below `⊤` that are arbitrarily close to `⊤`. -/
def NearTop (J : Subgroup K) : Prop := ∀ x : X, x < ⊤ → ∃ z, x ≤ z ∧ z < ⊤ ∧ Fixed J z

theorem fixed_sInf (hm : Monotonic K X) {J : Subgroup K} {A : Set X} (h : ∀ x ∈ A, Fixed J x) :
    Fixed J (sInf A) :=
  fixed_of_le hm fun g hg ↦ le_sInf fun a ha ↦ (hm g _ _ (sInf_le ha)).trans_eq (h a ha g hg)

theorem fixed_sSup (hm : Monotonic K X) {J : Subgroup K} {A : Set X} (h : ∀ x ∈ A, Fixed J x) :
    Fixed J (sSup A) :=
  fixed_of_ge hm fun g hg ↦ sSup_le fun a ha ↦ (h a ha g hg).symm.trans_le (hm g _ _ (le_sSup ha))

/-- **The next fixed point.**  Let `J` and `J'` have no common fixed point from `T` on, other than
`⊤`.  After a fixed point `x` of `J` with `T ≤ x < ⊤` comes a first fixed point `z < ⊤` of `J'`, and
there is a point `c` between them such that `J'` has no fixed point in `[x, c]` and `J` has none in
`[c, z]`. -/
theorem exists_next (hm : Monotonic K X) {J J' : Subgroup K} {T : X}
    (hT : ∀ z, T ≤ z → z < ⊤ → Fixed J z → ¬ Fixed J' z) (hJ' : NearTop X J') {x : X}
    (hTx : T ≤ x) (hx : x < ⊤) (hJx : Fixed J x) :
    ∃ c z, x < c ∧ c < z ∧ z < ⊤ ∧ Fixed J' z ∧ (∀ p, x ≤ p → p ≤ c → ¬ Fixed J' p) ∧
      ∀ p, c ≤ p → p ≤ z → ¬ Fixed J p := by
  obtain ⟨z, hz⟩ : ∃ z, z = sInf {p | x ≤ p ∧ Fixed J' p} := ⟨_, rfl⟩
  have hzJ : Fixed J' z := by
    rw [hz]
    exact fixed_sInf hm fun p hp ↦ hp.2
  have hmin : ∀ p, x ≤ p → Fixed J' p → z ≤ p := by
    intro p h1 h2
    rw [hz]
    exact sInf_le ⟨h1, h2⟩
  have hxz : x ≤ z := by
    rw [hz]
    exact le_sInf fun p hp ↦ hp.1
  have hzt : z < ⊤ := by
    obtain ⟨p, h1, h2, h3⟩ := hJ' x hx
    exact (hmin p h1 h3).trans_lt h2
  have hzn : ¬ Fixed J z := fun h ↦ hT z (hTx.trans hxz) hzt h hzJ
  obtain ⟨t, ht⟩ : ∃ t, t = sSup {p | p ≤ z ∧ Fixed J p} := ⟨_, rfl⟩
  have htJ : Fixed J t := by
    rw [ht]
    exact fixed_sSup hm fun p hp ↦ hp.2
  have hmax : ∀ p, p ≤ z → Fixed J p → p ≤ t := by
    intro p h1 h2
    rw [ht]
    exact le_sSup ⟨h1, h2⟩
  have htz : t < z := by
    refine lt_of_le_of_ne ?_ fun h ↦ hzn (h ▸ htJ)
    rw [ht]
    exact sSup_le fun p hp ↦ hp.1
  obtain ⟨k, hk, hkz⟩ : ∃ k ∈ J, k • z < z := by
    by_contra hne
    exact hzn (fixed_of_ge hm fun g hg ↦ not_lt.mp fun h ↦ hne ⟨g, hg, h⟩)
  have htk : t < k • z := by
    have h := (hm.lt_iff k).mpr htz
    rwa [htJ k hk] at h
  exact ⟨k • z, z, (hmax x hxz hJx).trans_lt htk, hkz, hzt, hzJ,
    fun p h1 h2 h3 ↦ (h2.trans_lt hkz).not_ge (hmin p h1 h3),
    fun p h1 h2 h3 ↦ (htk.trans_le h1).not_ge (hmax p h2 h3)⟩

/-- A fixed point of one of the subgroups `J 0` and `J 1` between `T` and `⊤`. -/
structure Mark (J : Fin 2 → Subgroup K) (T : X) where
  /-- The number of the subgroup. -/
  i : Fin 2
  /-- The point. -/
  x : X
  /-- The point is not below `T`. -/
  le : T ≤ x
  /-- The point is not `⊤`. -/
  lt : x < ⊤
  /-- The point is fixed by the subgroup with this number. -/
  fixed : Fixed (J i) x

/-- **The endless row of fixed points** of two subgroups `J 0` and `J 1` near `⊤`. -/
theorem exists_points (hm : Monotonic K X) (J : Fin 2 → Subgroup K) (hJ : ∀ i, NearTop X (J i))
    {T : X} (hTt : T < ⊤) (hT : ∀ z, T ≤ z → z < ⊤ → Fixed (J 0) z → ¬ Fixed (J 1) z) :
    ∃ (b : ℕ → Fin 2) (s c : ℕ → X), (∀ m, s m < c m) ∧ (∀ m, c m < s (m + 1)) ∧
      (∀ m, b (m + 1) ≠ b m) ∧ (∀ m, Fixed (J (b m)) (s m)) ∧
        ∀ m z, c m ≤ z → z ≤ c (m + 1) → ¬ Fixed (J (b m)) z := by
  have hT' : ∀ i j : Fin 2, i ≠ j → ∀ z, T ≤ z → z < ⊤ → Fixed (J i) z → ¬ Fixed (J j) z := by
    intro i j hij
    exact match i, j, hij with
    | 0, 0, h => absurd rfl h
    | 0, 1, _ => hT
    | 1, 0, _ => fun z h1 h2 h3 h4 ↦ hT z h1 h2 h4 h3
    | 1, 1, h => absurd rfl h
  have hother : ∀ i : Fin 2, ∃ j : Fin 2, j ≠ i := by
    intro i
    exact match i with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
  have hstep : ∀ p : Mark J T, ∃ (c : X) (q : Mark J T), q.i ≠ p.i ∧ p.x < c ∧ c < q.x ∧
      (∀ z, p.x ≤ z → z ≤ c → ¬ Fixed (J q.i) z) ∧
        ∀ z, c ≤ z → z ≤ q.x → ¬ Fixed (J p.i) z := by
    rintro ⟨i, x, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := hother i
    obtain ⟨c, z, h4, h5, h6, h7, h8, h9⟩ := exists_next hm (hT' i j hj.symm) (hJ j) h1 h2 h3
    exact ⟨c, ⟨j, z, h1.trans (h4.trans h5).le, h6, h7⟩, hj, h4, h5, h8, h9⟩
  choose C N h1 h2 h3 h4 h5 using hstep
  obtain ⟨z, hz1, hz2, hz3⟩ := hJ 0 T hTt
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Mark J T, ∀ m, P (m + 1) = N (P m) :=
    ⟨fun m ↦ N^[m] ⟨0, z, hz1, hz2, hz3⟩, fun m ↦ Function.iterate_succ_apply' N m _⟩
  have hb : ∀ m, (P (m + 1)).i ≠ (P m).i := by
    intro m
    rw [hP]
    exact h1 (P m)
  refine ⟨fun m ↦ (P m).i, fun m ↦ (P m).x, fun m ↦ C (P m), fun m ↦ h2 (P m), ?_, hb,
    fun m ↦ (P m).fixed, ?_⟩
  · intro m
    change C (P m) < (P (m + 1)).x
    rw [hP]
    exact h3 (P m)
  · intro m z hz hz'
    change ¬ Fixed (J (P m).i) z
    rcases le_total z (P (m + 1)).x with h | h
    · rw [hP] at h
      exact h5 (P m) z hz h
    · have h6 := h4 (P (m + 1)) z h hz'
      rw [← hP] at h6
      rwa [eq_of_ne_of_ne (hb (m + 1)) (hb m).symm] at h6

/-- **Common fixed points of two subgroups.**  In a group with short relations, two subgroups with
fixed points arbitrarily close to `⊤` have common fixed points arbitrarily close to `⊤`. -/
theorem nearTop_sup (hm : Monotonic K X) (hrel : HasShortRelations K) {J J' : Subgroup K}
    (hJ : NearTop X J) (hJ' : NearTop X J') : NearTop X (J ⊔ J') := by
  intro T hTt
  by_contra hne
  have hT : ∀ z, T ≤ z → z < ⊤ → Fixed J z → ¬ Fixed J' z := fun z h1 h2 h3 h4 ↦
    hne ⟨z, h1, h2, fixed_sup h3 h4⟩
  obtain ⟨b, s, c, h1, h2, h3, h4, h5⟩ := exists_points hm ![J, J']
    (fun i ↦ match i with
      | 0 => hJ
      | 1 => hJ') hTt hT
  obtain ⟨n, hn⟩ := hrel
  have hmove : ∀ i : Fin 2, ∃ g ∈ (![J, J'] : Fin 2 → Subgroup K) i,
      ∀ m ∈ (Finset.range (2 * n + 2)).filter (fun m ↦ b m = i), Moves g (c m) (c (m + 1)) := by
    intro i
    refine exists_moving hm _ _ c (fun m ↦ c (m + 1)) fun m hmi ↦ ?_
    have hb := (Finset.mem_filter.mp hmi).2
    refine exists_smul_lt hm _ fun z hz hz' ↦ ?_
    rw [← hb]
    exact h5 m z hz hz'
  choose y hy hyM using hmove
  have hr : Row y b s c (2 * n + 2) :=
    { lt_c := h1
      c_lt := h2
      alt := h3
      fix := fun m ↦ h4 m _ (hy (b m))
      move := fun m hmM ↦ hyM (b m) m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmM, rfl⟩) }
  obtain ⟨w, hw, hwn, hwy⟩ := hn y
  exact hr.lift_ne_one hm le_rfl hw hwn hwy

end LeftOrderableLaw

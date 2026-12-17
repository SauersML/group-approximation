import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Ladders of fixed points

`X` is a complete linear order, for example the line with its two ends or the cuts of a linear order, and `X ≃o X` is the group
of its order automorphisms.

* `push`: if `f` has no fixed point in `[a, b]`, then all high powers of `f` and of its inverse move `[a, b]` off itself.
* `displace`: finitely many intervals without common fixed points of a group are moved off themselves by *one* element.
* `Ladder.exists_pow`: if the fixed points of two automorphisms alternate often enough, then high powers of the two satisfy no
  short relation.
-/

namespace GroupApproximation.OrderableLaws

variable {X : Type*} [CompleteLinearOrder X]

/-- The automorphisms that fix the point `x`. -/
def fixer (x : X) : Subgroup (X ≃o X) where
  carrier := {g | g x = x}
  mul_mem' := by
    intro a b ha hb
    have ha' : a x = x := ha
    have hb' : b x = x := hb
    show (a * b) x = x
    rw [RelIso.mul_apply, hb', ha']
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    have ha' : a x = x := ha
    have h := RelIso.inv_apply_self a x
    rw [ha'] at h
    exact h

theorem mem_fixer {g : X ≃o X} {x : X} : g ∈ fixer x ↔ g x = x := Iff.rfl

theorem inv_fix {g : X ≃o X} {x : X} (h : g x = x) : g⁻¹ x = x := (fixer x).inv_mem h

theorem exists_pow_gt {f : X ≃o X} {a b : X} (ha : a < f a) (hno : ∀ t, a ≤ t → t ≤ b → f t ≠ t) :
    ∃ N : ℕ, ∀ n, N ≤ n → b < (f ^ n) a := by
  have hs : ∀ n : ℕ, (f ^ (n + 1)) a = f ((f ^ n) a) := fun n => by rw [pow_succ', RelIso.mul_apply]
  have hle : ∀ n : ℕ, (f ^ n) a ≤ (f ^ (n + 1)) a := fun n => by
    rw [pow_succ, RelIso.mul_apply]
    exact (f ^ n).monotone ha.le
  have hm : Monotone fun n : ℕ => (f ^ n) a := monotone_nat_of_le_succ hle
  by_contra hcon
  have hb : ∀ n : ℕ, (f ^ n) a ≤ b := fun n => by
    by_contra h
    exact hcon ⟨n, fun m hnm => lt_of_lt_of_le (not_le.1 h) (hm hnm)⟩
  have hfix : f (⨆ n : ℕ, (f ^ n) a) = ⨆ n : ℕ, (f ^ n) a := by
    rw [OrderIso.map_iSup]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      rw [← hs n]
      exact le_iSup (fun n : ℕ => (f ^ n) a) (n + 1)
    · refine iSup_le fun n => le_trans (hle n) ?_
      rw [hs n]
      exact le_iSup (fun n : ℕ => f ((f ^ n) a)) n
  exact hno _ (le_iSup_of_le 0 (le_of_eq rfl)) (iSup_le hb) hfix

theorem exists_pow_lt {f : X ≃o X} {a b : X} (hb : f b < b) (hno : ∀ t, a ≤ t → t ≤ b → f t ≠ t) :
    ∃ N : ℕ, ∀ n, N ≤ n → (f ^ n) b < a := by
  have hs : ∀ n : ℕ, (f ^ (n + 1)) b = f ((f ^ n) b) := fun n => by rw [pow_succ', RelIso.mul_apply]
  have hle : ∀ n : ℕ, (f ^ (n + 1)) b ≤ (f ^ n) b := fun n => by
    rw [pow_succ, RelIso.mul_apply]
    exact (f ^ n).monotone hb.le
  have hm : Antitone fun n : ℕ => (f ^ n) b := antitone_nat_of_succ_le hle
  by_contra hcon
  have ha : ∀ n : ℕ, a ≤ (f ^ n) b := fun n => by
    by_contra h
    exact hcon ⟨n, fun m hnm => lt_of_le_of_lt (hm hnm) (not_le.1 h)⟩
  have hfix : f (⨅ n : ℕ, (f ^ n) b) = ⨅ n : ℕ, (f ^ n) b := by
    rw [OrderIso.map_iInf]
    apply le_antisymm
    · refine le_iInf fun n => le_trans ?_ (hle n)
      rw [hs n]
      exact iInf_le (fun n : ℕ => f ((f ^ n) b)) n
    · refine le_iInf fun n => ?_
      rw [← hs n]
      exact iInf_le (fun n : ℕ => (f ^ n) b) (n + 1)
  exact hno _ (le_iInf ha) (iInf_le_of_le 0 (le_of_eq rfl)) hfix

theorem push_of_lt {f : X ≃o X} {a b : X} (hab : a ≤ b) (ha : a < f a) (hno : ∀ t, a ≤ t → t ≤ b → f t ≠ t) :
    ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → b < (f ^ k) a ∨ (f ^ k) b < a := by
  obtain ⟨N₁, h₁⟩ := exists_pow_gt ha hno
  have hb : b < f b := by
    rcases lt_trichotomy (f b) b with h | h | h
    · exfalso
      have h2 : ∀ n : ℕ, (f ^ n) b ≤ b := by
        intro n
        induction n with
        | zero => exact le_of_eq rfl
        | succ n ih =>
          rw [pow_succ, RelIso.mul_apply]
          exact le_trans ((f ^ n).monotone h.le) ih
      exact absurd (h₁ N₁ le_rfl) (not_lt.2 (le_trans ((f ^ N₁).monotone hab) (h2 N₁)))
    · exact absurd h (hno b hab le_rfl)
    · exact h
  have hb' : f⁻¹ b < b := by
    have h := (f⁻¹).lt_iff_lt.2 hb
    rwa [RelIso.inv_apply_self] at h
  have hno' : ∀ t, a ≤ t → t ≤ b → f⁻¹ t ≠ t := fun t h h' e => hno t h h' (by
    have h2 := inv_fix e
    rwa [inv_inv] at h2)
  obtain ⟨N₂, h₂⟩ := exists_pow_lt hb' hno'
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · left
    rw [Int.natAbs_natCast] at hk
    rw [zpow_natCast]
    exact h₁ n (le_trans (le_max_left _ _) hk)
  · right
    rw [Int.natAbs_neg, Int.natAbs_natCast] at hk
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact h₂ n (le_trans (le_max_right _ _) hk)

/-- If `f` has no fixed point in `[a, b]`, then `f ^ k` moves `[a, b]` off itself for all `k` with large absolute value. -/
theorem push {f : X ≃o X} {a b : X} (hab : a ≤ b) (hno : ∀ t, a ≤ t → t ≤ b → f t ≠ t) :
    ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → b < (f ^ k) a ∨ (f ^ k) b < a := by
  rcases lt_or_gt_of_ne (hno a le_rfl hab) with h | h
  · have ha : a < f⁻¹ a := by
      have h1 := (f⁻¹).lt_iff_lt.2 h
      rwa [RelIso.inv_apply_self] at h1
    have hno' : ∀ t, a ≤ t → t ≤ b → f⁻¹ t ≠ t := fun t h h' e => hno t h h' (by
      have h2 := inv_fix e
      rwa [inv_inv] at h2)
    obtain ⟨N, hN⟩ := push_of_lt hab ha hno'
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN (-k) (by rwa [Int.natAbs_neg])
    rwa [inv_zpow', neg_neg] at h1
  · exact push_of_lt hab h hno

theorem ne_of_displaced {j : X ≃o X} {u v t : X} (h : j v < u ∨ v < j u) (h1 : u ≤ t) (h2 : t ≤ v) : j t ≠ t := by
  intro e
  rcases h with h | h
  · have h3 := j.monotone h2
    rw [e] at h3
    exact absurd (lt_of_le_of_lt (le_trans h1 h3) h) (lt_irrefl _)
  · have h3 := j.monotone h1
    rw [e] at h3
    exact absurd (lt_of_lt_of_le h (le_trans h3 h2)) (lt_irrefl _)

/-- **One element for many intervals.**  If finitely many intervals `[u i, v i]` contain no common fixed point of the group `J`, then
one element of `J` moves each of them off itself. -/
theorem displace (J : Subgroup (X ≃o X)) {ι : Type*} (s : Finset ι) :
    ∀ u v : ι → X, (∀ i ∈ s, u i ≤ v i ∧ ∀ t, u i ≤ t → t ≤ v i → ∃ g ∈ J, g t ≠ t) →
      ∃ j ∈ J, ∀ i ∈ s, j (v i) < u i ∨ v i < j (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun u v _ => ⟨1, J.one_mem, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert e s he ih =>
    intro u v h
    obtain ⟨huv, hno⟩ := h e (Finset.mem_insert_self e s)
    have hs : ∀ i ∈ s, u i ≤ v i ∧ ∀ t, u i ≤ t → t ≤ v i → ∃ g ∈ J, g t ≠ t :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    -- an element that carries the interval `e` to the right
    obtain ⟨f, hf, hfu⟩ : ∃ f ∈ J, v e < f (u e) := by
      by_contra hcon
      have hcon' : ∀ g ∈ J, g (u e) ≤ v e := fun g hg => not_lt.1 fun h1 => hcon ⟨g, hg, h1⟩
      have key : ∀ g ∈ J, g (⨆ j : J, (j : X ≃o X) (u e)) ≤ ⨆ j : J, (j : X ≃o X) (u e) := by
        intro g hg
        rw [OrderIso.map_iSup]
        exact iSup_le fun j => le_iSup (fun j : J => (j : X ≃o X) (u e)) (⟨g, hg⟩ * j)
      obtain ⟨g, hg, hgS⟩ := hno (⨆ j : J, (j : X ≃o X) (u e)) (le_iSup_of_le (1 : J) (le_of_eq rfl))
        (iSup_le fun j => hcon' j j.2)
      refine hgS (le_antisymm (key g hg) ?_)
      have h1 := g.monotone (key g⁻¹ (J.inv_mem hg))
      rwa [RelIso.apply_inv_self] at h1
    -- the other intervals together with their images under `f`
    obtain ⟨g, hg, hd⟩ := ih (fun i => min (u i) (f (u i))) (fun i => max (v i) (f (v i))) (by
      intro i hi
      obtain ⟨h1, h2⟩ := hs i hi
      refine ⟨le_trans (min_le_left _ _) (le_trans h1 (le_max_left _ _)), fun t ht1 ht2 => ?_⟩
      by_contra hc
      have hc' : ∀ g ∈ J, g t = t := fun g hg => not_not.1 fun h3 => hc ⟨g, hg, h3⟩
      have hft := hc' f hf
      rcases lt_or_ge t (u i) with h3 | h3
      · have h4 := f.lt_iff_lt.2 h3
        rw [hft] at h4
        exact absurd ht1 (not_le.2 (lt_min h3 h4))
      rcases lt_or_ge (v i) t with h4 | h4
      · have h5 := f.lt_iff_lt.2 h4
        rw [hft] at h5
        exact absurd ht2 (not_le.2 (max_lt h4 h5))
      obtain ⟨g, hg, hgt⟩ := h2 t h3 h4
      exact hgt (hc' g hg))
    by_cases hA : g (f (v e)) < u e ∨ v e < g (f (u e))
    · refine ⟨g * f, J.mul_mem hg hf, fun i hi => ?_⟩
      rw [RelIso.mul_apply, RelIso.mul_apply]
      rcases Finset.mem_insert.1 hi with h1 | h1
      · rw [h1]; exact hA
      · rcases hd i h1 with h2 | h2
        · exact Or.inl (lt_of_le_of_lt (g.monotone (le_max_right _ _)) (lt_of_lt_of_le h2 (min_le_left _ _)))
        · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h2 (g.monotone (min_le_right _ _))))
    · refine ⟨f⁻¹ * g, J.mul_mem (J.inv_mem hf) hg, fun i hi => ?_⟩
      rw [RelIso.mul_apply, RelIso.mul_apply]
      -- it is enough to compare `g` with `f`
      suffices h0 : g (v i) < f (u i) ∨ f (v i) < g (u i) by
        rcases h0 with h1 | h1
        · left
          have h2 := (f⁻¹).lt_iff_lt.2 h1
          rwa [RelIso.inv_apply_self] at h2
        · right
          have h2 := (f⁻¹).lt_iff_lt.2 h1
          rwa [RelIso.inv_apply_self] at h2
      rcases Finset.mem_insert.1 hi with h1 | h1
      · rw [h1]
        left
        by_contra h5
        have h6 : g (f (u e)) ≤ v e := not_lt.1 fun h7 => hA (Or.inr h7)
        have h7 : g (f (u e)) < g (v e) := lt_of_le_of_lt h6 (lt_of_lt_of_le hfu (not_lt.1 h5))
        exact absurd (g.lt_iff_lt.1 h7) (not_lt.2 hfu.le)
      · rcases hd i h1 with h2 | h2
        · exact Or.inl (lt_of_le_of_lt (g.monotone (le_max_left _ _)) (lt_of_lt_of_le h2 (min_le_right _ _)))
        · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h2 (g.monotone (min_le_left _ _))))

/-! ### Ladders -/

/-- Points `a 1 < s 1 < a 2 < s 2 < ...` such that for `0 < i < M` the automorphism `f i.bodd` has no fixed point in
`[a i, a (i + 1)]`, and the other one of the two automorphisms fixes `s i`. -/
structure Ladder (f : Bool → X ≃o X) (a s : ℕ → X) (M : ℕ) : Prop where
  left : ∀ i, a (i + 1) < s (i + 1)
  right : ∀ i, s i < a (i + 1)
  fix : ∀ i, f (!i.bodd) (s i) = s i
  ne : ∀ i, 0 < i → i < M → ∀ t, a i ≤ t → t ≤ a (i + 1) → f i.bodd t ≠ t

namespace Ladder

variable {f : Bool → X ≃o X} {a s : ℕ → X} {M : ℕ}

theorem mono (h : Ladder f a s M) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    exact le_trans ih (lt_trans (h.left r) (h.right (r + 1))).le

theorem index_eq (h : Ladder f a s M) {i m : ℕ} (hi : 0 < i) (hm : 0 < m) (h1 : a i ≤ s m) (h2 : s m ≤ a (i + 1)) : i = m := by
  rcases lt_trichotomy i m with h3 | h3 | h3
  · exfalso
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    exact absurd (le_trans h2 (h.mono (Nat.succ_pos i) h3)) (not_le.2 (h.left r))
  · exact h3
  · exfalso
    exact absurd (le_trans (h.mono (Nat.succ_pos m) h3) h1) (not_le.2 (h.right m))

/-- One number for all steps of the ladder. -/
theorem exists_step (h : Ladder f a s M) : ∃ N : ℕ, ∀ i, 0 < i → i < M → ∀ k : ℤ, k ≠ 0 →
    a (i + 1) < ((f i.bodd ^ N) ^ k) (a i) ∨ ((f i.bodd ^ N) ^ k) (a (i + 1)) < a i := by
  have h1 : ∀ i, ∃ N : ℕ, 0 < i → i < M → ∀ k : ℤ, N ≤ k.natAbs →
      a (i + 1) < (f i.bodd ^ k) (a i) ∨ (f i.bodd ^ k) (a (i + 1)) < a i := by
    intro i
    by_cases hi : 0 < i ∧ i < M
    · obtain ⟨N, hN⟩ := push (h.mono hi.1 (Nat.le_succ i)) (h.ne i hi.1 hi.2)
      exact ⟨N, fun _ _ => hN⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ hi⟩
  choose N hN using h1
  refine ⟨(Finset.range M).sup N, fun i hi hiM k hk => ?_⟩
  rw [← zpow_natCast, ← zpow_mul]
  apply hN i hi hiM
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact le_trans (Finset.le_sup (Finset.mem_range.2 hiM)) (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hk))

/-- A power of the automorphism that belongs to the interval `i` carries it into one of the two neighbours. -/
theorem step (h : Ladder f a s M) {N : ℕ} (hN : ∀ i, 0 < i → i < M → ∀ k : ℤ, k ≠ 0 →
    a (i + 1) < ((f i.bodd ^ N) ^ k) (a i) ∨ ((f i.bodd ^ N) ^ k) (a (i + 1)) < a i)
    {i : ℕ} (hi : 1 < i) (hiM : i < M) {k : ℤ} (hk : k ≠ 0) {q : X} (h1 : a i ≤ q) (h2 : q ≤ a (i + 1)) :
    ∃ i' : ℕ, i'.bodd = !i.bodd ∧ (a i' ≤ ((f i.bodd ^ N) ^ k) q ∧ ((f i.bodd ^ N) ^ k) q ≤ a (i' + 1)) ∧
      i ≤ i' + 1 ∧ i' ≤ i + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  have hfix : ∀ x, f (r + 1).bodd x = x → ((f (r + 1).bodd ^ N) ^ k) x = x := fun x hx =>
    (fixer x).zpow_mem ((fixer x).pow_mem hx N) k
  have hs1 : ((f (r + 1).bodd ^ N) ^ k) (s (r + 1 + 1)) = s (r + 1 + 1) := hfix _ (by
    have h3 := h.fix (r + 1 + 1)
    rwa [Nat.bodd_succ, Bool.not_not] at h3)
  have hs2 : ((f (r + 1).bodd ^ N) ^ k) (s r) = s r := hfix _ (by
    have h3 := h.fix r
    rwa [← Nat.bodd_succ] at h3)
  rcases hN (r + 1) (Nat.succ_pos r) hiM k hk with h3 | h3
  · refine ⟨r + 1 + 1, Nat.bodd_succ _, ⟨?_, ?_⟩, by omega, by omega⟩
    · exact (lt_of_lt_of_le h3 (((f (r + 1).bodd ^ N) ^ k).monotone h1)).le
    · refine le_trans (((f (r + 1).bodd ^ N) ^ k).monotone (le_trans h2 (h.left (r + 1)).le)) ?_
      rw [hs1]
      exact (h.right (r + 1 + 1)).le
  · refine ⟨r, by rw [Nat.bodd_succ, Bool.not_not], ⟨?_, ?_⟩, by omega, by omega⟩
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      refine le_trans (h.left r').le ?_
      rw [← hs2]
      exact ((f (r' + 1 + 1).bodd ^ N) ^ k).monotone (le_trans (h.right (r' + 1)).le h1)
    · exact (lt_of_le_of_lt (((f (r + 1).bodd ^ N) ^ k).monotone h2) h3).le

/-- The element that belongs to a letter of a word. -/
def letter {G : Type*} [Group G] (F : Bool → G) (x : Bool × Bool) : G := cond x.2 (F x.1) (F x.1)⁻¹

/-- **The walk.**  A reduced word is applied to the point `s m`, letter by letter.  The point walks along the ladder. -/
theorem walk (h : Ladder f a s M) {N : ℕ} (hN : ∀ i, 0 < i → i < M → ∀ k : ℤ, k ≠ 0 →
    a (i + 1) < ((f i.bodd ^ N) ^ k) (a i) ∨ ((f i.bodd ^ N) ^ k) (a (i + 1)) < a i)
    {L m : ℕ} (hm : L < m) (hM : m + L < M) :
    ∀ (l : List (Bool × Bool)) (x : Bool × Bool), FreeGroup.IsReduced (x :: l) →
      ((x :: l).getLast (List.cons_ne_nil x l)).1 = m.bodd → l.length < L →
      ∃ (i : ℕ) (q : X) (k : ℤ), i.bodd = x.1 ∧ (a i ≤ q ∧ q ≤ a (i + 1)) ∧
        (k ≠ 0 ∧ (x.2 = true → 0 < k) ∧ (x.2 = false → k < 0)) ∧
        ((x :: l).map (letter fun b => f b ^ N)).prod (s m) = ((f x.1 ^ N) ^ k) q ∧
        m ≤ i + l.length ∧ i ≤ m + l.length := by
  -- the first letter that is applied to a point
  have start : ∀ (x : Bool × Bool) (p : X), ∃ k : ℤ, (k ≠ 0 ∧ (x.2 = true → 0 < k) ∧ (x.2 = false → k < 0)) ∧
      letter (fun b => f b ^ N) x p = ((f x.1 ^ N) ^ k) p := by
    rintro ⟨b, c⟩ p
    cases c
    · refine ⟨-1, ⟨by omega, fun h1 => by simp at h1, fun _ => by omega⟩, ?_⟩
      rw [zpow_neg_one]; rfl
    · refine ⟨1, ⟨by omega, fun _ => by omega, fun h1 => by simp at h1⟩, ?_⟩
      rw [zpow_one]; rfl
  intro l
  induction l with
  | nil =>
    intro x _ hx _
    obtain ⟨k, hk, hkp⟩ := start x (s m)
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    refine ⟨r + 1, s (r + 1), k, ?_, ⟨(h.left r).le, (h.right (r + 1)).le⟩, hk, ?_, le_rfl, le_rfl⟩
    · exact hx.symm
    · rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hkp
  | cons y l ih =>
    intro x hred hx hl
    rw [List.length_cons] at hl
    obtain ⟨hxy, hred'⟩ := FreeGroup.isReduced_cons_cons.1 hred
    rw [List.getLast_cons_cons] at hx
    obtain ⟨i, q, k, hi, hq, hk, hev, h1, h2⟩ := ih y hred' hx (by omega)
    have hprod : ((x :: y :: l).map (letter fun b => f b ^ N)).prod (s m)
        = letter (fun b => f b ^ N) x (((f y.1 ^ N) ^ k) q) := by
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, hev]
    rw [hprod, List.length_cons]
    by_cases hb : x.1 = y.1
    · -- the same letter again
      have hc := hxy hb
      obtain ⟨b, c⟩ := x
      obtain ⟨b', c'⟩ := y
      dsimp only at hb hc hk hi ⊢
      subst hb
      subst hc
      cases c
      · have h3 := hk.2.2 rfl
        refine ⟨i, q, -1 + k, hi, hq, ⟨by omega, fun h4 => by simp at h4, fun _ => by omega⟩, ?_, by omega, by omega⟩
        rw [zpow_add, zpow_neg_one, RelIso.mul_apply]
        rfl
      · have h3 := hk.2.1 rfl
        refine ⟨i, q, 1 + k, hi, hq, ⟨by omega, fun _ => by omega, fun h4 => by simp at h4⟩, ?_, by omega, by omega⟩
        rw [zpow_add, zpow_one, RelIso.mul_apply]
        rfl
    · -- the other letter
      rw [← hi]
      obtain ⟨i', hi', hp, h3, h4⟩ := h.step hN (i := i) (by omega) (by omega) hk.1 hq.1 hq.2
      obtain ⟨k', hk', hkp⟩ := start x (((f i.bodd ^ N) ^ k) q)
      refine ⟨i', _, k', ?_, hp, hk', hkp, by omega, by omega⟩
      rw [hi', hi]
      revert hb
      cases x.1 <;> cases y.1 <;> simp

/-- **A long ladder excludes short relations.** -/
theorem exists_pow (h : Ladder f a s M) (L : ℕ) (hL : 2 * L + 3 ≤ M) : ∃ N : ℕ, ∀ w : FreeGroup Bool, w ≠ 1 →
    w.toWord.length ≤ L → FreeGroup.lift (fun b => f b ^ N) w ≠ 1 := by
  obtain ⟨N, hN⟩ := h.exists_step
  refine ⟨N, fun w hw hwL hw1 => ?_⟩
  have hne : w.toWord ≠ [] := fun e => hw (FreeGroup.toWord_eq_nil_iff.1 e)
  have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  have hev : (w.toWord.map (letter fun b => f b ^ N)).prod = 1 := by
    rw [← hw1]
    conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
    rfl
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
  rw [hxl] at hred hev hwL
  rw [List.length_cons] at hwL
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, L < m ∧ m + L < M ∧ ((x :: l).getLast (List.cons_ne_nil x l)).1 = m.bodd := by
    by_cases h1 : ((x :: l).getLast (List.cons_ne_nil x l)).1 = (L + 1).bodd
    · exact ⟨L + 1, by omega, by omega, h1⟩
    · refine ⟨L + 2, by omega, by omega, ?_⟩
      rw [Nat.bodd_succ]
      revert h1
      cases ((x :: l).getLast (List.cons_ne_nil x l)).1 <;> cases (L + 1).bodd <;> simp
  obtain ⟨i, q, k, hi, hq, hk, hp, h1, h2⟩ := h.walk hN hm1 hm2 l x hred hm3 (by omega)
  rw [hev, RelIso.one_apply, ← hi] at hp
  by_cases hb : i.bodd = m.bodd
  · obtain ⟨i', hi', hp', h3, h4⟩ := h.step hN (i := i) (by omega) (by omega) hk.1 hq.1 hq.2
    rw [← hp] at hp'
    have h5 := h.index_eq (i := i') (m := m) (by omega) (by omega) hp'.1 hp'.2
    rw [h5, ← hb] at hi'
    revert hi'
    cases i.bodd <;> simp
  · have hfm : f i.bodd (s m) = s m := by
      have h3 := h.fix m
      have h4 : (!m.bodd) = i.bodd := by
        revert hb
        cases i.bodd <;> cases m.bodd <;> simp
      rwa [h4] at h3
    have h5 : ((f i.bodd ^ N) ^ k) (s m) = s m := (fixer (s m)).zpow_mem ((fixer (s m)).pow_mem hfm N) k
    have h6 : s m = q := ((f i.bodd ^ N) ^ k).injective (h5.trans hp)
    have h7 := h.index_eq (i := i) (m := m) (by omega) (by omega) (h6 ▸ hq.1) (h6 ▸ hq.2)
    exact hb (by rw [h7])

end Ladder

end GroupApproximation.OrderableLaws

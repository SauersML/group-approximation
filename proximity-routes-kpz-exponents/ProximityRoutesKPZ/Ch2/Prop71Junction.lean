/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Geometry
public import ProximityRoutesKPZ.Routes

/-!
# Short junctions

Two points of `V` at distance `< D` are joined by short hops of the relative neighbourhood graph
inside a disc of radius `ρ`, unless there is a long chain of decreasing steps. A set `H` of points
of `V` which is joined in advance (the highway) counts for at most every second point of the chain.
-/

@[expose] public section

set_option autoImplicit false

open Metric Set Relation

namespace ProximityRoutesKPZ
namespace P71

/-- A short edge of the relative neighbourhood graph inside the disc `closedBall x ρ`. -/
noncomputable def Hop (V : Set ℂ) (x : ℂ) (ρ D : ℝ) (a b : ℂ) : Prop :=
  a ∈ V ∧ b ∈ V ∧ rngAdj V a b ∧ dist a b < D ∧ dist x a ≤ ρ ∧ dist x b ≤ ρ

variable {V H : Set ℂ} {x : ℂ} {ρ D : ℝ} {m : ℕ}

lemma hop_symm {a b : ℂ} (h : Hop V x ρ D a b) : Hop V x ρ D b a := by
  obtain ⟨ha, hb, ⟨hne, hd⟩, hlt, h1, h2⟩ := h
  refine ⟨hb, ha, ⟨hne.symm, ?_⟩, by rwa [dist_comm], h2, h1⟩
  rwa [dist_comm b a, inter_comm]

lemma joined_symm {a b : ℂ} (h : ReflTransGen (Hop V x ρ D) a b) :
    ReflTransGen (Hop V x ρ D) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.head (hop_symm h) ih

/-- A chain of `m + 1` points of `V` outside `H` with decreasing steps, where each step starts at
the previous point or at a point of `H` near it. -/
noncomputable def WChain (V H : Set ℂ) (D : ℝ) (x : ℂ) (ρ : ℝ) (m : ℕ) : Prop :=
  ∃ (y : Fin (m + 1) → ℂ) (a : Fin m → ℂ), Function.Injective y ∧ (∀ i, y i ∈ V ∧ y i ∉ H) ∧
    dist x (y 0) ≤ ρ ∧
    (∀ i : Fin m, a i = y i.castSucc ∨ (a i ∈ H ∧ dist (y i.castSucc) (a i) < D)) ∧
    (∀ i j, a i ∈ H → a i = a j → i = j) ∧
    (∀ i : Fin m, dist (a i) (y i.succ) < D) ∧
    StrictAnti fun i : Fin m => dist (a i) (y i.succ)

/-- Two pairs of points have a common point. -/
noncomputable def Shares (p q : ℂ × ℂ) : Prop := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

/-- From a chain in which no two consecutive points are in `H` one gets a `WChain`. -/
lemma wchain_of_chain (z : ℕ → ℂ) (hinj : ∀ i ≤ 2 * m + 1, ∀ j ≤ 2 * m + 1, z i = z j → i = j)
    (hV : ∀ i ≤ 2 * m + 1, z i ∈ V) (hH : ∀ i < 2 * m + 1, z i ∈ H → z (i + 1) ∉ H)
    (hstep : ∀ i < 2 * m + 1, dist (z i) (z (i + 1)) < D)
    (hanti : ∀ i j, i < j → j < 2 * m + 1 → dist (z j) (z (j + 1)) < dist (z i) (z (i + 1)))
    (h0 : ∀ i ≤ 1, dist x (z i) ≤ ρ) : WChain V H D x ρ m := by
  classical
  let idx : ℕ → ℕ := fun n => Nat.rec (if z 0 ∈ H then 1 else 0)
    (fun _ k => if z (k + 1) ∈ H then k + 2 else k + 1) n
  have idx0 : idx 0 = if z 0 ∈ H then 1 else 0 := rfl
  have idxs : ∀ n, idx (n + 1) = if z (idx n + 1) ∈ H then idx n + 2 else idx n + 1 :=
    fun n => rfl
  have bound : ∀ n, idx n ≤ 2 * n + 1 := by
    intro n
    induction n with
    | zero => rw [idx0]; split_ifs <;> omega
    | succ n ih => rw [idxs]; split_ifs <;> omega
  have mono : StrictMono idx := strictMono_nat_of_lt_succ fun n => by
    rw [idxs]; split_ifs <;> omega
  have notH : ∀ n ≤ m, z (idx n) ∉ H := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [idx0]
      split_ifs with h
      · exact hH 0 (by omega) h
      · exact h
    | succ n ih =>
      intro hn
      have hb := bound n
      rw [idxs]
      split_ifs with h
      · exact hH (idx n + 1) (by omega) h
      · exact h
  have le : ∀ i : Fin (m + 1), idx i ≤ 2 * m + 1 := fun i =>
    (bound i).trans (by have := i.2; omega)
  have lt : ∀ i : Fin m, idx i + 1 ≤ 2 * m + 1 := fun i => by
    have := bound i
    have := i.2
    omega
  set y : Fin (m + 1) → ℂ := fun i => z (idx i) with hy
  set a : Fin m → ℂ := fun i => if z (idx i + 1) ∈ H then z (idx i + 1) else z (idx i) with ha
  -- the step which ends at `y (i + 1)`
  have key : ∀ i : Fin m, ∃ k, k < 2 * m + 1 ∧ a i = z k ∧ y i.succ = z (k + 1) ∧
      idx i ≤ k ∧ k < idx (i.val + 1) := by
    intro i
    have h1 : idx (i.val + 1) ≤ 2 * m + 1 :=
      (bound (i.val + 1)).trans (by have := i.2; omega)
    have e : y i.succ = z (idx (i.val + 1)) := by simp [hy]
    by_cases h : z (idx i + 1) ∈ H
    · have e2 : idx (i.val + 1) = idx i + 2 := by rw [idxs, if_pos h]
      refine ⟨idx i + 1, by omega, by simp [ha, h], by rw [e, e2], by omega, by omega⟩
    · have e2 : idx (i.val + 1) = idx i + 1 := by rw [idxs, if_neg h]
      refine ⟨idx i, by omega, by simp [ha, h], by rw [e, e2], le_rfl, by omega⟩
  have aH : ∀ i : Fin m, a i ∈ H → z (idx i + 1) ∈ H ∧ a i = z (idx i + 1) := by
    intro i hi
    by_cases h : z (idx i + 1) ∈ H
    · exact ⟨h, by simp [ha, h]⟩
    · have e : a i = z (idx i) := by simp [ha, h]
      rw [e] at hi
      exact (notH i i.2.le hi).elim
  refine ⟨y, a, fun i j h => ?_, fun i => ⟨hV _ (le i), notH i (Nat.le_of_lt_succ i.2)⟩,
    ?_, fun i => ?_, fun i j hi h => ?_, fun i => ?_, fun i j hij => ?_⟩
  · exact Fin.ext (mono.injective (hinj _ (le i) _ (le j) h))
  · exact h0 _ (bound 0)
  · by_cases h : z (idx i + 1) ∈ H
    · refine Or.inr ⟨by simpa [ha, h] using h, ?_⟩
      have e : a i = z (idx i + 1) := by simp [ha, h]
      rw [e]
      have := lt i
      exact hstep (idx i) (by omega)
    · exact Or.inl (by simp [ha, hy, h])
  · obtain ⟨_, ei⟩ := aH i hi
    have hj : a j ∈ H := h ▸ hi
    obtain ⟨_, ej⟩ := aH j hj
    have := hinj _ (lt i) _ (lt j) (ei.symm.trans (h.trans ej))
    exact Fin.ext (mono.injective (by omega))
  · obtain ⟨k, hk, e1, e2, -, -⟩ := key i
    rw [e1, e2]
    exact hstep k hk
  · obtain ⟨k, hk, e1, e2, -, hk2⟩ := key i
    obtain ⟨l, hl, f1, f2, hl1, -⟩ := key j
    change dist (a j) (y j.succ) < dist (a i) (y i.succ)
    rw [e1, e2, f1, f2]
    refine hanti k l ?_ hl
    have : idx (i.val + 1) ≤ idx j := mono.monotone (Nat.succ_le_of_lt hij)
    omega

/-- **The junction lemma.** -/
theorem joined (hfin : (V ∩ closedBall x ρ).Finite) (hD : 0 < D) (hρ : (2 * m + 5) * D ≤ ρ)
    (hH : ∀ a ∈ H, ∀ b ∈ H, dist a b < D → dist x a ≤ ρ - D →
      ReflTransGen (Hop V x ρ D) a b)
    (hno : ¬ WChain V H D x ρ m) {b : ℂ} (hxV : x ∈ V) (hb : b ∈ V) (h : dist x b < D) :
    ReflTransGen (Hop V x ρ D) x b := by
  classical
  by_contra hcon
  refine hno ?_
  set J := ReflTransGen (Hop V x ρ D) with hJ
  set len : ℂ × ℂ → ℝ := fun p => dist p.1 p.2 with hlen
  set Bad : ℂ × ℂ → Prop := fun p => p.1 ∈ V ∧ p.2 ∈ V ∧ len p < D ∧ ¬ J p.1 p.2 with hBad
  set C : ℂ × ℂ → Set (ℂ × ℂ) := fun q => {p | Bad p ∧ Shares p q ∧ len p < len q} with hC
  set next : ℂ × ℂ → ℂ × ℂ := fun q =>
    if h : ∃ p ∈ C q, ∀ p' ∈ C q, len p ≤ len p' then h.choose else q with hnext
  set q : ℕ → ℂ × ℂ := fun n => next^[n] (x, b) with hq
  have qs : ∀ n, q (n + 1) = next (q n) := fun n => Function.iterate_succ_apply' next n _
  set N := 2 * m + 1 with hN
  have hρ' : ((N : ℝ) + 4) * D ≤ ρ := by
    refine le_trans (le_of_eq ?_) hρ
    rw [hN]; push_cast; ring
  set Near : ℕ → ℂ × ℂ → Prop := fun n p =>
    dist x p.1 ≤ (n + 1) * D ∧ dist x p.2 ≤ (n + 1) * D with hNear
  have sh : ∀ n p r, Shares p r → len p < D → Near n r → Near (n + 1) p := by
    intro n p r hs hl ⟨h1, h2⟩
    have e : ((n + 1 : ℕ) + 1 : ℝ) * D = (n + 1) * D + D := by push_cast; ring
    have t1 := dist_triangle x p.1 p.2
    have t2 := dist_triangle x p.2 p.1
    rw [dist_comm p.2 p.1] at t2
    change dist p.1 p.2 < D at hl
    change dist x p.1 ≤ _ ∧ dist x p.2 ≤ _
    rw [e]
    rcases hs with h | h | h | h
    · have : dist x p.1 ≤ (n + 1) * D := h ▸ h1
      exact ⟨by linarith, by linarith⟩
    · have : dist x p.1 ≤ (n + 1) * D := h ▸ h2
      exact ⟨by linarith, by linarith⟩
    · have : dist x p.2 ≤ (n + 1) * D := h ▸ h1
      exact ⟨by linarith, by linarith⟩
    · have : dist x p.2 ≤ (n + 1) * D := h ▸ h2
      exact ⟨by linarith, by linarith⟩
  have inv : ∀ n ≤ N + 1, Bad (q n) ∧ Near n (q n) ∧
      (∀ k, n = k + 1 → q n ∈ C (q k) ∧ ∀ p ∈ C (q k), len (q n) ≤ len p) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨⟨hxV, hb, h, hcon⟩, ⟨?_, ?_⟩, fun k hk => by omega⟩
      · change dist x x ≤ _
        rw [dist_self]; positivity
      · change dist x b ≤ _
        simpa using h.le
    | succ n ih =>
      intro hn
      obtain ⟨hbad, hnear, -⟩ := ih (by omega)
      have hρn : ((n : ℝ) + 3) * D ≤ ρ := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hD.le) hρ'
        have : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
        linarith
      have hne : (C (q n)).Nonempty := by
        obtain ⟨⟨u, v⟩, hqn⟩ : ∃ p, q n = p := ⟨_, rfl⟩
        rw [hqn] at hbad hnear ⊢
        obtain ⟨hu, hv, hl, hnj⟩ := hbad
        change u ∈ V at hu
        change v ∈ V at hv
        change dist u v < D at hl
        have huv : u ≠ v := fun e => hnj (show J u v from e ▸ ReflTransGen.refl)
        have hu1 : dist x u ≤ (n + 1) * D := hnear.1
        have hv1 : dist x v ≤ (n + 1) * D := hnear.2
        have hule : dist x u ≤ ρ := by linarith
        have hvle : dist x v ≤ ρ := by linarith
        have hadj : ¬ rngAdj V u v := fun hr =>
          hnj (ReflTransGen.single ⟨hu, hv, hr, hl, hule, hvle⟩)
        have : ¬ Disjoint (ball u (dist u v) ∩ ball v (dist u v)) V := fun hd => hadj ⟨huv, hd⟩
        obtain ⟨p, ⟨hp1, hp2⟩, hpV⟩ := not_disjoint_iff.1 this
        rw [mem_ball, dist_comm] at hp1 hp2
        rw [dist_comm] at hp2
        by_cases h1 : J u p
        · have h2 : ¬ J p v := fun h2 => hnj (h1.trans h2)
          exact ⟨(p, v), ⟨hpV, hv, hp2.trans hl, h2⟩, Or.inr (Or.inr (Or.inr rfl)), hp2⟩
        · exact ⟨(u, p), ⟨hu, hpV, hp1.trans hl, h1⟩, Or.inl rfl, hp1⟩
      have hCfin : (C (q n)).Finite := by
        refine (hfin.prod hfin).subset fun p hp => ?_
        obtain ⟨⟨h1, h2, h3, -⟩, hs, -⟩ := hp
        have := sh n p (q n) hs h3 hnear
        have e : ((n + 1 : ℕ) + 1 : ℝ) * D ≤ ρ := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ hD.le) hρn
          push_cast; linarith
        exact ⟨⟨h1, mem_closedBall'.2 (this.1.trans e)⟩, ⟨h2, mem_closedBall'.2 (this.2.trans e)⟩⟩
      have hex : ∃ p ∈ C (q n), ∀ p' ∈ C (q n), len p ≤ len p' := by
        obtain ⟨p, hp, hmin⟩ := hCfin.exists_minimalFor len _ hne
        refine ⟨p, hp, fun p' hp' => ?_⟩
        rcases le_total (len p) (len p') with h | h
        · exact h
        · exact hmin hp' h
      have e : q (n + 1) = hex.choose := by
        rw [qs]
        exact dif_pos hex
      have spec := hex.choose_spec
      rw [← e] at spec
      refine ⟨spec.1.1, sh n _ _ spec.1.2.1 spec.1.1.2.2.1 hnear, fun k hk => ?_⟩
      obtain rfl : n = k := by omega
      exact spec
  have step : ∀ k ≤ N, q (k + 1) ∈ C (q k) ∧ ∀ p ∈ C (q k), len (q (k + 1)) ≤ len p :=
    fun k hk => (inv (k + 1) (by omega)).2.2 k rfl
  have anti : ∀ i j, i < j → j ≤ N + 1 → len (q j) < len (q i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; exact (step i (by omega)).1.2.2
    | succ j hj ih =>
      intro hjn
      exact (step j (by omega)).1.2.2.trans (ih (by omega))
  -- only consecutive pairs have common points
  have far : ∀ k j, k + 2 ≤ j → j ≤ N + 1 → ¬ Shares (q j) (q k) := by
    intro k j hkj hj hs
    have h1 := (step k (by omega)).2 (q j) ⟨(inv j hj).1, hs, anti k j (by omega) hj⟩
    exact absurd (anti (k + 1) j (by omega) hj) (not_lt.2 h1)
  have hz : ∀ k, ∃ z, k ≤ N → (z = (q k).1 ∨ z = (q k).2) ∧
      (z = (q (k + 1)).1 ∨ z = (q (k + 1)).2) := by
    intro k
    by_cases hk : k ≤ N
    swap
    · exact ⟨0, fun h => (hk h).elim⟩
    rcases (step k hk).1.2.1 with h | h | h | h
    · exact ⟨_, fun _ => ⟨Or.inl h, Or.inl rfl⟩⟩
    · exact ⟨_, fun _ => ⟨Or.inr h, Or.inl rfl⟩⟩
    · exact ⟨_, fun _ => ⟨Or.inl h, Or.inr rfl⟩⟩
    · exact ⟨_, fun _ => ⟨Or.inr h, Or.inr rfl⟩⟩
  choose z hz using hz
  have meet : ∀ (w : ℂ) (p r : ℂ × ℂ), w = p.1 ∨ w = p.2 → w = r.1 ∨ w = r.2 → Shares p r := by
    intro w p r hp hr
    rcases hp with hp | hp <;> rcases hr with hr | hr
    · exact Or.inl (hp.symm.trans hr)
    · exact Or.inr (Or.inl (hp.symm.trans hr))
    · exact Or.inr (Or.inr (Or.inl (hp.symm.trans hr)))
    · exact Or.inr (Or.inr (Or.inr (hp.symm.trans hr)))
  have zne : ∀ k l, k < l → l ≤ N → z k ≠ z l := by
    intro k l hkl hl e
    have h1 := (hz k (by omega)).1
    have h2 := (hz l hl).2
    rw [← e] at h2
    exact far k (l + 1) (by omega) (by omega) (meet _ _ _ h2 h1)
  have zinj : ∀ i ≤ N, ∀ j ≤ N, z i = z j → i = j := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (zne i j h hj e).elim
    · exact h
    · exact (zne j i h hi e.symm).elim
  have zd : ∀ k < N, dist (z k) (z (k + 1)) = len (q (k + 1)) := by
    intro k hk
    have hne := zne k (k + 1) (by omega) (by omega)
    have h1 := (hz k (by omega)).2
    have h2 := (hz (k + 1) (by omega)).1
    change dist (z k) (z (k + 1)) = dist (q (k + 1)).1 (q (k + 1)).2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
    · exact (hne (h1.trans h2.symm)).elim
  have zmem : ∀ k ≤ N, z k ∈ V ∧ dist x (z k) ≤ (k + 1) * D := by
    intro k hk
    obtain ⟨hbad, hnear, -⟩ := inv k (by omega)
    rcases (hz k hk).1 with h | h <;> rw [h]
    · exact ⟨hbad.1, hnear.1⟩
    · exact ⟨hbad.2.1, hnear.2⟩
  refine wchain_of_chain z zinj (fun k hk => (zmem k hk).1) (fun k hk h1 h2 => ?_)
    (fun k hk => ?_) (fun i j hij hj => ?_) fun k hk => ?_
  · obtain ⟨hbad, hnear, -⟩ := inv (k + 1) (by omega)
    have hl : dist (z k) (z (k + 1)) < D := by rw [zd k hk]; exact hbad.2.2.1
    have near : ∀ w ∈ ({(q (k + 1)).1, (q (k + 1)).2} : Set ℂ), dist x w ≤ ρ - D := by
      intro w hw
      have e : ((k + 1 : ℕ) + 1 : ℝ) * D ≤ ρ - D := by
        have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        have := mul_le_mul_of_nonneg_right (show ((k + 1 : ℕ) + 1 : ℝ) + 1 ≤ N + 4 by
          push_cast; linarith) hD.le
        linarith
      rcases hw with rfl | rfl
      · exact hnear.1.trans e
      · exact hnear.2.trans e
    have hzk : z k ∈ ({(q (k + 1)).1, (q (k + 1)).2} : Set ℂ) := (hz k (by omega)).2
    have hzk1 : z (k + 1) ∈ ({(q (k + 1)).1, (q (k + 1)).2} : Set ℂ) := (hz (k + 1) (by omega)).1
    have j1 : J (z k) (z (k + 1)) := hH _ h1 _ h2 hl (near _ hzk)
    have hne := zne k (k + 1) (by omega) (by omega)
    apply hbad.2.2.2
    change J (q (k + 1)).1 (q (k + 1)).2
    rcases hzk with a | a <;> rcases hzk1 with b' | b'
    · exact (hne (a.trans b'.symm)).elim
    · rw [a, b'] at j1; exact j1
    · rw [a, b'] at j1; exact joined_symm j1
    · exact (hne (a.trans b'.symm)).elim
  · rw [zd k hk]
    exact (inv (k + 1) (by omega)).1.2.2.1
  · rw [zd j hj, zd i (hij.trans hj)]
    exact anti (i + 1) (j + 1) (by omega) (by omega)
  · refine (zmem k (by omega)).2.trans (le_trans (mul_le_mul_of_nonneg_right ?_ hD.le) hρ')
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith

/-- A junction as a short route. -/
theorem short_route (hfin : (V ∩ closedBall x ρ).Finite) (hD : 0 < D) (hρ : 0 ≤ ρ) {b : ℂ}
    (hxV : x ∈ V) (h : ReflTransGen (Hop V x ρ D) x b) :
    ∃ l : List ℂ, l.IsChain (Hop V x ρ D) ∧ l.head? = some x ∧ l.getLast? = some b ∧
      (∀ v ∈ l, v ∈ V) ∧ pathLength l ≤ D * (V ∩ closedBall x ρ).ncard := by
  classical
  obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  obtain ⟨m, mc, mn, mh, ml, -, -⟩ := exists_nodup_chain (x :: l) hc
  have hmem : ∀ (l : List ℂ) (a : ℂ), a ∈ V → dist x a ≤ ρ → (a :: l).IsChain (Hop V x ρ D) →
      ∀ v ∈ a :: l, v ∈ V ∩ closedBall x ρ := by
    intro l
    induction l with
    | nil =>
      intro a ha hd _ v hv
      rw [List.mem_singleton] at hv
      exact hv ▸ ⟨ha, mem_closedBall'.2 hd⟩
    | cons c l ih =>
      intro a ha hd hch v hv
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨ha, mem_closedBall'.2 hd⟩
      · exact ih c hch.1.2.1 hch.1.2.2.2.2.2 hch.2 v hv
  have mh' : m.head? = some x := by rw [mh]; rfl
  have ml' : m.getLast? = some b := by
    rw [ml, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl]
  have mem : ∀ v ∈ m, v ∈ V ∩ closedBall x ρ := by
    cases m with
    | nil => simp at mh'
    | cons c m =>
      obtain rfl : c = x := by simpa using mh'
      exact hmem m c hxV (by rwa [dist_self]) mc
  have len : ∀ (l : List ℂ), l.IsChain (Hop V x ρ D) → pathLength l ≤ D * l.length := by
    intro l
    induction l with
    | nil => intro _; simp [pathLength]
    | cons a l ih =>
      intro hch
      cases l with
      | nil => simp [pathLength, hD.le]
      | cons c l =>
        rw [List.isChain_cons_cons] at hch
        have h1 := ih hch.2
        have h2 := hch.1.2.2.2.1
        rw [pathLength, List.length_cons]
        push_cast
        linarith
  refine ⟨m, mc, mh', ml', fun v hv => (mem v hv).1, (len m mc).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  have : m.length ≤ (V ∩ closedBall x ρ).ncard := by
    rw [ncard_eq_toFinset_card _ hfin, ← List.toFinset_card_of_nodup mn]
    exact Finset.card_le_card fun v hv => hfin.mem_toFinset.2 (mem v (List.mem_toFinset.1 hv))
  exact_mod_cast this

end P71
end ProximityRoutesKPZ

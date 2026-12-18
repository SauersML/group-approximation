/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Flat
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Starts

set_option autoImplicit false

/-!
# A meeting makes a contact, also with other clocks near it

Two families of ways start at the time `0` at the places `0` and `l`.  They have not met at the time
`k`, and best ways of both families go over the place `z` a little later.  Then there is a contact
at the time `k`, and there is one also if the clocks in a region around `z` are replaced by others.

* `exists_crosses`: a best way from `0` is at `q₁` and a best way from `l` is at `q₂`, at the time
  `k`.  For all handicaps `c` in an interval of the length one there is a border `β` between `q₁`
  and `q₂`, and to go from there at once to `z` and on from `z` is nearly best (`Crosses`).
* `Crosses.contactAt`: let the clocks change in a region between the times `k` and `k + m`.  If at
  each place of the region the old clock rings at most `M` times, and at `z` the new clock rings at
  most `M'` times, then the way over the border costs, with the new clocks, at most `M + M'` more
  than that.

*Why there is a border.*  Measure each family against its own best price.  At `q₂` the first family
is dearer than the second one, and at `q₁` the second one is dearer than the first, since they have
not met.  So the difference `D` of the two prices at the time `k` is below the difference `c'` of
the two best prices at `q₁`, and above it at `q₂`.  It is
monotone, and its values differ by whole numbers.  So the interval from `D q₁` to `D q₂` contains an
interval of the length one with `c'` in it or at its end.

*Why the way over the border is cheap.*  The place `z` lies on one side of the border, and `q₁` or
`q₂` lies on the other side.  From there the way to `z` goes over the border anyway.

*Why other clocks do little* (`price_le_price_add`).  A way that never listens to a clock of the
region costs the same as before.  A way that is at a place `u` of the region at some time can be
replaced by going to `u` at once and waiting there, which costs at most the rings of `u` more.
-/

@[expose] public section

open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading)

variable {a b : ℝ} {V : Set (ℤ × ℕ)} {ω ω' : Blocks}

/-! ### Other clocks in a region -/

/-- The steps of a way pay for going to one of its places and from there to its end. -/
theorem toll_add_toll_le_sum (a b : ℝ) (k : ℕ) : ∀ (q : Fin (k + 1) → ℤ) (j : Fin (k + 1)),
    toll a b (q 0) (q j) + toll a b (q j) (q (Fin.last k)) ≤
      ∑ i : Fin k, toll a b (q i.castSucc) (q i.succ) := by
  induction k with
  | zero =>
    intro q j
    have h1 : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
    rw [h1, toll_self, add_zero]
    exact toll_le_sum a b 0 q
  | succ k ih =>
    intro q j
    induction j using Fin.lastCases with
    | last =>
      rw [toll_self, add_zero]
      exact toll_le_sum a b (k + 1) q
    | cast j =>
      rw [Fin.sum_univ_castSucc]
      have h1 : toll a b (q 0) (q j.castSucc) + toll a b (q j.castSucc) (q (Fin.last k).castSucc) ≤
          ∑ i : Fin k, toll a b (q i.castSucc.castSucc) (q i.castSucc.succ) :=
        ih (fun i ↦ q i.castSucc) j
      have h2 : toll a b (q j.castSucc) (q (Fin.last (k + 1))) ≤
          toll a b (q j.castSucc) (q (Fin.last k).castSucc) +
            toll a b (q (Fin.last k).castSucc) (q (Fin.last k).succ) :=
        toll_triangle a b (q j.castSucc) (q (Fin.last k).castSucc) (q (Fin.last k).succ)
      linarith

/-- A way through one unit of time pays for going to one of its places and from there to its
end. -/
theorem toll_add_toll_le_wayPrice (a b : ℝ) (r : ℤ → Reading) (x y : ℤ) (w : Way)
    (j : Fin (w.1 + 1)) : toll a b x (w.2 j) + toll a b (w.2 j) y ≤ wayPrice a b r x y w := by
  have h1 := toll_add_toll_le_sum a b w.1 w.2 j
  have h2 := toll_triangle a b x (w.2 0) (w.2 j)
  have h3 := toll_triangle a b (w.2 j) (w.2 (Fin.last w.1)) y
  have h4 : (0 : ℝ) ≤ ∑ j : Fin (w.1 + 1),
      (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold wayPrice
  linarith

theorem cost_le_cost_add (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ e ∉ V, ω e = ω' e) (m : ℕ) (x : ℤ) : ∀ n, (∀ e ∈ V, heard ω e.1 m n ≤ M) → ∀ y,
      cost a b Set.univ ω m n x y ≤ cost a b Set.univ ω' m n x y + ENNReal.ofReal M := by
  intro n
  induction n with
  | zero => exact fun _ y ↦ le_self_add
  | succ n ih =>
    intro hV y
    have hV' : ∀ e ∈ V, heard ω e.1 m n ≤ M := fun e he ↦ by
      have h1 : heard ω e.1 m (n + 1) = heard ω e.1 m n + ((ω (e.1, m + n)).1 : ℝ) :=
        Finset.sum_range_succ _ _
      have h2 : (0 : ℝ) ≤ ((ω (e.1, m + n)).1 : ℝ) := Nat.cast_nonneg _
      linarith [hV e he]
    rw [cost_succ a b Set.univ ω', ENNReal.iInf_add]
    refine le_iInf fun z ↦ ?_
    unfold unitCost
    rw [ENNReal.add_iInf, ENNReal.iInf_add]
    refine le_iInf fun w ↦ ?_
    by_cases hw : ∃ j, (w.1.2 j, m + n) ∈ V
    · obtain ⟨j, hj⟩ := hw
      have h1 : cost a b Set.univ ω m (n + 1) x y ≤
          ENNReal.ofReal (toll a b x (w.1.2 j) + heard ω (w.1.2 j) m (n + 1)) +
            ENNReal.ofReal (toll a b (w.1.2 j) y) :=
        (cost_le_add_toll ha hb Set.univ ω m (n + 1) x (w.1.2 j) y).trans
          (add_le_add (cost_le_stay ha hb ω x fun _ _ ↦ Set.mem_univ _) le_rfl)
      have h2 := toll_add_toll_le_wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1 j
      have h3 := toll_triangle a b x z (w.1.2 j)
      have h4 : heard ω (w.1.2 j) m (n + 1) ≤ M := hV _ hj
      have h5 : toll a b x (w.1.2 j) + heard ω (w.1.2 j) m (n + 1) + toll a b (w.1.2 j) y ≤
          toll a b x z + wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1 + M := by linarith
      have h6 : 0 ≤ wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1 :=
        (toll_nonneg ha hb z y).trans (toll_le_wayPrice a b _ z y w.1)
      rw [← ENNReal.ofReal_add (add_nonneg (toll_nonneg ha hb _ _) (heard_nonneg _ _ _ _))
        (toll_nonneg ha hb _ _)] at h1
      refine h1.trans ((ENNReal.ofReal_le_ofReal h5).trans ?_)
      rw [ENNReal.ofReal_add (add_nonneg (toll_nonneg ha hb x z) h6) hM,
        ENNReal.ofReal_add (toll_nonneg ha hb x z) h6]
      exact add_le_add (add_le_add (toll_le_cost ha hb Set.univ ω' m n x z) le_rfl) le_rfl
    · have h1 : wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1 =
          wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1 :=
        wayPrice_congr (fun j ↦ h (w.1.2 j, m + n) fun hj ↦ hw ⟨j, hj⟩) z y
      have h2 : cost a b Set.univ ω m (n + 1) x y ≤ cost a b Set.univ ω m n x z +
          ENNReal.ofReal (wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1) := by
        rw [cost_succ]
        exact iInf_le_of_le z (add_le_add le_rfl (iInf_le_of_le w le_rfl))
      rw [h1] at h2
      refine h2.trans ?_
      rw [add_right_comm]
      exact add_le_add (ih hV' z) le_rfl

/-- **Other clocks in a region.**  If the clocks change only in the region `V`, then a price grows
by at most the largest number of rings of a place of `V`. -/
theorem price_le_price_add (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ e ∉ V, ω e = ω' e) {m n : ℕ} (hV : ∀ e ∈ V, heard ω e.1 m n ≤ M) (x y : ℤ) :
    price a b Set.univ ω m n x y ≤ price a b Set.univ ω' m n x y + M := by
  have h1 := cost_ne_top (a := a) (b := b) mem_all ω' m n x y
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
    (cost_le_cost_add ha hb hM h m x n hV y)
  rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM] at h2

variable {K p : ℝ}

/-- The same for the best way to any end, if the region lies between the times `k` and `k + m`. -/
theorem flat_le_flat_add (hp : 0 < p) (hpK : p < K) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ e ∉ V, ω e = ω' e) {k m : ℕ} (hV : ∀ e ∈ V, k ≤ e.2 ∧ e.2 < k + m)
    (hV' : ∀ e ∈ V, heard ω e.1 k m ≤ M) (r : ℕ) (x : ℤ) :
    flat K p ω 0 (k + (m + r)) x ≤ flat K p ω' 0 (k + (m + r)) x + M := by
  obtain ⟨q, hq⟩ := exists_best hp hpK ω' 0 k (m + r) x
  obtain ⟨q', hq'⟩ := exists_best hp hpK ω' (0 + k) m r q
  have h1 := flat_le_add hp hpK ω 0 k (m + r) x q
  have h2 := flat_le_add hp hpK ω (0 + k) m r q q'
  rw [Nat.zero_add] at hq hq' h1 h2
  have h3 : price (K - p) p Set.univ ω 0 k x q = price (K - p) p Set.univ ω' 0 k x q :=
    price_congr_early (K - p) p x q fun e he ↦ h e fun h4 ↦ by
      have h5 := (hV e h4).1
      omega
  have h4 : flat K p ω (k + m) r q' = flat K p ω' (k + m) r q' :=
    flat_congr K p r q' fun e he ↦ h e fun h4 ↦ by
      have h5 := (hV e h4).2
      omega
  have h5 := price_le_price_add (sub_pos.2 hpK).le hp.le hM h hV' q q'
  linarith

/-! ### Contacts -/

variable {l : ℤ} {c : ℝ}

/-- A contact with the border `β`. -/
def ContactAt (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (N : ℕ) (h : ℝ) (k : ℕ) (β : ℤ) : Prop :=
  IsBorder K p ω l c k β ∧
    price (K - p) p Set.univ ω 0 k 0 β + flat K p ω k (N - k) β ≤
      min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) + h

theorem contact_iff {N k : ℕ} {h : ℝ} :
    Contact K p ω l c N h k ↔ ∃ β, ContactAt K p ω l c N h k β :=
  Iff.rfl

/-- At the time `k` there is the border `β`.  To go from there at once to `z`, then to some place
`w`, and on from `w` at the time `k + m`, costs at most `h` more than the best way, if waiting is
not counted.  The end is at the time `k + (m + r)`. -/
def Crosses (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (k m r : ℕ) (h : ℝ) (β z : ℤ) : Prop :=
  IsBorder K p ω l c k β ∧ ∃ w : ℤ,
    price (K - p) p Set.univ ω 0 k 0 β + toll (K - p) p β z + toll (K - p) p z w +
        flat K p ω (k + m) r w ≤
      min (flat K p ω 0 (k + (m + r)) 0) (flat K p ω 0 (k + (m + r)) l + c) + h

/-- **A contact, also with other clocks near `z`.** -/
theorem Crosses.contactAt (hp : 0 < p) (hpK : p < K) {M M' : ℝ} (hM : 0 ≤ M)
    (h : ∀ e ∉ V, ω e = ω' e) {k m r : ℕ} (hV : ∀ e ∈ V, k ≤ e.2 ∧ e.2 < k + m)
    (hV' : ∀ e ∈ V, heard ω e.1 k m ≤ M) {z β : ℤ} (hz : heard ω' z k m ≤ M') {h₀ : ℝ}
    (hc : Crosses K p ω l c k m r h₀ β z) :
    ContactAt K p ω' l c (k + (m + r)) (h₀ + M + M') k β := by
  obtain ⟨⟨g1, g2⟩, w, g3⟩ := hc
  have h1 : ∀ x y, price (K - p) p Set.univ ω 0 k x y = price (K - p) p Set.univ ω' 0 k x y :=
    fun x y ↦ price_congr_early (K - p) p x y fun e he ↦ h e fun h4 ↦ by
      have h5 := (hV e h4).1
      omega
  have h2 : flat K p ω (k + m) r w = flat K p ω' (k + m) r w :=
    flat_congr K p r w fun e he ↦ h e fun h4 ↦ by
      have h5 := (hV e h4).2
      omega
  have h3 := flat_le_flat_add hp hpK hM h hV hV' r 0
  have h4 := flat_le_flat_add hp hpK hM h hV hV' r l
  have h5 := flat_le_add hp hpK ω' k m r β w
  have h6 : price (K - p) p Set.univ ω' k m β w ≤
      toll (K - p) p β z + heard ω' z k m + toll (K - p) p z w :=
    price_le_stay (sub_pos.2 hpK).le hp.le (fun _ _ ↦ Set.mem_univ _) ω' β w
  have h7 : min (flat K p ω 0 (k + (m + r)) 0) (flat K p ω 0 (k + (m + r)) l + c) ≤
      min (flat K p ω' 0 (k + (m + r)) 0) (flat K p ω' 0 (k + (m + r)) l + c) + M := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans h3) ((min_le_right _ _).trans (by linarith))
  rw [h1] at g3
  rw [h1, h1] at g1 g2
  refine ⟨⟨g1, g2⟩, ?_⟩
  rw [Nat.add_sub_cancel_left]
  linarith

/-- **Two families that have not met have a border, for all handicaps in an interval of the length
one.**  It lies between the best ways, and the way from it over the place `z` is nearly best. -/
theorem exists_crosses (hp : 0 < p) (hpK : p < K) {k m r : ℕ} {z w q₁ q₂ : ℤ} {ρ : ℝ}
    (hD : Monotone fun y ↦ price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y)
    (hw : ∀ x y : ℤ, ∃ j : ℤ, price (K - p) p Set.univ ω 0 k x y = j + (K - p) * ((y : ℝ) - x))
    (hk : ¬ MeetsAt K p ω l (k + (m + r)) k)
    (h1 : price (K - p) p Set.univ ω 0 k 0 q₁ + flat K p ω k (m + r) q₁ =
      flat K p ω 0 (k + (m + r)) 0)
    (h2 : price (K - p) p Set.univ ω 0 k l q₂ + flat K p ω k (m + r) q₂ =
      flat K p ω 0 (k + (m + r)) l)
    (h1' : toll (K - p) p q₁ z + toll (K - p) p z w + flat K p ω (k + m) r w ≤
      flat K p ω k (m + r) q₁ + ρ)
    (h2' : toll (K - p) p q₂ z + toll (K - p) p z w + flat K p ω (k + m) r w ≤
      flat K p ω k (m + r) q₂ + ρ) :
    ∃ c₀ : ℝ, ∀ c, c₀ < c → c ≤ c₀ + 1 →
      ∃ β, q₁ ≤ β ∧ β < q₂ ∧ Crosses K p ω l c k m r (ρ + 1) β z := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  obtain ⟨D, hD'⟩ : ∃ D : ℤ → ℝ, ∀ y, D y =
      price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y := ⟨_, fun _ ↦ rfl⟩
  have hmono : Monotone D := fun y y' h ↦ by
    rw [hD', hD']
    exact hD h
  have g1 : D q₁ < flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l := by
    have e1 := flat_le_add hp hpK ω 0 k (m + r) l q₁
    rw [Nat.zero_add] at e1
    have e2 : flat K p ω 0 (k + (m + r)) l ≠
        price (K - p) p Set.univ ω 0 k l q₁ + flat K p ω k (m + r) q₁ := fun e ↦ by
      refine hk ⟨q₁, ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left]
        exact h1
      · rw [Nat.add_sub_cancel_left]
        exact e.symm
    have e3 := lt_of_le_of_ne e1 e2
    rw [hD']
    linarith
  have g2 : flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l < D q₂ := by
    have e1 := flat_le_add hp hpK ω 0 k (m + r) 0 q₂
    rw [Nat.zero_add] at e1
    have e2 : flat K p ω 0 (k + (m + r)) 0 ≠
        price (K - p) p Set.univ ω 0 k 0 q₂ + flat K p ω k (m + r) q₂ := fun e ↦ by
      refine hk ⟨q₂, ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left]
        exact e.symm
      · rw [Nat.add_sub_cancel_left]
        exact h2
    have e3 := lt_of_le_of_ne e1 e2
    rw [hD']
    linarith
  have g3 : D q₁ + 1 ≤ D q₂ := by
    obtain ⟨j₁, e1⟩ := hw 0 q₁
    obtain ⟨j₂, e2⟩ := hw l q₁
    obtain ⟨j₃, e3⟩ := hw 0 q₂
    obtain ⟨j₄, e4⟩ := hw l q₂
    have e5 : D q₁ = ((j₁ - j₂ : ℤ) : ℝ) + (K - p) * l := by
      rw [hD', e1, e2]
      push_cast
      ring
    have e6 : D q₂ = ((j₃ - j₄ : ℤ) : ℝ) + (K - p) * l := by
      rw [hD', e3, e4]
      push_cast
      ring
    have e7 : ((j₁ - j₂ : ℤ) : ℝ) < ((j₃ - j₄ : ℤ) : ℝ) := by linarith
    have e8 : j₁ - j₂ + 1 ≤ j₃ - j₄ := Int.add_one_le_iff.2 (Int.cast_lt.1 e7)
    have e9 : ((j₁ - j₂ : ℤ) : ℝ) + 1 ≤ ((j₃ - j₄ : ℤ) : ℝ) := by exact_mod_cast e8
    linarith
  refine ⟨max (D q₁) (flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l - 1),
    fun c hc hc' ↦ ?_⟩
  have g4 : D q₁ < c := (le_max_left _ _).trans_lt hc
  have g5 : flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l - 1 < c :=
    (le_max_right _ _).trans_lt hc
  have g6 : c ≤ D q₂ := by
    have e1 : max (D q₁) (flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l - 1) ≤
        D q₂ - 1 := max_le (by linarith) (by linarith)
    linarith
  have g7 : c ≤ flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l + 1 := by
    have e1 : max (D q₁) (flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l - 1) ≤
        flat K p ω 0 (k + (m + r)) 0 - flat K p ω 0 (k + (m + r)) l :=
      max_le g1.le (by linarith)
    linarith
  have g8 : ∀ y, D y < c → y < q₂ := fun y hy ↦
    lt_of_not_ge fun h ↦ (hy.trans_le g6).not_ge (hmono h)
  obtain ⟨β, hβ, hβ'⟩ := Int.exists_greatest_of_bdd (P := fun y ↦ D y < c)
    ⟨q₂, fun y hy ↦ (g8 y hy).le⟩ ⟨q₁, g4⟩
  have g9 : c ≤ D (β + 1) := le_of_not_gt fun h ↦ absurd (hβ' (β + 1) h) (by omega)
  have g10 : q₁ ≤ β := hβ' q₁ g4
  have g11 : β < q₂ := g8 β hβ
  have g12 : price (K - p) p Set.univ ω 0 k 0 β < price (K - p) p Set.univ ω 0 k l β + c := by
    have e1 : D β < c := hβ
    rw [hD'] at e1
    linarith
  have g13 : price (K - p) p Set.univ ω 0 k l (β + 1) + c ≤
      price (K - p) p Set.univ ω 0 k 0 (β + 1) := by
    rw [hD'] at g9
    linarith
  refine ⟨β, g10, g11, ⟨g12, g13⟩, w, ?_⟩
  rw [← min_add_add_right]
  rcases le_total β z with h | h
  · have e1 := price_le_add_toll ha hp.le mem_all ω 0 k 0 q₁ β
    have e2 := toll_of_le ha hp.le g10
    have e3 := toll_of_le ha hp.le h
    have e4 := toll_of_le ha hp.le (g10.trans h)
    have e5 : price (K - p) p Set.univ ω 0 k 0 β + toll (K - p) p β z + toll (K - p) p z w +
        flat K p ω (k + m) r w ≤ flat K p ω 0 (k + (m + r)) 0 + ρ := by
      rw [e2] at e1
      rw [e4] at h1'
      rw [e3]
      linarith
    exact le_min (by linarith) (by linarith)
  · have e1 := price_le_add_toll ha hp.le mem_all ω 0 k l q₂ β
    have e2 := toll_of_ge ha hp.le g11.le
    have e3 := toll_of_ge ha hp.le h
    have e4 := toll_of_ge ha hp.le (h.trans g11.le)
    have e5 : price (K - p) p Set.univ ω 0 k 0 β + toll (K - p) p β z + toll (K - p) p z w +
        flat K p ω (k + m) r w ≤ flat K p ω 0 (k + (m + r)) l + c + ρ := by
      rw [e2] at e1
      rw [e4] at h2'
      rw [e3]
      linarith
    exact le_min (by linarith) (by linarith)

/-- The same, if best ways from `q₁` and from `q₂` go over the place `z` at the time `k + t`, up to
the price `ρ`. -/
theorem exists_crosses_of_ways (hp : 0 < p) (hpK : p < K) {k t t' r : ℕ} {z q₁ q₂ : ℤ} {ρ : ℝ}
    (hD : Monotone fun y ↦ price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y)
    (hw : ∀ x y : ℤ, ∃ j : ℤ, price (K - p) p Set.univ ω 0 k x y = j + (K - p) * ((y : ℝ) - x))
    (hk : ¬ MeetsAt K p ω l (k + (t + t' + r)) k)
    (h1 : price (K - p) p Set.univ ω 0 k 0 q₁ + flat K p ω k (t + t' + r) q₁ =
      flat K p ω 0 (k + (t + t' + r)) 0)
    (h2 : price (K - p) p Set.univ ω 0 k l q₂ + flat K p ω k (t + t' + r) q₂ =
      flat K p ω 0 (k + (t + t' + r)) l)
    (h1' : price (K - p) p Set.univ ω k t q₁ z + flat K p ω (k + t) (t' + r) z ≤
      flat K p ω k (t + t' + r) q₁ + ρ)
    (h2' : price (K - p) p Set.univ ω k t q₂ z + flat K p ω (k + t) (t' + r) z ≤
      flat K p ω k (t + t' + r) q₂ + ρ) :
    ∃ c₀ : ℝ, ∀ c, c₀ < c → c ≤ c₀ + 1 →
      ∃ β, q₁ ≤ β ∧ β < q₂ ∧ Crosses K p ω l c k (t + t') r (ρ + 1) β z := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  obtain ⟨w, hw'⟩ := exists_best hp hpK ω (k + t) t' r z
  rw [Nat.add_assoc k t t'] at hw'
  have e1 := toll_le_price ha hp.le mem_all ω (k + t) t' z w
  have e2 := toll_le_price ha hp.le mem_all ω k t q₁ z
  have e3 := toll_le_price ha hp.le mem_all ω k t q₂ z
  exact exists_crosses hp hpK hD hw hk h1 h2 (w := w) (by linarith) (by linarith)

end KExclusionFlux.KExclusion.Price

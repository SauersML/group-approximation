/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Grid
public import ProximityRoutesKPZ.Geometry
public import ProximityRoutesKPZ.Routes
public import ProximityRoutesKPZ.Chains

/-!
# Good squares

The plane is cut into small squares of side `m` and big squares of side `600 m ^ 3`. A big square is
*good* if the small squares around it hold points and no long chain of decreasing steps starts near
it. Inside good squares, points at distance `< 3 m` are joined by short roads of the relative
neighbourhood graph (Lemma 2 of the written proof), and every long lune meets the points
(Remark (F)).
-/

@[expose] public section

set_option autoImplicit false

open Set Relation Metric
open ProximityRoutesKPZ.Grid

namespace ProximityRoutesKPZ
namespace Linear

/-- The square of side `s` which holds `z`. -/
noncomputable def idx (s : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re / s⌋, ⌊z.im / s⌋)

lemma abs_floor_sub_le {x y : ℝ} {j : ℕ} (h : |x - y| ≤ j) : |⌊x⌋ - ⌊y⌋| ≤ (j : ℤ) := by
  rw [abs_le] at h ⊢
  have h1 : ⌊x⌋ ≤ ⌊y + (j : ℤ)⌋ := Int.floor_le_floor (by push_cast; linarith [h.2])
  have h2 : ⌊y⌋ ≤ ⌊x + (j : ℤ)⌋ := Int.floor_le_floor (by push_cast; linarith [h.1])
  rw [Int.floor_add_intCast] at h1 h2
  omega

lemma near_idx {s : ℝ} (hs : 0 < s) {z w : ℂ} {j : ℕ} (h : dist z w ≤ j * s) :
    Near j (idx s z) (idx s w) := by
  rw [dist_eq_norm] at h
  have key : ∀ x y : ℝ, |x - y| ≤ j * s → |x / s - y / s| ≤ j := by
    intro x y hxy
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact hxy
  refine ⟨abs_floor_sub_le (key _ _ ?_), abs_floor_sub_le (key _ _ ?_)⟩
  · simpa using (Complex.abs_re_le_norm (z - w)).trans h
  · simpa using (Complex.abs_im_le_norm (z - w)).trans h

lemma abs_sub_lt_of_near {s : ℝ} (hs : 0 < s) {x y : ℝ} {j : ℕ}
    (h : |⌊x / s⌋ - ⌊y / s⌋| ≤ (j : ℤ)) : |x - y| < (j + 1) * s := by
  have h' : |(⌊x / s⌋ : ℝ) - ⌊y / s⌋| ≤ j := by exact_mod_cast h
  rw [abs_le] at h'
  have h1 := Int.floor_le (x / s)
  have h2 := Int.lt_floor_add_one (x / s)
  have h3 := Int.floor_le (y / s)
  have h4 := Int.lt_floor_add_one (y / s)
  have key : |x / s - y / s| < j + 1 := by
    rw [abs_lt]
    constructor <;> linarith [h'.1, h'.2]
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs] at key
  exact key

lemma dist_le_of_abs {z w : ℂ} {r : ℝ} (h1 : |z.re - w.re| ≤ r) (h2 : |z.im - w.im| ≤ r) :
    dist z w ≤ 3 / 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  rw [dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    ← abs_mul_abs_self (z.re - w.re), ← abs_mul_abs_self (z.im - w.im)]
  have a := mul_self_le_mul_self (abs_nonneg _) h1
  have b := mul_self_le_mul_self (abs_nonneg _) h2
  nlinarith

lemma dist_lt_of_near {s : ℝ} (hs : 0 < s) {z w : ℂ} {j : ℕ} (h : Near j (idx s z) (idx s w)) :
    dist z w < 3 / 2 * ((j + 1) * s) := by
  have h1 := abs_sub_lt_of_near hs h.1
  have h2 := abs_sub_lt_of_near hs h.2
  refine (dist_le_of_abs (r := max |z.re - w.re| |z.im - w.im|) (le_max_left _ _)
    (le_max_right _ _)).trans_lt ?_
  exact mul_lt_mul_of_pos_left (max_lt h1 h2) (by norm_num)

/-- The squares met by a convex set are connected. -/
lemma joined_of_convex {s : ℝ} (hs : 0 < s) {T : Set ℂ} (hT : Convex ℝ T) {p q : ℂ} (hp : p ∈ T)
    (hq : q ∈ T) : Joined (idx s '' T) (idx s p) (idx s q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (dist p q / s)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg dist_nonneg hs.le) hN
  set γ : ℕ → ℂ := fun i => AffineMap.lineMap p q ((i : ℝ) / N) with hγ
  have hmem : ∀ i ≤ N, γ i ∈ T := by
    intro i hi
    refine hT.lineMap_mem hp hq ⟨by positivity, ?_⟩
    rw [div_le_one hN0]
    exact_mod_cast hi
  have hstep : ∀ i, dist (γ i) (γ (i + 1)) ≤ ((1 : ℕ) : ℝ) * s := by
    intro i
    rw [hγ]
    simp only [dist_lineMap_lineMap, Real.dist_eq]
    have e : |(i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N| = 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hN0]
      push_cast
      rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
    rw [e, Nat.cast_one, one_mul, one_div_mul_eq_div, div_le_iff₀ hN0]
    rw [div_lt_iff₀ hs, mul_comm] at hN
    exact hN.le
  have key : ∀ i ≤ N, Joined (idx s '' T) (idx s p) (idx s (γ i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : γ 0 = p := by simp [hγ]
      rw [this]
      exact ReflTransGen.refl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).tail ⟨⟨_, hmem i (by omega), rfl⟩, ⟨_, hmem _ hi, rfl⟩,
        near_idx hs (hstep i)⟩
  have e : γ N = q := by
    simp only [hγ, div_self hN0.ne', AffineMap.lineMap_apply_one]
  exact e ▸ key N le_rfl

/-! ### The two sizes -/

/-- The side of a big square. -/
def side (m : ℕ) : ℝ := 600 * (m : ℝ) ^ 3

/-- The number of small squares along a side of a big one. -/
def ratio (m : ℕ) : ℕ := 600 * m ^ 2

/-- The number of steps of a long chain. -/
def len (m : ℕ) : ℕ := 100 * m ^ 2

/-- The big square which holds a small square. -/
def up (m : ℕ) (i : ℤ × ℤ) : ℤ × ℤ := (i.1 / (ratio m : ℤ), i.2 / (ratio m : ℤ))

/-- The big square which holds `z`. -/
noncomputable def big (m : ℕ) (z : ℂ) : ℤ × ℤ := idx (side m) z

lemma floor_div_ratio (x : ℝ) (n : ℕ) (hn : 0 < n) : ⌊x / n⌋ = ⌊x⌋ / (n : ℤ) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Int.floor_eq_iff]
  have h1 := Int.mul_ediv_add_emod ⌊x⌋ n
  have h2 := Int.emod_nonneg ⌊x⌋ hn'.ne'
  have h3 := Int.emod_lt_of_pos ⌊x⌋ hn'
  set d := ⌊x⌋ / (n : ℤ)
  have h4 : (n : ℤ) * d ≤ ⌊x⌋ := by omega
  have h5 : ⌊x⌋ + 1 ≤ (n : ℤ) * (d + 1) := by rw [mul_add, mul_one]; omega
  have h4' : (n : ℝ) * d ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h4
  have h5' : (⌊x⌋ : ℝ) + 1 ≤ n * (d + 1) := by exact_mod_cast h5
  rw [le_div_iff₀ hnr, div_lt_iff₀ hnr]
  constructor
  · rw [mul_comm]
    exact h4'.trans (Int.floor_le x)
  · rw [mul_comm]
    exact (Int.lt_floor_add_one x).trans_le h5'

lemma side_eq (m : ℕ) : side m = (m : ℝ) * (ratio m : ℝ) := by
  simp only [side, ratio]
  push_cast
  ring

lemma big_eq_up {m : ℕ} (hm : 0 < m) (z : ℂ) : big m z = up m (idx m z) := by
  have h : 0 < ratio m := by unfold ratio; positivity
  simp only [big, idx, up, side_eq, ← div_div, floor_div_ratio _ _ h]

lemma side_pos {m : ℕ} (hm : 0 < m) : 0 < side m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold side
  positivity

/-- The centre of a big square. -/
noncomputable def ctr (m : ℕ) (q : ℤ × ℤ) : ℂ :=
  ⟨side m * (q.1 + 1 / 2), side m * (q.2 + 1 / 2)⟩

lemma abs_sub_ctr {s : ℝ} (hs : 0 < s) (x : ℝ) (a b : ℤ) {j : ℕ} (h : |a - ⌊x / s⌋| ≤ (j : ℤ)) :
    |x - s * (a + 1 / 2)| ≤ (j + 1 / 2) * s := by
  have h' : |(a : ℝ) - ⌊x / s⌋| ≤ j := by exact_mod_cast h
  rw [abs_le] at h' ⊢
  have h1 := (le_div_iff₀ hs).1 (Int.floor_le (x / s))
  have h2 := ((div_lt_iff₀ hs).1 (Int.lt_floor_add_one (x / s))).le
  have h3 := mul_le_mul_of_nonneg_left h'.1 hs.le
  have h4 := mul_le_mul_of_nonneg_left h'.2 hs.le
  constructor <;> nlinarith

lemma dist_ctr_le {m : ℕ} (hm : 0 < m) {z : ℂ} {q : ℤ × ℤ} {j : ℕ} (h : Near j q (big m z)) :
    dist z (ctr m q) ≤ 3 / 2 * ((j + 1 / 2) * side m) :=
  dist_le_of_abs (abs_sub_ctr (side_pos hm) _ _ 0 h.1) (abs_sub_ctr (side_pos hm) _ _ 0 h.2)

lemma near_big_of_dist_ctr {m : ℕ} (hm : 0 < m) {z : ℂ} {q : ℤ × ℤ}
    (h : dist z (ctr m q) < 11 / 2 * side m) : Near 5 q (big m z) := by
  have hL := side_pos hm
  rw [dist_eq_norm] at h
  have key : ∀ (x : ℝ) (a : ℤ), |x - side m * (a + 1 / 2)| < 11 / 2 * side m →
      |a - ⌊x / side m⌋| ≤ ((5 : ℕ) : ℤ) := by
    intro x a hx
    rw [abs_lt] at hx
    have h1 : (a : ℝ) - 5 ≤ x / side m := by
      rw [le_div_iff₀ hL]
      linarith [hx.1]
    have h2 : x / side m < (a : ℝ) + 6 := by
      rw [div_lt_iff₀ hL]
      linarith [hx.2]
    have h3 : a - 5 ≤ ⌊x / side m⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h4 : ⌊x / side m⌋ < a + 6 := Int.floor_lt.2 (by push_cast; linarith)
    rw [abs_le]
    push_cast
    omega
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · have := (Complex.abs_re_le_norm (z - ctr m q)).trans_lt h
    simpa [ctr] using this
  · have := (Complex.abs_im_le_norm (z - ctr m q)).trans_lt h
    simpa [ctr] using this

/-! ### Good squares -/

/-- Long chains of decreasing steps which start near the big square `q`. -/
def chains (m : ℕ) (q : ℤ × ℤ) : Set (Fin (len m + 1) → ℂ) :=
  {x | dist (x 0) (ctr m q) < 5 * side m ∧ (∀ i, ‖steps x i‖ < 3 * m) ∧
    StrictAnti fun i => ‖steps x i‖}

/-- A good big square. -/
structure Good (m : ℕ) (V : Set ℂ) (q : ℤ × ℤ) : Prop where
  full : ∀ i : ℤ × ℤ, Near 4 q (up m i) → ∃ v ∈ V, idx m v = i
  noChain : ∀ x ∈ tuples V (len m + 1), x ∉ chains m q

/-! ### Chains of decreasing steps -/

/-- The steps of a list are shorter than `t` and become shorter and shorter. -/
def Desc : ℝ → List ℂ → Prop
  | t, x :: y :: l => dist x y < t ∧ Desc (dist x y) (y :: l)
  | _, _ => True

lemma Desc.mono : ∀ {t t' : ℝ} {l : List ℂ}, Desc t l → t ≤ t' → Desc t' l
  | _, _, [], _, _ => by simp [Desc]
  | _, _, [_], _, _ => by simp [Desc]
  | _, _, _ :: _ :: _, h, htt => ⟨h.1.trans_le htt, h.2⟩

lemma Desc.suffix : ∀ (p : List ℂ) {t : ℝ} {w : ℂ} {r : List ℂ}, Desc t (p ++ w :: r) →
    Desc t (w :: r)
  | [], _, _, _, h => h
  | [_], _, _, _, h => h.2.mono h.1.le
  | _ :: b :: p, _, _, _, h => (Desc.suffix (b :: p) h.2).mono h.1.le

lemma Desc.get : ∀ {l : List ℂ} {t : ℝ}, Desc t l → ∀ (i : ℕ) (hi : i + 1 < l.length),
    dist l[i] l[i + 1] < t ∧ ∀ (j : ℕ) (hj : j + 1 < l.length), i < j →
      dist l[j] l[j + 1] < dist l[i] l[i + 1]
  | [], _, _, i, hi => by simp at hi
  | [_], _, _, i, hi => by simp at hi
  | x :: y :: l, t, h, i, hi => by
    have ih := Desc.get h.2
    cases i with
    | zero =>
      refine ⟨h.1, fun j hj hij => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact (ih j (by simpa using hj)).1
    | succ i =>
      have hi' : i + 1 < (y :: l).length := by simpa using hi
      refine ⟨(ih i hi').1.trans h.1, fun j hj hij => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact (ih i hi').2 j (by simpa using hj) (by omega)

lemma pathLength_le_of_desc : ∀ {l : List ℂ} {t : ℝ}, Desc t l → 0 ≤ t →
    pathLength l ≤ (l.length - 1 : ℕ) * t
  | [], _, _, ht => by simp [pathLength]
  | [_], _, _, ht => by simp [pathLength]
  | x :: y :: l, t, h, ht => by
    have ih := pathLength_le_of_desc (h.2.mono h.1.le) ht
    simp only [pathLength, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    push_cast
    linarith [h.1]

/-- A point is an end of the pair. -/
def IsEnd (z : ℂ) (p : ℂ × ℂ) : Prop := z = p.1 ∨ z = p.2

/-- **Extraction of a chain.** From a finite sequence of pairs, each sharing a point with the next
and longer than it, one obtains a path with decreasing steps from the first pair to the last. -/
lemma exists_desc (e : ℕ → ℂ × ℂ) (n : ℕ) (hne : ∀ i ≤ n, (e i).1 ≠ (e i).2)
    (hshare : ∀ i < n, ∃ c, IsEnd c (e i) ∧ IsEnd c (e (i + 1)))
    (hshort : ∀ i < n, dist (e (i + 1)).1 (e (i + 1)).2 < dist (e i).1 (e i).2)
    (V : Set ℂ) (hV : ∀ i ≤ n, (e i).1 ∈ V ∧ (e i).2 ∈ V) :
    ∀ i ≤ n, ∃ (x y : ℂ) (r : List ℂ) (j : ℕ), i ≤ j ∧ j ≤ n ∧
      ((x = (e j).1 ∧ y = (e j).2) ∨ (x = (e j).2 ∧ y = (e j).1)) ∧ IsEnd x (e i) ∧
      (x :: y :: r).Nodup ∧ Desc (dist x y) (y :: r) ∧ (∀ v ∈ x :: y :: r, v ∈ V) ∧
      ∀ g, (x :: y :: r).getLast? = some g → IsEnd g (e n) := by
  have hanti : ∀ i j, i ≤ j → j ≤ n → dist (e j).1 (e j).2 ≤ dist (e i).1 (e i).2 := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (hshort _ (by omega)).le.trans (ih (by omega))
  have hlen : ∀ (x y : ℂ) (j : ℕ), ((x = (e j).1 ∧ y = (e j).2) ∨
      (x = (e j).2 ∧ y = (e j).1)) → dist x y = dist (e j).1 (e j).2 := by
    rintro x y j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact dist_comm _ _
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨(e n).1, (e n).2, [], n, le_rfl, le_rfl, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, ?_,
      by simp [Desc], ?_, ?_⟩
    · simpa using hne n le_rfl
    · simpa using hV n le_rfl
    · intro g hg
      simp at hg
      exact Or.inr hg.symm
  | of_succ i hi ih =>
    obtain ⟨x, y, r, j, hij, hjn, hxy, hx, hnd, hd, hmem, hlast⟩ := ih
    obtain ⟨c, hc, hc'⟩ := hshare i hi
    -- the other end of a pair
    have other : ∀ w, IsEnd w (e i) → ∃ w', IsEnd w' (e i) ∧ w' ≠ w ∧
        ((w' = (e i).1 ∧ w = (e i).2) ∨ (w' = (e i).2 ∧ w = (e i).1)) := by
      rintro w (h | h)
      · exact ⟨(e i).2, Or.inr rfl, fun h' => hne i hi.le (h.symm.trans h'.symm), Or.inr ⟨rfl, h⟩⟩
      · exact ⟨(e i).1, Or.inl rfl, fun h' => hne i hi.le (h'.trans h), Or.inl ⟨rfl, h⟩⟩
    have hmemV : ∀ w, IsEnd w (e i) → w ∈ V := by
      rintro w (rfl | rfl)
      exacts [(hV i hi.le).1, (hV i hi.le).2]
    have hlt : dist x y < dist (e i).1 (e i).2 := by
      rw [hlen x y j hxy]
      exact (hanti (i + 1) j hij hjn).trans_lt (hshort i hi)
    have hdl : Desc (dist (e i).1 (e i).2) (x :: y :: r) := ⟨hlt, hd⟩
    by_cases hex : ∃ w ∈ x :: y :: r, IsEnd w (e i)
    · -- cut at the last end of `e i`
      have cut : ∀ l : List ℂ, (∃ w ∈ l, IsEnd w (e i)) →
          ∃ p w s, l = p ++ w :: s ∧ IsEnd w (e i) ∧ ∀ v ∈ s, ¬ IsEnd v (e i) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ihl =>
          intro h
          by_cases h' : ∃ w ∈ l, IsEnd w (e i)
          · obtain ⟨p, w, s, rfl, hw, hs⟩ := ihl h'
            exact ⟨a :: p, w, s, rfl, hw, hs⟩
          · obtain ⟨w, hw, hwe⟩ := h
            rcases List.mem_cons.1 hw with rfl | hw
            · exact ⟨[], w, l, rfl, hwe, fun v hv hve => h' ⟨v, hv, hve⟩⟩
            · exact (h' ⟨w, hw, hwe⟩).elim
      obtain ⟨p, w, s, heq, hw, hs⟩ := cut _ hex
      obtain ⟨w', hw', hww, hpair⟩ := other w hw
      have hsub : (w :: s).Sublist (x :: y :: r) := heq ▸ List.sublist_append_right p _
      refine ⟨w', w, s, i, le_rfl, hi.le, hpair, hw', ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_, hnd.sublist hsub⟩
        rcases List.mem_cons.1 h with h | h
        · exact hww h
        · exact hs _ h hw'
      · rw [hlen w' w i hpair]
        exact Desc.suffix p (heq ▸ hdl)
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hmemV _ hw'
        · exact hmem v (hsub.subset hv)
      · intro g hg
        refine hlast g ?_
        rw [List.getLast?_cons_cons] at hg
        rw [heq, List.getLast?_append_of_ne_nil p (List.cons_ne_nil _ _)]
        exact hg
    · push Not at hex
      have hcl : c ∉ x :: y :: r := fun h => hex c h hc
      obtain ⟨c2, hc2, hcc, hpair⟩ := other c hc
      have hxc : x ≠ c := fun h => hcl (h ▸ List.mem_cons_self)
      have hxcpair : (c = (e (i + 1)).1 ∧ x = (e (i + 1)).2) ∨
          (c = (e (i + 1)).2 ∧ x = (e (i + 1)).1) := by
        rcases hc' with h1 | h1 <;> rcases hx with h2 | h2
        · exact (hxc (h2.trans h1.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (hxc (h2.trans h1.symm)).elim
      have hj : i + 1 < j := by
        rcases lt_or_eq_of_le hij with h | h
        · exact h
        exfalso
        have hyc : y = c := by
          subst h
          rcases hxy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hxcpair with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact (hxc (a1.trans b1.symm)).elim
          · exact a2.trans b1.symm
          · exact a2.trans b1.symm
          · exact (hxc (a1.trans b1.symm)).elim
        exact hcl (hyc ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hcx : dist c x = dist (e (i + 1)).1 (e (i + 1)).2 := hlen c x (i + 1) hxcpair
      refine ⟨c2, c, x :: y :: r, i, le_rfl, hi.le, hpair, hc2, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨hcl, hnd⟩⟩
        rcases List.mem_cons.1 h with h | h
        · exact hcc h
        · exact hex _ h hc2
      · refine ⟨?_, ?_, hd⟩
        · rw [hlen c2 c i hpair, hcx]
          exact hshort i hi
        · rw [hcx, hlen x y j hxy]
          have h1 := hshort (j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at h1
          exact h1.trans_le (hanti (i + 1) (j - 1) (by omega) (by omega))
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hmemV _ hc2
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hmemV _ hc
        · exact hmem v hv
      · intro g hg
        exact hlast g (by simpa only [List.getLast?_cons_cons] using hg)

/-! ### Lemma 2 -/

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : ReflTransGen r a b) : ReflTransGen p a b := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- A short road of the relative neighbourhood graph. -/
def Link (m : ℕ) (V : Set ℂ) (u v : ℂ) : Prop :=
  u ∈ V ∧ v ∈ V ∧ rngAdj V u v ∧ dist u v < 3 * m

lemma len_mul (m : ℕ) : 3 * (m : ℝ) * len m = side m / 2 := by
  simp only [len, side]
  push_cast
  ring

lemma six_le_side {m : ℕ} (hm : 0 < m) : 600 * (m : ℝ) ≤ side m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold side
  nlinarith [pow_le_pow_right₀ h (show 1 ≤ 3 by norm_num)]

/-- Points at distance `< 3 m` near a good square are joined by short roads which stay close. -/
lemma Good.joined_short {m : ℕ} (hm : 0 < m) {V : Set ℂ}
    (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) {q : ℤ × ℤ} (hq : Good m V q) {a b : ℂ}
    (ha : a ∈ V) (hb : b ∈ V) (haq : dist a (ctr m q) ≤ 4 * side m) (hab : dist a b < 3 * m) :
    ReflTransGen (fun u v => Link m V u v ∧ dist u a ≤ side m ∧ dist v a ≤ side m) a b := by
  classical
  set R := fun u v => Link m V u v ∧ dist u a ≤ side m ∧ dist v a ≤ side m with hR
  by_contra hcon
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := side_pos hm
  have h6 := six_le_side hm
  set ρ : ℝ := 3 * m * (len m + 1) with hρ
  have hρL : ρ + 3 * m ≤ side m := by
    have := len_mul m
    have e : ρ + 3 * m = 3 * m * len m + 6 * m := by rw [hρ]; ring
    rw [e, this]
    linarith
  set Bad : ℂ × ℂ → Prop := fun p => p.1 ∈ V ∧ p.2 ∈ V ∧ dist p.1 p.2 < 3 * m ∧
    p.1 ≠ p.2 ∧ ¬ ReflTransGen R p.1 p.2 with hBad
  set In : ℂ × ℂ → Prop := fun p => dist p.1 a ≤ ρ ∧ dist p.2 a ≤ ρ with hIn
  have hsymm : ∀ u v, R u v → R v u := by
    rintro u v ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨⟨h2, h1, ⟨h3.1.symm, ?_⟩, by rwa [dist_comm]⟩, h6, h5⟩
    rw [inter_comm, dist_comm]
    exact h3.2
  have hsw : ∀ u v, ReflTransGen R u v → ReflTransGen R v u := fun u v h => by
    exact rtg_mono (fun x y h => hsymm _ _ h) h.swap
  have child : ∀ p : ℂ × ℂ, Bad p → In p → ∃ p' : ℂ × ℂ, Bad p' ∧
      dist p'.1 p'.2 < dist p.1 p.2 ∧ ∃ c, IsEnd c p ∧ IsEnd c p' := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hne, hnot⟩ ⟨hiu, hiv⟩
    dsimp only at *
    have hnadj : ¬ rngAdj V u v := fun h => hnot (ReflTransGen.single
      ⟨⟨hu, hv, h, huv⟩, by linarith, by linarith⟩)
    obtain ⟨w, hwball, hwV⟩ := Set.not_disjoint_iff.1 fun h => hnadj ⟨hne, h⟩
    have h1 : dist w u < dist u v := hwball.1
    have h2 : dist w v < dist u v := hwball.2
    by_cases huw : ReflTransGen R u w
    · refine ⟨(w, v), ⟨hwV, hv, h2.trans huv, ?_, fun h => hnot (huw.trans h)⟩, h2,
        v, Or.inr rfl, Or.inr rfl⟩
      intro e
      dsimp only at e
      rw [e, dist_comm v u] at h1
      exact lt_irrefl _ h1
    · refine ⟨(u, w), ⟨hu, hwV, by rw [dist_comm]; exact h1.trans huv, ?_, huw⟩,
        by rw [dist_comm]; exact h1, u, Or.inl rfl, Or.inl rfl⟩
      intro e
      dsimp only at e
      rw [← e] at h2
      exact lt_irrefl _ h2
  have hab0 : Bad (a, b) := ⟨ha, hb, hab, fun e => hcon (by
    have e' : a = b := e
    rw [e']), hcon⟩
  choose next hnext hlt hsh using fun p : {p : ℂ × ℂ // Bad p ∧ In p} => child p.1 p.2.1 p.2.2
  set f : ℂ × ℂ → ℂ × ℂ := fun p => if h : Bad p ∧ In p then next ⟨p, h⟩ else p with hf
  set e : ℕ → ℂ × ℂ := fun n => f^[n] (a, b) with he
  have hsucc : ∀ n, e (n + 1) = f (e n) := fun n => Function.iterate_succ_apply' _ _ _
  have step : ∀ n, Bad (e n) → In (e n) → Bad (e (n + 1)) ∧
      dist (e (n + 1)).1 (e (n + 1)).2 < dist (e n).1 (e n).2 ∧
      ∃ c, IsEnd c (e n) ∧ IsEnd c (e (n + 1)) := by
    intro n h1 h2
    have : e (n + 1) = next ⟨e n, h1, h2⟩ := by rw [hsucc, hf]; exact dif_pos ⟨h1, h2⟩
    rw [this]
    exact ⟨hnext ⟨e n, h1, h2⟩, hlt ⟨e n, h1, h2⟩, hsh ⟨e n, h1, h2⟩⟩
  have hbρ : In (a, b) := by
    have hm3 : 3 * (m : ℝ) ≤ ρ := by
      rw [hρ]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine ⟨?_, ?_⟩
    · simp only [dist_self]
      linarith
    · dsimp only
      rw [dist_comm]
      linarith
  -- the sequence leaves the disc
  have leaves : ∃ n, ¬ In (e n) := by
    by_contra hall
    push Not at hall
    have hbad : ∀ n, Bad (e n) := by
      intro n
      induction n with
      | zero => exact hab0
      | succ n ih => exact (step n ih (hall n)).1
    have hanti : StrictAnti fun n => dist (e n).1 (e n).2 :=
      strictAnti_nat_of_succ_lt fun n => (step n (hbad n) (hall n)).2.1
    have hfin : ((V ∩ closedBall a ρ) ×ˢ (V ∩ closedBall a ρ)).Finite := by
      have : (V ∩ closedBall a ρ).Finite :=
        (hV (‖a‖ + ρ)).subset fun z hz => ⟨hz.1, by
          have := hz.2
          rw [mem_closedBall] at this ⊢
          rw [dist_zero_right]
          rw [dist_eq_norm] at this
          linarith [norm_le_insert' z a]⟩
      exact this.prod this
    have hinj : Function.Injective e := fun x y h =>
      hanti.injective (show dist (e x).1 (e x).2 = dist (e y).1 (e y).2 by rw [h])
    exact Set.infinite_range_of_injective hinj (hfin.subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨(hbad n).1, (hall n).1⟩, ⟨(hbad n).2.1, (hall n).2⟩⟩))
  set N := Nat.find leaves with hN
  have hout : ¬ In (e N) := Nat.find_spec leaves
  have hin : ∀ n < N, In (e n) := fun n hn => not_not.1 (Nat.find_min leaves hn)
  have hbad : ∀ n ≤ N, Bad (e n) := by
    intro n
    induction n with
    | zero => exact fun _ => hab0
    | succ n ih => exact fun h => (step n (ih (by omega)) (hin n (by omega))).1
  obtain ⟨x, y, r, j, -, hjN, hxy, hx, hnd, hd, hmem, hlast⟩ :=
    exists_desc e N (fun i hi => (hbad i hi).2.2.2.1)
      (fun i hi => (step i (hbad i hi.le) (hin i hi)).2.2)
      (fun i hi => (step i (hbad i hi.le) (hin i hi)).2.1) V
      (fun i hi => ⟨(hbad i hi).1, (hbad i hi).2.1⟩) 0 (Nat.zero_le _)
  set l := x :: y :: r with hl
  have hxa : dist x a < 3 * m := by
    rcases hx with h | h
    · have : x = a := h
      rw [this, dist_self]
      positivity
    · have : x = b := h
      rw [this, dist_comm]
      exact hab
  have hxy3 : dist x y < 3 * m := by
    have : dist x y = dist (e j).1 (e j).2 := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
    rw [this]
    exact (hbad j hjN).2.2.1
  have hdl : Desc (3 * m) l := ⟨hxy3, hd⟩
  obtain ⟨g, hg⟩ : ∃ g, l.getLast? = some g := ⟨_, List.getLast?_eq_some_getLast (by simp [hl])⟩
  have hga : 3 * m * (len m : ℝ) < dist g a := by
    have h3 := (hbad N le_rfl).2.2.1
    have far : ρ < dist (e N).1 a ∨ ρ < dist (e N).2 a := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      exact hout h
    have eρ : ρ = 3 * m * len m + 3 * m := by rw [hρ]; ring
    have t1 := dist_triangle (e N).1 (e N).2 a
    have t2 := dist_triangle (e N).2 (e N).1 a
    rw [dist_comm (e N).2 (e N).1] at t2
    rcases hlast g hg with h | h <;> rw [h] <;> rcases far with f' | f' <;> linarith
  have hlong : len m + 1 ≤ l.length := by
    have h1 := dist_le_pathLength (l := l) (x := x) (y := g) rfl hg
    have h2 := pathLength_le_of_desc hdl (by positivity)
    have h3 := dist_triangle g x a
    rw [dist_comm g x] at h3
    have h4 : 3 * m * (len m : ℝ) < 3 * m * ((l.length - 1 : ℕ) + 1) := by
      have : 3 * m * (((l.length - 1 : ℕ) : ℝ) + 1) = (l.length - 1 : ℕ) * (3 * m) + 3 * m := by
        ring
      rw [this]
      linarith
    have h5 : (len m : ℝ) < ((l.length - 1 : ℕ) : ℝ) + 1 :=
      lt_of_mul_lt_mul_left h4 (by positivity)
    have h6 : len m < l.length - 1 + 1 := by exact_mod_cast h5
    have : l.length = r.length + 2 := by simp [hl]
    omega
  set X : Fin (len m + 1) → ℂ := fun i => l[i.1]'(by omega) with hX
  have hXt : X ∈ tuples V (len m + 1) := by
    refine ⟨fun i j h => Fin.ext ?_, fun i => hmem _ (List.getElem_mem _)⟩
    exact (hnd.getElem_inj_iff).1 h
  have hstep : ∀ i : Fin (len m), ‖steps X i‖ = dist (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) := by
    intro i
    rw [dist_comm, dist_eq_norm]
    rfl
  refine hq.noChain X hXt ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · have e0 : X 0 = x := rfl
    rw [e0]
    have := dist_triangle x a (ctr m q)
    linarith
  · rw [hstep]
    exact (hdl.get i.1 (by omega)).1
  · simp only [hstep]
    exact (hdl.get i.1 (by omega)).2 j.1 (by omega) hij

/-- A short road with both ends near the big square `q`. -/
def LinkAt (m : ℕ) (V : Set ℂ) (q : ℤ × ℤ) (u v : ℂ) : Prop :=
  Link m V u v ∧ Near 5 q (big m u) ∧ Near 5 q (big m v)

/-- **Lemma 2.** Two points in or next to a good square are joined by short roads which stay near
it. -/
lemma Good.joined {m : ℕ} (hm : 0 < m) {V : Set ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    {q : ℤ × ℤ} (hq : Good m V q) {u v : ℂ} (hu : u ∈ V) (hv : v ∈ V)
    (huq : Near 1 q (big m u)) (hvq : Near 1 q (big m v)) :
    ReflTransGen (LinkAt m V q) u v := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := side_pos hm
  set T : Set ℂ := {z | Near 1 q (big m z)} with hT
  have hconv : Convex ℝ (segment ℝ u v) := convex_segment u v
  have hbox : ∀ z ∈ segment ℝ u v, Near 1 q (big m z) := by
    have box : ∀ (s : ℝ), 0 < s → ∀ (x y : ℝ) (a : ℤ), |a - ⌊x / s⌋| ≤ 1 → |a - ⌊y / s⌋| ≤ 1 →
        ∀ t ∈ segment ℝ x y, |a - ⌊t / s⌋| ≤ 1 := by
      intro s hs x y a hx hy t ht
      rw [segment_eq_uIcc, mem_uIcc] at ht
      rw [abs_le] at hx hy ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have a1 := Int.floor_le_floor (div_le_div_of_nonneg_right h1 hs.le)
        have a2 := Int.floor_le_floor (div_le_div_of_nonneg_right h2 hs.le)
        omega
    intro z hz
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
    refine ⟨box _ hL u.re v.re _ huq.1 hvq.1 _ ⟨α, β, hα, hβ, hαβ, by simp⟩,
      box _ hL u.im v.im _ huq.2 hvq.2 _ ⟨α, β, hα, hβ, hαβ, by simp⟩⟩
  -- every small square met by the segment holds a point, and these points are near `q`
  have near4 : ∀ z w : ℂ, z ∈ segment ℝ u v → idx m w = idx m z → big m w = big m z := by
    intro z w _ h
    rw [big_eq_up hm, big_eq_up hm, h]
  have hfull : ∀ i ∈ idx (m : ℝ) '' segment ℝ u v, ∃ w ∈ V, idx m w = i := by
    rintro _ ⟨z, hz, rfl⟩
    refine hq.full _ ?_
    rw [← big_eq_up hm]
    have h := hbox z hz
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  have hjoin : ∀ a b : ℂ, a ∈ V → b ∈ V → Near 1 q (big m a) → dist a b < 3 * m →
      ReflTransGen (LinkAt m V q) a b := by
    intro a b ha hb haq hab
    have hac : dist a (ctr m q) ≤ 4 * side m := by
      refine (dist_ctr_le hm haq).trans ?_
      push_cast
      linarith
    refine rtg_mono (fun x y h => ⟨h.1, ?_, ?_⟩) (hq.joined_short hm hV ha hb hac hab)
    · refine near_big_of_dist_ctr hm ?_
      have := dist_triangle x a (ctr m q)
      linarith [h.2.1]
    · refine near_big_of_dist_ctr hm ?_
      have := dist_triangle y a (ctr m q)
      linarith [h.2.2]
  have close : ∀ a b : ℂ, Near 1 (idx m a) (idx m b) → dist a b < 3 * m := by
    intro a b h
    refine (dist_lt_of_near hm0 h).trans_le (le_of_eq ?_)
    push_cast
    ring
  have walk : ∀ i, Joined (idx (m : ℝ) '' segment ℝ u v) (idx m u) i →
      ∀ w ∈ V, idx m w = i → Near 1 q (big m w) → ReflTransGen (LinkAt m V q) u w := by
    intro i hi
    induction hi with
    | refl =>
      intro w hw hwi _
      exact hjoin u w hu hw huq (close _ _ (hwi ▸ near_refl _ _))
    | @tail i j _ hstep ih =>
      intro w hw hwi _
      obtain ⟨hi', hj', hij⟩ := hstep
      obtain ⟨w0, hw0, hw0i⟩ := hfull i hi'
      have hw0q : Near 1 q (big m w0) := by
        obtain ⟨z, hz, hzi⟩ := hi'
        rw [near4 z w0 hz (hw0i.trans hzi.symm)]
        exact hbox z hz
      refine (ih w0 hw0 hw0i hw0q).trans (hjoin w0 w hw0 hw hw0q (close _ _ ?_))
      rw [hw0i, hwi]
      exact hij
  exact walk _ (joined_of_convex hm0 hconv (left_mem_segment ℝ u v) (right_mem_segment ℝ u v))
    v hv rfl hvq

/-! ### Remark (F) -/

/-- **Remark (F).** A lune longer than `3 m` whose closure holds `p` has a point of the process
near `p`, as long as the squares around `p` are full. -/
lemma exists_mem_lune {m : ℕ} (hm : 0 < m) {V : Set ℂ} {u v p : ℂ} (huv : 3 * m < dist u v)
    (hpu : dist p u ≤ dist u v) (hpv : dist p v ≤ dist u v)
    (hfull : ∀ i : ℤ × ℤ, Near 1 (big m p) (up m i) → ∃ w ∈ V, idx m w = i) :
    ∃ w ∈ V, dist w u < dist u v ∧ dist w v < dist u v ∧ dist w p < 6 * m ∧
      Near 1 (big m p) (big m w) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set d := dist u v with hd
  set n : ℂ := (u + v) / 2 with hn
  have hnu : dist n u = d / 2 := by
    rw [hd, dist_eq_norm, dist_eq_norm, show n - u = (v - u) / 2 by rw [hn]; ring, norm_div,
      norm_sub_rev]
    norm_num
  have hnv : dist n v = d / 2 := by
    rw [hd, dist_eq_norm, dist_eq_norm, show n - v = (u - v) / 2 by rw [hn]; ring, norm_div]
    norm_num
  have hpn : dist p n ≤ d := by
    have h := (convex_closedBall p d).add_smul_sub_mem (x := u) (y := v)
      (mem_closedBall.2 (by rwa [dist_comm])) (mem_closedBall.2 (by rwa [dist_comm]))
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have e : u + (1 / 2 : ℝ) • (v - u) = n := by
      rw [hn, Complex.real_smul]
      push_cast
      ring
    rw [e, mem_closedBall, dist_comm] at h
    exact h
  -- a disc of radius `29/20 m` in the lune, near `p`
  obtain ⟨c, hcu, hcv, hcp⟩ : ∃ c : ℂ, dist c u ≤ d - 29 / 20 * m ∧ dist c v ≤ d - 29 / 20 * m ∧
      dist c p ≤ 29 / 10 * m := by
    by_cases hclose : dist p n ≤ 29 / 10 * m
    · exact ⟨n, by linarith, by linarith, by rwa [dist_comm]⟩
    rw [not_le] at hclose
    have hpn0 : 0 < dist p n := lt_trans (by positivity) hclose
    set t : ℝ := 29 / 10 * m / dist p n with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpn0]; exact hclose.le
    have htd : 29 / 20 * (m : ℝ) ≤ t * d / 2 := by
      have h1 : t * dist p n = 29 / 10 * m := by rw [ht, div_mul_cancel₀ _ hpn0.ne']
      have h2 := mul_le_mul_of_nonneg_left hpn ht0
      linarith
    refine ⟨AffineMap.lineMap p n t, ?_, ?_, ?_⟩
    rotate_left 2
    · rw [dist_lineMap_left, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hpn0.ne']
    all_goals
      rw [AffineMap.lineMap_apply_module]
    · have h := (convexOn_univ_dist u).2 (mem_univ p) (mem_univ n) (show 0 ≤ 1 - t by linarith)
        ht0 (by ring)
      simp only [smul_eq_mul] at h
      rw [hnu] at h
      have := mul_le_mul_of_nonneg_left hpu (show 0 ≤ 1 - t by linarith)
      linarith
    · have h := (convexOn_univ_dist v).2 (mem_univ p) (mem_univ n) (show 0 ≤ 1 - t by linarith)
        ht0 (by ring)
      simp only [smul_eq_mul] at h
      rw [hnv] at h
      have := mul_le_mul_of_nonneg_left hpv (show 0 ≤ 1 - t by linarith)
      linarith
  have h6 := six_le_side hm
  have hcq : Near 1 (big m p) (big m c) := by
    refine near_idx (side_pos hm) ?_
    rw [dist_comm, Nat.cast_one, one_mul]
    linarith
  obtain ⟨w, hw, hwc⟩ := hfull (idx m c) (by rwa [← big_eq_up hm])
  have hdist : dist w c < 29 / 20 * m := by
    have h1 : idx m w = idx m c := hwc
    have key : ∀ x y : ℝ, ⌊x / m⌋ = ⌊y / m⌋ → |x - y| < m := by
      intro x y h
      have := abs_sub_lt_of_near (j := 0) hm0 (x := x) (y := y) (by rw [h]; simp)
      simpa using this
    have a := key _ _ (congrArg Prod.fst h1)
    have b := key _ _ (congrArg Prod.snd h1)
    rw [dist_eq_norm]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      ← abs_mul_abs_self (w.re - c.re), ← abs_mul_abs_self (w.im - c.im)]
    have a' := mul_self_lt_mul_self (abs_nonneg _) a
    have b' := mul_self_lt_mul_self (abs_nonneg _) b
    nlinarith
  refine ⟨w, hw, ?_, ?_, ?_, ?_⟩
  · have := dist_triangle w c u
    linarith
  · have := dist_triangle w c v
    linarith
  · have := dist_triangle w c p
    linarith
  · have e : big m w = big m c := by rw [big_eq_up hm, big_eq_up hm, hwc]
    rwa [e]

end Linear
end ProximityRoutesKPZ

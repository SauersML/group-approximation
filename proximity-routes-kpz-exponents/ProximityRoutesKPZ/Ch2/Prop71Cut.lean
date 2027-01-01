/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Fence
public import ProximityRoutesKPZ.Rate
public import ProximityRoutesKPZ.Routes
public import ProximityRoutesKPZ.Ch2.Prop71Junction

/-!
# Routes which use a highway

A set `w` of points is changed inside a thin corridor: the new set `V` has there one point near
each of the places `z - r / 2 + i / 2`. Routes of `w` outside the corridor survive, and two routes
of `w` which end near the corridor are joined along the highway.
-/

@[expose] public section

set_option autoImplicit false

open Metric Set Relation

namespace ProximityRoutesKPZ
namespace P71

/-- The places of the highway. -/
noncomputable def place (z : ℂ) (r i : ℕ) : ℂ := z + (((i : ℝ) / 2 - r / 2 : ℝ) : ℂ)

/-- The corridor: the points within `1` of a place of the highway. -/
noncomputable def corridor (z : ℂ) (r : ℕ) : Set ℂ := ⋃ i ∈ Iic (2 * r), closedBall (place z r i) 1

/-- The allowed error of a point of the highway. -/
noncomputable def tol (r : ℕ) : ℝ := 1 / (16 * (r + 1))

lemma tol_pos (r : ℕ) : 0 < tol r := by unfold tol; positivity

lemma tol_le (r : ℕ) : tol r ≤ 1 / 16 := by
  unfold tol
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  linarith

lemma mul_tol_le (r : ℕ) : (2 * r : ℝ) * (2 * tol r) ≤ 1 / 4 := by
  unfold tol
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [show (2 * r : ℝ) * (2 * (1 / (16 * (r + 1)))) = r / (4 * (r + 1)) by field_simp; ring,
    div_le_iff₀ (by positivity)]
  linarith

lemma dist_place (z : ℂ) (r i j : ℕ) : dist (place z r i) (place z r j) = |(i : ℝ) - j| / 2 := by
  unfold place
  rw [dist_add_left, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show (i : ℝ) / 2 - r / 2 - (j / 2 - r / 2) = (i - j) / 2 by ring, abs_div, abs_two]

lemma dist_place_centre (z : ℂ) {r i : ℕ} (hi : i ≤ 2 * r) : dist (place z r i) z ≤ r / 2 := by
  unfold place
  rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : (i : ℝ) ≤ 2 * r := by exact_mod_cast hi
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  constructor <;> linarith

lemma mem_corridor {z p : ℂ} {r : ℕ} : p ∈ corridor z r ↔ ∃ i ≤ 2 * r, dist p (place z r i) ≤ 1 := by
  simp [corridor]

lemma dist_centre_of_mem_corridor {z p : ℂ} {r : ℕ} (hp : p ∈ corridor z r) :
    dist p z ≤ r / 2 + 1 := by
  obtain ⟨i, hi, h⟩ := mem_corridor.1 hp
  have := dist_triangle p (place z r i) z
  have := dist_place_centre z hi
  linarith

/-- The things which are needed of the old set `w` and the new set `V` near the place `z`. -/
structure Site (E : Set ℂ → ℂ → ℂ → Prop) (w V : Set ℂ) (z : ℂ) (r N m : ℕ) (D : ℝ)
    (h : ℕ → ℂ) : Prop where
  rule : IsNetworkRule E
  big : 4 ≤ D
  small : 100 * D ≤ r
  room : (2 * (m : ℝ) + 5) * (6 * D) ≤ r
  near : ∀ i ≤ 2 * r, dist (h i) (place z r i) < tol r
  inside : V ∩ corridor z r = h '' Iic (2 * r)
  outside : ∀ p, p ∉ corridor z r → (p ∈ V ↔ p ∈ w)
  dense : ∀ q, dist q z ≤ 10 * r → ∃ v ∈ w, v ∉ corridor z r ∧ dist v q < D / 4
  finite : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite
  nochain : ∀ c, dist c z ≤ 2 * r →
    ¬ WChain V (h '' Iic (2 * r)) (6 * D) c ((2 * (m : ℝ) + 5) * (6 * D)) m
  count : ∀ c, dist c z ≤ 2 * r → (V ∩ closedBall c ((2 * (m : ℝ) + 5) * (6 * D))).ncard ≤ N

variable {E : Set ℂ → ℂ → ℂ → Prop} {w V : Set ℂ} {z : ℂ} {r N m : ℕ} {D : ℝ} {h : ℕ → ℂ}

lemma Site.Dpos (S : Site E w V z r N m D h) : 0 < D := by linarith [S.big]

lemma Site.mem_V (S : Site E w V z r N m D h) {i : ℕ} (hi : i ≤ 2 * r) :
    h i ∈ V ∧ h i ∈ corridor z r := by
  have : h i ∈ V ∩ corridor z r := by rw [S.inside]; exact ⟨i, hi, rfl⟩
  exact this

lemma Site.dist_h (S : Site E w V z r N m D h) {i j : ℕ} (hi : i ≤ 2 * r) (hj : j ≤ 2 * r) :
    |dist (h i) (h j) - |(i : ℝ) - j| / 2| ≤ 2 * tol r := by
  rw [← dist_place z r i j, abs_le]
  have a := S.near i hi
  have b := S.near j hj
  have t1 := dist_triangle4 (h i) (place z r i) (place z r j) (h j)
  have t2 := dist_triangle4 (place z r i) (h i) (h j) (place z r j)
  rw [dist_comm (place z r j)] at t1
  rw [dist_comm (place z r i) (h i)] at t2
  constructor <;> linarith

lemma Site.inj (S : Site E w V z r N m D h) {i j : ℕ} (hi : i ≤ 2 * r) (hj : j ≤ 2 * r)
    (e : h i = h j) : i = j := by
  have := S.dist_h hi hj
  rw [e, dist_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at this
  have t := tol_le r
  by_contra hne
  have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (by omega)
    exact_mod_cast h1
  linarith

/-- Consecutive points of the highway are joined. -/
lemma Site.adj (S : Site E w V z r N m D h) {i : ℕ} (hi : i + 1 ≤ 2 * r) :
    rngAdj V (h i) (h (i + 1)) ∧ dist (h i) (h (i + 1)) ≤ 1 / 2 + 2 * tol r := by
  have hi0 : i ≤ 2 * r := by omega
  have t := tol_le r
  have d := S.dist_h hi0 hi
  have e : |(i : ℝ) - (i + 1 : ℕ)| = 1 := by
    push_cast
    rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
  rw [e, abs_le] at d
  refine ⟨⟨fun e' => ?_, disjoint_left.2 fun p hp hpV => ?_⟩, by linarith [d.2]⟩
  · have := S.inj hi0 hi e'
    omega
  obtain ⟨h1, h2⟩ := hp
  rw [mem_ball] at h1 h2
  have hpK : p ∈ corridor z r := by
    refine mem_corridor.2 ⟨i, hi0, ?_⟩
    have := dist_triangle p (h i) (place z r i)
    have := S.near i hi0
    linarith [d.2]
  have : p ∈ h '' Iic (2 * r) := by rw [← S.inside]; exact ⟨hpV, hpK⟩
  obtain ⟨j, hj, rfl⟩ := this
  have a := (abs_le.1 (S.dist_h hj hi0)).1
  have b := (abs_le.1 (S.dist_h hj hi)).1
  have k1 : |(j : ℝ) - i| < 2 := by linarith [d.2]
  have k2 : |(j : ℝ) - (i + 1 : ℕ)| < 2 := by linarith [d.2]
  have l1 : |(j : ℤ) - i| < 2 := by exact_mod_cast k1
  have l2 : |(j : ℤ) - (i + 1 : ℕ)| < 2 := by exact_mod_cast k2
  rw [abs_lt] at l1 l2
  have : j = i ∨ j = i + 1 := by omega
  rcases this with rfl | rfl
  · exact lt_irrefl _ h2
  · rw [dist_comm] at h1
    exact lt_irrefl _ h1

/-- The highway from `h i` to `h (i + k)`, as a list. -/
noncomputable def road (h : ℕ → ℂ) (i k : ℕ) : List ℂ := (List.range' i (k + 1)).map h

lemma road_zero (h : ℕ → ℂ) (i : ℕ) : road h i 0 = [h i] := rfl

lemma road_succ (h : ℕ → ℂ) (i k : ℕ) : road h i (k + 1) = h i :: road h (i + 1) k := by
  rw [road, road, List.range'_succ, List.map_cons]

lemma road_head (h : ℕ → ℂ) (i k : ℕ) : (road h i k).head? = some (h i) := by
  cases k with
  | zero => rfl
  | succ k => rw [road_succ]; rfl

lemma road_last (h : ℕ → ℂ) (i k : ℕ) : (road h i k).getLast? = some (h (i + k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [road_succ, List.getLast?_cons, ih]
    simp [show i + 1 + k = i + (k + 1) by omega]

lemma road_mem {h : ℕ → ℂ} {i k : ℕ} {v : ℂ} (hv : v ∈ road h i k) :
    ∃ j, i ≤ j ∧ j ≤ i + k ∧ v = h j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  rw [List.mem_range'_1] at hj
  exact ⟨j, hj.1, by omega, rfl⟩

lemma Site.road_chain (S : Site E w V z r N m D h) {i k : ℕ} (hik : i + k ≤ 2 * r)
    {R : ℂ → ℂ → Prop} (hR : ∀ j, i ≤ j → j + 1 ≤ i + k → R (h j) (h (j + 1))) :
    (road h i k).IsChain R ∧ pathLength (road h i k) ≤ k * (1 / 2 + 2 * tol r) := by
  induction k generalizing i with
  | zero => simp [road_zero, pathLength]
  | succ k ih =>
    have ih' := ih (i := i + 1) (by omega) fun j h1 h2 => hR j (by omega) (by omega)
    have a := (S.adj (i := i) (by omega)).2
    have b := hR i le_rfl (by omega)
    rw [road_succ]
    have e : road h (i + 1) k = h (i + 1) :: (road h (i + 1) k).tail := by
      cases k with
      | zero => rfl
      | succ k => rw [road_succ]; rfl
    rw [e] at ih' ⊢
    refine ⟨List.isChain_cons_cons.2 ⟨b, ih'.1⟩, ?_⟩
    rw [pathLength]
    push_cast
    linarith [ih'.2]

/-- The highway between two of its points: a route of the network, hardly longer than their
distance. -/
lemma Site.highway (S : Site E w V z r N m D h) {i j : ℕ} (hi : i ≤ 2 * r) (hj : j ≤ 2 * r) :
    ∃ l : List ℂ, l.IsChain (E V) ∧ (∀ v ∈ l, v ∈ V) ∧ l.head? = some (h i) ∧
      l.getLast? = some (h j) ∧ pathLength l ≤ dist (h i) (h j) + 1 := by
  have key : ∀ i j : ℕ, i ≤ j → j ≤ 2 * r → ∃ l : List ℂ, l.IsChain (E V) ∧ (∀ v ∈ l, v ∈ V) ∧
      l.head? = some (h i) ∧ l.getLast? = some (h j) ∧ pathLength l ≤ dist (h i) (h j) + 1 := by
    intro i j hij hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hc := S.road_chain (i := i) (k := k) hj (R := E V) fun a h1 h2 =>
      S.rule.of_rngAdj (S.adj (i := a) (by omega)).1
    refine ⟨road h i k, hc.1, fun v hv => ?_, road_head _ _ _, road_last _ _ _,
      hc.2.trans ?_⟩
    · obtain ⟨a, -, ha, rfl⟩ := road_mem hv
      exact (S.mem_V (by omega)).1
    have d := (abs_le.1 (S.dist_h (i := i) (j := i + k) (by omega) hj)).1
    have e : |(i : ℝ) - (i + k : ℕ)| = k := by
      push_cast
      rw [show (i : ℝ) - (i + k) = -k by ring, abs_neg, Nat.abs_cast]
    rw [e] at d
    have h1 : (k : ℝ) * (2 * tol r) ≤ (2 * r) * (2 * tol r) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [tol_pos r])
      exact_mod_cast (show k ≤ 2 * r by omega)
    have h2 := mul_tol_le r
    have h3 := tol_le r
    linarith
  rcases le_total i j with hij | hij
  · exact key i j hij hj
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := key j i hij hi
  refine ⟨l.reverse, ?_, fun v hv => h2 v (List.mem_reverse.1 hv), ?_, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact h1.imp fun _ _ a => Rate.adj_symm S.rule a
  · rw [List.head?_reverse]; exact h4
  · rw [List.getLast?_reverse]; exact h3
  · rw [Rate.pathLength_reverse, dist_comm]; exact h5

/-- In a dense set, edges near `z` are short. -/
lemma Site.short (S : Site E w V z r N m D h) {X : Set ℂ} (hX : X = w ∨ X = V) {u v : ℂ}
    (hu : dist u z ≤ 9 * r) (huv : E X u v) : dist u v < D := by
  have D0 := S.Dpos
  by_contra hc
  rw [not_lt] at hc
  have hd : 0 < dist u v := D0.trans_le hc
  set q : ℂ := AffineMap.lineMap u v (D / 2 / dist u v) with hq
  have t1 : D / 2 / dist u v ≤ 1 := by
    rw [div_le_one hd]; linarith
  have t0 : 0 ≤ D / 2 / dist u v := by positivity
  have qseg : q ∈ segment ℝ u v := by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨t0, t1⟩, rfl⟩
  have qu : dist q u = D / 2 := by
    rw [hq, dist_lineMap_left, Real.norm_of_nonneg t0, div_mul_cancel₀ _ hd.ne']
  have qv : D / 2 ≤ dist q v := by
    have := dist_triangle u q v
    rw [dist_comm u q, qu] at this
    linarith
  obtain ⟨c, hc1, hc2⟩ := Fence.empty_near S.rule huv qseg (t := D / 2) (by linarith) qu.ge qv
  have cz : dist c z ≤ 10 * r := by
    have := dist_triangle4 c q u z
    have := S.small
    linarith
  obtain ⟨a, ha, haK, had⟩ := S.dense c cz
  have haX : a ∈ X := by
    rcases hX with rfl | rfl
    · exact ha
    · exact (S.outside a haK).2 ha
  refine disjoint_left.1 hc2 (mem_ball.2 ?_) haX
  linarith

/-- A disc inside a convex set, near one of its points. -/
lemma disc_near {T : Set ℂ} (hT : Convex ℝ T) {o p : ℂ} {ρ D : ℝ} (hb : ball o ρ ⊆ T)
    (hp : p ∈ T) (hD : 0 < D) (hρ : D ≤ ρ) (hd : dist p o ≤ 2 * ρ) :
    ∃ q, dist q p ≤ D ∧ ball q (D / 2) ⊆ T := by
  have ρ0 : 0 < ρ := hD.trans_le hρ
  set t : ℝ := D / (2 * ρ) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith
  have tρ : t * ρ = D / 2 := by rw [ht]; field_simp
  refine ⟨p + t • (o - p), ?_, fun a ha => ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le,
      ← dist_eq_norm, dist_comm]
    refine (mul_le_mul_of_nonneg_left hd t0.le).trans_eq ?_
    linear_combination 2 * tρ
  set b : ℂ := o + t⁻¹ • (a - (p + t • (o - p))) with hbdef
  have hbT : b ∈ T := by
    refine hb (mem_ball.2 ?_)
    rw [hbdef, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg t0.le, inv_mul_lt_iff₀ t0, tρ, ← dist_eq_norm]
    exact mem_ball.1 ha
  have e : a = (1 - t) • p + t • b := by
    rw [hbdef, smul_add, smul_inv_smul₀ t0.ne', sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact hT hp hbT (by linarith) t0.le (by ring)

/-- Edges of `w` far from the corridor are edges of `V`. -/
lemma Site.survive (S : Site E w V z r N m D h) {u v : ℂ} (huv : E w u v)
    (hu : ∀ p ∈ corridor z r, 3 * D < dist u p) : E V u v := by
  have D0 := S.Dpos
  -- a disc of `w` of radius `D / 2` near a point of the corridor is impossible
  have key : ∀ (T : Set ℂ), Disjoint T w → ∀ p ∈ corridor z r,
      (∃ q, dist q p ≤ D ∧ ball q (D / 2) ⊆ T) → False := by
    rintro T hT p hp ⟨q, hq, hsub⟩
    have hqz : dist q z ≤ 10 * r := by
      have := dist_triangle q p z
      have := dist_centre_of_mem_corridor hp
      have := S.small
      have := S.big
      linarith
    obtain ⟨a, ha, -, had⟩ := S.dense q hqz
    exact disjoint_left.1 hT (hsub (mem_ball.2 (by linarith))) ha
  have inK : ∀ (T : Set ℂ), Disjoint T w → ∀ p ∈ T, p ∈ V → p ∈ corridor z r := by
    intro T hT p hp hpV
    by_contra hK
    exact disjoint_left.1 hT hp ((S.outside p hK).1 hpV)
  rcases S.rule with ⟨T, hT, rfl⟩ | rfl
  · obtain ⟨hne, hdisj⟩ := huv
    refine ⟨hne, disjoint_left.2 fun p hp hpV => ?_⟩
    have hpK := inK _ hdisj p hp hpV
    have lune := region_subset_lune hT hne hp
    have l1 := mem_ball.1 lune.1
    have l2 := mem_ball.1 lune.2
    have far := hu p hpK
    rw [dist_comm] at far
    have hρ : D ≤ dist u v / 2 := by linarith
    have hd : dist p ((u + v) / 2) ≤ 2 * (dist u v / 2) := by
      have e : p - (u + v) / 2 = (p - u) / 2 + (p - v) / 2 := by ring
      have t := norm_add_le ((p - u) / 2) ((p - v) / 2)
      rw [← e, norm_div, norm_div, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
        Complex.norm_two] at t
      linarith
    have cv : Convex ℝ (region T u v) := by
      have e : region T u v = (fun a => (u + v) / 2 + a) ''
          (LinearMap.mulLeft ℝ ((v - u) / 2) '' T) := by
        rw [region, image_image]
        rfl
      rw [e]
      exact (hT.convex.linear_image _).translate _
    exact key _ hdisj p hpK
      (disc_near cv (ball_subset_region hT hne) hp D0 hρ hd)
  · obtain ⟨hne, o, ρ, h1, h2, hdisj⟩ := huv
    refine ⟨hne, o, ρ, h1, h2, disjoint_left.2 fun p hp hpV => ?_⟩
    have hpK := inK _ hdisj p hp hpV
    have far := hu p hpK
    have po := mem_ball.1 hp
    rcases le_total D ρ with hρ | hρ
    · have ρ0 : 0 ≤ ρ := D0.le.trans hρ
      exact key _ hdisj p hpK (disc_near (convex_ball o ρ) subset_rfl hp D0 hρ (by linarith))
    · have := dist_triangle u o p
      rw [dist_comm u o, h1, dist_comm o p] at this
      linarith

/-- A point near a place of the highway. -/
noncomputable def Close (z : ℂ) (r : ℕ) (D : ℝ) (v : ℂ) : Prop := ∃ i ≤ 2 * r, dist v (place z r i) ≤ 5 * D

lemma Site.far_of_not_close (S : Site E w V z r N m D h) {v : ℂ} (hv : ¬ Close z r D v) :
    ∀ p ∈ corridor z r, 3 * D < dist v p := by
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_corridor.1 hp
  by_contra hc
  refine hv ⟨i, hi, ?_⟩
  have := dist_triangle v p (place z r i)
  have := S.big
  linarith

/-- The part of a route of `w` up to its first point near the highway is a route of `V`. -/
lemma Site.prefix (S : Site E w V z r N m D h) : ∀ (g : List ℂ) (s t : ℂ), g.IsChain (E w) →
    (∀ v ∈ g, v ∈ w) → g.head? = some s → g.getLast? = some t → ¬ Close z r D s →
    Close z r D t →
    ∃ (l : List ℂ) (c : ℂ), l.IsChain (E V) ∧ (∀ v ∈ l, v ∈ V) ∧ l.head? = some s ∧
      l.getLast? = some c ∧ c ∈ V ∧ Close z r D c ∧ pathLength l + dist c t ≤ pathLength g := by
  intro g
  induction g with
  | nil => intro s t _ _ h; simp at h
  | cons a g ih =>
    intro s t hc hw hs ht hfar hclose
    obtain rfl : a = s := by simpa using hs
    cases g with
    | nil =>
      obtain rfl : a = t := by simpa using ht
      exact (hfar hclose).elim
    | cons b g =>
      rw [List.isChain_cons_cons] at hc
      have D0 := S.Dpos
      have afar := S.far_of_not_close hfar
      have notK : ∀ v, (∀ p ∈ corridor z r, 3 * D < dist v p) → v ∉ corridor z r := by
        intro v hv hK
        have := hv v hK
        rw [dist_self] at this
        linarith
      have aV : a ∈ V := (S.outside a (notK a afar)).2 (hw a List.mem_cons_self)
      have edge : E V a b := S.survive hc.1 afar
      have ht' : (b :: g).getLast? = some t := by simpa [List.getLast?_cons_cons] using ht
      by_cases hb : Close z r D b
      · obtain ⟨i, hi, hbi⟩ := hb
        have bz : dist b z ≤ 9 * r := by
          have := dist_triangle b (place z r i) z
          have := dist_place_centre z hi
          have := S.small
          linarith
        have short : dist b a < D := S.short (Or.inl rfl) bz (Rate.adj_symm S.rule hc.1)
        have bfar : ∀ p ∈ corridor z r, 3 * D < dist b p := by
          intro p hp
          obtain ⟨j, hj, hpj⟩ := mem_corridor.1 hp
          have h5 : 5 * D < dist a (place z r j) := by
            by_contra h
            exact hfar ⟨j, hj, not_lt.1 h⟩
          have := dist_triangle4 a b p (place z r j)
          rw [dist_comm a b] at this
          have := S.big
          linarith
        have bV : b ∈ V := (S.outside b (notK b bfar)).2 (hw b (by simp))
        refine ⟨[a, b], b, by simpa using edge, ?_, rfl, rfl, bV, ⟨i, hi, hbi⟩, ?_⟩
        · intro v hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact aV
          · rw [List.mem_singleton] at hv
            exact hv ▸ bV
        · have := dist_le_pathLength (b :: g) b t rfl ht'
          simp only [pathLength]
          linarith
      · obtain ⟨l, c, h1, h2, h3, h4, h5, h6, h7⟩ := ih b t hc.2
          (fun v hv => hw v (List.mem_cons_of_mem _ hv)) rfl ht' hb hclose
        cases l with
        | nil => simp at h3
        | cons b' l =>
          obtain rfl : b' = b := by simpa using h3
          refine ⟨a :: b' :: l, c, List.isChain_cons_cons.2 ⟨edge, h1⟩, ?_, rfl,
            by simpa [List.getLast?_cons_cons] using h4, h5, h6, ?_⟩
          · intro v hv
            rcases List.mem_cons.1 hv with rfl | hv
            · exact aV
            · exact h2 v hv
          · simp only [pathLength]
            linarith

/-- Gluing two routes at their common point. -/
lemma glue {R : ℂ → ℂ → Prop} {l₁ l₂ : List ℂ} {s c t : ℂ} (h₁ : l₁.IsChain R)
    (h₂ : l₂.IsChain R) (hs : l₁.head? = some s) (hc₁ : l₁.getLast? = some c)
    (hc₂ : l₂.head? = some c) (ht : l₂.getLast? = some t) :
    ∃ l : List ℂ, l.IsChain R ∧ (∀ v ∈ l, v ∈ l₁ ∨ v ∈ l₂) ∧ l.head? = some s ∧
      l.getLast? = some t ∧ pathLength l = pathLength l₁ + pathLength l₂ := by
  induction l₁ generalizing s with
  | nil => simp at hs
  | cons a l₁ ih =>
    obtain rfl : a = s := by simpa using hs
    cases l₁ with
    | nil =>
      obtain rfl : a = c := by simpa using hc₁
      exact ⟨l₂, h₂, fun v hv => Or.inr hv, hc₂, ht, by simp [pathLength]⟩
    | cons b l₁ =>
      rw [List.isChain_cons_cons] at h₁
      obtain ⟨l, k1, k2, k3, k4, k5⟩ := ih (s := b) h₁.2 rfl
        (by simpa [List.getLast?_cons_cons] using hc₁)
      cases l with
      | nil => simp at k3
      | cons b' l =>
        obtain rfl : b' = b := by simpa using k3
        refine ⟨a :: b' :: l, List.isChain_cons_cons.2 ⟨h₁.1, k1⟩, fun v hv => ?_, rfl,
          by simpa [List.getLast?_cons_cons] using k4, ?_⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact Or.inl List.mem_cons_self
          · rcases k2 v hv with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
        · simp only [pathLength] at k5 ⊢
          rw [k5, add_assoc]

/-- A route of `w` which ends near the highway gives a route of `V` which ends on it. -/
lemma Site.enter (S : Site E w V z r N m D h) {g : List ℂ} {s t : ℂ} (hg : g.IsChain (E w))
    (hw : ∀ v ∈ g, v ∈ w) (hs : g.head? = some s) (ht : g.getLast? = some t)
    (hfar : ¬ Close z r D s) (hclose : Close z r D t) :
    ∃ (l : List ℂ) (i : ℕ), i ≤ 2 * r ∧ l.IsChain (E V) ∧ (∀ v ∈ l, v ∈ V) ∧
      l.head? = some s ∧ l.getLast? = some (h i) ∧
      pathLength l + dist (h i) t ≤ pathLength g + 6 * D + 6 * D * N := by
  have D0 := S.Dpos
  obtain ⟨l, c, h1, h2, h3, h6, h4, ⟨i, hi, hci⟩, h7⟩ :=
    S.prefix g s t hg hw hs ht hfar hclose
  set ρ : ℝ := (2 * (m : ℝ) + 5) * (6 * D) with hρ
  have cz : dist c z ≤ 2 * r := by
    have := dist_triangle c (place z r i) z
    have := dist_place_centre z hi
    have := S.small
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have ch : dist c (h i) < 6 * D := by
    have := dist_triangle c (place z r i) (h i)
    rw [dist_comm (place z r i)] at this
    have := S.near i hi
    have := tol_le r
    have := S.big
    linarith
  have hfin : (V ∩ closedBall c ρ).Finite := by
    refine (S.finite (‖c‖ + ρ)).subset fun v hv => ⟨hv.1, mem_closedBall_zero_iff.2 ?_⟩
    have := mem_closedBall.1 hv.2
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' v c
    linarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hρ0 : 30 * D ≤ ρ := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ 2 * m + 5 by linarith)
      (show 0 ≤ 6 * D by linarith)
    linarith
  have hH : ∀ a ∈ h '' Iic (2 * r), ∀ b ∈ h '' Iic (2 * r), dist a b < 6 * D →
      dist c a ≤ ρ - 6 * D → ReflTransGen (P71.Hop V c ρ (6 * D)) a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hca
    change a ≤ 2 * r at ha
    change b ≤ 2 * r at hb
    -- walk along the highway
    have walk : ∀ i k : ℕ, i + k ≤ 2 * r →
        (∀ j, i ≤ j → j ≤ i + k → dist c (h j) ≤ ρ) →
        ReflTransGen (P71.Hop V c ρ (6 * D)) (h i) (h (i + k)) := by
      intro i k
      induction k with
      | zero => intro _ _; exact ReflTransGen.refl
      | succ k ih =>
        intro hik hin
        refine (ih (by omega) fun j a b => hin j a (by omega)).tail ?_
        have adj := S.adj (i := i + k) (by omega)
        refine ⟨(S.mem_V (by omega)).1, (S.mem_V (by omega)).1, adj.1, ?_,
          hin _ (by omega) (by omega), hin _ (by omega) (by omega)⟩
        have := tol_le r
        have := S.big
        change dist (h (i + k)) (h (i + k + 1)) < 6 * D
        linarith [adj.2]
    have within : ∀ j, min a b ≤ j → j ≤ max a b → dist c (h j) ≤ ρ := by
      intro j j1 j2
      have hj : j ≤ 2 * r := j2.trans (max_le ha hb)
      rcases eq_or_ne j b with hjb | hjb
      · have := dist_triangle c (h a) (h j)
        rw [← hjb] at hab
        linarith
      have d1 := (abs_le.1 (S.dist_h ha hj)).2
      have d2 := (abs_le.1 (S.dist_h ha hb)).1
      have e : |(a : ℝ) - j| + 1 ≤ |(a : ℝ) - b| := by
        have : |(a : ℤ) - j| + 1 ≤ |(a : ℤ) - b| := by
          rcases le_total a b with h | h
          · rw [min_eq_left h] at j1
            rw [max_eq_right h] at j2
            rw [abs_sub_comm, abs_of_nonneg (by omega), abs_sub_comm,
              abs_of_nonneg (by omega)]
            omega
          · rw [min_eq_right h] at j1
            rw [max_eq_left h] at j2
            rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
            omega
        exact_mod_cast this
      have := dist_triangle c (h a) (h j)
      have := tol_le r
      have := S.big
      linarith
    rcases le_total a b with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine walk a k hb fun j x y => within j ?_ ?_
      · rwa [min_eq_left hle]
      · rwa [max_eq_right hle]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine P71.joined_symm (walk b k ha fun j x y => within j ?_ ?_)
      · rwa [min_eq_right hle]
      · rwa [max_eq_left hle]
  have hj := P71.joined hfin (by linarith : 0 < 6 * D) le_rfl hH (S.nochain c cz) h4
    (S.mem_V hi).1 ch
  obtain ⟨l', k1, k2, k3, k4, k5⟩ :=
    P71.short_route hfin (by linarith : 0 < 6 * D) (by linarith) h4 hj
  obtain ⟨p, q1, q2, q3, q4, q5⟩ := glue (R := E V) h1
    (k1.imp fun _ _ a => S.rule.of_rngAdj a.2.2.1) h3 h6 k2 k3
  refine ⟨p, i, hi, q1, fun v hv => (q2 v hv).elim (h2 v) (k4 v), q3, q4, ?_⟩
  have hN : (6 * D) * ((V ∩ closedBall c ρ).ncard : ℝ) ≤ 6 * D * N :=
    mul_le_mul_of_nonneg_left (by rw [hρ]; exact_mod_cast S.count c cz) (by linarith)
  have t1 := dist_triangle (h i) c t
  rw [dist_comm (h i) c] at t1
  rw [q5]
  linarith

/-- **Two routes of `w` which end near the corridor are joined in `V` along the highway.** -/
theorem Site.through (S : Site E w V z r N m D h) {g₁ g₂ : List ℂ} {s₁ t₁ s₂ t₂ : ℂ}
    (hg₁ : g₁.IsChain (E w)) (hw₁ : ∀ v ∈ g₁, v ∈ w) (hs₁ : g₁.head? = some s₁)
    (ht₁ : g₁.getLast? = some t₁) (hg₂ : g₂.IsChain (E w)) (hw₂ : ∀ v ∈ g₂, v ∈ w)
    (hs₂ : g₂.head? = some s₂) (ht₂ : g₂.getLast? = some t₂) (hfar₁ : ¬ Close z r D s₁)
    (hclose₁ : Close z r D t₁) (hfar₂ : ¬ Close z r D s₂) (hclose₂ : Close z r D t₂) :
    ∃ l : List ℂ, l.IsChain (E V) ∧ (∀ v ∈ l, v ∈ V) ∧ l.head? = some s₁ ∧
      l.getLast? = some s₂ ∧
      pathLength l ≤ pathLength g₁ + pathLength g₂ + dist t₁ t₂ + 12 * D + 1 + 12 * D * N := by
  obtain ⟨l₁, i, hi, a1, a2, a3, a4, a5⟩ := S.enter hg₁ hw₁ hs₁ ht₁ hfar₁ hclose₁
  obtain ⟨l₂, j, hj, b1, b2, b3, b4, b5⟩ := S.enter hg₂ hw₂ hs₂ ht₂ hfar₂ hclose₂
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := S.highway hi hj
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := glue a1 c1 a3 a4 c3 c4
  have r1 : l₂.reverse.IsChain (E V) := by
    rw [List.isChain_reverse]
    exact b1.imp fun _ _ a => Rate.adj_symm S.rule a
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := glue p1 r1 p3 p4 (by rw [List.head?_reverse]; exact b4)
    (by rw [List.getLast?_reverse]; exact b3)
  refine ⟨q, q1, fun v hv => ?_, q3, q4, ?_⟩
  · rcases q2 v hv with h | h
    · exact (p2 v h).elim (a2 v) (c2 v)
    · exact b2 v (List.mem_reverse.1 h)
  have t := dist_triangle4 (h i) t₁ t₂ (h j)
  rw [dist_comm t₂] at t
  rw [q5, p5, Rate.pathLength_reverse]
  linarith

end P71
end ProximityRoutesKPZ

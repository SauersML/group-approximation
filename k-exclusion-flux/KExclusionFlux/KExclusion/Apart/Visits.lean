/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.RoutePieces
public import Mathlib.Data.List.Forall2

set_option autoImplicit false

/-!
# The visit of a route to a region, compared with whole units of time

A route visits a region `H` for the first time at the place `u` in the unit of time `k₁`, and for
the last time at the place `z` in the unit of time `k₂`. In general these two moments aren't whole
times. Let `D` be the price from `u` to `z` in the whole units of time strictly between `k₁` and
`k₂`. If there are none, `D` is the price of the steps from `u` to `z`.

* The part of the route between the two visits pays at least `D`, since the parts of it in the two
  end units pay at least for their steps (`Route.Visit.spans`).
* The best way from the beginning to the end of the route pays at most the two outer parts of the
  route, and `D`, and all rings of the clock of `u` in the unit `k₁` and of the clock of `z` in the
  unit `k₂` (`Route.Visit.price_le`): it may wait at `u` until the unit `k₁` is over, and at `z`
  from the beginning of the unit `k₂` on.

Both hold for all readings of the clocks, and the outer parts never visit `H`. So the first one can
be used with new clocks in `H`, and the second one with the old ones.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Lists of spots, one after the other -/

/-- The last place of a list of spots that is reached from the place `x`. -/
def lastPlace : ℤ → List Spot → ℤ
  | x, [] => x
  | _, s :: l => lastPlace s.place l

section Lists

variable (a b : ℝ) (ω : Blocks)

/-- The prices of two lists add up. -/
theorem pathPrice_append (y : ℤ) (l l' : List Spot) : ∀ x, pathPrice a b ω x (l ++ l') y =
    pathPrice a b ω x l (lastPlace x l) + pathPrice a b ω (lastPlace x l) l' y := by
  induction l with
  | nil =>
    intro x
    have h : lastPlace x [] = x := rfl
    rw [List.nil_append, h, pathPrice_nil, toll_self, zero_add]
  | cons s l ih =>
    intro x
    have h : lastPlace x (s :: l) = lastPlace s.place l := rfl
    rw [List.cons_append, pathPrice_cons, pathPrice_cons, h, ih s.place]
    ring

/-- Waiting at the place `v` in one unit of time, and then the way to `z`. -/
theorem pathPrice_wait (u : ℕ) (v z : ℤ) (l : List Spot) : (∀ s ∈ l, s.block = (v, u)) →
    pathPrice a b ω v l z =
      ((l.map fun s ↦ ringsIn (ω (v, u)) s.span).sum : ℕ) + toll a b v z := by
  induction l with
  | nil =>
    intro _
    rw [pathPrice_nil, List.map_nil, List.sum_nil, Nat.cast_zero, zero_add]
  | cons s l ih =>
    intro h
    have h1 : s.block = (v, u) := h s List.mem_cons_self
    have h2 : s.place = v := congrArg Prod.fst h1
    rw [pathPrice_cons, h1, h2, toll_self, ih fun r hr ↦ h r (List.mem_cons_of_mem s hr),
      List.map_cons, List.sum_cons, Nat.cast_add]
    ring

end Lists

/-- In disjoint sets of times there are at most all rings of the clock. -/
theorem sum_ringsIn_le (r : Growth.Line.Reading) {l : List Spot}
    (h : l.Pairwise fun s s' ↦ Disjoint s.span s'.span) :
    (l.map fun s ↦ ringsIn r s.span).sum ≤ r.1 := by
  classical
  have h1 : ∀ K : Set ℝ, ringsIn r K = ∑ j : Fin r.1, if r.2 j ∈ K then 1 else 0 :=
    fun K ↦ Finset.card_filter _ _
  have h2 : ∀ l : List Spot, (l.map fun s ↦ ringsIn r s.span).sum =
      ∑ j : Fin r.1, (l.map fun s ↦ if r.2 j ∈ s.span then 1 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, h1, ← Finset.sum_add_distrib]
  have h3 : ∀ (t : ℝ) (l : List Spot), (l.Pairwise fun s s' ↦ Disjoint s.span s'.span) →
      (l.map fun s ↦ if t ∈ s.span then 1 else 0).sum ≤ (1 : ℕ) := by
    intro t l
    induction l with
    | nil => exact fun _ ↦ Nat.zero_le 1
    | cons s l ih =>
      intro h
      obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h
      rw [List.map_cons, List.sum_cons]
      by_cases ht : t ∈ s.span
      · have h6 : (l.map fun s' ↦ if t ∈ s'.span then 1 else 0).sum = (0 : ℕ) :=
          List.sum_eq_zero fun n hn ↦ by
            obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hn
            exact if_neg (disjoint_left.1 (h4 s' hs') ht)
        exact (congrArg₂ (· + ·) (if_pos ht) h6).le
      · rw [if_neg ht, zero_add]
        exact ih h5
  rw [h2]
  refine (Finset.sum_le_sum fun j _ ↦ h3 (r.2 j) l h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### One unit of time -/

theorem Way.mem_spots {w : Way} {u : ℕ} {s : Spot} (h : s ∈ Way.spots w u) :
    ∃ j : Fin (w.1 + 1), s = ⟨w.2 j, u, w.1, j⟩ := by
  obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h
  exact ⟨j, hj.symm⟩

theorem Way.pairwise_spots (w : Way) (u : ℕ) : (Way.spots w u).Pairwise Spot.Before := by
  refine List.pairwise_ofFn.2 fun j j' h ↦ Or.inr ⟨rfl, ?_⟩
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 h)
  have h2 : (((j : ℕ) : ℝ) + 1) / (w.1 + 1) ≤ ((j' : ℕ) : ℝ) / (w.1 + 1) := by gcongr
  exact h2

/-- The same part of the same unit of time at another place. -/
def Spot.put (z : ℤ) (s : Spot) : Spot :=
  ⟨z, s.unit, s.k, s.j⟩

/-- The places of a way may be changed one by one. -/
theorem Way.exists_spots (w : Way) (u : ℕ) {l : List Spot}
    (h : List.Forall₂ (fun s r : Spot ↦ r = Spot.put r.place s) (Way.spots w u) l) :
    ∃ w' : Way, Way.spots w' u = l := by
  have hl : (Way.spots w u).length = w.1 + 1 := List.length_ofFn
  have hl' : l.length = w.1 + 1 := h.length_eq.symm.trans hl
  refine ⟨⟨w.1, fun j ↦ (l.get ⟨j.1, j.2.trans_eq hl'.symm⟩).place⟩, ?_⟩
  refine List.ext_getElem (List.length_ofFn.trans hl'.symm) fun i h1 h2 ↦ ?_
  have hi : i < w.1 + 1 := h2.trans_eq hl'
  have hi' : i < (Way.spots w u).length := hi.trans_eq hl.symm
  have h3 : l.get ⟨i, h2⟩ = Spot.put (l.get ⟨i, h2⟩).place ((Way.spots w u).get ⟨i, hi'⟩) :=
    h.get hi' h2
  have h4 : (Way.spots w u).get ⟨i, hi'⟩ = ⟨w.2 ⟨i, hi⟩, u, w.1, ⟨i, hi⟩⟩ := List.get_ofFn _ _
  have h5 : (Way.spots ⟨w.1, fun j ↦ (l.get ⟨j.1, j.2.trans_eq hl'.symm⟩).place⟩ u).get ⟨i, h1⟩ =
      ⟨(l.get ⟨i, h2⟩).place, u, w.1, ⟨i, hi⟩⟩ := List.get_ofFn _ _
  rw [h4] at h3
  exact h5.trans h3.symm

variable {a b : ℝ}

theorem exists_time_univ (k : ℕ) : ∃ i : ℤ, (i, k) ∈ (univ : Set (ℤ × ℕ)) :=
  ⟨0, mem_univ _⟩

theorem price_univ_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (u : ℕ) (x y : ℤ) :
    price a b univ ω u 0 x y = toll a b x y := by
  unfold price
  rw [cost_zero, ENNReal.toReal_ofReal (toll_nonneg ha hb x y)]

/-- The price of one unit of time is at most the price of a way. -/
theorem price_one_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (u : ℕ) (x y : ℤ) (w : Way) :
    price a b univ ω u 1 x y ≤ wayPrice a b (fun i ↦ ω (i, u)) x y w := by
  refine ENNReal.toReal_le_of_le_ofReal
    ((toll_nonneg ha hb x y).trans (toll_le_wayPrice a b _ x y w)) ?_
  have h : cost a b univ ω u 1 x y = ⨅ z, cost a b univ ω u 0 x z +
      unitCost a b {i | (i, u + 0) ∈ (univ : Set (ℤ × ℕ))} (fun i ↦ ω (i, u + 0)) z y :=
    cost_succ a b univ ω u 0 x y
  rw [h]
  refine iInf_le_of_le x ?_
  rw [cost_zero, toll_self, ENNReal.ofReal_zero, zero_add]
  exact iInf_le_of_le ⟨w, fun _ ↦ trivial⟩ le_rfl

/-- **Waiting instead of a part of the way.** In one unit of time, take a way over the spots `l₁`,
`l₂`, `l₃`. Instead of the middle part one may wait at any place `v` and then go to any place `z`.
This costs at most all rings of the clock of `v` and the steps from `v` to `z`. -/
theorem price_one_le_wait (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) {w : Way} {u : ℕ}
    {l₁ l₂ l₃ : List Spot} (h : Way.spots w u = l₁ ++ l₂ ++ l₃) (x y v z : ℤ) :
    price a b univ ω u 1 x y ≤ pathPrice a b ω x l₁ v + ((ω (v, u)).1 : ℕ) + toll a b v z +
      pathPrice a b ω z l₃ y := by
  have hsame : ∀ l : List Spot, List.Forall₂ (fun s r : Spot ↦ r = Spot.put r.place s) l l :=
    fun l ↦ List.forall₂_same.2 fun _ _ ↦ rfl
  have hput : List.Forall₂ (fun s r : Spot ↦ r = Spot.put r.place s) l₂ (l₂.map (Spot.put v)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ ↦ rfl)
  obtain ⟨w', hw'⟩ : ∃ w' : Way, Way.spots w' u = l₁ ++ l₂.map (Spot.put v) ++ l₃ := by
    refine Way.exists_spots w u ?_
    rw [h]
    exact List.rel_append (List.rel_append (hsame l₁) hput) (hsame l₃)
  have h1 := price_one_le ha hb ω u x y w'
  rw [← pathPrice_spots, hw'] at h1
  have h2 := pathPrice_append_le a b ω y z (l₁ ++ l₂.map (Spot.put v)) l₃ x
  have h3 := pathPrice_append_le a b ω z v l₁ (l₂.map (Spot.put v)) x
  have hblock : ∀ s ∈ l₂.map (Spot.put v), s.block = (v, u) := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    have h4 : r ∈ Way.spots w u := by
      rw [h]
      exact List.mem_append_left _ (List.mem_append_right _ hr)
    obtain ⟨j, rfl⟩ := Way.mem_spots h4
    rfl
  have hpair : (l₂.map (Spot.put v)).Pairwise fun s s' ↦ Disjoint s.span s'.span := by
    have h4 := Way.pairwise_spots w' u
    rw [hw'] at h4
    exact (List.pairwise_append.1 (List.pairwise_append.1 h4).1).2.1.imp_of_mem fun hs hs' h5 ↦
      h5.disjoint ((hblock _ hs).trans (hblock _ hs').symm)
  have h4 : ((((l₂.map (Spot.put v)).map fun s ↦ ringsIn (ω (v, u)) s.span).sum : ℕ) : ℝ) ≤
      ((ω (v, u)).1 : ℕ) := Nat.cast_le.2 (sum_ringsIn_le _ hpair)
  rw [pathPrice_wait a b ω u v z _ hblock] at h3
  linarith

/-! ### Units of time in a row -/

/-- The spots of several ways, one unit of time after the other, from the unit number `u` on. -/
def runSpots : ℕ → List Way → List Spot
  | _, [] => []
  | u, w :: W => Way.spots w u ++ runSpots (u + 1) W

theorem runSpots_nil (u : ℕ) : runSpots u [] = [] :=
  rfl

theorem runSpots_cons (u : ℕ) (w : Way) (W : List Way) :
    runSpots u (w :: W) = Way.spots w u ++ runSpots (u + 1) W :=
  rfl

theorem Route.spots_eq (ρ : Route) : ρ.spots = runSpots ρ.m (List.ofFn ρ.w) := by
  have key : ∀ (n m : ℕ) (w : Fin n → Way),
      (List.ofFn fun k : Fin n ↦ Way.spots (w k) (m + k)).flatten = runSpots m (List.ofFn w) := by
    intro n
    induction n with
    | zero =>
      intro m w
      simp only [List.ofFn_zero, List.flatten_nil, runSpots]
    | succ n ih =>
      intro m w
      have h1 : (fun k : Fin n ↦ Way.spots (w k.succ) (m + (k.succ : ℕ))) =
          fun k : Fin n ↦ Way.spots (w k.succ) (m + 1 + k) := funext fun k ↦
        congrArg (Way.spots (w k.succ)) (show m + ((k.succ : Fin (n + 1)) : ℕ) = m + 1 + (k : ℕ) by
          have h2 := Fin.val_succ k
          omega)
      rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, h1]
      exact congrArg (Way.spots (w 0) m ++ ·) (ih (m + 1) fun k ↦ w k.succ)
  exact key ρ.n ρ.m ρ.w

/-- The spots of a row of units lie in these units. -/
theorem mem_runSpots {s : Spot} (W : List Way) :
    ∀ u : ℕ, s ∈ runSpots u W → u ≤ s.unit ∧ s.unit < u + W.length := by
  induction W with
  | nil =>
    intro u h
    simp [runSpots] at h
  | cons w W ih =>
    intro u h
    rw [runSpots_cons] at h
    rw [List.length_cons]
    rcases List.mem_append.1 h with h1 | h1
    · obtain ⟨j, hj⟩ := Way.mem_spots h1
      have h2 : s.unit = u := congrArg Spot.unit hj
      omega
    · have h2 := ih (u + 1) h1
      omega

/-- **A row of units is cut at a spot.** The spot lies in one of the units. -/
theorem exists_unit {s : Spot} {l₃ : List Spot} (W : List Way) : ∀ (u : ℕ) (l₁ : List Spot),
    runSpots u W = l₁ ++ s :: l₃ → ∃ (W₁ : List Way) (w : Way) (W₂ : List Way) (m₁ m₃ : List Spot),
      W = W₁ ++ w :: W₂ ∧ l₁ = runSpots u W₁ ++ m₁ ∧
        Way.spots w (u + W₁.length) = m₁ ++ s :: m₃ ∧
          l₃ = m₃ ++ runSpots (u + W₁.length + 1) W₂ := by
  induction W with
  | nil =>
    intro u l₁ h
    simp [runSpots] at h
  | cons w W ih =>
    intro u l₁ h
    have step : ∀ l₀ : List Spot, runSpots (u + 1) W = l₀ ++ s :: l₃ → l₁ = Way.spots w u ++ l₀ →
        ∃ (W₁ : List Way) (v : Way) (W₂ : List Way) (m₁ m₃ : List Spot),
          w :: W = W₁ ++ v :: W₂ ∧ l₁ = runSpots u W₁ ++ m₁ ∧
            Way.spots v (u + W₁.length) = m₁ ++ s :: m₃ ∧
              l₃ = m₃ ++ runSpots (u + W₁.length + 1) W₂ := by
      intro l₀ h1 h2
      obtain ⟨W₁, v, W₂, m₁, m₃, e1, e2, e3, e4⟩ := ih (u + 1) l₀ h1
      have e : u + (w :: W₁).length = u + 1 + W₁.length := by
        rw [List.length_cons]
        omega
      refine ⟨w :: W₁, v, W₂, m₁, m₃, by rw [e1, List.cons_append], ?_, ?_, ?_⟩
      · rw [h2, e2, runSpots_cons, List.append_assoc]
      · rw [e]
        exact e3
      · rw [e]
        exact e4
    rw [runSpots_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨l₀, h1, h2⟩ | ⟨l₀, h1, h2⟩
    · exact step l₀ h2 h1
    · cases l₀ with
      | nil => exact step [] h2.symm (by rw [h1, List.append_nil, List.append_nil])
      | cons r l₀ =>
        rw [List.cons_append] at h2
        obtain ⟨h3, h4⟩ := List.cons.inj h2
        subst h3
        exact ⟨[], w, W, l₁, l₀, rfl, rfl, h1, h4⟩

/-- The price of whole units of time is at most the price of ways through them. -/
theorem price_le_runSpots (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (y : ℤ) (W : List Way) :
    ∀ (u : ℕ) (x : ℤ),
      price a b univ ω u W.length x y ≤ pathPrice a b ω x (runSpots u W) y := by
  induction W with
  | nil => exact fun u x ↦ (price_univ_zero ha hb ω u x y).le
  | cons w W ih =>
    intro u x
    have h1 := price_add_le ha hb exists_time_univ ω u 1 W.length x
      (lastPlace x (Way.spots w u)) y
    have h2 := price_one_le ha hb ω u x (lastPlace x (Way.spots w u)) w
    have h3 := ih (u + 1) (lastPlace x (Way.spots w u))
    have h4 : (w :: W).length = 1 + W.length := by rw [List.length_cons, Nat.add_comm]
    rw [h4, runSpots_cons, pathPrice_append, pathPrice_spots]
    linarith

/-- **A path with whole units of time in its middle pays at least the price of these units,** from
its own first place to its own last place. -/
theorem price_le_pathPrice (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (W : List Way) (u : ℕ) (x y : ℤ)
    (l l' : List Spot) : price a b univ ω u W.length x y ≤
      pathPrice a b ω x (l ++ (runSpots u W ++ l')) y := by
  obtain ⟨v, hv⟩ : ∃ v, v = lastPlace x l := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = lastPlace v (runSpots u W) := ⟨_, rfl⟩
  rw [pathPrice_append, ← hv, pathPrice_append, ← hz]
  have h1 := toll_le_pathPrice a b ω v l x
  have h2 := price_le_runSpots ha hb ω z W u v
  have h3 := toll_le_pathPrice a b ω y l' z
  have h4 := price_le_toll_add ha hb exists_time_univ ω u W.length x v y
  have h5 := price_le_add_toll ha hb exists_time_univ ω u W.length v z y
  linarith

/-! ### Upper bounds for the best way -/

/-- The first and the last visit are in the same unit of time. -/
theorem price_le_of_near (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) {m : ℕ} {W₁ W₂ : List Way}
    {w : Way} {l₁ l₂ l₃ : List Spot} (h : Way.spots w (m + W₁.length) = l₁ ++ l₂ ++ l₃)
    (x y u z : ℤ) : price a b univ ω m (W₁ ++ w :: W₂).length x y ≤
      pathPrice a b ω x (runSpots m W₁ ++ l₁) u + ((ω (u, m + W₁.length)).1 : ℕ) + toll a b u z +
        pathPrice a b ω z (l₃ ++ runSpots (m + W₁.length + 1) W₂) y := by
  obtain ⟨v, hv⟩ : ∃ v, v = lastPlace x (runSpots m W₁) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = lastPlace z l₃ := ⟨_, rfl⟩
  have e : (W₁ ++ w :: W₂).length = W₁.length + (1 + W₂.length) := by
    rw [List.length_append, List.length_cons, Nat.add_comm 1]
  rw [e, pathPrice_append, ← hv, pathPrice_append, ← hv']
  have h1 := price_add_le ha hb exists_time_univ ω m W₁.length (1 + W₂.length) x v y
  have h2 := price_add_le ha hb exists_time_univ ω (m + W₁.length) 1 W₂.length v v' y
  have h3 := price_le_runSpots ha hb ω v W₁ m x
  have h4 := price_one_le_wait ha hb ω h v v' u z
  have h5 := price_le_runSpots ha hb ω y W₂ (m + W₁.length + 1) v'
  linarith

/-- The first and the last visit are in different units of time. -/
theorem price_le_of_far (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) {m k : ℕ} {W₁ W₂ W₃ : List Way}
    {w w' : Way} {l₁ l₂ l₂' l₃ : List Spot} (h : Way.spots w (m + W₁.length) = l₁ ++ l₂)
    (hk : k = m + W₁.length + 1 + W₂.length) (h' : Way.spots w' k = l₂' ++ l₃) (x y u z : ℤ) :
    price a b univ ω m (W₁ ++ w :: (W₂ ++ w' :: W₃)).length x y ≤
      pathPrice a b ω x (runSpots m W₁ ++ l₁) u + ((ω (u, m + W₁.length)).1 : ℕ) +
        price a b univ ω (m + W₁.length + 1) W₂.length u z + ((ω (z, k)).1 : ℕ) +
          pathPrice a b ω z (l₃ ++ runSpots (k + 1) W₃) y := by
  obtain ⟨v, hv⟩ : ∃ v, v = lastPlace x (runSpots m W₁) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = lastPlace z l₃ := ⟨_, rfl⟩
  have e : (W₁ ++ w :: (W₂ ++ w' :: W₃)).length =
      W₁.length + (1 + (W₂.length + (1 + W₃.length))) := by
    rw [List.length_append, List.length_cons, List.length_append, List.length_cons]
    omega
  rw [e, pathPrice_append, ← hv, pathPrice_append, ← hv']
  have h1 := price_add_le ha hb exists_time_univ ω m W₁.length
    (1 + (W₂.length + (1 + W₃.length))) x v y
  have h2 := price_add_le ha hb exists_time_univ ω (m + W₁.length) 1
    (W₂.length + (1 + W₃.length)) v u y
  have h3 := price_add_le ha hb exists_time_univ ω (m + W₁.length + 1) W₂.length (1 + W₃.length)
    u z y
  have h4 := price_add_le ha hb exists_time_univ ω (m + W₁.length + 1 + W₂.length) 1 W₃.length
    z v' y
  have h5 := price_le_runSpots ha hb ω v W₁ m x
  have g6 : Way.spots w (m + W₁.length) = l₁ ++ l₂ ++ [] := by rw [h, List.append_nil]
  have g7 : Way.spots w' k = [] ++ l₂' ++ l₃ := by rw [h', List.nil_append]
  have h6 := price_one_le_wait ha hb ω g6 v u u u
  have h7 := price_one_le_wait ha hb ω g7 z v' z z
  have h8 := price_le_runSpots ha hb ω y W₃ (k + 1) v'
  rw [pathPrice_nil, toll_self] at h6 h7
  rw [← hk] at h3 h4
  linarith

/-! ### The visit of a route to a region -/

/-- The piece begins in the region in the unit of time `k₁` and ends there in the unit of time `k₂`,
and it pays at least the price of the whole units of time between. -/
def Piece.Spans (q : Piece) (H : Set (ℤ × ℕ)) (k₁ k₂ : ℕ) : Prop :=
  (q.x, k₁) ∈ H ∧ (q.y, k₂) ∈ H ∧ k₁ ≤ k₂ ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ ω : Blocks,
    Price.price a b univ ω (k₁ + 1) (k₂ - (k₁ + 1)) q.x q.y ≤ q.price a b ω

/-- The three parts of a route that visits the region `H`: before the first visit, from the first to
the last visit, and after the last visit. -/
structure Route.Visit (ρ : Route) (H : Set (ℤ × ℕ)) where
  /-- the part before the first visit -/
  before : List Spot
  /-- the part after the last visit -/
  after : List Spot
  /-- the part from the first to the last visit -/
  q : Piece
  /-- the unit of time of the first visit -/
  k₁ : ℕ
  /-- the unit of time of the last visit -/
  k₂ : ℕ
  /-- The three parts make up the route. -/
  spots_eq : ρ.toPiece.spots = before ++ q.spots ++ after
  /-- The first part never visits the region. -/
  before_notMem : ∀ s ∈ before, s.block ∉ H
  /-- The last part never visits the region. -/
  after_notMem : ∀ s ∈ after, s.block ∉ H
  /-- The first visit is not before the beginning of the route. -/
  m_le : ρ.m ≤ k₁
  /-- The last visit is before the end of the route. -/
  lt_add : k₂ < ρ.m + ρ.n
  /-- The part in the middle begins and ends in the region, and it pays at least the price of the
  whole units of time between. -/
  spans : q.Spans H k₁ k₂
  /-- Together the three parts pay at most the price of the route. -/
  add_le : ∀ (a b : ℝ) (ω : Blocks), pathPrice a b ω ρ.x before q.x + q.price a b ω +
    pathPrice a b ω q.y after ρ.y ≤ ρ.price a b ω
  /-- The best way pays at most the outer parts, the whole units of time between the two visits, and
  the rings at the first and at the last visit. -/
  price_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ ω : Blocks, Price.price a b univ ω ρ.m ρ.n ρ.x ρ.y ≤
    pathPrice a b ω ρ.x before q.x + ((ω (q.x, k₁)).1 : ℕ) +
      Price.price a b univ ω (k₁ + 1) (k₂ - (k₁ + 1)) q.x q.y + ((ω (q.y, k₂)).1 : ℕ) +
        pathPrice a b ω q.y after ρ.y
  /-- The part in the middle stays in the units of time from the first to the last visit. -/
  unit_mem : ∀ s ∈ q.spots, k₁ ≤ s.unit ∧ s.unit ≤ k₂

/-- **Every route that visits a region is cut at its first and at its last visit,** and the part
between them is compared with whole units of time. -/
theorem Route.nonempty_visit (ρ : Route) (H : Set (ℤ × ℕ))
    (h : ∃ s ∈ ρ.toPiece.spots, s.block ∈ H) : Nonempty (ρ.Visit H) := by
  obtain ⟨l₁, l₃, q, e, h1, h3, ⟨s, l, es, hs, hsH⟩, ⟨s', l', es', hs', hsH'⟩, hp⟩ :=
    ρ.exists_visit H h
  have hsplit : ρ.toPiece.spots = runSpots ρ.m (List.ofFn ρ.w) := ρ.spots_eq
  have e1 : runSpots ρ.m (List.ofFn ρ.w) = l₁ ++ s :: (l ++ l₃) := by
    rw [← hsplit, e, es, List.append_assoc, List.cons_append]
  obtain ⟨W₁, w, W₂, m₁, m₃, f1, f2, f3, f4⟩ := exists_unit _ _ _ e1
  have hn : ρ.n = (W₁ ++ w :: W₂).length := by rw [← f1, List.length_ofFn]
  have hn' : (W₁ ++ w :: W₂).length = W₁.length + (W₂.length + 1) := by
    rw [List.length_append, List.length_cons]
  have hblock : s.block = (q.x, ρ.m + W₁.length) := by
    have h4 : s ∈ Way.spots w (ρ.m + W₁.length) := by
      rw [f3]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨j, hj⟩ := Way.mem_spots h4
    exact Prod.ext hs (congrArg Spot.unit hj)
  have hq : ∀ (a b : ℝ) (ω : Blocks), q.price a b ω = pathPrice a b ω q.x q.spots q.y :=
    fun _ _ _ ↦ rfl
  -- the last visit is in the unit of the first one
  have near : ∀ c m : List Spot, m₃ = c ++ m → q.spots = s :: c → l₃ = m ++
      runSpots (ρ.m + W₁.length + 1) W₂ → s'.unit = ρ.m + W₁.length → Nonempty (ρ.Visit H) := by
    intro c m g1 g2 g3 g4
    have hk : ρ.m + W₁.length - (ρ.m + W₁.length + 1) = 0 := by omega
    refine ⟨⟨l₁, l₃, q, ρ.m + W₁.length, ρ.m + W₁.length, e, h1, h3, Nat.le_add_right _ _, by omega,
      ⟨hblock ▸ hsH, ?_, le_rfl, fun a b ha hb ω ↦ ?_⟩, hp, fun a b ha hb ω ↦ ?_, fun r hr ↦ ?_⟩⟩
    · have h4 : s'.block = (q.y, ρ.m + W₁.length) := Prod.ext hs' g4
      exact h4 ▸ hsH'
    · rw [hk, price_univ_zero ha hb, hq]
      exact toll_le_pathPrice a b ω q.y q.spots q.x
    · have g5 : Way.spots w (ρ.m + W₁.length) = m₁ ++ s :: c ++ m := by
        rw [f3, g1, List.append_assoc, List.cons_append]
      have h4 := price_le_of_near ha hb ω (W₂ := W₂) g5 ρ.x ρ.y q.x q.y
      have h5 : (0 : ℝ) ≤ ((ω (q.y, ρ.m + W₁.length)).1 : ℕ) := Nat.cast_nonneg _
      rw [← f2, ← g3, ← hn] at h4
      rw [hk, price_univ_zero ha hb]
      linarith
    · have g5 : Way.spots w (ρ.m + W₁.length) = m₁ ++ s :: c ++ m := by
        rw [f3, g1, List.append_assoc, List.cons_append]
      have h4 : r ∈ Way.spots w (ρ.m + W₁.length) := by
        rw [g2] at hr
        rw [g5]
        exact List.mem_append_left _ (List.mem_append_right _ hr)
      obtain ⟨j, hj⟩ := Way.mem_spots h4
      have h5 : r.unit = ρ.m + W₁.length := congrArg Spot.unit hj
      exact ⟨h5.ge, h5.le⟩
  -- the last visit is in a later unit
  have far : ∀ c : List Spot, q.spots = s :: (m₃ ++ c) ++ [s'] →
      runSpots (ρ.m + W₁.length + 1) W₂ = c ++ s' :: l₃ → Nonempty (ρ.Visit H) := by
    intro c g1 g2
    obtain ⟨W₃, w', W₄, m₅, m₆, j1, j2, j3, j4⟩ := exists_unit _ _ _ g2
    obtain ⟨k, hk⟩ : ∃ k, k = ρ.m + W₁.length + 1 + W₃.length := ⟨_, rfl⟩
    rw [← hk] at j3 j4
    have hkk : k - (ρ.m + W₁.length + 1) = W₃.length := by omega
    have hW : W₂.length = W₃.length + (W₄.length + 1) := by
      rw [j1, List.length_append, List.length_cons]
    refine ⟨⟨l₁, l₃, q, ρ.m + W₁.length, k, e, h1, h3, Nat.le_add_right _ _, by omega,
      ⟨hblock ▸ hsH, ?_, by omega, fun a b ha hb ω ↦ ?_⟩, hp, fun a b ha hb ω ↦ ?_, fun r hr ↦ ?_⟩⟩
    · have h4 : s' ∈ Way.spots w' k := by
        rw [j3]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨j, hj⟩ := Way.mem_spots h4
      have h5 : s'.block = (q.y, k) := Prod.ext hs' (congrArg Spot.unit hj)
      exact h5 ▸ hsH'
    · have g3 : q.spots = (s :: m₃) ++ (runSpots (ρ.m + W₁.length + 1) W₃ ++ (m₅ ++ [s'])) := by
        rw [g1, j2]
        simp only [List.cons_append, List.append_assoc]
      rw [hkk, hq, g3]
      exact price_le_pathPrice ha hb ω W₃ _ q.x q.y _ _
    · have g4 : Way.spots w' k = (m₅ ++ [s']) ++ m₆ := by
        rw [j3, List.append_assoc, List.singleton_append]
      have h4 := price_le_of_far ha hb ω (W₃ := W₄) f3 hk g4 ρ.x ρ.y q.x q.y
      rw [← j1, ← f2, ← j4, ← hn] at h4
      rw [hkk]
      exact h4
    · have g3 : q.spots = (s :: m₃) ++ (runSpots (ρ.m + W₁.length + 1) W₃ ++ (m₅ ++ [s'])) := by
        rw [g1, j2]
        simp only [List.cons_append, List.append_assoc]
      rw [g3] at hr
      rcases List.mem_append.1 hr with i1 | i1
      · have h4 : r ∈ Way.spots w (ρ.m + W₁.length) := by
          rw [f3]
          exact List.mem_append_right _ i1
        obtain ⟨j, hj⟩ := Way.mem_spots h4
        have h5 : r.unit = ρ.m + W₁.length := congrArg Spot.unit hj
        omega
      · rcases List.mem_append.1 i1 with i2 | i2
        · have h4 := mem_runSpots W₃ _ i2
          omega
        · have h4 : r ∈ Way.spots w' k := by
            have g4 : Way.spots w' k = (m₅ ++ [s']) ++ m₆ := by
              rw [j3, List.append_assoc, List.singleton_append]
            rw [g4]
            exact List.mem_append_left _ i2
          obtain ⟨j, hj⟩ := Way.mem_spots h4
          have h5 : r.unit = k := congrArg Spot.unit hj
          omega
  cases l' with
  | nil =>
    have g1 : s :: l = [s'] := es.symm.trans es'
    obtain ⟨g2, g3⟩ := List.cons.inj g1
    refine near [] m₃ rfl (by rw [es, g3]) ?_ ?_
    · rw [← f4, g3, List.nil_append]
    · rw [← g2]
      exact congrArg Prod.snd hblock
  | cons r c =>
    have g1 : s :: l = r :: (c ++ [s']) := by rw [← es, es', List.cons_append]
    obtain ⟨-, g3⟩ := List.cons.inj g1
    have g4 : c ++ s' :: l₃ = m₃ ++ runSpots (ρ.m + W₁.length + 1) W₂ := by
      rw [← f4, g3, List.append_assoc, List.singleton_append]
    rcases List.append_eq_append_iff.1 g4 with ⟨d, i1, i2⟩ | ⟨d, i1, i2⟩
    · cases d with
      | nil =>
        rw [List.append_nil] at i1
        refine far [] ?_ i2.symm
        rw [es, g3, i1, List.append_nil, List.cons_append]
      | cons r' d =>
        rw [List.cons_append] at i2
        obtain ⟨i3, i4⟩ := List.cons.inj i2
        refine near (c ++ [s']) d ?_ (by rw [es, g3]) i4 ?_
        · rw [i1, i3, List.append_assoc, List.singleton_append]
        · have h4 : s' ∈ Way.spots w (ρ.m + W₁.length) := by
            rw [f3, i1, i3]
            exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self))
          obtain ⟨j, hj⟩ := Way.mem_spots h4
          exact congrArg Spot.unit hj
    · refine far d ?_ i2
      rw [es, g3, i1, List.cons_append]

/-- A route that never visits a region has the same price if the clocks in the region change. So
the best way with the new clocks costs at most as much as the route with the old ones. -/
theorem Route.price_le_of_notMem (ha : 0 ≤ a) (hb : 0 ≤ b) (ρ : Route) {H : Set (ℤ × ℕ)}
    (h : ∀ s ∈ ρ.toPiece.spots, s.block ∉ H) {ω ω' : Blocks} (hω : ∀ e ∉ H, ω e = ω' e) :
    Price.price a b univ ω' ρ.m ρ.n ρ.x ρ.y ≤ ρ.price a b ω := by
  have h1 := price_le_runSpots ha hb ω' ρ.y (List.ofFn ρ.w) ρ.m ρ.x
  have h2 : pathPrice a b ω ρ.x ρ.toPiece.spots ρ.y = pathPrice a b ω' ρ.x ρ.toPiece.spots ρ.y :=
    pathPrice_congr a b ρ.y _ (fun s hs ↦ hω _ (h s hs)) ρ.x
  have h3 : ρ.toPiece.spots = runSpots ρ.m (List.ofFn ρ.w) := ρ.spots_eq
  rw [List.length_ofFn, ← h3, ← h2] at h1
  exact h1.trans (ρ.price_toPiece_le a b ω)

end KExclusionFlux.KExclusion.Price

import GroupApproximation.MixingDiameter.Cayley
import GroupApproximation.MixingDiameter.Trips

/-!
# The group of the ring with lamps

The group is the wreath product of the permutations of three points with the cyclic group of order
`4 q`. An element consists of the states of `4 q` lamps on a ring and the place of a walker. There
are four generators: the walker moves to the right or to the left, or changes the lamp at their
place with the switch `sa`, or changes the lamp at the opposite place with the switch `sb`.

* `isSymm_gens`, `card_gens`: the four generators are different, and the set of generators contains
  the inverse of each generator.
* `lazyWalk_graph_mulVec`: a step of the walk.
* `lift_pow`: the walk that starts at the unit is described by the states in `Trips.lean`.
-/

noncomputable section

namespace MixingDiameter

open scoped Matrix

/-- The states of all lamps, and the place of the walker. -/
@[ext]
structure Conf (q : ℕ) where
  /-- the states of the lamps -/
  lamp : ZMod (4 * q) → P3
  /-- the place of the walker -/
  place : ZMod (4 * q)

variable {q : ℕ}

/-! ### The group -/

namespace Conf

/-- The wreath product: the walker and the lamps of `b`, seen from the place of `a`. -/
instance : Mul (Conf q) :=
  ⟨fun a b => ⟨fun x => a.lamp x * b.lamp (x - a.place), a.place + b.place⟩⟩

instance : One (Conf q) := ⟨⟨fun _ => 1, 0⟩⟩

instance : Inv (Conf q) := ⟨fun a => ⟨fun x => (a.lamp (x + a.place))⁻¹, -a.place⟩⟩

theorem mul_lamp (a b : Conf q) (x : ZMod (4 * q)) :
    (a * b).lamp x = a.lamp x * b.lamp (x - a.place) := rfl

theorem mul_place (a b : Conf q) : (a * b).place = a.place + b.place := rfl

theorem one_lamp (x : ZMod (4 * q)) : (1 : Conf q).lamp x = 1 := rfl

theorem one_place : (1 : Conf q).place = 0 := rfl

theorem inv_lamp (a : Conf q) (x : ZMod (4 * q)) :
    (a⁻¹).lamp x = (a.lamp (x + a.place))⁻¹ := rfl

theorem inv_place (a : Conf q) : (a⁻¹).place = -a.place := rfl

instance instGroup : Group (Conf q) := Group.ofLeftAxioms
  (fun a b c => Conf.ext
    (funext fun x => by simp only [mul_lamp, mul_place, sub_sub, mul_assoc])
    (by simp only [mul_place, add_assoc]))
  (fun a => Conf.ext
    (funext fun x => by simp only [mul_lamp, one_lamp, one_place, one_mul, sub_zero])
    (by simp only [mul_place, one_place, zero_add]))
  (fun a => Conf.ext
    (funext fun x => by
      simp only [mul_lamp, inv_lamp, inv_place, sub_neg_eq_add, inv_mul_cancel, one_lamp])
    (by simp only [mul_place, inv_place, neg_add_cancel, one_place]))

/-- A configuration is a pair. -/
def equivProd (q : ℕ) : (ZMod (4 * q) → P3) × ZMod (4 * q) ≃ Conf q where
  toFun p := ⟨p.1, p.2⟩
  invFun c := (c.lamp, c.place)
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [NeZero q] : Fintype (Conf q) := Fintype.ofEquiv _ (equivProd q)

end Conf

/-! ### The generators -/

/-- One step to the right. -/
def right (q : ℕ) : Conf q := ⟨fun _ => 1, 1⟩

/-- One step to the left. -/
def left (q : ℕ) : Conf q := ⟨fun _ => 1, -1⟩

/-- Multiply the lamp at the distance `o` from the walker by `c`. -/
def turn (o : ZMod (4 * q)) (c : P3) : Conf q := ⟨Function.update (fun _ => 1) o c, 0⟩

theorem mk_mul_right (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) :
    (⟨g, z⟩ : Conf q) * right q = ⟨g, z + 1⟩ :=
  Conf.ext (funext fun x => mul_one (g x)) rfl

theorem mk_mul_left (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) :
    (⟨g, z⟩ : Conf q) * left q = ⟨g, z + -1⟩ :=
  Conf.ext (funext fun x => mul_one (g x)) rfl

theorem mk_mul_turn (g : ZMod (4 * q) → P3) (z o : ZMod (4 * q)) (c : P3) :
    (⟨g, z⟩ : Conf q) * turn o c = ⟨Function.update g (z + o) (g (z + o) * c), z⟩ := by
  refine Conf.ext (funext fun x => ?_) (add_zero z)
  change g x * (Function.update (fun _ => 1) o c : ZMod (4 * q) → P3) (x - z) =
    Function.update g (z + o) (g (z + o) * c) x
  by_cases hx : x = z + o
  · rw [hx, add_sub_cancel_left, Function.update_self, Function.update_self]
  · have hx' : x - z ≠ o := fun h => hx (sub_eq_iff_eq_add'.mp h)
    rw [Function.update_of_ne hx, Function.update_of_ne hx', mul_one]

open scoped Classical in
/-- **The four generators.** -/
def gens (q : ℕ) : Finset (Conf q) := {right q, left q, turn 0 sa, turn (opp q) sb}

theorem mem_gens (c : Conf q) :
    c ∈ gens q ↔ c = right q ∨ c = left q ∨ c = turn 0 sa ∨ c = turn (opp q) sb := by
  unfold gens
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- **The graph**: the Cayley graph of the four generators. -/
abbrev graph (q : ℕ) : SimpleGraph (Conf q) := SimpleGraph.mulCayley (gens q : Set (Conf q))

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (h1 : n < 4 * q) : (n : ZMod (4 * q)) ≠ 0 :=
  fun h => absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).mp h)) (not_le.mpr h1)

theorem one_ne_zero_ring (hq : 0 < q) : (1 : ZMod (4 * q)) ≠ 0 := by
  have h : ((1 : ℕ) : ZMod (4 * q)) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  rwa [Nat.cast_one] at h

theorem opp_ne_zero (hq : 0 < q) : opp q ≠ 0 :=
  natCast_ne_zero_of_lt (by omega) (by omega)

theorem sa_ne_one : sa ≠ 1 := by decide

theorem sb_ne_one : sb ≠ 1 := by decide

theorem right_ne_left (hq : 0 < q) : right q ≠ left q := fun h => by
  have h1 : (1 : ZMod (4 * q)) = -1 := congrArg Conf.place h
  have h2 : ((1 + 1 : ℕ) : ZMod (4 * q)) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h2
  exact h2 (eq_neg_iff_add_eq_zero.mp h1)

theorem right_ne_turn (hq : 0 < q) (o : ZMod (4 * q)) (c : P3) : right q ≠ turn o c := fun h =>
  one_ne_zero_ring hq (congrArg Conf.place h)

theorem left_ne_turn (hq : 0 < q) (o : ZMod (4 * q)) (c : P3) : left q ≠ turn o c := fun h =>
  neg_ne_zero.mpr (one_ne_zero_ring hq) (congrArg Conf.place h)

theorem turn_ne_turn (hq : 0 < q) : turn (0 : ZMod (4 * q)) sa ≠ turn (opp q) sb := fun h => by
  have h1 : (Function.update (fun _ => 1) 0 sa : ZMod (4 * q) → P3) 0 =
      (Function.update (fun _ => 1) (opp q) sb : ZMod (4 * q) → P3) 0 :=
    congrArg (fun c : Conf q => c.lamp 0) h
  rw [Function.update_self, Function.update_of_ne (opp_ne_zero hq).symm] at h1
  exact sa_ne_one h1

open scoped Classical in
theorem sum_gens (hq : 0 < q) (F : Conf q → ℝ) :
    ∑ s ∈ gens q, F s = F (right q) + (F (left q) + (F (turn 0 sa) + F (turn (opp q) sb))) := by
  have h1 : right q ∉ ({left q, turn 0 sa, turn (opp q) sb} : Finset (Conf q)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨right_ne_left hq, right_ne_turn hq _ _, right_ne_turn hq _ _⟩
  have h2 : left q ∉ ({turn 0 sa, turn (opp q) sb} : Finset (Conf q)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨left_ne_turn hq _ _, left_ne_turn hq _ _⟩
  have h3 : turn 0 sa ∉ ({turn (opp q) sb} : Finset (Conf q)) := by
    rw [Finset.mem_singleton]
    exact turn_ne_turn hq
  unfold gens
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]

theorem card_gens (hq : 0 < q) : (gens q).card = 4 := by
  have h := sum_gens hq fun _ => 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h1 : ((gens q).card : ℝ) = (4 : ℕ) := by
    rw [h]
    norm_num
  exact_mod_cast h1

theorem turn_mul_turn {c : P3} (hc : c * c = 1) (o : ZMod (4 * q)) : turn o c * turn o c = 1 := by
  have h := mk_mul_turn (Function.update (fun _ => 1) o c) 0 o c
  rw [zero_add, Function.update_self, hc, Function.update_idem] at h
  refine Eq.trans h (Conf.ext ?_ rfl)
  exact Function.update_eq_self o fun _ => (1 : P3)

theorem right_mul_left : right q * left q = 1 :=
  (mk_mul_left (q := q) (fun _ => 1) 1).trans (Conf.ext rfl (add_neg_cancel (1 : ZMod (4 * q))))

/-- The set of generators contains the inverse of each generator, but not the unit. -/
theorem isSymm_gens (hq : 0 < q) : IsSymm (gens q) := by
  refine ⟨fun h => ?_, fun s hs => ?_⟩
  · have h1 : ∀ (o : ZMod (4 * q)) (c : P3), c ≠ 1 → (1 : Conf q) ≠ turn o c := fun o c hc h => by
      have h2 : (1 : P3) = (Function.update (fun _ => 1) o c : ZMod (4 * q) → P3) o :=
        congrArg (fun c : Conf q => c.lamp o) h
      rw [Function.update_self] at h2
      exact hc h2.symm
    rcases (mem_gens _).mp h with h | h | h | h
    · exact one_ne_zero_ring hq (congrArg Conf.place h).symm
    · exact neg_ne_zero.mpr (one_ne_zero_ring hq) (congrArg Conf.place h).symm
    · exact h1 _ _ sa_ne_one h
    · exact h1 _ _ sb_ne_one h
  · rcases (mem_gens _).mp hs with rfl | rfl | rfl | rfl
    · rw [inv_eq_of_mul_eq_one_right right_mul_left]
      exact (mem_gens _).mpr (Or.inr (Or.inl rfl))
    · rw [inv_eq_of_mul_eq_one_left right_mul_left]
      exact (mem_gens _).mpr (Or.inl rfl)
    · rw [inv_eq_of_mul_eq_one_right (turn_mul_turn sa_mul_sa (0 : ZMod (4 * q)))]
      exact hs
    · rw [inv_eq_of_mul_eq_one_right (turn_mul_turn sb_mul_sb (opp q))]
      exact hs

/-- **The degree of every vertex is `4`**, however the finite set of neighbours is given. -/
theorem degree_graph (hq : 0 < q) (x : Conf q) (i : Fintype ((graph q).neighborSet x)) :
    @SimpleGraph.degree (Conf q) (graph q) x i = 4 :=
  (@IsSymm.degree_eq _ _ _ (isSymm_gens hq) x i).trans (card_gens hq)

/-! ### The walk -/

variable [NeZero q]

/-- **A step of the walk**: with probability `1/2` nothing happens, and each of the four generators
is used with probability `1/8`. -/
theorem lazyWalk_graph_mulVec (F : Conf q → ℝ) (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) :
    (lazyWalk (graph q) *ᵥ F) ⟨g, z⟩ = 1 / 2 * F ⟨g, z⟩ + 1 / 8 * F ⟨g, z + 1⟩ +
      1 / 8 * F ⟨g, z + -1⟩ + 1 / 8 * F ⟨Function.update g z (g z * sa), z⟩ +
      1 / 8 * F ⟨Function.update g (z + opp q) (g (z + opp q) * sb), z⟩ := by
  have hq : 0 < q := NeZero.pos q
  rw [(isSymm_gens hq).lazyWalk_mulVec, card_gens hq, sum_gens hq, mk_mul_right, mk_mul_left,
    mk_mul_turn, mk_mul_turn, add_zero]
  push_cast
  ring

/-- The mean of `F` for the lamps with the laws of the state `s`, and the walker at the place
of `s`. -/
def lift (F : Conf q → ℝ) (s : St q) : ℝ := ∑ g : ZMod (4 * q) → P3, wt s.law g * F ⟨g, s.place⟩

theorem lift_move (F : Conf q → ℝ) (e : ℤ) (s : St q) :
    lift F (move e s) =
      ∑ g : ZMod (4 * q) → P3, wt s.law g * F ⟨g, s.place + (e : ZMod (4 * q))⟩ := by
  have h : ((s.pos + e : ℤ) : ZMod (4 * q)) = s.place + (e : ZMod (4 * q)) := Int.cast_add _ _
  rw [← h]
  unfold move
  split_ifs <;> rfl

theorem lift_lampA (F : Conf q → ℝ) (s : St q) :
    lift F (lampA s) = 2 / 3 * lift F s + 1 / 3 * ∑ g : ZMod (4 * q) → P3,
      wt s.law g * F ⟨Function.update g s.place (g s.place * sa), s.place⟩ :=
  sum_wt_update sa_mul_sa s.law s.place (2 / 3) (1 / 3) fun g => F ⟨g, s.place⟩

theorem lift_lampB (F : Conf q → ℝ) (s : St q) :
    lift F (lampB s) = 2 / 3 * lift F s + 1 / 3 * ∑ g : ZMod (4 * q) → P3, wt s.law g *
      F ⟨Function.update g (s.place + opp q) (g (s.place + opp q) * sb), s.place⟩ :=
  sum_wt_update sb_mul_sb s.law (s.place + opp q) (2 / 3) (1 / 3) fun g => F ⟨g, s.place⟩

/-- A step of the walk is a step for the states. -/
theorem lift_mulVec (F : Conf q → ℝ) (s : St q) :
    lift (lazyWalk (graph q) *ᵥ F) s = one (lift F) s := by
  have h : lift (lazyWalk (graph q) *ᵥ F) s = 1 / 2 * lift F s +
      1 / 8 * ∑ g : ZMod (4 * q) → P3, wt s.law g * F ⟨g, s.place + 1⟩ +
      1 / 8 * ∑ g : ZMod (4 * q) → P3, wt s.law g * F ⟨g, s.place + -1⟩ +
      1 / 8 * ∑ g : ZMod (4 * q) → P3,
        wt s.law g * F ⟨Function.update g s.place (g s.place * sa), s.place⟩ +
      1 / 8 * ∑ g : ZMod (4 * q) → P3, wt s.law g *
        F ⟨Function.update g (s.place + opp q) (g (s.place + opp q) * sb), s.place⟩ := by
    unfold lift
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [lazyWalk_graph_mulVec]
    ring
  unfold one
  rw [h, lift_move, lift_move, lift_lampA, lift_lampB, Int.cast_neg, Int.cast_one]
  ring

open scoped Classical in
theorem lift_pow_eq_avg (F : Conf q → ℝ) (t : ℕ) :
    ∀ s : St q, lift (lazyWalk (graph q) ^ t *ᵥ F) s = avg t (lift F) s := by
  induction t with
  | zero =>
    intro s
    change lift (lazyWalk (graph q) ^ 0 *ᵥ F) s = lift F s
    rw [pow_zero, Matrix.one_mulVec]
  | succ t ih =>
    intro s
    have e : lift (lazyWalk (graph q) ^ t *ᵥ F) = avg t (lift F) := funext ih
    change lift (lazyWalk (graph q) ^ (t + 1) *ᵥ F) s = one (avg t (lift F)) s
    rw [pow_succ_mulVec, lift_mulVec, e]

/-- The first state of `Trips.lean` is the unit of the group. -/
theorem lift_start (F : Conf q → ℝ) : lift F (start q) = F 1 := by
  have h0 : (start q).place = 0 := Int.cast_zero
  have h1 : wt (start q).law (fun _ => 1) = 1 := Finset.prod_eq_one fun x _ =>
    (start_law x 1).trans (if_pos rfl)
  have h2 : ∑ g : ZMod (4 * q) → P3, wt (start q).law g * F ⟨g, 0⟩ =
      wt (start q).law (fun _ => 1) * F ⟨fun _ => 1, 0⟩ := by
    refine Finset.sum_eq_single (fun _ => 1) (fun g _ hg => ?_) fun h =>
      absurd (Finset.mem_univ _) h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
    have h3 : wt (start q).law g = 0 := Finset.prod_eq_zero (Finset.mem_univ x)
      ((start_law x (g x)).trans (if_neg hx))
    rw [h3, zero_mul]
  unfold lift
  rw [h0, h2, h1]
  exact one_mul (F 1)

open scoped Classical in
/-- **The walk that starts at the unit** is described by the states in `Trips.lean`. -/
theorem lift_pow (F : Conf q → ℝ) (t : ℕ) :
    (lazyWalk (graph q) ^ t *ᵥ F) 1 = avg t (lift F) (start q) :=
  (lift_start _).symm.trans (lift_pow_eq_avg F t _)

end MixingDiameter

import GroupApproximation.NeighbourRules.Rules
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# One closed loop in a plane of two neighbouring places

Two neighbouring places have the heights `u` and `v`, and every step in this plane has a weight.
The unit squares have a sign (`Plane`).  Take a potential away from the weights, so that the steps
to the right have the weight 0.  Then a step up in the row `v` has a weight `up u v`, and the sign
of the unit squares says just this: `up u v` does not increase in `u` (`Plane.up_anti`).  A step up
to the left of a step down in the same row outweighs it.

So a path that goes up and to the right can be compared with any path to the right of it
(`Plane.le_path`).  `Plane.one_loop` applies this to what is left over in one plane in the lemma on
loops.  For the heights `a ≤ b ≤ c` of three neighbouring places, a rule `g` that moves a place by
at most `l + 1`, and `y = g a b c`, this is one closed loop: from `(a, y)` along `v = g u b c` to
`u = b + l`, down to `v = b`, left to the curve `u = g (a + l) (b + l) v`, along it up to
`(y + l, c + l)`, down to `v = y` and back.  In each row its steps up can be paired with steps down
to their right:

* above `b` and `y` those of the first curve with the line `u = b + l`, those of the second one with
  the line `u = y + l`;
* between `y` and `b` those of the first curve with the line `u = y + l`: `g u b c < b` only for
  `u < b`, and `b ≤ y + l + 1`;
* between `b` and `y` those of the second curve with the line `u = b + l`:
  `g (a + l) (b + l) v ≤ b + l` for `v ≤ b + l`, and `y ≤ b + l + 1`.

That `l + 1` is allowed here, and not only `l`, comes from the whole numbers: a step across counts
as a step up at its left end (`Plane.diag`).

That there is only one loop, and that it can be cut row by row, was found by an AI agent who
reviewed the proof with two loops in
`research/neighbour-rules-have-diffusive-distances-proof.md` of this repository.
-/

set_option autoImplicit false

open Finset (Ico)

namespace GroupApproximation.NeighbourRules

/-! ### Sums over whole numbers in an interval -/

theorem sum_Ico_self (f : ℤ → ℝ) (a : ℤ) : ∑ x ∈ Ico a a, f x = 0 := by
  rw [Finset.Ico_self, Finset.sum_empty]

theorem sum_Ico_add (f : ℤ → ℝ) {a b c : ℤ} (h : a ≤ b) (h' : b ≤ c) :
    ∑ x ∈ Ico a c, f x = ∑ x ∈ Ico a b, f x + ∑ x ∈ Ico b c, f x := by
  rw [← Finset.Ico_union_Ico_eq_Ico h h',
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

theorem sum_Ico_succ (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Ico a (b + 1), f x = ∑ x ∈ Ico a b, f x + f b := by
  have h₁ : Ico b (b + 1) = {b} := by
    ext x
    rw [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [sum_Ico_add f h (show b ≤ b + 1 by omega), h₁, Finset.sum_singleton]

/-! ### Weights in a plane -/

/-- Weights `f u v u' v'` of the steps from `(u, v)` to `(u', v')` in a plane, with the sign of the
unit squares and of the steps across. -/
structure Plane (f : ℤ → ℤ → ℤ → ℤ → ℝ) : Prop where
  same : ∀ u v, f u v u v = 0
  curl : ∀ u v, f u v (u + 1) v + f (u + 1) v (u + 1) (v + 1) ≤
    f u v u (v + 1) + f u (v + 1) (u + 1) (v + 1)
  diag : ∀ u v, f u v u (v + 1) + f u (v + 1) (u + 1) (v + 1) ≤ f u v (u + 1) (v + 1)

namespace Plane

/-- The potential: the weight of the way to the right from `(o, v)` to `(u, v)`. -/
def pot (f : ℤ → ℤ → ℤ → ℤ → ℝ) (o u v : ℤ) : ℝ :=
  ∑ x ∈ Ico o u, f x v (x + 1) v

/-- The weight of the step up from `(u, v)`, less the potential. -/
def up (f : ℤ → ℤ → ℤ → ℤ → ℝ) (o u v : ℤ) : ℝ :=
  f u v u (v + 1) - (pot f o u (v + 1) - pot f o u v)

variable {f : ℤ → ℤ → ℤ → ℤ → ℝ} {o : ℤ}

theorem eq_up (f : ℤ → ℤ → ℤ → ℤ → ℝ) (o u v : ℤ) :
    f u v u (v + 1) = up f o u v + (pot f o u (v + 1) - pot f o u v) :=
  (sub_add_cancel _ _).symm

theorem pot_succ {u : ℤ} (h : o ≤ u) (v : ℤ) :
    pot f o (u + 1) v = pot f o u v + f u v (u + 1) v :=
  sum_Ico_succ _ h

/-- **The sign of the unit squares**: a step up weighs less further to the right. -/
theorem up_anti (P : Plane f) {u u' : ℤ} (h : o ≤ u) (h' : u ≤ u') (v : ℤ) :
    up f o u' v ≤ up f o u v := by
  induction u', h' using Int.leInduction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have h₁ := P.curl m v
    have h₂ := eq_up f o m v
    have h₃ := eq_up f o (m + 1) v
    have h₄ := pot_succ (f := f) (h.trans hm) v
    have h₅ := pot_succ (f := f) (h.trans hm) (v + 1)
    linarith

theorem sum_right {u u' : ℤ} (h : o ≤ u) (h' : u ≤ u') (v : ℤ) :
    ∑ x ∈ Ico u u', f x v (x + 1) v = pot f o u' v - pot f o u v := by
  have h₁ := sum_Ico_add (fun x ↦ f x v (x + 1) v) h h'
  unfold pot
  linarith

theorem sum_up (f : ℤ → ℤ → ℤ → ℤ → ℝ) (o u : ℤ) {v v' : ℤ} (h : v ≤ v') :
    ∑ x ∈ Ico v v', f u x u (x + 1) =
      pot f o u v' - pot f o u v + ∑ x ∈ Ico v v', up f o u x := by
  induction v', h using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self, sub_self, add_zero]
  | succ m hm ih =>
    rw [sum_Ico_succ _ hm, sum_Ico_succ _ hm, ih, eq_up f o u m]
    ring

/-- **A path up and to the right, compared with a path to the right of it.**  The path is
`x ↦ (α x, β x)`; both coordinates grow by 0 or 1.  When it passes the row `v`, it starts at the
latest at `u = κ v`. -/
theorem le_path (P : Plane f) {α β κ : ℤ → ℤ} (hα : ∀ x, α x ≤ α (x + 1))
    (hα' : ∀ x, α (x + 1) ≤ α x + 1) (hβ : ∀ x, β x ≤ β (x + 1))
    (hβ' : ∀ x, β (x + 1) ≤ β x + 1) {s e : ℤ} (ho : ∀ x, s ≤ x → o ≤ α x)
    (hκ : ∀ x, s ≤ x → x < e → β x < β (x + 1) → α x ≤ κ (β x)) (h : s ≤ e) :
    pot f o (α e) (β e) - pot f o (α s) (β s) + ∑ v ∈ Ico (β s) (β e), up f o (κ v) v ≤
      ∑ x ∈ Ico s e, f (α x) (β x) (α (x + 1)) (β (x + 1)) := by
  suffices key : ∀ m, s ≤ m → m ≤ e → β s ≤ β m ∧
      pot f o (α m) (β m) - pot f o (α s) (β s) + ∑ v ∈ Ico (β s) (β m), up f o (κ v) v ≤
        ∑ x ∈ Ico s m, f (α x) (β x) (α (x + 1)) (β (x + 1)) from (key e h le_rfl).2
  intro m hm
  induction m, hm using Int.leInduction with
  | base => exact fun _ ↦ ⟨le_rfl, by rw [sum_Ico_self, sum_Ico_self, sub_self, add_zero]⟩
  | succ m hm ih =>
    intro hme
    obtain ⟨i₁, i₂⟩ := ih (by omega)
    have a₀ := hα m
    have a₁ := hα' m
    have b₀ := hβ m
    have b₁ := hβ' m
    have o₁ := ho m hm
    refine ⟨i₁.trans b₀, ?_⟩
    rw [sum_Ico_succ _ hm]
    rcases (show β (m + 1) = β m ∨ β (m + 1) = β m + 1 by omega) with hv | hv
    · rcases (show α (m + 1) = α m ∨ α (m + 1) = α m + 1 by omega) with hu | hu
      · rw [hu, hv, P.same]
        linarith
      · rw [hu, hv, pot_succ o₁]
        linarith
    · have k₁ := P.up_anti o₁ (hκ m hm (by omega) (by omega)) (β m)
      have d₁ := eq_up f o (α m) (β m)
      rw [hv, sum_Ico_succ _ i₁]
      rcases (show α (m + 1) = α m ∨ α (m + 1) = α m + 1 by omega) with hu | hu
      · rw [hu]
        linarith
      · have d₂ := P.diag (α m) (β m)
        have d₃ := pot_succ (f := f) o₁ (β m + 1)
        rw [hu]
        linarith

/-! ### The loop -/

/-- **One closed loop.**  On the right are the stages of the first and the second place with a ring
at the second one applied to every profile, and the stage of the second place with a ring at the
first one.  On the left are the same two stages of the profile after a ring at the second place, and
the stage of the second place without a ring.  The last sum on each side closes the loop; it is also
what connects this plane with the plane before and with the plane after it. -/
theorem one_loop (P : Plane f) {G : Rule} {R l : ℤ} (hG : G.Within R) (hl : 0 ≤ l)
    (hR : R ≤ l + 1) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Ico a (G.g a b c + l), f x (G.g a b c) (x + 1) (G.g a b c) +
          ∑ x ∈ Ico (G.g a b c) (c + l), f (G.g a b c + l) x (G.g a b c + l) (x + 1) +
          ∑ x ∈ Ico b (c + l), f (b + l) x (b + l) (x + 1) +
        ∑ x ∈ Ico (G.g (a + l) (b + l) b) (b + l), f x b (x + 1) b ≤
      ∑ x ∈ Ico a (b + l), f x (G.g x b c) (x + 1) (G.g (x + 1) b c) +
          ∑ x ∈ Ico b (c + l), f (b + l) (G.g (b + l) x c) (b + l) (G.g (b + l) (x + 1) c) +
          ∑ x ∈ Ico b (c + l),
            f (G.g (a + l) (b + l) x) x (G.g (a + l) (b + l) (x + 1)) (x + 1) +
        ∑ x ∈ Ico (G.g (b + l) (c + l) c) (c + l), f (b + l) x (b + l) (x + 1) := by
  have y₀ := hG.sub_le a b c
  have y₁ := hG.le_add a b c
  have y₂ := hG.left_le c hab
  have y₃ := hG.le_right a hbc
  have t₀ : b ≤ G.g (b + l) b c := hG.up c (by omega)
  have t₁ : G.g a b c ≤ G.g (b + l) b c := G.mono (by omega) le_rfl le_rfl
  have t₂ : G.g (b + l) b c ≤ G.g (b + l) (c + l) c := G.mono le_rfl (by omega) le_rfl
  have t₃ : G.g (b + l) (c + l) c ≤ c + l := hG.down _ (by omega)
  have g₀ : ∀ x, a ≤ G.g (a + l) (b + l) x := fun x ↦ by
    have := hG.left_le x (show a + l ≤ b + l by omega)
    omega
  have g₁ : G.g (a + l) (b + l) b ≤ b + l := hG.down _ (by omega)
  have g₂ : G.g (a + l) (b + l) (c + l) = G.g a b c + l := G.add a b c l
  -- the first curve
  have c₁ : pot f a (b + l) (G.g (b + l) b c) - pot f a a (G.g a b c) +
        ∑ v ∈ Ico (G.g a b c) (G.g (b + l) b c),
          up f a (if v < b then G.g a b c + l else b + l) v ≤
      ∑ x ∈ Ico a (b + l), f x (G.g x b c) (x + 1) (G.g (x + 1) b c) := by
    refine P.le_path (α := fun x ↦ x) (β := fun x ↦ G.g x b c)
      (κ := fun v ↦ if v < b then G.g a b c + l else b + l)
      (fun x ↦ show x ≤ x + 1 by omega) (fun x ↦ le_rfl)
      (fun x ↦ G.mono (by omega) le_rfl le_rfl) (fun x ↦ ?_) (fun x hx ↦ hx) (fun x hx hx' _ ↦ ?_)
      (by omega)
    · change G.g (x + 1) b c ≤ G.g x b c + 1
      rw [← G.add]
      exact G.mono le_rfl (by omega) (by omega)
    · change x ≤ if G.g x b c < b then G.g a b c + l else b + l
      split_ifs with hv
      · have : ¬ b ≤ x := fun hb ↦ absurd (hG.up c hb) (not_le.2 hv)
        omega
      · omega
  -- the first curve goes on upwards
  have c₂ : pot f a (b + l) (G.g (b + l) (c + l) c) - pot f a (b + l) (G.g (b + l) b c) +
        ∑ v ∈ Ico (G.g (b + l) b c) (G.g (b + l) (c + l) c), up f a (b + l) v ≤
      ∑ x ∈ Ico b (c + l), f (b + l) (G.g (b + l) x c) (b + l) (G.g (b + l) (x + 1) c) := by
    refine P.le_path (α := fun _ ↦ b + l) (β := fun x ↦ G.g (b + l) x c) (κ := fun _ ↦ b + l)
      (fun x ↦ le_rfl) (fun x ↦ show b + l ≤ b + l + 1 by omega)
      (fun x ↦ G.mono le_rfl (by omega) le_rfl) (fun x ↦ ?_) (fun x hx ↦ show a ≤ b + l by omega)
      (fun x hx hx' _ ↦ le_rfl) (by omega)
    change G.g (b + l) (x + 1) c ≤ G.g (b + l) x c + 1
    rw [← G.add]
    exact G.mono (by omega) le_rfl (by omega)
  -- the second curve
  have c₃ : pot f a (G.g (a + l) (b + l) (c + l)) (c + l) - pot f a (G.g (a + l) (b + l) b) b +
        ∑ v ∈ Ico b (c + l), up f a (if v < G.g a b c then b + l else G.g a b c + l) v ≤
      ∑ x ∈ Ico b (c + l),
        f (G.g (a + l) (b + l) x) x (G.g (a + l) (b + l) (x + 1)) (x + 1) := by
    refine P.le_path (α := fun x ↦ G.g (a + l) (b + l) x) (β := fun x ↦ x)
      (κ := fun v ↦ if v < G.g a b c then b + l else G.g a b c + l)
      (fun x ↦ G.mono le_rfl le_rfl (by omega)) (fun x ↦ ?_) (fun x ↦ show x ≤ x + 1 by omega)
      (fun x ↦ le_rfl) (fun x _ ↦ g₀ x) (fun x hx hx' _ ↦ ?_) (by omega)
    · change G.g (a + l) (b + l) (x + 1) ≤ G.g (a + l) (b + l) x + 1
      rw [← G.add]
      exact G.mono (by omega) (by omega) le_rfl
    · change G.g (a + l) (b + l) x ≤ if x < G.g a b c then b + l else G.g a b c + l
      split_ifs with hv
      · exact hG.down _ (by omega)
      · rw [← g₂]
        exact G.mono le_rfl le_rfl (by omega)
  -- in each row the steps up outweigh the steps down
  have s : ∑ v ∈ Ico (G.g a b c) (G.g (b + l) b c),
          up f a (if v < b then G.g a b c + l else b + l) v +
        ∑ v ∈ Ico b (c + l), up f a (if v < G.g a b c then b + l else G.g a b c + l) v =
      ∑ v ∈ Ico (G.g a b c) (c + l), up f a (G.g a b c + l) v +
        ∑ v ∈ Ico b (G.g (b + l) b c), up f a (b + l) v := by
    have low : ∀ {m n t : ℤ} (u u' : ℤ), n ≤ t →
        ∑ v ∈ Ico m n, up f a (if v < t then u else u') v = ∑ v ∈ Ico m n, up f a u v :=
      fun u u' hn ↦ Finset.sum_congr rfl fun v hv ↦ by
        rw [if_pos ((Finset.mem_Ico.1 hv).2.trans_le hn)]
    have high : ∀ {m n t : ℤ} (u u' : ℤ), t ≤ m →
        ∑ v ∈ Ico m n, up f a (if v < t then u else u') v = ∑ v ∈ Ico m n, up f a u' v :=
      fun u u' hm ↦ Finset.sum_congr rfl fun v hv ↦ by
        rw [if_neg (not_lt.2 (hm.trans (Finset.mem_Ico.1 hv).1))]
    rcases le_total (G.g a b c) b with hy | hy
    · rw [sum_Ico_add _ hy t₀, low _ _ le_rfl, high _ _ le_rfl, high _ _ hy,
        sum_Ico_add (fun v ↦ up f a (G.g a b c + l) v) hy (show b ≤ c + l by omega)]
      ring
    · rw [sum_Ico_add _ hy (show G.g a b c ≤ c + l by omega), low _ _ le_rfl, high _ _ le_rfl,
        high _ _ hy, sum_Ico_add (fun v ↦ up f a (b + l) v) hy t₁]
      ring
  have e₁ := sum_right (f := f) (le_refl a) (show a ≤ G.g a b c + l by omega) (G.g a b c)
  have e₂ := sum_up f a (G.g a b c + l) (show G.g a b c ≤ c + l by omega)
  have e₃ := sum_up f a (b + l) (show b ≤ c + l by omega)
  have e₄ := sum_right (f := f) (g₀ b) g₁ b
  have e₅ := sum_up f a (b + l) t₃
  have e₆ := sum_Ico_add (fun v ↦ up f a (b + l) v) t₀ (t₂.trans t₃)
  have e₇ := sum_Ico_add (fun v ↦ up f a (b + l) v) t₂ t₃
  rw [g₂] at c₃
  linarith

end Plane

end GroupApproximation.NeighbourRules

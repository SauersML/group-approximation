import EndlessLoops.Mesh.LineStatements

/-!
# A round of the mesh with at most one ring

A round is a sweep through all directed edges of the cube, one tick for each. If no coin of a round
shows `true`, every site is back at its place after each of its ticks. If exactly one coin shows
`true`, a site stands still, changes place once at the tick of this coin, and stands still again.
After the round comes the first tick of the next one.

* `val_finRotate_pow`: `i` steps on a circle of `N+1` ticks lead from `u` to `(u + i) % (N+1)`.
* `walk_fst`, `walk_snd`: the tick and the site after `i` steps.
* `roundOnTheMesh`: the statement `RoundOnTheMesh`.
-/

namespace EndlessLoops

open OAI.Heisenberg

/-! ### Steps on the circle of ticks -/

theorem val_finRotate (N : ℕ) (u : Fin (N+1)) :
    (finRotate (N+1) u).val = (u.val + 1) % (N+1) := by
  have h : (finRotate (N+1) u).val = if u = Fin.last N then 0 else u.val + 1 := coe_finRotate u
  rw [h]
  split_ifs with hu
  · subst hu
    exact (Nat.mod_self (N+1)).symm
  · have h1 : u.val ≠ N := fun e => hu (Fin.ext e)
    have h2 := u.isLt
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem val_finRotate_pow (N : ℕ) (u : Fin (N+1)) (i : ℕ) :
    ((finRotate (N+1) ^ i) u).val = (u.val + i) % (N+1) := by
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.add_zero, Nat.mod_eq_of_lt u.isLt]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]

/-! ### Following a line for some ticks -/

section Walk

variable {V : Type*}

theorem wiring_eq {T : Type*} (s : Equiv.Perm T) (σ : T → Equiv.Perm V) (z : T × V) :
    LayeredExchange.wiring s σ z = (s z.1, σ z.1 z.2) := by
  obtain ⟨t, v⟩ := z
  exact LayeredExchange.wiring_apply s σ t v

/-- The tick after `i` steps. -/
theorem walk_fst (N : ℕ) (σ : Fin (N+1) → Equiv.Perm V) (u : Fin (N+1)) (x : V) (i : ℕ) :
    ((LayeredExchange.wiring (finRotate (N+1)) σ ^ i) (u, x)).1 = (finRotate (N+1) ^ i) u := by
  induction i with
  | zero => rw [pow_zero, pow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, wiring_eq, ih]

/-- The site after `i ≤ E` steps, if only the step with number `i₀` moves anything, and moves `x`
to `y`. For `i₀ = E` nothing moves at all. -/
theorem walk_snd (N : ℕ) (σ : Fin (N+1) → Equiv.Perm V) (u : Fin (N+1)) (E i₀ : ℕ) (x y : V)
    (h : u.val + E ≤ N + 1)
    (h0 : ∀ i < E, i ≠ i₀ → ∀ w : Fin (N+1), w.val = u.val + i → ∀ v, σ w v = v)
    (h1 : i₀ < E → ∀ w : Fin (N+1), w.val = u.val + i₀ → σ w x = y) :
    ∀ i ≤ E, ((LayeredExchange.wiring (finRotate (N+1)) σ ^ i) (u, x)).2 =
      if i ≤ i₀ then x else y := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [ite_eq_left (Nat.zero_le i₀), pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    intro hi
    have hw : ((finRotate (N+1) ^ i) u).val = u.val + i := by
      rw [val_finRotate_pow]
      exact Nat.mod_eq_of_lt (by omega)
    have hs : ((LayeredExchange.wiring (finRotate (N+1)) σ ^ (i+1)) (u, x)).2 =
        σ ((finRotate (N+1) ^ i) u)
          ((LayeredExchange.wiring (finRotate (N+1)) σ ^ i) (u, x)).2 := by
      rw [pow_succ', Equiv.Perm.mul_apply, wiring_eq, walk_fst]
    rw [hs, ih (by omega)]
    rcases lt_trichotomy i i₀ with hlt | heq | hgt
    · rw [ite_eq_left (show i ≤ i₀ by omega), ite_eq_left (show i + 1 ≤ i₀ by omega)]
      exact h0 i (by omega) (by omega) _ hw x
    · rw [ite_eq_left (show i ≤ i₀ by omega), ite_eq_right (show ¬ i + 1 ≤ i₀ by omega)]
      exact h1 (by omega) _ (by rw [hw, heq])
    · rw [ite_eq_right (show ¬ i ≤ i₀ by omega), ite_eq_right (show ¬ i + 1 ≤ i₀ by omega)]
      exact h0 i (by omega) (by omega) _ hw y

end Walk

/-! ### The sweep -/

theorem swap_apply_congr_inst {α : Type*} (i₁ i₂ : DecidableEq α) (a b x : α) :
    @Equiv.swap α i₁ a b x = @Equiv.swap α i₂ a b x := by
  have h : i₁ = i₂ := Subsingleton.elim _ _
  subst h
  rfl

/-- What the ticks do: nothing, or the change of places on their edge. -/
theorem exists_meshStep (d n k : ℕ) (c : Tick d n k → Bool) :
    ∃ σ : Tick d n k → Equiv.Perm (Slot d n),
      meshPerm d n k c = LayeredExchange.wiring (finRotate (lastTick d n k + 1)) σ ∧
      (∀ t, c t = false → ∀ x, σ t x = x) ∧
      ∀ (inst : DecidableEq (Slot d n)) (t : Tick d n k), c t = true →
        ∀ x, σ t x = @Equiv.swap _ inst (startAt d n t.val) (endAt d n t.val) x := by
  refine ⟨_, rfl, ?_, ?_⟩
  · intro t ht x
    have key : ∀ π : Equiv.Perm (Slot d n),
        (if c t = true then π else (1 : Equiv.Perm (Slot d n))) x = x := by
      intro π
      rw [ite_eq_right (by simp [ht]), Equiv.Perm.one_apply]
    exact key _
  · intro inst t ht x
    have key : ∀ (i : DecidableEq (Slot d n)) (π : Equiv.Perm (Slot d n)),
        (if c t = true then @Equiv.swap _ i (startAt d n t.val) (endAt d n t.val) else π) x =
          @Equiv.swap _ inst (startAt d n t.val) (endAt d n t.val) x := by
      intro i π
      rewrite [ite_eq_left ht]
      exact swap_apply_congr_inst _ _ _ _ _
    exact key _ _

/-- A round with at most one ring moves the sites as this ring does. -/
theorem roundOnTheMesh (d : ℕ) : RoundOnTheMesh d := by
  unfold RoundOnTheMesh
  intro n k c j x
  obtain ⟨σ, hσ, h0, h1⟩ := exists_meshStep d n k c
  rw [hσ]
  have hE : 0 < edgeCount d n := NeZero.pos (edgeCount d n)
  have hN : lastTick d n k + 1 = (k+1) * edgeCount d n := lastTick_succ d n k
  have hj : (firstTick d n k j).val = j.val * edgeCount d n := rfl
  have hle : (firstTick d n k j).val + edgeCount d n ≤ lastTick d n k + 1 := by
    rw [hj, hN, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  have hround : ∀ i < edgeCount d n, ∀ w : Tick d n k,
      w.val = (firstTick d n k j).val + i → w.val / edgeCount d n = j.val := by
    intro i hi w hw
    rw [hw, hj, Nat.add_comm (j.val * edgeCount d n) i, Nat.add_mul_div_right _ _ hE,
      Nat.div_eq_of_lt hi, Nat.zero_add]
  have hlast : (finRotate (lastTick d n k + 1) ^ edgeCount d n) (firstTick d n k j) =
      firstTick d n k (finRotate (k+1) j) := by
    apply Fin.ext
    rw [val_finRotate_pow, hj]
    change _ = (finRotate (k+1) j).val * edgeCount d n
    rw [val_finRotate, hN, ← Nat.succ_mul, Nat.mul_mod_mul_right]
  have hfst := (walk_fst (lastTick d n k) σ (firstTick d n k j) x (edgeCount d n)).trans hlast
  constructor
  · intro hc
    have hs : ∀ i ≤ edgeCount d n,
        ((LayeredExchange.wiring (finRotate (lastTick d n k + 1)) σ ^ i)
          (firstTick d n k j, x)).2 = x := by
      intro i hi
      refine (walk_snd (lastTick d n k) σ (firstTick d n k j) (edgeCount d n) (edgeCount d n)
        x x hle ?_ ?_ i hi).trans (ite_self x)
      · intro i hi _ w hw v
        exact h0 w (hc w (hround i hi w hw)) v
      · intro h
        exact absurd h (lt_irrefl _)
    exact ⟨hs, Prod.ext hfst (hs _ le_rfl)⟩
  · intro t₀ ht₀ hct₀ huniq
    have hi₀ : t₀.val % edgeCount d n < edgeCount d n := Nat.mod_lt _ hE
    have hval : t₀.val = (firstTick d n k j).val + t₀.val % edgeCount d n := by
      have h := Nat.div_add_mod t₀.val (edgeCount d n)
      rw [ht₀, Nat.mul_comm (edgeCount d n) j.val] at h
      exact h.symm
    have key : ∀ y : Slot d n, σ t₀ x = y →
        (∀ i ≤ edgeCount d n,
          ((LayeredExchange.wiring (finRotate (lastTick d n k + 1)) σ ^ i)
            (firstTick d n k j, x)).2 = x ∨
          ((LayeredExchange.wiring (finRotate (lastTick d n k + 1)) σ ^ i)
            (firstTick d n k j, x)).2 = y) ∧
        (LayeredExchange.wiring (finRotate (lastTick d n k + 1)) σ ^ edgeCount d n)
          (firstTick d n k j, x) = (firstTick d n k (finRotate (k+1) j), y) := by
      intro y hy
      have hs := walk_snd (lastTick d n k) σ (firstTick d n k j) (edgeCount d n)
        (t₀.val % edgeCount d n) x y hle
        (by
          intro i hi hne w hw v
          cases hcw : c w with
          | false => exact h0 w hcw v
          | true =>
            have hwt := huniq w (hround i hi w hw) hcw
            rw [hwt] at hw
            exact absurd (Nat.add_left_cancel (hw.symm.trans hval)) hne)
        (by
          intro _ w hw
          have hwt : w = t₀ := Fin.ext (hw.trans hval.symm)
          rw [hwt]
          exact hy)
      refine ⟨fun i hi => ?_, Prod.ext hfst ?_⟩
      · by_cases h : i ≤ t₀.val % edgeCount d n
        · exact Or.inl ((hs i hi).trans (ite_eq_left h))
        · exact Or.inr ((hs i hi).trans (ite_eq_right h))
      · exact (hs _ le_rfl).trans (ite_eq_right (Nat.not_le.mpr hi₀))
    exact key _ (h1 _ t₀ hct₀ x)

end EndlessLoops

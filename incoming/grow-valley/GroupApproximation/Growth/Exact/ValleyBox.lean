import GroupApproximation.Growth.Exact.ValleyEnds
import GroupApproximation.Growth.Exact.ValleyBoxStatement
import GroupApproximation.Growth.Rings.Rising

/-!
# The mean height in a box is supermodular in the start: proofs

A front is looked at through a map `φ` to arbitrary height functions: the front itself for the
process, the front upside down for the process seen backwards.  `View` says that in both cases one
ring of the two clocks at a site is `turn`, or `edge` at an end.  So every power of `once`, applied
to the height, is `± u (φ h)` with a function `u` that satisfies `Valley c` (`Fits`), and the
inequality for four fronts passes to the sum over all numbers of rings.
-/

set_option autoImplicit false

open Finset Function
open scoped Nat

namespace GroupApproximation.Growth.Exact

variable {N m : ℕ} {c p q σ : ℝ} {φ : Front → ℤ → ℤ} {u : (ℤ → ℤ) → ℝ}

/-! ### One ring -/

/-- Seen through `φ`, the rule with the rates `p` and `q` is the process with asymmetry `c`. -/
structure View (N : ℕ) (c p q : ℝ) (φ : Front → ℤ → ℤ) : Prop where
  inner : ∀ (u : (ℤ → ℤ) → ℝ) (y : ℤ) (h : Front),
    p * u (φ (h.up y)) + q * u (φ (h.down y)) = turn c y u (φ h)
  left : ∀ ⦃u : (ℤ → ℤ) → ℝ⦄, Inside N u → ∀ h : Front,
    p * u (φ (h.liftLeft (-N) 1)) + q * u (φ (h.liftLeft (-N) (-1))) = edge c (-N) 1 u (φ h)
  right : ∀ ⦃u : (ℤ → ℤ) → ℝ⦄, Inside N u → ∀ h : Front,
    p * u (φ (h.liftRight N 1)) + q * u (φ (h.liftRight N (-1))) = edge c N (-1) u (φ h)

theorem lift_front (h : Front) (y : ℤ) : lift y h.1 = (h.up y).1 := by
  funext s
  have h1 := h.step y
  have h2 := h.step_left y
  rw [Front.up_apply]
  unfold lift
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, update_apply]
    have e' : s = y → h s = h y := fun i ↦ by rw [i]
    unfold Front.Valley
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by rintro ⟨⟨i, j⟩, -⟩; exact e (j.trans i.symm))]

theorem drop_front (h : Front) (y : ℤ) : drop y h.1 = (h.down y).1 := by
  funext s
  have h1 := h.step y
  have h2 := h.step_left y
  rw [Front.down_apply]
  unfold drop
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, update_apply]
    have e' : s = y → h s = h y := fun i ↦ by rw [i]
    unfold Front.Peak
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by rintro ⟨⟨i, j⟩, -⟩; exact e (j.trans i.symm))]

theorem lift_opp (h : Front) (y : ℤ) : (lift y fun s ↦ -h s) = fun s ↦ -h.down y s := by
  funext s
  rw [← congrFun (drop_front h y) s]
  change (if -h (y - 1) = -h (y + 1) then update (fun s ↦ -h s) y (-h (y + 1) + 1) else
    fun s ↦ -h s) s = -(if h (y - 1) = h (y + 1) then update h.1 y (h (y + 1) - 1) else h.1) s
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, if_pos (by rw [e]), update_apply, update_apply]
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by intro i; exact e (neg_inj.1 i))]

theorem drop_opp (h : Front) (y : ℤ) : (drop y fun s ↦ -h s) = fun s ↦ -h.up y s := by
  funext s
  rw [← congrFun (lift_front h y) s]
  change (if -h (y - 1) = -h (y + 1) then update (fun s ↦ -h s) y (-h (y + 1) - 1) else
    fun s ↦ -h s) s = -(if h (y - 1) = h (y + 1) then update h.1 y (h (y + 1) + 1) else h.1) s
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, if_pos (by rw [e]), update_apply, update_apply]
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by intro i; exact e (neg_inj.1 i))]

theorem left_front (h : Front) {s t v : ℤ} (hs : s = 1 ∨ s = -1) (hv : v = h (-N + 1) + s)
    (h1 : -(N : ℤ) ≤ t) : h.liftLeft (-N) s t = update h.1 (-(N : ℤ)) v t := by
  have h2 := h.step (-N)
  rw [Front.liftLeft_apply, update_apply]
  by_cases e : t = -N
  · rw [if_pos e.le, if_pos e, e]
    split_ifs <;> omega
  · rw [if_neg (by omega), if_neg e]

theorem right_front (h : Front) {s t v : ℤ} (hs : s = 1 ∨ s = -1) (hv : v = h (N + -1) + s)
    (h1 : t ≤ N) : h.liftRight N s t = update h.1 (N : ℤ) v t := by
  have h2 := h.step_left N
  have h3 : (N : ℤ) + -1 = N - 1 := by ring
  rw [h3] at hv
  rw [Front.liftRight_apply, update_apply]
  by_cases e : t = N
  · rw [if_pos e.ge, if_pos e, e]
    split_ifs <;> omega
  · rw [if_neg (by omega), if_neg e]

theorem update_opp (h : Front) (e t : ℤ) {v w : ℤ} (hw : w = -v) :
    -update h.1 e v t = update (fun s ↦ -h s) e w t := by
  rw [update_apply, update_apply, hw]
  split_ifs <;> rfl

/-- The process itself. -/
theorem view_same (N : ℕ) (c : ℝ) : View N c (1 + c) c fun h ↦ h.1 where
  inner u y h := congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b)
    (congrArg u (lift_front h y).symm) (congrArg u (drop_front h y).symm)
  left u hI h := by
    have k1 : u (h.liftLeft (-N) 1).1 = u (update h.1 (-(N : ℤ)) (h (-N + 1) + 1)) :=
      hI _ _ fun t h1 _ ↦ left_front h (Or.inl rfl) rfl h1
    have k2 : u (h.liftLeft (-N) (-1)).1 = u (update h.1 (-(N : ℤ)) (h (-N + 1) - 1)) :=
      hI _ _ fun t h1 _ ↦ left_front h (Or.inr rfl) (sub_eq_add_neg _ _) h1
    exact congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b) k1 k2
  right u hI h := by
    have k1 : u (h.liftRight N 1).1 = u (update h.1 (N : ℤ) (h (N + -1) + 1)) :=
      hI _ _ fun t _ h1 ↦ right_front h (Or.inl rfl) rfl h1
    have k2 : u (h.liftRight N (-1)).1 = u (update h.1 (N : ℤ) (h (N + -1) - 1)) :=
      hI _ _ fun t _ h1 ↦ right_front h (Or.inr rfl) (sub_eq_add_neg _ _) h1
    exact congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b) k1 k2

/-- The process seen backwards is the process upside down. -/
theorem view_opp (N : ℕ) (c : ℝ) : View N c c (1 + c) fun h s ↦ -h s where
  inner u y h := (add_comm _ _).trans (congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b)
    (congrArg u (lift_opp h y).symm) (congrArg u (drop_opp h y).symm))
  left u hI h := by
    have k1 : u (fun s ↦ -h.liftLeft (-N) 1 s) =
        u (update (fun s ↦ -h s) (-(N : ℤ)) (-h (-N + 1) - 1)) := hI _ _ fun t h1 _ ↦
      (congrArg Neg.neg (left_front h (Or.inl rfl) rfl h1)).trans (update_opp h _ _ (by ring))
    have k2 : u (fun s ↦ -h.liftLeft (-N) (-1) s) =
        u (update (fun s ↦ -h s) (-(N : ℤ)) (-h (-N + 1) + 1)) := hI _ _ fun t h1 _ ↦
      (congrArg Neg.neg (left_front h (Or.inr rfl) rfl h1)).trans (update_opp h _ _ (by ring))
    exact (add_comm _ _).trans (congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b) k2 k1)
  right u hI h := by
    have k1 : u (fun s ↦ -h.liftRight N 1 s) =
        u (update (fun s ↦ -h s) (N : ℤ) (-h (N + -1) - 1)) := hI _ _ fun t _ h1 ↦
      (congrArg Neg.neg (right_front h (Or.inl rfl) rfl h1)).trans (update_opp h _ _ (by ring))
    have k2 : u (fun s ↦ -h.liftRight N (-1) s) =
        u (update (fun s ↦ -h s) (N : ℤ) (-h (N + -1) + 1)) := hI _ _ fun t _ h1 ↦
      (congrArg Neg.neg (right_front h (Or.inr rfl) rfl h1)).trans (update_opp h _ _ (by ring))
    exact (add_comm _ _).trans (congrArg₂ (fun a b : ℝ ↦ (1 + c) * a + c * b) k2 k1)

/-! ### All rings -/

/-- Seen through `φ`, and up to the factor `σ`, `F` satisfies both families of inequalities. -/
def Fits (N : ℕ) (c σ : ℝ) (φ : Front → ℤ → ℤ) (F : Front → ℝ) : Prop :=
  ∃ u : (ℤ → ℤ) → ℝ, Inside N u ∧ Valley c u ∧ ∀ h : Front, F h = σ * u (φ h)

/-- The sum over the clocks of the box, with the names of the moves. -/
theorem once_box (F : Front → ℝ) (h : Front) : (boxRule N m 0 0 p q 0).once F h =
    ∑ y : Inner N, (p * F (h.up y) + q * F (h.down y)) +
      (1 / 2 * (p * F (h.liftLeft (-N) 1) + q * F (h.liftLeft (-N) (-1))) +
        1 / 2 * (p * F (h.liftRight N 1) + q * F (h.liftRight N (-1)))) := by
  have h0 : stepUp 0 = 1 / 2 := by
    unfold stepUp
    rw [Real.exp_zero, Real.cosh_zero, mul_one]
  have h1 : (boxRule N m 0 0 p q 0).once F h =
      (∑ y : Inner N, p * F (h.up y) + ∑ y : Inner N, q * F (h.down y)) +
        (((p * stepUp (-0) * F (h.liftLeft (-N) 1) + q * stepUp 0 * F (h.liftLeft (-N) (-1))) +
          (p * stepUp 0 * F (h.liftRight N 1) + q * stepUp (-0) * F (h.liftRight N (-1)))) +
          ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
            0 / ((m + 1)! : ℝ) * F (h.redraw w.1 w.2)) := by
    rw [Rings.once_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
    rfl
  have h2 : ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
      0 / ((m + 1)! : ℝ) * F (h.redraw w.1 w.2) = 0 :=
    sum_eq_zero fun w _ ↦ by rw [zero_div, zero_mul]
  rw [h1, h2, neg_zero, h0, sum_add_distrib]
  ring

theorem Fits.once (hN : 1 ≤ N) (hc : 0 ≤ c) (hφ : View N c p q φ) {F : Front → ℝ}
    (hF : Fits N c σ φ F) : Fits N c σ φ ((boxRule N m 0 0 p q 0).once F) := by
  obtain ⟨u, hI, hu, hF⟩ := hF
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have eL : IsEnd N (-N) 1 := Or.inl ⟨rfl, rfl⟩
  have eR : IsEnd N N (-1) := Or.inr ⟨rfl, rfl⟩
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have k : ∀ h : Front, (boxRule N m 0 0 p q 0).once F h =
      σ * (∑ y : Inner N, turn c (y : ℤ) u (φ h) +
        (1 / 2 * edge c (-N) 1 u (φ h) + 1 / 2 * edge c N (-1) u (φ h))) := fun h ↦ by
    have k1 : ∑ y : Inner N, turn c (y : ℤ) u (φ h) =
        ∑ y : Inner N, (p * u (φ (h.up y)) + q * u (φ (h.down y))) :=
      sum_congr rfl fun y _ ↦ (hφ.inner u y h).symm
    have k2 : ∑ y : Inner N, (p * F (h.up y) + q * F (h.down y)) =
        σ * ∑ y : Inner N, (p * u (φ (h.up y)) + q * u (φ (h.down y))) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [hF, hF]
      ring
    rw [once_box, k1, k2, ← hφ.left hI h, ← hφ.right hI h, hF, hF, hF, hF]
    ring
  have k3 : Inside N fun g ↦ ∑ y : Inner N, turn c (y : ℤ) u g +
      (1 / 2 * edge c (-N) 1 u g + 1 / 2 * edge c N (-1) u g) := by
    intro g g' hg
    have k4 : ∑ y : Inner N, turn c (y : ℤ) u g = ∑ y : Inner N, turn c (y : ℤ) u g' :=
      sum_congr rfl fun y _ ↦ hI.turn (mem_Ioo.1 y.2).1 (mem_Ioo.1 y.2).2 g g' hg
    have k5 : edge c (-N) 1 u g = edge c (-N) 1 u g' := hI.edge hN' eL g g' hg
    have k6 : edge c N (-1) u g = edge c N (-1) u g' := hI.edge hN' eR g g' hg
    change ∑ y : Inner N, turn c (y : ℤ) u g + (1 / 2 * edge c (-N) 1 u g +
      1 / 2 * edge c N (-1) u g) = _
    rw [k4, k5, k6]
  have k7 : Valley c fun g ↦ ∑ y : Inner N, turn c (y : ℤ) u g :=
    Valley.sum univ fun y _ ↦ hu.after_turn long_int hc (y : ℤ)
  exact ⟨_, k3, k7.add (((hu.edge hc hI hN' eL).mul_left half).add
    ((hu.edge hc hI hN' eR).mul_left half)), k⟩

theorem Fits.once_pow (hN : 1 ≤ N) (hc : 0 ≤ c) (hφ : View N c p q φ) {F : Front → ℝ}
    (hF : Fits N c σ φ F) (n : ℕ) : Fits N c σ φ (((boxRule N m 0 0 p q 0).once ^ n) F) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.once hN hc hφ

/-! ### Four fronts -/

/-- The inequality `mixed_nonneg` for four functions that have the right heights in the box. -/
theorem Valley.four (hu : Valley c u) (hI : Inside N u) (hN : 1 ≤ N) {H A B C D : ℤ → ℤ}
    {y z a b : ℤ} (hyz : y + 1 < z) (y1 : -(N : ℤ) ≤ y) (z1 : z ≤ N)
    (f1 : -(N : ℤ) < y → H (y - 1) = a) (f2 : H (y + 1) = a) (f3 : H (z - 1) = b)
    (f4 : z < N → H (z + 1) = b)
    (hA : ∀ s, -(N : ℤ) ≤ s → s ≤ N → A s = if s = z then b + 1 else if s = y then a + 1 else H s)
    (hB : ∀ s, -(N : ℤ) ≤ s → s ≤ N → B s = if s = z then b - 1 else if s = y then a - 1 else H s)
    (hC : ∀ s, -(N : ℤ) ≤ s → s ≤ N → C s = if s = z then b - 1 else if s = y then a + 1 else H s)
    (hD : ∀ s, -(N : ℤ) ≤ s → s ≤ N → D s = if s = z then b + 1 else if s = y then a - 1 else H s) :
    u C + u D ≤ u A + u B := by
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  -- beyond the ends the heights are chosen as needed
  have k : ∀ α β : ℤ, ∀ s, -(N : ℤ) ≤ s → s ≤ N →
      update (update (update (update H (-N - 1) a) (N + 1) b) y α) z β s =
        if s = z then β else if s = y then α else H s := fun α β s h1 h2 ↦ by
    rw [update_apply, update_apply, update_of_ne (by omega), update_of_ne (by omega)]
  have g1 : update (update H (-N - 1) a) (N + 1) b (y - 1) = a := by
    rw [update_of_ne (by omega)]
    by_cases e : y = -N
    · rw [e, update_self]
    · rw [update_of_ne (by omega)]
      exact f1 (by omega)
  have g2 : update (update H (-N - 1) a) (N + 1) b (y + 1) = a := by
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    exact f2
  have g3 : update (update H (-N - 1) a) (N + 1) b (z - 1) = b := by
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    exact f3
  have g4 : update (update H (-N - 1) a) (N + 1) b (z + 1) = b := by
    by_cases e : z = N
    · rw [e, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega)]
      exact f4 (by omega)
  have q := hu.mixed_nonneg (by omega) (by omega) (by omega) g1 g2 g3 g4
  unfold mixed at q
  rw [hI _ A fun s h1 h2 ↦ (k _ _ s h1 h2).trans (hA s h1 h2).symm,
    hI _ B fun s h1 h2 ↦ (k _ _ s h1 h2).trans (hB s h1 h2).symm,
    hI _ C fun s h1 h2 ↦ (k _ _ s h1 h2).trans (hC s h1 h2).symm,
    hI _ D fun s h1 h2 ↦ (k _ _ s h1 h2).trans (hD s h1 h2).symm] at q
  linarith

theorem Fits.bowed (hN : 1 ≤ N) {F : Front → ℝ} (hF : Fits N c 1 (fun h ↦ h.1) F) :
    Bowed N F := by
  obtain ⟨u, hI, hu, hF⟩ := hF
  intro h f g k y z hyz hy hz hf hg hk
  obtain ⟨y1, y2, y3, y4⟩ := hy
  obtain ⟨z1, z2, z3, z4⟩ := hz
  have hF' : ∀ h : Front, F h = u h.1 := fun h ↦ (hF h).trans (one_mul _)
  have ey : ∀ s, s = y → h s = h y := fun s i ↦ by rw [i]
  have ez : ∀ s, s = z → h s = h z := fun s i ↦ by rw [i]
  have e := hu.four (H := h.1) (A := k.1) (B := h.1) (C := f.1) (D := g.1) (a := h y + 1)
    (b := h z + 1) hI hN hyz y1 z2 y3 (y4 (by omega)) (z3 (by omega)) z4
    (fun s h1 h2 ↦ by
      have i1 := hf s h1 h2
      have i3 := hk s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i1 i3 ⊢ <;> omega)
    (fun s _ _ ↦ by
      have ey := ey s
      have ez := ez s
      split_ifs <;> omega)
    (fun s h1 h2 ↦ by
      have i1 := hf s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i1 ⊢ <;> omega)
    (fun s h1 h2 ↦ by
      have i2 := hg s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i2 ⊢ <;> omega)
  rw [hF', hF', hF', hF']
  linarith

theorem Fits.arched (hN : 1 ≤ N) {F : Front → ℝ} (hF : Fits N c (-1) (fun h s ↦ -h s) F) :
    Arched N F := by
  obtain ⟨u, hI, hu, hF⟩ := hF
  intro h f g k y z hyz hy hz hf hg hk
  obtain ⟨y1, y2, y3, y4⟩ := hy
  obtain ⟨z1, z2, z3, z4⟩ := hz
  have hF' : ∀ h : Front, F h = -u fun s ↦ -h s := fun h ↦ (hF h).trans (neg_one_mul _)
  have ey : ∀ s, s = y → h s = h y := fun s i ↦ by rw [i]
  have ez : ∀ s, s = z → h s = h z := fun s i ↦ by rw [i]
  have f1 : -(N : ℤ) < y → -h (y - 1) = -h y - 1 := fun i ↦ by rw [y3 i]; ring
  have f2 : -h (y + 1) = -h y - 1 := by rw [y4 (by omega)]; ring
  have f3 : -h (z - 1) = -h z - 1 := by rw [z3 (by omega)]; ring
  have f4 : z < N → -h (z + 1) = -h z - 1 := fun i ↦ by rw [z4 i]; ring
  have qA : ∀ s, -(N : ℤ) ≤ s → s ≤ N →
      -h s = if s = z then -h z - 1 + 1 else if s = y then -h y - 1 + 1 else -h s :=
    fun s _ _ ↦ by
      have ey := ey s
      have ez := ez s
      split_ifs <;> omega
  have qB : ∀ s, -(N : ℤ) ≤ s → s ≤ N →
      -k s = if s = z then -h z - 1 - 1 else if s = y then -h y - 1 - 1 else -h s :=
    fun s h1 h2 ↦ by
      have i1 := hf s h1 h2
      have i3 := hk s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i1 i3 ⊢ <;> omega
  have qC : ∀ s, -(N : ℤ) ≤ s → s ≤ N →
      -g s = if s = z then -h z - 1 - 1 else if s = y then -h y - 1 + 1 else -h s :=
    fun s h1 h2 ↦ by
      have i2 := hg s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i2 ⊢ <;> omega
  have qD : ∀ s, -(N : ℤ) ≤ s → s ≤ N →
      -f s = if s = z then -h z - 1 + 1 else if s = y then -h y - 1 - 1 else -h s :=
    fun s h1 h2 ↦ by
      have i1 := hf s h1 h2
      have ey := ey s
      have ez := ez s
      split_ifs at i1 ⊢ <;> omega
  have e : u (fun s ↦ -g s) + u (fun s ↦ -f s) ≤ u (fun s ↦ -h s) + u fun s ↦ -k s :=
    hu.four (H := fun s ↦ -h s) hI hN hyz y1 z2 f1 f2 f3 f4 qA qB qC qD
  rw [hF', hF', hF', hF']
  linarith

/-! ### The limit -/

/-- A sum of nonnegative multiples of the powers of `once` keeps an inequality between two pairs of
states. -/
theorem semi_pair_le {Ω I : Type*} [Fintype I] {R : Rings Ω I} {F : Ω → ℝ} (hF : R.Tame F) {t : ℝ}
    (ht : 0 ≤ t) {w x y z : Ω}
    (h : ∀ n : ℕ, (R.once ^ n) F w + (R.once ^ n) F x ≤ (R.once ^ n) F y + (R.once ^ n) F z) :
    R.semi t F w + R.semi t F x ≤ R.semi t F y + R.semi t F z := by
  have s := fun v ↦ Rings.hasSum_semi_once hF t v
  refine hasSum_le (fun n ↦ ?_) ((s w).add (s x)) ((s y).add (s z))
  have p : 0 ≤ Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) := by positivity
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left (h n) p).trans (le_of_eq ?_)) <;> ring

/-- The height at a site grows at most linearly with the number of rings. -/
theorem tame_site (x : ℤ) : (boxRule N m 0 0 p q 0).Tame fun h ↦ (h x : ℝ) := by
  have h1 : (boxRule N m 0 0 p q 0).Tame fun h : Front ↦ 1 + |(h 0 : ℝ)| := by
    refine Rings.tame_of_move (B := 2 * m + 3) (by positivity) fun i h ↦ ?_
    have h2 := move_zero_bound (a := 0) (b := 0) (p := p) (q := q) (k := 0) i h
    have h3 : |(((boxRule N m 0 0 p q 0).move i h 0 : ℤ) : ℝ) - (h 0 : ℝ)| ≤ 2 * m + 2 := by
      rw [abs_le]
      constructor
      · have h4 : (h 0 : ℝ) - (((boxRule N m 0 0 p q 0).move i h 0 : ℤ) : ℝ) ≤ 2 * m + 2 := by
          exact_mod_cast h2.2
        linarith
      · exact_mod_cast h2.1
    have h4 := (abs_sub_abs_le_abs_sub _ _).trans h3
    have h5 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 2) (abs_nonneg (h 0 : ℝ))
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith
  intro h
  obtain ⟨C, B, hC, hB, h2⟩ := h1 h
  refine ⟨(1 + |(x : ℝ)|) * C, B, by positivity, hB, fun l ↦ ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Front, g = (boxRule N m 0 0 p q 0).run h l := ⟨_, rfl⟩
  have h3 : |1 + |(((boxRule N m 0 0 p q 0).run h l 0 : ℤ) : ℝ)|| ≤ C * B ^ l.length := h2 l
  change |(((boxRule N m 0 0 p q 0).run h l x : ℤ) : ℝ)| ≤ _
  rw [← hg] at h3 ⊢
  have h4 : |(g x : ℝ) - (g 0 : ℝ)| ≤ |(x : ℝ)| := by
    have h5 := g.height_bound x
    rw [abs_le]
    constructor
    · have h6 : (g 0 : ℝ) - (g x : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast h5.2
      linarith
    · exact_mod_cast h5.1
  have h5 := (abs_sub_abs_le_abs_sub _ _).trans h4
  have h6 : |(g x : ℝ)| ≤ (1 + |(x : ℝ)|) * (1 + |(g 0 : ℝ)|) := by
    have h7 := mul_nonneg (abs_nonneg (x : ℝ)) (abs_nonneg (g 0 : ℝ))
    linarith
  refine h6.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) (by positivity)

theorem inside_height {x : ℤ} (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) :
    Inside N fun h ↦ (h x : ℝ) := fun h g hg ↦ by
  change (h x : ℝ) = (g x : ℝ)
  rw [hg x h1 h2]

/-- See `BoxValley`. -/
theorem boxValley : BoxValley := by
  intro N m c t x hN hc ht h1 h2 h f g k y z hyz hy hz hf hg hk
  have e : Fits N c 1 (fun h : Front ↦ h.1) fun h ↦ (h x : ℝ) :=
    ⟨_, inside_height h1 h2, valley_height long_int x, fun h ↦ (one_mul _).symm⟩
  exact semi_pair_le (tame_site x) ht fun n ↦
    (e.once_pow hN hc (view_same N c) n).bowed hN hyz hy hz hf hg hk

/-- See `BoxHill`. -/
theorem boxHill : BoxHill := by
  intro N m c t x hN hc ht h1 h2 h f g k y z hyz hy hz hf hg hk
  have e : Fits N c (-1) (fun (h : Front) s ↦ -h s) fun h ↦ (h x : ℝ) :=
    ⟨_, inside_height h1 h2, valley_height long_int x, fun h ↦ by
      change (h x : ℝ) = -1 * ((-h x : ℤ) : ℝ)
      push_cast
      ring⟩
  exact semi_pair_le (tame_site x) ht fun n ↦
    (e.once_pow hN hc (view_opp N c) n).arched hN hyz hy hz hf hg hk

end GroupApproximation.Growth.Exact

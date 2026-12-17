/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Letter

/-!
# Closed walks with a given element, and attaching a cylinder

* `Lap γ v₀ a`: a closed walk at the vertex `v₀` with the element `a`.  It is a map from the natural
  numbers that rests at `v₀` from some time on.  So two laps always have a common length.
* `Lap.mul`, `Lap.map`, `Lap.square`: products, images, and walks with four steps.
* `copyAt`: the walk around a fine circle that is hung on a closed walk.  It has the same element
  (`around_copy`) and meets no old vertex.  So any two laps can be made disjoint.
* `grow l l'`: **one step of the tower.**  For laps with elements `a` and `b` of infinite order, the
  graph with one more cylinder.  Its elements lie in the group with one more letter `t`, where
  `a * t = t * b`.  The old graph is a full subgraph with the old elements (`grow_adj`, `grow_old`),
  and `t` is the element of a lap at the old base vertex (`letterLap`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-! ## Products along sequences -/

section UpTo

variable {Γ Γ' : Type} [Group Γ] [Group Γ']

/-- The product of the first `k` elements of a sequence. -/
def upTo (χ : ℕ → Γ) : ℕ → Γ
  | 0 => 1
  | k + 1 => upTo χ k * χ k

theorem upTo_zero (χ : ℕ → Γ) : upTo χ 0 = 1 := rfl

theorem upTo_succ (χ : ℕ → Γ) (k : ℕ) : upTo χ (k + 1) = upTo χ k * χ k := rfl

theorem upTo_congr {χ χ' : ℕ → Γ} {N : ℕ} (h : ∀ k < N, χ k = χ' k) : upTo χ N = upTo χ' N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [upTo_succ, upTo_succ, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h N (Nat.lt_succ_self N)]

theorem upTo_add (χ : ℕ → Γ) (m k : ℕ) :
    upTo χ (m + k) = upTo χ m * upTo (fun j ↦ χ (m + j)) k := by
  induction k with
  | zero => rw [Nat.add_zero, upTo_zero, mul_one]
  | succ k ih => rw [← Nat.add_assoc, upTo_succ, upTo_succ, ih, mul_assoc]

theorem upTo_rest {χ : ℕ → Γ} {m N : ℕ} (h : ∀ k, m ≤ k → χ k = 1) (hN : m ≤ N) :
    upTo χ N = upTo χ m := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [upTo_succ, ih, h N hN, mul_one]

theorem upTo_map (ι : Γ →* Γ') (χ : ℕ → Γ) (k : ℕ) :
    upTo (fun j ↦ ι (χ j)) k = ι (upTo χ k) := by
  induction k with
  | zero => rw [upTo_zero, upTo_zero, map_one]
  | succ k ih => rw [upTo_succ, upTo_succ, map_mul, ih]

theorem along_eq_upTo {n : ℕ} (φ : ZMod n → Γ) (k : ℕ) :
    along φ k = upTo (fun j ↦ φ (j : ZMod n)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [along_succ, upTo_succ, ih]

end UpTo

/-! ## Sequences wrapped around a circle -/

section Wrap

variable {U : Type} {H : SimpleGraph U} {Γ : Type} [Group Γ]

/-- A sequence, read on a circle of length `N`. -/
def wrap (u : ℕ → U) (N : ℕ) (i : ZMod N) : U := u i.val

variable {u : ℕ → U} {N : ℕ} [NeZero N]

theorem wrap_next (h : u N = u 0) (i : ZMod N) : wrap u N (i + 1) = u (i.val + 1) := by
  unfold wrap
  rcases val_succ i with ⟨-, e⟩ | ⟨e, e'⟩
  · rw [e]
  · rw [e', ZMod.val_zero, e, h]

theorem wrap_step (h : u N = u 0) (hs : ∀ k, Close H (u k) (u (k + 1))) (i : ZMod N) :
    Close H (wrap u N i) (wrap u N (i + 1)) := by
  rw [wrap_next h]
  exact hs i.val

theorem around_wrap (κ : Voltage H Γ) (h : u N = u 0) :
    κ.around (wrap u N) = upTo (fun k ↦ κ.g (u k) (u (k + 1))) N := by
  unfold Voltage.around
  rw [along_eq_upTo]
  refine upTo_congr fun k hk ↦ ?_
  change κ.g (wrap u N (k : ZMod N)) (wrap u N ((k : ZMod N) + 1)) = _
  rw [wrap_next h]
  unfold wrap
  rw [ZMod.val_natCast_of_lt hk]

end Wrap

/-! ## Laps -/

/-- A closed walk at `v₀` with the element `a`.  It may stop, and it rests at `v₀` in the end. -/
structure Lap {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ) (v₀ : V)
    (a : Γ) where
  walk : ℕ → V
  len : ℕ
  start : walk 0 = v₀
  step : ∀ k, Close G (walk k) (walk (k + 1))
  rest : ∀ k, len ≤ k → walk k = v₀
  elt : upTo (fun k ↦ γ.g (walk k) (walk (k + 1))) len = a

namespace Lap

/-- A lap, with its element written in another way. -/
def cast {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}
    (l : Lap γ v₀ a) (h : a = b) : Lap γ v₀ b where
  walk := l.walk
  len := l.len
  start := l.start
  step := l.step
  rest := l.rest
  elt := l.elt.trans h

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}

theorem closes (l : Lap γ v₀ a) {N : ℕ} (h : l.len ≤ N) : l.walk N = l.walk 0 := by
  rw [l.rest N h, l.start]

theorem around (l : Lap γ v₀ a) {N : ℕ} [NeZero N] (h : l.len ≤ N) :
    γ.around (wrap l.walk N) = a := by
  rw [around_wrap γ (l.closes h)]
  refine (upTo_rest (fun k hk ↦ ?_) h).trans l.elt
  rw [l.rest k hk, l.rest (k + 1) (Nat.le_succ_of_le hk), γ.self]

/-- First one lap, then the other. -/
def joined (l : Lap γ v₀ a) (l' : Lap γ v₀ b) (k : ℕ) : V :=
  if k < l.len then l.walk k else l'.walk (k - l.len)

theorem joined_lo (l : Lap γ v₀ a) (l' : Lap γ v₀ b) {k : ℕ} (h : k ≤ l.len) :
    l.joined l' k = l.walk k := by
  unfold joined
  rcases Nat.lt_or_ge k l.len with h' | h'
  · rw [if_pos h']
  · rw [if_neg (Nat.not_lt.2 h'), Nat.sub_eq_zero_of_le h, l'.start, l.rest k h']

theorem joined_hi (l : Lap γ v₀ a) (l' : Lap γ v₀ b) (j : ℕ) :
    l.joined l' (l.len + j) = l'.walk j := by
  unfold joined
  rw [if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-- **The product of two laps.** -/
def mul (l : Lap γ v₀ a) (l' : Lap γ v₀ b) : Lap γ v₀ (a * b) where
  walk := l.joined l'
  len := l.len + l'.len
  start := by rw [joined_lo l l' (Nat.zero_le _), l.start]
  step k := by
    rcases Nat.lt_or_ge k l.len with h | h
    · rw [joined_lo l l' h.le, joined_lo l l' h]
      exact l.step k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_assoc, joined_hi, joined_hi]
      exact l'.step j
  rest k h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, joined_hi]
    exact l'.rest _ (Nat.le_add_right _ _)
  elt := by
    rw [upTo_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (upTo_congr fun k hk ↦ ?_).trans l.elt
      rw [joined_lo l l' hk.le, joined_lo l l' hk]
    · refine (upTo_congr fun k _ ↦ ?_).trans l'.elt
      rw [joined_hi, Nat.add_assoc, joined_hi]

/-- The image of a lap in a larger graph and a larger group. -/
def map {V' : Type} {G' : SimpleGraph V'} {Γ' : Type} [Group Γ'] {γ' : Voltage G' Γ'}
    (l : Lap γ v₀ a) (i : V → V') (ι : Γ →* Γ') (hi : ∀ v w, Close G v w → Close G' (i v) (i w))
    (hg : ∀ v w, γ'.g (i v) (i w) = ι (γ.g v w)) : Lap γ' (i v₀) (ι a) where
  walk k := i (l.walk k)
  len := l.len
  start := congrArg i l.start
  step k := hi _ _ (l.step k)
  rest k h := congrArg i (l.rest k h)
  elt := by
    refine Eq.trans ?_ (congrArg ι l.elt)
    rw [← upTo_map ι]
    exact upTo_congr fun k _ ↦ hg _ _

/-- The walk `v₀, u, v, w, v₀`. -/
def squareWalk (v₀ u v w : V) : ℕ → V
  | 1 => u
  | 2 => v
  | 3 => w
  | _ => v₀

/-- **A lap with four steps.** -/
def square (γ : Voltage G Γ) {v₀ u v w : V} (h₁ : Close G v₀ u) (h₂ : Close G u v)
    (h₃ : Close G v w) (h₄ : Close G w v₀) :
    Lap γ v₀ (γ.g v₀ u * γ.g u v * γ.g v w * γ.g w v₀) where
  walk := squareWalk v₀ u v w
  len := 4
  start := rfl
  step
    | 0 => h₁
    | 1 => h₂
    | 2 => h₃
    | 3 => h₄
    | _ + 4 => Or.inl rfl
  rest
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | 3, h => absurd h (by decide)
    | _ + 4, _ => rfl
  elt := by
    rw [upTo_succ, upTo_succ, upTo_succ, upTo_succ, upTo_zero, one_mul]
    rfl

end Lap

/-! ## The walk around a hung circle -/

section Copy

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ) {N : ℕ}
  {f : ZMod N → V}

/-- The fold of a fine circle onto the walk. -/
def fineBack (f : ZMod N → V) : (V ⊕ ZMod N) ⊕ ZMod N → V := Sum.elim (Sum.elim id f) f

theorem fineBack_simplicial (hf : ∀ i, Close G (f i) (f (i + 1))) :
    IsSimplicial (fine G f) G (fineBack f) := by
  have e : ∀ u, fineBack f u = Sum.elim id f (Sum.elim id (fun i ↦ Sum.inl (f i)) u) := by
    rintro ((v | i) | i) <;> rfl
  intro u u' h
  rw [e, e]
  exact (fineOdd_isFold hf).back _ _ (fine_isFold.back _ _ h)

variable (V N) in
/-- Around the fine circle: even vertex, odd vertex, next even vertex. -/
def copyAt (k : ℕ) : (V ⊕ ZMod N) ⊕ ZMod N :=
  if k % 2 = 0 then Sum.inr ((k / 2 : ℕ) : ZMod N) else Sum.inl (Sum.inr ((k / 2 : ℕ) : ZMod N))

theorem copyAt_even (k : ℕ) : copyAt V N (2 * k) = Sum.inr (k : ZMod N) := by
  unfold copyAt
  rw [if_pos (by omega), show 2 * k / 2 = k by omega]

theorem copyAt_odd (k : ℕ) : copyAt V N (2 * k + 1) = Sum.inl (Sum.inr (k : ZMod N)) := by
  unfold copyAt
  rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

theorem copyAt_next (k : ℕ) : copyAt V N (2 * k + 1 + 1) = Sum.inr ((k : ZMod N) + 1) := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, copyAt_even, Nat.cast_add, Nat.cast_one]

theorem copyAt_zero : copyAt V N 0 = Sum.inr 0 := by
  have h := copyAt_even (V := V) (N := N) 0
  rwa [Nat.mul_zero, Nat.cast_zero] at h

theorem copyAt_closes : copyAt V N (2 * N) = copyAt V N 0 := by
  rw [copyAt_even, copyAt_zero, ZMod.natCast_self]

theorem copyAt_step (k : ℕ) : Close (fine G f) (copyAt V N k) (copyAt V N (k + 1)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [copyAt_even, copyAt_odd]
    exact Or.inr (hang_inr_inl.2 (Or.inr (Or.inl rfl)))
  · rw [copyAt_odd, copyAt_next]
    refine Or.inr (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inr (Or.inr ?_))))
    change (Sum.inr (j : ZMod N) : V ⊕ ZMod N) = Sum.inr ((j : ZMod N) + 1 - 1)
    rw [add_sub_cancel_right]

theorem copyAt_ne (k : ℕ) (v : V) : copyAt V N k ≠ Sum.inl (Sum.inl v) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [copyAt_even]
    exact Sum.inr_ne_inl
  · rw [copyAt_odd]
    exact fun h ↦ Sum.inr_ne_inl (Sum.inl.inj h)

/-- **The walk around the hung circle has the element of the walk below.** -/
theorem around_copy [NeZero N] (hf : ∀ i, Close G (f i) (f (i + 1))) :
    (γ.pull (fineBack_simplicial hf)).around (wrap (copyAt V N) (2 * N)) = γ.around f := by
  rw [around_wrap _ copyAt_closes]
  unfold Voltage.around
  have h : ∀ k, upTo (fun j ↦ (γ.pull (fineBack_simplicial hf)).g (copyAt V N j)
      (copyAt V N (j + 1))) (2 * k) = along (γ.steps f) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, upTo_succ, upTo_succ, ih, along_succ,
        copyAt_next, copyAt_odd, copyAt_even]
      change along (γ.steps f) k * γ.g (f k) (f k) * γ.g (f k) (f (k + 1)) =
        along (γ.steps f) k * γ.g (f k) (f (k + 1))
      rw [γ.self, mul_one]
  exact h N

end Copy

/-! ## One step of the tower -/

section Grow

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}
  (l : Lap γ v₀ a) (l' : Lap γ v₀ b)

/-- A common length of two laps. -/
def size : ℕ := l.len + l'.len + 1

instance : NeZero (size l l') := ⟨Nat.succ_ne_zero _⟩

theorem len_le_size : l.len ≤ size l l' := by
  unfold size
  omega

theorem len_le_two_size : l'.len ≤ 2 * size l l' := by
  unfold size
  omega

/-- The vertices after one step. -/
abbrev Grown : Type := Cyl ((V ⊕ ZMod (size l l')) ⊕ ZMod (size l l')) (2 * size l l')

/-- The first walk, on a circle. -/
def firstWalk : ZMod (size l l') → V := wrap l.walk (size l l')

/-- Its copy on the hung circle. -/
def leftWalk : ZMod (2 * size l l') → (V ⊕ ZMod (size l l')) ⊕ ZMod (size l l') :=
  wrap (copyAt V (size l l')) (2 * size l l')

/-- The second walk, on a circle. -/
def rightWalk : ZMod (2 * size l l') → (V ⊕ ZMod (size l l')) ⊕ ZMod (size l l') :=
  fun i ↦ Sum.inl (Sum.inl (wrap l'.walk (2 * size l l') i))

/-- **The graph after one step**: hang a fine circle on the first walk, and attach a cylinder to
this circle and to the second walk. -/
def grow : SimpleGraph (Grown l l') :=
  cylinder (fine G (firstWalk l l')) (leftWalk l l') (rightWalk l l')

theorem firstWalk_step (i : ZMod (size l l')) :
    Close G (firstWalk l l' i) (firstWalk l l' (i + 1)) :=
  wrap_step (l.closes (len_le_size l l')) l.step i

theorem leftWalk_step (i : ZMod (2 * size l l')) :
    Close (fine G (firstWalk l l')) (leftWalk l l' i) (leftWalk l l' (i + 1)) :=
  wrap_step copyAt_closes copyAt_step i

theorem rightWalk_step (i : ZMod (2 * size l l')) :
    Close (fine G (firstWalk l l')) (rightWalk l l' i) (rightWalk l l' (i + 1)) :=
  close_inl.2 (close_inl.2 (wrap_step (l'.closes (len_le_two_size l l')) l'.step i))

theorem walks_disjoint (i j : ZMod (2 * size l l')) : leftWalk l l' i ≠ rightWalk l l' j :=
  copyAt_ne _ _

/-- The group elements on the graph with the hung circle. -/
def hungVoltage : Voltage (fine G (firstWalk l l')) Γ :=
  γ.pull (fineBack_simplicial (firstWalk_step l l'))

theorem around_left : (hungVoltage l l').around (leftWalk l l') = a :=
  (around_copy γ (firstWalk_step l l')).trans (l.around (len_le_size l l'))

theorem around_right : (hungVoltage l l').around (rightWalk l l') = b :=
  l'.around (len_le_two_size l l')

variable (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a))

/-- **The group elements after one step**, in the group with one more letter. -/
def growVoltage : Voltage (grow l l') (Letter hb ha) :=
  attachVoltage (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l') (walks_disjoint l l')
    (around_left l l') (around_right l l') hb ha

/-- An old vertex. -/
def growOld (v : V) : Grown l l' := old (Sum.inl (Sum.inl v))

theorem growOld_injective : Function.Injective (growOld l l') := fun _ _ h ↦
  Sum.inl.inj (Sum.inl.inj (old_injective h))

include hb ha in
/-- **The old graph is a full subgraph.** -/
theorem grow_adj {v w : V} : (grow l l').Adj (growOld l l' v) (growOld l l' w) ↔ G.Adj v w := by
  have h := (attachSeam (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l')
    (walks_disjoint l l') (around_left l l') (around_right l l') hb ha).adj_iff
    (u := growOld l l' v) (v := growOld l l' w)
  refine h.trans ⟨?_, fun k ↦ Or.inl ?_⟩
  · rintro (k | k | k)
    · exact hang_inl_inl.1 (hang_inl_inl.1 (hang_inl_inl.1 (hang_inl_inl.1 (hang_inl_inl.1
        (hang_inl_inl.1 k)))))
    · exact absurd (seam_left k) (old_not_cSide _)
    · exact absurd (seam_left k) (old_not_cSide _)
  · exact hang_inl_inl.2 (hang_inl_inl.2 (hang_inl_inl.2 (hang_inl_inl.2 (hang_inl_inl.2
      (hang_inl_inl.2 k)))))

/-- **On the old graph the elements are the old ones.** -/
theorem grow_old (v w : V) : (growVoltage l l' hb ha).g (growOld l l' v) (growOld l l' w) =
    HNNExtension.of (γ.g v w) :=
  (attachSeam (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l')
    (walks_disjoint l l') (around_left l l') (around_right l l') hb ha).val_other
      (fun k ↦ old_not_cSide _ (seam_left k)) (fun k ↦ old_not_cSide _ (seam_left k))

/-! ### The lap of the new letter -/

theorem firstWalk_zero : firstWalk l l' 0 = v₀ := by
  unfold firstWalk wrap
  rw [ZMod.val_zero, l.start]

theorem leftWalk_zero : leftWalk l l' 0 = Sum.inr 0 := by
  unfold leftWalk wrap
  rw [ZMod.val_zero, copyAt_zero]

theorem rightWalk_zero : rightWalk l l' 0 = Sum.inl (Sum.inl v₀) := by
  unfold rightWalk wrap
  rw [ZMod.val_zero, l'.start]

/-- **The new letter is the element of a lap at the old base vertex**: up to the hung circle, up to
the cylinder, through the seam, and down on the other side. -/
def letterLap : Lap (growVoltage l l' hb ha) (growOld l l' v₀) (HNNExtension.t : Letter hb ha) := by
  let s := attachSeam (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l')
    (walks_disjoint l l') (around_left l l') (around_right l l') hb ha
  have k₁ : (grow l l').Adj (growOld l l' v₀) (old (leftWalk l l' 0)) := by
    rw [leftWalk_zero]
    exact s.adj_iff.2 (Or.inl (hang_inl_inl.2 (hang_inl_inl.2 (hang_inl_inl.2 (hang_inl_inl.2
      (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inl
        (congrArg Sum.inl (firstWalk_zero l l').symm)))))))))
  have k₂ : (grow l l').Adj (old (leftWalk l l' 0)) (c₀ 0) :=
    s.adj_iff.2 (Or.inl (hang_inl_inl.2 (hang_inl_inl.2
      (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inl rfl))))))
  have k₃ : seamRel (c₀ 0 : Grown l l') (m₀ 0) := ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have k₄ : (grow l l').Adj (m₀ 0) (growOld l l' v₀) :=
    s.adj_iff.2 (Or.inl (hang_inr_inl.2 (Or.inl
      (congrArg (fun x ↦ Sum.inl (Sum.inl (Sum.inl x))) (rightWalk_zero l l').symm))))
  have e₁ : (growVoltage l l' hb ha).g (growOld l l' v₀) (old (leftWalk l l' 0)) = 1 := by
    refine (s.val_other (fun k ↦ old_not_cSide _ (seam_left k))
      fun k ↦ old_not_cSide _ (seam_left k)).trans ?_
    change (HNNExtension.of (γ.g v₀ (fineBack (firstWalk l l') (leftWalk l l' 0))) :
      Letter hb ha) = 1
    rw [leftWalk_zero]
    change (HNNExtension.of (γ.g v₀ (firstWalk l l' 0)) : Letter hb ha) = 1
    rw [firstWalk_zero, γ.self, map_one]
  have e₂ : (growVoltage l l' hb ha).g (old (leftWalk l l' 0)) (c₀ 0) = 1 := by
    refine (s.val_other (fun k ↦ old_not_cSide _ (seam_left k))
      fun k ↦ old_not_mSide _ (seam_right k)).trans ?_
    change (HNNExtension.of ((hungVoltage l l').g (leftWalk l l' 0) (leftWalk l l' 0)) :
      Letter hb ha) = 1
    rw [(hungVoltage l l').self, map_one]
  have e₃ : (growVoltage l l' hb ha).g (c₀ 0) (m₀ 0) = HNNExtension.t :=
    attachSeam_first (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l')
      (walks_disjoint l l') (around_left l l') (around_right l l') hb ha
  have e₄ : (growVoltage l l' hb ha).g (m₀ 0) (growOld l l' v₀) = 1 := by
    refine (s.val_other (fun k ↦ old_not_mSide _ (seam_right k))
      fun k ↦ old_not_cSide _ (seam_left k)).trans ?_
    change (HNNExtension.of ((hungVoltage l l').g (rightWalk l l' 0) (Sum.inl (Sum.inl v₀))) :
      Letter hb ha) = 1
    rw [rightWalk_zero, (hungVoltage l l').self, map_one]
  exact (Lap.square (growVoltage l l' hb ha) (Or.inr k₁) (Or.inr k₂)
    (Or.inr (s.adj_iff.2 (Or.inr (Or.inl k₃)))) (Or.inr k₄)).cast
      (by rw [e₁, e₂, e₃, e₄, one_mul, one_mul, mul_one])

/-- An old lap, seen after one step. -/
def oldLap {c : Γ} (k : Lap γ v₀ c) :
    Lap (growVoltage l l' hb ha) (growOld l l' v₀) (HNNExtension.of c : Letter hb ha) :=
  k.map (growOld l l') HNNExtension.of
    (fun _ _ h ↦ h.imp (congrArg _) (grow_adj l l' hb ha).2) (grow_old l l' hb ha)

end Grow

end

end AsphericalHopfQuestion.Aspherical

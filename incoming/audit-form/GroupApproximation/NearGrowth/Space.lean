import GroupApproximation.NearGrowth.Choices
import GroupApproximation.NearGrowth.Group

/-!
# A near action of Grigorchuk's group on a tree of tiles

The *tile* of size `n` is the set of words of length `n` in `0` and `1`. We write such a word as an
infinite sequence that is constant `1` (`true`) from index `n` on. Grigorchuk's group acts on the
words, except that `b`, `c`, `d` do not yet act on two of them, `1 ... 1` (here: `top`) and
`1 ... 1 0` (here: `cut n top`). These are the two *open ends* of the tile.

Take a tree in which each edge `e` has three children, `0 :: e`, `1 :: e`, `2 :: e`, and put a tile
of size `ν j` on each edge of depth `j`. At the lower end of `e` four open ends meet: the second
end of `e` and the first ends of its three children. There `b`, `c`, `d` act as the three elements
of order two of a Klein four-group. The upper end of the root is fixed by `b`, `c`, `d`. This gives
four honest permutations of the set `Space ν` of all points (`sigma`).

A relation of Grigorchuk's group fails only near short tiles (`run_eq_self`). For a point far from
all open ends, the word acts as it acts on sequences. Near a node we compare with three places in
the orbit of `1 1 1 ...`: in the sequences `w 1 ... 1 0 y 1 1 ...`, where the first `0` after `w` is
at an index that is `0`, `1` or `2` modulo `3`, two of the letters `b`, `c`, `d` change `y` and the
third one does not. The three places together separate the four open ends.

If `ν` tends to infinity, then each relation fails at finitely many points only. So we get a near
action of Grigorchuk's group (`exists_nearAction`).
-/

open Filter

namespace NearGrowth

open Letter (act perm eval eval_nil eval_cons act_act_apply)

theorem false_ne_true {p : Prop} (h : false = true) : p := by cases h

/-! ## The action of the generators in terms of the first zero -/

/-- The first `0` of the sequence `x` is at the index `k`. -/
def FirstZero (k : ℕ) (x : ℕ → Bool) : Prop := (∀ i < k, x i = true) ∧ x k = false

/-- The letter `s = b`, `c`, `d` acts trivially on the sequences whose first `0` is at an index
that is `kind s` modulo `3`. (For `a` the value is not used.) -/
def kind : Letter → Fin 3
  | .a => 0
  | .b => 2
  | .c => 1
  | .d => 0

theorem act_a_apply (x : ℕ → Bool) (i : ℕ) : act .a x i = if i = 0 then !x i else x i := by
  cases i <;> simp [act]

/-- The letters `b`, `c`, `d` change at most the term after the first `0`. -/
theorem act_of_firstZero (k : ℕ) : ∀ (s : Letter) (x : ℕ → Bool), s ≠ .a → FirstZero k x →
    ∀ i, act s x i = if i = k + 1 ∧ k % 3 ≠ (kind s : ℕ) then !x i else x i := by
  have kb : ((kind .b : Fin 3) : ℕ) = 2 := rfl
  have kc : ((kind .c : Fin 3) : ℕ) = 1 := rfl
  have kd : ((kind .d : Fin 3) : ℕ) = 0 := rfl
  induction k with
  | zero =>
    intro s x hs hx i
    have h0 : x 0 = false := hx.2
    cases s with
    | a => exact absurd rfl hs
    | b => rcases i with _ | _ | i <;> simp [act, h0, kb]
    | c => rcases i with _ | _ | i <;> simp [act, h0, kc]
    | d => rcases i with _ | _ | i <;> simp [act, h0, kd]
  | succ k ih =>
    intro s x hs hx i
    have h0 : x 0 = true := hx.1 0 (Nat.succ_pos k)
    have ht : FirstZero k fun j ↦ x (j + 1) :=
      ⟨fun j hj ↦ hx.1 (j + 1) (Nat.succ_lt_succ hj), hx.2⟩
    cases i with
    | zero =>
      rw [if_neg (by omega)]
      cases s with
      | a => exact absurd rfl hs
      | b => rfl
      | c => rfl
      | d => rfl
    | succ i =>
      cases s with
      | a => exact absurd rfl hs
      | b =>
        have h1 : act .b x (i + 1) = act .c (fun j ↦ x (j + 1)) i := by simp [act, h0]
        rw [h1, ih .c _ (by decide) ht i, kb, kc]
        exact if_congr (by omega) rfl rfl
      | c =>
        have h1 : act .c x (i + 1) = act .d (fun j ↦ x (j + 1)) i := by simp [act, h0]
        rw [h1, ih .d _ (by decide) ht i, kc, kd]
        exact if_congr (by omega) rfl rfl
      | d =>
        have h1 : act .d x (i + 1) = act .b (fun j ↦ x (j + 1)) i := by simp [act, h0]
        rw [h1, ih .b _ (by decide) ht i, kd, kb]
        exact if_congr (by omega) rfl rfl

theorem firstZero_act {k : ℕ} {s : Letter} {x : ℕ → Bool} (hs : s ≠ .a) (hx : FirstZero k x) :
    FirstZero k (act s x) := by
  constructor
  · intro i hi
    rw [act_of_firstZero k s x hs hx, if_neg (by omega)]
    exact hx.1 i hi
  · rw [act_of_firstZero k s x hs hx, if_neg (by omega)]
    exact hx.2

/-! ## The two open ends of a tile -/

/-- The sequence `1 1 1 ...`. -/
def top : ℕ → Bool := fun _ ↦ true

/-- The sequence `w` with a `0` as its `n`-th term, that is, at the index `n - 1`. -/
def cut (n : ℕ) (w : ℕ → Bool) (i : ℕ) : Bool := if i + 1 = n then false else w i

theorem cut_of_eq {n i : ℕ} (h : i + 1 = n) (w : ℕ → Bool) : cut n w i = false := if_pos h

theorem cut_of_ne {n i : ℕ} (h : i + 1 ≠ n) (w : ℕ → Bool) : cut n w i = w i := if_neg h

theorem cut_ne_top {n : ℕ} (hn : 1 ≤ n) (w : ℕ → Bool) : cut n w ≠ top := fun h ↦
  false_ne_true ((cut_of_eq (Nat.sub_add_cancel hn) w).symm.trans (congrFun h (n - 1)))

theorem FirstZero.ne_top {k : ℕ} {x : ℕ → Bool} (h : FirstZero k x) : x ≠ top := fun e ↦
  false_ne_true (h.2.symm.trans (congrFun e k))

theorem FirstZero.ne_cut {k n : ℕ} {x : ℕ → Bool} (h : FirstZero k x) (hk : k + 1 ≠ n) :
    x ≠ cut n top := fun e ↦
  false_ne_true (h.2.symm.trans ((congrFun e k).trans (cut_of_ne hk top)))

theorem exists_firstZero {x : ℕ → Bool} (h : x ≠ top) : ∃ k, FirstZero k x := by
  have h1 : ∃ k, x k = false := by
    by_contra hc
    refine h (funext fun k ↦ ?_)
    cases hk : x k with
    | false => exact absurd ⟨k, hk⟩ hc
    | true => rfl
  refine ⟨Nat.find h1, fun i hi ↦ ?_, Nat.find_spec h1⟩
  cases hk : x i with
  | false => exact absurd hk (Nat.find_min h1 hi)
  | true => rfl

/-! ## The points and the action of the four letters -/

/-- For `v ≠ t` this is the third element of `{0, 1, 2}`. -/
def third (v t : Fin 3) : Fin 3 := -(v + t)

theorem third_spec : ∀ v t : Fin 3, v ≠ t → third v t ≠ t ∧ third (third v t) t = v := by
  decide

/-- An edge of the tree together with a sequence. -/
abbrev Pt := List (Fin 3) × (ℕ → Bool)

variable {ν : ℕ → ℕ}

open Classical in
/-- The action of the letters. The letter `a` acts on the sequence. The letters `b`, `c`, `d` act on
the sequence, except at the two open ends of a tile. -/
noncomputable def step (ν : ℕ → ℕ) (s : Letter) (p : Pt) : Pt :=
  if s = .a then (p.1, act .a p.2)
  else if p.2 = top then
    match p.1 with
    | [] => p
    | v :: e => if v = kind s then (e, cut (ν e.length) top) else (third v (kind s) :: e, top)
  else if p.2 = cut (ν p.1.length) top then (kind s :: p.1, top)
  else (p.1, act s p.2)

theorem step_a (p : Pt) : step ν .a p = (p.1, act .a p.2) := if_pos rfl

theorem step_root {s : Letter} (hs : s ≠ .a) : step ν s ([], top) = ([], top) := by
  simp [step, hs]

theorem step_top {s : Letter} (hs : s ≠ .a) (v : Fin 3) (e : List (Fin 3)) :
    step ν s (v :: e, top) =
      if v = kind s then (e, cut (ν e.length) top) else (third v (kind s) :: e, top) := by
  simp [step, hs]

theorem step_cut {s : Letter} (hs : s ≠ .a) {e : List (Fin 3)} (hn : 1 ≤ ν e.length) :
    step ν s (e, cut (ν e.length) top) = (kind s :: e, top) := by
  simp [step, hs, cut_ne_top hn]

theorem step_inner {s : Letter} (hs : s ≠ .a) {e : List (Fin 3)} {z : ℕ → Bool} (h1 : z ≠ top)
    (h2 : z ≠ cut (ν e.length) top) : step ν s (e, z) = (e, act s z) := by
  simp [step, hs, h1, h2]

/-- The sequence is a word of the tile that belongs to the edge: from the index `ν j` on it is
constant `1`, where `j` is the depth of the edge. -/
def Good (ν : ℕ → ℕ) (p : Pt) : Prop := ∀ i, ν p.1.length ≤ i → p.2 i = true

theorem inner_firstZero {e : List (Fin 3)} {z : ℕ → Bool} (hp : Good ν (e, z)) (h1 : z ≠ top)
    (h2 : z ≠ cut (ν e.length) top) : ∃ k, FirstZero k z ∧ k + 1 < ν e.length := by
  obtain ⟨k, hk⟩ := exists_firstZero h1
  have h3 : k < ν e.length := by
    by_contra h
    exact false_ne_true (hk.2.symm.trans (hp k (not_lt.1 h)))
  refine ⟨k, hk, lt_of_le_of_ne h3 fun h4 ↦ h2 (funext fun i ↦ ?_)⟩
  rcases lt_trichotomy i k with hi | rfl | hi
  · rw [cut_of_ne (by omega)]
    exact hk.1 i hi
  · rw [cut_of_eq h4]
    exact hk.2
  · rw [cut_of_ne (by omega)]
    exact hp i (by change ν e.length ≤ i; omega)

theorem step_good (hν : ∀ j, 1 ≤ ν j) (s : Letter) {p : Pt} (hp : Good ν p) :
    Good ν (step ν s p) := by
  obtain ⟨e, z⟩ := p
  have hn := hν e.length
  by_cases hs : s = .a
  · subst hs
    rw [step_a]
    intro i hi
    have hi' : ν e.length ≤ i := hi
    change act .a z i = true
    rw [act_a_apply, if_neg (by omega)]
    exact hp i hi
  by_cases h1 : z = top
  · subst h1
    cases e with
    | nil =>
      rw [step_root hs]
      exact hp
    | cons v e =>
      rw [step_top hs]
      split_ifs
      · intro i hi
        have hi' : ν e.length ≤ i := hi
        exact cut_of_ne (by omega) top
      · exact fun _ _ ↦ rfl
  by_cases h2 : z = cut (ν e.length) top
  · rw [h2, step_cut hs hn]
    exact fun _ _ ↦ rfl
  · obtain ⟨k, hk, hkn⟩ := inner_firstZero hp h1 h2
    rw [step_inner hs h1 h2]
    intro i hi
    have hi' : ν e.length ≤ i := hi
    change act s z i = true
    rw [act_of_firstZero k s z hs hk, if_neg (by omega)]
    exact hp i hi

theorem step_step (hν : ∀ j, 1 ≤ ν j) (s : Letter) {p : Pt} (hp : Good ν p) :
    step ν s (step ν s p) = p := by
  obtain ⟨e, z⟩ := p
  have hn := hν e.length
  by_cases hs : s = .a
  · subst hs
    rw [step_a, step_a]
    exact Prod.ext rfl (act_act_apply .a z)
  by_cases h1 : z = top
  · subst h1
    cases e with
    | nil => rw [step_root hs, step_root hs]
    | cons v e =>
      by_cases hv : v = kind s
      · rw [step_top hs, if_pos hv, step_cut hs (hν e.length), hv]
      · obtain ⟨h3, h4⟩ := third_spec v (kind s) hv
        rw [step_top hs, if_neg hv, step_top hs, if_neg h3, h4]
  by_cases h2 : z = cut (ν e.length) top
  · rw [h2, step_cut hs hn, step_top hs, if_pos rfl]
  · obtain ⟨k, hk, hkn⟩ := inner_firstZero hp h1 h2
    have hk' := firstZero_act hs hk
    rw [step_inner hs h1 h2, step_inner hs hk'.ne_top (hk'.ne_cut (by omega)), act_act_apply]

/-- The set on which the near action lives: the edges of the tree, each with a word of its tile. -/
abbrev Space (ν : ℕ → ℕ) := {p : Pt // Good ν p}

/-- The four letters as permutations of `Space ν`. -/
noncomputable def sigma (hν : ∀ j, 1 ≤ ν j) (s : Letter) : Equiv.Perm (Space ν) :=
  Function.Involutive.toPerm (fun p ↦ ⟨step ν s p.1, step_good hν s p.2⟩)
    fun p ↦ Subtype.ext (step_step hν s p.2)

@[simp] theorem sigma_apply (hν : ∀ j, 1 ≤ ν j) (s : Letter) (p : Space ν) :
    (sigma hν s p).1 = step ν s p.1 := rfl

theorem sigma_mul_self (hν : ∀ j, 1 ≤ ν j) (s : Letter) : sigma hν s * sigma hν s = 1 :=
  Equiv.ext fun p ↦ Subtype.ext (step_step hν s p.2)

/-- The action of a word. The last letter acts first. -/
noncomputable def run (ν : ℕ → ℕ) (u : List Letter) (p : Pt) : Pt := u.foldr (step ν) p

@[simp] theorem run_cons (s : Letter) (u : List Letter) (p : Pt) :
    run ν (s :: u) p = step ν s (run ν u p) := rfl

theorem prod_sigma_apply (hν : ∀ j, 1 ≤ ν j) (u : List Letter) (p : Space ν) :
    ((u.map (sigma hν)).prod p).1 = run ν u p.1 := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, sigma_apply, ih, run_cons]

/-! ## Points far from the open ends -/

/-- The word `z` of length `n` has a `0` at an index that is at least `r`, not counting the last
term. Then one needs more than `r` letters to come from `z` to an open end. -/
def Far (n r : ℕ) (z : ℕ → Bool) : Prop := ∃ i, r ≤ i ∧ i + 1 < n ∧ z i = false

theorem Far.ne_top {n r : ℕ} {z : ℕ → Bool} (h : Far n r z) : z ≠ top := by
  obtain ⟨i, -, -, h⟩ := h
  exact fun e ↦ false_ne_true (h.symm.trans (congrFun e i))

theorem Far.ne_cut {n r : ℕ} {z : ℕ → Bool} (h : Far n r z) : z ≠ cut n top := by
  obtain ⟨i, -, hi, h⟩ := h
  exact fun e ↦
    false_ne_true (h.symm.trans ((congrFun e i).trans (cut_of_ne (by omega) top)))

theorem Far.next {n r : ℕ} {z : ℕ → Bool} (h : Far n (r + 1) z) (s : Letter) :
    Far n r (act s z) := by
  by_cases hs : s = .a
  · obtain ⟨i, h1, h2, h3⟩ := h
    refine ⟨i, by omega, h2, ?_⟩
    rw [hs, act_a_apply, if_neg (by omega)]
    exact h3
  · obtain ⟨k, hk⟩ := exists_firstZero h.ne_top
    obtain ⟨i, h1, h2, h3⟩ := h
    by_cases hi : i = k + 1 ∧ k % 3 ≠ (kind s : ℕ)
    · exact ⟨k, by omega, by omega, (firstZero_act hs hk).2⟩
    · refine ⟨i, by omega, h2, ?_⟩
      rw [act_of_firstZero k s z hs hk, if_neg hi]
      exact h3

/-- Far from the open ends a word acts as it acts on sequences. -/
theorem run_far (e : List (Fin 3)) (u : List Letter) : ∀ (r : ℕ) (z : ℕ → Bool),
    Far (ν e.length) (r + u.length) z →
      run ν u (e, z) = (e, eval u z) ∧ Far (ν e.length) r (eval u z) := by
  induction u with
  | nil => exact fun r z h ↦ ⟨rfl, h⟩
  | cons s u ih =>
    intro r z h
    have h' : Far (ν e.length) (r + 1 + u.length) z := by
      have e1 : r + (s :: u).length = r + 1 + u.length := by
        rw [List.length_cons]
        omega
      rwa [e1] at h
    obtain ⟨h1, h2⟩ := ih (r + 1) z h'
    have h3 : eval (s :: u) z = act s (eval u z) := by
      rw [eval_cons, Equiv.Perm.mul_apply, Letter.perm_apply]
    rw [run_cons, h1, h3]
    refine ⟨?_, h2.next s⟩
    by_cases hs : s = .a
    · subst hs
      exact step_a _
    · exact step_inner hs h2.ne_top h2.ne_cut

/-! ## Points near a node -/

/-- The points near the lower end of the edge `e`. The four open ends are numbered by
`Option (Fin 3)`: `none` stands for the second end of `e`, and `some v` for the first end of
`v :: e`. The sequence `w` gives the position in the tile, counted from the open end. -/
def nearNode (ν : ℕ → ℕ) (e : List (Fin 3)) : Option (Fin 3) → (ℕ → Bool) → Pt
  | none, w => (e, cut (ν e.length) w)
  | some v, w => (v :: e, w)

/-- The Klein four-group acts on the four open ends at a node. -/
def mult (t : Fin 3) : Option (Fin 3) → Option (Fin 3)
  | none => some t
  | some v => if v = t then none else some (third v t)

/-- The homomorphism from the Klein four-group to `ℤ/2` that is trivial on `j`. -/
def sign (j : Fin 3) : Option (Fin 3) → Bool
  | none => false
  | some v => decide (v ≠ j)

theorem sign_mult : ∀ (j t : Fin 3) (o : Option (Fin 3)),
    sign j (mult t o) = if j = t then sign j o else !sign j o := by
  decide

theorem sign_ext : ∀ o o' : Option (Fin 3), (∀ j, sign j o = sign j o') → o = o' := by
  decide

/-- The sequence number `j` that is compared with a point near a node: the sequence `w`,
with `0 y` from the index `3 m + j` on, where `y` depends on the open end. -/
def model (m : ℕ) (j : Fin 3) (o : Option (Fin 3)) (w : ℕ → Bool) (i : ℕ) : Bool :=
  if i = 3 * m + j then false else if i = 3 * m + j + 1 then sign j o else w i

theorem firstZero_model_top {m : ℕ} (j : Fin 3) (o : Option (Fin 3)) :
    FirstZero (3 * m + j) (model m j o top) := by
  refine ⟨fun i hi ↦ ?_, if_pos rfl⟩
  rw [model, if_neg (by omega), if_neg (by omega)]
  rfl

theorem firstZero_model {m k : ℕ} (hk : k < m) (j : Fin 3) (o : Option (Fin 3)) {w : ℕ → Bool}
    (hw : FirstZero k w) : FirstZero k (model m j o w) := by
  constructor
  · intro i hi
    rw [model, if_neg (by omega), if_neg (by omega)]
    exact hw.1 i hi
  · rw [model, if_neg (by omega), if_neg (by omega)]
    exact hw.2

/-- Near a node, where the tiles are long, each letter acts as on the three sequences. -/
theorem local_step {e : List (Fin 3)} {m r : ℕ} (h1 : m < ν e.length) (h2 : m < ν (e.length + 1))
    (s : Letter) (o : Option (Fin 3)) (w : ℕ → Bool) (hw : ∀ i, r ≤ i → w i = true)
    (hr : r + 1 ≤ m) :
    ∃ o' w', (∀ i, r + 1 ≤ i → w' i = true) ∧
      step ν s (nearNode ν e o w) = nearNode ν e o' w' ∧
      ∀ j, act s (model m j o w) = model m j o' w' := by
  by_cases hs : s = .a
  · subst hs
    refine ⟨o, act .a w, fun i hi ↦ ?_, ?_, fun j ↦ funext fun i ↦ ?_⟩
    · rw [act_a_apply, if_neg (by omega)]
      exact hw i (by omega)
    · rw [step_a]
      cases o with
      | some v => rfl
      | none =>
        refine Prod.ext rfl (funext fun i ↦ ?_)
        change act .a (cut (ν e.length) w) i = cut (ν e.length) (act .a w) i
        rw [act_a_apply, cut, cut, act_a_apply]
        split_ifs <;> first | rfl | omega
    · rw [act_a_apply, model, model, act_a_apply]
      split_ifs <;> first | rfl | omega
  by_cases hw' : w = top
  · subst hw'
    refine ⟨mult (kind s) o, top, fun _ _ ↦ rfl, ?_, fun j ↦ funext fun i ↦ ?_⟩
    · cases o with
      | none => exact step_cut hs (by omega)
      | some v =>
        have h3 : step ν s (nearNode ν e (some v) top) =
            if v = kind s then (e, cut (ν e.length) top) else (third v (kind s) :: e, top) :=
          step_top hs v e
        rw [h3]
        by_cases hv : v = kind s
        · have h4 : mult (kind s) (some v) = none := if_pos hv
          rw [if_pos hv, h4]
          rfl
        · have h4 : mult (kind s) (some v) = some (third v (kind s)) := if_neg hv
          rw [if_neg hv, h4]
          rfl
    · have hj : (3 * m + (j : ℕ)) % 3 = j := by
        have := j.isLt
        omega
      rw [act_of_firstZero _ s _ hs (firstZero_model_top j o), hj, model, model, sign_mult]
      by_cases hjs : j = kind s
      · rw [if_pos hjs, if_neg (by rw [hjs]; exact fun h ↦ h.2 rfl)]
      · have hjs' : (j : ℕ) ≠ (kind s : ℕ) := fun h ↦ hjs (Fin.ext h)
        rw [if_neg hjs]
        split_ifs <;> first | rfl | omega
  · obtain ⟨k, hk⟩ := exists_firstZero hw'
    have hkr : k < r := by
      by_contra h
      exact false_ne_true (hk.2.symm.trans (hw k (not_lt.1 h)))
    refine ⟨o, act s w, fun i hi ↦ ?_, ?_, fun j ↦ funext fun i ↦ ?_⟩
    · rw [act_of_firstZero k s w hs hk, if_neg (by omega)]
      exact hw i (by omega)
    · cases o with
      | some v =>
        refine step_inner hs hw' (hk.ne_cut ?_)
        change k + 1 ≠ ν (e.length + 1)
        omega
      | none =>
        have hz : FirstZero k (cut (ν e.length) w) := by
          constructor
          · intro i hi
            rw [cut_of_ne (by omega)]
            exact hk.1 i hi
          · rw [cut_of_ne (by omega)]
            exact hk.2
        have h3 : step ν s (nearNode ν e none w) = (e, act s (cut (ν e.length) w)) :=
          step_inner hs hz.ne_top (hz.ne_cut (by omega))
        rw [h3]
        refine Prod.ext rfl (funext fun i ↦ ?_)
        change act s (cut (ν e.length) w) i = cut (ν e.length) (act s w) i
        rw [act_of_firstZero k s _ hs hz, cut, cut, act_of_firstZero k s w hs hk]
        split_ifs <;> first | rfl | omega
    · rw [act_of_firstZero k s _ hs (firstZero_model (by omega) j o hk), model, model,
        act_of_firstZero k s w hs hk]
      split_ifs <;> first | rfl | omega

theorem local_run {e : List (Fin 3)} {m : ℕ} (h1 : m < ν e.length) (h2 : m < ν (e.length + 1))
    (u : List Letter) : ∀ (r : ℕ) (o : Option (Fin 3)) (w : ℕ → Bool),
    (∀ i, r ≤ i → w i = true) → r + u.length ≤ m →
      ∃ o' w', (∀ i, r + u.length ≤ i → w' i = true) ∧
        run ν u (nearNode ν e o w) = nearNode ν e o' w' ∧
        ∀ j, eval u (model m j o w) = model m j o' w' := by
  induction u with
  | nil => exact fun r o w hw _ ↦ ⟨o, w, hw, rfl, fun _ ↦ rfl⟩
  | cons s u ih =>
    intro r o w hw hr
    rw [List.length_cons] at hr
    obtain ⟨o₁, w₁, k1, k2, k3⟩ := ih r o w hw (by omega)
    obtain ⟨o', w', l1, l2, l3⟩ := local_step h1 h2 s o₁ w₁ k1 (by omega)
    refine ⟨o', w', fun i hi ↦ l1 i (by rw [List.length_cons] at hi; omega), ?_, fun j ↦ ?_⟩
    · rw [run_cons, k2, l2]
    · rw [eval_cons, Equiv.Perm.mul_apply, k3]
      exact l3 j

/-- A word that is trivial in Grigorchuk's group acts trivially near a node where the tiles are
long. -/
theorem run_nearNode {e : List (Fin 3)} {u : List Letter} (hu : eval u = 1)
    (h1 : 2 * u.length < ν e.length) (h2 : 2 * u.length < ν (e.length + 1))
    (o : Option (Fin 3)) (w : ℕ → Bool) (hw : ∀ i, u.length ≤ i → w i = true) :
    run ν u (nearNode ν e o w) = nearNode ν e o w := by
  obtain ⟨o', w', k1, k2, k3⟩ := local_run h1 h2 u u.length o w hw (by omega)
  have k4 : ∀ j, model (2 * u.length) j o w = model (2 * u.length) j o' w' := by
    intro j
    have k5 := k3 j
    rw [hu] at k5
    exact k5
  have ho : o = o' := by
    refine sign_ext o o' fun j ↦ ?_
    have h := congrFun (k4 j) (3 * (2 * u.length) + j + 1)
    rwa [model, model, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl] at h
  have hw' : w = w' := by
    funext i
    by_cases hi : i < 2 * u.length
    · have h := congrFun (k4 0) i
      rwa [model, model, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)] at h
    · rw [hw i (by omega), k1 i (by omega)]
  rw [k2, ← ho, ← hw']

/-! ## Each relation fails at finitely many points only -/

/-- A word that is trivial in Grigorchuk's group acts trivially at all points of depth more than
`D`, if the tiles from depth `D` on are longer than twice the length of the word. -/
theorem run_eq_self {u : List Letter} (hu : eval u = 1) {D : ℕ}
    (hD : ∀ j, D ≤ j → 2 * u.length < ν j) {p : Pt} (hp : Good ν p) (hpD : D < p.1.length) :
    run ν u p = p := by
  obtain ⟨e, z⟩ := p
  have hpD' : D < e.length := hpD
  have hn := hD e.length hpD'.le
  by_cases hf : Far (ν e.length) u.length z
  · have h := (run_far e u 0 z (by rwa [Nat.zero_add])).1
    have h' : eval u z = z := congrFun (congrArg (fun g : Equiv.Perm (ℕ → Bool) ↦ ⇑g) hu) z
    rw [h, h']
  have hz : ∀ i, u.length ≤ i → i + 1 ≠ ν e.length → z i = true := by
    intro i hi hi'
    by_cases h : i + 1 < ν e.length
    · cases hzi : z i with
      | false => exact absurd ⟨i, hi, h, hzi⟩ hf
      | true => rfl
    · exact hp i (by change ν e.length ≤ i; omega)
  cases hq : z (ν e.length - 1) with
  | false =>
    have h : (e, z) = nearNode ν e none fun i ↦ if i + 1 = ν e.length then true else z i := by
      refine Prod.ext rfl (funext fun i ↦ ?_)
      change z i = cut (ν e.length) (fun i ↦ if i + 1 = ν e.length then true else z i) i
      by_cases hi : i + 1 = ν e.length
      · rw [cut_of_eq hi, ← hq, ← hi, Nat.add_sub_cancel]
      · rw [cut_of_ne hi, if_neg hi]
    rw [h]
    refine run_nearNode hu hn (hD _ (by omega)) none _ fun i hi ↦ ?_
    by_cases hi' : i + 1 = ν e.length
    · exact if_pos hi'
    · exact (if_neg hi').trans (hz i hi hi')
  | true =>
    cases e with
    | nil => exact absurd hpD' (Nat.not_lt_zero D)
    | cons v e =>
      rw [List.length_cons] at hpD'
      refine run_nearNode (e := e) hu (hD _ (by omega)) hn (some v) z fun i hi ↦ ?_
      by_cases hi' : i + 1 = ν (v :: e).length
      · rw [← hq, ← hi', Nat.add_sub_cancel]
      · exact hz i hi hi'

theorem finite_tail (B : ℕ) : {z : ℕ → Bool | ∀ i, B ≤ i → z i = true}.Finite := by
  refine (Set.finite_range fun (f : Fin B → Bool) (i : ℕ) ↦
    if h : i < B then f ⟨i, h⟩ else true).subset fun z hz ↦ ?_
  refine ⟨fun i ↦ z i, funext fun i ↦ ?_⟩
  by_cases h : i < B
  · exact dif_pos h
  · exact (dif_neg h).trans (hz i (not_lt.1 h)).symm

/-- If the lengths of the tiles tend to infinity, then a word that is trivial in Grigorchuk's group
moves only finitely many points. -/
theorem finite_moved (hν : ∀ j, 1 ≤ ν j) (hmono : Monotone ν) (hlim : Tendsto ν atTop atTop)
    {u : List Letter} (hu : eval u = 1) :
    {p : Space ν | (u.map (sigma hν)).prod p ≠ p}.Finite := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (2 * u.length))
  have h1 : ({e : List (Fin 3) | e.length ≤ D} ×ˢ
      {z : ℕ → Bool | ∀ i, ν D ≤ i → z i = true} : Set Pt).Finite :=
    (List.finite_length_le (Fin 3) D).prod (finite_tail (ν D))
  refine (Set.Finite.preimage Subtype.val_injective.injOn h1).subset fun p hp ↦ ?_
  have hp' : (u.map (sigma hν)).prod p ≠ p := hp
  have h2 : p.1.1.length ≤ D := by
    by_contra h
    refine hp' (Subtype.ext ?_)
    rw [prod_sigma_apply]
    exact run_eq_self hu hD p.2 (not_le.1 h)
  exact ⟨h2, fun i hi ↦ p.2 i ((hmono h2).trans hi)⟩

/-! ## The near action -/

/-- The four generators as elements of Grigorchuk's group. -/
def gen (s : Letter) : grigorchukGroup := ⟨perm s, Subgroup.subset_closure ⟨s, rfl⟩⟩

/-- If the lengths of the tiles tend to infinity, then the four permutations `sigma` give a near
action of Grigorchuk's group. -/
theorem exists_nearAction (hν : ∀ j, 1 ≤ ν j) (hmono : Monotone ν)
    (hlim : Tendsto ν atTop atTop) :
    ∃ α : NearAction grigorchukGroup (Space ν), ∀ s, α (gen s) = ofPermHom _ (sigma hν s) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : FreeGroup Letter →* grigorchukGroup, ∀ s, φ (.of s) = gen s :=
    ⟨FreeGroup.lift gen, fun _ ↦ FreeGroup.lift_apply_of⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FreeGroup Letter →* Equiv.Perm (Space ν), ∀ s, ψ (.of s) = sigma hν s :=
    ⟨FreeGroup.lift (sigma hν), fun _ ↦ FreeGroup.lift_apply_of⟩
  have hword : ∀ w, ∃ u : List Letter, (φ w : Equiv.Perm (ℕ → Bool)) = eval u ∧
      ψ w = (u.map (sigma hν)).prod := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨[], congrArg Subtype.val (map_one φ), map_one ψ⟩
    | of s =>
      exact ⟨[s], (congrArg Subtype.val (hφ s)).trans (mul_one (perm s)).symm,
        (hψ s).trans (mul_one (sigma hν s)).symm⟩
    | inv_of s _ =>
      have e1 : φ (FreeGroup.of s)⁻¹ = (gen s)⁻¹ := by rw [map_inv, hφ]
      have e2 : ψ (FreeGroup.of s)⁻¹ = (sigma hν s)⁻¹ := by rw [map_inv, hψ]
      have e3 : (perm s)⁻¹ = perm s := inv_eq_of_mul_eq_one_right (Letter.perm_mul_self s)
      have e4 : (sigma hν s)⁻¹ = sigma hν s :=
        inv_eq_of_mul_eq_one_right (sigma_mul_self hν s)
      exact ⟨[s], (congrArg Subtype.val e1).trans (e3.trans (mul_one (perm s)).symm),
        e2.trans (e4.trans (mul_one (sigma hν s)).symm)⟩
    | mul v w hv hw =>
      obtain ⟨u, h1, h2⟩ := hv
      obtain ⟨u', h1', h2'⟩ := hw
      refine ⟨u ++ u', ?_, ?_⟩
      · rw [map_mul, Letter.eval_append, ← h1, ← h1', Subgroup.coe_mul]
      · rw [map_mul, h2, h2', List.map_append, List.prod_append]
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨-, u, -, hu⟩ := exists_mem_ball g.2
    have h : ∀ u : List Letter,
        (φ (u.map FreeGroup.of).prod : Equiv.Perm (ℕ → Bool)) = eval u := by
      intro u
      induction u with
      | nil => exact congrArg Subtype.val (map_one φ)
      | cons s u ih =>
        have e : ((gen s : grigorchukGroup) : Equiv.Perm (ℕ → Bool)) = perm s := rfl
        rw [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul, ih, hφ, e, eval_cons]
    exact ⟨(u.map FreeGroup.of).prod, Subtype.ext ((h u).trans hu)⟩
  have hker : φ.ker ≤ ((ofPermHom (Space ν)).comp ψ).ker := by
    intro w hw
    obtain ⟨u, h1, h2⟩ := hword w
    rw [MonoidHom.mem_ker] at hw ⊢
    rw [hw] at h1
    rw [MonoidHom.comp_apply, h2, ofPermHom_eq_one]
    exact finite_moved hν hmono hlim h1.symm
  refine ⟨φ.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨(ofPermHom (Space ν)).comp ψ, hker⟩, fun s ↦ ?_⟩
  have h := φ.liftOfRightInverse_comp_apply (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨(ofPermHom (Space ν)).comp ψ, hker⟩ (.of s)
  rw [hφ] at h
  exact h.trans (congrArg (ofPermHom (Space ν)) (hψ s))

end NearGrowth

import GroupApproximation.Growth.Exact.Loss
import GroupApproximation.Growth.Exact.ValleyBoxStatement
import GroupApproximation.Growth.Sign.Box

/-!
# The loss of an exclusion process, site by site

A site of the box that is lower than its neighbours in the box can rise by two (`raise`).
`swing N y V h` is what this changes in `V`, and `push N a b y U V` is the sum over all fronts of
the product of the changes of `U` and of `V` at the site `y`.

* `loss_eq_integral`: the loss (see `Loss.lean`) up to the time `t` is an integral over the time
  `s`.  The integrand is `c * exp (...)` times the sum over all sites `y`, with the two ends of the
  box, of `push N a b y U V`.  Here `U` is the first function seen from the time `s`, backwards, and
  `V` the second one, forwards.  Every term is at least `0` if both functions are increasing.
* `sum_push_height`: the height itself at the site `y`, as the function `V`, gives a number for each
  site `y`.  The sum of these numbers over all sites is exactly `tanh a - tanh b` times the sum of
  `U` over all fronts.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

/-! ### Two moves that undo each other -/

/-- In the states `S` only `u` moves, into a state of `S'`, and in the states `S'` only `d` moves,
back.  Then the sum of `F * (generator) G` is minus the sum of the products of the two changes. -/
theorem pair_form {X : Type*} {ν : X → ℝ} {S S' : X → Prop} {u d : X → X} {A B : ℝ}
    (hd : ∀ h, S h → ¬ S' h)
    (hS : ∀ h, S h → d h = h ∧ S' (u h) ∧ d (u h) = h ∧ ν (u h) * B = ν h * A)
    (hS' : ∀ h, S' h → u h = h ∧ S (d h) ∧ u (d h) = h)
    (hn : ∀ h, ¬ S h → ¬ S' h → ν h = 0 ∨ (u h = h ∧ d h = h)) {F G : X → ℝ}
    (hs : Summable fun h ↦ ν h * (F h * (A * (G (u h) - G h) + B * (G (d h) - G h)))) :
    (Summable fun h ↦ ν h * (A * ((F (u h) - F h) * (G (u h) - G h)))) ∧
      ∑' h, ν h * (F h * (A * (G (u h) - G h) + B * (G (d h) - G h))) =
        -∑' h, ν h * (A * ((F (u h) - F h) * (G (u h) - G h))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : X → ℝ, ∀ h, r h =
      ν h * (F h * (A * (G (u h) - G h) + B * (G (d h) - G h))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : X → ℝ, ∀ h, P h =
      ν h * (A * ((F (u h) - F h) * (G (u h) - G h))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : X → X, ∀ h, φ h = if S h then u h else if S' h then d h else h :=
    ⟨_, fun _ ↦ rfl⟩
  have f1 : ∀ h, S h → φ h = u h := fun h h1 ↦ by rw [hφ, if_pos h1]
  have f2 : ∀ h, S' h → φ h = d h := fun h h1 ↦ by
    rw [hφ, if_neg fun h2 ↦ hd h h2 h1, if_pos h1]
  have f3 : ∀ h, ¬ S h → ¬ S' h → φ h = h := fun h h1 h2 ↦ by rw [hφ, if_neg h1, if_neg h2]
  have hinv : Function.Involutive φ := fun h ↦ by
    by_cases h1 : S h
    · obtain ⟨-, k2, k3, -⟩ := hS h h1
      rw [f1 h h1, f2 _ k2, k3]
    · by_cases h2 : S' h
      · obtain ⟨-, k2, k3⟩ := hS' h h2
        rw [f2 h h2, f1 _ k2, k3]
      · rw [f3 h h1 h2, f3 h h1 h2]
  have p0 : ∀ h, ¬ S h → P h = 0 := fun h h1 ↦ by
    rw [hP]
    by_cases h2 : S' h
    · rw [(hS' h h2).1, sub_self, zero_mul, mul_zero, mul_zero]
    · rcases hn h h1 h2 with h3 | h3
      · rw [h3, zero_mul]
      · rw [h3.1, sub_self, zero_mul, mul_zero, mul_zero]
  have q1 : ∀ h, S h → r h + r (u h) = -P h := fun h h1 ↦ by
    obtain ⟨k1, k2, k3, k4⟩ := hS h h1
    have k5 := (hS' _ k2).1
    rw [hr h, hr (u h), hP h, k1, k3, k5]
    linear_combination (F (u h) * (G h - G (u h))) * k4
  have q : ∀ h, r h + r (φ h) = -(P h + P (φ h)) := fun h ↦ by
    by_cases h1 : S h
    · have k2 := (hS h h1).2.1
      rw [f1 h h1, q1 h h1, p0 (u h) fun h2 ↦ hd _ h2 k2, add_zero]
    · by_cases h2 : S' h
      · obtain ⟨-, k2, k3⟩ := hS' h h2
        have k4 := q1 (d h) k2
        rw [k3] at k4
        rw [f2 h h2, p0 h h1, zero_add, ← k4, add_comm]
      · have k1 : r h = 0 := by
          rw [hr]
          rcases hn h h1 h2 with h3 | h3
          · rw [h3, zero_mul]
          · rw [h3.1, h3.2, sub_self, mul_zero, mul_zero, add_zero, mul_zero, mul_zero]
        rw [f3 h h1 h2, k1, p0 h h1, add_zero, neg_zero]
  have hsr : Summable r := hs.congr fun h ↦ (hr h).symm
  have sφ : Summable fun h ↦ r (φ h) := (Function.Involutive.toPerm φ hinv).summable_iff.2 hsr
  have tφ : ∑' h, r (φ h) = ∑' h, r h := (Function.Involutive.toPerm φ hinv).tsum_eq r
  have sP : Summable P := Summable.of_norm_bounded (hsr.abs.add sφ.abs) fun h ↦ by
    change |P h| ≤ |r h| + |r (φ h)|
    by_cases h1 : S h
    · have h2 := abs_add_le (r h) (r (u h))
      rw [q1 h h1, abs_neg] at h2
      rw [f1 h h1]
      exact h2
    · rw [p0 h h1, abs_zero]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have sPφ : Summable fun h ↦ P (φ h) := (Function.Involutive.toPerm φ hinv).summable_iff.2 sP
  have tPφ : ∑' h, P (φ h) = ∑' h, P h := (Function.Involutive.toPerm φ hinv).tsum_eq P
  have h1 : ∑' h, (r h + r (φ h)) = -∑' h, (P h + P (φ h)) := by
    rw [← tsum_neg]
    exact tsum_congr q
  rw [hsr.tsum_add sφ, sP.tsum_add sPφ, tφ, tPφ] at h1
  refine ⟨sP.congr hP, ?_⟩
  rw [← tsum_congr hr, ← tsum_congr hP]
  linarith

/-! ### The moves at a site of the box -/

/-- The sites of the box. -/
def boxSites (N : ℕ) : Finset ℤ :=
  Icc (-(N : ℤ)) N

/-- `y` is a site of the box, and its neighbours in the box are lower. -/
def High (N : ℕ) (h : Front) (y : ℤ) : Prop :=
  -(N : ℤ) ≤ y ∧ y ≤ N ∧ (-(N : ℤ) < y → h (y - 1) = h y - 1) ∧ (y < N → h (y + 1) = h y - 1)

/-- If the site `y` of the box is lower than its neighbours in the box, it rises by two. -/
def raise (N : ℕ) (y : ℤ) (h : Front) : Front :=
  if y = -N then h.liftLeft (-N) 1 else if y = N then h.liftRight N 1 else h.up y

/-- If the site `y` of the box is higher than its neighbours in the box, it falls by two. -/
def lower (N : ℕ) (y : ℤ) (h : Front) : Front :=
  if y = -N then h.liftLeft (-N) (-1) else if y = N then h.liftRight N (-1) else h.down y

/-- The rate of `raise`, if inner sites have the rate one. -/
noncomputable def raiseRate (N : ℕ) (a b : ℝ) (y : ℤ) : ℝ :=
  if y = -N then stepUp (-a) else if y = N then stepUp b else 1

/-- The rate of `lower`, if inner sites have the rate one. -/
noncomputable def lowerRate (N : ℕ) (a b : ℝ) (y : ℤ) : ℝ :=
  if y = -N then stepUp a else if y = N then stepUp (-b) else 1

/-- The generator of the two moves at the site `y`. -/
noncomputable def stir (N : ℕ) (a b : ℝ) (y : ℤ) (V : Front → ℝ) (h : Front) : ℝ :=
  raiseRate N a b y * (V (raise N y h) - V h) + lowerRate N a b y * (V (lower N y h) - V h)

/-- What a rise at the site `y` changes. -/
def swing (N : ℕ) (y : ℤ) (V : Front → ℝ) (h : Front) : ℝ :=
  V (raise N y h) - V h

/-- See the head of the file. -/
noncomputable def push (N : ℕ) (a b : ℝ) (y : ℤ) (U V : Front → ℝ) : ℝ :=
  ∑' h, boxWeight N a b h * (raiseRate N a b y * (swing N y U h * swing N y V h))

variable {N m : ℕ} {a b c t : ℝ} {y : ℤ} {h : Front} {U V : Front → ℝ}

theorem right_ne_left (hN : 0 < N) : ((N : ℕ) : ℤ) ≠ -N := by
  omega

theorem site_cases (hy : y ∈ boxSites N) : y = -N ∨ y = N ∨ (-(N : ℤ) < y ∧ y < N) := by
  have h1 := mem_Icc.1 hy
  omega

theorem low_left (hN : 0 < N) : Low N h (-N) ↔ h (-N + 1) = h (-N) + 1 :=
  ⟨fun h1 ↦ h1.2.2.2 (by omega),
    fun h1 ↦ ⟨le_rfl, by omega, fun h2 ↦ absurd h2 (lt_irrefl _), fun _ ↦ h1⟩⟩

theorem low_right (hN : 0 < N) : Low N h N ↔ h (N - 1) = h N + 1 :=
  ⟨fun h1 ↦ h1.2.2.1 (by omega),
    fun h1 ↦ ⟨by omega, le_rfl, fun _ ↦ h1, fun h2 ↦ absurd h2 (lt_irrefl _)⟩⟩

theorem low_inner (hy : -(N : ℤ) < y ∧ y < N) : Low N h y ↔ h.Valley y :=
  ⟨fun h1 ↦ ⟨h1.2.2.2 hy.2, h1.2.2.1 hy.1⟩,
    fun h1 ↦ ⟨hy.1.le, hy.2.le, fun _ ↦ h1.2, fun _ ↦ h1.1⟩⟩

theorem high_left (hN : 0 < N) : High N h (-N) ↔ h (-N + 1) = h (-N) - 1 :=
  ⟨fun h1 ↦ h1.2.2.2 (by omega),
    fun h1 ↦ ⟨le_rfl, by omega, fun h2 ↦ absurd h2 (lt_irrefl _), fun _ ↦ h1⟩⟩

theorem high_right (hN : 0 < N) : High N h N ↔ h (N - 1) = h N - 1 :=
  ⟨fun h1 ↦ h1.2.2.1 (by omega),
    fun h1 ↦ ⟨by omega, le_rfl, fun _ ↦ h1, fun h2 ↦ absurd h2 (lt_irrefl _)⟩⟩

theorem high_inner (hy : -(N : ℤ) < y ∧ y < N) : High N h y ↔ h.Peak y :=
  ⟨fun h1 ↦ ⟨h1.2.2.2 hy.2, h1.2.2.1 hy.1⟩,
    fun h1 ↦ ⟨hy.1.le, hy.2.le, fun _ ↦ h1.2, fun _ ↦ h1.1⟩⟩

theorem Low.not_high (hN : 0 < N) (hl : Low N h y) : ¬ High N h y := fun hh ↦ by
  by_cases h1 : y < N
  · have h2 := hl.2.2.2 h1
    have h3 := hh.2.2.2 h1
    omega
  · have h4 : -(N : ℤ) < y := by omega
    have h2 := hl.2.2.1 h4
    have h3 := hh.2.2.1 h4
    omega

theorem moves_left (N : ℕ) (a b : ℝ) (h : Front) : raise N (-N) h = h.liftLeft (-N) 1 ∧
    lower N (-N) h = h.liftLeft (-N) (-1) ∧ raiseRate N a b (-N) = stepUp (-a) ∧
      lowerRate N a b (-N) = stepUp a :=
  ⟨if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl⟩

theorem moves_right (hN : 0 < N) (a b : ℝ) (h : Front) : raise N N h = h.liftRight N 1 ∧
    lower N N h = h.liftRight N (-1) ∧ raiseRate N a b N = stepUp b ∧
      lowerRate N a b N = stepUp (-b) :=
  ⟨(if_neg (right_ne_left hN)).trans (if_pos rfl), (if_neg (right_ne_left hN)).trans (if_pos rfl),
    (if_neg (right_ne_left hN)).trans (if_pos rfl), (if_neg (right_ne_left hN)).trans (if_pos rfl)⟩

theorem moves_inner (hy : -(N : ℤ) < y ∧ y < N) (a b : ℝ) (h : Front) : raise N y h = h.up y ∧
    lower N y h = h.down y ∧ raiseRate N a b y = 1 ∧ lowerRate N a b y = 1 :=
  ⟨(if_neg hy.1.ne').trans (if_neg hy.2.ne), (if_neg hy.1.ne').trans (if_neg hy.2.ne),
    (if_neg hy.1.ne').trans (if_neg hy.2.ne), (if_neg hy.1.ne').trans (if_neg hy.2.ne)⟩

theorem raiseRate_nonneg (N : ℕ) (a b : ℝ) (y : ℤ) : 0 ≤ raiseRate N a b y := by
  unfold raiseRate
  split_ifs
  · exact stepUp_nonneg _
  · exact stepUp_nonneg _
  · exact zero_le_one

/-- A front that is low at `y`. -/
theorem raise_facts (hN : 0 < N) (a b : ℝ) (ht : Tidy N h) (hl : Low N h y) :
    lower N y h = h ∧ (Tidy N (raise N y h) ∧ High N (raise N y h) y) ∧
      lower N y (raise N y h) = h ∧
      boxWeight N a b (raise N y h) * lowerRate N a b y =
        boxWeight N a b h * raiseRate N a b y := by
  rcases site_cases (mem_Icc.2 ⟨hl.1, hl.2.1⟩) with rfl | rfl | hy
  · obtain ⟨e1, e2, e3, e4⟩ := moves_left N a b h
    have h1 := (low_left hN).1 hl
    obtain ⟨k1, k2, k3, k4, k5⟩ := Sign.liftLeft_facts hN a b (Or.inl rfl) ht h1
    rw [Int.cast_one, one_mul] at k5
    rw [e2, e1, (moves_left N a b _).2.1, e3, e4]
    refine ⟨k1, ⟨Sign.tidy_liftLeft hN 1 ht, (high_left hN).2 ?_⟩, k4, k5⟩
    rw [k2, k3]
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := moves_right hN a b h
    have h1 := (low_right hN).1 hl
    obtain ⟨k1, k2, k3, k4, k5⟩ := Sign.liftRight_facts hN a b (Or.inl rfl) ht h1
    rw [Int.cast_one, one_mul] at k5
    rw [e2, e1, (moves_right hN a b _).2.1, e3, e4]
    refine ⟨k1, ⟨Sign.tidy_liftRight hN 1 ht, (high_right hN).2 ?_⟩, k4, k5⟩
    rw [k2, k3]
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := moves_inner hy a b h
    have h1 := (low_inner hy).1 hl
    have h2 : h.up y = h.flip y := if_pos h1
    have h3 : (h.flip y).Peak y := by
      have k1 := h1.1
      have k2 := h1.2
      have k3 := Front.flip_self y h
      have k4 := Front.flip_of_ne (y := y) (z := y + 1) (by omega) h
      have k5 := Front.flip_of_ne (y := y) (z := y - 1) (by omega) h
      constructor <;> omega
    have h4 : ¬ h.Peak y := fun h5 ↦ (hl.not_high hN) ((high_inner hy).2 h5)
    have h6 : boxWeight N a b (h.flip y) = boxWeight N a b h :=
      Sign.boxWeight_flip a b ⟨y, mem_Ioo.2 hy⟩ h
    have h7 : (h.flip y).down y = h := (if_pos h3).trans (Sign.Front.flip_flip y h)
    have h8 : Tidy N (h.flip y) := fun x hx ↦ by
      rw [Front.flip_of_ne (by omega), Front.flip_of_ne (by omega)]
      exact ht x hx
    rw [e2, e1, h2, (moves_inner hy a b _).2.1, e3, e4, h6, h7]
    exact ⟨if_neg h4, ⟨h8, (high_inner hy).2 h3⟩, rfl, rfl⟩

/-- A front that is high at `y`. -/
theorem lower_facts (hN : 0 < N) (ht : Tidy N h) (hl : High N h y) :
    raise N y h = h ∧ (Tidy N (lower N y h) ∧ Low N (lower N y h) y) ∧
      raise N y (lower N y h) = h := by
  rcases site_cases (mem_Icc.2 ⟨hl.1, hl.2.1⟩) with rfl | rfl | hy
  · obtain ⟨e1, e2, -, -⟩ := moves_left N 0 0 h
    have h1 : h (-N + 1) = h (-N) + -1 := by
      have h2 := (high_left hN).1 hl
      omega
    obtain ⟨k1, k2, k3, k4, -⟩ := Sign.liftLeft_facts hN 0 0 (Or.inr rfl) ht h1
    rw [neg_neg] at k1 k4
    rw [e2, e1, (moves_left N 0 0 _).1]
    refine ⟨k1, ⟨Sign.tidy_liftLeft hN (-1) ht, (low_left hN).2 ?_⟩, k4⟩
    rw [k2, k3]
    omega
  · obtain ⟨e1, e2, -, -⟩ := moves_right hN 0 0 h
    have h1 : h (N - 1) = h N + -1 := by
      have h2 := (high_right hN).1 hl
      omega
    obtain ⟨k1, k2, k3, k4, -⟩ := Sign.liftRight_facts hN 0 0 (Or.inr rfl) ht h1
    rw [neg_neg] at k1 k4
    rw [e2, e1, (moves_right hN 0 0 _).1]
    refine ⟨k1, ⟨Sign.tidy_liftRight hN (-1) ht, (low_right hN).2 ?_⟩, k4⟩
    rw [k2, k3]
    omega
  · obtain ⟨e1, e2, -, -⟩ := moves_inner hy 0 0 h
    have h1 := (high_inner hy).1 hl
    have h2 : h.down y = h.flip y := if_pos h1
    have h3 : (h.flip y).Valley y := by
      have k1 := h1.1
      have k2 := h1.2
      have k3 := Front.flip_self y h
      have k4 := Front.flip_of_ne (y := y) (z := y + 1) (by omega) h
      have k5 := Front.flip_of_ne (y := y) (z := y - 1) (by omega) h
      constructor <;> omega
    have h4 : ¬ h.Valley y := fun h5 ↦ ((low_inner hy).2 h5).not_high hN hl
    have h7 : (h.flip y).up y = h := (if_pos h3).trans (Sign.Front.flip_flip y h)
    have h8 : Tidy N (h.flip y) := fun x hx ↦ by
      rw [Front.flip_of_ne (by omega), Front.flip_of_ne (by omega)]
      exact ht x hx
    rw [e2, e1, h2, (moves_inner hy 0 0 _).1, h7]
    exact ⟨if_neg h4, ⟨h8, (low_inner hy).2 h3⟩, rfl⟩

/-- A front that is neither low nor high at `y`. -/
theorem still_facts (hN : 0 < N) (hy : y ∈ boxSites N) (h1 : ¬ Low N h y) (h2 : ¬ High N h y) :
    raise N y h = h ∧ lower N y h = h := by
  rcases site_cases hy with rfl | rfl | hy
  · rw [low_left hN] at h1
    rw [high_left hN] at h2
    have h3 := h.step (-N)
    exfalso
    omega
  · rw [low_right hN] at h1
    rw [high_right hN] at h2
    have h3 := h.step_left N
    exfalso
    omega
  · obtain ⟨e1, e2, -, -⟩ := moves_inner hy 0 0 h
    rw [e1, e2]
    exact ⟨if_neg fun h3 ↦ h1 ((low_inner hy).2 h3), if_neg fun h3 ↦ h2 ((high_inner hy).2 h3)⟩

theorem raise_not_low (hN : 0 < N) (hy : y ∈ boxSites N) (ht : Tidy N h) (h1 : ¬ Low N h y) :
    raise N y h = h := by
  by_cases h2 : High N h y
  · exact (lower_facts hN ht h2).1
  · exact (still_facts hN hy h1 h2).1

/-- `raise` raises a low site by two, and no other site of the box. -/
theorem raise_raised (hN : 0 < N) (hl : Low N h y) : Raised N y h (raise N y h) := by
  intro s h1 h2
  rcases site_cases (mem_Icc.2 ⟨hl.1, hl.2.1⟩) with rfl | rfl | hy
  · rw [(moves_left N 0 0 h).1, Front.liftLeft_apply]
    by_cases h3 : s = -N
    · rw [if_pos h3.le, if_pos ((low_left hN).1 hl), if_pos h3, h3]
      ring
    · rw [if_neg (by omega), if_neg h3, add_zero]
  · rw [(moves_right hN 0 0 h).1, Front.liftRight_apply]
    by_cases h3 : s = N
    · rw [if_pos h3.ge, if_pos ((low_right hN).1 hl), if_pos h3, h3]
      ring
    · rw [if_neg (by omega), if_neg h3, add_zero]
  · rw [(moves_inner hy 0 0 h).1, Front.up_apply]
    by_cases h3 : s = y
    · rw [if_pos ⟨(low_inner hy).1 hl, h3⟩, if_pos h3]
    · rw [if_neg fun h4 ↦ h3 h4.2, if_neg h3, add_zero]

theorem le_raise (hN : 0 < N) (hy : y ∈ boxSites N) (ht : Tidy N h) : h ≤ raise N y h := by
  by_cases h1 : Low N h y
  · have h2 := (raise_facts hN 0 0 ht h1).2.1.1
    have h3 := raise_raised hN h1
    refine Front.le_iff.2 fun x ↦ ?_
    by_cases h4 : x ≤ -N
    · rw [Sign.Tidy.left ht h4, Sign.Tidy.left h2 h4, h3 (-N) le_rfl (by omega)]
      split_ifs <;> omega
    · by_cases h5 : (N : ℤ) ≤ x
      · rw [Sign.Tidy.right ht h5, Sign.Tidy.right h2 h5, h3 N (by omega) le_rfl]
        split_ifs <;> omega
      · rw [h3 x (by omega) (by omega)]
        split_ifs <;> omega
  · exact le_of_eq (raise_not_low hN hy ht h1).symm

theorem swing_nonneg (hN : 0 < N) (hy : y ∈ boxSites N) (ht : Tidy N h) (hU : Monotone U) :
    0 ≤ swing N y U h :=
  sub_nonneg.2 (hU (le_raise hN hy ht))

/-- Every site pushes in the same direction. -/
theorem push_nonneg (hN : 0 < N) (hy : y ∈ boxSites N) (hU : Monotone U) (hV : Monotone V) :
    0 ≤ push N a b y U V := by
  refine tsum_nonneg fun h ↦ ?_
  by_cases ht : Tidy N h
  · exact mul_nonneg (weight_nonneg N a b h) (mul_nonneg (raiseRate_nonneg N a b y)
      (mul_nonneg (swing_nonneg hN hy ht hU) (swing_nonneg hN hy ht hV)))
  · rw [Front.boxWeight_of_not_tidy ht, zero_mul]

/-- **Summation by parts at one site.** -/
theorem stir_parts (hN : 0 < N) (hy : y ∈ boxSites N)
    (hs : Summable fun h ↦ boxWeight N a b h * (U h * stir N a b y V h)) :
    (Summable fun h ↦ boxWeight N a b h *
      (raiseRate N a b y * (swing N y U h * swing N y V h))) ∧
      ∑' h, boxWeight N a b h * (U h * stir N a b y V h) = -push N a b y U V := by
  refine pair_form (ν := boxWeight N a b) (S := fun h ↦ Tidy N h ∧ Low N h y)
    (S' := fun h ↦ Tidy N h ∧ High N h y) (u := raise N y) (d := lower N y)
    (A := raiseRate N a b y) (B := lowerRate N a b y) (F := U) (G := V)
    (fun h h1 h2 ↦ h1.2.not_high hN h2.2)
    (fun h h1 ↦ raise_facts hN a b h1.1 h1.2) (fun h h1 ↦ lower_facts hN h1.1 h1.2)
    (fun h h1 h2 ↦ ?_) hs
  by_cases ht : Tidy N h
  · exact Or.inr (still_facts hN hy (fun h3 ↦ h1 ⟨ht, h3⟩) fun h3 ↦ h2 ⟨ht, h3⟩)
  · exact Or.inl (Front.boxWeight_of_not_tidy ht a b)

/-! ### All sites together -/

theorem sum_sites (hN : 0 < N) (f : ℤ → ℝ) :
    ∑ y ∈ boxSites N, f y = ∑ y : Inner N, f y + f (-N) + f N := by
  have e : boxSites N = insert (-(N : ℤ)) (insert (N : ℤ) (Ioo (-(N : ℤ)) N)) := by
    ext x
    unfold boxSites
    rw [mem_Icc, mem_insert, mem_insert, mem_Ioo]
    omega
  have h1 : (N : ℤ) ∉ Ioo (-(N : ℤ)) N := fun h ↦ (lt_irrefl _) (mem_Ioo.1 h).2
  have h2 : -(N : ℤ) ∉ insert (N : ℤ) (Ioo (-(N : ℤ)) N) := fun h ↦ by
    rcases mem_insert.1 h with h3 | h3
    · exact right_ne_left hN h3.symm
    · exact (lt_irrefl _) (mem_Ioo.1 h3).1
  have h3 : ∑ y : Inner N, f y = ∑ y ∈ Ioo (-(N : ℤ)) N, f y := sum_coe_sort _ f
  rw [e, sum_insert h2, sum_insert h1, h3]
  ring

theorem stir_inner (hy : -(N : ℤ) < y ∧ y < N) (a b : ℝ) (V : Front → ℝ) (h : Front) :
    stir N a b y V h = V (h.flip y) - V h := by
  obtain ⟨e1, e2, e3, e4⟩ := moves_inner hy a b h
  rw [stir, e1, e2, e3, e4, one_mul, one_mul, Sign.Front.up_add_down]

/-- The generators for two asymmetries differ by the moves at all sites. -/
theorem gen_sub (hN : 0 < N) (c₀ c₁ : ℝ) (V : Front → ℝ) (h : Front) :
    (grow N m a b c₀ 0).gen V h - (grow N m a b c₁ 0).gen V h =
      (c₀ - c₁) * ∑ y ∈ boxSites N, stir N a b y V h := by
  obtain ⟨e1, e2, e3, e4⟩ := moves_left N a b h
  obtain ⟨g1, g2, g3, g4⟩ := moves_right hN a b h
  have h1 : ∑ y : Inner N, stir N a b y V h = ∑ y : Inner N, (V (h.flip y) - V h) :=
    sum_congr rfl fun y _ ↦ stir_inner (mem_Ioo.1 y.2) a b V h
  have h2 : stir N a b (-N) V h = stepUp (-a) * (V (h.liftLeft (-N) 1) - V h) +
      stepUp a * (V (h.liftLeft (-N) (-1)) - V h) := by
    rw [stir, e1, e2, e3, e4]
  have h3 : stir N a b N V h = stepUp b * (V (h.liftRight N 1) - V h) +
      stepUp (-b) * (V (h.liftRight N (-1)) - V h) := by
    rw [stir, g1, g2, g3, g4]
  rw [Sign.gen_sub_gen, sub_self, zero_mul, add_zero, sum_sites hN, h1, h2, h3]

/-- The weight of the fronts near height `0` at the site `0` is finite. -/
theorem summable_weight (hC : Converges) (hab : |a - b| ≤ 1 / 2) :
    Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|) := by
  have r1 : Rising 1 fun h : Front ↦ min 1 (Real.exp (h 0)) :=
    { mono := fun g h hgh ↦ min_le_min le_rfl
        (Real.exp_le_exp.2 (Int.cast_le.2 (Front.le_iff.1 hgh 0)))
      nonneg := fun h ↦ le_min zero_le_one (Real.exp_pos _).le
      le_one := fun h ↦ min_le_left _ _
      low := fun h ↦ by
        rw [one_mul]
        exact min_le_right _ _
      high := fun h ↦ by
        change 1 - min 1 (Real.exp (h 0)) ≤ 1 * Real.exp (-h 0)
        rw [one_mul]
        rcases le_total 0 (h 0 : ℝ) with h1 | h1
        · rw [min_eq_left (Real.one_le_exp h1), sub_self]
          exact (Real.exp_pos _).le
        · have h2 := Real.one_le_exp (neg_nonneg.2 h1)
          have h3 : 0 ≤ min 1 (Real.exp (h 0 : ℝ)) := le_min zero_le_one (Real.exp_pos _).le
          linarith }
  have r2 : Rising 1 fun h : Front ↦ 1 - min 1 (Real.exp (-h 0)) :=
    { mono := fun g h hgh ↦ sub_le_sub_left (min_le_min le_rfl
        (Real.exp_le_exp.2 (neg_le_neg (Int.cast_le.2 (Front.le_iff.1 hgh 0))))) 1
      nonneg := fun h ↦ sub_nonneg.2 (min_le_left _ _)
      le_one := fun h ↦ sub_le_self _ (le_min zero_le_one (Real.exp_pos _).le)
      low := fun h ↦ by
        change 1 - min 1 (Real.exp (-h 0)) ≤ 1 * Real.exp (h 0)
        rw [one_mul]
        rcases le_total 0 (h 0 : ℝ) with h1 | h1
        · have h2 := Real.one_le_exp h1
          have h3 : 0 ≤ min 1 (Real.exp (-(h 0 : ℝ))) := le_min zero_le_one (Real.exp_pos _).le
          linarith
        · rw [min_eq_left (Real.one_le_exp (neg_nonneg.2 h1)), sub_self]
          exact (Real.exp_pos _).le
      high := fun h ↦ by
        change 1 - (1 - min 1 (Real.exp (-h 0))) ≤ 1 * Real.exp (-h 0)
        rw [one_mul, sub_sub_cancel]
        exact min_le_right _ _ }
  refine ((hC N a b 1 _ hab r1).add (hC N a b 1 _ hab r2)).congr fun h ↦ ?_
  change boxWeight N a b h * |min 1 (Real.exp (h 0)) - isUp h| +
    boxWeight N a b h * |1 - min 1 (Real.exp (-h 0)) - isUp h| = _
  rw [← mul_add]
  refine congrArg (boxWeight N a b h * ·) ?_
  unfold isUp
  by_cases h0 : 0 ≤ h 0
  · have h1 : (0 : ℝ) ≤ h 0 := by exact_mod_cast h0
    rw [if_pos h0, min_eq_left (Real.one_le_exp h1),
      min_eq_right (Real.exp_le_one_iff.2 (neg_nonpos.2 h1)), abs_of_nonneg h1, sub_self, abs_zero,
      zero_add, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)]
  · have h1 : (h 0 : ℝ) < 0 := by exact_mod_cast not_le.1 h0
    rw [if_neg h0, min_eq_right (Real.exp_le_one_iff.2 h1.le),
      min_eq_left (Real.one_le_exp (neg_nonneg.2 h1.le)), abs_of_neg h1, neg_neg, sub_self,
      sub_zero, sub_zero, abs_zero, add_zero, abs_of_pos (Real.exp_pos _)]

/-- Moves send functions near `isUp` to summable ones. -/
theorem summable_stir (hC : Converges) (hr : InRange N a b c) (hy : y ∈ boxSites N)
    (mV : Monotone V) (hV : Summable fun h ↦ boxWeight N a b h * (V h - isUp h)) :
    Summable fun h ↦ boxWeight N a b h * stir N a b y V h := by
  have hw := summable_weight (N := N) hC hr.close
  have h1 : Sign.Bdd fun _ : Front ↦ (0 : ℝ) := ⟨0, fun _ ↦ le_of_eq abs_zero⟩
  rcases site_cases hy with rfl | rfl | hy
  · refine (Sign.left_nonpos hr.size h1 monotone_const mV hV).1.congr fun h ↦ ?_
    obtain ⟨e1, e2, e3, e4⟩ := moves_left N a b h
    rw [stir, e1, e2, e3, e4]
  · refine (Sign.right_nonpos hr.size h1 monotone_const mV hV).1.congr fun h ↦ ?_
    obtain ⟨e1, e2, e3, e4⟩ := moves_right hr.size a b h
    rw [stir, e1, e2, e3, e4]
  · exact (Sign.summable_flip hw ⟨y, mem_Ioo.2 hy⟩ hV).congr fun h ↦
      congrArg (boxWeight N a b h * ·) (stir_inner hy a b V h).symm

/-- **The loss, exactly.**  For a bounded function `F` and an increasing function `G`. -/
theorem loss_eq_integral (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {F G : Front → ℝ}
    {M : ℝ} (hF : ∀ h, |F h| ≤ M) (hG : Goes G) :
    (Continuous fun s : ℝ ↦ ∑' h, boxWeight N a b h * (Real.exp (cornerRate a b * (t - s)) *
      (growBack N m a b c 0).semi (t - s) F h * ((grow N m a b 0 0).gen
        ((grow N m a b 0 0).semi s G) h - (grow N m a b c 0).gen
          ((grow N m a b 0 0).semi s G) h))) ∧
    loss N m a b c t F G = ∫ s in (0 : ℝ)..t,
      ∑' h, boxWeight N a b h * (Real.exp (cornerRate a b * (t - s)) *
        (growBack N m a b c 0).semi (t - s) F h * ((grow N m a b 0 0).gen
          ((grow N m a b 0 0).semi s G) h - (grow N m a b c 0).gen
            ((grow N m a b 0 0).semi s G) h)) := by
  have hN := hr.size
  have hc := hr.rate
  have hc' : (0 : ℝ) ≤ 1 + c := by linarith
  have hw := summable_weight (N := N) hC hr.close
  have hν := weight_nonneg N a b
  have hGn := hG.near' (N := N) hC hr.close
  have d₀ := Sign.dual_gen (isAdjoint_boxRule hN m a b (1 + 0) 0 0) hν
    (boxRule_nonneg (by norm_num) le_rfl le_rfl)
  have d₁ := Sign.dual_gen (isAdjoint_boxRule hN m a b (1 + c) c 0) hν
    (boxRule_nonneg hc' hc le_rfl)
  have hlam : (1 + c - c) * cornerRate a b = cornerRate a b := by ring
  rw [hlam] at d₁
  have a₀ := Sign.summable_gen_isUp (m := m) hw hN (1 + 0) 0 0
  have a₁ := Sign.summable_gen_isUp (m := m) hw hN (1 + c) c 0
  obtain ⟨hcont, hint⟩ := Sign.interpolation d₀ d₁ a₀ a₁ t (B := F) ⟨M, hF⟩ hGn
  have tG : (grow N m a b 0 0).Tame G := hG.tame
  have tG' : (grow N m a b c 0).Tame G := hG.tame
  have tF : (growBack N m a b c 0).Tame F := Rings.tame_of_bounded hF
  have key : ∀ s : ℝ, ∑' h, boxWeight N a b h *
      (Sign.flow ((growBack N m a b c 0).gen + cornerRate a b • (1 : Sign.Op Front)) (t - s) F h *
        ((grow N m a b 0 0).gen (Sign.flow (grow N m a b 0 0).gen s G) h -
          (grow N m a b c 0).gen (Sign.flow (grow N m a b 0 0).gen s G) h)) =
      ∑' h, boxWeight N a b h * (Real.exp (cornerRate a b * (t - s)) *
        (growBack N m a b c 0).semi (t - s) F h * ((grow N m a b 0 0).gen
          ((grow N m a b 0 0).semi s G) h - (grow N m a b c 0).gen
            ((grow N m a b 0 0).semi s G) h)) := fun s ↦ by
    rw [Sign.flow_gen tG, Sign.flow_gen_add _ tF]
  refine ⟨hcont.congr key, ?_⟩
  refine Eq.trans (tsum_congr fun h ↦ ?_) (hint.trans (intervalIntegral.integral_congr fun s _ ↦
    key s))
  rw [Sign.flow_gen tG, Sign.flow_gen tG']
  rfl

/-- The integrand, site by site. -/
theorem integrand_eq (hC : Converges) (hr : InRange N a b c) {M : ℝ} (hU : ∀ h, |U h| ≤ M)
    (mV : Monotone V) (hV : Summable fun h ↦ boxWeight N a b h * (V h - isUp h)) (e : ℝ) :
    ∑' h, boxWeight N a b h * (e * U h * ((grow N m a b 0 0).gen V h -
      (grow N m a b c 0).gen V h)) = c * e * ∑ y ∈ boxSites N, push N a b y U V := by
  have h1 : ∀ y ∈ boxSites N, HasSum (fun h ↦ boxWeight N a b h * (U h * stir N a b y V h))
      (-push N a b y U V) := fun y hy ↦ by
    have h2 := Sign.summable_bdd_mul (g := U) ⟨M, hU⟩ (summable_stir hC hr hy mV hV)
    have h3 := h2.hasSum
    rwa [(stir_parts hr.size hy h2).2] at h3
  have h4 := (hasSum_sum h1).mul_left (-(c * e))
  refine Eq.trans (tsum_congr fun h ↦ ?_) (h4.tsum_eq.trans ?_)
  · rw [gen_sub hr.size, zero_sub, ← mul_sum, ← mul_sum]
    ring
  · rw [sum_neg_distrib]
    ring

/-- **The loss is an integral over the time and a sum over the sites**, and every term is at least
`0` if `F` is increasing. -/
theorem loss_eq_push (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {F G : Front → ℝ}
    {M : ℝ} (hF : ∀ h, |F h| ≤ M) (hG : Goes G) :
    (IntervalIntegrable (fun s ↦ c * Real.exp (cornerRate a b * (t - s)) * ∑ y ∈ boxSites N,
      push N a b y ((growBack N m a b c 0).semi (t - s) F) ((grow N m a b 0 0).semi s G))
      MeasureTheory.volume 0 t) ∧
    loss N m a b c t F G = ∫ s in (0 : ℝ)..t, c * Real.exp (cornerRate a b * (t - s)) *
      ∑ y ∈ boxSites N,
        push N a b y ((growBack N m a b c 0).semi (t - s) F) ((grow N m a b 0 0).semi s G) := by
  obtain ⟨h1, h2⟩ := loss_eq_integral (m := m) hC hr ht hF hG
  have h3 : ∀ s ∈ Set.uIcc 0 t, ∑' h, boxWeight N a b h * (Real.exp (cornerRate a b * (t - s)) *
      (growBack N m a b c 0).semi (t - s) F h * ((grow N m a b 0 0).gen
        ((grow N m a b 0 0).semi s G) h - (grow N m a b c 0).gen
          ((grow N m a b 0 0).semi s G) h)) =
      c * Real.exp (cornerRate a b * (t - s)) * ∑ y ∈ boxSites N,
        push N a b y ((growBack N m a b c 0).semi (t - s) F) ((grow N m a b 0 0).semi s G) :=
    fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    have h4 : Goes ((grow N m a b 0 0).semi s G) := hG.grow le_rfl hs.1
    have hc' : (0 : ℝ) ≤ 1 + c := by linarith [hr.rate]
    exact integrand_eq hC hr
      (Rings.abs_semi_le (boxRule_nonneg hr.rate hc' le_rfl) (sub_nonneg.2 hs.2) hF) h4.mono
      (h4.near' hC hr.close) _
  exact ⟨(h1.continuousOn.congr fun s hs ↦ (h3 s hs).symm).intervalIntegrable,
    h2.trans (intervalIntegral.integral_congr h3)⟩

/-! ### The height at the site itself -/

/-- What the two moves at `y` do to the height at `y`, summed over all sites of the box.  This does
not depend on the front. -/
theorem sum_stir_height (hN : 0 < N) (a b : ℝ) (h : Front) :
    ∑ y ∈ boxSites N, stir N a b y (fun g ↦ (g y : ℝ)) h = Real.tanh b - Real.tanh a := by
  obtain ⟨e1, e2, e3, e4⟩ := moves_left N a b h
  obtain ⟨g1, g2, g3, g4⟩ := moves_right hN a b h
  have h1 : ∑ y : Inner N, stir N a b y (fun g ↦ (g y : ℝ)) h =
      ((h N : ℝ) - h (N - 1)) - (h (-N + 1) - h (-N)) := by
    have k1 : ∑ y : Inner N, stir N a b y (fun g ↦ (g y : ℝ)) h =
        ∑ y : Inner N, (((h y : ℝ) - h (y - 1)) * -1 - ((h (y + 1) : ℝ) - h y) * -1) :=
      sum_congr rfl fun y _ ↦ by
        rw [stir_inner (mem_Ioo.1 y.2), Front.flip_self]
        push_cast
        ring
    have k2 : ∑ y : Inner N, (((h y : ℝ) - h (y - 1)) * -1 - ((h (y + 1) : ℝ) - h y) * -1) =
        ∑ y ∈ Ioo (-(N : ℤ)) N, (((h y : ℝ) - h (y - 1)) * -1 - ((h (y + 1) : ℝ) - h y) * -1) :=
      sum_coe_sort _ fun y : ℤ ↦ (((h y : ℝ) - h (y - 1)) * -1 - ((h (y + 1) : ℝ) - h y) * -1)
    have k3 : ∑ y ∈ Ioo (-(N : ℤ)) N, (((h (y - 1 + 1) : ℝ) - h (y - 1)) * -1 -
        ((h (y + 1) : ℝ) - h y) * -1) = ((h (-N + 1) : ℝ) - h (-N)) * -1 -
          ((h ((N : ℤ) - 1 + 1) : ℝ) - h ((N : ℤ) - 1)) * -1 :=
      Front.sum_telescope (fun x ↦ ((h (x + 1) : ℝ) - h x) * -1) N hN
    have k4 : ∑ y ∈ Ioo (-(N : ℤ)) N,
        (((h y : ℝ) - h (y - 1)) * -1 - ((h (y + 1) : ℝ) - h y) * -1) =
        ∑ y ∈ Ioo (-(N : ℤ)) N, (((h (y - 1 + 1) : ℝ) - h (y - 1)) * -1 -
          ((h (y + 1) : ℝ) - h y) * -1) :=
      sum_congr rfl fun y _ ↦ by rw [sub_add_cancel]
    rw [k1, k2, k4, k3, sub_add_cancel]
    ring
  have h2 : stir N a b (-N) (fun g ↦ (g (-N) : ℝ)) h =
      (h (-N + 1) - h (-N) : ℝ) - Real.tanh a := by
    rw [stir, e1, e2, e3, e4, Front.liftLeft_apply, Front.liftLeft_apply, if_pos le_rfl,
      if_pos le_rfl, stepUp_eq, stepUp_eq, Real.tanh_neg]
    rcases h.step (-N) with k | k
    · rw [if_pos k, if_neg (by omega), k]
      push_cast
      ring
    · rw [if_neg (by omega), if_pos (by omega), k]
      push_cast
      ring
  have h3 : stir N a b N (fun g ↦ (g N : ℝ)) h = Real.tanh b - (h N - h (N - 1) : ℝ) := by
    rw [stir, g1, g2, g3, g4, Front.liftRight_apply, Front.liftRight_apply, if_pos le_rfl,
      if_pos le_rfl, stepUp_eq, stepUp_eq, Real.tanh_neg]
    rcases h.step_left N with k | k
    · rw [if_pos k, if_neg (by omega), k]
      push_cast
      ring
    · rw [if_neg (by omega), if_pos (by omega), k]
      push_cast
      ring
  have h4 : ∑ y ∈ boxSites N, stir N a b y (fun g ↦ (g y : ℝ)) h =
      ∑ y : Inner N, stir N a b y (fun g ↦ (g y : ℝ)) h +
        stir N a b (-N) (fun g ↦ (g (-N) : ℝ)) h + stir N a b N (fun g ↦ (g N : ℝ)) h :=
    sum_sites hN fun y ↦ stir N a b y (fun g ↦ (g y : ℝ)) h
  rw [h4, h1, h2, h3]
  ring

/-- A rise at `y` raises the height at `y` by two. -/
theorem swing_height (hN : 0 < N) (hl : Low N h y) : swing N y (fun g ↦ (g y : ℝ)) h = 2 := by
  have h1 := raise_raised hN hl y hl.1 hl.2.1
  rw [if_pos rfl] at h1
  change ((raise N y h) y : ℝ) - h y = 2
  rw [h1]
  push_cast
  ring

theorem abs_stir_height (hN : 0 < N) (hy : y ∈ boxSites N) (a b : ℝ) (ht : Tidy N h) :
    |stir N a b y (fun g ↦ (g y : ℝ)) h| ≤ 2 := by
  have r1 : ∀ x : ℝ, 0 ≤ stepUp x ∧ stepUp x ≤ 1 := fun x ↦ by
    have h1 := stepUp_neg x
    have h2 := stepUp_nonneg (-x)
    exact ⟨stepUp_nonneg x, by linarith⟩
  have r2 : (0 ≤ raiseRate N a b y ∧ raiseRate N a b y ≤ 1) ∧
      0 ≤ lowerRate N a b y ∧ lowerRate N a b y ≤ 1 := by
    unfold raiseRate lowerRate
    split_ifs
    · exact ⟨r1 _, r1 _⟩
    · exact ⟨r1 _, r1 _⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := r2
  change |raiseRate N a b y * (((raise N y h) y : ℝ) - h y) +
    lowerRate N a b y * (((lower N y h) y : ℝ) - h y)| ≤ 2
  by_cases h1 : Low N h y
  · have h2 : ((raise N y h) y : ℝ) - h y = 2 := swing_height hN h1
    rw [h2, (raise_facts hN a b ht h1).1, sub_self, mul_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases h3 : High N h y
    · obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := lower_facts hN ht h3
      have h2 : ((raise N y (lower N y h)) y : ℝ) - (lower N y h) y = 2 := swing_height hN k3
      rw [k4] at h2
      have h5 : ((lower N y h) y : ℝ) - h y = -2 := by linarith
      rw [k1, h5, sub_self, mul_zero, zero_add]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨k1, k2⟩ := still_facts hN hy h1 h3
      rw [k1, k2, sub_self, mul_zero, mul_zero, add_zero, abs_zero]
      exact zero_le_two

theorem summable_stir_height (hN : 0 < N) (hy : y ∈ boxSites N)
    (hU : Summable fun h ↦ boxWeight N a b h * |U h|) :
    Summable fun h ↦ boxWeight N a b h * (U h * stir N a b y (fun g ↦ (g y : ℝ)) h) := by
  refine Summable.of_norm_bounded (hU.mul_left 2) fun h ↦ ?_
  by_cases ht : Tidy N h
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]
    have h1 := mul_le_mul_of_nonneg_left (abs_stir_height hN hy a b ht)
      (mul_nonneg (weight_nonneg N a b h) (abs_nonneg (U h)))
    linarith
  · exact le_of_eq (by
      rw [Front.boxWeight_of_not_tidy ht, zero_mul, zero_mul, mul_zero, norm_zero])

/-- **The influences of all sites have a known sum.** -/
theorem sum_push_height (hN : 0 < N) (hU : Summable fun h ↦ boxWeight N a b h * |U h|) :
    ∑ y ∈ boxSites N, push N a b y U (fun g ↦ (g y : ℝ)) =
      (Real.tanh a - Real.tanh b) * ∑' h, boxWeight N a b h * U h := by
  have h1 : ∀ y ∈ boxSites N, HasSum
      (fun h ↦ boxWeight N a b h * (U h * stir N a b y (fun g ↦ (g y : ℝ)) h))
      (-push N a b y U fun g ↦ (g y : ℝ)) := fun y hy ↦ by
    have h2 := summable_stir_height hN hy hU
    have h3 := h2.hasSum
    rwa [(stir_parts hN hy h2).2] at h3
  have h4 := (hasSum_sum h1).neg
  rw [sum_neg_distrib, neg_neg] at h4
  rw [← h4.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  rw [← mul_sum, ← mul_sum, sum_stir_height hN]
  ring

end GroupApproximation.Growth.Exact

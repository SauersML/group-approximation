import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

/-!
# Two ways to shuffle the blocks

A number `x < r * v * E * q * q * G` has the digits `y < r`, `u < v`, `e < E`, `b < q`, `a < q` and
`g < G`, the smallest first: `x = y + r (u + v (e + E (b + q (a + q g))))`.  A family `σ` of
permutations of the numbers below `q` gives `t = (σ a)⁻¹ b`, and

* `long σ x = y + r (u + v (a + q (e + E (g + G t))))`,
* `short σ x = y + r (a + q (u + v (e + E (g + G t))))`.

So along `long` and `short` the pair `(a, b)` runs through the graph of `a ↦ σ a t`, in runs of
length `r * v` and `r`.
-/

namespace NoQuantitativeDye

/-- The numbers of values of the six digits. -/
structure Shape where
  /-- the length of the short runs -/
  r : ℕ
  /-- the number of short runs in a long run -/
  v : ℕ
  /-- the number of rounds of long runs in a group -/
  E : ℕ
  /-- the number of letters -/
  q : ℕ
  /-- the number of groups in a phase -/
  G : ℕ
  r_pos : 0 < r
  v_pos : 0 < v
  E_pos : 0 < E
  q_pos : 0 < q
  G_pos : 0 < G

namespace Shape

variable (s : Shape) (σ : ℕ → Equiv.Perm ℕ)

/-- the number of blocks -/
def size : ℕ := s.r * s.v * s.E * s.q * s.q * s.G

/-- the digit `a` -/
def col (x : ℕ) : ℕ := x / (s.r * s.v * s.E * s.q) % s.q

/-- the digit `b` -/
def letter (x : ℕ) : ℕ := x / (s.r * s.v * s.E) % s.q

/-- the number `t` -/
def row (x : ℕ) : ℕ := (σ (s.col x)).symm (s.letter x)

/-- the order with long runs -/
def long (x : ℕ) : ℕ :=
  x % s.r + s.r * (x / s.r % s.v + s.v * (s.col x + s.q * (x / (s.r * s.v) % s.E +
    s.E * (x / (s.r * s.v * s.E * s.q * s.q) + s.G * s.row σ x))))

/-- the order with short runs -/
def short (x : ℕ) : ℕ :=
  x % s.r + s.r * (s.col x + s.q * (x / s.r % s.v + s.v * (x / (s.r * s.v) % s.E +
    s.E * (x / (s.r * s.v * s.E * s.q * s.q) + s.G * s.row σ x))))

/-! ### Digits -/

theorem mod_low {r y N : ℕ} (h : y < r) : (y + r * N) % r = y := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem div_low {r y N : ℕ} (h : y < r) : (y + r * N) / r = N := by
  rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le y) h), Nat.div_eq_of_lt h,
    Nat.zero_add]

theorem div_two {r v y u N : ℕ} (hy : y < r) (hu : u < v) :
    (y + r * (u + v * N)) / (r * v) = N := by
  rw [← Nat.div_div_eq_div_mul, div_low hy, div_low hu]

theorem div_three {r v w y u a N : ℕ} (hy : y < r) (hu : u < v) (ha : a < w) :
    (y + r * (u + v * (a + w * N))) / (r * v * w) = N := by
  rw [← Nat.div_div_eq_div_mul, div_two hy hu, div_low ha]

theorem div_four {r v w z y u a e N : ℕ} (hy : y < r) (hu : u < v) (ha : a < w) (he : e < z) :
    (y + r * (u + v * (a + w * (e + z * N)))) / (r * v * w * z) = N := by
  rw [← Nat.div_div_eq_div_mul, div_three hy hu ha, div_low he]

theorem div_five {r v w z o y u a e g N : ℕ} (hy : y < r) (hu : u < v) (ha : a < w) (he : e < z)
    (hg : g < o) :
    (y + r * (u + v * (a + w * (e + z * (g + o * N))))) / (r * v * w * z * o) = N := by
  rw [← Nat.div_div_eq_div_mul, div_four hy hu ha he, div_low hg]

theorem lt_low {r y N M : ℕ} (hy : y < r) (hN : N < M) : y + r * N < r * M :=
  calc y + r * N < r + r * N := Nat.add_lt_add_right hy _
    _ = r * (N + 1) := by ring
    _ ≤ r * M := Nat.mul_le_mul_left r hN

theorem low_inj {r y y' N N' : ℕ} (hy : y < r) (hy' : y' < r) (h : y + r * N = y' + r * N') :
    y = y' ∧ N = N' :=
  ⟨(mod_low hy).symm.trans ((congrArg (· % r) h).trans (mod_low hy')),
    (div_low hy).symm.trans ((congrArg (· / r) h).trans (div_low hy'))⟩

/-- Adding `1` to a number changes the last digit only, or there is a carry. -/
theorem succ_cases {r y y' N N' : ℕ} (hy : y < r) (hy' : y' < r)
    (h : y + r * N + 1 = y' + r * N') :
    (y' = y + 1 ∧ N' = N) ∨ (y' = 0 ∧ y + 1 = r ∧ N' = N + 1) := by
  rcases Nat.lt_or_ge (y + 1) r with h1 | h1
  · have h2 := low_inj h1 hy' ((Nat.add_right_comm y 1 (r * N)).trans h)
    exact Or.inl ⟨h2.1.symm, h2.2.symm⟩
  · have h2 : y + 1 = r := Nat.le_antisymm hy h1
    have h3 : 0 + r * (N + 1) = y' + r * N' := by
      rw [← h, ← h2]
      ring
    have h4 := low_inj (Nat.lt_of_le_of_lt (Nat.zero_le y) hy) hy' h3
    exact Or.inr ⟨h4.1.symm, h2, h4.2.symm⟩

theorem succ_two {v q u u' a a' W W' : ℕ} (hu : u < v) (hu' : u' < v) (ha : a < q) (ha' : a' < q)
    (h : u + v * (a + q * W) + 1 = u' + v * (a' + q * W')) : W' = W ∨ W' = W + 1 := by
  rcases succ_cases hu hu' h with ⟨-, c⟩ | ⟨-, -, c⟩
  · exact Or.inl (low_inj ha' ha c).2
  · rcases succ_cases ha ha' c.symm with ⟨-, c⟩ | ⟨-, -, c⟩
    · exact Or.inl c
    · exact Or.inr c

theorem dvd_one {r y Z x : ℕ} (hy : y + 1 = r) (h : x = y + r * Z) : r ∣ x + 1 := by
  subst hy h
  exact ⟨Z + 1, by ring⟩

theorem dvd_two {r v y u Z x : ℕ} (hy : y + 1 = r) (hu : u + 1 = v)
    (h : x = y + r * (u + v * Z)) : r * v ∣ x + 1 := by
  subst hy hu h
  exact ⟨Z + 1, by ring⟩

theorem dvd_three {r v w y u a Z x : ℕ} (hy : y + 1 = r) (hu : u + 1 = v) (ha : a + 1 = w)
    (h : x = y + r * (u + v * (a + w * Z))) : r * v * w ∣ x + 1 := by
  subst hy hu ha h
  exact ⟨Z + 1, by ring⟩

theorem dvd_four {r v w z y u a e Z x : ℕ} (hy : y + 1 = r) (hu : u + 1 = v) (ha : a + 1 = w)
    (he : e + 1 = z) (h : x = y + r * (u + v * (a + w * (e + z * Z)))) :
    r * v * w * z ∣ x + 1 := by
  subst hy hu ha he h
  exact ⟨Z + 1, by ring⟩

/-! ### Distances -/

theorem natAbs_eq_one {a b : ℕ} (h : a = b + 1) : ((a : ℤ) - b).natAbs = 1 := by
  omega

theorem natAbs_lt_of_div_eq {a b D : ℕ} (hD : 0 < D) (h : a / D = b / D) :
    ((a : ℤ) - b).natAbs < D := by
  have h1 := Nat.div_add_mod a D
  have h2 := Nat.mod_lt a hD
  have h3 := Nat.div_add_mod b D
  have h4 := Nat.mod_lt b hD
  rw [h] at h1
  generalize D * (b / D) = m at h1 h3
  generalize a % D = p at h1 h2
  generalize b % D = p' at h3 h4
  omega

theorem natAbs_lt_of_div_succ {a b D : ℕ} (hD : 0 < D) (h : a / D = b / D ∨ a / D = b / D + 1) :
    ((a : ℤ) - b).natAbs < 2 * D := by
  rcases h with h | h
  · have h1 := natAbs_lt_of_div_eq hD h
    omega
  · have h1 := Nat.div_add_mod a D
    have h2 := Nat.mod_lt a hD
    have h3 := Nat.div_add_mod b D
    have h4 := Nat.mod_lt b hD
    rw [h, Nat.mul_succ] at h1
    generalize D * (b / D) = m at h1 h3
    generalize a % D = p at h1 h2
    generalize b % D = p' at h3 h4
    omega

/-! ### The two orders in digits -/

variable {s σ}

theorem col_digits {y u e b a g : ℕ} (hy : y < s.r) (hu : u < s.v) (he : e < s.E) (hb : b < s.q)
    (ha : a < s.q) :
    s.col (y + s.r * (u + s.v * (e + s.E * (b + s.q * (a + s.q * g))))) = a := by
  unfold col
  rw [div_four hy hu he hb, mod_low ha]

theorem row_digits {y u e b a g : ℕ} (hy : y < s.r) (hu : u < s.v) (he : e < s.E) (hb : b < s.q)
    (ha : a < s.q) :
    s.row σ (y + s.r * (u + s.v * (e + s.E * (b + s.q * (a + s.q * g))))) = (σ a).symm b := by
  unfold row letter
  rw [col_digits hy hu he hb ha, div_three hy hu he, mod_low hb]

theorem long_digits {y u e b a g : ℕ} (hy : y < s.r) (hu : u < s.v) (he : e < s.E) (hb : b < s.q)
    (ha : a < s.q) :
    s.long σ (y + s.r * (u + s.v * (e + s.E * (b + s.q * (a + s.q * g))))) =
      y + s.r * (u + s.v * (a + s.q * (e + s.E * (g + s.G * (σ a).symm b)))) := by
  unfold long
  rw [col_digits hy hu he hb ha, row_digits hy hu he hb ha, mod_low hy, div_low hy, mod_low hu,
    div_two hy hu, mod_low he, div_five hy hu he hb ha]

theorem short_digits {y u e b a g : ℕ} (hy : y < s.r) (hu : u < s.v) (he : e < s.E) (hb : b < s.q)
    (ha : a < s.q) :
    s.short σ (y + s.r * (u + s.v * (e + s.E * (b + s.q * (a + s.q * g))))) =
      y + s.r * (a + s.q * (u + s.v * (e + s.E * (g + s.G * (σ a).symm b)))) := by
  unfold short
  rw [col_digits hy hu he hb ha, row_digits hy hu he hb ha, mod_low hy, div_low hy, mod_low hu,
    div_two hy hu, mod_low he, div_five hy hu he hb ha]

theorem exists_low (x : ℕ) {r : ℕ} (h : 0 < r) : ∃ y N, y < r ∧ x = y + r * N :=
  ⟨x % r, x / r, Nat.mod_lt x h, (Nat.mod_add_div x r).symm⟩

variable (hσ : ∀ a t, σ a t < s.q ↔ t < s.q)

include hσ

/-- A number below `s.size` and its places in both orders, written in digits. -/
theorem exists_digits {x : ℕ} (hx : x < s.size) : ∃ y u e a g t,
    y < s.r ∧ u < s.v ∧ e < s.E ∧ a < s.q ∧ g < s.G ∧ t < s.q ∧
      x = y + s.r * (u + s.v * (e + s.E * (σ a t + s.q * (a + s.q * g)))) ∧
      s.long σ x = y + s.r * (u + s.v * (a + s.q * (e + s.E * (g + s.G * t)))) ∧
      s.short σ x = y + s.r * (a + s.q * (u + s.v * (e + s.E * (g + s.G * t)))) ∧
      s.col x = a ∧ s.row σ x = t := by
  obtain ⟨y, N, hy, rfl⟩ := exists_low x s.r_pos
  obtain ⟨u, N, hu, rfl⟩ := exists_low N s.v_pos
  obtain ⟨e, N, he, rfl⟩ := exists_low N s.E_pos
  obtain ⟨b, N, hb, rfl⟩ := exists_low N s.q_pos
  obtain ⟨a, g, ha, rfl⟩ := exists_low N s.q_pos
  have hg := Nat.div_lt_of_lt_mul (show _ < s.r * s.v * s.E * s.q * s.q * s.G from hx)
  rw [div_five hy hu he hb ha] at hg
  have h1 : σ a ((σ a).symm b) = b := Equiv.apply_symm_apply _ _
  have ht : (σ a).symm b < s.q := (hσ a _).1 (by rw [h1]; exact hb)
  refine ⟨y, u, e, a, g, (σ a).symm b, hy, hu, he, ha, hg, ht, ?_, long_digits hy hu he hb ha,
    short_digits hy hu he hb ha, col_digits hy hu he hb ha, row_digits hy hu he hb ha⟩
  rw [h1]

/-- The last three digits determine `a`, `g` and `t`. -/
theorem tail_inj {a a' g g' t t' : ℕ} (ha : a < s.q) (ha' : a' < s.q) (ht : t < s.q)
    (ht' : t' < s.q)
    (h : σ a t + s.q * (a + s.q * g) = σ a' t' + s.q * (a' + s.q * g')) :
    a = a' ∧ g = g' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := low_inj ((hσ a t).2 ht) ((hσ a' t').2 ht') h
  obtain ⟨h3, h4⟩ := low_inj ha ha' h2
  subst h3
  exact ⟨rfl, h4, (σ _).injective h1⟩

/-! ### Permutations -/

theorem long_lt {x : ℕ} (hx : x < s.size) : s.long σ x < s.size := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, ht, -, h2, -, -, -⟩ := exists_digits hσ hx
  rw [h2]
  refine (lt_low hy (lt_low hu (lt_low ha (lt_low he (lt_low hg ht))))).trans_eq ?_
  unfold size
  ring

theorem short_lt {x : ℕ} (hx : x < s.size) : s.short σ x < s.size := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, ht, -, -, h3, -, -⟩ := exists_digits hσ hx
  rw [h3]
  refine (lt_low hy (lt_low ha (lt_low hu (lt_low he (lt_low hg ht))))).trans_eq ?_
  unfold size
  ring

theorem long_inj {x x' : ℕ} (hx : x < s.size) (hx' : x' < s.size)
    (h : s.long σ x = s.long σ x') : x = x' := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, -, h1, h2, -, -, -⟩ := exists_digits hσ hx
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', hg', -, h1', h2', -, -, -⟩ :=
    exists_digits hσ hx'
  rw [h2, h2'] at h
  obtain ⟨rfl, c⟩ := low_inj hy hy' h
  obtain ⟨rfl, c⟩ := low_inj hu hu' c
  obtain ⟨rfl, c⟩ := low_inj ha ha' c
  obtain ⟨rfl, c⟩ := low_inj he he' c
  obtain ⟨rfl, rfl⟩ := low_inj hg hg' c
  exact h1.trans h1'.symm

theorem short_inj {x x' : ℕ} (hx : x < s.size) (hx' : x' < s.size)
    (h : s.short σ x = s.short σ x') : x = x' := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, -, h1, -, h3, -, -⟩ := exists_digits hσ hx
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', hg', -, h1', -, h3', -, -⟩ :=
    exists_digits hσ hx'
  rw [h3, h3'] at h
  obtain ⟨rfl, c⟩ := low_inj hy hy' h
  obtain ⟨rfl, c⟩ := low_inj ha ha' c
  obtain ⟨rfl, c⟩ := low_inj hu hu' c
  obtain ⟨rfl, c⟩ := low_inj he he' c
  obtain ⟨rfl, rfl⟩ := low_inj hg hg' c
  exact h1.trans h1'.symm

theorem row_lt (x : ℕ) : s.row σ x < s.q := by
  have h : σ (s.col x) (s.row σ x) = s.letter x := Equiv.apply_symm_apply _ _
  exact (hσ _ _).1 (h.trans_lt (Nat.mod_lt _ s.q_pos))

/-- The digit `a` can be read off from the place in the order with short runs. -/
theorem col_eq_short {x : ℕ} (hx : x < s.size) : s.col x = s.short σ x / s.r % s.q := by
  obtain ⟨y, u, e, a, g, t, hy, -, -, ha, -, -, -, -, h3, h4, -⟩ := exists_digits hσ hx
  rw [h3, h4, div_low hy, mod_low ha]

theorem row_eq_short {x : ℕ} (hx : x < s.size) :
    s.row σ x = s.short σ x / (s.r * s.q * s.v * s.E * s.G) := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, -, -, -, h3, -, h5⟩ := exists_digits hσ hx
  rw [h3, h5, div_five hy ha hu he hg]

/-! ### Jumps -/

/-- From `x` to `x + 1` the place in the order with long runs changes by `1`, except at the ends of
long runs. -/
theorem long_succ {x : ℕ} (hx : x + 1 < s.size) :
    ((s.long σ (x + 1) : ℤ) - s.long σ x).natAbs = 1 ∨
      (s.r * s.v ∣ x + 1 ∧
        ((s.long σ (x + 1) : ℤ) - s.long σ x).natAbs < s.r * s.v * s.q * s.E) ∨
      s.r * s.v * s.E ∣ x + 1 := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, -, ht, h1, h2, -, -, -⟩ :=
    exists_digits hσ (Nat.lt_of_succ_lt hx)
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', -, ht', h1', h2', -, -, -⟩ :=
    exists_digits hσ hx
  have h := h1'
  rw [h1] at h
  rcases succ_cases hy hy' h with ⟨rfl, c⟩ | ⟨rfl, hr, c⟩
  · obtain ⟨rfl, c⟩ := low_inj hu' hu c
    obtain ⟨rfl, c⟩ := low_inj he' he c
    obtain ⟨rfl, rfl, rfl⟩ := tail_inj hσ ha' ha ht' ht c
    refine Or.inl (natAbs_eq_one ?_)
    rw [h2', h2]
    exact Nat.add_right_comm _ _ _
  · rcases succ_cases hu hu' c.symm with ⟨rfl, c⟩ | ⟨rfl, hv, c⟩
    · obtain ⟨rfl, c⟩ := low_inj he' he c
      obtain ⟨rfl, rfl, rfl⟩ := tail_inj hσ ha' ha ht' ht c
      refine Or.inl (natAbs_eq_one ?_)
      rw [h2', h2, ← hr]
      ring
    · rcases succ_cases he he' c.symm with ⟨rfl, c⟩ | ⟨rfl, hE, -⟩
      · obtain ⟨rfl, rfl, rfl⟩ := tail_inj hσ ha' ha ht' ht c
        refine Or.inr (Or.inl ⟨dvd_two hr hv h1, natAbs_lt_of_div_eq ?_ ?_⟩)
        · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos s.r_pos s.v_pos) s.q_pos) s.E_pos
        · rw [h2', h2, div_four hy' hu' ha he', div_four hy hu ha he]
      · exact Or.inr (Or.inr (dvd_three hr hv hE h1))

theorem of_long_succ {x x' : ℕ} (hx : x < s.size) (hx' : x' < s.size)
    (h : s.long σ x' = s.long σ x + 1) :
    ((x' : ℤ) - x).natAbs = 1 ∨
      (s.r * s.v ∣ s.long σ x + 1 ∧ ((x' : ℤ) - x).natAbs < s.r * s.v * s.E * s.q * s.q) ∨
      s.r * s.v * s.q * s.E ∣ s.long σ x + 1 := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, ht, h1, h2, -, -, -⟩ := exists_digits hσ hx
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', hg', ht', h1', h2', -, -, -⟩ :=
    exists_digits hσ hx'
  have hb := (hσ a t).2 ht
  have hb' := (hσ a' t').2 ht'
  have hD : 0 < s.r * s.v * s.E * s.q * s.q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos s.r_pos s.v_pos) s.E_pos) s.q_pos) s.q_pos
  rw [h2', h2] at h
  rcases succ_cases hy hy' h.symm with ⟨rfl, c⟩ | ⟨rfl, hr, c⟩
  · obtain ⟨rfl, c⟩ := low_inj hu' hu c
    obtain ⟨rfl, c⟩ := low_inj ha' ha c
    obtain ⟨rfl, c⟩ := low_inj he' he c
    obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
    refine Or.inl (natAbs_eq_one ?_)
    rw [h1', h1]
    exact Nat.add_right_comm _ _ _
  · rcases succ_cases hu hu' c.symm with ⟨rfl, c⟩ | ⟨rfl, hv, c⟩
    · obtain ⟨rfl, c⟩ := low_inj ha' ha c
      obtain ⟨rfl, c⟩ := low_inj he' he c
      obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
      refine Or.inl (natAbs_eq_one ?_)
      rw [h1', h1, ← hr]
      ring
    · rcases succ_cases ha ha' c.symm with ⟨rfl, c⟩ | ⟨rfl, hq, c⟩
      · obtain ⟨rfl, c⟩ := low_inj he' he c
        obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
        refine Or.inr (Or.inl ⟨dvd_two hr hv h2, natAbs_lt_of_div_eq hD ?_⟩)
        rw [h1', h1, div_five hy' hu' he' hb' ha', div_five hy hu he hb ha]
      · rcases succ_cases he he' c.symm with ⟨rfl, c⟩ | ⟨rfl, hE, -⟩
        · obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
          refine Or.inr (Or.inl ⟨dvd_two hr hv h2, natAbs_lt_of_div_eq hD ?_⟩)
          rw [h1', h1, div_five hy' hu' he' hb' ha', div_five hy hu he hb ha]
        · exact Or.inr (Or.inr (dvd_four hr hv hq hE h2))

theorem short_of_long_succ {x x' : ℕ} (hx : x < s.size) (hx' : x' < s.size)
    (h : s.long σ x' = s.long σ x + 1) :
    ((s.short σ x' : ℤ) - s.short σ x).natAbs = 1 ∨
      (s.r ∣ s.long σ x + 1 ∧
        ((s.short σ x' : ℤ) - s.short σ x).natAbs < 2 * (s.r * s.v * s.q)) := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, -, -, h2, h3, -, -⟩ := exists_digits hσ hx
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', hg', -, -, h2', h3', -, -⟩ :=
    exists_digits hσ hx'
  rw [h2', h2] at h
  rcases succ_cases hy hy' h.symm with ⟨rfl, c⟩ | ⟨rfl, hr, c⟩
  · obtain ⟨rfl, c⟩ := low_inj hu' hu c
    obtain ⟨rfl, c⟩ := low_inj ha' ha c
    obtain ⟨rfl, c⟩ := low_inj he' he c
    obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
    refine Or.inl (natAbs_eq_one ?_)
    rw [h3', h3]
    exact Nat.add_right_comm _ _ _
  · refine Or.inr ⟨dvd_one hr h2, ?_⟩
    rw [Nat.mul_right_comm s.r s.v s.q]
    refine natAbs_lt_of_div_succ (Nat.mul_pos (Nat.mul_pos s.r_pos s.q_pos) s.v_pos) ?_
    rw [h3', h3, div_three hy' ha' hu', div_three hy ha hu]
    exact succ_two hu hu' ha ha' c.symm

theorem long_of_short_succ {x x' : ℕ} (hx : x < s.size) (hx' : x' < s.size)
    (h : s.short σ x' = s.short σ x + 1) :
    ((s.long σ x' : ℤ) - s.long σ x).natAbs = 1 ∨
      (s.r ∣ s.short σ x + 1 ∧
        ((s.long σ x' : ℤ) - s.long σ x).natAbs < 2 * (s.r * s.v * s.q)) := by
  obtain ⟨y, u, e, a, g, t, hy, hu, he, ha, hg, -, -, h2, h3, -, -⟩ := exists_digits hσ hx
  obtain ⟨y', u', e', a', g', t', hy', hu', he', ha', hg', -, -, h2', h3', -, -⟩ :=
    exists_digits hσ hx'
  rw [h3', h3] at h
  rcases succ_cases hy hy' h.symm with ⟨rfl, c⟩ | ⟨rfl, hr, c⟩
  · obtain ⟨rfl, c⟩ := low_inj ha' ha c
    obtain ⟨rfl, c⟩ := low_inj hu' hu c
    obtain ⟨rfl, c⟩ := low_inj he' he c
    obtain ⟨rfl, rfl⟩ := low_inj hg' hg c
    refine Or.inl (natAbs_eq_one ?_)
    rw [h2', h2]
    exact Nat.add_right_comm _ _ _
  · refine Or.inr ⟨dvd_one hr h3, ?_⟩
    refine natAbs_lt_of_div_succ (Nat.mul_pos (Nat.mul_pos s.r_pos s.v_pos) s.q_pos) ?_
    rw [h2', h2, div_three hy' hu' ha', div_three hy hu ha]
    exact succ_two ha ha' hu hu' c.symm

end Shape

end NoQuantitativeDye

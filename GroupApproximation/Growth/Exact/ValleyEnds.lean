import GroupApproximation.Growth.Exact.Valley

/-!
# The two families of inequalities at the ends of a box

The box has the sites `-N, ..., N`.  A function `u` of the heights is `Inside N` if it only depends
on the heights in the box.  The end `e` has one neighbour `e + d` in the box, `d = 1` or `d = -1`.
It is set to the height of `e + d` plus one at the rate `(1 + c) * s`, and to this height minus one
at the rate `c * (1 - s)`, with a number `s` between `0` and `1`.  For `s = 1 / 2` it moves like a
site whose two neighbours are both `e + d`, at half the rates.  In equilibrium the step at the end
is independent of the others, and `s` is the probability that it goes up.

`Valley.edge`: this move keeps both families of `Valley c`, for functions inside the box.  The
heights beyond the end are free, so in the inequalities for the end itself they can be chosen as
needed.  The only new case is `skew` at the neighbour of the end, which needs a chain of three
inequalities.
-/

set_option autoImplicit false

open Finset Function

namespace GroupApproximation.Growth.Exact

/-- `u` depends on the heights at the sites `-N, ..., N` only. -/
def Inside (N : ℤ) (u : (ℤ → ℤ) → ℝ) : Prop :=
  ∀ h g : ℤ → ℤ, (∀ s, -N ≤ s → s ≤ N → h s = g s) → u h = u g

/-- `e` is an end of the box, and `e + d` is its neighbour in the box. -/
def IsEnd (N e d : ℤ) : Prop :=
  e = -N ∧ d = 1 ∨ e = N ∧ d = -1

/-- The move of the end `e`. -/
def edge (c s : ℝ) (e d : ℤ) (u : (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) : ℝ :=
  (1 + c) * s * u (update h e (h (e + d) + 1)) + c * (1 - s) * u (update h e (h (e + d) - 1))

variable {c s : ℝ} {u : (ℤ → ℤ) → ℝ} {N e d : ℤ} {h : ℤ → ℤ} {w y z a b : ℤ}

theorem long_int : Long ℤ := fun k h0 _ ↦ by
  have h1 : (0 : ℤ) < k := by exact_mod_cast h0
  exact h1.ne'

theorem IsEnd.dir (hE : IsEnd N e d) : d = 1 ∨ d = -1 := by
  unfold IsEnd at hE
  omega

/-! ### The terms with given heights -/

theorem edge_terms {v p m : ℤ} (hv : h (e + d) = v) (hp : p = v + 1) (hm : m = v - 1) :
    edge c s e d u h =
      (1 + c) * s * u (update h e p) + c * (1 - s) * u (update h e m) := by
  subst hv hp hm
  rfl

theorem mixed_terms {p m p' m' : ℤ} (hp : p = a + 1) (hm : m = a - 1) (hp' : p' = b + 1)
    (hm' : m' = b - 1) (h : ℤ → ℤ) (y z : ℤ) (u : (ℤ → ℤ) → ℝ) :
    mixed h y z a b u = u (update (update h y p) z p') + u (update (update h y m) z m') -
      (u (update (update h y p) z m') + u (update (update h y m) z p')) := by
  subst hp hm hp' hm'
  rfl

theorem skew_terms {s t s' t' : ℤ} (hs : s = b + 1) (ht : t = b + 2) (hs' : s' = b - 1)
    (ht' : t' = b - 2) (c : ℝ) (h : ℤ → ℤ) (w d : ℤ) (u : (ℤ → ℤ) → ℝ) :
    skew c h w d b u = (1 + c) * (u (three h w d s s t) - u (three h w d s s b)) -
      c * (u (three h w d s' s' b) - u (three h w d s' s' t')) := by
  have e1 : b + 1 + 1 = t := by omega
  have e2 : b + 1 - 1 = b := by omega
  have e3 : b - 1 + 1 = b := by omega
  have e4 : b - 1 - 1 = t' := by omega
  unfold skew
  rw [e1, e2, e3, e4, ← hs, ← hs']

theorem up_nonneg (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1) : 0 ≤ (1 + c) * s :=
  mul_nonneg (by linarith) hs.1

theorem down_nonneg (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1) : 0 ≤ c * (1 - s) :=
  mul_nonneg hc (sub_nonneg.2 hs.2)

theorem all_nonneg (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1) : 0 ≤ (1 + c) * s + c * (1 - s) :=
  add_nonneg (up_nonneg hc hs) (down_nonneg hc hs)

/-! ### Outside the box -/

theorem Inside.mixed_left (hI : Inside N u) (hy : y < -N ∨ N < y) :
    mixed h y z a b u = 0 := by
  have k : ∀ α β : ℤ, u (update (update h y α) z β) = u (update h z β) := fun α β ↦
    hI _ _ fun s h1 h2 ↦ by
      by_cases hs : s = z
      · rw [hs, update_self, update_self]
      · rw [update_of_ne hs, update_of_ne hs, update_of_ne (by omega)]
  unfold mixed
  rw [k, k, k, k]
  ring

theorem Inside.skew_zero (hI : Inside N u) (hw : w < -N ∨ N < w) : skew c h w d b u = 0 := by
  have k : ∀ ζ η ω ω' : ℤ, u (three h w d ζ η ω) = u (three h w d ζ η ω') := fun ζ η ω ω' ↦
    hI _ _ fun s h1 h2 ↦ by
      have hs : s ≠ w := by omega
      unfold three
      rw [update_of_ne hs, update_of_ne hs]
  unfold skew
  rw [k (b + 1) (b + 1) (b + 1 + 1) (b + 1 - 1), k (b - 1) (b - 1) (b - 1 + 1) (b - 1 - 1)]
  ring

/-! ### The end as a site that can always move -/

/-- The mixed difference at the end and at another site: no condition beyond the end. -/
theorem Valley.mixed_end (hu : Valley c u) (hI : Inside N u) (hE : IsEnd N e d)
    (h1 : h (e + d) = a) (z0 : z ≠ e) (z1 : z ≠ e + d) (z2 : -N ≤ z) (z3 : z ≤ N)
    (e3 : h (z - d) = b) (e4 : h (z + d) = b) : 0 ≤ mixed h e z a b u := by
  have hd := hE.dir
  unfold IsEnd at hE
  have k : ∀ α β : ℤ, u (update (update (update h (e - d) a) e α) z β) =
      u (update (update h e α) z β) := fun α β ↦ hI _ _ fun s h1 h2 ↦ by
    simp only [update_apply]
    split_ifs <;> first | rfl | omega
  have m := hu.mixed_dir (h := update h (e - d) a) (y := e) (z := z) (a := a) (b := b) hd z0 z1
    (by omega) (update_self _ _ _) (by rw [update_of_ne (by omega)]; exact h1)
    (by rw [update_of_ne (by omega)]; exact e3) (by rw [update_of_ne (by omega)]; exact e4)
  unfold mixed at m ⊢
  rwa [k, k, k, k] at m

/-- The skew difference at the end, written with the heights at the end, at its neighbour `w` and at
the next site `w + d`. -/
theorem Valley.skew_end (hu : Valley c u) (hI : Inside N u) (hE : IsEnd N (w - d) d)
    (h : ℤ → ℤ) {v s t s' t' : ℤ} (hs : s = v + 1) (ht : t = v + 2) (hs' : s' = v - 1)
    (ht' : t' = v - 2) :
    0 ≤ (1 + c) * (u (three h w d t v s) - u (three h w d v v s)) -
      c * (u (three h w d v v s') - u (three h w d t' v s')) := by
  have hd := hE.dir
  unfold IsEnd at hE
  have k : ∀ ζ ω : ℤ, u (three (update (update h (w + d) v) (w - d - d - d) v) (w - d) d ζ ζ ω) =
      u (three h w d ω v ζ) := fun ζ ω ↦ hI _ _ fun s h1 h2 ↦ by
    simp only [three, update_apply]
    split_ifs <;> first | rfl | omega
  have m := hu.skew_dir (h := update (update h (w + d) v) (w - d - d - d) v) (w := w - d) (b := v)
    long_int hd (update_self _ _ _)
    (by rw [update_of_ne (by omega), show w - d + d + d = w + d by ring, update_self])
  rwa [skew_terms hs ht hs' ht', k, k, k, k] at m

/-! ### The mixed difference after a move of the end -/

theorem mixed_edge_self (hE : IsEnd N e d) (z0 : z ≠ e) (z1 : z ≠ e + d) (e2 : h (e + d) = a) :
    0 ≤ mixed h e z a b (edge c s e d u) := by
  have hd := hE.dir
  have m : ∀ α β : ℤ, edge c s e d u (update (update h e α) z β) =
      (1 + c) * s * u (update (update h e (a + 1)) z β) +
        c * (1 - s) * u (update (update h e (a - 1)) z β) := fun α β ↦ by
    rw [edge_terms ((pair_apply (by omega) z1.symm α β h).trans e2) rfl rfl,
      upd_comm z0 β (a + 1) (update h e α), upd_comm z0 β (a - 1) (update h e α), upd_idem,
      upd_idem]
  unfold mixed
  rw [m, m, m, m]
  exact le_of_eq (by ring)

theorem Valley.mixed_edge_next (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u)
    (hE : IsEnd N e d) (z0 : z ≠ e) (z1 : z ≠ e + d) (z2 : -N ≤ z) (z3 : z ≤ N)
    (z4 : z ≠ e + d + d) (e1 : h e = a) (e2 : h (e + d + d) = a) (e3 : h (z - d) = b)
    (e4 : h (z + d) = b) : 0 ≤ mixed h (e + d) z a b (edge c s e d u) := by
  have hd := hE.dir
  have ed : e ≠ e + d := by omega
  have ev : ∀ α β p m : ℤ, p = α + 1 → m = α - 1 →
      edge c s e d u (update (update h (e + d) α) z β) =
        (1 + c) * s * u (update (update (update h (e + d) α) e p) z β) +
          c * (1 - s) * u (update (update (update h (e + d) α) e m) z β) := fun α β p m hp hm ↦ by
    rw [edge_terms (by rw [update_of_ne z1.symm, update_self]) hp hm,
      upd_comm z0 β p (update h (e + d) α), upd_comm z0 β m (update h (e + d) α)]
  have f : ∀ α β : ℤ, update (update (update h (e + d) α) e a) z β =
      update (update h (e + d) α) z β := fun α β ↦ by
    rw [upd_same (f := update h (e + d) α) (s := e) (by rw [update_of_ne ed, e1])]
  have k : ∀ α : ℤ, 0 ≤ mixed (update h (e + d) α) e z α b u := fun α ↦
    hu.mixed_end hI hE (update_self _ _ _) z0 z1 z2 z3
      (by rw [update_of_ne (by omega)]; exact e3) (by rw [update_of_ne (by omega)]; exact e4)
  have k1 := mul_nonneg (up_nonneg hc hs) (k (a + 1))
  have k2 := mul_nonneg (down_nonneg hc hs) (k (a - 1))
  have m := mul_nonneg (all_nonneg hc hs) (hu.mixed_dir (h := h) (y := e + d) (z := z)
    (a := a) (b := b) hd z1 z4 (by omega) (by rw [add_sub_cancel_right]; exact e1) e2 e3 e4)
  rw [mixed_terms (p := a + 2) (m := a) (by ring) (by ring) rfl rfl, f, f] at k1
  rw [mixed_terms (p := a) (m := a - 2) (by ring) (by ring) rfl rfl, f, f] at k2
  unfold mixed at m ⊢
  rw [ev (a + 1) (b + 1) (a + 2) a (by ring) (by ring), ev (a - 1) (b - 1) a (a - 2) (by ring)
    (by ring), ev (a + 1) (b - 1) (a + 2) a (by ring) (by ring), ev (a - 1) (b + 1) a (a - 2)
    (by ring) (by ring), f, f, f, f]
  linarith

theorem Valley.mixed_edge_far (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hE : IsEnd N e d) (y0 : y ≠ e)
    (y1 : y ≠ e + d) (y2 : -N ≤ y) (y3 : y ≤ N) (z0 : z ≠ e) (z1 : z ≠ e + d) (z2 : -N ≤ z)
    (z3 : z ≤ N) (h0 : z ≠ y) (h1 : z ≠ y + d) (h2 : y ≠ z + d) (e1 : h (y - d) = a)
    (e2 : h (y + d) = a) (e3 : h (z - d) = b) (e4 : h (z + d) = b) :
    0 ≤ mixed h y z a b (edge c s e d u) := by
  have hd := hE.dir
  unfold IsEnd at hE
  have m : ∀ α β : ℤ, edge c s e d u (update (update h y α) z β) =
      (1 + c) * s * u (update (update (update h e (h (e + d) + 1)) y α) z β) +
        c * (1 - s) * u (update (update (update h e (h (e + d) - 1)) y α) z β) := fun α β ↦ by
    rw [edge_terms (pair_apply y1.symm z1.symm α β h) rfl rfl, upd_pull y0.symm z0.symm,
      upd_pull y0.symm z0.symm]
  have k : ∀ v : ℤ, 0 ≤ mixed (update h e v) y z a b u := fun v ↦
    hu.mixed_dir hd h0 h1 h2 (by rw [update_of_ne (by omega)]; exact e1)
      (by rw [update_of_ne (by omega)]; exact e2) (by rw [update_of_ne (by omega)]; exact e3)
      (by rw [update_of_ne (by omega)]; exact e4)
  have k1 := mul_nonneg (up_nonneg hc hs) (k (h (e + d) + 1))
  have k2 := mul_nonneg (down_nonneg hc hs) (k (h (e + d) - 1))
  unfold mixed at k1 k2 ⊢
  rw [m, m, m, m]
  linarith

/-- The case in which the first site is the end or its neighbour, and the case in which neither site
is. -/
theorem Valley.mixed_edge_half (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u)
    (hE : IsEnd N e d) (y2 : -N ≤ y) (y3 : y ≤ N) (z2 : -N ≤ z) (z3 : z ≤ N)
    (hz : (z ≠ e ∧ z ≠ e + d) ∨ y = e ∨ y = e + d) (h0 : z ≠ y) (h1 : z ≠ y + d) (h2 : y ≠ z + d)
    (e1 : h (y - d) = a) (e2 : h (y + d) = a) (e3 : h (z - d) = b) (e4 : h (z + d) = b) :
    0 ≤ mixed h y z a b (edge c s e d u) := by
  have hd := hE.dir
  by_cases y0 : y = e
  · subst y0
    exact mixed_edge_self hE h0 h1 e2
  by_cases y1 : y = e + d
  · subst y1
    rw [add_sub_cancel_right] at e1
    exact hu.mixed_edge_next hc hs hI hE (by omega) h0 z2 z3 h1 e1 e2 e3 e4
  · have hz' : z ≠ e ∧ z ≠ e + d := by omega
    exact hu.mixed_edge_far hc hs hE y0 y1 y2 y3 hz'.1 hz'.2 z2 z3 h0 h1 h2 e1 e2 e3 e4

theorem Valley.mixed_edge (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u) (hE : IsEnd N e d)
    (y2 : -N ≤ y) (y3 : y ≤ N) (z2 : -N ≤ z) (z3 : z ≤ N) (h0 : z ≠ y) (h1 : z ≠ y + d)
    (h2 : y ≠ z + d) (e1 : h (y - d) = a) (e2 : h (y + d) = a) (e3 : h (z - d) = b)
    (e4 : h (z + d) = b) : 0 ≤ mixed h y z a b (edge c s e d u) := by
  by_cases hz : (z ≠ e ∧ z ≠ e + d) ∨ y = e ∨ y = e + d
  · exact hu.mixed_edge_half hc hs hI hE y2 y3 z2 z3 hz h0 h1 h2 e1 e2 e3 e4
  · rw [mixed_symm h0.symm]
    exact hu.mixed_edge_half hc hs hI hE z2 z3 y2 y3 (by omega) h0.symm h2 h1 e3 e4 e1 e2

/-! ### The skew difference after a move of the end -/

theorem skew_edge_self (hE : IsEnd N e d) : 0 ≤ skew c h e d b (edge c s e d u) := by
  have hd := hE.dir
  have m : ∀ ζ ω : ℤ, edge c s e d u (three h e d ζ ζ ω) =
      (1 + c) * s * u (three h e d ζ ζ (ζ + 1)) + c * (1 - s) * u (three h e d ζ ζ (ζ - 1)) :=
    fun ζ ω ↦ by
    rw [edge_terms (three_right long_int hd h e ζ ζ ω) rfl rfl]
    unfold three
    rw [upd_idem, upd_idem]
  unfold skew
  rw [m (b + 1) (b + 1 + 1), m (b + 1) (b + 1 - 1), m (b - 1) (b - 1 + 1), m (b - 1) (b - 1 - 1)]
  exact le_of_eq (by ring)

/-- The site is the neighbour of the end. -/
theorem Valley.skew_edge_next (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u) (hN : 1 ≤ N)
    (hE : IsEnd N (w - d) d) (e1 : h (w - d - d) = b) (e2 : h (w + d + d) = b) :
    0 ≤ skew c h w d b (edge c s (w - d) d u) := by
  have hd := hE.dir
  have hE' := hE
  unfold IsEnd at hE'
  have ev : ∀ ζ η ω p m : ℤ, p = ω + 1 → m = ω - 1 → edge c s (w - d) d u (three h w d ζ η ω) =
      (1 + c) * s * u (three h w d p η ω) + c * (1 - s) * u (three h w d m η ω) :=
        fun ζ η ω p m hp hm ↦ by
    have s' : ∀ v : ℤ, update (three h w d ζ η ω) (w - d) v = three h w d v η ω := fun v ↦ by
      unfold three
      rw [upd_comm (by omega : w ≠ w - d) ω v, upd_comm (by omega : w + d ≠ w - d) η v, upd_idem]
    rw [edge_terms (by rw [sub_add_cancel]; exact three_mid h w d ζ η ω) hp hm, s', s']
  have q := mul_nonneg (all_nonneg hc hs) (hu.skew_dir long_int hd e1 e2)
  have s' : ∀ α β : ℤ, update (update (update h w b) (w - d) α) (w + d) β = three h w d α β b :=
    fun α β ↦ by
      unfold three
      exact (upd_pull (by omega) (by omega) α β b h).symm
  have k2 := hu.mixed_end (h := update h w b) (z := w + d) (a := b) (b := b) hI hE
    (by rw [sub_add_cancel, update_self]) (by omega) (by omega) (by omega) (by omega)
    (by rw [add_sub_cancel_right, update_self]) (by rw [update_of_ne (by omega)]; exact e2)
  have k2' := mul_nonneg (mul_nonneg hc (by linarith : 0 ≤ 1 + c)) k2
  have k1 := mul_nonneg (up_nonneg hc hs) (hu.skew_end hI hE h (v := b + 1) (s := b + 2)
    (t := b + 3) (s' := b) (t' := b - 1) (by ring) (by ring) (by ring) (by ring))
  have k3 := mul_nonneg (down_nonneg hc hs) (hu.skew_end hI hE h (v := b - 1) (s := b) (t := b + 1)
    (s' := b - 2) (t' := b - 3) (by ring) (by ring) (by ring) (by ring))
  unfold mixed at k2'
  rw [s', s', s', s'] at k2'
  rw [skew_terms (s := b + 1) (t := b + 2) (s' := b - 1) (t' := b - 2) rfl rfl rfl rfl] at q ⊢
  rw [ev (b + 1) (b + 1) (b + 2) (b + 3) (b + 1) (by ring) (by ring),
    ev (b + 1) (b + 1) b (b + 1) (b - 1) rfl rfl, ev (b - 1) (b - 1) b (b + 1) (b - 1) rfl rfl,
    ev (b - 1) (b - 1) (b - 2) (b - 1) (b - 3) (by ring) (by ring)]
  linarith

/-- The site is the second site from the end. -/
theorem Valley.skew_edge_second (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u)
    (hE : IsEnd N (w - d - d) d) (w2 : -N ≤ w) (w3 : w ≤ N) (e1 : h (w - d - d) = b)
    (e2 : h (w + d + d) = b) : 0 ≤ skew c h w d b (edge c s (w - d - d) d u) := by
  have hd := hE.dir
  have ev : ∀ ζ η ω p m : ℤ, p = ζ + 1 → m = ζ - 1 → edge c s (w - d - d) d u (three h w d ζ η ω) =
      (1 + c) * s * u (update (three h w d ζ η ω) (w - d - d) p) +
        c * (1 - s) * u (update (three h w d ζ η ω) (w - d - d) m) := fun ζ η ω p m hp hm ↦
    edge_terms (by rw [sub_add_cancel]; exact three_left long_int hd h w ζ η ω) hp hm
  have f : ∀ ζ η ω : ℤ, update (three h w d ζ η ω) (w - d - d) b = three h w d ζ η ω :=
    fun ζ η ω ↦ upd_same
      ((three_apply (by omega) (by omega) (by omega) h ζ η ω).trans e1)
  have s' : ∀ ζ α β : ℤ, update (update (update (update h (w - d) ζ) (w + d) ζ) (w - d - d) α) w β =
      update (three h w d ζ ζ β) (w - d - d) α := fun ζ α β ↦ by
    unfold three
    rw [upd_comm (by omega : w - d - d ≠ w) α β]
  have k : ∀ ζ : ℤ, 0 ≤ mixed (update (update h (w - d) ζ) (w + d) ζ) (w - d - d) w ζ ζ u :=
    fun ζ ↦ hu.mixed_end hI hE
      (by rw [sub_add_cancel, update_of_ne (by omega), update_self]) (by omega) (by omega) w2 w3
      (by rw [update_of_ne (by omega), update_self]) (update_self _ _ _)
  have hc' : 0 ≤ 1 + c := by linarith
  have k1 := mul_nonneg (mul_nonneg hc' (up_nonneg hc hs)) (k (b + 1))
  have k3 := mul_nonneg (mul_nonneg hc (down_nonneg hc hs)) (k (b - 1))
  have q := mul_nonneg (all_nonneg hc hs) (hu.skew_dir long_int hd e1 e2)
  rw [mixed_terms (p := b + 2) (m := b) (p' := b + 2) (m' := b) (by ring) (by ring) (by ring)
    (by ring), s', s', s', s', f, f] at k1
  rw [mixed_terms (p := b) (m := b - 2) (p' := b) (m' := b - 2) (by ring) (by ring) (by ring)
    (by ring), s', s', s', s', f, f] at k3
  rw [skew_terms (s := b + 1) (t := b + 2) (s' := b - 1) (t' := b - 2) rfl rfl rfl rfl] at q ⊢
  rw [ev (b + 1) (b + 1) (b + 2) (b + 2) b (by ring) (by ring),
    ev (b + 1) (b + 1) b (b + 2) b (by ring) (by ring),
    ev (b - 1) (b - 1) b b (b - 2) (by ring) (by ring),
    ev (b - 1) (b - 1) (b - 2) b (b - 2) (by ring) (by ring), f, f, f, f]
  linarith

theorem Valley.skew_edge_far (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hE : IsEnd N e d) (w0 : w ≠ e)
    (w1 : w ≠ e + d) (w4 : w ≠ e + d + d) (w2 : -N ≤ w) (w3 : w ≤ N) (e1 : h (w - d - d) = b)
    (e2 : h (w + d + d) = b) : 0 ≤ skew c h w d b (edge c s e d u) := by
  have hd := hE.dir
  unfold IsEnd at hE
  have m : ∀ ζ η ω : ℤ, edge c s e d u (three h w d ζ η ω) =
      (1 + c) * s * u (three (update h e (h (e + d) + 1)) w d ζ η ω) +
        c * (1 - s) * u (three (update h e (h (e + d) - 1)) w d ζ η ω) := fun ζ η ω ↦ by
    have s' : ∀ v : ℤ, update (three h w d ζ η ω) e v = three (update h e v) w d ζ η ω := fun v ↦ by
      unfold three
      rw [upd_comm w0 ω v, upd_pull (by omega : e ≠ w - d) (by omega : e ≠ w + d)]
    rw [edge_terms (three_apply (by omega) (by omega) w1.symm h ζ η ω) rfl rfl, s', s']
  have k : ∀ v : ℤ, 0 ≤ skew c (update h e v) w d b u := fun v ↦
    hu.skew_dir long_int hd (by rw [update_of_ne (by omega)]; exact e1)
      (by rw [update_of_ne (by omega)]; exact e2)
  have k1 := mul_nonneg (up_nonneg hc hs) (k (h (e + d) + 1))
  have k2 := mul_nonneg (down_nonneg hc hs) (k (h (e + d) - 1))
  unfold skew at k1 k2 ⊢
  rw [m, m, m, m]
  linarith

theorem Valley.skew_edge (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u) (hN : 1 ≤ N)
    (hE : IsEnd N e d) (w2 : -N ≤ w) (w3 : w ≤ N) (e1 : h (w - d - d) = b)
    (e2 : h (w + d + d) = b) : 0 ≤ skew c h w d b (edge c s e d u) := by
  by_cases w0 : w = e
  · subst w0
    exact skew_edge_self hE
  by_cases w1 : w = e + d
  · obtain rfl : e = w - d := by omega
    exact hu.skew_edge_next hc hs hI hN hE e1 e2
  by_cases w4 : w = e + d + d
  · obtain rfl : e = w - d - d := by omega
    exact hu.skew_edge_second hc hs hI hE w2 w3 e1 e2
  exact hu.skew_edge_far hc hs hE w0 w1 w4 w2 w3 e1 e2

/-! ### Both families -/

theorem Inside.edge (hI : Inside N u) (hN : 1 ≤ N) (hE : IsEnd N e d) :
    Inside N (edge c s e d u) := by
  intro h g hg
  unfold IsEnd at hE
  have k : ∀ v : ℤ, u (update h e v) = u (update g e v) := fun v ↦ hI _ _ fun s h1 h2 ↦ by
    by_cases hs : s = e
    · rw [hs, update_self, update_self]
    · rw [update_of_ne hs, update_of_ne hs]
      exact hg s h1 h2
  unfold Exact.edge
  rw [hg (e + d) (by omega) (by omega), k, k]

theorem Inside.turn (hI : Inside N u) {x : ℤ} (h1 : -N < x) (h2 : x < N) :
    Inside N (turn c x u) := by
  intro h g hg
  have k : ∀ v : ℤ, u (update h x v) = u (update g x v) := fun v ↦ hI _ _ fun s h3 h4 ↦ by
    by_cases hs : s = x
    · rw [hs, update_self, update_self]
    · rw [update_of_ne hs, update_of_ne hs]
      exact hg s h3 h4
  have g1 := hg (x - 1) (by omega) (by omega)
  have g2 := hg (x + 1) (by omega) (by omega)
  by_cases e : h (x - 1) = h (x + 1)
  · rw [turn_move (Or.inl rfl) e rfl, turn_move (Or.inl rfl) ((g1.symm.trans e).trans g2) rfl, k, k,
      g2]
  · rw [turn_stay (Or.inl rfl) e, turn_stay (Or.inl rfl) (by rw [← g1, ← g2]; exact e), hI h g hg]

/-- **The move of an end keeps both families.** -/
theorem Valley.edge (hu : Valley c u) (hc : 0 ≤ c) (hs : 0 ≤ s ∧ s ≤ 1)
    (hI : Inside N u) (hN : 1 ≤ N)
    (hE : IsEnd N e d) : Valley c (edge c s e d u) := by
  have hI' : Inside N (Exact.edge c s e d u) := hI.edge hN hE
  constructor
  · intro h y z a b h0 h1 h2 e1 e2 e3 e4
    by_cases hy : y < -N ∨ N < y
    · exact (hI'.mixed_left hy).ge
    by_cases hz : z < -N ∨ N < z
    · rw [mixed_symm h0.symm]
      exact (hI'.mixed_left hz).ge
    rcases hE.dir with rfl | rfl
    · exact hu.mixed_edge hc hs hI hE (by omega) (by omega) (by omega) (by omega) h0 h1 h2 e1 e2
        e3 e4
    · exact hu.mixed_edge hc hs hI hE (by omega) (by omega) (by omega) (by omega) h0 (by omega)
        (by omega) (by rwa [sub_neg_eq_add]) (by rwa [← sub_eq_add_neg])
        (by rwa [sub_neg_eq_add]) (by rwa [← sub_eq_add_neg])
  · intro h w b e1 e2
    by_cases hw : w < -N ∨ N < w
    · exact (hI'.skew_zero hw).ge
    rcases hE.dir with rfl | rfl
    · exact hu.skew_edge hc hs hI hN hE (by omega) (by omega) e1 e2
    · rw [← skew_neg long_int]
      exact hu.skew_edge hc hs hI hN hE (by omega) (by omega)
        (by rwa [sub_neg_eq_add, sub_neg_eq_add]) (by rwa [← sub_eq_add_neg, ← sub_eq_add_neg])

/-! ### Sums -/

theorem Valley.add {u' : (ℤ → ℤ) → ℝ} (hu : Valley c u) (hu' : Valley c u') :
    Valley c fun h ↦ u h + u' h where
  mixed_nonneg h y z a b h0 h1 h2 e1 e2 e3 e4 := by
    have k := add_nonneg (hu.mixed_nonneg h0 h1 h2 e1 e2 e3 e4)
      (hu'.mixed_nonneg h0 h1 h2 e1 e2 e3 e4)
    dsimp only [mixed] at k ⊢
    linarith
  skew_nonneg h w b e1 e2 := by
    have k := add_nonneg (hu.skew_nonneg e1 e2) (hu'.skew_nonneg e1 e2)
    dsimp only [skew] at k ⊢
    linarith

theorem Valley.mul_left (hu : Valley c u) {r : ℝ} (hr : 0 ≤ r) : Valley c fun h ↦ r * u h where
  mixed_nonneg h y z a b h0 h1 h2 e1 e2 e3 e4 := by
    have k := mul_nonneg hr (hu.mixed_nonneg h0 h1 h2 e1 e2 e3 e4)
    dsimp only [mixed] at k ⊢
    linarith
  skew_nonneg h w b e1 e2 := by
    have k := mul_nonneg hr (hu.skew_nonneg e1 e2)
    dsimp only [skew] at k ⊢
    linarith

theorem Valley.sum {ι : Type*} (s : Finset ι) {f : ι → (ℤ → ℤ) → ℝ} (hf : ∀ i ∈ s, Valley c (f i)) :
    Valley c fun h ↦ ∑ i ∈ s, f i h where
  mixed_nonneg h y z a b h0 h1 h2 e1 e2 e3 e4 := by
    have k := sum_nonneg fun i (hi : i ∈ s) ↦ (hf i hi).mixed_nonneg h0 h1 h2 e1 e2 e3 e4
    dsimp only [mixed] at k ⊢
    rwa [sum_sub_distrib, sum_add_distrib, sum_add_distrib] at k
  skew_nonneg h w b e1 e2 := by
    have k := sum_nonneg fun i (hi : i ∈ s) ↦ (hf i hi).skew_nonneg e1 e2
    dsimp only [skew] at k ⊢
    rwa [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib] at k

end GroupApproximation.Growth.Exact

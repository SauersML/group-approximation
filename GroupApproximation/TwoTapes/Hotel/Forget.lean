import GroupApproximation.TwoTapes.Hotel.Numbers

/-!
# Copies are free, and each average forgets the other rooms

The lemma "Copies are free" with both of its parts, and its proof as in the text (version 14).  Let `O_i` be the moves
that run a program `s` in one other room than `i`, or in all rooms but room `i` (`D.other i`), let `M_i` be the average
of the maps `(1 + g) / 2` over all `g` in `O_i`, and `Λ_i = M_i ^ q` (`D.Lam q i`).

| in the text | in Lean |
|---|---|
| (forget): `‖(1 - g) M_i^q v‖ ≤ ε ‖v‖` for all `g` in `O_i`, if `q` is large | `halves_forget`, `exists_forgetExact` |
| the principle `2 ⟨y, (1 - g) w⟩ = ⟨(1 - g) y, (1 - g) w⟩` | `Flip.two_inner` |
| the parts `y_i` fit side by side into the single `v_∞` | `side_by_side` |
| the choice of `ε`, before that of `q` | `exists_eps` |
| part (i) in models, for all lists and for all matrices | `Approx.forget_of_exact`, `ForgetOne` |
| parts (i) and (ii) with `K = (l² + 1) |S|` | `copies_forget` |

In the text each factor of a product acts through its own matrix.  In Lean each product is one element of `A` and acts
through the matrix of this element.  In a good model the difference is as small as we like.  So in the text part (i)
holds at every term of a model, and in Lean in every model that is good enough.
-/

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### A high power of the average forgets -/

section Power

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The principle.**  What a move `R` with square `1` hardly disturbs is nearly perpendicular to all that it
disturbs. -/
theorem Flip.two_inner {R : Module.End ℝ H} (h : Flip R) (y w : H) :
    2 * ⟪y, w - R w⟫_ℝ = ⟪y - R y, w - R w⟫_ℝ := by
  have h1 : ⟪R y, R w⟫_ℝ = ⟪y, w⟫_ℝ := by rw [h.symm, h.sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h.symm]
  ring

/-- If `R` moves `y` by at most `a`, and `w - R w` has length at most `b`, then their inner product is at most
`a b / 2`. -/
theorem Flip.abs_inner_le {R : Module.End ℝ H} (h : Flip R) {y w : H} {a b : ℝ} (hy : ‖y - R y‖ ≤ a)
    (hw : ‖w - R w‖ ≤ b) : 2 * |⟪y, w - R w⟫_ℝ| ≤ a * b := by
  have h1 : 2 * |⟪y, w - R w⟫_ℝ| = |⟪y - R y, w - R w⟫_ℝ| := by
    rw [← h.two_inner, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [h1]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hy hw (norm_nonneg _) ((norm_nonneg _).trans hy))

/-- **(forget).**  None of the moves `R k` disturbs `M ^ q v` much, where `M` is the average of the maps
`(1 + R k) / 2`. -/
theorem halves_forget {κ : Type} [Fintype κ] [Nonempty κ] {R : κ → Module.End ℝ H} (hR : ∀ k, Flip (R k)) (q : ℕ)
    (k : κ) (v : H) :
    ‖(halves R ^ q) v - R k ((halves R ^ q) v)‖ ^ 2 ≤ 4 * Fintype.card κ / (2 * q + 1) * ‖v‖ ^ 2 := by
  have hq : (0 : ℝ) < 2 * q + 1 := by positivity
  have h1 := halves_gap hR k ((halves R ^ q) v)
  have h2 := pow_gap (halves_symm hR) (halves_nonneg hR) (halves_le_one hR) q v
  have h3 : ⟪(halves R ^ q) v, (halves R ^ q) v - halves R ((halves R ^ q) v)⟫_ℝ ≤ ‖v‖ ^ 2 / (2 * q + 1) :=
    (le_div_iff₀' hq).2 h2
  have h4 : (0 : ℝ) ≤ 4 * Fintype.card κ := by positivity
  exact (h1.trans (mul_le_mul_of_nonneg_left h3 h4)).trans_eq (by ring)

theorem exists_large (m : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, m / (2 * q + 1) ≤ ε := by
  obtain ⟨q, hq⟩ := exists_nat_ge (m / ε)
  have h1 : (0 : ℝ) < 2 * q + 1 := by positivity
  have h2 : m ≤ q * ε := (div_le_iff₀ hε).1 hq
  have h3 : 0 ≤ (q : ℝ) * ε := by positivity
  exact ⟨q, (div_le_iff₀ h1).2 (by linarith)⟩

/-- **Many rooms fit side by side.**  `A i` runs a program in room `i`, `B` runs it in all rooms at once and `R i` in
all rooms but room `i`; `L i` nearly forgets the other rooms.  Then the parts `L i Z - A i (L i Z)` are nearly
perpendicular, and their squares add up to at most that of `Z - B Z`, up to a small error. -/
theorem side_by_side {I : Type} [Fintype I] [DecidableEq I] {A R L : I → Module.End ℝ H} {B : Module.End ℝ H}
    (hA : ∀ i, Flip (A i)) (hF : ∀ i, Flip (R i)) (hR : ∀ i v, R i (A i v) = B v)
    (hp : ∀ i u, ‖L i u‖ ^ 2 ≤ ⟪L i u, u⟫_ℝ) (hc : ∀ i v, L i (A i v) = A i (L i v)) {ε c : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ i k, k ≠ i → ∀ v, ‖L i v - A k (L i v)‖ ≤ ε * ‖v‖)
    (h2 : ∀ i v, ‖L i v - R i (L i v)‖ ≤ ε * ‖v‖)
    {Z : H} (hZ : ∀ i, ‖Z - A i Z‖ ≤ c) (hB : ‖Z - B Z‖ ≤ c) :
    ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2
      ≤ ‖Z - B Z‖ ^ 2 + (Fintype.card I ^ 2 + 2 * Fintype.card I) * (ε * c ^ 2) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hB
  have hη : 0 ≤ ε * c ^ 2 := by positivity
  have hcontr : ∀ i v, ‖L i v‖ ≤ ‖v‖ := by
    intro i v
    have h3 := (hp i v).trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (L i v)).eq_or_lt with h4 | h4
    · rw [← h4]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by rw [← sq]; exact h3) h4
  obtain ⟨u, hu⟩ : ∃ u, u = Z - B Z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : I → H, y = fun i => L i Z - A i (L i Z) := ⟨_, rfl⟩
  have hyi : ∀ i, y i = L i (Z - A i Z) := fun i => by simp only [hy, map_sub, hc]
  have hyw : ∀ i, y i = L i Z - A i (L i Z) := fun i => by simp only [hy]
  have hyc : ∀ i, ‖y i‖ ≤ c := fun i => by rw [hyi]; exact (hcontr i _).trans (hZ i)
  -- the part of room `i` and the single move
  have h3 : ∀ i, ‖y i‖ ^ 2 - ε * c ^ 2 ≤ ⟪y i, u⟫_ℝ := by
    intro i
    have e1 : u = (Z - A i Z) + (A i Z - R i (A i Z)) := by rw [hu, hR]; abel
    have h4 : ‖A i Z - R i (A i Z)‖ ≤ 2 * c := by
      have e2 : A i Z - R i (A i Z) = (Z - B Z) - (Z - A i Z) := by rw [hR]; abel
      rw [e2]
      linarith [norm_sub_le (Z - B Z) (Z - A i Z), hZ i]
    have h5 : ‖y i - R i (y i)‖ ≤ ε * c := by
      rw [hyi]
      exact (h2 i _).trans (mul_le_mul_of_nonneg_left (hZ i) hε)
    have h6 := (hF i).abs_inner_le h5 h4
    have h7 := hp i (Z - A i Z)
    rw [← hyi] at h7
    rw [e1, inner_add_right]
    linarith [neg_abs_le ⟪y i, A i Z - R i (A i Z)⟫_ℝ]
  -- the parts of two rooms
  have h4 : ∀ i k, i ≠ k → ⟪y i, y k⟫_ℝ ≤ ε * c ^ 2 := by
    intro i k hik
    have h5 : ‖y i - A k (y i)‖ ≤ ε * c := by
      rw [hyi]
      exact (h1 i k hik.symm _).trans (mul_le_mul_of_nonneg_left (hZ i) hε)
    have h6 : ‖L k Z - A k (L k Z)‖ ≤ c := by rw [← hyw]; exact hyc k
    have h7 := (hA k).abs_inner_le h5 h6
    rw [← hyw] at h7
    linarith [le_abs_self ⟪y i, y k⟫_ℝ]
  have h5 : ∀ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ‖y i‖ ^ 2 + Fintype.card I * (ε * c ^ 2) := by
    intro i
    have h6 : ∀ k, ⟪y i, y k⟫_ℝ ≤ (if k = i then ‖y i‖ ^ 2 else 0) + ε * c ^ 2 := by
      intro k
      by_cases hk : k = i
      · rw [if_pos hk, hk, real_inner_self_eq_norm_sq]; linarith
      · rw [if_neg hk, zero_add]; exact h4 i k (Ne.symm hk)
    refine (Finset.sum_le_sum fun k _ => h6 k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- the square of the difference
  have h6 : ‖u - ∑ i, y i‖ ^ 2 = ‖u‖ ^ 2 - 2 * ∑ i, ⟪y i, u⟫_ℝ + ∑ i, ∑ k, ⟪y i, y k⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, y i), sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_congr rfl fun i _ => real_inner_comm (y i) u]
  have h7 : ∑ i, (‖y i‖ ^ 2 - ε * c ^ 2) ≤ ∑ i, ⟪y i, u⟫_ℝ := Finset.sum_le_sum fun i _ => h3 i
  have h8 : ∑ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ∑ i, (‖y i‖ ^ 2 + Fintype.card I * (ε * c ^ 2)) :=
    Finset.sum_le_sum fun i _ => h5 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h7
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
  have h9 := sq_nonneg ‖u - ∑ i, y i‖
  have e3 : ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by simp only [hy]
  rw [e3, ← hu]
  linarith

end Power

/-! ### Without errors in the products -/

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- (forget) for the averages `Λ_i = D.Lam q i` of `n` rooms, in all actions without errors: every move `g` in `O_i`
moves `Λ_i v` by at most `ε |v|`. -/
def ForgetExact (ε : ℝ) (n q : ℕ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ (i : Fin n) (m : S × Fin n) (v : H),
      ‖Φ (D.Lam q i) v - Φ (gl (D.other i m)) (Φ (D.Lam q i) v)‖ ≤ ε * ‖v‖

theorem ForgetExact.mono {D : Hotel S G} {ε ε' : ℝ} {n q : ℕ} (h : D.ForgetExact ε n q) (hε : ε ≤ ε') :
    D.ForgetExact ε' n q :=
  fun H _ _ Φ hΦ i m v => (h H Φ hΦ i m v).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg v))

/-- **(forget).**  For every `ε > 0` some power `q` will do. -/
theorem exists_forgetExact {ε : ℝ} (hε : 0 < ε) (n : ℕ) : ∃ q : ℕ, D.ForgetExact ε n q := by
  obtain ⟨q, hq⟩ := exists_large (4 * (Fintype.card (S × Fin n) : ℝ)) (pow_pos hε 2)
  refine ⟨q, fun H _ _ Φ hΦ i m v => ?_⟩
  haveI : Nonempty (S × Fin n) := ⟨m⟩
  have h1 := halves_forget (R := fun m => Φ (gl (D.other i m))) (fun m => flip_gl hΦ (D.other_sq i m)) q m v
  rw [← D.map_Lam] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg ‖v‖))
  rw [← mul_pow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- One program: the rooms `i < n` side by side. -/
theorem sum_rooms_le_of_forget {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H} (hΦ : IsIso Φ) {ε : ℝ} (hε : 0 ≤ ε) {n q : ℕ}
    (hf : D.ForgetExact ε n q) (t : S) (v : H) {c : ℝ}
    (hc : ∀ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) v - v‖ ≤ c) (hc' : ‖Φ (gl (D.inf t)) v - v‖ ≤ c) :
    ∑ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ‖Φ (gl (D.inf t)) v - v‖ ^ 2 + (n ^ 2 + 2 * n) * (ε * c ^ 2) := by
  have hF : ∀ i m, Flip (Φ (gl (D.other (n := n) i m))) := fun i m => flip_gl hΦ (D.other_sq i m)
  have h := side_by_side (I := Fin n) (A := fun i => Φ (gl (D.copy i (D.s t)))) (R := fun i => Φ (gl (D.rest t i)))
    (L := fun i => Φ (D.Lam q i)) (B := Φ (gl (D.inf t))) (Z := v) (c := c) (ε := ε)
    (fun i => flip_gl hΦ (D.copy_sq i t)) (fun i => flip_gl hΦ (D.rest_sq t i))
    (fun i v => by rw [gl_apply_mul, rest, mul_assoc, D.copy_sq, mul_one])
    (fun i u => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      rw [D.map_Lam]
      exact sq_le_inner (halves_symm (hF i)) (halves_nonneg (hF i)) (halves_le_one (hF i)) q u)
    (fun i v => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        (D.Lam_comm q i (D.s_mem t)).eq])
    hε
    (fun i k hik v => by
      have h1 := hf H Φ hΦ i (t, k) v
      have h2 : D.other i (t, k) = D.copy k (D.s t) := if_neg hik
      rwa [h2] at h1)
    (fun i v => by
      have h1 := hf H Φ hΦ i (t, i) v
      have h2 : D.other i (t, i) = D.rest t i := if_pos rfl
      rwa [h2] at h1)
    (fun i => by rw [norm_sub_rev]; exact hc i) (by rw [norm_sub_rev]; exact hc')
  rw [Fintype.card_fin, norm_sub_rev v] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

/-- **The choice of `ε`.**  It depends on the number `n` of rooms, but not on `q`.  If `Λ_1, …, Λ_n` forget the other
rooms up to this `ε`, then copies are free with `K = (l ^ 2 + 1) |S|`. -/
theorem exists_eps {l : ℕ} (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.inf t = (w.map D.s).prod) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, D.ForgetExact ε n q → D.FreeExact (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q := by
  have hlc : ∀ t, Lamps.Ctl D.s (gl (D.inf t)) l := fun t => by
    obtain ⟨w, hw, h⟩ := hl t
    rw [h]
    exact (D.ctl_prod w).weaken (Nat.cast_le.2 hw)
  obtain ⟨c, _, hcc⟩ := exists_unif (κ := S × Fin n)
    (P := fun m C => Lamps.Ctl D.s (gl (D.copy m.2 (D.s m.1))) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.copy_mem' m.2 (D.s_mem m.1))
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = max c l := ⟨_, rfl⟩
  have hcg : c ≤ g := by rw [hg]; exact le_max_left _ _
  have hlg : (l : ℝ) ≤ g := by rw [hg]; exact le_max_right _ _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (n ^ 2 + 2 * n) * g ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : 0 < a + 1 := by linarith
  have hae : a * (1 / (a + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one ha1]
    linarith
  have hε : 0 < 1 / (a + 1) := by positivity
  refine ⟨1 / (a + 1), hε, fun q hf H _ _ Φ hΦ v => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en D.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  have hone : ∀ t, ∑ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ((l : ℝ) ^ 2 + 1) * E := by
    intro t
    have h1 := D.sum_rooms_le_of_forget hΦ hε.le hf t v (c := g * √E)
      (fun i => by rw [hE]; exact (((hcc (t, i)).weaken hcg) H Φ hΦ v).2)
      (by rw [hE]; exact (((hlc t).weaken hlg) H Φ hΦ v).2)
    have h2 : ‖Φ (gl (D.inf t)) v - v‖ ^ 2 ≤ (l : ℝ) ^ 2 * E := by rw [hE]; exact (hlc t).sq_le Φ hΦ v
    have h3 : ((n : ℝ) ^ 2 + 2 * n) * (1 / (a + 1) * (g * √E) ^ 2) = a * (1 / (a + 1)) * E := by
      rw [mul_pow, Real.sq_sqrt hE0, ha]; ring
    have h4 := mul_le_mul_of_nonneg_right hae hE0
    rw [h3] at h1
    linarith
  unfold Lamps.en at hE ⊢
  rw [Finset.sum_comm, ← hE]
  refine (Finset.sum_le_sum fun t _ => hone t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### In models -/

/-- Part (i) in models, for both norms: a move that works outside room `i` moves `Λ_i Z` by at most `δ`. -/
theorem Approx.forget_of_exact (T : Approx G) {δ : ℝ} (hδ : 0 < δ) {n q : ℕ} (h : D.ForgetExact (δ / 2) n q) :
    ∀ᶠ M in T.F, ∀ (i : Fin n) (m : S × Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lconj (M.2 (D.other i m)) (act M.2 Z (D.Lam q i)) - act M.2 Z (D.Lam q i)) ≤ δ := by
  have h1 := (eventually_all (ι := Fin n × S × Fin n)).2 fun p =>
    T.transfer (κ := Unit) (μ := Unit) (fun _ => D.Lam q p.1 - gl (D.other p.1 p.2) * D.Lam q p.1) (fun _ => 1)
      ((δ / 2) ^ 2) (fun H _ _ Φ hΦ v => by
        rw [Fintype.sum_unique, Fintype.sum_unique, map_sub, map_mul, map_one, LinearMap.sub_apply,
          Module.End.mul_apply, Module.End.one_apply, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h H Φ hΦ p.1 p.2 v) 2) (pow_pos (half_pos hδ) 2)
  have h2 := (eventually_all (ι := Fin n × S × Fin n)).2 fun p =>
    T.act_mul (D.other p.1 p.2) (D.Lam q p.1) (half_pos (half_pos hδ))
  filter_upwards [h1, h2] with M h1 h2 i m ι _ Z hZ
  have h3 := h1 (i, m) ι Z hZ
  have h4 : lnorm (act M.2 Z (gl (D.other i m) * D.Lam q i) - lconj (M.2 (D.other i m)) (act M.2 Z (D.Lam q i)))
      ≤ δ / 2 / 2 := h2 (i, m) ι Z hZ
  have h5 : lnorm (act M.2 Z (gl (1 : G))) ≤ 1 :=
    (lnorm_act_avg_le M.2 Z (IsAvg.single _)).trans (T.le_one M ι Z hZ)
  rw [gl_one] at h5
  rw [Fintype.sum_unique, Fintype.sum_unique, map_sub, ← lnorm_sq, ← lnorm_sq] at h3
  have h6 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (lnorm_nonneg _) h5) (sq_nonneg (δ / 2))
  have h7 : lnorm (act M.2 Z (D.Lam q i) - act M.2 Z (gl (D.other i m) * D.Lam q i)) ≤ 3 / 4 * δ := by
    refine (pow_le_pow_iff_left₀ (lnorm_nonneg _) (by positivity) two_ne_zero).1 (h3.trans ?_)
    nlinarith [sq_nonneg δ]
  rw [lnorm_sub_rev] at h4 h7
  linarith [lnorm_sub_le (lconj (M.2 (D.other i m)) (act M.2 Z (D.Lam q i)))
    (act M.2 Z (gl (D.other i m) * D.Lam q i)) (act M.2 Z (D.Lam q i))]

/-- Part (i) for single matrices: in every model that is good enough in operator norm, a program that runs in a room
`k ≠ i` moves `Λ_i v` by at most `δ |v|`, for all matrices `v`. -/
def ForgetOne (δ : ℝ) (n q : ℕ) : Prop :=
  ∀ᶠ M in lateOp G, ∀ i k : Fin n, k ≠ i → ∀ (t : S) (v : Mat M.1),
    mnorm (conjLin (M.2 (D.copy k (D.s t))) (avgLin M.2 (D.Lam q i) v) - avgLin M.2 (D.Lam q i) v) ≤ δ * mnorm v

theorem forgetOne_of_exact {δ : ℝ} (hδ : 0 < δ) {n q : ℕ} (h : D.ForgetExact (δ / 2) n q) : D.ForgetOne δ n q := by
  filter_upwards [(allLists G).forget_of_exact D hδ h] with M h1 i k hki t v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h1 i (t, k) Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have h2 : D.other i (t, k) = D.copy k (D.s t) := if_neg hki
  have e1 : lnorm (lconj (M.2 (D.copy k (D.s t))) (act M.2 (fun _ : Unit => y) (D.Lam q i))
      - act M.2 (fun _ : Unit => y) (D.Lam q i))
      = mnorm (conjLin (M.2 (D.copy k (D.s t))) (avgLin M.2 (D.Lam q i) y) - avgLin M.2 (D.Lam q i) y) := by
    rw [act_eq]
    exact lnorm_unit (conjLin (M.2 (D.copy k (D.s t))) (avgLin M.2 (D.Lam q i) y) - avgLin M.2 (D.Lam q i) y)
  rw [h2, e1] at h3
  rw [avgLin_rsmul, conjLin_rsmul, ← smul_sub, mnorm_rsmul, abs_of_nonneg hr, hvr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (mul_comm r δ)

/-- **Copies are free: the lemma of the text.**  Let every `s_∞` be a product of at most `l` elements of `S`, and let
`K = (l ^ 2 + 1) |S|`.  For every number `n` of rooms and every `δ > 0` there are averages `Λ_i = D.Lam q i` such that
`Λ_i` forgets the other rooms up to `δ` (part (i)), and the sum of all `E_i (Λ_i Z) ^ 2` is at most `K E(Z) ^ 2` and an
error that tends to `0` (part (ii)).  The two halves of part (ii) are for bounded lists in all good models, and for all
matrices in models that are good in operator norm. -/
theorem copies_forget (hS : Nonempty S) {l : ℕ}
    (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.inf t = (w.map D.s).prod) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, D.ForgetOne δ n q ∧ D.FreeOne (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q ∧
      D.FreeLists (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q := by
  obtain ⟨ε, hε, h1⟩ := D.exists_eps hl n
  obtain ⟨q, hq⟩ := D.exists_forgetExact (lt_min hε (half_pos hδ)) n
  have hK : 0 ≤ ((l : ℝ) ^ 2 + 1) * Fintype.card S := by positivity
  have h2 := h1 q (hq.mono (min_le_left _ _))
  exact ⟨q, D.forgetOne_of_exact hδ (hq.mono (min_le_right _ _)), D.freeOne_of_exact hS hK h2,
    fun ε hε => (boundedLists G).free_of_exact D hS hK h2 hε⟩

end

end GroupApproximation.TwoTapes.Hotel

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Config
public import NeverBoundedRetreatDepth.WordLength

/-!
# Word lengths on the free group

Let `T` be any finite generating set of the free group `F`, and let `N` be the word length for `T`.
It is comparable to the ordinary length, `N ≤ C |·|` and `|·| ≤ μ N`, and nothing else is known.
Still, with constants that depend on `T` only:

* `IsGauge.split`: if `u` is a beginning of `h` then `N u + N (u⁻¹ h) ≤ N h + 2 C μ`;
* `IsGauge.balance`: the numbers `N (pt Y i) - N w`, `i = (A, w)` in `Y`, agree up to a constant;
* `exists_far_bound`: all points at which the configuration of `exists_conf` does not vanish are, up
  to a constant, at least as far from `1` as the far points of `Y₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

/-- The word length of `T` on the free group is comparable to the length of reduced words. -/
structure IsGauge (T : Set F) (C μ : ℕ) : Prop where
  gen : Subgroup.closure T = ⊤
  upper : ∀ g : F, wordLength T g ≤ C * g.norm
  lower : ∀ g : F, g.norm ≤ μ * wordLength T g

lemma exists_isGauge {T : Set F} (hfin : T.Finite) (hT : Subgroup.closure T = ⊤) :
    ∃ C μ, IsGauge T C μ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ a : Bool × Bool, wordLength T (FreeGroup.mk [a]) ≤ C :=
    ⟨Finset.univ.sup fun a : Bool × Bool => wordLength T (FreeGroup.mk [a]), fun a =>
      Finset.le_sup (f := fun a : Bool × Bool => wordLength T (FreeGroup.mk [a]))
        (Finset.mem_univ a)⟩
  obtain ⟨b, hb⟩ := (hfin.image FreeGroup.norm).bddAbove
  have h1 : ∀ L : List (Bool × Bool), wordLength T (FreeGroup.mk L) ≤ C * L.length := by
    intro L
    induction L with
    | nil =>
      have e : (FreeGroup.mk [] : F) = 1 := rfl
      rw [e, wordLength_one]
      exact Nat.zero_le _
    | cons a L ih =>
      have h2 := hC a
      have h3 := wordLength_mul_le hT (FreeGroup.mk [a]) (FreeGroup.mk L)
      have e : (FreeGroup.mk [a] * FreeGroup.mk L : F) = FreeGroup.mk (a :: L) := rfl
      rw [e] at h3
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  have h2 : ∀ s : F, IsLetter T s → s.norm ≤ b := by
    rintro s (hs | hs)
    · exact hb ⟨s, hs, rfl⟩
    · rw [← FreeGroup.norm_inv_eq]
      exact hb ⟨s⁻¹, hs, rfl⟩
  have h3 : ∀ l : List F, (∀ s ∈ l, IsLetter T s) → l.prod.norm ≤ b * l.length := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, FreeGroup.norm_one]
      exact Nat.zero_le _
    | cons s l ih =>
      intro hl
      have h4 := ih fun t ht => hl t (List.mem_cons_of_mem s ht)
      have h5 := h2 s (hl s List.mem_cons_self)
      have h6 := FreeGroup.norm_mul_le s l.prod
      rw [List.prod_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  refine ⟨C, b, hT, fun g => ?_, fun g => ?_⟩
  · have h4 := h1 g.toWord
    rwa [FreeGroup.mk_toWord] at h4
  · obtain ⟨l, h4, h5, h6⟩ := exists_geodesic hT g
    have h7 := h3 l h4
    rwa [h5, h6] at h7

namespace IsGauge

variable {T : Set F} {C μ : ℕ}

lemma finite_le (hT : IsGauge T C μ) (n : ℕ) : {h : F | wordLength T h ≤ n}.Finite := by
  refine (finite_norm_le (μ * n)).subset fun h hh => ?_
  exact (hT.lower h).trans (Nat.mul_le_mul_left μ hh)

lemma exists_eq (hT : IsGauge T C μ) (R : ℕ) : ∃ w : F, wordLength T w = R := by
  obtain ⟨h, hh⟩ := FreeGroup.norm_surjective (α := Bool) (μ * R + 1)
  have h1 : R < wordLength T h := by
    by_contra h1
    have h2 := Nat.mul_le_mul_left μ (not_lt.1 h1)
    have h3 := hT.lower h
    omega
  obtain ⟨l, h2, h3, h4⟩ := exists_geodesic hT.gen h
  refine ⟨(l.take R).prod, ?_⟩
  have h5 := wordLength_prod_le (S := T) (l := l.take R) fun s hs => h2 s (List.mem_of_mem_take hs)
  have h6 := wordLength_prod_le (S := T) (l := l.drop R) fun s hs => h2 s (List.mem_of_mem_drop hs)
  have h7 := wordLength_mul_le hT.gen (l.take R).prod (l.drop R).prod
  rw [List.prod_take_mul_prod_drop, h3] at h7
  rw [List.length_take] at h5
  rw [List.length_drop] at h6
  omega

/-- A path from `v` to `h` passes near the beginning `u` of `h`. -/
lemma crossing (hT : IsGauge T C μ) {u h : F} (hu : gp u h = u.norm) : ∀ l : List F,
    (∀ s ∈ l, IsLetter T s) → ∀ v : F, v * l.prod = h → gp v h < u.norm →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (u⁻¹ * (v * l₁.prod)).norm ≤ μ
  | [], _, v, hv, hlt => by
    have e : v = h := by simpa using hv
    rw [e, gp_self] at hlt
    have h1 := gp_le_right u h
    omega
  | s :: l, hl, v, hv, hlt => by
    rw [List.prod_cons, ← mul_assoc] at hv
    by_cases h1 : gp (v * s) h < u.norm
    · obtain ⟨l₁, l₂, h2, h3⟩ :=
        crossing hT hu l (fun t ht => hl t (List.mem_cons_of_mem s ht)) (v * s) hv h1
      refine ⟨s :: l₁, l₂, by rw [h2, List.cons_append], ?_⟩
      rwa [List.prod_cons, ← mul_assoc v]
    · refine ⟨[s], l, rfl, ?_⟩
      have h2 : s.norm ≤ μ := by
        have h3 := Nat.mul_le_mul_left μ (wordLength_letter_le (hl s List.mem_cons_self))
        have h4 := hT.lower s
        omega
      have h3 := min_gp_le u h (v * s)
      rw [gp_comm h (v * s)] at h3
      have h4 := min_gp_le v (v * s) h
      have h5 := norm_mul' v s
      have h6 := gp_le_left v (v * s)
      have h7 := norm_inv_mul u (v * s)
      have h8 := gp_le_left u (v * s)
      have e : [s].prod = s := by simp
      rw [e]
      omega

/-- Word lengths are nearly additive at a beginning. -/
lemma split (hT : IsGauge T C μ) {u h : F} (hu : gp u h = u.norm) :
    wordLength T u + wordLength T (u⁻¹ * h) ≤ wordLength T h + 2 * (C * μ) := by
  rcases Nat.eq_zero_or_pos u.norm with h0 | h0
  · rw [FreeGroup.norm_eq_zero.1 h0, wordLength_one, inv_one, one_mul]
    omega
  · obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hT.gen h
    obtain ⟨l₁, l₂, h4, h5⟩ := hT.crossing hu l h1 1 (by rw [one_mul, h2])
      (by rwa [gp_one_left])
    rw [one_mul] at h5
    have h6 := wordLength_prod_le (S := T) (l := l₁) fun s hs => h1 s (by
      rw [h4]
      exact List.mem_append_left _ hs)
    have h7 := wordLength_prod_le (S := T) (l := l₂) fun s hs => h1 s (by
      rw [h4]
      exact List.mem_append_right _ hs)
    have h8 : wordLength T (u⁻¹ * l₁.prod) ≤ C * μ :=
      (hT.upper _).trans (Nat.mul_le_mul_left C h5)
    have h9 := wordLength_inv_le hT.gen (u⁻¹ * l₁.prod)
    have h10 := wordLength_mul_le hT.gen l₁.prod (u⁻¹ * l₁.prod)⁻¹
    have h11 := wordLength_mul_le hT.gen (u⁻¹ * l₁.prod) l₂.prod
    have e1 : l₁.prod * (u⁻¹ * l₁.prod)⁻¹ = u := by group
    have e2 : u⁻¹ * l₁.prod * l₂.prod = u⁻¹ * h := by
      rw [mul_assoc, ← List.prod_append, ← h4, h2]
    rw [e1] at h10
    rw [e2] at h11
    have h12 : l₁.length + l₂.length = wordLength T h := by
      rw [← h3, h4, List.length_append]
    omega

lemma append_le (hT : IsGauge T C μ) (L M : List (Bool × Bool)) :
    wordLength T (FreeGroup.mk (L ++ M)) ≤
      wordLength T (FreeGroup.mk L) + wordLength T (FreeGroup.mk M) :=
  wordLength_mul_le hT.gen (FreeGroup.mk L) (FreeGroup.mk M)

lemma le_append (hT : IsGauge T C μ) {L M : List (Bool × Bool)}
    (h : FreeGroup.IsReduced (L ++ M)) :
    wordLength T (FreeGroup.mk L) + wordLength T (FreeGroup.mk M) ≤
      wordLength T (FreeGroup.mk (L ++ M)) + 2 * (C * μ) := by
  have hL : FreeGroup.IsReduced L := h.infix (List.prefix_append L M).isInfix
  have h1 : gp (FreeGroup.mk L) (FreeGroup.mk (L ++ M)) = (FreeGroup.mk L : F).norm := by
    rw [gp, toWord_mk_of_isReduced hL, toWord_mk_of_isReduced h, cpl_append_self, norm_mk hL]
  have h2 := hT.split h1
  have e : (FreeGroup.mk L : F)⁻¹ * FreeGroup.mk (L ++ M) = FreeGroup.mk M := by
    rw [← FreeGroup.mul_mk, inv_mul_cancel_left]
  rwa [e] at h2

lemma letter_le (hT : IsGauge T C μ) (a : Bool × Bool) :
    wordLength T (FreeGroup.mk [a]) ≤ C := by
  have h := hT.upper (FreeGroup.mk [a])
  rwa [norm_mk FreeGroup.IsReduced.singleton, List.length_singleton, Nat.mul_one] at h

/-- The far points of a level are equally far, up to a constant and up to the word length of `w`. -/
lemma balance (hT : IsGauge T C μ) {Y : Level} {i : Idx} (hi : i ∈ Y) :
    wordLength T i.2 + wordLength T (FreeGroup.mk (bs (len Y))) ≤
        wordLength T (pt Y i) + 12 * (C * μ) ∧
      wordLength T (pt Y i) ≤ wordLength T i.2 + wordLength T (FreeGroup.mk (bs (len Y))) +
        4 * (C * μ) + 3 * C := by
  obtain ⟨q, hq⟩ : ∃ q, q = gap Y i := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = len Y - 2 * gap Y i := ⟨_, rfl⟩
  have hlen : bs (len Y) = bs q ++ (bs H ++ bs q) := by
    have h1 := two_mul_gap_le hi
    have h2 : len Y = q + (H + q) := by omega
    rw [h2, bs, bs, bs, List.replicate_append_replicate, List.replicate_append_replicate]
  have hq0 : 0 < q := by
    have h1 := rad_lt_gap Y i
    omega
  have hpos : ∀ n, FreeGroup.IsReduced (bs n) := by
    intro n
    refine isReduced_of_pos _ fun x hx => ?_
    rw [(List.mem_replicate.1 hx).2]
  have hsuf : ∀ {L M : List (Bool × Bool)}, FreeGroup.IsReduced (L ++ M) →
      FreeGroup.IsReduced M := fun {L M} h => h.infix (List.suffix_append L M).isInfix
  have hp : pt Y i = FreeGroup.mk (i.2.toWord ++ ([(false, lastSign i.2)] ++
      (bs q ++ ([lc] ++ (bs H ++ ([lc] ++ bs q)))))) := by
    rw [hq, hH]
    rfl
  have r1 : FreeGroup.IsReduced (i.2.toWord ++ ([(false, lastSign i.2)] ++
      (bs q ++ ([lc] ++ (bs H ++ ([lc] ++ bs q)))))) := isReduced_ptWord i.2 hq0 H
  have r2 := hsuf r1
  have r3 := hsuf r2
  have r4 := hsuf r3
  have r5 := hsuf r4
  have r6 := hsuf r5
  have a1 := hT.le_append r1
  have a2 := hT.le_append r2
  have a3 := hT.le_append r3
  have a4 := hT.le_append r4
  have a5 := hT.le_append r5
  have a6 := hT.le_append r6
  have b1 := hT.append_le i.2.toWord ([(false, lastSign i.2)] ++
      (bs q ++ ([lc] ++ (bs H ++ ([lc] ++ bs q)))))
  have b2 := hT.append_le [(false, lastSign i.2)] (bs q ++ ([lc] ++ (bs H ++ ([lc] ++ bs q))))
  have b3 := hT.append_le (bs q) ([lc] ++ (bs H ++ ([lc] ++ bs q)))
  have b4 := hT.append_le [lc] (bs H ++ ([lc] ++ bs q))
  have b5 := hT.append_le (bs H) ([lc] ++ bs q)
  have b6 := hT.append_le [lc] (bs q)
  have c1 := hT.letter_le (false, lastSign i.2)
  have c2 := hT.letter_le lc
  have r7 : FreeGroup.IsReduced (bs q ++ (bs H ++ bs q)) := by
    rw [← hlen]
    exact hpos _
  have d1 := hT.le_append r7
  have d2 := hT.le_append (hsuf r7)
  have d3 := hT.append_le (bs q) (bs H ++ bs q)
  have d4 := hT.append_le (bs H) (bs q)
  rw [FreeGroup.mk_toWord] at a1 b1
  rw [hp, hlen]
  constructor <;> omega

/-- Cut off an end of length `Θ`. -/
lemma cut (hT : IsGauge T C μ) {h : F} {Θ : ℕ} (hΘ : Θ ≤ h.norm) : ∃ u : F,
    gp u h = u.norm ∧ u.norm + Θ = h.norm ∧ wordLength T h ≤ wordLength T u + C * Θ := by
  obtain ⟨u, h1, h2⟩ := exists_prefix h (h.norm - Θ) (Nat.sub_le _ _)
  have h3 := norm_inv_mul u h
  have h4 : (u⁻¹ * h).norm = Θ := by omega
  have h5 := hT.upper (u⁻¹ * h)
  have h6 := wordLength_mul_le hT.gen u (u⁻¹ * h)
  rw [mul_inv_cancel_left] at h6
  rw [h4] at h5
  exact ⟨u, by omega, by omega, by omega⟩

end IsGauge

/-- Only finitely many levels have a small number, so their scales are bounded. -/
lemma exists_scale_le (m : ℕ) : ∃ Θ, ∀ Y : Level, codeL Y < m → 2 * scale Y ≤ Θ := by
  have hfin := Set.Finite.preimage (f := codeL) codeL_injective.injOn (Set.finite_lt_nat m)
  obtain ⟨Θ, hΘ⟩ := (hfin.image fun Y => 2 * scale Y).bddAbove
  exact ⟨Θ, fun Y hY => hΘ ⟨Y, hY, rfl⟩⟩

/-- The arithmetic of a step at a level with a large number. -/
lemma gain {μ D s n t L : ℕ} (hs : 10 ≤ s) (hL : (μ * D + 10) * s ≤ L) (ht : L ≤ t + 5 * s)
    (htn : t ≤ μ * n) : D * s ≤ n := by
  by_contra h
  have h1 : μ * n ≤ μ * (D * s) := Nat.mul_le_mul_left μ (not_le.1 h).le
  have h2 : (μ * D + 10) * s = μ * (D * s) + 10 * s := by ring
  omega

/-- All points at which the configuration does not vanish are, up to a constant, at least as far
away as the far points of `Y₀`. -/
theorem exists_far_bound {T : Set F} {C μ : ℕ} (hT : IsGauge T C μ) : ∃ K : ℕ,
    ∀ (Y₀ : Level) (c : F → ZMod 2) (B : ℕ),
      (∀ P : F → Prop, (∀ i ∈ Y₀, P (pt Y₀ i)) → (∀ h' h, Step h' h → P h' → P h) →
        ∀ h, c h ≠ 0 → P h) →
      (∀ i ∈ Y₀, B ≤ wordLength T (pt Y₀ i)) → ∀ h, c h ≠ 0 → B ≤ wordLength T h + K := by
  obtain ⟨Θ, hΘ⟩ := exists_scale_le (μ * (2 * C + 4 * (C * μ)))
  refine ⟨2 * (C * μ) + C * Θ, fun Y₀ c B hc hB h hch => ?_⟩
  have key : B ≤ C * Θ ∨ ∃ u : F, gp u h = u.norm ∧ u.norm + Θ ≤ h.norm ∧
      B ≤ wordLength T u + C * Θ := by
    refine hc (fun h => B ≤ C * Θ ∨ ∃ u : F, gp u h = u.norm ∧ u.norm + Θ ≤ h.norm ∧
      B ≤ wordLength T u + C * Θ) ?_ ?_ h hch
    · intro i hi
      have h1 := hB i hi
      rcases le_total (pt Y₀ i).norm Θ with h2 | h2
      · exact Or.inl ((h1.trans (hT.upper _)).trans (Nat.mul_le_mul_left C h2))
      · obtain ⟨u, h3, h4, h5⟩ := hT.cut h2
        exact Or.inr ⟨u, h3, h4.le, h1.trans h5⟩
    · rintro h' h ⟨Y, h1, h2⟩ (hP | ⟨u, hu1, hu2, hu3⟩)
      · exact Or.inl hP
      refine Or.inr ?_
      have h3 := ten_mul_scale_le Y
      have h4 := gp_le_left h' h
      have h5 := gp_le_right h' h
      by_cases hY : 2 * scale Y ≤ Θ
      · have h6 := min_gp_le u h' h
        have h7 := gp_le_left u h
        exact ⟨u, by omega, by omega, hu3⟩
      · have h6 : μ * (2 * C + 4 * (C * μ)) ≤ codeL Y := by
          by_contra h6
          exact hY (hΘ Y (not_le.1 h6))
        have hs : 10 ≤ scale Y := Nat.le_add_left _ _
        obtain ⟨u', h7, h8, -⟩ := hT.cut (h := h) (Θ := Θ) (by omega)
        obtain ⟨v, h9, h10⟩ := exists_prefix h (gp h' h) h5
        have h11 := min_gp_le v h h'
        rw [gp_comm h h'] at h11
        have h12 := gp_le_left v h'
        have h13 := min_gp_le v h u'
        rw [gp_comm h u'] at h13
        have h14 := gp_le_left v u'
        have h15 : gp v h' = v.norm := by omega
        have h16 : gp v u' = v.norm := by omega
        have h17 := hT.split hu1
        have h18 := hT.split h16
        have h19 := wordLength_mul_le hT.gen v (v⁻¹ * h')
        rw [mul_inv_cancel_left] at h19
        have h20 := norm_inv_mul v h'
        have h21 : (v⁻¹ * h').norm ≤ 2 * scale Y := by omega
        have h22 := (hT.upper (v⁻¹ * h')).trans (Nat.mul_le_mul_left C h21)
        have h23 := norm_inv_mul v u'
        have h24 := hT.lower (v⁻¹ * u')
        have h25 : (μ * (2 * C + 4 * (C * μ)) + 10) * scale Y ≤ len Y :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right h6 10)
        have h26 := gain hs h25 (by omega) h24
        have h27 : (2 * C + 4 * (C * μ)) * scale Y =
            C * (2 * scale Y) + 4 * (C * μ) * scale Y := by ring
        have h28 : 4 * (C * μ) * 1 ≤ 4 * (C * μ) * scale Y :=
          Nat.mul_le_mul_left _ (by omega)
        have h29 : wordLength T u ≤ wordLength T u' := by omega
        exact ⟨u', h7, h8.le, hu3.trans (Nat.add_le_add_right h29 _)⟩
  rcases key with h1 | ⟨u, h1, -, h3⟩
  · omega
  · have h4 := hT.split h1
    omega

end NeverBoundedRetreatDepth

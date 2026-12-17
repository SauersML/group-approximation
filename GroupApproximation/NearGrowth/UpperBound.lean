import GroupApproximation.NearGrowth.Growth

/-!
# A near action does not grow at a larger exponential rate than the group

Let `S` be a finite subset of the group `Γ`, for example a generating set, and let `b n` be the
number of elements of `Γ` that are products of at most `n` elements of `S` and inverses of elements
of `S`. Let `H` be the graph of a near action of `Γ` for the same `S`, made connected by finitely
many new edges, and `f n` the number of points at distance at most `n` from a base point.

* `eventually_ncard_ball_le`: for each `m`, the ball of radius `m` around `x` has at most `b m`
  points, for all but finitely many points `x`. How many points are left out depends on `m`.
* `exists_growth_add_le`: so for each `m` there is a `K` with `f (n + m) ≤ f n * b m` for all
  `n ≥ K`.
* `growth_rate_le`: hence `limsup (log (f n) / n) ≤ lim (log (b n) / n)`.
* `IsGrowthFunction.tendsto_log_div`: if the group has subexponential growth, then so has each of
  its near actions.
* `exists_growth_le_exp_div`: for Grigorchuk's group this means that each growth function `f` of a
  near action satisfies `f r ≤ exp (r / h r)` for all large `r`, for some function `h` that tends to
  infinity. By `exists_fast_nearAction` (in `Main.lean`) no single `h` is enough for all near
  actions.

That near actions of groups of subexponential growth have subexponential growth is stated in
Y. Cornulier, *Near actions*, arXiv:1901.05065v1, Section 8.B. To compare balls far out with balls
of the group is the idea of that section too.
-/

open Filter Topology

namespace NearGrowth

variable {Γ X : Type*} [Group Γ]

/-! ## Balls in the group -/

theorem wordBall_mono (S : Set Γ) {m n : ℕ} (h : m ≤ n) : wordBall S m ⊆ wordBall S n := by
  rintro _ ⟨w, h1, h2, rfl⟩
  exact ⟨w, h1.trans h, h2, rfl⟩

theorem one_mem_wordBall (S : Set Γ) (n : ℕ) : (1 : Γ) ∈ wordBall S n :=
  ⟨[], Nat.zero_le n, by simp, List.prod_nil⟩

theorem mul_mem_wordBall {S : Set Γ} {n : ℕ} {s g : Γ} (hs : s ∈ S ∨ s⁻¹ ∈ S)
    (hg : g ∈ wordBall S n) : s * g ∈ wordBall S (n + 1) := by
  obtain ⟨w, h1, h2, rfl⟩ := hg
  refine ⟨s :: w, Nat.succ_le_succ h1, fun t ht ↦ ?_, List.prod_cons⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · exact hs
  · exact h2 t ht

/-- A finite set and the inverses of its elements form a finite set. -/
theorem finite_letters {S : Set Γ} (hS : S.Finite) : {s : Γ | s ∈ S ∨ s⁻¹ ∈ S}.Finite := by
  refine (hS.union (hS.preimage inv_injective.injOn)).subset ?_
  rintro s (hs | hs)
  · exact Or.inl hs
  · exact Or.inr hs

theorem finite_wordBall {S : Set Γ} (hS : S.Finite) (n : ℕ) : (wordBall S n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : Γ)).subset ?_
    rintro _ ⟨w, h1, -, rfl⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h1), List.prod_nil]
    exact Set.mem_singleton 1
  | succ n ih =>
    refine ((Set.finite_singleton (1 : Γ)).union
      ((finite_letters hS).biUnion fun s _ ↦ ih.image fun g ↦ s * g)).subset ?_
    rintro _ ⟨w, h1, h2, rfl⟩
    cases w with
    | nil => exact Or.inl (Set.mem_singleton_iff.2 List.prod_nil)
    | cons s w =>
      rw [List.length_cons] at h1
      refine Or.inr (Set.mem_biUnion (x := s) (h2 s List.mem_cons_self)
        ⟨w.prod, ?_, List.prod_cons.symm⟩)
      exact ⟨w, Nat.le_of_succ_le_succ h1, fun t ht ↦ h2 t (List.mem_cons_of_mem _ ht), rfl⟩

theorem one_le_ncard_wordBall {S : Set Γ} (hS : S.Finite) (n : ℕ) :
    1 ≤ (wordBall S n).ncard :=
  (Set.ncard_pos (finite_wordBall hS n)).2 ⟨1, one_mem_wordBall S n⟩

/-! ## Far out, balls of the near action are not larger than balls of the group -/

section Balls

variable {α : NearAction Γ X} {S : Set Γ} {u : Γ → CofiniteBijection X} {H : SimpleGraph X}

/-- Let `v g` represent the near permutation of `g`, for each `g` in the group. For all but finitely
many points `z`, each neighbour of `z` is `v s z`, where `s` or its inverse lies in `S`. -/
theorem eventually_neighbor {v : Γ → CofiniteBijection X} (hS : S.Finite)
    (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s) (hv : ∀ g, NearPerm.mk (v g) = α g)
    (hH : (H.edgeSet \ (schreierGraph S u).edgeSet).Finite) :
    ∀ᶠ z in cofinite, ∀ y, H.Adj z y → ∃ s, (s ∈ S ∨ s⁻¹ ∈ S) ∧ v s z = y := by
  have h1 : ∀ᶠ z in cofinite, ∀ s ∈ S, u s z = v s z := by
    refine (eventually_all_finite hS).2 fun s hs ↦ ?_
    have h : (u s).Near (v s) := NearPerm.mk_eq_mk.1 ((hu s hs).trans (hv s).symm)
    exact Eventually.mono h fun z hz ↦ hz.2.2
  have h2 : ∀ᶠ z in cofinite, ∀ s ∈ S, (u s).symm z = v s⁻¹ z := by
    refine (eventually_all_finite hS).2 fun s hs ↦ ?_
    have h : (u s).symm.Near (v s⁻¹) := NearPerm.mk_eq_mk.1 <|
      (NearPerm.mk_inv (u s)).symm.trans
        (((congrArg (·⁻¹) (hu s hs)).trans (map_inv α s).symm).trans (hv s⁻¹).symm)
    exact Eventually.mono h fun z hz ↦ hz.2.2
  have h3 : ∀ᶠ z in cofinite, ∀ e ∈ H.edgeSet \ (schreierGraph S u).edgeSet, z ∉ e := by
    refine (eventually_all_finite hH).2 fun e _ ↦ ?_
    refine Sym2.ind (fun a b ↦ ?_) e
    filter_upwards [eventually_cofinite_ne a, eventually_cofinite_ne b] with z ha hb hz
    exact (Sym2.mem_iff.1 hz).elim ha hb
  filter_upwards [h1, h2, h3] with z h1 h2 h3 y hy
  by_cases h : (schreierGraph S u).Adj z y
  · rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨s, hs, -, e⟩ | ⟨s, hs, hys, e⟩
    · exact ⟨s, Or.inl hs, (h1 s hs).symm.trans e⟩
    · have e' : (u s).symm (u s y) = y := (u s).toPartialEquiv.left_inv hys
      rw [e] at e'
      exact ⟨s⁻¹, Or.inr (by rwa [inv_inv]), (h2 s hs).symm.trans e'⟩
  · exact absurd (Sym2.mem_mk_left z y) (h3 s(z, y) ⟨hy, h⟩)

/-- For all but finitely many points `x`, each point at distance at most `n` from `x` is `v g x` for
an element `g` of the ball of radius `n` in the group. -/
theorem eventually_ball {v : Γ → CofiniteBijection X} (hS : S.Finite)
    (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s) (hv : ∀ g, NearPerm.mk (v g) = α g)
    (hH : (H.edgeSet \ (schreierGraph S u).edgeSet).Finite) (n : ℕ) :
    ∀ᶠ x in cofinite, ∀ y, Within H n x y → ∃ g ∈ wordBall S n, v g x = y := by
  induction n with
  | zero =>
    have h : (v 1).Near (.one X) := NearPerm.mk_eq_mk.1 ((hv 1).trans (map_one α))
    have h' : ∀ᶠ x in cofinite, v 1 x = x := Eventually.mono h fun x hx ↦ hx.2.2
    filter_upwards [h'] with x hx y hy
    obtain ⟨p, hp⟩ := hy
    have e : x = y := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
    exact ⟨1, one_mem_wordBall S 0, hx.trans e⟩
  | succ n ih =>
    have h1 : ∀ᶠ x in cofinite, ∀ g ∈ wordBall S n, ∀ y, H.Adj (v g x) y →
        ∃ s, (s ∈ S ∨ s⁻¹ ∈ S) ∧ v s (v g x) = y :=
      (eventually_all_finite (finite_wordBall hS n)).2 fun g _ ↦ by
        have h := (v g).tendsto.eventually (eventually_neighbor hS hu hv hH)
        exact h
    have h2 : ∀ᶠ x in cofinite, ∀ s ∈ {s : Γ | s ∈ S ∨ s⁻¹ ∈ S}, ∀ g ∈ wordBall S n,
        v (s * g) x = v s (v g x) := by
      refine (eventually_all_finite (finite_letters hS)).2 fun s _ ↦
        (eventually_all_finite (finite_wordBall hS n)).2 fun g _ ↦ ?_
      have h : (v (s * g)).Near ((v s).comp (v g)) := NearPerm.mk_eq_mk.1
        ((hv (s * g)).trans ((map_mul α s g).trans (congrArg₂ (· * ·) (hv s).symm (hv g).symm)))
      exact Eventually.mono h fun x hx ↦ hx.2.2
    filter_upwards [ih, h1, h2] with x ih h1 h2 y hy
    obtain ⟨p, hp⟩ := hy.symm
    cases p with
    | nil =>
      obtain ⟨g, hg, e⟩ := ih _ (.refl H n _)
      exact ⟨g, wordBall_mono S (Nat.le_succ n) hg, e⟩
    | @cons _ z _ h q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      have hq : Within H n z x := ⟨q, Nat.le_of_succ_le_succ hp⟩
      obtain ⟨g, hg, e⟩ := ih z hq.symm
      have h' : H.Adj (v g x) y := by
        rw [e]
        exact h.symm
      obtain ⟨s, hs, e'⟩ := h1 g hg y h'
      exact ⟨s * g, mul_mem_wordBall hs hg, (h2 s hs g hg).trans e'⟩

/-- For all but finitely many points `x`, the ball of radius `n` around `x` has at most as many
points as the ball of radius `n` in the group. -/
theorem eventually_ncard_ball_le (hS : S.Finite) (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s)
    (hH : IsKeyFobCompletion (schreierGraph S u) H) (n : ℕ) :
    ∀ᶠ x in cofinite, {y | H.dist x y ≤ n}.ncard ≤ (wordBall S n).ncard := by
  choose v hv using fun g : Γ ↦ NearPerm.exists_mk (α g)
  filter_upwards [eventually_ball hS hu hv hH.2.1 n] with x hx
  have h : {y | H.dist x y ≤ n} ⊆ (fun g ↦ v g x) '' wordBall S n := by
    intro y hy
    obtain ⟨p, hp⟩ := hH.2.2.exists_walk_length_eq_dist x y
    obtain ⟨g, hg, e⟩ := hx y ⟨p, hp.trans_le hy⟩
    exact ⟨g, hg, e⟩
  exact (Set.ncard_le_ncard h ((finite_wordBall hS n).image _)).trans
    (Set.ncard_image_le (finite_wordBall hS n))

end Balls

/-! ## The growth inequality -/

/-- On a walk of length at least `n` one finds a point that is reached after `n` steps. -/
theorem exists_on_walk {H : SimpleGraph X} {x z : X} (p : H.Walk x z) :
    ∀ n ≤ p.length, ∃ y, Within H n x y ∧ Within H (p.length - n) y z := by
  induction p with
  | nil => exact fun n _ ↦ ⟨_, .refl H n _, .refl H _ _⟩
  | @cons x x' z h q ih =>
    intro n hn
    cases n with
    | zero => exact ⟨x, .refl H 0 x, .cons h q, Nat.le_refl _⟩
    | succ n =>
      rw [SimpleGraph.Walk.length_cons] at hn ⊢
      obtain ⟨y, h1, h2⟩ := ih n (Nat.le_of_succ_le_succ hn)
      refine ⟨y, ((Within.of_adj h).trans h1).mono (by omega), h2.mono (by omega)⟩

omit [Group Γ] in
theorem one_le_graphGrowth {S : Set Γ} {u : Γ → CofiniteBijection X} {H : SimpleGraph X}
    (hS : S.Finite) (hH : IsKeyFobCompletion (schreierGraph S u) H) (x₀ : X) (n : ℕ) :
    1 ≤ graphGrowth H x₀ n := by
  have h1 : {y | H.dist x₀ y ≤ n}.Finite :=
    finite_ball_of_finite_neighbors hH.2.2 (finite_neighbors hS hH.2.1) x₀ n
  have h2 : x₀ ∈ {y | H.dist x₀ y ≤ n} := by
    change H.dist x₀ x₀ ≤ n
    rw [SimpleGraph.dist_self]
    exact Nat.zero_le n
  have h3 : 1 ≤ {y | H.dist x₀ y ≤ n}.ncard := (Set.ncard_pos h1).2 ⟨x₀, h2⟩
  unfold graphGrowth
  exact_mod_cast h3

section Rate

variable {α : NearAction Γ X} {S : Set Γ} {u : Γ → CofiniteBijection X} {H : SimpleGraph X}

/-- **The growth inequality.** Let `f` be the growth function of the graph of a near action for a
finite set `S`, made connected by finitely many new edges, and `b m` the number of products of at
most `m` elements of `S` and inverses of elements of `S`. For each `m` there is a `K` with
`f (n + m) ≤ f n * b m` for all `n ≥ K`. -/
theorem exists_growth_add_le (hS : S.Finite) (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s)
    (hH : IsKeyFobCompletion (schreierGraph S u) H) (x₀ : X) (m : ℕ) :
    ∃ K, ∀ n, K ≤ n → graphGrowth H x₀ (n + m) ≤ graphGrowth H x₀ n * (wordBall S m).ncard := by
  have hfin : ∀ (x : X) (n : ℕ), {y | H.dist x y ≤ n}.Finite :=
    finite_ball_of_finite_neighbors hH.2.2 (finite_neighbors hS hH.2.1)
  obtain ⟨K, hK⟩ := ((eventually_cofinite.1 (eventually_ncard_ball_le hS hu hH m)).image
    fun x ↦ H.dist x₀ x).bddAbove
  have hgood : ∀ y, K < H.dist x₀ y → {z | H.dist y z ≤ m}.ncard ≤ (wordBall S m).ncard := by
    intro y hy
    by_contra h
    have h' : H.dist x₀ y ≤ K := hK ⟨y, h, rfl⟩
    omega
  refine ⟨K + 1, fun n hn ↦ ?_⟩
  -- the points at distance at most `n` that are farther away than `K`
  obtain ⟨F, hF⟩ : ∃ F : Finset X, ∀ y, y ∈ F ↔ H.dist x₀ y ≤ n ∧ K < H.dist x₀ y :=
    ⟨(hfin x₀ n).toFinset.filter fun y ↦ K < H.dist x₀ y, fun _ ↦
      Finset.mem_filter.trans (and_congr (hfin x₀ n).mem_toFinset Iff.rfl)⟩
  have hcover : {z | H.dist x₀ z ≤ n + m} ⊆
      {z | H.dist x₀ z ≤ K} ∪ ⋃ y ∈ F, {z | H.dist y z ≤ m} := by
    intro z hz
    have hz' : H.dist x₀ z ≤ n + m := hz
    rcases Nat.lt_or_ge K (H.dist x₀ z) with h1 | h1
    · refine Or.inr ?_
      rcases Nat.lt_or_ge n (H.dist x₀ z) with h2 | h2
      · obtain ⟨p, hp⟩ := hH.2.2.exists_walk_length_eq_dist x₀ z
        obtain ⟨y, hy1, hy2⟩ := exists_on_walk p n (by omega)
        have h3 := hy1.dist_le
        have h4 := hy2.dist_le
        have h5 : H.dist x₀ z ≤ H.dist x₀ y + H.dist y z := hH.2.2.dist_triangle
        refine Set.mem_iUnion₂.2 ⟨y, (hF y).2 ⟨h3, by omega⟩, ?_⟩
        change H.dist y z ≤ m
        omega
      · refine Set.mem_iUnion₂.2 ⟨z, (hF z).2 ⟨h2, h1⟩, ?_⟩
        change H.dist z z ≤ m
        rw [SimpleGraph.dist_self]
        exact Nat.zero_le m
    · exact Or.inl h1
  have hsum : (⋃ y ∈ F, {z | H.dist y z ≤ m}).ncard ≤ F.card * (wordBall S m).ncard := by
    refine (Letter.ncard_biUnion_finset_le F _).trans ?_
    exact (Finset.sum_le_card_nsmul F _ _ fun y hy ↦ hgood y ((hF y).1 hy).2).trans
      (smul_eq_mul _ _).le
  have hsplit : {z | H.dist x₀ z ≤ K}.ncard + F.card ≤ {z | H.dist x₀ z ≤ n}.ncard := by
    have hdisj : Disjoint {z | H.dist x₀ z ≤ K} (F : Set X) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      exact absurd ((hF z).1 (Finset.mem_coe.1 h2)).2 (Nat.not_lt.2 h1)
    rw [← Set.ncard_coe_finset F, ← Set.ncard_union_eq hdisj (hfin x₀ K) F.finite_toSet]
    refine Set.ncard_le_ncard (fun z hz ↦ ?_) (hfin x₀ n)
    change H.dist x₀ z ≤ n
    rcases hz with h | h
    · have h' : H.dist x₀ z ≤ K := h
      omega
    · exact ((hF z).1 (Finset.mem_coe.1 h)).1
  have hfinU : (⋃ y ∈ F, {z | H.dist y z ≤ m}).Finite :=
    Set.Finite.biUnion F.finite_toSet fun y _ ↦ hfin y m
  have h1 : {z | H.dist x₀ z ≤ n + m}.ncard ≤
      {z | H.dist x₀ z ≤ K}.ncard + F.card * (wordBall S m).ncard :=
    (Set.ncard_le_ncard hcover ((hfin x₀ K).union hfinU)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hsum _))
  have h2 : {z | H.dist x₀ z ≤ K}.ncard + F.card * (wordBall S m).ncard ≤
      {z | H.dist x₀ z ≤ n}.ncard * (wordBall S m).ncard := by
    refine le_trans ?_ (Nat.mul_le_mul_right (wordBall S m).ncard hsplit)
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (one_le_ncard_wordBall hS m)) _
  unfold graphGrowth
  exact_mod_cast h1.trans h2

/-- For each `m > 0` the logarithm of the growth function of the near action is at most
`n * (log (b m) / m)`, up to an additive constant. -/
theorem exists_log_growth_le (hS : S.Finite) (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s)
    (hH : IsKeyFobCompletion (schreierGraph S u) H) (x₀ : X) {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log (graphGrowth H x₀ n) ≤ A + n * (Real.log (wordBall S m).ncard / m) := by
  obtain ⟨K, hK⟩ := exists_growth_add_le hS hu hH x₀ m
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (wordBall S m).ncard := ⟨_, rfl⟩
  rw [← hb] at hK ⊢
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact_mod_cast one_le_ncard_wordBall hS m
  have hb0 : 0 < b := by linarith
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hf1 := one_le_graphGrowth hS hH x₀
  have hpow : ∀ k : ℕ, graphGrowth H x₀ (K + k * m) ≤ graphGrowth H x₀ K * b ^ k := by
    intro k
    induction k with
    | zero => exact le_of_eq (by rw [Nat.zero_mul, Nat.add_zero, pow_zero, mul_one])
    | succ k ih =>
      have e : K + (k + 1) * m = K + k * m + m := by ring
      rw [e, pow_succ, ← mul_assoc]
      exact (hK _ (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_right ih hb0.le)
  have hmono : ∀ {k n : ℕ}, k ≤ n → graphGrowth H x₀ k ≤ graphGrowth H x₀ n := by
    intro k n hkn
    unfold graphGrowth
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun y hy ↦ ?_)
      (finite_ball_of_finite_neighbors hH.2.2 (finite_neighbors hS hH.2.1) x₀ n))
    have hy' : H.dist x₀ y ≤ k := hy
    exact hy'.trans hkn
  refine ⟨Real.log (graphGrowth H x₀ K) + Real.log b, Eventually.of_forall fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n / m + 1 := ⟨_, rfl⟩
  have h1 : n ≤ K + k * m := by
    have h2 := Nat.div_add_mod n m
    have h3 := Nat.mod_lt n hm
    have h4 : k * m = m * (n / m) + m := by rw [hk]; ring
    omega
  have hf0 : 0 < graphGrowth H x₀ n := by linarith [hf1 n]
  have hfK : 0 < graphGrowth H x₀ K := by linarith [hf1 K]
  have h2 := Real.log_le_log hf0 ((hmono h1).trans (hpow k))
  rw [Real.log_mul hfK.ne' (pow_pos hb0 k).ne', Real.log_pow] at h2
  have h3 : (k : ℝ) ≤ n / m + 1 := by
    rw [hk, Nat.cast_add_one]
    have h4 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le
    linarith
  have h4 : (k : ℝ) * Real.log b ≤ (n / m + 1) * Real.log b := mul_le_mul_of_nonneg_right h3 hlog
  have h5 : ((n : ℝ) / m + 1) * Real.log b = n * (Real.log b / m) + Real.log b := by ring
  linarith

/-- **A near action does not grow at a larger exponential rate than the group.** Let `S` be a finite
subset of `Γ`; it need not generate `Γ`. Let `f` be the growth function of the graph of a near
action for `S`, made connected by finitely many new edges. Then
`limsup (log (f n) / n) ≤ liminf (log (b n) / n)`, where `b n` is the number of products of at most
`n` elements of `S` and inverses of elements of `S`. The limits are taken in the extended real
numbers, where they always exist. -/
theorem growth_rate_le (hS : S.Finite) (hu : ∀ s ∈ S, NearPerm.mk (u s) = α s)
    (hH : IsKeyFobCompletion (schreierGraph S u) H) (x₀ : X) :
    limsup (fun n : ℕ ↦ ((Real.log (graphGrowth H x₀ n) / n : ℝ) : EReal)) atTop ≤
      liminf (fun n : ℕ ↦ ((Real.log (wordBall S n).ncard / n : ℝ) : EReal)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change limsup (fun n : ℕ ↦ ((Real.log (graphGrowth H x₀ n) / n : ℝ) : EReal)) atTop ≤
    ((Real.log (wordBall S m).ncard / m : ℝ) : EReal)
  obtain ⟨A, hA⟩ := exists_log_growth_le hS hu hH x₀ hm
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (wordBall S m).ncard / m := ⟨_, rfl⟩
  rw [← hL] at hA ⊢
  have h1 : Tendsto (fun n : ℕ ↦ A / (n : ℝ) + L) atTop (𝓝 L) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat A).add_const L
    rwa [zero_add] at h
  have h2 : Tendsto (fun n : ℕ ↦ ((A / (n : ℝ) + L : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp h1
  refine le_trans (limsup_le_limsup ?_) h2.limsup_eq.le
  filter_upwards [hA, eventually_gt_atTop 0] with n hn hn0
  refine EReal.coe_le_coe_iff.2 ?_
  have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h4 : (A / (n : ℝ) + L) * n = A + n * L := by
    rw [add_mul, div_mul_cancel₀ _ h3.ne', mul_comm L]
  rw [div_le_iff₀ h3, h4]
  exact hn

end Rate

/-! ## Subexponential growth -/

theorem IsGrowthFunction.one_le {α : NearAction Γ X} {f : ℕ → ℝ} (hf : IsGrowthFunction α f)
    (n : ℕ) : 1 ≤ f n := by
  obtain ⟨_, H, ⟨S, hS, -, u, -, rfl⟩, hH, x₀, rfl⟩ := hf
  exact one_le_graphGrowth hS hH x₀ n

/-- If a group has subexponential growth, `log (g n) / n → 0`, then each growth function `f` of each
of its near actions satisfies `log (f n) / n → 0`. The two growth functions may come from different
generating sets. -/
theorem IsGrowthFunction.tendsto_log_div {α : NearAction Γ X} {f g : ℕ → ℝ}
    (hf : IsGrowthFunction α f) (hg : IsGroupGrowthFunction Γ g)
    (h : Tendsto (fun n : ℕ ↦ Real.log (g n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (f n) / n) atTop (𝓝 0) := by
  have hf1 := hf.one_le
  obtain ⟨_, H, ⟨S, hS, hS', u, hu, rfl⟩, hH, x₀, rfl⟩ := hf
  obtain ⟨T, hT, hT', rfl⟩ := hg
  have hb := isGrowthFunction_wordBall hS hS'
  have hg := isGrowthFunction_wordBall hT hT'
  obtain ⟨b, hbb⟩ : ∃ b : ℕ → ℝ, b = fun n ↦ ((wordBall S n).ncard : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hgg⟩ : ∃ g : ℕ → ℝ, g = fun n ↦ ((wordBall T n).ncard : ℝ) := ⟨_, rfl⟩
  rw [← hbb] at hb
  rw [← hgg] at hg
  have h : Tendsto (fun n : ℕ ↦ Real.log (g n) / n) atTop (𝓝 0) := by
    rw [hgg]
    exact h
  -- the growth function of the group for `S` is subexponential too
  obtain ⟨K, c, hKc⟩ := hb.exists_le hg
  obtain ⟨D, hD⟩ : ∃ D, D = K + c + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by omega
  have h1 : ∀ n : ℕ, 0 < n →
      Real.log (b n) / n ≤ D * (Real.log (g (D * n)) / ((D * n : ℕ) : ℝ)) := by
    intro n hn
    have h2 : K * n + c ≤ D * n := by
      have h3 : c ≤ c * n := Nat.le_mul_of_pos_right c hn
      have h4 : D * n = K * n + c * n + n := by rw [hD]; ring
      omega
    have h3 : b n ≤ g (D * n) := (hKc n).trans (hg.monotone h2)
    have h4 : Real.log (b n) ≤ Real.log (g (D * n)) :=
      Real.log_le_log (by linarith [hb.one_le n]) h3
    have h5 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h6 : (0 : ℝ) < D := Nat.cast_pos.2 hD0
    have h7 : (D : ℝ) * (Real.log (g (D * n)) / ((D * n : ℕ) : ℝ)) = Real.log (g (D * n)) / n := by
      rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ h6.ne']
    rw [h7]
    exact div_le_div_of_nonneg_right h4 h5.le
  have h2 : Tendsto (fun n : ℕ ↦ (D : ℝ) * (Real.log (g (D * n)) / ((D * n : ℕ) : ℝ))) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ D * n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hD0) tendsto_id
    have h4 := (h.comp h3).const_mul (D : ℝ)
    rw [mul_zero] at h4
    exact h4
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (div_nonneg (Real.log_nonneg (hf1 n)) (Nat.cast_nonneg n)), fun ε hε ↦ ?_⟩
  obtain ⟨m, h3, hm⟩ := (((tendsto_order.1 h2).2 (ε / 2) (half_pos hε)).and
    (eventually_gt_atTop 0)).exists
  have h4 : Real.log (b m) / m < ε / 2 := (h1 m hm).trans_lt h3
  obtain ⟨A, hA⟩ := exists_log_growth_le hS hu hH x₀ hm
  filter_upwards [hA, eventually_gt_atTop 0,
    (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat A)).2 (ε / 2) (half_pos hε)]
    with n hn hn0 hAn
  have h5 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h6 : Real.log (wordBall S m).ncard / m < ε / 2 := by
    rw [hbb] at h4
    exact h4
  have h7 : (n : ℝ) * (Real.log (wordBall S m).ncard / m) ≤ n * (ε / 2) :=
    mul_le_mul_of_nonneg_left h6.le h5.le
  rw [div_lt_iff₀ h5] at hAn ⊢
  have h8 : ε * n = ε / 2 * n + n * (ε / 2) := by ring
  linarith

/-- Grigorchuk's group has subexponential growth, in the form `log (g n) / n → 0`. -/
theorem tendsto_log_div_grigorchukGroup {g : ℕ → ℝ}
    (hg : IsGroupGrowthFunction grigorchukGroup g) :
    Tendsto (fun n : ℕ ↦ Real.log (g n) / n) atTop (𝓝 0) := by
  have hg1 : ∀ n, 1 ≤ g n := by
    obtain ⟨S, hS, -, rfl⟩ := hg
    intro n
    have h := one_le_ncard_wordBall hS n
    change (1 : ℝ) ≤ ((wordBall S n).ncard : ℝ)
    exact_mod_cast h
  obtain ⟨C, hC, h⟩ := growth_le_exp hg
  have hC0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
  have h1 : ∀ n : ℕ, 0 < n → Real.log (g n) / n ≤
      Real.log (2 * C) / n + C * ((C * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((C * n : ℕ) : ℝ) := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hy]
      exact Nat.cast_pos.2 (Nat.mul_pos hC hn)
    have hyn : y = C * n := by rw [hy, Nat.cast_mul]
    have h2 : g n ≤ C * Real.exp (y ^ (4 / 5 : ℝ)) + C := by
      rw [hy]
      exact h n
    have h3 : (1 : ℝ) ≤ Real.exp (y ^ (4 / 5 : ℝ)) :=
      Real.one_le_exp (Real.rpow_nonneg hy0.le _)
    have h4 : g n ≤ 2 * C * Real.exp (y ^ (4 / 5 : ℝ)) := by
      have h5 : (C : ℝ) ≤ C * Real.exp (y ^ (4 / 5 : ℝ)) := le_mul_of_one_le_right hC0.le h3
      linarith
    have h5 := Real.log_le_log (by linarith [hg1 n]) h4
    rw [Real.log_mul (mul_pos two_pos hC0).ne' (Real.exp_pos _).ne', Real.log_exp] at h5
    have h6 : y ^ (4 / 5 : ℝ) = C * y ^ (-(1 / 5) : ℝ) * n := by
      have h7 : (-(1 / 5) : ℝ) = 4 / 5 - 1 := by norm_num
      have h8 : y ^ (4 / 5 : ℝ) / y * y = y ^ (4 / 5 : ℝ) := div_mul_cancel₀ _ hy0.ne'
      rw [h7, Real.rpow_sub_one hy0.ne']
      calc y ^ (4 / 5 : ℝ) = y ^ (4 / 5 : ℝ) / y * (C * n) := by rw [← hyn, h8]
        _ = C * (y ^ (4 / 5 : ℝ) / y) * n := by ring
    rw [← hy, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne', ← h6]
    exact h5
  have h0 : Tendsto (fun n : ℕ ↦ C * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hC) tendsto_id
  have h2 : Tendsto (fun n : ℕ ↦ ((C * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h0
  have h3 : Tendsto (fun n : ℕ ↦ Real.log (2 * C) / (n : ℝ) +
      C * ((C * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) := by
    have h4 := ((tendsto_rpow_neg_atTop (y := 1 / 5) (by norm_num)).comp h2).const_mul (C : ℝ)
    have h5 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (2 * C))).add h4
    rw [mul_zero, add_zero] at h5
    exact h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n ↦ div_nonneg (Real.log_nonneg (hg1 n)) (Nat.cast_nonneg n)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact h1 n hn

/-- **The condition that `h` tends to infinity in `exists_fast_nearAction` (in `Main.lean`) cannot
be dropped.** For each growth function `f` of each near action of Grigorchuk's group there is a
function `h` that tends to infinity such that `f r ≤ exp (r / h r)` for all large `r`. -/
theorem exists_growth_le_exp_div {α : NearAction grigorchukGroup X} {f : ℕ → ℝ}
    (hf : IsGrowthFunction α f) : ∃ h : ℕ → ℝ, Tendsto h atTop atTop ∧
      ∀ᶠ r : ℕ in atTop, f r ≤ Real.exp ((r : ℝ) / h r) := by
  have hg : IsGroupGrowthFunction grigorchukGroup
      fun n ↦ ((wordBall (Set.range gen) n).ncard : ℝ) :=
    ⟨Set.range gen, Set.finite_range _, closure_range_gen, rfl⟩
  have h1 := hf.tendsto_log_div hg (tendsto_log_div_grigorchukGroup hg)
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (f n) / n + 1 / (n : ℝ)) atTop (𝓝 0) := by
    have h3 := h1.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rwa [add_zero] at h3
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (f n) / n + 1 / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    exact add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg (hf.one_le n)) h3.le)
      (one_div_pos.2 h3)
  refine ⟨_, (tendsto_nhdsWithin_iff.2 ⟨h2, hpos⟩).inv_tendsto_nhdsGT_zero, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h4 : 0 < f n := by linarith [hf.one_le n]
  have h5 : (n : ℝ) / (Real.log (f n) / n + 1 / (n : ℝ))⁻¹ = Real.log (f n) + 1 := by
    rw [div_inv_eq_mul, mul_add, mul_div_cancel₀ _ h3.ne', mul_div_cancel₀ _ h3.ne']
  change f n ≤ Real.exp ((n : ℝ) / (Real.log (f n) / n + 1 / (n : ℝ))⁻¹)
  rw [h5]
  calc f n = Real.exp (Real.log (f n)) := (Real.exp_log h4).symm
    _ ≤ Real.exp (Real.log (f n) + 1) := Real.exp_le_exp.2 (by linarith)

end NearGrowth

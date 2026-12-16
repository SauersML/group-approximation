import GroupApproximation.TwoTapes.Hotel.Numbers
import GroupApproximation.TwoTapes.Hotel.Weighing

/-!
# Second proof as in the text: good models have the rooms, and the end

`Weighing.lean` has the end of the proof for one model with rooms as in `PatternRooms`.  Here we show that every good
enough model of the group has them, if it sends `c` close to `-1`.

| in the text | in Lean |
|---|---|
| fact (4), last sentence: switches commute | the hypothesis `hsw` |
| the pattern `x_I`, with the switches in the rooms after the first `n` | `Hotel.pattern n b` |
| `x_I` has square `1`, and `s_i` commutes with it | `pattern_sq`, `copy_comm_pattern` |
| a check notices the patterns that use its switch, and no others | `check_pattern_of_true`, `check_pattern_of_false` |
| "The choices": `η`, `n`, `C` and `λ` | `exists_small` (with `λ = α ^ 2`) |
| the second proof, for every group as in `Hotel` where switches commute | `away_of_patterns` |

The rooms `0, …, n - 1` of Lean are the rooms `1, …, n` of the text; the five switches are in the rooms `n, …, n + 4`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Group G] (D : Hotel S G)

/-! ### Patterns of switches in the group -/

/-- The product of the switches in the rooms of a list. -/
def swProd (w : List ℕ) : G := (w.map D.sw).prod

theorem swProd_nil : D.swProd [] = 1 := by rw [swProd, List.map_nil, List.prod_nil]

theorem swProd_cons (k : ℕ) (w : List ℕ) : D.swProd (k :: w) = D.sw k * D.swProd w := by
  rw [swProd, swProd, List.map_cons, List.prod_cons]

theorem commute_swProd {g : G} {w : List ℕ} (h : ∀ k ∈ w, Commute g (D.sw k)) : Commute g (D.swProd w) := by
  induction w with
  | nil =>
    rw [swProd_nil]
    exact Commute.one_right g
  | cons k w ih =>
    rw [swProd_cons]
    exact (h k (by simp)).mul_right (ih fun j hj => h j (List.mem_cons_of_mem k hj))

theorem swProd_sq (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) (w : List ℕ) : D.swProd w * D.swProd w = 1 := by
  induction w with
  | nil => rw [swProd_nil, mul_one]
  | cons k w ih =>
    have h1 : Commute (D.sw k) (D.swProd w) := D.commute_swProd fun j _ => hsw k j
    calc D.swProd (k :: w) * D.swProd (k :: w)
        = D.sw k * (D.swProd w * D.sw k) * D.swProd w := by rw [swProd_cons]; simp only [mul_assoc]
      _ = D.sw k * D.sw k * (D.swProd w * D.swProd w) := by rw [← h1.eq]; simp only [mul_assoc]
      _ = 1 := by rw [ih, D.sw_sq, mul_one]

/-- The check of a room outside the list commutes with the product. -/
theorem check_comm_swProd {k : ℕ} {w : List ℕ} (hk : k ∉ w) : Commute (D.check k) (D.swProd w) :=
  D.commute_swProd fun _ hj => D.check_comm_sw fun e => hk (e ▸ hj)

/-- The check of a room in the list notices the product. -/
theorem check_swProd {k : ℕ} {w : List ℕ} (hk : k ∈ w) (hw : w.Nodup) :
    D.check k * D.swProd w = D.c * (D.swProd w * D.check k) := by
  induction w with
  | nil => exact absurd hk (by simp)
  | cons j w ih =>
    obtain ⟨hj, hw'⟩ := List.nodup_cons.1 hw
    rw [swProd_cons]
    by_cases h : k = j
    · rw [← h] at hj ⊢
      calc D.check k * (D.sw k * D.swProd w) = D.check k * D.sw k * D.swProd w := (mul_assoc _ _ _).symm
        _ = D.c * (D.sw k * (D.check k * D.swProd w)) := by rw [D.check_sw]; simp only [mul_assoc]
        _ = D.c * (D.sw k * D.swProd w * D.check k) := by rw [(D.check_comm_swProd hj).eq, mul_assoc]
    · have h2 := ih ((List.mem_cons.1 hk).resolve_left h) hw'
      have h3 : D.check k * D.sw j = D.sw j * D.check k := D.check_comm_sw fun e => h e.symm
      calc D.check k * (D.sw j * D.swProd w) = D.sw j * (D.check k * D.swProd w) := by
            rw [← mul_assoc, h3, mul_assoc]
        _ = D.sw j * D.c * (D.swProd w * D.check k) := by rw [h2, mul_assoc]
        _ = D.c * (D.sw j * D.swProd w * D.check k) := by
            rw [← (D.c_comm (D.sw j)).eq]; simp only [mul_assoc]

/-- The rooms of the switches that a pattern uses. -/
def usedRooms (n : ℕ) (b : Fin 5 → Bool) : List ℕ := ((List.finRange 5).filter b).map fun α : Fin 5 => n + (α : ℕ)

theorem mem_usedRooms {n : ℕ} {b : Fin 5 → Bool} {k : ℕ} :
    k ∈ usedRooms n b ↔ ∃ α : Fin 5, b α = true ∧ n + (α : ℕ) = k := by
  simp [usedRooms]

theorem nodup_usedRooms (n : ℕ) (b : Fin 5 → Bool) : (usedRooms n b).Nodup := by
  refine List.Nodup.map (fun α β h => ?_) ((List.nodup_finRange 5).filter _)
  have h1 : n + (α : ℕ) = n + (β : ℕ) := h
  exact Fin.ext (Nat.add_left_cancel h1)

/-- **The pattern `x_I`:** the product of the switches in the rooms `n + α` with `b α = true`. -/
def pattern (n : ℕ) (b : Fin 5 → Bool) : G := D.swProd (usedRooms n b)

theorem pattern_sq (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) (n : ℕ) (b : Fin 5 → Bool) :
    D.pattern n b * D.pattern n b = 1 := D.swProd_sq hsw _

/-- (3): what runs in one of the first `n` rooms does not feel the pattern. -/
theorem copy_comm_pattern {n i : ℕ} (hi : i < n) {a : G} (ha : a ∈ D.A) (b : Fin 5 → Bool) :
    Commute (D.copy i a) (D.pattern n b) :=
  D.commute_swProd fun k hk => by
    obtain ⟨α, _, h⟩ := mem_usedRooms.1 hk
    exact D.copy_comm_sw (by omega) ha

/-- (4), (5): a check notices the patterns that use its switch. -/
theorem check_pattern_of_true (n : ℕ) {b : Fin 5 → Bool} {α : Fin 5} (h : b α = true) :
    D.check (n + α) * D.pattern n b = D.c * (D.pattern n b * D.check (n + α)) :=
  D.check_swProd (mem_usedRooms.2 ⟨α, h, rfl⟩) (nodup_usedRooms n b)

/-- (4): and it does not notice the others. -/
theorem check_pattern_of_false (n : ℕ) {b : Fin 5 → Bool} {α : Fin 5} (h : b α = false) :
    Commute (D.check (n + α)) (D.pattern n b) :=
  D.check_comm_swProd fun hk => by
    obtain ⟨β, h1, h2⟩ := mem_usedRooms.1 hk
    have h3 : β = α := Fin.ext (Nat.add_left_cancel h2)
    rw [h3, h] at h1
    exact absurd h1 (by decide)

/-! ### The same in late models -/

/-- If `g h = c h g`, then `g` turns `h` nearly into `-h`, as soon as `c` is near `-1`. -/
theorem late_turn {g h : G} (hg : g * g = 1) (hh : h * h = 1) (e : g * h = D.c * (h * g)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
      mnorm ((hermU g M : Mat M.1) * (hermU h M : Mat M.1) * (hermU g M : Mat M.1) + (hermU h M : Mat M.1)) ≤ ε := by
  have h1 := (near_hermU hg).mul (near_hermU hh)
  have h2 := (Near.of D.c).mul ((near_hermU hh).mul (near_hermU hg))
  rw [e] at h1
  filter_upwards [near_close h1 h2 (half_pos hε)] with M h3 hc
  rw [mnorm_conj_add (hermU_herm g M)]
  obtain ⟨W, hW⟩ : ∃ W : UMat M.1, W = hermU g M := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : UMat M.1, X = hermU h M := ⟨_, rfl⟩
  rw [← hW, ← hX] at h3 ⊢
  have e : (W : Mat M.1) * (X : Mat M.1) + (X : Mat M.1) * (W : Mat M.1)
      = (((W * X : UMat M.1) : Mat M.1) - ((M.2 D.c * (X * W) : UMat M.1) : Mat M.1))
        + ((M.2 D.c : Mat M.1) + 1) * ((X * W : UMat M.1) : Mat M.1) := by
    change _ = ((W : Mat M.1) * (X : Mat M.1) - (M.2 D.c : Mat M.1) * ((X : Mat M.1) * (W : Mat M.1)))
        + ((M.2 D.c : Mat M.1) + 1) * ((X : Mat M.1) * (W : Mat M.1))
    rw [Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  linarith

/-- If `g` and `h` commute, then `g` leaves `h` nearly alone. -/
theorem late_keep {g h : G} (hg : g * g = 1) (hh : h * h = 1) (e : Commute g h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G,
      mnorm ((hermU g M : Mat M.1) * (hermU h M : Mat M.1) * (hermU g M : Mat M.1) - (hermU h M : Mat M.1)) ≤ ε := by
  have h1 := (near_hermU hg).mul (near_hermU hh)
  have h2 := (near_hermU hh).mul (near_hermU hg)
  rw [e.eq] at h1
  filter_upwards [near_close h1 h2 hε] with M h3
  rw [mnorm_conj_sub (hermU_herm g M)]
  exact h3

/-- A program, seen from the room `i`, does not feel what its copy in this room does not feel. -/
theorem late_blind_of {i : ℕ} {t : S} {y : G} (hy : y * y = 1) (h : Commute (D.copy i (D.s t)) y) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in late G,
      mnorm (((D.seen i t M * hermU y M * (D.seen i t M)⁻¹ : UMat M.1) : Mat M.1) - (hermU y M : Mat M.1)) ≤ ε := by
  have h1 := ((D.near_seen i t).mul (near_hermU hy)).mul (D.near_seen i t).inv
  have e : D.copy i (D.s t) * y * (D.copy i (D.s t))⁻¹ = y := by rw [h.eq, mul_inv_cancel_right]
  rw [e] at h1
  exact near_close h1 (near_hermU hy) hε

/-- What hangs in the room `j` feels a program, seen from the room `i`, as its copy in the room `i`. -/
theorem late_hang_one {i j : ℕ} (h : j ≠ i) (t : S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (D.seen i t M) (lconj (hermU (D.p j) M) Z) - lconj (hermU (D.p j) M) Z)
        ≤ lnorm (lconj (M.2 (D.copy i (D.s t))) Z - Z) + ε := by
  have hp := near_hermU (D.p_sq j)
  have h2 := (hp.inv.mul (D.near_seen i t)).mul hp
  have e : (D.p j)⁻¹ * D.copy i (D.s t) * D.p j = D.copy i (D.s t) := by
    rw [mul_assoc, ← (D.p_comm' h (D.s_mem t)).eq, inv_mul_cancel_left]
  rw [e] at h2
  filter_upwards [h2.lconj_sub (Near.of _) hε] with M h3 ι _ Z hZ
  rw [lnorm_carry]
  have h4 := h3 ι Z hZ
  have h5 := lnorm_sub_le (lconj ((hermU (D.p j) M)⁻¹ * D.seen i t M * hermU (D.p j) M) Z)
    (lconj (M.2 (D.copy i (D.s t))) Z) Z
  linarith

/-- **The rooms.**  If copies are free for `n` rooms with the number `K`, then every good enough model with `c` near
`-1` has `n` rooms for the copies and five rooms with a hidden switch each. -/
theorem exists_patternRooms [Fintype S] (hS : Nonempty S) (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) {K : ℝ} {n q : ℕ}
    (hq : D.FreeLists K n q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G,
      mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (PatternRooms S M.1 n K C ε) := by
  obtain ⟨C₁, hC₁, hnear⟩ := D.late_near_Lam hS n q
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := Fin 5) (P := fun k C => Lamps.Ctl D.s (gl (D.check (n + k))) C)
    (fun _ _ _ h1 h2 => h2.weaken h1) fun k => Lamps.exists_ctl (D.check_mem (n + k))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  have hroom : ∀ (i : Fin n) (α : Fin 5), (i : ℕ) ≠ n + (α : ℕ) := fun i α => by
    have := i.isLt; omega
  have e1 := (eventually_all (ι := {m : Fin n × Fin n // (m.2 : ℕ) ≠ (m.1 : ℕ)} × S)).2 fun m =>
    D.late_hang_one m.1.2 m.2 hε
  have e2 := (eventually_all (ι := Fin n × S × (Fin 5 → Bool))).2 fun m =>
    D.late_blind_of (D.pattern_sq hsw n m.2.2) (D.copy_comm_pattern m.1.isLt (D.s_mem m.2.1) m.2.2) hε
  have e3 := (eventually_all (ι := Fin 5 × Fin n)).2 fun m => D.late_check (hroom m.2 m.1) hC₂ (hctl m.1) hε
  have e4 := (eventually_all (ι := {m : Fin 5 × (Fin 5 → Bool) // m.2 m.1 = true})).2 fun m =>
    D.late_turn (D.check_sq (n + m.1.1)) (D.pattern_sq hsw n m.1.2) (D.check_pattern_of_true n m.2) hε
  have e5 := (eventually_all (ι := {m : Fin 5 × (Fin 5 → Bool) // m.2 m.1 = false})).2 fun m =>
    late_keep (D.check_sq (n + m.1.1)) (D.pattern_sq hsw n m.1.2) (D.check_pattern_of_false n m.2) hε
  filter_upwards [hq ε hε, hnear ε hε, e1, e2, e3, e4, e5] with M h1 h2 h3 h4 h5 h6 h7 hc
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => D.copy i (D.s t)
    x := fun b => hermU (D.pattern n b) M
    w := fun α => hermU (D.check (n + α)) M
    L := fun i => avgLin M.2 (D.Lam q i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    x_herm := fun b => hermU_herm _ M
    w_herm := fun α => hermU_herm _ M
    L_star := fun i m => avgLin_star M.2 (D.Lam q i) m
    L_bdd := fun i ι _ Z hZ => by
      have h8 := (D.isAvg_Lam q i hS).bdd M.2 hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => by
      have h8 := h2 i ι Z hZ
      rw [act_eq] at h8
      exact h8.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    free := fun ι _ Z hZ => by
      have h8 := h1 ι Z hZ
      simp only [act_eq] at h8
      exact h8
    hang := fun i j hj t ι _ Z hZ => h3 (⟨(i, j), fun h => hj (Fin.ext h)⟩, t) ι Z hZ
    blind := fun i t b => h4 (i, t, b)
    check := fun α i ι _ Z hZ => (h5 (α, i) ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    minus := fun α b h => h6 ⟨(α, b), h⟩ hc
    plus := fun α b h => h7 ⟨(α, b), h⟩ }⟩

/-! ### The choices, and the theorem -/

/-- **The choices.**  When `η`, `n` and `C` are fixed, we choose `λ = α ^ 2` with `C α ≤ η / 20`, and then a model whose
errors `ε` are small enough. -/
theorem exists_small {K C η : ℝ} {n : ℕ} (m : ℕ) (hC : 0 ≤ C) (h0 : 0 < η) (hn : 1 ≤ n) (hK : 36 * K < η * n) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ ε ≤ η / 20 ∧ C * α ≤ η / 20 ∧
      36 * (K * α ^ 2 + ε) / n + 217 * m * ε ≤ η * α ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
  have hC1 : 0 < 20 * (C + 1) := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = η / (20 * (C + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact div_pos h0 hC1
  have hα1 : α * (20 * (C + 1)) = η := by rw [hα]; exact div_mul_cancel₀ η hC1.ne'
  obtain ⟨s, hs⟩ : ∃ s, s = η - 36 * K / n := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact sub_pos.2 ((div_lt_iff₀ hn0).2 hK)
  have hm : (0 : ℝ) < 36 + 217 * m := by positivity
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (η / 20) (s * α ^ 2 / (36 + 217 * m)) := ⟨_, rfl⟩
  have h1 : 0 < ε := by rw [he]; exact lt_min (by linarith) (div_pos (mul_pos hs0 (pow_pos hα0 2)) hm)
  have h2 : ε ≤ η / 20 := by rw [he]; exact min_le_left _ _
  have h3 : ε * (36 + 217 * m) ≤ s * α ^ 2 := by
    rw [← le_div_iff₀ hm, he]; exact min_le_right _ _
  refine ⟨α, ε, hα0, h1, h2, by linarith, ?_⟩
  have h4 : 36 * (K * α ^ 2 + ε) / n = 36 * K / n * α ^ 2 + 36 * ε / n := by ring
  have h5 : 36 * ε / n ≤ 36 * ε := div_le_self (by linarith) hn1
  rw [h4]
  rw [hs, sub_mul] at h3
  linarith

/-- **The second proof as in the text,** for every group with the conditions of `Hotel` in which switches commute.  Let
`η = 10⁻¹⁰`.  If copies are free for `n` rooms with the number `K`, where `36 K < η n` and `√(2 / n) ≤ η / 20`, then `c`
stays away from `-1` in every good enough model. -/
theorem away_of_patterns [Fintype S] (hS : Nonempty S) (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) {K : ℝ} (hK : 0 ≤ K)
    {n q : ℕ} (h : D.FreeLists K n q) (hn : 36 * K < 1 / 10 ^ 10 * n) (hn1 : √(2 / n) ≤ 1 / 10 ^ 10 / 20) :
    Lamps.AwayFromMinusOne D.c := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 10 := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; norm_num
  rw [← hη] at hn hn1
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h1 | h1
    · rw [h1, Nat.cast_zero, mul_zero] at hn
      linarith
    · exact Nat.cast_pos.2 h1
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ (η / 20) ^ 2 * n := (div_le_iff₀ hn0).1 (Real.sqrt_le_iff.1 hn1).2
    have h2 : (η / 20) ^ 2 ≤ 1 := by rw [hη]; norm_num
    have h3 : ((2 : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_ofNat]
      exact h1.trans (mul_le_of_le_one_left hn0.le h2)
    exact_mod_cast h3
  obtain ⟨C, hC, hlate⟩ := D.exists_patternRooms hS hsw h
  obtain ⟨α, ε, hα, hε, hεη, hq, hnum⟩ := exists_small (Fintype.card S) hC h0 (by omega) hn
  refine ⟨D.c_sq, fun g => (D.c_comm g).eq, ε / 2, half_pos hε, ?_⟩
  filter_upwards [hlate ε hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM (not_lt.1 hc)
  exact R.no_rooms hη hn2 hd hα.le hK hC hε.le (by linarith) (by linarith) hnum

end

end GroupApproximation.TwoTapes.Hotel

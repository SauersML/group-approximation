import GroupApproximation.TwoTapes.Crew.End
import GroupApproximation.TwoTapes.Hotel.LatePatterns
import GroupApproximation.TwoTapes.Unseen.Copies
import GroupApproximation.TwoTapes.Unseen.Late
import GroupApproximation.TwoTapes.Unseen.Statement

/-!
# Cheap copies look commutative

`End.lean` has the end of the proof for one term of a model with rooms as in `CrewRooms`.  Here we show that every good
enough model has these rooms, make the choices, and prove the theorem.

| in the text | in Lean |
|---|---|
| the rooms and copies of the theorem | `Unseen.Rooms`, and `crewOf` for the lemma "Copies are free" |
| different rooms commute | `rooms_comm` |
| "Two moves that notice each other": `w` and `x` are `b` and `b'`, turned by one unitary matrix | `late_pair` |
| if `ℓ = 0`, then all elements of `S` commute | `commute_of_price_zero` |
| the choice of `ε` for the price, and the numbers `n` and `K` | `exists_price` |
| the fields of `CrewRooms` | `exists_crewRooms` |
| two elements of `S` commute in the limit | `late_commute_pair` |
| if all pairs in `S` commute in the limit, so does `A` | `late_commute_closure` |
| the theorem | `cheapCopies` |

For the last but one step we use the normal subgroup of all elements whose matrices tend to `1` (`unseen`).
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Hotel Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Group G]

/-! ### Copies -/

section Group

variable {s : S → G} {σ : G} {n l : ℕ}

theorem inv_of_sq {g : G} (h : g * g = 1) : g⁻¹ = g := inv_eq_of_mul_eq_one_left h

theorem copyBy_mul (hσ : σ * σ = 1) {p : G} (hp : p * p = 1) (a b : G) :
    Unseen.copyBy σ p (a * b) = Unseen.copyBy σ p a * Unseen.copyBy σ p b := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  simp only [Unseen.copyBy, mul_assoc, h1, h2]

theorem copyBy_one (hσ : σ * σ = 1) {p : G} (hp : p * p = 1) : Unseen.copyBy σ p 1 = 1 := by
  rw [Unseen.copyBy, mul_one, hσ, mul_one, hp]

theorem copyBy_square (hσ : σ * σ = 1) {p : G} (hp : p * p = 1) {b : G} (hb : b * b = 1) :
    Unseen.copyBy σ p b * Unseen.copyBy σ p b = 1 := by
  rw [← copyBy_mul hσ hp, hb, copyBy_one hσ hp]

/-- The copy knows the original. -/
theorem copyBy_back (hσ : σ * σ = 1) {p : G} (hp : p * p = 1) (b : G) :
    σ * (p * Unseen.copyBy σ p b * p) * σ = b := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  simp only [Unseen.copyBy, mul_assoc, h1, h2, hσ, mul_one]

theorem gen_mem (s : S → G) (t : S) : s t ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨t, rfl⟩

/-- Different rooms commute. -/
theorem rooms_comm
    (hm : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ))
    (R : Unseen.Rooms s σ n l) {i j : ℕ} (hi : i ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n) (hij : i ≠ j) {a b : G}
    (ha : a ∈ Subgroup.closure (Set.range s)) (hb : b ∈ Subgroup.closure (Set.range s)) :
    Commute (Unseen.copyBy σ (R.p i) a) (Unseen.copyBy σ (R.p j) b) := by
  have h1 : Commute (Unseen.copyBy σ (R.p i) a) (R.p j) := (R.p_comm i hi j hj hj' hij a ha).symm
  have h2 : Commute (Unseen.copyBy σ (R.p i) a) (σ * b * σ) := hm _ (R.copy_mem i hi a ha) _ hb
  exact (h1.mul_right h2).mul_right h1

/-- The rooms `1, …, n`, as the lemma "Copies are free" needs them. -/
def crewOf (hs : ∀ t, s t * s t = 1) (hσ : σ * σ = 1)
    (hm : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ))
    (R : Unseen.Rooms s σ n l) : Unseen.Crew S G n where
  s := s
  copy i t := Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t)
  plus := R.plus
  copy_sq i t := copyBy_square hσ (R.p_sq _ (Nat.succ_le_of_lt i.isLt)) (hs t)
  plus_sq := R.plus_sq
  copy_mem i t := R.copy_mem _ (Nat.succ_le_of_lt i.isLt) _ (gen_mem s t)
  plus_mem t := by
    obtain ⟨w, -, h⟩ := R.price t
    rw [h]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 hx
    exact gen_mem s t'
  copy_comm i j hij t t' := rooms_comm hm R (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_succ (Nat.zero_le _))
    (Nat.succ_le_of_lt j.isLt) (fun h => hij (Fin.ext (Nat.succ_injective h))) (gen_mem s t) (gen_mem s t')
  copy_comm_rest i t t' := (R.rest_comm t' (s t) (gen_mem s t) ((i : ℕ) + 1) (Nat.succ_le_succ (Nat.zero_le _))
    (Nat.succ_le_of_lt i.isLt)).symm

/-- If every `s_+` is the empty product, then the elements of `S` commute. -/
theorem commute_of_price_zero (hσ : σ * σ = 1) (R : Unseen.Rooms s σ n 0) (hn : 1 ≤ n) (b b' : S) :
    Commute (s b) (s b') := by
  have hp := R.p_sq 1 hn
  have h1 := R.rest_comm b (s b') (gen_mem s b') 1 le_rfl hn
  obtain ⟨w, hw, h2⟩ := R.price b
  have hw0 : w = [] := by
    cases w with
    | nil => rfl
    | cons x v => exact absurd hw (Nat.not_succ_le_zero _)
  rw [h2, hw0, List.map_nil, List.prod_nil, one_mul] at h1
  have h3 : Unseen.copyBy σ (R.p 1) (s b * s b') = Unseen.copyBy σ (R.p 1) (s b' * s b) := by
    rw [copyBy_mul hσ hp, copyBy_mul hσ hp, h1.eq]
  have h4 := copyBy_back hσ hp (s b * s b')
  rw [h3, copyBy_back hσ hp] at h4
  exact h4.symm

end Group

/-! ### The same in good models -/

section Models

variable {σ p p' : G}

/-- The move `b`, seen through `σ p`. -/
def seen (σ p b : G) (M : Model G) : UMat M.1 := (hermU σ M * hermU p M)⁻¹ * M.2 b * (hermU σ M * hermU p M)

theorem near_seen (hσ : σ * σ = 1) (hp : p * p = 1) (b : G) : Near (seen σ p b) (Unseen.copyBy σ p b) := by
  have h1 := (near_hermU hσ).mul (near_hermU hp)
  have h2 := (h1.inv.mul (Near.of b)).mul h1
  have e : (σ * p)⁻¹ * b * (σ * p) = Unseen.copyBy σ p b := by
    rw [_root_.mul_inv_rev, inv_of_sq hσ, inv_of_sq hp]
    simp only [Unseen.copyBy, mul_assoc]
  rw [e] at h2
  exact h2

/-- What hangs in the room of `p'` feels a move, seen through `σ p`, as the copy of the move in the room of `p`. -/
theorem late_hang (hσ : σ * σ = 1) (hp : p * p = 1) (hp' : p' * p' = 1) {b : G}
    (h : Commute p' (Unseen.copyBy σ p b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in TwoTapes.late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (seen σ p b M) (lconj (hermU p' M) Z) - lconj (hermU p' M) Z)
        ≤ lnorm (lconj (M.2 (Unseen.copyBy σ p b)) Z - Z) + ε := by
  have h1 := near_hermU hp'
  have h2 := (h1.inv.mul (near_seen hσ hp b)).mul h1
  have e : p'⁻¹ * Unseen.copyBy σ p b * p' = Unseen.copyBy σ p b := by
    rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  rw [e] at h2
  filter_upwards [h2.lconj_sub (Near.of _) hε] with M h3 ι _ Z hZ
  rw [lnorm_carry]
  have h4 := h3 ι Z hZ
  have h5 := lnorm_sub_le (lconj ((hermU p' M)⁻¹ * seen σ p b M * hermU p' M) Z)
    (lconj (M.2 (Unseen.copyBy σ p b)) Z) Z
  linarith

/-- A move, seen through `σ p`, does not notice what its copy commutes with. -/
theorem late_blind (hσ : σ * σ = 1) (hp : p * p = 1) {b y : G} (hy : y * y = 1)
    (h : Commute (Unseen.copyBy σ p b) y) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G,
      mnorm (((seen σ p b M * hermU y M * (seen σ p b M)⁻¹ : UMat M.1) : Mat M.1) - (hermU y M : Mat M.1)) ≤ ε := by
  have h1 := ((near_seen hσ hp b).mul (near_hermU hy)).mul (near_seen hσ hp b).inv
  have e : Unseen.copyBy σ p b * y * (Unseen.copyBy σ p b)⁻¹ = y := by rw [h.eq, mul_inv_cancel_right]
  rw [e] at h1
  exact near_close h1 (near_hermU hy) hε

/-- An element of `A` that commutes with `p'` moves what hangs in the room of `p'` as little as the list itself. -/
theorem late_still [Fintype S] {s : S → G} (hp' : p' * p' = 1) {y : G} (hy : y * y = 1) (h : Commute p' y) {C : ℝ}
    (hC : 0 ≤ C) (hctl : Lamps.Ctl s (gl y) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in TwoTapes.late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU y M) (lconj (hermU p' M) Z) - lconj (hermU p' M) Z)
        ≤ C * energy (Lamps.fam M s) Z + ε := by
  have hp := near_hermU hp'
  have h1 := (hp.inv.mul (near_hermU hy)).mul hp
  have e : p'⁻¹ * y * p' = y := by rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  rw [e] at h1
  filter_upwards [h1.lconj_sub (Near.of y) (half_pos hε), Lamps.late_ctl hC hctl (half_pos hε)] with M h2 h3 ι _ Z hZ
  rw [lnorm_carry]
  linarith [h2 ι Z hZ, h3 ι Z hZ, lnorm_sub_le (lconj ((hermU p' M)⁻¹ * hermU y M * hermU p' M) Z) (lconj (M.2 y) Z) Z]

/-- The product of two copies is the product of the originals, turned by one unitary matrix. -/
theorem late_turned (hσ : σ * σ = 1) (hp : p * p = 1) {b b' : G} (hb : b * b = 1) (hb' : b' * b' = 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G,
      mnorm (((hermU (Unseen.copyBy σ p b) M * hermU (Unseen.copyBy σ p b') M : UMat M.1) : Mat M.1)
        - (((hermU σ M * hermU p M)⁻¹ * (M.2 b * M.2 b') * (hermU σ M * hermU p M) : UMat M.1) : Mat M.1)) ≤ ε := by
  have h1 := (near_hermU (copyBy_square hσ hp hb)).mul (near_hermU (copyBy_square hσ hp hb'))
  have h2 := (near_seen hσ hp b).mul (near_seen hσ hp b')
  filter_upwards [near_close h1 h2 hε] with M h3
  have h4 : mnorm (((hermU (Unseen.copyBy σ p b) M * hermU (Unseen.copyBy σ p b') M : UMat M.1) : Mat M.1)
      - ((seen σ p b M * seen σ p b' M : UMat M.1) : Mat M.1)) ≤ ε := h3
  have e : seen σ p b M * seen σ p b' M
      = (hermU σ M * hermU p M)⁻¹ * (M.2 b * M.2 b') * (hermU σ M * hermU p M) := by
    rw [seen, seen]
    generalize hermU σ M * hermU p M = T
    simp only [mul_assoc, mul_inv_cancel_left]
  rwa [e] at h4

/-- Two copies in the same room get in each other's way as much as the originals. -/
theorem late_pair (hσ : σ * σ = 1) (hp : p * p = 1) {b b' : G} (hb : b * b = 1) (hb' : b' * b' = 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G,
      mnorm ((M.2 b : Mat M.1) * (M.2 b' : Mat M.1) - (M.2 b' : Mat M.1) * (M.2 b : Mat M.1))
        ≤ mnorm ((hermU (Unseen.copyBy σ p b) M : Mat M.1) * (hermU (Unseen.copyBy σ p b') M : Mat M.1)
            - (hermU (Unseen.copyBy σ p b') M : Mat M.1) * (hermU (Unseen.copyBy σ p b) M : Mat M.1)) + ε := by
  filter_upwards [late_turned hσ hp hb hb' (half_pos hε), late_turned hσ hp hb' hb (half_pos hε)] with M h1 h2
  obtain ⟨T, hT⟩ : ∃ T : UMat M.1, T = hermU σ M * hermU p M := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : UMat M.1, W = hermU (Unseen.copyBy σ p b) M := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : UMat M.1, X = hermU (Unseen.copyBy σ p b') M := ⟨_, rfl⟩
  rw [← hT, ← hW, ← hX] at h1 h2
  rw [← hW, ← hX]
  have e1 : ((T⁻¹ * (M.2 b * M.2 b') * T : UMat M.1) : Mat M.1) - ((T⁻¹ * (M.2 b' * M.2 b) * T : UMat M.1) : Mat M.1)
      = ((T⁻¹ : UMat M.1) : Mat M.1) * ((M.2 b : Mat M.1) * (M.2 b' : Mat M.1) - (M.2 b' : Mat M.1) * (M.2 b : Mat M.1))
        * (T : Mat M.1) := by
    have h3 : ((T⁻¹ : UMat M.1) : Mat M.1)
          * ((M.2 b : Mat M.1) * (M.2 b' : Mat M.1) - (M.2 b' : Mat M.1) * (M.2 b : Mat M.1)) * (T : Mat M.1)
        = ((T⁻¹ : UMat M.1) : Mat M.1) * ((M.2 b : Mat M.1) * (M.2 b' : Mat M.1)) * (T : Mat M.1)
          - ((T⁻¹ : UMat M.1) : Mat M.1) * ((M.2 b' : Mat M.1) * (M.2 b : Mat M.1)) * (T : Mat M.1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    exact h3.symm
  have e2 : mnorm ((M.2 b : Mat M.1) * (M.2 b' : Mat M.1) - (M.2 b' : Mat M.1) * (M.2 b : Mat M.1))
      = mnorm (((T⁻¹ * (M.2 b * M.2 b') * T : UMat M.1) : Mat M.1)
        - ((T⁻¹ * (M.2 b' * M.2 b) * T : UMat M.1) : Mat M.1)) := by
    rw [e1, mnorm_mul_unitary, mnorm_unitary_mul]
  have e3 : (W : Mat M.1) * (X : Mat M.1) - (X : Mat M.1) * (W : Mat M.1)
      = ((W * X : UMat M.1) : Mat M.1) - ((X * W : UMat M.1) : Mat M.1) := rfl
  rw [e2, e3]
  rw [mnorm_sub_rev] at h1
  linarith [mnorm_sub_le ((T⁻¹ * (M.2 b * M.2 b') * T : UMat M.1) : Mat M.1) ((W * X : UMat M.1) : Mat M.1)
    ((T⁻¹ * (M.2 b' * M.2 b) * T : UMat M.1) : Mat M.1),
    mnorm_sub_le ((W * X : UMat M.1) : Mat M.1) ((X * W : UMat M.1) : Mat M.1)
      ((T⁻¹ * (M.2 b' * M.2 b) * T : UMat M.1) : Mat M.1)]

end Models

/-! ### All together -/

/-- **The rooms.**  In every good enough model there are rooms as in `CrewRooms`.  The two moves in the room `0` are the
copies of `s b` and `s b'`. -/
theorem exists_crewRooms [Fintype S] {s : S → G} {σ : G} {n l : ℕ} (hS : Nonempty S) (hs : ∀ t, s t * s t = 1)
    (hσ : σ * σ = 1)
    (hm : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ))
    (R : Unseen.Rooms s σ n l) (b b' : S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in TwoTapes.late G,
      ∃ Q : CrewRooms S M.1 n (Fintype.card S * (l : ℝ) ^ 2 + 1) C ε,
        Q.w = hermU (Unseen.copyBy σ (R.p 0) (s b)) M ∧ Q.x = hermU (Unseen.copyBy σ (R.p 0) (s b')) M := by
  obtain ⟨q, C₁, hC₁, hfree⟩ := (crewOf hs hσ hm R).free (boundedLists G) hS R.price
  have h0 : 0 ≤ n := Nat.zero_le n
  have hle : ∀ i : Fin n, (i : ℕ) + 1 ≤ n := fun i => Nat.succ_le_of_lt i.isLt
  have hge : ∀ i : Fin n, 1 ≤ (i : ℕ) + 1 := fun i => Nat.le_add_left 1 i
  have hp : ∀ i : Fin n, R.p ((i : ℕ) + 1) * R.p ((i : ℕ) + 1) = 1 := fun i => R.p_sq _ (hle i)
  have hmem : ∀ t, Unseen.copyBy σ (R.p 0) (s t) ∈ Subgroup.closure (Set.range s) := fun t =>
    R.copy_mem 0 h0 _ (gen_mem s t)
  have hsq : ∀ t, Unseen.copyBy σ (R.p 0) (s t) * Unseen.copyBy σ (R.p 0) (s t) = 1 := fun t =>
    copyBy_square hσ (R.p_sq 0 h0) (hs t)
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := S)
    (P := fun t C => Lamps.Ctl s (gl (Unseen.copyBy σ (R.p 0) (s t))) C) (fun _ _ _ h1 h2 => h2.weaken h1) fun t =>
      Lamps.exists_ctl (hmem t)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  have e0 : ∀ᶠ M in TwoTapes.late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ i : Fin n, esq (Lamps.fam M fun t => Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t))
          (fun j => avgLin M.2 ((crewOf hs hσ hm R).Lam q i) (Z j))
          ≤ (Fintype.card S * (l : ℝ) ^ 2 + 1) * esq (Lamps.fam M s) Z + ε ∧
        ∀ i : Fin n, lnorm ((fun j => avgLin M.2 ((crewOf hs hσ hm R).Lam q i) (Z j)) - Z)
          ≤ C₁ * energy (Lamps.fam M s) Z + ε := by
    filter_upwards [hfree ε hε] with M h ι _ Z hZ
    have h1 := h ι Z hZ
    simp only [act_eq] at h1
    exact h1
  have e1 : ∀ᶠ M in TwoTapes.late G, ∀ (i j : Fin n) (t : S), j ≠ i → ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (seen σ (R.p ((i : ℕ) + 1)) (s t) M) (lconj (hermU (R.p ((j : ℕ) + 1)) M) Z)
          - lconj (hermU (R.p ((j : ℕ) + 1)) M) Z)
        ≤ lnorm (lconj (M.2 (Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t))) Z - Z) + ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun t => ?_
    rcases eq_or_ne j i with hij | hij
    · exact Eventually.of_forall fun M h => absurd hij h
    · have hc : Commute (R.p ((j : ℕ) + 1)) (Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t)) :=
        R.p_comm _ (hle i) _ (hge j) (hle j) (fun h => hij (Fin.ext (Nat.add_right_cancel h)).symm) (s t) (gen_mem s t)
      filter_upwards [late_hang hσ (hp i) (hp j) hc hε] with M h _ using h
  have e2 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (t t' : S),
      mnorm (((seen σ (R.p ((i : ℕ) + 1)) (s t) M * hermU (Unseen.copyBy σ (R.p 0) (s t')) M
          * (seen σ (R.p ((i : ℕ) + 1)) (s t) M)⁻¹ : UMat M.1) : Mat M.1)
        - (hermU (Unseen.copyBy σ (R.p 0) (s t')) M : Mat M.1)) ≤ ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun t => eventually_all.2 fun t' => ?_
    have hc : Commute (Unseen.copyBy σ (R.p 0) (s t')) (Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t)) :=
      rooms_comm hm R h0 (hge i) (hle i) (Nat.succ_ne_zero _).symm (gen_mem s t') (gen_mem s t)
    exact late_blind hσ (hp i) (hsq t') hc.symm hε
  have e3 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (t : S) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU (Unseen.copyBy σ (R.p 0) (s t)) M) (lconj (hermU (R.p ((i : ℕ) + 1)) M) Z)
        - lconj (hermU (R.p ((i : ℕ) + 1)) M) Z) ≤ C₂ * energy (Lamps.fam M s) Z + ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun t => ?_
    have hc : Commute (R.p ((i : ℕ) + 1)) (Unseen.copyBy σ (R.p 0) (s t)) :=
      R.p_comm 0 h0 _ (hge i) (hle i) (Nat.succ_ne_zero _).symm (s t) (gen_mem s t)
    exact late_still (hp i) (hsq t) hc hC₂ (hctl t) hε
  filter_upwards [e0, e1, e2, e3] with M h1 h2 h3 h4
  have hstill : ∀ (t : S) (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU (Unseen.copyBy σ (R.p 0) (s t)) M) (lconj (hermU (R.p ((i : ℕ) + 1)) M) Z)
        - lconj (hermU (R.p ((i : ℕ) + 1)) M) Z) ≤ (C₁ + C₂) * energy (Lamps.fam M s) Z + ε := fun t i ι _ Z hZ =>
    (h4 i t ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
  exact ⟨{
    g := Lamps.fam M s
    u := hermU σ M
    r := fun i => hermU (R.p ((i : ℕ) + 1)) M
    c := fun i => Lamps.fam M fun t => Unseen.copyBy σ (R.p ((i : ℕ) + 1)) (s t)
    w := hermU (Unseen.copyBy σ (R.p 0) (s b)) M
    x := hermU (Unseen.copyBy σ (R.p 0) (s b')) M
    L := fun i => avgLin M.2 ((crewOf hs hσ hm R).Lam q i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    w_herm := hermU_herm _ M
    x_herm := hermU_herm _ M
    L_star := fun i m => avgLin_star M.2 _ m
    L_bdd := fun i ι _ Z hZ => by
      have h8 := ((crewOf hs hσ hm R).isAvg_Lam q i hS).bdd M.2 hZ
      rwa [act_eq] at h8
    L_honest := fun i ι _ Z v hv hZ => by
      have h8 := honest_act ((crewOf hs hσ hm R).isAvg_Lam q i hS) M.2 hv hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => ((h1 ι Z hZ).2 i).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    free := fun ι _ Z hZ => (h1 ι Z hZ).1
    hang := fun i j hj t ι _ Z hZ => h2 i j t hj ι Z hZ
    blind_w := fun i t => h3 i t b
    blind_x := fun i t => h3 i t b'
    check_w := fun i ι _ Z hZ => hstill b i ι Z hZ
    check_x := fun i ι _ Z hZ => hstill b' i ι Z hZ }, rfl, rfl⟩

/-! ### The choices -/

/-- **The choice of the price.**  `m` is the number of elements of `S`.  If every `s_+` is a product of at most `l ≤ e √n`
elements of `S`, and `l ≥ 1`, then there are so many rooms that all numbers fit. -/
theorem exists_price {m δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ e : ℝ, 0 < e ∧ ∀ n l : ℕ, 1 ≤ l →
    (l : ℝ) ≤ e * √n → 2 ≤ n ∧ 16 * (m * (l : ℝ) ^ 2 + 1) ≤ δ / 64 * n ∧
      430 * (δ / 86000) + 4 * √(2 / n) ≤ δ / 100 := by
  have hm0 : 0 < 2048 * m := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = δ / (2048 * m) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact div_pos hδ hm0
  have h1 : e * (2048 * m) = δ := by rw [he]; exact div_mul_cancel₀ _ hm0.ne'
  have h2 : 2048 * e ≤ δ := by
    have h3 : e * 1 ≤ e * m := mul_le_mul_of_nonneg_left hm he0.le
    linarith
  refine ⟨e, he0, fun n l hl hle => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(n : ℝ) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = n := by rw [hr]; exact Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hr] at hle
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
  have h3 : (l : ℝ) ^ 2 ≤ e ^ 2 * n := by
    rw [← hr2, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hle 2
  have h5 : 1 ≤ e ^ 2 * n := (one_le_pow₀ hl1).trans h3
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero] at h5
      linarith
    · exact Nat.cast_pos.2 h
  have h6 : e ^ 2 ≤ 1 / 2048 * e := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) he0.le
  refine ⟨?_, ?_, ?_⟩
  · have h7 : e ^ 2 * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have h8 : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast h8
  · have h7 : m * (l : ℝ) ^ 2 ≤ m * (e ^ 2 * n) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h8 : 1 ≤ m * (e ^ 2 * n) := h5.trans (le_mul_of_one_le_left (by linarith) hm)
    have h9 : m * (e ^ 2 * n) = δ / 2048 * (e * n) := by
      rw [← h1]
      ring
    have h10 : e * n ≤ 1 / 2048 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have h11 : δ / 2048 * (e * n) ≤ δ / 2048 * (1 / 2048 * n) := mul_le_mul_of_nonneg_left h10 (by linarith)
    have h12 : 0 < δ * n := mul_pos hδ hn0
    rw [h9] at h7 h8
    linarith
  · have h7 : √(2 / (n : ℝ)) ≤ 2 * e := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, (div_le_iff₀ hn0).2 ?_⟩
      have h8 : (2 * e) ^ 2 * n = 4 * (e ^ 2 * n) := by ring
      rw [h8]
      linarith
    linarith

/-- **The choice of the quality** of the model, when all other numbers are fixed. -/
theorem exists_quality {C c ρ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C * √(c * ε) + ε ≤ ρ := by
  have hC1 : 0 < 2 * (C + 1) := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ρ / (2 * (C + 1)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos hρ hC1
  have ha1 : a * (2 * (C + 1)) = ρ := by rw [ha]; exact div_mul_cancel₀ _ hC1.ne'
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (ρ / 2) (a ^ 2 / c) := ⟨_, rfl⟩
  have h1 : 0 < ε := by rw [he]; exact lt_min (by linarith) (div_pos (pow_pos ha0 2) hc)
  have h2 : ε ≤ ρ / 2 := by rw [he]; exact min_le_left _ _
  have h3 : ε * c ≤ a ^ 2 := by
    rw [← le_div_iff₀ hc, he]
    exact min_le_right _ _
  have h4 : √(c * ε) ≤ a := Real.sqrt_le_iff.2 ⟨ha0.le, by rw [mul_comm]; exact h3⟩
  have h5 : C * √(c * ε) ≤ C * a := mul_le_mul_of_nonneg_left h4 hC
  exact ⟨ε, h1, by linarith, by linarith⟩

/-! ### Two elements of `S` -/

/-- **Two elements of `S` commute in the limit.** -/
theorem late_commute_pair [Fintype S] {s : S → G} {σ : G} (hs : ∀ t, s t * s t = 1) (hσ : σ * σ = 1)
    (hm : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ))
    (hcheap : ∀ ε : ℝ, 0 < ε → ∃ n l : ℕ, 1 ≤ n ∧ (l : ℝ) ≤ ε * √n ∧ Nonempty (Unseen.Rooms s σ n l)) (b b' : S)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G,
      mnorm ((M.2 (s b) : Mat M.1) * (M.2 (s b') : Mat M.1) - (M.2 (s b') : Mat M.1) * (M.2 (s b) : Mat M.1)) ≤ ε := by
  have hS : Nonempty S := ⟨b⟩
  have hm1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨δ, hd⟩ : ∃ δ, δ = min 1 (ε ^ 2 / 16) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hd]; exact lt_min one_pos (div_pos (pow_pos hε 2) (by norm_num))
  have hδ1 : δ ≤ 1 := by rw [hd]; exact min_le_left _ _
  have hδε : δ ≤ ε ^ 2 / 16 := by rw [hd]; exact min_le_right _ _
  obtain ⟨e, he, hch⟩ := exists_price hm1 hδ hδ1
  obtain ⟨n, l, hn, hl, ⟨R⟩⟩ := hcheap e he
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0
    exact late_commute (commute_of_price_zero hσ R hn b b') hε
  obtain ⟨hn2, hK, hnum⟩ := hch n l h0 hl
  obtain ⟨C, hC, hlate⟩ := exists_crewRooms hS hs hσ hm R b b'
  have hc : 0 < 2 * (4 + 273 * (Fintype.card S : ℝ)) / (δ / 64) := by positivity
  obtain ⟨ε₁, h1, h2, h3⟩ := exists_quality (ρ := δ / 86000) hC hc (by linarith) (by linarith)
  have e1 : 2 * (4 + 273 * (Fintype.card S : ℝ)) / (δ / 64) * ε₁ = 2 * (4 + 273 * (Fintype.card S : ℝ)) * ε₁ / (δ / 64) :=
    div_mul_eq_mul_div _ _ _
  rw [e1] at h3
  filter_upwards [hlate ε₁ h1, late_pair hσ (R.p_sq 0 (Nat.zero_le n)) (hs b) (hs b') (half_pos hε)] with M h4 h5
  obtain ⟨Q, hw, hx⟩ := h4
  rw [← hw, ← hx] at h5
  by_contra hcon
  rw [not_le] at hcon
  rcases Nat.eq_zero_or_pos M.1 with h6 | h6
  · haveI : IsEmpty (Fin M.1) := by rw [h6]; infer_instance
    have h7 : (M.2 (s b) : Mat M.1) * (M.2 (s b') : Mat M.1) - (M.2 (s b') : Mat M.1) * (M.2 (s b) : Mat M.1) = 0 :=
      Matrix.ext fun i => isEmptyElim i
    rw [h7, mnorm_zero] at hcon
    linarith
  refine Q.no_rooms h6 hn2 hC h1.le h2 hδ hδ1 ?_ hK (ρ := δ / 86000) (by linarith) h3 hnum
  have h8 : ε / 2 ≤ mnorm ((Q.w : Mat M.1) * (Q.x : Mat M.1) - (Q.x : Mat M.1) * (Q.w : Mat M.1)) := by linarith
  have h9 := pow_le_pow_left₀ (half_pos hε).le h8 2
  rw [mnorm_sq] at h9
  have h10 : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
  rw [h10] at h9
  linarith

/-! ### From `S` to `A` -/

/-- The elements whose matrices tend to `1` as models get better. -/
def unseen (G : Type) [Group G] : Subgroup G where
  carrier := {g | Near (fun M : Model G => (1 : UMat M.1)) g}
  one_mem' := by
    show Near (fun M : Model G => (1 : UMat M.1)) (1 : G)
    intro ε hε
    filter_upwards [late_one (G := G) hε] with M h
    rw [mnorm_sub_rev]
    exact h
  mul_mem' := by
    intro a b ha hb
    have ha' : Near (fun M : Model G => (1 : UMat M.1)) a := ha
    have hb' : Near (fun M : Model G => (1 : UMat M.1)) b := hb
    have h := ha'.mul hb'
    simp only [mul_one] at h
    exact h
  inv_mem' := by
    intro a ha
    have ha' : Near (fun M : Model G => (1 : UMat M.1)) a := ha
    have h := ha'.inv
    simp only [inv_one] at h
    exact h

theorem unseen_normal (G : Type) [Group G] : (unseen G).Normal := by
  refine ⟨fun k hk g => ?_⟩
  have hk' : Near (fun M : Model G => (1 : UMat M.1)) k := hk
  have h := ((Near.of g).mul hk').mul (Near.of g).inv
  simp only [mul_one, mul_inv_cancel] at h
  exact h

/-- Two elements commute in the limit if and only if no good model sees their commutator. -/
theorem late_commute_iff {a b : G} : (∀ ε : ℝ, 0 < ε → ∀ᶠ M in TwoTapes.late G,
    mnorm ((M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 b : Mat M.1) * (M.2 a : Mat M.1)) ≤ ε)
      ↔ a * b * (b * a)⁻¹ ∈ unseen G := by
  constructor
  · intro h
    show Near (fun M : Model G => (1 : UMat M.1)) (a * b * (b * a)⁻¹)
    intro ε hε
    have hV := ((Near.of a).mul (Near.of b)).mul ((Near.of b).mul (Near.of a)).inv
    filter_upwards [h _ (half_pos hε), hV _ (half_pos hε)] with M h1 h2
    obtain ⟨A, hA⟩ : ∃ A : UMat M.1, A = M.2 a := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : UMat M.1, B = M.2 b := ⟨_, rfl⟩
    have h3 : mnorm ((A : Mat M.1) * (B : Mat M.1) - (B : Mat M.1) * (A : Mat M.1)) ≤ ε / 2 := by
      rw [hA, hB]
      exact h1
    have h4 : mnorm (((A * B * (B * A)⁻¹ : UMat M.1) : Mat M.1) - (M.2 (a * b * (b * a)⁻¹) : Mat M.1)) ≤ ε / 2 := by
      rw [hA, hB]
      exact h2
    show mnorm (((1 : UMat M.1) : Mat M.1) - (M.2 (a * b * (b * a)⁻¹) : Mat M.1)) ≤ ε
    have e1 : (((1 : UMat M.1) : Mat M.1) - ((A * B * (B * A)⁻¹ : UMat M.1) : Mat M.1)) * ((B * A : UMat M.1) : Mat M.1)
        = (B : Mat M.1) * (A : Mat M.1) - (A : Mat M.1) * (B : Mat M.1) := by
      have e2 : ((A * B * (B * A)⁻¹ : UMat M.1) : Mat M.1) * ((B * A : UMat M.1) : Mat M.1)
          = ((A * B * (B * A)⁻¹ * (B * A) : UMat M.1) : Mat M.1) := rfl
      have e3 : ((1 : UMat M.1) : Mat M.1) = 1 := rfl
      have e5 : ((B * A : UMat M.1) : Mat M.1) - ((A * B : UMat M.1) : Mat M.1)
          = (B : Mat M.1) * (A : Mat M.1) - (A : Mat M.1) * (B : Mat M.1) := rfl
      have e6 : A * B * (B * A)⁻¹ * (B * A) = A * B := inv_mul_cancel_right _ _
      rw [Matrix.sub_mul, e2, e6, e3, Matrix.one_mul, e5]
    have e4 : mnorm (((1 : UMat M.1) : Mat M.1) - ((A * B * (B * A)⁻¹ : UMat M.1) : Mat M.1)) ≤ ε / 2 := by
      rw [← mnorm_mul_unitary _ (B * A), e1, mnorm_sub_rev]
      exact h3
    linarith [mnorm_sub_le ((1 : UMat M.1) : Mat M.1) ((A * B * (B * A)⁻¹ : UMat M.1) : Mat M.1)
      (M.2 (a * b * (b * a)⁻¹) : Mat M.1)]
  · intro h ε hε
    have hk : Near (fun M : Model G => (1 : UMat M.1)) (a * b * (b * a)⁻¹) := h
    have h1 := hk.mul ((Near.of b).mul (Near.of a))
    rw [inv_mul_cancel_right] at h1
    simp only [one_mul] at h1
    filter_upwards [near_close ((Near.of a).mul (Near.of b)) h1 hε] with M h2
    exact h2

/-- If the elements of `S` commute in the limit, so do all their products. -/
theorem late_commute_closure {s : S → G} (h : ∀ (t t' : S) (ε : ℝ), 0 < ε → ∀ᶠ M in TwoTapes.late G,
      mnorm ((M.2 (s t) : Mat M.1) * (M.2 (s t') : Mat M.1) - (M.2 (s t') : Mat M.1) * (M.2 (s t) : Mat M.1)) ≤ ε)
    {a b : G} (ha : a ∈ Subgroup.closure (Set.range s)) (hb : b ∈ Subgroup.closure (Set.range s)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G,
      mnorm ((M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 b : Mat M.1) * (M.2 a : Mat M.1)) ≤ ε := by
  haveI := unseen_normal G
  obtain ⟨f, hf⟩ : ∃ f : G →* G ⧸ unseen G, ∀ g, f g = 1 ↔ g ∈ unseen G :=
    ⟨QuotientGroup.mk' _, fun g => QuotientGroup.eq_one_iff g⟩
  have hf2 : ∀ x y : G, Commute (f x) (f y) ↔ x * y * (y * x)⁻¹ ∈ unseen G := by
    intro x y
    have h0 : x * y * (y * x)⁻¹ ∈ unseen G ↔ f x * f y = f y * f x := by
      rw [← hf, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    exact h0.symm
  have h1 : ∀ t t', Commute (f (s t)) (f (s t')) := fun t t' => (hf2 _ _).2 (late_commute_iff.1 (h t t'))
  have h2 : ∀ t, Commute (f a) (f (s t)) := by
    intro t
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t', rfl⟩ := hx
      exact h1 t' t
    | one => rw [map_one]; exact Commute.one_left _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
    | inv x _ hx => rw [map_inv]; exact hx.inv_left
  have h3 : Commute (f a) (f b) := by
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t', rfl⟩ := hx
      exact h2 t'
    | one => rw [map_one]; exact Commute.one_right _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
    | inv x _ hx => rw [map_inv]; exact hx.inv_right
  exact late_commute_iff.2 ((hf2 a b).1 h3) ε hε

/-! ### The theorem -/

/-- **Cheap copies look commutative.**  Suppose that for each `ε > 0` there are a number `n` and copies of a crew in `n` rooms,
such that every member of the crew can do its job in all these rooms at once for the price of at most `ε √n` jobs.  Then in
every imitation whose errors are small on average, any two members of the crew commute in the limit, and so do all their
products. -/
theorem cheapCopies : Unseen.CheapCopies := by
  intro S G _ _ s σ hs hσ hm hcheap φ hφ a ha b hb
  refine Text.tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
  exact Unseen.eventually_late hφ
    (P := fun M => mnorm ((M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 b : Mat M.1) * (M.2 a : Mat M.1)) ≤ ε)
    (late_commute_closure (fun t t' _ hε' => late_commute_pair hs hσ hm hcheap t t' hε') ha hb hε)

end

end GroupApproximation.TwoTapes.Crew

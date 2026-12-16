import GroupApproximation.TwoTapes.Hotel.PaperGroup

/-!
# The numbers of the text: `12`, `1450`, `145000` and `1.5 · 10¹¹`

At the end of Detail A the text says: every `s_∞` with `s ∈ S` is a product of at most `5 + 1 + 5 + 1 = 12`
elements of `S`.  So `K = 1450` will do in the lemma "Copies are free", with `n = 145000` in the first proof and
`n = 1.5 · 10¹¹` in the second one.  This file proves it.  The other files only say that some `K` and some `n` do.
The two values of `n` stand in the proofs of the last two theorems, not in their statements.

| in the text | in Lean |
|---|---|
| each `s_∞` is a product of at most `12` elements of `S` | `Thirteen.paperGroup_twelve` |
| "Copies are free" with `K = (ℓ² + 1) |S|`, for every group as in `Hotel` | `Hotel.copies_free_number` |
| the same for `G` with `K = 1450`, written out | `Thirteen.paperGroup_copies_free` |
| the `Λ_i` are averages of finitely many elements of `A` | `Hotel.isAverage_Lam` |
| the first proof works if `n ≥ 100 K` and `n > 0` | `Hotel.awayOp_of_free` |
| the first proof, carried out for `G` with `n = 145000` | `Thirteen.paperGroup_not_mf_with_numbers` |
| the second proof works if `n ≥ 100 K / η` and `n ≥ 10⁶`, where `η = 10⁻⁶` | `Hotel.away_of_free` |
| the second proof, carried out for `G` with `n = 1.5 · 10¹¹` | `Thirteen.paperGroup_away_with_numbers` |

The proofs are those of `Copies`, `CopiesModels`, `Counting`, `LateRooms` and `End`.  There the numbers are chosen
inside the proofs; here they are given from outside.  As in the other files, the room `k + 1` of the text has the
number `k`.
-/

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Every `s_∞` is a product of at most twelve of the ten programs -/

namespace Thirteen

section Twelve

open Equiv Lamps Lamps.SPerm Lamps.Letters

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- The program `f g_ev f` runs `g` in the odd rooms. -/
theorem part_odds (a : SPerm T) : L.part odds a = five L e .f * L.part evens a * five L e .f := by
  have h1 := L.letter_part stepEven odds a
  rw [image_stepEven] at h1
  have h2 := five_sq L e .f
  change five L e .f * L.part odds a = L.part evens a * five L e .f at h1
  rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- `g_∞ = g_ev · f g_ev f`. -/
theorem part_univ (a : SPerm T) :
    L.part Set.univ a = L.part evens a * (five L e .f * L.part evens a * five L e .f) := by
  have h1 := part_mul_part (L := L) (P := evens) (Q := odds) (fun k hk hk' => by
    have h2 : k % 2 = 1 := hk
    have h3 : k % 2 = 0 := hk'
    omega) a
  rw [evens_union_odds] at h1
  rw [← h1, part_odds L e]

/-- `g_ev = ι · f s_ev f · ι` for `g = s_ev`. -/
theorem part_evens_evens (a : SPerm T) : L.part evens (L.part evens a)
    = five L e .ι * (five L e .f * L.part evens a * five L e .f) * five L e .ι := by
  have h1 := iota_part L e a
  have h2 := five_sq L e .ι
  change five L e .ι * L.part evens (L.part evens a) = L.part odds a * five L e .ι at h1
  rw [← part_odds L e a, mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- The factors of `s_∞`: four of them if `s` is one of the first five programs, and twelve if `s` is the copy of
such a program in the even rooms. -/
def infWord : Bool × Five → List (Bool × Five)
  | (false, i) => [(true, i), (false, .f), (true, i), (false, .f)]
  | (true, i) => [(false, .ι), (false, .f), (true, i), (false, .f), (false, .ι), (false, .f),
      (false, .ι), (false, .f), (true, i), (false, .f), (false, .ι), (false, .f)]

theorem infWord_length : ∀ q, (infWord q).length ≤ 12
  | (false, _) => by simp [infWord]
  | (true, _) => by simp [infWord]

/-- The product of these factors is `s_∞`. -/
theorem infWord_prod : ∀ q, ((infWord q).map (ten L e)).prod = L.part Set.univ (ten L e q)
  | (false, i) => by
    simp only [infWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show L.part evens (five L e i) * (five L e .f * (L.part evens (five L e i) * five L e .f))
      = L.part Set.univ (five L e i)
    rw [part_univ L e]
    simp only [mul_assoc]
  | (true, i) => by
    simp only [infWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show five L e .ι * (five L e .f * (L.part evens (five L e i) * (five L e .f * (five L e .ι * (five L e .f
      * (five L e .ι * (five L e .f * (L.part evens (five L e i) * (five L e .f * (five L e .ι * five L e .f))))))))))
      = L.part Set.univ (L.part evens (five L e i))
    rw [part_univ L e, part_evens_evens L e (five L e i)]
    simp only [mul_assoc]

section Group

variable {T : Type} [DecidableEq T] (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- A product of programs, as a move of the states. -/
theorem coe_prod_prog (w : List (Bool × Five)) :
    (((w.map (prog L e)).prod : hotelGroup L e) : Perm (State (Bool × T))) = run ((w.map (ten L e)).prod) := by
  induction w with
  | nil => exact (map_one (run (T := T))).symm
  | cons q w ih =>
    refine Eq.trans ?_ (map_mul run (ten L e q) ((w.map (ten L e)).prod)).symm
    exact congrArg (fun y => run (ten L e q) * y) ih

theorem hotel_inf_eq (q : Bool × Five) : (hotel L e).inf q = ((infWord q).map (hotel L e).s).prod :=
  Subtype.ext ((congrArg run (infWord_prod L e q)).symm.trans (coe_prod_prog L e (infWord q)).symm)

end Group

end Twelve

end Thirteen

namespace Hotel

variable {S G : Type} [Fintype S] [Group G]

/-! ### Averages of elements of `A` -/

/-- `a` is the average of finitely many elements of the group `A`, which may be repeated. -/
def IsAverage (A : Subgroup G) (a : MonoidAlgebra ℝ G) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (g : κ → G), (∀ k, g k ∈ A) ∧ a = uavg fun k => gl (g k)

theorem uavg_uavg {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : κ → κ' → MonoidAlgebra ℝ G) :
    (uavg fun k => uavg (f k)) = uavg fun m : κ × κ' => f m.1 m.2 := by
  have h1 : ∑ m : κ × κ', f m.1 m.2 = ∑ k, ∑ k', f k k' :=
    Fintype.sum_prod_type (fun m : κ × κ' => f m.1 m.2)
  simp only [uavg]
  rw [h1, Fintype.card_prod, Nat.cast_mul, mul_inv, mul_smul]
  congr 1
  exact Finset.smul_sum.symm

theorem IsAverage.one (A : Subgroup G) : IsAverage A (1 : MonoidAlgebra ℝ G) :=
  ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => A.one_mem, by rw [uavg_const, gl_one]⟩

theorem IsAverage.mul {A : Subgroup G} {a b : MonoidAlgebra ℝ G} (ha : IsAverage A a) (hb : IsAverage A b) :
    IsAverage A (a * b) := by
  obtain ⟨κ, _, _, g, hg, rfl⟩ := ha
  obtain ⟨κ', _, _, g', hg', rfl⟩ := hb
  refine ⟨κ × κ', inferInstance, inferInstance, fun m => g m.1 * g' m.2, fun m => A.mul_mem (hg _) (hg' _), ?_⟩
  rw [uavg_mul]
  simp only [mul_uavg, gl_mul]
  exact uavg_uavg fun k k' => gl (g k * g' k')

theorem IsAverage.pow {A : Subgroup G} {a : MonoidAlgebra ℝ G} (h : IsAverage A a) (k : ℕ) :
    IsAverage A (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsAverage.one A
  | succ k ih => rw [pow_succ]; exact ih.mul h

variable (D : Hotel S G)

/-- The `Λ_i` are averages of finitely many elements of `A`. -/
theorem isAverage_Lam (hS : Nonempty S) {n : ℕ} (q : ℕ) (i : Fin n) : IsAverage D.A (D.Lam q i) := by
  haveI : Nonempty (S × Fin n) := ⟨(hS.some, i)⟩
  have h : D.avgM i = uavg fun m : S × Fin n => uavg fun b : Bool =>
      gl (if b = true then (1 : G) else D.other i m) := by
    unfold avgM
    exact congrArg uavg (funext fun m => half_eq _)
  have h1 : IsAverage D.A (D.avgM i) := by
    refine ⟨(S × Fin n) × Bool, inferInstance, inferInstance,
      fun m => if m.2 = true then (1 : G) else D.other i m.1, fun m => ?_, ?_⟩
    · show (if m.2 = true then (1 : G) else D.other i m.1) ∈ D.A
      split_ifs
      · exact D.A.one_mem
      · exact D.other_mem i m.1
    · rw [h]
      exact uavg_uavg fun m b => gl (if b = true then (1 : G) else D.other i m)
  exact h1.pow q

/-! ### Copies are free, with the number `K = (l² + 1) |S|` -/

open Filter Matrix
open scoped Matrix ComplexOrder

/-- An element of `S` moves a vector by at most its energy. -/
theorem ctl_gen (t : S) : Lamps.Ctl D.s (gl (D.s t)) 1 := by
  intro H _ _ Φ hΦ v
  refine ⟨(hΦ _ v).le, ?_⟩
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (D.s x)) v - v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t))

/-- A product of `l` elements of `S` moves a vector by at most `l` times its energy. -/
theorem ctl_prod (w : List S) : Lamps.Ctl D.s (gl (w.map D.s).prod) w.length := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, gl_one, List.length_nil, Nat.cast_zero]
    exact Lamps.ctl_one
  | cons t w ih =>
    rw [List.map_cons, List.prod_cons, ← gl_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact (D.ctl_gen t).comp ih

/-- "Copies are free" for `n` rooms, with the number `K` and the averages `Λ_i = M_i ^ q`, in all actions without
errors. -/
def FreeExact (K : ℝ) (n q : ℕ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
      ∑ i : Fin n, Lamps.en (fun t => D.copy i (D.s t)) Φ (Φ (D.Lam q i) v) ≤ K * Lamps.en D.s Φ v

/-- The same for all bounded lists `Z` in every good enough model, up to `ε`. -/
def FreeLists (K : ℝ) (n q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
    ∑ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
      ≤ K * esq (Lamps.fam M D.s) Z + ε

/-- The same for all matrices `v` in every model that is good enough in operator norm, up to `ε |v| ^ 2`. -/
def FreeOne (K : ℝ) (n q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    ∑ i : Fin n, esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) v)
      ≤ K * esqOne (Lamps.fam M D.s) v + ε * msq v

/-- The proof of `copies_free`, with the number `K` in the statement. -/
theorem exists_freeExact {l : ℕ} (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.inf t = (w.map D.s).prod) (n : ℕ) :
    ∃ q : ℕ, D.FreeExact (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q := by
  have hlc : ∀ t, Lamps.Ctl D.s (gl (D.inf t)) l := fun t => by
    obtain ⟨w, hw, h⟩ := hl t
    rw [h]
    exact (D.ctl_prod w).weaken (Nat.cast_le.2 hw)
  obtain ⟨c, _, hcc⟩ := exists_unif (κ := S × Fin n)
    (P := fun m C => Lamps.Ctl D.s (gl (D.copy m.2 (D.s m.1))) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.copy_mem' m.2 (D.s_mem m.1))
  obtain ⟨c', _, hcc'⟩ := exists_unif (κ := S × Fin n) (P := fun m C => Lamps.Ctl D.s (gl (D.rest m.1 m.2)) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.rest_mem m.1 m.2)
  obtain ⟨q, hq⟩ := exists_power (Fintype.card (S × Fin n)) ((n ^ 2 + 2 * n) * max c c' ^ 2) (by positivity)
  refine ⟨q, fun H _ _ Φ hΦ v => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en D.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  have hone : ∀ t, ∑ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ((l : ℝ) ^ 2 + 1) * E := by
    intro t
    have h1 := D.sum_rooms_le hΦ (n := n) q t v (c := max c c' * √E)
      (fun i => by rw [hE]; exact (((hcc (t, i)).weaken (le_max_left c c')) H Φ hΦ v).2)
      (fun i => by rw [hE]; exact (((hcc' (t, i)).weaken (le_max_right c c')) H Φ hΦ v).2)
    have h2 : ‖Φ (gl (D.inf t)) v - v‖ ^ 2 ≤ (l : ℝ) ^ 2 * E := by rw [hE]; exact (hlc t).sq_le Φ hΦ v
    have h3 : ((n : ℝ) ^ 2 + 2 * n) * (√(Fintype.card (S × Fin n) / (2 * q + 1)) * (max c c' * √E) ^ 2)
        = (n ^ 2 + 2 * n) * max c c' ^ 2 * √(Fintype.card (S × Fin n) / (2 * q + 1)) * E := by
      rw [mul_pow, Real.sq_sqrt hE0]; ring
    have h4 := mul_le_mul_of_nonneg_right hq hE0
    rw [h3] at h1
    linarith
  unfold Lamps.en at hE ⊢
  rw [Finset.sum_comm, ← hE]
  refine (Finset.sum_le_sum fun t _ => hone t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- From actions without errors to models, for both norms: the proof of `Approx.copies_free`. -/
theorem Approx.free_of_exact (T : Approx G) (hS : Nonempty S) {K : ℝ} (hK : 0 ≤ K) {n q : ℕ}
    (hq : D.FreeExact K n q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
        ≤ K * esq (Lamps.fam M D.s) Z + ε := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Fintype.card S + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hc : 0 < 2 * (2 * B * (K + n) + 1) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * (2 * B * (K + n) + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : 2 * B * (K + n) * δ ≤ ε / 2 := by
    have h1 : δ * (2 * (2 * B * (K + n) + 1)) ≤ ε := (le_div_iff₀ hc).1 (hδ ▸ min_le_right _ _)
    linarith
  have h1 := T.transfer (κ := Fin n × S) (μ := S)
    (fun k => Lamps.fdisp (fun t => D.copy k.1 (D.s t)) (D.Lam q k.1) k.2) (Lamps.fdisp D.s 1) K
    (fun H _ _ Φ hΦ v => by
      simp only [Fintype.sum_prod_type, Lamps.en_eq, map_one, Module.End.one_apply]
      exact hq H Φ hΦ v) (half_pos hε)
  have h2 := (eventually_all (ι := Fin n)).2 fun i =>
    T.energy_act (fun t => D.copy i (D.s t)) (D.Lam q i) hδ0
  filter_upwards [h1, h2, T.energy_one D.s hδ0] with M h1 h2 h3 ι _ Z hZ
  have hZ1 := T.le_one M ι Z hZ
  -- the energies of the images
  have h4 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
      ≤ ∑ t, lsq (act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t)) + 2 * B * δ := by
    intro i
    have h5 := h2 i ι Z hZ
    have h6 := lnorm_le_add (edisp (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i)))
      (lcat fun t => act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t))
    rw [← energy_eq] at h6
    have h7 := energy_le_of_lnorm (Lamps.fam M fun t => D.copy i (D.s t))
      ((lnorm_act_avg_le M.2 Z (D.isAvg_Lam q i hS)).trans hZ1)
    have h8 := sq_le_sq_add (B := B) (energy_nonneg _ _) (lnorm_nonneg _) hδ0.le
      (h6.trans (add_le_add le_rfl h5)) (h7.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  -- the energy of the list
  have h5 : ∑ t, lsq (act M.2 Z (Lamps.fdisp D.s 1 t)) ≤ esq (Lamps.fam M D.s) Z + 2 * B * δ := by
    have h6 := h3 ι Z hZ
    have h7 := energy_le_of_lnorm (Lamps.fam M D.s) hZ1
    have h8 := sq_le_sq_add (B := B) (lnorm_nonneg _) (energy_nonneg _ _) hδ0.le h6
      (h6.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  have h6 := h1 ι Z hZ
  simp only [Fintype.sum_prod_type] at h6
  have h7 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => h4 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  have h8 := mul_le_mul_of_nonneg_left h5 hK
  have h9 : 2 * B * (K + n) * δ = K * (2 * B * δ) + n * (2 * B * δ) := by ring
  rw [mul_add] at h8
  linarith

/-- The same for single matrices of any length: the first half of the proof of `op_copies_free`. -/
theorem freeOne_of_exact (hS : Nonempty S) {K : ℝ} (hK : 0 ≤ K) {n q : ℕ} (hq : D.FreeExact K n q) :
    D.FreeOne K n q := by
  intro ε hε
  filter_upwards [(allLists G).free_of_exact D hS hK hq hε] with M h1 v
  obtain ⟨r, y, _, hy, hvr, rfl⟩ := exists_unit v
  have hs : msq (r • y) = r ^ 2 := by rw [← mnorm_sq, hvr]
  have hP : lnorm (fun _ : Unit => y) ≤ 1 := (lnorm_unit y).trans_le hy
  have h3 := h1 Unit (fun _ => y) hP
  have e1 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 (fun _ : Unit => y) (D.Lam q i))
      = esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) y) := fun i => by
    rw [act_eq]; exact esqOne_eq _ _
  have e2 : ∀ i : Fin n, esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) (r • y))
      = r ^ 2 * esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) y) := fun i => by
    rw [avgLin_rsmul, esqOne_rsmul]
  rw [Finset.sum_congr rfl fun i _ => e1 i, esqOne_eq (Lamps.fam M D.s) y] at h3
  rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum, hs, esqOne_rsmul (Lamps.fam M D.s) r y]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg r)).trans_eq (by ring)

/-- **Copies are free, with the number of the text.**  Let every `s_∞` be a product of at most `l` elements of `S`,
and let `K = (l ^ 2 + 1) |S|`.  Then for every number `n` of rooms there are averages `Λ_i = D.Lam q i` with which the
sum of all `E_i (Λ_i Z) ^ 2` is at most `K E(Z) ^ 2` and an error that tends to `0`. -/
theorem copies_free_number (hS : Nonempty S) {l : ℕ}
    (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.inf t = (w.map D.s).prod) (n : ℕ) :
    ∃ q : ℕ, D.FreeLists (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q ∧
      D.FreeOne (((l : ℝ) ^ 2 + 1) * Fintype.card S) n q := by
  obtain ⟨q, hq⟩ := D.exists_freeExact hl n
  have hK : 0 ≤ ((l : ℝ) ^ 2 + 1) * Fintype.card S := by positivity
  exact ⟨q, fun ε hε => (boundedLists G).free_of_exact D hS hK hq hε, D.freeOne_of_exact hS hK hq⟩

/-! ### The first proof, with `n` rooms -/

/-- **The first proof works with every `n ≥ 100 K`.**  If copies are free for `n` rooms with the number `K`, then in
no model that is good in operator norm the matrix of `c` is near `-1`.  The condition `0 < n` follows from the other one
if `K > 0`.  This is the proof of `awayOp`. -/
theorem awayOp_of_free (hS : Nonempty S) {K : ℝ} (hK : 0 ≤ K) {n q : ℕ} (h : D.FreeOne K n q)
    (hn : 100 * K ≤ n) (hn0 : 0 < n) : Lamps.AwayOp D.c := by
  obtain ⟨l, hl, h2⟩ := op_double D hS n q n
  have hl100 : 0 < l / 100 := by positivity
  have hl4 : 0 < l / 4 := by positivity
  -- the switch is hidden in the next room
  have hk : ∀ i : Fin n, n ≠ (i : ℕ) := fun i => i.2.ne'
  refine awayOp_of_lateOp D.c_sq (fun g => (D.c_comm g).eq) (ε := 1 / 20) (by norm_num) ?_
  filter_upwards [h (l / 100) hl100, h2, op_turn D n, op_doubled_quiet D hS n q n hk hl, op_look D n hl4]
    with M m1 m2 m3 m4 m5 hd hc
  have hnl : 100 * K * l ≤ n * l := mul_le_mul_of_nonneg_right hn hl.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnl1 : 1 * l ≤ n * l := mul_le_mul_of_nonneg_right hn1 hl.le
  refine counting (s := Lamps.fam M D.s) (r := fun i => Lamps.fam M fun t => D.copy i (D.s t))
    (Λ := fun i => avgLin M.2 (D.Lam q i)) (x := M.2 (D.sw n)) (y := fun i => M.2 (D.σ * D.p i))
    (c := K * l + l / 100) hd hn0 hl (by linarith) (fun v hv => ?_) (m2 (m3 hc)) m4 m5
  refine (m1 v).trans ?_
  have h3 := mul_le_mul_of_nonneg_left hv hK
  linarith

/-! ### The second proof, with `n` rooms -/

/-- The rooms, from "Copies are free" for `n` rooms with the number `K`: the proof of `exists_hotelRooms`. -/
theorem exists_hotelRooms_of_free (hS : Nonempty S) {K : ℝ} {n q : ℕ} (hq : D.FreeLists K n q) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
      Nonempty (HotelRooms S M.1 n N K C ε) := by
  obtain ⟨C₁, hC₁, hnear⟩ := D.late_near_Lam hS n q
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := Fin N) (P := fun k C => Lamps.Ctl D.s (gl (D.check (n + k))) C)
    (fun _ _ _ h1 h2 => h2.weaken h1) fun k => Lamps.exists_ctl (D.check_mem (n + k))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  have hroom : ∀ (i : Fin n) (k : Fin N), n + (k : ℕ) ≠ (i : ℕ) := fun i k => by
    have := i.isLt; omega
  have e1 := (eventually_all (ι := {m : Fin n × Fin n // (m.2 : ℕ) ≠ (m.1 : ℕ)})).2 fun m => D.late_hang m.2 hε
  have e2 := (eventually_all (ι := Fin n × S × Fin N)).2 fun m => D.late_blind (hroom m.1 m.2.2) m.2.1 hε
  have e3 := (eventually_all (ι := Fin N × Fin n)).2 fun m =>
    D.late_check (hroom m.2 m.1).symm hC₂ (hctl m.1) hε
  have e4 := (eventually_all (ι := Fin N)).2 fun k => D.late_anti (n + k) hε
  have e5 := (eventually_all (ι := {m : Fin N × Fin N // n + (m.2 : ℕ) ≠ n + (m.1 : ℕ)})).2 fun m =>
    D.late_comm m.2 hε
  filter_upwards [hq ε hε, hnear ε hε, e1, e2, e3, e4, e5] with M h1 h2 h3 h4 h5 h6 h7 hc
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => D.copy i (D.s t)
    x := fun k => hermU (D.sw (n + k)) M
    w := fun k => hermU (D.check (n + k)) M
    L := fun i => avgLin M.2 (D.Lam q i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    x_herm := fun k => hermU_herm _ M
    w_herm := fun k => hermU_herm _ M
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
    hang := fun i j hj ι _ Z hZ => h3 ⟨(i, j), fun h => hj (Fin.ext h)⟩ ι Z hZ
    blind := fun i t k => h4 (i, t, k)
    check := fun k i ι _ Z hZ => (h5 (k, i) ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    anti := fun k => h6 k hc
    comm := fun k l hkl => h7 ⟨(k, l), fun h => hkl (Fin.ext (Nat.add_left_cancel h).symm)⟩ }⟩

/-- **The second proof works with every `n ≥ 100 K / η`,** where `η = 10⁻⁶` as in the text, if `n ≥ 10⁶`.  If copies
are free for `n` rooms with the number `K`, then `c` stays away from `-1` in every good enough model.  The condition
`n ≥ 10⁶` follows from the other one if `K ≥ 1 / 100`, and the `K` of the text is at least `1`.  This is the proof of
`away`. -/
theorem away_of_free (hS : Nonempty S) {K : ℝ} {n q : ℕ} (h : D.FreeLists K n q)
    (hn : 100 * K * 10 ^ 6 ≤ n) (hn1 : (10 : ℝ) ^ 6 ≤ n) : Lamps.AwayFromMinusOne D.c := by
  refine ⟨D.c_sq, fun g => (D.c_comm g).eq, ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 6 := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; norm_num
  have h4 : η ≤ 1 / 4 := by rw [hη]; norm_num
  have h1 : η ≤ 1 := h4.trans (by norm_num)
  have hn2 : 2 ≤ n := by
    have h2 : ((2 : ℕ) : ℝ) ≤ n := le_trans (by norm_num) hn1
    exact_mod_cast h2
  have hn3 : 100 * K ≤ n * η := by rw [hη]; linarith
  have hn4 : 1 ≤ n * η := by rw [hη]; linarith
  -- how quiet the list is, and how good the model
  obtain ⟨C, hC, hlate⟩ := D.exists_hotelRooms_of_free hS h 100
  obtain ⟨α, ε, hα, hε, hεη, hq, hnum⟩ := exists_quality hC h0 h1 (Fintype.card S) hn4
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hlate ε hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM (not_lt.1 hc)
  -- the list, and the mixture of the rooms
  obtain ⟨ι, _, x, a, hx, hxα, hle⟩ :=
    R.exists_winner_view h0 h1 hn2 (by norm_num) hε.le hα.le hn3 hnum
  have hxq : C * energy R.g x + ε ≤ η :=
    (add_le_add (mul_le_mul_of_nonneg_left hxα hC) le_rfl).trans hq
  obtain ⟨ν, _, v, b, hv, hw, hup⟩ := R.painting_end h0 h4 hn2 (by norm_num) hd hx hxq hle
  -- hidden switches are noticed
  classical
  have hlow := notice (by norm_num) hv rfl R.w_herm hw
    (fun k => (mnorm_conj_add (R.w_herm k) _).trans_le ((R.anti k).trans hεη))
    fun k l h => (mnorm_conj_sub (R.w_herm k) _).trans_le ((R.comm k l h.symm).trans hεη)
  have hd' : (0 : ℝ) < M.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have h2 := mul_lt_mul_of_pos_left (losses_lt hn1 hη) hd'
  linarith

end Hotel

/-! ### The numbers for the group of the text -/

namespace Thirteen

open Filter Hotel

attribute [local instance] Classical.decEq

/-- **The number `12`.**  Every `s_∞` with `s ∈ S` is a product of at most `12` elements of `S`. -/
theorem paperGroup_twelve (q : Bool × Five) :
    ∃ w : List (Bool × Five), w.length ≤ 12 ∧ paperHotel.inf q = (w.map paperHotel.s).prod :=
  ⟨infWord q, infWord_length q, hotel_inf_eq words pairing q⟩

/-- **The number `1450`** is `(12² + 1) |S|`, where `S` has ten elements. -/
theorem number_K : (((12 : ℕ) : ℝ) ^ 2 + 1) * (Fintype.card (Bool × Five) : ℕ) = 1450 := by
  have h : Fintype.card (Bool × Five) = 10 := rfl
  rw [h]
  norm_num

theorem exists_free (n : ℕ) : ∃ q : ℕ, paperHotel.FreeLists 1450 n q ∧ paperHotel.FreeOne 1450 n q := by
  have h := paperHotel.copies_free_number ⟨(false, Five.z)⟩ paperGroup_twelve n
  rwa [number_K] at h

/-- **Copies are free in `G`, with `K = 1450`.**  For every `n` there are averages `Λ_i`, `i < n`, of finitely many
elements of `A` such that the squares of the energies `E_i (Λ_i Z)` add up to at most `1450 E(Z) ^ 2 + ε`: for all
bounded lists `Z` in every good enough model, and with the error `ε |v| ^ 2` for all matrices `v` in every model that
is good enough in operator norm. -/
theorem paperGroup_copies_free (n : ℕ) : ∃ Λ : Fin n → MonoidAlgebra ℝ PaperGroup,
    (∀ i, IsAverage paperHotel.A (Λ i)) ∧ ∀ ε : ℝ, 0 < ε →
      (∀ᶠ M in late PaperGroup, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
        ∑ i : Fin n, esq (Lamps.fam M fun t => paperHotel.copy i (paperHotel.s t)) (act M.2 Z (Λ i))
          ≤ 1450 * esq (Lamps.fam M paperHotel.s) Z + ε) ∧
      ∀ᶠ M in lateOp PaperGroup, ∀ v : Mat M.1,
        ∑ i : Fin n, esqOne (Lamps.fam M fun t => paperHotel.copy i (paperHotel.s t)) (avgLin M.2 (Λ i) v)
          ≤ 1450 * esqOne (Lamps.fam M paperHotel.s) v + ε * msq v := by
  obtain ⟨q, h1, h2⟩ := exists_free n
  exact ⟨fun i => paperHotel.Lam q i, fun i => paperHotel.isAverage_Lam ⟨(false, Five.z)⟩ q i,
    fun ε hε => ⟨h1 ε hε, h2 ε hε⟩⟩

/-- **`n = 145000` rooms will do in the first proof** (the number is in the proof), which shows that `G` is not MF. -/
theorem paperGroup_not_mf_with_numbers : ¬ Text.MF PaperGroup := by
  obtain ⟨q, _, h⟩ := exists_free 145000
  exact Text.not_mf (paperHotel.awayOp_of_free ⟨(false, Five.z)⟩ (by norm_num) h (by norm_num) (by norm_num))
    paperHotel_c_ne_one

/-- **`n = 1.5 · 10¹¹` rooms will do in the second proof** (the number is in the proof): in every good enough model of
`G` the matrix of `c` keeps a fixed distance from `-1`. -/
theorem paperGroup_away_with_numbers : Lamps.AwayFromMinusOne paperHotel.c := by
  obtain ⟨q, h, _⟩ := exists_free 150000000000
  exact paperHotel.away_of_free ⟨(false, Five.z)⟩ h (by norm_num) (by norm_num)

end Thirteen

end

end GroupApproximation.TwoTapes

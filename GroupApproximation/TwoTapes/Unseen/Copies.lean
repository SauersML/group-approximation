import GroupApproximation.TwoTapes.Hotel.CopiesModels

/-!
# Copies are free

`Crew S G n` is what the lemma "Copies are free" uses: the elements `s t` of `S`, copies of them in `n` rooms, and elements
`plus t` such that `plus t` runs the copy in room `i` and, apart from this, only does things that commute with room `i`.  Both
the rules (`Rules`) and the rooms of the theorem about cheap copies (`Rooms`) give such a crew.

`Λ_i = D.Lam q i` is a power of the average of all `(1 + r) / 2`, where `r` runs through the copies in the rooms other than
`i` and through `plus t * copy i t`.  Let `E` be the energy for the elements of `S`, and `E_i` the energy for their copies in
room `i`.

* `Crew.free`: if every `plus t` is a product of at most `l` elements of `S`, then
  `∑ E_i (Λ_i Z) ^ 2 ≤ (|S| l ^ 2 + 1) E(Z) ^ 2`, and `Λ_i Z` is close to `Z` if `E(Z)` is small.  Both hold up to `ε`, for all
  lists `Z` in question in every good enough model.  `Approx G` stands for each of the two norms;
* `Crew.Lam_comm_of`: what commutes with all these `r` commutes with `Λ_i`;
* `Crew.isAvg_Lam`: `Λ_i` is an average.

The proof is the one of `Hotel/Copies.lean` and `Hotel/Numbers.lean`, which are about another group.
-/

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace GroupApproximation.TwoTapes.Unseen

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- Elements `s t`, their copies in `n` rooms, and elements `plus t` that run the copy in every one of these rooms. -/
structure Crew (S G : Type) [Group G] (n : ℕ) where
  s : S → G
  copy : Fin n → S → G
  plus : S → G
  copy_sq : ∀ i t, copy i t * copy i t = 1
  plus_sq : ∀ t, plus t * plus t = 1
  copy_mem : ∀ i t, copy i t ∈ Subgroup.closure (Set.range s)
  plus_mem : ∀ t, plus t ∈ Subgroup.closure (Set.range s)
  copy_comm : ∀ i j, i ≠ j → ∀ t t', Commute (copy i t) (copy j t')
  copy_comm_rest : ∀ i t t', Commute (copy i t) (plus t' * copy i t')

namespace Crew

variable {S G : Type} [Fintype S] [Group G] {n : ℕ} (D : Crew S G n)

/-- What `plus t` does outside room `i`. -/
def rest (i : Fin n) (t : S) : G := D.plus t * D.copy i t

/-- The moves outside room `i`: `(t, k)` stands for the copy of `s t` in room `k`, and `(t, i)` for `rest i t`. -/
def other (i : Fin n) (m : S × Fin n) : G := if m.2 = i then D.rest i m.1 else D.copy m.2 m.1

/-- The average of all `(1 + r) / 2`, where `r` runs through the moves outside room `i`. -/
def avgM (i : Fin n) : MonoidAlgebra ℝ G := uavg fun m : S × Fin n => (1 / 2 : ℝ) • (1 + gl (D.other i m))

/-- The average `Λ_i`. -/
def Lam (q : ℕ) (i : Fin n) : MonoidAlgebra ℝ G := D.avgM i ^ q

omit [Fintype S] in
theorem copy_mul_rest (i : Fin n) (t : S) : D.copy i t * D.rest i t = D.plus t := by
  rw [rest, (D.copy_comm_rest i t t).eq, mul_assoc, D.copy_sq, mul_one]

omit [Fintype S] in
theorem rest_sq (i : Fin n) (t : S) : D.rest i t * D.rest i t = 1 := by
  have h := D.copy_mul_rest i t
  calc D.rest i t * D.rest i t = D.plus t * (D.copy i t * D.rest i t) := mul_assoc _ _ _
    _ = 1 := by rw [h, D.plus_sq]

omit [Fintype S] in
theorem rest_mem (i : Fin n) (t : S) : D.rest i t ∈ Subgroup.closure (Set.range D.s) :=
  mul_mem (D.plus_mem t) (D.copy_mem i t)

omit [Fintype S] in
theorem other_mem (i : Fin n) (m : S × Fin n) : D.other i m ∈ Subgroup.closure (Set.range D.s) := by
  unfold other
  split_ifs
  · exact D.rest_mem _ _
  · exact D.copy_mem _ _

omit [Fintype S] in
theorem other_sq (i : Fin n) (m : S × Fin n) : D.other i m * D.other i m = 1 := by
  unfold other
  split_ifs
  · exact D.rest_sq _ _
  · exact D.copy_sq _ _

omit [Fintype S] in
/-- What commutes with the copies in the other rooms and with all `rest i t` commutes with every move outside room `i`. -/
theorem comm_other {g : G} (i : Fin n) (h1 : ∀ k, k ≠ i → ∀ t, Commute g (D.copy k t)) (h2 : ∀ t, Commute g (D.rest i t))
    (m : S × Fin n) : Commute g (D.other i m) := by
  unfold other
  split_ifs with h
  · exact h2 _
  · exact h1 _ h _

omit [Fintype S] in
theorem copy_comm_other (i : Fin n) (t : S) (m : S × Fin n) : Commute (D.copy i t) (D.other i m) :=
  D.comm_other i (fun k hk t' => D.copy_comm i k (Ne.symm hk) t t') (fun t' => D.copy_comm_rest i t t') m

/-- What commutes with every move outside room `i` commutes with `Λ_i`. -/
theorem Lam_comm_of {g : G} (i : Fin n) (h : ∀ m, Commute g (D.other i m)) (q : ℕ) : Commute (gl g) (D.Lam q i) := by
  refine Commute.pow_right ?_ q
  rw [Commute, SemiconjBy, avgM, mul_uavg, uavg_mul]
  congr 1
  funext m
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, gl_mul, gl_mul, (h m).eq]

theorem Lam_comm (q : ℕ) (i : Fin n) (t : S) : Commute (gl (D.copy i t)) (D.Lam q i) :=
  D.Lam_comm_of i (D.copy_comm_other i t) q

/-! ### In actions by isometries -/

section Exact

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem map_Lam (q : ℕ) (i : Fin n) : Φ (D.Lam q i) = halves (fun m => Φ (gl (D.other i m))) ^ q := by
  rw [Lam, map_pow, avgM, map_uavg, halves]
  simp only [map_smul, map_add, map_one]

/-- One element of `S`: Pythagoras for the rooms. -/
theorem sum_rooms_le (hΦ : IsIso Φ) (q : ℕ) (t : S) (v : H) {c : ℝ}
    (hc : ∀ i, ‖Φ (gl (D.copy i t)) v - v‖ ≤ c) (hc' : ∀ i, ‖Φ (gl (D.rest i t)) v - v‖ ≤ c) :
    ∑ i, ‖Φ (gl (D.copy i t)) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ‖Φ (gl (D.plus t)) v - v‖ ^ 2
        + (n ^ 2 + 2 * n) * (√(Fintype.card (S × Fin n) / (2 * q + 1)) * c ^ 2) := by
  have hf : ∀ i m, Flip (Φ (gl (D.other i m))) := fun i m => flip_gl hΦ (D.other_sq i m)
  have h := pythagoras (I := Fin n) (A := fun i => Φ (gl (D.copy i t))) (R := fun i => Φ (gl (D.rest i t)))
    (L := fun i => Φ (D.Lam q i)) (B := Φ (gl (D.plus t))) (Z := v) (c := c)
    (κ := √(Fintype.card (S × Fin n) / (2 * q + 1)))
    (fun i => flip_gl hΦ (D.copy_sq i t))
    (fun i v => by rw [gl_apply_mul, D.copy_mul_rest])
    (fun i u v => by
      rw [D.map_Lam]; exact pow_symm (halves_symm (hf i)) q u v)
    (fun i u => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      rw [D.map_Lam]
      exact sq_le_inner (halves_symm (hf i)) (halves_nonneg (hf i)) (halves_le_one (hf i)) q u)
    (fun i v => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, (D.Lam_comm q i t).eq])
    (Real.sqrt_nonneg _)
    (fun i k hik v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf k) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other k (t, i) = D.copy i t := if_neg hik
      rwa [h2] at h1)
    (fun i v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf i) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other i (t, i) = D.rest i t := if_pos rfl
      rwa [h2] at h1)
    (fun i => by rw [norm_sub_rev]; exact hc i) (fun i => by rw [norm_sub_rev]; exact hc' i)
  rw [Fintype.card_fin, norm_sub_rev v] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

end Exact

/-- An element of `S` moves a vector by at most its energy. -/
theorem ctl_gen (s : S → G) (t : S) : Lamps.Ctl s (gl (s t)) 1 := by
  intro H _ _ Φ hΦ v
  refine ⟨(hΦ _ v).le, ?_⟩
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (s x)) v - v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t))

/-- A product of `l` elements of `S` moves a vector by at most `l` times its energy. -/
theorem ctl_prod (s : S → G) (w : List S) : Lamps.Ctl s (gl (w.map s).prod) w.length := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, gl_one, List.length_nil, Nat.cast_zero]
    exact Lamps.ctl_one
  | cons t w ih =>
    rw [List.map_cons, List.prod_cons, ← gl_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact (ctl_gen s t).comp ih

/-- **Copies are free,** in every action by isometries. -/
theorem exists_exact {l : ℕ} (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.plus t = (w.map D.s).prod) :
    ∃ q : ℕ, ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ i, Lamps.en (D.copy i) Φ (Φ (D.Lam q i) v) ≤ (Fintype.card S * (l : ℝ) ^ 2 + 1) * Lamps.en D.s Φ v := by
  have hlc : ∀ t, Lamps.Ctl D.s (gl (D.plus t)) l := fun t => by
    obtain ⟨w, hw, h⟩ := hl t
    rw [h]
    exact (ctl_prod D.s w).weaken (Nat.cast_le.2 hw)
  obtain ⟨c, _, hcc⟩ := exists_unif (κ := S × Fin n) (P := fun m C => Lamps.Ctl D.s (gl (D.copy m.2 m.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.copy_mem m.2 m.1)
  obtain ⟨c', _, hcc'⟩ := exists_unif (κ := S × Fin n) (P := fun m C => Lamps.Ctl D.s (gl (D.rest m.2 m.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.rest_mem m.2 m.1)
  obtain ⟨q, hq⟩ := exists_power (Fintype.card (S × Fin n)) (Fintype.card S * ((n ^ 2 + 2 * n) * max c c' ^ 2))
    (by positivity)
  refine ⟨q, fun H _ _ Φ hΦ v => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en D.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  obtain ⟨R, hR⟩ : ∃ R, R = ((n : ℝ) ^ 2 + 2 * n) * max c c' ^ 2 * √(Fintype.card (S × Fin n) / (2 * q + 1)) * E :=
    ⟨_, rfl⟩
  have hRE : Fintype.card S * R ≤ E := by
    have h4 := mul_le_mul_of_nonneg_right hq hE0
    rw [one_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [hR]
    ring
  have hone : ∀ t, ∑ i, ‖Φ (gl (D.copy i t)) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2 ≤ (l : ℝ) ^ 2 * E + R := by
    intro t
    have h1 := D.sum_rooms_le hΦ q t v (c := max c c' * √E)
      (fun i => by rw [hE]; exact (((hcc (t, i)).weaken (le_max_left c c')) H Φ hΦ v).2)
      (fun i => by rw [hE]; exact (((hcc' (t, i)).weaken (le_max_right c c')) H Φ hΦ v).2)
    have h2 : ‖Φ (gl (D.plus t)) v - v‖ ^ 2 ≤ (l : ℝ) ^ 2 * E := by rw [hE]; exact (hlc t).sq_le Φ hΦ v
    have h3 : ((n : ℝ) ^ 2 + 2 * n) * (√(Fintype.card (S × Fin n) / (2 * q + 1)) * (max c c' * √E) ^ 2) = R := by
      rw [mul_pow, Real.sq_sqrt hE0, hR]
      ring
    rw [h3] at h1
    linarith
  unfold Lamps.en at hE ⊢
  rw [Finset.sum_comm, ← hE]
  refine (Finset.sum_le_sum fun t _ => hone t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-! ### In models, for both norms -/

theorem isAvg_Lam (q : ℕ) (i : Fin n) (h : Nonempty S) : IsAvg (D.Lam q i) := by
  haveI : Nonempty (S × Fin n) := ⟨(h.some, i)⟩
  unfold Lam avgM
  refine IsAvg.pow (IsAvg.uavg fun m => ?_) q
  rw [half_eq]
  exact IsAvg.uavg fun b => IsAvg.single _

/-- The averages `Λ_i` move vectors of small energy little. -/
theorem exists_ctl_Lam (q : ℕ) (h : Nonempty S) : ∃ C, 0 ≤ C ∧ ∀ i, Lamps.Ctl D.s (D.Lam q i) C := by
  refine exists_unif (P := fun i C => Lamps.Ctl D.s (D.Lam q i) C) (fun _ _ _ hC h => h.weaken hC) fun i => ?_
  haveI : Nonempty (S × Fin n) := ⟨(h.some, i)⟩
  obtain ⟨C, hC, h1⟩ := exists_unif (κ := S × Fin n) (P := fun m C => Lamps.Ctl D.s (gl (D.other i m)) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.other_mem i m)
  refine ⟨q * C, by positivity, ?_⟩
  unfold Lam avgM
  refine Lamps.Ctl.npow (Lamps.ctl_avg fun m => ?_) q
  rw [half_eq]
  refine Lamps.ctl_avg fun b => ?_
  cases b
  · rw [if_neg Bool.false_ne_true]; exact h1 m
  · rw [if_pos rfl, gl_one]; exact Lamps.ctl_one.weaken hC

/-- From actions without errors to models. -/
theorem free_of_exact (T : Approx G) (hS : Nonempty S) {K : ℝ} (hK : 0 ≤ K) {q : ℕ}
    (hq : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ i, Lamps.en (D.copy i) Φ (Φ (D.Lam q i) v) ≤ K * Lamps.en D.s Φ v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ i, esq (Lamps.fam M (D.copy i)) (act M.2 Z (D.Lam q i)) ≤ K * esq (Lamps.fam M D.s) Z + ε := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Fintype.card S + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hc : 0 < 2 * (2 * B * (K + n) + 1) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * (2 * B * (K + n) + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : 2 * B * (K + n) * δ ≤ ε / 2 := by
    have h1 : δ * (2 * (2 * B * (K + n) + 1)) ≤ ε := (le_div_iff₀ hc).1 (hδ ▸ min_le_right _ _)
    linarith
  have h1 := T.transfer (κ := Fin n × S) (μ := S) (fun k => Lamps.fdisp (D.copy k.1) (D.Lam q k.1) k.2)
    (Lamps.fdisp D.s 1) K
    (fun H _ _ Φ hΦ v => by
      simp only [Fintype.sum_prod_type, Lamps.en_eq, map_one, Module.End.one_apply]
      exact hq H Φ hΦ v) (half_pos hε)
  have h2 := (eventually_all (ι := Fin n)).2 fun i => T.energy_act (D.copy i) (D.Lam q i) hδ0
  filter_upwards [h1, h2, T.energy_one D.s hδ0] with M h1 h2 h3 ι _ Z hZ
  have hZ1 := T.le_one M ι Z hZ
  -- the energies of the images
  have h4 : ∀ i, esq (Lamps.fam M (D.copy i)) (act M.2 Z (D.Lam q i))
      ≤ ∑ t, lsq (act M.2 Z (Lamps.fdisp (D.copy i) (D.Lam q i) t)) + 2 * B * δ := by
    intro i
    have h5 := h2 i ι Z hZ
    have h6 := lnorm_le_add (edisp (Lamps.fam M (D.copy i)) (act M.2 Z (D.Lam q i)))
      (lcat fun t => act M.2 Z (Lamps.fdisp (D.copy i) (D.Lam q i) t))
    rw [← energy_eq] at h6
    have h7 := energy_le_of_lnorm (Lamps.fam M (D.copy i))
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

/-- **Copies are free.**  Let every `plus t` be a product of at most `l` elements of `S`.  There are averages `Λ_i`, one for
every room, and a number `C` such that in every good enough model

* `∑ E_i (Λ_i Z) ^ 2 ≤ (|S| l ^ 2 + 1) E(Z) ^ 2 + ε`, and
* `|Λ_i Z - Z| ≤ C E(Z) + ε` for every `i`,

for all lists `Z` in question: all bounded lists for the average norm (`T = boundedLists G`), and all lists of length at
most `1` for the operator norm (`T = allLists G`). -/
theorem free (T : Approx G) (hS : Nonempty S) {l : ℕ}
    (hl : ∀ t, ∃ w : List S, w.length ≤ l ∧ D.plus t = (w.map D.s).prod) :
    ∃ (q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ i, esq (Lamps.fam M (D.copy i)) (act M.2 Z (D.Lam q i))
          ≤ (Fintype.card S * (l : ℝ) ^ 2 + 1) * esq (Lamps.fam M D.s) Z + ε ∧
        ∀ i, lnorm (act M.2 Z (D.Lam q i) - Z) ≤ C * energy (Lamps.fam M D.s) Z + ε := by
  obtain ⟨q, hq⟩ := D.exists_exact hl
  obtain ⟨C, hC, h⟩ := D.exists_ctl_Lam q hS
  refine ⟨q, C, hC, fun ε hε => ?_⟩
  have h1 := D.free_of_exact T hS (by positivity) hq hε
  have h2 := (eventually_all (ι := Fin n)).2 fun i => T.near_le hC (h i) hε
  filter_upwards [h1, h2] with M h1 h2 ι _ Z hZ
  exact ⟨h1 ι Z hZ, fun i => h2 i ι Z hZ⟩

end Crew

end

end GroupApproximation.TwoTapes.Unseen

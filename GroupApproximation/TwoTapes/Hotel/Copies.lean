import GroupApproximation.TwoTapes.Hotel.Fade
import GroupApproximation.TwoTapes.Hotel.Rooms
import GroupApproximation.TwoTapes.Lamps.Late

/-!
# Copies are free

This is the lemma of the same name in the text.  `Lam q i` is the average `Λ_i = M_i ^ q`, where `M_i` is the
average of the maps `(1 + r) / 2` over the `|S| n` moves `r` that run a program `s` in one room other than
`i`, or in all rooms other than `i`.  Let `E_i` be the energy in room `i`, that is, the energy for the copies
of the programs in this room.

* `copies_free`: there is a number `K`, and for every `n` a number `q`, such that the squares of the energies
  `E_i (Λ_i v)`, `i < n`, add up to at most `K E(v) ^ 2`, in every action by isometries;
* `late_copies_free`: the same for all bounded lists in a good enough model, up to `ε`;
* `late_near_Lam`: `Λ_i Z` is close to `Z` if the energy of `Z` is small.

`K` does not depend on `n`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace GroupApproximation.TwoTapes.Hotel

noncomputable section

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- The moves in the rooms other than `i`: `(t, k)` stands for `s t` in room `k`, and `(t, i)` for `s t` in
all rooms but room `i`. -/
def other {n : ℕ} (i : Fin n) (m : S × Fin n) : G :=
  if m.2 = i then D.rest m.1 i else D.copy m.2 (D.s m.1)

/-- The average `M_i`. -/
def avgM {n : ℕ} (i : Fin n) : MonoidAlgebra ℝ G :=
  uavg fun m : S × Fin n => (1 / 2 : ℝ) • (1 + gl (D.other i m))

/-- The average `Λ_i`. -/
def Lam {n : ℕ} (q : ℕ) (i : Fin n) : MonoidAlgebra ℝ G := D.avgM i ^ q

omit [Fintype S] in
theorem other_mem {n : ℕ} (i : Fin n) (m : S × Fin n) : D.other i m ∈ D.A := by
  unfold other
  split_ifs
  · exact D.rest_mem _ _
  · exact D.copy_mem' _ (D.s_mem _)

omit [Fintype S] in
theorem other_sq {n : ℕ} (i : Fin n) (m : S × Fin n) : D.other i m * D.other i m = 1 := by
  unfold other
  split_ifs
  · exact D.rest_sq _ _
  · exact D.copy_sq _ _

omit [Fintype S] in
/-- What runs in the other rooms commutes with what runs in room `i`. -/
theorem copy_comm_other {n : ℕ} (i : Fin n) (m : S × Fin n) {b : G} (hb : b ∈ D.A) :
    Commute (D.copy i b) (D.other i m) := by
  unfold other
  split_ifs with h
  · exact D.rest_comm _ _ hb
  · exact D.copy_comm (fun h' => h (Fin.ext h').symm) hb (D.s_mem _)

theorem Lam_comm {n : ℕ} (q : ℕ) (i : Fin n) {b : G} (hb : b ∈ D.A) :
    Commute (gl (D.copy i b)) (D.Lam q i) := by
  refine Commute.pow_right ?_ q
  rw [Commute, SemiconjBy, avgM, mul_uavg, uavg_mul]
  congr 1
  funext m
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, gl_mul, gl_mul,
    (D.copy_comm_other i m hb).eq]

/-! ### In actions by isometries -/

section Exact

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem flip_gl (hΦ : IsIso Φ) {g : G} (hg : g * g = 1) : Flip (Φ (gl g)) :=
  ⟨hΦ g, fun v => by rw [gl_apply_mul, hg, gl_apply_one]⟩

theorem map_Lam {n : ℕ} (q : ℕ) (i : Fin n) :
    Φ (D.Lam q i) = halves (fun m => Φ (gl (D.other i m))) ^ q := by
  rw [Lam, map_pow, avgM, map_uavg, halves]
  simp only [map_smul, map_add, map_one]

/-- One program: Pythagoras for the rooms `i < n`. -/
theorem sum_rooms_le (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (t : S) (v : H) {c : ℝ}
    (hc : ∀ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) v - v‖ ≤ c) (hc' : ∀ i : Fin n, ‖Φ (gl (D.rest t i)) v - v‖ ≤ c) :
    ∑ i : Fin n, ‖Φ (gl (D.copy i (D.s t))) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ‖Φ (gl (D.inf t)) v - v‖ ^ 2
        + (n ^ 2 + 2 * n) * (√(Fintype.card (S × Fin n) / (2 * q + 1)) * c ^ 2) := by
  have hf : ∀ i m, Flip (Φ (gl (D.other (n := n) i m))) := fun i m => flip_gl hΦ (D.other_sq i m)
  have h := pythagoras (I := Fin n) (A := fun i => Φ (gl (D.copy i (D.s t)))) (R := fun i => Φ (gl (D.rest t i)))
    (L := fun i => Φ (D.Lam q i)) (B := Φ (gl (D.inf t))) (Z := v) (c := c)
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
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        (D.Lam_comm q i (D.s_mem t)).eq])
    (Real.sqrt_nonneg _)
    (fun i k hik v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf k) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other k (t, i) = D.copy i (D.s t) := if_neg hik
      rwa [h2] at h1)
    (fun i v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf i) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other i (t, i) = D.rest t i := if_pos rfl
      rwa [h2] at h1)
    (fun i => by rw [norm_sub_rev]; exact hc i) (fun i => by rw [norm_sub_rev]; exact hc' i)
  rw [Fintype.card_fin, norm_sub_rev v] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

end Exact

/-- The number `q`, once `n` and the constant `c` are known. -/
theorem exists_power (m a : ℝ) (ha : 0 ≤ a) : ∃ q : ℕ, a * √(m / (2 * q + 1)) ≤ 1 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (m * (a + 1) ^ 2)
  refine ⟨q, ?_⟩
  have h1 : 0 < a + 1 := by linarith
  have h2 : √(m / (2 * q + 1)) ≤ (a + 1)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [inv_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  calc a * √(m / (2 * q + 1)) ≤ a * (a + 1)⁻¹ := mul_le_mul_of_nonneg_left h2 ha
    _ ≤ (a + 1) * (a + 1)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 := mul_inv_cancel₀ h1.ne'

/-- **Copies are free.** -/
theorem copies_free : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ i : Fin n, Lamps.en (fun t => D.copy i (D.s t)) Φ (Φ (D.Lam q i) v) ≤ K * Lamps.en D.s Φ v := by
  obtain ⟨l, hl, hlc⟩ := exists_unif (κ := S) (P := fun t C => Lamps.Ctl D.s (gl (D.inf t)) C)
    (fun _ _ _ hC h => h.weaken hC) fun t => Lamps.exists_ctl (D.inf_mem t)
  refine ⟨(l ^ 2 + 1) * Fintype.card S, by positivity, fun n => ?_⟩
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
      ≤ (l ^ 2 + 1) * E := by
    intro t
    have h1 := D.sum_rooms_le hΦ (n := n) q t v (c := max c c' * √E)
      (fun i => by rw [hE]; exact (((hcc (t, i)).weaken (le_max_left c c')) H Φ hΦ v).2)
      (fun i => by rw [hE]; exact (((hcc' (t, i)).weaken (le_max_right c c')) H Φ hΦ v).2)
    have h2 : ‖Φ (gl (D.inf t)) v - v‖ ^ 2 ≤ l ^ 2 * E := by rw [hE]; exact (hlc t).sq_le Φ hΦ v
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

/-! ### In approximate models -/

theorem half_eq (g : G) : (1 / 2 : ℝ) • (1 + gl g) = uavg fun b : Bool => gl (if b = true then (1 : G) else g) := by
  rw [uavg, Fintype.card_bool, Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, gl_one, Nat.cast_ofNat,
    one_div]

theorem isAvg_Lam {n : ℕ} (q : ℕ) (i : Fin n) (h : Nonempty S) : IsAvg (D.Lam q i) := by
  haveI : Nonempty (S × Fin n) := ⟨(h.some, i)⟩
  unfold Lam avgM
  refine IsAvg.pow (IsAvg.uavg fun m => ?_) q
  rw [half_eq]
  exact IsAvg.uavg fun b => IsAvg.single _

/-- The averages `Λ_i` move vectors of small energy little. -/
theorem exists_ctl_Lam (n q : ℕ) (h : Nonempty S) : ∃ C, 0 ≤ C ∧ ∀ i : Fin n, Lamps.Ctl D.s (D.Lam q i) C := by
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

theorem sq_le_sq_add {a b B δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (h : a ≤ b + δ) (hB : a ≤ B) :
    a ^ 2 ≤ b ^ 2 + 2 * B * δ := by
  have h0 : 0 ≤ B := ha.trans hB
  have h1 : 0 ≤ B * δ := mul_nonneg h0 hδ
  rcases le_total a b with h2 | h2
  · nlinarith [mul_self_le_mul_self ha h2]
  · have h3 : (a - b) * (a + b) ≤ δ * (2 * B) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hδ
    nlinarith

theorem energy_le_card {d : ℕ} {ι : Type} [Fintype ι] (u : S → UMat d) {Z : ι → Mat d} (hZ : Bdd Z) :
    energy u Z ≤ 4 * Fintype.card S + 1 := by
  have h1 : esq u Z ≤ 4 * Fintype.card S := by
    calc esq u Z ≤ ∑ _x : S, (4 : ℝ) := Finset.sum_le_sum fun x _ => by
          have h2 := lnorm_disp_le (u x) Z
          have h3 := hZ.lnorm_le
          have h4 := lnorm_nonneg (lconj (u x) Z - Z)
          have h5 : lnorm (lconj (u x) Z - Z) ≤ 2 := by linarith
          rw [← lnorm_sq]
          nlinarith
      _ = 4 * Fintype.card S := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← energy_sq] at h1
  have h2 : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  nlinarith [sq_nonneg (energy u Z - 1)]

/-- **Copies are free, in models.**  `K` does not depend on `n`, and `ε` does not depend on the list. -/
theorem late_copies_free (hS : Nonempty S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
        ≤ K * esq (Lamps.fam M D.s) Z + ε := by
  obtain ⟨K, hK, h⟩ := D.copies_free
  refine ⟨K, hK, fun n => ?_⟩
  obtain ⟨q, hq⟩ := h n
  refine ⟨q, fun ε hε => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * Fintype.card S + 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hc : 0 < 2 * (2 * B * (K + n) + 1) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * (2 * B * (K + n) + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : 2 * B * (K + n) * δ ≤ ε / 2 := by
    have h1 : δ * (2 * (2 * B * (K + n) + 1)) ≤ ε := (le_div_iff₀ hc).1 (hδ ▸ min_le_right _ _)
    linarith
  have h1 := transfer (κ := Fin n × S) (μ := S)
    (fun k => Lamps.fdisp (fun t => D.copy k.1 (D.s t)) (D.Lam q k.1) k.2) (Lamps.fdisp D.s 1) K
    (fun H _ _ Φ hΦ v => by
      simp only [Fintype.sum_prod_type, Lamps.en_eq, map_one, Module.End.one_apply]
      exact hq H Φ hΦ v) (half_pos hε)
  have h2 := (eventually_all (ι := Fin n)).2 fun i =>
    Lamps.late_energy_act (fun t => D.copy i (D.s t)) (D.Lam q i) hδ0
  filter_upwards [h1, h2, Lamps.late_energy_one D.s hδ0] with M h1 h2 h3 ι _ Z hZ
  -- the energies of the images
  have h4 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
      ≤ ∑ t, lsq (act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t)) + 2 * B * δ := by
    intro i
    have h5 := h2 i ι Z hZ
    have h6 := lnorm_le_add (edisp (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i)))
      (lcat fun t => act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t))
    rw [← energy_eq] at h6
    have h7 := energy_le_card (Lamps.fam M fun t => D.copy i (D.s t)) ((D.isAvg_Lam q i hS).bdd M.2 hZ)
    have h8 := sq_le_sq_add (B := B) (energy_nonneg _ _) (lnorm_nonneg _) hδ0.le
      (h6.trans (add_le_add le_rfl h5)) (h7.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  -- the energy of the list
  have h5 : ∑ t, lsq (act M.2 Z (Lamps.fdisp D.s 1 t)) ≤ esq (Lamps.fam M D.s) Z + 2 * B * δ := by
    have h6 := h3 ι Z hZ
    have h7 := energy_le_card (Lamps.fam M D.s) hZ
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

/-- `Λ_i Z` is close to `Z` if the energy of `Z` is small. -/
theorem late_near_Lam (hS : Nonempty S) (n q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (D.Lam q i) - Z) ≤ C * energy (Lamps.fam M D.s) Z + ε := by
  obtain ⟨C, hC, h⟩ := D.exists_ctl_Lam n q hS
  refine ⟨C, hC, fun ε hε => (eventually_all (ι := Fin n)).2 fun i => ?_⟩
  filter_upwards [Lamps.late_near_le D.s (D.Lam q i) 1 hC (fun H _ _ Φ hΦ v => by
      rw [gl_apply_one]; exact (h i).sq_le Φ hΦ v) (half_pos hε), late_lconj_one (G := G) (half_pos hε)]
    with M h1 h2 ι _ Z hZ
  linarith [h1 ι Z hZ, h2 ι Z hZ, lnorm_sub_le (act M.2 Z (D.Lam q i)) (lconj (M.2 1) Z) Z]

end

end GroupApproximation.TwoTapes.Hotel

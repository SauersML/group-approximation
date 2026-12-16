import GroupApproximation.TwoTapes.Cheap.Rooms
import GroupApproximation.TwoTapes.Perfect.Fading
import GroupApproximation.TwoTapes.Hotel.CopiesModels

/-!
# Copies are free

This is the lemma of this name on the page, for `Rooms` and for single matrices.  The proof for actions by isometries is
that of `Perfect/Copies.lean`, word for word: it uses only the copies in the rooms.  `Lam q i` is the average
`Λ_i = M_i ^ q`, where `M_i` is the average of the maps `(1 + r) / 2` over the moves `r` outside the room `i`.

* `copies_free`: the squares of the energies `E_i (Λ_i v)`, `i < n`, add up to at most `K E(v) ^ 2`, in every action
  by isometries; `K` does not depend on `n`;
* `op_copies_free`: the same for every matrix `v` in a model that is good in operator norm, up to `ε |v| ^ 2`;
* `op_near_Lam`, `op_ctl`: the averages and the elements of `A` hardly move a matrix of small energy;
* `support_Lam`: the averages `Λ_i` are combinations of elements of `A`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Fintype S] [Group G] {D : Rooms S G} (m : Moves D)

namespace Moves

/-- The moves outside the room `i`: `(a, k)` stands for `a` in room `k`, and `(a, i)` for `a` in all rooms but
room `i`. -/
def out {n : ℕ} (i : Fin n) (o : m.U × Fin n) : G :=
  if o.2 = i then D.rest i (m.mv o.1) else D.copyHom o.2 (m.mv o.1)

/-- The same moves and their inverses. -/
def other {n : ℕ} (i : Fin n) (o : (m.U × Fin n) × Bool) : G :=
  if o.2 = true then (m.out i o.1)⁻¹ else m.out i o.1

/-- The inverse move. -/
def turn {n : ℕ} (o : (m.U × Fin n) × Bool) : (m.U × Fin n) × Bool := (o.1, !o.2)

/-- The average `M_i`. -/
def avgM {n : ℕ} (i : Fin n) : MonoidAlgebra ℝ G := uavg fun o => (1 / 2 : ℝ) • (1 + gl (m.other i o))

/-- The average `Λ_i`. -/
def Lam {n : ℕ} (q : ℕ) (i : Fin n) : MonoidAlgebra ℝ G := m.avgM i ^ q

theorem turn_invol {n : ℕ} : Function.Involutive (m.turn (n := n)) := fun o =>
  Prod.ext rfl (Bool.not_not o.2)

theorem out_mem {n : ℕ} (i : Fin n) (o : m.U × Fin n) : m.out i o ∈ D.A := by
  unfold out
  split_ifs
  · exact D.rest_mem _ _
  · exact D.copyHom_mem _ _

theorem other_mem {n : ℕ} (i : Fin n) (o : (m.U × Fin n) × Bool) : m.other i o ∈ D.A := by
  unfold other
  split_ifs
  · exact D.A.inv_mem (m.out_mem i o.1)
  · exact m.out_mem i o.1

theorem other_turn {n : ℕ} (i : Fin n) (o : (m.U × Fin n) × Bool) : m.other i (m.turn o) * m.other i o = 1 := by
  obtain ⟨o, b⟩ := o
  cases b
  · have h1 : m.other i (m.turn (o, false)) = (m.out i o)⁻¹ := if_pos rfl
    have h2 : m.other i (o, false) = m.out i o := if_neg Bool.false_ne_true
    rw [h1, h2, inv_mul_cancel]
  · have h1 : m.other i (m.turn (o, true)) = m.out i o := if_neg Bool.false_ne_true
    have h2 : m.other i (o, true) = (m.out i o)⁻¹ := if_pos rfl
    rw [h1, h2, mul_inv_cancel]

/-- What runs in the other rooms commutes with what runs in room `i`. -/
theorem copy_comm_other {n : ℕ} (i : Fin n) (o : (m.U × Fin n) × Bool) (b : D.P) :
    Commute (D.copyHom i b) (m.other i o) := by
  have h1 : Commute (D.copyHom i b) (m.out i o.1) := by
    unfold out
    split_ifs with h
    · exact D.rest_comm _ _ b
    · exact D.copy_comm (fun h' => h (Fin.ext h').symm) b (m.mv o.1.1)
  unfold other
  split_ifs
  · exact h1.inv_right
  · exact h1

theorem Lam_comm {n : ℕ} (q : ℕ) (i : Fin n) (b : D.P) : Commute (gl (D.copyHom i b)) (m.Lam q i) := by
  refine Commute.pow_right ?_ q
  rw [Commute, SemiconjBy, avgM, mul_uavg, uavg_mul]
  congr 1
  funext o
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, gl_mul, gl_mul,
    (m.copy_comm_other i o b).eq]

/-! ### In actions by isometries -/

section Exact

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

/-- A homomorphism `P → G`, followed by the action. -/
def rep (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (f : D.P →* G) : D.P →* Module.End ℝ H where
  toFun a := Φ (gl (f a))
  map_one' := by
    show Φ (gl (f 1)) = 1
    rw [map_one, gl_one, map_one]
  map_mul' a b := by
    show Φ (gl (f (a * b))) = Φ (gl (f a)) * Φ (gl (f b))
    rw [map_mul, ← gl_mul, map_mul]

theorem moving (hΦ : IsIso Φ) {n : ℕ} (i : Fin n) : Perfect.Moving (fun o => Φ (gl (m.other i o))) m.turn where
  iso o v := hΦ _ v
  inv o v := by
    show Φ (gl (m.other i (m.turn o))) (Φ (gl (m.other i o)) v) = v
    rw [gl_apply_mul, other_turn, gl_apply_one]
  invol := m.turn_invol

theorem map_Lam {n : ℕ} (q : ℕ) (i : Fin n) : Φ (m.Lam q i) = halves (fun o => Φ (gl (m.other i o))) ^ q := by
  rw [Lam, map_pow, avgM, map_uavg, halves]
  simp only [map_smul, map_add, map_one]

theorem Lam_symm (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (i : Fin n) (u v : H) :
    ⟪Φ (m.Lam q i) u, v⟫_ℝ = ⟪u, Φ (m.Lam q i) v⟫_ℝ := by
  rw [m.map_Lam]; exact pow_symm (m.moving hΦ i).symm q u v

theorem Lam_sq_le (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (i : Fin n) (u : H) :
    ‖Φ (m.Lam q i) u‖ ^ 2 ≤ ⟪Φ (m.Lam q i) u, u⟫_ℝ := by
  haveI : Nonempty (m.U × Fin n) := ⟨(Classical.arbitrary m.U, i)⟩
  rw [m.map_Lam]
  exact sq_le_inner (m.moving hΦ i).symm (m.moving hΦ i).nonneg (m.moving hΦ i).le_one q u

theorem Lam_copy {n : ℕ} (q : ℕ) (i : Fin n) (b : D.P) (v : H) :
    Φ (m.Lam q i) (Φ (gl (D.copyHom i b)) v) = Φ (gl (D.copyHom i b)) (Φ (m.Lam q i) v) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, (m.Lam_comm q i b).eq]

/-- How much the average `Λ_i` remembers. -/
def mem (n q : ℕ) : ℝ := √(Fintype.card ((m.U × Fin n) × Bool) / (2 * q + 1))

theorem fade_out (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (i : Fin n) (o : m.U × Fin n) (v : H) :
    ‖Φ (m.Lam q i) (v - Φ (gl (m.out i o)) v)‖ ≤ 2 * m.mem n q * ‖v‖ := by
  haveI : Nonempty ((m.U × Fin n) × Bool) := ⟨(o, true)⟩
  have h1 := (m.moving hΦ i).fade q (o, false) v
  have h2 : m.other i (o, false) = m.out i o := if_neg Bool.false_ne_true
  rw [← m.map_Lam, h2] at h1
  exact h1

/-- **Forgetting.**  `f` runs a program outside the room `i`. -/
theorem forget (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (i k : Fin n) (f : D.P →* G)
    (hf : ∀ a : m.U, f (m.mv a) = m.out i (a, k)) (t : S) (w : H) :
    ‖Φ (m.Lam q i) (w - Φ (gl (f (D.pro t))) w)‖
      ≤ 4 * m.mem n q * ∑ j, ‖w - Φ (gl (f (m.h t j))) w‖ := by
  have e1 := congrArg (fun T : Module.End ℝ H => T w) (m.eq t _ (rep Φ f))
  have e2 : w - Φ (gl (f (D.pro t))) w = ∑ j, (Φ (gl (f (m.mv (m.u t j)))) (w - Φ (gl (f (m.h t j))) w)
      - Φ (gl (f (m.mv (m.v t j)))) (w - Φ (gl (f (m.h t j))) w)) := by
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.End.one_apply] at e1
    exact e1
  rw [e2, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨y, hy⟩ : ∃ y, y = w - Φ (gl (f (m.h t j))) w := ⟨_, rfl⟩
  rw [← hy, hf, hf]
  have h1 := m.fade_out hΦ q i (m.u t j, k) y
  have h2 := m.fade_out hΦ q i (m.v t j, k) y
  have e3 : Φ (gl (m.out i (m.u t j, k))) y - Φ (gl (m.out i (m.v t j, k))) y
      = (y - Φ (gl (m.out i (m.v t j, k))) y) - (y - Φ (gl (m.out i (m.u t j, k))) y) := by abel
  rw [e3, map_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- One program: Pythagoras for the rooms `i < n`. -/
theorem sum_rooms_le (hΦ : IsIso Φ) {n : ℕ} (q : ℕ) (t : S) (v : H) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i : Fin n, ‖Φ (gl (D.copyHom i (D.pro t))) v - v‖ ≤ c)
    (h1 : ∀ (i : Fin n) (j : m.J t), ‖Φ (gl (D.copyHom i (m.h t j))) v - v‖ ≤ c)
    (h2 : ∀ (i : Fin n) (j : m.J t), ‖Φ (gl (D.rest i (m.h t j))) v - v‖ ≤ c) :
    ∑ i : Fin n, ‖Φ (gl (D.copyHom i (D.pro t))) (Φ (m.Lam q i) v) - Φ (m.Lam q i) v‖ ^ 2
      ≤ ‖Φ (gl (D.inf (D.pro t) : G)) v - v‖ ^ 2
        + (n ^ 2 + 2 * n) * (c * (4 * m.mem n q * (Fintype.card (m.J t) * c))) := by
  have hm0 : 0 ≤ m.mem n q := Real.sqrt_nonneg _
  have hsum : ∀ f : m.J t → ℝ, (∀ j, f j ≤ c) → ∑ j, f j ≤ Fintype.card (m.J t) * c := fun f hf =>
    (Finset.sum_le_sum fun j _ => hf j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h := Perfect.pythagoras (I := Fin n) (A := fun i => Φ (gl (D.copyHom i (D.pro t))))
    (R := fun i => Φ (gl (D.rest i (D.pro t)))) (L := fun i => Φ (m.Lam q i))
    (B := Φ (gl (D.inf (D.pro t) : G))) (Z := v) (c := c) (e := 4 * m.mem n q * (Fintype.card (m.J t) * c))
    (fun i v => hΦ _ v)
    (fun i v => by rw [gl_apply_mul]; exact congrArg (fun g => Φ (gl g) v) (D.copy_mul_rest i (D.pro t)))
    (fun i u v => m.Lam_symm hΦ q i u v) (fun i u => m.Lam_sq_le hΦ q i u)
    (fun i v => m.Lam_copy q i (D.pro t) v) hc0 (by positivity)
    (fun i => by rw [norm_sub_rev]; exact hc i)
    (fun i k hik => by
      have h3 := m.forget hΦ q k i (D.copyHom i) (fun a => Eq.symm (if_neg hik)) t (Φ (m.Lam q i) v)
      refine h3.trans (mul_le_mul_of_nonneg_left (hsum _ fun j => ?_) (by positivity))
      have h4 : Φ (m.Lam q i) v - Φ (gl (D.copyHom i (m.h t j))) (Φ (m.Lam q i) v)
          = Φ (m.Lam q i) (v - Φ (gl (D.copyHom i (m.h t j))) v) := by
        rw [map_sub, m.Lam_copy q i (m.h t j)]
      rw [h4]
      refine (Perfect.contr_of_sq_le (m.Lam_sq_le hΦ q i) _).trans ?_
      rw [norm_sub_rev]; exact h1 i j)
    (fun i => by
      have h3 := m.forget hΦ q i i (D.rest i) (fun a => Eq.symm (if_pos rfl)) t v
      refine h3.trans (mul_le_mul_of_nonneg_left (hsum _ fun j => ?_) (by positivity))
      rw [norm_sub_rev]; exact h2 i j)
  rw [Fintype.card_fin, norm_sub_rev v] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

end Exact

/-- **Copies are free.** -/
theorem copies_free : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ i : Fin n, Lamps.en (fun t => D.copyHom i (D.pro t)) Φ (Φ (m.Lam q i) v) ≤ K * Lamps.en D.s Φ v := by
  obtain ⟨l, hl, hlc⟩ := exists_unif (κ := S) (P := fun t C => Lamps.Ctl D.s (gl (D.inf (D.pro t) : G)) C)
    (fun _ _ _ hC h => h.weaken hC) fun t => Lamps.exists_ctl (D.mem_closure (D.inf (D.pro t)).2)
  refine ⟨(l ^ 2 + 1) * Fintype.card S, by positivity, fun n => ?_⟩
  obtain ⟨c₁, _, hc₁⟩ := exists_unif (κ := S × Fin n)
    (P := fun o C => Lamps.Ctl D.s (gl (D.copyHom o.2 (D.pro o.1))) C)
    (fun _ _ _ hC h => h.weaken hC) fun o => Lamps.exists_ctl (D.mem_closure (D.copyHom_mem o.2 _))
  obtain ⟨c₂, _, hc₂⟩ := exists_unif (κ := (Σ t, m.J t) × Fin n)
    (P := fun o C => Lamps.Ctl D.s (gl (D.copyHom o.2 (m.h o.1.1 o.1.2))) C)
    (fun _ _ _ hC h => h.weaken hC) fun o => Lamps.exists_ctl (D.mem_closure (D.copyHom_mem o.2 _))
  obtain ⟨c₃, _, hc₃⟩ := exists_unif (κ := (Σ t, m.J t) × Fin n)
    (P := fun o C => Lamps.Ctl D.s (gl (D.rest o.2 (m.h o.1.1 o.1.2))) C)
    (fun _ _ _ hC h => h.weaken hC) fun o => Lamps.exists_ctl (D.mem_closure (D.rest_mem o.2 _))
  obtain ⟨c, hc⟩ : ∃ c, c = max c₁ (max c₂ c₃) := ⟨_, rfl⟩
  have hcc₁ : c₁ ≤ c := by rw [hc]; exact le_max_left _ _
  have hcc₂ : c₂ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hcc₃ : c₃ ≤ c := by rw [hc]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∑ t, (Fintype.card (m.J t) : ℝ) := ⟨_, rfl⟩
  have hJt : ∀ t, (Fintype.card (m.J t) : ℝ) ≤ J := fun t => by
    rw [hJ]
    exact Finset.single_le_sum (f := fun t => (Fintype.card (m.J t) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ t)
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  obtain ⟨q, hq⟩ := exists_power (Fintype.card ((m.U × Fin n) × Bool)) ((n ^ 2 + 2 * n) * (4 * J * c ^ 2))
    (by positivity)
  refine ⟨q, fun H _ _ Φ hΦ v => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en D.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  have hm0 : 0 ≤ m.mem n q := Real.sqrt_nonneg _
  have hone : ∀ t, ∑ i : Fin n, ‖Φ (gl (D.copyHom i (D.pro t))) (Φ (m.Lam q i) v) - Φ (m.Lam q i) v‖ ^ 2
      ≤ (l ^ 2 + 1) * E := by
    intro t
    have h1 := m.sum_rooms_le hΦ (n := n) q t v (c := c * √E) (by positivity)
      (fun i => by rw [hE]; exact (((hc₁ (t, i)).weaken hcc₁) H Φ hΦ v).2)
      (fun i j => by rw [hE]; exact (((hc₂ (⟨t, j⟩, i)).weaken hcc₂) H Φ hΦ v).2)
      (fun i j => by rw [hE]; exact (((hc₃ (⟨t, j⟩, i)).weaken hcc₃) H Φ hΦ v).2)
    have h2 : ‖Φ (gl (D.inf (D.pro t) : G)) v - v‖ ^ 2 ≤ l ^ 2 * E := by rw [hE]; exact (hlc t).sq_le Φ hΦ v
    have h3 : ((n : ℝ) ^ 2 + 2 * n) * (c * √E * (4 * m.mem n q * (Fintype.card (m.J t) * (c * √E))))
        ≤ (n ^ 2 + 2 * n) * (4 * J * c ^ 2) * m.mem n q * E := by
      have h4 : c * √E * (4 * m.mem n q * (Fintype.card (m.J t) * (c * √E)))
          = 4 * Fintype.card (m.J t) * c ^ 2 * m.mem n q * E := by
        calc _ = 4 * Fintype.card (m.J t) * c ^ 2 * m.mem n q * √E ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hE0]
      rw [h4]
      calc ((n : ℝ) ^ 2 + 2 * n) * (4 * Fintype.card (m.J t) * c ^ 2 * m.mem n q * E)
          ≤ (n ^ 2 + 2 * n) * (4 * J * c ^ 2 * m.mem n q * E) := by
            have := hJt t
            gcongr
        _ = _ := by ring
    have h5 : ((n : ℝ) ^ 2 + 2 * n) * (4 * J * c ^ 2) * m.mem n q * E ≤ 1 * E :=
      mul_le_mul_of_nonneg_right hq hE0
    linarith
  unfold Lamps.en at hE ⊢
  rw [Finset.sum_comm, ← hE]
  refine (Finset.sum_le_sum fun t _ => hone t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### In approximate models -/

theorem isAvg_Lam {n : ℕ} (q : ℕ) (i : Fin n) : IsAvg (m.Lam q i) := by
  haveI : Nonempty (m.U × Fin n) := ⟨(Classical.arbitrary m.U, i)⟩
  unfold Lam avgM
  refine IsAvg.pow (IsAvg.uavg fun o => ?_) q
  rw [half_eq]
  exact IsAvg.uavg fun b => IsAvg.single _

/-- The averages `Λ_i` move vectors of small energy little. -/
theorem exists_ctl_Lam (n q : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i : Fin n, Lamps.Ctl D.s (m.Lam q i) C := by
  refine exists_unif (P := fun i C => Lamps.Ctl D.s (m.Lam q i) C) (fun _ _ _ hC h => h.weaken hC) fun i => ?_
  haveI : Nonempty (m.U × Fin n) := ⟨(Classical.arbitrary m.U, i)⟩
  obtain ⟨C, hC, h1⟩ := exists_unif (κ := (m.U × Fin n) × Bool)
    (P := fun o C => Lamps.Ctl D.s (gl (m.other i o)) C)
    (fun _ _ _ hC h => h.weaken hC) fun o => Lamps.exists_ctl (D.mem_closure (m.other_mem i o))
  refine ⟨q * C, by positivity, ?_⟩
  unfold Lam avgM
  refine Lamps.Ctl.npow (Lamps.ctl_avg fun o => ?_) q
  rw [half_eq]
  refine Lamps.ctl_avg fun b => ?_
  cases b
  · rw [if_neg Bool.false_ne_true]; exact h1 o
  · rw [if_pos rfl, gl_one]; exact Lamps.ctl_one.weaken hC

end Moves

/-! ### The averages are made of elements of `A` -/

/-- All group elements that occur in `a` lie in `B`. -/
def Inside (B : Subgroup G) (a : MonoidAlgebra ℝ G) : Prop := ∀ g, a.coeff g ≠ 0 → g ∈ B

section Inside

variable {B : Subgroup G}

theorem inside_gl {g : G} (hg : g ∈ B) : Inside B (gl g) := fun h hh => by
  classical
  rw [gl, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hh
  by_cases h1 : g = h
  · exact h1 ▸ hg
  · rw [if_neg h1] at hh
    exact absurd rfl hh

theorem inside_one : Inside B (1 : MonoidAlgebra ℝ G) := by
  rw [← gl_one]
  exact inside_gl B.one_mem

theorem Inside.add {a b : MonoidAlgebra ℝ G} (ha : Inside B a) (hb : Inside B b) : Inside B (a + b) := fun g hg => by
  by_cases h : a.coeff g = 0
  · refine hb g fun h' => hg ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h, h', add_zero]
  · exact ha g h

theorem Inside.smul {a : MonoidAlgebra ℝ G} (ha : Inside B a) (r : ℝ) : Inside B (r • a) := fun g hg =>
  ha g fun h => hg (by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h, smul_zero])

theorem Inside.sum {κ : Type*} (s : Finset κ) {f : κ → MonoidAlgebra ℝ G} (h : ∀ k, Inside B (f k)) :
    Inside B (∑ k ∈ s, f k) := fun g hg => by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hg
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  exact h k g hk

theorem Inside.mul {a b : MonoidAlgebra ℝ G} (ha : Inside B a) (hb : Inside B b) : Inside B (a * b) := fun g hg => by
  classical
  rw [MonoidAlgebra.coeff_mul] at hg
  obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨y, hy, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 : x * y = g := by
    by_contra h4
    exact h2 (if_neg h4)
  rw [← h3]
  exact B.mul_mem (ha x (Finsupp.mem_support_iff.1 hx)) (hb y (Finsupp.mem_support_iff.1 hy))

theorem Inside.pow {a : MonoidAlgebra ℝ G} (ha : Inside B a) (q : ℕ) : Inside B (a ^ q) := by
  induction q with
  | zero => rw [pow_zero]; exact inside_one
  | succ q ih => rw [pow_succ]; exact ih.mul ha

end Inside

theorem Moves.support_Lam {n : ℕ} (q : ℕ) (i : Fin n) : ∀ g ∈ (m.Lam q i).coeff.support, g ∈ D.A := by
  have h : Inside D.A (m.Lam q i) := by
    unfold Moves.Lam Moves.avgM uavg
    exact Inside.pow ((Inside.sum _ fun o => (inside_one.add (inside_gl (m.other_mem i o))).smul _).smul _) q
  exact fun g hg => h g (Finsupp.mem_support_iff.1 hg)

/-! ### From exact actions to models -/

/-- **From exact actions to models**, for the energies of finitely many averages. -/
theorem approx_energy_sum (T : Approx G) (s : S → G) {n : ℕ} (f : Fin n → S → G) (L : Fin n → MonoidAlgebra ℝ G)
    (hL : ∀ i, IsAvg (L i)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ i : Fin n, Lamps.en (f i) Φ (Φ (L i) v) ≤ K * Lamps.en s Φ v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ i : Fin n, esq (Lamps.fam M (f i)) (act M.2 Z (L i)) ≤ K * esq (Lamps.fam M s) Z + ε := by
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
    (fun k => Lamps.fdisp (f k.1) (L k.1) k.2) (Lamps.fdisp s 1) K
    (fun H _ _ Φ hΦ v => by
      simp only [Fintype.sum_prod_type, Lamps.en_eq, map_one, Module.End.one_apply]
      exact h H Φ hΦ v) (half_pos hε)
  have h2 := (eventually_all (ι := Fin n)).2 fun i => T.energy_act (f i) (L i) hδ0
  filter_upwards [h1, h2, T.energy_one s hδ0] with M h1 h2 h3 ι _ Z hZ
  have hZ1 : lnorm Z ≤ 1 := T.le_one M ι Z hZ
  -- the energies of the images
  have h4 : ∀ i : Fin n, esq (Lamps.fam M (f i)) (act M.2 Z (L i))
      ≤ ∑ t, lsq (act M.2 Z (Lamps.fdisp (f i) (L i) t)) + 2 * B * δ := by
    intro i
    have h5 := h2 i ι Z hZ
    have h6 := lnorm_le_add (edisp (Lamps.fam M (f i)) (act M.2 Z (L i)))
      (lcat fun t => act M.2 Z (Lamps.fdisp (f i) (L i) t))
    rw [← energy_eq] at h6
    have h7 := energy_le_of_lnorm (Lamps.fam M (f i)) ((lnorm_act_avg_le M.2 Z (hL i)).trans hZ1)
    have h8 := sq_le_sq_add (B := B) (energy_nonneg _ _) (lnorm_nonneg _) hδ0.le
      (h6.trans (add_le_add le_rfl h5)) (h7.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  -- the energy of the list
  have h5 : ∑ t, lsq (act M.2 Z (Lamps.fdisp s 1 t)) ≤ esq (Lamps.fam M s) Z + 2 * B * δ := by
    have h6 := h3 ι Z hZ
    have h7 := energy_le_of_lnorm (Lamps.fam M s) hZ1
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

/-- **Copies are free, for single matrices.**  `K` does not depend on `n`. -/
theorem Moves.op_copies_free : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
      ∑ i : Fin n, esqOne (Lamps.fam M fun t => D.copyHom i (D.pro t)) (avgLin M.2 (m.Lam q i) v)
        ≤ K * esqOne (Lamps.fam M D.s) v + ε * msq v := by
  obtain ⟨K, hK, h⟩ := m.copies_free
  refine ⟨K, hK, fun n => ?_⟩
  obtain ⟨q, hq⟩ := h n
  refine ⟨q, fun ε hε => ?_⟩
  filter_upwards [approx_energy_sum (allLists G) D.s (fun (i : Fin n) t => D.copyHom i (D.pro t)) (fun i => m.Lam q i)
    (fun i => m.isAvg_Lam q i) hK hq hε] with M h1 v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have hs : msq (r • y) = r ^ 2 := by rw [← mnorm_sq, hvr]
  have h3 : ∑ i : Fin n, esq (Lamps.fam M fun t => D.copyHom i (D.pro t)) (act M.2 (fun _ : Unit => y) (m.Lam q i))
      ≤ K * esq (Lamps.fam M D.s) (fun _ : Unit => y) + ε := h1 Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copyHom i (D.pro t)) (act M.2 (fun _ : Unit => y) (m.Lam q i))
      = esqOne (Lamps.fam M fun t => D.copyHom i (D.pro t)) (avgLin M.2 (m.Lam q i) y) := fun i => by
    rw [act_eq]; exact esqOne_eq _ _
  have e2 : ∀ i : Fin n, esqOne (Lamps.fam M fun t => D.copyHom i (D.pro t)) (avgLin M.2 (m.Lam q i) (r • y))
      = r ^ 2 * esqOne (Lamps.fam M fun t => D.copyHom i (D.pro t)) (avgLin M.2 (m.Lam q i) y) := fun i => by
    rw [avgLin_rsmul, esqOne_rsmul]
  rw [Finset.sum_congr rfl fun i _ => e1 i, esqOne_eq (Lamps.fam M D.s) y] at h3
  rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum, hs, esqOne_rsmul (Lamps.fam M D.s) r y]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg r)).trans_eq (by ring)

/-- **The averages hardly move a matrix of small energy.** -/
theorem Moves.op_near_Lam (n q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp G,
    ∀ (i : Fin n) (v : Mat M.1),
      mnorm (avgLin M.2 (m.Lam q i) v - v) ≤ C * √(esqOne (Lamps.fam M D.s) v) + ε * mnorm v := by
  obtain ⟨C, hC, h⟩ := m.exists_ctl_Lam n q
  refine ⟨C, hC, fun ε hε => ?_⟩
  have h1 : ∀ᶠ M in lateOp G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), lnorm Z ≤ 1 →
      lnorm (act M.2 Z (m.Lam q i) - Z) ≤ C * energy (Lamps.fam M D.s) Z + ε :=
    (eventually_all (ι := Fin n)).2 fun i => (allLists G).near_le hC (h i) hε
  filter_upwards [h1] with M h2 i v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h2 i Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : lnorm (act M.2 (fun _ : Unit => y) (m.Lam q i) - fun _ => y) = mnorm (avgLin M.2 (m.Lam q i) y - y) := by
    rw [act_eq]; exact lnorm_unit (avgLin M.2 (m.Lam q i) y - y)
  have e2 : energy (Lamps.fam M D.s) (fun _ : Unit => y) = √(esqOne (Lamps.fam M D.s) y) := by
    rw [energy, esqOne_eq]
  rw [e1, e2] at h3
  rw [avgLin_rsmul, ← smul_sub, mnorm_rsmul r (avgLin M.2 (m.Lam q i) y - y), abs_of_nonneg hr, hvr,
    esqOne_rsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

/-- An element of `A` moves a matrix by at most a constant times its energy. -/
theorem Rooms.op_ctl (D : Rooms S G) {g : G} (hg : g ∈ D.A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
      mnorm (conjLin (M.2 g) v - v) ≤ C * √(esqOne (Lamps.fam M D.s) v) + ε * mnorm v := by
  obtain ⟨C, hC, h⟩ := Lamps.exists_ctl (D.mem_closure hg)
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [(allLists G).ctl hC h hε] with M h1 v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h1 Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : lnorm (lconj (M.2 g) (fun _ : Unit => y) - fun _ => y) = mnorm (conjLin (M.2 g) y - y) :=
    lnorm_unit (conjLin (M.2 g) y - y)
  have e2 : energy (Lamps.fam M D.s) (fun _ : Unit => y) = √(esqOne (Lamps.fam M D.s) y) := by
    rw [energy, esqOne_eq]
  rw [e1, e2] at h3
  rw [conjLin_rsmul, ← smul_sub, mnorm_rsmul r (conjLin (M.2 g) y - y), abs_of_nonneg hr, hvr,
    esqOne_rsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

end

end GroupApproximation.TwoTapes.Cheap

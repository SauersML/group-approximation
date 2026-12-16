import GroupApproximation.TwoTapes.Lamps.Control
import GroupApproximation.TwoTapes.Lamps.Data

/-!
# Copies are free, in exact representations

This is Lemma 4 of the text for actions by isometries.  A vector that is moved little by the programs
of one half can be averaged into a vector that is moved far less by the copies `zero s` of the programs.

* `en_smoothL_le`: the estimate for `N + 1` copies and `p + 1` rounds of averaging;
* `exists_smooth`: for every `ρ > 0` there are `N` and `p` such that the displacement by the copies of the
  average is at most `ρ` times the displacement of the vector;
* `ctl_smoothL`: the average differs from the vector by at most a constant times its displacement.
-/

namespace GroupApproximation.TwoTapes.Lamps

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

variable {P G : Type} [Group P] [Group G] (D : LampData P G) {σ : Type} [Fintype σ] (s : σ → P)

/-- The programs `s` on the half `b`. -/
def pr (b : Bool) : σ → G := fun x => D.half b (s x)
/-- The same programs on the copy `0` of the half `b`. -/
def cop (b : Bool) : σ → G := fun x => D.half b (D.zero (s x))

/-- The program that carries the copy `i` to the copy `0`. -/
def car (N : ℕ) (i : Fin N) : P := (D.carry N i).choose

theorem car_spec (N : ℕ) (i : Fin N) (a : P) :
    car D N i * D.fan N (Pi.mulSingle (some i) a) = D.zero a * car D N i := (D.carry N i).choose_spec a

variable (hs : ∀ x, s x * s x = 1)

/-- Sign patterns act in the half `b` through the copies of `s x`; `none` stands for all other copies. -/
def cubeHom (b : Bool) (N : ℕ) (x : σ) : (Option (Fin N) → ℤˣ) →* G :=
  (D.half b).comp ((D.fan N).comp (signs (s x) (hs x)))
/-- Average of the products of copies of `s x` other than the copy `i`. -/
def secP (b : Bool) (N : ℕ) (i : Fin N) (x : σ) : MonoidAlgebra ℝ G :=
  proj ((cubeHom D s hs b N x).comp (kill (some i)))
/-- The common average for all `x`. -/
def secR (b : Bool) (N p : ℕ) (i : Fin N) : MonoidAlgebra ℝ G := cesaro (uavg (secP D s hs b N i)) p
/-- The smoothing average. -/
def smoothL (b : Bool) (N p : ℕ) : MonoidAlgebra ℝ G :=
  uavg fun i : Fin N => gl (D.half b (car D N i)) * secR D s hs b N p i

theorem secR_comm (b : Bool) (N p : ℕ) (i : Fin N) (a : P) :
    gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) * secR D s hs b N p i
      = secR D s hs b N p i * gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) := by
  set A := gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) with hA
  have h1 : ∀ x, Commute A (secP D s hs b N i x) := fun x =>
    commute_proj _ fun γ =>
      ((commute_mulSingle_signs_kill a (s x) (hs x) (some i) γ).map (D.fan N)).map (D.half b)
  have h2 : Commute A (uavg (secP D s hs b N i)) := by
    rw [Commute, SemiconjBy, mul_uavg, uavg_mul]; simp only [(h1 _).eq]
  rw [secR, cesaro, mul_uavg, uavg_mul]
  simp only [(h2.pow_right _).eq]

variable [Nonempty σ]

/-- The basic estimate, for fixed numbers of copies and rounds. -/
theorem en_smoothL_le (b : Bool) (N p : ℕ) {K C : ℝ}
    (hK : ∀ x, Ctl (pr D s b) (gl (D.half b (D.all (s x)))) K)
    (hC : ∀ (i : Fin (N + 1)) x, Ctl (pr D s b) (gl (D.half b (D.fan (N + 1) (Pi.mulSingle (some i) (s x))))) C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ) (v : H) :
    en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v)
      ≤ (2 * Fintype.card σ * K ^ 2 / (N + 1) + 4 * Fintype.card σ ^ 2 * C ^ 2 / (p + 1)) * en (pr D s b) Φ v := by
  set E := en (pr D s b) Φ v with hE
  have hE0 : 0 ≤ E := en_nonneg _ Φ v
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hN : (Fintype.card (Fin (N + 1)) : ℝ) = N + 1 := by rw [Fintype.card_fin]; push_cast; ring
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let A : Fin (N + 1) → σ → MonoidAlgebra ℝ G := fun i x =>
    gl (D.half b (D.fan (N + 1) (Pi.mulSingle (some i) (s x))))
  let z : Fin (N + 1) → σ → H := fun i x => Φ (A i x) v - v
  have hAc : ∀ i x, A i x = gl (cubeHom D s hs b (N + 1) x (Pi.mulSingle (some i) (-1))) := fun i x => by
    simp only [A, cubeHom, MonoidHom.comp_apply, signs_mulSingle]
  -- displacement of the average
  have hdisp : ∀ x, Φ (gl (cop D s b x)) (Φ (smoothL D s hs b (N + 1) p) v) - Φ (smoothL D s hs b (N + 1) p) v
      = uavg fun i => Φ (gl (D.half b (car D (N + 1) i))) (Φ (secR D s hs b (N + 1) p i) (z i x)) := by
    intro x
    have h1 : gl (cop D s b x) * smoothL D s hs b (N + 1) p - smoothL D s hs b (N + 1) p
        = uavg fun i => gl (D.half b (car D (N + 1) i)) * (secR D s hs b (N + 1) p i * (A i x - 1)) := by
      rw [smoothL, mul_uavg, uavg_sub]
      congr 1; funext i
      have e : gl (cop D s b x) * gl (D.half b (car D (N + 1) i))
          = gl (D.half b (car D (N + 1) i)) * A i x := by
        simp only [A, cop, gl_mul, ← map_mul, car_spec]
      rw [mul_sub, mul_one, mul_sub, ← secR_comm, ← mul_assoc, ← mul_assoc, e]
    have h2 := congrArg (fun a => Φ a v) h1
    simp only [map_sub, map_mul, map_uavg, uavg_apply, LinearMap.sub_apply, Module.End.mul_apply, map_one,
      Module.End.one_apply] at h2
    simpa only [z, map_sub, map_uavg, uavg_apply] using h2
  -- one program at a time
  have hx : ∀ x, ‖Φ (gl (cop D s b x)) (Φ (smoothL D s hs b (N + 1) p) v) - Φ (smoothL D s hs b (N + 1) p) v‖ ^ 2
      ≤ (2 * K ^ 2 / (N + 1) + 4 * n * C ^ 2 / (p + 1)) * E := by
    intro x
    have hz : ∀ i, ‖z i x‖ ^ 2 ≤ C ^ 2 * E := fun i => (hC i x).sq_le Φ hΦ v
    have hPs : ∀ i y, (Φ (secP D s hs b (N + 1) i y)).IsSymmetric := fun i y => isSymmetric_proj _ hΦ
    have hPi : ∀ i y, Φ (secP D s hs b (N + 1) i y) * Φ (secP D s hs b (N + 1) i y)
        = Φ (secP D s hs b (N + 1) i y) := fun i y => by
      rw [← map_mul, secP, proj_mul_proj]
    have hR : ∀ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ 2 * ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 + 4 * n / (p + 1) * (C ^ 2 * E) := by
      intro i
      have h1 : Φ (secR D s hs b (N + 1) p i) = cesaro (uavg fun y => Φ (secP D s hs b (N + 1) i y)) p := by
        rw [secR, cesaro, map_uavg, cesaro]; simp only [map_pow, map_uavg]
      have h2 := norm_sq_cesaro_sub_le (fun y => Φ (secP D s hs b (N + 1) i y)) (hPs i) (hPi i) p x (z i x)
      rw [← h1] at h2
      have h3 : ‖Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))‖
          ≤ ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ := by
        rw [h1]
        refine norm_cesaro_le (fun v => ?_) p _
        rw [uavg_apply]
        exact norm_uavg_le fun y => norm_proj_le (hPs i y) (hPi i y) v
      have h4 : Φ (secR D s hs b (N + 1) p i) (z i x)
          = Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))
          + Φ (secR D s hs b (N + 1) p i) (z i x - Φ (secP D s hs b (N + 1) i x) (z i x)) := by
        rw [← map_add, add_sub_cancel]
      rw [h4]
      refine (norm_sq_add_le _ _).trans ?_
      have h5 : ‖Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))‖ ^ 2
          ≤ ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 := by gcongr
      have h6 : 2 * n / (p + 1) * ‖z i x‖ ^ 2 ≤ 2 * n / (p + 1) * (C ^ 2 * E) := by gcongr; exact hz i
      have h7 : 4 * n / (p + 1) * (C ^ 2 * E) = 2 * (2 * n / (p + 1) * (C ^ 2 * E)) := by ring
      linarith
    have hsec : ∑ i, ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 ≤ K ^ 2 * E := by
      have h1 := sum_norm_sq_sector_le (fun i => Φ (A i x)) (fun i => Φ (secP D s hs b (N + 1) i x))
        (Φ (gl (D.half b (D.all (s x))))) (fun i v => hΦ _ v)
        (fun i => by
          rw [← map_mul, hAc, gl_mul, ← map_mul, ← Pi.mulSingle_mul]
          simp [gl_one])
        (fun i => hPs i x) (fun i => hPi i x)
        (fun i j hij => by
          have hij' : (some i : Option (Fin (N + 1))) ≠ some j := fun e => hij (Option.some.inj e)
          rw [← map_mul, hAc, secP]
          have := gl_mul_proj ((cubeHom D s hs b (N + 1) x).comp (kill (some j))) (Pi.mulSingle (some i) (-1))
          rw [MonoidHom.comp_apply, kill_mulSingle hij'] at this; rw [this])
        (fun i => by
          rw [← map_mul, ← map_mul, hAc, secP]
          have h2 : D.half b (D.all (s x)) = (cubeHom D s hs b (N + 1) x).comp (kill (some i)) (fun _ => -1)
              * cubeHom D s hs b (N + 1) x (Pi.mulSingle (some i) (-1)) := by
            rw [MonoidHom.comp_apply, ← map_mul, kill_mul_mulSingle]
            simp only [cubeHom, MonoidHom.comp_apply, signs_neg_one, D.fan_const]
          rw [h2, ← gl_mul, ← mul_assoc, proj_mul_gl])
        (fun i => by
          rw [← map_mul, ← map_mul]; congr 1
          exact commute_proj _ fun γ =>
            ((commute_mulSingle_signs_kill (s x) (s x) (hs x) (some i) γ).map (D.fan (N + 1))).map (D.half b)) v
      exact h1.trans ((hK x).sq_le Φ hΦ v)
    rw [hdisp]
    refine (norm_sq_uavg_le _).trans ?_
    simp only [hΦ _ _]
    rw [hN]
    have h1 : ∑ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ 2 * (K ^ 2 * E) + (N + 1) * (4 * n / (p + 1) * (C ^ 2 * E)) := by
      refine (Finset.sum_le_sum fun i _ => hR i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      linarith
    calc ((N : ℝ) + 1)⁻¹ * ∑ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ ((N : ℝ) + 1)⁻¹ * (2 * (K ^ 2 * E) + (N + 1) * (4 * n / (p + 1) * (C ^ 2 * E))) := by gcongr
      _ = _ := by field_simp
  calc en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v)
      ≤ ∑ _x : σ, (2 * K ^ 2 / (N + 1) + 4 * n * C ^ 2 / (p + 1)) * E := Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring

set_option maxHeartbeats 1000000 in
variable {s} in
/-- **Copies are free**, in exact representations; one average serves both halves and all actions. -/
theorem exists_smooth (hgen : Subgroup.closure (Set.range s) = ⊤) {ρ : ℝ} (hρ : 0 < ρ) : ∃ N p : ℕ, ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
        ∀ v, en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v) ≤ ρ * en (pr D s b) Φ v := by
  obtain ⟨K, _, hKc⟩ := exists_unif (κ := Bool × σ)
    (P := fun k C => Ctl (pr D s k.1) (gl (D.half k.1 (D.all (s k.2)))) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => exists_ctl (mem_closure_range hgen (D.half k.1) _)
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * n * K ^ 2 / (ρ / 2))
  obtain ⟨C, _, hCc⟩ := exists_unif (κ := Bool × Fin (N + 1) × σ)
    (P := fun k C => Ctl (pr D s k.1)
      (gl (D.half k.1 (D.fan (N + 1) (Pi.mulSingle (some k.2.1) (s k.2.2))))) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => exists_ctl (mem_closure_range hgen (D.half k.1) _)
  obtain ⟨p, hp⟩ := exists_nat_gt (4 * n ^ 2 * C ^ 2 / (ρ / 2))
  have small : ∀ {a : ℝ} {q : ℕ}, a / (ρ / 2) < q → a / (q + 1) ≤ ρ / 2 := fun {a q} h => by
    rw [div_lt_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨N, p, fun b H _ _ Φ hΦ v => ?_⟩
  refine (en_smoothL_le D s hs b N p (fun x => hKc (b, x)) (fun i x => hCc (b, i, x)) Φ hΦ v).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [small hN, small hp]) (en_nonneg _ Φ v)

theorem ctl_proj {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* G) {u : σ → G} {C : ℝ}
    (h : ∀ γ, Ctl u (gl (θ γ)) C) : Ctl u (proj θ) C := by
  unfold proj; exact ctl_avg h

variable {s} in
theorem ctl_secP (hgen : Subgroup.closure (Set.range s) = ⊤) (N : ℕ) (b : Bool) (i : Fin N) (x : σ) :
    ∃ C, 0 ≤ C ∧ Ctl (pr D s b) (secP D s hs b N i x) C := by
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun (γ : Option (Fin N) → ℤˣ) C => Ctl (pr D s b)
      (gl (((cubeHom D s hs b N x).comp (kill (some i))) γ)) C)
    (fun _ _ _ hC h => h.weaken hC)
    (fun γ => exists_ctl (mem_closure_range hgen (D.half b)
      (D.fan N (signs (s x) (hs x) (kill (some i) γ)))))
  exact ⟨C, hC, ctl_proj _ h⟩

variable {s} in
theorem ctl_secR (hgen : Subgroup.closure (Set.range s) = ⊤) (N p : ℕ) (b : Bool) (i : Fin N) :
    ∃ C, 0 ≤ C ∧ Ctl (pr D s b) (secR D s hs b N p i) C := by
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun x C => Ctl (pr D s b) (secP D s hs b N i x) C)
    (fun _ _ _ hC h => h.weaken hC) (fun x => ctl_secP D hs hgen N b i x)
  have h1 : Ctl (pr D s b) (uavg (secP D s hs b N i)) C := ctl_avg h
  exact ⟨p * C, by positivity, h1.ces hC p⟩

variable {s} in
/-- The average moves vectors of small displacement little. -/
theorem ctl_smoothL (hgen : Subgroup.closure (Set.range s) = ⊤) (N p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ b : Bool, Ctl (pr D s b) (smoothL D s hs b (N + 1) p) C := by
  refine exists_unif (P := fun b C => Ctl (pr D s b) (smoothL D s hs b (N + 1) p) C)
    (fun _ _ _ hC h => h.weaken hC) fun b => ?_
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun (i : Fin (N + 1)) C => Ctl (pr D s b)
      (gl (D.half b (car D (N + 1) i)) * secR D s hs b (N + 1) p i) C)
    (fun _ _ _ hC h => h.weaken hC) (fun i => by
      obtain ⟨C₁, hC₁, h₁⟩ := exists_ctl (mem_closure_range hgen (D.half b) (car D (N + 1) i))
      obtain ⟨C₂, hC₂, h₂⟩ := ctl_secR D hs hgen (N + 1) p b i
      exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, Ctl.comp h₁ h₂⟩)
  refine ⟨C, hC, ?_⟩
  unfold smoothL
  exact ctl_avg h

end

end GroupApproximation.TwoTapes.Lamps

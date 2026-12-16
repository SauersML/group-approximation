import GroupApproximation.TwoTapes.Halves
import GroupApproximation.TwoTapes.Cube
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smoothing in exact representations

For the half `b` and generating switches `s x`, `xen b Φ v` is the sum of the squared displacements of `v` by the generators of the half.
The element `L b m p` of the group algebra is an average of group elements.  We prove, uniformly over all actions by isometries,

* `exists_smooth`: for every `ρ > 0` there are `m` and `p` with `xen (L v) ≤ ρ xen v` for both halves (`ρ` is the square of the factor in the text);
* `exists_drift`: `L v` differs from the magnifier applied to `v` by at most a constant times `√(xen v)`.
-/

namespace GroupApproximation.TwoTapes

open scoped InnerProductSpace
open Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G] (D : HalfData G) {σ : Type} [Fintype σ] (s : σ → G)

/-- Squared energy of a vector for the generators of the half `b`. -/
def xen (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : ℝ := ∑ x, ‖Φ (gl (D.half b (s x))) v - v‖ ^ 2

theorem xen_nonneg (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : 0 ≤ xen D s b Φ v := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- In every action by isometries, `a` contracts and moves `v` by at most `C` times the root energy. -/
def Ctl (b : Bool) (a : MonoidAlgebra ℝ G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
    IsIso Φ → ∀ v, ‖Φ a v‖ ≤ ‖v‖ ∧ ‖Φ a v - v‖ ≤ C * √(xen D s b Φ v)

variable {D s} {b : Bool}

theorem Ctl.mono {a : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl D s b a C) (hC : C ≤ C') : Ctl D s b a C' :=
  fun H _ _ Φ hΦ v => ⟨(h H Φ hΦ v).1, (h H Φ hΦ v).2.trans (by gcongr)⟩
theorem Ctl.one : Ctl D s b 1 0 := fun H _ _ Φ _ v => by
  rw [map_one, Module.End.one_apply]; exact ⟨le_rfl, by simp⟩
theorem Ctl.mul {a a' : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl D s b a C) (h' : Ctl D s b a' C') :
    Ctl D s b (a * a') (C + C') := by
  intro H _ _ Φ hΦ v
  rw [map_mul, Module.End.mul_apply]
  refine ⟨((h H Φ hΦ _).1).trans (h' H Φ hΦ v).1, ?_⟩
  have h1 : Φ a (Φ a' v) - v = Φ a (Φ a' v - v) + (Φ a v - v) := by rw [map_sub]; abel
  rw [h1, add_mul, add_comm (C * _)]
  exact (norm_add_le _ _).trans (add_le_add (((h H Φ hΦ _).1).trans (h' H Φ hΦ v).2) (h H Φ hΦ v).2)
theorem Ctl.uavg {κ : Type*} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} {C : ℝ} (h : ∀ k, Ctl D s b (f k) C) :
    Ctl D s b (uavg f) C := by
  intro H _ _ Φ hΦ v
  rw [map_uavg, uavg_apply]
  refine ⟨norm_uavg_le fun k => (h k H Φ hΦ v).1, ?_⟩
  have e : (TwoTapes.uavg fun k => Φ (f k) v) - v = TwoTapes.uavg fun k => Φ (f k) v - v := by
    rw [← uavg_sub, uavg_const]
  rw [e]; exact norm_uavg_le fun k => (h k H Φ hΦ v).2
theorem Ctl.pow {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl D s b a C) (k : ℕ) : Ctl D s b (a ^ k) (k * C) := by
  induction k with
  | zero => simpa using Ctl.one
  | succ k ih => rw [pow_succ]; exact (ih.mul h).mono (by push_cast; linarith)
theorem Ctl.cesaro {a : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl D s b a C) (p : ℕ) : Ctl D s b (cesaro a p) (p * C) :=
  Ctl.uavg fun k => (h.pow _).mono (by gcongr; exact_mod_cast Nat.le_of_lt_succ k.2)

/-- Every fixed element of the half is controlled. -/
theorem exists_ctl_half (hgen : Subgroup.closure (Set.range s) = ⊤) (b : Bool) (g : G) :
    ∃ C, 0 ≤ C ∧ Ctl D s b (gl (D.half b g)) C := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨1, zero_le_one, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (D.half b (s x))) v - v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  | one => exact ⟨0, le_rfl, by rw [map_one, gl_one]; exact Ctl.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, h⟩ := hx
    obtain ⟨C', hC', h'⟩ := hy
    exact ⟨C + C', add_nonneg hC hC', by rw [map_mul, ← gl_mul]; exact h.mul h'⟩
  | inv x _ hx =>
    obtain ⟨C, hC, h⟩ := hx
    refine ⟨C, hC, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    have h1 : ‖Φ (gl (D.half b x⁻¹)) v - v‖ = ‖Φ (gl (D.half b x)) v - v‖ := by
      rw [← hΦ (D.half b x), map_sub, gl_apply_mul, ← map_mul, mul_inv_cancel, map_one, gl_apply_one, norm_sub_rev]
    rw [h1]; exact (h H Φ hΦ v).2

/-- Finitely many constants have a common bound. -/
theorem exists_unif {κ : Type*} [Finite κ] {P : κ → ℝ → Prop} (hP : ∀ k C C', C ≤ C' → P k C → P k C')
    (h : ∀ k, ∃ C, 0 ≤ C ∧ P k C) : ∃ C, 0 ≤ C ∧ ∀ k, P k C := by
  cases nonempty_fintype κ
  choose C hC h using h
  exact ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k,
    fun k => hP k _ _ (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k)) (h k)⟩

theorem ctl_list_prod {T : Finset G} {K : ℝ} (hT : ∀ t ∈ T, Ctl D s b (gl (D.half b t)) K) (l : List G) (hl : ∀ x ∈ l, x ∈ T) :
    Ctl D s b (gl (D.half b l.prod)) (l.length * K) := by
  induction l with
  | nil => simpa [gl_one] using (Ctl.one : Ctl D s b 1 0)
  | cons t l ih =>
    rw [List.prod_cons, map_mul, ← gl_mul]
    exact ((hT t (hl t (by simp))).mul (ih fun x hx => hl x (by simp [hx]))).mono (by push_cast [List.length_cons]; linarith)

/-- The simultaneous copies of a generator cost `O(m + 1)`, for both halves and all generators. -/
theorem exists_ctl_fan_const (hgen : Subgroup.closure (Set.range s) = ⊤) (hs : ∀ x, s x * s x = 1) :
    ∃ K, 0 ≤ K ∧ ∀ (k : Bool × σ) (m : ℕ), Ctl D s k.1 (gl (D.half k.1 (D.fan m fun _ => s k.2))) (K * (m + 1)) := by
  refine exists_unif (P := fun (k : Bool × σ) K => ∀ m : ℕ, Ctl D s k.1 (gl (D.half k.1 (D.fan m fun _ => s k.2))) (K * (m + 1)))
    (fun k C C' hC h m => (h m).mono (by gcongr)) ?_
  rintro ⟨b, x⟩
  obtain ⟨T, C, hT⟩ := D.fan_const (s x) (hs x)
  obtain ⟨K, hK, hTK⟩ := exists_unif (κ := T) (P := fun t K => Ctl D s b (gl (D.half b t)) K)
    (fun _ _ _ hC h => h.mono hC) fun t => exists_ctl_half hgen b t
  refine ⟨C * K, by positivity, fun m => ?_⟩
  obtain ⟨l, hl, hlT, hprod⟩ := hT m
  dsimp only
  rw [← hprod]
  refine (ctl_list_prod (fun t ht => hTK ⟨t, ht⟩) l hlT).mono ?_
  calc (l.length : ℝ) * K ≤ ((C * (m + 1) : ℕ) : ℝ) * K := by gcongr
    _ = C * K * (m + 1) := by push_cast; ring

/-! ## The smoothing element -/

variable (D) (hs : ∀ x, s x * s x = 1)

/-- Sign patterns act in the half `b` through the copies of `s x`. -/
def cubeHom (b : Bool) (m : ℕ) (x : σ) : (Addr m → ℤˣ) →* G := (D.half b).comp ((D.fan m).comp (signs (s x) (hs x)))
/-- Average of the products of copies of `s x` behind the addresses other than `i`. -/
def secP (b : Bool) (m : ℕ) (i : Addr m) (x : σ) : MonoidAlgebra ℝ G := proj ((cubeHom D hs b m x).comp (kill i))
/-- The common average for all generators. -/
def secR (b : Bool) (m p : ℕ) (i : Addr m) : MonoidAlgebra ℝ G := cesaro (uavg (secP D hs b m i)) p
/-- The smoothing average. -/
def smoothL (b : Bool) (m p : ℕ) : MonoidAlgebra ℝ G :=
  uavg fun i : Addr m => gl (D.mag b m * D.half b (D.carry b m i)) * secR D hs b m p i

theorem secR_comm (b : Bool) (m p : ℕ) (i : Addr m) (g : G) :
    gl (D.half b (D.fan m (Pi.mulSingle i g))) * secR D hs b m p i
      = secR D hs b m p i * gl (D.half b (D.fan m (Pi.mulSingle i g))) := by
  set A := gl (D.half b (D.fan m (Pi.mulSingle i g))) with hA
  have h1 : ∀ x, Commute A (secP D hs b m i x) := fun x =>
    commute_proj _ fun γ => ((commute_mulSingle_signs_kill g (s x) (hs x) i γ).map (D.fan m)).map (D.half b)
  have h2 : Commute A (uavg (secP D hs b m i)) := by
    rw [Commute, SemiconjBy, mul_uavg, uavg_mul]; simp only [(h1 _).eq]
  rw [secR, cesaro, mul_uavg, uavg_mul]
  simp only [(h2.pow_right _).eq]

variable [Nonempty σ]

/-- The basic estimate, for fixed `m` and `p`. -/
theorem xen_smoothL_le (b : Bool) (m p : ℕ) {K C : ℝ}
    (hK : ∀ x, Ctl D s b (gl (D.half b (D.fan m fun _ => s x))) K)
    (hC : ∀ i x, Ctl D s b (gl (D.half b (D.fan m (Pi.mulSingle i (s x))))) C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ)
    (v : H) : xen D s b Φ (Φ (smoothL D hs b m p) v)
      ≤ (2 * Fintype.card σ * K ^ 2 / 2 ^ m + 4 * Fintype.card σ ^ 2 * C ^ 2 / (p + 1)) * xen D s b Φ v := by
  set E := xen D s b Φ v with hE
  have hE0 : 0 ≤ E := xen_nonneg D s b Φ v
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hN : (Fintype.card (Addr m) : ℝ) = 2 ^ m := by simp [Addr]
  let A : Addr m → σ → MonoidAlgebra ℝ G := fun i x => gl (D.half b (D.fan m (Pi.mulSingle i (s x))))
  let z : Addr m → σ → H := fun i x => Φ (A i x) v - v
  have hAc : ∀ i x, A i x = gl (cubeHom D hs b m x (Pi.mulSingle i (-1))) := fun i x => by
    simp only [A, cubeHom, MonoidHom.comp_apply, signs_mulSingle]
  -- displacement of the average
  have hdisp : ∀ x, Φ (gl (D.half b (s x))) (Φ (smoothL D hs b m p) v) - Φ (smoothL D hs b m p) v
      = uavg fun i => Φ (gl (D.mag b m * D.half b (D.carry b m i))) (Φ (secR D hs b m p i) (z i x)) := by
    intro x
    have h1 : gl (D.half b (s x)) * smoothL D hs b m p - smoothL D hs b m p
        = uavg fun i => gl (D.mag b m * D.half b (D.carry b m i)) * (secR D hs b m p i * (A i x - 1)) := by
      rw [smoothL, mul_uavg, uavg_sub]
      congr 1; funext i
      rw [mul_sub, mul_one, mul_sub, ← secR_comm, ← mul_assoc, ← mul_assoc, gl_mul, gl_mul, D.carry_spec]
    have h2 := congrArg (fun a => Φ a v) h1
    simp only [map_sub, map_mul, map_uavg, uavg_apply, LinearMap.sub_apply, Module.End.mul_apply, map_one,
      Module.End.one_apply] at h2
    simpa only [z, map_sub, map_uavg, uavg_apply] using h2
  -- one generator at a time
  have hx : ∀ x, ‖Φ (gl (D.half b (s x))) (Φ (smoothL D hs b m p) v) - Φ (smoothL D hs b m p) v‖ ^ 2
      ≤ (2 * K ^ 2 / 2 ^ m + 4 * n * C ^ 2 / (p + 1)) * E := by
    intro x
    have hz : ∀ i, ‖z i x‖ ^ 2 ≤ C ^ 2 * E := by
      intro i
      calc ‖z i x‖ ^ 2 ≤ (C * √E) ^ 2 := by gcongr; exact ((hC i x) H Φ hΦ v).2
        _ = C ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE0]
    have hPs : ∀ i y, (Φ (secP D hs b m i y)).IsSymmetric := fun i y => isSymmetric_proj _ hΦ
    have hPi : ∀ i y, Φ (secP D hs b m i y) * Φ (secP D hs b m i y) = Φ (secP D hs b m i y) := fun i y => by
      rw [← map_mul, secP, proj_mul_proj]
    have hR : ∀ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2 ≤ 2 * ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 + 4 * n / (p + 1) * (C ^ 2 * E) := by
      intro i
      have h1 : Φ (secR D hs b m p i) = cesaro (uavg fun y => Φ (secP D hs b m i y)) p := by
        rw [secR, cesaro, map_uavg, cesaro]; simp only [map_pow, map_uavg]
      have h2 := norm_sq_cesaro_sub_le (fun y => Φ (secP D hs b m i y)) (hPs i) (hPi i) p x (z i x)
      rw [← h1] at h2
      have h3 : ‖Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))‖ ≤ ‖Φ (secP D hs b m i x) (z i x)‖ := by
        rw [h1]
        refine norm_cesaro_le (fun v => ?_) p _
        rw [uavg_apply]
        exact norm_uavg_le fun y => norm_proj_le (hPs i y) (hPi i y) v
      have h4 : Φ (secR D hs b m p i) (z i x) = Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))
          + Φ (secR D hs b m p i) (z i x - Φ (secP D hs b m i x) (z i x)) := by rw [← map_add, add_sub_cancel]
      rw [h4]
      refine (norm_sq_add_le _ _).trans ?_
      have h5 : ‖Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))‖ ^ 2 ≤ ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 := by gcongr
      have h6 : 2 * n / (p + 1) * ‖z i x‖ ^ 2 ≤ 2 * n / (p + 1) * (C ^ 2 * E) := by gcongr; exact hz i
      have h7 : 4 * n / (p + 1) * (C ^ 2 * E) = 2 * (2 * n / (p + 1) * (C ^ 2 * E)) := by ring
      linarith
    have hsec : ∑ i, ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 ≤ K ^ 2 * E := by
      have h1 := sum_norm_sq_sector_le (fun i => Φ (A i x)) (fun i => Φ (secP D hs b m i x))
        (Φ (gl (D.half b (D.fan m fun _ => s x)))) (fun i v => hΦ _ v)
        (fun i => by
          rw [← map_mul, hAc, gl_mul, ← map_mul, ← Pi.mulSingle_mul]
          simp [gl_one])
        (fun i => hPs i x) (fun i => hPi i x)
        (fun i j hij => by
          rw [← map_mul, hAc, secP]
          have := gl_mul_proj ((cubeHom D hs b m x).comp (kill j)) (Pi.mulSingle i (-1))
          rw [MonoidHom.comp_apply, kill_mulSingle hij] at this; rw [this])
        (fun i => by
          rw [← map_mul, ← map_mul, hAc, secP]
          have h2 : D.half b (D.fan m fun _ => s x) = (cubeHom D hs b m x).comp (kill i) (fun _ => -1)
              * cubeHom D hs b m x (Pi.mulSingle i (-1)) := by
            rw [MonoidHom.comp_apply, ← map_mul, kill_mul_mulSingle]
            simp only [cubeHom, MonoidHom.comp_apply, signs_neg_one]
          rw [h2, ← gl_mul, ← mul_assoc, proj_mul_gl])
        (fun i => by
          rw [← map_mul, ← map_mul]; congr 1
          exact commute_proj _ fun γ => ((commute_mulSingle_signs_kill (s x) (s x) (hs x) i γ).map (D.fan m)).map (D.half b)) v
      refine h1.trans ?_
      calc _ ≤ (K * √E) ^ 2 := by gcongr; exact ((hK x) H Φ hΦ v).2
        _ = K ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE0]
    rw [hdisp]
    refine (norm_sq_uavg_le _).trans ?_
    simp only [hΦ _ _]
    rw [hN]
    have h1 : ∑ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2 ≤ 2 * (K ^ 2 * E) + 2 ^ m * (4 * n / (p + 1) * (C ^ 2 * E)) := by
      refine (Finset.sum_le_sum fun i _ => hR i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      linarith
    calc ((2 : ℝ) ^ m)⁻¹ * ∑ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2
        ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * (K ^ 2 * E) + 2 ^ m * (4 * n / (p + 1) * (C ^ 2 * E))) := by gcongr
      _ = _ := by field_simp
  calc xen D s b Φ (Φ (smoothL D hs b m p) v) ≤ ∑ _x : σ, (2 * K ^ 2 / 2 ^ m + 4 * n * C ^ 2 / (p + 1)) * E :=
        Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring

/-- **Smoothing.** One `m` and one `p` serve both halves and every action by isometries. -/
theorem exists_smooth (hgen : Subgroup.closure (Set.range s) = ⊤) {ρ : ℝ} (hρ : 0 < ρ) : ∃ m p : ℕ, ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, xen D s b Φ (Φ (smoothL D hs b m p) v) ≤ ρ * xen D s b Φ v := by
  obtain ⟨K, hK, hKc⟩ := exists_ctl_fan_const (D := D) hgen hs
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hlim : Tendsto (fun m : ℕ => 2 * n * (K * (m + 1)) ^ 2 / 2 ^ m) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> norm_num)).comp
      (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul (4 * n * K ^ 2)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]; push_cast; rw [pow_succ, one_div, inv_pow]; field_simp; ring
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (half_pos hρ))).exists
  obtain ⟨C, hC, hCc⟩ := exists_unif (κ := Bool × Addr m × σ)
    (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.fan m (Pi.mulSingle k.2.1 (s k.2.2))))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  obtain ⟨p, hp⟩ := exists_nat_gt (4 * n ^ 2 * C ^ 2 / (ρ / 2))
  refine ⟨m, p, fun b H _ _ Φ hΦ v => ?_⟩
  refine (xen_smoothL_le D hs b m p (fun x => hKc (b, x) m) (fun i x => hCc (b, i, x)) Φ hΦ v).trans ?_
  have h1 : 4 * n ^ 2 * C ^ 2 / (p + 1) ≤ ρ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hp
    nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) (xen_nonneg D s b Φ v)

/-- **Drift.** The smoothing average is close to the magnifier on vectors of small energy. -/
theorem exists_drift (hgen : Subgroup.closure (Set.range s) = ⊤) (m p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, ‖Φ (smoothL D hs b m p) v - Φ (gl (D.mag b m)) v‖ ≤ C * √(xen D s b Φ v) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := Bool × Addr m) (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.carry k.1 m k.2))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  obtain ⟨C₂, hC₂, h₂⟩ := exists_unif (κ := Bool × σ × Addr m × (Addr m → ℤˣ))
    (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.fan m (signs (s k.2.1) (hs k.2.1) (kill k.2.2.1 k.2.2.2))))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  refine ⟨C₁ + p * C₂, by positivity, fun b H _ _ Φ hΦ v => ?_⟩
  have h3 : smoothL D hs b m p = gl (D.mag b m) * uavg fun i => gl (D.half b (D.carry b m i)) * secR D hs b m p i := by
    rw [smoothL, mul_uavg]; congr 1; funext i; rw [← mul_assoc, gl_mul]
  have h4 : Ctl D s b (uavg fun i => gl (D.half b (D.carry b m i)) * secR D hs b m p i) (C₁ + p * C₂) :=
    Ctl.uavg fun i => (h₁ (b, i)).mul (Ctl.cesaro hC₂ (Ctl.uavg fun x => Ctl.uavg fun γ => h₂ (b, x, i, γ)) p)
  rw [h3, map_mul, Module.End.mul_apply, ← map_sub, hΦ]
  exact (h4 H Φ hΦ v).2

end

end GroupApproximation.TwoTapes

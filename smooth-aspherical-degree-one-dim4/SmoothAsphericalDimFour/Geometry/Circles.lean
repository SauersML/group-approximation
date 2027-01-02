/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.TubeSystem

/-!
# The circle actions on the tubes

`split`: a point of the tube of `T` is a point of the tube of each smaller simplex.  `far`: a function
`w u`, `u ∉ S`, that is small at a point of the tube of `S` has the same value at the projection.
`rot v c` multiplies `w v` by the number `c` of norm one near the plane of `v`.  These maps commute, and
keep the small `g`, the small `w u` and `P`.
-/

@[expose] public section

open Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

/-- The values `w v`, `v ∈ S`, as a vector. -/
def val (S : Finset X) (x : E) : S → ℂ := fun v => D.w v.1 x

theorem wS_sub_aS_eq (S : Finset X) (x : E) : D.wS S x - D.aS S = D.val S x :=
  funext fun v => D.wS_sub_aS S x v

theorem norm_val_le {S : Finset X} {x : E} {r : ℝ} (hr : 0 ≤ r) :
    ‖D.val S x‖ ≤ r ↔ ∀ v ∈ S, ‖D.w v x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).trans ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩

theorem val_eq_zero {S : Finset X} {x : E} : D.val S x = 0 ↔ ∀ v ∈ S, D.w v x = 0 :=
  ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.1 v.2⟩

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ)

/-- The tube of `S`. -/
def H (S : Finset X) (e : E) (z : S → ℂ) : E := e + T.σ S e z

theorem H_zero (S : Finset X) (e : E) : T.H S e 0 = e := by
  rw [H, map_zero, add_zero]

theorem val_H {S : Finset X} (hS : D.Simp S) (e : E) (z : S → ℂ) :
    D.val S (T.H S e z) = D.val S e + z := by
  rw [← D.wS_sub_aS_eq, ← D.wS_sub_aS_eq, H, map_add,
    show D.wS S (T.σ S e z) = z from DFunLike.congr_fun (T.rinv S hS e) z]
  abel

theorem wS_eq_of_mem {S : Finset X} {e : E} (he : e ∈ D.KS ε R ν t δ S) : D.wS S e = D.aS S :=
  (D.wS_eq_aS S e).2 (D.mem_KS.1 he).1.2

theorem near_of_mem {S : Finset X} {e : E} (he : e ∈ D.KS ε R ν t δ S) :
    e ∈ cthickening T.ρ (D.KS ε R ν t δ S) := self_subset_cthickening _ he

theorem H_mem_PP {S : Finset X} (hS : D.Simp S) {e : E} (he : e ∈ D.KS ε R ν t δ S) {z : S → ℂ}
    (hz : ‖z‖ ≤ T.ρ) : T.H S e z ∈ D.PP ε R ν t δ :=
  (T.mem_iff S hS e (T.near_of_mem he) (wS_eq_of_mem he) z hz).2 (D.mem_KS_iff_PP.1 he).1

theorem π_H {S : Finset X} (hS : D.Simp S) {e : E} (he : e ∈ D.KS ε R ν t δ S) {z : S → ℂ}
    (hz : ‖z‖ ≤ T.ρ) : T.π S (T.H S e z) = e :=
  (T.proj S hS e (T.near_of_mem he) (wS_eq_of_mem he) z hz).2

/-- A point of `P` near the plane of `S` is a point of the tube of `S`. -/
theorem of_near {S : Finset X} {p : E} (hp : p ∈ D.PP ε R ν t δ) (h : ‖D.val S p‖ ≤ T.ρ) :
    D.Simp S ∧ T.π S p ∈ D.KS ε R ν t δ S ∧ T.H S (T.π S p) (D.val S p) = p := by
  rw [← D.wS_sub_aS_eq] at h
  obtain ⟨h1, -, h2, h3⟩ := T.image S p hp h
  rw [D.wS_sub_aS_eq] at h3
  exact ⟨h1, h2, h3⟩

/-- **A point of the tube of `U` is a point of the tube of each smaller `S`.** -/
theorem split {S U : Finset X} (h : S ⊆ U) (hU : D.Simp U) {e : E} (he : e ∈ D.KS ε R ν t δ U)
    {z : U → ℂ} (hz : ‖z‖ ≤ T.ρ) :
    T.H U e (z - ext S U (res h z)) ∈ D.KS ε R ν t δ S ∧
      T.π S (T.H U e z) = T.H U e (z - ext S U (res h z)) ∧
      D.val S (T.H U e z) = res h z ∧
      T.σ S (T.H U e (z - ext S U (res h z))) = (T.σ U e).comp (ext S U) := by
  have hS : D.Simp S := D.mono S U h hU
  set z' := z - ext S U (res h z) with hz'
  have hz'n : ‖z'‖ ≤ T.ρ := (norm_sub_ext_res_le h z).trans hz
  set q := T.H U e z' with hq
  have he0 : D.val U e = 0 := D.val_eq_zero.2 (D.mem_KS.1 he).1.2
  have hvq : D.val U q = z' := by rw [hq, T.val_H hU, he0, zero_add]
  have hq0 : ∀ v ∈ S, D.w v q = 0 := by
    intro v hv
    have h1 := congrFun hvq ⟨v, h hv⟩
    change D.w v q = z' ⟨v, h hv⟩ at h1
    have h2 : ext S U (res h z) ⟨v, h hv⟩ = z ⟨v, h hv⟩ := by
      simp only [ext, ContinuousLinearMap.coe_pi', hv, dif_pos]
      rfl
    rw [h1, hz', Pi.sub_apply, h2, sub_self]
  have hqK : q ∈ D.KS ε R ν t δ S :=
    D.mem_KS_iff_PP.2 ⟨T.H_mem_PP hU he hz'n, hq0⟩
  have hσ : T.σ S q = (T.σ U e).comp (ext S U) := by
    rcases h.eq_or_ssubset with e1 | h1
    · subst e1
      have h0 : z' = 0 := by
        funext v
        have : ext S S (res h z) v = z v := by
          simp only [ext, ContinuousLinearMap.coe_pi', v.2, dif_pos]
          rfl
        rw [hz', Pi.sub_apply, this, sub_self]
        rfl
      have h2 : q = e := by rw [hq, h0, T.H_zero]
      rw [h2]
      refine ContinuousLinearMap.ext fun y => ?_
      change T.σ S e y = T.σ S e (ext S S y)
      have := res_ext h y
      exact congrArg _ this.symm
    · exact T.compat S U hU h1 e (T.near_of_mem he) (wS_eq_of_mem he) z' hz'n
  have hsum : T.H S q (res h z) = T.H U e z := by
    rw [H, hσ, hq]
    change e + T.σ U e z' + T.σ U e (ext S U (res h z)) = e + T.σ U e z
    rw [add_assoc, ← map_add, hz', sub_add_cancel]
  have hr : ‖res h z‖ ≤ T.ρ := (norm_res_le h z).trans hz
  refine ⟨hqK, ?_, ?_, hσ⟩
  · rw [← hsum]
    exact T.π_H hS hqK hr
  · rw [← hsum, T.val_H hS, D.val_eq_zero.2 hq0, zero_add]

/-- **A small `w u` is the same at the projection** (equation (far) of the written proof). -/
theorem far {S : Finset X} {p : E} (hp : p ∈ D.PP ε R ν t δ) (h : ‖D.val S p‖ ≤ T.ρ) {u : X}
    (hu : u ∉ S) :
    (‖D.w u p‖ ≤ T.ρ ↔ ‖D.w u (T.π S p)‖ ≤ T.ρ) ∧
      (‖D.w u p‖ ≤ T.ρ → D.w u (T.π S p) = D.w u p) := by
  have hρ := T.ρ_pos.le
  obtain ⟨hS, heK, heq⟩ := T.of_near hp h
  have sub : S ⊆ insert u S := Finset.subset_insert u S
  have hum : u ∈ insert u S := Finset.mem_insert_self u S
  have fwd : ‖D.w u p‖ ≤ T.ρ → D.w u (T.π S p) = D.w u p := by
    intro hup
    have hn : ‖D.val (insert u S) p‖ ≤ T.ρ := by
      refine (D.norm_val_le hρ).2 fun v hv => ?_
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hup
      · exact (D.norm_val_le hρ).1 h v hv
    obtain ⟨hU, hfK, hfeq⟩ := T.of_near hp hn
    obtain ⟨-, h2, -, -⟩ := T.split sub hU hfK hn
    rw [hfeq] at h2
    rw [h2]
    set f := T.π (insert u S) p with hf
    set z := D.val (insert u S) p with hz
    have h3 := congrFun (T.val_H hU f (z - ext S (insert u S) (res sub z))) ⟨u, hum⟩
    rw [D.val_eq_zero.2 (D.mem_KS.1 hfK).1.2, zero_add] at h3
    have h4 : ext S (insert u S) (res sub z) ⟨u, hum⟩ = 0 := by simp [ext, hu]
    rw [Pi.sub_apply, h4, sub_zero] at h3
    exact h3
  refine ⟨⟨fun hup => by rwa [fwd hup], fun he => ?_⟩, fwd⟩
  set e := T.π S p with hee
  have hn : ‖D.val (insert u S) e‖ ≤ T.ρ := by
    refine (D.norm_val_le hρ).2 fun v hv => ?_
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact he
    · rw [(D.mem_KS.1 heK).1.2 v hv, norm_zero]
      exact hρ
  have heP := (D.mem_KS_iff_PP.1 heK).1
  obtain ⟨hU, hfK, hfeq⟩ := T.of_near heP hn
  set f := T.π (insert u S) e with hf
  set z := D.val (insert u S) e with hz
  have hres : res sub z = 0 := funext fun v => (D.mem_KS.1 heK).1.2 v.1 v.2
  obtain ⟨-, -, -, hσ⟩ := T.split sub hU hfK hn
  rw [hres, map_zero, sub_zero, hfeq] at hσ
  set y := D.val S p with hy
  have hsum : T.H (insert u S) f (z + ext S (insert u S) y) = p := by
    rw [← heq]
    change f + T.σ (insert u S) f (z + ext S (insert u S) y) = e + T.σ S e y
    rw [map_add, ← add_assoc, hσ]
    change f + T.σ (insert u S) f z + _ = e + _
    rw [show f + T.σ (insert u S) f z = e from hfeq]
    rfl
  have hbig : ‖z + ext S (insert u S) y‖ ≤ T.ρ := by
    refine (pi_norm_le_iff_of_nonneg hρ).2 fun v => ?_
    by_cases hv : v.1 ∈ S
    · have h1 : z v = 0 := (D.mem_KS.1 heK).1.2 v.1 hv
      have h2 : ext S (insert u S) y v = y ⟨v.1, hv⟩ := by
        simp only [ext, ContinuousLinearMap.coe_pi', hv, dif_pos]
        rfl
      rw [Pi.add_apply, h1, h2, zero_add]
      exact (norm_le_pi_norm y _).trans h
    · have h2 : ext S (insert u S) y v = 0 := by simp [ext, hv]
      rw [Pi.add_apply, h2, add_zero]
      exact (norm_le_pi_norm z v).trans hn
  have h3 := congrFun (T.val_H hU f (z + ext S (insert u S) y)) ⟨u, hum⟩
  rw [hsum, D.val_eq_zero.2 (D.mem_KS.1 hfK).1.2, zero_add] at h3
  have h4 : ext S (insert u S) y ⟨u, hum⟩ = 0 := by simp [ext, hu]
  rw [Pi.add_apply, h4, add_zero] at h3
  change D.w u p = D.w u e at h3
  rw [h3]
  exact he

/-- The rotation of `w v` by `c` near the plane of `v`. -/
def rot (v : X) (c : ℂ) (p : E) : E := T.H {v} (T.π {v} p) (c • D.val {v} p)

theorem norm_val_singleton {v : X} {p : E} (h : ‖D.w v p‖ ≤ T.ρ) : ‖D.val {v} p‖ ≤ T.ρ :=
  (D.norm_val_le T.ρ_pos.le).2 fun u hu => by rwa [Finset.mem_singleton.1 hu]

/-- The rotation in the coordinates of the tube of a larger simplex. -/
theorem rot_H {U : Finset X} (hU : D.Simp U) {e : E} (he : e ∈ D.KS ε R ν t δ U) {z : U → ℂ}
    (hz : ‖z‖ ≤ T.ρ) {v : X} (hv : v ∈ U) (c : ℂ) :
    T.rot v c (T.H U e z) = T.H U e (Function.update z ⟨v, hv⟩ (c * z ⟨v, hv⟩)) := by
  have sub : ({v} : Finset X) ⊆ U := Finset.singleton_subset_iff.2 hv
  obtain ⟨-, h2, h3, h4⟩ := T.split sub hU he hz
  have e1 : (z - ext {v} U (res sub z)) + ext {v} U (c • res sub z)
      = Function.update z ⟨v, hv⟩ (c * z ⟨v, hv⟩) := by
    funext u
    by_cases hu : u = ⟨v, hv⟩
    · subst hu
      have h5 : ∀ y : ({v} : Finset X) → ℂ,
          ext {v} U y ⟨v, hv⟩ = y ⟨v, Finset.mem_singleton_self v⟩ := fun y => by
        simp only [ext, ContinuousLinearMap.coe_pi', Finset.mem_singleton, dif_pos]
        rfl
      rw [Function.update_self, Pi.add_apply, Pi.sub_apply, h5, h5, Pi.smul_apply, smul_eq_mul]
      change z ⟨v, hv⟩ - z ⟨v, hv⟩ + c * z ⟨v, hv⟩ = _
      rw [sub_self, zero_add]
    · have h5 : ∀ y : ({v} : Finset X) → ℂ, ext {v} U y u = 0 := fun y => by
        have : u.1 ≠ v := fun h => hu (Subtype.ext h)
        simp [ext, this]
      rw [Function.update_of_ne hu, Pi.add_apply, Pi.sub_apply, h5, h5, sub_zero, add_zero]
  rw [rot, h2, h3, H, h4, ← e1]
  change e + T.σ U e _ + T.σ U e _ = e + T.σ U e _
  rw [add_assoc, ← map_add]
  rfl

section Rot

variable {v : X} {p : E} (hp : p ∈ D.PP ε R ν t δ) (h : ‖D.w v p‖ ≤ T.ρ) {c : ℂ} (hc : ‖c‖ = 1)

include h hc in
theorem norm_smul_val : ‖c • D.val {v} p‖ ≤ T.ρ := by
  rw [norm_smul, hc, one_mul]
  exact T.norm_val_singleton h

include hp h hc in
theorem rot_mem : T.rot v c p ∈ D.PP ε R ν t δ := by
  obtain ⟨hS, heK, -⟩ := T.of_near hp (T.norm_val_singleton h)
  exact T.H_mem_PP hS heK (T.norm_smul_val h hc)

include hp h hc in
theorem π_rot : T.π {v} (T.rot v c p) = T.π {v} p := by
  obtain ⟨hS, heK, -⟩ := T.of_near hp (T.norm_val_singleton h)
  exact T.π_H hS heK (T.norm_smul_val h hc)

include hp h in
theorem w_rot : D.w v (T.rot v c p) = c * D.w v p := by
  obtain ⟨hS, heK, -⟩ := T.of_near hp (T.norm_val_singleton h)
  have h1 := congrFun (T.val_H hS (T.π {v} p) (c • D.val {v} p)) ⟨v, Finset.mem_singleton_self v⟩
  rw [D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add] at h1
  exact h1

include hp h hc in
theorem g_rot (q : Face (D.P1 ε R ν)) (hg : D.gfun t q p < T.ρ) :
    D.gfun t q (T.rot v c p) = D.gfun t q p := by
  obtain ⟨hS, heK, heq⟩ := T.of_near hp (T.norm_val_singleton h)
  have hn := T.near_of_mem heK
  have hA := wS_eq_of_mem heK
  have h1 := T.keep {v} hS _ hn hA _ (T.norm_val_singleton h) q (Or.inr (by
    rw [show T.π {v} p + T.σ {v} (T.π {v} p) (D.val {v} p) = p from heq]
    exact hg))
  rw [show T.π {v} p + T.σ {v} (T.π {v} p) (D.val {v} p) = p from heq] at h1
  have h2 := T.keep {v} hS _ hn hA _ (T.norm_smul_val h hc) q (Or.inl (h1 ▸ hg))
  exact h2.trans h1.symm

include hp h hc in
/-- The other small functions do not change. -/
theorem w_rot_of_ne {u : X} (hu : u ≠ v) :
    (‖D.w u (T.rot v c p)‖ ≤ T.ρ ↔ ‖D.w u p‖ ≤ T.ρ) ∧
      (‖D.w u p‖ ≤ T.ρ → D.w u (T.rot v c p) = D.w u p) := by
  have hu' : u ∉ ({v} : Finset X) := fun h => hu (Finset.mem_singleton.1 h)
  have h' : ‖D.w v (T.rot v c p)‖ ≤ T.ρ := by
    rw [T.w_rot hp h, norm_mul, hc, one_mul]
    exact h
  have a := T.far hp (T.norm_val_singleton h) hu'
  have b := T.far (T.rot_mem hp h hc) (T.norm_val_singleton h') hu'
  rw [T.π_rot hp h hc] at b
  refine ⟨b.1.trans a.1.symm, fun hup => ?_⟩
  have hur := (b.1.trans a.1.symm).2 hup
  rw [← b.2 hur, a.2 hup]

end Rot

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry

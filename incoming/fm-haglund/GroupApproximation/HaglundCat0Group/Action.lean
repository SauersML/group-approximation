/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GroupApproximation.HaglundCat0Group.FixedPoint
public import GroupApproximation.HaglundCat0Group.Group
public import GroupApproximation.HaglundCat0Group.Hull
public import GroupApproximation.HaglundCat0Group.Length
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The action of the group on the product of a tree and the plane

`Γ` acts on its Bass-Serre tree, realized as `Hull (Vertex φ)`, and on `ℂ`: the vertex group `P` by
the translations `x ↦ x + v`, the stable letter by the rotation `x ↦ (2 + i)/(2 - i) x`. The action
on the `ℓ²` product of the two is proper and cocompact. As a consequence the product is a proper
metric space, hence complete, and every element of finite order of `Γ` lies in the central subgroup
`Z` of order 5.
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

open HNNExtension Metric

/-! ### The plane -/

/-- The vertex group acts on the plane by translations. -/
noncomputable def trP : P →* (ℂ ≃ᵢ ℂ) :=
  MonoidHom.mk' (fun p =>
    { toFun := fun x => x + (p.pos : ℂ)
      invFun := fun x => x - (p.pos : ℂ)
      left_inv := fun x => add_sub_cancel_right x _
      right_inv := fun x => sub_add_cancel x _
      isometry_toFun := Isometry.of_dist_eq fun x y => dist_add_right x y _ })
    fun p q => IsometryEquiv.ext fun x => by
      change x + ((p.pos + q.pos : GaussianInt) : ℂ) = x + (q.pos : ℂ) + (p.pos : ℂ)
      rw [GaussianInt.toComplex_add]
      ring

theorem c₁_ne' : (c₁ : ℂ) ≠ 0 := fun h => c₁_ne (GaussianInt.toComplex_eq_zero.mp h)

theorem c₂_ne' : (c₂ : ℂ) ≠ 0 := fun h => c₂_ne (GaussianInt.toComplex_eq_zero.mp h)

theorem norm_c_eq : ‖(c₂ : ℂ)‖ = ‖(c₁ : ℂ)‖ := by
  have h : c₂.norm = c₁.norm := by decide
  rw [Complex.norm_def, Complex.norm_def, ← GaussianInt.intCast_real_norm,
    ← GaussianInt.intCast_real_norm, h]

/-- The complex number `(2 + i)/(2 - i)`. -/
noncomputable def ro : ℂ := (c₂ : ℂ) / (c₁ : ℂ)

theorem ro_ne : ro ≠ 0 := div_ne_zero c₂_ne' c₁_ne'

theorem norm_ro : ‖ro‖ = 1 := by
  rw [ro, norm_div, norm_c_eq, div_self (norm_ne_zero_iff.mpr c₁_ne')]

/-- The rotation by which the stable letter acts. -/
noncomputable def rot : ℂ ≃ᵢ ℂ where
  toFun x := ro * x
  invFun x := ro⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ ro_ne x
  right_inv x := mul_inv_cancel_left₀ ro_ne x
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (ro * x) (ro * y) = dist x y
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_ro, one_mul, dist_eq_norm]

/-- The action of the group on the plane. -/
noncomputable def actC : Γ →* (ℂ ≃ᵢ ℂ) :=
  HNNExtension.lift trP rot (by
    rintro ⟨_, q, rfl⟩
    rw [φ_apply]
    refine IsometryEquiv.ext fun x => ?_
    change ro * (x + ((c₁ * q.toAdd.1 : GaussianInt) : ℂ)) =
      ro * x + ((c₂ * q.toAdd.1 : GaussianInt) : ℂ)
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul, mul_add, ← mul_assoc, ro,
      div_mul_cancel₀ _ c₁_ne'])

theorem actC_of (p : P) (x : ℂ) : actC (of p) x = x + (p.pos : ℂ) :=
  congrArg (fun e : ℂ ≃ᵢ ℂ => e x) (HNNExtension.lift_of ..)

theorem actC_t (x : ℂ) : actC t x = ro * x :=
  congrArg (fun e : ℂ ≃ᵢ ℂ => e x) (HNNExtension.lift_t ..)

theorem actC_mul (g h : Γ) (x : ℂ) : actC (g * h) x = actC g (actC h x) := by
  rw [map_mul, IsometryEquiv.mul_apply]

theorem actC_one (x : ℂ) : actC 1 x = x := by
  rw [map_one]
  rfl

/-! ### The tree -/

noncomputable instance : TreeLike (Vertex φ) := ⟨fourPoint_vertex φ⟩

instance : Nonempty (Vertex φ) := ⟨vtx φ 1⟩

/-- The Bass-Serre tree. -/
abbrev T : Type := Hull (Vertex φ)

/-- The group acts on the vertices by left multiplication. -/
noncomputable def actV : Γ →* (Vertex φ ≃ᵢ Vertex φ) :=
  MonoidHom.mk' (fun g =>
    { toFun := fun h => vtx φ (g * h.val)
      invFun := fun h => vtx φ (g⁻¹ * h.val)
      left_inv := fun h => congrArg (vtx φ) (inv_mul_cancel_left g h.val)
      right_inv := fun h => congrArg (vtx φ) (mul_inv_cancel_left g h.val)
      isometry_toFun := Isometry.of_dist_eq fun h k => by
        change dist (vtx φ (g * h.val)) (vtx φ (g * k.val)) = dist (vtx φ h.val) (vtx φ k.val)
        rw [dist_vtx, dist_vtx, mul_inv_rev, mul_assoc, inv_mul_cancel_left] })
    fun g g' => IsometryEquiv.ext fun h => congrArg (vtx φ) (mul_assoc g g' h.val)

theorem actV_apply (g h : Γ) : actV g (vtx φ h) = vtx φ (g * h) := rfl

/-- The group acts on the tree. -/
noncomputable def actT : Γ →* (T ≃ᵢ T) := Hull.mapHom.comp actV

theorem actT_mul (g h : Γ) (F : T) : actT (g * h) F = actT g (actT h F) := by
  rw [map_mul, IsometryEquiv.mul_apply]

theorem actT_pt (g a b : Γ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist (vtx φ a) (vtx φ b)) :
    actT g (Hull.pt (vtx φ a) (vtx φ b) s) = Hull.pt (vtx φ (g * a)) (vtx φ (g * b)) s :=
  Hull.map_pt (actV g) (vtx φ a) (vtx φ b) h0 h1

theorem actT_ι (g a : Γ) : actT g (Hull.ι (vtx φ a)) = Hull.ι (vtx φ (g * a)) :=
  Hull.map_ι (actV g) (vtx φ a)

theorem dist_one_t : dist (vtx φ 1) (vtx φ t) = 1 := by
  rw [dist_vtx, inv_one, one_mul, tlen_t, Nat.cast_one]

/-- The point at distance `s` from the base vertex on the edge from `P` to `t P`. -/
noncomputable def edge (s : ℝ) : T := Hull.pt (vtx φ 1) (vtx φ t) s

theorem actT_edge (g : Γ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    actT g (edge s) = Hull.pt (vtx φ g) (vtx φ (g * t)) s := by
  have h := actT_pt g 1 t h0 (by rw [dist_one_t]; exact h1)
  rwa [mul_one] at h

/-- Every point of the tree is the image of a point of the base edge. -/
theorem exists_edge (F : T) : ∃ (g : Γ) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ F = actT g (edge s) := by
  -- first find an edge that contains the point
  have key : ∃ a b : Γ, tlen φ (a⁻¹ * b) = 1 ∧ F.f (vtx φ a) + F.f (vtx φ b) = 1 := by
    obtain ⟨⟨v⟩, ⟨w⟩, s, h0, h1, hF⟩ := F.exists_pt
    change F = Hull.pt (vtx φ v) (vtx φ w) s at hF
    change s ≤ dist (vtx φ v) (vtx φ w) at h1
    have hd := dist_vtx φ v w
    rcases Nat.eq_zero_or_pos (tlen φ (v⁻¹ * w)) with hn | hn
    · -- the point is a vertex
      rw [hd, hn, Nat.cast_zero] at h1
      have hs : s = 0 := le_antisymm h1 h0
      refine ⟨v, v * t, by rw [inv_mul_cancel_left, tlen_t], ?_⟩
      have e : F = Hull.ι (vtx φ v) := by
        rw [hF, hs]
        have hz : dist (vtx φ w) (vtx φ v) = 0 := by
          rw [dist_comm, hd, hn, Nat.cast_zero]
        refine Hull.ext ?_
        rw [Hull.ι, Hull.pt_f _ _ le_rfl dist_nonneg, Hull.pt_f _ _ le_rfl dist_nonneg]
        exact seg_congr (dist_self _) hz 0
      rw [e, Hull.ι_f, Hull.ι_f, dist_self, dist_vtx, inv_mul_cancel_left, tlen_t, Nat.cast_one,
        zero_add]
    · -- the point lies between two neighbours on the way from `v` to `w`
      obtain ⟨n, hnn⟩ : ∃ n : ℕ, tlen φ (v⁻¹ * w) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
      rw [hnn] at hd
      push_cast at hd
      obtain ⟨k, hk, k0, k1⟩ : ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ≤ s ∧ s ≤ k + 1 := by
        rcases le_total s (n : ℝ) with hsn | hsn
        · have hf := Nat.floor_le h0
          refine ⟨⌊s⌋₊, ?_, hf, (Nat.lt_floor_add_one s).le⟩
          exact_mod_cast hf.trans hsn
        · exact ⟨n, le_rfl, hsn, by linarith⟩
      obtain ⟨h₁, a1, a2⟩ := exists_between φ (n + 1) (v⁻¹ * w) hnn (k + 1) (by omega)
      obtain ⟨h₀, b1, b2⟩ := exists_between φ (k + 1) h₁ a1 k (by omega)
      -- the distances of the two neighbours to the ends
      have e1 : tlen φ (h₀⁻¹ * (v⁻¹ * w)) + k = n + 1 := by
        have t1 := tlen_mul_le φ (h₀⁻¹ * h₁) (h₁⁻¹ * (v⁻¹ * w))
        have t2 := tlen_mul_le φ h₀ (h₀⁻¹ * (v⁻¹ * w))
        rw [mul_assoc, mul_inv_cancel_left] at t1
        rw [mul_inv_cancel_left] at t2
        omega
      have pos : ∀ (h : Γ) (m : ℕ), tlen φ h = m → tlen φ (h⁻¹ * (v⁻¹ * w)) + m = n + 1 →
          F.f (vtx φ (v * h)) = |(m : ℝ) - s| := by
        intro h m hm hm'
        have d1 : dist (vtx φ (v * h)) (vtx φ v) = m := by
          rw [dist_comm, dist_vtx, inv_mul_cancel_left, hm]
        have d2 : dist (vtx φ (v * h)) (vtx φ w) = n + 1 - m := by
          rw [dist_vtx, mul_inv_rev, mul_assoc]
          have : ((tlen φ (h⁻¹ * (v⁻¹ * w)) + m : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg _ hm'
          push_cast at this
          linarith
        have e : Hull.ι (vtx φ (v * h)) = Hull.pt (vtx φ v) (vtx φ w) m := by
          have k := Hull.eq_pt (Hull.ι (vtx φ (v * h))) (vtx φ v) (vtx φ w) (by
            rw [Hull.ι_f, Hull.ι_f, d1, d2, hd]
            ring)
          rwa [Hull.ι_f, d1] at k
        have hmle : (m : ℝ) ≤ n + 1 := by
          have : m ≤ n + 1 := by omega
          exact_mod_cast this
        rw [← Hull.dist_ι, e, hF, Hull.dist_pt_pt _ _ (Nat.cast_nonneg m) (by rw [hd]; exact hmle)
          h0 h1]
      refine ⟨v * h₀, v * h₁, ?_, ?_⟩
      · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        omega
      · rw [pos h₀ k b1 e1, pos h₁ (k + 1) a1 a2, abs_of_nonpos (by linarith), abs_of_nonneg (by
          push_cast
          linarith)]
        push_cast
        ring
  obtain ⟨a, b, hab, hsum⟩ := key
  -- then turn it into the base edge
  have turn : ∀ a b g : Γ, tlen φ (a⁻¹ * b) = 1 → F.f (vtx φ a) + F.f (vtx φ b) = 1 →
      tlen φ (a⁻¹ * g) = 0 → tlen φ (b⁻¹ * (g * t)) = 0 →
      ∃ (g : Γ) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ F = actT g (edge s) := by
    intro a b g h1 h2 h3 h4
    have p1 : 0 ≤ F.f (vtx φ a) := by rw [← Hull.dist_ι]; exact dist_nonneg
    have p2 : 0 ≤ F.f (vtx φ b) := by rw [← Hull.dist_ι]; exact dist_nonneg
    have dab : dist (vtx φ a) (vtx φ b) = 1 := by rw [dist_vtx, h1, Nat.cast_one]
    have dg : dist (vtx φ g) (vtx φ (g * t)) = 1 := by
      rw [dist_vtx, inv_mul_cancel_left, tlen_t, Nat.cast_one]
    refine ⟨g, F.f (vtx φ a), p1, by linarith, ?_⟩
    rw [actT_edge g p1 (by linarith)]
    have e := Hull.eq_pt F (vtx φ a) (vtx φ b) (by rw [h2, dab])
    refine e.trans (Hull.ext ?_)
    rw [Hull.pt_f _ _ p1 (by rw [dab]; linarith), Hull.pt_f _ _ p1 (by rw [dg]; linarith)]
    refine seg_congr ?_ ?_ _
    · rw [dist_vtx, h3, Nat.cast_zero]
    · rw [dist_vtx, h4, Nat.cast_zero]
  obtain ⟨g', p, h1, h2⟩ := exists_last φ (n := 0) hab
  obtain ⟨q, rfl⟩ := exists_of_tlen_eq_zero φ h1
  rcases h2 with h2 | h2
  · refine turn a b (a * of q) hab hsum ?_ ?_
    · rw [inv_mul_cancel_left, tlen_of]
    · have hb : b = a * of q * t * of p := by
        rw [← mul_inv_cancel_left a b, h2]
        simp only [mul_assoc]
      have : b⁻¹ * (a * of q * t) = of p⁻¹ := by
        rw [hb, map_inv]
        group
      rw [this, tlen_of]
  · refine turn b a (a * of q * t⁻¹) ?_ (by rw [add_comm]; exact hsum) ?_ ?_
    · rw [← tlen_inv, mul_inv_rev, inv_inv]
      exact hab
    · have hb : b = a * of q * t⁻¹ * of p := by
        rw [← mul_inv_cancel_left a b, h2]
        simp only [mul_assoc]
      have : b⁻¹ * (a * of q * t⁻¹) = of p⁻¹ := by
        rw [hb, map_inv]
        group
      rw [this, tlen_of]
    · rw [inv_mul_cancel_right, inv_mul_cancel_left, tlen_of]

/-! ### The product -/

/-- The space on which the group acts. -/
abbrev Space : Type := WithLp 2 (T × ℂ)

/-- The product of two isometries. -/
noncomputable def prodIso (a : T ≃ᵢ T) (b : ℂ ≃ᵢ ℂ) : Space ≃ᵢ Space where
  toFun x := WithLp.toLp 2 (a x.fst, b x.snd)
  invFun x := WithLp.toLp 2 (a.symm x.fst, b.symm x.snd)
  left_inv x := by
    change WithLp.toLp 2 (a.symm (a x.fst), b.symm (b x.snd)) = x
    rw [a.symm_apply_apply, b.symm_apply_apply]
    rfl
  right_inv x := by
    change WithLp.toLp 2 (a (a.symm x.fst), b (b.symm x.snd)) = x
    rw [a.apply_symm_apply, b.apply_symm_apply]
    rfl
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [l2_dist_sq, l2_dist_sq x y]
    change dist (a x.fst) (a y.fst) ^ 2 + dist (b x.snd) (b y.snd) ^ 2 = _
    rw [a.dist_eq, b.dist_eq]

/-- The action of the group on the product. -/
noncomputable def act : Γ →* (Space ≃ᵢ Space) :=
  MonoidHom.mk' (fun g => prodIso (actT g) (actC g)) fun g h => IsometryEquiv.ext fun x => by
    change WithLp.toLp 2 (actT (g * h) x.fst, actC (g * h) x.snd) =
      WithLp.toLp 2 (actT g (actT h x.fst), actC g (actC h x.snd))
    rw [actT_mul, actC_mul]

theorem act_apply (g : Γ) (F : T) (x : ℂ) :
    act g (WithLp.toLp 2 (F, x)) = WithLp.toLp 2 (actT g F, actC g x) := rfl

/-- The base point. -/
noncomputable def base : Space := WithLp.toLp 2 (Hull.ι (vtx φ 1), 0)

theorem dist_base (g : Γ) : dist base (act g base) ^ 2 = (tlen φ g : ℝ) ^ 2 + ‖actC g 0‖ ^ 2 := by
  rw [l2_dist_sq]
  change dist (Hull.ι (vtx φ 1)) (actT g (Hull.ι (vtx φ 1))) ^ 2 + dist (0 : ℂ) (actC g 0) ^ 2 = _
  rw [actT_ι, Hull.dist_ι_ι, dist_vtx, inv_one, one_mul, mul_one, dist_zero_left]

theorem isCAT0_space : IsCAT0 Space :=
  isCAT0_of_stewart (isGeodesic_prod (Hull.isGeodesic _) (isGeodesic_of_normed ℂ))
    (stewart_prod (stewart_of_fourPoint (Hull.fourPoint _)) (stewart_of_inner ℂ))

/-! ### The action is proper -/

theorem finite_vertexGroup (R : ℝ) : {p : P | ‖(p.pos : ℂ)‖ ≤ R}.Finite := by
  have h := ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).prod
    (Set.finite_univ (α := ZMod 5))
  refine (h.image fun q : (ℤ × ℤ) × ZMod 5 => (⟨⟨q.1.1, q.1.2⟩, q.2⟩ : P)).subset ?_
  intro p hp
  have hp' : ‖(p.pos : ℂ)‖ ≤ R := hp
  have bound : ∀ k : ℤ, |(k : ℝ)| ≤ R → k ∈ Set.Icc (-⌈R⌉) ⌈R⌉ := by
    intro k hk
    have h1 := abs_le.mp (hk.trans (Int.le_ceil R))
    constructor
    · exact_mod_cast h1.1
    · exact_mod_cast h1.2
  have hre : |((p.pos.re : ℤ) : ℝ)| ≤ R := by
    have := (Complex.abs_re_le_norm (p.pos : ℂ)).trans hp'
    rwa [GaussianInt.toComplex_def₂] at this
  have him : |((p.pos.im : ℤ) : ℝ)| ≤ R := by
    have := (Complex.abs_im_le_norm (p.pos : ℂ)).trans hp'
    rwa [GaussianInt.toComplex_def₂] at this
  exact ⟨((p.pos.re, p.pos.im), p.cen), ⟨⟨bound _ hre, bound _ him⟩, Set.mem_univ _⟩, rfl⟩

/-- Representatives of the vertex group modulo the elements `(5 u, c)`. -/
def reps : Set P :=
  (fun q : ℤ × ℤ => (⟨⟨q.1, q.2⟩, 0⟩ : P)) '' (Set.Ico 0 5 ×ˢ Set.Ico 0 5)

theorem finite_reps : reps.Finite :=
  ((Set.finite_Ico 0 5).prod (Set.finite_Ico 0 5)).image _

theorem exists_rep (p : P) : ∃ s ∈ reps, ∃ (u : GaussianInt) (c : ZMod 5),
    p = s * ⟨c₁ * (c₂ * u), c⟩ := by
  refine ⟨⟨⟨p.pos.re % 5, p.pos.im % 5⟩, 0⟩, ⟨(p.pos.re % 5, p.pos.im % 5), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩,
    ⟨p.pos.re / 5, p.pos.im / 5⟩,
    p.cen - om ⟨p.pos.re % 5, p.pos.im % 5⟩ (c₁ * (c₂ * ⟨p.pos.re / 5, p.pos.im / 5⟩)), ?_⟩
  · exact Int.emod_nonneg _ (by norm_num)
  · exact Int.emod_lt_of_pos _ (by norm_num)
  · exact Int.emod_nonneg _ (by norm_num)
  · exact Int.emod_lt_of_pos _ (by norm_num)
  · refine P.ext ?_ ?_
    · rw [P.mul_pos', ← mul_assoc, c₁_mul_c₂]
      refine Zsqrtd.ext ?_ ?_
      · rw [Zsqrtd.re_add, Zsqrtd.re_mul]
        have := Int.emod_add_mul_ediv p.pos.re 5
        simp
        omega
      · rw [Zsqrtd.im_add, Zsqrtd.im_mul]
        have := Int.emod_add_mul_ediv p.pos.im 5
        simp
        omega
    · rw [P.mul_cen]
      ring

theorem actC_zero_t : actC t 0 = 0 := by rw [actC_t, mul_zero]

theorem actC_zero_t_inv : actC t⁻¹ 0 = 0 := by
  have h : actC t⁻¹ (actC t 0) = 0 := by rw [← actC_mul, inv_mul_cancel, actC_one]
  rwa [actC_zero_t] at h

theorem norm_actC {e : Γ} (he : actC e 0 = 0) (x : ℂ) : ‖actC e x‖ = ‖x‖ := by
  rw [← dist_zero_right, ← dist_zero_right x]
  conv_lhs => rw [← he]
  exact (actC e).dist_eq x 0

/-- Every element of length `n + 1` is a product of a representative, a letter `t` or `t⁻¹`, and an
element of length `n`. -/
theorem exists_first {g : Γ} {n : ℕ} (h : tlen φ g = n + 1) :
    ∃ s ∈ reps, ∃ e : Γ, (e = t ∨ e = t⁻¹) ∧ ∃ g' : Γ, tlen φ g' = n ∧ g = of s * e * g' := by
  rw [← tlen_inv] at h
  obtain ⟨k, p, hk, h2⟩ := exists_last φ h
  obtain ⟨s, hs, u, c, hp⟩ := exists_rep p⁻¹
  have hg : ∀ e : Γ, g⁻¹ = k * e * of p → g = of s * of ⟨c₁ * (c₂ * u), c⟩ * e⁻¹ * k⁻¹ := by
    intro e he
    rw [← map_mul, ← hp, map_inv, ← inv_inv g, he]
    group
  rcases h2 with h2 | h2
  · -- `g⁻¹ = k t p`
    refine ⟨s, hs, t⁻¹, Or.inr rfl, of ⟨c₂ * (c₂ * u), c⟩ * k⁻¹, ?_, ?_⟩
    · rw [tlen_of_mul, tlen_inv, hk]
    · rw [hg t h2, ← conj_t (c₂ * u) c]
      group
  · -- `g⁻¹ = k t⁻¹ p`
    refine ⟨s, hs, t, Or.inl rfl, of ⟨c₁ * (c₁ * u), c⟩ * k⁻¹, ?_, ?_⟩
    · rw [tlen_of_mul, tlen_inv, hk]
    · rw [hg t⁻¹ h2, show c₁ * (c₂ * u) = c₂ * (c₁ * u) by ring, ← conj_t (c₁ * u) c]
      group

theorem finite_ball (n : ℕ) : ∀ R : ℝ, {g : Γ | tlen φ g ≤ n ∧ ‖actC g 0‖ ≤ R}.Finite := by
  induction n with
  | zero =>
    intro R
    refine ((finite_vertexGroup R).image (of : P →* Γ)).subset ?_
    rintro g ⟨h1, h2⟩
    obtain ⟨p, rfl⟩ := exists_of_tlen_eq_zero φ (Nat.le_zero.mp h1)
    rw [actC_of, zero_add] at h2
    exact ⟨p, h2, rfl⟩
  | succ n ih =>
    intro R
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s ∈ reps, ‖(s.pos : ℂ)‖ ≤ C := by
      obtain ⟨C, hC⟩ := (finite_reps.image fun s : P => ‖(s.pos : ℂ)‖).bddAbove
      exact ⟨C, fun s hs => hC ⟨s, hs, rfl⟩⟩
    have hfin := ((finite_reps.prod (Set.toFinite ({t, t⁻¹} : Set Γ))).prod (ih (R + C))).image
      fun q : (P × Γ) × Γ => of q.1.1 * q.1.2 * q.2
    refine ((ih R).union hfin).subset ?_
    rintro g ⟨h1, h2⟩
    rcases Nat.lt_or_ge n (tlen φ g) with h | h
    · right
      obtain ⟨s, hs, e, he, g', h3, rfl⟩ := exists_first (n := n) (by omega : tlen φ g = n + 1)
      refine ⟨((s, e), g'), ⟨⟨hs, he⟩, h3.le, ?_⟩, rfl⟩
      have he0 : actC e 0 = 0 := by
        rcases he with rfl | rfl
        · exact actC_zero_t
        · exact actC_zero_t_inv
      rw [actC_mul, actC_mul, actC_of] at h2
      have h4 := norm_sub_le (actC e (actC g' 0) + (s.pos : ℂ)) (s.pos : ℂ)
      rw [add_sub_cancel_right, norm_actC he0] at h4
      exact h4.trans (add_le_add h2 (hC s hs))
    · exact Or.inl ⟨h, h2⟩

/-- Only finitely many elements move the base point by at most `R`. -/
theorem finite_displacement (R : ℝ) : {g : Γ | dist base (act g base) ≤ R}.Finite := by
  refine (finite_ball ⌈R⌉₊ R).subset ?_
  intro g hg
  have hg' : dist base (act g base) ≤ R := hg
  have h := dist_base g
  have h0 : 0 ≤ dist base (act g base) := dist_nonneg
  constructor
  · have h1 : (tlen φ g : ℝ) ≤ dist base (act g base) :=
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h0 two_ne_zero).mp (by
        rw [h]
        linarith [sq_nonneg ‖actC g 0‖])
    exact_mod_cast (h1.trans hg').trans (Nat.le_ceil R)
  · have h1 : ‖actC g 0‖ ≤ dist base (act g base) :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp (by
        rw [h]
        linarith [sq_nonneg (tlen φ g : ℝ)])
    exact h1.trans hg'

theorem act_proper (x : Space) :
    ∃ r > 0, {g : Γ | (act g '' ball x r ∩ ball x r).Nonempty}.Finite := by
  refine ⟨1, one_pos, (finite_displacement (dist base x + 1 + (1 + dist x base))).subset ?_⟩
  rintro g ⟨_, ⟨u, hu, rfl⟩, hy⟩
  have h1 : dist base (act g base) ≤ dist base x + dist x (act g u) + dist (act g u) (act g base) :=
    dist_triangle4 _ _ _ _
  rw [(act g).dist_eq] at h1
  have h2 : dist (act g u) x < 1 := hy
  have h3 : dist u x < 1 := hu
  have h4 := dist_triangle u x base
  rw [dist_comm] at h2
  change dist base (act g base) ≤ _
  linarith

/-! ### The action is cocompact -/

/-- A compact set whose translates cover the space. -/
noncomputable def compactPart : Set Space :=
  (fun q : ℝ × ℂ => (WithLp.toLp 2 (edge q.1, q.2) : Space)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ‖(c₂ : ℂ)‖)

theorem continuousOn_edge : ContinuousOn edge (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  have h : dist (edge a) (edge b) = |a - b| :=
    Hull.dist_pt_pt _ _ ha.1 (by rw [dist_one_t]; exact ha.2) hb.1 (by rw [dist_one_t]; exact hb.2)
  rw [h, ← Real.dist_eq]
  exact hab

theorem isCompact_compactPart : IsCompact compactPart := by
  refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
  refine (WithLp.prod_continuous_toLp 2 T ℂ).comp_continuousOn ?_
  have h1 : Set.MapsTo (Prod.fst : ℝ × ℂ → ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ‖(c₂ : ℂ)‖) (Set.Icc (0 : ℝ) 1) :=
    fun _ hq => (Set.mem_prod.mp hq).1
  have h2 : ContinuousOn (fun q : ℝ × ℂ => edge q.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ‖(c₂ : ℂ)‖) :=
    continuousOn_edge.comp continuousOn_fst h1
  exact h2.prodMk continuousOn_snd

/-- Every complex number is close to a multiple of `2 + i` in `ℤ[i]`. -/
theorem exists_lattice (x : ℂ) :
    ∃ v : GaussianInt, ‖x - ((c₂ * v : GaussianInt) : ℂ)‖ ≤ ‖(c₂ : ℂ)‖ := by
  refine ⟨⟨round (x / c₂).re, round (x / c₂).im⟩, ?_⟩
  have h1 : x - ((c₂ * ⟨round (x / c₂).re, round (x / c₂).im⟩ : GaussianInt) : ℂ) =
      (c₂ : ℂ) * (x / c₂ - ((⟨round (x / c₂).re, round (x / c₂).im⟩ : GaussianInt) : ℂ)) := by
    rw [GaussianInt.toComplex_mul, mul_sub, mul_div_cancel₀ _ c₂_ne']
  have h2 : ‖x / c₂ - ((⟨round (x / c₂).re, round (x / c₂).im⟩ : GaussianInt) : ℂ)‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
    have a := abs_sub_round (x / c₂).re
    have b := abs_sub_round (x / c₂).im
    linarith
  rw [h1, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h2

/-- The elements `((2 + i) v, 0)` fix the base edge. -/
theorem fix_edge (v : GaussianInt) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    actT (of ⟨c₂ * v, 0⟩) (edge s) = edge s := by
  rw [actT_edge _ h0 h1]
  have hd : dist (vtx φ (of ⟨c₂ * v, 0⟩)) (vtx φ (of ⟨c₂ * v, 0⟩ * t)) = 1 := by
    rw [dist_vtx, inv_mul_cancel_left, tlen_t, Nat.cast_one]
  refine Hull.ext ?_
  rw [Hull.pt_f _ _ h0 (by rw [hd]; exact h1), edge,
    Hull.pt_f _ _ h0 (by rw [dist_one_t]; exact h1)]
  refine seg_congr ?_ ?_ s
  · rw [dist_comm, dist_vtx, inv_one, one_mul, tlen_of, Nat.cast_zero]
  · have h : t⁻¹ * (of ⟨c₂ * v, 0⟩ * t) = (of ⟨c₁ * v, 0⟩ : Γ) := by
      rw [← conj_t v 0]
      group
    rw [dist_comm, dist_vtx, h, tlen_of, Nat.cast_zero]

theorem act_cocompact (x : Space) : ∃ g : Γ, ∃ y ∈ compactPart, act g y = x := by
  obtain ⟨F, w, rfl⟩ : ∃ (F : T) (w : ℂ), WithLp.toLp 2 (F, w) = x := ⟨x.fst, x.snd, rfl⟩
  obtain ⟨g, s, h0, h1, hF⟩ := exists_edge F
  obtain ⟨v, hv⟩ := exists_lattice (actC g⁻¹ w)
  refine ⟨g * of ⟨c₂ * v, 0⟩,
    WithLp.toLp 2 (edge s, actC g⁻¹ w - ((c₂ * v : GaussianInt) : ℂ)),
    ⟨(s, actC g⁻¹ w - ((c₂ * v : GaussianInt) : ℂ)), ⟨⟨h0, h1⟩, ?_⟩, rfl⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    exact hv
  · rw [act_apply, actT_mul, fix_edge v h0 h1, ← hF, actC_mul, actC_of]
    change WithLp.toLp 2 (F, actC g (actC g⁻¹ w - ((c₂ * v : GaussianInt) : ℂ) +
      ((c₂ * v : GaussianInt) : ℂ))) = _
    rw [sub_add_cancel, ← actC_mul, mul_inv_cancel, actC_one]

/-- `Γ` is a CAT(0) group. -/
theorem isCAT0Group : IsCAT0Group Γ :=
  ⟨Space, (inferInstance : MetricSpace Space), act, ⟨base⟩, isCAT0_space, act_proper,
    compactPart, isCompact_compactPart,
    act_cocompact⟩

/-! ### Completeness and torsion -/

noncomputable instance : ProperSpace Space where
  isCompact_closedBall x R := by
    obtain ⟨C, hC⟩ := isCompact_compactPart.isBounded.subset_closedBall base
    have hfin := finite_displacement (dist base x + R + C)
    have hK : IsCompact (⋃ g ∈ {g : Γ | dist base (act g base) ≤ dist base x + R + C},
        act g '' compactPart) :=
      hfin.isCompact_biUnion fun g _ => isCompact_compactPart.image (act g).continuous
    refine hK.of_isClosed_subset isClosed_closedBall ?_
    intro y hy
    obtain ⟨g, k, hk, rfl⟩ := act_cocompact y
    refine Set.mem_iUnion₂.mpr ⟨g, ?_, k, hk, rfl⟩
    have h1 : dist base (act g base) ≤
        dist base x + dist x (act g k) + dist (act g k) (act g base) := dist_triangle4 _ _ _ _
    rw [(act g).dist_eq] at h1
    have h2 : dist (act g k) x ≤ R := hy
    have h3 : dist k base ≤ C := hC hk
    rw [dist_comm] at h2
    change dist base (act g base) ≤ _
    linarith

/-- Every element of finite order lies in the central subgroup `Z`. -/
theorem mem_Z_of_isOfFinOrder {g : Γ} (hg : IsOfFinOrder g) : g ∈ Z := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have : Nonempty Space := ⟨base⟩
  obtain ⟨x, hx⟩ := isCAT0_space.exists_fixed (act g) n hn (by rw [← map_pow, hgn, map_one])
  have hF : actT g x.fst = x.fst := congrArg (fun y : Space => y.fst) hx
  obtain ⟨h, s, h0, h1, hs⟩ := exists_edge x.fst
  rw [hs] at hF
  -- the conjugate `h⁻¹ g h` fixes a point of the base edge
  have hfix : actT (h⁻¹ * g * h) (edge s) = edge s := by
    rw [mul_assoc, actT_mul, actT_mul, hF, ← actT_mul, inv_mul_cancel, map_one]
    rfl
  have hof : ∀ k : Γ, IsOfFinOrder (k⁻¹ * g * k) := by
    intro k
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    have := conj_pow (i := n) (a := k⁻¹) (b := g)
    rw [inv_inv] at this
    rw [this, hgn, mul_one, inv_mul_cancel]
  -- so it moves both ends of the edge by at most twice their distance to that point
  have move : ∀ a : Γ, (tlen φ (a⁻¹ * (h⁻¹ * g * h * a)) : ℝ) ≤ 2 * (edge s).f (vtx φ a) := by
    intro a
    have k1 : (edge s).f (vtx φ (h⁻¹ * g * h * a)) = (edge s).f (vtx φ a) := by
      rw [← Hull.dist_ι, ← Hull.dist_ι, ← actT_ι]
      conv_lhs => rw [← hfix]
      exact (actT (h⁻¹ * g * h)).dist_eq _ _
    have k2 := (edge s).dist_le_add (vtx φ a) (vtx φ (h⁻¹ * g * h * a))
    rw [k1, dist_vtx] at k2
    linarith
  have hd := dist_one_t
  have f1 : (edge s).f (vtx φ 1) = s := by
    rw [edge, Hull.pt_f _ _ h0 (by rw [hd]; exact h1), seg_left _ _ h0]
  have f2 : (edge s).f (vtx φ t) = 1 - s := by
    rw [edge, Hull.pt_f _ _ h0 (by rw [hd]; exact h1), seg_right _ _ (by rw [hd]; exact h1), hd]
  have zero_case : ∀ k : Γ, (tlen φ (k⁻¹ * g * k) : ℝ) ≤ 1 → g ∈ Z := by
    intro k hk
    have hk' : tlen φ (k⁻¹ * g * k) ≤ 1 := by exact_mod_cast hk
    obtain ⟨p, hp⟩ := exists_of_tlen_eq_zero φ (tlen_eq_zero_of_le_one φ (hof k) hk')
    refine conj_mem_Z (g := k) ?_
    rw [hp]
    refine of_mem_Z_of_isOfFinOrder ?_
    obtain ⟨m, hm, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp (hof k)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, of_injective φ ?_⟩
    rw [map_pow, ← hp, hpm, map_one]
  rcases le_total s (1 / 2) with hs2 | hs2
  · have k := move 1
    rw [f1, inv_one, one_mul, mul_one] at k
    exact zero_case h (by linarith)
  · have k := move t
    rw [f2] at k
    refine zero_case (h * t) ?_
    have e : (h * t)⁻¹ * g * (h * t) = t⁻¹ * (h⁻¹ * g * h * t) := by group
    rw [e]
    linarith

end HaglundCat0Group

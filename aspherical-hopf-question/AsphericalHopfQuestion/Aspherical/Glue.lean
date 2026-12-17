/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WallStatement

/-!
# Van Kampen without base points

Transports on the sets of an open cover that agree on overlaps come from exactly one transport on
the whole space (`gluesOverCover`).

The idea is a *potential*: for a map `γ` of the interval into `X`, a function `h` from the interval
to `G` such that `h b = h a * T_i(γ from a to b)` as soon as `γ` stays in `U i` between `a` and `b`.
Two potentials differ by a constant, because their quotient is locally constant.  A potential exists,
because the interval is cut into finitely many short pieces.  So `h(0)⁻¹ h(1)` depends on `γ` only:
this is the glued transport.  It is multiplicative, because a potential of `γ` restricts to one of
every part of `γ`.  It is invariant under homotopies, because a square is cut into small squares, and
squares whose two halves of the boundary have the same transport can be put together.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

/-! ## Parts of a map of the interval -/

section Parts

variable {X : Type*} [TopologicalSpace X]

/-- The part of `γ` between the parameters `a` and `b`, run through in time one. -/
def seg (γ : C(I, X)) (a b : I) : C(I, X) :=
  γ.comp ⟨Icc.convexComb a b, Icc.continuous_convexComb a b⟩

theorem seg_apply (γ : C(I, X)) (a b t : I) : seg γ a b t = γ (Icc.convexComb a b t) := rfl

theorem seg_zero_one (γ : C(I, X)) : seg γ 0 1 = γ := by
  ext t
  rw [seg_apply, Icc.convexComb_zero_one]

theorem convexComb_convexComb (a b s t u : I) :
    Icc.convexComb a b (Icc.convexComb s t u) =
      Icc.convexComb (Icc.convexComb a b s) (Icc.convexComb a b t) u := by
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

theorem seg_seg (γ : C(I, X)) (a b s t : I) :
    seg (seg γ a b) s t = seg γ (Icc.convexComb a b s) (Icc.convexComb a b t) := by
  ext u
  exact congrArg (⇑γ) (convexComb_convexComb a b s t u)

theorem convexComb_mono {a b : I} (h : a ≤ b) {s t : I} (hst : s ≤ t) :
    Icc.convexComb a b s ≤ Icc.convexComb a b t := by
  have h1 : (a : ℝ) ≤ (b : ℝ) := h
  have h2 : (s : ℝ) ≤ (t : ℝ) := hst
  have h3 : ((Icc.convexComb a b s : I) : ℝ) ≤ ((Icc.convexComb a b t : I) : ℝ) := by
    rw [Icc.coe_convexComb, Icc.coe_convexComb]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  exact h3

theorem seg_mem {γ : C(I, X)} {S : Set X} {a b : I} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → γ t ∈ S) (t : I) : seg γ a b t ∈ S :=
  h _ (Icc.le_convexComb hab t) (Icc.convexComb_le hab t)

/-- The path along a map of the interval. -/
def asPath (γ : C(I, X)) : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩

/-- The horizontal line at height `t` in a square. -/
def row (K : C(I × I, X)) (t : I) : C(I, X) := K.comp ⟨fun s ↦ (s, t), by fun_prop⟩

/-- The vertical line at `s` in a square. -/
def col (K : C(I × I, X)) (s : I) : C(I, X) := K.comp ⟨fun t ↦ (s, t), by fun_prop⟩

/-- The rectangle `[a, b] × [c, d]` in a square, stretched to a square. -/
def rect (K : C(I × I, X)) (a b c d : I) : C(I × I, X) :=
  K.comp ⟨fun z ↦ (Icc.convexComb a b z.1, Icc.convexComb c d z.2),
    ((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
      ((Icc.continuous_convexComb c d).comp continuous_snd)⟩

theorem row_rect_zero (K : C(I × I, X)) (a b c d : I) :
    row (rect K a b c d) 0 = seg (row K c) a b :=
  ContinuousMap.ext fun s ↦
    congrArg (fun z ↦ K (Icc.convexComb a b s, z)) (Icc.convexComb_zero c d)

theorem row_rect_one (K : C(I × I, X)) (a b c d : I) :
    row (rect K a b c d) 1 = seg (row K d) a b :=
  ContinuousMap.ext fun s ↦
    congrArg (fun z ↦ K (Icc.convexComb a b s, z)) (Icc.convexComb_one c d)

theorem col_rect_zero (K : C(I × I, X)) (a b c d : I) :
    col (rect K a b c d) 0 = seg (col K a) c d :=
  ContinuousMap.ext fun s ↦
    congrArg (fun z ↦ K (z, Icc.convexComb c d s)) (Icc.convexComb_zero a b)

theorem col_rect_one (K : C(I × I, X)) (a b c d : I) :
    col (rect K a b c d) 1 = seg (col K b) c d :=
  ContinuousMap.ext fun s ↦
    congrArg (fun z ↦ K (z, Icc.convexComb c d s)) (Icc.convexComb_one a b)

/-- Two paths in the square with the same ends are homotopic. -/
theorem homotopic_square {x y : I × I} (p q : Path x y) : p.Homotopic q := by
  have e : ∀ t ∈ ({0, 1} : Set I), q t = p t := by
    intro t ht
    rcases ht with rfl | rfl
    · exact q.source.trans p.source.symm
    · exact q.target.trans p.target.symm
  have hp : Continuous fun z : I × I ↦ p z.2 := p.continuous.comp continuous_snd
  have hq : Continuous fun z : I × I ↦ q z.2 := q.continuous.comp continuous_snd
  exact ⟨{
    toFun := fun z ↦
      (Icc.convexComb (p z.2).1 (q z.2).1 z.1, Icc.convexComb (p z.2).2 (q z.2).2 z.1)
    continuous_toFun :=
      (Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp hp).prodMk ((continuous_fst.comp hq).prodMk continuous_fst))).prodMk
      (Icc.continuous_convexComb_prod.comp
        ((continuous_snd.comp hp).prodMk ((continuous_snd.comp hq).prodMk continuous_fst)))
    map_zero_left := fun t ↦ Prod.ext (Icc.convexComb_zero _ _) (Icc.convexComb_zero _ _)
    map_one_left := fun t ↦ Prod.ext (Icc.convexComb_one _ _) (Icc.convexComb_one _ _)
    prop' := fun s t ht ↦ Prod.ext
      ((congrArg (fun z : I × I ↦ Icc.convexComb (p t).1 z.1 s) (e t ht)).trans
        (Icc.convexComb_eq _ _))
      ((congrArg (fun z : I × I ↦ Icc.convexComb (p t).2 z.2 s) (e t ht)).trans
        (Icc.convexComb_eq _ _)) }⟩

/-- The middle of the interval. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem seg_trans_left {x y z : X} (p : Path x y) (q : Path y z) :
    seg (p.trans q).toContinuousMap 0 half = p.toContinuousMap := by
  ext s
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((half : I) : ℝ) = 1 / 2 := rfl
  have hs : (s : ℝ) ≤ 1 := s.2.2
  have hv : ((Icc.convexComb 0 half s : I) : ℝ) = (s : ℝ) / 2 := by
    rw [Icc.coe_convexComb, h0, h1]
    ring
  have hle : (s : ℝ) / 2 ≤ 1 / 2 := by linarith
  have h2 : 2 * ((s : ℝ) / 2) = s := by ring
  change (p.trans q) (Icc.convexComb 0 half s) = p s
  rw [← Path.extend_extends' (p.trans q) (Icc.convexComb 0 half s), ← Path.extend_extends' p s,
    hv, Path.extend_trans_of_le_half p q hle, h2]

theorem seg_trans_right {x y z : X} (p : Path x y) (q : Path y z) :
    seg (p.trans q).toContinuousMap half 1 = q.toContinuousMap := by
  ext s
  have h0 : ((1 : I) : ℝ) = 1 := rfl
  have h1 : ((half : I) : ℝ) = 1 / 2 := rfl
  have hs : 0 ≤ (s : ℝ) := s.2.1
  have hv : ((Icc.convexComb half 1 s : I) : ℝ) = (1 + (s : ℝ)) / 2 := by
    rw [Icc.coe_convexComb, h0, h1]
    ring
  have hle : 1 / 2 ≤ (1 + (s : ℝ)) / 2 := by linarith
  have h2 : 2 * ((1 + (s : ℝ)) / 2) - 1 = s := by ring
  change (p.trans q) (Icc.convexComb half 1 s) = q s
  rw [← Path.extend_extends' (p.trans q) (Icc.convexComb half 1 s), ← Path.extend_extends' q s,
    hv, Path.extend_trans_of_half_le p q hle, h2]

/-- A map into `X` with values in `S`, as a map into the subspace `S`. -/
def into {Y : Type*} [TopologicalSpace Y] {S : Set X} (γ : C(Y, X)) (h : ∀ t, γ t ∈ S) : C(Y, S) :=
  ⟨fun t ↦ ⟨γ t, h t⟩, γ.continuous.subtype_mk h⟩

end Parts

/-! ## A transport on maps of the interval -/

namespace Transport

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem ext_hol {T T' : Transport X G}
    (h : ∀ (x y : X) (p : Path x y), T.hol p = T'.hol p) : T = T' := by
  apply Transport.ext
  funext x y p
  exact h x y p

/-- The transport along a map of the interval. -/
def ev (T : Transport X G) (γ : C(I, X)) : G := T.hol (asPath γ)

theorem hol_eq_ev (T : Transport X G) {x y : X} (p : Path x y) :
    T.hol p = T.ev p.toContinuousMap := by
  obtain ⟨γ, h0, h1⟩ := p
  subst h0
  subst h1
  rfl

theorem ev_comap (T : Transport X G) (f : C(Y, X)) (γ : C(I, Y)) :
    (T.comap f).ev γ = T.ev (f.comp γ) :=
  T.hol_eq_ev ((asPath γ).map f.continuous)

theorem ev_seg_mul (T : Transport X G) (γ : C(I, X)) (a b c : I) :
    T.ev (seg γ a b) * T.ev (seg γ b c) = T.ev (seg γ a c) := by
  have h : ∀ s t : I, T.hol ((asPath γ).subpath s t) = T.ev (seg γ s t) :=
    fun s t ↦ T.hol_eq_ev ((asPath γ).subpath s t)
  rw [← h a b, ← h b c, ← h a c, ← T.hol_trans]
  exact T.hol_congr ⟨Path.Homotopy.subpathTransSubpath (asPath γ) a b c⟩

theorem hol_refl (T : Transport X G) (x : X) : T.hol (Path.refl x) = 1 := by
  have h := T.hol_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- **Around a square.**  The two ways along the boundary of a square have the same transport. -/
theorem square (T : Transport X G) (K : C(I × I, X)) :
    T.ev (row K 0) * T.ev (col K 1) = T.ev (col K 0) * T.ev (row K 1) := by
  have hr : ∀ t, T.ev (row K t) = (T.comap K).hol
      (⟨⟨fun s ↦ (s, t), by fun_prop⟩, rfl, rfl⟩ : Path ((0 : I), t) ((1 : I), t)) :=
    fun t ↦ (T.ev_comap K ⟨fun s ↦ (s, t), by fun_prop⟩).symm
  have hc : ∀ s, T.ev (col K s) = (T.comap K).hol
      (⟨⟨fun t ↦ (s, t), by fun_prop⟩, rfl, rfl⟩ : Path (s, (0 : I)) (s, (1 : I))) :=
    fun s ↦ (T.ev_comap K ⟨fun t ↦ (s, t), by fun_prop⟩).symm
  rw [hr 0, hc 1, hc 0, hr 1, ← (T.comap K).hol_trans, ← (T.comap K).hol_trans]
  exact (T.comap K).hol_congr (homotopic_square _ _)

end Transport

/-! ## Values for short maps, and potentials -/

/-- Values for the maps of the interval that stay in one set of an open cover, with the properties
that are needed to glue them. -/
structure LocalTransport (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] {ι : Type*}
    (U : ι → Set X) where
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  val : ι → C(I, X) → G
  compat : ∀ i j γ, (∀ t, γ t ∈ U i) → (∀ t, γ t ∈ U j) → val i γ = val j γ
  seg_mul : ∀ i γ a b c, a ≤ b → b ≤ c → (∀ t, a ≤ t → t ≤ c → γ t ∈ U i) →
    val i (seg γ a b) * val i (seg γ b c) = val i (seg γ a c)
  square : ∀ i (K : C(I × I, X)), (∀ z, K z ∈ U i) →
    val i (row K 0) * val i (col K 1) = val i (col K 0) * val i (row K 1)

namespace LocalTransport

variable {X G ι : Type*} [TopologicalSpace X] [Group G] {U : ι → Set X} (L : LocalTransport X G U)

theorem val_self {i : ι} (γ : C(I, X)) {a : I} (h : γ a ∈ U i) : L.val i (seg γ a a) = 1 := by
  have h' := L.seg_mul i γ a a a le_rfl le_rfl (fun t h1 h2 ↦ by rwa [le_antisymm h2 h1])
  exact mul_left_cancel (h'.trans (mul_one _).symm)

/-- A function on the interval whose changes are the values of the short parts of `γ`. -/
def IsPotential (γ : C(I, X)) (h : I → G) : Prop :=
  ∀ i a b, a ≤ b → (∀ t, a ≤ t → t ≤ b → γ t ∈ U i) → h b = h a * L.val i (seg γ a b)

variable {L}

theorem IsPotential.restrict {γ : C(I, X)} {h : I → G} (H : L.IsPotential γ h) {a b : I}
    (hab : a ≤ b) : L.IsPotential (seg γ a b) (fun t ↦ h (Icc.convexComb a b t)) := by
  intro i s t hst hU
  change h (Icc.convexComb a b t) =
    h (Icc.convexComb a b s) * L.val i (seg (seg γ a b) s t)
  rw [seg_seg]
  refine H i _ _ (convexComb_mono hab hst) fun u h1 h2 ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : I,
      u = Icc.convexComb (Icc.convexComb a b s) (Icc.convexComb a b t) r :=
    ⟨_, Icc.eq_convexComb h1 h2⟩
  rw [hr, ← convexComb_convexComb]
  exact hU _ (Icc.le_convexComb hst r) (Icc.convexComb_le hst r)

/-- Two potentials of the same map have the same changes. -/
theorem IsPotential.unique {γ : C(I, X)} {h h' : I → G} (H : L.IsPotential γ h)
    (H' : L.IsPotential γ h') (a b : I) : (h a)⁻¹ * h b = (h' a)⁻¹ * h' b := by
  have hd : IsLocallyConstant fun t ↦ h' t * (h t)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    obtain ⟨i, hi⟩ := L.covers (γ x)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((L.isOpen i).preimage γ.continuous) x hi
    have near : ∀ t : I, -ε < (t : ℝ) - x → (t : ℝ) - x < ε → γ t ∈ U i := by
      intro t h1 h2
      have ht : t ∈ Metric.ball x ε := by
        change dist (t : ℝ) (x : ℝ) < ε
        rw [Real.dist_eq, abs_lt]
        exact ⟨h1, h2⟩
      exact hball ht
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hε) fun y hy ↦ ?_
    change dist (y : ℝ) (x : ℝ) < ε at hy
    rw [Real.dist_eq, abs_lt] at hy
    obtain ⟨hy1, hy2⟩ := hy
    change h' y * (h y)⁻¹ = h' x * (h x)⁻¹
    rcases le_total x y with hxy | hxy
    · have hs : ∀ t, x ≤ t → t ≤ y → γ t ∈ U i := by
        intro t h1 h2
        have h1' : (x : ℝ) ≤ (t : ℝ) := h1
        have h2' : (t : ℝ) ≤ (y : ℝ) := h2
        exact near t (by linarith) (by linarith)
      rw [H i x y hxy hs, H' i x y hxy hs]
      group
    · have hs : ∀ t, y ≤ t → t ≤ x → γ t ∈ U i := by
        intro t h1 h2
        have h1' : (y : ℝ) ≤ (t : ℝ) := h1
        have h2' : (t : ℝ) ≤ (x : ℝ) := h2
        exact near t (by linarith) (by linarith)
      rw [H i y x hxy hs, H' i y x hxy hs]
      group
  have e : h' a * (h a)⁻¹ = h' b * (h b)⁻¹ := hd.apply_eq_of_preconnectedSpace a b
  have e' : h' b = h' a * (h a)⁻¹ * h b := by
    rw [e]
    group
  rw [e']
  group

variable (L)

/-- Every map of the interval has a potential. -/
theorem exists_isPotential (γ : C(I, X)) : ∃ h : I → G, L.IsPotential γ h := by
  classical
  obtain ⟨t, t0, -, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i ↦ γ ⁻¹' U i) (fun i ↦ (L.isOpen i).preimage γ.continuous)
    (fun s _ ↦ mem_iUnion.2 (L.covers (γ s)))
  have key : ∀ n, ∃ h : I → G, ∀ i a b, a ≤ b → b ≤ t n →
      (∀ s, a ≤ s → s ≤ b → γ s ∈ U i) → h b = h a * L.val i (seg γ a b) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ 1, fun i a b hab hb hs ↦ ?_⟩
      have hba : b = a := le_antisymm ((hb.trans t0.le).trans unitInterval.nonneg') hab
      change (1 : G) = 1 * L.val i (seg γ a b)
      rw [hba, L.val_self γ (hs a le_rfl hab), mul_one]
    | succ n ih =>
      obtain ⟨h, H⟩ := ih
      obtain ⟨j, hj⟩ := ht n
      have hj' : ∀ s, t n ≤ s → s ≤ t (n + 1) → γ s ∈ U j :=
        fun s h1 h2 ↦ hj (show s ∈ Icc (t n) (t (n + 1)) from ⟨h1, h2⟩)
      refine ⟨fun s ↦ if s ≤ t n then h s else h (t n) * L.val j (seg γ (t n) s),
        fun i a b hab hb hs ↦ ?_⟩
      by_cases hbc : b ≤ t n
      · simp only [if_pos hbc, if_pos (hab.trans hbc)]
        exact H i a b hab hbc hs
      · have hcb : t n ≤ b := (not_le.1 hbc).le
        by_cases hac : a ≤ t n
        · simp only [if_neg hbc, if_pos hac]
          have e1 : L.val j (seg γ (t n) b) = L.val i (seg γ (t n) b) :=
            L.compat j i _ (seg_mem hcb fun s h1 h2 ↦ hj' s h1 (h2.trans hb))
              (seg_mem hcb fun s h1 h2 ↦ hs s (hac.trans h1) h2)
          have e2 : h (t n) = h a * L.val i (seg γ a (t n)) :=
            H i a (t n) hac le_rfl fun s h1 h2 ↦ hs s h1 (h2.trans hcb)
          rw [e1, e2, mul_assoc, L.seg_mul i γ a (t n) b hac hcb hs]
        · have hca : t n ≤ a := (not_le.1 hac).le
          simp only [if_neg hbc, if_neg hac]
          have e1 : L.val i (seg γ a b) = L.val j (seg γ a b) :=
            L.compat i j _ (seg_mem hab hs)
              (seg_mem hab fun s h1 h2 ↦ hj' s (hca.trans h1) (h2.trans hb))
          have e2 := L.seg_mul j γ (t n) a b hca hab fun s h1 h2 ↦ hj' s h1 (h2.trans hb)
          rw [e1, mul_assoc, e2]
  obtain ⟨h, H⟩ := key N
  refine ⟨h, fun i a b hab hs ↦ H i a b hab ?_ hs⟩
  rw [hN N le_rfl]
  exact unitInterval.le_one'

/-- The change of a potential from the beginning to the end. -/
noncomputable def hol (γ : C(I, X)) : G :=
  ((L.exists_isPotential γ).choose 0)⁻¹ * (L.exists_isPotential γ).choose 1

variable {L}

theorem IsPotential.hol_eq {γ : C(I, X)} {h : I → G} (H : L.IsPotential γ h) :
    L.hol γ = (h 0)⁻¹ * h 1 :=
  IsPotential.unique (L.exists_isPotential γ).choose_spec H 0 1

theorem IsPotential.hol_seg {γ : C(I, X)} {h : I → G} (H : L.IsPotential γ h) {a b : I}
    (hab : a ≤ b) : L.hol (seg γ a b) = (h a)⁻¹ * h b := by
  have e := (H.domRestrict hab).hol_eq
  simpa only [Icc.convexComb_zero, Icc.convexComb_one] using e

variable (L)

theorem hol_eq_val {i : ι} {γ : C(I, X)} (hγ : ∀ t, γ t ∈ U i) : L.hol γ = L.val i γ := by
  obtain ⟨h, H⟩ := L.exists_isPotential γ
  have e : h 1 = h 0 * L.val i (seg γ 0 1) := H i 0 1 unitInterval.nonneg' fun t _ _ ↦ hγ t
  rw [H.hol_eq, e, seg_zero_one, inv_mul_cancel_left]

theorem hol_seg_mul (γ : C(I, X)) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    L.hol (seg γ a b) * L.hol (seg γ b c) = L.hol (seg γ a c) := by
  obtain ⟨h, H⟩ := L.exists_isPotential γ
  rw [H.hol_seg hab, H.hol_seg hbc, H.hol_seg (hab.trans hbc)]
  group

theorem hol_seg_self (γ : C(I, X)) (a : I) : L.hol (seg γ a a) = 1 := by
  obtain ⟨h, H⟩ := L.exists_isPotential γ
  rw [H.hol_seg le_rfl, inv_mul_cancel]

theorem hol_const (x : X) : L.hol (ContinuousMap.const I x) = 1 :=
  L.hol_seg_self (ContinuousMap.const I x) 0

/-! ## Squares -/

/-- The two ways around the rectangle with corners `(a, c)` and `(b, d)` have the same value. -/
def Sq (K : C(I × I, X)) (a b c d : I) : Prop :=
  L.hol (seg (row K c) a b) * L.hol (seg (col K b) c d) =
    L.hol (seg (col K a) c d) * L.hol (seg (row K d) a b)

/-- Around a small square. -/
theorem hol_square_of_small {i : ι} {K : C(I × I, X)} (h : ∀ z, K z ∈ U i) :
    L.hol (row K 0) * L.hol (col K 1) = L.hol (col K 0) * L.hol (row K 1) := by
  rw [L.hol_eq_val (i := i) (γ := row K 0) (fun t ↦ h (t, 0)),
    L.hol_eq_val (i := i) (γ := col K 1) (fun t ↦ h (1, t)),
    L.hol_eq_val (i := i) (γ := col K 0) (fun t ↦ h (0, t)),
    L.hol_eq_val (i := i) (γ := row K 1) (fun t ↦ h (t, 1))]
  exact L.square i K h

variable {L}

/-- Around a small rectangle. -/
theorem sq_small {i : ι} {K : C(I × I, X)} {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s t, a ≤ s → s ≤ b → c ≤ t → t ≤ d → K (s, t) ∈ U i) : L.Sq K a b c d := by
  have hK : ∀ z, rect K a b c d z ∈ U i := by
    intro z
    change K (Icc.convexComb a b z.1, Icc.convexComb c d z.2) ∈ U i
    exact h _ _ (Icc.le_convexComb hab z.1) (Icc.convexComb_le hab z.1)
      (Icc.le_convexComb hcd z.2) (Icc.convexComb_le hcd z.2)
  have e := L.hol_square_of_small hK
  rw [row_rect_zero, row_rect_one, col_rect_zero, col_rect_one] at e
  exact e

/-- Two rectangles side by side. -/
theorem Sq.beside {K : C(I × I, X)} {a b e c d : I} (hab : a ≤ b) (hbe : b ≤ e)
    (h1 : L.Sq K a b c d) (h2 : L.Sq K b e c d) : L.Sq K a e c d := by
  unfold Sq at h1 h2 ⊢
  rw [← L.hol_seg_mul (row K c) hab hbe, mul_assoc, h2, ← mul_assoc, h1, mul_assoc,
    L.hol_seg_mul (row K d) hab hbe]

/-- Two rectangles on top of each other. -/
theorem Sq.above {K : C(I × I, X)} {a b c d e : I} (hcd : c ≤ d) (hde : d ≤ e)
    (h1 : L.Sq K a b c d) (h2 : L.Sq K a b d e) : L.Sq K a b c e := by
  unfold Sq at h1 h2 ⊢
  rw [← L.hol_seg_mul (col K b) hcd hde, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc,
    L.hol_seg_mul (col K a) hcd hde]

variable (L)

/-- **Around a square**, for the glued values. -/
theorem hol_square (K : C(I × I, X)) :
    L.hol (row K 0) * L.hol (col K 1) = L.hol (col K 0) * L.hol (row K 1) := by
  obtain ⟨t, t0, tm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i ↦ K ⁻¹' U i) (fun i ↦ (L.isOpen i).preimage K.continuous)
    (fun z _ ↦ mem_iUnion.2 (L.covers (K z)))
  have strip : ∀ n m, L.Sq K (t n) (t (n + 1)) 0 (t m) := by
    intro n m
    induction m with
    | zero =>
      rw [t0]
      unfold Sq
      rw [L.hol_seg_self (col K (t (n + 1))) 0, L.hol_seg_self (col K (t n)) 0, mul_one, one_mul]
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht n m
      have small : L.Sq K (t n) (t (n + 1)) (t m) (t (m + 1)) :=
        sq_small (i := i) (tm n.le_succ) (tm m.le_succ) fun s u h1 h2 h3 h4 ↦
          hi (Set.mk_mem_prod (show s ∈ Icc (t n) (t (n + 1)) from ⟨h1, h2⟩)
            (show u ∈ Icc (t m) (t (m + 1)) from ⟨h3, h4⟩))
      exact Sq.above unitInterval.nonneg' (tm m.le_succ) ih small
  have all : ∀ n, L.Sq K 0 (t n) 0 (t N) := by
    intro n
    induction n with
    | zero =>
      rw [t0]
      unfold Sq
      rw [L.hol_seg_self (row K 0) 0, L.hol_seg_self (row K (t N)) 0, mul_one, one_mul]
    | succ n ih => exact Sq.beside unitInterval.nonneg' (tm n.le_succ) ih (strip n N)
  have e := all N
  rw [hN N le_rfl] at e
  unfold Sq at e
  rwa [seg_zero_one, seg_zero_one, seg_zero_one, seg_zero_one] at e

/-! ## The glued transport -/

/-- The glued transport. -/
noncomputable def glue : Transport X G where
  hol p := L.hol p.toContinuousMap
  hol_trans p q := by
    have e := L.hol_seg_mul (p.trans q).toContinuousMap (a := 0) (b := half) (c := 1)
      unitInterval.nonneg' unitInterval.le_one'
    rw [seg_trans_left, seg_trans_right, seg_zero_one] at e
    exact e.symm
  hol_congr := by
    rintro x y p q ⟨F⟩
    have r0 : row F.toHomotopy.toContinuousMap 0 = ContinuousMap.const I x :=
      ContinuousMap.ext fun s ↦ Path.Homotopy.source F s
    have r1 : row F.toHomotopy.toContinuousMap 1 = ContinuousMap.const I y :=
      ContinuousMap.ext fun s ↦ Path.Homotopy.target F s
    have c0 : col F.toHomotopy.toContinuousMap 0 = p.toContinuousMap :=
      ContinuousMap.ext fun s ↦ F.toHomotopy.apply_zero s
    have c1 : col F.toHomotopy.toContinuousMap 1 = q.toContinuousMap :=
      ContinuousMap.ext fun s ↦ F.toHomotopy.apply_one s
    have e := L.hol_square F.toHomotopy.toContinuousMap
    rw [r0, r1, c0, c1, L.hol_const, L.hol_const, one_mul, mul_one] at e
    exact e.symm

end LocalTransport

/-! ## The theorem -/

section Glue

variable {X G ι : Type*} [TopologicalSpace X] [Group G]

open Classical in
/-- The value of a transport on a subspace, for a map that stays in it. -/
noncomputable def evIn {S : Set X} (T : Transport S G) (γ : C(I, X)) : G :=
  if h : ∀ t, γ t ∈ S then T.ev (into γ h) else 1

theorem evIn_eq {S : Set X} (T : Transport S G) {γ : C(I, X)} (h : ∀ t, γ t ∈ S) :
    evIn T γ = T.ev (into γ h) :=
  dif_pos h

/-- Around a square that stays in the subspace. -/
theorem evIn_square {S : Set X} (T : Transport S G) {K : C(I × I, X)} (h : ∀ z, K z ∈ S) :
    evIn T (row K 0) * evIn T (col K 1) = evIn T (col K 0) * evIn T (row K 1) := by
  rw [evIn_eq T (γ := row K 0) (fun t ↦ h (t, 0)), evIn_eq T (γ := col K 1) (fun t ↦ h (1, t)),
    evIn_eq T (γ := col K 0) (fun t ↦ h (0, t)), evIn_eq T (γ := row K 1) (fun t ↦ h (t, 1))]
  exact T.square (into K h)

/-- The values of a family of transports on the sets of a cover. -/
noncomputable def localTransport {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (T : ∀ i, Transport (U i) G)
    (hT : ∀ (i j : ι) (x y : X) (p : Path x y) (hi : ∀ t, p t ∈ U i) (hj : ∀ t, p t ∈ U j),
      (T i).hol (within p hi) = (T j).hol (within p hj)) : LocalTransport X G U where
  isOpen := hU
  covers := hc
  val i γ := evIn (T i) γ
  compat i j γ hi hj := by
    have e := hT i j _ _ (asPath γ) hi hj
    rw [(T i).hol_eq_ev, (T j).hol_eq_ev] at e
    rw [evIn_eq (T i) hi, evIn_eq (T j) hj]
    exact e
  seg_mul i γ a b c hab hbc h := by
    obtain ⟨s, hs⟩ : ∃ s : I, b = Icc.convexComb a c s := ⟨_, Icc.eq_convexComb hab hbc⟩
    have hac := seg_mem (hab.trans hbc) h
    have h1 := seg_mem hab fun t h1 h2 ↦ h t h1 (h2.trans hbc)
    have h2 := seg_mem hbc fun t h1 h2 ↦ h t (hab.trans h1) h2
    have e := (T i).ev_seg_mul (into (seg γ a c) hac) 0 s 1
    have e1 : seg (into (seg γ a c) hac) 0 s = into (seg γ a b) h1 := by
      refine ContinuousMap.ext fun t ↦ Subtype.ext ?_
      change γ (Icc.convexComb a c (Icc.convexComb 0 s t)) = γ (Icc.convexComb a b t)
      rw [convexComb_convexComb, Icc.convexComb_zero, ← hs]
    have e2 : seg (into (seg γ a c) hac) s 1 = into (seg γ b c) h2 := by
      refine ContinuousMap.ext fun t ↦ Subtype.ext ?_
      change γ (Icc.convexComb a c (Icc.convexComb s 1 t)) = γ (Icc.convexComb b c t)
      rw [convexComb_convexComb, Icc.convexComb_one, ← hs]
    rw [e1, e2, seg_zero_one] at e
    rw [evIn_eq (T i) h1, evIn_eq (T i) h2, evIn_eq (T i) hac]
    exact e
  square i _ h := evIn_square (T i) h

/-- **Van Kampen without base points.** -/
theorem gluesOverCover.{u, v, w} : GluesOverCover.{u, v, w} := by
  intro X _ G _ ι U hU hc T hT
  let L : LocalTransport X G U := localTransport hU hc T hT
  refine ⟨L.glue, fun i ↦ ?_, fun T' hT' ↦ ?_⟩
  · refine Transport.ext_hol fun x y p ↦ ?_
    have hp : ∀ t, (p.map continuous_subtypeVal).toContinuousMap t ∈ U i := fun t ↦ (p t).2
    have e : L.hol (p.map continuous_subtypeVal).toContinuousMap =
        evIn (T i) (p.map continuous_subtypeVal).toContinuousMap := L.hol_eq_val hp
    have e' : into (p.map continuous_subtypeVal).toContinuousMap hp = p.toContinuousMap :=
      ContinuousMap.ext fun t ↦ Subtype.ext rfl
    rw [evIn_eq (T i) hp, e', ← (T i).hol_eq_ev p] at e
    exact e
  · have e0 : ∀ (i : ι) (γ : C(I, X)), (∀ t, γ t ∈ U i) → L.val i γ = T'.ev γ := by
      intro i γ hγ
      change evIn (T i) γ = T'.ev γ
      rw [evIn_eq (T i) hγ, ← hT' i]
      exact T'.ev_comap _ (into γ hγ)
    refine Transport.ext_hol fun x y p ↦ ?_
    have H : L.IsPotential p.toContinuousMap fun s ↦ T'.ev (seg p.toContinuousMap 0 s) := by
      intro i a b hab h
      change T'.ev (seg p.toContinuousMap 0 b) =
        T'.ev (seg p.toContinuousMap 0 a) * L.val i (seg p.toContinuousMap a b)
      rw [e0 i _ (seg_mem hab h), T'.ev_seg_mul]
    have e1 : L.glue.hol p = L.hol p.toContinuousMap := rfl
    have e2 : L.hol p.toContinuousMap =
        (T'.ev (seg p.toContinuousMap 0 0))⁻¹ * T'.ev (seg p.toContinuousMap 0 1) := H.hol_eq
    rw [T'.hol_eq_ev, e1, e2, ← T'.ev_seg_mul p.toContinuousMap 0 0 1, inv_mul_cancel_left,
      seg_zero_one]

end Glue

end AsphericalHopfQuestion.Aspherical

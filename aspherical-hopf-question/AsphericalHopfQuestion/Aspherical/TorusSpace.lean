/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Retract

/-!
# Products of circles over a graph

Let `G` be a graph.  A point here has for every vertex a depth in `[0, 1]` and a point of the unit
circle.  A vertex is *idle* if its depth is `0` and its point of the circle is `1`.  In the spaces
below the vertices that are not idle form a clique.

* `QQ G K M`: only vertices in `K` are not idle, and outside of `M` the point `-1` of the circle does
  not occur.
* `XX G M`: some depth is `1`, and again outside of `M` the point `-1` does not occur.

`turnWall`: the points with `-1` at the vertex `y` are a wall, and crossing it means turning the
circle of `y` counterclockwise.  `wallRetract`: this wall is, up to deformation, a space `QQ` for the
vertices joined to `y`.

`isAsph_QQ`: **for a finite graph the spaces `QQ` are aspherical.**  This is the theorem that the
complex of a right-angled Artin group is aspherical.  The proof is an induction with the wall
lemma.  Loops inject because one can forget coordinates.  No group and no normal form occurs.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology
open scoped unitInterval

noncomputable section

/-! ## The circle without a point -/

section Circle

theorem unit_iff (u : ℂ) : ‖u‖ = 1 ↔ u.re ^ 2 + u.im ^ 2 = 1 := by
  have h : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← h]
  constructor
  · intro h1
    rw [h1, one_pow]
  · intro h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 h1

theorem re_ne_one {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) : u.re ≠ 1 := by
  intro h
  have h2 := (unit_iff u).1 hu
  rw [h] at h2
  have h3 : u.im ^ 2 = 0 := by linarith
  exact h1 (Complex.ext h (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- The unit circle without `1`, parametrized by the line, counterclockwise; `-1` is at `0`. -/
noncomputable def kap (s : ℝ) : ℂ := ⟨(s ^ 2 - 1) / (s ^ 2 + 1), -(2 * s) / (s ^ 2 + 1)⟩

/-- The inverse of `kap`. -/
noncomputable def sig (u : ℂ) : ℝ := -u.im / (1 - u.re)

theorem sq_add_one_ne (s : ℝ) : s ^ 2 + 1 ≠ 0 := by positivity

theorem norm_kap (s : ℝ) : ‖kap s‖ = 1 := by
  rw [unit_iff]
  change ((s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 + (-(2 * s) / (s ^ 2 + 1)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (sq_add_one_ne s))]
  ring

theorem kap_ne_one (s : ℝ) : kap s ≠ 1 := by
  intro h
  have h1 : (s ^ 2 - 1) / (s ^ 2 + 1) = 1 := congrArg Complex.re h
  rw [div_eq_one_iff_eq (sq_add_one_ne s)] at h1
  linarith

theorem kap_zero : kap 0 = -1 := by
  apply Complex.ext
  · change ((0 : ℝ) ^ 2 - 1) / ((0 : ℝ) ^ 2 + 1) = -1
    norm_num
  · change -(2 * (0 : ℝ)) / ((0 : ℝ) ^ 2 + 1) = -0
    norm_num

theorem sig_kap (s : ℝ) : sig (kap s) = s := by
  change -(-(2 * s) / (s ^ 2 + 1)) / (1 - (s ^ 2 - 1) / (s ^ 2 + 1)) = s
  have h := sq_add_one_ne s
  have e : 1 - (s ^ 2 - 1) / (s ^ 2 + 1) = 2 / (s ^ 2 + 1) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    ring
  rw [e, div_eq_iff (div_ne_zero two_ne_zero h)]
  ring

theorem kap_sig {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) : kap (sig u) = u := by
  have hab := (unit_iff u).1 hu
  have hd : 1 - u.re ≠ 0 := sub_ne_zero.2 (re_ne_one hu h1).symm
  have hs : sig u * (1 - u.re) = -u.im := div_mul_cancel₀ _ hd
  have k : (1 - u.re) * (sig u ^ 2 + 1) = 2 := by
    refine mul_left_cancel₀ hd ?_
    linear_combination (sig u * (1 - u.re) - u.im) * hs + hab
  apply Complex.ext
  · change (sig u ^ 2 - 1) / (sig u ^ 2 + 1) = u.re
    rw [div_eq_iff (sq_add_one_ne _)]
    linear_combination k
  · change -(2 * sig u) / (sig u ^ 2 + 1) = u.im
    rw [div_eq_iff (sq_add_one_ne _)]
    linear_combination sig u * k - (sig u ^ 2 + 1) * hs

theorem sig_neg_one : sig (-1) = 0 := by
  rw [← kap_zero, sig_kap]

theorem continuous_kap : Continuous kap := by
  have h : kap = fun s : ℝ ↦ (((s ^ 2 - 1) / (s ^ 2 + 1) : ℝ) : ℂ) +
      ((-(2 * s) / (s ^ 2 + 1) : ℝ) : ℂ) * Complex.I :=
    funext fun s ↦ Complex.mk_eq_add_mul_I _ _
  have hd : Continuous fun s : ℝ ↦ s ^ 2 + 1 := by fun_prop
  have h1 : Continuous fun s : ℝ ↦ (s ^ 2 - 1) / (s ^ 2 + 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 - 1).div hd sq_add_one_ne
  have h2 : Continuous fun s : ℝ ↦ -(2 * s) / (s ^ 2 + 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ -(2 * s)).div hd sq_add_one_ne
  rw [h]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem continuous_sig {Z : Type*} [TopologicalSpace Z] {g : Z → ℂ} (hg : Continuous g)
    (h1 : ∀ z, ‖g z‖ = 1) (h2 : ∀ z, g z ≠ 1) : Continuous fun z ↦ sig (g z) :=
  (Complex.continuous_im.comp hg).neg.div
    (continuous_const.sub (Complex.continuous_re.comp hg))
    fun z ↦ sub_ne_zero.2 (re_ne_one (h1 z) (h2 z)).symm

theorem neg_one_ne_one : (-1 : ℂ) ≠ 1 := by
  intro h
  have h1 : (-1 : ℝ) = 1 := congrArg Complex.re h
  norm_num at h1

/-- Move a point of the circle, not `-1`, to `1`. -/
noncomputable def spin (t : ℝ) (u : ℂ) : ℂ := -kap ((1 - t) * sig (-u))

theorem norm_spin (t : ℝ) (u : ℂ) : ‖spin t u‖ = 1 := by
  rw [spin, norm_neg, norm_kap]

theorem spin_ne (t : ℝ) (u : ℂ) : spin t u ≠ -1 := fun h ↦ kap_ne_one _ (neg_injective h)

theorem spin_zero {u : ℂ} (hu : ‖u‖ = 1) (h : u ≠ -1) : spin 0 u = u := by
  have h1 : -u ≠ 1 := fun e ↦ h (neg_eq_iff_eq_neg.1 e)
  rw [spin, sub_zero, one_mul, kap_sig ((norm_neg u).trans hu) h1, neg_neg]

theorem spin_one (u : ℂ) : spin 1 u = 1 := by
  rw [spin, sub_self, zero_mul, kap_zero, neg_neg]

theorem spin_self (t : ℝ) : spin t 1 = 1 := by
  rw [spin, sig_neg_one, mul_zero, kap_zero, neg_neg]

theorem continuous_spin {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {g : Z → ℂ}
    (ht : Continuous t) (hg : Continuous g) (h1 : ∀ z, ‖g z‖ = 1) (h2 : ∀ z, g z ≠ -1) :
    Continuous fun z ↦ spin (t z) (g z) :=
  (continuous_kap.comp ((continuous_const.sub ht).mul
    (continuous_sig hg.neg (fun z ↦ (norm_neg _).trans (h1 z))
      fun z e ↦ h2 z (neg_eq_iff_eq_neg.1 e)))).neg

end Circle

/-! ## The spaces -/

section Spaces

variable {V : Type} (G : SimpleGraph V)

/-- The coordinate of a vertex that takes no part. -/
def idle : ℝ × ℂ := (0, 1)

/-- Depth in `[0, 1]`, and a point of the unit circle. -/
def Coord (p : ℝ × ℂ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ ‖p.2‖ = 1

theorem coord_idle : Coord idle := ⟨le_rfl, zero_le_one, norm_one⟩

/-- Every vertex has a depth in `[0, 1]` and a point of the unit circle, and the vertices that are
not idle form a clique. -/
def IsTorus (f : V → ℝ × ℂ) : Prop :=
  (∀ y, Coord (f y)) ∧ ∀ y z, y ≠ z → ¬ G.Adj y z → f y = idle ∨ f z = idle

/-- Only vertices in `K` take part; outside of `M` the point `-1` does not occur. -/
def QQ (K M : Set V) : Set (V → ℝ × ℂ) :=
  {f | IsTorus G f ∧ (∀ y ∉ M, (f y).2 ≠ -1) ∧ ∀ y ∉ K, f y = idle}

/-- Some depth is `1`; outside of `M` the point `-1` does not occur. -/
def XX (M : Set V) : Set (V → ℝ × ℂ) :=
  {f | IsTorus G f ∧ (∀ y ∉ M, (f y).2 ≠ -1) ∧ ∃ y, (f y).1 = 1}

variable {G}

theorem ne_idle_of_neg {p : ℝ × ℂ} (h : p.2 = -1) : p ≠ idle := by
  intro e
  rw [e] at h
  exact neg_one_ne_one h.symm

theorem snd_idle_ne : (idle.2 : ℂ) ≠ -1 := fun h ↦ neg_one_ne_one h.symm

/-- Change one coordinate. -/
theorem IsTorus.update [DecidableEq V] {f : V → ℝ × ℂ} (h : IsTorus G f) {y : V} {p : ℝ × ℂ}
    (hp : Coord p) (hc : ∀ z, z ≠ y → ¬ G.Adj y z → p = idle ∨ f z = idle) :
    IsTorus G (Function.update f y p) := by
  constructor
  · intro z
    by_cases hz : z = y
    · subst hz
      rw [Function.update_self]
      exact hp
    · rw [Function.update_of_ne hz]
      exact h.1 z
  · intro a b hab hadj
    by_cases ha : a = y
    · subst ha
      rw [Function.update_self, Function.update_of_ne hab.symm]
      exact hc b hab.symm hadj
    · by_cases hb : b = y
      · subst hb
        rw [Function.update_self, Function.update_of_ne hab]
        exact (hc a hab fun e ↦ hadj e.symm).symm
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact h.2 a b hab hadj

/-- Change every coordinate by itself, so that idle stays idle. -/
theorem IsTorus.map {f g : V → ℝ × ℂ} (h : IsTorus G f) (hc : ∀ y, Coord (g y))
    (hi : ∀ y, f y = idle → g y = idle) : IsTorus G g :=
  ⟨hc, fun y z hyz hadj ↦ (h.2 y z hyz hadj).imp (hi y) (hi z)⟩

theorem update_eq_of [DecidableEq V] {f : V → ℝ × ℂ} {y : V} {p : ℝ × ℂ} (h : f y = p) :
    Function.update f y p = f := by
  rw [← h, Function.update_eq_self]

theorem continuous_depth {A : Set (V → ℝ × ℂ)} (y : V) : Continuous fun f : A ↦ (f.1 y).1 :=
  continuous_fst.comp ((continuous_apply y).comp continuous_subtypeVal)

theorem continuous_at_vertex {A : Set (V → ℝ × ℂ)} (y : V) : Continuous fun f : A ↦ (f.1 y).2 :=
  continuous_snd.comp ((continuous_apply y).comp continuous_subtypeVal)

/-- A subset of a subset is a subset. -/
def nested {P : Type*} [TopologicalSpace P] {A B : Set P} {S : Set A}
    (h₁ : ∀ x : A, x ∈ S → x.1 ∈ B) (h₂ : ∀ x ∈ B, ∃ hA : x ∈ A, (⟨x, hA⟩ : A) ∈ S) :
    S ≃ₜ B where
  toFun x := ⟨x.1.1, h₁ x.1 x.2⟩
  invFun x := ⟨⟨x.1, (h₂ x.1 x.2).choose⟩, (h₂ x.1 x.2).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

end Spaces

/-- A homeomorphism is a deformation retraction. -/
def Retract.ofHomeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    Retract Y Z where
  i := ⟨e.symm, e.symm.continuous⟩
  r := ⟨e, e.continuous⟩
  H := ⟨Prod.snd, continuous_snd⟩
  r_i := e.apply_symm_apply
  H_zero _ := rfl
  H_one y := (e.symm_apply_apply y).symm
  H_i _ _ := rfl

/-! ## The wall of a vertex -/

section TurnWall

variable {V : Type} [DecidableEq V] {A : Set (V → ℝ × ℂ)} {y : V}

/-- One may turn the circle of `y`, if its point is not `1`. -/
structure Turnable (A : Set (V → ℝ × ℂ)) (y : V) : Prop where
  unit : ∀ f ∈ A, ‖(f y).2‖ = 1
  turn : ∀ f ∈ A, (f y).2 ≠ 1 → ∀ c : ℂ, ‖c‖ = 1 → Function.update f y ((f y).1, c) ∈ A

/-- The points with `-1` at `y`. -/
abbrev AtWall (A : Set (V → ℝ × ℂ)) (y : V) : Type := {f : A // (f.1 y).2 = -1}

/-- The strip around the wall, as a homeomorphism to the points with a point different from `1` at
`y`. -/
noncomputable def turnHomeo (h : Turnable A y) :
    AtWall A y × ℝ ≃ₜ {f : A // (f.1 y).2 ≠ 1} where
  toFun q := ⟨⟨Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2),
      h.turn _ q.1.1.2 (by rw [q.1.2]; exact neg_one_ne_one) _ (norm_kap _)⟩, by
    change (Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2) y).2 ≠ 1
    rw [Function.update_self]
    exact kap_ne_one _⟩
  invFun f := (⟨⟨Function.update f.1.1 y ((f.1.1 y).1, -1),
      h.turn _ f.1.2 f.2 _ (by rw [norm_neg, norm_one])⟩, by
    change (Function.update f.1.1 y ((f.1.1 y).1, -1) y).2 = -1
    rw [Function.update_self]⟩, sig (f.1.1 y).2)
  left_inv q := by
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · change Function.update (Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2)) y
        ((Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2) y).1, -1) = q.1.1.1
      rw [Function.update_self, Function.update_idem]
      exact update_eq_of (Prod.ext rfl q.1.2)
    · change sig (Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2) y).2 = q.2
      rw [Function.update_self]
      exact sig_kap q.2
  right_inv f := by
    refine Subtype.ext (Subtype.ext ?_)
    change Function.update (Function.update f.1.1 y ((f.1.1 y).1, -1)) y
      ((Function.update f.1.1 y ((f.1.1 y).1, -1) y).1, kap (sig (f.1.1 y).2)) = f.1.1
    rw [Function.update_self, Function.update_idem, kap_sig (h.unit _ f.1.2) f.2]
    exact Function.update_eq_self y f.1.1
  continuous_toFun := by
    have h1 : Continuous fun q : AtWall A y × ℝ ↦ q.1.1.1 :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    exact ((h1.update y ((continuous_fst.comp ((continuous_apply y).comp h1)).prodMk
      (continuous_kap.comp continuous_snd))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun f : {f : A // (f.1 y).2 ≠ 1} ↦ f.1.1 :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have h2 : Continuous fun f : {f : A // (f.1 y).2 ≠ 1} ↦ f.1.1 y := (continuous_apply y).comp h1
    exact (((h1.update y ((continuous_fst.comp h2).prodMk continuous_const)).subtype_mk
      _).subtype_mk _).prodMk
        (continuous_sig (continuous_snd.comp h2) (fun f ↦ h.unit _ f.1.2) fun f ↦ f.2)

theorem middle_eq (h : Turnable A y) :
    (fun q ↦ (turnHomeo h q).1) '' {q : AtWall A y × ℝ | q.2 = 0} = {f : A | (f.1 y).2 = -1} := by
  ext f
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (Function.update q.1.1.1 y ((q.1.1.1 y).1, kap q.2) y).2 = -1
    have hq' : q.2 = 0 := hq
    rw [Function.update_self, hq', kap_zero]
  · intro hf
    have hf' : (f.1 y).2 = -1 := hf
    refine ⟨(⟨f, hf'⟩, 0), rfl, Subtype.ext ?_⟩
    change Function.update f.1 y ((f.1 y).1, kap 0) = f.1
    rw [kap_zero]
    exact update_eq_of (Prod.ext rfl hf')

/-- **The wall of a vertex.** -/
noncomputable def turnWall (h : Turnable A y) : Wall A (AtWall A y) where
  strip q := (turnHomeo h q).1
  isOpenEmbedding := by
    have ho : IsOpen {f : A | (f.1 y).2 ≠ 1} :=
      isOpen_compl_singleton.preimage (continuous_at_vertex y)
    exact ho.isOpenEmbedding_subtypeVal.comp (turnHomeo h).isOpenEmbedding
  isClosed_middle := by
    rw [middle_eq h]
    exact isClosed_singleton.preimage (continuous_at_vertex y)

theorem mem_turnWall_rest (h : Turnable A y) (f : A) :
    f ∈ (turnWall h).rest ↔ (f.1 y).2 ≠ -1 := by
  have e : (turnWall h).rest = {f : A | (f.1 y).2 = -1}ᶜ := congrArg compl (middle_eq h)
  rw [e]
  exact Iff.rfl

end TurnWall

/-! ## Forgetting coordinates -/

section Cut

variable {V : Type}

open Classical in
/-- Make all vertices outside of `N` idle. -/
noncomputable def cut (N : Set V) (f : V → ℝ × ℂ) (z : V) : ℝ × ℂ := if z ∈ N then f z else idle

theorem cut_pos {N : Set V} (f : V → ℝ × ℂ) {z : V} (h : z ∈ N) : cut N f z = f z := if_pos h

theorem cut_neg {N : Set V} (f : V → ℝ × ℂ) {z : V} (h : z ∉ N) : cut N f z = idle := if_neg h

theorem continuous_cut (N : Set V) : Continuous (cut N) := by
  refine continuous_pi fun z ↦ ?_
  by_cases h : z ∈ N
  · have e : (fun f : V → ℝ × ℂ ↦ cut N f z) = fun f ↦ f z := funext fun f ↦ cut_pos f h
    rw [e]
    exact continuous_apply z
  · have e : (fun f : V → ℝ × ℂ ↦ cut N f z) = fun _ ↦ idle := funext fun f ↦ cut_neg f h
    rw [e]
    exact continuous_const

theorem IsTorus.cut {f : V → ℝ × ℂ} (h : IsTorus G f) (N : Set V) : IsTorus G (cut N f) := by
  refine h.map (fun y ↦ ?_) (fun y hy ↦ ?_)
  · by_cases hN : y ∈ N
    · rw [cut_pos f hN]
      exact h.1 y
    · rw [cut_neg f hN]
      exact coord_idle
  · by_cases hN : y ∈ N
    · rw [cut_pos f hN, hy]
    · exact cut_neg f hN

variable {G : SimpleGraph V}

/-- Let `A` be a set of points and `B` a set of points in which only the neighbours of `y` take part.
If one can forget all other vertices, `forget`, and if one can give `y` the depth `1` on the wall,
then the wall of `y` deforms to `B`. -/
structure WallShape [DecidableEq V] (G : SimpleGraph V) (A B : Set (V → ℝ × ℂ)) (y : V) : Prop where
  torus : ∀ f ∈ A, IsTorus G f
  supp : ∀ b ∈ B, ∀ z, ¬ G.Adj y z → b z = idle
  forget : ∀ f ∈ A, cut {z | G.Adj y z} f ∈ B
  add : ∀ b ∈ B, Function.update b y (1, -1) ∈ A
  deepen : ∀ f ∈ A, (f y).2 = -1 → ∀ d : ℝ, (f y).1 ≤ d → d ≤ 1 → Function.update f y (d, -1) ∈ A

namespace WallShape

variable [DecidableEq V] {A B : Set (V → ℝ × ℂ)} {y : V}

/-- Forget all vertices that are not joined to `y`. -/
noncomputable def forgetMap (S : WallShape G A B y) : C(A, B) :=
  ⟨fun f ↦ ⟨cut {z | G.Adj y z} f.1, S.forget f.1 f.2⟩,
    ((continuous_cut _).comp continuous_subtypeVal).subtype_mk _⟩

theorem cut_update (f : V → ℝ × ℂ) (p : ℝ × ℂ) :
    cut {z | G.Adj y z} (Function.update f y p) = cut {z | G.Adj y z} f := by
  funext z
  by_cases hz : G.Adj y z
  · rw [cut_pos _ (show z ∈ {z | G.Adj y z} from hz),
      cut_pos _ (show z ∈ {z | G.Adj y z} from hz), Function.update_of_ne hz.ne']
  · rw [cut_neg _ (show z ∉ {z | G.Adj y z} from hz),
      cut_neg _ (show z ∉ {z | G.Adj y z} from hz)]

theorem depth_mix {d : ℝ} (hd : d ≤ 1) (t : I) :
    d ≤ (1 - (t : ℝ)) * d + t ∧ (1 - (t : ℝ)) * d + t ≤ 1 := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 hd),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hd)]

/-- **The wall of `y` deforms to `B`.** -/
noncomputable def wallRetract (S : WallShape G A B y) : Retract (AtWall A y) B where
  i := ⟨fun b ↦ ⟨⟨Function.update b.1 y (1, -1), S.add b.1 b.2⟩, by
      change (Function.update b.1 y (1, -1) y).2 = -1
      rw [Function.update_self]⟩,
    by exact ((continuous_subtypeVal.update y continuous_const).subtype_mk _).subtype_mk _⟩
  r := S.forgetMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
  H := ⟨fun q ↦ ⟨⟨Function.update q.2.1.1 y ((1 - (q.1 : ℝ)) * (q.2.1.1 y).1 + q.1, -1),
      S.deepen _ q.2.1.2 q.2.2 _ (depth_mix ((S.torus _ q.2.1.2).1 y).2.1 q.1).1
        (depth_mix ((S.torus _ q.2.1.2).1 y).2.1 q.1).2⟩, by
      change (Function.update q.2.1.1 y ((1 - (q.1 : ℝ)) * (q.2.1.1 y).1 + q.1, -1) y).2 = -1
      rw [Function.update_self]⟩, by
    have h1 : Continuous fun q : I × AtWall A y ↦ q.2.1.1 :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
    have h2 : Continuous fun q : I × AtWall A y ↦ (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((h1.update y ((((continuous_const.sub h2).mul
      (continuous_fst.comp ((continuous_apply y).comp h1))).add h2).prodMk
        continuous_const)).subtype_mk _).subtype_mk _⟩
  r_i b := by
    refine Subtype.ext ?_
    change cut {z | G.Adj y z} (Function.update b.1 y (1, -1)) = b.1
    rw [cut_update]
    funext z
    by_cases hz : G.Adj y z
    · exact cut_pos _ (show z ∈ {z | G.Adj y z} from hz)
    · rw [cut_neg _ (show z ∉ {z | G.Adj y z} from hz), S.supp b.1 b.2 z hz]
  H_zero f := by
    refine Subtype.ext (Subtype.ext ?_)
    change Function.update f.1.1 y ((1 - ((0 : I) : ℝ)) * (f.1.1 y).1 + ((0 : I) : ℝ), -1) = f.1.1
    rw [coe_zero_I, sub_zero, one_mul, add_zero]
    exact update_eq_of (Prod.ext rfl f.2)
  H_one f := by
    refine Subtype.ext (Subtype.ext ?_)
    change Function.update f.1.1 y ((1 - ((1 : I) : ℝ)) * (f.1.1 y).1 + ((1 : I) : ℝ), -1) =
      Function.update (cut {z | G.Adj y z} f.1.1) y (1, -1)
    rw [coe_one_I, sub_self, zero_mul, zero_add]
    funext z
    by_cases hz : z = y
    · rw [hz, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hz, Function.update_of_ne hz]
      by_cases ha : G.Adj y z
      · exact (cut_pos _ (show z ∈ {z | G.Adj y z} from ha)).symm
      · rw [cut_neg _ (show z ∉ {z | G.Adj y z} from ha)]
        exact ((S.torus _ f.1.2).2 y z (Ne.symm hz) ha).resolve_left (ne_idle_of_neg f.2)
  H_i t b := by
    refine Subtype.ext (Subtype.ext ?_)
    change Function.update (Function.update b.1 y (1, -1)) y
      ((1 - (t : ℝ)) * (Function.update b.1 y (1, -1) y).1 + t, -1) = Function.update b.1 y (1, -1)
    rw [Function.update_self, Function.update_idem]
    change Function.update b.1 y ((1 - (t : ℝ)) * 1 + t, -1) = Function.update b.1 y (1, -1)
    rw [mul_one, sub_add_cancel]

/-- **Loops of the wall inject into the complement**, because one can forget coordinates. -/
theorem injectiveOnLoops_after (S : WallShape G A B y) (h : Turnable A y) :
    InjectiveOnLoops (turnWall h).after := by
  have e : (S.forgetMap.comp (turnWall h).incl).comp (turnWall h).after = S.wallRetract.r := by
    refine ContinuousMap.ext fun v ↦ Subtype.ext ?_
    change cut {z | G.Adj y z} (Function.update v.1.1 y ((v.1.1 y).1, kap 1)) =
      cut {z | G.Adj y z} v.1.1
    exact cut_update _ _
  have h1 : InjectiveOnLoops ((S.forgetMap.comp (turnWall h).incl).comp (turnWall h).after) := by
    rw [e]
    exact S.wallRetract.injective_r
  exact h1.of_comp

end WallShape

end Cut

/-! ## Making vertices idle -/

section Kill

variable {V : Type} {G : SimpleGraph V}

/-- Move a coordinate, whose point is not `-1`, to the idle one. -/
noncomputable def kill (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := ((1 - t) * p.1, spin t p.2)

theorem kill_idle (t : ℝ) : kill t idle = idle :=
  Prod.ext (mul_zero _) (spin_self t)

theorem kill_one (p : ℝ × ℂ) : kill 1 p = idle :=
  Prod.ext (by change (1 - (1 : ℝ)) * p.1 = 0; rw [sub_self, zero_mul]) (spin_one p.2)

theorem kill_zero {p : ℝ × ℂ} (hp : Coord p) (h : p.2 ≠ -1) : kill 0 p = p :=
  Prod.ext (by change (1 - (0 : ℝ)) * p.1 = p.1; rw [sub_zero, one_mul]) (spin_zero hp.2.2 h)

theorem coord_kill {p : ℝ × ℂ} (hp : Coord p) (t : I) : Coord (kill t p) :=
  ⟨mul_nonneg (sub_nonneg.2 t.2.2) hp.1,
    mul_le_one₀ (sub_le_self _ t.2.1) hp.1 hp.2.1, norm_spin _ _⟩

open Classical in
/-- Make all vertices outside of `M` idle, in time one. -/
noncomputable def killAll (M : Set V) (t : ℝ) (f : V → ℝ × ℂ) (z : V) : ℝ × ℂ :=
  if z ∈ M then f z else kill t (f z)

theorem killAll_pos {M : Set V} (t : ℝ) (f : V → ℝ × ℂ) {z : V} (h : z ∈ M) :
    killAll M t f z = f z := if_pos h

theorem killAll_neg {M : Set V} (t : ℝ) (f : V → ℝ × ℂ) {z : V} (h : z ∉ M) :
    killAll M t f z = kill t (f z) := if_neg h

variable {K M : Set V}

theorem killAll_mem {f : V → ℝ × ℂ} (hf : f ∈ QQ G K M) (t : I) : killAll M t f ∈ QQ G K M := by
  have hidle : ∀ y, f y = idle → killAll M t f y = idle := by
    intro y hy
    by_cases h : y ∈ M
    · rw [killAll_pos _ _ h, hy]
    · rw [killAll_neg _ _ h, hy, kill_idle]
  refine ⟨hf.1.map (fun y ↦ ?_) hidle, fun y hy ↦ ?_, fun y hy ↦ hidle y (hf.2.2 y hy)⟩
  · by_cases h : y ∈ M
    · rw [killAll_pos _ _ h]
      exact hf.1.1 y
    · rw [killAll_neg _ _ h]
      exact coord_kill (hf.1.1 y) t
  · rw [killAll_neg _ _ hy]
    exact spin_ne _ _

theorem killAll_one_mem {f : V → ℝ × ℂ} (hf : f ∈ QQ G K M) :
    killAll M 1 f ∈ QQ G (K ∩ M) Set.univ := by
  have h := killAll_mem hf 1
  refine ⟨h.1, fun y hy ↦ absurd (Set.mem_univ y) hy, fun y hy ↦ ?_⟩
  by_cases hM : y ∈ M
  · exact h.2.2 y fun hK ↦ hy ⟨hK, hM⟩
  · rw [killAll_neg _ _ hM, kill_one]

theorem continuous_killAll :
    Continuous fun q : I × QQ G K M ↦ killAll M (q.1 : ℝ) q.2.1 := by
  refine continuous_pi fun z ↦ ?_
  have h1 : Continuous fun q : I × QQ G K M ↦ q.2.1 z :=
    (continuous_apply z).comp (continuous_subtypeVal.comp continuous_snd)
  have h2 : Continuous fun q : I × QQ G K M ↦ (q.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  by_cases h : z ∈ M
  · have e : (fun q : I × QQ G K M ↦ killAll M (q.1 : ℝ) q.2.1 z) = fun q ↦ q.2.1 z :=
      funext fun q ↦ killAll_pos _ _ h
    rw [e]
    exact h1
  · have e : (fun q : I × QQ G K M ↦ killAll M (q.1 : ℝ) q.2.1 z) =
        fun q ↦ kill (q.1 : ℝ) (q.2.1 z) := funext fun q ↦ killAll_neg _ _ h
    rw [e]
    exact ((continuous_const.sub h2).mul (continuous_fst.comp h1)).prodMk
      (continuous_spin h2 (continuous_snd.comp h1) (fun q ↦ (q.2.2.1.1 z).2.2)
        fun q ↦ q.2.2.2.1 z h)

theorem QQ_mono {f : V → ℝ × ℂ} (hf : f ∈ QQ G (K ∩ M) Set.univ) : f ∈ QQ G K M := by
  refine ⟨hf.1, fun y hy ↦ ?_, fun y hy ↦ hf.2.2 y fun h ↦ hy h.1⟩
  rw [hf.2.2 y fun h ↦ hy h.2]
  exact snd_idle_ne

theorem killAll_eq {f : V → ℝ × ℂ} (hf : f ∈ QQ G (K ∩ M) Set.univ) (t : ℝ) :
    killAll M t f = f := by
  funext y
  by_cases h : y ∈ M
  · exact killAll_pos _ _ h
  · rw [killAll_neg _ _ h, hf.2.2 y fun h' ↦ h h'.2, kill_idle]

/-- **The vertices outside of `M` do not matter.** -/
noncomputable def killRetract (G : SimpleGraph V) (K M : Set V) :
    Retract (QQ G K M) (QQ G (K ∩ M) Set.univ) where
  i := ⟨fun f ↦ ⟨f.1, QQ_mono f.2⟩, continuous_subtypeVal.subtype_mk _⟩
  r := ⟨fun f ↦ ⟨killAll M 1 f.1, killAll_one_mem f.2⟩, Continuous.subtype_mk
    (continuous_killAll.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)) _⟩
  H := ⟨fun q ↦ ⟨killAll M (q.1 : ℝ) q.2.1, killAll_mem q.2.2 q.1⟩, continuous_killAll.subtype_mk _⟩
  r_i f := Subtype.ext (killAll_eq f.2 1)
  H_zero f := by
    refine Subtype.ext (funext fun y ↦ ?_)
    change killAll M ((0 : I) : ℝ) f.1 y = f.1 y
    by_cases h : y ∈ M
    · exact killAll_pos _ _ h
    · rw [killAll_neg _ _ h, coe_zero_I]
      exact kill_zero (f.2.1.1 y) (f.2.2.1 y h)
  H_one _ := rfl
  H_i t f := Subtype.ext (killAll_eq f.2 t)

end Kill

/-! ## The spaces `QQ` are aspherical -/

section Aspherical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem turnable_QQ {K : Set V} (y : V) : Turnable (QQ G K Set.univ) y where
  unit f hf := (hf.1.1 y).2.2
  turn f hf h1 c hc := by
    have hy : f y ≠ idle := fun e ↦ h1 (by rw [e]; rfl)
    have hK : y ∈ K := by
      by_contra h
      exact hy (hf.2.2 y h)
    refine ⟨hf.1.update ⟨(hf.1.1 y).1, (hf.1.1 y).2.1, hc⟩ fun z hz ha ↦
      Or.inr ((hf.1.2 y z hz.symm ha).resolve_left hy), fun z hz ↦ absurd (Set.mem_univ z) hz,
      fun z hz ↦ ?_⟩
    have hzy : z ≠ y := fun e ↦ hz (e ▸ hK)
    rw [Function.update_of_ne hzy]
    exact hf.2.2 z hz

theorem wallShape_QQ {K : Set V} {y : V} (hy : y ∈ K) :
    WallShape G (QQ G K Set.univ) (QQ G (K ∩ {z | G.Adj y z}) Set.univ) y where
  torus f hf := hf.1
  supp b hb z hz := hb.2.2 z fun h ↦ hz h.2
  forget f hf := by
    refine ⟨hf.1.cut _, fun z hz ↦ absurd (Set.mem_univ z) hz, fun z hz ↦ ?_⟩
    by_cases h : z ∈ {z | G.Adj y z}
    · rw [cut_pos f h]
      exact hf.2.2 z fun h' ↦ hz ⟨h', h⟩
    · exact cut_neg f h
  add b hb := by
    refine ⟨hb.1.update ⟨zero_le_one, le_rfl, by rw [norm_neg, norm_one]⟩ fun z _ ha ↦
      Or.inr (hb.2.2 z fun h ↦ ha h.2), fun z hz ↦ absurd (Set.mem_univ z) hz, fun z hz ↦ ?_⟩
    have hzy : z ≠ y := fun e ↦ hz (e ▸ hy)
    rw [Function.update_of_ne hzy]
    exact hb.2.2 z fun h ↦ hz h.1
  deepen f hf h1 d hd hd1 := by
    refine ⟨hf.1.update ⟨(hf.1.1 y).1.trans hd, hd1, by rw [norm_neg, norm_one]⟩ fun z hz ha ↦
      Or.inr ((hf.1.2 y z hz.symm ha).resolve_left (ne_idle_of_neg h1)),
      fun z hz ↦ absurd (Set.mem_univ z) hz, fun z hz ↦ ?_⟩
    have hzy : z ≠ y := fun e ↦ hz (e ▸ hy)
    rw [Function.update_of_ne hzy]
    exact hf.2.2 z hz

/-- The complement of the wall of `y` is the space in which `-1` does not occur at `y`. -/
noncomputable def restHomeo_QQ (G : SimpleGraph V) (K : Set V) (y : V) :
    (turnWall (turnable_QQ (G := G) (K := K) y)).rest ≃ₜ QQ G K {y}ᶜ :=
  nested
    (fun f hf ↦ ⟨f.2.1, fun z hz ↦ by
      have hzy : z = y := not_not.1 hz
      rw [hzy]
      exact (mem_turnWall_rest _ f).1 hf, f.2.2.2⟩)
    (fun f hf ↦ ⟨⟨hf.1, fun z hz ↦ absurd (Set.mem_univ z) hz, hf.2.2⟩,
      (mem_turnWall_rest _ _).2 (hf.2.1 y fun h ↦ h rfl)⟩)

/-- Forget the vertex `y`. -/
noncomputable def forgetOne (G : SimpleGraph V) (K : Set V) (y : V) :
    C(QQ G K Set.univ, QQ G (K ∩ {y}ᶜ) Set.univ) :=
  ⟨fun f ↦ ⟨cut {y}ᶜ f.1, f.2.1.cut _, fun z hz ↦ absurd (Set.mem_univ z) hz, fun z hz ↦ by
      by_cases h : z ∈ ({y}ᶜ : Set V)
      · rw [cut_pos f.1 h]
        exact f.2.2.2 z fun h' ↦ hz ⟨h', h⟩
      · exact cut_neg f.1 h⟩,
    ((continuous_cut _).comp continuous_subtypeVal).subtype_mk _⟩

theorem injectiveOnLoops_incl_QQ (K : Set V) (y : V) :
    InjectiveOnLoops (turnWall (turnable_QQ (G := G) (K := K) y)).incl := by
  have e : (forgetOne G K y).comp (turnWall (turnable_QQ (G := G) (K := K) y)).incl =
      (killRetract G K {y}ᶜ).r.comp (Retract.ofHomeomorph (restHomeo_QQ G K y)).r := by
    refine ContinuousMap.ext fun f ↦ Subtype.ext (funext fun z ↦ ?_)
    change cut {y}ᶜ f.1.1 z = killAll {y}ᶜ 1 f.1.1 z
    by_cases h : z ∈ ({y}ᶜ : Set V)
    · rw [cut_pos _ h, killAll_pos _ _ h]
    · rw [cut_neg _ h, killAll_neg _ _ h, kill_one]
  have h1 : InjectiveOnLoops
      ((forgetOne G K y).comp (turnWall (turnable_QQ (G := G) (K := K) y)).incl) := by
    rw [e]
    exact (killRetract G K {y}ᶜ).injective_r.comp
      (Retract.ofHomeomorph (restHomeo_QQ G K y)).injective_r
  exact h1.of_comp

theorem isAsph_QQ_univ [Finite V] :
    ∀ (n : ℕ) (K : Set V), K.ncard ≤ n → IsAsph (QQ G K Set.univ) := by
  have base : IsAsph (QQ G ∅ Set.univ) := by
    haveI : Subsingleton (QQ G ∅ Set.univ) :=
      ⟨fun f g ↦ Subtype.ext (funext fun z ↦
        (f.2.2.2 z (Set.notMem_empty z)).trans (g.2.2.2 z (Set.notMem_empty z)).symm)⟩
    exact isAsph_of_subsingleton _
  intro n
  induction n with
  | zero =>
    intro K hK
    have h : K = ∅ := (Set.ncard_eq_zero (Set.toFinite K)).1 (Nat.le_zero.1 hK)
    rw [h]
    exact base
  | succ n ih =>
    intro K hK
    rcases K.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h]
      exact base
    have smaller : ∀ K' : Set V, y ∉ K' → IsAsph (QQ G (K ∩ K') Set.univ) := by
      intro K' hy'
      refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite K)) hK))
      exact ⟨Set.inter_subset_left, fun h ↦ hy' (h hy).2⟩
    refine asphericalOverWall _ _ (turnWall (turnable_QQ y)) ?_ ?_ (injectiveOnLoops_incl_QQ K y)
      ((wallShape_QQ hy).injectiveOnLoops_after _)
    · exact (wallShape_QQ hy).wallRetract.isAsph (smaller _ (SimpleGraph.irrefl G))
    · exact (Retract.ofHomeomorph (restHomeo_QQ G K y)).isAsph
        ((killRetract G K {y}ᶜ).isAsph (smaller _ fun h ↦ h rfl))

/-- **The spaces `QQ` are aspherical.** -/
theorem isAsph_QQ [Finite V] (K M : Set V) : IsAsph (QQ G K M) :=
  (killRetract G K M).isAsph (isAsph_QQ_univ _ _ le_rfl)

end Aspherical

end

end AsphericalHopfQuestion.Aspherical

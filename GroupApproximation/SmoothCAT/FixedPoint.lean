import GroupApproximation.SmoothCAT.Tangent

/-!
# Groups that act on triangle complexes with a spectral gap have fixed points

A `TriangleSystem Γ I A C` records a simplicial complex of dimension two with an action of `Γ`
that is free on vertices and has finitely many orbits: `I` is the set of orbits of vertices, `A` of
oriented edges and `C` of ordered triangles. For each orbit of vertices one vertex is chosen.
The structure lists only the laws that the proof uses.

`HasGap lam`, for `lam > 0`, says that the link of every vertex is connected and that the first
positive eigenvalue of its normalized Laplace operator is at least `lam`.

The main result, `TriangleSystem.exists_fixedPoint`: if `lam > 1/2`, then `Γ` has a fixed point
whenever it acts by isometries on a complete Hadamard space whose tangent spaces are Euclidean.
This is a case of Theorem 2 (i) of H. Izeki and S. Nayatani, *Combinatorial harmonic maps and
discrete-group actions on Hadamard spaces*, arXiv:math/0410019; the method is due to M.-T. Wang.
Hadamard manifolds are such spaces: `RiemannianTangent.lean` has the tangent spaces; that they
satisfy `IsHadamard` is the theorem of Cartan and Hadamard, which these files do not prove.

The proof starts with any equivariant map from the vertices, moves the image of each vertex half
way to the barycentre of the images of its neighbours, and repeats. The energy drops by the factor
`1 / (2 * lam) < 1` each time, so the maps converge, and the limit is constant.
-/

open scoped BigOperators
open Filter Topology

namespace SmoothCAT

/-- A complex of dimension two with an action of `Γ`, free on vertices, given by orbits. The edge
`a` goes from the chosen vertex `src a` to the translate by `el a` of the chosen vertex `tgt a`. An
ordered triangle `c` with vertices `v₀, v₁, v₂`, where `v₀` is a chosen vertex, has the edges
`fst c = v₀v₁`, `snd c = v₀v₂` and `thd c = v₁v₂`; `rot` turns it into `v₁, v₂, v₀` and `swap` into
`v₀, v₂, v₁`. -/
structure TriangleSystem (Γ I A C : Type*) [Group Γ] where
  src : A → I
  tgt : A → I
  el : A → Γ
  rev : A → A
  fst : C → A
  snd : C → A
  thd : C → A
  rot : C ≃ C
  swap : C ≃ C
  src_rev : ∀ a, src (rev a) = tgt a
  tgt_rev : ∀ a, tgt (rev a) = src a
  el_rev : ∀ a, el (rev a) = (el a)⁻¹
  src_snd : ∀ c, src (snd c) = src (fst c)
  src_thd : ∀ c, src (thd c) = tgt (fst c)
  tgt_thd : ∀ c, tgt (thd c) = tgt (snd c)
  el_thd : ∀ c, el (thd c) = (el (fst c))⁻¹ * el (snd c)
  fst_rot : ∀ c, fst (rot c) = thd c
  fst_rot_rot : ∀ c, fst (rot (rot c)) = rev (snd c)
  fst_swap : ∀ c, fst (swap c) = snd c

namespace TriangleSystem

variable {Γ I A C : Type*} [Group Γ] (T : TriangleSystem Γ I A C)

/-- `Reach i j g`: a path along edges of triangles leads from the chosen vertex `i` to the translate
by `g` of the chosen vertex `j`. -/
inductive Reach : I → I → Γ → Prop
  | refl (i : I) : Reach i i 1
  | step {a : A} {j : I} {g : Γ} (hc : ∃ c, T.fst c = a) (r : Reach (T.tgt a) j g) :
      Reach (T.src a) j (T.el a * g)

section Weights

variable [Fintype C] [DecidableEq A]

/-- The number of triangles at the edge `a`, which is the degree of `a` in the link. -/
def mult (a : A) : ℝ := ((Finset.univ.filter fun c => T.fst c = a).card : ℝ)

theorem mult_nonneg (a : A) : 0 ≤ T.mult a := Nat.cast_nonneg _

theorem mult_pos (c : C) : 0 < T.mult (T.fst c) :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩⟩)

variable [Fintype A]

/-- A sum over edges, weighted by the number of triangles, is a sum over triangles. -/
theorem sum_mult (f : A → ℝ) : ∑ a, T.mult a * f a = ∑ c, f (T.fst c) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ T.fst fun c => f (T.fst c))
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∑ c ∈ Finset.univ.filter (fun c => T.fst c = a), f (T.fst c) =
      ∑ c ∈ Finset.univ.filter (fun c => T.fst c = a), f a :=
    Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [e, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The weights do not change when the edges are reversed. -/
theorem sum_rev (f : A → ℝ) : ∑ a, T.mult a * f (T.rev a) = ∑ a, T.mult a * f a := by
  rw [T.sum_mult (fun a => f (T.rev a)), T.sum_mult f]
  calc ∑ c, f (T.rev (T.fst c)) = ∑ c, f (T.rev (T.fst (T.swap c))) :=
        (Equiv.sum_comp T.swap fun c => f (T.rev (T.fst c))).symm
    _ = ∑ c, f (T.fst (T.rot (T.rot c))) :=
        Finset.sum_congr rfl fun c _ => by rw [T.fst_swap, T.fst_rot_rot]
    _ = ∑ c, f (T.fst (T.rot c)) := Equiv.sum_comp T.rot fun c => f (T.fst (T.rot c))
    _ = ∑ c, f (T.fst c) := Equiv.sum_comp T.rot fun c => f (T.fst c)

variable [DecidableEq I]

/-- The degree in the link of the vertex `i`, extended by zero. -/
def weight (i : I) (a : A) : ℝ := if T.src a = i then T.mult a else 0

/-- The link of each vertex is connected and the first positive eigenvalue of its normalized Laplace
operator is at least `lam` (for `lam > 0`): a function `f` on the link with mean zero satisfies
`lam * ∑ deg(a) f(a)² ≤ ∑ (f(a) - f(b))²`, where the second sum is over the edges of the link. Each
edge of the link belongs to two ordered triangles, which gives the factor `1 / 2`. -/
def HasGap (lam : ℝ) : Prop :=
  ∀ (i : I) (f : A → ℝ),
    (∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * f a = 0) →
    lam * ∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * f a ^ 2 ≤
      (∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        (f (T.fst c) - f (T.snd c)) ^ 2) / 2

omit [Fintype A] in
theorem weight_nonneg (i : I) (a : A) : 0 ≤ T.weight i a := by
  unfold weight
  split_ifs
  · exact T.mult_nonneg a
  · exact le_rfl

theorem sum_weight_pos (c : C) : 0 < ∑ a, T.weight (T.src (T.fst c)) a := by
  refine Finset.sum_pos' (fun a _ => T.weight_nonneg _ a) ⟨T.fst c, Finset.mem_univ _, ?_⟩
  unfold weight
  rw [if_pos rfl]
  exact T.mult_pos c

theorem sum_weight (i : I) (f : A → ℝ) :
    ∑ a, T.weight i a * f a =
      ∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * f a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold weight
  split_ifs
  · rfl
  · exact zero_mul _

variable {T} in
/-- The spectral gap for functions with values in a Euclidean space. -/
theorem HasGap.vector {lam : ℝ} (hg : T.HasGap lam) (i : I) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (w : A → V)
    (hw : ∑ a, T.weight i a • w a = 0) :
    lam * ∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * ‖w a‖ ^ 2 ≤
      (∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        ‖w (T.fst c) - w (T.snd c)‖ ^ 2) / 2 := by
  have e := stdOrthonormalBasis ℝ V
  have k : ∀ n, lam * ∑ a ∈ Finset.univ.filter (fun a => T.src a = i),
        T.mult a * (inner ℝ (e n) (w a)) ^ 2 ≤
      (∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        (inner ℝ (e n) (w (T.fst c)) - inner ℝ (e n) (w (T.snd c))) ^ 2) / 2 := by
    intro n
    refine hg i (fun a => inner ℝ (e n) (w a)) ?_
    rw [← T.sum_weight i (fun a => inner ℝ (e n) (w a))]
    have z := congrArg (fun v => (inner ℝ (e n) v : ℝ)) hw
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at z
    exact z
  have l : ∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * ‖w a‖ ^ 2 =
      ∑ n, ∑ a ∈ Finset.univ.filter (fun a => T.src a = i),
        T.mult a * (inner ℝ (e n) (w a)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, e.sum_sq_inner_right]
  have r : ∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        ‖w (T.fst c) - w (T.snd c)‖ ^ 2 =
      ∑ n, ∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        (inner ℝ (e n) (w (T.fst c)) - inner ℝ (e n) (w (T.snd c))) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_sq_inner_right (w (T.fst c) - w (T.snd c))]
    exact Finset.sum_congr rfl fun n _ => by rw [inner_sub_right]
  rw [l, r, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun n _ => k n

end Weights

section Maps

variable {Y : Type*} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]

/-- An equivariant map from the vertices to `Y` is given by the images `y i` of the chosen vertices.
This is the image of the end of the edge `a`. -/
def pt (y : I → Y) (a : A) : Y := T.el a • y (T.tgt a)

theorem dist_rev (y z : I → Y) (a : A) :
    dist (z (T.src (T.rev a))) (T.pt y (T.rev a)) = dist (y (T.src a)) (T.pt z a) := by
  unfold pt
  rw [T.src_rev, T.tgt_rev, T.el_rev, ← dist_smul (T.el a) (z (T.tgt a)), smul_inv_smul,
    dist_comm]

variable [Fintype A] [Fintype C] [DecidableEq A]

/-- The sum over the edges `a` of the squares of the distances from the image under `z` of the
start of `a` to the image under `y` of its end. -/
def mixed (y z : I → Y) : ℝ := ∑ a, T.mult a * dist (z (T.src a)) (T.pt y a) ^ 2

/-- The energy of an equivariant map. -/
def energy (y : I → Y) : ℝ := T.mixed y y

omit [IsIsometricSMul Γ Y] in
theorem mixed_nonneg (y z : I → Y) : 0 ≤ T.mixed y z :=
  Finset.sum_nonneg fun a _ => mul_nonneg (T.mult_nonneg a) (sq_nonneg _)

omit [IsIsometricSMul Γ Y] in
theorem energy_nonneg (y : I → Y) : 0 ≤ T.energy y := T.mixed_nonneg y y

theorem mixed_comm (y z : I → Y) : T.mixed y z = T.mixed z y := by
  refine (T.sum_rev fun a => dist (z (T.src a)) (T.pt y a) ^ 2).symm.trans ?_
  exact Finset.sum_congr rfl fun a _ => by simp only [T.dist_rev]

omit [IsIsometricSMul Γ Y] in
theorem term_le (y z : I → Y) (c : C) :
    dist (z (T.src (T.fst c))) (T.pt y (T.fst c)) ^ 2 ≤ T.mixed y z := by
  unfold mixed
  rw [T.sum_mult fun a => dist (z (T.src a)) (T.pt y a) ^ 2]
  exact Finset.single_le_sum
    (f := fun c => dist (z (T.src (T.fst c))) (T.pt y (T.fst c)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ c)

/-- The energy is also the sum over the edges of all links. -/
theorem sum_corner (y : I → Y) :
    ∑ c, dist (T.pt y (T.fst c)) (T.pt y (T.snd c)) ^ 2 = T.energy y := by
  have each : ∀ c, dist (T.pt y (T.fst c)) (T.pt y (T.snd c)) =
      dist (y (T.src (T.fst (T.rot c)))) (T.pt y (T.fst (T.rot c))) := by
    intro c
    unfold pt
    rw [T.fst_rot, T.src_thd, T.tgt_thd, T.el_thd, mul_smul,
      ← dist_smul (T.el (T.fst c)) (y (T.tgt (T.fst c))), smul_inv_smul]
  unfold energy mixed
  rw [T.sum_mult fun a => dist (y (T.src a)) (T.pt y a) ^ 2]
  refine (Finset.sum_congr rfl fun c _ => by rw [each c]).trans ?_
  exact Equiv.sum_comp T.rot fun c => dist (y (T.src (T.fst c))) (T.pt y (T.fst c)) ^ 2

variable [Fintype I] [DecidableEq I] [CompleteSpace Y] [Nonempty Y]

/-- The barycentres `z i` of the images of the neighbours. -/
theorem exists_average (h : IsHadamard Y) (hT : ∀ b : Y, HasEuclideanTangent b) {lam : ℝ}
    (hg : T.HasGap lam) (hI : ∀ i, ∃ c, T.src (T.fst c) = i) (y : I → Y) :
    ∃ z : I → Y, lam * T.mixed y z ≤ T.energy y / 2 := by
  have ex : ∀ i, ∃ b, ∀ x, IsHadamard.spread (T.weight i) (T.pt y) b ≤
      IsHadamard.spread (T.weight i) (T.pt y) x := by
    intro i
    obtain ⟨c, rfl⟩ := hI i
    exact h.exists_barycentre _ (T.weight_nonneg _) (T.sum_weight_pos c) _
  choose z hz using ex
  refine ⟨z, ?_⟩
  have loc : ∀ i, lam * ∑ a ∈ Finset.univ.filter (fun a => T.src a = i),
        T.mult a * dist (z i) (T.pt y a) ^ 2 ≤
      (∑ c ∈ Finset.univ.filter (fun c => T.src (T.fst c) = i),
        dist (T.pt y (T.fst c)) (T.pt y (T.snd c)) ^ 2) / 2 := by
    intro i
    obtain ⟨V, iV1, iV2, iV3, w, w1, w2, w3⟩ :=
      h.exists_tangent_vectors (hT (z i)) (T.weight i) (T.weight_nonneg i) (T.pt y) (hz i)
    have k := hg.vector i w w3
    have e : ∑ a ∈ Finset.univ.filter (fun a => T.src a = i),
          T.mult a * dist (z i) (T.pt y a) ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a => T.src a = i), T.mult a * ‖w a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [w1, dist_comm]
    rw [e]
    refine k.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) zero_le_two)
    exact pow_le_pow_left₀ (norm_nonneg _) (w2 (T.fst c) (T.snd c)) 2
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => loc i
  rw [← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_fiberwise Finset.univ (fun c => T.src (T.fst c))
      (fun c => dist (T.pt y (T.fst c)) (T.pt y (T.snd c)) ^ 2), T.sum_corner] at s
  have e : T.mixed y z = ∑ i, ∑ a ∈ Finset.univ.filter (fun a => T.src a = i),
      T.mult a * dist (z i) (T.pt y a) ^ 2 := by
    refine (Finset.sum_fiberwise Finset.univ T.src
      (fun a => T.mult a * dist (z (T.src a)) (T.pt y a) ^ 2)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [e]
  exact s

/-- One step: the energy drops by the factor `1 / (2 * lam)`, and no point moves far. -/
theorem exists_step (h : IsHadamard Y) (hT : ∀ b : Y, HasEuclideanTangent b) {lam : ℝ}
    (hlam : 1 / 2 < lam) (hg : T.HasGap lam) (hI : ∀ i, ∃ c, T.src (T.fst c) = i) (y : I → Y) :
    ∃ p : I → Y, T.energy p ≤ 1 / (2 * lam) * T.energy y ∧
      ∀ i, dist (y i) (p i) ^ 2 ≤ T.energy y := by
  obtain ⟨z, hz⟩ := T.exists_average h hT hg hI y
  have D0 := T.mixed_nonneg y z
  have hD : T.mixed y z ≤ 1 / (2 * lam) * T.energy y := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    linarith
  have hDE : T.mixed y z ≤ T.energy y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlam.le) D0]
  choose p hp using fun i => h.exists_isMid (y i) (z i)
  refine ⟨p, ?_, fun i => ?_⟩
  · have each : ∀ a, T.mult a * dist (p (T.src a)) (T.pt p a) ^ 2 ≤
        (T.mult a * dist (z (T.src a)) (T.pt y a) ^ 2 +
          T.mult a * dist (y (T.src a)) (T.pt z a) ^ 2) / 2 := by
      intro a
      have m : IsHadamard.IsMid (T.pt y a) (T.pt z a) (T.pt p a) := by
        unfold pt
        exact ⟨by rw [dist_smul, dist_smul]; exact (hp _).1,
          by rw [dist_smul, dist_smul]; exact (hp _).2⟩
      have k := mul_le_mul_of_nonneg_left (h.dist_mid_mid_sq_le (hp (T.src a)) m)
        (T.mult_nonneg a)
      linarith
    have s := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => each a
    rw [← Finset.sum_div, Finset.sum_add_distrib] at s
    have s' : T.energy p ≤ (T.mixed y z + T.mixed z y) / 2 := s
    rw [← T.mixed_comm y z] at s'
    linarith
  · obtain ⟨c, rfl⟩ := hI i
    have t1 : dist (y (T.src (T.fst c))) (T.pt y (T.fst c)) ^ 2 ≤ T.energy y := T.term_le y y c
    have t2 := T.term_le y z c
    have t3 := dist_triangle_right (y (T.src (T.fst c))) (z (T.src (T.fst c)))
      (T.pt y (T.fst c))
    have t4 := pow_le_pow_left₀ dist_nonneg t3 2
    rw [(hp (T.src (T.fst c))).1]
    nlinarith [sq_nonneg (dist (y (T.src (T.fst c))) (T.pt y (T.fst c)) -
      dist (z (T.src (T.fst c))) (T.pt y (T.fst c)))]

/-- There is an equivariant map that is constant along the edges of all triangles. -/
theorem exists_constant (h : IsHadamard Y) (hT : ∀ b : Y, HasEuclideanTangent b) {lam : ℝ}
    (hlam : 1 / 2 < lam) (hg : T.HasGap lam) (hI : ∀ i, ∃ c, T.src (T.fst c) = i) :
    ∃ y : I → Y, ∀ c, y (T.src (T.fst c)) = T.pt y (T.fst c) := by
  choose F F1 F2 using T.exists_step h hT hlam hg hI
  obtain ⟨y₀⟩ : Nonempty (I → Y) := inferInstance
  obtain ⟨u, u0, us⟩ : ∃ u : ℕ → I → Y, u 0 = y₀ ∧ ∀ n, u (n + 1) = F (u n) :=
    ⟨fun n => F^[n] y₀, rfl, fun n => Function.iterate_succ_apply' F n y₀⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (2 * lam) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by
    rw [hκ]
    exact one_div_pos.2 (by linarith)
  have κ1 : κ < 1 := by
    rw [hκ, div_lt_one (by linarith)]
    linarith
  have En : ∀ n, T.energy (u n) ≤ κ ^ n * T.energy y₀ := by
    intro n
    induction n with
    | zero => rw [u0, pow_zero, one_mul]
    | succ n ih =>
      rw [us]
      calc T.energy (F (u n)) ≤ κ * T.energy (u n) := by rw [hκ]; exact F1 (u n)
        _ ≤ κ * (κ ^ n * T.energy y₀) := mul_le_mul_of_nonneg_left ih κ0.le
        _ = κ ^ (n + 1) * T.energy y₀ := by ring
  have small : ∀ n (x : ℝ), 0 ≤ x → x ^ 2 ≤ T.energy (u n) → x ≤ √(T.energy y₀) * √κ ^ n := by
    intro n x hx hx2
    refine (sq_le_sq₀ hx (by positivity)).1 ((hx2.trans (En n)).trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (T.energy_nonneg y₀), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt κ0.le, mul_comm]
  have hs : √κ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact κ1
  have cau : ∀ i, CauchySeq fun n => u n i := fun i =>
    cauchySeq_of_le_geometric (√κ) (√(T.energy y₀)) hs fun n =>
      small n _ dist_nonneg (by rw [us]; exact F2 (u n) i)
  choose l hl using fun i => cauchySeq_tendsto_of_complete (cau i)
  refine ⟨l, fun c => ?_⟩
  have lim : Tendsto (fun n => dist (u n (T.src (T.fst c))) (T.pt (u n) (T.fst c))) atTop
      (𝓝 (dist (l (T.src (T.fst c))) (T.pt l (T.fst c)))) :=
    (hl _).dist ((hl _).const_smul _)
  have zero : Tendsto (fun n => dist (u n (T.src (T.fst c))) (T.pt (u n) (T.fst c))) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg)
      (fun n => small n _ dist_nonneg (T.term_le (u n) (u n) c)) ?_
    have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg κ) hs).const_mul
      (√(T.energy y₀))
    rwa [mul_zero] at g
  exact dist_eq_zero.1 (tendsto_nhds_unique lim zero)

end Maps

section FixedPoint

variable {Y : Type*} [MulAction Γ Y]

variable {T} in
theorem Reach.eq_smul {y : I → Y} (hy : ∀ c, y (T.src (T.fst c)) = T.pt y (T.fst c)) {i j : I}
    {g : Γ} (r : T.Reach i j g) : y i = g • y j := by
  induction r with
  | refl i => rw [one_smul]
  | @step a j g hc _ ih =>
    obtain ⟨c, rfl⟩ := hc
    calc y (T.src (T.fst c)) = T.el (T.fst c) • y (T.tgt (T.fst c)) := hy c
      _ = (T.el (T.fst c) * g) • y j := by rw [mul_smul, ← ih]

/-- **Fixed points from the spectral gap** (M.-T. Wang; H. Izeki and S. Nayatani). Let `Γ` act on a
complex of dimension two, freely on vertices and with finitely many orbits of simplices, so that
each vertex lies in a triangle and edges of triangles lead from some vertex to all its translates.
If every link is connected and its first positive eigenvalue is at least `lam > 1/2`, then `Γ` has a
fixed point in every complete Hadamard space with Euclidean tangent spaces on which it acts by
isometries. -/
theorem exists_fixedPoint [MetricSpace Y] [IsIsometricSMul Γ Y] [Fintype I] [Fintype A] [Fintype C]
    [DecidableEq I] [DecidableEq A] [CompleteSpace Y] [Nonempty Y] (h : IsHadamard Y)
    (hT : ∀ b : Y, HasEuclideanTangent b) {lam : ℝ} (hlam : 1 / 2 < lam) (hg : T.HasGap lam)
    (hI : ∀ i, ∃ c, T.src (T.fst c) = i) (i : I) (hr : ∀ g : Γ, T.Reach i i g) :
    ∃ x : Y, ∀ g : Γ, g • x = x := by
  obtain ⟨y, hy⟩ := T.exists_constant h hT hlam hg hI
  exact ⟨y i, fun g => ((hr g).eq_smul hy).symm⟩

end FixedPoint

end TriangleSystem

end SmoothCAT

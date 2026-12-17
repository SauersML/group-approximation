import GroupApproximation.Aspherical.PathsOver

/-!
# Complexes that look like a circle to spaces of paths

Let `rel` be a family of words in a letter `x = none` and letters `y_s = some s`.
`IsTwisted rel` says: in every group with a commutative normal subgroup `N`, for every value of `x`
in the group, the equations `rel r = d r` with right sides in `N` have exactly one solution `y_s` in
`N`.  In other words, the matrix of the Fox derivatives by the letters `y_s` is invertible over the
ring of Laurent polynomials in `x`, and the infinite cyclic covering of `PC rel` is acyclic.

An example is `y² · (x y x⁻¹) · y⁻¹ · (x y x⁻¹)⁻¹`, see `isTwisted_knot`.  Its group is not the
group of the integers (not proved here).

**Theorem** (`isCircleLike_complex`).  Let `f₀ : PC rel → Circle` be the map that goes once around
the circle on `x` and is constant on all `y_s`.  Let `a, b : Circle → M` be any maps, and let `Φ` be
a map from `PC rel` to the space of paths from `a z` to `b z`, over a map homotopic to `f₀`.  Then
`Φ` factors through `f₀` up to homotopy.

The proof uses the relators only, no homology and no theorem of Hurewicz or Whitehead.

1. The loops of the letters `y_s` have a contractible image in the circle.  Such loops commute and
   form a normal subgroup, and they solve the equations `rel r = 1`.  So they are contractible.
2. After a homotopy the loops of the `y_s` are constant.  Two maps with the same loops differ by one
   sphere for each relator.  A homotopy that moves the loop of `y_s` around a sphere `e s` changes
   the disc of `r` by the word `rel r`, now read in the fundamental group of the space of free
   loops.  There the spheres form a commutative normal subgroup, so the equations can be solved.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace GroupApproximation.Aspherical

open CategoryTheory Topology
open GroupApproximation.HopfDegreeOne
open GroupApproximation.HopfDegreeOne.CommSphere
open GroupApproximation.Aspherical.PathsOver
open scoped unitInterval

noncomputable section

variable {S R : Type} {rel : R → List (Option S × Bool)}

/-- The value `x` for the letter `none`, and `c s` for `some s`. -/
def withLetter {Γ : Type} [Group Γ] {N : Subgroup Γ} (x : Γ) (c : S → N) : Option S → Γ
  | none => x
  | some s => c s

/-- In every group with a commutative normal subgroup `N`, and for every value of the letter `none`,
the equations `rel r = d r` have exactly one solution in `N`. -/
def IsTwisted (rel : R → List (Option S × Bool)) : Prop :=
  ∀ (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal], (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
    ∀ (x : Γ) (d : R → N), ∃! c : S → N, ∀ r, wordValue (withLetter x c) (rel r) = d r

/-- If all letters `y_s` have the value `1`, then the words have the value `1`. -/
theorem wordValue_one_of_twisted (hrel : IsTwisted rel) {Γ : Type} [Group Γ] (N : Subgroup Γ)
    (x : Γ) (r : R) : wordValue (withLetter x fun _ : S => (1 : N)) (rel r) = 1 := by
  obtain ⟨c, hc, -⟩ := hrel Γ ⊥ (fun u hu v hv => by
    rw [Subgroup.mem_bot.1 hu, Subgroup.mem_bot.1 hv]) x fun _ => 1
  have h : withLetter x (fun _ : S => (1 : N)) = withLetter x c := by
    funext o
    rcases o with _ | s
    · rfl
    · exact (Subgroup.mem_bot.1 (c s).2).symm
  exact (congrArg (fun k => wordValue k (rel r)) h).trans (hc r)

/-- The word `y² · (x y x⁻¹) · y⁻¹ · (x y x⁻¹)⁻¹`. -/
def knotWord : Unit → List (Option Unit × Bool) := fun _ =>
  [(some (), true), (some (), true), (none, true), (some (), true), (none, false), (some (), false),
    (none, true), (some (), false), (none, false)]

theorem wordValue_knot {Γ : Type} [Group Γ] {N : Subgroup Γ} (hn : N.Normal)
    (hN : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u) (x : Γ) (c : Unit → N) (r : Unit) :
    wordValue (withLetter x c) (knotWord r) = c () := by
  have h : ∀ y ∈ N, y * (y * (x * (y * (x⁻¹ * (y⁻¹ * (x * (y⁻¹ * (x⁻¹ * 1)))))))) = y := by
    intro y hy
    have h₁ := hN _ (hn.conj_mem y hy x) _ (N.inv_mem hy)
    calc y * (y * (x * (y * (x⁻¹ * (y⁻¹ * (x * (y⁻¹ * (x⁻¹ * 1))))))))
        = y * (y * ((x * y * x⁻¹) * y⁻¹) * (x * y * x⁻¹)⁻¹) := by group
      _ = y * (y * (y⁻¹ * (x * y * x⁻¹)) * (x * y * x⁻¹)⁻¹) := by rw [h₁]
      _ = y := by group
  exact h (c ()) (c ()).2

theorem isTwisted_knot : IsTwisted knotWord := by
  intro Γ _ N hn hN x d
  refine ⟨d, fun r => wordValue_knot hn hN x d r, fun c hc => funext fun r => Subtype.ext ?_⟩
  exact (wordValue_knot hn hN x c r).symm.trans (hc r)

/-! ## 1. The loops of the letters `y_s` -/

section Loops

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {a b : C(B, M)}

theorem homotopic_refl_of_twisted (hrel : IsTwisted rel) {q : PathsOver a b}
    (g : Option S → Path q q) (hg : ∀ s, loopClass (g (some s)) ∈ nullLoops q)
    (d : ∀ r, Path (wordPath g (rel r)) (Path.refl q)) (s : S) :
    (g (some s)).Homotopic (Path.refl q) := by
  -- the classes of the loops, and the constant loops, solve the same equations
  let c : S → nullLoops q := fun s => ⟨loopClass (g (some s)), hg s⟩
  have hc : withLetter (loopClass (g none)) c = fun o => loopClass (g o) := by
    funext o
    rcases o with _ | s
    · rfl
    · rfl
  have h₁ : ∀ r, wordValue (withLetter (loopClass (g none)) c) (rel r) = 1 := fun r =>
    (congrArg (fun k => wordValue k (rel r)) hc).trans ((wordValue_loopClass g (rel r)).trans
      (loopClass_eq_of_homotopic (homotopic_of_path (d r))))
  have h₂ : c = fun _ => 1 := (hrel _ (nullLoops q) (nullLoops_comm q) (loopClass (g none))
    fun _ => 1).unique h₁ fun r => wordValue_one_of_twisted hrel (nullLoops q) _ r
  exact homotopic_of_loopClass_eq (congrArg Subtype.val (congrFun h₂ s))

end Loops

/-! ## 2. The spheres -/

section Spheres

variable {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The loops at `y`, as points of the space of free loops. -/
def fibreAt (y : Y) : C(Path y y, PathsOver (ContinuousMap.id Y) (ContinuousMap.id Y)) :=
  fibre (a := ContinuousMap.id Y) (b := ContinuousMap.id Y) y

/-- The constant loop, as a point of the space of free loops. -/
def constAt (y : Y) : PathsOver (ContinuousMap.id Y) (ContinuousMap.id Y) :=
  fibreAt y (Path.refl y)

/-- A loop at the loop `p` in the space of loops, read as a loop in the space of free loops. -/
def transpose {p : Path y y} (κ : Path p p) : Path (constAt y) (constAt y) where
  toFun := PathsOver.family (a := ContinuousMap.id Y) (b := ContinuousMap.id Y) p.toContinuousMap
    (fun x : I × I => κ x.2 x.1) ((continuous_uncurry_path κ.continuous).comp continuous_swap)
    (fun t => congrArg (fun q : Path y y => q t) κ.source)
    fun t => congrArg (fun q : Path y y => q t) κ.target
  continuous_toFun := map_continuous _
  source' := PathsOver.ext p.source fun u => (κ u).source
  target' := PathsOver.ext p.target fun u => (κ u).target

/-- The loop `ℓ` for `x`, and constant loops for the `y_s`. -/
def circleLetters (ℓ : Path y y) : Option S → Path y y
  | none => ℓ
  | some _ => Path.refl y

/-- The loop `ℓ` stays, and the constant loop of `y_s` moves around the sphere `e s`. -/
def moves (ℓ : Path y y) (e : S → Path (Path.refl y) (Path.refl y)) :
    ∀ o : Option S, Path (circleLetters ℓ o) (circleLetters ℓ o)
  | none => Path.refl ℓ
  | some s => e s

/-- The class of a sphere belongs to the commutative normal subgroup. -/
theorem loopClass_transpose_mem (e : Path (Path.refl y) (Path.refl y)) :
    loopClass (transpose e) ∈ nullLoops (constAt y) :=
  loopClass_mem_nullLoops.2 (homotopic_of_apply_eq fun _ => rfl)

theorem continuous_flip (q : Path (Path.refl y) (Path.refl y)) :
    Continuous fun x : I × I => q x.2 x.1 :=
  (continuous_uncurry_path q.continuous).comp continuous_swap

/-- One line of the square of a sphere, read in the other direction. -/
def flipLine (q : Path (Path.refl y) (Path.refl y)) (u : I) : Path y y where
  toFun t := q t u
  continuous_toFun := (continuous_flip q).comp (continuous_const.prodMk continuous_id)
  source' := congrArg (fun p : Path y y => p u) q.source
  target' := congrArg (fun p : Path y y => p u) q.target

theorem continuous_flipLine (q : Path (Path.refl y) (Path.refl y)) : Continuous (flipLine q) :=
  Path.continuous_uncurry_iff.mp (continuous_flip q)

/-- The square of a sphere, read in the other direction. -/
def flipSphere (q : Path (Path.refl y) (Path.refl y)) : Path (Path.refl y) (Path.refl y) where
  toFun := flipLine q
  continuous_toFun := continuous_flipLine q
  source' := Path.ext (funext fun t => (q t).source)
  target' := Path.ext (funext fun t => (q t).target)

theorem homotopic_transpose_flip (q : Path (Path.refl y) (Path.refl y)) :
    (q.map (fibreAt y).continuous).Homotopic (transpose (flipSphere q)) := by
  refine homotopic_of_apply_eq fun t => PathsOver.ext ?_ fun u => ?_
  · exact (rfl : y = y)
  · exact (rfl : q t u = q t u)

/-- A loop at the constant loop, with contractible image in `Y`, is homotopic to a loop of loops
at `y`. -/
theorem exists_loop_at (L : Path (constAt y) (constAt y))
    (h : (L.map (proj (ContinuousMap.id Y) (ContinuousMap.id Y)).continuous).Homotopic
      (Path.refl (proj (ContinuousMap.id Y) (ContinuousMap.id Y) (constAt y)))) :
    ∃ q : Path (Path.refl y) (Path.refl y), L.Homotopic (q.map (fibreAt y).continuous) :=
  exists_loop_of_null (a := ContinuousMap.id Y) (b := ContinuousMap.id Y) (β := y)
    (p := Path.refl y) L h

/-- Every element of this subgroup is the class of a sphere. -/
theorem exists_sphere_of_mem
    {v : (FundamentalGroup (PathsOver (ContinuousMap.id Y) (ContinuousMap.id Y)) (constAt y))ᵐᵒᵖ}
    (hv : v ∈ nullLoops (constAt y)) :
    ∃ e : Path (Path.refl y) (Path.refl y), loopClass (transpose e) = v := by
  obtain ⟨L, rfl⟩ := LoopSpace.exists_loopClass v
  obtain ⟨q, hq⟩ := exists_loop_at L (loopClass_mem_nullLoops.1 hv)
  exact ⟨flipSphere q,
    (loopClass_eq_of_homotopic (hq.trans (homotopic_transpose_flip q))).symm⟩

/-- Let the word `w` in the spheres `e s` have the class of the sphere `E`.  Then there is a disc
`D` for `w` such that the motion of the word, followed by `D`, is `D` followed by `E`. -/
theorem exists_disc (ℓ : Path y y) (e : S → Path (Path.refl y) (Path.refl y))
    (w : List (Option S × Bool)) (E : Path (Path.refl y) (Path.refl y))
    (h : loopClass (wordPath (fun o => transpose (moves ℓ e o)) w) = loopClass (transpose E)) :
    ∃ D : Path (wordPath (circleLetters (S := S) ℓ) w) (Path.refl y),
      ((wordHomotopy (moves ℓ e) w).trans D).Homotopic (D.trans E) := by
  let G : Option S → Path (constAt y) (constAt y) := fun o => transpose (moves ℓ e o)
  obtain ⟨H⟩ : (wordPath G w).Homotopic (transpose E) := homotopic_of_loopClass_eq h
  have hw : ∀ t u, run (wordPath G w t) u = wordHomotopy (moves ℓ e) w u t := by
    intro t u
    rw [wordHomotopy_apply]
    exact wordPath_map (f := fun q => run q u) (g := G) (g' := fun o => moves ℓ e o u) rfl
      (fun _ _ => rfl) w t
  have h₀ : ∀ t u, run (H (0, t)) u = wordHomotopy (moves ℓ e) w u t := fun t u =>
    (congrArg (fun q => run q u) (ContinuousMap.HomotopyWith.apply_zero H t)).trans (hw t u)
  have h₁ : ∀ t u, run (H (1, t)) u = E u t := fun t u =>
    congrArg (fun q => run q u) (ContinuousMap.HomotopyWith.apply_one H t)
  have hc : Continuous fun x : (I × I) × I => run (H (x.1.1, x.2)) x.1.2 :=
    continuous_run.comp (((map_continuous H).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
  let P : I × I → Path y y := fun x =>
    { toFun := fun t => run (H (x.1, t)) x.2
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := congrArg (fun q => run q x.2) (Path.Homotopy.source H x.1)
      target' := congrArg (fun q => run q x.2) (Path.Homotopy.target H x.1) }
  let F : C(I × I, Path y y) := ⟨P, Path.continuous_uncurry_iff.mp hc⟩
  let D : Path (wordPath (circleLetters (S := S) ℓ) w) (Path.refl y) :=
    { toFun := fun v => F (v, 0)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := Path.ext (funext fun t => (h₀ t 0).trans
        (congrArg (fun q : Path y y => q t) (wordHomotopy (moves ℓ e) w).source))
      target' := Path.ext (funext fun t => (h₁ t 0).trans
        (congrArg (fun q : Path y y => q t) E.source)) }
  refine ⟨D, homotopic_around_square (wordHomotopy (moves ℓ e) w) D D E F
    (fun u => Path.ext (funext fun t => h₀ t u)) (fun u => Path.ext (funext fun t => h₁ t u))
    (fun _ => rfl) fun v => Path.ext (funext fun t => ?_)⟩
  exact (H (v, t)).2.2.trans (H (v, t)).2.1.symm

theorem quotient_conj {P : Type} [TopologicalSpace P] {w c : P}
    (δ δ' D : Path.Homotopic.Quotient w c) (W : Path.Homotopic.Quotient w w)
    (h₁ : W.trans D = D.trans (δ'.symm.trans δ))
    (h₂ : (δ'.symm.trans δ).trans (D.symm.trans δ') =
      (D.symm.trans δ').trans (δ'.symm.trans δ)) : δ = W.trans δ' := by
  have a₁ : ∀ ε : Path.Homotopic.Quotient w c, D.trans (D.symm.trans ε) = ε := fun ε => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have a₂ : δ'.trans (δ'.symm.trans δ) = δ := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  calc δ = D.trans (D.symm.trans δ) := (a₁ δ).symm
    _ = D.trans ((δ'.symm.trans δ).trans (D.symm.trans δ')) := by
        rw [h₂, Path.Homotopic.Quotient.trans_assoc D.symm, a₂]
    _ = (W.trans D).trans (D.symm.trans δ') := by
        rw [h₁, Path.Homotopic.Quotient.trans_assoc D]
    _ = W.trans δ' := by rw [Path.Homotopic.Quotient.trans_assoc W, a₁]

/-- **Two maps with the same loops, constant on the `y_s`, are homotopic.** -/
theorem homotopic_out_of_twisted (hrel : IsTwisted rel) (ℓ : Path y y)
    (d d' : ∀ r, Path (wordPath (circleLetters (S := S) ℓ) (rel r)) (Path.refl y)) :
    (PC.out (circleLetters (S := S) ℓ) d).Homotopic (PC.out (circleLetters (S := S) ℓ) d') := by
  -- spheres `e s` for which the word `rel r` is the difference of the two discs of `r`
  obtain ⟨c, hc, -⟩ := hrel _ (nullLoops (constAt y)) (nullLoops_comm (constAt y))
    (loopClass (transpose (Path.refl ℓ)))
    fun r => ⟨loopClass (transpose ((d' r).symm.trans (d r))), loopClass_transpose_mem _⟩
  have hex : ∀ s, ∃ e : Path (Path.refl y) (Path.refl y), loopClass (transpose e) = c s :=
    fun s => exists_sphere_of_mem (c s).2
  choose e he using hex
  have hc' : withLetter (loopClass (transpose (Path.refl ℓ))) c =
      fun o => loopClass (transpose (moves ℓ e o)) := by
    funext o
    rcases o with _ | s
    · rfl
    · exact (he s).symm
  refine PC.homotopic_out (g := circleLetters (S := S) ℓ) (g' := circleLetters (S := S) ℓ)
    (moves ℓ e) fun r => ?_
  obtain ⟨D, hD⟩ := exists_disc ℓ e (rel r) ((d' r).symm.trans (d r))
    ((wordValue_loopClass (fun o => transpose (moves ℓ e o)) (rel r)).symm.trans
      ((congrArg (fun k => wordValue k (rel r)) hc').symm.trans (hc r)))
  have h₁ := Path.Homotopic.Quotient.eq.mpr hD
  have h₂ := Path.Homotopic.Quotient.eq.mpr
    (homotopic_swap_loops ((d' r).symm.trans (d r)) (D.symm.trans (d' r)))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₁ h₂
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans]
  exact quotient_conj _ _ _ _ h₁ h₂

end Spheres

/-! ## 3. Maps to the circle -/

/-- The map goes once around the circle on `x` and is constant on the `y_s`. -/
def IsWinding (f₀ : C(PC rel, Circle)) : Prop :=
  (∀ t : I, f₀ (PC.loop rel none t) = Circle.exp (2 * Real.pi * t)) ∧
    ∀ (s : S) (t : I), f₀ (PC.loop rel (some s) t) = 1

theorem IsWinding.map_pt {f₀ : C(PC rel, Circle)} (h : IsWinding f₀) : f₀ (PC.pt rel) = 1 := by
  have h₁ := h.1 0
  rw [(PC.loop rel none).source] at h₁
  rw [h₁]
  show Circle.exp (2 * Real.pi * 0) = 1
  rw [mul_zero, Circle.exp_zero]

/-- The interval, wound once around the circle. -/
def around : C(I, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t),
  Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

theorem around_zero : around 0 = 1 := by
  show Circle.exp (2 * Real.pi * 0) = 1
  rw [mul_zero, Circle.exp_zero]

theorem around_one : around 1 = 1 := by
  show Circle.exp (2 * Real.pi * 1) = 1
  rw [mul_one, Circle.exp_two_pi]

theorem around_surjective : Function.Surjective around := by
  intro z
  have hπ := Real.pi_pos
  have h₁ := Complex.neg_pi_lt_arg (z : ℂ)
  have h₂ := Complex.arg_le_pi (z : ℂ)
  have h₃ : 0 < 2 * Real.pi := by linarith
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi → Circle.exp θ = z → ∃ t, around t = z := by
    intro θ h₀ h₁ h
    refine ⟨⟨θ / (2 * Real.pi), div_nonneg h₀ h₃.le, (div_le_one h₃).2 h₁⟩, ?_⟩
    have hπ' := Real.pi_ne_zero
    have h₄ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    show Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = z
    rw [h₄, h]
  rcases le_total 0 (Complex.arg (z : ℂ)) with h | h
  · exact key _ h (by linarith) (Circle.exp_arg z)
  · refine key (Complex.arg (z : ℂ) + 2 * Real.pi) (by linarith) (by linarith) ?_
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]

theorem around_eq {s t : I} (h : around s = around t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ s = 1 ∧ t = 0 := by
  have h' : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  have h₃ : (2 * Real.pi) ≠ 0 := by
    have := Real.pi_pos
    linarith
  have h₄ : (s : ℝ) = t + m := by
    refine mul_left_cancel₀ h₃ ?_
    rw [hm]
    ring
  have hs₀ := s.2.1
  have hs₁ := s.2.2
  have ht₀ := t.2.1
  have ht₁ := t.2.2
  have m₁ : (-1 : ℝ) ≤ m := by linarith
  have m₂ : (m : ℝ) ≤ 1 := by linarith
  have m₃ : (-1 : ℤ) ≤ m := by exact_mod_cast m₁
  have m₄ : m ≤ (1 : ℤ) := by exact_mod_cast m₂
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at h₄
    refine Or.inr (Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
    · show (s : ℝ) = 0
      linarith
    · show (t : ℝ) = 1
      linarith
  · push_cast at h₄
    exact Or.inl (Subtype.ext (by linarith))
  · push_cast at h₄
    refine Or.inr (Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
    · show (s : ℝ) = 1
      linarith
    · show (t : ℝ) = 0
      linarith

/-- A loop is a map from the circle. -/
theorem exists_circle_map {Y : Type} [TopologicalSpace Y] {y : Y} (ℓ : Path y y) :
    ∃ G : C(Circle, Y), ∀ t, G (around t) = ℓ t := by
  have hq : IsQuotientMap around := IsClosedMap.isQuotientMap
    around.continuous.isClosedMap around.continuous around_surjective
  have h : ∀ s t, around s = around t → ℓ.toContinuousMap s = ℓ.toContinuousMap t := by
    intro s t hst
    rcases around_eq hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ℓ.source.trans ℓ.target.symm
    · exact ℓ.target.trans ℓ.source.symm
  exact ⟨hq.lift ℓ.toContinuousMap fun s t hst => h s t hst,
    fun t => DFunLike.congr_fun (hq.lift_comp ℓ.toContinuousMap fun s t hst => h s t hst) t⟩

/-- There is a map to the circle that winds once on `x`. -/
theorem exists_isWinding (hrel : IsTwisted rel) : ∃ f₀ : C(PC rel, Circle), IsWinding f₀ := by
  let c : Path (1 : Circle) 1 := ⟨around, around_zero, around_one⟩
  have h : ∀ r, (wordPath (circleLetters (S := S) c) (rel r)).Homotopic (Path.refl 1) := by
    intro r
    have h₁ : (fun o => loopClass (circleLetters (S := S) c o)) = withLetter (loopClass c)
        fun _ : S => (1 : (⊥ : Subgroup (FundamentalGroup Circle 1)ᵐᵒᵖ)) := by
      funext o
      rcases o with _ | s
      · rfl
      · rfl
    exact homotopic_of_loopClass_eq
      ((wordValue_loopClass (circleLetters (S := S) c) (rel r)).symm.trans
        ((congrArg (fun k => wordValue k (rel r)) h₁).trans
          (wordValue_one_of_twisted hrel ⊥ (loopClass c) r)))
  exact ⟨PC.out (circleLetters (S := S) c) fun r => pathOfHomotopy (Classical.choice (h r)),
    fun _ => rfl, fun _ _ => rfl⟩

/-! ## 4. The theorem -/

/-- `f : K → Circle` looks like the identity of the circle to all spaces of paths over the
circle. -/
def IsCircleLike {K : Type} [TopologicalSpace K] (f : C(K, Circle)) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (a b : C(Circle, M)) (Φ : C(K, PathsOver a b)),
    ((proj a b).comp Φ).Homotopic f → ∃ G : C(Circle, PathsOver a b), Φ.Homotopic (G.comp f)

/-- **The complex of a twisted presentation looks like a circle.** -/
theorem isCircleLike_complex (hrel : IsTwisted rel) {f₀ : C(PC rel, Circle)}
    (hf : IsWinding f₀) : IsCircleLike f₀ := by
  intro M _ a b Φ hΦ
  let q : PathsOver a b := Φ (PC.pt rel)
  let g : Option S → Path q q := fun o => (PC.loop rel o).map Φ.continuous
  let d : ∀ r, Path (wordPath g (rel r)) (Path.refl q) := fun r => PC.mapDisc Φ (PC.disc rel r)
  have hΦ' : Φ = PC.out g d := PC.eq_out Φ
  have hg : ∀ s, loopClass (g (some s)) ∈ nullLoops q := by
    intro s
    refine loopClass_mem_nullLoops.2 ?_
    obtain ⟨H⟩ := hΦ
    let F : C(I × I, Circle) := ⟨fun x => H (x.1, PC.loop rel (some s) x.2), (map_continuous H).comp
      (continuous_fst.prodMk ((PC.loop rel (some s)).continuous.comp continuous_snd))⟩
    let C : Path (proj a b q) (1 : Circle) :=
      { toFun := fun v => H (v, PC.pt rel)
        continuous_toFun := (map_continuous H).comp (continuous_id.prodMk continuous_const)
        source' := H.apply_zero _
        target' := (H.apply_one _).trans hf.map_pt }
    have hs := homotopic_around_square ((g (some s)).map (proj a b).continuous) C C (Path.refl 1) F
      (fun t => H.apply_zero _) (fun t => (H.apply_one _).trans (hf.2 s t))
      (fun v => congrArg (fun z => H (v, z)) (PC.loop rel (some s)).source)
      fun v => congrArg (fun z => H (v, z)) (PC.loop rel (some s)).target
    exact (homotopic_of_trans hs).trans (homotopic_out_and_back C)
  let κ : ∀ o, Path (g o) (circleLetters (S := S) (g none) o) := fun o => match o with
    | none => Path.refl (g none)
    | some s => pathOfHomotopy (Classical.choice (homotopic_refl_of_twisted hrel g hg d s))
  have h₁ : (PC.out g d).Homotopic (PC.out (circleLetters (S := S) (g none))
      fun r => (wordHomotopy κ (rel r)).symm.trans (d r)) :=
    PC.homotopic_out κ fun r => homotopic_there_and_back (wordHomotopy κ (rel r)) (d r)
  obtain ⟨G, hG⟩ := exists_circle_map (g none)
  have hG₀ : G 1 = q := by
    rw [← around_zero, hG]
    exact (g none).source
  have hpt : (G.comp f₀) (PC.pt rel) = q := (congrArg G hf.map_pt).trans hG₀
  have hG₁ : ∀ o t, (G.comp f₀) (PC.loop rel o t) = circleLetters (S := S) (g none) o t := by
    rintro (_ | s) t
    · exact (congrArg G (hf.1 t)).trans (hG t)
    · exact (congrArg G (hf.2 s t)).trans hG₀
  let d' : ∀ r, Path (wordPath (circleLetters (S := S) (g none)) (rel r)) (Path.refl q) := fun r =>
    imagePath (G.comp f₀) (PC.disc rel r)
      (fun t => wordPath_map (f := fun x => (G.comp f₀) x) hpt hG₁ (rel r) t) fun _ => hpt
  have h₂ : G.comp f₀ = PC.out (circleLetters (S := S) (g none)) d' :=
    PC.hom_ext hpt hG₁ fun _ _ _ => rfl
  exact ⟨G, (homotopic_of_eq hΦ').trans (h₁.trans
    ((homotopic_out_of_twisted hrel (g none) _ d').trans (homotopic_of_eq h₂.symm)))⟩

/-- The property depends on the homotopy type over the circle only. -/
theorem IsCircleLike.of_homotopyEquiv {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    {f : C(K, Circle)} {f' : C(K', Circle)} (h : IsCircleLike f')
    (e : ContinuousMap.HomotopyEquiv K K') (he : (f'.comp e.toFun).Homotopic f) :
    IsCircleLike f := by
  intro M _ a b Φ hΦ
  have h₁ : ((proj a b).comp (Φ.comp e.invFun)).Homotopic f' := by
    have a₁ : (((proj a b).comp Φ).comp e.invFun).Homotopic (f.comp e.invFun) :=
      hΦ.comp (ContinuousMap.Homotopic.refl e.invFun)
    have a₂ : (f.comp e.invFun).Homotopic ((f'.comp e.toFun).comp e.invFun) :=
      he.symm.comp (ContinuousMap.Homotopic.refl e.invFun)
    have a₃ : (f'.comp (e.toFun.comp e.invFun)).Homotopic (f'.comp (ContinuousMap.id K')) :=
      (ContinuousMap.Homotopic.refl f').comp e.right_inv
    exact a₁.trans (a₂.trans a₃)
  obtain ⟨G, hG⟩ := h M a b _ h₁
  have b₁ : (Φ.comp (e.invFun.comp e.toFun)).Homotopic (Φ.comp (ContinuousMap.id K)) :=
    (ContinuousMap.Homotopic.refl Φ).comp e.left_inv
  have b₂ : ((Φ.comp e.invFun).comp e.toFun).Homotopic ((G.comp f').comp e.toFun) :=
    hG.comp (ContinuousMap.Homotopic.refl e.toFun)
  have b₃ : (G.comp (f'.comp e.toFun)).Homotopic (G.comp f) :=
    (ContinuousMap.Homotopic.refl G).comp he
  exact ⟨G, b₁.symm.trans (b₂.trans b₃)⟩

end

end GroupApproximation.Aspherical

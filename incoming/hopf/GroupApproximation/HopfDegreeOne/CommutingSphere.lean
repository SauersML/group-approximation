import GroupApproximation.HopfDegreeOne.Tietze

/-!
# A sphere from a word whose letters commute with a loop

Let `g` be a loop and `h k` loops in a space `Y`, with a disc `c k` for each commutator
`g (h k) g⁻¹ (h k)⁻¹` and a disc `q` for a word `w` in the loops `h k`.  Conjugation by `g` takes
`q` to a disc for the word in the loops `g (h k) g⁻¹`.  The discs `c k` lead from this word back to
`w`.  Together with the two copies of `q` this is a sphere, that is a loop at the constant loop in
the space of loops.

Let `G : Y → Z` be a map that takes the loops `h k` and the disc `q` to the base point, and `c k` to
the fixed filling `commNull` of `g 1 g⁻¹ 1⁻¹` followed by a sphere `e k`.  Then the image of the
sphere is `z · w(e)`, where `z` is made of the loop `g` alone.

* `exists_commuting_sphere`: there is a sphere in `Y` whose image is homotopic to `w(e)`.

The part `z` need not be trivial for this.  The same construction with all `h k` replaced by the
constant loop gives a sphere in `Y` with image `z`, and this one is subtracted.  For this to work,
all paths that only change brackets are chosen once in a wedge of circles and then mapped to `Y` and
`Z`.  This way around the coherence of brackets is due to big-baum, an AI agent.
-/

namespace GroupApproximation.HopfDegreeOne

open Topology ContinuousMap
open scoped unitInterval

noncomputable section

variable {T Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- The loop `g h g⁻¹ h⁻¹`, with the brackets of `wordPath`. -/
def commLoop (g h : Path y y) : Path y y :=
  g.trans (h.trans (g.symm.trans (h.symm.trans (Path.refl y))))

namespace CommSphere

/-! ## Words in constant loops -/

theorem letterPath_apply_const {h : T → Path y y} (hh : ∀ k t, h k t = y) (a : T × Bool) (t : I) :
    letterPath h a t = y := by
  obtain ⟨k, _ | _⟩ := a
  · exact hh k (σ t)
  · exact hh k t

/-- A word in constant loops is constant. -/
theorem wordPath_apply_const {h : T → Path y y} (hh : ∀ k t, h k t = y) (w : List (T × Bool))
    (t : I) : wordPath h w t = y := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    rw [wordPath_cons, Path.trans_apply]
    split_ifs
    · exact letterPath_apply_const hh a _
    · exact ih _

/-- The word in constant loops is the constant loop. -/
theorem wordPath_const (w : List (T × Bool)) :
    wordPath (fun _ ↦ Path.refl y) w = Path.refl y :=
  Path.ext (funext fun t ↦ wordPath_apply_const (fun _ _ ↦ rfl) w t)

/-! ## Maps and loops, point by point -/

theorem map_trans_apply {G : Y → Z} {a b : Path y y} {a' b' : Path z z} (ha : ∀ t, G (a t) = a' t)
    (hb : ∀ t, G (b t) = b' t) (t : I) : G ((a.trans b) t) = (a'.trans b') t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

theorem map_symm_apply {G : Y → Z} {a : Path y y} {a' : Path z z} (ha : ∀ t, G (a t) = a' t)
    (t : I) : G (a.symm t) = a'.symm t := ha (σ t)

theorem map_commLoop_apply {G : Y → Z} (hy : G y = z) {g h : Path y y} {g' h' : Path z z}
    (hg : ∀ t, G (g t) = g' t) (hh : ∀ t, G (h t) = h' t) (t : I) :
    G (commLoop g h t) = commLoop g' h' t := by
  have h1 : ∀ t, G (Path.refl y t) = Path.refl z t := fun _ ↦ hy
  exact map_trans_apply hg (map_trans_apply hh (map_trans_apply (map_symm_apply hg)
    (map_trans_apply (map_symm_apply hh) h1))) t

/-- The loop `g p g⁻¹`. -/
def conjLoop (g p : Path y y) : Path y y := g.trans (p.trans g.symm)

theorem map_conjLoop_apply {G : Y → Z} {g p : Path y y} {g' p' : Path z z}
    (hg : ∀ t, G (g t) = g' t) (hp : ∀ t, G (p t) = p' t) (t : I) :
    G (conjLoop g p t) = conjLoop g' p' t :=
  map_trans_apply hg (map_trans_apply hp (map_symm_apply hg)) t

theorem continuous_conjLoop (g : Path y y) : Continuous (conjLoop g) :=
  Path.continuous_trans.comp (continuous_const.prodMk
    (Path.continuous_trans.comp (continuous_id.prodMk continuous_const)))

theorem map_base {G : Y → Z} {p : Path y y} {p' : Path z z} (hp : ∀ t, G (p t) = p' t) :
    G y = z :=
  (congrArg G p.source).symm.trans ((hp 0).trans p'.source)

/-- The image of a path of loops, with given names for its ends. -/
def imagePath (G : C(Y, Z)) {p q : Path y y} {p' q' : Path z z} (P : Path p q)
    (hp : ∀ t, G (p t) = p' t) (hq : ∀ t, G (q t) = q' t) : Path p' q' where
  toFun u :=
    { toFun := fun t ↦ G (P u t)
      continuous_toFun := G.continuous.comp (P u).continuous
      source' := (congrArg G (P u).source).trans (map_base hp)
      target' := (congrArg G (P u).target).trans (map_base hp) }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (G.continuous.comp (continuous_uncurry_path P.continuous))
  source' := Path.ext (funext fun t ↦
    (congrArg (fun a : Path y y ↦ G (a t)) P.source).trans (hp t))
  target' := Path.ext (funext fun t ↦
    (congrArg (fun a : Path y y ↦ G (a t)) P.target).trans (hq t))

theorem map_wedgeOut {S : Type*} (G : C(Y, Z)) (hy : G y = z) {f : S → Path y y}
    {f' : S → Path z z} (hf : ∀ s t, G (f s t) = f' s t) (x : Wedge S) :
    G (Wedge.out f x) = Wedge.out f' x := by
  obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := x
  · exact hy
  · exact hf s t

/-! ## Paths of loops in a wedge of circles -/

/-- Words with the same value in the group are joined by a path of loops. -/
def pathOfClass {p q : Path y y} (h : loopClass p = loopClass q) : Path p q :=
  pathOfHomotopy (Classical.choice (homotopic_of_loopClass_eq h))

theorem class_commLoop_refl (g : Path y y) :
    loopClass (commLoop g (Path.refl y)) = loopClass (Path.refl y) := by
  simp only [commLoop, loopClass_trans, loopClass_symm, loopClass_refl, inv_one, one_mul, mul_one,
    mul_inv_cancel]

theorem class_conjLoop_refl (g : Path y y) :
    loopClass (Path.refl y) = loopClass (conjLoop g (Path.refl y)) := by
  simp only [conjLoop, loopClass_trans, loopClass_symm, loopClass_refl, one_mul, mul_inv_cancel]

theorem class_conjLoop (g h : Path y y) :
    loopClass (conjLoop g h) = loopClass ((commLoop g h).trans h) := by
  simp only [conjLoop, commLoop, loopClass_trans, loopClass_symm, loopClass_refl, mul_one,
    mul_assoc, inv_mul_cancel]

theorem class_conjLoop_word (g : Path y y) (h : T → Path y y) (w : List (T × Bool)) :
    loopClass (conjLoop g (wordPath h w)) =
      loopClass (wordPath (fun k ↦ conjLoop g (h k)) w) := by
  induction w with
  | nil => exact (class_conjLoop_refl g).symm
  | cons a w ih =>
    rw [wordPath_cons, wordPath_cons, loopClass_trans, ← ih]
    obtain ⟨k, _ | _⟩ := a
    · change loopClass (conjLoop g ((h k).symm.trans (wordPath h w))) =
        loopClass (conjLoop g (h k)).symm * loopClass (conjLoop g (wordPath h w))
      simp only [conjLoop, loopClass_trans, loopClass_symm, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left]
    · change loopClass (conjLoop g ((h k).trans (wordPath h w))) =
        loopClass (conjLoop g (h k)) * loopClass (conjLoop g (wordPath h w))
      simp only [conjLoop, loopClass_trans, loopClass_symm, mul_assoc, inv_mul_cancel_left]

/-- The loop of `g` in the wedge of circles. -/
def wedgeG (T : Type*) : Path (Wedge.pt (Unit ⊕ T)) (Wedge.pt (Unit ⊕ T)) :=
  Wedge.loop (Sum.inl ())

/-- The loop of `h k` in the wedge of circles. -/
def wedgeH (k : T) : Path (Wedge.pt (Unit ⊕ T)) (Wedge.pt (Unit ⊕ T)) :=
  Wedge.loop (Sum.inr k)

/-- The map from the wedge of circles given by the loops `g` and `h k`. -/
def eval (g : Path y y) (h : T → Path y y) : C(Wedge (Unit ⊕ T), Y) :=
  Wedge.out (Sum.elim (fun _ ↦ g) h)

theorem map_eval (G : C(Y, Z)) (hy : G y = z) {g : Path y y} {g' : Path z z}
    (hg : ∀ t, G (g t) = g' t) {h : T → Path y y} {h' : T → Path z z}
    (hh : ∀ k t, G (h k t) = h' k t) (x : Wedge (Unit ⊕ T)) : G (eval g h x) = eval g' h' x := by
  refine map_wedgeOut G hy ?_ x
  rintro (_ | k) t
  · exact hg t
  · exact hh k t

section Paths

variable (g : Path y y) (h : T → Path y y)

/-- From the constant loop to `g 1 g⁻¹`. -/
def pathK : Path (Path.refl y) (conjLoop g (Path.refl y)) :=
  imagePath (eval g h) (pathOfClass (class_conjLoop_refl (wedgeG T))) (fun _ ↦ rfl)
    (map_conjLoop_apply (fun _ ↦ rfl) fun _ ↦ rfl)

/-- From `g (h k) g⁻¹` to `(g (h k) g⁻¹ (h k)⁻¹) (h k)`. -/
def pathA (k : T) : Path (conjLoop g (h k)) ((commLoop g (h k)).trans (h k)) :=
  imagePath (eval g h) (pathOfClass (class_conjLoop (wedgeG T) (wedgeH k)))
    (map_conjLoop_apply (fun _ ↦ rfl) fun _ ↦ rfl)
    (map_trans_apply (map_commLoop_apply rfl (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl)

/-- From the conjugate of a word to the word in the conjugates. -/
def pathW (w : List (T × Bool)) :
    Path (conjLoop g (wordPath h w)) (wordPath (fun k ↦ conjLoop g (h k)) w) :=
  imagePath (eval g h) (pathOfClass (class_conjLoop_word (wedgeG T) wedgeH w))
    (map_conjLoop_apply (fun _ ↦ rfl) (wordPath_map (f := eval g h) rfl (fun _ _ ↦ rfl) w))
    (wordPath_map (f := eval g h) rfl
      (fun _ ↦ map_conjLoop_apply (fun _ ↦ rfl) fun _ ↦ rfl) w)

end Paths

end CommSphere

open CommSphere

/-- A filling of the loop `g 1 g⁻¹ 1⁻¹`.  It is chosen once in a circle, so every map takes it to
the filling for the image of `g`. -/
def commNull (g : Path y y) : Path (commLoop g (Path.refl y)) (Path.refl y) :=
  imagePath (Wedge.out fun _ : Unit ↦ g) (pathOfClass (class_commLoop_refl (Wedge.loop ())))
    (map_commLoop_apply rfl (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl

theorem map_commNull (G : C(Y, Z)) (hy : G y = z) {g : Path y y} {g' : Path z z}
    (hg : ∀ t, G (g t) = g' t) (u t : I) : G (commNull g u t) = commNull g' u t :=
  map_wedgeOut G hy (f := fun _ : Unit ↦ g) (f' := fun _ ↦ g') (fun _ ↦ hg)
    (pathOfClass (class_commLoop_refl (Wedge.loop ())) u t)

namespace CommSphere

/-! ## Constant loops at the side -/

/-- The point that divides the way from `a` to `b` in the ratio `s`. -/
def between (a b s : I) : I := clamp ((1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ))

theorem between_left (a b : I) : between a b 0 = a := by
  have h : (1 - ((0 : I) : ℝ)) * (a : ℝ) + ((0 : I) : ℝ) * (b : ℝ) = a := by
    rw [show ((0 : I) : ℝ) = 0 from rfl]
    ring
  rw [between, h, clamp_coe]

theorem between_right (a b : I) : between a b 1 = b := by
  have h : (1 - ((1 : I) : ℝ)) * (a : ℝ) + ((1 : I) : ℝ) * (b : ℝ) = b := by
    rw [show ((1 : I) : ℝ) = 1 from rfl]
    ring
  rw [between, h, clamp_coe]

theorem between_self (a s : I) : between a a s = a := by
  have h : (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (a : ℝ) = a := by ring
  rw [between, h, clamp_coe]

/-- A change of the parameter that is deformed to the identity. -/
def slide (m : C(I, I)) (h0 : m 0 = 0) (h1 : m 1 = 1) (p : Path y y) (s : I) : Path y y where
  toFun t := p (between (m t) t s)
  continuous_toFun := by
    have h2 : Continuous fun t : I ↦ (m t : ℝ) := continuous_subtype_val.comp m.continuous
    have h3 : Continuous fun t : I ↦ (1 - (s : ℝ)) * (m t : ℝ) + (s : ℝ) * (t : ℝ) :=
      (continuous_const.mul h2).add (continuous_const.mul continuous_subtype_val)
    exact p.continuous.comp (clamp.continuous.comp h3)
  source' := (congrArg (fun a ↦ p (between a 0 s)) h0).trans
    ((congrArg p (between_self 0 s)).trans p.source)
  target' := (congrArg (fun a ↦ p (between a 1 s)) h1).trans
    ((congrArg p (between_self 1 s)).trans p.target)

theorem continuous_slide {A : Type*} [TopologicalSpace A] (m : C(I, I)) (h0 : m 0 = 0)
    (h1 : m 1 = 1) {p : A → Path y y} {s : A → I} (hp : Continuous p) (hs : Continuous s) :
    Continuous fun a ↦ slide m h0 h1 (p a) (s a) := by
  refine Path.continuous_uncurry_iff.mp ?_
  have h2 : Continuous fun x : A × I ↦ (s x.1 : ℝ) :=
    continuous_subtype_val.comp (hs.comp continuous_fst)
  have h3 : Continuous fun x : A × I ↦ (m x.2 : ℝ) :=
    continuous_subtype_val.comp (m.continuous.comp continuous_snd)
  have h4 : Continuous fun x : A × I ↦ (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have h5 : Continuous fun x : A × I ↦
      (1 - (s x.1 : ℝ)) * (m x.2 : ℝ) + (s x.1 : ℝ) * (x.2 : ℝ) :=
    ((continuous_const.sub h2).mul h3).add (h2.mul h4)
  exact (continuous_uncurry_path hp).comp (continuous_fst.prodMk (clamp.continuous.comp h5))

theorem refl_trans_apply (p : Path y y) (t : I) : ((Path.refl y).trans p) t = p (late t) := by
  rw [Path.trans_apply, late_apply]
  split_ifs with h
  · rw [clamp_of_nonpos (a := 2 * (t : ℝ) - 1) (by linarith), p.source]
    rfl
  · have h2 : 2 * (t : ℝ) - 1 ∈ I := by
      have h3 := not_le.mp h
      exact ⟨by linarith, by linarith [t.2.2]⟩
    exact congrArg p (clamp_coe ⟨2 * (t : ℝ) - 1, h2⟩).symm

/-- Run through the interval during the first half, then wait at `1`. -/
def early : C(I, I) where
  toFun t := clamp (2 * (t : ℝ))
  continuous_toFun := clamp.continuous.comp (continuous_const.mul continuous_subtype_val)

theorem early_zero : early 0 = 0 := by
  change clamp (2 * ((0 : I) : ℝ)) = 0
  exact clamp_of_nonpos (by rw [show ((0 : I) : ℝ) = 0 from rfl]; norm_num)

theorem early_one : early 1 = 1 := by
  change clamp (2 * ((1 : I) : ℝ)) = 1
  exact clamp_of_one_le (by rw [show ((1 : I) : ℝ) = 1 from rfl]; norm_num)

theorem trans_refl_apply (p : Path y y) (t : I) : (p.trans (Path.refl y)) t = p (early t) := by
  change (p.trans (Path.refl y)) t = p (clamp (2 * (t : ℝ)))
  rw [Path.trans_apply]
  split_ifs with h
  · have h2 : 2 * (t : ℝ) ∈ I := ⟨by linarith [t.2.1], by linarith⟩
    exact congrArg p (clamp_coe ⟨2 * (t : ℝ), h2⟩).symm
  · have h3 := not_le.mp h
    rw [clamp_of_one_le (a := 2 * (t : ℝ)) (by linarith), p.target]
    rfl

/-- From `1 p` to `p`.  All its values are values of `p`. -/
def pathB (p : Path y y) : Path ((Path.refl y).trans p) p where
  toFun s := slide late late_zero late_one p s
  continuous_toFun := continuous_slide late late_zero late_one continuous_const continuous_id
  source' := Path.ext (funext fun t ↦ by
    change p (between (late t) t 0) = ((Path.refl y).trans p) t
    rw [between_left, refl_trans_apply])
  target' := Path.ext (funext fun t ↦ by
    change p (between (late t) t 1) = p t
    rw [between_right])

/-- Two paths of loops side by side. -/
def beside {p p' q q' : Path y y} (P : Path p p') (Q : Path q q') :
    Path (p.trans q) (p'.trans q') :=
  (P.prod Q).map Path.continuous_trans

theorem beside_apply {p p' q q' : Path y y} (P : Path p p') (Q : Path q q') (u : I) :
    beside P Q u = (P u).trans (Q u) := rfl

theorem beside_trans_refl {p p' p'' : Path y y} (P : Path p p') (P' : Path p' p'')
    (q : Path y y) : beside (P.trans P') (Path.refl q) =
      (beside P (Path.refl q)).trans (beside P' (Path.refl q)) := by
  refine Path.ext (funext fun u ↦ ?_)
  rw [beside_apply, Path.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · rfl

end CommSphere

/-! ## Homotopies of paths -/

namespace CommSphere

section Rearrange

variable {P : Type*} [TopologicalSpace P]

/-- A loop `X` at the start of a constant path is moved to its end, along a homotopy to `X'`. -/
theorem homotopic_swap {a b : P} (B : Path a b) (hB : ∀ u, B u = b) (X : Path a a) (X' : Path b b)
    (F : C(I × I, P)) (h0 : ∀ u, F (0, u) = X u) (h1 : ∀ u, F (1, u) = X' u)
    (h2 : ∀ s, F (s, 0) = b) (h3 : ∀ s, F (s, 1) = b) :
    (X.trans B).Homotopic (B.trans X') := by
  have hab : a = b := B.source.symm.trans (hB 0)
  subst hab
  have hB' : B = Path.refl a := Path.ext (funext hB)
  have h : X.Homotopic X' :=
    ⟨{ toFun := F
       continuous_toFun := F.continuous
       map_zero_left := h0
       map_one_left := h1
       prop' := by
        rintro s u (rfl | rfl)
        · exact (h2 s).trans X.source.symm
        · exact (h3 s).trans X.target.symm }⟩
  subst hB'
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.eq.mpr h

theorem homotopic_rearrange {a b c d : P} (A : Path a b) (U : Path b c) (V : Path c c)
    (B : Path c d) (E : Path d d) (h : (V.trans B).Homotopic (B.trans E)) :
    (A.trans ((U.trans V).trans B)).Homotopic ((A.trans (U.trans B)).trans E) := by
  have h' := Path.Homotopic.Quotient.eq.mpr h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
  refine Path.Homotopic.Quotient.eq.mp ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [h']

theorem homotopic_cancel {a b c d f f' : P} (K : Path a b) (C : Path b c) (θ : Path c d)
    (Λ Λ' : Path d f) (ω : Path f f) (q : Path f f') (ω' : Path f' f')
    (h1 : Λ'.Homotopic (Λ.trans ω)) (h2 : (ω.trans q).Homotopic (q.trans ω')) :
    ((K.trans (C.trans (θ.trans (Λ.trans q)))).symm.trans
      (K.trans (C.trans (θ.trans (Λ'.trans q))))).Homotopic ω' := by
  have h1' := Path.Homotopic.Quotient.eq.mpr h1
  have h2' := Path.Homotopic.Quotient.eq.mpr h2
  rw [Path.Homotopic.Quotient.mk_trans] at h1'
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h2'
  have h3 : Path.Homotopic.Quotient.mk (K.trans (C.trans (θ.trans (Λ'.trans q)))) =
      (Path.Homotopic.Quotient.mk (K.trans (C.trans (θ.trans (Λ.trans q))))).trans
        (Path.Homotopic.Quotient.mk ω') := by
    simp only [Path.Homotopic.Quotient.mk_trans, h1', Path.Homotopic.Quotient.trans_assoc]
    rw [h2']
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, h3, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end Rearrange

/-- A constant loop at the side of a sphere can be left out. -/
theorem beside_refl_homotopic (e : Path (Path.refl z) (Path.refl z)) :
    ((beside e (Path.refl (Path.refl z))).trans (pathB (Path.refl z))).Homotopic
      ((pathB (Path.refl z)).trans e) := by
  have hc : Continuous fun x : I × I ↦ slide early early_zero early_one (e x.2) x.1 :=
    continuous_slide early early_zero early_one (e.continuous.comp continuous_snd) continuous_fst
  refine homotopic_swap _ (fun _ ↦ rfl) _ _ ⟨_, hc⟩ (fun u ↦ ?_) (fun u ↦ ?_) (fun s ↦ ?_)
    fun s ↦ ?_
  · refine Path.ext (funext fun t ↦ ?_)
    change e u (between (early t) t 0) = ((e u).trans (Path.refl z)) t
    rw [between_left, trans_refl_apply]
  · refine Path.ext (funext fun t ↦ ?_)
    change e u (between (early t) t 1) = e u t
    rw [between_right]
  · refine Path.ext (funext fun t ↦ ?_)
    change e 0 (between (early t) t s) = z
    rw [e.source]
    rfl
  · refine Path.ext (funext fun t ↦ ?_)
    change e 1 (between (early t) t s) = z
    rw [e.target]
    rfl

/-! ## Words in homotopic paths -/

theorem letterHomotopy_homotopic {a b : T → Path y y} {κ κ' : ∀ k, Path (a k) (b k)}
    (h : ∀ k, (κ k).Homotopic (κ' k)) (x : T × Bool) :
    (letterHomotopy κ x).Homotopic (letterHomotopy κ' x) := by
  obtain ⟨k, _ | _⟩ := x
  · exact (h k).map (⟨Path.symm, Path.continuous_symm⟩ : C(Path y y, Path y y))
  · exact h k

theorem wordHomotopy_homotopic {a b : T → Path y y} {κ κ' : ∀ k, Path (a k) (b k)}
    (h : ∀ k, (κ k).Homotopic (κ' k)) (w : List (T × Bool)) :
    (wordHomotopy κ w).Homotopic (wordHomotopy κ' w) := by
  induction w with
  | nil => exact Path.Homotopic.refl _
  | cons x w ih =>
    obtain ⟨H⟩ := letterHomotopy_homotopic h x
    obtain ⟨H'⟩ := ih
    have h2 : ((letterHomotopy κ x).prod (wordHomotopy κ w)).Homotopic
        ((letterHomotopy κ' x).prod (wordHomotopy κ' w)) := ⟨Path.Homotopic.prodHomotopy H H'⟩
    exact h2.map (⟨fun p ↦ p.1.trans p.2, Path.continuous_trans⟩ :
      C(Path y y × Path y y, Path y y))

theorem wordHomotopy_trans {a b c : T → Path y y} (κ : ∀ k, Path (a k) (b k))
    (κ' : ∀ k, Path (b k) (c k)) (w : List (T × Bool)) :
    wordHomotopy (fun k ↦ (κ k).trans (κ' k)) w =
      (wordHomotopy κ w).trans (wordHomotopy κ' w) := by
  refine Path.ext (funext fun u ↦ ?_)
  rw [wordHomotopy_apply, Path.trans_apply]
  simp only [Path.trans_apply]
  split_ifs
  · exact (wordHomotopy_apply κ w _).symm
  · exact (wordHomotopy_apply κ' w _).symm

/-! ## The sphere -/

section Sphere

variable (g : Path y y) (h : T → Path y y) (c : ∀ k, Path (commLoop g (h k)) (Path.refl y))

/-- From `g (h k) g⁻¹` to `h k`, along the disc `c k`. -/
def pathL (k : T) : Path (conjLoop g (h k)) (h k) :=
  (pathA g h k).trans ((beside (c k) (Path.refl (h k))).trans (pathB (h k)))

variable (w : List (T × Bool)) (q : Path (wordPath h w) (Path.refl y))

/-- The sphere made of two copies of `q` and a disc `c k` for each letter of `w`. -/
def sphere : Path (Path.refl y) (Path.refl y) :=
  (pathK g h).trans ((q.map (continuous_conjLoop g)).symm.trans ((pathW g h w).trans
    ((wordHomotopy (g := fun k ↦ conjLoop g (h k)) (g' := h) (pathL g h c) w).trans q)))

end Sphere

section Chosen

variable (G : C(Y, Z)) (hy : G y = z) {g : Path y y} {g' : Path z z} (hg : ∀ t, G (g t) = g' t)
  {h : T → Path y y} {h' : T → Path z z} (hh : ∀ k t, G (h k t) = h' k t)

include hy hg hh

theorem map_pathK (u t : I) : G (pathK g h u t) = pathK g' h' u t :=
  map_eval G hy hg hh (pathOfClass (class_conjLoop_refl (wedgeG T)) u t)

theorem map_pathA (k : T) (u t : I) : G (pathA g h k u t) = pathA g' h' k u t :=
  map_eval G hy hg hh (pathOfClass (class_conjLoop (wedgeG T) (wedgeH k)) u t)

theorem map_pathW (w : List (T × Bool)) (u t : I) : G (pathW g h w u t) = pathW g' h' w u t :=
  map_eval G hy hg hh (pathOfClass (class_conjLoop_word (wedgeG T) wedgeH w) u t)

end Chosen

section Natural

variable (G : C(Y, Z)) (hy : G y = z) {g : Path y y} {g' : Path z z} (hg : ∀ t, G (g t) = g' t)
  {h : T → Path y y} {h' : T → Path z z} (hh : ∀ k t, G (h k t) = h' k t)
  {c : ∀ k, Path (commLoop g (h k)) (Path.refl y)}
  {c' : ∀ k, Path (commLoop g' (h' k)) (Path.refl z)} (hc : ∀ k u t, G (c k u t) = c' k u t)

include hy hg hh hc

theorem map_pathL (k : T) (u t : I) : G (pathL g h c k u t) = pathL g' h' c' k u t := by
  unfold pathL
  refine apply_trans_apply G (pathA g h k) _ (pathA g' h' k) _ (map_pathA G hy hg hh k)
    (fun u t ↦ ?_) u t
  refine apply_trans_apply G (beside (c k) (Path.refl (h k))) (pathB (h k))
    (beside (c' k) (Path.refl (h' k))) (pathB (h' k)) (fun u t ↦ ?_) (fun u t ↦ ?_) u t
  · exact map_trans_apply (hc k u) (hh k) t
  · exact hh k (between (late t) t u)

/-- A map takes the sphere to the sphere made of the images. -/
theorem map_sphere (w : List (T × Bool)) {q : Path (wordPath h w) (Path.refl y)}
    {q' : Path (wordPath h' w) (Path.refl z)} (hq : ∀ u t, G (q u t) = q' u t) (u t : I) :
    G (sphere g h c w q u t) = sphere g' h' c' w q' u t := by
  unfold sphere
  refine apply_trans_apply G (pathK g h) _ (pathK g' h') _ (map_pathK G hy hg hh) (fun u t ↦ ?_) u t
  refine apply_trans_apply G (q.map (continuous_conjLoop g)).symm _
    (q'.map (continuous_conjLoop g')).symm _
    (fun u t ↦ map_conjLoop_apply hg (hq (σ u)) t) (fun u t ↦ ?_) u t
  refine apply_trans_apply G (pathW g h w) _ (pathW g' h' w) _
    (map_pathW G hy hg hh w) (fun u t ↦ ?_) u t
  refine apply_trans_apply G (wordHomotopy (g := fun k ↦ conjLoop g (h k)) (g' := h)
    (pathL g h c) w) q (wordHomotopy (g := fun k ↦ conjLoop g' (h' k)) (g' := h')
    (pathL g' h' c') w) q' (fun u t ↦ ?_) hq u t
  rw [wordHomotopy_apply, wordHomotopy_apply]
  exact wordPath_map (f := G) hy (fun k t ↦ map_pathL G hy hg hh hc k u t) w t

end Natural

/-- The constant disc for a word in constant loops. -/
def constDisc (z : Z) (w : List (T × Bool)) :
    Path (wordPath (fun _ ↦ Path.refl z) w) (Path.refl z) :=
  (Path.refl (Path.refl z)).cast (wordPath_const w) rfl

/-- If all loops `h k` are constant and a sphere `e k` is added to each disc, then the word in these
spheres is added to the sphere. -/
theorem sphere_homotopic (g : Path z z) (e : T → Path (Path.refl z) (Path.refl z))
    (w : List (T × Bool)) :
    ((sphere g (fun _ ↦ Path.refl z) (fun _ ↦ commNull g) w (constDisc z w)).symm.trans
      (sphere g (fun _ ↦ Path.refl z) (fun k ↦ (commNull g).trans (e k)) w
        (constDisc z w))).Homotopic
      ((wordHomotopy e w).cast (wordPath_const w).symm (wordPath_const w).symm) := by
  unfold sphere
  refine homotopic_cancel _ _ _ _ _ (wordHomotopy e w) _ _ ?_ ?_
  · rw [← wordHomotopy_trans]
    refine wordHomotopy_homotopic (fun k ↦ ?_) w
    change ((pathA g (fun _ : T ↦ Path.refl z) k).trans
      ((beside ((commNull g).trans (e k)) (Path.refl (Path.refl z))).trans
        (pathB (Path.refl z)))).Homotopic
      (((pathA g (fun _ : T ↦ Path.refl z) k).trans
        ((beside (commNull g) (Path.refl (Path.refl z))).trans (pathB (Path.refl z)))).trans (e k))
    rw [beside_trans_refl]
    exact homotopic_rearrange _ _ _ _ _ (beside_refl_homotopic (e k))
  · refine homotopic_swap _ (fun _ ↦ rfl) _ _
      ⟨fun x ↦ wordHomotopy e w x.2, (wordHomotopy e w).continuous.comp continuous_snd⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ ?_) fun _ ↦ ?_
    · exact (wordHomotopy e w).source.trans (wordPath_const w)
    · exact (wordHomotopy e w).target.trans (wordPath_const w)

end CommSphere

/-- **The sphere of a word whose letters commute with `g`.**  Let `G` take the loops `h k` and the
disc `q` of the word `w` to the base point, and the disc `c k` of the commutator of `g` and `h k` to
the filling `commNull` followed by a sphere `e k`.  Then there is a sphere in `Y` whose image is
homotopic to the word `w` in the spheres `e k`. -/
theorem exists_commuting_sphere (G : C(Y, Z)) (hy : G y = z) {g : Path y y} {g' : Path z z}
    (hg : ∀ t, G (g t) = g' t) {h : T → Path y y} (hh : ∀ k t, G (h k t) = z)
    (c : ∀ k, Path (commLoop g (h k)) (Path.refl y)) (e : T → Path (Path.refl z) (Path.refl z))
    (hc : ∀ k u t, G (c k u t) = ((commNull g').trans (e k)) u t) (w : List (T × Bool))
    (q : Path (wordPath h w) (Path.refl y)) (hq : ∀ u t, G (q u t) = z) :
    ∃ (s : Path (Path.refl y) (Path.refl y)) (s' : Path (Path.refl z) (Path.refl z)),
      (∀ u t, G (s u t) = s' u t) ∧
      s'.Homotopic ((wordHomotopy e w).cast (wordPath_const w).symm (wordPath_const w).symm) := by
  let S : Path (Path.refl y) (Path.refl y) :=
    sphere g (fun _ : T ↦ Path.refl y) (fun _ ↦ commNull g) w (constDisc y w)
  let S' : Path (Path.refl z) (Path.refl z) :=
    sphere g' (fun _ : T ↦ Path.refl z) (fun _ ↦ commNull g') w (constDisc z w)
  let R' : Path (Path.refl z) (Path.refl z) :=
    sphere g' (fun _ : T ↦ Path.refl z) (fun k ↦ (commNull g').trans (e k)) w (constDisc z w)
  have h1 : ∀ u t, G (S u t) = S' u t :=
    map_sphere G hy hg (h := fun _ : T ↦ Path.refl y) (h' := fun _ : T ↦ Path.refl z)
      (fun _ _ ↦ hy) (c := fun _ ↦ commNull g) (c' := fun _ ↦ commNull g')
      (fun _ ↦ map_commNull G hy hg) w (q := constDisc y w) (q' := constDisc z w) fun _ _ ↦ hy
  have h2 : ∀ u t, G (sphere g h c w q u t) = R' u t :=
    map_sphere G hy hg (h' := fun _ : T ↦ Path.refl z) hh
      (c' := fun k ↦ (commNull g').trans (e k)) hc w (q' := constDisc z w) hq
  exact ⟨S.symm.trans (sphere g h c w q), S'.symm.trans R',
    apply_trans_apply G S.symm (sphere g h c w q) S'.symm R' (fun u t ↦ h1 (σ u) t) h2,
    sphere_homotopic g' e w⟩

/-- The loop of the relator `g h g⁻¹ h⁻¹` has the brackets of `commLoop`. -/
theorem wordPath_commutator {S : Type*} (f : S → Path y y) (a b : S) :
    wordPath f [(a, true), (b, true), (a, false), (b, false)] = commLoop (f a) (f b) := rfl

end

end GroupApproximation.HopfDegreeOne

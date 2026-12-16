import GroupApproximation.HopfDegreeOne.Basic

/-!
# The complex of a presentation, its maps and their homotopies

For a family of words `rel : R → List (S × Bool)` the space `PC rel` has one point, a loop for every
letter `s : S`, and a disc for every `r : R`, attached along the word `rel r`.  An empty word is
allowed; its disc is a sphere.

A disc in a space `Y` with base point `y` is treated as a path in the space of loops `Path y y`: a
disc with boundary word `w` is a path from `wordPath g w` to the constant loop.  So calculations
with discs are calculations in the fundamental groupoid of `Path y y`.

* `PC.out`: loops `g s` and discs `d r` in `Y` give a map `PC rel → Y`.  By `PC.eq_out` every map
  arises in this way, and `PC.comp_out` computes compositions.
* `PC.homotopic_out`: paths from `g s` to `g' s` in the space of loops, compatible with the discs up
  to homotopy, give a homotopy between the two maps.
* `PC.homotopic_out_of_discs`: the case where the loops stay fixed.
* `PC rel` is path connected, and compact if there are finitely many letters and words.

A homotopy of maps `PC rel → Y` is a map `PC rel → C(I, Y)`, so it is made by `PC.out` as well.  No
product of quotient maps is needed.
-/

namespace GroupApproximation.HopfDegreeOne

open Topology
open scoped unitInterval

noncomputable section

/-! ## Words in loops -/

section Words

variable {S Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- The loop of a letter with its sign. -/
def letterPath (g : S → Path y y) : S × Bool → Path y y
  | (s, true) => g s
  | (s, false) => (g s).symm

/-- The loop of a word. -/
def wordPath (g : S → Path y y) : List (S × Bool) → Path y y
  | [] => Path.refl y
  | a :: w => (letterPath g a).trans (wordPath g w)

theorem wordPath_nil (g : S → Path y y) : wordPath g [] = Path.refl y := rfl

theorem wordPath_cons (g : S → Path y y) (a : S × Bool) (w : List (S × Bool)) :
    wordPath g (a :: w) = (letterPath g a).trans (wordPath g w) := rfl

theorem letterPath_map {f : Y → Z} {g : S → Path y y} {g' : S → Path z z}
    (h : ∀ s t, f (g s t) = g' s t) (a : S × Bool) (t : I) :
    f (letterPath g a t) = letterPath g' a t := by
  obtain ⟨s, _ | _⟩ := a
  · exact h s (σ t)
  · exact h s t

/-- A function that maps the loops `g s` to the loops `g' s` maps words to words. -/
theorem wordPath_map {f : Y → Z} {g : S → Path y y} {g' : S → Path z z} (hy : f y = z)
    (h : ∀ s t, f (g s t) = g' s t) (w : List (S × Bool)) (t : I) :
    f (wordPath g w t) = wordPath g' w t := by
  induction w generalizing t with
  | nil => exact hy
  | cons a w ih =>
    rw [wordPath_cons, wordPath_cons, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact letterPath_map h a _
    · exact ih _

/-- Paths from `g s` to `g' s` in the space of loops give such a path for every letter. -/
def letterHomotopy {g g' : S → Path y y} (κ : ∀ s, Path (g s) (g' s)) :
    ∀ a : S × Bool, Path (letterPath g a) (letterPath g' a)
  | (s, true) => κ s
  | (s, false) => (κ s).map Path.continuous_symm

/-- Paths from `g s` to `g' s` in the space of loops give such a path for every word. -/
def wordHomotopy {g g' : S → Path y y} (κ : ∀ s, Path (g s) (g' s)) :
    ∀ w : List (S × Bool), Path (wordPath g w) (wordPath g' w)
  | [] => Path.refl (Path.refl y)
  | a :: w => ((letterHomotopy κ a).prod (wordHomotopy κ w)).map Path.continuous_trans

theorem letterHomotopy_apply {g g' : S → Path y y} (κ : ∀ s, Path (g s) (g' s)) (a : S × Bool)
    (v : I) : letterHomotopy κ a v = letterPath (fun s ↦ κ s v) a := by
  obtain ⟨s, _ | _⟩ := a <;> rfl

/-- At each time the path of a word is the word in the paths. -/
theorem wordHomotopy_apply {g g' : S → Path y y} (κ : ∀ s, Path (g s) (g' s))
    (w : List (S × Bool)) (v : I) : wordHomotopy κ w v = wordPath (fun s ↦ κ s v) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (letterHomotopy κ a v).trans (wordHomotopy κ w v) =
      (letterPath (fun s ↦ κ s v) a).trans (wordPath (fun s ↦ κ s v) w)
    rw [letterHomotopy_apply, ih]

theorem wordHomotopy_refl (g : S → Path y y) (w : List (S × Bool)) :
    wordHomotopy (fun s ↦ Path.refl (g s)) w = Path.refl (wordPath g w) :=
  Path.ext (funext fun v ↦ wordHomotopy_apply (fun s ↦ Path.refl (g s)) w v)

end Words

/-! ## Paths in spaces of paths -/

section PathSpace

variable {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_uncurry_path {x x' : Y} {g : A → Path x x'} (h : Continuous g) :
    Continuous fun p : A × I ↦ g p.1 p.2 :=
  Path.continuous_uncurry_iff.mpr h

/-- A homotopy of paths is a path in the space of paths. -/
def pathOfHomotopy {x x' : Y} {p q : Path x x'} (H : p.Homotopy q) : Path p q where
  toFun u := H.eval u
  continuous_toFun := Path.continuous_uncurry_iff.mp (map_continuous H)
  source' := H.eval_zero
  target' := H.eval_one

/-- A path in the space of paths is a homotopy of paths. -/
theorem homotopic_of_path {x x' : Y} {p q : Path x x'} (P : Path p q) : p.Homotopic q :=
  ⟨{ toFun := fun a ↦ P a.1 a.2
     continuous_toFun := continuous_uncurry_path P.continuous
     map_zero_left := fun t ↦ by
      change P 0 t = p t
      rw [P.source]
     map_one_left := fun t ↦ by
      change P 1 t = q t
      rw [P.target]
     prop' := by
      rintro u t (rfl | rfl)
      · change P u 0 = p 0
        rw [Path.source, Path.source]
      · change P u 1 = p 1
        rw [Path.target, Path.target] }⟩

/-- The point of the unit interval that is nearest to a real number. -/
def clamp : C(ℝ, I) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem clamp_of_nonpos {a : ℝ} (h : a ≤ 0) : clamp a = 0 :=
  Set.projIcc_of_le_left (by norm_num : (0 : ℝ) ≤ 1) h

theorem clamp_of_one_le {a : ℝ} (h : 1 ≤ a) : clamp a = 1 :=
  Set.projIcc_of_right_le (by norm_num : (0 : ℝ) ≤ 1) h

theorem clamp_coe (t : I) : clamp t = t := Set.projIcc_val (by norm_num : (0 : ℝ) ≤ 1) t

theorem extend_eq_clamp {x x' : Y} (p : Path x x') (a : ℝ) : p.extend a = p (clamp a) := rfl

/-- Wait at `0` during the first half, then run through the interval. -/
def late : C(I, I) := clamp.comp ⟨fun v ↦ 2 * (v : ℝ) - 1, by fun_prop⟩

theorem late_apply (v : I) : late v = clamp (2 * (v : ℝ) - 1) := rfl

theorem late_zero : late 0 = 0 := by
  rw [late_apply]
  exact clamp_of_nonpos (by norm_num)

theorem late_one : late 1 = 1 := by
  rw [late_apply]
  exact clamp_of_one_le (by norm_num)

/-- If `a` is homotopic to `b` followed by `c`, there is a square with sides `a`, `b`, `c` and a
constant one.  The side `b` waits at its start for a while. -/
theorem exists_square {p p' q : Z} (a : Path p q) (b : Path p p') (c : Path p' q)
    (h : a.Homotopic (b.trans c)) :
    ∃ Q : C(I × I, Z), (∀ u, Q (0, u) = a u) ∧ (∀ u, Q (1, u) = c u) ∧
      (∀ v, Q (v, 0) = b (late v)) ∧ ∀ v, Q (v, 1) = q := by
  obtain ⟨H⟩ := h
  let τ : I × I → ℝ := fun x ↦ ((late x.1 : ℝ) + (x.2 : ℝ) * (2 - (late x.1 : ℝ))) / 2
  have hl : Continuous fun x : I × I ↦ (late x.1 : ℝ) :=
    continuous_subtype_val.comp (late.continuous.comp continuous_fst)
  have hs : Continuous fun x : I × I ↦ (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun x : I × I ↦ (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hτ : Continuous τ := (hl.add (hs.mul (continuous_const.sub hl))).div_const 2
  have hc : Continuous fun x : I × I ↦ H (clamp (2 * (x.1 : ℝ)), clamp (τ x)) :=
    (map_continuous H).comp
      ((clamp.continuous.comp (continuous_const.mul hf)).prodMk (clamp.continuous.comp hτ))
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  refine ⟨⟨_, hc⟩, fun u ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · change H (clamp (2 * ((0 : I) : ℝ)), clamp (τ (0, u))) = a u
    have h2 : τ (0, u) = u := by
      change ((late 0 : ℝ) + (u : ℝ) * (2 - (late 0 : ℝ))) / 2 = u
      rw [late_zero, h0]
      ring
    rw [h2, clamp_coe, clamp_of_nonpos (a := 2 * ((0 : I) : ℝ)) (by rw [h0]; norm_num)]
    exact ContinuousMap.HomotopyWith.apply_zero H u
  · change H (clamp (2 * ((1 : I) : ℝ)), clamp (τ (1, u))) = c u
    have h2 : τ (1, u) = (1 + (u : ℝ)) / 2 := by
      change ((late 1 : ℝ) + (u : ℝ) * (2 - (late 1 : ℝ))) / 2 = (1 + (u : ℝ)) / 2
      rw [late_one, h1]
      ring
    have h3 : (b.trans c) (clamp (τ (1, u))) = c u := by
      have hu : (1 : ℝ) / 2 ≤ (1 + (u : ℝ)) / 2 := by linarith [u.2.1]
      have h4 : 2 * ((1 + (u : ℝ)) / 2) - 1 = u := by ring
      rw [← extend_eq_clamp (b.trans c), h2, Path.extend_trans_of_half_le _ _ hu, h4,
        extend_eq_clamp, clamp_coe]
    rw [clamp_of_one_le (a := 2 * ((1 : I) : ℝ)) (by rw [h1]; norm_num)]
    exact (ContinuousMap.HomotopyWith.apply_one H _).trans h3
  · change H (clamp (2 * (v : ℝ)), clamp (τ (v, 0))) = b (late v)
    have h2 : τ (v, 0) = (late v : ℝ) / 2 := by
      change ((late v : ℝ) + ((0 : I) : ℝ) * (2 - (late v : ℝ))) / 2 = (late v : ℝ) / 2
      rw [h0]
      ring
    rw [h2]
    rcases le_total (v : ℝ) (1 / 2) with hv | hv
    · have h3 : late v = 0 := by
        rw [late_apply]
        exact clamp_of_nonpos (by linarith)
      rw [h3, clamp_of_nonpos (a := ((0 : I) : ℝ) / 2) (by rw [h0]; norm_num), b.source]
      exact Path.Homotopy.source H _
    · have h3 : (b.trans c) (clamp ((late v : ℝ) / 2)) = b (late v) := by
        have hv' : (late v : ℝ) / 2 ≤ 1 / 2 := by linarith [(late v).2.2]
        have h4 : 2 * ((late v : ℝ) / 2) = late v := by ring
        rw [← extend_eq_clamp (b.trans c), Path.extend_trans_of_le_half _ _ hv', h4,
          extend_eq_clamp, clamp_coe]
      rw [clamp_of_one_le (a := 2 * (v : ℝ)) (by linarith)]
      exact (ContinuousMap.HomotopyWith.apply_one H _).trans h3
  · change H (clamp (2 * (v : ℝ)), clamp (τ (v, 1))) = q
    have h2 : τ (v, 1) = 1 := by
      change ((late v : ℝ) + ((1 : I) : ℝ) * (2 - (late v : ℝ))) / 2 = 1
      rw [h1]
      ring
    rw [h2, clamp_of_one_le le_rfl]
    exact Path.Homotopy.target H _

/-- A path of loops in `Y`, read as a loop in the space of paths `I → Y`. -/
def transposePath {y : Y} (Θ : C(I, Path y y)) :
    Path (ContinuousMap.const I y) (ContinuousMap.const I y) where
  toFun t := ⟨fun v ↦ Θ v t,
    (continuous_uncurry_path Θ.continuous).comp (continuous_id.prodMk continuous_const)⟩
  continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_uncurry_path Θ.continuous).comp continuous_swap)
  source' := ContinuousMap.ext fun v ↦ (Θ v).source
  target' := ContinuousMap.ext fun v ↦ (Θ v).target

theorem transposePath_apply {y : Y} (Θ : C(I, Path y y)) (t v : I) :
    transposePath Θ t v = Θ v t := rfl

/-- The starting point of a path is joined to every point of it. -/
theorem joined_of_path {x x' : Y} (p : Path x x') (t : I) : Joined x (p t) :=
  ⟨{ toFun := fun u ↦ p (clamp ((u : ℝ) * (t : ℝ)))
     continuous_toFun := p.continuous.comp
      (clamp.continuous.comp (continuous_subtype_val.mul continuous_const))
     source' := by
      have h : ((0 : I) : ℝ) * (t : ℝ) ≤ 0 := (zero_mul (t : ℝ)).le
      change p (clamp (((0 : I) : ℝ) * (t : ℝ))) = x
      rw [clamp_of_nonpos h, p.source]
     target' := by
      have h : ((1 : I) : ℝ) * (t : ℝ) = t := one_mul (t : ℝ)
      change p (clamp (((1 : I) : ℝ) * (t : ℝ))) = p t
      rw [h, clamp_coe] }⟩

end PathSpace

/-! ## A wedge of circles -/

section Wedge

variable {S Y : Type*} [TopologicalSpace Y] {y : Y}

/-- Both ends of every interval are the base point. -/
inductive WedgeRel (S : Type*) : Unit ⊕ (Σ _ : S, I) → Unit ⊕ (Σ _ : S, I) → Prop
  | zero (s : S) : WedgeRel S (.inr ⟨s, 0⟩) (.inl ())
  | one (s : S) : WedgeRel S (.inr ⟨s, 1⟩) (.inl ())

/-- One point and a loop for every letter. -/
def Wedge (S : Type*) : Type _ := Quot (WedgeRel S)

namespace Wedge

instance : TopologicalSpace (Wedge S) := inferInstanceAs (TopologicalSpace (Quot (WedgeRel S)))

instance [Finite S] : CompactSpace (Wedge S) :=
  inferInstanceAs (CompactSpace (Quot (WedgeRel S)))

/-- The base point. -/
def pt (S : Type*) : Wedge S := Quot.mk _ (.inl ())

/-- The loop of a letter. -/
def loop (s : S) : Path (pt S) (pt S) where
  toFun t := Quot.mk _ (.inr ⟨s, t⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)
  source' := Quot.sound (.zero s)
  target' := Quot.sound (.one s)

/-- Loops in `Y` give a map from the wedge of circles. -/
def out (g : S → Path y y) : C(Wedge S, Y) where
  toFun := Quot.lift (Sum.elim (fun _ ↦ y) fun p ↦ g p.1 p.2) (by
    rintro _ _ (s | s)
    · exact (g s).source
    · exact (g s).target)
  continuous_toFun := continuous_quot_lift _
    (continuous_const.sumElim (continuous_sigma fun s ↦ (g s).continuous))

end Wedge

end Wedge

/-! ## The complex -/

section Complex

variable {S R : Type*} (rel : R → List (S × Bool))

/-- The lower side of the square of `r` is attached along the word `rel r`; the other three sides go
to the base point. -/
inductive PCRel : Wedge S ⊕ (Σ _ : R, I × I) → Wedge S ⊕ (Σ _ : R, I × I) → Prop
  | bottom (r : R) (t : I) : PCRel (.inr ⟨r, (0, t)⟩) (.inl (wordPath Wedge.loop (rel r) t))
  | top (r : R) (t : I) : PCRel (.inr ⟨r, (1, t)⟩) (.inl (Wedge.pt S))
  | left (r : R) (u : I) : PCRel (.inr ⟨r, (u, 0)⟩) (.inl (Wedge.pt S))
  | right (r : R) (u : I) : PCRel (.inr ⟨r, (u, 1)⟩) (.inl (Wedge.pt S))

/-- The complex of a presentation: a point, a loop for every letter, a disc for every relator. -/
def PC : Type _ := Quot (PCRel rel)

namespace PC

instance : TopologicalSpace (PC rel) := inferInstanceAs (TopologicalSpace (Quot (PCRel rel)))

instance [Finite S] [Finite R] : CompactSpace (PC rel) :=
  inferInstanceAs (CompactSpace (Quot (PCRel rel)))

/-- The wedge of circles in the complex. -/
def skel : C(Wedge S, PC rel) where
  toFun w := Quot.mk _ (.inl w)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

/-- The base point. -/
def pt : PC rel := skel rel (Wedge.pt S)

/-- The loop of a letter. -/
def loop (s : S) : Path (pt rel) (pt rel) := (Wedge.loop s).map (skel rel).continuous

theorem skel_wordPath (w : List (S × Bool)) (t : I) :
    skel rel (wordPath Wedge.loop w t) = wordPath (loop rel) w t :=
  wordPath_map (f := skel rel) rfl (fun _ _ ↦ rfl) w t

theorem continuous_mk_disc (r : R) : Continuous fun q : I × I ↦ (⟨r, q⟩ : Σ _ : R, I × I) :=
  continuous_sigmaMk (σ := fun _ : R ↦ I × I) (i := r)

/-- The disc of a relator, as a path of loops from its boundary word to the constant loop. -/
def disc (r : R) : Path (wordPath (loop rel) (rel r)) (Path.refl (pt rel)) where
  toFun u :=
    { toFun := fun t ↦ Quot.mk _ (.inr ⟨r, (u, t)⟩)
      continuous_toFun := continuous_quot_mk.comp
        (continuous_inr.comp ((continuous_mk_disc r).comp (continuous_const.prodMk continuous_id)))
      source' := Quot.sound (.left r u)
      target' := Quot.sound (.right r u) }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (continuous_quot_mk.comp (continuous_inr.comp (continuous_mk_disc r)))
  source' := Path.ext (funext fun t ↦
    (Quot.sound (PCRel.bottom r t)).trans (skel_wordPath rel (rel r) t))
  target' := Path.ext (funext fun t ↦ Quot.sound (PCRel.top r t))

variable {rel}

/-- Every point is the base point, on a loop, or on a disc. -/
theorem induction {motive : PC rel → Prop} (pt : motive (pt rel))
    (loop : ∀ s t, motive (loop rel s t)) (disc : ∀ r u t, motive (disc rel r u t))
    (x : PC rel) : motive x := by
  obtain ⟨w | ⟨r, u, t⟩⟩ := x
  · obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := w
    · exact pt
    · exact loop s t
  · exact disc r u t

instance : PathConnectedSpace (PC rel) := by
  have h : ∀ x, Joined (pt rel) x := by
    intro x
    induction x using PC.induction with
    | pt => exact Joined.refl _
    | loop s t => exact joined_of_path (loop rel s) t
    | disc r u t => exact joined_of_path (disc rel r u) t
  exact ⟨⟨pt rel⟩, fun x x' ↦ (h x).symm.trans (h x')⟩

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}

/-- Two maps that agree on the base point, the loops and the discs are equal. -/
theorem hom_ext {F F' : C(PC rel, Y)} (hpt : F (pt rel) = F' (pt rel))
    (hloop : ∀ s t, F (loop rel s t) = F' (loop rel s t))
    (hdisc : ∀ r u t, F (disc rel r u t) = F' (disc rel r u t)) : F = F' :=
  ContinuousMap.ext fun x ↦
    PC.induction (motive := fun x ↦ F x = F' x) hpt hloop hdisc x

/-- **Maps out of the complex.**  Loops for the letters and discs for the relators give a map. -/
def out (g : S → Path y y) (d : ∀ r, Path (wordPath g (rel r)) (Path.refl y)) : C(PC rel, Y) where
  toFun := Quot.lift (Sum.elim (Wedge.out g) fun p ↦ d p.1 p.2.1 p.2.2) (by
    rintro _ _ (⟨r, t⟩ | ⟨r, t⟩ | ⟨r, u⟩ | ⟨r, u⟩)
    · change d r 0 t = Wedge.out g (wordPath Wedge.loop (rel r) t)
      rw [(d r).source]
      exact (wordPath_map (f := Wedge.out g) (g := Wedge.loop) (g' := g) rfl (fun _ _ ↦ rfl)
        (rel r) t).symm
    · change d r 1 t = y
      rw [(d r).target]
      rfl
    · exact (d r u).source
    · exact (d r u).target)
  continuous_toFun := continuous_quot_lift _ ((Wedge.out g).continuous.sumElim
    (continuous_sigma fun r ↦ continuous_uncurry_path (d r).continuous))

section Out

variable (g : S → Path y y) (d : ∀ r, Path (wordPath g (rel r)) (Path.refl y))

@[simp] theorem out_pt : out g d (pt rel) = y := rfl

@[simp] theorem out_loop (s : S) (t : I) : out g d (loop rel s t) = g s t := rfl

@[simp] theorem out_disc (r : R) (u t : I) : out g d (disc rel r u t) = d r u t := rfl

/-- The map takes a word in the loops of the complex to the word in the given loops. -/
theorem out_wordPath (w : List (S × Bool)) (t : I) :
    out g d (wordPath (loop rel) w t) = wordPath g w t :=
  wordPath_map (f := out g d) rfl (fun _ _ ↦ rfl) w t

end Out

/-- The image of a disc under a map. -/
def mapDisc (G : C(Y, Z)) {g : S → Path y y} {w : List (S × Bool)}
    (d : Path (wordPath g w) (Path.refl y)) :
    Path (wordPath (fun s ↦ (g s).map G.continuous) w) (Path.refl (G y)) where
  toFun u := (d u).map G.continuous
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (G.continuous.comp (continuous_uncurry_path d.continuous))
  source' := Path.ext (funext fun t ↦ by
    change G (d 0 t) = _
    rw [d.source]
    exact wordPath_map (f := G) rfl (fun _ _ ↦ rfl) w t)
  target' := Path.ext (funext fun t ↦ by
    change G (d 1 t) = G y
    rw [d.target]
    rfl)

/-- A map after a map out of the complex. -/
theorem comp_out (G : C(Y, Z)) (g : S → Path y y)
    (d : ∀ r, Path (wordPath g (rel r)) (Path.refl y)) :
    G.comp (out g d) = out (fun s ↦ (g s).map G.continuous) fun r ↦ mapDisc G (d r) :=
  hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Every map out of the complex is given by the images of the loops and discs. -/
theorem eq_out (F : C(PC rel, Y)) :
    F = out (fun s ↦ (loop rel s).map F.continuous) fun r ↦ mapDisc F (disc rel r) :=
  hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

theorem out_loop_disc : out (loop rel) (disc rel) = ContinuousMap.id (PC rel) :=
  hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

/-- **Homotopies.**  Let `κ s` be a path from the loop `g s` to the loop `g' s`.  If for every
relator the disc `d r` is homotopic to the path of its boundary word followed by `d' r`, then the
two maps are homotopic. -/
theorem homotopic_out {g g' : S → Path y y} {d : ∀ r, Path (wordPath g (rel r)) (Path.refl y)}
    {d' : ∀ r, Path (wordPath g' (rel r)) (Path.refl y)} (κ : ∀ s, Path (g s) (g' s))
    (h : ∀ r, (d r).Homotopic ((wordHomotopy κ (rel r)).trans (d' r))) :
    (out g d).Homotopic (out g' d') := by
  choose Q hQ0 hQ1 hQb hQt using fun r ↦
    exists_square (d r) (wordHomotopy κ (rel r)) (d' r) (h r)
  let G : S → Path (ContinuousMap.const I y) (ContinuousMap.const I y) := fun s ↦
    transposePath ((κ s).toContinuousMap.comp late)
  have hG : ∀ w t v, wordPath G w t v = wordHomotopy κ w (late v) t := by
    intro w t v
    rw [wordHomotopy_apply]
    exact wordPath_map (f := fun F : C(I, Y) ↦ F v) rfl (fun _ _ ↦ rfl) w t
  let D : ∀ r, Path (wordPath G (rel r)) (Path.refl (ContinuousMap.const I y)) := fun r ↦
    { toFun := fun u ↦ transposePath ((Q r).comp ⟨fun v ↦ (v, u), by fun_prop⟩)
      continuous_toFun := by
        refine Path.continuous_uncurry_iff.mp
          (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
        have h1 : Continuous fun p : (I × I) × I ↦ ((p.2, p.1.1), p.1.2) := by fun_prop
        exact (continuous_uncurry_path (Q r).continuous).comp h1
      source' := Path.ext (funext fun t ↦ ContinuousMap.ext fun v ↦ by
        change Q r (v, 0) t = wordPath G (rel r) t v
        rw [hG, hQb])
      target' := Path.ext (funext fun t ↦ ContinuousMap.ext fun v ↦ by
        change Q r (v, 1) t = y
        rw [hQt]
        rfl) }
  let Φ : C(PC rel, C(I, Y)) := out G D
  have h0 : ∀ x, Φ x 0 = out g d x := PC.induction (motive := fun x ↦ Φ x 0 = out g d x) rfl
    (fun s t ↦ by
      change κ s (late 0) t = g s t
      rw [late_zero, (κ s).source])
    (fun r u t ↦ by
      change Q r (0, u) t = d r u t
      rw [hQ0])
  have h1 : ∀ x, Φ x 1 = out g' d' x := PC.induction (motive := fun x ↦ Φ x 1 = out g' d' x) rfl
    (fun s t ↦ by
      change κ s (late 1) t = g' s t
      rw [late_one, (κ s).target])
    (fun r u t ↦ by
      change Q r (1, u) t = d' r u t
      rw [hQ1])
  exact ⟨{ toFun := fun p ↦ Φ p.2 p.1
           continuous_toFun := (Φ.continuous.comp continuous_snd).eval continuous_fst
           map_zero_left := h0
           map_one_left := h1 }⟩

/-- Maps with the same loops and homotopic discs are homotopic. -/
theorem homotopic_out_of_discs {g : S → Path y y}
    {d d' : ∀ r, Path (wordPath g (rel r)) (Path.refl y)} (h : ∀ r, (d r).Homotopic (d' r)) :
    (out g d).Homotopic (out g d') := by
  refine homotopic_out (fun s ↦ Path.refl (g s)) fun r ↦ ?_
  rw [wordHomotopy_refl]
  exact (h r).trans ⟨(Path.Homotopy.reflTrans (d' r)).symm⟩

end PC

end Complex

/-- The complex of a finite presentation. -/
abbrev PresData.complex (P : PresData) : Type := PC P.rel

end

end GroupApproximation.HopfDegreeOne

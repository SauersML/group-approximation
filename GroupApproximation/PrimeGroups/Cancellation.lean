import GroupApproximation.PrimeGroups.Factorization

/-!
# Cancellation

Let the holes of `G` have addresses, and let `Y` and `Z` be nonempty coarsely connected metric
spaces.  If `G × Y` and `G × Z` are quasi-isometric, then `Y` and `Z` are quasi-isometric: this is
`cancels`.

Let `F : G × Y → G × Z` be a quasi-isometry with inverse `E`.  The first coordinate of `F` depends
only on one of the two arguments, up to a bounded error, and so does the first coordinate of `E`.

* If both depend on the argument in `G`, then `y ↦ (F (g₀, y)).2` is a quasi-isometry
  (`close_of_first`).
* It is not possible that one depends on the argument in `G` and the other does not (`not_mixed`).
* If both do not depend on the argument in `G`, then `F` exchanges parts of the factors, and
  `y ↦ (F ((F (g₀, y)).1, (E (g₀, (F (g₀, y)).2)).2)).2` is a quasi-isometry (`close_of_second`).

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [PseudoMetricSpace G]

section Formulas

variable {Y : Type*} {Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The first coordinate depends only on the argument in `G`. -/
def ByFirst (F : G × Y → G × Z) : Prop :=
  ∃ D : ℝ, ∀ g y y', dist (F (g, y)).1 (F (g, y')).1 ≤ D

/-- The first coordinate depends only on the argument in `Y`. -/
def BySecond (F : G × Y → G × Z) : Prop :=
  ∃ D : ℝ, ∀ g g' y, dist (F (g, y)).1 (F (g', y)).1 ≤ D

/-- The first case. -/
theorem close_of_first {F : G × Y → G × Z} {E : G × Z → G × Y} (hE : CoarseLip E)
    (hEF : Close (fun p ↦ E (F p)) fun p ↦ p) (h : ByFirst F) (g₀ : G) (y₀ : Y) :
    Close (fun y ↦ (E ((F (g₀, y₀)).1, (F (g₀, y)).2)).2) fun y ↦ y := by
  obtain ⟨D, hD⟩ := h
  have a₁ : Close (fun y ↦ ((F (g₀, y₀)).1, (F (g₀, y)).2)) fun y ↦ F (g₀, y) :=
    Close.prodMk (f := fun _ ↦ (F (g₀, y₀)).1) (g := fun y ↦ (F (g₀, y)).1)
      ⟨D, fun y ↦ hD g₀ y₀ y⟩ (Close.refl _)
  exact ((a₁.map hE).trans (hEF.comp_right fun y : Y ↦ (g₀, y))).snd

/-- The first case, in the other direction. -/
theorem close_of_first' {F : G × Y → G × Z} {E : G × Z → G × Y} (hF : CoarseLip F)
    (hEF : Close (fun p ↦ E (F p)) fun p ↦ p) (hFE : Close (fun q ↦ F (E q)) fun q ↦ q)
    (h : ByFirst E) (g₀ : G) (y₀ : Y) :
    Close (fun z ↦ (F (g₀, (E ((F (g₀, y₀)).1, z)).2)).2) fun z ↦ z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨C, hC⟩ := hEF.fst
  have a₁ : Close (fun _ : Z ↦ g₀) fun z ↦ (E ((F (g₀, y₀)).1, z)).1 := by
    refine ⟨C + D, fun z ↦ ?_⟩
    have b₁ : dist (E (F (g₀, y₀))).1 g₀ ≤ C := hC (g₀, y₀)
    have b₂ : dist (E (F (g₀, y₀))).1 (E ((F (g₀, y₀)).1, z)).1 ≤ D :=
      hD (F (g₀, y₀)).1 (F (g₀, y₀)).2 z
    exact (dist_triangle_left _ _ (E (F (g₀, y₀))).1).trans (add_le_add b₁ b₂)
  have a₂ : Close (fun z ↦ (g₀, (E ((F (g₀, y₀)).1, z)).2)) fun z ↦ E ((F (g₀, y₀)).1, z) :=
    a₁.prodMk (Close.refl _)
  exact ((a₂.map hF).trans (hFE.comp_right fun z : Z ↦ ((F (g₀, y₀)).1, z))).snd

/-- The two coordinates cannot be of different kinds. -/
theorem not_mixed (hunb : ∀ C : ℝ, ∃ x y : G, C < dist x y) {F : G × Y → G × Z}
    {E : G × Z → G × Y} (hF : CoarseLip F) (hFE : Close (fun q ↦ F (E q)) fun q ↦ q)
    (h : ByFirst F) (h' : BySecond E) (y₀ : Y) (z₀ : Z) : False := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨g₀, _, _⟩ := hunb 0
  -- the first coordinate of `F (E (a, z₀))` is near `a`, and near a point that is fixed
  have a₁ : Close (fun a : G ↦ (F (E (a, z₀))).1) fun a ↦ a :=
    (hFE.comp_right fun a : G ↦ (a, z₀)).fst
  have a₂ : Close (fun a : G ↦ (F (E (a, z₀))).1) fun a ↦ (F ((E (a, z₀)).1, y₀)).1 :=
    ⟨D, fun a ↦ hD (E (a, z₀)).1 (E (a, z₀)).2 y₀⟩
  have a₃ : Close (fun a : G ↦ (E (a, z₀)).1) fun _ ↦ (E (g₀, z₀)).1 := by
    obtain ⟨D', hD'⟩ := h'
    exact ⟨D', fun a ↦ hD' a g₀ z₀⟩
  have a₄ : Close (fun a : G ↦ (F ((E (a, z₀)).1, y₀)).1) fun _ ↦ (F ((E (g₀, z₀)).1, y₀)).1 :=
    ((a₃.prodMk (Close.refl fun _ ↦ y₀)).map hF).fst
  obtain ⟨C, hC⟩ := (a₁.symm.trans a₂).trans a₄
  obtain ⟨x, y, hxy⟩ := hunb (C + C)
  have b₁ := hC x
  have b₂ := hC y
  have b₃ := dist_triangle_right x y (F ((E (g₀, z₀)).1, y₀)).1
  exact absurd (b₃.trans (add_le_add b₁ b₂)) (not_le.2 hxy)

/-- The map in the second case. -/
def exchange (F : G × Y → G × Z) (E : G × Z → G × Y) (g₀ : G) (y : Y) : Z :=
  (F ((F (g₀, y)).1, (E (g₀, (F (g₀, y)).2)).2)).2

theorem coarseLip_exchange {F : G × Y → G × Z} {E : G × Z → G × Y} (hF : CoarseLip F)
    (hE : CoarseLip E) (g₀ : G) : CoarseLip (exchange F E g₀) := by
  have a₁ : CoarseLip fun y : Y ↦ F (g₀, y) := hF.comp ((coarseLip_const g₀).prodMk coarseLip_id)
  have a₂ : CoarseLip fun y : Y ↦ E (g₀, (F (g₀, y)).2) :=
    hE.comp ((coarseLip_const g₀).prodMk a₁.snd)
  exact (hF.comp (a₁.fst.prodMk a₂.snd)).snd

/-- **The second case.** -/
theorem close_of_second {F : G × Y → G × Z} {E : G × Z → G × Y} (hF : CoarseLip F)
    (hE : CoarseLip E) (hEF : Close (fun p ↦ E (F p)) fun p ↦ p)
    (hFE : Close (fun q ↦ F (E q)) fun q ↦ q) (h : BySecond F) (h' : BySecond E) (g₀ : G) :
    Close (fun y ↦ exchange E F g₀ (exchange F E g₀ y)) fun y ↦ y := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  -- `F (g₀, y) = (a y, b y)`, `E (g₀, b y) = (_, c y)` and `F (a y, c y) = (_, d y)`
  obtain ⟨a, ha⟩ : ∃ a : Y → G, a = fun y ↦ (F (g₀, y)).1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Y → Z, b = fun y ↦ (F (g₀, y)).2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Y → Y, c = fun y ↦ (E (g₀, b y)).2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Y → Z, d = fun y ↦ (F (a y, c y)).2 := ⟨_, rfl⟩
  have e₁ : Close (fun y ↦ E (a y, b y)) fun y ↦ (g₀, y) := by
    rw [ha, hb]
    exact hEF.comp_right fun y : Y ↦ (g₀, y)
  have e₂ : Close (fun y ↦ (E (g₀, b y)).1) fun _ ↦ g₀ :=
    Close.trans ⟨D', fun y ↦ hD' g₀ (a y) (b y)⟩ e₁.fst
  have e₃ : Close (fun y ↦ E (g₀, b y)) fun y ↦ (g₀, c y) := by
    rw [hc]
    exact e₂.prodMk (Close.refl fun y ↦ (E (g₀, b y)).2)
  have e₄ : Close (fun y ↦ F (g₀, c y)) fun y ↦ (g₀, b y) :=
    (e₃.symm.map hF).trans (hFE.comp_right fun y ↦ (g₀, b y))
  have e₅ : Close (fun y ↦ F (a y, c y)) fun y ↦ (g₀, d y) := by
    rw [hd]
    exact (Close.trans ⟨D, fun y ↦ hD (a y) g₀ (c y)⟩ e₄.fst).prodMk
      (Close.refl fun y ↦ (F (a y, c y)).2)
  have e₆ : Close (fun y ↦ E (g₀, d y)) fun y ↦ (a y, c y) :=
    (e₅.symm.map hE).trans (hEF.comp_right fun y ↦ (a y, c y))
  have e₇ : Close (fun y ↦ (F (g₀, (E (g₀, d y)).2)).2) b :=
    ((((Close.refl fun _ ↦ g₀).prodMk e₆.snd).map hF).trans e₄).snd
  have e₈ : Close (fun y ↦ (E ((E (g₀, d y)).1, (F (g₀, (E (g₀, d y)).2)).2)).2) fun y ↦ y :=
    (((e₆.fst.prodMk e₇).map hE).trans e₁).snd
  have e₉ : exchange F E g₀ = d := by
    rw [hd, hc, ha, hb]
    rfl
  rw [e₉]
  exact e₈

end Formulas

/-- One of the two kinds holds, if `F` is a quasi-isometry. -/
theorem byFirst_or_bySecond {k : ℕ} (hG : HasAddresses R G k) {Y : Type w} {Z : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] (hY : CoarselyConnected Y) (z₀ : Z)
    {F : G × Y → G × Z} (hF : IsQuasiIsometry F) : ByFirst F ∨ BySecond F := by
  have := nontrivial_of_hasAddresses hG
  obtain ⟨c₁, _, hc₁⟩ := connBy_of_acyclic hG.1 hG.2.2.1
  obtain ⟨c₂, hc₂⟩ := hY
  obtain ⟨E, N, hN, hF₁, hE₁, hEF, hFE⟩ := hF.exists_inverse
  obtain ⟨D, hD⟩ := dichotomy.{u, v, v, w} hG hN (max c₁ c₂)
  have hsec : ∀ (z : Z) (x : G), dist (F (E (x, z))).1 x ≤ N := fun z x ↦
    (le_max_left _ _).trans (hFE (x, z))
  have hin : ∀ z : Z, LipBy N fun x : G ↦ E (x, z) := by
    intro z x x'
    have a₁ := hE₁ (x, z) (x', z)
    have e : dist (x, z) (x', z) = dist x x' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rwa [e] at a₁
  rcases hD G Y (hc₁.mono (le_max_left _ _)) (ConnBy.mono (le_max_right _ _) hc₂)
    (fun p ↦ (F p).1) hF₁.fst
    (fun C ↦ by
      obtain ⟨x, y, hxy⟩ := unbounded_of_hasAddresses hG (N + C + N)
      refine ⟨E (x, z₀), E (y, z₀), ?_⟩
      have a₁ := dist_triangle4 x (F (E (x, z₀))).1 (F (E (y, z₀))).1 y
      have a₂ := hsec z₀ x
      have a₃ := hsec z₀ y
      rw [dist_comm] at a₂
      linarith)
    (fun p ↦ ⟨fun x ↦ (E (x, (F p).2)).1, fun x ↦ (E (x, (F p).2)).2, (hin _).fst, (hin _).snd,
      hsec (F p).2, (le_max_left _ _).trans (hEF p), (le_max_right _ _).trans (hEF p)⟩) with h | h
  · exact Or.inl ⟨D, h⟩
  · exact Or.inr ⟨D, h⟩

/-- **Cancellation.** -/
theorem cancels {k : ℕ} (hG : HasAddresses R G k) : Cancels.{v, w} G := by
  intro Y Z _ _ hY' hZ' hY hZ hYZ
  obtain ⟨F, hF⟩ := hYZ
  have hF' := hF
  obtain ⟨hF₁, E, hE₁, hEF, hFE⟩ := hF'
  have hE : IsQuasiIsometry E := ⟨hE₁, F, hF₁, hFE, hEF⟩
  have hunb := unbounded_of_hasAddresses hG
  obtain ⟨y₀⟩ := hY'
  obtain ⟨z₀⟩ := hZ'
  obtain ⟨g₀⟩ := hG.2.1
  rcases byFirst_or_bySecond hG hY z₀ hF with h | h
  · rcases byFirst_or_bySecond hG hZ y₀ hE with h' | h'
    · exact ⟨fun y ↦ (F (g₀, y)).2, (hF₁.comp ((coarseLip_const g₀).prodMk coarseLip_id)).snd,
        fun z ↦ (E ((F (g₀, y₀)).1, z)).2, (hE₁.comp ((coarseLip_const _).prodMk coarseLip_id)).snd,
        close_of_first hE₁ hEF h g₀ y₀, close_of_first' hF₁ hEF hFE h' g₀ y₀⟩
    · exact (not_mixed hunb hF₁ hFE h h' y₀ z₀).elim
  · rcases byFirst_or_bySecond hG hZ y₀ hE with h' | h'
    · exact (not_mixed hunb hE₁ hEF h' h z₀ y₀).elim
    · exact ⟨exchange F E g₀, coarseLip_exchange hF₁ hE₁ g₀, exchange E F g₀,
        coarseLip_exchange hE₁ hF₁ g₀, close_of_second hF₁ hE₁ hEF hFE h h' g₀,
        close_of_second hE₁ hF₁ hFE hEF h' h g₀⟩

end

end GroupApproximation.PrimeGroups

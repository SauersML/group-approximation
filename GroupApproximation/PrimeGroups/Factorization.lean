import GroupApproximation.PrimeGroups.OneDecides

/-!
# Unique factorization

Let the holes of each of the spaces `X j` have addresses.

* `dichotomy`: a coordinate of a quasi-isometry from a product `A × B`, with values in a space whose
  holes have addresses, depends only on one of the two arguments, up to a bounded error.
* `exists_coordinate`: a coordinate of a quasi-isometry from a finite product depends only on one of
  the factors.
* `uniqueFactorization`, and `factorization_matches`: if the holes of the factors `P l` have
  addresses as well, then the two products have the same number of factors, and the quasi-isometry
  is close to a product of quasi-isometries between the factors, in some order.
* `not_quasiIsometric_prod`: a space whose holes have addresses is not quasi-isometric to a product
  of two unbounded coarsely connected spaces.

No human expert has reviewed this.
-/

universe u u' v w w'

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. Maps up to a bounded error -/

section Close

variable {S : Type*} {T : Type*} {X : Type*} {Y : Type*} {Z : Type*} [PseudoMetricSpace X]
  [PseudoMetricSpace Y] [PseudoMetricSpace Z]

theorem Close.refl (f : S → X) : Close f f := ⟨0, fun x ↦ (dist_self (f x)).le⟩

theorem Close.symm {f g : S → X} (h : Close f g) : Close g f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun x ↦ ?_⟩
  rw [dist_comm]
  exact hC x

theorem Close.trans {f g h : S → X} (h₁ : Close f g) (h₂ : Close g h) : Close f h := by
  obtain ⟨C, hC⟩ := h₁
  obtain ⟨C', hC'⟩ := h₂
  exact ⟨C + C', fun x ↦ (dist_triangle _ (g x) _).trans (add_le_add (hC x) (hC' x))⟩

theorem Close.comp_right {f g : S → X} (h : Close f g) (p : T → S) :
    Close (fun t ↦ f (p t)) fun t ↦ g (p t) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun t ↦ hC (p t)⟩

theorem CoarseLip.exists_nonneg {f : X → Y} (hf : CoarseLip f) : ∃ L, 0 ≤ L ∧ LipBy L f := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨max L 0, le_max_right _ _, hL.mono (le_max_left _ _)⟩

theorem CoarseLip.comp {f : Y → Z} {g : X → Y} (hf : CoarseLip f) (hg : CoarseLip g) :
    CoarseLip fun x ↦ f (g x) := by
  obtain ⟨L, hL0, hL⟩ := hf.exists_nonneg
  obtain ⟨M, hM⟩ := hg
  exact ⟨L * M + L, LipBy.comp hL0 hL hM⟩

theorem CoarseLip.prodMk {f : X → Y} {g : X → Z} (hf : CoarseLip f) (hg : CoarseLip g) :
    CoarseLip fun x ↦ (f x, g x) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨max L M, (hL.mono (le_max_left _ _)).prodMk (hM.mono (le_max_right _ _))⟩

theorem CoarseLip.fst {f : X → Y × Z} (hf : CoarseLip f) : CoarseLip fun x ↦ (f x).1 := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨L, hL.fst⟩

theorem CoarseLip.snd {f : X → Y × Z} (hf : CoarseLip f) : CoarseLip fun x ↦ (f x).2 := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨L, hL.snd⟩

theorem coarseLip_const (y : Y) : CoarseLip fun _ : X ↦ y := ⟨0, lipBy_const le_rfl y⟩

theorem coarseLip_id : CoarseLip fun x : X ↦ x := ⟨1, lipBy_of_dist_le le_rfl fun _ _ ↦ le_rfl⟩

theorem Close.map {f g : S → X} (h : Close f g) {F : X → Y} (hF : CoarseLip F) :
    Close (fun x ↦ F (f x)) fun x ↦ F (g x) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨L, hL0, hL⟩ := hF.exists_nonneg
  refine ⟨L * C + L, fun x ↦ (hL (f x) (g x)).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (hC x) hL0
  linarith

theorem Close.prodMk {f g : S → X} {f' g' : S → Y} (h : Close f g) (h' : Close f' g') :
    Close (fun x ↦ (f x, f' x)) fun x ↦ (g x, g' x) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨max C C', fun x ↦ ?_⟩
  rw [Prod.dist_eq]
  exact max_le_max (hC x) (hC' x)

theorem Close.fst {f g : S → X × Y} (h : Close f g) : Close (fun x ↦ (f x).1) fun x ↦ (g x).1 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun x ↦ ?_⟩
  have := hC x
  rw [Prod.dist_eq] at this
  exact (le_max_left _ _).trans this

theorem Close.snd {f g : S → X × Y} (h : Close f g) : Close (fun x ↦ (f x).2) fun x ↦ (g x).2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun x ↦ ?_⟩
  have := hC x
  rw [Prod.dist_eq] at this
  exact (le_max_right _ _).trans this

theorem IsQuasiIsometry.exists_inverse {f : X → Y} (hf : IsQuasiIsometry f) : ∃ (g : Y → X)
    (N : ℝ), 1 ≤ N ∧ LipBy N f ∧ LipBy N g ∧ (∀ x, dist (g (f x)) x ≤ N) ∧
      ∀ y, dist (f (g y)) y ≤ N := by
  obtain ⟨⟨L₁, h₁⟩, g, ⟨L₂, h₂⟩, ⟨C₁, h₃⟩, C₂, h₄⟩ := hf
  have a₁ : L₁ ≤ max (max L₁ L₂) (max (max C₁ C₂) 1) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have a₂ : L₂ ≤ max (max L₁ L₂) (max (max C₁ C₂) 1) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have a₃ : C₁ ≤ max (max L₁ L₂) (max (max C₁ C₂) 1) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have a₄ : C₂ ≤ max (max L₁ L₂) (max (max C₁ C₂) 1) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  exact ⟨g, _, (le_max_right _ _).trans (le_max_right _ _), h₁.mono a₁, h₂.mono a₂,
    fun x ↦ (h₃ x).trans a₃, fun y ↦ (h₄ y).trans a₄⟩

theorem QuasiIsometric.symm (h : QuasiIsometric X Y) : QuasiIsometric Y X := by
  obtain ⟨f, hf, g, hg, h₁, h₂⟩ := h
  exact ⟨g, hg, f, hf, h₂, h₁⟩

end Close

/-! ## 2. One of two arguments -/

section Dichotomy

variable {R : Type u} [CommRing R] {G : Type v} [PseudoMetricSpace G]

/-- Let `Φ : A × B → G` be such that through each point `p` of `A × B` there is a section of `Φ`.
Then `Φ` depends only on one of its two arguments, up to a bounded error. -/
theorem dichotomy {k : ℕ} (hG : HasAddresses R G k) {N : ℝ} (hN : 1 ≤ N) (c : ℝ) : ∃ D : ℝ,
    ∀ (A : Type w) (B : Type w') [PseudoMetricSpace A] [PseudoMetricSpace B], ConnBy A c →
      ConnBy B c → ∀ Φ : A × B → G, LipBy N Φ → (∀ C : ℝ, ∃ p q, C < dist (Φ p) (Φ q)) →
        (∀ p : A × B, ∃ (u₁ : G → A) (u₂ : G → B), LipBy N u₁ ∧ LipBy N u₂ ∧
          (∀ x, dist (Φ (u₁ x, u₂ x)) x ≤ N) ∧ dist (u₁ (Φ p)) p.1 ≤ N ∧
            dist (u₂ (Φ p)) p.2 ≤ N) →
          (∀ a b b', dist (Φ (a, b)) (Φ (a, b')) ≤ D) ∨
            ∀ a a' b, dist (Φ (a, b)) (Φ (a', b)) ≤ D := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨D, hD⟩ := main_lemma.{u, v, w, w'} hG hN0 c
  refine ⟨N * N + N + D, fun A B _ _ hA hB Φ hΦ hunb hsec ↦ ?_⟩
  have key : ∀ p : A × B, (∀ b, dist (Φ (p.1, b)) (Φ p) ≤ N * N + N + D) ∨
      ∀ a, dist (Φ (a, p.2)) (Φ p) ≤ N * N + N + D := by
    intro p
    obtain ⟨u₁, u₂, h₁, h₂, h₃, h₄, h₅⟩ := hsec p
    rcases hD A B hA hB u₁ u₂ Φ h₁ h₂ hΦ h₃ (Φ p) with h | h
    · refine Or.inl fun b ↦ (dist_triangle _ (Φ (u₁ (Φ p), b)) _).trans (add_le_add ?_ (h b))
      have a₁ : dist (p.1, b) (u₁ (Φ p), b) ≤ N := by
        rw [Prod.dist_eq]
        refine max_le ?_ ((dist_self b).le.trans hN0)
        rw [dist_comm]
        exact h₄
      have a₂ := mul_le_mul_of_nonneg_left a₁ hN0
      exact (hΦ _ _).trans (by linarith)
    · refine Or.inr fun a ↦ (dist_triangle _ (Φ (a, u₂ (Φ p))) _).trans (add_le_add ?_ (h a))
      have a₁ : dist (a, p.2) (a, u₂ (Φ p)) ≤ N := by
        rw [Prod.dist_eq]
        refine max_le ((dist_self a).le.trans hN0) ?_
        rw [dist_comm]
        exact h₅
      have a₂ := mul_le_mul_of_nonneg_left a₁ hN0
      exact (hΦ _ _).trans (by linarith)
  rcases all_or_all hunb key (C := N * N + N + D + (N * N + N + D)) (fun p q hp hq ↦
    (dist_triangle_left _ _ (Φ (p.1, q.2))).trans (add_le_add (hp q.2) (hq p.1))) with h | h
  · exact Or.inl fun a b b' ↦ h (a, b') b
  · exact Or.inr fun a a' b ↦ h (a', b) a

/-- **A space whose holes have addresses is not a product**, up to quasi-isometry. -/
theorem not_quasiIsometric_prod {k : ℕ} (hG : HasAddresses R G k) {Y : Type w} {Z : Type w'}
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] (hY : CoarselyConnected Y)
    (hZ : CoarselyConnected Z) (hY' : UnboundedSpace Y) (hZ' : UnboundedSpace Z) :
    ¬ QuasiIsometric (Y × Z) G := by
  rintro ⟨F, hF⟩
  obtain ⟨E, N, hN, hF₁, hE₁, hEF, hFE⟩ := hF.exists_inverse
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨c₁, hc₁⟩ := hY
  obtain ⟨c₂, hc₂⟩ := hZ
  obtain ⟨D, hD⟩ := dichotomy.{u, v, w, w'} hG hN (max c₁ c₂)
  obtain ⟨y₀, _⟩ := hY' 0
  obtain ⟨z₀, _⟩ := hZ' 0
  -- points with near images are near each other
  have hinj : ∀ p q, dist (F p) (F q) ≤ D → dist p q ≤ N + (N * D + N) + N := by
    intro p q h
    have a₁ := dist_triangle4 p (E (F p)) (E (F q)) q
    have a₂ := hE₁ (F p) (F q)
    have a₃ := mul_le_mul_of_nonneg_left h hN0
    have a₄ := hEF p
    have a₅ := hEF q
    rw [dist_comm] at a₄
    linarith
  rcases hD Y Z (ConnBy.mono (le_max_left _ _) hc₁) (ConnBy.mono (le_max_right _ _) hc₂) F hF₁
    (fun C ↦ by
      obtain ⟨x, y, hxy⟩ := unbounded_of_hasAddresses hG (N + C + N)
      refine ⟨E x, E y, ?_⟩
      have a₁ := dist_triangle4 x (F (E x)) (F (E y)) y
      have a₂ := hFE x
      have a₃ := hFE y
      rw [dist_comm] at a₂
      linarith)
    (fun p ↦ ⟨fun x ↦ (E x).1, fun x ↦ (E x).2, hE₁.fst, hE₁.snd, hFE,
      (le_max_left _ _).trans (hEF p), (le_max_right _ _).trans (hEF p)⟩) with h | h
  · obtain ⟨z, z', hz⟩ := hZ' (N + (N * D + N) + N)
    have a₁ := hinj (y₀, z) (y₀, z') (h y₀ z z')
    rw [Prod.dist_eq] at a₁
    exact absurd ((le_max_right _ _).trans a₁) (not_le.2 hz)
  · obtain ⟨y, y', hy⟩ := hY' (N + (N * D + N) + N)
    have a₁ := hinj (y, z₀) (y', z₀) (h y y' z₀)
    rw [Prod.dist_eq] at a₁
    exact absurd ((le_max_left _ _).trans a₁) (not_le.2 hy)

end Dichotomy

/-! ## 3. One of finitely many factors -/

section Coordinate

theorem exists_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ i, f i ≤ c :=
  ⟨∑ i, |f i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))⟩

theorem dist_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, PseudoMetricSpace (P i)] (p p' : ∀ i, P i) (i : ι) (a a' : P i) :
    dist (Function.update p i a) (Function.update p' i a') ≤ max (dist a a') (dist p p') := by
  refine (dist_pi_le_iff (dist_nonneg.trans (le_max_left _ _))).2 fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
    exact le_max_left _ _
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact (dist_le_pi_dist p p' j).trans (le_max_right _ _)

theorem dist_update_right_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, PseudoMetricSpace (P i)] (p : ∀ i, P i) (i : ι) (a a' : P i) :
    dist (Function.update p i a) (Function.update p i a') ≤ dist a a' := by
  refine (dist_update_le p p i a a').trans ?_
  rw [dist_self]
  exact max_le le_rfl dist_nonneg

variable {ι : Type w'} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : ι → Type w} [∀ l, PseudoMetricSpace (P l)] {X : κ → Type v} [∀ j, PseudoMetricSpace (X j)]
  {R : Type u} [CommRing R]

/-- **A coordinate of a quasi-isometry depends only on one factor**, if the holes of its target have
addresses.  Nothing is asked about the other coordinates. -/
theorem exists_coordinate (j : κ) {k : ℕ} (hj : HasAddresses R (X j) k) (hX : ∀ j, Nonempty (X j))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ l, ConnBy (P l) c) {N : ℝ} (hN : 1 ≤ N)
    {F : (∀ l, P l) → ∀ j, X j} {E : (∀ j, X j) → ∀ l, P l} (hF : LipBy N F) (hE : LipBy N E)
    (hEF : ∀ p, dist (E (F p)) p ≤ N) (hFE : ∀ q, dist (F (E q)) q ≤ N) :
    ∃ (l : ι) (D : ℝ), ∀ p p', p l = p' l → dist (F p j) (F p' j) ≤ D := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨D, hD⟩ := dichotomy.{u, v, w, max w' w} hj hN c
  have hunb : ∀ C : ℝ, ∃ p q, C < dist (F p j) (F q j) := by
    intro C
    obtain ⟨x, y, hxy⟩ := unbounded_of_hasAddresses hj (N + C + N)
    let q₀ : ∀ j, X j := fun j ↦ (hX j).some
    have a₀ : ∀ x : X j, dist (F (E (Function.update q₀ j x)) j) x ≤ N := by
      intro x
      have h := (dist_le_pi_dist _ _ j).trans (hFE (Function.update q₀ j x))
      rwa [Function.update_self] at h
    refine ⟨E (Function.update q₀ j x), E (Function.update q₀ j y), ?_⟩
    have a₁ := dist_triangle4 x (F (E (Function.update q₀ j x)) j)
      (F (E (Function.update q₀ j y)) j) y
    have a₂ := a₀ x
    have a₃ := a₀ y
    rw [dist_comm] at a₂
    linarith
  have key : ∀ l, (∀ p p', p l = p' l → dist (F p j) (F p' j) ≤ D) ∨
      ∀ p a, dist (F p j) (F (Function.update p l a) j) ≤ D := by
    intro l
    have h := hD (P l) (∀ l, P l) (hc l) (connBy_pi hc0 hc)
      (fun q ↦ F (Function.update q.2 l q.1) j) ?_ ?_ ?_
    · rcases h with h | h
      · refine Or.inl fun p p' hpp ↦ ?_
        have h' : dist (F (Function.update p l (p l)) j) (F (Function.update p' l (p l)) j) ≤ D :=
          h (p l) p p'
        rwa [Function.update_eq_self, hpp, Function.update_eq_self] at h'
      · refine Or.inr fun p a ↦ ?_
        have h' : dist (F (Function.update p l (p l)) j) (F (Function.update p l a) j) ≤ D :=
          h (p l) a p
        rwa [Function.update_eq_self] at h'
    · intro q q'
      have a₁ := mul_le_mul_of_nonneg_left (dist_update_le q.2 q'.2 l q.1 q'.1) hN0
      have a₂ := hF (Function.update q.2 l q.1) (Function.update q'.2 l q'.1)
      have a₃ := dist_le_pi_dist (F (Function.update q.2 l q.1))
        (F (Function.update q'.2 l q'.1)) j
      rw [Prod.dist_eq]
      linarith
    · intro C
      obtain ⟨p, q, hpq⟩ := hunb C
      refine ⟨(p l, p), (q l, q), ?_⟩
      change C < dist (F (Function.update p l (p l)) j) (F (Function.update q l (q l)) j)
      rwa [Function.update_eq_self, Function.update_eq_self]
    · rintro ⟨a, b⟩
      -- the section through the point `p` with the coordinate `a` at `l` and the others of `b`
      obtain ⟨p, hp⟩ : ∃ p, p = Function.update b l a := ⟨_, rfl⟩
      have hu : LipBy N fun x ↦ E (Function.update (F p) j x) := by
        intro x x'
        have a₁ := mul_le_mul_of_nonneg_left (dist_update_right_le (F p) j x x') hN0
        have a₂ := hE (Function.update (F p) j x) (Function.update (F p) j x')
        linarith
      have hup : dist (E (Function.update (F p) j (F p j))) p ≤ N := by
        rw [Function.update_eq_self]
        exact hEF p
      refine ⟨fun x ↦ E (Function.update (F p) j x) l,
        fun x ↦ Function.update (E (Function.update (F p) j x)) l (b l), ?_, ?_, ?_, ?_, ?_⟩
      · exact fun x x' ↦ (dist_le_pi_dist _ _ l).trans (hu x x')
      · intro x x'
        refine (dist_update_le _ _ l (b l) (b l)).trans ?_
        rw [dist_self, max_eq_right dist_nonneg]
        exact hu x x'
      · intro x
        change dist (F (Function.update (Function.update (E (Function.update (F p) j x)) l (b l)) l
          (E (Function.update (F p) j x) l)) j) x ≤ N
        rw [Function.update_idem, Function.update_eq_self]
        have h := (dist_le_pi_dist _ _ j).trans (hFE (Function.update (F p) j x))
        rwa [Function.update_self] at h
      · change dist (E (Function.update (F p) j (F (Function.update b l a) j)) l) a ≤ N
        rw [← hp]
        have h := (dist_le_pi_dist _ _ l).trans hup
        have hpl : p l = a := by rw [hp, Function.update_self]
        rwa [hpl] at h
      · change dist (Function.update (E (Function.update (F p) j (F (Function.update b l a) j))) l
          (b l)) b ≤ N
        rw [← hp]
        have h := dist_update_le (E (Function.update (F p) j (F p j))) p l (b l) (b l)
        have hpb : Function.update p l (b l) = b := by
          rw [hp, Function.update_idem, Function.update_eq_self]
        rw [hpb, dist_self, max_eq_right dist_nonneg] at h
        exact h.trans hup
  by_contra hcon
  have hB : ∀ l p a, dist (F p j) (F (Function.update p l a) j) ≤ D := fun l ↦
    (key l).resolve_left fun h ↦ hcon ⟨l, D, h⟩
  -- change one coordinate after the other
  have hall : ∀ (S : Finset ι) (p p' : ∀ l, P l), (∀ i ∉ S, p i = p' i) →
      dist (F p j) (F p' j) ≤ S.card * D := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro p p' h
      rw [funext fun i ↦ h i (Finset.notMem_empty i), dist_self, Finset.card_empty, Nat.cast_zero,
        zero_mul]
    | insert i S hi ih =>
      intro p p' h
      have h₁ := hB i p (p' i)
      have h₂ := ih (Function.update p i (p' i)) p' fun i' hi' ↦ by
        by_cases e : i' = i
        · subst e
          rw [Function.update_self]
        · rw [Function.update_of_ne e]
          exact h i' fun h' ↦ (Finset.mem_insert.1 h').elim e hi'
      have h₃ := dist_triangle (F p j) (F (Function.update p i (p' i)) j) (F p' j)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨p, q, hpq⟩ := hunb ((Finset.univ : Finset ι).card * D)
  exact absurd (hall Finset.univ p q fun i hi ↦ absurd (Finset.mem_univ i) hi) (not_le.2 hpq)

end Coordinate

/-! ## 4. Unique factorization -/

section Factorization

variable {n : ℕ} {X : Fin n → Type v} [∀ j, PseudoMetricSpace (X j)]

/-- **Unique factorization.** -/
theorem uniqueFactorization {R : Fin n → Type u} [∀ j, CommRing (R j)] {k : Fin n → ℕ}
    (hX : ∀ j, HasAddresses (R j) (X j) (k j)) : UniqueFactorization.{v, w} X := by
  intro m P _ hconn hunb F hF
  obtain ⟨E, N, hN, hF₁, hE₁, hEF, hFE⟩ := hF.exists_inverse
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hconn' : ∀ l, ∃ c, ConnBy (P l) c := hconn
  choose c' hc' using hconn'
  obtain ⟨c, hc0, hcc⟩ := exists_bound c'
  have hcoord := fun j ↦ exists_coordinate j (hX j) (fun j ↦ (hX j).2.1) hc0
    (fun l ↦ (hc' l).mono (hcc l)) hN hF₁ hE₁ hEF hFE
  choose σ D' hσ' using hcoord
  obtain ⟨D, hD0, hDD⟩ := exists_bound D'
  have hσ : ∀ j p p', p (σ j) = p' (σ j) → dist (F p j) (F p' j) ≤ D := fun j p p' h ↦
    (hσ' j p p' h).trans (hDD j)
  have hne : ∀ l, Nonempty (P l) := fun l ↦ by
    obtain ⟨x, _⟩ := hunb l 0
    exact ⟨x⟩
  let p₀ : ∀ l, P l := fun l ↦ (hne l).some
  refine ⟨σ, fun l ↦ ?_, fun j a ↦ F (Function.update p₀ (σ j) a) j,
    ⟨D, fun p ↦ (dist_pi_le_iff hD0).2 fun j ↦ hσ j _ _ (Function.update_self _ _ _).symm⟩,
    fun l ↦ ?_⟩
  · -- if no coordinate depends on the factor `l`, then this factor is bounded
    by_contra hl
    have hl' : ∀ j, σ j ≠ l := fun j h ↦ hl ⟨j, h⟩
    obtain ⟨x, y, hxy⟩ := hunb l (N + (N * D + N) + N)
    have a₀ : dist (F (Function.update p₀ l x)) (F (Function.update p₀ l y)) ≤ D := by
      refine (dist_pi_le_iff hD0).2 fun j ↦ hσ j _ _ ?_
      rw [Function.update_of_ne (hl' j), Function.update_of_ne (hl' j)]
    have a₁ := dist_triangle4 (Function.update p₀ l x) (E (F (Function.update p₀ l x)))
      (E (F (Function.update p₀ l y))) (Function.update p₀ l y)
    have a₂ := hE₁ (F (Function.update p₀ l x)) (F (Function.update p₀ l y))
    have a₃ := mul_le_mul_of_nonneg_left a₀ hN0
    have a₄ := hEF (Function.update p₀ l x)
    have a₅ := hEF (Function.update p₀ l y)
    have a₆ := dist_le_pi_dist (Function.update p₀ l x) (Function.update p₀ l y) l
    rw [Function.update_self, Function.update_self] at a₆
    rw [dist_comm] at a₄
    linarith
  · have aux : ∀ (q : ∀ l, P l) (j : Fin n), σ j = l →
        Function.update p₀ l (q l) (σ j) = q (σ j) := by
      rintro q j rfl
      exact Function.update_self _ _ _
    -- complete a point of the block by the coordinates of `F p₀`
    obtain ⟨e, he₁, he₂⟩ : ∃ e : (∀ j : {j // σ j = l}, X j.1) → ∀ j, X j,
        (∀ y j (h : σ j = l), e y j = y ⟨j, h⟩) ∧ ∀ y j, σ j ≠ l → e y j = F p₀ j :=
      ⟨fun y j ↦ if h : σ j = l then y ⟨j, h⟩ else F p₀ j, fun y j h ↦ dif_pos h,
        fun y j h ↦ dif_neg h⟩
    have h : IsQuasiIsometry fun (x : P l) (j : {j // σ j = l}) ↦
        F (Function.update p₀ l x) j.1 := by
      refine ⟨⟨N, fun x x' ↦ ?_⟩, fun y ↦ E (e y) l, ⟨N, fun y y' ↦ ?_⟩,
        ⟨N * D + N + N, fun x ↦ ?_⟩, D + N, fun y ↦ ?_⟩
      · have a₁ := mul_le_mul_of_nonneg_left (dist_update_right_le p₀ l x x') hN0
        have a₂ := hF₁ (Function.update p₀ l x) (Function.update p₀ l x')
        refine (dist_pi_le_iff (add_nonneg (mul_nonneg hN0 dist_nonneg) hN0)).2 fun j ↦ ?_
        exact (dist_le_pi_dist _ _ j.1).trans (by linarith)
      · have a₀ : dist (e y) (e y') ≤ dist y y' := by
          refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
          by_cases hj : σ j = l
          · rw [he₁ y j hj, he₁ y' j hj]
            exact dist_le_pi_dist y y' ⟨j, hj⟩
          · rw [he₂ y j hj, he₂ y' j hj, dist_self]
            exact dist_nonneg
        have a₁ := mul_le_mul_of_nonneg_left a₀ hN0
        have a₂ := hE₁ (e y) (e y')
        exact (dist_le_pi_dist _ _ l).trans (by linarith)
      · have a₀ : dist (e fun j ↦ F (Function.update p₀ l x) j.1) (F (Function.update p₀ l x))
            ≤ D := by
          refine (dist_pi_le_iff hD0).2 fun j ↦ ?_
          by_cases hj : σ j = l
          · rw [he₁ _ j hj, dist_self]
            exact hD0
          · rw [he₂ _ j hj]
            refine hσ j _ _ ?_
            rw [Function.update_of_ne hj]
        have a₁ := mul_le_mul_of_nonneg_left a₀ hN0
        have a₂ := hE₁ (e fun j ↦ F (Function.update p₀ l x) j.1) (F (Function.update p₀ l x))
        have a₃ := hEF (Function.update p₀ l x)
        have a₄ := dist_triangle (E (e fun j ↦ F (Function.update p₀ l x) j.1))
          (E (F (Function.update p₀ l x))) (Function.update p₀ l x)
        have a₅ := dist_le_pi_dist (E (e fun j ↦ F (Function.update p₀ l x) j.1))
          (Function.update p₀ l x) l
        rw [Function.update_self] at a₅
        change dist (E (e fun j ↦ F (Function.update p₀ l x) j.1) l) x ≤ N * D + N + N
        linarith
      · refine (dist_pi_le_iff (add_nonneg hD0 hN0)).2 fun j ↦ ?_
        have a₁ := hσ j.1 (Function.update p₀ l (E (e y) l)) (E (e y)) (aux _ _ j.2)
        have a₂ := (dist_le_pi_dist _ _ j.1).trans (hFE (e y))
        rw [he₁ y j.1 j.2] at a₂
        exact (dist_triangle _ (F (E (e y)) j.1) _).trans (add_le_add a₁ a₂)
    refine (congrArg IsQuasiIsometry (funext fun x ↦ funext fun j ↦ ?_)).mpr h
    obtain ⟨j, hj⟩ := j
    subst hj
    rfl

/-- **The factors match.**  If the holes of all factors on both sides have addresses, then a
quasi-isometry between the two products is close to a product of quasi-isometries between the
factors, in some order. -/
theorem factorization_matches {R : Fin n → Type u} [∀ j, CommRing (R j)] {k : Fin n → ℕ}
    (hX : ∀ j, HasAddresses (R j) (X j) (k j)) {m : ℕ} {P : Fin m → Type w}
    [∀ l, PseudoMetricSpace (P l)] {R' : Fin m → Type u'} [∀ l, CommRing (R' l)] {k' : Fin m → ℕ}
    (hP : ∀ l, HasAddresses (R' l) (P l) (k' l)) {F : (∀ l, P l) → ∀ j, X j}
    (hF : IsQuasiIsometry F) : ∃ σ : Fin n → Fin m, Function.Bijective σ ∧
      ∃ f : ∀ j, P (σ j) → X j, (∀ j, IsQuasiIsometry (f j)) ∧
        Close F fun p j ↦ f j (p (σ j)) := by
  have hXc : ∀ j, CoarselyConnected (X j) := fun j ↦ by
    have := nontrivial_of_hasAddresses (hX j)
    obtain ⟨c, _, hc⟩ := connBy_of_acyclic (hX j).1 (hX j).2.2.1
    exact ⟨c, hc⟩
  have hPc : ∀ l, CoarselyConnected (P l) := fun l ↦ by
    have := nontrivial_of_hasAddresses (hP l)
    obtain ⟨c, _, hc⟩ := connBy_of_acyclic (hP l).1 (hP l).2.2.1
    exact ⟨c, hc⟩
  obtain ⟨σ, hσ, f, hf, hb⟩ := uniqueFactorization hX m P hPc
    (fun l ↦ unbounded_of_hasAddresses (hP l)) F hF
  obtain ⟨hF₁, E, hE₁, h₁, h₂⟩ := hF
  obtain ⟨τ, hτ, _⟩ := uniqueFactorization hP n X hXc
    (fun j ↦ unbounded_of_hasAddresses (hX j)) E ⟨hE₁, F, hF₁, h₂, h₁⟩
  have hbij : Function.Bijective σ := (Fintype.bijective_iff_surjective_and_card σ).2
    ⟨hσ, le_antisymm (Fintype.card_le_of_surjective τ hτ) (Fintype.card_le_of_surjective σ hσ)⟩
  refine ⟨σ, hbij, f, fun j ↦ ?_, hf⟩
  obtain ⟨⟨L, hL⟩, G, hG, ⟨C₁, h₃⟩, C₂, h₄⟩ := hb (σ j)
  let q₀ : ∀ j, X j := fun j ↦ (hX j).2.1.some
  refine ⟨⟨L, fun x x' ↦ (dist_le_pi_dist _ _ (⟨j, rfl⟩ : {i // σ i = σ j})).trans (hL x x')⟩,
    fun x ↦ G fun i ↦ Function.update q₀ j x i.1, ?_, ⟨C₁, fun x ↦ ?_⟩, C₂, fun x ↦ ?_⟩
  · refine hG.comp (g := fun (x : X j) (i : {i // σ i = σ j}) ↦ Function.update q₀ j x i.1)
      ⟨1, lipBy_of_dist_le le_rfl fun x x' ↦ ?_⟩
    refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
    exact (dist_le_pi_dist _ _ i.1).trans (dist_update_right_le q₀ j x x')
  · have e : (fun i : {i // σ i = σ j} ↦ Function.update q₀ j (f j x) i.1)
        = fun i : {i // σ i = σ j} ↦ f i.1 (cast (congrArg P i.2.symm) x) := by
      funext ⟨i, hi⟩
      obtain rfl : i = j := hbij.1 hi
      exact Function.update_self _ _ _
    change dist (G fun i : {i // σ i = σ j} ↦ Function.update q₀ j (f j x) i.1) x ≤ C₁
    rw [e]
    exact h₃ x
  · have h := (dist_le_pi_dist _ _ (⟨j, rfl⟩ : {i // σ i = σ j})).trans
      (h₄ fun i ↦ Function.update q₀ j x i.1)
    have e : Function.update q₀ j x j = x := Function.update_self _ _ _
    change dist (f j (G fun i : {i // σ i = σ j} ↦ Function.update q₀ j x i.1))
      (Function.update q₀ j x j) ≤ C₂ at h
    rwa [e] at h

end Factorization

end

end GroupApproximation.PrimeGroups

import GroupApproximation.SmoothCAT.Parts
import GroupApproximation.SmoothCAT.PiecewiseAffine

/-!
# Two tools for the thickening

* `exists_isPLHomeo_of_linear`: a linear map that is bijective from the cone over a finite complex
  to a vector space has a piecewise linear inverse.
* `IsSlice.injOn` and `IsSlice.exists_preimage`: a linear map is bijective from the cone over a
  complex of chains of finite sets to a set `Z` of nonnegative vectors, if the support of each
  vector in `Z` is one of these sets. This is the barycentric subdivision, with vectors `m j`
  instead of the barycentres, and relative to a subcomplex that is not subdivided.
-/

namespace SmoothCAT

namespace Thicken

/-! ### Linear maps on cones over complexes -/

/-- The linear form with the coefficients `w`. -/
noncomputable def form {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, x k * w k
  map_add' x y := by
    show ∑ k, (x + y) k * w k = ∑ k, x k * w k + ∑ k, y k * w k
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_mul (x k) (y k) (w k)
  map_smul' c x := by
    show ∑ k, (c • x) k * w k = c * ∑ k, x k * w k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc c (x k) (w k)

theorem form_apply {ι : Type*} [Fintype ι] (w x : ι → ℝ) : form w x = ∑ k, x k * w k := rfl

/-- If `form w z = 0` and `z ≥ 0` is positive somewhere where `w` is positive, then it is positive
somewhere where `w` is negative. -/
theorem exists_neg_of_form_eq_zero {ι : Type*} [Fintype ι] {w z : ι → ℝ} (h0 : ∀ u, 0 ≤ z u)
    (h : ∑ k, z k * w k = 0) {u : ι} (hz : z u ≠ 0) (hw : 0 < w u) : ∃ u', z u' ≠ 0 ∧ w u' < 0 := by
  by_contra hc
  have h1 : ∀ k ∈ Finset.univ, 0 ≤ z k * w k := by
    intro k _
    by_cases hk : z k = 0
    · rw [hk, zero_mul]
    · exact mul_nonneg (h0 k) (not_lt.1 fun h' => hc ⟨k, hk, h'⟩)
  exact mul_ne_zero hz hw.ne' ((Finset.sum_eq_zero_iff_of_nonneg h1).1 h u (Finset.mem_univ u))

section Linear

variable {W E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The vectors with support in `s`. -/
def coords (s : Finset W) : Submodule ℝ (W → ℝ) where
  carrier := {x | ∀ w, w ∉ s → x w = 0}
  add_mem' {x y} hx hy w hw := by
    show x w + y w = 0
    rw [hx w hw, hy w hw, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx w hw := by
    show c * x w = 0
    rw [hx w hw, mul_zero]

/-- A linear map that is injective on the cone over a complex is injective on the span of each
simplex. -/
theorem eq_zero_of_support {S : Cx W} {T : (W → ℝ) →ₗ[ℝ] E} (hi : Set.InjOn T S.cone) {s : Finset W}
    (hs : s = ∅ ∨ s ∈ S.faces) {x : W → ℝ} (hx : ∀ w, w ∉ s → x w = 0) (h : T x = 0) : x = 0 := by
  rcases hs with rfl | hs
  · funext w
    exact hx w (Finset.notMem_empty w)
  have hc : ∀ y : W → ℝ, (∀ w, w ∉ s → y w = 0) → (fun w => max (y w) 0) ∈ S.cone := by
    intro y hy
    refine ⟨fun w => le_max_right _ _, Or.inr ⟨s, hs, fun w hw => ?_⟩⟩
    by_contra h'
    apply hw
    show max (y w) 0 = 0
    rw [hy w h', max_self]
  have e : x = (fun w => max (x w) 0) - fun w => max (-x w) 0 := by
    funext w
    show x w = max (x w) 0 - max (-x w) 0
    rcases le_total (x w) 0 with h' | h'
    · rw [max_eq_right h', max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h', max_eq_right (by linarith)]
      ring
  have e' : (fun w => max (x w) 0) = fun w => max (-x w) 0 := by
    refine hi (hc x hx) (hc (fun w => -x w) fun w hw => by
      show -x w = 0
      rw [hx w hw, neg_zero]) ?_
    rw [← sub_eq_zero, ← map_sub, ← e]
    exact h
  rw [e, e', sub_self]

theorem exists_inverse_on {S : Cx W} {T : (W → ℝ) →ₗ[ℝ] E} (hi : Set.InjOn T S.cone)
    {s : Finset W} (hs : s = ∅ ∨ s ∈ S.faces) :
    ∃ G : E →ₗ[ℝ] (W → ℝ), ∀ x : W → ℝ, (∀ w, w ∉ s → x w = 0) → G (T x) = x := by
  obtain ⟨G, hG⟩ := (T.domRestrict (coords s)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext (eq_zero_of_support hi hs x.2 hx))
  exact ⟨(coords s).subtype ∘ₗ G, fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hG (⟨x, hx⟩ : coords s))⟩

end Linear

/-- The possible supports of the vectors in the cone. -/
abbrev Supports {W : Type*} (S : Cx W) : Type _ := {s : Finset W // s = ∅ ∨ s ∈ S.faces}

/-- **A linear map that is bijective from the cone over a finite complex to a vector space is a
piecewise linear homeomorphism.** -/
theorem exists_isPLHomeo_of_linear {W E : Type*} [Fintype W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Cx W} {T : (W → ℝ) →ₗ[ℝ] E}
    (hi : Set.InjOn T S.cone) (hs : ∀ y, ∃ x ∈ S.cone, T x = y) :
    ∃ g : E → W → ℝ, IsPLHomeo T g S.cone Set.univ := by
  classical
  choose g hg hTg using hs
  have hex : ∀ s : Supports S, ∃ G : E →ₗ[ℝ] (W → ℝ),
      ∀ x : W → ℝ, (∀ w, w ∉ s.1 → x w = 0) → G (T x) = x :=
    fun s => exists_inverse_on hi s.2
  choose G hG using hex
  have hGc : ∀ s, Continuous (G s) := fun s => (G s).continuous_of_finiteDimensional
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hgG : ∀ y, ∃ s : Supports S, G s y = g y ∧ ∀ w, w ∉ s.1 → g y w = 0 := by
    intro y
    have hs : ∃ s : Supports S, ∀ w, w ∉ s.1 → g y w = 0 := by
      rcases (hg y).2 with h | ⟨s, hs, h⟩
      · exact ⟨⟨∅, Or.inl rfl⟩, fun w _ => congrFun h w⟩
      · exact ⟨⟨s, Or.inr hs⟩, fun w hw => by
          by_contra h'
          exact hw (h w h')⟩
    obtain ⟨s, hs⟩ := hs
    have h1 := hG s (g y) hs
    rw [hTg] at h1
    exact ⟨s, h1, hs⟩
  have hcont : Continuous g := by
    refine continuous_iff_isClosed.2 fun D hD => ?_
    have e : g ⁻¹' D = ⋃ s : Supports S, (G s) ⁻¹' D ∩ ({y | ∀ w, 0 ≤ G s y w} ∩
        ({y | ∀ w, w ∉ s.1 → G s y w = 0} ∩ {y | T (G s y) = y})) := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · intro hy
        obtain ⟨s, h1, h2⟩ := hgG y
        refine ⟨s, ?_, fun w => ?_, fun w hw => ?_, ?_⟩
        · show G s y ∈ D
          rw [h1]
          exact hy
        · rw [h1]
          exact (hg y).1 w
        · rw [h1]
          exact h2 w hw
        · show T (G s y) = y
          rw [h1]
          exact hTg y
      · rintro ⟨s, h1, h2, h3, h4⟩
        have h5 : G s y ∈ S.cone := by
          refine ⟨h2, ?_⟩
          rcases s.2 with h | h
          · exact Or.inl (funext fun w => h3 w (by rw [h]; exact Finset.notMem_empty w))
          · refine Or.inr ⟨s.1, h, fun w hw => ?_⟩
            by_contra h'
            exact hw (h3 w h')
        have h6 : g y = G s y := hi (hg y) h5 ((hTg y).trans (Eq.symm h4))
        show g y ∈ D
        rw [h6]
        exact h1
    rw [e]
    refine isClosed_iUnion_of_finite fun s => (hD.preimage (hGc s)).inter
      (IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_eq (hTc.comp (hGc s)) continuous_id)))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun w =>
        isClosed_le continuous_const ((continuous_apply w).comp (hGc s))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply w).comp (hGc s)) continuous_const
  refine ⟨g, fun _ _ => Set.mem_univ _, fun y _ => hg y,
    fun x hx => hi (hg _) hx (hTg _), fun y _ => hTg y,
    IsPiecewiseAffineOn.of_linearMap T S.cone, hcont.continuousOn, fun y _ =>
      ⟨Set.univ, Filter.univ_mem, Finset.univ.image fun s : Supports S => (G s).toAffineMap,
        fun y' _ => ?_⟩⟩
  obtain ⟨s, h1, -⟩ := hgG y'
  exact ⟨(G s).toAffineMap, Finset.mem_image_of_mem _ (Finset.mem_univ s), h1.symm⟩

/-! ### Cones over complexes of chains -/

section ChainCone

variable {V U J : Type*}

/-- The nonnegative vectors `x` on `V ⊕ J` with these properties: the support in `V` lies in a
member of `P`; the support in `J` lies in `Q`, and its sets `b j` form a chain; each of them
contains `io v` for each `v` in the support. -/
def chainCone (io : V → U) (P : Set (Finset V)) (Q : Set J) (b : J → Finset U) : Set (V ⊕ J → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ (∃ s ∈ P, ∀ v, x (Sum.inl v) ≠ 0 → v ∈ s) ∧
    (∀ j, x (Sum.inr j) ≠ 0 → j ∈ Q ∧ ∀ v, x (Sum.inl v) ≠ 0 → io v ∈ b j) ∧
    ∀ j j', x (Sum.inr j) ≠ 0 → x (Sum.inr j') ≠ 0 → b j ⊆ b j' ∨ b j' ⊆ b j}

theorem chainCone_mono {io : V → U} {P : Set (Finset V)} {Q : Set J} {b : J → Finset U}
    {x y : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) (hy : ∀ k, 0 ≤ y k)
    (h : ∀ k, y k ≠ 0 → x k ≠ 0) : y ∈ chainCone io P Q b := by
  obtain ⟨-, ⟨s, hs, hsx⟩, h1, h2⟩ := hx
  exact ⟨hy, ⟨s, hs, fun v hv => hsx v (h _ hv)⟩, fun j hj => ⟨(h1 j (h _ hj)).1, fun v hv =>
    (h1 j (h _ hj)).2 v (h _ hv)⟩, fun j j' hj hj' => h2 j j' (h _ hj) (h _ hj')⟩

/-- Subtract a part of one coordinate. -/
theorem ne_zero_of_sub_single {ι : Type*} [DecidableEq ι] {x : ι → ℝ} {j : ι} {c : ℝ} (h0 : 0 ≤ c)
    (hc : c ≤ x j) {k : ι} (hk : (x - Pi.single j c : ι → ℝ) k ≠ 0) : x k ≠ 0 := by
  intro h
  apply hk
  rw [Pi.sub_apply]
  by_cases e : k = j
  · subst e
    rw [Pi.single_eq_same]
    linarith
  · rw [Pi.single_eq_of_ne e, h, sub_zero]

theorem single_nonneg {ι : Type*} [DecidableEq ι] (j : ι) {c : ℝ} (h0 : 0 ≤ c) (k : ι) :
    0 ≤ (Pi.single j c : ι → ℝ) k := by
  rw [Pi.single_apply]
  split_ifs
  · exact h0
  · exact le_rfl

theorem sub_single_nonneg {ι : Type*} [DecidableEq ι] {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) {j : ι}
    {c : ℝ} (hc : c ≤ x j) (k : ι) : 0 ≤ (x - Pi.single j c : ι → ℝ) k := by
  rw [Pi.sub_apply]
  by_cases e : k = j
  · subst e
    rw [Pi.single_eq_same]
    linarith
  · rw [Pi.single_eq_of_ne e, sub_zero]
    exact hx k

variable [DecidableEq U]

/-- The image of a basis vector: the vertex `io v`, or the vector `m j`. -/
noncomputable def col (io : V → U) (m : J → U → ℝ) : V ⊕ J → U → ℝ :=
  Sum.elim (fun v u => if io v = u then 1 else 0) m

theorem col_inl_ne_zero {io : V → U} {m : J → U → ℝ} {v : V} {u : U} :
    col io m (Sum.inl v) u ≠ 0 ↔ io v = u := by
  show (if io v = u then (1 : ℝ) else 0) ≠ 0 ↔ io v = u
  by_cases h : io v = u
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

theorem col_inl_of_ne {io : V → U} {m : J → U → ℝ} {v : V} {u : U} (h : io v ≠ u) :
    col io m (Sum.inl v) u = 0 := if_neg h

theorem col_inl_self (io : V → U) (m : J → U → ℝ) (v : V) : col io m (Sum.inl v) (io v) = 1 :=
  if_pos rfl

theorem col_nonneg {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) (k : V ⊕ J) (u : U) :
    0 ≤ col io m k u := by
  rcases k with v | j
  · show 0 ≤ if io v = u then (1 : ℝ) else 0
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · exact hm j u

variable [Fintype V] [Fintype J]

/-- The linear map with the columns `col io m`. -/
noncomputable def chainMap (io : V → U) (m : J → U → ℝ) : (V ⊕ J → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.pi fun u => form fun k => col io m k u

theorem chainMap_apply (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) (u : U) :
    chainMap io m x u = ∑ k, x k * col io m k u := rfl

theorem chainMap_nonneg {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) {x : V ⊕ J → ℝ}
    (hx : ∀ k, 0 ≤ x k) (u : U) : 0 ≤ chainMap io m x u := by
  rw [chainMap_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (col_nonneg hm k u)

theorem chainMap_ne_zero {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) {x : V ⊕ J → ℝ}
    (hx : ∀ k, 0 ≤ x k) {u : U} :
    chainMap io m x u ≠ 0 ↔ ∃ k, x k ≠ 0 ∧ col io m k u ≠ 0 := by
  rw [chainMap_apply]
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
  · rintro ⟨k, h1, h2⟩ h
    exact mul_ne_zero h1 h2 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hx k) (col_nonneg hm k u)).1 h k (Finset.mem_univ k))

theorem chainMap_single [DecidableEq V] [DecidableEq J] (io : V → U) (m : J → U → ℝ) (j : J) (c : ℝ)
    (u : U) : chainMap io m (Pi.single (Sum.inr j) c) u = c * m j u := by
  rw [chainMap_apply]
  refine (Fintype.sum_eq_single (Sum.inr j) fun k hk => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hk, zero_mul]
  · rw [Pi.single_eq_same]
    rfl

/-- On vectors without a part in `J` the map is `io`. -/
theorem chainMap_io {io : V → U} (hio : Function.Injective io) {m : J → U → ℝ} {x : V ⊕ J → ℝ}
    (hx : ∀ j, x (Sum.inr j) = 0) (v : V) : chainMap io m x (io v) = x (Sum.inl v) := by
  rw [chainMap_apply]
  refine (Fintype.sum_eq_single (Sum.inl v) fun k hk => ?_).trans ?_
  · rcases k with w | j
    · have h : io w ≠ io v := fun e => hk (congrArg Sum.inl (hio e))
      rw [col_inl_of_ne h, mul_zero]
    · rw [hx j, zero_mul]
  · rw [col_inl_self, mul_one]

/-- A linear form of the image. -/
theorem form_chainMap [Fintype U] (w : U → ℝ) (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) :
    form w (chainMap io m x) = ∑ k, x k * form w (col io m k) := by
  have h1 : form w (chainMap io m x) = ∑ u, ∑ k, x k * col io m k u * w u := by
    rw [form_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [chainMap_apply, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [form_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

/-- If `x` has a part in `J`, then the largest of its sets `b j` is the support of the image. -/
theorem exists_top {io : V → U} {P : Set (Finset V)} {Q : Set J} {b : J → Finset U}
    {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) (hb : ∀ j ∈ Q, ∀ u, m j u ≠ 0 ↔ u ∈ b j)
    {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {j₀ : J} (h0 : x (Sum.inr j₀) ≠ 0) :
    ∃ j ∈ Q, x (Sum.inr j) ≠ 0 ∧ ∀ u, chainMap io m x u ≠ 0 ↔ u ∈ b j := by
  classical
  obtain ⟨hx0, -, hxQ, hxc⟩ := hx
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => x (Sum.inr j) ≠ 0) (fun j => (b j).card)
    ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hj' : x (Sum.inr j) ≠ 0 := (Finset.mem_filter.1 hj).2
  have hle : ∀ i, x (Sum.inr i) ≠ 0 → b i ⊆ b j := by
    intro i h1
    rcases hxc i j h1 hj' with h2 | h2
    · exact h2
    · exact (Finset.eq_of_subset_of_card_le h2
        (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))).ge
  refine ⟨j, (hxQ j hj').1, hj', fun u => ?_⟩
  rw [chainMap_ne_zero hm hx0]
  constructor
  · rintro ⟨v | i, h1, h2⟩
    · rw [← col_inl_ne_zero.1 h2]
      exact (hxQ j hj').2 v h1
    · exact hle i h1 ((hb i (hxQ i h1).1 u).1 h2)
  · intro hu
    exact ⟨Sum.inr j, hj', (hb j (hxQ j hj').1 u).2 hu⟩

end ChainCone

/-- What is needed for a bijection from the cone over the complex of chains to `Z`. -/
structure IsSlice {V U J : Type*} [Fintype V] [Fintype J] [DecidableEq U] (io : V → U)
    (P : Set (Finset V)) (Q : Set J) (b : J → Finset U) (m : J → U → ℝ) (Z : Set (U → ℝ)) :
    Prop where
  io_inj : Function.Injective io
  empty : ∅ ∈ P
  m_nonneg : ∀ j u, 0 ≤ m j u
  m_ne_zero : ∀ j ∈ Q, ∀ u, m j u ≠ 0 ↔ u ∈ b j
  b_inj : ∀ j ∈ Q, ∀ j' ∈ Q, b j = b j' → j = j'
  nonneg : ∀ z ∈ Z, ∀ u, 0 ≤ z u
  maps : ∀ x ∈ chainCone io P Q b, chainMap io m x ∈ Z
  /-- The support of a vector in `Z` comes from `P` or is one of the sets `b j`. -/
  split : ∀ z ∈ Z, (∃ s ∈ P, ∀ u, z u ≠ 0 → ∃ v ∈ s, io v = u) ∨ ∃ j ∈ Q, ∀ u, z u ≠ 0 ↔ u ∈ b j
  disj : ∀ j ∈ Q, ∀ s ∈ P, ∃ u ∈ b j, ∀ v ∈ s, io v ≠ u
  sub : ∀ z ∈ Z, ∀ j ∈ Q, ∀ c : ℝ, 0 ≤ c → (∀ u, c * m j u ≤ z u) → (fun u => z u - c * m j u) ∈ Z

namespace IsSlice

variable {V U J : Type*} [Fintype V] [Fintype J] [DecidableEq U] {io : V → U} {P : Set (Finset V)}
  {Q : Set J} {b : J → Finset U} {m : J → U → ℝ} {Z : Set (U → ℝ)} (h : IsSlice io P Q b m Z)
include h

/-- If the support of the image comes from `P`, then `x` has no part in `J`. -/
theorem inr_eq_zero {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {s : Finset V} (hs : s ∈ P)
    (hz : ∀ u, chainMap io m x u ≠ 0 → ∃ v ∈ s, io v = u) (j : J) : x (Sum.inr j) = 0 := by
  by_contra h0
  obtain ⟨j', hj', -, hu⟩ := exists_top h.m_nonneg h.m_ne_zero hx h0
  obtain ⟨u, hu1, hu2⟩ := h.disj j' hj' s hs
  obtain ⟨v, hv, e⟩ := hz u ((hu u).2 hu1)
  exact hu2 v hv e

/-- If the support of the image is `b j`, then `x` is positive at `j`. -/
theorem inr_ne_zero {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {j : J} (hj : j ∈ Q)
    (hz : ∀ u, chainMap io m x u ≠ 0 ↔ u ∈ b j) : x (Sum.inr j) ≠ 0 := by
  by_cases h0 : ∃ j₀, x (Sum.inr j₀) ≠ 0
  · obtain ⟨j₀, h0⟩ := h0
    obtain ⟨j', hj', h1, hu⟩ := exists_top h.m_nonneg h.m_ne_zero hx h0
    rw [h.b_inj j hj j' hj' (Finset.ext fun u => (hz u).symm.trans (hu u))]
    exact h1
  · exfalso
    obtain ⟨s, hs, hsx⟩ := hx.2.1
    obtain ⟨u, hu1, hu2⟩ := h.disj j hj s hs
    obtain ⟨v | i, h1, h2⟩ := (chainMap_ne_zero h.m_nonneg hx.1).1 ((hz u).2 hu1)
    · exact hu2 v (hsx v h1) (col_inl_ne_zero.1 h2)
    · exact h0 ⟨i, h1⟩

theorem add_single_mem [DecidableEq V] [DecidableEq J] {x : V ⊕ J → ℝ}
    (hx : x ∈ chainCone io P Q b) {j : J} (hj : j ∈ Q) {c : ℝ} (h0 : 0 ≤ c)
    (hb : ∀ u, chainMap io m x u ≠ 0 → u ∈ b j) :
    (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) ∈ chainCone io P Q b := by
  have hne : ∀ v, (Sum.inl v : V ⊕ J) ≠ Sum.inr j := fun v => Sum.inl_ne_inr
  have hl : ∀ v, (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) (Sum.inl v) = x (Sum.inl v) := by
    intro v
    rw [Pi.add_apply, Pi.single_eq_of_ne (hne v), add_zero]
  have hr : ∀ i, (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) (Sum.inr i) ≠ 0 →
      i = j ∨ x (Sum.inr i) ≠ 0 := by
    intro i hi
    by_cases e : i = j
    · exact Or.inl e
    · right
      have e' : (Sum.inr i : V ⊕ J) ≠ Sum.inr j := fun e' => e (Sum.inr_injective e')
      rw [Pi.add_apply, Pi.single_eq_of_ne e', add_zero] at hi
      exact hi
  have hv : ∀ v, x (Sum.inl v) ≠ 0 → io v ∈ b j := fun v h1 =>
    hb _ ((chainMap_ne_zero h.m_nonneg hx.1).2 ⟨Sum.inl v, h1, col_inl_ne_zero.2 rfl⟩)
  have hs : ∀ i, x (Sum.inr i) ≠ 0 → b i ⊆ b j := fun i h1 u hu =>
    hb u ((chainMap_ne_zero h.m_nonneg hx.1).2
      ⟨Sum.inr i, h1, (h.m_ne_zero i (hx.2.2.1 i h1).1 u).2 hu⟩)
  obtain ⟨s, hsP, hsx⟩ := hx.2.1
  refine ⟨fun k => add_nonneg (hx.1 k) (single_nonneg _ h0 k), ⟨s, hsP, fun v h1 => hsx v ?_⟩,
    fun i hi => ⟨?_, fun v h1 => ?_⟩, fun i i' hi hi' => ?_⟩
  · rw [hl] at h1
    exact h1
  · rcases hr i hi with e | h2
    · rw [e]
      exact hj
    · exact (hx.2.2.1 i h2).1
  · rw [hl] at h1
    rcases hr i hi with e | h2
    · rw [e]
      exact hv v h1
    · exact (hx.2.2.1 i h2).2 v h1
  · rcases hr i hi with e | h1
    · rcases hr i' hi' with e' | h2
      · rw [e, e']
        exact Or.inl (Finset.Subset.refl _)
      · rw [e]
        exact Or.inr (hs i' h2)
    · rcases hr i' hi' with e' | h2
      · rw [e']
        exact Or.inl (hs i h1)
      · exact hx.2.2.2 i i' h1 h2

variable [Fintype U]

theorem injOn : Set.InjOn (chainMap io m) (chainCone io P Q b) := by
  classical
  have key : ∀ (n : ℕ) (x y : V ⊕ J → ℝ), x ∈ chainCone io P Q b → y ∈ chainCone io P Q b →
      chainMap io m x = chainMap io m y →
      (Finset.univ.filter fun u => chainMap io m x u ≠ 0).card = n → x = y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hx hy e hn
      rcases h.split _ (h.maps x hx) with ⟨s, hs, hz⟩ | ⟨j, hj, hz⟩
      · have hxr := h.inr_eq_zero hx hs hz
        have hyr := h.inr_eq_zero hy hs (by rw [← e]; exact hz)
        funext k
        rcases k with v | j
        · rw [← chainMap_io (m := m) h.io_inj hxr v, ← chainMap_io (m := m) h.io_inj hyr v, e]
        · rw [hxr j, hyr j]
      · obtain ⟨c, hc⟩ : ∃ c, c = min (x (Sum.inr j)) (y (Sum.inr j)) := ⟨_, rfl⟩
        have h0 : 0 ≤ c := by
          rw [hc]
          exact le_min (hx.1 _) (hy.1 _)
        have hcx : c ≤ x (Sum.inr j) := by
          rw [hc]
          exact min_le_left _ _
        have hcy : c ≤ y (Sum.inr j) := by
          rw [hc]
          exact min_le_right _ _
        have hx' := chainCone_mono hx (sub_single_nonneg hx.1 hcx) fun k =>
          ne_zero_of_sub_single h0 hcx
        have hy' := chainCone_mono hy (sub_single_nonneg hy.1 hcy) fun k =>
          ne_zero_of_sub_single h0 hcy
        have e' : chainMap io m (x - Pi.single (Sum.inr j) c) =
            chainMap io m (y - Pi.single (Sum.inr j) c) := by
          rw [map_sub, map_sub, e]
        have hlt : (Finset.univ.filter fun u =>
            chainMap io m (x - Pi.single (Sum.inr j) c) u ≠ 0).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun he => ?_⟩)
          · refine Finset.mem_filter.2 ⟨Finset.mem_univ u, ?_⟩
            obtain ⟨k, h1, h2⟩ :=
              (chainMap_ne_zero h.m_nonneg hx'.1).1 (Finset.mem_filter.1 hu).2
            exact (chainMap_ne_zero h.m_nonneg hx.1).2 ⟨k, ne_zero_of_sub_single h0 hcx h1, h2⟩
          · have hz' : ∀ u, chainMap io m (x - Pi.single (Sum.inr j) c) u ≠ 0 ↔ u ∈ b j := by
              intro u
              have h1 := Finset.ext_iff.1 he u
              rw [Finset.mem_filter, Finset.mem_filter] at h1
              rw [← hz u]
              exact ⟨fun h2 => (h1.1 ⟨Finset.mem_univ u, h2⟩).2,
                fun h2 => (h1.2 ⟨Finset.mem_univ u, h2⟩).2⟩
            have k1 := h.inr_ne_zero hx' hj hz'
            have k2 := h.inr_ne_zero hy' hj (by rw [← e']; exact hz')
            rw [Pi.sub_apply, Pi.single_eq_same] at k1 k2
            rcases min_choice (x (Sum.inr j)) (y (Sum.inr j)) with h1 | h1
            · exact k1 (sub_eq_zero.2 (hc.trans h1).symm)
            · exact k2 (sub_eq_zero.2 (hc.trans h1).symm)
        exact sub_left_inj.1 (ih _ hlt _ _ hx' hy' e' rfl)
  exact fun x hx y hy e => key _ x y hx hy e rfl

theorem exists_preimage {z : U → ℝ} (hz : z ∈ Z) :
    ∃ x ∈ chainCone io P Q b, chainMap io m x = z := by
  classical
  have key : ∀ (n : ℕ) (z : U → ℝ), z ∈ Z → (Finset.univ.filter fun u => z u ≠ 0).card = n →
      ∃ x ∈ chainCone io P Q b, chainMap io m x = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz hn
      rcases h.split z hz with ⟨s, hs, hzs⟩ | ⟨j, hj, hzj⟩
      · refine ⟨Sum.elim (fun v => z (io v)) fun _ => 0, ⟨?_, ⟨s, hs, fun v hv => ?_⟩,
          fun j hj => (hj rfl).elim, fun j _ hj => (hj rfl).elim⟩, ?_⟩
        · rintro (v | j)
          · exact h.nonneg z hz (io v)
          · exact le_rfl
        · obtain ⟨w, hw, e⟩ := hzs (io v) hv
          rw [← h.io_inj e]
          exact hw
        · funext u
          by_cases hu : ∃ v, io v = u
          · obtain ⟨v, rfl⟩ := hu
            exact chainMap_io h.io_inj (fun _ => rfl) v
          · have h1 : z u = 0 := by
              by_contra h1
              obtain ⟨v, -, e⟩ := hzs u h1
              exact hu ⟨v, e⟩
            rw [h1, chainMap_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            rcases k with v | j
            · have h2 : io v ≠ u := fun e => hu ⟨v, e⟩
              rw [col_inl_of_ne h2, mul_zero]
            · exact zero_mul _
      · obtain ⟨u₁, hu₁, -⟩ := h.disj j hj ∅ h.empty
        obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (b j) (fun u => z u / m j u) ⟨u₁, hu₁⟩
        have hpos : ∀ u ∈ b j, 0 < m j u := fun u hu =>
          lt_of_le_of_ne (h.m_nonneg j u) (Ne.symm ((h.m_ne_zero j hj u).2 hu))
        obtain ⟨c, hc⟩ : ∃ c, c = z u₀ / m j u₀ := ⟨_, rfl⟩
        have h0 : 0 ≤ c := by
          rw [hc]
          exact div_nonneg (h.nonneg z hz u₀) (h.m_nonneg j u₀)
        have h00 : z u₀ - c * m j u₀ = 0 := by
          rw [hc, div_mul_cancel₀ _ (hpos u₀ hu₀).ne', sub_self]
        have hle : ∀ u, c * m j u ≤ z u := by
          intro u
          by_cases hu : u ∈ b j
          · refine (le_div_iff₀ (hpos u hu)).1 ?_
            rw [hc]
            exact hmin u hu
          · have h1 : m j u = 0 := by
              by_contra h1
              exact hu ((h.m_ne_zero j hj u).1 h1)
            rw [h1, mul_zero]
            exact h.nonneg z hz u
        have hsupp : ∀ u, z u - c * m j u ≠ 0 → z u ≠ 0 := by
          intro u h1 h2
          have h3 := hle u
          have h4 := mul_nonneg h0 (h.m_nonneg j u)
          exact h1 (by linarith)
        have hlt : (Finset.univ.filter fun u => z u - c * m j u ≠ 0).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).2 ⟨u₀, ?_, ?_⟩)
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hsupp u (Finset.mem_filter.1 hu).2⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ u₀, (hzj u₀).2 hu₀⟩
          · exact fun hu => (Finset.mem_filter.1 hu).2 h00
        obtain ⟨x, hx, ex⟩ := ih _ hlt _ (h.sub z hz j hj c h0 hle) rfl
        refine ⟨x + Pi.single (Sum.inr j) c, h.add_single_mem hx hj h0 fun u hu => ?_, ?_⟩
        · rw [ex] at hu
          exact (hzj u).1 (hsupp u hu)
        · rw [map_add, ex]
          funext u
          show z u - c * m j u + chainMap io m (Pi.single (Sum.inr j) c) u = z u
          rw [chainMap_single, sub_add_cancel]
  exact key _ z hz rfl

end IsSlice

end Thicken

end SmoothCAT

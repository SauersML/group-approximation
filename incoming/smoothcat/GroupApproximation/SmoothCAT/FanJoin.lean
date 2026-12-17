import GroupApproximation.SmoothCAT.FanSlice
import GroupApproximation.SmoothCAT.Thickening

/-!
# A subdivision of the space of dimension 6 around the cone over `K`

The cone over the join of the three cycles of `Thickening.lean` is the product of three planes. We
add two coordinates: the positive and the negative part of the function `lam`. So the support of a
vector also tells on which side of the hyperplane `lam = 0` it lies. The vectors are the zeros of
the linear form `eqn` in the union of faces `joinCone`, and `toE` is a linear bijection from them to
`ℝ⁶`.

Two subdivisions relative to `K` (`slice₁`, `slice₂`) give the complex with the cone `C₃ K`, whose
rays are the vertices of `K` and the sets in `Q₂ K`. The rays on the hyperplane that lie in a common
simplex with a vertex of `K` are the vertices `Mixed K` of the thickening (`ray_mem`, `exists_ray`).
-/

namespace SmoothCAT

namespace Fan

open Thicken

set_option linter.unusedSectionVars false

/-! ### The join of the three cycles, with two coordinates for the sides -/

section Join

variable {A : Type} [Fintype A]

/-- The vertices of the join of the three cycles, and two coordinates for the two sides. -/
abbrev Big (A : Type) [Fintype A] : Type := Tor A ⊕ Bool

/-- The coefficients of the two sides in the linear form `eqn`. -/
noncomputable def side (b : Bool) : ℝ := cond b (-1) 1

/-- The linear form `lam - (its positive part) + (its negative part)`. -/
noncomputable def eqn : (Big A → ℝ) →ₗ[ℝ] ℝ := form (Sum.elim lam side)

theorem eqn_apply (y : Big A → ℝ) :
    eqn y = (form lam fun u => y (Sum.inl u)) - y (Sum.inr true) + y (Sum.inr false) := by
  have h1 : eqn y = (∑ u : Tor A, y (Sum.inl u) * lam u) +
      ∑ b : Bool, y (Sum.inr b) * side b :=
    Fintype.sum_sum_type fun u : Big A => y u * Sum.elim lam side u
  have h2 : ∑ b : Bool, y (Sum.inr b) * side b =
      y (Sum.inr true) * (-1) + y (Sum.inr false) * 1 :=
    Fintype.sum_bool fun b => y (Sum.inr b) * side b
  rw [h1, h2, form_apply]
  ring

/-- The cone over the join of the three cycles; at most one side has a positive coordinate. -/
def joinCone : Set (Big A → ℝ) :=
  {y | (∀ u, 0 ≤ y u) ∧ (∀ c, ∃ e : Cyc A, ∀ k, y (Sum.inl (c, k)) ≠ 0 → InEdge e k) ∧
    (y (Sum.inr true) = 0 ∨ y (Sum.inr false) = 0)}

theorem isConeOfFaces_joinCone : IsConeOfFaces (joinCone (A := A)) where
  nonneg _ hx := hx.1
  mono x hx y hy h := by
    have h0 : ∀ u, x u = 0 → y u = 0 := by
      intro u hu
      by_contra h'
      exact h u h' hu
    exact ⟨hy, fun c => (hx.2.1 c).imp fun e he k hk => he k (h _ hk), hx.2.2.imp (h0 _) (h0 _)⟩

/-- The vectors of the join with their two sides. -/
abbrev Z₁ (A : Type) [Fintype A] : Set (Big A → ℝ) := zeros joinCone eqn

/-- The linear map to the product of three planes. -/
noncomputable def toE : (Big A → ℝ) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
  LinearMap.pi fun i => form (![wx (len A), wy (len A)] i.2) ∘ₗ
    LinearMap.funLeft ℝ ℝ fun k => Sum.inl (i.1, k)

theorem toE_zero (y : Big A → ℝ) (c : Fin 3) :
    toE y (c, 0) = form (wx (len A)) fun k => y (Sum.inl (c, k)) := rfl

theorem toE_one (y : Big A → ℝ) (c : Fin 3) :
    toE y (c, 1) = form (wy (len A)) fun k => y (Sum.inl (c, k)) := rfl

/-- The plane of the colour `c` determines the coordinates of this colour. -/
theorem row_eq {y y' : Big A → ℝ} (hy : y ∈ joinCone) (hy' : y' ∈ joinCone) {c : Fin 3}
    (h0 : toE y (c, 0) = toE y' (c, 0)) (h1 : toE y (c, 1) = toE y' (c, 1)) :
    (fun k => y (Sum.inl (c, k))) = fun k => y' (Sum.inl (c, k)) := by
  rw [toE_zero, toE_zero] at h0
  rw [toE_one, toE_one] at h1
  exact circle_inj (two_le_len (A := A)) ⟨fun k => hy.1 _, hy.2.1 c⟩ ⟨fun k => hy'.1 _, hy'.2.1 c⟩
    h0 h1

theorem toE_inj {y y' : Big A → ℝ} (hy : y ∈ Z₁ A) (hy' : y' ∈ Z₁ A)
    (h : toE y = toE y') : y = y' := by
  have h1 : (fun u => y (Sum.inl u)) = fun u => y' (Sum.inl u) := by
    funext u
    exact congrFun (row_eq hy.1 hy'.1 (congrFun h (u.1, 0)) (congrFun h (u.1, 1))) u.2
  have e := hy.2
  have e' := hy'.2
  rw [eqn_apply] at e e'
  rw [h1] at e
  have p1 := hy.1.1 (Sum.inr true)
  have p2 := hy.1.1 (Sum.inr false)
  have p3 := hy'.1.1 (Sum.inr true)
  have p4 := hy'.1.1 (Sum.inr false)
  have key : y (Sum.inr true) = y' (Sum.inr true) ∧ y (Sum.inr false) = y' (Sum.inr false) := by
    rcases hy.1.2.2 with h3 | h3 <;> rcases hy'.1.2.2 with h4 | h4 <;> constructor <;> linarith
  funext u
  rcases u with u | b
  · exact congrFun h1 u
  · cases b
    · exact key.2
    · exact key.1

theorem toE_surj (p : Fin 3 × Fin 2 → ℝ) : ∃ y ∈ Z₁ A, toE y = p := by
  choose r hr h1 h2 using fun c : Fin 3 =>
    circle_surj (two_le_len (A := A)) (p (c, 0)) (p (c, 1))
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = form lam fun u : Tor A => r u.1 u.2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Big A → ℝ, y =
    Sum.elim (fun u => r u.1 u.2) fun b => cond b (max S 0) (max (-S) 0) := ⟨_, rfl⟩
  have y1 : ∀ c k, y (Sum.inl (c, k)) = r c k := fun c k => congrFun hy (Sum.inl (c, k))
  have y2 : y (Sum.inr true) = max S 0 := congrFun hy (Sum.inr true)
  have y3 : y (Sum.inr false) = max (-S) 0 := congrFun hy (Sum.inr false)
  refine ⟨y, ⟨⟨?_, fun c => ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro (⟨c, k⟩ | b)
    · rw [y1]
      exact (hr c).1 k
    · cases b
      · rw [y3]
        exact le_max_right _ _
      · rw [y2]
        exact le_max_right _ _
  · obtain ⟨e, he⟩ := (hr c).2
    refine ⟨e, fun k hk => he k ?_⟩
    rw [y1] at hk
    exact hk
  · rw [y2, y3]
    rcases le_total S 0 with h | h
    · exact Or.inl (max_eq_right h)
    · exact Or.inr (max_eq_right (neg_nonpos.2 h))
  · have e : (fun u => y (Sum.inl u)) = fun u : Tor A => r u.1 u.2 := funext fun u => y1 u.1 u.2
    rw [eqn_apply, y2, y3, e, ← hS]
    rcases le_total S 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  · have e : ∀ c, (fun k => y (Sum.inl (c, k))) = r c := fun c => funext fun k => y1 c k
    have key : ∀ (c : Fin 3) (j : Fin 2), toE y (c, j) = p (c, j)
      | c, 0 => by
        rw [toE_zero, e]
        exact h1 c
      | c, 1 => by
        rw [toE_one, e]
        exact h2 c
    exact funext fun i => key i.1 i.2

/-- Near the vertex `v` of `K` the function `lam` is linear on the plane of the colour of `v`. -/
theorem form_sg_of_ne_zero {y : Big A → ℝ} (hy : y ∈ joinCone) {v : Fin 3 × A}
    (hv : y (Sum.inl (io v)) ≠ 0) : (form sg fun k => y (Sum.inl (v.1, k))) =
      toE y (v.1, 0) - (4 * num v.2 + 1) * toE y (v.1, 1) := by
  have hl : 4 * num v.2 + 2 ≤ len A := by
    have h := num_lt v.2
    omega
  have key : ∀ k : Cyc A, y (Sum.inl (v.1, k)) * sg k = y (Sum.inl (v.1, k)) * wx (len A) k -
      (4 * num v.2 + 1) * (y (Sum.inl (v.1, k)) * wy (len A) k) := by
    intro k
    by_cases h0 : y (Sum.inl (v.1, k)) = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, mul_zero, sub_zero]
    obtain ⟨e, he⟩ := hy.2.1 v.1
    have hk : k.1 ≤ len A ∧ (sg k : ℝ) = (k.1 : ℝ) - (4 * num v.2 + 1) := by
      rcases near_mark (he (mark v.2) hv) (he k h0) with h | h | h
      · have h3 : k.1 = 4 * num v.2 + 1 := by rw [h, mark_val]
        have h4 : up k.1 = 0 := if_neg (by omega)
        have h5 : dn k.1 = 0 := if_neg (by omega)
        have h8 : (k.1 : ℝ) = 4 * num v.2 + 1 := by exact_mod_cast h3
        refine ⟨by omega, ?_⟩
        unfold sg
        rw [h4, h5, h8]
        ring
      · have h3 : k.1 = 4 * num v.2 + 2 := by rw [h, upper_val]
        have h4 : up k.1 = 1 := if_pos (by omega)
        have h5 : dn k.1 = 0 := if_neg (by omega)
        have h8 : (k.1 : ℝ) = 4 * num v.2 + 2 := by exact_mod_cast h3
        refine ⟨by omega, ?_⟩
        unfold sg
        rw [h4, h5, h8]
        ring
      · have h3 : k.1 = 4 * num v.2 := by rw [h, lower_val]
        have h4 : up k.1 = 0 := if_neg (by omega)
        have h5 : dn k.1 = 1 := if_pos (by omega)
        have h8 : (k.1 : ℝ) = 4 * num v.2 := by exact_mod_cast h3
        refine ⟨by omega, ?_⟩
        unfold sg
        rw [h4, h5, h8]
        ring
    have h6 : wx (len A) k = k.1 := if_pos hk.1
    have h7 : wy (len A) k = 1 := if_pos hk.1
    rw [h6, h7, hk.2]
    ring
  rw [toE_zero, toE_one, form_apply, form_apply, form_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => key k

/-- In the direction of the first coordinate of the plane of `v`, the function `lam` grows with
speed one, as long as the coordinate at `v` is positive. -/
theorem side_cross {y y' : Big A → ℝ} (hy : y ∈ Z₁ A) (hy' : y' ∈ Z₁ A) {v : Fin 3 × A}
    (hv : y (Sum.inl (io v)) ≠ 0) (hv' : y' (Sum.inl (io v)) ≠ 0) {r : ℝ}
    (h : toE y' = toE y + r • unitVec ((v.1, 0) : Fin 3 × Fin 2)) :
    y' (Sum.inr true) - y' (Sum.inr false) = y (Sum.inr true) - y (Sum.inr false) + r := by
  have key : ∀ x ∈ Z₁ A, x (Sum.inr true) - x (Sum.inr false) =
      (form sg fun k => x (Sum.inl (v.1, k))) + (form sg fun k => x (Sum.inl (v.1 + 1, k))) +
        form sg fun k => x (Sum.inl (v.1 + 2, k)) := by
    intro x hx
    have e := hx.2
    have e' : (form lam fun u => x (Sum.inl u)) = (form sg fun k => x (Sum.inl (v.1, k))) +
        (form sg fun k => x (Sum.inl (v.1 + 1, k))) + form sg fun k => x (Sum.inl (v.1 + 2, k)) :=
      (form_lam _).trans (sum_colour (fun c => form sg fun k => x (Sum.inl (c, k))) v.1)
    rw [eqn_apply] at e
    linarith
  have hE : ∀ i, toE y' i = toE y i + r * (if ((v.1, 0) : Fin 3 × Fin 2) = i then 1 else 0) :=
    fun i => congrFun h i
  have a0 : toE y' (v.1, 0) = toE y (v.1, 0) + r := by rw [hE, if_pos rfl, mul_one]
  have a1 : toE y' (v.1, 1) = toE y (v.1, 1) := by
    have n : ((v.1, 0) : Fin 3 × Fin 2) ≠ (v.1, 1) := fun e =>
      absurd (Prod.mk.inj e).2 (by decide)
    rw [hE, if_neg n, mul_zero, add_zero]
  have rows : ∀ c, c ≠ v.1 → (fun k => y' (Sum.inl (c, k))) = fun k => y (Sum.inl (c, k)) := by
    intro c hc
    have n : ∀ j : Fin 2, ((v.1, 0) : Fin 3 × Fin 2) ≠ (c, j) := fun j e =>
      hc (Prod.mk.inj e).1.symm
    exact row_eq hy'.1 hy.1 (by rw [hE, if_neg (n 0), mul_zero, add_zero])
      (by rw [hE, if_neg (n 1), mul_zero, add_zero])
  obtain ⟨n1, n2, -⟩ := colour_ne v.1
  rw [key y' hy', key y hy, rows _ n1, rows _ n2, form_sg_of_ne_zero hy'.1 hv',
    form_sg_of_ne_zero hy.1 hv, a0, a1]
  ring

end Join

/-! ### The two subdivisions -/

section Slices

variable {A : Type} [Fintype A]

/-- The simplices of `K`, with the empty set. -/
def sims (K : Cx (Fin 3 × A)) : Set (Finset (Fin 3 × A)) := {s | s = ∅ ∨ s ∈ K.faces}

theorem sims_mono {K : Cx (Fin 3 × A)} {s s' : Finset (Fin 3 × A)} (hs : s ∈ sims K) (h : s' ⊆ s) :
    s' ∈ sims K := by
  rcases s'.eq_empty_or_nonempty with e | hn
  · exact Or.inl e
  · rcases hs with e | hs
    · rw [e] at h
      exact Or.inl (Finset.subset_empty.1 h)
    · exact Or.inr ((K.isRelLowerSet_faces hs).2 h hn)

theorem mem_faces_of_sims {K : Cx (Fin 3 × A)} {s : Finset (Fin 3 × A)} (hs : s ∈ sims K)
    (hn : s.Nonempty) : s ∈ K.faces := Or.resolve_left hs hn.ne_empty

/-- The inclusion of the vertices of `K`. -/
noncomputable def ib (v : Fin 3 × A) : Big A := Sum.inl (io v)

theorem ib_injective : Function.Injective (ib : Fin 3 × A → Big A) :=
  Sum.inl_injective.comp io_injective

/-- The new vertices of the first subdivision. -/
abbrev Q₁ (K : Cx (Fin 3 × A)) : Set (Finset (Big A)) := cells ib (sims K) (Z₁ A)

/-- The cone over the first subdivision. -/
abbrev C₂ (K : Cx (Fin 3 × A)) : Set ((Fin 3 × A) ⊕ Finset (Big A) → ℝ) :=
  chainCone ib (sims K) (Q₁ K) fun σ => σ

theorem slice₁ {K : Cx (Fin 3 × A)}
    (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) :
    IsSlice ib (sims K) (Q₁ K) (fun σ => σ) (cvec (Z₁ A)) (Z₁ A) := by
  refine isSlice ib_injective (Or.inl rfl) (fun s hs s' h => sims_mono hs h) isConeOfFaces_joinCone
    (fun s hs => ?_) fun v => ?_
  · obtain ⟨z, hz⟩ : ∃ z : Big A → ℝ,
      z = Sum.elim (fun u => if u ∈ s.image io then (1 : ℝ) else 0) fun _ => 0 := ⟨_, rfl⟩
    have z1 : ∀ u, z (Sum.inl u) = if u ∈ s.image io then (1 : ℝ) else 0 := fun u =>
      congrFun hz (Sum.inl u)
    have z2 : ∀ b, z (Sum.inr b) = 0 := fun b => congrFun hz (Sum.inr b)
    refine ⟨z, ⟨?_, fun c => ?_, Or.inl (z2 _)⟩, fun v hv => ?_⟩
    · rintro (u | b)
      · rw [z1]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · exact (z2 b).ge
    · have h : ∃ e : Cyc A, ∀ k, (c, k) ∈ s.image io → InEdge e k := by
        rcases hs with e | hs
        · refine ⟨⟨0, Nat.succ_pos _⟩, fun k hk => ?_⟩
          rw [e, Finset.image_empty] at hk
          exact (Finset.notMem_empty _ hk).elim
        · exact (balanced_image hK hs).edge c
      obtain ⟨e, he⟩ := h
      refine ⟨e, fun k hk => he k ?_⟩
      by_contra h'
      exact hk (by rw [z1, if_neg h'])
    · show z (Sum.inl (io v)) ≠ 0
      rw [z1, if_pos (Finset.mem_image_of_mem io hv)]
      exact one_ne_zero
  · exact (form_unitVec (Sum.elim lam side) (ib v)).trans (lam_io v)

variable [DecidableEq A]

/-- The vectors of the first subdivision. -/
abbrev Z₂ (K : Cx (Fin 3 × A)) : Set ((Fin 3 × A) ⊕ Finset (Big A) → ℝ) := zeros (C₂ K) 0

/-- The new vertices of the second subdivision. -/
abbrev Q₂ (K : Cx (Fin 3 × A)) : Set (Finset ((Fin 3 × A) ⊕ Finset (Big A))) :=
  cells Sum.inl (sims K) (Z₂ K)

/-- The cone over the second subdivision. -/
abbrev C₃ (K : Cx (Fin 3 × A)) : Set ((Fin 3 × A) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ℝ) :=
  chainCone Sum.inl (sims K) (Q₂ K) fun τ => τ

theorem slice₂ (K : Cx (Fin 3 × A)) :
    IsSlice Sum.inl (sims K) (Q₂ K) (fun τ => τ) (cvec (Z₂ K)) (Z₂ K) := by
  refine isSlice Sum.inl_injective (Or.inl rfl) (fun s hs s' h => sims_mono hs h)
    (isConeOfFaces_chainCone _ _ _ _) (fun s hs => ?_) fun v => rfl
  refine ⟨Sum.elim (fun v => if v ∈ s then 1 else 0) fun _ => 0, ⟨?_, ⟨s, hs, fun v hv => ?_⟩,
    fun σ hσ => (hσ rfl).elim, fun σ _ hσ => (hσ rfl).elim⟩, fun v hv => ?_⟩
  · rintro (v | σ)
    · show (0 : ℝ) ≤ if v ∈ s then 1 else 0
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · exact le_rfl
  · by_contra h
    exact hv (if_neg h)
  · show (if v ∈ s then (1 : ℝ) else 0) ≠ 0
    rw [if_pos hv]
    exact one_ne_zero

/-- The linear map from the second subdivision to the join. -/
noncomputable def toZ (K : Cx (Fin 3 × A)) :
    ((Fin 3 × A) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ℝ) →ₗ[ℝ] (Big A → ℝ) :=
  chainMap ib (cvec (Z₁ A)) ∘ₗ chainMap Sum.inl (cvec (Z₂ K))

theorem cvec₁_nonneg (σ : Finset (Big A)) (u : Big A) : 0 ≤ cvec (Z₁ A) σ u :=
  cvec_nonneg (Z := Z₁ A) (fun z hz => isConeOfFaces_joinCone.nonneg z hz.1) σ u

theorem cvec₂_nonneg (K : Cx (Fin 3 × A)) (τ : Finset ((Fin 3 × A) ⊕ Finset (Big A)))
    (u : (Fin 3 × A) ⊕ Finset (Big A)) : 0 ≤ cvec (Z₂ K) τ u :=
  cvec_nonneg (Z := Z₂ K) (fun _ hz => hz.1.1) τ u

theorem toZ_mem {K : Cx (Fin 3 × A)}
    (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) {x} (hx : x ∈ C₃ K) :
    toZ K x ∈ Z₁ A := (slice₁ hK).maps _ ((slice₂ K).maps x hx).1

theorem toZ_injOn {K : Cx (Fin 3 × A)}
    (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) : Set.InjOn (toZ K) (C₃ K) :=
  fun x hx y hy e => (slice₂ K).injOn hx hy
    ((slice₁ hK).injOn ((slice₂ K).maps x hx).1 ((slice₂ K).maps y hy).1 e)

theorem toZ_surj {K : Cx (Fin 3 × A)}
    (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) {z : Big A → ℝ} (hz : z ∈ Z₁ A) :
    ∃ x ∈ C₃ K, toZ K x = z := by
  obtain ⟨y, hy, ey⟩ := (slice₁ hK).exists_preimage hz
  obtain ⟨x, hx, ex⟩ := (slice₂ K).exists_preimage (z := y) ⟨hy, rfl⟩
  refine ⟨x, hx, ?_⟩
  show chainMap ib (cvec (Z₁ A)) (chainMap Sum.inl (cvec (Z₂ K)) x) = z
  rw [ex, ey]

/-- The coordinate at a vertex of `K` stays positive. -/
theorem toZ_ne_zero {K : Cx (Fin 3 × A)} {x} (hx : x ∈ C₃ K) {v : Fin 3 × A}
    (hv : x (Sum.inl v) ≠ 0) : toZ K x (Sum.inl (io v)) ≠ 0 := by
  have h₁ := cvec₁_nonneg (A := A)
  have h₂ := cvec₂_nonneg K
  have h3 : chainMap Sum.inl (cvec (Z₂ K)) x (Sum.inl v) ≠ 0 :=
    (chainMap_ne_zero h₂ hx.1).2 ⟨Sum.inl v, hv, col_inl_ne_zero.2 rfl⟩
  exact (chainMap_ne_zero h₁ (chainMap_nonneg h₂ hx.1)).2 ⟨Sum.inl v, h3, col_inl_ne_zero.2 rfl⟩

/-! ### The sides of the rays -/

/-- The coordinates of the ray `k` in the join. -/
noncomputable def ray (K : Cx (Fin 3 × A))
    (k : (Fin 3 × A) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A))) : Big A → ℝ :=
  chainMap ib (cvec (Z₁ A)) (col Sum.inl (cvec (Z₂ K)) k)

theorem ray_nonneg (K : Cx (Fin 3 × A)) (k) (u : Big A) : 0 ≤ ray K k u :=
  chainMap_nonneg cvec₁_nonneg (col_nonneg (cvec₂_nonneg K) k) u

theorem toZ_apply (K : Cx (Fin 3 × A)) (x) (u : Big A) : toZ K x u = ∑ k, x k * ray K k u := by
  have h : toZ K x = ∑ k, x k • ray K k :=
    map_chainMap (chainMap ib (cvec (Z₁ A))) Sum.inl (cvec (Z₂ K)) x
  rw [h]
  exact Finset.sum_apply u Finset.univ fun k => x k • ray K k

/-- The vertices of `K` lie on the hyperplane. -/
theorem ray_inl (K : Cx (Fin 3 × A)) (v : Fin 3 × A) (b : Bool) :
    ray K (Sum.inl v) (Sum.inr b) = 0 := by
  by_contra h
  obtain ⟨k, h1, h2⟩ := (chainMap_ne_zero (cvec₁_nonneg (A := A))
    (col_nonneg (cvec₂_nonneg K) (Sum.inl v))).1 h
  rw [← col_inl_ne_zero.1 h1] at h2
  have e : ib v = Sum.inr b := col_inl_ne_zero.1 h2
  exact Sum.inl_ne_inr (show (Sum.inl (io v) : Big A) = Sum.inr b from e)

/-- A new ray has a coordinate at a side exactly if one of its sets contains this side. -/
theorem ray_inr_ne_zero {K : Cx (Fin 3 × A)} {τ : Finset ((Fin 3 × A) ⊕ Finset (Big A))}
    (hτ : τ ∈ Q₂ K) (b : Bool) :
    ray K (Sum.inr τ) (Sum.inr b) ≠ 0 ↔ ∃ σ, Sum.inr σ ∈ τ ∧ Sum.inr b ∈ σ := by
  have hs := cvec_spec hτ.1
  refine (chainMap_ne_zero (io := ib) (cvec₁_nonneg (A := A)) (cvec₂_nonneg K τ)).trans ?_
  constructor
  · rintro ⟨v | σ, h1, h2⟩
    · have e : ib v = Sum.inr b := col_inl_ne_zero.1 h2
      exact (Sum.inl_ne_inr (show (Sum.inl (io v) : Big A) = Sum.inr b from e)).elim
    · have hσ : σ ∈ Q₁ K := (hs.1.1.2.2.1 σ h1).1
      exact ⟨σ, (hs.2 _).1 h1, ((cvec_spec hσ.1).2 _).1 h2⟩
  · rintro ⟨σ, h1, h2⟩
    have h1' := (hs.2 _).2 h1
    have hσ : σ ∈ Q₁ K := (hs.1.1.2.2.1 σ h1').1
    exact ⟨Sum.inr σ, h1', ((cvec_spec hσ.1).2 _).2 h2⟩

/-! ### The vertices of the thickening are rays on the hyperplane -/

/-- A set of vertices of the join, as a set of coordinates. -/
def emb (σ : Finset (Tor A)) : Finset (Big A) := σ.disjSum ∅

theorem inl_mem_emb {σ : Finset (Tor A)} {u : Tor A} : Sum.inl u ∈ emb σ ↔ u ∈ σ :=
  Finset.inl_mem_disjSum

theorem inr_notMem_emb {σ : Finset (Tor A)} {b : Bool} : Sum.inr b ∉ emb σ := fun h =>
  Finset.notMem_empty b (Finset.inr_mem_disjSum.1 h)

theorem emb_subset {σ σ' : Finset (Tor A)} : emb σ ⊆ emb σ' ↔ σ ⊆ σ' := by
  constructor
  · exact fun h u hu => inl_mem_emb.1 (h (inl_mem_emb.2 hu))
  · rintro h (u | b) hu
    · exact inl_mem_emb.2 (h (inl_mem_emb.1 hu))
    · exact (inr_notMem_emb hu).elim

theorem emb_injective : Function.Injective (emb : Finset (Tor A) → Finset (Big A)) := fun _ _ h =>
  Finset.Subset.antisymm (emb_subset.1 h.le) (emb_subset.1 h.ge)

/-- The ray of a mixed simplex. -/
def mray {K : Cx (Fin 3 × A)} (i : Mixed K) : Finset ((Fin 3 × A) ⊕ Finset (Big A)) :=
  i.1.toLeft.disjSum (i.1.toRight.image emb)

theorem inl_mem_mray {K : Cx (Fin 3 × A)} {i : Mixed K} {w : Fin 3 × A} :
    Sum.inl w ∈ mray i ↔ Sum.inl w ∈ i.1 := Finset.inl_mem_disjSum.trans Finset.mem_toLeft

theorem inr_mem_mray {K : Cx (Fin 3 × A)} {i : Mixed K} {σ : Finset (Big A)} :
    Sum.inr σ ∈ mray i ↔ ∃ σ₀, Sum.inr σ₀ ∈ i.1 ∧ emb σ₀ = σ := by
  refine Finset.inr_mem_disjSum.trans (Finset.mem_image.trans ?_)
  exact ⟨fun ⟨σ₀, h, e⟩ => ⟨σ₀, Finset.mem_toRight.1 h, e⟩,
    fun ⟨σ₀, h, e⟩ => ⟨σ₀, Finset.mem_toRight.2 h, e⟩⟩

theorem mray_subset {K : Cx (Fin 3 × A)} {i j : Mixed K} : mray i ⊆ mray j ↔ i.1 ⊆ j.1 := by
  constructor
  · rintro h (w | σ) hu
    · exact inl_mem_mray.1 (h (inl_mem_mray.2 hu))
    · obtain ⟨σ', h1, h2⟩ := inr_mem_mray.1 (h (inr_mem_mray.2 ⟨σ, hu, rfl⟩))
      rw [← emb_injective h2]
      exact h1
  · rintro h (w | σ) hu
    · exact inl_mem_mray.2 (h (inl_mem_mray.1 hu))
    · obtain ⟨σ', h1, h2⟩ := inr_mem_mray.1 hu
      exact inr_mem_mray.2 ⟨σ', h h1, h2⟩

theorem mray_injective {K : Cx (Fin 3 × A)} : Function.Injective (mray : Mixed K → _) :=
  fun _ _ h => Subtype.ext
    (Finset.Subset.antisymm (mray_subset.1 h.le) (mray_subset.1 h.ge))

/-- A new balanced set that contains a vertex of `K` is a new vertex of the first subdivision. -/
theorem emb_mem {K : Cx (Fin 3 × A)} {σ : Finset (Tor A)} (hσ : IsNew K σ) {v : Fin 3 × A}
    (hv : io v ∈ σ) : emb σ ∈ Q₁ K := by
  refine ⟨?_, fun s hs e => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : Big A → ℝ,
      z = Sum.elim (vec₁ v σ + unitVec (io v)) fun _ => 0 := ⟨_, rfl⟩
    have z1 : (fun u => z (Sum.inl u)) = vec₁ v σ + unitVec (io v) :=
      funext fun u => congrFun hz (Sum.inl u)
    have z2 : ∀ b, z (Sum.inr b) = 0 := fun b => congrFun hz (Sum.inr b)
    have z3 : ∀ u, z (Sum.inl u) = vec₁ v σ u + (if io v = u then 1 else 0) := fun u =>
      congrFun hz (Sum.inl u)
    have z4 : ∀ u, 0 ≤ z (Sum.inl u) ∧ (z (Sum.inl u) ≠ 0 ↔ u ∈ σ) := by
      intro u
      rw [z3]
      by_cases h : io v = u
      · rw [← h, vec₁_io, if_pos rfl, zero_add]
        exact ⟨zero_le_one, iff_of_true one_ne_zero hv⟩
      · rw [if_neg h, add_zero]
        refine ⟨vec₁_nonneg v σ u, (vec₁_ne_zero hσ.balanced u).trans ?_⟩
        exact ⟨Finset.mem_of_mem_erase, fun h' => Finset.mem_erase.2 ⟨fun e => h e.symm, h'⟩⟩
    refine ⟨z, ⟨⟨?_, fun c => ?_, Or.inl (z2 _)⟩, ?_⟩, ?_⟩
    · rintro (u | b)
      · exact (z4 u).1
      · exact (z2 b).ge
    · exact (hσ.balanced.edge c).imp fun e he k hk => he k ((z4 _).2.1 hk)
    · have h : form lam (unitVec (io v)) = 0 := (form_unitVec lam (io v)).trans (lam_io v)
      rw [eqn_apply, z1, z2, z2, map_add, form_vec₁, h]
      ring
    · rintro (u | b)
      · exact (z4 u).2.trans inl_mem_emb.symm
      · exact iff_of_false (fun h => h (z2 b)) inr_notMem_emb
  · have key : s.image io = σ := by
      ext u
      have h1 : Sum.inl u ∈ emb σ ↔ u ∈ σ := inl_mem_emb
      rw [← h1, ← e, Finset.mem_image, Finset.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, congrArg Sum.inl h⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, Sum.inl_injective h⟩⟩
    rcases hs with h | hs
    · rw [← key, h, Finset.image_empty] at hv
      exact Finset.notMem_empty _ hv
    · exact hσ.new s hs key

/-- A new vertex of the first subdivision on the hyperplane is a new balanced set. -/
theorem exists_emb {K : Cx (Fin 3 × A)} {σ : Finset (Big A)} (hσ : σ ∈ Q₁ K)
    (hs : ∀ b, Sum.inr b ∉ σ) : ∃ σ₀, IsNew K σ₀ ∧ emb σ₀ = σ := by
  obtain ⟨⟨z, hz, hz'⟩, hn⟩ := hσ
  have e : emb σ.toLeft = σ := by
    ext u
    rcases u with u | b
    · exact inl_mem_emb.trans Finset.mem_toLeft
    · exact iff_of_false inr_notMem_emb (hs b)
  have hb : ∀ b, z (Sum.inr b) = 0 := by
    intro b
    by_contra h
    exact hs b ((hz' _).1 h)
  have hl : ∀ u, z (Sum.inl u) ≠ 0 ↔ u ∈ σ.toLeft := fun u => (hz' _).trans Finset.mem_toLeft.symm
  have h0 : ∑ u, z (Sum.inl u) * lam u = 0 := by
    have h := hz.2
    rw [eqn_apply, hb, hb, sub_zero, add_zero] at h
    exact h
  refine ⟨σ.toLeft, ⟨⟨fun c => ?_, ?_, ?_⟩, fun s hs' h => hn s (Or.inr hs') ?_⟩, e⟩
  · exact (hz.1.2.1 c).imp fun e he k hk => he k ((hl _).2 hk)
  · rintro ⟨u, hu, h⟩
    obtain ⟨u', h1, h2⟩ := exists_neg_of_form_eq_zero (w := lam) (z := fun u => z (Sum.inl u))
      (fun u => hz.1.1 (Sum.inl u)) h0 ((hl u).2 hu) (lam_pos_iff.2 h)
    exact ⟨u', (hl u').1 h1, lam_neg_iff.1 h2⟩
  · rintro ⟨u, hu, h⟩
    have h0' : ∑ u, z (Sum.inl u) * -lam u = 0 := by
      rw [Finset.sum_congr rfl fun u _ => mul_neg (z (Sum.inl u)) (lam u), Finset.sum_neg_distrib,
        h0, neg_zero]
    obtain ⟨u', h1, h2⟩ := exists_neg_of_form_eq_zero (w := fun u => -lam u)
      (z := fun u => z (Sum.inl u)) (fun u => hz.1.1 (Sum.inl u)) h0' ((hl u).2 hu)
      (neg_pos.2 (lam_neg_iff.2 h))
    have h3 : -lam u' < 0 := h2
    exact ⟨u', (hl u').1 h1, lam_pos_iff.1 (by linarith)⟩
  · rw [← e, ← h]
    ext u
    rcases u with u | b
    · rw [inl_mem_emb, Finset.mem_image, Finset.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, Sum.inl_injective h⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, congrArg Sum.inl h⟩⟩
    · refine iff_of_false (fun h' => ?_) inr_notMem_emb
      obtain ⟨w, -, h''⟩ := Finset.mem_image.1 h'
      exact Sum.inl_ne_inr h''

theorem ray_mem {K : Cx (Fin 3 × A)} (i : Mixed K) : mray i ∈ Q₂ K := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces i.2.left).1
  have hr : ∀ σ, Sum.inr σ ∈ mray i → σ ∈ Q₁ K ∧ ∀ w, Sum.inl w ∈ mray i → ib w ∈ σ := by
    intro σ hσ
    obtain ⟨σ₀, h1, rfl⟩ := inr_mem_mray.1 hσ
    exact ⟨emb_mem (i.2.new σ₀ h1) (i.2.above σ₀ v h1 (Finset.mem_toLeft.1 hv)), fun w hw =>
      inl_mem_emb.2 (i.2.above σ₀ w h1 (inl_mem_mray.1 hw))⟩
  refine ⟨⟨fun u => if u ∈ mray i then 1 else 0, ⟨⟨fun u => ?_, ⟨i.1.toLeft, Or.inr i.2.left,
    fun w hw => ?_⟩, fun σ hσ => ?_, fun σ σ' hσ hσ' => ?_⟩, rfl⟩, fun u => ?_⟩, fun s _ e => ?_⟩
  · show (0 : ℝ) ≤ if u ∈ mray i then 1 else 0
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · by_contra h
    exact hw (if_neg fun h' => h (Finset.mem_toLeft.2 (inl_mem_mray.1 h')))
  · have h1 : Sum.inr σ ∈ mray i := by
      by_contra h
      exact hσ (if_neg h)
    refine ⟨(hr σ h1).1, fun w hw => (hr σ h1).2 w ?_⟩
    by_contra h
    exact hw (if_neg h)
  · have h1 : Sum.inr σ ∈ mray i := by
      by_contra h
      exact hσ (if_neg h)
    have h2 : Sum.inr σ' ∈ mray i := by
      by_contra h
      exact hσ' (if_neg h)
    obtain ⟨σ₀, k1, rfl⟩ := inr_mem_mray.1 h1
    obtain ⟨σ₁, k2, rfl⟩ := inr_mem_mray.1 h2
    exact (i.2.chain σ₀ σ₁ k1 k2).imp emb_subset.2 emb_subset.2
  · show (if u ∈ mray i then (1 : ℝ) else 0) ≠ 0 ↔ u ∈ mray i
    by_cases h : u ∈ mray i
    · rw [if_pos h]
      exact iff_of_true one_ne_zero h
    · rw [if_neg h]
      exact iff_of_false (fun h' => h' rfl) h
  · obtain ⟨σ₀, h1⟩ := i.2.right
    have h2 : Sum.inr (emb σ₀) ∈ mray i := inr_mem_mray.2 ⟨σ₀, h1, rfl⟩
    rw [← e] at h2
    obtain ⟨w, -, h⟩ := Finset.mem_image.1 h2
    exact Sum.inl_ne_inr h

/-- The rays of the mixed simplices lie on the hyperplane. -/
theorem ray_mray {K : Cx (Fin 3 × A)} (i : Mixed K) (b : Bool) :
    ray K (Sum.inr (mray i)) (Sum.inr b) = 0 := by
  by_contra h
  obtain ⟨σ, h1, h2⟩ := (ray_inr_ne_zero (ray_mem i) b).1 h
  obtain ⟨σ₀, -, rfl⟩ := inr_mem_mray.1 h1
  exact inr_notMem_emb h2

/-- The other rays on the hyperplane do not lie in a simplex with a vertex of `K`. -/
theorem exists_ray {K : Cx (Fin 3 × A)} {τ : Finset ((Fin 3 × A) ⊕ Finset (Big A))} (hτ : τ ∈ Q₂ K)
    {v : Fin 3 × A} (hv : Sum.inl v ∈ τ) (h : ∀ b, ray K (Sum.inr τ) (Sum.inr b) = 0) :
    ∃ i : Mixed K, mray i = τ := by
  have hs : ∀ σ, Sum.inr σ ∈ τ → ∀ b, Sum.inr b ∉ σ := fun σ h1 b h2 =>
    (ray_inr_ne_zero hτ b).2 ⟨σ, h1, h2⟩ (h b)
  obtain ⟨⟨z, hz, hz'⟩, hn⟩ := hτ
  obtain ⟨-, ⟨s, hsK, hsz⟩, hQ, hc⟩ := hz.1
  have hl : τ.toLeft ∈ sims K := sims_mono hsK fun w hw =>
    hsz w ((hz' _).2 (Finset.mem_toLeft.1 hw))
  have hQ' : ∀ σ, Sum.inr σ ∈ τ → σ ∈ Q₁ K ∧ ∀ w, Sum.inl w ∈ τ → ib w ∈ σ := fun σ hσ =>
    ⟨(hQ σ ((hz' _).2 hσ)).1, fun w hw => (hQ σ ((hz' _).2 hσ)).2 w ((hz' _).2 hw)⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : Finset ((Fin 3 × A) ⊕ Finset (Tor A)), ∀ u, u ∈ τ₀ ↔
      Sum.map id emb u ∈ τ := by
    refine ⟨τ.toLeft.disjSum (τ.toRight.image Finset.toLeft), ?_⟩
    rintro (w | σ)
    · exact Finset.inl_mem_disjSum.trans Finset.mem_toLeft
    · refine Finset.inr_mem_disjSum.trans (Finset.mem_image.trans ⟨?_, fun h1 => ?_⟩)
      · rintro ⟨σ', h1, rfl⟩
        have h2 := Finset.mem_toRight.1 h1
        obtain ⟨σ₀, -, rfl⟩ := exists_emb (hQ' σ' h2).1 (hs σ' h2)
        have e : (emb σ₀).toLeft = σ₀ := by
          ext u
          exact Finset.mem_toLeft.trans inl_mem_emb
        show Sum.inr (emb (emb σ₀).toLeft) ∈ τ
        rw [e]
        exact h2
      · refine ⟨emb σ, Finset.mem_toRight.2 h1, ?_⟩
        ext u
        exact Finset.mem_toLeft.trans inl_mem_emb
  have hL : ∀ w, Sum.inl w ∈ τ₀ ↔ Sum.inl w ∈ τ := fun w => hτ₀ (Sum.inl w)
  have hR : ∀ σ, Sum.inr σ ∈ τ₀ ↔ Sum.inr (emb σ) ∈ τ := fun σ => hτ₀ (Sum.inr σ)
  have hmix : Thicken.IsMixed K τ₀ := by
    refine ⟨?_, ?_, fun σ hσ => ?_, fun σ w hσ hw => ?_, fun σ σ' hσ hσ' => ?_⟩
    · have e : τ₀.toLeft = τ.toLeft := by
        ext w
        rw [Finset.mem_toLeft, Finset.mem_toLeft, hL]
      rw [e]
      exact mem_faces_of_sims hl ⟨v, Finset.mem_toLeft.2 hv⟩
    · by_contra h'
      refine hn _ hl ?_
      ext u
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact Finset.mem_toLeft.1 hw
      · intro hu
        rcases u with w | σ
        · exact ⟨w, Finset.mem_toLeft.2 hu, rfl⟩
        · obtain ⟨σ₀, -, rfl⟩ := exists_emb (hQ' σ hu).1 (hs σ hu)
          exact (h' ⟨σ₀, (hR σ₀).2 hu⟩).elim
    · have h1 := (hR σ).1 hσ
      obtain ⟨σ₀, h2, h3⟩ := exists_emb (hQ' _ h1).1 (hs _ h1)
      rw [← emb_injective h3]
      exact h2
    · exact inl_mem_emb.1 ((hQ' _ ((hR σ).1 hσ)).2 w ((hL w).1 hw))
    · exact (hc _ _ ((hz' _).2 ((hR σ).1 hσ)) ((hz' _).2 ((hR σ').1 hσ'))).imp
        emb_subset.1 emb_subset.1
  refine ⟨⟨τ₀, hmix⟩, ?_⟩
  ext u
  rcases u with w | σ
  · exact inl_mem_mray.trans (hL w)
  · refine inr_mem_mray.trans ⟨?_, fun hu => ?_⟩
    · rintro ⟨σ₀, h1, rfl⟩
      exact (hR σ₀).1 h1
    · obtain ⟨σ₀, -, rfl⟩ := exists_emb (hQ' σ hu).1 (hs σ hu)
      exact ⟨σ₀, (hR σ₀).2 hu, rfl⟩

end Slices

end Fan

end SmoothCAT

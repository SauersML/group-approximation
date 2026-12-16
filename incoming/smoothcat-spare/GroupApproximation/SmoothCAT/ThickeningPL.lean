import GroupApproximation.SmoothCAT.Parts

/-!
# Piecewise affine maps given by formulas

A map is `PA` if it is continuous and at every point agrees with one of finitely many affine maps.
Coordinates, sums, multiples, maxima, minima and compositions of such maps are again such maps, so
every map given by a formula with these operations is piecewise affine. `PAEquiv f g s t` says that
two such maps are inverse to each other between `s` and `t`; it implies `IsPLHomeo`.
-/

open scoped Topology

namespace SmoothCAT

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is continuous, and each value of `f` is the value of one of finitely many affine maps. -/
def PA (f : E → F) : Prop :=
  Continuous f ∧ ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y, ∃ a ∈ A, f y = a y

namespace PA

theorem on {f : E → F} (h : PA f) (s : Set E) : IsPiecewiseAffineOn f s := by
  obtain ⟨hc, A, hA⟩ := h
  exact ⟨hc.continuousOn, fun x _ => ⟨Set.univ, Filter.univ_mem, A, fun y _ => hA y⟩⟩

theorem of_affine (a : E →ᵃ[ℝ] F) (h : Continuous a) : PA (fun x => a x) :=
  ⟨h, {a}, fun _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

theorem const (c : F) : PA (fun _ : E => c) :=
  ⟨continuous_const, {AffineMap.const ℝ E c}, fun _ => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩

theorem comp {g : F → G} {f : E → F} (hg : PA g) (hf : PA f) : PA (fun x => g (f x)) := by
  classical
  obtain ⟨cg, A, hA⟩ := hg
  obtain ⟨cf, B, hB⟩ := hf
  refine ⟨cg.comp cf, Finset.image₂ (fun a b => a.comp b) A B, fun y => ?_⟩
  obtain ⟨b, hb, e⟩ := hB y
  obtain ⟨a, ha, e'⟩ := hA (f y)
  exact ⟨a.comp b, Finset.mem_image₂_of_mem ha hb, e'.trans (congrArg a e)⟩

theorem add {f g : E → F} (hf : PA f) (hg : PA g) : PA (fun x => f x + g x) := by
  classical
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.add cg, Finset.image₂ (fun a b => a + b) A B, fun y => ?_⟩
  obtain ⟨a, ha, e⟩ := hA y
  obtain ⟨b, hb, e'⟩ := hB y
  exact ⟨a + b, Finset.mem_image₂_of_mem ha hb, congrArg₂ (· + ·) e e'⟩

theorem const_smul {f : E → F} (c : ℝ) (hf : PA f) : PA (fun x => c • f x) := by
  classical
  obtain ⟨cf, A, hA⟩ := hf
  refine ⟨cf.const_smul c, A.image (fun a => c • a), fun y => ?_⟩
  obtain ⟨a, ha, e⟩ := hA y
  exact ⟨c • a, Finset.mem_image_of_mem _ ha, congrArg (c • ·) e⟩

theorem const_mul {f : E → ℝ} (c : ℝ) (hf : PA f) : PA (fun x => c * f x) := hf.const_smul c

theorem neg {f : E → ℝ} (hf : PA f) : PA (fun x => -f x) := by
  have h := hf.const_mul (-1)
  simpa only [neg_mul, one_mul] using h

theorem sub {f g : E → ℝ} (hf : PA f) (hg : PA g) : PA (fun x => f x - g x) := by
  have h := hf.add hg.neg
  simpa only [← sub_eq_add_neg] using h

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i ∈ s, PA (f i)) :
    PA (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (E := E) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem max {f g : E → ℝ} (hf : PA f) (hg : PA g) : PA (fun x => Max.max (f x) (g x)) := by
  classical
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.max cg, A ∪ B, fun y => ?_⟩
  rcases max_choice (f y) (g y) with h | h
  · obtain ⟨a, ha, e⟩ := hA y
    exact ⟨a, Finset.mem_union_left _ ha, h.trans e⟩
  · obtain ⟨a, ha, e⟩ := hB y
    exact ⟨a, Finset.mem_union_right _ ha, h.trans e⟩

theorem min {f g : E → ℝ} (hf : PA f) (hg : PA g) : PA (fun x => Min.min (f x) (g x)) := by
  classical
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.min cg, A ∪ B, fun y => ?_⟩
  rcases min_choice (f y) (g y) with h | h
  · obtain ⟨a, ha, e⟩ := hA y
    exact ⟨a, Finset.mem_union_left _ ha, h.trans e⟩
  · obtain ⟨a, ha, e⟩ := hB y
    exact ⟨a, Finset.mem_union_right _ ha, h.trans e⟩

theorem abs {f : E → ℝ} (hf : PA f) : PA (fun x => |f x|) := by
  have h := hf.max hf.neg
  exact h

theorem ite {p : Prop} [Decidable p] {f g : E → ℝ} (hf : PA f) (hg : PA g) :
    PA (fun x => if p then f x else g x) := by
  by_cases h : p
  · simpa only [if_pos h] using hf
  · simpa only [if_neg h] using hg

theorem foldMax {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i, PA (f i)) :
    PA (fun x => s.fold Max.max 0 fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.fold_empty] using const (E := E) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (h a).max ih

theorem proj {ι : Type*} [Fintype ι] (i : ι) : PA (fun x : ι → ℝ => x i) :=
  of_affine (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).toAffineMap (continuous_apply i)

theorem pi {ι : Type*} [Fintype ι] {f : E → ι → ℝ} (h : ∀ i, PA (fun x => f x i)) : PA f := by
  classical
  have h' : ∀ i, Continuous (fun x => f x i) ∧
    ∃ A : Finset (E →ᵃ[ℝ] ℝ), ∀ y, ∃ a ∈ A, f y i = a y := h
  choose hc A hA using h'
  refine ⟨continuous_pi hc, (Fintype.piFinset A).image
    (fun a => (AffineMap.pi a : E →ᵃ[ℝ] (ι → ℝ))), fun y => ?_⟩
  choose a ha e using fun i => hA i y
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext e⟩

end PA

/-- `f` and `g` are piecewise affine and inverse to each other between `s` and `t`. -/
structure PAEquiv (f : E → F) (g : F → E) (s : Set E) (t : Set F) : Prop where
  mapsTo : ∀ x ∈ s, f x ∈ t
  mapsTo_inv : ∀ y ∈ t, g y ∈ s
  left_inv : ∀ x ∈ s, g (f x) = x
  right_inv : ∀ y ∈ t, f (g y) = y
  pa : PA f
  pa_inv : PA g

namespace PAEquiv

theorem symm {f : E → F} {g : F → E} {s : Set E} {t : Set F} (h : PAEquiv f g s t) :
    PAEquiv g f t s :=
  ⟨h.mapsTo_inv, h.mapsTo, h.right_inv, h.left_inv, h.pa_inv, h.pa⟩

theorem trans {f : E → F} {g : F → E} {s : Set E} {t : Set F} {f' : F → G} {g' : G → F}
    {u : Set G} (h : PAEquiv f g s t) (h' : PAEquiv f' g' t u) :
    PAEquiv (fun x => f' (f x)) (fun z => g (g' z)) s u where
  mapsTo x hx := h'.mapsTo _ (h.mapsTo x hx)
  mapsTo_inv z hz := h.mapsTo_inv _ (h'.mapsTo_inv z hz)
  left_inv x hx := by
    show g (g' (f' (f x))) = x
    rw [h'.left_inv _ (h.mapsTo x hx), h.left_inv x hx]
  right_inv z hz := by
    show f' (f (g (g' z))) = z
    rw [h.right_inv _ (h'.mapsTo_inv z hz), h'.right_inv z hz]
  pa := h'.pa.comp h.pa
  pa_inv := h.pa_inv.comp h'.pa_inv

theorem isPLHomeo {f : E → F} {g : F → E} {s : Set E} {t : Set F} (h : PAEquiv f g s t) :
    IsPLHomeo f g s t :=
  ⟨h.mapsTo, h.mapsTo_inv, h.left_inv, h.right_inv, h.pa.on s, h.pa_inv.on t⟩

end PAEquiv

/-! ### Dividing disjoint edges

`n k` is a new point on the edge from `p k` to `q k`. On the cone `C` over the divided complex the
new points carry a weight; on the cone `C'` over the old complex they do not. -/

section Divide

variable {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]

/-- Moves the weight of each new point to the two ends of its edge. -/
def undivide (p q n : κ → U) (z : U → ℝ) : U → ℝ := fun u =>
  z u + ∑ k, ((if u = p k then z (n k) else 0) + (if u = q k then z (n k) else 0) -
    (if u = n k then z (n k) else 0))

/-- Moves the common weight of the two ends of each edge to its new point. -/
def divide (p q n : κ → U) (w : U → ℝ) : U → ℝ := fun u =>
  w u + ∑ k, ((if u = n k then min (w (p k)) (w (q k)) else 0) -
    (if u = p k then min (w (p k)) (w (q k)) else 0) -
    (if u = q k then min (w (p k)) (w (q k)) else 0))

theorem pa_undivide (p q n : κ → U) : PA (undivide p q n) := by
  refine PA.pi fun u => ?_
  simp only [undivide]
  refine (PA.proj u).add (PA.sum _ fun k _ => ?_)
  exact ((PA.ite (PA.proj _) (PA.const 0)).add (PA.ite (PA.proj _) (PA.const 0))).sub
    (PA.ite (PA.proj _) (PA.const 0))

theorem pa_divide (p q n : κ → U) : PA (divide p q n) := by
  refine PA.pi fun u => ?_
  simp only [divide]
  refine (PA.proj u).add (PA.sum _ fun k _ => ?_)
  have h : PA (fun w : U → ℝ => min (w (p k)) (w (q k))) := (PA.proj _).min (PA.proj _)
  exact ((PA.ite h (PA.const 0)).sub (PA.ite h (PA.const 0))).sub (PA.ite h (PA.const 0))

/-- If only the edge `k` carries weight, `undivide` is given by one term. -/
theorem undivide_of_single {p q n : κ → U} {z : U → ℝ} (k : κ) (h : ∀ l, l ≠ k → z (n l) = 0)
    (u : U) : undivide p q n z u = z u + ((if u = p k then z (n k) else 0) +
      (if u = q k then z (n k) else 0) - (if u = n k then z (n k) else 0)) := by
  unfold undivide
  rw [Fintype.sum_eq_single k]
  intro l hl
  simp [h l hl]

theorem undivide_of_none {p q n : κ → U} {z : U → ℝ} (h : ∀ l, z (n l) = 0) :
    undivide p q n z = z := by
  funext u
  simp [undivide, h]

theorem divide_of_single {p q n : κ → U} {w : U → ℝ} (k : κ)
    (h : ∀ l, l ≠ k → min (w (p l)) (w (q l)) = 0) (u : U) :
    divide p q n w u = w u + ((if u = n k then min (w (p k)) (w (q k)) else 0) -
      (if u = p k then min (w (p k)) (w (q k)) else 0) -
      (if u = q k then min (w (p k)) (w (q k)) else 0)) := by
  unfold divide
  rw [Fintype.sum_eq_single k]
  intro l hl
  simp [h l hl]

theorem divide_of_none {p q n : κ → U} {w : U → ℝ} (h : ∀ l, min (w (p l)) (w (q l)) = 0) :
    divide p q n w = w := by
  funext u
  simp [divide, h]

/-- **Dividing disjoint edges is a piecewise linear homeomorphism of cones.** -/
theorem paEquiv_undivide (p q n : κ → U) (C C' : Set (U → ℝ)) (hpq : ∀ k, p k ≠ q k)
    (hnp : ∀ k l, n k ≠ p l) (hnq : ∀ k l, n k ≠ q l)
    (h1 : ∀ z ∈ C, ∀ k, min (z (p k)) (z (q k)) = 0)
    (h2 : ∀ z ∈ C, ∀ k l, k ≠ l → z (n k) = 0 ∨ z (n l) = 0)
    (h3 : ∀ w ∈ C', ∀ k, w (n k) = 0)
    (h4 : ∀ w ∈ C', ∀ k l, k ≠ l → min (w (p k)) (w (q k)) = 0 ∨ min (w (p l)) (w (q l)) = 0)
    (h5 : ∀ z ∈ C, undivide p q n z ∈ C') (h6 : ∀ w ∈ C', divide p q n w ∈ C) :
    PAEquiv (undivide p q n) (divide p q n) C C' where
  mapsTo := h5
  mapsTo_inv := h6
  left_inv z hz := by
    by_cases hk : ∃ k, z (n k) ≠ 0
    · obtain ⟨k, hk⟩ := hk
      have hs : ∀ l, l ≠ k → z (n l) = 0 := fun l hl => (h2 z hz l k hl).resolve_right hk
      have hu := undivide_of_single (p := p) (q := q) k hs
      have a1 : undivide p q n z (p k) = z (p k) + z (n k) := by
        rw [hu]; simp [hpq k, (hnp k k).symm]
      have a2 : undivide p q n z (q k) = z (q k) + z (n k) := by
        rw [hu]; simp [(hpq k).symm, (hnq k k).symm]
      have a3 : min (undivide p q n z (p k)) (undivide p q n z (q k)) = z (n k) := by
        rw [a1, a2, min_add_add_right, h1 z hz k, zero_add]
      have hd : ∀ l, l ≠ k →
          min (undivide p q n z (p l)) (undivide p q n z (q l)) = 0 := fun l hl =>
        (h4 _ (h5 z hz) l k hl).resolve_right (by rw [a3]; exact hk)
      funext u
      rw [divide_of_single k hd u, a3, hu u]
      ring
    · push_neg at hk
      rw [undivide_of_none hk, divide_of_none (h1 z hz)]
  right_inv w hw := by
    by_cases hk : ∃ k, min (w (p k)) (w (q k)) ≠ 0
    · obtain ⟨k, hk⟩ := hk
      have hs : ∀ l, l ≠ k → min (w (p l)) (w (q l)) = 0 := fun l hl =>
        (h4 w hw l k hl).resolve_right hk
      have hu := divide_of_single (n := n) k hs
      have a1 : divide p q n w (n k) = min (w (p k)) (w (q k)) := by
        rw [hu]; simp [hnp k k, hnq k k, h3 w hw k]
      have hd : ∀ l, l ≠ k → divide p q n w (n l) = 0 := fun l hl =>
        (h2 _ (h6 w hw) l k hl).resolve_right (by rw [a1]; exact hk)
      funext u
      rw [undivide_of_single k hd u, a1, hu u]
      ring
    · push_neg at hk
      rw [divide_of_none hk, undivide_of_none (h3 w hw)]
  pa := pa_undivide p q n
  pa_inv := pa_divide p q n

end Divide

end SmoothCAT

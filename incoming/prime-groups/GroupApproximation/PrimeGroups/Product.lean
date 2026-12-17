import GroupApproximation.PrimeGroups.Chains

/-!
# The diagonal of a product

Let `X` be a space in which cycles of dimension less than `k` can be filled, `1 ≤ k`, and let `z` be
a cycle of dimension `k`.  Then the image of `z` under the diagonal of `X × X` is homologous to the
sum of its images in the two axes through any point `(x₀, x₀)`, at a scale that depends only on the
scale of `z`: this is `diag_mem_bounds`.

* `cross`: the cross product of chains, built by cones.  `bd_cross` is the rule for its boundary.
  With our conventions for the empty list, it holds without exceptions.
* `awList`: for a bilinear `β`, the sum of `β (front part) (back part)` over all ways to cut a list
  at one of its points.  `aw_dl` is the rule for its boundary.  For `β = cross` this is the
  approximation of the diagonal by Alexander and Whitney.
* `exists_contraction`: a contraction of the chains of `X` to a point, up to length `k`.

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. Bilinear maps, signs and lengths -/

section Bilinear

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w} {N : Type*} [AddCommGroup N]
  [Module R N]

theorem bilin_mem {f : Chain R X →ₗ[R] Chain R Y →ₗ[R] N} {S : Set (List X)} {T : Set (List Y)}
    {U : Submodule R N} (h : ∀ l ∈ S, ∀ m ∈ T, f (simplex l) (simplex m) ∈ U) {a : Chain R X}
    (ha : a ∈ Finsupp.supported R R S) {b : Chain R Y} (hb : b ∈ Finsupp.supported R R T) :
    f a b ∈ U := by
  have h' : f.flip b a ∈ U := map_mem (fun l hl ↦ by
    rw [LinearMap.flip_apply]
    exact map_mem (fun m hm ↦ h l hl m hm) hb) ha
  rwa [LinearMap.flip_apply] at h'

theorem bilin_eq_on {f g : Chain R X →ₗ[R] Chain R Y →ₗ[R] N} {S : Set (List X)}
    {T : Set (List Y)}
    (h : ∀ l ∈ S, ∀ m ∈ T, f (simplex l) (simplex m) = g (simplex l) (simplex m)) {a : Chain R X}
    (ha : a ∈ Finsupp.supported R R S) {b : Chain R Y} (hb : b ∈ Finsupp.supported R R T) :
    f a b = g a b := by
  have h' : (f - g) a b ∈ (⊥ : Submodule R N) := bilin_mem (fun l hl m hm ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h l hl m hm, sub_self]
    exact Submodule.zero_mem _) ha hb
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.sub_apply] at h'
  exact sub_eq_zero.1 h'

theorem mem_univ_supported (c : Chain R X) :
    c ∈ Finsupp.supported R R (Set.univ : Set (List X)) :=
  (Finsupp.mem_supported R c).2 (Set.subset_univ _)

/-- The bilinear map with given values on lists. -/
def bilin (φ : List X → List Y → N) : Chain R X →ₗ[R] Chain R Y →ₗ[R] N :=
  Finsupp.linearCombination R fun l ↦ Finsupp.linearCombination R (φ l)

theorem bilin_simplex (φ : List X → List Y → N) (l : List X) (m : List Y) :
    bilin (R := R) φ (simplex l) (simplex m) = φ l m := by
  unfold bilin
  rw [linearCombination_simplex, linearCombination_simplex]

/-- The lists of length `n`. -/
def len (n : ℕ) : Set (List X) := {l | l.length = n}

theorem bd_mem_len {n : ℕ} {c : Chain R X} (hc : c ∈ Finsupp.supported R R (len (n + 1))) :
    bd c ∈ Finsupp.supported R R (len n) := by
  refine map_mem (fun l hl ↦ ?_) hc
  refine supported_le ?_ (bd_simplex_mem (A := Set.univ) l n ⟨hl, fun _ _ ↦ Set.mem_univ _⟩)
  exact fun _ h ↦ h.1

/-- The sign `(-1) ^ dim`. -/
def sg : Chain R X →ₗ[R] Chain R X :=
  Finsupp.linearCombination R fun l ↦ (-1 : R) ^ (l.length + 1) • simplex l

theorem sg_simplex (l : List X) :
    sg (simplex l : Chain R X) = (-1 : R) ^ (l.length + 1) • simplex l :=
  linearCombination_simplex _ l

theorem sg_mem {S : Set (List X)} {c : Chain R X} (hc : c ∈ Finsupp.supported R R S) :
    sg c ∈ Finsupp.supported R R S := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [sg_simplex]
  exact Submodule.smul_mem _ _ (simplex_mem hl)

theorem sg_of_len {n : ℕ} {c : Chain R X} (hc : c ∈ Finsupp.supported R R (len n)) :
    sg c = (-1 : R) ^ (n + 1) • c := by
  have h := eq_on (f := sg) (g := (-1 : R) ^ (n + 1) • LinearMap.id) (fun l hl ↦ by
    have hl' : l.length = n := hl
    rw [sg_simplex, hl', LinearMap.smul_apply, LinearMap.id_apply]) hc
  rwa [LinearMap.smul_apply, LinearMap.id_apply] at h

theorem sg_sg (c : Chain R X) : sg (sg c) = c := by
  have h : (sg ∘ₗ sg : Chain R X →ₗ[R] Chain R X) = LinearMap.id := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, sg_simplex, map_smul, sg_simplex, smul_smul, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun h c

theorem sg_cone (x : X) (c : Chain R X) : sg (cone x c) = -cone x (sg c) := by
  have h : (sg ∘ₗ cone x : Chain R X →ₗ[R] Chain R X)
      = -(cone x ∘ₗ sg : Chain R X →ₗ[R] Chain R X) :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, cone_simplex, sg_simplex,
        sg_simplex, map_smul, cone_simplex, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
  exact LinearMap.congr_fun h c

theorem sg_bd (c : Chain R X) : sg (bd c) = -bd (sg c) := by
  have h : (sg ∘ₗ bd : Chain R X →ₗ[R] Chain R X)
      = -(bd ∘ₗ sg : Chain R X →ₗ[R] Chain R X) := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    induction l with
    | nil => rw [bd_nil, map_zero, sg_simplex, map_smul, bd_nil, smul_zero, neg_zero]
    | cons x l ih =>
      rw [← cone_simplex, bd_cone, map_sub, sg_cone, sg_cone, ih, map_neg, map_neg, bd_cone,
        neg_neg, neg_neg]
  exact LinearMap.congr_fun h c

/-- The sum of the coefficients of the points. -/
def aug : Chain R X →ₗ[R] R :=
  Finsupp.linearCombination R fun l ↦ if l.length = 1 then 1 else 0

theorem aug_simplex (l : List X) :
    aug (simplex l : Chain R X) = if l.length = 1 then 1 else 0 :=
  linearCombination_simplex _ l

theorem aug_of_len {n : ℕ} (hn : n ≠ 1) {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (len n)) : aug c = 0 := by
  have h := eq_on (f := aug) (g := 0) (fun l hl ↦ by
    have hl' : l.length = n := hl
    rw [aug_simplex, hl', if_neg hn, LinearMap.zero_apply]) hc
  rwa [LinearMap.zero_apply] at h

theorem aug_bd (c : Chain R X) : aug (bd c) = 0 := by
  have h : (aug ∘ₗ bd : Chain R X →ₗ[R] R) = 0 := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    match l with
    | [] => rw [bd_nil, map_zero]
    | [x] =>
      rw [bd_cons, bd_nil, map_zero, sub_zero, aug_simplex, List.length_nil, if_neg zero_ne_one]
    | [x, y] =>
      rw [bd_cons, bd_cons, bd_nil, map_zero, sub_zero, cone_simplex, map_sub, aug_simplex,
        aug_simplex, List.length_singleton, List.length_singleton, sub_self]
    | x :: y :: z :: l =>
      exact aug_of_len (n := l.length + 2) (by omega) (bd_mem_len (simplex_mem rfl))
  exact LinearMap.congr_fun h c

theorem aug_sg (c : Chain R X) : aug (sg c) = aug c := by
  have h : (aug ∘ₗ sg : Chain R X →ₗ[R] R) = aug := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, sg_simplex, map_smul, aug_simplex]
    split_ifs with hl
    · rw [hl, smul_eq_mul, mul_one, one_add_one_eq_two, neg_one_sq]
    · rw [smul_zero]
  exact LinearMap.congr_fun h c

/-- The part of a chain that lies on the empty list. -/
def emp : Chain R X →ₗ[R] Chain R Y :=
  Finsupp.linearCombination R fun l ↦ if l.length = 0 then simplex [] else 0

theorem emp_simplex (l : List X) :
    (emp (simplex l : Chain R X) : Chain R Y) = if l.length = 0 then simplex [] else 0 :=
  linearCombination_simplex _ l

theorem emp_of_len {n : ℕ} (hn : n ≠ 0) {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (len n)) : (emp c : Chain R Y) = 0 := by
  have h := eq_on (f := (emp : Chain R X →ₗ[R] Chain R Y)) (g := 0) (fun l hl ↦ by
    have hl' : l.length = n := hl
    rw [emp_simplex, hl', if_neg hn, LinearMap.zero_apply]) hc
  rwa [LinearMap.zero_apply] at h

theorem emp_bd (c : Chain R X) : (emp (bd c) : Chain R Y) = aug c • simplex [] := by
  have h : (emp ∘ₗ bd : Chain R X →ₗ[R] Chain R Y) = aug.smulRight (simplex []) :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.smulRight_apply]
      match l with
      | [] => rw [bd_nil, map_zero, aug_simplex, List.length_nil, if_neg zero_ne_one, zero_smul]
      | [x] =>
        rw [bd_cons, bd_nil, map_zero, sub_zero, emp_simplex, aug_simplex, List.length_nil,
          if_pos rfl, List.length_singleton, if_pos rfl, one_smul]
      | x :: y :: l =>
        rw [aug_of_len (n := l.length + 2) (by omega) (simplex_mem rfl), zero_smul]
        exact emp_of_len (n := l.length + 1) (by omega) (bd_mem_len (simplex_mem rfl))
  exact LinearMap.congr_fun h c

theorem bd_emp (c : Chain R X) : bd (emp c : Chain R Y) = 0 := by
  have h : (bd ∘ₗ emp : Chain R X →ₗ[R] Chain R Y) = 0 := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, emp_simplex, LinearMap.zero_apply]
    split_ifs
    · exact bd_nil
    · exact map_zero _
  exact LinearMap.congr_fun h c

end Bilinear

/-! ## 2. The cross product -/

section Cross

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w}

/-- One step of the construction, on lists. -/
def crossStep (P : Chain R X →ₗ[R] Chain R Y →ₗ[R] Chain R (X × Y)) :
    List X → List Y → Chain R (X × Y)
  | [], _ => 0
  | x :: l, [] => aug (simplex (x :: l) : Chain R X) • simplex []
  | x :: l, y :: m => cone (x, y) (P (bd (simplex (x :: l))) (simplex (y :: m))
      + P (sg (simplex (x :: l))) (bd (simplex (y :: m))))

/-- The cross product of lists with `n` entries together. -/
def crossAux : ℕ → (Chain R X →ₗ[R] Chain R Y →ₗ[R] Chain R (X × Y))
  | 0 => 0
  | n + 1 => bilin (crossStep (crossAux n))

/-- **The cross product.** -/
def cross : Chain R X →ₗ[R] Chain R Y →ₗ[R] Chain R (X × Y) :=
  bilin fun l m ↦ crossAux (l.length + m.length) (simplex l) (simplex m)

theorem cross_eq_aux {i j n : ℕ} (h : i + j = n) {a : Chain R X}
    (ha : a ∈ Finsupp.supported R R (len i)) {b : Chain R Y}
    (hb : b ∈ Finsupp.supported R R (len j)) : cross a b = crossAux n a b := by
  refine bilin_eq_on (fun l hl m hm ↦ ?_) ha hb
  have hl' : l.length = i := hl
  have hm' : m.length = j := hm
  unfold cross
  rw [bilin_simplex, hl', hm', h]

theorem cross_nil_left (b : Chain R Y) : cross (simplex ([] : List X)) b = 0 := by
  have h : cross (simplex ([] : List X)) = (0 : Chain R Y →ₗ[R] Chain R (X × Y)) :=
    chain_hom_ext fun m ↦ by
      rw [LinearMap.zero_apply]
      cases m with
      | nil =>
        rw [cross_eq_aux (i := 0) (j := 0) (n := 0) rfl (simplex_mem rfl) (simplex_mem rfl),
          crossAux, LinearMap.zero_apply, LinearMap.zero_apply]
      | cons y m =>
        rw [cross_eq_aux (i := 0) (j := m.length + 1) (n := m.length + 1) (Nat.zero_add _)
          (simplex_mem rfl) (simplex_mem rfl), crossAux, bilin_simplex, crossStep]
  exact LinearMap.congr_fun h b

theorem cross_nil_right (a : Chain R X) :
    cross a (simplex ([] : List Y)) = aug a • simplex [] := by
  have h : cross.flip (simplex ([] : List Y))
      = (aug : Chain R X →ₗ[R] R).smulRight (simplex []) := chain_hom_ext fun l ↦ by
    rw [LinearMap.flip_apply, LinearMap.smulRight_apply]
    cases l with
    | nil => rw [cross_nil_left, aug_simplex, List.length_nil, if_neg zero_ne_one, zero_smul]
    | cons x l =>
      rw [cross_eq_aux (i := l.length + 1) (j := 0) (n := l.length + 1) rfl (simplex_mem rfl)
        (simplex_mem rfl), crossAux, bilin_simplex, crossStep]
  exact LinearMap.congr_fun h a

theorem cross_cons (x : X) (l : List X) (y : Y) (m : List Y) :
    cross (simplex (x :: l) : Chain R X) (simplex (y :: m))
      = cone (x, y) (cross (bd (simplex (x :: l))) (simplex (y :: m))
        + cross (sg (simplex (x :: l))) (bd (simplex (y :: m)))) := by
  have hl : (simplex (x :: l) : Chain R X) ∈ Finsupp.supported R R (len (l.length + 1)) :=
    simplex_mem rfl
  have hm : (simplex (y :: m) : Chain R Y) ∈ Finsupp.supported R R (len (m.length + 1)) :=
    simplex_mem rfl
  rw [cross_eq_aux (n := l.length + m.length + 1 + 1) (by omega) hl hm, crossAux, bilin_simplex,
    crossStep, cross_eq_aux (n := l.length + m.length + 1) (by omega) (bd_mem_len hl) hm,
    cross_eq_aux (n := l.length + m.length + 1) (by omega) (sg_mem hl) (bd_mem_len hm)]

/-- For a bilinear map `β`, the bilinear map `(a, b) ↦ β (∂ a) b + (-1) ^ dim a * β a (∂ b)`. -/
def dl {N : Type*} [AddCommGroup N] [Module R N] (β : Chain R X →ₗ[R] Chain R Y →ₗ[R] N) :
    Chain R X →ₗ[R] Chain R Y →ₗ[R] N :=
  β ∘ₗ bd + (β.compl₂ bd) ∘ₗ sg

theorem dl_apply {N : Type*} [AddCommGroup N] [Module R N]
    (β : Chain R X →ₗ[R] Chain R Y →ₗ[R] N) (a : Chain R X) (b : Chain R Y) :
    dl β a b = β (bd a) b + β (sg a) (bd b) := rfl

theorem bd_cross_of_lists {S : Set (List X)} {T : Set (List Y)}
    (h : ∀ l ∈ S, ∀ m ∈ T, bd (cross (simplex l : Chain R X) (simplex m : Chain R Y))
      = dl cross (simplex l) (simplex m)) {a : Chain R X} (ha : a ∈ Finsupp.supported R R S)
    {b : Chain R Y} (hb : b ∈ Finsupp.supported R R T) : bd (cross a b) = dl cross a b := by
  have h' := bilin_eq_on (f := cross.compr₂ bd) (g := dl cross) (fun l hl m hm ↦ by
    rw [LinearMap.compr₂_apply]
    exact h l hl m hm) ha hb
  rwa [LinearMap.compr₂_apply] at h'

theorem bd_cross_lists (n : ℕ) : ∀ (l : List X) (m : List Y), l.length + m.length = n →
    bd (cross (simplex l : Chain R X) (simplex m : Chain R Y))
      = dl cross (simplex l) (simplex m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l m hn
    rw [dl_apply]
    match l, m with
    | [], m =>
      rw [cross_nil_left, map_zero, bd_nil, map_zero, LinearMap.zero_apply, sg_simplex, map_smul,
        LinearMap.smul_apply, cross_nil_left, smul_zero, add_zero]
    | x :: l, [] =>
      simp only [cross_nil_right, map_smul, bd_nil, smul_zero, map_zero, add_zero, aug_bd,
        zero_smul]
    | x :: l, y :: m =>
      have hl : (simplex (x :: l) : Chain R X) ∈ Finsupp.supported R R (len (l.length + 1)) :=
        simplex_mem rfl
      have hm : (simplex (y :: m) : Chain R Y) ∈ Finsupp.supported R R (len (m.length + 1)) :=
        simplex_mem rfl
      rw [List.length_cons, List.length_cons] at hn
      have h₁ := bd_cross_of_lists (fun l' hl' m' hm' ↦ by
        have e₁ : l'.length = l.length := hl'
        have e₂ : m'.length = m.length + 1 := hm'
        exact ih (l'.length + m'.length) (by omega) l' m' rfl) (bd_mem_len hl) hm
      have h₂ := bd_cross_of_lists (fun l' hl' m' hm' ↦ by
        have e₁ : l'.length = l.length + 1 := hl'
        have e₂ : m'.length = m.length := hm'
        exact ih (l'.length + m'.length) (by omega) l' m' rfl) (sg_mem hl) (bd_mem_len hm)
      rw [dl_apply, bd_bd, map_zero, LinearMap.zero_apply, zero_add, sg_bd, map_neg,
        LinearMap.neg_apply] at h₁
      rw [dl_apply, bd_bd, map_zero, add_zero] at h₂
      rw [cross_cons, bd_cone, map_add, h₁, h₂, neg_add_cancel, map_zero, sub_zero]

/-- **The boundary of a cross product.** -/
theorem bd_cross (a : Chain R X) (b : Chain R Y) :
    bd (cross a b) = cross (bd a) b + cross (sg a) (bd b) := by
  rw [bd_cross_of_lists (fun l _ m _ ↦ bd_cross_lists _ l m rfl) (mem_univ_supported a)
    (mem_univ_supported b), dl_apply]

theorem cross_simplex_mem {A : Set X} {B : Set Y} (n : ℕ) : ∀ (l : List X) (m : List Y),
    l.length + m.length = n + 1 → (∀ x ∈ l, x ∈ A) → (∀ y ∈ m, y ∈ B) →
      cross (simplex l : Chain R X) (simplex m) ∈ Finsupp.supported R R (within n (A ×ˢ B)) := by
  induction n with
  | zero =>
    intro l m hn hl hm
    match l, m with
    | [], m =>
      rw [cross_nil_left]
      exact Submodule.zero_mem _
    | x :: l, [] =>
      rw [cross_nil_right]
      exact Submodule.smul_mem _ _ (simplex_mem ⟨rfl, fun p hp ↦ absurd hp List.not_mem_nil⟩)
    | x :: l, y :: m =>
      rw [List.length_cons, List.length_cons] at hn
      omega
  | succ n ih =>
    intro l m hn hl hm
    match l, m with
    | [], m =>
      rw [cross_nil_left]
      exact Submodule.zero_mem _
    | x :: l, [] =>
      rw [cross_nil_right, aug_of_len (n := n + 2) (by omega) (simplex_mem hn), zero_smul]
      exact Submodule.zero_mem _
    | x :: l, y :: m =>
      rw [List.length_cons, List.length_cons] at hn
      have hl' : (x :: l) ∈ within (l.length + 1) A := ⟨rfl, hl⟩
      have hm' : (y :: m) ∈ within (m.length + 1) B := ⟨rfl, hm⟩
      rw [cross_cons]
      have hxy : (x, y) ∈ A ×ˢ B := ⟨hl x List.mem_cons_self, hm y List.mem_cons_self⟩
      refine cone_mem hxy (Submodule.add_mem _ ?_ ?_)
      · refine bilin_mem (fun l' h₁ m' h₂ ↦ ih l' m' ?_ h₁.2 h₂.2) (bd_simplex_mem _ _ hl')
          (simplex_mem hm')
        rw [h₁.1, h₂.1]
        omega
      · refine bilin_mem (fun l' h₁ m' h₂ ↦ ih l' m' ?_ h₁.2 h₂.2) (sg_mem (simplex_mem hl'))
          (bd_simplex_mem _ _ hm')
        rw [h₁.1, h₂.1]
        omega

theorem dist_prod_le [PseudoMetricSpace X] [PseudoMetricSpace Y] {A : Set X} {B : Set Y} {r : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r) (hB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r) :
    ∀ p ∈ A ×ˢ B, ∀ q ∈ A ×ˢ B, dist p q ≤ r := by
  intro p hp q hq
  rw [Prod.dist_eq]
  exact max_le (hA _ hp.1 _ hq.1) (hB _ hp.2 _ hq.2)

theorem cross_mem_rips [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {i j n : ℕ}
    (h : i + j = n + 1) {a : Chain R X} (ha : a ∈ rips R X r i) {b : Chain R Y}
    (hb : b ∈ rips R Y r j) : cross a b ∈ rips R (X × Y) r n := by
  refine bilin_mem (fun l hl m hm ↦ ?_) ha hb
  refine mem_rips_of_within (A := pts l ×ˢ pts m) (dist_prod_le hl.2 hm.2)
    (cross_simplex_mem n l m ?_ (fun _ h ↦ h) (fun _ h ↦ h))
  rw [hl.1, hm.1, h]

end Cross

/-! ## 3. Cutting a list at one of its points -/

section Cut

variable {R : Type u} [CommRing R] {X : Type v} {N : Type*} [AddCommGroup N] [Module R N]

/-- The sum of `β (x₀, …, xᵢ) (xᵢ, …, xₙ)` over all `i`. -/
def awList : List X → (Chain R X →ₗ[R] Chain R X →ₗ[R] N) → N
  | [], _ => 0
  | x :: l, β => β (simplex [x]) (simplex (x :: l)) + awList l (β ∘ₗ cone x)

/-- The same for chains. -/
def aw (β : Chain R X →ₗ[R] Chain R X →ₗ[R] N) : Chain R X →ₗ[R] N :=
  Finsupp.linearCombination R fun l ↦ awList l β

theorem aw_simplex (β : Chain R X →ₗ[R] Chain R X →ₗ[R] N) (l : List X) :
    aw β (simplex l) = awList l β :=
  linearCombination_simplex _ l

theorem awList_add (l : List X) : ∀ β β' : Chain R X →ₗ[R] Chain R X →ₗ[R] N,
    awList l (β + β') = awList l β + awList l β' := by
  induction l with
  | nil =>
    intro β β'
    rw [awList, awList, awList, add_zero]
  | cons x l ih =>
    intro β β'
    rw [awList, awList, awList, LinearMap.add_comp, ih, LinearMap.add_apply, LinearMap.add_apply]
    abel

theorem awList_sub (l : List X) : ∀ β β' : Chain R X →ₗ[R] Chain R X →ₗ[R] N,
    awList l (β - β') = awList l β - awList l β' := by
  induction l with
  | nil =>
    intro β β'
    rw [awList, awList, awList, sub_zero]
  | cons x l ih =>
    intro β β'
    rw [awList, awList, awList, LinearMap.sub_comp, ih, LinearMap.sub_apply, LinearMap.sub_apply]
    abel

theorem awList_compr₂ {N' : Type*} [AddCommGroup N'] [Module R N'] (f : N →ₗ[R] N') (l : List X) :
    ∀ β : Chain R X →ₗ[R] Chain R X →ₗ[R] N, awList l (β.compr₂ f) = f (awList l β) := by
  induction l with
  | nil =>
    intro β
    rw [awList, awList, map_zero]
  | cons x l ih =>
    intro β
    have e : (β.compr₂ f) ∘ₗ cone x = (β ∘ₗ cone x).compr₂ f := rfl
    rw [awList, awList, e, ih, LinearMap.compr₂_apply, map_add]

theorem aw_cone (β : Chain R X →ₗ[R] Chain R X →ₗ[R] N) (x : X) (c : Chain R X) :
    aw β (cone x c) = β (simplex [x]) (cone x c) + aw (β ∘ₗ cone x) c := by
  have h : aw β ∘ₗ cone x = β (simplex [x]) ∘ₗ cone x + aw (β ∘ₗ cone x) :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, cone_simplex, aw_simplex,
        aw_simplex, awList]
  exact LinearMap.congr_fun h c

theorem dl_comp_cone (β : Chain R X →ₗ[R] Chain R X →ₗ[R] N) (x : X) :
    dl β ∘ₗ cone x = β - dl (β ∘ₗ cone x) := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [LinearMap.comp_apply, dl_apply, LinearMap.sub_apply, LinearMap.sub_apply, dl_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, bd_cone, sg_cone, map_sub, map_neg,
    LinearMap.sub_apply, LinearMap.neg_apply]
  abel

theorem awList_dl (l : List X) : ∀ β : Chain R X →ₗ[R] Chain R X →ₗ[R] N,
    awList l (dl β) = aw β (bd (simplex l)) + β (simplex []) (simplex l)
      + β (sg (simplex l)) (simplex []) := by
  induction l with
  | nil =>
    intro β
    rw [awList, bd_nil, map_zero, sg_simplex, List.length_nil, zero_add, pow_one, neg_smul,
      one_smul, map_neg, LinearMap.neg_apply, add_neg_cancel]
  | cons x l ih =>
    intro β
    have e₁ : bd (simplex [x] : Chain R X) = simplex [] := by
      rw [bd_cons, bd_nil, map_zero, sub_zero]
    have e₂ : sg (simplex [x] : Chain R X) = simplex [x] := by
      rw [sg_simplex, List.length_singleton, one_add_one_eq_two, neg_one_sq, one_smul]
    have e₃ : sg (simplex (x :: l) : Chain R X) = -cone x (sg (simplex l)) := by
      rw [← cone_simplex, sg_cone]
    rw [awList, dl_comp_cone, awList_sub, ih, dl_apply, e₁, e₂, e₃, bd_cons, map_sub, map_sub,
      aw_simplex, aw_cone, map_neg, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cone_simplex]
    abel

theorem aw_dl (β : Chain R X →ₗ[R] Chain R X →ₗ[R] N) (c : Chain R X) :
    aw (dl β) c = aw β (bd c) + β (simplex []) c + β (sg c) (simplex []) := by
  have h : aw (dl β) = aw β ∘ₗ bd + β (simplex []) + (β.flip (simplex [])) ∘ₗ sg :=
    chain_hom_ext fun l ↦ by
      rw [aw_simplex, awList_dl]
      rfl
  exact LinearMap.congr_fun h c

theorem awList_mem {U : Submodule R N} (l : List X) :
    ∀ β : Chain R X →ₗ[R] Chain R X →ₗ[R] N, (∀ a b : List X, a.length + b.length = l.length + 1 →
      (∀ x ∈ a, x ∈ l) → (∀ x ∈ b, x ∈ l) → β (simplex a) (simplex b) ∈ U) → awList l β ∈ U := by
  induction l with
  | nil =>
    intro β _
    rw [awList]
    exact Submodule.zero_mem _
  | cons x l ih =>
    intro β h
    rw [awList]
    refine Submodule.add_mem _ (h [x] (x :: l) (Nat.add_comm _ _) ?_ fun _ h ↦ h) (ih _ ?_)
    · intro y hy
      rw [List.mem_singleton.1 hy]
      exact List.mem_cons_self
    · intro a b hab ha hb
      rw [LinearMap.comp_apply, cone_simplex]
      refine h (x :: a) b ?_ ?_ fun y hy ↦ List.mem_cons_of_mem x (hb y hy)
      · rw [List.length_cons, List.length_cons]
        omega
      · intro y hy
        rcases List.mem_cons.1 hy with h' | h'
        · rw [h']
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ha y h')

theorem awList_congr (l : List X) {β β' : Chain R X →ₗ[R] Chain R X →ₗ[R] N}
    (h : ∀ a b : List X, (∀ x ∈ a, x ∈ l) → (∀ x ∈ b, x ∈ l) →
      β (simplex a) (simplex b) = β' (simplex a) (simplex b)) : awList l β = awList l β' := by
  have h' : awList l (β - β') ∈ (⊥ : Submodule R N) :=
    awList_mem l (β - β') fun a b _ ha hb ↦ by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, h a b ha hb, sub_self]
      exact Submodule.zero_mem _
  rw [Submodule.mem_bot, awList_sub] at h'
  exact sub_eq_zero.1 h'

/-- If only the full front part counts, then the sum has one term. -/
theorem awList_eq_last (l : List X) (hl : l ≠ []) :
    ∀ β : Chain R X →ₗ[R] Chain R X →ₗ[R] N,
      (∀ a : List X, a.length < l.length → (∀ x ∈ a, x ∈ l) → β (simplex a) = 0) →
        ∃ y ∈ l, awList l β = β (simplex l) (simplex [y]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    intro β h
    cases l with
    | nil => exact ⟨x, List.mem_cons_self, by rw [awList, awList, add_zero]⟩
    | cons x' l =>
      obtain ⟨y, hy, e⟩ := ih (List.cons_ne_nil _ _) (β ∘ₗ cone x) fun a ha ha' ↦ by
        rw [LinearMap.comp_apply, cone_simplex]
        refine h (x :: a) (Nat.succ_lt_succ ha) fun y hy ↦ ?_
        rcases List.mem_cons.1 hy with h' | h'
        · rw [h']
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ha' y h')
      refine ⟨y, List.mem_cons_of_mem x hy, ?_⟩
      rw [awList, e, LinearMap.comp_apply, cone_simplex, h [x] (Nat.succ_lt_succ (Nat.succ_pos _)),
        LinearMap.zero_apply, zero_add]
      intro y hy
      rw [List.mem_singleton.1 hy]
      exact List.mem_cons_self

end Cut

/-! ## 4. Contractions -/

section Contraction

variable {R : Type u} [CommRing R] {X : Type v} [PseudoMetricSpace X]

/-- The points of `l` have pairwise distances at most `s`. -/
def Small (s : ℝ) (l : List X) : Prop := ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ s

theorem simplex_mem_rips {s : ℝ} {n : ℕ} {l : List X} (hl : l.length = n) (h : Small s l) :
    (simplex l : Chain R X) ∈ rips R X s n :=
  mem_rips_of_within (A := pts l) h (simplex_mem ⟨hl, fun _ h ↦ h⟩)

theorem rips_le_len (s : ℝ) (n : ℕ) : rips R X s n ≤ Finsupp.supported R R (len n) := by
  refine supported_le ?_
  exact fun _ h ↦ h.1

theorem mem_of_rips {N : Type*} [AddCommGroup N] [Module R N] {f : Chain R X →ₗ[R] N}
    {U : Submodule R N} {s : ℝ} {n : ℕ}
    (h : ∀ l : List X, l.length = n → Small s l → f (simplex l) ∈ U) {c : Chain R X}
    (hc : c ∈ rips R X s n) : f c ∈ U :=
  map_mem (fun l hl ↦ h l hl.1 hl.2) hc

theorem eq_of_rips {N : Type*} [AddCommGroup N] [Module R N] {f g : Chain R X →ₗ[R] N}
    {s : ℝ} {n : ℕ} (h : ∀ l : List X, l.length = n → Small s l → f (simplex l) = g (simplex l))
    {c : Chain R X} (hc : c ∈ rips R X s n) : f c = g c :=
  eq_on (fun l hl ↦ h l hl.1 hl.2) hc

/-- `h` contracts the lists of scale `s` and of length at most `n` to the point `x₀`, at scale `t`,
and it is `0` on longer lists. -/
structure IsContraction (n : ℕ) (s t : ℝ) (x₀ : X) (h : Chain R X →ₗ[R] Chain R X) : Prop where
  nil : h (simplex []) = simplex [x₀]
  mem : ∀ l : List X, Small s l → l.length ≤ n → h (simplex l) ∈ rips R X t (l.length + 1)
  bd_eq : ∀ l : List X, Small s l → l.length ≤ n →
    bd (h (simplex l)) = simplex l - h (bd (simplex l))
  zero : ∀ l : List X, n < l.length → h (simplex l) = 0

namespace IsContraction

variable {n : ℕ} {s t : ℝ} {x₀ : X} {h : Chain R X →ₗ[R] Chain R X}

theorem map_mem_rips (H : IsContraction n s t x₀ h) {j : ℕ} (hj : j ≤ n) {c : Chain R X}
    (hc : c ∈ rips R X s j) : h c ∈ rips R X t (j + 1) := by
  refine mem_of_rips (fun l hl hs ↦ ?_) hc
  have h' := H.mem l hs (hl.le.trans hj)
  rwa [hl] at h'

theorem bd_map (H : IsContraction n s t x₀ h) {j : ℕ} (hj : j ≤ n) {c : Chain R X}
    (hc : c ∈ rips R X s j) : bd (h c) = c - h (bd c) := by
  refine eq_of_rips (f := bd ∘ₗ h) (g := LinearMap.id - h ∘ₗ bd) (fun l hl hs ↦ ?_) hc
  exact H.bd_eq l hs (hl.le.trans hj)

theorem map_eq_zero (H : IsContraction n s t x₀ h) {j : ℕ} (hj : n < j) {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (len j)) : h c = 0 := by
  refine eq_on (g := 0) (fun l hl ↦ ?_) hc
  have hl' : l.length = j := hl
  rw [LinearMap.zero_apply]
  exact H.zero l (hj.trans_eq hl'.symm)

end IsContraction

theorem exists_contraction {k : ℕ} (hk : CoarselyAcyclic R X k) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    n ≤ k → ∃ t, s ≤ t ∧ ∀ x₀ : X, ∃ h : Chain R X →ₗ[R] Chain R X, IsContraction n s t x₀ h := by
  classical
  induction n with
  | zero =>
    refine fun _ ↦ ⟨s, le_rfl, fun x₀ ↦ ?_⟩
    let h : Chain R X →ₗ[R] Chain R X :=
      Finsupp.linearCombination R fun l ↦ if l.length = 0 then simplex [x₀] else 0
    have hh : ∀ l : List X, h (simplex l) = if l.length = 0 then simplex [x₀] else 0 :=
      fun l ↦ linearCombination_simplex _ l
    have h0 : h (simplex []) = simplex [x₀] := by rw [hh, List.length_nil, if_pos rfl]
    refine ⟨h, h0, fun l _ hl ↦ ?_, fun l _ hl ↦ ?_, fun l hl ↦ ?_⟩
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), h0]
      refine simplex_mem_rips rfl fun x hx y hy ↦ ?_
      rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy, dist_self]
      exact hs
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), h0, bd_nil, map_zero, bd_cons, bd_nil,
        map_zero]
    · rw [hh, if_neg hl.ne']
  | succ n ih =>
    intro hn
    obtain ⟨t, hst, ht⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨t', ht'⟩ := hk t
    refine ⟨max t t', hst.trans (le_max_left _ _), fun x₀ ↦ ?_⟩
    obtain ⟨h, H⟩ := ht x₀
    have key : ∀ l : List X, ∃ b : Chain R X, l.length = n + 1 → Small s l →
        b ∈ rips R X t' (n + 2) ∧ bd b = simplex l - h (bd (simplex l)) := by
      intro l
      by_cases hl : l.length = n + 1 ∧ Small s l
      · have h₁ : (simplex l : Chain R X) ∈ rips R X s (n + 1) := simplex_mem_rips hl.1 hl.2
        have h₂ : simplex l - h (bd (simplex l)) ∈ cycles R X t n := by
          refine mem_cycles.2 ⟨Submodule.sub_mem _ (rips_mono hst _ h₁)
            (H.map_mem_rips le_rfl (bd_mem_rips h₁)), ?_⟩
          rw [map_sub, H.bd_map le_rfl (bd_mem_rips h₁), bd_bd, map_zero, sub_zero, sub_self]
        obtain ⟨b, hb, e⟩ := mem_bounds.1 (ht' n hn h₂)
        exact ⟨b, fun _ _ ↦ ⟨hb, e⟩⟩
      · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hl⟩
    choose B hB using key
    let h' : Chain R X →ₗ[R] Chain R X :=
      Finsupp.linearCombination R fun l ↦ if l.length = n + 1 then B l else h (simplex l)
    have hh : ∀ l : List X, h' (simplex l) = if l.length = n + 1 then B l else h (simplex l) :=
      fun l ↦ linearCombination_simplex _ l
    have hlen : ∀ j ≠ n + 1, ∀ c ∈ Finsupp.supported R R (len j), h' c = h c := by
      refine fun j hj c hc ↦ eq_on (fun l hl ↦ ?_) hc
      have hl' : l.length = j := hl
      rw [hh, hl', if_neg hj]
    have hbd : ∀ l : List X, l.length ≤ n + 1 → h' (bd (simplex l)) = h (bd (simplex l)) := by
      intro l hl
      cases l with
      | nil => rw [bd_nil, map_zero, map_zero]
      | cons x l =>
        refine hlen l.length ?_ _ (bd_mem_len (simplex_mem rfl))
        rw [List.length_cons] at hl
        omega
    refine ⟨h', ?_, fun l hs hl ↦ ?_, fun l hs hl ↦ ?_, fun l hl ↦ ?_⟩
    · rw [hlen 0 (Nat.succ_ne_zero n).symm _ (simplex_mem rfl), H.nil]
    · by_cases e : l.length = n + 1
      · rw [hh, if_pos e, e]
        exact rips_mono (le_max_right _ _) _ (hB l e hs).1
      · rw [hh, if_neg e]
        exact rips_mono (le_max_left _ _) _ (H.mem l hs (by omega))
    · rw [hbd l hl]
      by_cases e : l.length = n + 1
      · rw [hh, if_pos e]
        exact (hB l e hs).2
      · rw [hh, if_neg e]
        exact H.bd_eq l hs (by omega)
    · rw [hh, if_neg (by omega)]
      exact H.zero l (by omega)

end Contraction

/-! ## 5. The diagonal -/

section Diagonal

variable {R : Type u} [CommRing R] {X : Type v} [PseudoMetricSpace X]

/-- The cross product on `X × X`. -/
local notation "crossX" => (cross : Chain R X →ₗ[R] Chain R X →ₗ[R] Chain R (X × X))

/-- The diagonal is homologous to the sum over all cuts. -/
theorem diag_sub_aw_mem_bounds {s : ℝ} {k : ℕ} {z : Chain R X} (hz : z ∈ cycles R X s k) :
    push (fun x ↦ (x, x)) z - aw cross z ∈ bounds R (X × X) s k := by
  have h := chainMap_mem_bounds
    (D := (push (fun x : X ↦ (x, x)) - (aw crossX + emp) : Chain R X →ₗ[R] Chain R (X × X)))
    (S := fun A ↦ A ×ˢ A) (s := s) (t := s) ?_ ?_ (fun A B h ↦ Set.prod_mono h h) (fun x ↦ (x, x))
    (fun A x hx ↦ ⟨hx, hx⟩) ?_ (fun A hA ↦ dist_prod_le hA hA) hz
  · rwa [LinearMap.sub_apply, LinearMap.add_apply,
      emp_of_len (Nat.succ_ne_zero k) (rips_le_len s _ (mem_rips hz)), add_zero] at h
  · rw [LinearMap.sub_apply, LinearMap.add_apply, push_simplex, aw_simplex, awList, emp_simplex,
      List.map_nil, List.length_nil, if_pos rfl, zero_add, sub_self]
  · intro c
    have e₁ : bd (aw crossX c) = aw (dl crossX) c := by
      have e₂ : (crossX).compr₂ bd = dl crossX :=
        LinearMap.ext₂ fun a b ↦ by rw [LinearMap.compr₂_apply, bd_cross, dl_apply]
      have e₃ : bd ∘ₗ aw crossX = aw ((crossX).compr₂ bd) :=
        chain_hom_ext fun l ↦ by
          rw [LinearMap.comp_apply, aw_simplex, aw_simplex, awList_compr₂]
      rw [← e₂, ← e₃, LinearMap.comp_apply]
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub,
      map_add, bd_push, bd_emp, e₁, aw_dl, cross_nil_left, cross_nil_right, aug_sg, emp_bd,
      add_zero, add_zero]
  · intro l
    rw [LinearMap.sub_apply, LinearMap.add_apply, push_simplex, aw_simplex, emp_simplex]
    refine Submodule.sub_mem _ (simplex_mem ⟨List.length_map _, fun p hp ↦ ?_⟩)
      (Submodule.add_mem _ (awList_mem l crossX fun a b hab ha hb ↦
        cross_simplex_mem _ a b hab ha hb) ?_)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact ⟨hx, hx⟩
    · split_ifs with hl
      · exact simplex_mem ⟨hl.symm, fun p hp ↦ absurd hp List.not_mem_nil⟩
      · exact Submodule.zero_mem _

/-- The cross product with a point on the left is homologous to the axis. -/
theorem cross_point_left {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (x₀ : X) {z : Chain R X}
    (hz : z ∈ cycles R X s k) :
    cross (simplex [x₀]) z - push (fun x ↦ (x₀, x)) z ∈ bounds R (X × X) s k := by
  refine chainMap_mem_bounds (D := cross (simplex [x₀]) - push (fun x : X ↦ (x₀, x)))
    (S := fun A ↦ {x₀} ×ˢ A) (s := s) (t := s) ?_ ?_ (fun A B h ↦ Set.prod_mono le_rfl h)
    (fun x ↦ (x₀, x)) (fun A x hx ↦ ⟨rfl, hx⟩) ?_ (fun A hA ↦ dist_prod_le ?_ hA) hz
  · rw [LinearMap.sub_apply, cross_nil_right, push_simplex, aug_simplex, List.length_singleton,
      if_pos rfl, one_smul, List.map_nil, sub_self]
  · intro c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, bd_push, bd_cross, bd_cons, bd_nil,
      map_zero, sub_zero, cross_nil_left, zero_add, sg_simplex, List.length_singleton,
      one_add_one_eq_two, neg_one_sq, one_smul]
  · intro l
    rw [LinearMap.sub_apply, push_simplex]
    refine Submodule.sub_mem _ (cross_simplex_mem _ [x₀] l (Nat.add_comm _ _)
      (fun x hx ↦ List.mem_singleton.1 hx) fun _ h ↦ h)
      (simplex_mem ⟨List.length_map _, fun p hp ↦ ?_⟩)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨rfl, hx⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy, dist_self]
    exact hs

/-- The cross product with a point on the right is homologous to the axis. -/
theorem cross_point_right {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (x₀ : X) {z : Chain R X}
    (hz : z ∈ cycles R X s k) :
    cross z (simplex [x₀]) - push (fun x ↦ (x, x₀)) z ∈ bounds R (X × X) s k := by
  have h := chainMap_mem_bounds
    (D := cross.flip (simplex [x₀]) + emp - push (fun x : X ↦ (x, x₀)))
    (S := fun A ↦ A ×ˢ {x₀}) (s := s) (t := s) ?_ ?_ (fun A B h ↦ Set.prod_mono h le_rfl)
    (fun x ↦ (x, x₀)) (fun A x hx ↦ ⟨hx, rfl⟩) ?_ (fun A hA ↦ dist_prod_le hA ?_) hz
  · rwa [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
      emp_of_len (Nat.succ_ne_zero k) (rips_le_len s _ (mem_rips hz)), add_zero] at h
  · rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply, cross_nil_left,
      push_simplex, emp_simplex, List.map_nil, List.length_nil, if_pos rfl, zero_add, sub_self]
  · intro c
    have e : bd (simplex [x₀] : Chain R X) = simplex [] := by
      rw [bd_cons, bd_nil, map_zero, sub_zero]
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.flip_apply, map_sub, map_add, bd_push, bd_emp, bd_cross, e,
      cross_nil_right, aug_sg, emp_bd, add_zero]
  · intro l
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply, push_simplex, emp_simplex]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (cross_simplex_mem _ l [x₀] rfl (fun _ h ↦ h)
      fun x hx ↦ List.mem_singleton.1 hx) ?_) (simplex_mem ⟨List.length_map _, fun p hp ↦ ?_⟩)
    · split_ifs with hl
      · exact simplex_mem ⟨hl.symm, fun p hp ↦ absurd hp List.not_mem_nil⟩
      · exact Submodule.zero_mem _
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact ⟨hx, rfl⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy, dist_self]
    exact hs

/-! ### The sum over all cuts -/

/-- What is missing for `h` to be a contraction. -/
def defect (h : Chain R X →ₗ[R] Chain R X) : Chain R X →ₗ[R] Chain R X :=
  LinearMap.id - bd ∘ₗ h - h ∘ₗ bd

omit [PseudoMetricSpace X] in
theorem defect_apply (h : Chain R X →ₗ[R] Chain R X) (c : Chain R X) :
    defect h c = c - bd (h c) - h (bd c) := rfl

namespace IsContraction

variable {k : ℕ} {s t : ℝ} {x₀ : X} {h : Chain R X →ₗ[R] Chain R X}

theorem sg_comm (H : IsContraction k s t x₀ h) {a : List X} (ha : Small s a) :
    sg (h (simplex a)) = -h (sg (simplex a)) := by
  by_cases hak : a.length ≤ k
  · rw [sg_of_len (rips_le_len t _ (H.mem a ha hak)), sg_simplex, map_smul, pow_succ, mul_neg,
      mul_one, neg_smul]
  · rw [sg_simplex, map_smul, H.zero a (not_le.1 hak), map_zero, smul_zero, neg_zero]

theorem defect_eq_zero (H : IsContraction k s t x₀ h) {a : List X} (ha : Small s a)
    (hak : a.length ≤ k) : defect h (simplex a) = 0 := by
  rw [defect_apply, H.bd_eq a ha hak]
  abel

theorem defect_top (H : IsContraction k s t x₀ h) {l : List X} (hl : l.length = k + 1) :
    defect h (simplex l) = simplex l - h (bd (simplex l)) := by
  rw [defect_apply, H.zero l (by omega), map_zero, sub_zero]

theorem defect_mem (H : IsContraction k s t x₀ h) (hst : s ≤ t) {l : List X}
    (hl : l.length = k + 1) (hls : Small s l) : defect h (simplex l) ∈ rips R X t (k + 1) := by
  have hlr : (simplex l : Chain R X) ∈ rips R X s (k + 1) := simplex_mem_rips hl hls
  rw [H.defect_top hl]
  exact Submodule.sub_mem _ (rips_mono hst _ hlr) (H.map_mem_rips le_rfl (bd_mem_rips hlr))

theorem bd_defect (H : IsContraction k s t x₀ h) {l : List X} (hl : l.length = k + 1)
    (hls : Small s l) : bd (defect h (simplex l)) = 0 := by
  have hlr : (simplex l : Chain R X) ∈ rips R X s (k + 1) := simplex_mem_rips hl hls
  rw [H.defect_top hl, map_sub, H.bd_map le_rfl (bd_mem_rips hlr), bd_bd, map_zero, sub_zero,
    sub_self]

theorem defect_cycle (H : IsContraction k s t x₀ h) {z : Chain R X} (hz : z ∈ cycles R X s k) :
    defect h z = z := by
  rw [defect_apply, bd_eq_zero hz,
    H.map_eq_zero (Nat.lt_succ_self k) (rips_le_len s _ (mem_rips hz)), map_zero, map_zero,
    sub_zero, sub_zero]

/-- The path from `y` to `x₀`. -/
theorem bd_path (H : IsContraction k s t x₀ h) (hk1 : 1 ≤ k) {y : X} (hy : Small s [y]) :
    bd (h (simplex [y])) = simplex [y] - simplex [x₀] := by
  rw [H.bd_eq [y] hy hk1, bd_cons, bd_nil, map_zero, sub_zero, H.nil]

end IsContraction

variable {k : ℕ} {s t : ℝ} {x₀ : X} {h : Chain R X →ₗ[R] Chain R X}

omit [PseudoMetricSpace X] in
/-- The cross product, up to a boundary. -/
theorem cross_split (a b : Chain R X) (hsg : sg (h a) = -h (sg a)) :
    crossX a b = bd (cross (h a) b) + (cross (h (bd a)) b + cross (h (sg a)) (bd b))
      + cross (defect h a) b := by
  rw [bd_cross, hsg, map_neg, LinearMap.neg_apply, defect_apply, map_sub, map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply]
  abel

theorem awList_split (H : IsContraction k s t x₀ h) {l : List X} (hls : Small s l) :
    awList l crossX = bd (awList l (crossX ∘ₗ h)) + awList l (dl (crossX ∘ₗ h))
      + awList l (crossX ∘ₗ defect h) := by
  rw [← awList_compr₂, ← awList_add, ← awList_add]
  refine awList_congr l fun a b ha _ ↦ ?_
  exact cross_split (simplex a) (simplex b)
    (H.sg_comm fun x hx y hy ↦ hls x (ha x hx) y (ha y hy))

theorem aw_split (H : IsContraction k s t x₀ h) {n : ℕ} {z : Chain R X} (hz : z ∈ rips R X s n) :
    aw crossX z = bd (aw (crossX ∘ₗ h) z) + aw (dl (crossX ∘ₗ h)) z
      + aw (crossX ∘ₗ defect h) z := by
  refine eq_of_rips (f := aw crossX)
    (g := bd ∘ₗ aw (crossX ∘ₗ h) + aw (dl (crossX ∘ₗ h)) + aw (crossX ∘ₗ defect h))
    (fun l _ hls ↦ ?_) hz
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, aw_simplex, aw_simplex,
    aw_simplex, aw_simplex]
  exact awList_split H hls

theorem aw_dl_eq (H : IsContraction k s t x₀ h) {z : Chain R X} (hz : z ∈ cycles R X s k) :
    aw (dl (crossX ∘ₗ h)) z = cross (simplex [x₀]) z := by
  rw [aw_dl, bd_eq_zero hz, map_zero, zero_add, LinearMap.comp_apply, LinearMap.comp_apply, H.nil,
    H.map_eq_zero (Nat.lt_succ_self k) (sg_mem (rips_le_len s _ (mem_rips hz))), map_zero,
    LinearMap.zero_apply, add_zero]

theorem aw_comp_mem (H : IsContraction k s t x₀ h) (hst : s ≤ t) {z : Chain R X}
    (hz : z ∈ rips R X s (k + 1)) : aw (crossX ∘ₗ h) z ∈ rips R (X × X) t (k + 2) := by
  refine mem_of_rips (fun l hl hls ↦ ?_) hz
  rw [aw_simplex]
  refine awList_mem l _ fun a b hab ha hb ↦ ?_
  rw [LinearMap.comp_apply]
  by_cases hak : a.length ≤ k
  · exact cross_mem_rips (i := a.length + 1) (j := b.length) (by omega)
      (H.mem a (fun x hx y hy ↦ hls x (ha x hx) y (ha y hy)) hak)
      (simplex_mem_rips rfl fun x hx y hy ↦ (hls x (hb x hx) y (hb y hy)).trans hst)
  · rw [H.zero a (not_le.1 hak), map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- The last point can be moved to `x₀`. -/
theorem cross_defect_mem (H : IsContraction k s t x₀ h) (hk1 : 1 ≤ k) (hs : 0 ≤ s) (hst : s ≤ t)
    {l : List X} (hl : l.length = k + 1) (hls : Small s l) (y : X) :
    crossX (defect h (simplex l)) (simplex [y]) - cross (defect h (simplex l)) (simplex [x₀])
      ∈ bounds R (X × X) t k := by
  have hy : Small s [y] := fun x hx x' hx' ↦ by
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hx', dist_self]
    exact hs
  have hd := H.defect_mem hst hl hls
  have hb : bd (sg (defect h (simplex l))) = 0 := by
    rw [← neg_eq_zero, ← sg_bd, H.bd_defect hl hls, map_zero]
  refine mem_bounds.2 ⟨cross (sg (defect h (simplex l))) (h (simplex [y])), ?_, ?_⟩
  · refine cross_mem_rips (i := k + 1) (j := 2) (by omega) ?_ (H.mem [y] hy hk1)
    rw [sg_of_len (rips_le_len t _ hd)]
    exact Submodule.smul_mem _ _ hd
  · rw [bd_cross, hb, map_zero, LinearMap.zero_apply, zero_add, sg_sg, H.bd_path hk1 hy, map_sub]

theorem aw_defect_mem (H : IsContraction k s t x₀ h) (hk1 : 1 ≤ k) (hs : 0 ≤ s) (hst : s ≤ t)
    {z : Chain R X} (hz : z ∈ rips R X s (k + 1)) :
    aw (crossX ∘ₗ defect h) z - cross (defect h z) (simplex [x₀]) ∈ bounds R (X × X) t k := by
  refine mem_of_rips (f := aw (crossX ∘ₗ defect h) - ((crossX).flip (simplex [x₀])) ∘ₗ defect h)
    (fun l hl hls ↦ ?_) hz
  have hl0 : l ≠ [] := by
    rintro rfl
    exact Nat.succ_ne_zero k hl.symm
  obtain ⟨y, _, hy⟩ := awList_eq_last l hl0 (crossX ∘ₗ defect h) fun a ha ha' ↦ by
    rw [LinearMap.comp_apply, H.defect_eq_zero (fun x hx y hy ↦ hls x (ha' x hx) y (ha' y hy))
      (by omega), map_zero]
  rw [LinearMap.sub_apply, aw_simplex, LinearMap.comp_apply, LinearMap.flip_apply, hy,
    LinearMap.comp_apply]
  exact cross_defect_mem H hk1 hs hst hl hls y

/-- The sum over all cuts is homologous to the sum of the two cross products with a point. -/
theorem aw_sub_cross_mem_bounds (H : IsContraction k s t x₀ h) (hk1 : 1 ≤ k) (hs : 0 ≤ s)
    (hst : s ≤ t) {z : Chain R X} (hz : z ∈ cycles R X s k) :
    aw crossX z - cross (simplex [x₀]) z - cross z (simplex [x₀]) ∈ bounds R (X × X) t k := by
  have h₁ : bd (aw (crossX ∘ₗ h) z) ∈ bounds R (X × X) t k :=
    mem_bounds.2 ⟨_, aw_comp_mem H hst (mem_rips hz), rfl⟩
  have h₂ := aw_defect_mem H hk1 hs hst (mem_rips hz)
  rw [H.defect_cycle hz] at h₂
  have h₃ : aw crossX z - cross (simplex [x₀]) z - cross z (simplex [x₀])
      = bd (aw (crossX ∘ₗ h) z) + (aw (crossX ∘ₗ defect h) z - cross z (simplex [x₀])) := by
    rw [aw_split H (mem_rips hz), aw_dl_eq H hz]
    abel
  rw [h₃]
  exact Submodule.add_mem _ h₁ h₂

/-- **The diagonal is the sum of the two axes**, for cycles of dimension `k` in a space where the
cycles of smaller dimension can be filled.  The scale `t` depends neither on the cycle nor on the
point `x₀`. -/
theorem diag_mem_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk : CoarselyAcyclic R X k) (s : ℝ) :
    ∃ t : ℝ, ∀ x₀ : X, ∀ z ∈ cycles R X s k,
      push (fun x ↦ (x, x)) z - push (fun x ↦ (x₀, x)) z - push (fun x ↦ (x, x₀)) z
        ∈ bounds R (X × X) t k := by
  obtain ⟨t, hst, ht⟩ := exists_contraction hk (le_max_right s 0) k le_rfl
  refine ⟨t, fun x₀ z hz ↦ ?_⟩
  obtain ⟨h, H⟩ := ht x₀
  have hz' := cycles_mono (le_max_left s 0) k hz
  have hs : 0 ≤ max s 0 := le_max_right s 0
  have e : push (fun x ↦ (x, x)) z - push (fun x ↦ (x₀, x)) z - push (fun x ↦ (x, x₀)) z
      = (push (fun x ↦ (x, x)) z - aw cross z)
        + (aw cross z - cross (simplex [x₀]) z - cross z (simplex [x₀]))
        + (cross (simplex [x₀]) z - push (fun x ↦ (x₀, x)) z)
        + (cross z (simplex [x₀]) - push (fun x ↦ (x, x₀)) z) := by
    abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (bounds_mono hst k (diag_sub_aw_mem_bounds hz')) (aw_sub_cross_mem_bounds H hk1 hs hst hz'))
    (bounds_mono hst k (cross_point_left hs x₀ hz')))
    (bounds_mono hst k (cross_point_right hs x₀ hz'))

end Diagonal

end

end GroupApproximation.PrimeGroups

import GroupApproximation.PrimeGroups.Statement

/-!
# Chains of lists

Tools for the chains of `Statement.lean`.

* `bd_simplex_eq_sum`: the boundary is the usual alternating sum over the lists with one entry left
  out.  `bd_bd`: the boundary of a boundary is `0`.
* `chainMap_mem_bounds`: let `D` be a linear map on chains that commutes with the boundary, is `0`
  on the empty list, and takes a list `l` to lists with entries in a set `S` that depends only on
  the points of `l`.  If `S` is small whenever `l` is small, then `D` takes cycles to boundaries, at
  a scale that is controlled by `S`.  This is the method of acyclic models: lists with entries in a
  small set can be filled by a cone.
* `push_sub_push_mem_bounds`: two maps at bounded distance take a cycle to homologous cycles.

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. Linear maps on chains -/

section Linear

variable {R : Type u} [CommRing R] {X : Type v} {N : Type*} [AddCommGroup N] [Module R N]

theorem chain_hom_ext {f g : Chain R X →ₗ[R] N} (h : ∀ l, f (simplex l) = g (simplex l)) :
    f = g := by
  refine Finsupp.lhom_ext fun l c ↦ ?_
  have e : (Finsupp.single l c : Chain R X) = c • simplex l := by
    unfold simplex
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h l]

theorem linearCombination_simplex (f : List X → N) (l : List X) :
    Finsupp.linearCombination R f (simplex l) = f l := by
  unfold simplex
  rw [Finsupp.linearCombination_single, one_smul]

theorem simplex_mem {S : Set (List X)} {l : List X} (h : l ∈ S) :
    (simplex l : Chain R X) ∈ Finsupp.supported R R S :=
  Finsupp.single_mem_supported R _ h

theorem supported_le {S T : Set (List X)} (h : S ⊆ T) :
    (Finsupp.supported R R S : Submodule R (Chain R X)) ≤ Finsupp.supported R R T :=
  fun _ hc ↦ Set.Subset.trans hc h

/-- To see where a linear map takes the chains of certain lists, look at the lists. -/
theorem map_mem {f : Chain R X →ₗ[R] N} {S : Set (List X)} {T : Submodule R N}
    (h : ∀ l ∈ S, f (simplex l) ∈ T) {c : Chain R X} (hc : c ∈ Finsupp.supported R R S) :
    f c ∈ T := by
  have h' : (Finsupp.supported R R S : Submodule R (Chain R X)) ≤ T.comap f := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact h' hc

theorem eq_on {f g : Chain R X →ₗ[R] N} {S : Set (List X)}
    (h : ∀ l ∈ S, f (simplex l) = g (simplex l)) {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R S) : f c = g c := by
  have h' : (f - g) c ∈ (⊥ : Submodule R N) := map_mem (fun l hl ↦ by
    rw [LinearMap.sub_apply, h l hl, sub_self]
    exact Submodule.zero_mem _) hc
  rw [Submodule.mem_bot, LinearMap.sub_apply] at h'
  exact sub_eq_zero.1 h'

end Linear

/-! ## 2. Cone and boundary -/

section Boundary

variable {R : Type u} [CommRing R] {X : Type v}

theorem cone_simplex (x : X) (l : List X) :
    cone x (simplex l : Chain R X) = simplex (x :: l) := by
  unfold cone simplex
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem bd_simplex (l : List X) : bd (simplex l : Chain R X) = bdList l :=
  linearCombination_simplex bdList l

theorem bd_nil : bd (simplex ([] : List X) : Chain R X) = 0 := by
  rw [bd_simplex, bdList]

theorem bd_cons (x : X) (l : List X) :
    bd (simplex (x :: l) : Chain R X) = simplex l - cone x (bd (simplex l)) := by
  rw [bd_simplex, bd_simplex, bdList]

theorem bd_cone (x : X) (c : Chain R X) : bd (cone x c) = c - cone x (bd c) := by
  have h : (bd ∘ₗ cone x : Chain R X →ₗ[R] Chain R X) = LinearMap.id - cone x ∘ₗ bd :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, cone_simplex, bd_cons, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply]
  exact LinearMap.congr_fun h c

theorem bd_bd (c : Chain R X) : bd (bd c) = 0 := by
  have h : (bd ∘ₗ bd : Chain R X →ₗ[R] Chain R X) = 0 := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    induction l with
    | nil => rw [bd_nil, map_zero]
    | cons x l ih => rw [bd_cons, map_sub, bd_cone, ih, map_zero, sub_zero, sub_self]
  exact LinearMap.congr_fun h c

/-- The boundary is the alternating sum of the lists with one entry left out. -/
theorem bd_simplex_eq_sum (l : List X) : bd (simplex l : Chain R X)
    = ∑ i ∈ Finset.range l.length, (-1 : R) ^ i • simplex (l.eraseIdx i) := by
  induction l with
  | nil => rw [bd_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
  | cons x l ih =>
    rw [bd_cons, ih, List.length_cons, Finset.sum_range_succ', map_sum, List.eraseIdx_cons_zero,
      pow_zero, one_smul, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, cone_simplex, List.eraseIdx_cons_succ, pow_succ, mul_neg, mul_one, neg_smul]

/-- The lists of length `n` with entries in `A`. -/
def within (n : ℕ) (A : Set X) : Set (List X) := {l | l.length = n ∧ ∀ x ∈ l, x ∈ A}

theorem within_mono (n : ℕ) {A B : Set X} (h : A ⊆ B) : within n A ⊆ within n B :=
  fun _ hl ↦ ⟨hl.1, fun x hx ↦ h (hl.2 x hx)⟩

theorem cone_mem {n : ℕ} {A : Set X} {x : X} (hx : x ∈ A) {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (within n A)) :
    cone x c ∈ Finsupp.supported R R (within (n + 1) A) := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [cone_simplex]
  refine simplex_mem ⟨by rw [List.length_cons, hl.1], fun y hy ↦ ?_⟩
  rcases List.mem_cons.1 hy with h | h
  · rw [h]
    exact hx
  · exact hl.2 y h

theorem bd_simplex_mem {A : Set X} (l : List X) : ∀ n, l ∈ within (n + 1) A →
    bd (simplex l : Chain R X) ∈ Finsupp.supported R R (within n A) := by
  induction l with
  | nil => exact fun n hl ↦ absurd hl.1 (Nat.succ_ne_zero n).symm
  | cons x l ih =>
    intro n hl
    have hlen : l.length = n := Nat.succ_injective hl.1
    have hA : ∀ y ∈ l, y ∈ A := fun y hy ↦ hl.2 y (List.mem_cons_of_mem x hy)
    rw [bd_cons]
    refine Submodule.sub_mem _ (simplex_mem ⟨hlen, hA⟩) ?_
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff.1 hlen, bd_nil, map_zero]
      exact Submodule.zero_mem _
    | succ m => exact cone_mem (hl.2 x List.mem_cons_self) (ih m ⟨hlen, hA⟩)

theorem bd_mem {n : ℕ} {A : Set X} {c : Chain R X}
    (hc : c ∈ Finsupp.supported R R (within (n + 1) A)) :
    bd c ∈ Finsupp.supported R R (within n A) :=
  map_mem (fun l hl ↦ bd_simplex_mem l n hl) hc

/-- The points of a list. -/
def pts (l : List X) : Set X := {x | x ∈ l}

theorem mem_within_pts (l : List X) : l ∈ within l.length (pts l) := ⟨rfl, fun _ h ↦ h⟩

end Boundary

/-! ## 3. Filling by cones -/

section Fill

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w}

/-- One step of the filling, on lists. -/
def fillList (D K : Chain R X →ₗ[R] Chain R Y) (v : X → Y) : List X → Chain R Y
  | [] => 0
  | x :: l => cone (v x) (D (simplex (x :: l)) - K (bd (simplex (x :: l))))

/-- The filling of `D` by cones with tops given by `v`, one map for each length of the lists. -/
def fill (D : Chain R X →ₗ[R] Chain R Y) (v : X → Y) : ℕ → (Chain R X →ₗ[R] Chain R Y)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination R (fillList D (fill D v n) v)

variable {D : Chain R X →ₗ[R] Chain R Y} {v : X → Y}

theorem fill_zero (c : Chain R X) : fill D v 0 c = 0 := by
  rw [fill, LinearMap.zero_apply]

theorem fill_cons (n : ℕ) (x : X) (l : List X) : fill D v (n + 1) (simplex (x :: l))
    = cone (v x) (D (simplex (x :: l)) - fill D v n (bd (simplex (x :: l)))) := by
  rw [fill, linearCombination_simplex, fillList]

theorem bd_fill (h0 : D (simplex []) = 0) (hD : ∀ c, bd (D c) = D (bd c)) (n : ℕ) :
    ∀ c ∈ Finsupp.supported R R {l : List X | l.length = n + 1},
      bd (fill D v (n + 1) c) = D c - fill D v n (bd c) := by
  -- it is enough that the chain under the cone is a cycle
  have step : ∀ (n : ℕ) (x : X) (l : List X),
      bd (D (simplex (x :: l)) - fill D v n (bd (simplex (x :: l)))) = 0 →
        bd (fill D v (n + 1) (simplex (x :: l)))
          = D (simplex (x :: l)) - fill D v n (bd (simplex (x :: l))) := by
    intro n x l h
    rw [fill_cons, bd_cone, h, map_zero, sub_zero]
  induction n with
  | zero =>
    refine fun c hc ↦ eq_on (f := bd ∘ₗ fill D v (0 + 1)) (g := D - fill D v 0 ∘ₗ bd)
      (fun l hl ↦ ?_) hc
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    refine step 0 x [] ?_
    rw [fill_zero, sub_zero, hD, bd_cons, bd_nil, map_zero, sub_zero, h0]
  | succ n ih =>
    refine fun c hc ↦ eq_on (f := bd ∘ₗ fill D v (n + 1 + 1)) (g := D - fill D v (n + 1) ∘ₗ bd)
      (fun l hl ↦ ?_) hc
    cases l with
    | nil =>
      exact absurd (show ([] : List X).length = n + 1 + 1 from hl) (Nat.succ_ne_zero _).symm
    | cons x l =>
      refine step (n + 1) x l ?_
      have hmem : bd (simplex (x :: l) : Chain R X)
          ∈ Finsupp.supported R R {l : List X | l.length = n + 1} := by
        refine supported_le ?_
          (bd_simplex_mem (A := Set.univ) (x :: l) (n + 1) ⟨hl, fun _ _ ↦ Set.mem_univ _⟩)
        exact fun _ h ↦ h.1
      rw [map_sub, hD, ih _ hmem, bd_bd, map_zero, sub_zero, sub_self]

theorem fill_mem {S : Set X → Set Y} (hS : Monotone S) (hv : ∀ A : Set X, ∀ x ∈ A, v x ∈ S A)
    (hDS : ∀ l : List X, D (simplex l) ∈ Finsupp.supported R R (within l.length (S (pts l))))
    (n : ℕ) : ∀ (A : Set X), ∀ c ∈ Finsupp.supported R R (within n A),
      fill D v n c ∈ Finsupp.supported R R (within (n + 1) (S A)) := by
  induction n with
  | zero =>
    intro A c _
    rw [fill_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro A c hc
    refine map_mem (fun l hl ↦ ?_) hc
    cases l with
    | nil => exact absurd hl.1 (Nat.succ_ne_zero _).symm
    | cons x l =>
      rw [fill_cons]
      refine cone_mem (hv A x (hl.2 x List.mem_cons_self))
        (Submodule.sub_mem _ ?_ (ih A _ (bd_simplex_mem _ n hl)))
      have h := hDS (x :: l)
      rw [hl.1] at h
      exact supported_le (within_mono _ (hS fun y hy ↦ hl.2 y hy)) h

end Fill

/-! ## 4. The Rips complex -/

section Rips

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w} [PseudoMetricSpace X]
  [PseudoMetricSpace Y]

theorem mem_rips_of_within {s : ℝ} {n : ℕ} {A : Set X} (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ s)
    {c : Chain R X} (hc : c ∈ Finsupp.supported R R (within n A)) : c ∈ rips R X s n := by
  refine (supported_le ?_ : Finsupp.supported R R (within n A) ≤ rips R X s n) hc
  exact fun _ hl ↦ ⟨hl.1, fun x hx y hy ↦ hA x (hl.2 x hx) y (hl.2 y hy)⟩

theorem rips_mono {s t : ℝ} (h : s ≤ t) (n : ℕ) : rips R X s n ≤ rips R X t n := by
  refine supported_le ?_
  exact fun _ hl ↦ ⟨hl.1, fun x hx y hy ↦ (hl.2 x hx y hy).trans h⟩

theorem mem_cycles {s : ℝ} {k : ℕ} {z : Chain R X} :
    z ∈ cycles R X s k ↔ z ∈ rips R X s (k + 1) ∧ bd z = 0 :=
  Submodule.mem_inf.trans (and_congr Iff.rfl LinearMap.mem_ker)

theorem mem_bounds {s : ℝ} {k : ℕ} {z : Chain R X} :
    z ∈ bounds R X s k ↔ ∃ b ∈ rips R X s (k + 2), bd b = z :=
  Submodule.mem_map

theorem mem_rips {s : ℝ} {k : ℕ} {z : Chain R X} (hz : z ∈ cycles R X s k) :
    z ∈ rips R X s (k + 1) :=
  (mem_cycles.1 hz).1

theorem bd_eq_zero {s : ℝ} {k : ℕ} {z : Chain R X} (hz : z ∈ cycles R X s k) : bd z = 0 :=
  (mem_cycles.1 hz).2

theorem cycles_mono {s t : ℝ} (h : s ≤ t) (k : ℕ) : cycles R X s k ≤ cycles R X t k :=
  fun _ hc ↦ mem_cycles.2 ⟨rips_mono h _ (mem_rips hc), bd_eq_zero hc⟩

theorem bounds_mono {s t : ℝ} (h : s ≤ t) (k : ℕ) : bounds R X s k ≤ bounds R X t k :=
  Submodule.map_mono (rips_mono h _)

theorem bd_mem_rips {s : ℝ} {n : ℕ} {c : Chain R X} (hc : c ∈ rips R X s (n + 1)) :
    bd c ∈ rips R X s n :=
  map_mem (fun l hl ↦ mem_rips_of_within (A := pts l) hl.2
    (bd_simplex_mem l n ⟨hl.1, fun _ h ↦ h⟩)) hc

theorem bounds_le_cycles (s : ℝ) (k : ℕ) : bounds R X s k ≤ cycles R X s k := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_bounds.1 hz
  exact mem_cycles.2 ⟨bd_mem_rips hc, bd_bd c⟩

/-- **Acyclic models.** -/
theorem chainMap_mem_bounds {D : Chain R X →ₗ[R] Chain R Y} (h0 : D (simplex []) = 0)
    (hD : ∀ c, bd (D c) = D (bd c)) {S : Set X → Set Y} (hS : Monotone S) (v : X → Y)
    (hv : ∀ A : Set X, ∀ x ∈ A, v x ∈ S A)
    (hDS : ∀ l : List X, D (simplex l) ∈ Finsupp.supported R R (within l.length (S (pts l))))
    {s t : ℝ} (hst : ∀ A : Set X, (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ s) →
      ∀ x ∈ S A, ∀ y ∈ S A, dist x y ≤ t)
    {k : ℕ} {z : Chain R X} (hz : z ∈ cycles R X s k) : D z ∈ bounds R Y t k := by
  refine mem_bounds.2 ⟨fill D v (k + 1) z, ?_, ?_⟩
  · refine map_mem (fun l hl ↦ ?_) (mem_rips hz)
    exact mem_rips_of_within (hst (pts l) hl.2)
      (fill_mem hS hv hDS (k + 1) _ _ (simplex_mem ⟨hl.1, fun _ h ↦ h⟩))
  · have hc : z ∈ Finsupp.supported R R {l : List X | l.length = k + 1} := by
      refine supported_le ?_ (mem_rips hz)
      exact fun _ hl ↦ hl.1
    rw [bd_fill h0 hD k z hc, bd_eq_zero hz, map_zero, sub_zero]

/-- A cycle whose points lie in a small set is a boundary. -/
theorem mem_bounds_of_verts {s t : ℝ} {k : ℕ} {z : Chain R X} (hz : z ∈ cycles R X s k) {v : X}
    (hv : v ∈ verts z) (h : ∀ x ∈ verts z, ∀ y ∈ verts z, dist x y ≤ t) : z ∈ bounds R X t k := by
  have h₁ := (Finsupp.mem_supported R z).1 (mem_rips hz)
  have hc : z ∈ Finsupp.supported R R (within (k + 1) (verts z)) :=
    (Finsupp.mem_supported R z).2 fun l hl ↦ ⟨(h₁ hl).1, fun x hx ↦ ⟨l, hl, hx⟩⟩
  refine mem_bounds.2 ⟨cone v z, mem_rips_of_within h (cone_mem hv hc), ?_⟩
  rw [bd_cone, bd_eq_zero hz, map_zero, sub_zero]

end Rips

/-! ## 5. Images of chains -/

section Push

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w} {Z : Type*}

/-- The map on chains that is given by a map on points. -/
def push (f : X → Y) : Chain R X →ₗ[R] Chain R Y := Finsupp.lmapDomain R R (List.map f)

theorem push_simplex (f : X → Y) (l : List X) :
    push f (simplex l : Chain R X) = simplex (l.map f) := by
  unfold push simplex
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem push_cone (f : X → Y) (x : X) (c : Chain R X) :
    push f (cone x c) = cone (f x) (push f c) := by
  have h : (push f ∘ₗ cone x : Chain R X →ₗ[R] Chain R Y) = cone (f x) ∘ₗ push f :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_simplex, push_simplex, push_simplex,
        cone_simplex, List.map_cons]
  exact LinearMap.congr_fun h c

theorem bd_push (f : X → Y) (c : Chain R X) : bd (push f c) = push f (bd c) := by
  have h : (bd ∘ₗ push f : Chain R X →ₗ[R] Chain R Y) = push f ∘ₗ bd := chain_hom_ext fun l ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    induction l with
    | nil => rw [push_simplex, List.map_nil, bd_nil, bd_nil, map_zero]
    | cons x l ih =>
      rw [push_simplex, List.map_cons, bd_cons, bd_cons, map_sub, push_cone, ← ih, push_simplex]
  exact LinearMap.congr_fun h c

theorem push_push (g : Y → Z) (f : X → Y) (c : Chain R X) :
    push g (push f c) = push (g ∘ f) c := by
  have h : (push g ∘ₗ push f : Chain R X →ₗ[R] Chain R Z) = push (g ∘ f) :=
    chain_hom_ext fun l ↦ by
      rw [LinearMap.comp_apply, push_simplex, push_simplex, push_simplex, List.map_map]
  exact LinearMap.congr_fun h c

theorem push_id (c : Chain R X) : push id c = c := by
  have h : (push id : Chain R X →ₗ[R] Chain R X) = LinearMap.id := chain_hom_ext fun l ↦ by
    rw [push_simplex, List.map_id, LinearMap.id_apply]
  exact LinearMap.congr_fun h c

theorem verts_push (f : X → Y) (c : Chain R X) : verts (push f c) ⊆ f '' verts c := by
  classical
  rintro y ⟨l, hl, hy⟩
  have h : l ∈ (Finsupp.mapDomain (List.map f) c).support := hl
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨x, ⟨l', hl', hx⟩, rfl⟩

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem push_mem_rips {f : X → Y} {L : ℝ} (hL : 0 ≤ L) (hf : LipBy L f) {s : ℝ} {n : ℕ}
    {c : Chain R X} (hc : c ∈ rips R X s n) : push f c ∈ rips R Y (L * s + L) n := by
  refine map_mem (fun l hl ↦ ?_) hc
  rw [push_simplex]
  refine simplex_mem ⟨by rw [List.length_map, hl.1], fun x hx y hy ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  have h := mul_le_mul_of_nonneg_left (hl.2 x' hx' y' hy') hL
  exact (hf x' y').trans (by linarith)

theorem push_mem_cycles {f : X → Y} {L : ℝ} (hL : 0 ≤ L) (hf : LipBy L f) {s : ℝ} {k : ℕ}
    {c : Chain R X} (hc : c ∈ cycles R X s k) : push f c ∈ cycles R Y (L * s + L) k := by
  refine mem_cycles.2 ⟨push_mem_rips hL hf (mem_rips hc), ?_⟩
  rw [bd_push, bd_eq_zero hc, map_zero]

theorem push_mem_bounds {f : X → Y} {L : ℝ} (hL : 0 ≤ L) (hf : LipBy L f) {s : ℝ} {k : ℕ}
    {c : Chain R X} (hc : c ∈ bounds R X s k) : push f c ∈ bounds R Y (L * s + L) k := by
  obtain ⟨b, hb, rfl⟩ := mem_bounds.1 hc
  exact mem_bounds.2 ⟨push f b, push_mem_rips hL hf hb, bd_push f b⟩

/-- **Close maps take a cycle to homologous cycles.** -/
theorem push_sub_push_mem_bounds {f g : X → Y} {L C : ℝ} (hL : 0 ≤ L) (hf : LipBy L f)
    (hfg : ∀ x, dist (f x) (g x) ≤ C) {s : ℝ} {k : ℕ} {z : Chain R X}
    (hz : z ∈ cycles R X s k) : push f z - push g z ∈ bounds R Y (L * s + L + 2 * C) k := by
  refine chainMap_mem_bounds (D := push f - push g) (S := fun A ↦ f '' A ∪ g '' A) ?_ ?_ ?_ f ?_ ?_
    ?_ hz
  · rw [LinearMap.sub_apply, push_simplex, push_simplex, List.map_nil, List.map_nil, sub_self]
  · intro c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, bd_push, bd_push]
  · exact fun A B h ↦ Set.union_subset_union (Set.image_mono h) (Set.image_mono h)
  · exact fun A x hx ↦ Or.inl ⟨x, hx, rfl⟩
  · intro l
    rw [LinearMap.sub_apply, push_simplex, push_simplex]
    refine Submodule.sub_mem _ (simplex_mem ⟨List.length_map _, fun y hy ↦ ?_⟩)
      (simplex_mem ⟨List.length_map _, fun y hy ↦ ?_⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Or.inr ⟨x, hx, rfl⟩
  · intro A hA
    -- every point of the union is within `C` of the image under `f`
    have key : ∀ y ∈ f '' A ∪ g '' A, ∃ x ∈ A, dist (f x) y ≤ C := by
      rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, hx, (dist_self (f x)).le.trans (dist_nonneg.trans (hfg x))⟩
      · exact ⟨x, hx, hfg x⟩
    intro y hy y' hy'
    obtain ⟨x, hx, h₁⟩ := key y hy
    obtain ⟨x', hx', h₂⟩ := key y' hy'
    have h₃ := mul_le_mul_of_nonneg_left (hA x hx x' hx') hL
    have h₄ := hf x x'
    have h₅ := dist_triangle4 y (f x) (f x') y'
    rw [dist_comm y (f x)] at h₅
    linarith

end Push

end

end GroupApproximation.PrimeGroups

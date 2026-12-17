import GroupApproximation.PrimeGroups.Product

/-!
# One person decides, and Euclid's lemma

Let the holes of `G` have addresses.

* `connBy_of_acyclic`, `unbounded_of_hasAddresses`: `G` is coarsely connected and unbounded.
* `main_lemma`: let `F : X₁ × X₂ → G` be coarsely Lipschitz, and let `F (u₁ x, u₂ x)` be near `x`
  for all `x`.  Then for each `g` one of the two arguments decides near `g`: either the value is
  near `g` whenever the first argument is `u₁ g`, or it is near `g` whenever the second one is
  `u₂ g`.  The bound depends only on `G` and the constants.
* `euclidsLemma`, `onePersonDecides`.

The idea: a cycle `z` near `g` that is seen by a counter at the address `g` is homologous to the sum
of its images when only the first and only the second argument moves around it.  So the counter sees
one of the two images, and it goes on seeing it while the argument that rests is moved to any place,
because a small move does not change the homology class.  A cycle that is seen is near `g`.

No human expert has reviewed this.
-/

universe u v w w'

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. Coarse maps -/

section Maps

variable {X : Type*} {Y : Type*} {Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z]

theorem LipBy.mono {L M : ℝ} (h : L ≤ M) {f : X → Y} (hf : LipBy L f) : LipBy M f := by
  intro x y
  have h₁ := mul_le_mul_of_nonneg_right h (dist_nonneg (x := x) (y := y))
  have h₂ := hf x y
  linarith

theorem LipBy.comp {L M : ℝ} (hL : 0 ≤ L) {f : Y → Z} {g : X → Y} (hf : LipBy L f)
    (hg : LipBy M g) : LipBy (L * M + L) (f ∘ g) := by
  intro x y
  have h₁ := mul_le_mul_of_nonneg_left (hg x y) hL
  have h₂ := mul_nonneg hL (dist_nonneg (x := x) (y := y))
  have h₃ : dist ((f ∘ g) x) ((f ∘ g) y) ≤ L * dist (g x) (g y) + L := hf (g x) (g y)
  linarith

theorem LipBy.prodMk {L : ℝ} {f : X → Y} {g : X → Z} (hf : LipBy L f) (hg : LipBy L g) :
    LipBy L fun x ↦ (f x, g x) := by
  intro x y
  rw [Prod.dist_eq]
  exact max_le (hf x y) (hg x y)

theorem lipBy_const {L : ℝ} (hL : 0 ≤ L) (y : Y) : LipBy L fun _ : X ↦ y := by
  intro x x'
  rw [dist_self]
  exact add_nonneg (mul_nonneg hL dist_nonneg) hL

theorem lipBy_of_dist_le {L : ℝ} (hL : 1 ≤ L) {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    LipBy L f := by
  intro x y
  have h₁ := mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := y))
  have h₂ := h x y
  linarith

theorem LipBy.fst {L : ℝ} {f : X → Y × Z} (hf : LipBy L f) :
    LipBy L fun x ↦ (f x).1 := by
  intro x y
  have h := hf x y
  rw [Prod.dist_eq] at h
  exact (le_max_left _ _).trans h

theorem LipBy.snd {L : ℝ} {f : X → Y × Z} (hf : LipBy L f) :
    LipBy L fun x ↦ (f x).2 := by
  intro x y
  have h := hf x y
  rw [Prod.dist_eq] at h
  exact (le_max_right _ _).trans h

variable (X) in
/-- Any two points are joined by steps of length at most `c`. -/
def ConnBy (c : ℝ) : Prop := ∀ x y : X, Relation.ReflTransGen (fun a b ↦ dist a b ≤ c) x y

theorem ConnBy.mono {c c' : ℝ} (h : c ≤ c') (hX : ConnBy X c) : ConnBy X c' := by
  intro x y
  induction hX x y with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h₁ ih => exact ih.tail (h₁.trans h)

/-- A function that does not change along small steps is constant. -/
theorem ConnBy.eq_of_step {c : ℝ} (hX : ConnBy X c) {β : Type*} {f : X → β}
    (h : ∀ x y, dist x y ≤ c → f x = f y) (x y : X) : f x = f y := by
  induction hX x y with
  | refl => rfl
  | tail _ h₁ ih => exact ih.trans (h _ _ h₁)

theorem connBy_pi {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ i, PseudoMetricSpace (P i)] {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ConnBy (P i) c) : ConnBy (∀ i, P i) c := by
  classical
  have key : ∀ (S : Finset ι) (p q : ∀ i, P i), (∀ i ∉ S, p i = q i) →
      Relation.ReflTransGen (fun a b ↦ dist a b ≤ c) p q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro p q hpq
      rw [funext fun i ↦ hpq i (Finset.notMem_empty i)]
    | insert i S _ ih =>
      intro p q hpq
      -- first change the coordinate `i`
      have h₁ : ∀ a : P i, Relation.ReflTransGen (fun a b ↦ dist a b ≤ c) p
          (Function.update p i a) := by
        intro a
        induction h i (p i) a with
        | refl => rw [Function.update_eq_self]
        | tail _ hab ih' =>
          refine ih'.tail ((dist_pi_le_iff hc).2 fun j ↦ ?_)
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, Function.update_self]
            exact hab
          · rw [Function.update_of_ne hj, Function.update_of_ne hj, dist_self]
            exact hc
      refine (h₁ (q i)).trans (ih _ _ fun j hj ↦ ?_)
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hpq j fun hj' ↦ (Finset.mem_insert.1 hj').elim hji hj
  exact fun p q ↦ key Finset.univ p q fun i hi ↦ absurd (Finset.mem_univ i) hi

/-- In an unbounded family of points there is a point that is far from two given points. -/
theorem exists_far {ι : Type*} {Φ : ι → X} (h : ∀ C : ℝ, ∃ a b, C < dist (Φ a) (Φ b)) (C : ℝ)
    (a b : ι) : ∃ q, C < dist (Φ q) (Φ a) ∧ C < dist (Φ q) (Φ b) := by
  by_contra hq
  have hq' : ∀ q, dist (Φ q) (Φ a) ≤ C ∨ dist (Φ q) (Φ b) ≤ C := by
    intro q
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    exact hq ⟨q, hn⟩
  obtain ⟨x, y, hxy⟩ := h (2 * C + dist (Φ a) (Φ b))
  have h₀ := dist_nonneg (x := Φ a) (y := Φ b)
  have h₁ := dist_triangle_right (Φ x) (Φ y) (Φ a)
  have h₂ := dist_triangle_right (Φ x) (Φ y) (Φ b)
  have h₃ := dist_triangle4 (Φ x) (Φ a) (Φ b) (Φ y)
  have h₄ := dist_triangle4 (Φ x) (Φ b) (Φ a) (Φ y)
  rw [dist_comm (Φ b) (Φ y)] at h₃
  rw [dist_comm (Φ b) (Φ a), dist_comm (Φ a) (Φ y)] at h₄
  rcases hq' x with hx | hx <;> rcases hq' y with hy | hy <;> linarith

/-- If at each place one of two alternatives holds, and different alternatives hold only at places
near each other, then one of them holds everywhere. -/
theorem all_or_all {ι : Type*} {Φ : ι → X} (h : ∀ C : ℝ, ∃ a b, C < dist (Φ a) (Φ b)) {C : ℝ}
    {A B : ι → Prop} (hAB : ∀ a, A a ∨ B a) (hd : ∀ a b, A a → B b → dist (Φ a) (Φ b) ≤ C) :
    (∀ a, A a) ∨ ∀ a, B a := by
  by_cases hA : ∀ a, A a
  · exact Or.inl hA
  · obtain ⟨a₁, ha₁⟩ := not_forall.1 hA
    have hb₁ := (hAB a₁).resolve_left ha₁
    refine Or.inr fun a ↦ (hAB a).resolve_left fun ha ↦ ?_
    obtain ⟨q, hq₁, hq₂⟩ := exists_far h C a a₁
    rcases hAB q with hq | hq
    · exact absurd (hd q a₁ hq hb₁) (not_le.2 hq₂)
    · have := hd a q ha hq
      rw [dist_comm] at this
      exact absurd this (not_le.2 hq₁)

end Maps

/-! ## 2. Spaces whose holes have addresses -/

section Spaces

variable {R : Type u} [CommRing R] {G : Type v} [PseudoMetricSpace G]

theorem nontrivial_of_hasAddresses {k : ℕ} (hG : HasAddresses R G k) : Nontrivial R := by
  obtain ⟨_, ⟨g⟩, _, s₀, hs₀⟩ := hG
  obtain ⟨ρ, D, h⟩ := hs₀ s₀ le_rfl
  obtain ⟨A, _, φ, z, _, _, _, hne⟩ := h g
  by_contra hR
  have hR' : Subsingleton R := not_nontrivial_iff_subsingleton.1 hR
  have hz : z = 0 := Subtype.ext (Finsupp.ext fun _ ↦ Subsingleton.elim _ _)
  exact hne (by rw [hz, map_zero])

/-- If cycles of dimension `0` can be filled, then the space is coarsely connected. -/
theorem connBy_of_acyclic [Nontrivial R] {k : ℕ} (hk1 : 1 ≤ k) (hk : CoarselyAcyclic R G k) :
    ∃ c, 0 ≤ c ∧ ConnBy G c := by
  classical
  obtain ⟨t, ht⟩ := hk 0
  refine ⟨max t 0, le_max_right _ _, fun x y ↦ ?_⟩
  -- the number of the points that can be reached from `x`
  let r : G → G → Prop := fun a b ↦ dist a b ≤ max t 0
  let χ : Chain R G →ₗ[R] R := Finsupp.linearCombination R fun l ↦
    if ∃ p ∈ l, Relation.ReflTransGen r x p then 1 else 0
  have hχ : ∀ p, χ (simplex [p]) = if Relation.ReflTransGen r x p then 1 else 0 := by
    intro p
    have h : χ (simplex [p]) = if ∃ q ∈ [p], Relation.ReflTransGen r x q then 1 else 0 :=
      linearCombination_simplex _ _
    rw [h]
    refine if_congr ⟨?_, fun hp ↦ ⟨p, List.mem_cons_self, hp⟩⟩ rfl rfl
    rintro ⟨q, hq, hq'⟩
    rwa [List.mem_singleton.1 hq] at hq'
  have hpt : ∀ p : G, (simplex [p] : Chain R G) ∈ rips R G 0 1 := fun p ↦
    simplex_mem_rips rfl fun a ha b hb ↦ by
      rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb, dist_self]
  have hbd : ∀ p : G, bd (simplex [p] : Chain R G) = simplex [] := fun p ↦ by
    rw [bd_cons, bd_nil, map_zero, sub_zero]
  have hz : (simplex [x] - simplex [y] : Chain R G) ∈ cycles R G 0 0 := by
    refine mem_cycles.2 ⟨Submodule.sub_mem _ (hpt x) (hpt y), ?_⟩
    rw [map_sub, hbd, hbd, sub_self]
  obtain ⟨b, hb, e⟩ := mem_bounds.1 (ht 0 hk1 hz)
  have h0 : χ (bd b) = 0 := by
    refine eq_of_rips (f := (χ ∘ₗ bd : Chain R G →ₗ[R] R)) (g := (0 : Chain R G →ₗ[R] R))
      (fun l hl hls ↦ ?_) hb
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hl
    have hpq : dist p q ≤ max t 0 :=
      (hls p List.mem_cons_self q (List.mem_cons_of_mem _ List.mem_cons_self)).trans
        (le_max_left _ _)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, bd_cons, hbd, cone_simplex, map_sub, hχ, hχ,
      sub_eq_zero]
    refine if_congr ⟨fun h ↦ h.tail ?_, fun h ↦ h.tail hpq⟩ rfl rfl
    change dist q p ≤ max t 0
    rwa [dist_comm]
  rw [e, map_sub, hχ, hχ, if_pos Relation.ReflTransGen.refl, sub_eq_zero] at h0
  by_contra hy
  rw [if_neg hy] at h0
  exact one_ne_zero h0

theorem unbounded_of_hasAddresses {k : ℕ} (hG : HasAddresses R G k) :
    ∀ C : ℝ, ∃ x y : G, C < dist x y := by
  obtain ⟨_, ⟨g⟩, _, s₀, hs₀⟩ := hG
  intro C
  by_contra hC
  have hC' : ∀ x y : G, dist x y ≤ C := by
    intro x y
    by_contra hxy
    exact hC ⟨x, y, not_le.1 hxy⟩
  obtain ⟨ρ, D, h⟩ := hs₀ (max s₀ C) (le_max_left _ _)
  obtain ⟨A, _, φ, z, hφ, _, _, hne⟩ := h g
  by_cases hz : (z : Chain R G) = 0
  · have hz' : z = 0 := Subtype.ext hz
    exact hne (by rw [hz', map_zero])
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hz
    have hlen : l.length = k + 1 := ((Finsupp.mem_supported R _).1 (mem_rips z.2) hl).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
    exact hne (hφ.boundary z (mem_bounds_of_verts z.2 (v := x) ⟨l, hl, hx⟩ fun a _ b _ ↦
      (hC' a b).trans (le_max_right _ _)))

/-! ## 3. The main lemma -/

/-- Maps that are joined by small steps take a cycle to homologous cycles, at a fixed scale. -/
theorem path_homologous {Y : Type w} [PseudoMetricSpace Y] {c M C : ℝ} (hY : ConnBy Y c)
    (hM : 0 ≤ M) {V : Y → G → G} (hV : ∀ p, LipBy M (V p))
    (hc : ∀ p p', dist p p' ≤ c → ∀ x, dist (V p x) (V p' x) ≤ C) {s : ℝ} {k : ℕ}
    {z : Chain R G} (hz : z ∈ cycles R G s k) (p p' : Y) :
    push (V p) z - push (V p') z ∈ bounds R G (M * s + M + 2 * C) k := by
  induction hY p p' with
  | refl =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | tail _ h ih =>
    have h' := Submodule.add_mem _ ih (push_sub_push_mem_bounds hM (hV _) (hc _ _ h) hz)
    rwa [sub_add_sub_cancel] at h'

/-- If an address near `g` sees the image under `V` of a cycle near `g`, then `V g` is near `g`. -/
theorem near_of_seen {k : ℕ} {s ρ M : ℝ} {A : Type*} [AddCommGroup A] {φ : cycles R G s k →+ A}
    {g : G} {E : ℝ → ℝ} (hφ : IsAddress φ g E) (hM : 0 ≤ M) {z : Chain R G}
    (hρ : ∀ x ∈ verts z, dist x g ≤ ρ) {V : G → G} (hV : LipBy M V)
    (hw : push V z ∈ cycles R G s k) (hne : φ ⟨push V z, hw⟩ ≠ 0) :
    dist (V g) g ≤ M * ρ + M + E (M * (2 * ρ) + M) := by
  by_contra hD
  rw [not_le] at hD
  refine hne (hφ.elsewhere (M * (2 * ρ) + M) _ ?_ ?_)
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := verts_push V _ hx
    obtain ⟨y', hy', rfl⟩ := verts_push V _ hy
    have a₁ : dist x' y' ≤ 2 * ρ := by
      have a₂ := dist_triangle_right x' y' g
      have a₃ := hρ x' hx'
      have a₄ := hρ y' hy'
      linarith
    have a₅ := mul_le_mul_of_nonneg_left a₁ hM
    have a₆ := hV x' y'
    linarith
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := verts_push V _ hx
    have a₁ := mul_le_mul_of_nonneg_left (hρ x' hx') hM
    have a₂ := hV x' g
    have a₃ := dist_triangle_left (V g) g (V x')
    linarith

/-- An address takes the same value on homologous cycles. -/
theorem address_eq {k : ℕ} {s : ℝ} {A : Type*} [AddCommGroup A] {φ : cycles R G s k →+ A} {g : G}
    {E : ℝ → ℝ} (hφ : IsAddress φ g E) (z z₁ : cycles R G s k)
    (h : (z : Chain R G) - (z₁ : Chain R G) ∈ bounds R G s k) : φ z = φ z₁ := by
  have h' : φ (z - z₁) = 0 := hφ.boundary (z - z₁) h
  have e : φ (z - z₁) = φ z - φ z₁ := AddMonoidHom.map_sub φ z z₁
  rw [e] at h'
  exact sub_eq_zero.1 h'

/-- An address is additive on a cycle that is homologous to a sum of two. -/
theorem address_add {k : ℕ} {s : ℝ} {A : Type*} [AddCommGroup A] {φ : cycles R G s k →+ A} {g : G}
    {E : ℝ → ℝ} (hφ : IsAddress φ g E) (z z₁ z₂ : cycles R G s k)
    (h : (z : Chain R G) - (z₁ : Chain R G) - (z₂ : Chain R G) ∈ bounds R G s k) :
    φ z = φ z₁ + φ z₂ := by
  have h' : φ (z - z₁ - z₂) = 0 := hφ.boundary (z - z₁ - z₂) h
  have e₁ : φ (z - z₁ - z₂) = φ (z - z₁) - φ z₂ := AddMonoidHom.map_sub φ (z - z₁) z₂
  have e₂ : φ (z - z₁) = φ z - φ z₁ := AddMonoidHom.map_sub φ z z₁
  rw [e₁, e₂, sub_sub] at h'
  exact sub_eq_zero.1 h'

section TwoArguments

variable {X₁ : Type w} {X₂ : Type w'} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] {L : ℝ}
  {u₁ : G → X₁} {u₂ : G → X₂} {F : X₁ × X₂ → G}

theorem lipBy_left (hL : 0 ≤ L) (hF : LipBy L F) (hu₁ : LipBy L u₁) (p : X₂) :
    LipBy (L * L + L) fun x ↦ F (u₁ x, p) :=
  LipBy.comp (g := fun x ↦ (u₁ x, p)) hL hF (hu₁.prodMk (lipBy_const hL p))

theorem lipBy_right (hL : 0 ≤ L) (hF : LipBy L F) (hu₂ : LipBy L u₂) (p : X₁) :
    LipBy (L * L + L) fun x ↦ F (p, u₂ x) :=
  LipBy.comp (g := fun x ↦ (p, u₂ x)) hL hF ((lipBy_const hL p).prodMk hu₂)

theorem lipBy_both (hL : 0 ≤ L) (hF : LipBy L F) (hu₁ : LipBy L u₁) (hu₂ : LipBy L u₂) :
    LipBy (L * L + L) fun x ↦ F (u₁ x, u₂ x) :=
  LipBy.comp (g := fun x ↦ (u₁ x, u₂ x)) hL hF (hu₁.prodMk hu₂)

theorem lipBy_pair (hL : 0 ≤ L) (hF : LipBy L F) (hu₁ : LipBy L u₁) (hu₂ : LipBy L u₂) :
    LipBy (L * L + L) fun q : G × G ↦ F (u₁ q.1, u₂ q.2) := by
  refine LipBy.comp (g := fun q : G × G ↦ (u₁ q.1, u₂ q.2)) hL hF fun q q' ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  have a₁ := mul_le_mul_of_nonneg_left (le_max_left (dist q.1 q'.1) (dist q.2 q'.2)) hL
  have a₂ := mul_le_mul_of_nonneg_left (le_max_right (dist q.1 q'.1) (dist q.2 q'.2)) hL
  have a₃ := hu₁ q.1 q'.1
  have a₄ := hu₂ q.2 q'.2
  exact max_le (by linarith) (by linarith)

/-- A small step of the second argument. -/
theorem step_right {c : ℝ} (hL : 0 ≤ L) (hF : LipBy L F) (y : X₁) (p p' : X₂) (hp : dist p p' ≤ c) :
    dist (F (y, p)) (F (y, p')) ≤ L * c + L := by
  have a₁ : dist (y, p) (y, p') ≤ c := by
    rw [Prod.dist_eq]
    exact max_le ((dist_self y).le.trans (dist_nonneg.trans hp)) hp
  have a₂ := mul_le_mul_of_nonneg_left a₁ hL
  have a₃ := hF (y, p) (y, p')
  linarith

/-- A small step of the first argument. -/
theorem step_left {c : ℝ} (hL : 0 ≤ L) (hF : LipBy L F) (y : X₂) (p p' : X₁) (hp : dist p p' ≤ c) :
    dist (F (p, y)) (F (p', y)) ≤ L * c + L := by
  have a₁ : dist (p, y) (p', y) ≤ c := by
    rw [Prod.dist_eq]
    exact max_le hp ((dist_self y).le.trans (dist_nonneg.trans hp))
  have a₂ := mul_le_mul_of_nonneg_left a₁ hL
  have a₃ := hF (p, y) (p', y)
  linarith

/-- **Together is one after the other**, wherever the other argument rests. -/
theorem one_after_the_other {k : ℕ} {c t s₀ s : ℝ} (hL : 0 ≤ L) (h₁ : ConnBy X₁ c)
    (h₂ : ConnBy X₂ c) (hu₁ : LipBy L u₁) (hu₂ : LipBy L u₂) (hF : LipBy L F)
    (hFu : ∀ x, dist (F (u₁ x, u₂ x)) x ≤ L) {g : G} {z : Chain R G} (hz : z ∈ cycles R G s₀ k)
    (ht : push (fun x ↦ (x, x)) z - push (fun x ↦ (g, x)) z - push (fun x ↦ (x, g)) z
      ∈ bounds R (G × G) t k)
    (hs2 : (L * L + L) * t + (L * L + L) ≤ s)
    (hs3 : (L * L + L) * s₀ + (L * L + L) + 2 * L ≤ s)
    (hs4 : (L * L + L) * s₀ + (L * L + L) + 2 * (L * c + L) ≤ s) (p₁ : X₁) (p₂ : X₂) :
    z - push (fun x ↦ F (u₁ x, p₂)) z - push (fun x ↦ F (p₁, u₂ x)) z ∈ bounds R G s k := by
  have hM0 : 0 ≤ L * L + L := add_nonneg (mul_nonneg hL hL) hL
  have b₁ : push (fun x ↦ F (u₁ x, u₂ x)) z - z ∈ bounds R G s k := by
    have h := push_sub_push_mem_bounds (g := id) hM0 (lipBy_both hL hF hu₁ hu₂) hFu hz
    rw [push_id] at h
    exact bounds_mono hs3 k h
  have b₂ : push (fun x ↦ F (u₁ x, u₂ x)) z - push (fun x ↦ F (u₁ g, u₂ x)) z
      - push (fun x ↦ F (u₁ x, u₂ g)) z ∈ bounds R G s k := by
    have h := push_mem_bounds hM0 (lipBy_pair hL hF hu₁ hu₂) ht
    rw [map_sub, map_sub, push_push, push_push, push_push] at h
    exact bounds_mono hs2 k h
  have b₃ : push (fun x ↦ F (u₁ x, u₂ g)) z - push (fun x ↦ F (u₁ x, p₂)) z ∈ bounds R G s k :=
    bounds_mono hs4 k (path_homologous (V := fun p x ↦ F (u₁ x, p)) h₂ hM0
      (lipBy_left hL hF hu₁) (fun p p' hp x ↦ step_right hL hF (u₁ x) p p' hp) hz (u₂ g) p₂)
  have b₄ : push (fun x ↦ F (u₁ g, u₂ x)) z - push (fun x ↦ F (p₁, u₂ x)) z ∈ bounds R G s k :=
    bounds_mono hs4 k (path_homologous (V := fun p x ↦ F (p, u₂ x)) h₁ hM0
      (lipBy_right hL hF hu₂) (fun p p' hp x ↦ step_left hL hF (u₂ x) p p' hp) hz (u₁ g) p₁)
  have h := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ b₂ b₁) b₃) b₄
  have e : ∀ a b₁ b₂ c₁ c₂ : Chain R G,
      a - b₁ - b₂ - (a - z) + (b₂ - c₁) + (b₁ - c₂) = z - c₁ - c₂ := by
    intro a b₁ b₂ c₁ c₂
    abel
  rwa [e] at h

/-- The main lemma at one point `g`, for an address near `g` and a cycle that it sees. -/
theorem main_at_point {k : ℕ} {s₀ s ρ : ℝ} {E : ℝ → ℝ} {g : G} {A : Type*} [AddCommGroup A]
    {φ : cycles R G s k →+ A} (hφ : IsAddress φ g E) {z : cycles R G s k}
    (hz : (z : Chain R G) ∈ cycles R G s₀ k) (hρ : ∀ x ∈ verts (z : Chain R G), dist x g ≤ ρ)
    (hne : φ z ≠ 0) (hL : 0 ≤ L) (hu₁ : LipBy L u₁) (hu₂ : LipBy L u₂) (hF : LipBy L F)
    (hs : (L * L + L) * s₀ + (L * L + L) ≤ s)
    (hsplit : ∀ p₁ p₂, (z : Chain R G) - push (fun x ↦ F (u₁ x, p₂)) (z : Chain R G)
      - push (fun x ↦ F (p₁, u₂ x)) (z : Chain R G) ∈ bounds R G s k) {D : ℝ}
    (hD : (L * L + L) * ρ + (L * L + L) + E ((L * L + L) * (2 * ρ) + (L * L + L)) ≤ D) :
    (∀ p₂, dist (F (u₁ g, p₂)) g ≤ D) ∨ ∀ p₁, dist (F (p₁, u₂ g)) g ≤ D := by
  have hM0 : 0 ≤ L * L + L := add_nonneg (mul_nonneg hL hL) hL
  have hw : ∀ V : G → G, LipBy (L * L + L) V → push V (z : Chain R G) ∈ cycles R G s k :=
    fun V hV ↦ cycles_mono hs k (push_mem_cycles hM0 hV hz)
  -- a cycle that is seen is near `g`
  have near : ∀ (V : G → G) (hV : LipBy (L * L + L) V), φ ⟨push V (z : Chain R G), hw V hV⟩ ≠ 0 →
      dist (V g) g ≤ D := fun V hV hVne ↦ (near_of_seen hφ hM0 hρ hV (hw V hV) hVne).trans hD
  by_cases H : ∀ p₂, φ ⟨push (fun x ↦ F (u₁ x, p₂)) (z : Chain R G),
      hw _ (lipBy_left hL hF hu₁ p₂)⟩ ≠ 0
  · exact Or.inl fun p₂ ↦ near _ (lipBy_left hL hF hu₁ p₂) (H p₂)
  · obtain ⟨p₂, hp₂⟩ := not_forall.1 H
    replace hp₂ := not_ne_iff.1 hp₂
    refine Or.inr fun p₁ ↦ near _ (lipBy_right hL hF hu₂ p₁) fun h0 ↦ hne ?_
    rw [address_add hφ z ⟨_, hw _ (lipBy_left hL hF hu₁ p₂)⟩ ⟨_, hw _ (lipBy_right hL hF hu₂ p₁)⟩
      (hsplit p₁ p₂), hp₂, h0, add_zero]

end TwoArguments

theorem main_lemma {k : ℕ} (hG : HasAddresses R G k) {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    ∃ D : ℝ, ∀ (X₁ : Type w) (X₂ : Type w') [PseudoMetricSpace X₁] [PseudoMetricSpace X₂],
      ConnBy X₁ c → ConnBy X₂ c → ∀ (u₁ : G → X₁) (u₂ : G → X₂) (F : X₁ × X₂ → G),
        LipBy L u₁ → LipBy L u₂ → LipBy L F → (∀ x, dist (F (u₁ x, u₂ x)) x ≤ L) →
          ∀ g, (∀ p₂, dist (F (u₁ g, p₂)) g ≤ D) ∨ ∀ p₁, dist (F (p₁, u₂ g)) g ≤ D := by
  obtain ⟨hk1, _, hk, s₀, hs₀⟩ := hG
  obtain ⟨t, ht⟩ := diag_mem_bounds hk1 hk s₀
  obtain ⟨s, hs⟩ : ∃ s, s = max (max s₀ ((L * L + L) * t + (L * L + L)))
    (max ((L * L + L) * s₀ + (L * L + L) + 2 * L)
      ((L * L + L) * s₀ + (L * L + L) + 2 * (L * c + L))) := ⟨_, rfl⟩
  have hs1 : s₀ ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hs2 : (L * L + L) * t + (L * L + L) ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hs3 : (L * L + L) * s₀ + (L * L + L) + 2 * L ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hs4 : (L * L + L) * s₀ + (L * L + L) + 2 * (L * c + L) ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ, E, hE⟩ := hs₀ s hs1
  refine ⟨(L * L + L) * ρ + (L * L + L) + E ((L * L + L) * (2 * ρ) + (L * L + L)), ?_⟩
  intro X₁ X₂ _ _ h₁ h₂ u₁ u₂ F hu₁ hu₂ hF hFu g
  obtain ⟨A, _, φ, z, hφ, hz, hρ, hne⟩ := hE g
  exact main_at_point hφ hz hρ hne hL hu₁ hu₂ hF (by linarith)
    (one_after_the_other hL h₁ h₂ hu₁ hu₂ hF hFu hz (ht g z hz) hs2 hs3 hs4) le_rfl

/-! ## 4. The two theorems -/

/-- **Euclid's lemma.** -/
theorem euclidsLemma {k : ℕ} (hG : HasAddresses R G k) : EuclidsLemma.{v, w} G := by
  intro Y Z _ _ hYZ
  obtain ⟨i, r, ⟨L₁, hi⟩, ⟨L₂, hr⟩, C, hC⟩ := hYZ
  have := nontrivial_of_hasAddresses hG
  obtain ⟨c, _, hc⟩ := connBy_of_acyclic hG.1 hG.2.2.1
  obtain ⟨g₀⟩ := hG.2.1
  -- one constant for all maps
  obtain ⟨N, hN⟩ : ∃ N, N = max (max L₁ L₂) (max C 1) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hNC : C ≤ N := by
    rw [hN]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hi' : LipBy N i := hi.mono (by
    rw [hN]
    exact (le_max_left _ _).trans (le_max_left _ _))
  have hr' : LipBy N r := hr.mono (by
    rw [hN]
    exact (le_max_right _ _).trans (le_max_left _ _))
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hNN : N ≤ N * N + N := le_add_of_nonneg_left (mul_nonneg hN0 hN0)
  let m : G × G → G := fun q ↦ r ((i q.1).1, (i q.2).2)
  have hm : LipBy (N * N + N) m := by
    refine LipBy.comp (g := fun q : G × G ↦ ((i q.1).1, (i q.2).2)) hN0 hr' fun q q' ↦ ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    have a₁ := mul_le_mul_of_nonneg_left (le_max_left (dist q.1 q'.1) (dist q.2 q'.2)) hN0
    have a₂ := mul_le_mul_of_nonneg_left (le_max_right (dist q.1 q'.1) (dist q.2 q'.2)) hN0
    have a₃ := hi'.fst q.1 q'.1
    have a₄ := hi'.snd q.2 q'.2
    exact max_le (by linarith) (by linarith)
  have hid : LipBy (N * N + N) (id : G → G) :=
    lipBy_of_dist_le (hN1.trans hNN) fun _ _ ↦ le_rfl
  obtain ⟨D, hD⟩ := main_lemma.{u, v, v, v} hG (hN0.trans hNN) c
  have h := hD G G hc hc id id m hid hid hm fun x ↦ (hC x).trans (hNC.trans hNN)
  rcases all_or_all (Φ := (id : G → G)) (C := D + D) (unbounded_of_hasAddresses hG) h
    (fun a b ha hb ↦ (dist_triangle_left a b (m (a, b))).trans (add_le_add (ha b) (hb a)))
    with hA | hB
  · exact Or.inl ⟨fun x ↦ (i x).1, fun y ↦ r (y, (i g₀).2), ⟨N, hi'.fst⟩,
      ⟨N * N + N, LipBy.comp hN0 hr'
        ((lipBy_of_dist_le hN1 fun _ _ ↦ le_rfl : LipBy N fun y : Y ↦ y).prodMk
          (lipBy_const hN0 _))⟩, D, fun x ↦ hA x g₀⟩
  · exact Or.inr ⟨fun x ↦ (i x).2, fun z ↦ r ((i g₀).1, z), ⟨N, hi'.snd⟩,
      ⟨N * N + N, LipBy.comp hN0 hr' ((lipBy_const hN0 _).prodMk
        (lipBy_of_dist_le hN1 fun _ _ ↦ le_rfl : LipBy N fun z : Z ↦ z))⟩, D, fun x ↦ hB x g₀⟩

theorem dist_cons_le {n : ℕ} (a a' : G) (q q' : Fin n → G) :
    dist (Fin.cons a q : Fin (n + 1) → G) (Fin.cons a' q') ≤ max (dist a a') (dist q q') := by
  refine (dist_pi_le_iff (dist_nonneg.trans (le_max_left _ _))).2 fun j ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · rw [Fin.cons_zero, Fin.cons_zero]
    exact le_max_left _ _
  · rw [Fin.cons_succ, Fin.cons_succ]
    exact (dist_le_pi_dist q q' j).trans (le_max_right _ _)

/-- One person decides, with a bound that depends only on the constant of the rule. -/
theorem onePersonDecides_uniform {k : ℕ} (hG : HasAddresses R G k) (n : ℕ) : ∀ L : ℝ, 1 ≤ L →
    ∃ D : ℝ, ∀ m : (Fin n → G) → G, LipBy L m → (∀ x, dist (m fun _ ↦ x) x ≤ L) →
      ∃ i, ∀ x, dist (m x) (x i) ≤ D := by
  have := nontrivial_of_hasAddresses hG
  obtain ⟨c, hc0, hc⟩ := connBy_of_acyclic hG.1 hG.2.2.1
  obtain ⟨g₀⟩ := hG.2.1
  have hG' := unbounded_of_hasAddresses hG
  induction n with
  | zero =>
    refine fun L _ ↦ ⟨0, fun m _ h ↦ ?_⟩
    exfalso
    obtain ⟨x, y, hxy⟩ := hG' (L + L)
    have h₁ := h x
    have h₂ := h y
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ x) fun _ ↦ y] at h₁
    have h₃ := dist_triangle_left x y (m fun _ ↦ y)
    linarith
  | succ n ih =>
    intro L hL1
    have hL0 : 0 ≤ L := zero_le_one.trans hL1
    obtain ⟨D₁, hD₁⟩ := main_lemma.{u, v, v, v} hG hL0 c
    obtain ⟨D₂, hD₂⟩ := ih (max L D₁) (hL1.trans (le_max_left _ _))
    refine ⟨max D₁ D₂, fun m hm hd ↦ ?_⟩
    have hcons : LipBy L fun q : G × (Fin n → G) ↦ m (Fin.cons q.1 q.2) := by
      intro q q'
      have a₁ := mul_le_mul_of_nonneg_left (dist_cons_le q.1 q'.1 q.2 q'.2) hL0
      have a₂ := hm (Fin.cons q.1 q.2) (Fin.cons q'.1 q'.2)
      rw [Prod.dist_eq]
      linarith
    have hdiag : ∀ x : G, (Fin.cons x (fun _ ↦ x) : Fin (n + 1) → G) = fun _ ↦ x := by
      intro x
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
    have h := hD₁ G (Fin n → G) hc (connBy_pi hc0 fun _ ↦ hc) id (fun x _ ↦ x)
      (fun q ↦ m (Fin.cons q.1 q.2)) (lipBy_of_dist_le hL1 fun _ _ ↦ le_rfl)
      (lipBy_of_dist_le hL1 fun x y ↦ dist_pi_const_le x y) hcons fun x ↦ by
        change dist (m (Fin.cons x fun _ ↦ x)) x ≤ L
        rw [hdiag]
        exact hd x
    rcases all_or_all (Φ := (id : G → G)) (C := D₁ + D₁) hG' h (fun a b ha hb ↦
      (dist_triangle_left a b (m (Fin.cons a fun _ ↦ b))).trans
        (add_le_add (ha fun _ ↦ b) (hb a))) with hA | hB
    · -- the first person decides
      refine ⟨0, fun x ↦ ?_⟩
      have h' : dist (m (Fin.cons (x 0) (Fin.tail x))) (x 0) ≤ D₁ := hA (x 0) (Fin.tail x)
      rw [Fin.cons_self_tail] at h'
      exact h'.trans (le_max_left _ _)
    · -- the others decide; for each place `a` of the first person it is one of them
      have hfix : ∀ a : G, ∃ i, ∀ q : Fin n → G, dist (m (Fin.cons a q)) (q i) ≤ D₂ := by
        refine fun a ↦ hD₂ (fun q ↦ m (Fin.cons a q)) (LipBy.mono (le_max_left _ _) ?_)
          fun x ↦ (hB x a).trans (le_max_right _ _)
        intro q q'
        have a₁ := hcons (a, q) (a, q')
        rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at a₁
      choose i hi using hfix
      -- it is always the same one
      have hconst : ∀ a a', i a = i a' := by
        refine hc.eq_of_step fun a a' haa ↦ ?_
        by_contra hne
        obtain ⟨x, y, hxy⟩ := hG' (D₂ + (L * c + L) + D₂)
        have a₁ := hi a (Function.update (fun _ ↦ y) (i a) x)
        have a₂ := hi a' (Function.update (fun _ ↦ y) (i a) x)
        rw [Function.update_self] at a₁
        rw [Function.update_of_ne (Ne.symm hne)] at a₂
        have a₃ := hcons (a, Function.update (fun _ ↦ y) (i a) x)
          (a', Function.update (fun _ ↦ y) (i a) x)
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at a₃
        have a₄ := mul_le_mul_of_nonneg_left haa hL0
        have a₅ := dist_triangle4 x (m (Fin.cons a (Function.update (fun _ ↦ y) (i a) x)))
          (m (Fin.cons a' (Function.update (fun _ ↦ y) (i a) x))) y
        rw [dist_comm x (m _)] at a₅
        change dist (m (Fin.cons a (Function.update (fun _ ↦ y) (i a) x)))
          (m (Fin.cons a' (Function.update (fun _ ↦ y) (i a) x))) ≤ L * dist a a' + L at a₃
        linarith
      refine ⟨(i g₀).succ, fun x ↦ ?_⟩
      have h' := hi (x 0) (Fin.tail x)
      rw [Fin.cons_self_tail, hconst (x 0) g₀] at h'
      exact h'.trans (le_max_right _ _)

/-- **One person decides.** -/
theorem onePersonDecides {k : ℕ} (hG : HasAddresses R G k) : OnePersonDecides G := by
  intro n m ⟨L, hL⟩ ⟨C, hC⟩
  obtain ⟨D, hD⟩ := onePersonDecides_uniform hG n (max (max L C) 1) (le_max_right _ _)
  obtain ⟨i, hi⟩ := hD m (hL.mono ((le_max_left _ _).trans (le_max_left _ _))) fun x ↦
    (hC x).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨i, D, hi⟩

end Spaces

end

end GroupApproximation.PrimeGroups

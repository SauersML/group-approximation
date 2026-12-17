import GroupApproximation.PrimeGroups.Cancellation

/-!
# Groups with a left invariant metric

* `hasAddresses_of_group`: for a group with a left invariant metric, it is enough to have an address
  near the point `1`; translations give the addresses near the other points.
* `isOfFinOrder_of_mem_center`: if the holes of such a group have addresses, and if the balls are
  finite, then every element of the centre has finite order.

No human expert has reviewed this.
-/

universe u v

namespace GroupApproximation.PrimeGroups

noncomputable section

section Isometry

variable {R : Type u} [CommRing R] {X : Type v} [PseudoMetricSpace X]

theorem push_mem_rips_of_isometry {f : X → X} (hf : ∀ x y, dist (f x) (f y) = dist x y) {s : ℝ}
    {n : ℕ} {c : Chain R X} (hc : c ∈ rips R X s n) : push f c ∈ rips R X s n := by
  refine mem_of_rips (fun l hl hls ↦ ?_) hc
  rw [push_simplex]
  refine simplex_mem_rips (by rw [List.length_map, hl]) fun x hx y hy ↦ ?_
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  rw [hf]
  exact hls x' hx' y' hy'

theorem push_mem_cycles_of_isometry {f : X → X} (hf : ∀ x y, dist (f x) (f y) = dist x y) {s : ℝ}
    {k : ℕ} {c : Chain R X} (hc : c ∈ cycles R X s k) : push f c ∈ cycles R X s k := by
  refine mem_cycles.2 ⟨push_mem_rips_of_isometry hf (mem_rips hc), ?_⟩
  rw [bd_push, bd_eq_zero hc, map_zero]

theorem push_mem_bounds_of_isometry {f : X → X} (hf : ∀ x y, dist (f x) (f y) = dist x y) {s : ℝ}
    {k : ℕ} {c : Chain R X} (hc : c ∈ bounds R X s k) : push f c ∈ bounds R X s k := by
  obtain ⟨b, hb, rfl⟩ := mem_bounds.1 hc
  exact mem_bounds.2 ⟨push f b, push_mem_rips_of_isometry hf hb, bd_push f b⟩

/-- The points of a chain have bounded distance from a given point. -/
theorem exists_verts_bound (c : Chain R X) (g : X) : ∃ ρ : ℝ, ∀ x ∈ verts c, dist x g ≤ ρ := by
  have hfin : (verts c).Finite := by
    have e : verts c = ⋃ l ∈ c.support, {x | x ∈ l} := by
      ext x
      rw [Set.mem_iUnion₂]
      exact ⟨fun ⟨l, hl, hx⟩ ↦ ⟨l, hl, hx⟩, fun ⟨l, hl, hx⟩ ↦ ⟨l, hl, hx⟩⟩
    rw [e]
    exact c.support.finite_toSet.biUnion fun l _ ↦ l.finite_toSet
  obtain ⟨ρ, hρ⟩ := (hfin.image fun x ↦ dist x g).bddAbove
  exact ⟨ρ, fun x hx ↦ hρ ⟨x, hx, rfl⟩⟩

end Isometry

section Groups

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [PseudoMetricSpace G]
  [IsIsometricSMul G G]

/-- **It is enough to look at the point `1`.** -/
theorem hasAddresses_of_group {k : ℕ} (hG : GroupHasAddresses R G k) : HasAddresses R G k := by
  obtain ⟨hk1, hk, s₀, hs₀⟩ := hG
  refine ⟨hk1, ⟨1⟩, hk, s₀, fun s hs ↦ ?_⟩
  obtain ⟨A, _, φ, D, z, hφ, hz, hne⟩ := hs₀ s hs
  obtain ⟨ρ, hρ⟩ := exists_verts_bound (z : Chain R G) 1
  have hiso : ∀ g x y : G, dist (g * x) (g * y) = dist x y := fun g x y ↦ dist_mul_left g x y
  have hone : ∀ g x : G, dist (g⁻¹ * x) 1 = dist x g := fun g x ↦ by
    rw [← dist_mul_left g (g⁻¹ * x) 1, mul_inv_cancel_left, mul_one]
  -- the translation by `g` on cycles
  let τ : G → (cycles R G s k →ₗ[R] cycles R G s k) := fun g ↦
    (push fun x ↦ g * x).restrict fun _ hc ↦ push_mem_cycles_of_isometry (hiso g) hc
  have hτ : ∀ g w, (τ g w : Chain R G) = push (fun x ↦ g * x) (w : Chain R G) := fun _ _ ↦ rfl
  refine ⟨ρ, D, fun g ↦ ⟨A, inferInstance, φ.comp (τ g⁻¹).toAddMonoidHom, τ g z, ⟨?_, ?_⟩, ?_, ?_,
    ?_⟩⟩
  · exact fun w hw ↦ hφ.boundary (τ g⁻¹ w) (push_mem_bounds_of_isometry (hiso g⁻¹) hw)
  · intro r w hr hw
    refine hφ.elsewhere r (τ g⁻¹ w) ?_ ?_
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
      obtain ⟨y', hy', rfl⟩ := verts_push _ _ hy
      exact (hiso g⁻¹ x' y').le.trans (hr x' hx' y' hy')
    · intro x hx
      obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
      exact (hw x' hx').trans_eq (hone g x').symm
  · exact push_mem_cycles_of_isometry (hiso g) hz
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := verts_push _ _ hx
    have h : dist (g * x') g = dist x' 1 := by
      rw [← dist_mul_left g x' 1, mul_one]
    exact h.le.trans (hρ x' hx')
  · have e : τ g⁻¹ (τ g z) = z := by
      refine Subtype.ext ?_
      rw [hτ, hτ, push_push]
      have e' : (fun x : G ↦ g⁻¹ * x) ∘ (fun x ↦ g * x) = id :=
        funext fun x ↦ inv_mul_cancel_left g x
      rw [e', push_id]
    change φ (τ g⁻¹ (τ g z)) ≠ 0
    rw [e]
    exact hne

theorem connBy_int : ConnBy ℤ 1 := by
  have key : ∀ (n : ℕ) (a : ℤ), Relation.ReflTransGen (fun a b : ℤ ↦ dist a b ≤ 1) a (a + n) ∧
      Relation.ReflTransGen (fun a b : ℤ ↦ dist a b ≤ 1) (a + n) a := by
    intro n a
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      have h : dist (a + n) (a + (n + 1 : ℕ)) ≤ 1 := by
        rw [Int.dist_eq]
        push_cast
        rw [show (a : ℝ) + n - (a + (n + 1)) = -1 by ring, abs_neg, abs_one]
      exact ⟨ih.1.tail h, Relation.ReflTransGen.head (by rwa [dist_comm]) ih.2⟩
  intro a b
  rcases le_total a b with h | h
  · have h' := (key (b - a).toNat a).1
    rwa [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] at h'
  · have h' := (key (a - b).toNat b).2
    rwa [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] at h'

/-- The powers of a central element stay near `1`. -/
theorem exists_bound_of_mem_center {k : ℕ} (hG : HasAddresses R G k) {c : G}
    (hc : c ∈ Subgroup.center G) : ∃ D : ℝ, ∀ n : ℤ, dist (c ^ n) 1 ≤ D := by
  have := nontrivial_of_hasAddresses hG
  obtain ⟨a, _, ha⟩ := connBy_of_acyclic hG.1 hG.2.2.1
  have hcomm : ∀ (n : ℤ) (x : G), x * c ^ n = c ^ n * x := fun n x ↦
    (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hc n) x)
  -- the powers of `c` move every point by a bounded multiple of the exponent
  have hpow : ∀ n : ℤ, dist (1 : G) (c ^ n) ≤ |(n : ℝ)| * dist (1 : G) c := by
    have hnat : ∀ n : ℕ, dist (1 : G) (c ^ n) ≤ n * dist (1 : G) c := by
      intro n
      induction n with
      | zero => rw [pow_zero, dist_self, Nat.cast_zero, zero_mul]
      | succ n ih =>
        have h₁ := dist_triangle (1 : G) (c ^ n) (c ^ (n + 1))
        have h₂ : dist (c ^ n) (c ^ (n + 1)) = dist (1 : G) c := by
          rw [pow_succ]
          nth_rewrite 1 [← mul_one (c ^ n)]
          exact dist_mul_left _ _ _
        rw [Nat.cast_add, Nat.cast_one]
        linarith
    intro n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Int.cast_natCast, Nat.abs_cast]
      exact hnat m
    · have h : dist (1 : G) (c ^ (-(m : ℤ))) = dist (1 : G) (c ^ m) := by
        rw [← dist_mul_left (c ^ m) 1 (c ^ (-(m : ℤ))), mul_one, zpow_neg, zpow_natCast,
          mul_inv_cancel, dist_comm]
      rw [h, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
      exact hnat m
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + dist (1 : G) c := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact le_add_of_nonneg_right dist_nonneg
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hF : LipBy L fun p : G × ℤ ↦ p.1 * c ^ p.2 := by
    rintro ⟨x, n⟩ ⟨y, m⟩
    have h₁ := dist_triangle (x * c ^ n) (y * c ^ n) (y * c ^ m)
    have h₂ : dist (x * c ^ n) (y * c ^ n) = dist x y := by
      rw [hcomm, hcomm]
      exact dist_mul_left _ _ _
    have h₃ : dist (y * c ^ n) (y * c ^ m) = dist (1 : G) (c ^ (m - n)) := by
      rw [dist_mul_left, ← dist_mul_left (c ^ n) 1 (c ^ (m - n)), mul_one, ← zpow_add,
        add_sub_cancel]
    have h₄ := hpow (m - n)
    have h₅ : |((m - n : ℤ) : ℝ)| = dist n m := by
      rw [Int.dist_eq, Int.cast_sub, abs_sub_comm]
    have h₆ : dist x y ≤ dist (x, n) (y, m) := le_max_left _ _
    have h₇ : dist n m ≤ dist (x, n) (y, m) := le_max_right _ _
    have h₈ := mul_le_mul_of_nonneg_right h₇ (dist_nonneg (x := (1 : G)) (y := c))
    change dist (x * c ^ n) (y * c ^ m) ≤ L * dist (x, n) (y, m) + L
    rw [h₅] at h₄
    rw [hL]
    have h₉ := dist_nonneg (x := (1 : G)) (y := c)
    linarith
  obtain ⟨D, hD⟩ := main_lemma.{u, v, v, 0} hG hL0 (max a 1)
  rcases hD G ℤ (ha.mono (le_max_left _ _)) (connBy_int.mono (le_max_right _ _)) id (fun _ ↦ 0)
    (fun p ↦ p.1 * c ^ p.2) (lipBy_of_dist_le hL1 fun _ _ ↦ le_rfl) (lipBy_const hL0 0) hF
    (fun x ↦ by
      change dist (x * c ^ (0 : ℤ)) x ≤ L
      rw [zpow_zero, mul_one, dist_self]
      exact hL0) 1 with h | h
  · refine ⟨D, fun n ↦ ?_⟩
    have h' : dist (1 * c ^ n) 1 ≤ D := h n
    rwa [one_mul] at h'
  · exfalso
    obtain ⟨x, y, hxy⟩ := unbounded_of_hasAddresses hG (D + D)
    have h₁ : ∀ x : G, dist x 1 ≤ D := fun x ↦ by
      have h' : dist (x * c ^ (0 : ℤ)) 1 ≤ D := h x
      rwa [zpow_zero, mul_one] at h'
    exact absurd ((dist_triangle_right x y 1).trans (add_le_add (h₁ x) (h₁ y))) (not_le.2 hxy)

/-- **The centre is a torsion group**, if the holes have addresses and the balls are finite. -/
theorem isOfFinOrder_of_mem_center {k : ℕ} (hG : HasAddresses R G k)
    (hball : ∀ r : ℝ, (Metric.closedBall (1 : G) r).Finite) {c : G}
    (hc : c ∈ Subgroup.center G) : IsOfFinOrder c := by
  obtain ⟨D, hD⟩ := exists_bound_of_mem_center hG hc
  refine finite_powers.1 ((hball D).subset ?_)
  rintro _ ⟨n, rfl⟩
  have h := hD n
  rw [zpow_natCast] at h
  exact Metric.mem_closedBall.2 h

end Groups

end

end GroupApproximation.PrimeGroups

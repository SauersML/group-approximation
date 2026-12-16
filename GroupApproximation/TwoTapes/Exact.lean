import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The exact case: what commutes with a smaller copy commutes with the whole

Let `U` be a set of elements of a group `G`, and let `V ⊆ U` contain a conjugate `g U g⁻¹`.  Let `G` act by
invertible matrices of one size.  A matrix that commutes with `V` then commutes with all of `U`
(`commute_of_conj_subset`).  Indeed, the matrices commuting with `U` form a subspace of those commuting with
`g U g⁻¹`, and conjugation by the matrix of `g` maps the first space onto the second.  So the two have the same
dimension and are equal, and the matrices commuting with `V` lie between them.

Dimensions are not needed: it is enough that growing chains of subspaces stop.  So the matrices may have
entries in any commutative Noetherian ring, and any algebra that is a finite module over such a ring will do.

For a finitely generated group this covers every commutative ring: the entries of the matrix that commutes with `V`,
of the matrices of the generators and of their inverses generate a Noetherian ring, by Hilbert's basis theorem.  This
last step is not formalised here.
-/

namespace GroupApproximation.TwoTapes

variable {E G : Type*} [Ring E] [Group G]

/-- Conjugation by the image of `u` respects commuting. -/
theorem commute_conj {f : G →* E} {a : E} {k : G} (h : Commute a (f k)) (u : G) :
    Commute (f u * a * f u⁻¹) (f (u * k * u⁻¹)) := by
  have h1 : f u⁻¹ * f u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have key : ∀ p q : E, f u * p * f u⁻¹ * (f u * q * f u⁻¹) = f u * (p * q) * f u⁻¹ := fun p q => by
    calc f u * p * f u⁻¹ * (f u * q * f u⁻¹) = f u * p * (f u⁻¹ * f u) * q * f u⁻¹ := by
          simp only [mul_assoc]
      _ = f u * (p * q) * f u⁻¹ := by rw [h1, mul_one, mul_assoc (f u) p q]
  show f u * a * f u⁻¹ * f (u * k * u⁻¹) = f (u * k * u⁻¹) * (f u * a * f u⁻¹)
  rw [map_mul f (u * k) u⁻¹, map_mul f u k, key, key, h.eq]

/-- Conjugation by the image of `u` can be undone. -/
theorem commute_of_conj {f : G →* E} {a : E} {k u : G}
    (h : Commute (f u * a * f u⁻¹) (f (u * k * u⁻¹))) : Commute a (f k) := by
  have h1 : f u⁻¹ * f u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 := commute_conj h u⁻¹
  have e1 : f u⁻¹ * (f u * a * f u⁻¹) * f u⁻¹⁻¹ = a := by
    rw [inv_inv]
    calc f u⁻¹ * (f u * a * f u⁻¹) * f u = f u⁻¹ * f u * a * (f u⁻¹ * f u) := by simp only [mul_assoc]
      _ = a := by rw [h1, one_mul, mul_one]
  have e2 : u⁻¹ * (u * k * u⁻¹) * u⁻¹⁻¹ = k := by
    rw [inv_inv, mul_assoc u, inv_mul_cancel_left, inv_mul_cancel_right]
  rwa [e1, e2] at h2

/-- If two images commute, the commutator is mapped to `1`. -/
theorem map_commutator_eq_one {f : G →* E} {a b : G} (h : Commute (f a) (f b)) :
    f (a * b * a⁻¹ * b⁻¹) = 1 := by
  calc f (a * b * a⁻¹ * b⁻¹) = f (a * b) * f (b * a)⁻¹ := by
        rw [← map_mul, mul_inv_rev, ← mul_assoc]
    _ = f (b * a) * f (b * a)⁻¹ := by rw [map_mul f a b, h.eq, ← map_mul f b a]
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

variable (R : Type*) [CommRing R] [Algebra R E]

/-- The elements of `E` which commute with the images of all `u k u⁻¹`, `k ∈ U`. -/
def comSpace (f : G →* E) (U : Set G) (u : G) : Submodule R E where
  carrier := {a | ∀ k ∈ U, Commute a (f (u * k * u⁻¹))}
  zero_mem' _ _ := Commute.zero_left _
  add_mem' ha hb k hk := (ha k hk).add_left (hb k hk)
  smul_mem' r _ ha k hk := (ha k hk).smul_left r

variable {R} in
theorem mem_comSpace {f : G →* E} {U : Set G} {u : G} {a : E} :
    a ∈ comSpace R f U u ↔ ∀ k ∈ U, Commute a (f (u * k * u⁻¹)) := Iff.rfl

/-- **What commutes with a smaller copy commutes with the whole.**  Here `V ⊆ U` contains a conjugate of `U`. -/
theorem commute_of_conj_subset [IsNoetherian R E] (f : G →* E)
    {V U : Set G} (hVU : V ⊆ U) {g : G} (hg : ∀ k ∈ U, g * k * g⁻¹ ∈ V) {a : E}
    (ha : ∀ k ∈ V, Commute a (f k)) : ∀ k ∈ U, Commute a (f k) := by
  have e : ∀ (n : ℕ) (k : G), g ^ n * (g * k * g⁻¹) * (g ^ n)⁻¹ = g ^ (n + 1) * k * (g ^ (n + 1))⁻¹ :=
    fun n k => by rw [pow_succ, mul_inv_rev]; simp only [mul_assoc]
  -- the spaces of the conjugates `gⁿ U g⁻ⁿ` grow with `n`, so two neighbours are equal
  have hmono : Monotone fun n : ℕ => comSpace R f U (g ^ n) := monotone_nat_of_le_succ fun n b hb =>
    mem_comSpace.2 fun k hk => by
      have h := mem_comSpace.1 hb (g * k * g⁻¹) (hVU (hg k hk))
      rwa [e] at h
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian R E› ⟨_, hmono⟩
  have h1 : comSpace R f U (g ^ n) = comSpace R f U (g ^ (n + 1)) := hn (n + 1) n.le_succ
  -- the conjugate of `a` lies in the larger one
  have h2 : f (g ^ n) * a * f (g ^ n)⁻¹ ∈ comSpace R f U (g ^ (n + 1)) := mem_comSpace.2 fun k hk => by
    have h := commute_conj (ha _ (hg k hk)) (g ^ n)
    rwa [e] at h
  rw [← h1] at h2
  exact fun k hk => commute_of_conj (mem_comSpace.1 h2 k hk)

end GroupApproximation.TwoTapes

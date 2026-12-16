import GroupApproximation.LochNess.Circles
import GroupApproximation.LochNess.PointPush
import GroupApproximation.LochNess.ProjectionStrong

/-!
# From homeomorphisms that fix a point to all homeomorphisms

`isotopic P` and `fixing Γ p` are defined in `Circles.lean`.

* `exists_mul_eq`: every element of `Γ` is `c * h`, with `c` of compact support and `h` fixing `p`.
* `exists_mul_eq_of_isotopic`: if it is isotopic to the identity, then `h` can be chosen isotopic to
  the identity by an isotopy that fixes `p`.
* `exists_index_two_of_surface`: the criterion for `Γ` modulo isotopy. The projection systems are an
  input, they are not constructed here.
-/

namespace GroupApproximation.LochNess

open Set

instance {X : Type*} [TopologicalSpace X] : (isotopic (∅ : Set X)).Normal :=
  ⟨fun _ hh _ => conj_mem_isotopic (fun x hx => absurd hx (notMem_empty x)) hh⟩

section Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- Pull `γ p` back to `p` along a path. -/
theorem exists_correction {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X) (γ : Γ)
    (α : C(unitInterval, X)) (h0 : α 0 = p) (h1 : α 1 = (γ : X ≃ₜ X) p) :
    ∃ u : unitInterval → (X ≃ₜ X), Continuous (fun q : unitInterval × X => u q.1 q.2) ∧ u 0 = 1 ∧
      (∀ t, u t (α t) = p) ∧ ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p,
        c * h = γ ∧ ((h : Γ) : X ≃ₜ X) = u 1 * γ := by
  obtain ⟨u, u1, u2, u3, u4⟩ := exists_push_along_path α
  have hu : u 1 ∈ Γ := hΓ ⟨u, u1, u2, rfl, fun _ x hx => absurd hx (notMem_empty x)⟩
  let v : Γ := ⟨u 1, hu⟩
  have hv : v ∈ (compactSupport X).subgroupOf Γ := Subgroup.mem_subgroupOf.2 (u3 1)
  have hfix : v * γ ∈ fixing Γ p := by
    change u 1 ((γ : X ≃ₜ X) p) = p
    rw [← h1, u4, h0]
  exact ⟨u, u1, u2, fun t => (u4 t).trans h0, v⁻¹, Subgroup.inv_mem _ hv, ⟨v * γ, hfix⟩,
    inv_mul_cancel_left v γ, rfl⟩

theorem exists_mul_eq [PathConnectedSpace X] {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X)
    (γ : Γ) : ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p, c * h = γ := by
  let α : Path p ((γ : X ≃ₜ X) p) := PathConnectedSpace.somePath _ _
  obtain ⟨u, -, -, -, c, hc, h, e, -⟩ :=
    exists_correction hΓ p γ α.toContinuousMap α.source α.target
  exact ⟨c, hc, h, e⟩

theorem exists_mul_eq_of_isotopic {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X) (γ : Γ)
    (hγ : (γ : X ≃ₜ X) ∈ isotopic (∅ : Set X)) :
    ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p, c * h = γ ∧
      ((h : Γ) : X ≃ₜ X) ∈ isotopic ({p} : Set X) := by
  obtain ⟨F, F1, F3, F4, -⟩ := hγ
  let α : C(unitInterval, X) := ⟨fun t => F t p, F1.comp (continuous_id.prodMk continuous_const)⟩
  have h0 : α 0 = p := by
    change F 0 p = p
    rw [F3]
    rfl
  have h1 : α 1 = (γ : X ≃ₜ X) p := by
    change F 1 p = _
    rw [F4]
  obtain ⟨u, u1, u2, u3, c, hc, h, e, e'⟩ := exists_correction hΓ p γ α h0 h1
  refine ⟨c, hc, h, e, ?_⟩
  rw [e']
  refine ⟨fun t => u t * F t, u1.comp (continuous_fst.prodMk F1), ?_, ?_, fun t x hx => ?_⟩
  · change u 0 * F 0 = 1
    rw [u2, F3, one_mul]
  · change u 1 * F 1 = u 1 * γ
    rw [F4]
  · rw [mem_singleton_iff.1 hx]
    exact u3 t

/-- **The criterion for a surface.** `Γ` is a group of homeomorphisms that contains everything isotopic
to the identity, for example the orientation preserving ones. The input is, for every `n`, a set `W n`
with projections on which the stabilizer of `p` acts, with two elements and two twists. -/
theorem exists_index_two_of_surface [PathConnectedSpace X] {Γ : Subgroup (X ≃ₜ X)}
    (hΓ : isotopic ∅ ≤ Γ) (p : X) {W : ℕ → Type*} [∀ n, MulAction (fixing Γ p) (W n)]
    (P : ∀ n, Twist.WeakSystem (fixing Γ p) (W n)) (a b : ∀ n, W n) (hab : ∀ n, a n ≠ b n)
    (Ta Tb : ℕ → fixing Γ p) (ha : ∀ n, Ta n • a n = a n) (hb : ∀ n, Tb n • b n = b n)
    (ua : ∀ n R, ∃ m : ℕ, R < (P n).d (a n) (b n) (Ta n ^ m • b n))
    (ub : ∀ n R, ∃ m : ℕ, R < (P n).d (b n) (a n) (Tb n ^ m • a n))
    (hprod : ∀ f : ℕ → fixing Γ p,
      (∀ n, f n ∈ Subgroup.closure ({Ta n, Tb n} : Set (fixing Γ p))) →
        ∃ F : fixing Γ p, ∀ n, F • b n = f n • b n)
    (hC : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ compactSupport X →
      ∃ N, ∀ n, N ≤ n → h • b n = b n)
    (hI : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ isotopic ({p} : Set X) → ∀ n, h • b n = b n) :
    ∃ K : Subgroup (Γ ⧸ (isotopic (∅ : Set X)).subgroupOf Γ), K.index = 2 := by
  refine Twist.exists_index_two_quotient ((compactSupport X).subgroupOf Γ)
    ((isotopic (∅ : Set X)).subgroupOf Γ) (fixing Γ p) (exists_mul_eq hΓ p) P a b hab Ta Tb ha hb
    ua ub hprod (fun h hh => hC h (Subgroup.mem_subgroupOf.1 hh)) fun γ hγ => ?_
  obtain ⟨c, hc, h, e, hh⟩ := exists_mul_eq_of_isotopic hΓ p γ (Subgroup.mem_subgroupOf.1 hγ)
  exact ⟨c, hc, h, e, hI h hh⟩

end Surface

end GroupApproximation.LochNess

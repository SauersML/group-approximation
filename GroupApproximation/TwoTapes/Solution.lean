import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Filter.AtTopBot.Defs
import GroupApproximation.TwoTapes.Main

/-!
# Proofs for the statement file

The definitions are those of `Challenge.lean`, repeated word for word.  The theorems follow from the
development.
-/

namespace BrinTwoTapes

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The group -/

/-- An infinite binary word. -/
abbrev Tape := ℕ → Bool

/-- The finite word `p` followed by the infinite word `u`. -/
def prepend (p : List Bool) (u : Tape) : Tape := fun n ↦
  if h : n < p.length then p[n] else u (n - p.length)

/-- `f` is a finite table of prefix replacements: for some `N`, whenever the first `N` letters `p`, `q`
of the two tapes are given, `f` replaces `p` by a word `a` and `q` by a word `b` and leaves both
infinite tails `u`, `v` alone. -/
def IsTable (f : Equiv.Perm (Tape × Tape)) : Prop :=
  ∃ N : ℕ, ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b : List Bool,
    ∀ u v : Tape, f (prepend p u, prepend q v) = (prepend a u, prepend b v)

/-- **Brin's group `2V`**: the group of the permutations given by finite tables.  (The tables are closed
under products and inverses, so the closure adds nothing.) -/
def brinTwoV : Subgroup (Equiv.Perm (Tape × Tape)) := Subgroup.closure {f | IsTable f}

/-! ## Approximation by finite permutations and matrices -/

/-- The proportion of points where two permutations of `d` points differ. -/
def hammingDist {d : ℕ} (p q : Equiv.Perm (Fin d)) : ℝ :=
  ((Finset.univ.filter fun x ↦ p x ≠ q x).card : ℝ) / d

/-- Sofic: every finite part of the group is imitated by permutations of finitely many points, to
every accuracy, with different elements nearly everywhere different. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (d : ℕ) (σ : G → Equiv.Perm (Fin d)), 0 < d ∧
    (∀ g ∈ F, ∀ h ∈ F, hammingDist (σ (g * h)) (σ g * σ h) ≤ ε) ∧
    (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 1 - ε ≤ hammingDist (σ g) (σ h))

/-- The square of the normalised Hilbert--Schmidt distance of two `d × d` matrices. -/
def hsDistSq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ i, ∑ j, ‖A i j - B i j‖ ^ 2) / d

/-- Hyperlinear: the same with unitary matrices, different elements being nearly orthogonal. -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (d : ℕ) (U : G → Matrix.unitaryGroup (Fin d) ℂ), 0 < d ∧
    (∀ g ∈ F, ∀ h ∈ F, hsDistSq (U (g * h)).1 ((U g).1 * (U h).1) ≤ ε) ∧
    (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 2 - ε ≤ hsDistSq (U g).1 (U h).1)

/-- MF: unitary matrices, asymptotically multiplicative in operator norm, in which no nontrivial
element tends to the identity.  Equivalently, the group embeds in the unitary group of the bounded
sequences of matrices modulo the sequences tending to zero in operator norm. -/
def IsMF (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (U : ∀ k, G → Matrix.unitaryGroup (Fin (d k)) ℂ), (∀ k, 0 < d k) ∧
    (∀ g h : G, Tendsto (fun k ↦ ‖(U k (g * h)).1 - (U k g).1 * (U k h).1‖) atTop (𝓝 0)) ∧
    (∀ g : G, g ≠ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k in atTop, δ ≤ ‖(U k g).1 - 1‖)

/-! ## Bounded families of matrices -/

/-- The star algebra of the families of square complex matrices, of sizes `d i`, which are bounded in
operator norm. -/
def BoundedFamilies {I : Type} (d : I → ℕ) :
    StarSubalgebra ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C}
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨|C| * |D|, fun i ↦ (norm_mul_le (x i) (y i)).trans
      (mul_le_mul ((hC i).trans (le_abs_self C)) ((hD i).trans (le_abs_self D))
        (norm_nonneg _) (abs_nonneg _))⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun i ↦ (norm_add_le (x i) (y i)).trans (add_le_add (hC i) (hD i))⟩
  algebraMap_mem' := by
    intro r
    refine ⟨‖r‖, fun i ↦ ?_⟩
    rw [Pi.algebraMap_apply, Matrix.algebraMap_eq_diagonal, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr fun _ ↦ le_rfl
  star_mem' := by
    rintro x ⟨C, hC⟩
    refine ⟨C, fun i ↦ ?_⟩
    rw [Pi.star_apply, Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hC i

/-! ## Comparison with the development -/

open GroupApproximation

theorem brinTwoV_eq : brinTwoV = TwoTapes.brinTwoV := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun f hf ↦ ?_) fun f hf ↦
    Subgroup.subset_closure ?_
  · exact hf
  · exact hf

/-- The finite set `{0, …, d - 1}` as a model. -/
def finModel (d : ℕ) : FiniteModel := ⟨Fin d, inferInstance, inferInstance⟩

theorem card_finModel (d : ℕ) : Fintype.card (finModel d) = d := Fintype.card_fin d

theorem IsSofic.toDevelopment {G : Type} [Group G] (h : IsSofic G) :
    GroupApproximation.IsSofic G := by
  intro F ε hε
  obtain ⟨d, σ, hd, hmul, hsep⟩ := h F ε hε
  have e : ∀ p q : Equiv.Perm (Fin d),
      GroupApproximation.hammingDistance (finModel d) p q = hammingDist p q := by
    intro p q
    unfold hammingDistance hammingDisagreement hammingDist
    rw [card_finModel]
    rfl
  exact ⟨{
    carrier := finModel d
    nonempty := by rw [card_finModel]; exact hd
    map := σ
    multiplicative := fun g hg k hk ↦ (e _ _).trans_le (hmul g hg k hk)
    separated := fun g hg k hk hne ↦ (hsep g hg k hk hne).trans_eq (e _ _).symm }⟩

theorem IsHyperlinear.toDevelopment {G : Type} [Group G] (h : IsHyperlinear G) :
    GroupApproximation.IsHyperlinear G := by
  intro F ε hε
  obtain ⟨d, U, hd, hmul, hsep⟩ := h F ε hε
  have e : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      GroupApproximation.hsDistSq (finModel d) A B = hsDistSq A B := by
    intro A B
    unfold GroupApproximation.hsDistSq hsDistSq
    rw [card_finModel]
    simp only [Complex.normSq_eq_norm_sq]
    rfl
  exact ⟨{
    carrier := finModel d
    nonempty := by rw [card_finModel]; exact hd
    map := fun g ↦ (U g).1
    isUnitary := fun g ↦ (U g).2
    multiplicative := fun g hg k hk ↦ (e _ _).trans_le (hmul g hg k hk)
    separated := fun g hg k hk hne ↦ (hsep g hg k hk hne).trans_eq (e _ _).symm }⟩

theorem IsMF.toDevelopment {G : Type} [Group G] (h : IsMF G) : TwoTapes.IsCoronaMF G := by
  obtain ⟨d, U, hd, hmul, hsep⟩ := h
  obtain ⟨ρ, hρ⟩ := TwoTapes.exists_hom_opNull (G := G) (atTop : Filter ℕ) (fun k ↦ Fin (d k))
    U hmul
  refine ⟨fun k ↦ finModel (d k), fun k ↦ by rw [card_finModel]; exact hd k, ρ,
    (injective_iff_map_eq_one ρ).mpr fun g hg ↦ ?_⟩
  by_contra hne
  obtain ⟨δ, hδ, hfreq⟩ := hsep g hne
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually
    ((hρ g hg).eventually (gt_mem_nhds hδ))).exists
  exact absurd hk1 (not_le.mpr hk2)

/-! ## The theorems -/

/-- **Main theorem.**  Let `Q` be a star quotient of an algebra of bounded families: `π` is a
surjective ring homomorphism which respects the star, so `Q = A / J` where `J`, the kernel of `π`, is
any two-sided star ideal.  Then every homomorphism from `2V` to the unitary group of `Q` is trivial.
No norm, closure or limit enters. -/
theorem hom_unitary_quotient_trivial {I : Type} (d : I → ℕ) {Q : Type} [Ring Q] [StarRing Q]
    (π : BoundedFamilies d →+* Q) (_ : Function.Surjective π) (_ : ∀ x, π (star x) = star (π x))
    (ρ : brinTwoV →* unitary Q) : ρ = 1 := by
  rename_i hπ hstar
  revert ρ
  rw [brinTwoV_eq]
  intro ρ
  obtain ⟨S, hinv, hgen⟩ := TwoTapes.exists_finite_involutions
  exact TwoTapes.hom_eq_one_of_collapses TwoTapes.collapses_brinTwoV S hinv hgen
    (n := fun i ↦ Fin (d i)) π hπ hstar ρ

theorem brinTwoV_nontrivial : Nontrivial brinTwoV := by
  rw [brinTwoV_eq]
  exact IsSimpleGroup.toNontrivial

theorem not_sofic : ¬ IsSofic brinTwoV := by
  rw [brinTwoV_eq]
  exact fun h ↦ TwoTapes.brinTwoV_not_isSofic h.toDevelopment

theorem not_hyperlinear : ¬ IsHyperlinear brinTwoV := by
  rw [brinTwoV_eq]
  exact fun h ↦ TwoTapes.brinTwoV_not_isHyperlinear h.toDevelopment

theorem not_MF : ¬ IsMF brinTwoV := by
  rw [brinTwoV_eq]
  exact fun h ↦ TwoTapes.brinTwoV_not_isCoronaMF h.toDevelopment

end

end BrinTwoTapes

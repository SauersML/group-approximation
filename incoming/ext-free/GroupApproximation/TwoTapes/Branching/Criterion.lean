import GroupApproximation.TwoTapes.Bridge
import GroupApproximation.TwoTapes.Corollaries
import GroupApproximation.TwoTapes.NoRooms
import GroupApproximation.TwoTapes.Branching.Rooms
import GroupApproximation.TwoTapes.Branching.Smoothing

/-!
# Two commuting Kazhdan subgroups that branch into each other

Let `A` and `D` be subgroups of a group `G` that commute with each other.  They form a *branching pair* if
some `y` carries `A` into `D`, both by `y` and by its inverse, and if there are `x₁`, `x₂` such that each of
`x₁`, `x₂` and `x₁⁻¹ x₂` carries `D` into `A`, both ways.

**Theorem** (`IsBranchingPair.not_isHyperlinear`).  If `A` and `D` have property (T) and `A` is not
abelian, then `G` is not hyperlinear.

Nothing is asked of `G` itself.  Words in `y`, `x₁`, `x₂` give as many rooms as we like
(`exists_words`), property (T) gives the smoothing, and there are no rooms in matrix algebras.
-/

open Filter Topology

namespace GroupApproximation.TwoTapes

/-! ### Hyperlinear groups have separated models -/

/-- A hyperlinear group has a separated model, with matrices indexed by `Fin d`. -/
theorem exists_separatedModel {G : Type*} [Group G] (hG : IsHyperlinear G) : Nonempty (SeparatedModel G) := by
  classical
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hM : ∀ p : Finset G × ℕ, Nonempty (HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1))) :=
    fun p => hG p.1 _ (hpos p.2)
  let M : ∀ p : Finset G × ℕ, HyperlinearModel G p.1 (1 / ((p.2 : ℝ) + 1)) := fun p => Classical.choice (hM p)
  let e : ∀ p, Fin (Fintype.card (M p).carrier) ≃ (M p).carrier := fun p => (Fintype.equivFin _).symm
  have hu : ∀ p a, ((M p).map a).submatrix (e p) (e p)
      ∈ Matrix.unitaryGroup (Fin (Fintype.card (M p).carrier)) ℂ := by
    intro p a
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp ((M p).isUnitary a), Matrix.submatrix_one_equiv]
  let φ : ∀ p, G → Matrix.unitaryGroup (Fin (Fintype.card (M p).carrier)) ℂ := fun p a => ⟨_, hu p a⟩
  have hdist : ∀ p (A B : Matrix (M p).carrier (M p).carrier ℂ),
      hsSq (A.submatrix (e p) (e p) - B.submatrix (e p) (e p)) = hsDistSq (M p).carrier A B := by
    intro p A B
    have h1 : A.submatrix (e p) (e p) - B.submatrix (e p) (e p) = (A - B).submatrix (e p) (e p) := by
      ext i j; rfl
    rw [h1, hsSq_submatrix_equiv, hsDistSq_eq_hsSq]
  have hφ : AsympMul (n := fun p => Fin (Fintype.card (M p).carrier)) (atTop : Filter (Finset G × ℕ)) φ := by
    intro a b
    have hsnd : Tendsto (fun p : Finset G × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsnd)
      (Eventually.of_forall fun p => hsSq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((({a, b} : Finset G), 0) : Finset G × ℕ)] with p hp
    have hsub : ({a, b} : Finset G) ⊆ p.1 := hp.1
    have h1 := (M p).multiplicative a (hsub (by simp)) b (hsub (by simp))
    show hsSq (((M p).map (a * b)).submatrix (e p) (e p)
      - ((M p).map a).submatrix (e p) (e p) * ((M p).map b).submatrix (e p) (e p)) ≤ 1 / ((p.2 : ℝ) + 1)
    rw [Matrix.submatrix_mul_equiv, hdist]
    exact h1
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨{ ι := Finset G × ℕ, l := atTop, neBot := inferInstance,
            d := fun p => Fintype.card (M p).carrier, φ := φ, mul := hφ,
            sep := fun g hg => ⟨1 / 4, h4, ?_⟩ }⟩
  filter_upwards [(asympTrivial_one hφ).eventually (gt_mem_nhds h4),
    eventually_ge_atTop ((({g, 1} : Finset G), 0) : Finset G × ℕ)] with p hp1 hp2
  have hsub : ({g, 1} : Finset G) ⊆ p.1 := hp2.1
  have hsep := (M p).separated g (hsub (by simp)) 1 (hsub (by simp)) hg
  have hle : (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have h5 : hsSq (((φ p g).1 - 1) + -((φ p 1).1 - 1)) = hsDistSq (M p).carrier ((M p).map g) ((M p).map 1) := by
    rw [← hdist p]
    congr 1
    show ((φ p g).1 - 1) + -((φ p 1).1 - 1) = (φ p g).1 - (φ p 1).1
    abel
  have hadd := hsSq_add_le ((φ p g).1 - 1) (-((φ p 1).1 - 1))
  rw [hsSq_neg, h5] at hadd
  linarith

namespace Branching

/-! ### Branching pairs -/

variable {G : Type*} [Group G]

/-- Conjugation by `g` and conjugation by `g⁻¹` both carry `D` into `A`. -/
def BothWays (A D : Subgroup G) (g : G) : Prop :=
  (∀ d ∈ D, g * d * g⁻¹ ∈ A) ∧ ∀ d ∈ D, g⁻¹ * d * g ∈ A

/-- A branching pair: `A` and `D` commute, some `y` carries `A` into `D` both ways, and `x₁`, `x₂`,
`x₁⁻¹ x₂` carry `D` into `A` both ways. -/
structure IsBranchingPair (A D : Subgroup G) : Prop where
  comm : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a
  back : ∃ y, BothWays D A y
  fork : ∃ x₁ x₂, BothWays A D x₁ ∧ BothWays A D x₂ ∧ BothWays A D (x₁⁻¹ * x₂)

variable {A D : Subgroup G}

theorem BothWays.inv {g : G} (h : BothWays A D g) : BothWays A D g⁻¹ :=
  ⟨fun d hd => by rw [inv_inv]; exact h.2 d hd, fun d hd => by rw [inv_inv]; exact h.1 d hd⟩

theorem BothWays.mul_mul {x y x' : G} (h : BothWays A D x) (h' : BothWays D A y) (h'' : BothWays A D x') :
    BothWays A D (x * y * x') := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have e : x * y * x' * d * (x * y * x')⁻¹ = x * (y * (x' * d * x'⁻¹) * y⁻¹) * x⁻¹ := by group
    rw [e]
    exact h.1 _ (h'.1 _ (h''.1 d hd))
  · have e : (x * y * x')⁻¹ * d * (x * y * x') = x'⁻¹ * (y⁻¹ * (x⁻¹ * d * x) * y) * x' := by group
    rw [e]
    exact h''.2 _ (h'.2 _ (h.2 d hd))

/-- The words `sⁱ t` are in different rooms: the quotient of two of them has the property `P`. -/
theorem words_spec {P : G → Prop} (hinv : ∀ g, P g → P g⁻¹) {s t : G} (hs : ∀ g, P g → P (g * s))
    (ht : ∀ g, P g → P (g * t)) (h0 : P (t⁻¹ * s)) {i j : ℕ} (hij : i ≠ j) :
    P ((s ^ i * t)⁻¹ * (s ^ j * t)) := by
  have h1 : ∀ k : ℕ, P (t⁻¹ * s * s ^ k) := by
    intro k
    induction k with
    | zero => rwa [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact hs _ ih
  have h2 : ∀ i k : ℕ, P ((s ^ i * t)⁻¹ * (s ^ (i + k + 1) * t)) := by
    intro i k
    have e : (s ^ i * t)⁻¹ * (s ^ (i + k + 1) * t) = t⁻¹ * s * s ^ k * t := by
      rw [add_assoc, pow_add, pow_succ', mul_inv_rev]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [e]
    exact ht _ (h1 k)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact h2 i k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h3 := hinv _ (h2 j k)
    rwa [mul_inv_rev, inv_inv] at h3

/-- The two subgroups, numbered by `Bool`. -/
def side (A D : Subgroup G) (b : Bool) : Subgroup G := cond b D A

/-- **As many rooms as we like**, in both directions. -/
theorem exists_words (h : IsBranchingPair A D) : ∃ r : Bool → ℕ → G, ∀ b i j, i ≠ j →
    BothWays (side A D b) (side A D (!b)) ((r b i)⁻¹ * r b j) := by
  obtain ⟨-, ⟨y, hy⟩, x₁, x₂, hx₁, hx₂, hx⟩ := h
  refine ⟨fun b i => cond b ((x₂ * y) ^ i * (x₁ * y)) ((y * x₂) ^ i * (y * x₁)), ?_⟩
  rintro (_ | _) i j hij
  · show BothWays A D (((y * x₂) ^ i * (y * x₁))⁻¹ * ((y * x₂) ^ j * (y * x₁)))
    refine words_spec (P := BothWays A D) (fun _ hg => hg.inv) (s := y * x₂) (t := y * x₁)
      (fun g hg => ?_) (fun g hg => ?_) ?_ hij
    · rw [← mul_assoc]; exact hg.mul_mul hy hx₂
    · rw [← mul_assoc]; exact hg.mul_mul hy hx₁
    · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hx
  · show BothWays D A (((x₂ * y) ^ i * (x₁ * y))⁻¹ * ((x₂ * y) ^ j * (x₁ * y)))
    refine words_spec (P := BothWays D A) (fun _ hg => hg.inv) (s := x₂ * y) (t := x₁ * y)
      (fun g hg => ?_) (fun g hg => ?_) ?_ hij
    · rw [← mul_assoc]; exact hg.mul_mul hx₂ hy
    · rw [← mul_assoc]; exact hg.mul_mul hx₁ hy
    · have e : (x₁ * y)⁻¹ * (x₂ * y) = y⁻¹ * (x₁⁻¹ * x₂) * y := by group
      rw [e]
      exact hy.inv.mul_mul hx hy

end Branching

namespace Branching

/-! ### One finite family for each side -/

variable {G : Type} [Group G]

/-- The labels: the elements of two finite sets, one in each subgroup. -/
abbrev Label (K : Bool → Subgroup G) (S : ∀ b, Finset (K b)) : Type := Σ b, S b

/-- The family for the side `b`.  A label of the other side gives `1`. -/
def fam (K : Bool → Subgroup G) (S : ∀ b, Finset (K b)) (b : Bool) (x : Label K S) : G :=
  if x.1 = b then ((x.2.1 : K x.1) : G) else 1

variable {K : Bool → Subgroup G} {S : ∀ b, Finset (K b)}

theorem fam_mem (b : Bool) (x : Label K S) : fam K S b x ∈ K b := by
  obtain ⟨c, q⟩ := x
  unfold fam
  split_ifs with h
  · have h' : c = b := h
    subst h'
    exact q.1.2
  · exact (K b).one_mem

theorem exists_fam (b : Bool) {q : K b} (hq : q ∈ S b) : ∃ x, fam K S b x = (q : G) :=
  ⟨⟨b, q, hq⟩, if_pos rfl⟩

theorem mem_closure_fam {b : Bool} (hS : Subgroup.closure (S b : Set (K b)) = ⊤) {y : G} :
    y ∈ Subgroup.closure (Set.range (fam K S b)) ↔ y ∈ K b := by
  constructor
  · intro hy
    refine (Subgroup.closure_le (K := K b)).2 ?_ hy
    rintro _ ⟨x, rfl⟩
    exact fam_mem b x
  · intro hy
    have h1 : (⟨y, hy⟩ : K b) ∈ Subgroup.closure (S b : Set (K b)) := by rw [hS]; exact Subgroup.mem_top _
    have h2 : Subgroup.closure (S b : Set (K b))
        ≤ (Subgroup.closure (Set.range (fam K S b))).comap (K b).subtype := by
      rw [Subgroup.closure_le]
      intro q hq
      show (q : G) ∈ Subgroup.closure (Set.range (fam K S b))
      exact Subgroup.subset_closure (exists_fam b hq)
    exact h2 h1

/-! ### The theorem -/

variable {A D : Subgroup G}

/-- A group with a branching pair of Kazhdan subgroups, one of them not abelian, has no separated model. -/
theorem IsBranchingPair.no_separatedModel (h : IsBranchingPair A D) (hA : HasKazhdanPropertyT.{0, 0} A)
    (hD : HasKazhdanPropertyT.{0, 0} D) (hna : ∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a) (M : SeparatedModel G) :
    False := by
  classical
  obtain ⟨r, hr⟩ := exists_words h
  obtain ⟨hcomm, ⟨y, hy⟩, -⟩ := h
  obtain ⟨a, ha, a', ha', hne⟩ := hna
  have hKT : ∀ b, HasKazhdanPropertyT.{0, 0} (side A D b) := by
    rintro (_ | _)
    · exact hA
    · exact hD
  have hKc : ∀ b, ∀ g ∈ side A D b, ∀ g' ∈ side A D (!b), Commute g g' := by
    rintro (_ | _) g hg g' hg'
    · exact hcomm g hg g' hg'
    · exact (hcomm g' hg' g hg).symm
  choose S hS1 hSgen hSsm using fun b => exists_smooth_avg (hKT b)
  haveI : Nonempty (Label (side A D) S) := ⟨⟨false, 1, hS1 false⟩⟩
  -- two elements on each side that do not commute
  let u : Bool → G := fun b => cond b (y * a * y⁻¹) a
  let v : Bool → G := fun b => cond b (y * a' * y⁻¹) a'
  have hu : ∀ b, u b ∈ side A D b := by
    rintro (_ | _)
    · exact ha
    · exact hy.1 a ha
  have hv : ∀ b, v b ∈ side A D b := by
    rintro (_ | _)
    · exact ha'
    · exact hy.1 a' ha'
  have huv : ∀ b, u b * v b ≠ v b * u b := by
    rintro (_ | _)
    · exact hne
    · intro e
      have e' : y * a * y⁻¹ * (y * a' * y⁻¹) = y * a' * y⁻¹ * (y * a * y⁻¹) := e
      rw [conj_mul, conj_mul] at e'
      exact hne (mul_left_cancel (mul_right_cancel e'))
  obtain ⟨c, hc, hsep⟩ := M.comm_sep_all huv
  obtain ⟨m, hm, ε, hε, hno⟩ := no_rooms (Real.sqrt_pos.2 hc)
  have ev := M.tendsto_late.eventually (exists_rooms (fam (side A D) S)
    (fun b => hSsm b (fam (side A D) S b) (fam_mem b) fun q hq => exists_fam b hq) hm
    (fun b t => r b (roomIdx t))
    (fun b s t hst z hz => by
      have hst' : roomIdx s ≠ roomIdx t := by
        cases s with
        | none =>
          cases t with
          | none => exact absurd rfl hst
          | some j => exact (roomIdx_ne (i := j) (t := none) (by simp)).symm
        | some i => exact roomIdx_ne hst.symm
      exact (mem_closure_fam (hSgen b)).2 ((hr b _ _ hst').2 z ((mem_closure_fam (hSgen (!b))).1 hz)))
    u v (fun b => (mem_closure_fam (hSgen b)).2 (hu b)) (fun b => (mem_closure_fam (hSgen b)).2 (hv b))
    (fun b x => hKc b _ (fam_mem b x) _ (hv (!b))) hε (Real.sqrt_pos.2 hc))
  obtain ⟨i, h1, h2⟩ := (ev.and hsep).exists
  obtain ⟨R⟩ := h1 fun b => by
    refine Real.sqrt_le_sqrt ?_
    rw [msq_eq_hsSq]
    exact h2 b
  exact hno _ R

/-- **Theorem.**  Let `A` and `D` be a branching pair of subgroups of `G`, both with property (T), and let
`A` not be abelian.  Then `G` is not hyperlinear. -/
theorem IsBranchingPair.not_isHyperlinear (h : IsBranchingPair A D) (hA : HasKazhdanPropertyT.{0, 0} A)
    (hD : HasKazhdanPropertyT.{0, 0} D) (hna : ∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a) : ¬ IsHyperlinear G := by
  intro hG
  obtain ⟨M⟩ := exists_separatedModel hG
  exact h.no_separatedModel hA hD hna M

end Branching

end GroupApproximation.TwoTapes

import GroupApproximation.TwoTapes.NoRooms
import GroupApproximation.TwoTapes.Branching.Models
import GroupApproximation.TwoTapes.Branching.Rooms
import GroupApproximation.TwoTapes.Branching.Smoothing
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two commuting subgroups with property (T) that branch into each other

`A` and `D` are subgroups of a group `G` that commute with each other, and both have property (T).
Nothing is asked of `G` itself.

**The general form.**  `Branches D A` says: for every `n` there are elements `r₁, …, rₙ` of `G`
such that `rᵢ⁻¹ rⱼ` conjugates `D` into `A`, for all `i ≠ j`.

* `tendsto_min_comm`: if `D` branches into `A` and `A` into `D`, then in every asymptotically
  multiplicative family of unitary matrices, at each late stage the matrices of `A` almost commute
  with each other or those of `D` do.
* `not_isHyperlinear_of_branches`: if moreover neither `A` nor `D` is abelian, `G` is not
  hyperlinear.

**Branching pairs.**  `(A, D)` is a branching pair (`IsBranchingPair`) if some `y` conjugates `A`
into `D`, both `y` and `y⁻¹`, and there are `x₁`, `x₂` such that each of `x₁`, `x₂` and `x₁⁻¹ x₂`
conjugates `D` into `A`, both the element and its inverse.  Then words in `y`, `x₁`, `x₂` show
that each of the two subgroups branches into the other.

* `IsBranchingPair.tendsto_comm`: in every asymptotically multiplicative family the matrices of
  any two elements of `A` asymptotically commute.
* `IsBranchingPair.tendsto_comm'`: the same for any two elements of `D`.
* `IsBranchingPair.asympTrivial`: every element of the normal closure of `⁅A, A⁆` tends to `1`.
* `IsBranchingPair.not_isHyperlinear`, `IsBranchingPair.not_isSofic`: if `A` is not abelian, `G`
  is neither hyperlinear nor sofic.

Property (T) gives the smoothing, the elements `rᵢ` give the rooms, and there are no rooms in matrix
algebras (`no_rooms`).
-/

open Filter Topology

namespace GroupApproximation.TwoTapes.Branching

/-! ### Branching of one subgroup into another -/

section Groups

variable {G : Type*} [Group G]

/-- `D` branches into `A`: for every `n` there are `n` elements such that the way from each to
each other one conjugates `D` into `A`. -/
def Branches (D A : Subgroup G) : Prop :=
  ∀ n : ℕ, ∃ r : Fin n → G, ∀ i j, i ≠ j → ∀ d ∈ D, (r i)⁻¹ * r j * d * ((r i)⁻¹ * r j)⁻¹ ∈ A

/-- Conjugation by `g` and conjugation by `g⁻¹` both carry `D`, the second subgroup, into `A`, the
first one.  (In `Branches D A` the order is the other one: `D` branches into `A`.) -/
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

theorem BothWays.mul_mul {x y x' : G} (h : BothWays A D x) (h' : BothWays D A y)
    (h'' : BothWays A D x') : BothWays A D (x * y * x') := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have e : x * y * x' * d * (x * y * x')⁻¹ = x * (y * (x' * d * x'⁻¹) * y⁻¹) * x⁻¹ := by group
    rw [e]
    exact h.1 _ (h'.1 _ (h''.1 d hd))
  · have e : (x * y * x')⁻¹ * d * (x * y * x') = x'⁻¹ * (y⁻¹ * (x⁻¹ * d * x) * y) * x' := by group
    rw [e]
    exact h''.2 _ (h'.2 _ (h.2 d hd))

/-- The quotient of two of the words `sⁱ t` has the property `P`. -/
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

/-- In a branching pair `D` branches into `A`: take the words `(y x₂)ⁱ y x₁`. -/
theorem IsBranchingPair.branches (h : IsBranchingPair A D) : Branches D A := by
  obtain ⟨-, ⟨y, hy⟩, x₁, x₂, hx₁, hx₂, hx⟩ := h
  intro n
  refine ⟨fun i => (y * x₂) ^ (i : ℕ) * (y * x₁), fun i j hij => ?_⟩
  have h1 : BothWays A D
      (((y * x₂) ^ (i : ℕ) * (y * x₁))⁻¹ * ((y * x₂) ^ (j : ℕ) * (y * x₁))) := by
    refine words_spec (P := BothWays A D) (fun _ hg => hg.inv) (s := y * x₂) (t := y * x₁)
      (fun g hg => ?_) (fun g hg => ?_) ?_ (Fin.val_ne_of_ne hij)
    · rw [← mul_assoc]; exact hg.mul_mul hy hx₂
    · rw [← mul_assoc]; exact hg.mul_mul hy hx₁
    · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hx
  exact h1.1

/-- In a branching pair `A` branches into `D`: take the words `(x₂ y)ⁱ x₁ y`. -/
theorem IsBranchingPair.branches_back (h : IsBranchingPair A D) : Branches A D := by
  obtain ⟨-, ⟨y, hy⟩, x₁, x₂, hx₁, hx₂, hx⟩ := h
  intro n
  refine ⟨fun i => (x₂ * y) ^ (i : ℕ) * (x₁ * y), fun i j hij => ?_⟩
  have h1 : BothWays D A
      (((x₂ * y) ^ (i : ℕ) * (x₁ * y))⁻¹ * ((x₂ * y) ^ (j : ℕ) * (x₁ * y))) := by
    refine words_spec (P := BothWays D A) (fun _ hg => hg.inv) (s := x₂ * y) (t := x₁ * y)
      (fun g hg => ?_) (fun g hg => ?_) ?_ (Fin.val_ne_of_ne hij)
    · rw [← mul_assoc]; exact hg.mul_mul hx₂ hy
    · rw [← mul_assoc]; exact hg.mul_mul hx₁ hy
    · have e : (x₁ * y)⁻¹ * (x₂ * y) = y⁻¹ * (x₁⁻¹ * x₂) * y := by group
      rw [e]
      exact hy.inv.mul_mul hx hy
  exact h1.1

/-- The two subgroups, numbered by `Bool`. -/
def side (A D : Subgroup G) (b : Bool) : Subgroup G := cond b D A

end Groups

variable {G : Type} [Group G]

/-! ### One finite family for each side -/

section Family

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
    have h1 : (⟨y, hy⟩ : K b) ∈ Subgroup.closure (S b : Set (K b)) := by
      rw [hS]; exact Subgroup.mem_top _
    have h2 : Subgroup.closure (S b : Set (K b))
        ≤ (Subgroup.closure (Set.range (fam K S b))).comap (K b).subtype := by
      rw [Subgroup.closure_le]
      intro q hq
      show (q : G) ∈ Subgroup.closure (Set.range (fam K S b))
      exact Subgroup.subset_closure (exists_fam b hq)
    exact h2 h1

end Family

/-! ### The general theorem -/

variable {A D : Subgroup G} {ι : Type*} {l : Filter ι}

/-- The general theorem for matrices indexed by `Fin d`. -/
theorem tendsto_min_comm_fin (hcomm : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a)
    (hA : HasKazhdanPropertyT.{0, 0} A) (hD : HasKazhdanPropertyT.{0, 0} D) (hDA : Branches D A)
    (hAD : Branches A D) {d : ι → ℕ} {φ : ∀ i, G → Matrix.unitaryGroup (Fin (d i)) ℂ}
    (hφ : AsympMul (n := fun i => Fin (d i)) l φ) {a a' e e' : G} (ha : a ∈ A) (ha' : a' ∈ A)
    (he : e ∈ D) (he' : e' ∈ D) :
    Tendsto (fun i => min (hsSq ((φ i a).1 * (φ i a').1 - (φ i a').1 * (φ i a).1))
      (hsSq ((φ i e).1 * (φ i e').1 - (φ i e').1 * (φ i e).1))) l (𝓝 0) := by
  classical
  by_contra hcon
  obtain ⟨c, hc, hoft⟩ := exists_frequently_le hcon
    fun i => le_min (hsSq_nonneg _) (hsSq_nonneg _)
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
  -- the two elements of each side
  let u : Bool → G := fun b => cond b e a
  let v : Bool → G := fun b => cond b e' a'
  have hu : ∀ b, u b ∈ side A D b := by
    rintro (_ | _)
    · exact ha
    · exact he
  have hv : ∀ b, v b ∈ side A D b := by
    rintro (_ | _)
    · exact ha'
    · exact he'
  obtain ⟨m, hm, ε, hε, hno⟩ := no_rooms (Real.sqrt_pos.2 hc)
  -- the doors
  obtain ⟨r₀, hr₀⟩ := hDA (m + 1)
  obtain ⟨r₁, hr₁⟩ := hAD (m + 1)
  let r : Bool → Fin (m + 1) → G := fun b => cond b r₁ r₀
  have hr : ∀ b i j, i ≠ j → ∀ z ∈ side A D (!b),
      (r b i)⁻¹ * r b j * z * ((r b i)⁻¹ * r b j)⁻¹ ∈ side A D b := by
    rintro (_ | _)
    · exact hr₀
    · exact hr₁
  have ev := hφ.tendsto_late.eventually (exists_rooms (fam (side A D) S)
    (fun b => hSsm b (fam (side A D) S b) (fam_mem b) fun q hq => exists_fam b hq) hm
    (fun b t => r b ((finSuccEquiv m).symm t))
    (fun b s t hst z hz => by
      have h1 := hr b _ _ ((finSuccEquiv m).symm.injective.ne hst.symm) z
        ((mem_closure_fam (hSgen (!b))).1 hz)
      refine (mem_closure_fam (hSgen b)).2 ?_
      have h2 : ((r b ((finSuccEquiv m).symm s))⁻¹ * r b ((finSuccEquiv m).symm t))⁻¹ * z
          * ((r b ((finSuccEquiv m).symm s))⁻¹ * r b ((finSuccEquiv m).symm t))
          = (r b ((finSuccEquiv m).symm t))⁻¹ * r b ((finSuccEquiv m).symm s) * z
            * ((r b ((finSuccEquiv m).symm t))⁻¹ * r b ((finSuccEquiv m).symm s))⁻¹ := by
        group
      rw [h2]
      exact h1)
    u v (fun b => (mem_closure_fam (hSgen b)).2 (hu b))
    (fun b => (mem_closure_fam (hSgen b)).2 (hv b))
    (fun b x => hKc b _ (fam_mem b x) _ (hv (!b))) hε (Real.sqrt_pos.2 hc))
  obtain ⟨i, h1, h2⟩ := (hoft.and_eventually ev).exists
  obtain ⟨R⟩ := h2 fun b => by
    refine Real.sqrt_le_sqrt ?_
    rw [msq_eq_hsSq]
    cases b
    · exact h1.trans (min_le_left _ _)
    · exact h1.trans (min_le_right _ _)
  exact hno _ R

variable {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- **The general theorem.**  Let `A` and `D` be commuting subgroups of a group `G`, both with
property (T), such that `D` branches into `A` and `A` branches into `D`.  Let `φ` be a family of
maps from `G` to unitary groups that is asymptotically multiplicative along a filter, in the
normalised Hilbert--Schmidt norm.  Take two elements of `A` and two elements of `D`, and at each
stage the smaller one of the two squared norms of the commutators of their matrices.  It tends to
zero. -/
theorem tendsto_min_comm (hcomm : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a)
    (hA : HasKazhdanPropertyT.{0, 0} A) (hD : HasKazhdanPropertyT.{0, 0} D) (hDA : Branches D A)
    (hAD : Branches A D) {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ)
    {a a' e e' : G} (ha : a ∈ A) (ha' : a' ∈ A) (he : e ∈ D) (he' : e' ∈ D) :
    Tendsto (fun i => min (hsSq ((φ i a).1 * (φ i a').1 - (φ i a').1 * (φ i a).1))
      (hsSq ((φ i e).1 * (φ i e').1 - (φ i e').1 * (φ i e).1))) l (𝓝 0) := by
  obtain ⟨d, ψ, hψ, h⟩ := exists_fin_model hφ
  refine (tendsto_min_comm_fin hcomm hA hD hDA hAD hψ ha ha' he he').congr fun i => ?_
  rw [h, h]

/-- **The criterion in general form.**  Two commuting subgroups with property (T), neither of them
abelian, that branch into each other: then the group is not hyperlinear. -/
theorem not_isHyperlinear_of_branches (hcomm : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a)
    (hA : HasKazhdanPropertyT.{0, 0} A) (hD : HasKazhdanPropertyT.{0, 0} D) (hDA : Branches D A)
    (hAD : Branches A D) (hnA : ∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a)
    (hnD : ∃ d ∈ D, ∃ d' ∈ D, d * d' ≠ d' * d) : ¬ IsHyperlinear G := by
  intro hG
  obtain ⟨M⟩ := exists_separatedModel hG
  obtain ⟨a, ha, a', ha', hne⟩ := hnA
  obtain ⟨e, he, e', he', hne'⟩ := hnD
  obtain ⟨c, hc, h1⟩ := M.comm_sep hne
  obtain ⟨c', hc', h2⟩ := M.comm_sep hne'
  have h3 := tendsto_min_comm_fin hcomm hA hD hDA hAD (φ := M.φ) M.mul ha ha' he he'
  have h4 := h3.eventually (gt_mem_nhds (lt_min hc hc'))
  obtain ⟨i, h5, h6, h7⟩ := (h1.and (h2.and h4)).exists
  exact absurd h7 (not_lt.2 (min_le_min h5 h6))

/-! ### Branching pairs -/

/-- **Branching pairs become abelian, first subgroup.**  The matrices of two elements of `A`
asymptotically commute. -/
theorem IsBranchingPair.tendsto_comm (h : IsBranchingPair A D) (hA : HasKazhdanPropertyT.{0, 0} A)
    (hD : HasKazhdanPropertyT.{0, 0} D) {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ}
    (hφ : AsympMul l φ) {a a' : G} (ha : a ∈ A) (ha' : a' ∈ A) :
    Tendsto (fun i => hsSq ((φ i a).1 * (φ i a').1 - (φ i a').1 * (φ i a).1)) l (𝓝 0) := by
  obtain ⟨y, hy⟩ := h.back
  by_contra hcon
  obtain ⟨c, hc, hoft⟩ := exists_frequently_le hcon fun i => hsSq_nonneg _
  -- the finer filter along which the commutator stays above `c`
  let s : Set ι := {i | c ≤ hsSq ((φ i a).1 * (φ i a').1 - (φ i a').1 * (φ i a).1)}
  have hφ' : AsympMul (l ⊓ 𝓟 s) φ := hφ.mono inf_le_left
  have h1 := tendsto_min_comm h.comm hA hD h.branches h.branches_back hφ' ha ha' (hy.1 a ha)
    (hy.1 a' ha')
  have hs : ∀ᶠ i in l ⊓ 𝓟 s, i ∈ s := mem_inf_of_right (mem_principal_self s)
  -- there the conjugates in `D` asymptotically commute
  have h2 : Tendsto (fun i => hsSq ((φ i (y * a * y⁻¹)).1 * (φ i (y * a' * y⁻¹)).1
      - (φ i (y * a' * y⁻¹)).1 * (φ i (y * a * y⁻¹)).1)) (l ⊓ 𝓟 s) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [h1.eventually (gt_mem_nhds hc), hs] with i h3 h4
    refine min_eq_right (not_lt.1 fun h5 => ?_)
    rw [min_eq_left h5.le] at h3
    exact absurd h3 (not_lt.2 h4)
  -- so the two elements of `A` do as well
  obtain ⟨ρ, hρ, -⟩ := exists_hom_quot hφ'
  have h3 := (hρ _ _).2 h2
  rw [← map_mul, ← map_mul, conj_mul, conj_mul, map_mul, map_mul, map_mul ρ (y * (a' * a)),
    map_mul ρ y (a' * a)] at h3
  have h4 : ρ (a * a') = ρ (a' * a) := mul_left_cancel (mul_right_cancel h3)
  rw [map_mul, map_mul] at h4
  have h5 := ((hρ a a').1 h4).eventually (gt_mem_nhds hc)
  rw [eventually_inf_principal] at h5
  obtain ⟨i, h6, h7⟩ := (hoft.and_eventually h5).exists
  exact absurd (h7 h6) (not_lt.2 h6)

/-- **Branching pairs become abelian, second subgroup.** -/
theorem IsBranchingPair.tendsto_comm' (h : IsBranchingPair A D) (hA : HasKazhdanPropertyT.{0, 0} A)
    (hD : HasKazhdanPropertyT.{0, 0} D) {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ}
    (hφ : AsympMul l φ) {e e' : G} (he : e ∈ D) (he' : e' ∈ D) :
    Tendsto (fun i => hsSq ((φ i e).1 * (φ i e').1 - (φ i e').1 * (φ i e).1)) l (𝓝 0) := by
  obtain ⟨x₁, -, hx, -⟩ := h.fork
  obtain ⟨ρ, hρ, -⟩ := exists_hom_quot hφ
  have h3 := (hρ _ _).2 (h.tendsto_comm hA hD hφ (hx.1 e he) (hx.1 e' he'))
  rw [← map_mul, ← map_mul, conj_mul, conj_mul, map_mul, map_mul, map_mul ρ (x₁ * (e' * e)),
    map_mul ρ x₁ (e' * e)] at h3
  have h4 : ρ (e * e') = ρ (e' * e) := mul_left_cancel (mul_right_cancel h3)
  rw [map_mul, map_mul] at h4
  exact (hρ e e').1 h4

/-- Every element of the normal closure of `⁅A, A⁆` tends to the identity, in every asymptotically
multiplicative family. -/
theorem IsBranchingPair.asympTrivial (h : IsBranchingPair A D) (hA : HasKazhdanPropertyT.{0, 0} A)
    (hD : HasKazhdanPropertyT.{0, 0} D) {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ}
    (hφ : AsympMul l φ) {g : G} (hg : g ∈ Subgroup.normalClosure ((⁅A, A⁆ : Subgroup G) : Set G)) :
    AsympTrivial l φ g := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_hom_quot hφ
  have h1 : ⁅A, A⁆ ≤ ρ.ker := by
    refine Subgroup.commutator_le.2 fun a ha a' ha' => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (hρ a a').2 (h.tendsto_comm hA hD hφ ha ha')
  exact (hρ1 g).1 (MonoidHom.mem_ker.1 (Subgroup.normalClosure_le_normal h1 hg))

/-- **Theorem.**  Let `A` and `D` be a branching pair of subgroups of `G`, both with property (T),
and let `A` not be abelian.  Then `G` is not hyperlinear. -/
theorem IsBranchingPair.not_isHyperlinear (h : IsBranchingPair A D)
    (hA : HasKazhdanPropertyT.{0, 0} A) (hD : HasKazhdanPropertyT.{0, 0} D)
    (hna : ∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a) : ¬ IsHyperlinear G := by
  refine not_isHyperlinear_of_branches h.comm hA hD h.branches h.branches_back hna ?_
  obtain ⟨y, hy⟩ := h.back
  obtain ⟨a, ha, a', ha', hne⟩ := hna
  refine ⟨_, hy.1 a ha, _, hy.1 a' ha', fun e => hne ?_⟩
  rw [conj_mul, conj_mul] at e
  exact mul_left_cancel (mul_right_cancel e)

/-- Such a group is not sofic. -/
theorem IsBranchingPair.not_isSofic (h : IsBranchingPair A D)
    (hA : HasKazhdanPropertyT.{0, 0} A) (hD : HasKazhdanPropertyT.{0, 0} D)
    (hna : ∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a) : ¬ IsSofic G := fun hs =>
  h.not_isHyperlinear hA hD hna (isHyperlinear_of_isSofic hs)

end GroupApproximation.TwoTapes.Branching

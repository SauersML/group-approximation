import GroupApproximation.LochNess.Chain
import GroupApproximation.LochNess.Patterns
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# `n` patterns at the same time

From `n + 1` lines in different orbits, each with a group element that moves along it, we get a
map `Q` from the group to `(ℤ/2)ⁿ` that is additive up to at most six coordinates, and an element
`f` for which all `n` coordinates are `1`. The number six does not depend on `n`.

**What this is.** This file belongs to the algebraic half of the index two theorem for the mapping
class group of the Loch Ness monster surface. It is about abstract groups and is not yet a proof
about the surface. The four geometric inputs are assumptions of the final theorem
`exists_index_two_quotient` in `Descent.lean`: the projections with their axioms, the lines with the
elements that move along them, the infinite products over disjoint rings, and the kernel of the map
that forgets the point.
-/

namespace GroupApproximation.LochNess

/-- The product `ψ 1 * ψ 2 * ... * ψ j`. -/
def prodUpTo {H : Type*} [Group H] (ψ : ℕ → H) : ℕ → H
  | 0 => 1
  | j + 1 => prodUpTo ψ j * ψ (j + 1)

theorem prodUpTo_succ {H : Type*} [Group H] (ψ : ℕ → H) (j : ℕ) :
    prodUpTo ψ (j + 1) = prodUpTo ψ j * ψ (j + 1) := rfl

theorem prodUpTo_mem {H : Type*} [Group H] {ψ : ℕ → H} {K : Subgroup H} (h : ∀ j, ψ j ∈ K)
    (j : ℕ) : prodUpTo ψ j ∈ K := by
  induction j with
  | zero => exact K.one_mem
  | succ j ih => exact K.mul_mem ih (h (j + 1))

namespace ProjectionSystem

variable {H Ω S : Type*} [Group H] [MulAction H Ω] [MulAction H S]
  (P : ProjectionSystem H Ω S)

/-- The data for `n` patterns: lines `A 0, ..., A n` in different orbits, with `A (n + 1) = A 0`,
and elements `ψ j` that fix `A j` and move the next line far away, seen from `A j`. The number `R`
bounds how far apart two neighbours `A j`, `A (j + 1)` are, seen from any other line, and "far away"
in `long` means farther than `R`. -/
structure Word (n : ℕ) (A : ℕ → Ω) (ψ : ℕ → H) (R : ℝ) : Prop where
  pos : 0 < n
  cyc : A (n + 1) = A 0
  orb : ∀ i ≤ n, ∀ j ≤ n, ∀ g : H, g • A i = A j → i = j
  fix : ∀ j ≤ n + 1, ψ j • A j = A j
  le : 2 * P.bound ≤ R
  near : ∀ j ≤ n, ∀ W, W ≠ A j → W ≠ A (j + 1) → P.far W (A j) (A (j + 1)) ≤ R
  long : ∀ j < n, R < P.far (A (j + 1)) (A j) (ψ (j + 1) • A (j + 2))

/-- The `i`-th pattern, counted modulo 2 on the way from `A 0` to `h • A 0`. -/
noncomputable def parity (n : ℕ) (A : ℕ → Ω) (ψ : ℕ → H) (h : H) (i : Fin n) : ZMod 2 :=
  P.parityOf (A (i.1 + 1)) (P.proj (A (i.1 + 1)) (A i.1))
    (P.proj (A (i.1 + 1)) (ψ (i.1 + 1) • A (i.1 + 2))) (A 0) (h • A 0)

variable {P} {n : ℕ} {A : ℕ → Ω} {ψ : ℕ → H} {R : ℝ}

theorem Word.succ_smul (w : P.Word n A ψ R) {j : ℕ} (hj : j ≤ n) :
    prodUpTo ψ (j + 1) • A (j + 1) = prodUpTo ψ j • A (j + 1) := by
  rw [prodUpTo_succ, mul_smul, w.fix (j + 1) (by omega)]

theorem Word.succ_succ_smul (w : P.Word n A ψ R) {j : ℕ} (hj : j < n) :
    prodUpTo ψ (j + 2) • A (j + 2) = prodUpTo ψ j • ψ (j + 1) • A (j + 2) := by
  have h1 : prodUpTo ψ (j + 1) • A (j + 2) = prodUpTo ψ j • ψ (j + 1) • A (j + 2) := by
    rw [prodUpTo_succ, mul_smul]
  exact (w.succ_smul (j := j + 1) (by omega)).trans h1

/-- The lines `ψ 1 ⋯ ψ j • A j` form a chain from `A 0` to `f • A 0`. -/
theorem Word.chain (w : P.Word n A ψ R) : P.Chain n (fun j => prodUpTo ψ j • A j) where
  ne j hj h := by
    have h1 : prodUpTo ψ j • A j = prodUpTo ψ j • A (j + 1) := h.trans (w.succ_smul hj)
    have h2 : A j = A (j + 1) := smul_left_cancel _ h1
    have hn := w.pos
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · have h3 := w.orb j hj (j + 1) hlt 1 (by rw [one_smul]; exact h2)
      omega
    · rw [heq, w.cyc] at h2
      have h3 := w.orb n le_rfl 0 (Nat.zero_le _) 1 (by rw [one_smul]; exact h2)
      omega
  far j hj := by
    rw [w.succ_succ_smul hj, w.succ_smul (j := j) hj.le, P.far_smul]
    exact w.le.trans_lt (w.long j hj)

/-- For the product of all `ψ j` every pattern is counted an odd number of times (the proof shows:
once). -/
theorem Word.parity_eq_one (w : P.Word n A ψ R) (i : Fin n) :
    P.parity n A ψ (prodUpTo ψ (n + 1)) i = 1 := by
  obtain ⟨i, hi⟩ := i
  have hc := w.chain
  have e0 : prodUpTo ψ 0 • A 0 = A 0 := one_smul H (A 0)
  have hX1 := w.succ_smul hi.le
  have hX2 := w.succ_succ_smul hi
  have hp : P.proj (prodUpTo ψ (i + 1) • A (i + 1)) (prodUpTo ψ 0 • A 0) =
      P.proj (prodUpTo ψ (i + 1) • A (i + 1)) (prodUpTo ψ i • A i) := (hc.proj_first hi).2
  have hq : P.proj (prodUpTo ψ (i + 1) • A (i + 1)) (prodUpTo ψ (n + 1) • A (n + 1)) =
      P.proj (prodUpTo ψ (i + 1) • A (i + 1)) (prodUpTo ψ (i + 2) • A (i + 2)) :=
    (hc.proj_last hi).2
  rw [e0] at hp
  rw [w.cyc] at hq
  change P.parityOf (A (i + 1)) (P.proj (A (i + 1)) (A i))
    (P.proj (A (i + 1)) (ψ (i + 1) • A (i + 2))) (A 0) (prodUpTo ψ (n + 1) • A 0) = 1
  unfold parityOf
  refine (finsum_eq_single _ (prodUpTo ψ i • A (i + 1)) ?_).trans ?_
  · intro W hW
    refine bit_of_not fun h => ?_
    have hd := P.dist_of_hit h
    obtain ⟨g, hg, -⟩ := h
    have hf : R < P.far W (A 0) (prodUpTo ψ (n + 1) • A 0) := by
      unfold ProjectionSystem.far
      rw [hd]
      exact w.long i hi
    have hne : ∀ j ≤ n + 1, W ≠ prodUpTo ψ j • A j := by
      intro j hj hj'
      have h1 : ((prodUpTo ψ j)⁻¹ * g) • A (i + 1) = A j := by
        rw [mul_smul, ← hg, hj', inv_smul_smul]
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · have h2 := w.orb (i + 1) hi j (by omega) _ h1
        apply hW
        rw [hj', ← h2]
        exact hX1
      · rw [heq, w.cyc] at h1
        have h2 := w.orb (i + 1) hi 0 (Nat.zero_le _) _ h1
        omega
    have hf' : 2 * P.bound < P.far W (prodUpTo ψ 0 • A 0) (prodUpTo ψ (n + 1) • A (n + 1)) := by
      rw [e0, w.cyc]
      exact w.le.trans_lt hf
    obtain ⟨j, hj, hj'⟩ := hc.exists_between hne hf'
    have h1 : P.far W (prodUpTo ψ j • A j) (prodUpTo ψ (j + 1) • A (j + 1)) =
        P.far W (prodUpTo ψ 0 • A 0) (prodUpTo ψ (n + 1) • A (n + 1)) := hj'
    rw [w.succ_smul hj, e0] at h1
    have h2 : P.far W (A 0) (prodUpTo ψ (n + 1) • A (n + 1)) =
        P.far W (A 0) (prodUpTo ψ (n + 1) • A 0) := by rw [w.cyc]
    have h3 := P.far_smul (prodUpTo ψ j) ((prodUpTo ψ j)⁻¹ • W) (A j) (A (j + 1))
    rw [smul_inv_smul] at h3
    have h4 := w.near j hj ((prodUpTo ψ j)⁻¹ • W)
      (fun h => hne j (by omega) (by rw [← h, smul_inv_smul]))
      (fun h => hne (j + 1) (by omega) (by rw [w.succ_smul hj, ← h, smul_inv_smul]))
    linarith
  · refine bit_of_hit ⟨prodUpTo ψ i, rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [← hX1, hp, hX1, P.proj_smul]
    · rw [← hX1, hq, hX1, hX2, P.proj_smul]

theorem Word.bound_nonneg (w : P.Word n A ψ R) : 0 ≤ P.bound :=
  P.bound_nonneg (w.chain.ne 0 (Nat.zero_le _))

theorem Word.smul_ne (w : P.Word n A ψ R) (i : Fin n) (c g : H) :
    g • A (i.1 + 1) ≠ c • A 0 := by
  intro h
  have h1 : (c⁻¹ * g) • A (i.1 + 1) = A 0 := by rw [mul_smul, h, inv_smul_smul]
  have h2 := w.orb (i.1 + 1) i.2 0 (Nat.zero_le _) _ h1
  omega

/-- The unit has parity zero. -/
theorem Word.parity_one (w : P.Word n A ψ R) (i : Fin n) : P.parity n A ψ 1 i = 0 := by
  have hs : ∀ g : H, g • A (i.1 + 1) ≠ A 0 := fun g h =>
    w.smul_ne i 1 g (h.trans (one_smul H (A 0)).symm)
  have h1 := P.parityOf_add (X := A 0) (Y := A 0) (Z := A 0)
    (w.le.trans_lt (w.long i.1 i.2)) w.bound_nonneg hs hs hs fun g hg => hg.xy rfl
  rw [CharTwo.add_self_eq_zero] at h1
  unfold parity
  rw [one_smul]
  exact h1

/-- The parities of a product are the sums of the parities, except at most six of them. -/
theorem Word.card_defect_le (w : P.Word n A ψ R) (a b : H) :
    (Finset.univ.filter fun i : Fin n =>
      P.parity n A ψ (a * b) i ≠ P.parity n A ψ a i + P.parity n A ψ b i).card ≤ 6 := by
  classical
  have key : ∀ i : Fin n, ∃ W,
      P.parity n A ψ (a * b) i ≠ P.parity n A ψ a i + P.parity n A ψ b i →
        (∃ g : H, W = g • A (i.1 + 1)) ∧ P.Bad (A 0) (a • A 0) ((a * b) • A 0) W := by
    intro i
    by_cases hW : ∃ g : H, P.Bad (A 0) (a • A 0) ((a * b) • A 0) (g • A (i.1 + 1))
    · obtain ⟨g, hg⟩ := hW
      exact ⟨g • A (i.1 + 1), fun _ => ⟨⟨g, rfl⟩, hg⟩⟩
    · refine ⟨A 0, fun hi => absurd ?_ hi⟩
      have hb : P.parity n A ψ b i = P.parityOf (A (i.1 + 1)) (P.proj (A (i.1 + 1)) (A i.1))
          (P.proj (A (i.1 + 1)) (ψ (i.1 + 1) • A (i.1 + 2))) (a • A 0) ((a * b) • A 0) := by
        unfold parity
        rw [mul_smul, P.parityOf_smul]
      rw [hb]
      unfold parity
      exact P.parityOf_add (w.le.trans_lt (w.long i.1 i.2)) w.bound_nonneg
        (fun g h => w.smul_ne i 1 g (h.trans (one_smul H (A 0)).symm)) (w.smul_ne i a)
        (w.smul_ne i (a * b)) fun g hg => hW ⟨g, hg⟩
  choose F hF using key
  rw [← Finset.card_image_of_injOn (f := F)]
  · refine P.card_bad_le (X := A 0) (Y := a • A 0) (Z := (a * b) • A 0) _ fun W hW => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hW
    exact (hF i (Finset.mem_filter.1 hi).2).2
  · intro i hi j hj hij
    obtain ⟨g, hg⟩ := (hF i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2).1
    obtain ⟨g', hg'⟩ := (hF j (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2).1
    have h1 : (g'⁻¹ * g) • A (i.1 + 1) = A (j.1 + 1) := by
      rw [mul_smul, ← hg, hij, hg', inv_smul_smul]
    have h2 := w.orb (i.1 + 1) i.2 (j.1 + 1) j.2 _ h1
    exact Fin.ext (by omega)

variable (P) in
/-- `n + 1` lines in different orbits, each with an element that fixes it as a set and whose powers
move every other line as far as we like, seen from it. For surfaces the lines are quasi-axes of
independent pseudo-Anosov maps in the curve graph. -/
structure Lines (n : ℕ) where
  /-- The lines. -/
  line : Fin (n + 1) → Ω
  /-- The elements that move along the lines. -/
  move : Fin (n + 1) → H
  move_smul : ∀ i, move i • line i = line i
  orbits : ∀ i j (g : H), g • line i = line j → i = j
  escape : ∀ i X Z, X ≠ line i → Z ≠ line i → ∀ R, ∃ m : ℕ, R < P.far (line i) X (move i ^ m • Z)

theorem Lines.exists_word (L : P.Lines n) (hn : 0 < n) : ∃ (A : ℕ → Ω) (ψ : ℕ → H) (R : ℝ),
    P.Word n A ψ R ∧ A 0 = L.line 0 ∧ ∀ j, ψ j ∈ Subgroup.closure (Set.range L.move) := by
  obtain ⟨A, hA, hA'⟩ : ∃ A : ℕ → Ω, (∀ j (h : j < n + 1), A j = L.line ⟨j, h⟩) ∧
      A (n + 1) = L.line 0 :=
    ⟨fun j => if h : j < n + 1 then L.line ⟨j, h⟩ else L.line 0, fun j h => dif_pos h,
      dif_neg (lt_irrefl _)⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℕ → H, (∀ j (h : j < n + 1), v j = L.move ⟨j, h⟩) ∧
      ∀ j, ¬ j < n + 1 → v j = 1 :=
    ⟨fun j => if h : j < n + 1 then L.move ⟨j, h⟩ else 1, fun j h => dif_pos h,
      fun j h => dif_neg h⟩
  have h0 : A 0 = L.line 0 := hA 0 (Nat.succ_pos n)
  have hcyc : A (n + 1) = A 0 := hA'.trans h0.symm
  have orb : ∀ i ≤ n, ∀ j ≤ n, ∀ g : H, g • A i = A j → i = j := by
    intro i hi j hj g h
    rw [hA i (by omega), hA j (by omega)] at h
    exact congrArg Fin.val (L.orbits _ _ g h)
  have hne : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → A i ≠ A j := fun i hi j hj hij h =>
    hij (orb i hi j hj 1 (by rw [one_smul]; exact h))
  have hnext : ∀ j < n, A (j + 2) ≠ A (j + 1) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | heq
    · exact hne _ (by omega) _ (by omega) (by omega)
    · have e : j + 2 = n + 1 := by omega
      rw [e, hcyc]
      exact hne _ (by omega) _ (by omega) (by omega)
  have fixv : ∀ j, v j • A j = A j := by
    intro j
    by_cases h : j < n + 1
    · rw [hv j h, hA j h]
      exact L.move_smul _
    · rw [hv' j h, one_smul]
  have memv : ∀ j, v j ∈ Subgroup.closure (Set.range L.move) := by
    intro j
    by_cases h : j < n + 1
    · rw [hv j h]
      exact Subgroup.subset_closure ⟨_, rfl⟩
    · rw [hv' j h]
      exact Subgroup.one_mem _
  choose r hr using fun j => P.exists_far_le (A j) (A (j + 1))
  obtain ⟨R0, hR0⟩ := ((Set.finite_Iic n).image r).bddAbove
  have esc : ∀ j, ∃ m : ℕ, ∀ i < n, j = i + 1 →
      max (2 * P.bound) R0 < P.far (A j) (A i) (v j ^ m • A (j + 1)) := by
    intro j
    by_cases h : ∃ i < n, j = i + 1
    · obtain ⟨i, hi, rfl⟩ := h
      have hj : i + 1 < n + 1 := by omega
      have h1 : A i ≠ L.line ⟨i + 1, hj⟩ := by
        rw [← hA (i + 1) hj]
        exact hne _ (by omega) _ (by omega) (by omega)
      have h2 : A (i + 1 + 1) ≠ L.line ⟨i + 1, hj⟩ := by
        rw [← hA (i + 1) hj]
        exact hnext i hi
      obtain ⟨m, hm⟩ := L.escape ⟨i + 1, hj⟩ _ _ h1 h2 (max (2 * P.bound) R0)
      refine ⟨m, fun i' _ he => ?_⟩
      have he' : i' = i := by omega
      rw [he', hv (i + 1) hj, hA (i + 1) hj]
      exact hm
    · exact ⟨0, fun i hi he => absurd ⟨i, hi, he⟩ h⟩
  choose m hm using esc
  refine ⟨A, fun j => v j ^ m j, max (2 * P.bound) R0, ⟨hn, hcyc, orb, ?_, le_max_left _ _,
    ?_, ?_⟩, h0, fun j => Subgroup.pow_mem _ (memv j) _⟩
  · intro j _
    exact MulAction.mem_stabilizer_iff.1
      (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 (fixv j)) _)
  · intro j hj W h1 h2
    exact (hr j W h1 h2).trans ((hR0 ⟨j, hj, rfl⟩).trans (le_max_right _ _))
  · intro j hj
    exact hm (j + 1) j hj rfl

/-- **`n` patterns at the same time.** -/
theorem Lines.exists_parity (L : P.Lines n) : ∃ (Q : H → Fin n → ZMod 2) (f : H),
    f ∈ Subgroup.closure (Set.range L.move) ∧ (∀ i, Q f i = 1) ∧
    (∀ g h : H, g • L.line 0 = h • L.line 0 → Q g = Q h) ∧ Q 1 = 0 ∧
    ∀ a b, (Finset.univ.filter fun i => Q (a * b) i ≠ Q a i + Q b i).card ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    refine ⟨fun _ _ => 0, 1, Subgroup.one_mem _, fun i => i.elim0, fun _ _ _ => rfl, rfl,
      fun a b => ?_⟩
    exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
  · obtain ⟨A, ψ, R, w, hA, hψ⟩ := L.exists_word hn
    refine ⟨P.parity n A ψ, prodUpTo ψ (n + 1), prodUpTo_mem hψ _, w.parity_eq_one, ?_,
      funext w.parity_one, w.card_defect_le⟩
    intro g h hgh
    rw [← hA] at hgh
    funext i
    unfold parity
    rw [hgh]

end ProjectionSystem

end GroupApproximation.LochNess

import GroupApproximation.KassabovPak.Cheeger
import GroupApproximation.KassabovPak.Speed

/-!
# Two conjectures of Kassabov and Pak are false

The statements, the printed words and the question of the sign are in `Statement.lean`.

* `cheegerExample`: `F₂ × F₂` with eight generators, `N` the second factor, and
  `φ(G, S) = φ(G/N, S′) = 1/2`.
* `speedExample`: `F₂ × F₂` with twenty generators, `N` the second factor, and
  `σ(G, S) = σ(G/N, S′) = 1/2`.
* `not_conjecture62` and `not_conjecture65`: the two conjectures, as we read them, are false.
  The other six theorems at the end treat the printed forms, and sets without repetition.

`N` is finitely generated and not amenable. Nothing is assumed. We found no earlier answer. No
human expert has reviewed this.
-/

open Filter Topology

namespace KassabovPak

/-! ### Both examples at once -/

section Transfer

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq G]

theorem cheeger_listOf_image {s : ι → G} (hs : Function.Injective s) :
    cheeger (listOf (Finset.univ.image s)) = cheeger s := by
  obtain ⟨e, he⟩ := exists_equiv_image hs
  have h : (fun i => listOf (Finset.univ.image s) (e i)) = s := funext he
  have h1 := cheeger_equiv e (listOf (Finset.univ.image s))
  rw [h] at h1
  exact h1.symm

theorem cheeger_proj_listOf_image {s : ι → G} (hs : Function.Injective s)
    (N : Subgroup G) [N.Normal] :
    cheeger (proj N (listOf (Finset.univ.image s))) = cheeger (proj N s) := by
  obtain ⟨e, he⟩ := exists_equiv_image hs
  have h : (fun i => proj N (listOf (Finset.univ.image s)) (e i)) = proj N s :=
    funext fun i => congrArg (fun g : G => (g : G ⧸ N)) (he i)
  have h1 := cheeger_equiv e (proj N (listOf (Finset.univ.image s)))
  rw [h] at h1
  exact h1.symm

theorem meanLength_listOf_image {s : ι → G} (hs : Function.Injective s) (n : ℕ) :
    meanLength (listOf (Finset.univ.image s)) n = meanLength s n := by
  obtain ⟨e, he⟩ := exists_equiv_image hs
  have h : (fun i => listOf (Finset.univ.image s) (e i)) = s := funext he
  have h1 := meanLength_equiv e (listOf (Finset.univ.image s)) n
  rw [h] at h1
  exact h1.symm

theorem meanLength_proj_listOf_image {s : ι → G} (hs : Function.Injective s)
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    meanLength (proj N (listOf (Finset.univ.image s))) n = meanLength (proj N s) n := by
  obtain ⟨e, he⟩ := exists_equiv_image hs
  have h : (fun i => proj N (listOf (Finset.univ.image s)) (e i)) = proj N s :=
    funext fun i => congrArg (fun g : G => (g : G ⧸ N)) (he i)
  have h1 := meanLength_equiv e (proj N (listOf (Finset.univ.image s))) n
  rw [h] at h1
  exact h1.symm

end Transfer

section Examples

variable {μ : Type} {s : Letter × μ → G2}

theorem proj_eq (hs : ∀ p, (s p).1 = letter p.1) :
    proj kernel s = fun p => quotientLetter p.1 :=
  funext (proj_eq_quotientLetter hs)

theorem projSet_eq [Fintype μ] [Nonempty μ] [DecidableEq (G2 ⧸ kernel)]
    (hs : ∀ p, (s p).1 = letter p.1) :
    projSet kernel (Finset.univ.image s) = Finset.univ.image quotientLetter :=
  projSet_image kernel s quotientLetter Prod.fst Prod.fst_surjective
    (proj_eq_quotientLetter hs)

theorem notMem_kernel [Fintype μ] (hs : ∀ p, (s p).1 = letter p.1) :
    ∀ x ∈ Finset.univ.image s, x ∉ kernel := by
  intro x hx h
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
  exact letter_ne_one p.1 ((hs p).symm.trans (MonoidHom.mem_ker.mp h))

end Examples

/-- The example for the Cheeger constant. -/
theorem cheegerExample : CheegerExample := by
  classical
  have h1 : (1 : ℝ) / 2 ≤ cheeger quotientLetter :=
    half_le_cheeger_letter.trans (cheeger_map_le toF2 quotientLetter)
  have h2 : cheeger (proj kernel rider) = cheeger quotientLetter := by
    rw [proj_eq rider_fst]
    exact cheeger_comp (Equiv.refl (Letter × Bool)) quotientLetter
  have h3 : cheeger (proj kernel rider) ≤ cheeger rider := cheeger_proj_le rider kernel
  have h4 : cheeger rider = 1 / 2 := by
    refine le_antisymm cheeger_rider_le ?_
    rw [h2] at h3
    exact h1.trans h3
  have h5 : cheeger quotientLetter = 1 / 2 := by
    refine le_antisymm ?_ h1
    rw [← h2, ← h4]
    exact h3
  refine ⟨G2, _, Finset.univ.image rider, kernel, inferInstance,
    isSymmGen_rider.listOf_image rider_injective, notMem_kernel rider_fst, kernel_fg,
    kernel_not_isAmenable, ?_, ?_, ?_⟩
  · rw [cheeger_listOf_image rider_injective, h4]
  · rw [cheeger_proj_listOf_image rider_injective, h2, h5]
  · rw [projSet_eq rider_fst, cheeger_listOf_image quotientLetter_injective, h5]

/-- The example for the speed. -/
theorem speedExample : SpeedExample := by
  classical
  have h1 : ∀ n : ℕ, (n : ℝ) / 2 ≤ meanLength quotientLetter n := fun n =>
    (half_le_meanLength_letter n).trans (meanLength_map_le toF2 quotientLetter n)
  have h2 : ∀ n : ℕ, meanLength (proj kernel passenger) n = meanLength quotientLetter n := by
    intro n
    rw [proj_eq passenger_fst]
    exact meanLength_comp (Equiv.refl (Letter × Option Letter)) quotientLetter n
  have h3 : ∀ n : ℕ, meanLength quotientLetter n ≤ meanLength passenger n := by
    intro n
    rw [← h2]
    exact meanLength_map_le (QuotientGroup.mk' kernel) passenger n
  have h4 : Tendsto (fun n : ℕ => meanLength passenger n / n) atTop (𝓝 (1 / 2)) :=
    tendsto_half (fun n => (h1 n).trans (h3 n)) meanLength_passenger_le
  have h5 : Tendsto (fun n : ℕ => meanLength quotientLetter n / n) atTop (𝓝 (1 / 2)) :=
    tendsto_half h1 fun n => (h3 n).trans (meanLength_passenger_le n)
  refine ⟨G2, _, Finset.univ.image passenger, kernel, inferInstance,
    isSymmGen_passenger.listOf_image passenger_injective, notMem_kernel passenger_fst,
    kernel_fg, kernel_not_isAmenable, ?_, ?_, ?_⟩
  · simpa only [meanLength_listOf_image passenger_injective] using h4
  · simpa only [meanLength_proj_listOf_image passenger_injective, h2] using h5
  · rw [projSet_eq passenger_fst]
    simpa only [meanLength_listOf_image quotientLetter_injective] using h5

/-! ### From sets to lists `s₁, …, s_k` -/

/-- The example for the Cheeger constant, with an ordered generating set of size `k`. -/
theorem cheegerExample_list : ∃ (G : Type) (_ : Group G) (k : ℕ) (s : Fin k → G)
    (N : Subgroup G) (_ : N.Normal), IsSymmGen s ∧ N.FG ∧ ¬ IsAmenable N ∧
      cheeger s = cheeger (proj N s) := by
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, h6, -⟩ := cheegerExample
  have e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨G, hG, Fintype.card S, fun i => listOf S (e i), N, hN, h1.equiv e, h3, h4, ?_⟩
  have h7 : cheeger (fun i => listOf S (e i)) = cheeger (listOf S) := cheeger_equiv e _
  have h8 : cheeger (proj N fun i => listOf S (e i)) = cheeger (proj N (listOf S)) :=
    cheeger_equiv e (proj N (listOf S))
  rw [h7, h8, h5, h6]

/-- The example for the speed, with an ordered generating set of size `k`. -/
theorem speedExample_list : ∃ (G : Type) (_ : Group G) (k : ℕ) (s : Fin k → G)
    (N : Subgroup G) (_ : N.Normal), IsSymmGen s ∧ N.FG ∧ ¬ IsAmenable N ∧
      speed s = speed (proj N s) := by
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, h6, -⟩ := speedExample
  have e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨G, hG, Fintype.card S, fun i => listOf S (e i), N, hN, h1.equiv e, h3, h4, ?_⟩
  have h7 : (fun n : ℕ => meanLength (fun i => listOf S (e i)) n / (n : ℝ)) =
      fun n : ℕ => meanLength (listOf S) n / (n : ℝ) :=
    funext fun n => by rw [meanLength_equiv e (listOf S) n]
  have h8 : (fun n : ℕ => meanLength (proj N fun i => listOf S (e i)) n / (n : ℝ)) =
      fun n : ℕ => meanLength (proj N (listOf S)) n / (n : ℝ) :=
    funext fun n =>
      congrArg (fun r : ℝ => r / (n : ℝ)) (meanLength_equiv e (proj N (listOf S)) n)
  have h9 : speed (fun i => listOf S (e i)) = 1 / 2 := by
    unfold speed
    rw [h7]
    exact h5.limUnder_eq
  have h10 : speed (proj N fun i => listOf S (e i)) = 1 / 2 := by
    unfold speed
    rw [h8]
    exact h6.limUnder_eq
  rw [h9, h10]

/-! ### The conjectures are false -/

/-- **Conjecture 6.2 of Kassabov and Pak, as we read it, is false.** -/
theorem not_conjecture62 : ¬ Conjecture62 := by
  intro h
  obtain ⟨G, hG, k, s, N, hN, h1, h2, h3, h4⟩ := cheegerExample_list
  exact absurd ((h G k s h1 N h2).mpr h3) (by rw [h4]; exact lt_irrefl _)

/-- **Conjecture 6.5 of Kassabov and Pak, as we read it, is false.** -/
theorem not_conjecture65 : ¬ Conjecture65 := by
  intro h
  obtain ⟨G, hG, k, s, N, hN, h1, h2, h3, h4⟩ := speedExample_list
  exact absurd (h G k s h1 N h2 h3) (by rw [h4]; exact lt_irrefl _)

/-- Conjecture 6.2 with the printed sign is false. -/
theorem not_conjecture62AsPrinted : ¬ Conjecture62AsPrinted := by
  intro h
  obtain ⟨G, hG, k, s, N, hN, h1, h2, h3, h4⟩ := cheegerExample_list
  exact absurd ((h G k s h1 N h2).mpr h3) (by rw [h4]; exact lt_irrefl _)

/-- Conjecture 6.5 with the printed sign is false. -/
theorem not_conjecture65AsPrinted : ¬ Conjecture65AsPrinted := by
  intro h
  obtain ⟨G, hG, k, s, N, hN, h1, h2, h3, h4⟩ := speedExample_list
  exact absurd (h G k s h1 N h2 h3) (by rw [h4]; exact lt_irrefl _)

/-- Conjecture 6.2, as we read it, is false for generating sets without repetition. -/
theorem not_conjecture62Set : ¬ Conjecture62Set := by
  intro h
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, -, h7⟩ := cheegerExample
  exact absurd ((h G S h1 N h3).mpr h4) (by rw [h5, h7]; exact lt_irrefl _)

/-- Conjecture 6.5, as we read it, is false for generating sets without repetition. -/
theorem not_conjecture65Set : ¬ Conjecture65Set := by
  intro h
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, -, h7⟩ := speedExample
  have e1 : speed (listOf S) = 1 / 2 := h5.limUnder_eq
  have e2 : speed (listOf (projSet N S)) = 1 / 2 := h7.limUnder_eq
  exact absurd (h G S h1 N h3 h4) (by rw [e1, e2]; exact lt_irrefl _)

/-- Conjecture 6.2 with the printed sign is false for generating sets without repetition. -/
theorem not_conjecture62SetAsPrinted : ¬ Conjecture62SetAsPrinted := by
  intro h
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, -, h7⟩ := cheegerExample
  exact absurd ((h G S h1 N h3).mpr h4) (by rw [h5, h7]; exact lt_irrefl _)

/-- Conjecture 6.5 with the printed sign is false for generating sets without repetition. -/
theorem not_conjecture65SetAsPrinted : ¬ Conjecture65SetAsPrinted := by
  intro h
  obtain ⟨G, hG, S, N, hN, h1, -, h3, h4, h5, -, h7⟩ := speedExample
  have e1 : speed (listOf S) = 1 / 2 := h5.limUnder_eq
  have e2 : speed (listOf (projSet N S)) = 1 / 2 := h7.limUnder_eq
  exact absurd (h G S h1 N h3 h4) (by rw [e1, e2]; exact lt_irrefl _)

end KassabovPak

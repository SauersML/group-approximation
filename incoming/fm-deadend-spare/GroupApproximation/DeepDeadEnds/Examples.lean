import GroupApproximation.DeepDeadEnds.Question92

/-!
# Tests of the definitions

Each definition is tried on objects where the answer is known, at least one
where it holds and one where it fails, so that a definition that is accidentally always true or
always false is caught.

* `wordLength`: the number `k` has length `|k|` in the integers with the generator `1`.
* `ball`: the ball of radius `-1` is empty, the ball of radius `0` contains the neutral element.
* `InInfiniteComponent`: fails in finite groups, holds in the whole Cayley graph of an infinite
  group.
* `retreatDepth` and `HasBoundedRetreatDepth`: the retreat depth is `0` everywhere in the integers
  with the generator `1`; it is unbounded for the group of the theorem.
* `far_lamp_criterion`: its hypotheses hold for lamps on the free group with two generators. They
  fail if the acting group is finitely generated and different sets of lamps are always different
  elements, as in the lamplighter groups.
-/

namespace DeadEnds

open SimpleGraph

/-! ### Balls and components -/

example {G : Type*} [Group G] (S : Set G) : (1 : G) ∈ ball S 0 := by
  change (wordLength S (1 : G) : ℤ) ≤ 0
  rw [wordLength_one]
  exact le_rfl

example {G : Type*} [Group G] (S : Set G) (g : G) : g ∉ ball S (-1) := by
  intro h
  have h1 : (wordLength S g : ℤ) ≤ -1 := h
  omega

/-- In a finite group there is no infinite component. -/
example {G : Type*} [Group G] [Finite G] (S A : Set G) (g : G) : ¬ InInfiniteComponent S A g := by
  rintro ⟨h, h1⟩
  exact h1 (Set.toFinite _)

/-- In an infinite group each element lies in an infinite component of the complement of the empty
ball `B(-1)`. -/
example {G : Type*} [Group G] [Infinite G] (S : Set G) (hS : Subgroup.closure S = ⊤) (g : G) :
    InInfiniteComponent S (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ g :=
  inInfiniteComponent_wordLength hS g

/-! ### The integers -/

/-- The number `k`, as an element of the integers written multiplicatively. -/
def num (k : ℤ) : Multiplicative ℤ := Multiplicative.ofAdd k

lemma num_add (j k : ℤ) : num (j + k) = num j * num k := rfl

lemma num_neg (k : ℤ) : num (-k) = (num k)⁻¹ := rfl

lemma num_injective : Function.Injective num := Multiplicative.ofAdd.injective

lemma exists_num (g : Multiplicative ℤ) : ∃ k, g = num k := ⟨Multiplicative.toAdd g, rfl⟩

lemma isLetter_num {e : ℤ} (he : e = 1 ∨ e = -1) : IsLetter {num 1} (num e) := by
  rcases he with rfl | rfl
  · exact Or.inl (Set.mem_singleton _)
  · refine Or.inr ?_
    rw [num_neg, inv_inv]
    exact Set.mem_singleton _

lemma closure_num : Subgroup.closure {num 1} = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨k, hk⟩ := exists_num g
  have h1 : num (1 * k) = num 1 ^ k := Int.ofAdd_mul 1 k
  have h2 : num 1 ∈ Subgroup.closure {num 1} := Subgroup.subset_closure (Set.mem_singleton _)
  have h3 : num 1 ^ k ∈ Subgroup.closure {num 1} := Subgroup.zpow_mem _ h2 k
  rw [one_mul] at h1
  rw [hk, h1]
  exact h3

lemma exists_sum : ∀ l : List (Multiplicative ℤ), (∀ s ∈ l, IsLetter {num 1} s) →
    ∃ k : ℤ, l.prod = num k ∧ k ≤ l.length ∧ -k ≤ l.length
  | [], _ => ⟨0, rfl, le_rfl, le_rfl⟩
  | s :: l, h => by
    obtain ⟨k, h1, h2, h3⟩ := exists_sum l fun t ht => h t (List.mem_cons_of_mem s ht)
    obtain ⟨e, he, h4⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ s = num e := by
      rcases h s List.mem_cons_self with h5 | h5
      · exact ⟨1, Or.inl rfl, Set.mem_singleton_iff.1 h5⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [num_neg, ← Set.mem_singleton_iff.1 h5, inv_inv]
    refine ⟨e + k, by rw [List.prod_cons, h1, h4, num_add], ?_, ?_⟩ <;>
      rw [List.length_cons] <;> push_cast <;> omega

/-- The length of `e m` is `m`, for `e = 1` and `e = -1`. -/
lemma wordLength_num {e : ℤ} (he : e = 1 ∨ e = -1) (m : ℕ) :
    wordLength {num 1} (num (e * m)) = m := by
  refine le_antisymm ?_ ?_
  · induction m with
    | zero =>
      have h1 : num (e * (0 : ℕ)) = 1 := by
        rw [Nat.cast_zero, mul_zero]
        rfl
      rw [h1, wordLength_one]
    | succ m ih =>
      have h1 : num (e * (m + 1 : ℕ)) = num (e * m) * num e := by
        rw [← num_add]
        congr 1
        push_cast
        ring
      have h2 := wordLength_mul_le closure_num (num (e * m)) (num e)
      have h3 := wordLength_letter_le (isLetter_num he)
      rw [h1]
      omega
  · obtain ⟨l, h1, h2, h3⟩ := exists_geodesic closure_num (num (e * m))
    obtain ⟨k, h4, h5, h6⟩ := exists_sum l h1
    have h7 : k = e * m := num_injective (h4.symm.trans h2)
    rcases he with rfl | rfl <;> omega

/-- The integers with the generator `1`: the retreat depth of every element is `0`. -/
theorem retreatDepth_num (g : Multiplicative ℤ) : retreatDepth {num 1} g = 0 := by
  obtain ⟨e, m, he, rfl⟩ : ∃ (e : ℤ) (m : ℕ), (e = 1 ∨ e = -1) ∧ g = num (e * m) := by
    obtain ⟨k, hk⟩ := exists_num g
    rw [hk]
    by_cases h0 : 0 ≤ k
    · exact ⟨1, k.toNat, Or.inl rfl, congrArg num (by omega)⟩
    · exact ⟨-1, (-k).toNat, Or.inr rfl, congrArg num (by omega)⟩
  refine Nat.le_zero.1 (Nat.sInf_le ?_)
  change InInfiniteComponent {num 1} (ball {num 1}
    ((wordLength {num 1} (num (e * m)) : ℤ) - (0 : ℕ) - 1))ᶜ (num (e * m))
  rw [wordLength_num he]
  generalize hA : (ball {num 1} ((m : ℤ) - (0 : ℕ) - 1))ᶜ = A
  have h1 : ∀ j : ℕ, num (e * (m + j : ℕ)) ∈ A := by
    intro j
    rw [← hA]
    refine (Set.mem_compl_iff _ _).2 fun h2 => ?_
    have h3 : (wordLength {num 1} (num (e * (m + j : ℕ))) : ℤ) ≤ (m : ℤ) - (0 : ℕ) - 1 := h2
    rw [wordLength_num he] at h3
    omega
  have h2 : ∀ j : ℕ, ((mulCayley {num 1}).induce A).Reachable
      ⟨num (e * (m + j : ℕ)), h1 j⟩ ⟨num (e * (m + 0 : ℕ)), h1 0⟩ := by
    intro j
    induction j with
    | zero => exact Reachable.refl _
    | succ j ih =>
      refine Reachable.trans (Adj.reachable (Adj.symm ?_)) ih
      have h3 : num (e * (m + (j + 1) : ℕ)) = num (e * (m + j : ℕ)) * num e := by
        rw [← num_add]
        congr 1
        push_cast
        ring
      have h4 : num e ≠ 1 := by
        intro h5
        have h6 : e = 0 := num_injective h5
        omega
      refine induce_adj.2 ?_
      change (mulCayley {num 1}).Adj (num (e * (m + j : ℕ))) (num (e * (m + (j + 1) : ℕ)))
      rw [h3]
      exact adj_mul (isLetter_num he) h4
  refine ⟨h1 0, Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => (⟨num (e * (m + j : ℕ)), h1 j⟩ : A)) ?_ ?_⟩
  · intro i j hij
    have h3 : e * (m + i : ℕ) = e * (m + j : ℕ) := num_injective (congrArg Subtype.val hij)
    rcases he with rfl | rfl <;> omega
  · intro j
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact h2 j

/-- The integers have bounded retreat depth for the generating set `{1}`. -/
example : Subgroup.closure {num 1} = ⊤ ∧ HasBoundedRetreatDepth {num 1} :=
  ⟨closure_num, 0, fun g => (retreatDepth_num g).le⟩

/-! ### The hypotheses of the criterion -/

/-- The hypotheses of `far_lamp_criterion` can be satisfied. -/
example : ∃ (L : Type) (_ : CommGroup L) (φ : FreeGroup Bool →* MulAut L) (a : L), a * a = 1 ∧
    (∀ n : L, ∃ A : Finset (FreeGroup Bool), ∏ h ∈ A, φ h a = n) ∧
    ∀ T : Set (FreeGroup Bool), T.Finite → Subgroup.closure T = ⊤ →
      ∃ K : ℕ, ∀ (D : Finset (FreeGroup Bool)) (R : ℕ),
        ∃ (x : L) (p : Finset (FreeGroup Bool) → FreeGroup Bool → FreeGroup Bool),
          ∀ A ⊆ D, ∀ w, wordLength T w = R →
            φ (p A w) a * ∏ h ∈ A, φ h a = x ∧
            wordLength T w + wordLength T (w⁻¹ * p A w) ≤ wordLength T (p A w) + K ∧
            ∀ B : Finset (FreeGroup Bool), ∏ h ∈ B, φ h a = x →
              ∃ h ∈ B, wordLength T (p A w) ≤ wordLength T h + K :=
  ⟨Pattern, inferInstance, act, lamp, lamp_mul_lamp, exists_prod_lamp,
    fun _ hfin hT => exists_far_lamps hfin hT⟩

/-- The last hypothesis of `far_lamp_criterion` fails if different finite sets of lamps are always
different elements, as in the lamplighter groups: no set of lamps can be traded. -/
example {L Q : Type*} [CommGroup L] [Group Q] (φ : Q →* MulAut L) (a : L) (ha : a * a = 1)
    (hinj : ∀ A B : Finset Q, ∏ h ∈ A, φ h a = ∏ h ∈ B, φ h a → A = B) (T : Set Q) :
    ¬ ∃ K : ℕ, ∀ (D : Finset Q) (R : ℕ), ∃ (x : L) (p : Finset Q → Q → Q),
      ∀ A ⊆ D, ∀ w, wordLength T w = R →
        φ (p A w) a * ∏ h ∈ A, φ h a = x ∧
        wordLength T w + wordLength T (w⁻¹ * p A w) ≤ wordLength T (p A w) + K ∧
        ∀ B : Finset Q, ∏ h ∈ B, φ h a = x →
          ∃ h ∈ B, wordLength T (p A w) ≤ wordLength T h + K := by
  classical
  rintro ⟨K, hK⟩
  obtain ⟨x, p, hp⟩ := hK {1} 0
  have h1 := (hp ∅ (Finset.empty_subset _) 1 wordLength_one).1
  have h2 := (hp {1} (Finset.Subset.refl _) 1 wordLength_one).1
  rw [Finset.prod_empty, mul_one] at h1
  have h3 : ∏ h ∈ ({p ∅ 1} : Finset Q), φ h a = x := by
    rw [Finset.prod_singleton]
    exact h1
  by_cases h4 : p {1} 1 = 1
  · have h5 : ∏ h ∈ (∅ : Finset Q), φ h a = x := by
      rw [← h2, h4, Finset.prod_singleton, ← map_mul (φ 1), ha, map_one (φ 1), Finset.prod_empty]
    exact (Finset.singleton_nonempty _).ne_empty (hinj _ _ (h3.trans h5.symm))
  · have h5 : ∏ h ∈ ({p {1} 1, 1} : Finset Q), φ h a = x := by
      rw [Finset.prod_singleton] at h2
      rw [Finset.prod_pair h4]
      exact h2
    have h6 := congrArg Finset.card (hinj _ _ (h3.trans h5.symm))
    rw [Finset.card_singleton, Finset.card_pair h4] at h6
    omega

/-! ### A finite generating set with unbounded retreat depth -/

/-- There are an infinite group and a finite generating set with unbounded retreat depth. The
statement of the theorem would be empty if the group had no finite generating set. -/
example : ∃ (G : Type) (_ : Group G) (S : Finset G), Infinite G ∧
    Subgroup.closure (S : Set G) = ⊤ ∧ ¬ HasBoundedRetreatDepth (S : Set G) := by
  obtain ⟨G, hG, h1, h2, h3⟩ := some_group_never_has_bounded_retreat_depth
  obtain ⟨S, h4, h5⟩ := Group.fg_iff.1 h2
  have h6 : Subgroup.closure ((h5.toFinset : Finset G) : Set G) = ⊤ := by
    rw [h5.coe_toFinset]
    exact h4
  exact ⟨G, hG, h5.toFinset, h1, h6, h3 _ h6⟩

end DeadEnds

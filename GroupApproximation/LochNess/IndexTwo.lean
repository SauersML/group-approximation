import GroupApproximation.LochNess.Lines
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Finset.Basic

/-!
# All rings together: subgroups of index 2

For every `k` let a group `H` act on lines with exact projections, with `k + 1` lines as in
`ProjectionSystem.Lines`. If one element of `H` can act on all these systems at the same time in a
prescribed way, then there is a family of subgroups of index 2 of `H`, one for each set of
0-1-sequences, all different. Each of them contains every element that fixes the base line of all
but finitely many systems. So `H` has at least as many subgroups of index 2 as there are sets of
0-1-sequences.

For the surface of infinite genus with one end, the `k`-th system comes from the `k`-th ring around
a point, and the last condition holds for mapping classes with compact support.

**What this is.** This file belongs to the algebraic half of the index two theorem for the mapping
class group of the Loch Ness monster surface. It is about abstract groups and is not yet a proof
about the surface. The four geometric inputs are assumptions of the final theorem
`exists_index_two_quotient` in `Descent.lean`: the projections with their axioms, the lines with the
elements that move along them, the infinite products over disjoint rings, and the kernel of the map
that forgets the point.
-/

namespace GroupApproximation.LochNess

/-- The families of 0-1-vectors of lengths `0, 1, 2, ...` with a bounded number of ones. -/
def boundedSupport : Submodule (ZMod 2) (∀ k : ℕ, Fin k → ZMod 2) where
  carrier := {w | ∃ C : ℕ, ∀ k, (Finset.univ.filter fun i => w k i ≠ 0).card ≤ C}
  zero_mem' := by
    refine ⟨0, fun k => ?_⟩
    exact le_of_eq (Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun i _ h => h rfl))
  add_mem' := by
    rintro v w ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun k => ?_⟩
    refine le_trans (Finset.card_le_card fun i hi => ?_)
      ((Finset.card_union_le _ _).trans (add_le_add (hC k) (hD k)))
    have h := (Finset.mem_filter.1 hi).2
    by_cases hv : v k i = 0
    · by_cases hw : w k i = 0
      · refine absurd ?_ h
        change v k i + w k i = 0
        rw [hv, hw, add_zero]
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
  smul_mem' := by
    rintro c w ⟨C, hC⟩
    refine ⟨C, fun k => le_trans (Finset.card_le_card fun i hi => ?_) (hC k)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.1 hi).2 ?_⟩
    change c * w k i = 0
    rw [h, mul_zero]

/-! ### Sets of numbers with finite intersections -/

/-- A number for the first `n` entries of a 0-1-sequence. -/
def code (x : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode (List.ofFn fun i : Fin n => x i)

theorem code_eq {x y : ℕ → Bool} {n m : ℕ} (h : code x n = code y m) :
    n = m ∧ ∀ j < n, x j = y j := by
  have h1 : (List.ofFn fun i : Fin n => x i) = List.ofFn fun i : Fin m => y i :=
    Encodable.encode_injective h
  have h2 : n = m := by
    have h3 := congrArg List.length h1
    rwa [List.length_ofFn, List.length_ofFn] at h3
  subst h2
  exact ⟨rfl, fun j hj => congrFun (List.ofFn_injective h1) ⟨j, hj⟩⟩

/-- For a finite set of sequences and one sequence `x` there is a large number that belongs to `x`
and to no other sequence of the finite set. -/
theorem exists_code (s : Finset (ℕ → Bool)) (x : ℕ → Bool) (D : ℕ) :
    ∃ k ∈ Set.range (code x), D < k ∧ ∀ y ∈ s, y ≠ x → k ∉ Set.range (code y) := by
  have h1 : ∀ y : ℕ → Bool, ∃ d, y ≠ x → y d ≠ x d := by
    intro y
    by_cases h : y = x
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨d, hd⟩ := Function.ne_iff.1 h
      exact ⟨d, fun _ => hd⟩
  choose d hd using h1
  have hinj : Function.Injective fun n => code x (s.sup d + 1 + n) := by
    intro a b hab
    have h2 := (code_eq hab).1
    omega
  obtain ⟨k, ⟨n, rfl⟩, hk⟩ := (Set.infinite_range_of_injective hinj).exists_gt D
  refine ⟨code x (s.sup d + 1 + n), ⟨_, rfl⟩, hk, fun y hy hyx => ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨h2, h3⟩ := code_eq hm
  have h4 : d y ≤ s.sup d := Finset.le_sup hy
  exact hd y hyx (h3 (d y) (by omega))

/-! ### From almost additive maps to homomorphisms -/

section Homs

variable {H : Type*} [Group H]

/-- The family of all values of the maps `Q k` at `h`. -/
def vec (Q : ∀ k : ℕ, H → Fin k → ZMod 2) (h : H) : ∀ k : ℕ, Fin k → ZMod 2 := fun k => Q k h

/-- Maps `Q k` to `(ℤ/2)ᵏ` that are additive up to `C` coordinates, for all `k` at once, give many
homomorphisms to `ℤ/2`, if for every set `I` of levels some element has all coordinates `1` on the
levels in `I` and `0` on the others. -/
theorem exists_homs (Q : ∀ k : ℕ, H → Fin k → ZMod 2) (C : ℕ)
    (hQ : ∀ k a b, (Finset.univ.filter fun i => Q k (a * b) i ≠ Q k a i + Q k b i).card ≤ C)
    (hf : ∀ I : Set ℕ, ∃ F : H, (∀ k ∈ I, ∀ i, Q k F i = 1) ∧ ∀ k ∉ I, Q k F = 0) :
    ∃ (χ : Set (ℕ → Bool) → (H →* Multiplicative (ZMod 2))) (F : (ℕ → Bool) → H),
      (∀ s x, χ s (F x) = 1 ↔ x ∉ s) ∧
      ∀ s h, (∃ m, ∀ k, m ≤ k → Q k h = 0) → χ s h = 1 := by
  classical
  let L := boundedSupport.mkQ
  have hL : ∀ w, w ∈ boundedSupport → L w = 0 := fun w hw =>
    (Submodule.Quotient.mk_eq_zero _).2 hw
  have hL' : ∀ w, L w = 0 → w ∈ boundedSupport := fun w hw =>
    (Submodule.Quotient.mk_eq_zero _).1 hw
  -- the values of the `Q k` modulo bounded support are a homomorphism
  have hq : ∀ a b, L (vec Q (a * b)) = L (vec Q a) + L (vec Q b) := by
    intro a b
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine hL _ ⟨C, fun k => le_trans (Finset.card_le_card fun i hi => ?_) (hQ k a b)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.1 hi).2 ?_⟩
    change Q k (a * b) i - (Q k a i + Q k b i) = 0
    rw [h, sub_self]
  choose F hF1 hF0 using fun x : ℕ → Bool => hf (Set.range (code x))
  -- the elements `F x` have linearly independent values
  have hv : LinearIndependent (ZMod 2) fun x => L (vec Q (F x)) := by
    rw [linearIndependent_iff']
    intro s g hg x hx
    by_contra hgx
    have h0 : L (∑ y ∈ s, g y • vec Q (F y)) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hg
    obtain ⟨D, hD⟩ := hL' _ h0
    obtain ⟨k, hkx, hkD, hk⟩ := exists_code s x D
    have hval : ∀ i, (∑ y ∈ s, g y • vec Q (F y)) k i = g x := by
      intro i
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single x]
      · change g x * Q k (F x) i = g x
        rw [hF1 x k hkx i, mul_one]
      · intro y hy hyx
        change g y * Q k (F y) i = 0
        rw [hF0 y k (hk y hy hyx)]
        exact mul_zero _
      · exact fun h => absurd hx h
    have h1 : (Finset.univ : Finset (Fin k)).card ≤ D := by
      refine le_trans (Finset.card_le_card fun i _ =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩) (hD k)
      exact fun h => hgx ((hval i).symm.trans h)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- so there are linear functionals with prescribed values on them
  have hex : ∀ s : Set (ℕ → Bool),
      ∃ l : ((∀ k : ℕ, Fin k → ZMod 2) ⧸ boundedSupport) →ₗ[ZMod 2] ZMod 2,
        ∀ x, l (L (vec Q (F x))) = if x ∈ s then 1 else 0 := by
    intro s
    obtain ⟨l, hl⟩ := LinearMap.exists_extend
      ((Module.Basis.span hv).constr (ZMod 2) fun x => if x ∈ s then (1 : ZMod 2) else 0)
    refine ⟨l, fun x => ?_⟩
    have h := LinearMap.congr_fun hl (Module.Basis.span hv x)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.coe_span_apply] at h
    exact h
  choose l hl using hex
  refine ⟨fun s => MonoidHom.mk' (fun h => Multiplicative.ofAdd (l s (L (vec Q h))))
    fun a b => by
      change Multiplicative.ofAdd (l s (L (vec Q (a * b)))) =
        Multiplicative.ofAdd (l s (L (vec Q a))) * Multiplicative.ofAdd (l s (L (vec Q b)))
      rw [hq, map_add, ofAdd_add], F, fun s x => ?_, fun s h => ?_⟩
  · change Multiplicative.ofAdd (l s (L (vec Q (F x)))) = 1 ↔ x ∉ s
    rw [ofAdd_eq_one, hl]
    by_cases hx : x ∈ s
    · rw [if_pos hx]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd hx h⟩
    · rw [if_neg hx]
      exact ⟨fun _ => hx, fun _ => rfl⟩
  · rintro ⟨m, hm⟩
    change Multiplicative.ofAdd (l s (L (vec Q h))) = 1
    rw [ofAdd_eq_one, hL (vec Q h), map_zero]
    refine ⟨m, fun k => ?_⟩
    rcases Nat.lt_or_ge k m with hk | hk
    · refine le_trans (Finset.card_le_univ _) ?_
      rw [Fintype.card_fin]
      exact hk.le
    · refine le_trans (le_of_eq (Finset.card_eq_zero.2 ?_)) (Nat.zero_le m)
      exact Finset.filter_false_of_mem fun i _ hi => hi (congrFun (hm k hk) i)

/-- A homomorphism to `ℤ/2` that is not trivial has a kernel of index 2. -/
theorem index_ker_eq_two (χ : H →* Multiplicative (ZMod 2)) {g : H} (hg : χ g ≠ 1) :
    χ.ker.index = 2 := by
  have h2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  have hs : Function.Surjective χ := by
    intro y
    by_cases hy : y = 1
    · exact ⟨1, by rw [hy, map_one]⟩
    · exact ⟨g, h2 (χ g).toAdd y.toAdd hg hy⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans (Nat.card_zmod 2)

/-- **Many subgroups of index 2.** The `k`-th system of lines has `k + 1` lines as in `Lines`. For
every choice of products `f k` of the elements that move along the lines of the `k`-th system,
some element of `H` acts on the base line of the `k`-th system as `f k`, for all `k` at once. Then
there is a family of subgroups of index 2 of `H`, one for each set of 0-1-sequences, all different,
and each of them contains every element that fixes the base lines of all but finitely many
systems. -/
theorem exists_index_two {Ω S : ℕ → Type*} [∀ k, MulAction H (Ω k)] [∀ k, MulAction H (S k)]
    (P : ∀ k, ProjectionSystem H (Ω k) (S k)) (A : ∀ k, (P k).Lines k)
    (hprod : ∀ f : ℕ → H, (∀ k, f k ∈ Subgroup.closure (Set.range (A k).move)) →
      ∃ F : H, ∀ k, F • (A k).line 0 = f k • (A k).line 0) :
    ∃ N : Set (ℕ → Bool) → Subgroup H, Function.Injective N ∧ (∀ s, (N s).index = 2) ∧
      ∀ s h, (∃ m, ∀ k, m ≤ k → h • (A k).line 0 = (A k).line 0) → h ∈ N s := by
  classical
  choose Q f hfmem hf1 hQeq hQ1 hQ6 using fun k => (A k).exists_parity
  obtain ⟨χ, F, hχ, hker⟩ := exists_homs Q 6 hQ6 fun I => by
    obtain ⟨F, hF⟩ := hprod (fun k => if k ∈ I then f k else 1) fun k => by
      by_cases hk : k ∈ I
      · rw [if_pos hk]
        exact hfmem k
      · rw [if_neg hk]
        exact Subgroup.one_mem _
    refine ⟨F, fun k hk i => ?_, fun k hk => ?_⟩
    · have h1 : F • (A k).line 0 = (if k ∈ I then f k else 1) • (A k).line 0 := hF k
      rw [if_pos hk] at h1
      rw [hQeq k _ _ h1]
      exact hf1 k i
    · have h1 : F • (A k).line 0 = (if k ∈ I then f k else 1) • (A k).line 0 := hF k
      rw [if_neg hk] at h1
      rw [hQeq k _ _ h1]
      exact hQ1 k
  -- one sequence is kept apart, so that no homomorphism is trivial
  let T : Set (ℕ → Bool) → Set (ℕ → Bool) := fun s => {x | x 0 = false ∨ (fun n => x (n + 1)) ∈ s}
  have hT0 : ∀ s, (fun _ : ℕ => false) ∈ T s := fun s => Or.inl rfl
  refine ⟨fun s => (χ (T s)).ker, fun s t hst => ?_, fun s => ?_, fun s h hh => ?_⟩
  · have h1 : ∀ x, x ∈ T s ↔ x ∈ T t := by
      intro x
      have h2 : F x ∈ (χ (T s)).ker ↔ F x ∈ (χ (T t)).ker := by
        change (χ (T s)).ker = (χ (T t)).ker at hst
        rw [hst]
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hχ, hχ] at h2
      exact not_iff_not.1 h2
    refine Set.ext fun y => ?_
    obtain ⟨x, hx0, hx1⟩ : ∃ x : ℕ → Bool, x 0 = true ∧ (fun n => x (n + 1)) = y :=
      ⟨fun n => if n = 0 then true else y (n - 1), if_pos rfl,
        funext fun n => if_neg (Nat.succ_ne_zero n)⟩
    have h3 : ∀ u : Set (ℕ → Bool), x ∈ T u ↔ y ∈ u := by
      intro u
      constructor
      · rintro (h | h)
        · exact absurd (hx0.symm.trans h) (by decide)
        · rwa [hx1] at h
      · intro h
        rw [← hx1] at h
        exact Or.inr h
    rw [← h3 s, ← h3 t]
    exact h1 x
  · exact index_ker_eq_two (χ (T s)) (g := F fun _ => false) fun h => (hχ _ _).1 h (hT0 s)
  · change h ∈ (χ (T s)).ker
    refine (MonoidHom.mem_ker).2 (hker _ _ ?_)
    obtain ⟨m, hm⟩ := hh
    refine ⟨m, fun k hk => ?_⟩
    rw [hQeq k h 1 (by rw [hm k hk, one_smul])]
    exact hQ1 k

end Homs

end GroupApproximation.LochNess

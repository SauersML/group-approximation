import GroupApproximation.BrinKazhdan.Commensurated
import GroupApproximation.BrinKazhdan.PropertyT

/-!
# One tape: Thompson's group `V` does not have property (T)

That Thompson's group `V` does not have property (T) follows from a theorem of D. S. Farley, *Proper isometric actions of
Thompson's groups on Hilbert space*, Int. Math. Res. Not. 2003, no. 45, 2409-2414 (corrigendum: 2023, no. 3, 2698-2700): `V` has
the Haagerup property. The action and the set used here are those of B. Hughes, *Local similarities and the Haagerup
property*, Groups Geom. Dyn. 3 (2009) 299-315, Definition 5.1 and Section 6, who calls this a zipper action and finds the
idea implicit in Farley's paper. Hughes shows that the action is proper; here only a weaker fact is needed, that the number
of changed points is not bounded.

The group `1V` is `V`. It acts on the maps of the cube into itself by composition. Let `A` be the set of the maps
`fill p`, which put a word in front of a sequence. An element `g` replaces prefixes on every brick with a long address, so
`g ∘ fill p` is again of the form `fill a` for all but finitely many `p`; hence `g` changes `A` in finitely many points
(`finite_symmDiff_fill`). The number of these points is not bounded: the exchange of the bricks `0 … 0`, with `m + 1`
letters, and `1` turns the maps `fill 0`, `fill 00`, …, with up to `m` letters, into maps that are not of this form
(`comp_notMem`). In a group with property (T) it would be bounded.

For two and more tapes this argument is not available, since then there are infinitely many addresses with a short word
on one tape.
-/

set_option autoImplicit false

namespace GroupApproximation
namespace BrinKazhdan

open scoped symmDiff

noncomputable section

/-! ### The action -/

/-- The group acts on the maps of the cube into itself: `g` sends `f` to `g ∘ f`. -/
def compAction (n : ℕ) : brinV n →* Equiv.Perm (Cube n → Cube n) :=
  MonoidHom.toHomPerm
    { toFun := fun g f x ↦ g.1 (f x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

theorem compAction_apply {n : ℕ} (g : brinV n) (f : Cube n → Cube n) (x : Cube n) :
    compAction n g f x = g.1 (f x) := rfl

/-- There are finitely many short words. -/
theorem finite_short (N : ℕ) : {p : Address 1 | (p 0).length < N}.Finite := by
  have h : Set.InjOn (fun p : Address 1 ↦ p 0)
      ((fun p : Address 1 ↦ p 0) ⁻¹' {w : List Bool | w.length < N}) := by
    intro p _ q _ hpq
    funext i
    rw [Subsingleton.elim i 0]
    exact hpq
  exact (List.finite_length_lt Bool N).preimage h

/-- **Every element of `1V` changes the set of the maps `fill p` in finitely many points.** -/
theorem finite_symmDiff_fill (g : brinV 1) :
    ((compAction 1 g '' Set.range (fill (n := 1))) ∆ Set.range (fill (n := 1))).Finite := by
  obtain ⟨N, hN⟩ := exists_depth g
  obtain ⟨M, hM⟩ := exists_depth g⁻¹
  refine (((finite_short N).image fun p ↦ compAction 1 g (fill p)).union
    ((finite_short M).image (fill (n := 1)))).subset ?_
  intro f hf
  rcases Set.mem_symmDiff.1 hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := h1
    refine Set.mem_union_left _ ⟨p, ?_, rfl⟩
    by_contra hp
    have hp' : ¬ (p 0).length < N := hp
    obtain ⟨a, ha⟩ := hN p fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact Nat.le_of_not_lt hp'
    exact h2 ⟨a, funext fun u ↦ (ha u).symm⟩
  · obtain ⟨a, rfl⟩ := h1
    refine Set.mem_union_right _ ⟨a, ?_, rfl⟩
    by_contra ha
    have ha' : ¬ (a 0).length < M := ha
    obtain ⟨p, hp⟩ := hM a fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact Nat.le_of_not_lt ha'
    refine h2 ⟨fill p, ⟨p, rfl⟩, funext fun u ↦ ?_⟩
    show g.1 (fill p u) = fill a u
    rw [← hp u]
    exact g.1.apply_symm_apply _

/-! ### Elements that change many points -/

/-- The word with `k` letters `false`. -/
abbrev zeros (k : ℕ) : Address 1 := one 0 (List.replicate k false)

/-- The constant sequence. -/
def constSeq (b : Bool) : Cube 1 := fun _ _ ↦ b

theorem fill_zeros_of_lt {k j : ℕ} (h : j < k) (u : Cube 1) : fill (zeros k) u 0 j = false := by
  have h1 : j < (List.replicate k false).length := by rwa [List.length_replicate]
  rw [fill_one_self, prepend_of_lt _ _ h1]
  simp only [List.getElem_replicate]

theorem fill_zeros_of_le {k j : ℕ} (h : k ≤ j) (u : Cube 1) : fill (zeros k) u 0 j = u 0 (j - k) := by
  have h1 : ¬ j < (List.replicate k false).length := by
    rw [List.length_replicate]
    exact Nat.not_lt.2 h
  rw [fill_one_self, prepend_of_not_lt _ _ h1, List.length_replicate]

theorem fill_zeros_false (k : ℕ) : fill (zeros k) (constSeq false) = constSeq false := by
  funext i j
  rw [Subsingleton.elim i 0]
  rcases Nat.lt_or_ge j k with h | h
  · exact fill_zeros_of_lt h _
  · exact fill_zeros_of_le h _

theorem prepend_true_zero (x : Tape) : prepend [true] x 0 = true := by
  have h : 0 < [true].length := by
    rw [List.length_singleton]
    exact Nat.zero_lt_one
  exact (prepend_of_lt [true] x h).trans rfl

theorem disjoint_zeros_true (m : ℕ) :
    Disjoint (brick (zeros (m + 1))) (brick (one 0 [true] : Address 1)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have h := congrFun (congrFun hv 0) 0
  rw [fill_zeros_of_lt (show 0 < m + 1 by omega), fill_one_self, prepend_true_zero] at h
  exact Bool.false_ne_true h.symm

/-- The exchange of the brick of `m + 1` letters `false` with the brick of the letter `true`. -/
def probe (m : ℕ) : brinV 1 := exch (zeros (m + 1)) (one 0 [true])

theorem probe_constSeq_false (m : ℕ) : (probe m).1 (constSeq false) 0 0 = true := by
  have h : (probe m).1 (fill (zeros (m + 1)) (constSeq false)) = fill (one 0 [true]) (constSeq false) :=
    exch_left (disjoint_zeros_true m) (constSeq false)
  rw [fill_zeros_false (m + 1)] at h
  rw [h, fill_one_self, prepend_true_zero]

theorem probe_fixes {m k : ℕ} (h1 : 0 < k) (h2 : k ≤ m) :
    (probe m).1 (fill (zeros k) (constSeq true)) = fill (zeros k) (constSeq true) := by
  refine exch_of_not ?_ ?_
  · rintro ⟨u, hu⟩
    have h := congrFun (congrFun hu 0) k
    rw [fill_zeros_of_lt (show k < m + 1 by omega), fill_zeros_of_le (le_refl k)] at h
    exact Bool.false_ne_true h
  · rintro ⟨u, hu⟩
    have h := congrFun (congrFun hu 0) 0
    rw [fill_zeros_of_lt h1, fill_one_self, prepend_true_zero] at h
    exact Bool.false_ne_true h.symm

/-- `probe m` turns the map that puts at most `m` letters `false` in front of a sequence into a map that does not put a
word in front of a sequence: its first letter depends on the sequence, but is not the first letter of the sequence. -/
theorem comp_notMem {m k : ℕ} (h1 : 0 < k) (h2 : k ≤ m) :
    compAction 1 (probe m) (fill (zeros k)) ∉ Set.range (fill (n := 1)) := by
  rintro ⟨q, hq⟩
  have e0 : fill q (constSeq false) 0 0 = true := by
    rw [hq]
    show (probe m).1 (fill (zeros k) (constSeq false)) 0 0 = true
    rw [fill_zeros_false]
    exact probe_constSeq_false m
  have e1 : fill q (constSeq true) 0 0 = false := by
    rw [hq]
    show (probe m).1 (fill (zeros k) (constSeq true)) 0 0 = false
    rw [probe_fixes h1 h2]
    exact fill_zeros_of_lt h1 _
  by_cases hl : 0 < (q 0).length
  · have f0 : fill q (constSeq false) 0 0 = (q 0)[0] := prepend_of_lt (q 0) (constSeq false 0) hl
    have f1 : fill q (constSeq true) 0 0 = (q 0)[0] := prepend_of_lt (q 0) (constSeq true 0) hl
    exact Bool.false_ne_true ((e1.symm.trans f1).trans (f0.symm.trans e0))
  · have f0 : fill q (constSeq false) 0 0 = false := prepend_of_not_lt (q 0) (constSeq false 0) hl
    exact Bool.false_ne_true (f0.symm.trans e0)

theorem fill_zeros_ne {i j : ℕ} (h : i < j) : fill (zeros i) ≠ fill (zeros j) := by
  intro h1
  have h2 := congrFun (congrFun (congrFun h1 (constSeq true)) 0) i
  rw [fill_zeros_of_le (le_refl i), fill_zeros_of_lt h] at h2
  exact Bool.false_ne_true h2.symm

theorem fill_zeros_injective {i j : ℕ} (h : fill (zeros i) = fill (zeros j)) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (fill_zeros_ne h1)
  · exact h1
  · exact absurd h.symm (fill_zeros_ne h1)

/-! ### The theorem -/

/-- **Thompson's group `V = 1V` does not have property (T).** -/
theorem not_hasPropertyT_brinV_one : ¬ HasPropertyT (brinV 1) := by
  intro hT
  obtain ⟨N, hN⟩ := hT.exists_ncard_symmDiff_le (compAction 1) finite_symmDiff_fill
  have h : N + 1 ≤ ((compAction 1 (probe (N + 1)) '' Set.range (fill (n := 1))) ∆
      Set.range (fill (n := 1))).ncard := by
    refine Set.le_ncard_of_inj_on_range
      (fun i ↦ compAction 1 (probe (N + 1)) (fill (zeros (i + 1)))) (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_)
      (finite_symmDiff_fill _)
    · exact Set.mem_symmDiff.2 (Or.inl ⟨⟨fill (zeros (i + 1)), ⟨zeros (i + 1), rfl⟩, rfl⟩,
        comp_notMem (Nat.succ_pos i) (by omega)⟩)
    · have h1 : i + 1 = j + 1 := fill_zeros_injective ((compAction 1 (probe (N + 1))).injective hij)
      omega
  exact Nat.not_succ_le_self N (h.trans (hN (probe (N + 1))))

/-- **Among the groups `nV` with `n ≥ 1`, exactly those with `n ≥ 2` have property (T).** -/
theorem hasPropertyT_brinV_iff (n : ℕ) (hn : 1 ≤ n) : HasPropertyT (brinV n) ↔ 2 ≤ n := by
  refine ⟨fun h ↦ ?_, hasPropertyT_brinV n⟩
  by_contra hlt
  obtain rfl : n = 1 := by omega
  exact not_hasPropertyT_brinV_one h

end

end BrinKazhdan
end GroupApproximation

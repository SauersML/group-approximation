import GroupApproximation.KExclusion.Equilibrium.TwoWay.Silent

/-!
# Large boxes give the same row

Only the clocks in a finite set are heard, and each ring changes a row at the two ends of its bond.
Between two silent bonds the row then depends only on the clocks between them.

* `run_eq_between`: two sets of clocks that agree between two silent bonds give the same row there.
* `exists_box`: at a given place the row is the same for all large boxes, for all starts and all
  moments at once.

The rule is any one that touches only the two ends of a bond, so that single rows and pairs of rows
are both covered.
-/

set_option autoImplicit false

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)
open Growth.Line (Reading Simple IsLast IsRecord)

variable {S : Type*} {move : ℤ × Bool → (ℤ → S) → ℤ → S}

/-- A ring at the bond `i` changes nothing away from `i` and `i + 1`, and the new value at a place
depends only on the old ones there, at `i` and at `i + 1`. -/
structure TouchesBond (move : ℤ × Bool → (ℤ → S) → ℤ → S) : Prop where
  away : ∀ (i : ℤ) (d : Bool) (x : ℤ → S) (l : ℤ), l ≠ i → l ≠ i + 1 → move (i, d) x l = x l
  congr : ∀ (i : ℤ) (d : Bool) (x y : ℤ → S) (l : ℤ), x i = y i → x (i + 1) = y (i + 1) →
    x l = y l → move (i, d) x l = move (i, d) y l

/-- The row after the last ring, from the row just before it. -/
theorem run_ring {A : Finset (ℤ × Bool)} {R : Rings (ℤ → S) A}
    (hR : ∀ (u : A) (x : ℤ → S), R.move u x = move u x) {N : ℕ}
    {L : ℝ × Bool → Readings → List A} (hL : IsRecord A N L) {Λ : Finset ((ℤ × Bool) × ℕ)}
    (hΛ : A ×ˢ Finset.range N ⊆ Λ) {ω : Readings} (hω : Simple ω) {c : ℝ × Bool} {j : ℤ × Bool}
    {n : ℕ} {v : ℝ} (h : IsLast Λ c ω (j, n) v) (hn : n < N) (x : ℤ → S) :
    R.run x (L c ω) =
      if j ∈ A then move j (R.run x (L (v, false) ω)) else R.run x (L (v, false) ω) := by
  split_ifs with hj
  · have h₁ : IsLast (A ×ˢ Finset.range N) c ω (j, n) v :=
      ⟨Finset.mem_product.2 ⟨hj, Finset.mem_range.2 hn⟩, h.rung, h.before,
        fun e he ↦ h.le e (hΛ he)⟩
    have h₂ : L c ω = L (v, false) ω ++ [⟨j, hj⟩] :=
      (hL.last c ω hω (j, n) v h₁).trans (Growth.Line.note_mem (⟨j, hj⟩ : A) _)
    have h₃ : R.run x (L (v, false) ω ++ [⟨j, hj⟩]) =
        R.move ⟨j, hj⟩ (R.run x (L (v, false) ω)) := by
      simp only [Rings.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h₂]
    exact h₃.trans (hR ⟨j, hj⟩ _)
  · rw [record_skip hL hΛ hω h hj]

/-- **Between two silent bonds only the clocks between them count.** -/
theorem run_eq_between (hm : TouchesBond move) {A B : Finset (ℤ × Bool)} {R : Rings (ℤ → S) A}
    {R' : Rings (ℤ → S) B} (hR : ∀ (u : A) (x : ℤ → S), R.move u x = move u x)
    (hR' : ∀ (u : B) (x : ℤ → S), R'.move u x = move u x) {N : ℕ}
    {L : ℝ × Bool → Readings → List A} {L' : ℝ × Bool → Readings → List B}
    (hL : IsRecord A N L) (hL' : IsRecord B N L') {ω : Readings} (hω : Simple ω) {a b : ℤ}
    (ha : Silent ω N a) (hb : Silent ω N b)
    (hAB : ∀ (i : ℤ) (d : Bool), a < i → i < b → ((i, d) ∈ A ↔ (i, d) ∈ B)) (x : ℤ → S)
    (c : ℝ × Bool) :
    ∀ l, a < l → l ≤ b → R.run x (L c ω) l = R'.run x (L' c ω) l := by
  have hA : A ×ˢ Finset.range N ⊆ (A ∪ B) ×ˢ Finset.range N :=
    Finset.product_subset_product_left Finset.subset_union_left
  have hB : B ×ˢ Finset.range N ⊆ (A ∪ B) ×ˢ Finset.range N :=
    Finset.product_subset_product_left Finset.subset_union_right
  refine Growth.Line.ring_induction ((A ∪ B) ×ˢ Finset.range N) ω
    (motive := fun c ↦ ∀ l, a < l → l ≤ b → R.run x (L c ω) l = R'.run x (L' c ω) l)
    (fun c ih ↦ ?_) c
  rcases Growth.Line.none_or_last ((A ∪ B) ×ˢ Finset.range N) c ω with
    h | ⟨⟨⟨i, d⟩, n⟩, v, h⟩
  · intro l _ _
    rw [hL.none c ω hω fun e he ↦ h e (hA he), hL'.none c ω hω fun e he ↦ h e (hB he)]
    rfl
  · have hn : n < N := Finset.mem_range.1 (Finset.mem_product.1 h.mem).2
    have hia : i ≠ a := fun hi ↦ ha.not_rung d hn v (by rw [← hi]; exact h.rung)
    have hib : i ≠ b := fun hi ↦ hb.not_rung d hn v (by rw [← hi]; exact h.rung)
    have ih' : ∀ l, a < l → l ≤ b →
        R.run x (L (v, false) ω) l = R'.run x (L' (v, false) ω) l :=
      ih ((i, d), n) h.mem v h.rung h.before
    intro l hl₁ hl₂
    rw [run_ring hR hL hA hω h hn x, run_ring hR' hL' hB hω h hn x]
    by_cases hi : a < i ∧ i < b
    · by_cases hiA : (i, d) ∈ A
      · rw [if_pos hiA, if_pos ((hAB i d hi.1 hi.2).1 hiA)]
        exact hm.congr i d _ _ l (ih' i hi.1 hi.2.le) (ih' (i + 1) (by omega) (by omega))
          (ih' l hl₁ hl₂)
      · rw [if_neg hiA, if_neg fun h' ↦ hiA ((hAB i d hi.1 hi.2).2 h')]
        exact ih' l hl₁ hl₂
    · have h₁ : l ≠ i := by omega
      have h₂ : l ≠ i + 1 := by omega
      have out : ∀ (C : Finset (ℤ × Bool)) (z : ℤ → S),
          (if (i, d) ∈ C then move (i, d) z else z) l = z l := by
        intro C z
        split_ifs
        · exact hm.away i d z l h₁ h₂
        · rfl
      rw [out, out]
      exact ih' l hl₁ hl₂

/-- The clocks of the bonds from `-n` to `n`. -/
noncomputable def box (n : ℕ) : Finset (ℤ × Bool) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.univ

theorem mem_box {n : ℕ} {i : ℤ} {d : Bool} : (i, d) ∈ box n ↔ -(n : ℤ) ≤ i ∧ i ≤ n := by
  simp [box]

/-- **All large boxes give the same row at the place `j`**, if there are silent bonds on both sides
of it. -/
theorem exists_box (hm : TouchesBond move) {R : ∀ n, Rings (ℤ → S) (box n)}
    (hR : ∀ (n : ℕ) (u : box n) (x : ℤ → S), (R n).move u x = move u x) {N : ℕ}
    {L : ∀ n, ℝ × Bool → Readings → List (box n)} (hL : ∀ n, IsRecord (box n) N (L n))
    {ω : Readings} (hω : Simple ω) {j : ℤ}
    (h : (∃ i, i < j ∧ Silent ω N i) ∧ ∃ i, j < i ∧ Silent ω N i) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (x : ℤ → S) (c : ℝ × Bool),
      (R n).run x (L n c ω) j = (R n₀).run x (L n₀ c ω) j := by
  obtain ⟨⟨a, ha, sa⟩, b, hb, sb⟩ := h
  refine ⟨a.natAbs + b.natAbs, fun n hn x c ↦ ?_⟩
  refine run_eq_between hm (hR n) (hR _) (hL n) (hL _) hω sa sb (fun i d h₁ h₂ ↦ ?_) x c j ha
    hb.le
  rw [mem_box, mem_box]
  omega

end GroupApproximation.KExclusion.Equilibrium.TwoWay

import GroupApproximation.SmoothCAT.ThickeningPL

/-!
# From a simplicial complex around `K` to a thickening of `K`

Let `J` be a complex whose vertices are the vertices `V` of `K` and more vertices `N`, such that `K`
is a full subcomplex of `J`. Let `X v` be the complex of all chains of simplices of `J` that contain
`v` and do not lie in `K`. Then `vertexLink K X v` is a subdivision of the link of `v` in `J`: the
barycentric subdivision relative to `K`. So, if the cones over the links in `J` are `ℝ⁴`, the
complexes `X v` are a thickening of `K` (`isThickening_of_links`).

The inverse of the subdivision map is given by a formula. For a function `z ≥ 0` on a finite set, the
set `P` gets the weight `max 0 (min z on P - max z outside P)`, see `wt`.
-/

namespace SmoothCAT

/-! ### The barycentric subdivision of an orthant -/

section Weights

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The weight of the set `P` in the function `z`, where `0 ≤ z ≤ Y`: the minimum of `z` on `P` minus
the maximum of `z` outside `P`, if this is positive. -/
def wt (Y : ℝ) (z : U → ℝ) (P : Finset U) : ℝ :=
  max 0 (Y - P.fold max 0 (fun u => Y - z u) - Pᶜ.fold max 0 z)

theorem wt_nonneg (Y : ℝ) (z : U → ℝ) (P : Finset U) : 0 ≤ wt Y z P := le_max_left _ _

theorem wt_lt {Y : ℝ} {z : U → ℝ} {P : Finset U} (h : wt Y z P ≠ 0) {u u' : U} (hu : u ∈ P)
    (hu' : u' ∉ P) : z u' < z u := by
  by_contra hc
  push_neg at hc
  apply h
  have h1 : Y - z u ≤ P.fold max 0 (fun u => Y - z u) :=
    Finset.le_fold_max.2 (Or.inr ⟨u, hu, le_rfl⟩)
  have h2 : z u' ≤ Pᶜ.fold max 0 z :=
    Finset.le_fold_max.2 (Or.inr ⟨u', Finset.mem_compl.2 hu', le_rfl⟩)
  exact max_eq_left (by linarith)

theorem wt_pos {Y : ℝ} {z : U → ℝ} {P : Finset U} (h : wt Y z P ≠ 0) {u : U} (hu : u ∈ P) :
    0 < z u := by
  by_contra hc
  push_neg at hc
  apply h
  have h1 : Y - z u ≤ P.fold max 0 (fun u => Y - z u) :=
    Finset.le_fold_max.2 (Or.inr ⟨u, hu, le_rfl⟩)
  have h2 : (0 : ℝ) ≤ Pᶜ.fold max 0 z := Finset.le_fold_max.2 (Or.inl le_rfl)
  exact max_eq_left (by linarith)

theorem wt_chain {Y : ℝ} {z : U → ℝ} {P Q : Finset U} (hP : wt Y z P ≠ 0) (hQ : wt Y z Q ≠ 0) :
    P ⊆ Q ∨ Q ⊆ P := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 h1
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.1 h2
  exact lt_asymm (wt_lt hP hu hw') (wt_lt hQ hw hu')

/-- A weight on sets that lives on a chain is recovered from its sum function. -/
theorem wt_eq_of_chain (y : Finset U → ℝ) (h0 : ∀ P, 0 ≤ y P)
    (hc : ∀ P Q, y P ≠ 0 → y Q ≠ 0 → P ⊆ Q ∨ Q ⊆ P) (Y : ℝ) (z : U → ℝ) (hY : Y = ∑ P, y P)
    (hz : ∀ u, z u = ∑ P, if u ∈ P then y P else 0) (P : Finset U) : wt Y z P = y P := by
  have hYz : ∀ u, Y - z u = ∑ Q, if u ∉ Q then y Q else 0 := by
    intro u
    rw [hY, hz u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h : u ∈ Q <;> simp [h]
  have key1 : P.fold max 0 (fun u => Y - z u) = ∑ Q, if ¬ P ⊆ Q then y Q else 0 := by
    apply le_antisymm
    · refine Finset.fold_max_le.2 ⟨Finset.sum_nonneg fun Q _ => ?_, fun u hu => ?_⟩
      · split_ifs
        · exact h0 Q
        · exact le_rfl
      · rw [hYz u]
        refine Finset.sum_le_sum fun Q _ => ?_
        by_cases hq : u ∉ Q
        · have h' : ¬ P ⊆ Q := fun h => hq (h hu)
          rw [if_pos hq, if_pos h']
        · rw [if_neg hq]
          split_ifs
          · exact h0 Q
          · exact le_rfl
    · by_cases hex : ∃ Q, y Q ≠ 0 ∧ ¬ P ⊆ Q
      · obtain ⟨Q₀, hQ₀, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun Q => y Q ≠ 0 ∧ ¬ P ⊆ Q) Finset.card (by
            obtain ⟨Q, hQ⟩ := hex
            exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩⟩)
        have hq := (Finset.mem_filter.1 hQ₀).2
        obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hq.2
        refine Finset.le_fold_max.2 (Or.inr ⟨u, hu, ?_⟩)
        rw [hYz u]
        refine Finset.sum_le_sum fun Q _ => ?_
        by_cases hPQ : P ⊆ Q
        · rw [if_neg (not_not.2 hPQ)]
          split_ifs
          · exact h0 Q
          · exact le_rfl
        · rw [if_pos hPQ]
          by_cases hy : y Q = 0
          · rw [hy]
            simp
          · have hle := hmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, hPQ⟩)
            have hsub : Q ⊆ Q₀ := by
              rcases hc Q Q₀ hy hq.1 with h | h
              · exact h
              · rw [Finset.eq_of_subset_of_card_le h hle]
            have h' : u ∉ Q := fun h => hu' (hsub h)
            rw [if_pos h']
      · push_neg at hex
        refine Finset.le_fold_max.2 (Or.inl (le_of_eq (Finset.sum_eq_zero fun Q _ => ?_)))
        by_cases hy : y Q = 0
        · simp [hy]
        · simp [hex Q hy]
  have key2 : Pᶜ.fold max 0 z = ∑ Q, if ¬ Q ⊆ P then y Q else 0 := by
    apply le_antisymm
    · refine Finset.fold_max_le.2 ⟨Finset.sum_nonneg fun Q _ => ?_, fun u hu => ?_⟩
      · split_ifs
        · exact h0 Q
        · exact le_rfl
      · rw [hz u]
        have hu' := Finset.mem_compl.1 hu
        refine Finset.sum_le_sum fun Q _ => ?_
        by_cases hq : u ∈ Q
        · have h' : ¬ Q ⊆ P := fun h => hu' (h hq)
          rw [if_pos hq, if_pos h']
        · rw [if_neg hq]
          split_ifs
          · exact h0 Q
          · exact le_rfl
    · by_cases hex : ∃ Q, y Q ≠ 0 ∧ ¬ Q ⊆ P
      · obtain ⟨Q₀, hQ₀, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun Q => y Q ≠ 0 ∧ ¬ Q ⊆ P) Finset.card (by
            obtain ⟨Q, hQ⟩ := hex
            exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩⟩)
        have hq := (Finset.mem_filter.1 hQ₀).2
        obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hq.2
        refine Finset.le_fold_max.2 (Or.inr ⟨u, Finset.mem_compl.2 hu', ?_⟩)
        rw [hz u]
        refine Finset.sum_le_sum fun Q _ => ?_
        by_cases hPQ : Q ⊆ P
        · rw [if_neg (not_not.2 hPQ)]
          split_ifs
          · exact h0 Q
          · exact le_rfl
        · rw [if_pos hPQ]
          by_cases hy : y Q = 0
          · rw [hy]
            simp
          · have hle := hmin Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, hPQ⟩)
            have hsub : Q₀ ⊆ Q := by
              rcases hc Q₀ Q hq.1 hy with h | h
              · exact h
              · rw [Finset.eq_of_subset_of_card_le h hle]
            rw [if_pos (hsub hu)]
      · push_neg at hex
        refine Finset.le_fold_max.2 (Or.inl (le_of_eq (Finset.sum_eq_zero fun Q _ => ?_)))
        by_cases hy : y Q = 0
        · simp [hy]
        · simp [hex Q hy]
  have hsum : Y - P.fold max 0 (fun u => Y - z u) - Pᶜ.fold max 0 z =
      ∑ Q, (y Q - (if ¬ P ⊆ Q then y Q else 0) - (if ¬ Q ⊆ P then y Q else 0)) := by
    rw [key1, key2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hY]
  have hterm : ∀ Q, y Q - (if ¬ P ⊆ Q then y Q else 0) - (if ¬ Q ⊆ P then y Q else 0) ≤
      if Q = P then y P else 0 := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      simp
    · rw [if_neg hQP]
      by_cases h1 : P ⊆ Q
      · have h2 : ¬ Q ⊆ P := fun h => hQP (Finset.Subset.antisymm h h1)
        simp [h1, h2]
      · rw [if_pos h1]
        have := h0 Q
        split_ifs <;> linarith
  have hone : (∑ Q, if Q = P then y P else 0) = y P := by simp
  have hle : Y - P.fold max 0 (fun u => Y - z u) - Pᶜ.fold max 0 z ≤ y P := by
    rw [hsum]
    exact (Finset.sum_le_sum fun Q _ => hterm Q).trans hone.le
  unfold wt
  by_cases hyP : y P = 0
  · rw [hyP] at hle ⊢
    exact max_eq_left hle
  · have heq : Y - P.fold max 0 (fun u => Y - z u) - Pᶜ.fold max 0 z = y P := by
      rw [hsum]
      refine Eq.trans (Finset.sum_congr rfl fun Q _ => ?_) hone
      by_cases hQP : Q = P
      · subst hQP
        simp
      · rw [if_neg hQP]
        by_cases hy : y Q = 0
        · simp [hy]
        · rcases hc P Q hyP hy with h1 | h1
          · have h2 : ¬ Q ⊆ P := fun h => hQP (Finset.Subset.antisymm h h1)
            simp [h1, h2]
          · have h2 : ¬ P ⊆ Q := fun h => hQP (Finset.Subset.antisymm h1 h)
            simp [h1, h2]
    rw [heq]
    exact max_eq_right (h0 P)

/-- Every function `0 ≤ z ≤ Y` is the sum function of a weight on a chain. -/
theorem exists_chain_weight : ∀ (n : ℕ) (Y : ℝ) (z : U → ℝ), (∀ u, 0 ≤ z u) → (∀ u, z u ≤ Y) →
    0 ≤ Y → (Finset.univ.filter fun u => z u ≠ 0).card = n →
      ∃ y : Finset U → ℝ, (∀ P, 0 ≤ y P) ∧ (∀ P Q, y P ≠ 0 → y Q ≠ 0 → P ⊆ Q ∨ Q ⊆ P) ∧
        Y = ∑ P, y P ∧ ∀ u, z u = ∑ P, if u ∈ P then y P else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y z hz hzY hY hn
    by_cases hne : (Finset.univ.filter fun u => z u ≠ 0).Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ z hne
      have ha0 : z a ≠ 0 := (Finset.mem_filter.1 ha).2
      have hapos : 0 < z a := lt_of_le_of_ne (hz a) (Ne.symm ha0)
      let S := Finset.univ.filter fun u => z u ≠ 0
      have hS : ∀ u, u ∈ S ↔ z u ≠ 0 := fun u => by simp [S]
      let z₁ : U → ℝ := fun u => if u ∈ S then z u - z a else 0
      have hz₁ : ∀ u, 0 ≤ z₁ u := by
        intro u
        by_cases hu : u ∈ S
        · simp only [z₁, if_pos hu]
          linarith [hmin u hu]
        · simp only [z₁, if_neg hu]
          exact le_rfl
      have hz₁Y : ∀ u, z₁ u ≤ Y - z a := by
        intro u
        by_cases hu : u ∈ S
        · simp only [z₁, if_pos hu]
          linarith [hzY u]
        · simp only [z₁, if_neg hu]
          linarith [hzY a]
      have hsupp : ∀ u, z₁ u ≠ 0 → u ∈ S := by
        intro u hu
        by_contra h
        exact hu (by simp only [z₁, if_neg h])
      have hlt : (Finset.univ.filter fun u => z₁ u ≠ 0).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).2 ⟨a, ha, ?_⟩)
        · exact hsupp u (Finset.mem_filter.1 hu).2
        · intro h
          apply (Finset.mem_filter.1 h).2
          have haS : a ∈ S := ha
          simp only [z₁, if_pos haS, sub_self]
      obtain ⟨y₁, h0, hc, hsY, hsz⟩ := ih _ hlt (Y - z a) z₁ hz₁ hz₁Y (by linarith [hzY a]) rfl
      have hsub : ∀ P, y₁ P ≠ 0 → P ⊆ S := by
        intro P hP u hu
        apply hsupp
        rw [hsz u]
        have h1 : (if u ∈ P then y₁ P else 0) ≤ ∑ P, if u ∈ P then y₁ P else 0 :=
          Finset.single_le_sum (f := fun P => if u ∈ P then y₁ P else 0)
            (fun Q _ => by
              show (0 : ℝ) ≤ if u ∈ Q then y₁ Q else 0
              split_ifs
              · exact h0 Q
              · exact le_rfl) (Finset.mem_univ P)
        rw [if_pos hu] at h1
        exact (lt_of_lt_of_le (lt_of_le_of_ne (h0 P) (Ne.symm hP)) h1).ne'
      have hone : (∑ P : Finset U, if P = S then z a else 0) = z a := by simp
      refine ⟨fun P => y₁ P + if P = S then z a else 0, fun P => ?_, fun P Q hP hQ => ?_, ?_, ?_⟩
      · show 0 ≤ y₁ P + if P = S then z a else 0
        have := h0 P
        split_ifs <;> linarith
      · have hP' : P ⊆ S := by
          by_cases h : P = S
          · rw [h]
          · exact hsub P fun h' => hP (by simp [h, h'])
        have hQ' : Q ⊆ S := by
          by_cases h : Q = S
          · rw [h]
          · exact hsub Q fun h' => hQ (by simp [h, h'])
        by_cases h1 : P = S
        · right
          rw [h1]
          exact hQ'
        · by_cases h2 : Q = S
          · left
            rw [h2]
            exact hP'
          · exact hc P Q (fun h' => hP (by simp [h1, h'])) (fun h' => hQ (by simp [h2, h']))
      · show Y = ∑ P, (y₁ P + if P = S then z a else 0)
        rw [Finset.sum_add_distrib, ← hsY, hone]
        ring
      · intro u
        have h1 : ∀ P : Finset U, (if u ∈ P then y₁ P + (if P = S then z a else 0) else 0) =
            (if u ∈ P then y₁ P else 0) + if P = S then (if u ∈ S then z a else 0) else 0 := by
          intro P
          by_cases hP : P = S
          · rw [hP]
            by_cases hu : u ∈ S <;> simp [hu]
          · simp [hP]
        have h2 : (∑ P : Finset U, if P = S then (if u ∈ S then z a else 0) else 0) =
            if u ∈ S then z a else 0 := by simp
        show z u = ∑ P, if u ∈ P then y₁ P + (if P = S then z a else 0) else 0
        rw [Finset.sum_congr rfl fun P _ => h1 P, Finset.sum_add_distrib, ← hsz u, h2]
        by_cases hu : u ∈ S
        · simp only [z₁, if_pos hu]
          ring
        · simp only [z₁, if_neg hu]
          have : z u = 0 := by
            by_contra h
            exact hu ((hS u).2 h)
          rw [this]
          ring
    · have h0 : ∀ u, z u = 0 := by
        intro u
        by_contra h
        exact hne ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
      refine ⟨fun P => if P = ∅ then Y else 0, fun P => ?_, fun P Q hP hQ => ?_, ?_, fun u => ?_⟩
      · show (0 : ℝ) ≤ if P = ∅ then Y else 0
        split_ifs
        · exact hY
        · exact le_rfl
      · have hP' : P = ∅ := by
          by_contra h
          exact hP (if_neg h)
        left
        rw [hP']
        exact Finset.empty_subset Q
      · show Y = ∑ P : Finset U, if P = ∅ then Y else 0
        simp
      · rw [h0 u]
        symm
        refine Finset.sum_eq_zero fun P _ => ?_
        by_cases hP : P = ∅
        · simp [hP]
        · simp [hP]

/-- The weights `wt` have the sum function `z`. -/
theorem sum_wt {Y : ℝ} {z : U → ℝ} (h0 : ∀ u, 0 ≤ z u) (hY : ∀ u, z u ≤ Y) (hY0 : 0 ≤ Y) (u : U) :
    ∑ P, (if u ∈ P then wt Y z P else 0) = z u := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_chain_weight _ Y z h0 hY hY0 rfl
  rw [h4 u]
  exact Finset.sum_congr rfl fun P _ => by rw [wt_eq_of_chain y h1 h2 Y z h3 h4 P]

theorem pa_wt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E → ℝ} {z : E → U → ℝ}
    (hY : PA Y) (hz : ∀ u, PA fun x => z x u) (P : Finset U) : PA fun x => wt (Y x) (z x) P := by
  simp only [wt]
  exact (PA.const 0).max ((hY.sub (PA.foldMax P fun u => hY.sub (hz u))).sub (PA.foldMax Pᶜ hz))

end Weights

/-! ### The thickening -/

section Thickening

variable {V N : Type} [Fintype V] [Fintype N] [DecidableEq V] [DecidableEq N]

/-- The link of the vertex `v` of `K` in the complex `J`. -/
def linkIn (J : Cx (V ⊕ N)) (v : V) : Cx (V ⊕ N) where
  faces := {P | P.Nonempty ∧ Sum.inl v ∉ P ∧ insert (Sum.inl v) P ∈ J.faces}
  isRelLowerSet_faces := by
    rintro P ⟨h1, h2, h3⟩
    exact ⟨h1, fun Q hQ hn => ⟨hn, fun h => h2 (hQ h), (J.isRelLowerSet_faces h3).2
      (Finset.insert_subset_insert _ hQ) (Finset.insert_nonempty _ _)⟩⟩

/-- The simplices of `J` that contain a vertex of `K` and do not lie in `K`. -/
abbrev Mixed (J : Cx (V ⊕ N)) : Type :=
  {P : Finset (V ⊕ N) // P ∈ J.faces ∧ P.toLeft.Nonempty ∧ P.toRight.Nonempty}

noncomputable instance (J : Cx (V ⊕ N)) : Fintype (Mixed J) := by
  classical
  exact Subtype.fintype _

/-- The chains of simplices of `J` that contain `v` and do not lie in `K`. -/
def chains (J : Cx (V ⊕ N)) (v : V) : Cx (Mixed J) where
  faces := {t | t.Nonempty ∧ (∀ i ∈ t, Sum.inl v ∈ i.1) ∧ ∀ i ∈ t, ∀ j ∈ t, i.1 ⊆ j.1 ∨ j.1 ⊆ i.1}
  isRelLowerSet_faces := by
    rintro t ⟨h1, h2, h3⟩
    exact ⟨h1, fun t' ht hn => ⟨hn, fun i hi => h2 i (ht hi), fun i hi j hj =>
      h3 i (ht hi) j (ht hj)⟩⟩

theorem mem_chains {J : Cx (V ⊕ N)} {v : V} {t : Finset (Mixed J)} : t ∈ (chains J v).faces ↔
    t.Nonempty ∧ (∀ i ∈ t, Sum.inl v ∈ i.1) ∧ ∀ i ∈ t, ∀ j ∈ t, i.1 ⊆ j.1 ∨ j.1 ⊆ i.1 := Iff.rfl

variable (J : Cx (V ⊕ N)) (v : V)

/-- The subdivision map: a chain of simplices goes to the sum of their vertices, without `v`. -/
noncomputable def sdMap (x : V ⊕ Mixed J → ℝ) : V ⊕ N → ℝ := fun u =>
  if u = Sum.inl v then 0
  else (∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0) +
    Sum.elim (fun w => x (Sum.inl w)) (fun _ => 0) u

/-- The largest value of `z` on the vertices outside `K`. -/
noncomputable def top (z : V ⊕ N → ℝ) : ℝ := Finset.univ.fold max 0 fun e : N => z (Sum.inr e)

/-- The function `z`, cut off at `top z`; the vertex `v` gets the value `top z`. -/
noncomputable def cut (z : V ⊕ N → ℝ) : V ⊕ N → ℝ := fun u =>
  if u = Sum.inl v then top z else min (z u) (top z)

/-- The inverse of the subdivision map. -/
noncomputable def sdInv (z : V ⊕ N → ℝ) : V ⊕ Mixed J → ℝ :=
  Sum.elim (fun w => max 0 (z (Sum.inl w) - top z))
    (fun i => if Sum.inl v ∈ i.1 then wt (top z) (cut v z) i.1 else 0)

theorem pa_sdMap : PA (sdMap J v) := by
  refine PA.pi fun u => ?_
  simp only [sdMap]
  refine PA.ite (PA.const 0) ((PA.sum _ fun i _ => PA.ite (PA.proj _) (PA.const 0)).add ?_)
  cases u with
  | inl w =>
    show PA (fun x : V ⊕ Mixed J → ℝ => x (Sum.inl w))
    exact PA.proj _
  | inr e =>
    show PA (fun _ : V ⊕ Mixed J → ℝ => (0 : ℝ))
    exact PA.const 0

theorem pa_top : PA (top : (V ⊕ N → ℝ) → ℝ) := by
  show PA (fun z : V ⊕ N → ℝ => Finset.univ.fold max 0 fun e : N => z (Sum.inr e))
  exact PA.foldMax _ fun _ => PA.proj _

theorem pa_sdInv : PA (sdInv J v) := by
  refine PA.pi fun u => ?_
  cases u with
  | inl w =>
    show PA (fun z : V ⊕ N → ℝ => max 0 (z (Sum.inl w) - top z))
    exact (PA.const 0).max ((PA.proj _).sub pa_top)
  | inr i =>
    show PA (fun z : V ⊕ N → ℝ =>
      if Sum.inl v ∈ i.1 then wt (top z) (cut v z) i.1 else 0)
    refine PA.ite (pa_wt pa_top (fun u => ?_) _) (PA.const 0)
    simp only [cut]
    exact PA.ite pa_top ((PA.proj _).min pa_top)

theorem top_nonneg (z : V ⊕ N → ℝ) : 0 ≤ top z := Finset.le_fold_max.2 (Or.inl le_rfl)

theorem le_top (z : V ⊕ N → ℝ) (e : N) : z (Sum.inr e) ≤ top z :=
  Finset.le_fold_max.2 (Or.inr ⟨e, Finset.mem_univ _, le_rfl⟩)

theorem exists_eq_top {z : V ⊕ N → ℝ} (h : 0 < top z) : ∃ e : N, z (Sum.inr e) = top z := by
  rcases Finset.le_fold_max.1 (le_refl (top z)) with h1 | ⟨e, -, h1⟩
  · exact absurd h (not_lt.2 h1)
  · exact ⟨e, le_antisymm (le_top z e) h1⟩

theorem cut_le (z : V ⊕ N → ℝ) (u : V ⊕ N) : cut v z u ≤ top z := by
  unfold cut
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem cut_nonneg {z : V ⊕ N → ℝ} (h : ∀ u, 0 ≤ z u) (u : V ⊕ N) : 0 ≤ cut v z u := by
  unfold cut
  split_ifs
  · exact top_nonneg z
  · exact le_min (h u) (top_nonneg z)

variable {J v}

/-- What it means for `x` to lie in the cone over `vertexLink K (chains J) v`. -/
theorem mem_cone_vertexLink {K : Cx V} {x : V ⊕ Mixed J → ℝ}
    (hx : x ∈ (vertexLink K (chains J) v).cone) :
    (∀ i, x (Sum.inr i) ≠ 0 → Sum.inl v ∈ i.1) ∧
    (∀ i j, x (Sum.inr i) ≠ 0 → x (Sum.inr j) ≠ 0 → i.1 ⊆ j.1 ∨ j.1 ⊆ i.1) ∧
    (∀ w, x (Sum.inl w) ≠ 0 → w ≠ v ∧ ∀ i, x (Sum.inr i) ≠ 0 → Sum.inl w ∈ i.1) := by
  obtain ⟨-, rfl | ⟨u, ⟨-, h2, -, h4⟩, hs⟩⟩ := hx
  · refine ⟨fun i h => absurd rfl h, fun i _ h => absurd rfl h, fun w h => absurd rfl h⟩
  · have hr : ∀ i, x (Sum.inr i) ≠ 0 → i ∈ u.toRight := fun i hi =>
      Finset.mem_toRight.2 (hs _ hi)
    have hmem : ∀ i, x (Sum.inr i) ≠ 0 → ∀ w ∈ insert v u.toLeft,
        u.toRight ∈ (chains J w).faces := fun i hi => h4 ⟨i, hr i hi⟩
    refine ⟨fun i hi =>
        (mem_chains.1 (hmem i hi v (Finset.mem_insert_self _ _))).2.1 i (hr i hi),
      fun i j hi hj =>
        (mem_chains.1 (hmem i hi v (Finset.mem_insert_self _ _))).2.2 i (hr i hi) j (hr j hj),
      fun w hw => ?_⟩
    have hwu : w ∈ u.toLeft := Finset.mem_toLeft.2 (hs _ hw)
    exact ⟨fun h => h2 (h ▸ hwu), fun i hi =>
      (mem_chains.1 (hmem i hi w (Finset.mem_insert_of_mem hwu))).2.1 i (hr i hi)⟩

/-- The weights of `x` on all sets of vertices. -/
noncomputable def wtOf (x : V ⊕ Mixed J → ℝ) (P : Finset (V ⊕ N)) : ℝ := by
  classical
  exact if h : P ∈ J.faces ∧ P.toLeft.Nonempty ∧ P.toRight.Nonempty then x (Sum.inr ⟨P, h⟩) else 0

theorem wtOf_val (x : V ⊕ Mixed J → ℝ) (i : Mixed J) : wtOf x i.1 = x (Sum.inr i) := by
  exact dif_pos i.2

theorem exists_of_wtOf_ne {x : V ⊕ Mixed J → ℝ} {P : Finset (V ⊕ N)} (h : wtOf x P ≠ 0) :
    ∃ i : Mixed J, i.1 = P ∧ x (Sum.inr i) ≠ 0 := by
  by_cases hP : P ∈ J.faces ∧ P.toLeft.Nonempty ∧ P.toRight.Nonempty
  · exact ⟨⟨P, hP⟩, rfl, fun h' => h ((wtOf_val x ⟨P, hP⟩).trans h')⟩
  · exact absurd (show wtOf x P = 0 from dif_neg hP) h

/-- Sums over all sets of vertices and over the simplices in `Mixed J`. -/
theorem sum_mixed (F : Finset (V ⊕ N) → ℝ)
    (hF : ∀ P, F P ≠ 0 → P ∈ J.faces ∧ P.toLeft.Nonempty ∧ P.toRight.Nonempty) :
    ∑ i : Mixed J, F i.1 = ∑ P, F P := by
  refine Fintype.sum_of_injective (fun i : Mixed J => i.1) (fun i j h => Subtype.ext h) _ _
    (fun P hP => ?_) fun i => rfl
  by_contra h
  exact hP ⟨⟨P, hF P h⟩, rfl⟩

theorem sum_wtOf (x : V ⊕ Mixed J → ℝ) (u : V ⊕ N) :
    ∑ P, (if u ∈ P then wtOf x P else 0) = ∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0 := by
  refine (sum_mixed (J := J) (fun P => if u ∈ P then wtOf x P else 0) fun P hP => ?_).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  · have h : wtOf x P ≠ 0 := fun h => hP (by simp [h])
    obtain ⟨i, rfl, -⟩ := exists_of_wtOf_ne h
    exact i.2
  · show (if u ∈ i.1 then wtOf x i.1 else 0) = _
    rw [wtOf_val]

theorem sum_wtOf' (x : V ⊕ Mixed J → ℝ) : ∑ P, wtOf x P = ∑ i : Mixed J, x (Sum.inr i) := by
  refine (sum_mixed (J := J) (wtOf x) fun P hP => ?_).symm.trans
    (Finset.sum_congr rfl fun i _ => wtOf_val x i)
  obtain ⟨i, rfl, -⟩ := exists_of_wtOf_ne hP
  exact i.2

section Inverse

variable {K : Cx V} {x : V ⊕ Mixed J → ℝ} (hx : x ∈ (vertexLink K (chains J) v).cone)
include hx

theorem sum_mem_le (u : V ⊕ N) :
    (∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0) ≤ ∑ i : Mixed J, x (Sum.inr i) :=
  Finset.sum_le_sum fun i _ => by
    have := hx.1 (Sum.inr i)
    split_ifs
    · exact le_rfl
    · exact this

theorem sum_mem_eq {u : V ⊕ N} (h : ∀ i, x (Sum.inr i) ≠ 0 → u ∈ i.1) :
    (∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0) = ∑ i : Mixed J, x (Sum.inr i) :=
  Finset.sum_congr rfl fun i _ => by
    by_cases hi : x (Sum.inr i) = 0
    · simp [hi]
    · rw [if_pos (h i hi)]

theorem top_sdMap : top (sdMap J v x) = ∑ i : Mixed J, x (Sum.inr i) := by
  have hval : ∀ e : N, sdMap J v x (Sum.inr e) =
      ∑ i : Mixed J, if Sum.inr e ∈ i.1 then x (Sum.inr i) else 0 := by
    intro e
    simp [sdMap]
  apply le_antisymm
  · refine Finset.fold_max_le.2 ⟨Finset.sum_nonneg fun i _ => hx.1 _, fun e _ => ?_⟩
    rw [hval e]
    exact sum_mem_le hx _
  · by_cases hex : ∃ i : Mixed J, x (Sum.inr i) ≠ 0
    · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i : Mixed J => x (Sum.inr i) ≠ 0) (fun i => i.1.card) (by
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
      have h0 := (Finset.mem_filter.1 hi₀).2
      obtain ⟨e, he⟩ := i₀.2.2.2
      have he' : Sum.inr e ∈ i₀.1 := Finset.mem_toRight.1 he
      have hall : ∀ i : Mixed J, x (Sum.inr i) ≠ 0 → Sum.inr e ∈ i.1 := by
        intro i hi
        have hle := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rcases (mem_cone_vertexLink hx).2.1 i₀ i h0 hi with h | h
        · exact h he'
        · rw [Finset.eq_of_subset_of_card_le h hle]
          exact he'
      refine Finset.le_fold_max.2 (Or.inr ⟨e, Finset.mem_univ _, ?_⟩)
      rw [hval e, sum_mem_eq hx hall]
    · push_neg at hex
      refine Finset.le_fold_max.2 (Or.inl (le_of_eq (Finset.sum_eq_zero fun i _ => hex i)))

theorem cut_sdMap (u : V ⊕ N) :
    cut v (sdMap J v x) u = ∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0 := by
  obtain ⟨f1, -, f3⟩ := mem_cone_vertexLink hx
  unfold cut
  rw [top_sdMap hx]
  by_cases hu : u = Sum.inl v
  · rw [if_pos hu, hu, sum_mem_eq hx f1]
  · rw [if_neg hu]
    have hs : sdMap J v x u = (∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0) +
        Sum.elim (fun w => x (Sum.inl w)) (fun _ => 0) u := if_neg hu
    rw [hs]
    cases u with
    | inr e =>
      simp only [Sum.elim_inr, add_zero]
      exact min_eq_left (sum_mem_le hx _)
    | inl w =>
      simp only [Sum.elim_inl]
      by_cases hw : x (Sum.inl w) = 0
      · rw [hw, add_zero]
        exact min_eq_left (sum_mem_le hx _)
      · rw [sum_mem_eq hx (f3 w hw).2]
        exact min_eq_right (le_add_of_nonneg_right (hx.1 _))

theorem sdInv_sdMap : sdInv J v (sdMap J v x) = x := by
  obtain ⟨f1, f2, f3⟩ := mem_cone_vertexLink hx
  funext u
  cases u with
  | inl w =>
    show max 0 (sdMap J v x (Sum.inl w) - top (sdMap J v x)) = x (Sum.inl w)
    rw [top_sdMap hx]
    by_cases hwv : w = v
    · have h1 : sdMap J v x (Sum.inl w) = 0 := if_pos (by rw [hwv])
      have h2 : x (Sum.inl w) = 0 := by
        by_contra h
        exact (f3 w h).1 hwv
      rw [h1, h2]
      exact max_eq_left (by
        have := Finset.sum_nonneg (s := Finset.univ) fun (i : Mixed J) _ => hx.1 (Sum.inr i)
        linarith)
    · have h1 : sdMap J v x (Sum.inl w) =
          (∑ i : Mixed J, if Sum.inl w ∈ i.1 then x (Sum.inr i) else 0) + x (Sum.inl w) :=
        if_neg fun h => hwv (Sum.inl_injective h)
      rw [h1]
      by_cases hw : x (Sum.inl w) = 0
      · rw [hw]
        exact max_eq_left (by linarith [sum_mem_le hx (Sum.inl w)])
      · rw [sum_mem_eq hx (f3 w hw).2, add_sub_cancel_left]
        exact max_eq_right (hx.1 _)
  | inr i =>
    show (if Sum.inl v ∈ i.1 then wt (top (sdMap J v x)) (cut v (sdMap J v x)) i.1 else 0) =
      x (Sum.inr i)
    by_cases hi : Sum.inl v ∈ i.1
    · have g1 : ∀ P, 0 ≤ wtOf x P := by
        intro P
        by_cases h : wtOf x P = 0
        · exact h.ge
        · obtain ⟨j, rfl, -⟩ := exists_of_wtOf_ne h
          rw [wtOf_val]
          exact hx.1 _
      have g2 : ∀ P Q, wtOf x P ≠ 0 → wtOf x Q ≠ 0 → P ⊆ Q ∨ Q ⊆ P := by
        intro P Q hP hQ
        obtain ⟨j, rfl, hj⟩ := exists_of_wtOf_ne hP
        obtain ⟨k, rfl, hk⟩ := exists_of_wtOf_ne hQ
        exact f2 j k hj hk
      have g3 : top (sdMap J v x) = ∑ P, wtOf x P := by
        rw [top_sdMap hx, sum_wtOf']
      have g4 : ∀ u, cut v (sdMap J v x) u = ∑ P, if u ∈ P then wtOf x P else 0 := by
        intro u
        rw [cut_sdMap hx, sum_wtOf]
      rw [if_pos hi, wt_eq_of_chain (wtOf x) g1 g2 _ _ g3 g4, wtOf_val]
    · rw [if_neg hi]
      by_contra h
      exact hi (f1 i (Ne.symm h))

end Inverse

/-- The subdivision map goes from the cone over `vertexLink K (chains J) v` to the cone over the
link of `v` in `J`. -/
theorem sdMap_mem {K : Cx V} (h2 : ∀ s ∈ K.faces, s.map Function.Embedding.inl ∈ J.faces)
    {x : V ⊕ Mixed J → ℝ} (hx : x ∈ (vertexLink K (chains J) v).cone) :
    sdMap J v x ∈ (linkIn J v).cone := by
  have hsum : ∀ u : V ⊕ N, 0 ≤ ∑ i : Mixed J, if u ∈ i.1 then x (Sum.inr i) else 0 := fun u =>
    Finset.sum_nonneg fun i _ => by
      have := hx.1 (Sum.inr i)
      split_ifs
      · exact this
      · exact le_rfl
  refine ⟨fun u => ?_, ?_⟩
  · unfold sdMap
    split_ifs
    · exact le_rfl
    · refine add_nonneg (hsum u) ?_
      cases u with
      | inl w => exact hx.1 _
      | inr e => exact le_rfl
  · obtain ⟨-, rfl | ⟨u, ⟨h1, h3, h4, h5⟩, hs⟩⟩ := hx
    · left
      funext u
      cases u <;> simp [sdMap]
    · right
      have hval : ∀ q, sdMap J v x q ≠ 0 → q ≠ Sum.inl v ∧
          ((∃ i ∈ u.toRight, q ∈ i.1) ∨ ∃ w ∈ u.toLeft, q = Sum.inl w) := by
        intro q hq
        have hqv : q ≠ Sum.inl v := fun h => hq (if_pos h)
        refine ⟨hqv, ?_⟩
        by_contra hc
        push_neg at hc
        apply hq
        have h6 : sdMap J v x q = (∑ i : Mixed J, if q ∈ i.1 then x (Sum.inr i) else 0) +
          Sum.elim (fun w => x (Sum.inl w)) (fun _ => 0) q := if_neg hqv
        have h7 : (∑ i : Mixed J, if q ∈ i.1 then x (Sum.inr i) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : x (Sum.inr i) = 0
          · simp [hi]
          · exact if_neg (hc.1 i (Finset.mem_toRight.2 (hs _ hi)))
        rw [h6, h7, zero_add]
        cases q with
        | inr e => rfl
        | inl w =>
          show x (Sum.inl w) = 0
          by_contra h
          exact hc.2 w (Finset.mem_toLeft.2 (hs _ h)) rfl
      by_cases ht : u.toRight.Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image u.toRight (fun i => i.1.card) ht
        have hv := mem_chains.1 (h5 ht v (Finset.mem_insert_self _ _))
        have hvm : Sum.inl v ∈ m.1 := hv.2.1 m hm
        refine ⟨m.1.erase (Sum.inl v), ⟨?_, Finset.notMem_erase _ _, ?_⟩, fun q hq => ?_⟩
        · obtain ⟨e, he⟩ := m.2.2.2
          exact ⟨Sum.inr e, Finset.mem_erase.2 ⟨by simp, Finset.mem_toRight.1 he⟩⟩
        · rw [Finset.insert_erase hvm]
          exact m.2.1
        · obtain ⟨hqv, ⟨i, hi, hqi⟩ | ⟨w, hw, rfl⟩⟩ := hval q hq
          · refine Finset.mem_erase.2 ⟨hqv, ?_⟩
            rcases hv.2.2 i hi m hm with h | h
            · exact h hqi
            · rw [Finset.eq_of_subset_of_card_le h (hmax i hi)]
              exact hqi
          · exact Finset.mem_erase.2 ⟨hqv,
              (mem_chains.1 (h5 ht w (Finset.mem_insert_of_mem hw))).2.1 m hm⟩
      · have hl : u.toLeft.Nonempty := by
          obtain ⟨q, hq⟩ := h1
          cases q with
          | inl w => exact ⟨w, Finset.mem_toLeft.2 hq⟩
          | inr i => exact absurd ⟨i, Finset.mem_toRight.2 hq⟩ ht
        refine ⟨u.toLeft.map Function.Embedding.inl, ⟨hl.map, ?_, ?_⟩, fun q hq => ?_⟩
        · intro h
          obtain ⟨w, hw, e⟩ := Finset.mem_map.1 h
          have e' : w = v := Sum.inl_injective e
          rw [e'] at hw
          exact h3 hw
        · have h6 := h2 _ h4
          rw [Finset.map_insert] at h6
          exact h6
        · obtain ⟨-, ⟨i, hi, -⟩ | ⟨w, hw, rfl⟩⟩ := hval q hq
          · exact absurd ⟨i, hi⟩ ht
          · exact Finset.mem_map.2 ⟨w, hw, rfl⟩

/-- Facts on a point `z` of the cone over the link of `v` in `J`. -/
theorem mem_cone_linkIn {z : V ⊕ N → ℝ} (hz : z ∈ (linkIn J v).cone) (hz0 : z ≠ 0) :
    ∃ P ∈ J.faces, Sum.inl v ∈ P ∧ ∀ u, z u ≠ 0 → u ∈ P ∧ u ≠ Sum.inl v := by
  obtain ⟨-, h | ⟨P, ⟨-, h2, h3⟩, hs⟩⟩ := hz
  · exact absurd h hz0
  · exact ⟨_, h3, Finset.mem_insert_self _ _, fun u hu =>
      ⟨Finset.mem_insert_of_mem (hs u hu), fun h => h2 (h ▸ hs u hu)⟩⟩

/-- A set with positive weight contains `v`, contains each vertex with a value above `top z`, and is
a simplex in `Mixed J`. -/
theorem of_wt_ne {z : V ⊕ N → ℝ} (hz : z ∈ (linkIn J v).cone) {P : Finset (V ⊕ N)}
    (hP : wt (top z) (cut v z) P ≠ 0) (hne : P.Nonempty) :
    Sum.inl v ∈ P ∧ (∀ w, top z ≤ z (Sum.inl w) → Sum.inl w ∈ P) ∧
      P ∈ J.faces ∧ P.toLeft.Nonempty ∧ P.toRight.Nonempty := by
  obtain ⟨u, hu⟩ := hne
  have hcv : cut v z (Sum.inl v) = top z := if_pos rfl
  have hv : Sum.inl v ∈ P := by
    by_contra h
    have := wt_lt hP hu h
    rw [hcv] at this
    exact absurd (cut_le v z u) (not_le.2 this)
  have hpos : 0 < top z := by
    have := wt_pos hP hv
    rwa [hcv] at this
  have hz0 : z ≠ 0 := by
    rintro rfl
    obtain ⟨e, he⟩ := exists_eq_top hpos
    exact hpos.ne' he.symm
  obtain ⟨Q, hQ, hvQ, hs⟩ := mem_cone_linkIn hz hz0
  refine ⟨hv, fun w hw => ?_, ?_, ⟨v, Finset.mem_toLeft.2 hv⟩, ?_⟩
  · by_contra h
    have h1 := wt_lt hP hv h
    rw [hcv] at h1
    by_cases hwv : w = v
    · exact h (hwv ▸ hv)
    · have h2 : cut v z (Sum.inl w) = min (z (Sum.inl w)) (top z) :=
        if_neg fun h => hwv (Sum.inl_injective h)
      rw [h2, min_eq_right hw] at h1
      exact lt_irrefl _ h1
  · refine (J.isRelLowerSet_faces hQ).2 (fun q hq => ?_) ⟨u, hu⟩
    by_cases hqv : q = Sum.inl v
    · rw [hqv]
      exact hvQ
    · have h1 := wt_pos hP hq
      have h2 : cut v z q = min (z q) (top z) := if_neg hqv
      rw [h2] at h1
      exact (hs q (lt_of_lt_of_le h1 (min_le_left _ _)).ne').1
  · obtain ⟨e, he⟩ := exists_eq_top hpos
    refine ⟨e, Finset.mem_toRight.2 ?_⟩
    by_contra h
    have h1 := wt_lt hP hv h
    have h2 : cut v z (Sum.inr e) = min (z (Sum.inr e)) (top z) := if_neg (by simp)
    rw [hcv, h2, he, min_self] at h1
    exact lt_irrefl _ h1

theorem sdMap_sdInv {z : V ⊕ N → ℝ} (hz : z ∈ (linkIn J v).cone) :
    sdMap J v (sdInv J v z) = z := by
  have hzv : z (Sum.inl v) = 0 := by
    by_cases hz0 : z = 0
    · rw [hz0]
      rfl
    · obtain ⟨P, -, -, hs⟩ := mem_cone_linkIn hz hz0
      by_contra h
      exact (hs _ h).2 rfl
  have hsum : ∀ u, (∑ i : Mixed J, if u ∈ i.1 then sdInv J v z (Sum.inr i) else 0) = cut v z u := by
    intro u
    refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sum_mixed (J := J) (fun P => if u ∈ P then wt (top z) (cut v z) P else 0) fun P hP => ?_))
      (sum_wt (cut_nonneg v hz.1) (cut_le v z) (top_nonneg z) u)
    · show _ = if u ∈ i.1 then wt (top z) (cut v z) i.1 else 0
      by_cases hu : u ∈ i.1
      · rw [if_pos hu, if_pos hu]
        show (if Sum.inl v ∈ i.1 then wt (top z) (cut v z) i.1 else 0) = _
        by_cases hv : Sum.inl v ∈ i.1
        · rw [if_pos hv]
        · rw [if_neg hv]
          by_contra h
          exact hv (of_wt_ne hz (Ne.symm h) ⟨u, hu⟩).1
      · rw [if_neg hu, if_neg hu]
    · have hP' : (if u ∈ P then wt (top z) (cut v z) P else 0) ≠ 0 := hP
      by_cases hu : u ∈ P
      · rw [if_pos hu] at hP'
        exact (of_wt_ne hz hP' ⟨u, hu⟩).2.2
      · exact absurd (if_neg hu) hP'
  funext u
  by_cases hu : u = Sum.inl v
  · rw [hu, hzv]
    exact if_pos rfl
  · have h1 : sdMap J v (sdInv J v z) u =
        (∑ i : Mixed J, if u ∈ i.1 then sdInv J v z (Sum.inr i) else 0) +
          Sum.elim (fun w => sdInv J v z (Sum.inl w)) (fun _ => 0) u := if_neg hu
    have h2 : cut v z u = min (z u) (top z) := if_neg hu
    rw [h1, hsum u, h2]
    cases u with
    | inr e =>
      simp only [Sum.elim_inr, add_zero]
      exact min_eq_left (le_top z e)
    | inl w =>
      show min (z (Sum.inl w)) (top z) + max 0 (z (Sum.inl w) - top z) = z (Sum.inl w)
      rcases le_total (z (Sum.inl w)) (top z) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
      · rw [min_eq_right h, max_eq_right (by linarith)]
        ring

theorem sdInv_mem {K : Cx V} (h1 : ∀ P ∈ J.faces, P.toLeft.Nonempty → P.toLeft ∈ K.faces)
    {z : V ⊕ N → ℝ} (hz : z ∈ (linkIn J v).cone) :
    sdInv J v z ∈ (vertexLink K (chains J) v).cone := by
  refine ⟨fun u => ?_, ?_⟩
  · cases u with
    | inl w => exact le_max_left _ _
    | inr i =>
      show 0 ≤ if Sum.inl v ∈ i.1 then wt (top z) (cut v z) i.1 else 0
      split_ifs
      · exact wt_nonneg _ _ _
      · exact le_rfl
  · by_cases h0 : sdInv J v z = 0
    · exact Or.inl h0
    right
    classical
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply h0
      funext u
      have ht : top (0 : V ⊕ N → ℝ) = 0 := by
        by_contra h
        have hpos := lt_of_le_of_ne (top_nonneg (0 : V ⊕ N → ℝ)) (Ne.symm h)
        obtain ⟨e, he⟩ := exists_eq_top hpos
        exact h he.symm
      cases u with
      | inl w =>
        show max 0 ((0 : V ⊕ N → ℝ) (Sum.inl w) - top (0 : V ⊕ N → ℝ)) = 0
        rw [ht]
        simp
      | inr i =>
        by_contra h
        have h' : (if Sum.inl v ∈ i.1 then wt (top (0 : V ⊕ N → ℝ)) (cut v 0) i.1 else 0) ≠ 0 := h
        by_cases hv : Sum.inl v ∈ i.1
        · rw [if_pos hv] at h'
          have := wt_pos h' hv
          have hc : cut v (0 : V ⊕ N → ℝ) (Sum.inl v) = top (0 : V ⊕ N → ℝ) := if_pos rfl
          rw [hc, ht] at this
          exact lt_irrefl _ this
        · exact h' (if_neg hv)
    obtain ⟨Q, hQ, hvQ, hs⟩ := mem_cone_linkIn hz hz0
    have hr : ∀ i : Mixed J, sdInv J v z (Sum.inr i) ≠ 0 →
        Sum.inl v ∈ i.1 ∧ wt (top z) (cut v z) i.1 ≠ 0 := by
      intro i hi
      have hi' : (if Sum.inl v ∈ i.1 then wt (top z) (cut v z) i.1 else 0) ≠ 0 := hi
      by_cases hv : Sum.inl v ∈ i.1
      · rw [if_pos hv] at hi'
        exact ⟨hv, hi'⟩
      · exact absurd (if_neg hv) hi'
    have hl : ∀ w, sdInv J v z (Sum.inl w) ≠ 0 → top z < z (Sum.inl w) := by
      intro w hw
      by_contra h
      push_neg at h
      exact hw (max_eq_left (by linarith : z (Sum.inl w) - top z ≤ 0))
    let F : Finset (V ⊕ Mixed J) := Finset.univ.filter fun u => sdInv J v z u ≠ 0
    have hF : ∀ u, u ∈ F ↔ sdInv J v z u ≠ 0 := fun u => by simp [F]
    have hFl : ∀ w ∈ F.toLeft, Sum.inl w ∈ Q ∧ (Sum.inl w : V ⊕ N) ≠ Sum.inl v := by
      intro w hw
      have h2 := hl w ((hF _).1 (Finset.mem_toLeft.1 hw))
      exact hs _ (lt_of_le_of_lt (top_nonneg z) h2).ne'
    refine ⟨F, ⟨?_, ?_, ?_, fun ht w hw => ⟨ht, fun i hi => ?_, fun i hi j hj => ?_⟩⟩,
      fun u hu => (hF u).2 hu⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply h0
      funext u
      by_contra hu
      have := (hF u).2 hu
      rw [h] at this
      exact absurd this (Finset.notMem_empty u)
    · intro h
      exact (hFl v h).2 rfl
    · have hQK := h1 Q hQ ⟨v, Finset.mem_toLeft.2 hvQ⟩
      refine (K.isRelLowerSet_faces hQK).2 (fun w hw => ?_) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_toLeft.2 hvQ
      · exact Finset.mem_toLeft.2 (hFl w hw).1
    · obtain ⟨hv, hwt⟩ := hr i ((hF _).1 (Finset.mem_toRight.1 hi))
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hv
      · exact (of_wt_ne hz hwt ⟨_, hv⟩).2.1 w
          (hl w ((hF _).1 (Finset.mem_toLeft.1 hw))).le
    · exact wt_chain (hr i ((hF _).1 (Finset.mem_toRight.1 hi))).2
        (hr j ((hF _).1 (Finset.mem_toRight.1 hj))).2

/-- **The barycentric subdivision relative to `K` is a piecewise linear homeomorphism.** -/
theorem paEquiv_sd {K : Cx V} (h1 : ∀ P ∈ J.faces, P.toLeft.Nonempty → P.toLeft ∈ K.faces)
    (h2 : ∀ s ∈ K.faces, s.map Function.Embedding.inl ∈ J.faces) (v : V) :
    PAEquiv (sdMap J v) (sdInv J v) (vertexLink K (chains J) v).cone (linkIn J v).cone where
  mapsTo _ hx := sdMap_mem h2 hx
  mapsTo_inv _ hz := sdInv_mem h1 hz
  left_inv _ hx := sdInv_sdMap hx
  right_inv _ hz := sdMap_sdInv hz
  pa := pa_sdMap J v
  pa_inv := pa_sdInv J v

/-- **A complex around `K` whose links are spheres gives a thickening of `K`.** -/
theorem isThickening_of_links {K : Cx V} {J : Cx (V ⊕ N)}
    (h1 : ∀ P ∈ J.faces, P.toLeft.Nonempty → P.toLeft ∈ K.faces)
    (h2 : ∀ s ∈ K.faces, s.map Function.Embedding.inl ∈ J.faces)
    (h3 : ∀ P ∈ J.faces, P.toLeft.Nonempty → P.card ≤ 5)
    (h4 : ∀ v, ∃ f g, PAEquiv f g (linkIn J v).cone (Set.univ : Set (Fin 4 → ℝ))) :
    IsThickening K (chains J) where
  dim v t ht := by
    have hcard : ∀ i ∈ t, i.1.card ∈ Finset.Icc 2 5 := by
      intro i _
      obtain ⟨a, ha⟩ := i.2.2.1
      obtain ⟨e, he⟩ := i.2.2.2
      refine Finset.mem_Icc.2 ⟨?_, h3 i.1 i.2.1 i.2.2.1⟩
      have hsub : ({Sum.inl a, Sum.inr e} : Finset (V ⊕ N)) ⊆ i.1 := by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_toLeft.1 ha
        · rw [Finset.mem_singleton.1 hq]
          exact Finset.mem_toRight.1 he
      have h := Finset.card_le_card hsub
      rwa [Finset.card_pair (by simp)] at h
    have h := Finset.card_le_card_of_injOn (fun i : Mixed J => i.1.card) hcard (by
      intro i hi j hj hij
      have hij' : i.1.card = j.1.card := hij
      rcases (mem_chains.1 ht).2.2 i hi j hj with h | h
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hij'.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hij'.le).symm)
    simpa using h
  meet s t hs ht h := by
    obtain ⟨i, hi⟩ := ht
    refine (K.isRelLowerSet_faces (h1 i.1 i.2.1 i.2.2.1)).2 (fun v hv => ?_) hs
    exact Finset.mem_toLeft.2 ((mem_chains.1 (h v hv)).2.1 i hi)
  full v w t ht h := by
    refine ⟨(mem_chains.1 ht).1, fun i hi => ?_, (mem_chains.1 ht).2.2⟩
    exact (mem_chains.1 (h i hi)).2.1 i (Finset.mem_singleton_self i)
  cover i := by
    obtain ⟨v, hv⟩ := i.2.2.1
    refine ⟨v, Finset.singleton_nonempty i, fun j hj => ?_, fun j hj k hk => ?_⟩
    · rw [Finset.mem_singleton.1 hj]
      exact Finset.mem_toLeft.1 hv
    · rw [Finset.mem_singleton.1 hj, Finset.mem_singleton.1 hk]
      exact Or.inl (Finset.Subset.refl _)
  sphere v := by
    obtain ⟨f, g, h⟩ := h4 v
    exact ⟨_, _, ((paEquiv_sd h1 h2 v).trans h).isPLHomeo⟩

end Thickening

end SmoothCAT

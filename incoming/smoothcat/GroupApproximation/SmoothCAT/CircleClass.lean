import GroupApproximation.SmoothCAT.MetricParts

/-!
# The class of good links with their matrices

Lemma A of the written proof is about a complex `L` and all links in it. In the link of a vertex the
matrix changes: at the neighbours in `V` of a vertex in `V` the diagonal entry becomes `3/4`. The class
`IsGoodPair` contains `L` with the matrix `linkGram 0`, and it passes to links (`IsGoodPair.link`).

* `IsGoodLink.face`: pairwise adjacent vertices, one of them in `W`, are the vertices of a simplex.
* `IsGoodLink.link`: a link in a good link is a good link.
* `IsGoodPair.ge`: on a simplex the quadratic form is at least `3/4` of the square of each coordinate.
* `IsGoodPair.isGram`: so the matrix is positive definite on each simplex.
* `IsGoodPair.mul_le`: the product of two points of a simplex is at least the product of their
  coordinates at a vertex in `W`.
-/

namespace SmoothCAT

/-! ### Faces -/

section Faces

variable {U : Type*} {L : Cx U}

theorem face_mono {s t : Finset U} (h : s ∈ L.faces) (hts : t ⊆ s) (ht : t.Nonempty) :
    t ∈ L.faces :=
  (L.isRelLowerSet_faces h).2 hts ht

theorem singleton_face {s : Finset U} (h : s ∈ L.faces) {a : U} (ha : a ∈ s) : {a} ∈ L.faces :=
  face_mono h (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)

variable [DecidableEq U]

theorem pair_face {s : Finset U} (h : s ∈ L.faces) {a b : U} (ha : a ∈ s) (hb : b ∈ s) :
    {a, b} ∈ L.faces :=
  face_mono h (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty _ _)

theorem pair_face_comm {a b : U} (h : {a, b} ∈ L.faces) : {b, a} ∈ L.faces := by
  rwa [Finset.pair_comm]

theorem diag_face {a b : U} (h : {a, b} ∈ L.faces) : {a, a} ∈ L.faces :=
  pair_face h (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)

theorem pairs_insert {v : U} {q : Finset U} (h0 : {v, v} ∈ L.faces)
    (hq : ∀ a ∈ q, ∀ b ∈ q, {a, b} ∈ L.faces) (hv : ∀ a ∈ q, {a, v} ∈ L.faces) :
    ∀ a ∈ insert v q, ∀ b ∈ insert v q, {a, b} ∈ L.faces := by
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with ea | ha' <;> rcases Finset.mem_insert.1 hb with eb | hb'
  · rw [ea, eb]
    exact h0
  · rw [ea]
    exact pair_face_comm (hv b hb')
  · rw [eb]
    exact hv a ha'
  · exact hq a ha' b hb'

theorem link_face_sub {v : U} {s : Finset U} (h : s ∈ (linkCx L v).faces) : s ∈ L.faces := by
  obtain ⟨h1, -, h2⟩ := h
  exact face_mono h2 (Finset.subset_insert _ _) h1

theorem pair_link {v a b : U} (h : {a, b} ∈ (linkCx L v).faces) :
    a ≠ v ∧ b ≠ v ∧ {a, b} ∈ L.faces ∧ {a, v} ∈ L.faces ∧ {b, v} ∈ L.faces := by
  obtain ⟨-, h1, h2⟩ := h
  have ha : a ∈ insert v ({a, b} : Finset U) := by simp
  have hb : b ∈ insert v ({a, b} : Finset U) := by simp
  have hv : v ∈ insert v ({a, b} : Finset U) := Finset.mem_insert_self _ _
  exact ⟨fun e => h1 (by simp [e]), fun e => h1 (by simp [e]), pair_face h2 ha hb,
    pair_face h2 ha hv, pair_face h2 hb hv⟩

theorem single_link {v a : U} (h : {a} ∈ (linkCx L v).faces) : a ≠ v ∧ {a, v} ∈ L.faces := by
  have h' : {a, a} ∈ (linkCx L v).faces := by
    rw [Finset.pair_eq_singleton]
    exact h
  exact ⟨(pair_link h').1, (pair_link h').2.2.2.1⟩

end Faces

/-! ### Good links -/

section Good

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)}

theorem mem_nbrs_iff {u : W} {w : V} : w ∈ nbrs L u ↔ {Sum.inl w, Sum.inr u} ∈ L.faces := Iff.rfl

omit [DecidableEq V] [DecidableEq W] in
theorem mem_disjSum_empty {s : Finset V} {a : V ⊕ W} (h : a ∈ s.disjSum (∅ : Finset W)) :
    ∃ w ∈ s, a = Sum.inl w := by
  rcases a with w | u
  · exact ⟨w, Finset.inl_mem_disjSum.1 h, rfl⟩
  · exact absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty u)

/-- Pairwise adjacent vertices, one of them in `W`, are the vertices of a simplex. -/
theorem IsGoodLink.face (hL : IsGoodLink L) {q : Finset (V ⊕ W)}
    (hq : ∀ a ∈ q, ∀ b ∈ q, {a, b} ∈ L.faces) {u : W} (hu : Sum.inr u ∈ q) : q ∈ L.faces := by
  have e : q.toLeft.disjSum q.toRight = q := Finset.toLeft_disjSum_toRight
  have k : q.toLeft.disjSum q.toRight ∈ L.faces := by
    refine hL.join _ _ (by rw [e]; exact ⟨_, hu⟩)
      (fun hs => hL.simplex u _ hs fun w hw => mem_nbrs_iff.2 ?_) (fun a ha b hb => ?_)
      fun a ha w hw => mem_nbrs_iff.2 ?_
    · exact hq _ (Finset.mem_toLeft.1 hw) _ hu
    · exact hq _ (Finset.mem_toRight.1 ha) _ (Finset.mem_toRight.1 hb)
    · exact hq _ (Finset.mem_toLeft.1 hw) _ (Finset.mem_toRight.1 ha)
  rwa [e] at k

/-- No simplex has three vertices in `V`. -/
theorem IsGoodLink.not_three (hL : IsGoodLink L) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces) {w w' w'' : V}
    (h : Sum.inl w ∈ s) (h' : Sum.inl w' ∈ s) (h'' : Sum.inl w'' ∈ s) (n1 : w ≠ w') (n2 : w ≠ w'')
    (n3 : w' ≠ w'') : False :=
  absurd (hL.graph s hs) (not_le.2 (Finset.two_lt_card.2 ⟨w, Finset.mem_toLeft.2 h, w',
    Finset.mem_toLeft.2 h', w'', Finset.mem_toLeft.2 h'', n1, n2, n3⟩))

theorem IsGoodLink.link_face (hL : IsGoodLink L) {v : V ⊕ W} {q : Finset (V ⊕ W)} (hn : q.Nonempty)
    (hq : ∀ a ∈ q, ∀ b ∈ q, {a, b} ∈ L.faces) (hv : ∀ a ∈ q, a ≠ v ∧ {a, v} ∈ L.faces) {u : W}
    (hu : Sum.inr u ∈ insert v q) : q ∈ (linkCx L v).faces := by
  refine ⟨hn, fun h => (hv v h).1 rfl, hL.face (pairs_insert ?_ hq fun a ha => (hv a ha).2) hu⟩
  obtain ⟨c, hc⟩ := hn
  exact diag_face (pair_face_comm (hv c hc).2)

theorem IsGoodLink.link_pair (hL : IsGoodLink L) {v a b : V ⊕ W} (h : {a, b} ∈ L.faces)
    (ha : {a, v} ∈ L.faces) (hb : {b, v} ∈ L.faces) (na : a ≠ v) (nb : b ≠ v) {u : W}
    (hu : Sum.inr u = v ∨ Sum.inr u = a ∨ Sum.inr u = b) : {a, b} ∈ (linkCx L v).faces := by
  refine hL.link_face (Finset.insert_nonempty _ _) (fun _ hx _ hy => pair_face h hx hy)
    (fun x hx => ?_) (u := u) ?_
  · rcases Finset.mem_insert.1 hx with e | hx
    · rw [e]
      exact ⟨na, ha⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨nb, hb⟩
  · rcases hu with e | e | e <;> rw [e] <;> simp

theorem IsGoodLink.nbrs_link_subset (hL : IsGoodLink L) {v : V ⊕ W} {x y : W}
    (h : {Sum.inr x, Sum.inr y} ∈ (linkCx L v).faces) (hs : nbrs L x ⊆ nbrs L y) :
    nbrs (linkCx L v) x ⊆ nbrs (linkCx L v) y := by
  intro w hw
  have k := pair_link h
  have j := pair_link (mem_nbrs_iff.1 hw)
  exact mem_nbrs_iff.2 (hL.link_pair (mem_nbrs_iff.1 (hs (mem_nbrs_iff.2 j.2.2.1))) j.2.2.2.1 k.2.2.2.2 j.1 k.2.1
    (u := y) (Or.inr (Or.inr rfl)))

/-- **A link in a good link is a good link.** -/
theorem IsGoodLink.link (hL : IsGoodLink L) (v : V ⊕ W) : IsGoodLink (linkCx L v) where
  graph s hs := hL.graph s (link_face_sub hs)
  simplex u s hn h := by
    have k := fun w (hw : w ∈ s) => pair_link (mem_nbrs_iff.1 (h w hw))
    have f : s.disjSum ∅ ∈ L.faces := hL.simplex u s hn fun w hw => mem_nbrs_iff.2 (k w hw).2.2.1
    obtain ⟨w0, hw0⟩ := hn
    have g : insert (Sum.inr u) (s.disjSum ∅) ∈ (linkCx L v).faces := by
      refine hL.link_face (Finset.insert_nonempty _ _)
        (pairs_insert (diag_face (pair_face_comm (k w0 hw0).2.2.1)) (fun _ ha _ hb => pair_face f ha hb)
          fun a ha => ?_) (fun a ha => ?_) (u := u)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · obtain ⟨w, hw, rfl⟩ := mem_disjSum_empty ha
        exact (k w hw).2.2.1
      · rcases Finset.mem_insert.1 ha with e | ha
        · rw [e]
          exact ⟨(k w0 hw0).2.1, (k w0 hw0).2.2.2.2⟩
        · obtain ⟨w, hw, rfl⟩ := mem_disjSum_empty ha
          exact ⟨(k w hw).1, (k w hw).2.2.2.1⟩
    exact face_mono g (Finset.subset_insert _ _) ⟨Sum.inl w0, Finset.inl_mem_disjSum.2 hw0⟩
  chain u u' h := (hL.chain u u' (pair_link h).2.2.1).imp (hL.nbrs_link_subset h)
    (hL.nbrs_link_subset (pair_face_comm h))
  join s t hn hs ht hst := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · obtain ⟨a, ha⟩ := hn
      obtain ⟨w, hw, -⟩ := mem_disjSum_empty ha
      exact hs ⟨w, hw⟩
    · have key : ∀ a ∈ s.disjSum t, ∀ b ∈ s.disjSum t, {a, b} ∈ (linkCx L v).faces := by
        rintro (w | x) ha (w' | y) hb
        · have hw := Finset.inl_mem_disjSum.1 ha
          exact pair_face (hs ⟨w, hw⟩) (Finset.inl_mem_disjSum.2 hw)
            (Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hb))
        · exact mem_nbrs_iff.1 (hst y (Finset.inr_mem_disjSum.1 hb) w (Finset.inl_mem_disjSum.1 ha))
        · exact pair_face_comm
            (mem_nbrs_iff.1 (hst x (Finset.inr_mem_disjSum.1 ha) w' (Finset.inl_mem_disjSum.1 hb)))
        · exact ht x (Finset.inr_mem_disjSum.1 ha) y (Finset.inr_mem_disjSum.1 hb)
      exact hL.link_face hn (fun a ha b hb => (pair_link (key a ha b hb)).2.2.1)
        (fun a ha => ⟨(pair_link (key a ha a ha)).1, (pair_link (key a ha a ha)).2.2.2.1⟩) (u := u)
        (Finset.mem_insert_of_mem (Finset.inr_mem_disjSum.2 hu))
  no_square u u' h a b h1 h2 h3 h4 := by
    have k1 := pair_link h1
    have k2 := pair_link h2
    have k3 := pair_link h3
    have k4 := pair_link h4
    have h' : {Sum.inr u, Sum.inr u'} ∉ L.faces := fun k =>
      h (hL.link_pair k k1.2.2.2.2 k2.2.2.2.2 k1.2.1 k2.2.1 (u := u) (Or.inr (Or.inl rfl)))
    have hab := hL.no_square u u' h' a b k1.2.2.1 k2.2.2.1 k3.2.2.1 k4.2.2.1
    have fin : ∀ x : W, (Sum.inr x = v ∨ Sum.inr x = a ∨ Sum.inr x = b) →
        {a, b} ∈ (linkCx L v).faces := fun x hx =>
      hL.link_pair hab k1.2.2.2.1 k3.2.2.2.1 k1.1 k3.1 (u := x) hx
    rcases v with w0 | x
    · rcases a with w | x
      · rcases b with w' | x
        · by_cases e : w = w'
          · rw [← e]
            exact diag_face h1
          · exfalso
            have f : ({w0, w, w'} : Finset V).disjSum ∅ ∈ L.faces := by
              refine hL.simplex u _ (Finset.insert_nonempty _ _) fun y hy => mem_nbrs_iff.2 ?_
              rcases Finset.mem_insert.1 hy with e | hy
              · rw [e]
                exact pair_face_comm k1.2.2.2.2
              · rcases Finset.mem_insert.1 hy with e | hy
                · rw [e]
                  exact k1.2.2.1
                · rw [Finset.mem_singleton.1 hy]
                  exact k3.2.2.1
            exact hL.not_three f (w := w0) (w' := w) (w'' := w') (Finset.inl_mem_disjSum.2 (by simp))
              (Finset.inl_mem_disjSum.2 (by simp)) (Finset.inl_mem_disjSum.2 (by simp))
              (fun e => k1.1 (by rw [e])) (fun e => k3.1 (by rw [e])) e
        · exact fin x (Or.inr (Or.inr rfl))
      · exact fin x (Or.inr (Or.inl rfl))
    · exact fin x (Or.inl rfl)

/-! ### The matrices -/

/-- A good link with a matrix. On each simplex the vertices in `W` are orthogonal to all others and have
length `1`. Two adjacent vertices in `V` have length `1` and the angle `π/3`; a vertex in `V` without
neighbours in `V` may be shorter. -/
structure IsGoodPair (Γ : SimpleGraph V) (L : Cx (V ⊕ W)) (G : Matrix (V ⊕ W) (V ⊕ W) ℝ) : Prop where
  good : IsGoodLink L
  symm : ∀ a b, G a b = G b a
  diagR : ∀ u, {Sum.inr u} ∈ L.faces → G (Sum.inr u) (Sum.inr u) = 1
  cross : ∀ a u, a ≠ Sum.inr u → {a, Sum.inr u} ∈ L.faces → G a (Sum.inr u) = 0
  diagL : ∀ w, {Sum.inl w} ∈ L.faces → 3 / 4 ≤ G (Sum.inl w) (Sum.inl w)
  edge : ∀ w w', w ≠ w' → {Sum.inl w, Sum.inl w'} ∈ L.faces →
    G (Sum.inl w) (Sum.inl w) = 1 ∧ G (Sum.inl w) (Sum.inl w') = 1 / 2 ∧ Γ.Adj w w'

variable {Γ : SimpleGraph V} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

/-- The class passes to links of vertices. -/
theorem IsGoodPair.link (h : IsGoodPair Γ L G) (v : V ⊕ W) :
    IsGoodPair Γ (linkCx L v) (linkMatrix G v) := by
  have keyR : ∀ a u, Sum.inr u ≠ v → {Sum.inr u, v} ∈ L.faces →
      linkMatrix G v a (Sum.inr u) = G a (Sum.inr u) := by
    intro a u n k
    have z := h.cross v u (Ne.symm n) (pair_face_comm k)
    simp only [linkMatrix, z, mul_zero, zero_div, sub_zero]
  have keyL : ∀ a b u, v = Sum.inr u → a ≠ v → {a, v} ∈ L.faces → linkMatrix G v a b = G a b := by
    intro a b u e n k
    rw [e] at n k
    have z := h.cross a u n k
    simp only [linkMatrix, e, z, zero_mul, zero_div, sub_zero]
  refine ⟨h.good.link v, fun a b => ?_, fun u k => ?_, fun a u n k => ?_, fun w k => ?_,
    fun w w' n k => ?_⟩
  · unfold linkMatrix
    rw [h.symm a b, h.symm a v, h.symm v b]
    ring
  · have j := single_link k
    rw [keyR _ u j.1 j.2]
    exact h.diagR u (singleton_face j.2 (Finset.mem_insert_self _ _))
  · have j := pair_link k
    rw [keyR a u j.2.1 j.2.2.2.2]
    exact h.cross a u n j.2.2.1
  · have j := single_link k
    rcases v with w0 | u0
    · have n : w ≠ w0 := fun e => j.1 (by rw [e])
      obtain ⟨g1, g2, -⟩ := h.edge w w0 n j.2
      obtain ⟨g3, g4, -⟩ := h.edge w0 w (Ne.symm n) (pair_face_comm j.2)
      simp only [linkMatrix, g1, g2, g3, g4]
      norm_num
    · rw [keyL _ _ u0 rfl j.1 j.2]
      exact h.diagL w (singleton_face j.2 (Finset.mem_insert_self _ _))
  · have j := pair_link k
    rcases v with w0 | u0
    · exfalso
      obtain ⟨-, -, f⟩ := k
      exact h.good.not_three f (w := w0) (w' := w) (w'' := w') (by simp) (by simp) (by simp)
        (fun e => j.1 (by rw [e])) (fun e => j.2.1 (by rw [e])) n
    · rw [keyL _ _ u0 rfl j.1 j.2.2.2.1, keyL _ _ u0 rfl j.1 j.2.2.2.1]
      exact h.edge w w' n j.2.2.1

/-- The class passes to links in links. -/
theorem IsGoodPair.of_isLinkOf (h : IsGoodPair Γ L G) {L' : Cx (V ⊕ W)}
    {G' : Matrix (V ⊕ W) (V ⊕ W) ℝ} (k : IsLinkOf L G L' G') : IsGoodPair Γ L' G' := by
  induction k with
  | refl => exact h
  | step u _ _ ih => exact ih.link u

theorem linkGram_zero : linkGram (V := V) (W := W) 0 = threeValues (1 / 2) 0 0 := by
  unfold linkGram
  rw [Real.cosh_zero, Real.sinh_zero]
  norm_num

/-- The links of the closed manifold, for `z = 0`, belong to the class. -/
theorem isGoodPair_linkGram (hL : IsGoodLink L)
    (hΓ : ∀ w w', w ≠ w' → {Sum.inl w, Sum.inl w'} ∈ L.faces → Γ.Adj w w') :
    IsGoodPair Γ L (linkGram 0) := by
  rw [linkGram_zero]
  refine ⟨hL, threeValues_symm _ _ _, fun u _ => ?_, fun a u n _ => ?_, fun w _ => ?_,
    fun w w' n k => ⟨?_, ?_, hΓ w w' n k⟩⟩
  · simp [threeValues]
  · rcases a with w | x
    · simp [threeValues]
    · have n' : x ≠ u := fun e => n (by rw [e])
      simp [threeValues, n']
  · have e : threeValues (V := V) (W := W) (1 / 2) 0 0 (Sum.inl w) (Sum.inl w) = 1 := by
      simp [threeValues]
    rw [e]
    norm_num
  · simp [threeValues]
  · simp [threeValues, n]

end Good

/-! ### The form on a simplex -/

/-- The part of the form that belongs to `V`. -/
def leftForm {V W : Type*} [Fintype V] (G : Matrix (V ⊕ W) (V ⊕ W) ℝ) (c c' : V ⊕ W → ℝ) : ℝ :=
  ∑ w, ∑ w', c (Sum.inl w) * G (Sum.inl w) (Sum.inl w') * c' (Sum.inl w')

section Form

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)}
  {Γ : SimpleGraph V} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

theorem IsGoodPair.gramForm_eq (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {c c' : V ⊕ W → ℝ} (hc : ∀ a, c a ≠ 0 → a ∈ s) (hc' : ∀ a, c' a ≠ 0 → a ∈ s) :
    gramForm G c c' = leftForm G c c' + ∑ u, c (Sum.inr u) * c' (Sum.inr u) := by
  have z : ∀ a b, ({a, b} ∈ L.faces → G a b = 0) → c a * G a b * c' b = 0 := by
    intro a b k
    by_cases h1 : c a = 0
    · rw [h1, zero_mul, zero_mul]
    by_cases h2 : c' b = 0
    · rw [h2, mul_zero]
    rw [k (pair_face hs (hc a h1) (hc' b h2)), mul_zero, zero_mul]
  have z1 : ∀ w u, c (Sum.inl w) * G (Sum.inl w) (Sum.inr u) * c' (Sum.inr u) = 0 := fun _ u =>
    z _ _ fun k => h.cross _ u Sum.inl_ne_inr k
  have z2 : ∀ u w, c (Sum.inr u) * G (Sum.inr u) (Sum.inl w) * c' (Sum.inl w) = 0 := fun u _ =>
    z _ _ fun k => by
      rw [h.symm]
      exact h.cross _ u Sum.inl_ne_inr (pair_face_comm k)
  have z3 : ∀ u, ∑ u', c (Sum.inr u) * G (Sum.inr u) (Sum.inr u') * c' (Sum.inr u') =
      c (Sum.inr u) * c' (Sum.inr u) := by
    intro u
    rw [Finset.sum_eq_single u]
    · by_cases h1 : c (Sum.inr u) = 0
      · rw [h1, zero_mul, zero_mul, zero_mul]
      · rw [h.diagR u (singleton_face hs (hc _ h1)), mul_one]
    · intro u' _ n
      exact z _ _ fun k => h.cross _ u' (fun e => n (Sum.inr.inj e).symm) k
    · exact fun k => absurd (Finset.mem_univ u) k
  unfold gramForm leftForm
  simp only [Fintype.sum_sum_type, z1, z2, z3, Finset.sum_const_zero, add_zero, zero_add]

omit [Fintype W] in
theorem IsGoodPair.leftForm_ge (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {c : V ⊕ W → ℝ} (hc : ∀ a, c a ≠ 0 → a ∈ s) (w : V) :
    3 / 4 * c (Sum.inl w) ^ 2 ≤ leftForm G c c := by
  have out : ∀ x, x ∉ s.toLeft → c (Sum.inl x) = 0 := fun _ hx =>
    by_contra fun k => hx (Finset.mem_toLeft.2 (hc _ k))
  have e : leftForm G c c =
      ∑ x ∈ s.toLeft, ∑ y ∈ s.toLeft, c (Sum.inl x) * G (Sum.inl x) (Sum.inl y) * c (Sum.inl y) := by
    unfold leftForm
    refine (Finset.sum_subset (Finset.subset_univ s.toLeft) fun x _ hx => ?_).symm.trans
      (Finset.sum_congr rfl fun x _ => ?_)
    · simp [out x hx]
    · exact (Finset.sum_subset (Finset.subset_univ s.toLeft) fun y _ hy => by
        rw [out y hy, mul_zero]).symm
  have card := h.good.graph s hs
  have mem : ∀ x, x ∈ s.toLeft → Sum.inl x ∈ s := fun _ hx => Finset.mem_toLeft.1 hx
  rw [e]
  obtain ⟨T, hT⟩ : ∃ T, T = s.toLeft := ⟨_, rfl⟩
  rw [← hT] at out card mem ⊢
  obtain h0 | h1 | h2 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  · have e0 := Finset.card_eq_zero.1 h0
    rw [out w (by rw [e0]; exact Finset.notMem_empty w), e0]
    simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton, Finset.sum_singleton]
    have g := h.diagL x (singleton_face hs (mem x (Finset.mem_singleton_self x)))
    have p := mul_nonneg (sub_nonneg.2 g) (sq_nonneg (c (Sum.inl x)))
    have p' := sq_nonneg (c (Sum.inl x))
    by_cases n : w = x
    · rw [n]
      linarith
    · rw [out w fun k => n (Finset.mem_singleton.1 k)]
      linarith
  · obtain ⟨x, y, n, rfl⟩ := Finset.card_eq_two.1 h2
    have mx := mem x (Finset.mem_insert_self _ _)
    have my := mem y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    obtain ⟨g1, g2, -⟩ := h.edge x y n (pair_face hs mx my)
    obtain ⟨g3, g4, -⟩ := h.edge y x (Ne.symm n) (pair_face hs my mx)
    rw [Finset.sum_pair n, Finset.sum_pair n, Finset.sum_pair n, g1, g2, g3, g4]
    have p1 := sq_nonneg (c (Sum.inl x) / 2 + c (Sum.inl y))
    have p2 := sq_nonneg (c (Sum.inl x) + c (Sum.inl y) / 2)
    have p3 := sq_nonneg (c (Sum.inl x))
    by_cases n1 : w = x
    · rw [n1]
      linarith
    by_cases n2 : w = y
    · rw [n2]
      linarith
    · rw [out w fun k => (Finset.mem_insert.1 k).elim n1 fun k => n2 (Finset.mem_singleton.1 k)]
      linarith

omit [Fintype W] in
theorem IsGoodPair.leftForm_self_nonneg (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {c : V ⊕ W → ℝ} (hc : ∀ a, c a ≠ 0 → a ∈ s) : 0 ≤ leftForm G c c := by
  rcases isEmpty_or_nonempty V with _ | ⟨w⟩
  · simp [leftForm]
  · exact (by positivity : (0 : ℝ) ≤ 3 / 4 * c (Sum.inl w) ^ 2).trans (h.leftForm_ge hs hc w)

/-- On a simplex the quadratic form is at least `3/4` of the square of each coordinate. -/
theorem IsGoodPair.ge (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {c : V ⊕ W → ℝ} (hc : ∀ a, c a ≠ 0 → a ∈ s) (a : V ⊕ W) : 3 / 4 * c a ^ 2 ≤ gramForm G c c := by
  rw [h.gramForm_eq hs hc hc]
  have p : ∀ u ∈ Finset.univ, 0 ≤ c (Sum.inr u) * c (Sum.inr u) := fun _ _ => mul_self_nonneg _
  rcases a with w | u
  · exact le_add_of_le_of_nonneg (h.leftForm_ge hs hc w) (Finset.sum_nonneg p)
  · have p1 := Finset.single_le_sum p (Finset.mem_univ u)
    have p2 := h.leftForm_self_nonneg hs hc
    have p3 := sq_nonneg (c (Sum.inr u))
    have p4 : c (Sum.inr u) * c (Sum.inr u) = c (Sum.inr u) ^ 2 := (sq _).symm
    linarith

/-- The matrix is positive definite on each simplex. -/
theorem IsGoodPair.isGram (h : IsGoodPair Γ L G) : IsGram L G where
  symm := h.symm
  pos s hs c hc n := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 n
    have ha' : c a ≠ 0 := ha
    have p : 0 < c a ^ 2 := sq_pos_iff.2 ha'
    linarith [h.ge hs hc a]

/-- The product of two points of a simplex is at least the product of their coordinates at a vertex in
`W`. -/
theorem IsGoodPair.mul_le (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {c c' : V ⊕ W → ℝ} (hc : ∀ a, c a ≠ 0 → a ∈ s) (hc' : ∀ a, c' a ≠ 0 → a ∈ s) (p : ∀ a, 0 ≤ c a)
    (p' : ∀ a, 0 ≤ c' a) :
    0 ≤ gramForm G c c' ∧ ∀ u, c (Sum.inr u) * c' (Sum.inr u) ≤ gramForm G c c' := by
  have p1 : 0 ≤ leftForm G c c' := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    by_cases h1 : c (Sum.inl x) = 0
    · rw [h1, zero_mul, zero_mul]
    by_cases h2 : c' (Sum.inl y) = 0
    · rw [h2, mul_zero]
    have g : 0 ≤ G (Sum.inl x) (Sum.inl y) := by
      by_cases n : x = y
      · rw [← n]
        linarith [h.diagL x (singleton_face hs (hc _ h1))]
      · rw [(h.edge x y n (pair_face hs (hc _ h1) (hc' _ h2))).2.1]
        norm_num
    exact mul_nonneg (mul_nonneg (p _) g) (p' _)
  have p2 : ∀ u ∈ Finset.univ, 0 ≤ c (Sum.inr u) * c' (Sum.inr u) := fun _ _ =>
    mul_nonneg (p _) (p' _)
  rw [h.gramForm_eq hs hc hc']
  exact ⟨add_nonneg p1 (Finset.sum_nonneg p2), fun u =>
    le_add_of_nonneg_of_le p1 (Finset.single_le_sum p2 (Finset.mem_univ u))⟩

end Form

end SmoothCAT

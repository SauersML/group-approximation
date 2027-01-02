module

public import SmoothAsphericalDimFour.Aspherical.Timed

/-!
# Runs and cuts of a checkable history

`U` says that the words of the edges at a time give a universal complex.  It goes back along runs of
collapsing steps, and along a cut whose wall is a circle, where the group becomes an HNN extension.
-/

@[expose] public section

namespace SmoothAsphericalDimFour.Aspherical.Timed

variable (X : Data) {Γ : Type} [Group Γ]

/-- The words of the edges give a universal complex on the vertices `S` with the edges of time
`t`. -/
def U (gen : ℕ → Γ) (t : ℕ) (S : Finset (Fin X.N)) : Prop :=
  ∃ γ : Voltage ((graph X t).induce S) Γ, (∀ a b, γ.g a b = eval gen (lab X a.1 b.1)) ∧
    γ.IsUniversal

variable {X} (G : Good X)

include G

/-- Back along a run of collapsing steps. -/
theorem U_run (gen : ℕ → Γ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ X.M)
    (h : ∀ k, a ≤ k → k < b → moveOk X k = true)
    (hr : ∀ r ∈ X.rels, a ≤ r.1 → eval gen r.2 = 1) (u : U X gen b (verts X b)) :
    U X gen a (verts X a) := by
  obtain ⟨γ, hg, hu⟩ := u
  have c := collapses_run G hab hb h
  refine ⟨voltage G gen a hr, fun _ _ ↦ rfl, c.universal _ ?_⟩
  have e : (voltage G gen a hr).pull c.simplicial = γ := by
    refine Voltage.ext_g ?_
    intro x y
    rw [hg x y]
    rfl
  rw [e]
  exact hu

/-! ## A cut -/

/-- Neighbours on the circle with `m` vertices. -/
def ringb (m i j : ℕ) : Bool :=
  i == j || i + 1 == j || j + 1 == i || (i + 1 == m && j == 0) || (j + 1 == m && i == 0)

variable (X)

/-- The conditions on the ends of the cut edges. -/
def cutEnds (c : ℕ) (a b : List ℕ) : Bool :=
  a.all (fun u ↦ decide (u < X.N) && decide (c + 1 ≤ X.vt u) && !(b.contains u)) &&
  b.all (fun u ↦ decide (u < X.N) && decide (c + 1 ≤ X.vt u)) &&
  (a.zip b).all (fun p ↦ adjb X c p.1 p.2) && decide (a.zip b).Nodup &&
  decide (a.length = b.length)

/-- The edges that disappear at the cut are the listed ones. -/
def cutSame (c : ℕ) (a b : List ℕ) (u : ℕ) : Bool :=
  (X.nb u).all fun e ↦ !(e.d == c) || (a.zip b).contains (u, e.v) || (a.zip b).contains (e.v, u)

/-- The conditions on the edges at the `i`-th vertex of the first side. -/
def cutSide (c : ℕ) (a b : List ℕ) (i : ℕ) : Bool :=
  (X.nb (a.getD i 0)).all fun e ↦
    (!(b.contains e.v) || (decide (e.d ≤ c) && (!(decide (c ≤ e.d)) ||
      (a.zip b).contains (a.getD i 0, e.v)))) &&
    (!(adjb X c (a.getD i 0) e.v && adjb X c e.v (b.getD i 0)) || a.contains e.v ||
      b.contains e.v || decide (X.vt e.v ≤ c))

/-- The conditions on the pairs of cut edges with the first one the `i`-th. -/
def cutPairs (c : ℕ) (a b : List ℕ) (i : ℕ) : Bool :=
  (a.zip b).zipIdx.all fun q ↦
    (ringb a.length i q.2 == ((a.getD i 0 == q.1.1 || b.getD i 0 == q.1.2) &&
      closeb X c (a.getD i 0) q.1.1 && closeb X c (b.getD i 0) q.1.2)) &&
    (!(adjb X c (a.getD i 0) q.1.2 && adjb X c q.1.1 (b.getD i 0)) ||
      (a.getD i 0 == q.1.1 || b.getD i 0 == q.1.2))

variable {X}

omit G in
theorem close_ring {m : ℕ} (hm : 4 ≤ m) (i j : Fin m) :
    Close (necklace m) i j ↔ ringb m i.1 j.1 = true := by
  rw [close_necklace hm]
  simp only [ringb, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- The `k`-th vertex of a side, cyclically. -/
def pick (a : List ℕ) (k : ℕ) : ℕ := a.getD (k % a.length) 0

/-- The product of the words along a side. -/
def along (a : List ℕ) : List ℕ :=
  (List.range a.length).flatMap fun k ↦ lab X (pick a k) (pick a (k + 1))

/-- **Back along a cut.** -/
theorem U_cut (gen : ℕ → Γ) (c : ℕ) (hc : c < X.M) (hcut : X.mv c = .cut) (a b : List ℕ)
    (hm : 4 ≤ a.length) (ends : cutEnds X c a b = true) (same : ∀ u < X.N, cutSame X c a b u = true)
    (side : ∀ i < a.length, cutSide X c a b i = true)
    (pairs : ∀ i < a.length, cutPairs X c a b i = true)
    {A B : Γ} (ha : Function.Injective (zpowersHom Γ A)) (hb : Function.Injective (zpowersHom Γ B))
    (eA : eval gen (along (X := X) a) = A) (eB : eval gen (along (X := X) b) = B)
    (gen' : ℕ → Letter hb ha)
    (hr : ∀ r ∈ X.rels, c ≤ r.1 → eval gen' r.2 = 1)
    (old : ∀ u < X.N, ∀ e ∈ X.nb u, c + 1 ≤ e.d → c + 1 ≤ X.vt u → c + 1 ≤ X.vt e.v →
      eval gen' e.w = (HNNExtension.of : Γ →* Letter hb ha) (eval gen e.w))
    (new : eval gen' (lab X (pick a 0) (pick b 0)) = (HNNExtension.t : Letter hb ha))
    (u : U X gen (c + 1) (verts X (c + 1))) : U X gen' c (verts X c) := by
  have eS : verts X (c + 1) = verts X c := by
    ext z
    rw [mem_verts, mem_verts]
    refine ⟨by omega, fun hz ↦ ?_⟩
    rcases hz.eq_or_lt with c' | c'
    · obtain ⟨w', e'⟩ := vert_of_vt G c'.symm hc
      rw [hcut] at e'
      cases e'
    · omega
  rw [← eS]
  obtain ⟨κ, hκ, uκ⟩ := u
  simp only [cutEnds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ends
  obtain ⟨⟨⟨⟨ea, eb⟩, eadj⟩, end_⟩, elen⟩ := ends
  set m := a.length with hmdef
  have : NeZero m := ⟨by omega⟩
  -- the entries of the two sides
  have ga : ∀ i < m, a.getD i 0 ∈ a := fun i hi ↦ by
    rw [List.getD_eq_getElem a 0 hi]
    exact List.getElem_mem hi
  have gb : ∀ i < m, b.getD i 0 ∈ b := fun i hi ↦ by
    rw [List.getD_eq_getElem b 0 (elen ▸ hi)]
    exact List.getElem_mem _
  have va : ∀ x ∈ a, x < X.N ∧ c + 1 ≤ X.vt x ∧ x ∉ b := fun x hx ↦ by
    have := ea x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have vb : ∀ x ∈ b, x < X.N ∧ c + 1 ≤ X.vt x := fun x hx ↦ by
    have := eb x hx
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  let S := verts X (c + 1)
  let pa : Fin m → S := fun i ↦ ⟨⟨a.getD i.1 0, (va _ (ga _ i.2)).1⟩,
    (mem_verts X).2 (va _ (ga _ i.2)).2.1⟩
  let pb : Fin m → S := fun i ↦ ⟨⟨b.getD i.1 0, (vb _ (gb _ i.2)).1⟩,
    (mem_verts X).2 (vb _ (gb _ i.2)).2⟩
  let R : Set S := {x | x.1.1 ∈ a}
  let R' : Set S := {x | x.1.1 ∈ b}
  have zipmem : ∀ i < m, (a.getD i 0, b.getD i 0) ∈ a.zip b := fun i hi ↦ by
    have h1 : i < (a.zip b).length := by
      rw [List.length_zip]
      omega
    have h2 := List.getElem_mem h1
    rw [List.getElem_zip] at h2
    rwa [List.getD_eq_getElem a 0 hi, List.getD_eq_getElem b 0 (elen ▸ hi)]
  have idx : ∀ p ∈ a.zip b, ∃ i < m, p = (a.getD i 0, b.getD i 0) := fun p hp ↦ by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    rw [List.length_zip] at hi
    have h1 : i < m := by omega
    refine ⟨i, h1, ?_⟩
    rw [← e, List.getElem_zip, List.getD_eq_getElem a 0 h1, List.getD_eq_getElem b 0 (elen ▸ h1)]
  have sideAt : ∀ i < m, ∀ e ∈ X.nb (a.getD i 0),
      (e.v ∈ b → e.d ≤ c ∧ (c ≤ e.d → (a.getD i 0, e.v) ∈ a.zip b)) ∧
      (adjb X c (a.getD i 0) e.v = true → adjb X c e.v (b.getD i 0) = true →
        e.v ∈ a ∨ e.v ∈ b ∨ X.vt e.v ≤ c) := by
    intro i hi e he
    have h := List.all_eq_true.1 (side i hi) e he
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · intro hb'
      have hb'' : b.contains e.v = true := by simpa using hb'
      rw [hb'', Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨h1.1, fun hd ↦ ?_⟩
      have := h1.2
      simp only [decide_eq_true hd, Bool.not_true, Bool.false_or] at this
      simpa using this
    · intro x y
      rw [x, y] at h2
      simpa [or_assoc] using h2
  have hidx : ∀ x : S, x.1.1 ∈ a → ∃ i < m, a.getD i 0 = x.1.1 := fun x hx ↦ by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by rw [List.getD_eq_getElem a 0 hi, e]⟩
  let H := (graph X c).induce (S : Set (Fin X.N))
  let K := (graph X (c + 1)).induce (S : Set (Fin X.N))
  have onto : ∀ x ∈ R, ∀ y ∈ R', H.Adj x y → (x.1.1, y.1.1) ∈ a.zip b := by
    intro x hx y hy k
    obtain ⟨i, hi, e⟩ := hidx x hx
    have k' : adjb X c x.1 y.1 = true := k.2.1
    obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb k'
    rw [← e] at hen
    have := ((sideAt i hi en hen).1 (hev ▸ hy)).2 hed
    rwa [e, hev] at this
  have apart : ∀ x ∈ R, ∀ y ∈ R', ¬ K.Adj x y := by
    intro x hx y hy k
    obtain ⟨i, hi, e⟩ := hidx x hx
    have k' : adjb X (c + 1) x.1 y.1 = true := k.2.1
    obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb k'
    rw [← e] at hen
    have := ((sideAt i hi en hen).1 (hev ▸ hy)).1
    omega
  have hcutK : IsCut H K R R' := by
    refine ⟨fun x hx hx' ↦ (va _ hx).2.2 hx', fun x y k ↦ graph_anti (Nat.le_succ c) k,
      fun x y k ↦ ?_, apart, ?_⟩
    · by_cases k1 : K.Adj x y
      · exact Or.inl k1
      right
      have k2 : ¬ adjb X (c + 1) x.1 y.1 = true := fun q ↦ k1 ((adj_iff G).2 ⟨k.1, q⟩)
      have k' : adjb X c x.1 y.1 = true := k.2.1
      obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb k'
      have hd : en.d = c := by
        rcases hed.eq_or_lt with q | q
        · exact q.symm
        · exact absurd (List.any_eq_true.2 ⟨en, hen, by simp [hev, Nat.succ_le_of_lt q]⟩) k2
      have h := List.all_eq_true.1 (same x.1.1 x.1.2) en hen
      rw [hd, hev, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
      rcases h with h | h
      · have h' : (x.1.1, y.1.1) ∈ a.zip b := by simpa using h
        exact Or.inl (List.of_mem_zip h')
      · have h' : (y.1.1, x.1.1) ∈ a.zip b := by simpa using h
        exact Or.inr (List.of_mem_zip h')
    · intro x hx y hy k z k1 k2
      obtain ⟨i, hi, e, e'⟩ : ∃ i < m, a.getD i 0 = x.1.1 ∧ b.getD i 0 = y.1.1 := by
        obtain ⟨i, hi, q⟩ := idx _ (onto x hx y hy k)
        exact ⟨i, hi, (congrArg Prod.fst q).symm, (congrArg Prod.snd q).symm⟩
      have q1 : adjb X c x.1 z.1 = true := k1.2.1
      have q2 : adjb X c z.1 y.1 = true := k2.2.1
      obtain ⟨en, hen, hev, -⟩ := exists_of_adjb q1
      rw [← e] at hen
      have := (sideAt i hi en hen).2
      rw [hev, e, e'] at this
      have hz := (mem_verts X).1 z.2
      rcases this q1 q2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · omega
  have pairAt : ∀ i j : Fin m,
      (ringb m i.1 j.1 = true ↔ (a.getD i.1 0 = a.getD j.1 0 ∨ b.getD i.1 0 = b.getD j.1 0) ∧
        closeb X c (a.getD i.1 0) (a.getD j.1 0) = true ∧
        closeb X c (b.getD i.1 0) (b.getD j.1 0) = true) ∧
      (adjb X c (a.getD i.1 0) (b.getD j.1 0) = true →
        adjb X c (a.getD j.1 0) (b.getD i.1 0) = true →
        a.getD i.1 0 = a.getD j.1 0 ∨ b.getD i.1 0 = b.getD j.1 0) := by
    intro i j
    have mem : ((a.getD j.1 0, b.getD j.1 0), j.1) ∈ (a.zip b).zipIdx := by
      have h1 : j.1 < (a.zip b).length := by
        rw [List.length_zip]
        omega
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem h1, List.getElem_zip,
        List.getD_eq_getElem a 0 j.2, List.getD_eq_getElem b 0 (elen ▸ j.2)]
    have h := List.all_eq_true.1 (pairs i.1 i.2) _ mem
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [beq_iff_eq] at h1
    constructor
    · rw [← hmdef] at h1
      rw [h1]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]
    · intro x y
      rw [x, y] at h2
      simpa using h2
  have hline : IsLine H R R' (necklace m) pa pb := by
    have cl : ∀ x y : S, closeb X c x.1 y.1 = true ↔ Close H x y := fun x y ↦
      ⟨fun q ↦ (close_of_closeb G q).imp (fun e ↦ Subtype.ext e) id,
        fun q ↦ closeb_of_close G (q.imp (congrArg Subtype.val) id)⟩
    have ev : ∀ x y : S, x = y ↔ x.1.1 = y.1.1 := fun x y ↦ by
      rw [Subtype.ext_iff, Fin.ext_iff]
    refine ⟨fun i ↦ ga _ i.2, fun i ↦ gb _ i.2, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
    · exact (adj_iff G).2 ⟨fun q ↦ (va _ (ga _ i.2)).2.2
        ((show a.getD i.1 0 = b.getD i.1 0 from congrArg Fin.val q) ▸ gb _ i.2),
        eadj _ (zipmem _ i.2)⟩
    · intro x hx y hy k
      obtain ⟨i, hi, q⟩ := idx _ (onto x hx y hy k)
      exact ⟨⟨i, hi⟩, (ev _ _).2 (congrArg Prod.fst q).symm,
        (ev _ _).2 (congrArg Prod.snd q).symm⟩
    · intro i j qa qb
      rw [ev] at qa qb
      change a.getD i.1 0 = a.getD j.1 0 at qa
      change b.getD i.1 0 = b.getD j.1 0 at qb
      have h1 : i.1 < (a.zip b).length := by
        rw [List.length_zip]
        omega
      have h2 : j.1 < (a.zip b).length := by
        rw [List.length_zip]
        omega
      refine Fin.ext ((end_.getElem_inj_iff (hi := h1) (hj := h2)).1 ?_)
      rw [List.getElem_zip, List.getElem_zip]
      rw [List.getD_eq_getElem a 0 i.2, List.getD_eq_getElem a 0 j.2] at qa
      rw [List.getD_eq_getElem b 0 (elen ▸ i.2), List.getD_eq_getElem b 0 (elen ▸ j.2)] at qb
      exact Prod.ext qa qb
    · intro i j
      rw [close_ring hm, (pairAt i j).1, ev, ev, ← cl, ← cl]
    · intro i j k1 k2
      have q1 : adjb X c (a.getD i.1 0) (b.getD j.1 0) = true := k1.2.1
      have q2 : adjb X c (a.getD j.1 0) (b.getD i.1 0) = true := k2.2.1
      exact ((pairAt i j).2 q1 q2).imp (fun q ↦ (ev _ _).2 q) fun q ↦ (ev _ _).2 q
  -- the two walks
  have wk : ∀ (p : Fin m → S) (l : List ℕ), l.length = m → (∀ i, (p i).1.1 = l.getD i.1 0) →
      walkProd κ.g (cyc p) m = eval gen (along (X := X) l) := by
    intro p l hl hp
    have v : ∀ k, (cyc p k).1.1 = pick l k := fun k ↦ by
      rw [cyc, hp, pick, hl]
      rfl
    have : ∀ n, walkProd κ.g (cyc p) n =
        eval gen ((List.range n).flatMap fun k ↦ lab X (pick l k) (pick l (k + 1))) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [walkProd, ih, List.range_succ, List.flatMap_append, eval_append, hκ, v, v]
        simp
    rw [this, along, hl]
  have c0 : ∀ (p : Fin m → S) (l : List ℕ), l.length = m → (∀ i, (p i).1.1 = l.getD i.1 0) →
      (cyc p 0).1.1 = pick l 0 := fun p l hl hp ↦ by
    rw [cyc, hp, pick, hl]
    rfl
  let τ := voltage G gen' c hr
  let ι : S → verts X c := fun x ↦ ⟨x.1, eS ▸ x.2⟩
  have hι : IsSimplicial H ((graph X c).induce (verts X c)) ι := fun x y k ↦
    k.imp (fun e ↦ by rw [e]) id
  have uni : (τ.pull hι).IsUniversal := by
    refine cut_step hm hcutK hline κ uκ ha hb
      ((wk pa a hmdef.symm fun _ ↦ rfl).trans eA) ((wk pb b elen.symm fun _ ↦ rfl).trans eB)
      (τ.pull hι) ?_ ?_
    · intro x y k
      have q : adjb X (c + 1) x.1 y.1 = true := k.2.1
      obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb q
      have e1 : lab X x.1 y.1 = en.w := by simp [lab, ← hev, find_of_mem G x.1 hen]
      rw [hκ]
      change eval gen' (lab X x.1 y.1) = _
      rw [e1]
      exact old x.1.1 x.1.2 en hen hed ((mem_verts X).1 x.2) (hev ▸ (mem_verts X).1 y.2)
    · change eval gen' (lab X (cyc pa 0).1.1 (cyc pb 0).1.1) = _
      rw [c0 pa a hmdef.symm fun _ ↦ rfl, c0 pb b elen.symm fun _ ↦ rfl]
      exact new
  refine ⟨τ.pull hι, fun x y ↦ rfl, uni⟩

end SmoothAsphericalDimFour.Aspherical.Timed

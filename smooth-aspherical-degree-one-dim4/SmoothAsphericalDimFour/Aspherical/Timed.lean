module

public import SmoothAsphericalDimFour.Geometry.Collapse
public import SmoothAsphericalDimFour.Aspherical.CutStep

/-!
# A checkable history of a complex of cliques

A graph on the vertices `0, …, N - 1` is reduced step by step.  Every vertex and every edge carries
the time at which it disappears.  A step removes a dominated edge, a dominated vertex, or a set of
edges whose wall is a circle.  Every edge also carries a word in a free group, so that the words of
the edges of every triangle multiply to `1` or to a relator.  All the conditions are Boolean and are
checked by evaluation.
-/

@[expose] public section

namespace SmoothAsphericalDimFour.Aspherical.Timed

/-! ## Words -/

section Words

variable {Γ : Type} [Group Γ]

/-- The inverse of a letter: `2i` and `2i + 1` are inverse to each other. -/
def inv (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

/-- The value of a letter. -/
def val (gen : ℕ → Γ) (x : ℕ) : Γ := if x % 2 = 0 then gen (x / 2) else (gen (x / 2))⁻¹

/-- The value of a word. -/
def eval (gen : ℕ → Γ) (w : List ℕ) : Γ := (w.map (val gen)).prod

theorem val_inv (gen : ℕ → Γ) (x : ℕ) : val gen (inv x) = (val gen x)⁻¹ := by
  unfold val inv
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have h1 : (x + 1) % 2 = 1 := by omega
    have h2 : (x + 1) / 2 = x / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (x - 1) % 2 = 0 := by omega
    have h2 : (x - 1) / 2 = x / 2 := by omega
    simp [h, h1, h2]

theorem eval_nil (gen : ℕ → Γ) : eval gen [] = 1 := rfl

theorem eval_cons (gen : ℕ → Γ) (x : ℕ) (w : List ℕ) :
    eval gen (x :: w) = val gen x * eval gen w := by
  simp [eval]

theorem eval_append (gen : ℕ → Γ) (v w : List ℕ) :
    eval gen (v ++ w) = eval gen v * eval gen w := by
  simp [eval]

theorem eval1 (gen : ℕ → Γ) (a : ℕ) : eval gen [a] = val gen a := by
  rw [eval_cons, eval_nil, mul_one]

theorem eval2 (gen : ℕ → Γ) (a b : ℕ) : eval gen [a, b] = val gen a * val gen b := by
  rw [eval_cons, eval1]

theorem eval4 (gen : ℕ → Γ) (a b c d : ℕ) :
    eval gen [a, b, c, d] = val gen a * val gen b * val gen c * val gen d := by
  rw [eval_cons, eval_cons, eval2, mul_assoc, mul_assoc]

theorem eval5 (gen : ℕ → Γ) (a b c d e : ℕ) :
    eval gen [a, b, c, d, e] = val gen a * val gen b * val gen c * val gen d * val gen e := by
  rw [eval_cons, eval4, ← mul_assoc, ← mul_assoc, ← mul_assoc]

/-- Put a letter before a reduced word. -/
def cons (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: t => if y = inv x then t else x :: y :: t

/-- Free reduction. -/
def red (w : List ℕ) : List ℕ := w.foldr cons []

theorem eval_red (gen : ℕ → Γ) (w : List ℕ) : eval gen (red w) = eval gen w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : ∀ s, eval gen (cons x s) = val gen x * eval gen s := by
      intro s
      cases s with
      | nil => simp [cons, eval]
      | cons y t =>
        change eval gen (if y = inv x then t else x :: y :: t) = _
        split_ifs with h
        · rw [h, eval_cons, val_inv, mul_inv_cancel_left]
        · rw [eval_cons]
    change eval gen (cons x (red w)) = _
    rw [e, ih, eval_cons]

/-- Cancel the first letter against the last one, `n` times at most. -/
def strip : ℕ → List ℕ → List ℕ
  | 0, w => w
  | n + 1, [] => []
  | n + 1, x :: t =>
    match t.reverse with
    | [] => [x]
    | y :: r => if y = inv x then strip n r.reverse else x :: t

theorem eval_of_strip (gen : ℕ → Γ) (n : ℕ) (w : List ℕ) (h : eval gen (strip n w) = 1) :
    eval gen w = 1 := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x t =>
      unfold strip at h
      split at h
      · rename_i e
        rw [show t = [] by simpa using e]
        exact h
      · rename_i y r e
        split_ifs at h with c
        · have et : t = r.reverse ++ [y] := by
            rw [← List.reverse_reverse t, e, List.reverse_cons]
          rw [eval_cons, et, eval_append, ih _ h, one_mul, c]
          simp [eval, val_inv]
        · exact h

theorem eval_reverse_inv (gen : ℕ → Γ) (w : List ℕ) :
    eval gen (w.map inv).reverse = (eval gen w)⁻¹ := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    rw [List.map_cons, List.reverse_cons, eval_append, ih, eval_cons, eval_cons, eval_nil,
      mul_one, val_inv, mul_inv_rev]

theorem eval_rotate (gen : ℕ → Γ) (w : List ℕ) (k : ℕ) (h : eval gen w = 1) :
    eval gen (w.rotate k) = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append, mul_eq_one_comm, ← eval_append,
    List.take_append_drop, h]

end Words

/-! ## The history -/

/-- An entry of the list of neighbours: the neighbour, the time at which the edge disappears, and
the word of the edge. -/
structure Entry where
  v : ℕ
  d : ℕ
  w : List ℕ

/-- A step. -/
inductive Move
  | edge (u v w : ℕ)
  | vert (u w : ℕ)
  | cut
  deriving DecidableEq

/-- A history of `N` vertices with `M` steps. -/
structure Data where
  N : ℕ
  M : ℕ
  nb : ℕ → List Entry
  vt : ℕ → ℕ
  mv : ℕ → Move
  /-- Relators, each with the time of the cut that imposes it. -/
  rels : List (ℕ × List ℕ)

variable (X : Data)

def adjb (t u v : ℕ) : Bool := (X.nb u).any fun e ↦ e.v == v && decide (t ≤ e.d)

def lab (u v : ℕ) : List ℕ := (((X.nb u).find? fun e ↦ e.v == v).map Entry.w).getD []

def death (u v : ℕ) : ℕ := (((X.nb u).find? fun e ↦ e.v == v).map Entry.d).getD 0

def closeb (t u v : ℕ) : Bool := u == v || adjb X t u v

/-- The graph at time `t`. -/
def graph (t : ℕ) : SimpleGraph (Fin X.N) where
  Adj u v := u ≠ v ∧ adjb X t u v = true ∧ adjb X t v u = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The vertices at time `t`. -/
def verts (t : ℕ) : Finset (Fin X.N) := Finset.univ.filter fun u ↦ t ≤ X.vt u

theorem mem_verts {t : ℕ} {u : Fin X.N} : u ∈ verts X t ↔ t ≤ X.vt u := by
  simp [verts]

/-! ## The conditions -/

/-- The conditions on one entry of the list of `u`. -/
def entryOk (u : ℕ) (e : Entry) : Bool :=
  decide (e.v < X.N) && decide (e.v ≠ u) && decide (e.d ≤ X.M) &&
  ((X.nb e.v).any fun f ↦ f.v == u && f.d == e.d && f.w == (e.w.map inv).reverse) &&
  (decide (X.M ≤ e.d) ||
    match X.mv e.d with
    | .edge a b _ => (a == u && b == e.v) || (a == e.v && b == u)
    | .cut => true
    | .vert _ _ => false)

def vertexOk (u : ℕ) : Bool :=
  decide ((X.nb u).map Entry.v).Nodup && (X.nb u).all (entryOk X u) &&
  (decide (X.M ≤ X.vt u) ||
    match X.mv (X.vt u) with
    | .vert a _ => a == u
    | _ => false)

/-- The word of a triangle is trivial, or a relator of a cut that happens late enough. -/
def okWord (d : ℕ) (w : List ℕ) : Bool :=
  let c := strip w.length (red w)
  c == [] || X.rels.any fun r ↦ decide (d ≤ r.1) &&
    (List.range r.2.length).any fun k ↦
      c == r.2.rotate k || c == ((r.2.rotate k).map inv).reverse

def triOk (u : ℕ) : Bool :=
  (X.nb u).all fun e ↦ (X.nb u).all fun f ↦
    !(adjb X 0 e.v f.v) ||
      okWord X (min (min (X.vt u) (min (X.vt e.v) (X.vt f.v)))
        (min e.d (min f.d (death X e.v f.v)))) (lab X u e.v ++ lab X e.v f.v ++ lab X f.v u)

/-- The conditions on a collapsing step. -/
def moveOk (k : ℕ) : Bool :=
  match X.mv k with
  | .edge u v w =>
    decide (u < X.N) && decide (v < X.N) && decide (w < X.N) && decide (u ≠ v) &&
    decide (u ≠ w) && decide (v ≠ w) && decide (k ≤ X.vt u) && decide (k ≤ X.vt v) &&
    decide (k ≤ X.vt w) && adjb X k u v && adjb X k v u && !(adjb X (k + 1) u v) &&
    adjb X k u w && adjb X k w u && adjb X k v w && adjb X k w v &&
    (X.nb u).all (fun e ↦
      !(decide (k ≤ e.d) && decide (k ≤ X.vt e.v) && closeb X k e.v v && closeb X k v e.v) ||
        (closeb X k e.v w && closeb X k w e.v))
  | .vert u w =>
    decide (u < X.N) && decide (w < X.N) && decide (u ≠ w) && decide (k = X.vt u) &&
    decide (k ≤ X.vt w) && adjb X k u w && adjb X k w u &&
    (X.nb u).all (fun e ↦
      !(decide (k ≤ e.d) && decide (k ≤ X.vt e.v)) || (closeb X k e.v w && closeb X k w e.v))
  | .cut => false

/-- All the conditions on the vertices. -/
structure Good : Prop where
  vertex : ∀ u < X.N, vertexOk X u = true
  tri : ∀ u < X.N, triOk X u = true
  mpos : ∀ k, X.M ≤ k → X.mv k = .cut

variable {X} (G : Good X)

include G

theorem nodup (u : Fin X.N) : ((X.nb u).map Entry.v).Nodup := by
  have h := G.vertex u u.2
  simp only [vertexOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem entry (u : Fin X.N) {e : Entry} (he : e ∈ X.nb u) : entryOk X u e = true := by
  have h := G.vertex u u.2
  simp only [vertexOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 e he

theorem find_of_mem (u : Fin X.N) {e : Entry} (he : e ∈ X.nb u) :
    ((X.nb u).find? fun f ↦ f.v == e.v) = some e := by
  have nd := nodup G u
  revert he nd
  generalize X.nb u = l
  intro he nd
  induction l with
  | nil => simp at he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have ne : a.v ≠ e.v := fun k ↦ nd.1 (k ▸ List.mem_map_of_mem he)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih he nd.2

omit G in
theorem exists_of_adjb {t u v : ℕ} (h : adjb X t u v = true) :
    ∃ e ∈ X.nb u, e.v = v ∧ t ≤ e.d := by
  simpa [adjb] using h

theorem entry_spec (u : Fin X.N) {e : Entry} (he : e ∈ X.nb u) :
    e.v < X.N ∧ e.v ≠ u ∧ e.d ≤ X.M ∧
      (∃ f ∈ X.nb e.v, f.v = u ∧ f.d = e.d ∧ f.w = (e.w.map inv).reverse) ∧
      (X.M ≤ e.d ∨ (match X.mv e.d with
        | .edge a b _ => (a == (u : ℕ) && b == e.v) || (a == e.v && b == (u : ℕ))
        | .cut => true
        | .vert _ _ => false) = true) := by
  have h := entry G u he
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, f, hf, ⟨f1, f2⟩, f3⟩, h5⟩ := h
  exact ⟨h1, h2, h3, ⟨f, hf, f1, f2, f3⟩, h5⟩

/-- The two directions of an edge agree. -/
theorem adjb_symm {t : ℕ} {u v : Fin X.N} (h : adjb X t u v = true) : adjb X t v u = true := by
  obtain ⟨e, he, hv, hd⟩ := exists_of_adjb h
  obtain ⟨-, -, -, ⟨f, hf, f1, f2, -⟩, -⟩ := entry_spec G u he
  rw [hv] at hf
  exact List.any_eq_true.2 ⟨f, hf, by simp [f1, f2, hd]⟩

theorem adj_iff {t : ℕ} {u v : Fin X.N} :
    (graph X t).Adj u v ↔ u ≠ v ∧ adjb X t u v = true :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, adjb_symm G h.2⟩⟩

theorem close_of_closeb {t : ℕ} {u v : Fin X.N} (h : closeb X t u v = true) :
    Close (graph X t) u v := by
  simp only [closeb, Bool.or_eq_true, beq_iff_eq] at h
  by_cases c : u = v
  · exact Or.inl c
  rcases h with h | h
  · exact absurd (Fin.ext h) c
  · exact Or.inr ((adj_iff G).2 ⟨c, h⟩)

theorem closeb_of_close {t : ℕ} {u v : Fin X.N} (h : Close (graph X t) u v) :
    closeb X t u v = true := by
  rcases h with rfl | h
  · simp [closeb]
  · simp [closeb, h.2.1]

omit G in
theorem graph_anti {s t : ℕ} (h : s ≤ t) : graph X t ≤ graph X s := by
  intro u v k
  have m : ∀ a b : ℕ, adjb X t a b = true → adjb X s a b = true := by
    intro a b c
    obtain ⟨e, he, hv, hd⟩ := exists_of_adjb c
    exact List.any_eq_true.2 ⟨e, he, by simp [hv, h.trans hd]⟩
  exact ⟨k.1, m _ _ k.2.1, m _ _ k.2.2⟩

/-- A vertex that disappears at time `k` is removed by the step `k`. -/
theorem vert_of_vt {z : Fin X.N} {k : ℕ} (hz : X.vt z = k) (hk : k < X.M) :
    ∃ w, X.mv k = .vert z w := by
  have h := G.vertex z z.2
  simp only [vertexOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h | h
  · omega
  rw [hz] at h
  split at h
  · rename_i a w e
    rw [beq_iff_eq] at h
    exact ⟨w, h ▸ e⟩
  · exact absurd h Bool.false_ne_true

/-- An edge that disappears at time `k` is removed by the step `k`. -/
theorem move_of_death {t : ℕ} {u v : Fin X.N} (h : adjb X t u v = true)
    (h' : ¬ adjb X (t + 1) u v = true) (ht : t < X.M) :
    X.mv t = .cut ∨ ∃ a b w, X.mv t = .edge a b w ∧ (a = u ∧ b = v ∨ a = v ∧ b = u) := by
  obtain ⟨e, he, hv, hd⟩ := exists_of_adjb h
  have hd' : e.d = t := by
    rcases hd.eq_or_lt with c | c
    · exact c.symm
    · exact absurd (List.any_eq_true.2 ⟨e, he, by simp [hv, Nat.succ_le_of_lt c]⟩) h'
  obtain ⟨-, -, -, -, h5⟩ := entry_spec G u he
  rcases h5 with h5 | h5
  · omega
  rw [hd'] at h5
  split at h5
  · rename_i a b w e'
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
      beq_iff_eq, hv] at h5
    exact Or.inr ⟨a, b, w, e', h5⟩
  · rename_i e'
    exact Or.inl e'
  · exact absurd h5 Bool.false_ne_true

/-! ## Collapsing steps -/

theorem collapses_step {S₀ : Finset (Fin X.N)} {H₀ : SimpleGraph (Fin X.N)} {k : ℕ} (hk : k < X.M)
    (h : moveOk X k = true) (c : Collapses S₀ H₀ (verts X k) (graph X k)) :
    Collapses S₀ H₀ (verts X (k + 1)) (graph X (k + 1)) := by
  unfold moveOk at h
  split at h
  · rename_i u v w e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, huv⟩, huw⟩, hvw⟩, ku⟩, kv⟩, kw⟩, auv⟩, -⟩, nuv⟩,
      auw⟩, -⟩, avw⟩, -⟩, dom⟩ := h
    have eS : verts X (k + 1) = verts X k := by
      ext z
      rw [mem_verts, mem_verts]
      refine ⟨by omega, fun hz ↦ ?_⟩
      rcases hz.eq_or_lt with c' | c'
      · obtain ⟨w', e'⟩ := vert_of_vt G c'.symm hk
        rw [e] at e'
        cases e'
      · omega
    have eH : graph X (k + 1) = delEdge (graph X k) ⟨u, hu⟩ ⟨v, hv⟩ := by
      ext a b
      rw [delEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · intro k1
        refine ⟨graph_anti (Nat.le_succ k) k1, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have := k1.2.1
          rw [nuv] at this
          exact Bool.false_ne_true this
        · have := k1.2.2
          rw [nuv] at this
          exact Bool.false_ne_true this
      · rintro ⟨k1, k2⟩
        refine (adj_iff G).2 ⟨k1.1, ?_⟩
        by_contra k3
        rcases move_of_death G k1.2.1 k3 hk with e' | ⟨a', b', w', e', o⟩
        · rw [e] at e'
          cases e'
        rw [e] at e'
        injection e' with e1 e2 e3
        subst e1 e2
        apply k2
        rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩
        · exact Or.inl ⟨Fin.ext o1.symm, Fin.ext o2.symm⟩
        · exact Or.inr ⟨Fin.ext o2.symm, Fin.ext o1.symm⟩
    rw [eS, eH]
    have mu : (⟨u, hu⟩ : Fin X.N) ∈ verts X k := (mem_verts X).2 ku
    have mv' : (⟨v, hv⟩ : Fin X.N) ∈ verts X k := (mem_verts X).2 kv
    have mw : (⟨w, hw⟩ : Fin X.N) ∈ verts X k := (mem_verts X).2 kw
    refine Collapses.edge c ⟨_, mu⟩ ⟨_, mv'⟩ ⟨_, mw⟩ (fun q ↦ huv (by simpa using q))
      (fun q ↦ huw (by simpa using q)) (fun q ↦ hvw (by simpa using q)) ?_
    have down : ∀ a b : verts X k, Close ((graph X k).induce (verts X k)) a b ↔
        Close (graph X k) a.1 b.1 := fun a b ↦ or_congr Subtype.ext_iff Iff.rfl
    intro z hzu hzv
    rw [down] at hzu hzv ⊢
    change Close (graph X k) z.1 ⟨u, hu⟩ at hzu
    change Close (graph X k) z.1 ⟨v, hv⟩ at hzv
    change Close (graph X k) z.1 ⟨w, hw⟩
    rcases hzu with ezu | azu
    · rw [ezu]
      exact Or.inr ((adj_iff G).2 ⟨fun q ↦ huw (by simpa using q), auw⟩)
    obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb azu.2.2
    have hz := (mem_verts X).1 z.2
    have := List.all_eq_true.1 dom en hen
    rw [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with this | this
    · have c1 : closeb X k en.v v = true := hev ▸ closeb_of_close G hzv
      have c2 : closeb X k v en.v = true :=
        hev ▸ closeb_of_close G (hzv.imp Eq.symm fun q ↦ q.symm : Close (graph X k) ⟨v, hv⟩ z.1)
      rw [c1, c2, hev] at this
      simp [hed, hz] at this
    · rw [Bool.and_eq_true] at this
      exact close_of_closeb G (hev ▸ this.1)
  · rename_i u w e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hu, hw⟩, huw⟩, ku⟩, kw⟩, auw⟩, -⟩, dom⟩ := h
    have eS : verts X (k + 1) = (verts X k).erase ⟨u, hu⟩ := by
      ext z
      rw [Finset.mem_erase, mem_verts, mem_verts]
      constructor
      · intro hz
        refine ⟨fun q ↦ ?_, by omega⟩
        subst q
        change k + 1 ≤ X.vt u at hz
        omega
      · rintro ⟨hne, hz⟩
        rcases hz.eq_or_lt with c' | c'
        · obtain ⟨w', e'⟩ := vert_of_vt G c'.symm hk
          rw [e] at e'
          injection e' with e1 e2
          exact absurd (Fin.ext e1.symm) hne
        · omega
    have eH : graph X (k + 1) = graph X k := by
      refine le_antisymm (graph_anti (Nat.le_succ k)) fun a b k1 ↦ (adj_iff G).2 ⟨k1.1, ?_⟩
      by_contra k3
      rcases move_of_death G k1.2.1 k3 hk with e' | ⟨a', b', w', e', -⟩
      · rw [e] at e'
        cases e'
      · rw [e] at e'
        cases e'
    rw [eS, eH]
    have mw : (⟨w, hw⟩ : Fin X.N) ∈ verts X k := (mem_verts X).2 kw
    have ne : (⟨u, hu⟩ : Fin X.N) ≠ ⟨w, hw⟩ := fun q ↦ huw (by simpa using q)
    refine Collapses.vertex c ⟨u, hu⟩ ⟨w, hw⟩ mw ne ((adj_iff G).2 ⟨ne, auw⟩) ?_
    intro z hz hzu
    change Close (graph X k) z ⟨w, hw⟩
    rcases hzu with rfl | azu
    · exact Or.inr ((adj_iff G).2 ⟨ne, auw⟩)
    obtain ⟨en, hen, hev, hed⟩ := exists_of_adjb azu.2.2
    have hz' := (mem_verts X).1 hz
    have := List.all_eq_true.1 dom en hen
    rw [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with this | this
    · rw [hev] at this
      simp [hed, hz'] at this
    · rw [Bool.and_eq_true] at this
      exact close_of_closeb G (hev ▸ this.1)
  · exact absurd h Bool.false_ne_true

/-- A run of collapsing steps. -/
theorem collapses_run {a b : ℕ} (hab : a ≤ b) (hb : b ≤ X.M)
    (h : ∀ k, a ≤ k → k < b → moveOk X k = true) :
    Collapses (verts X a) (graph X a) (verts X b) (graph X b) := by
  induction b, hab using Nat.le_induction with
  | base => exact Collapses.refl
  | succ b hab ih =>
    exact collapses_step G (Nat.lt_of_succ_le hb) (h b hab (Nat.lt_succ_self b))
      (ih (by omega) fun k h1 h2 ↦ h k h1 (by omega))

/-! ## The elements on the edges -/

variable {Γ : Type} [Group Γ]

/-- The elements of the edges at time `t`, for letters with the values `gen` which satisfy the
relators of the cuts at times `t` and later. -/
def voltage (gen : ℕ → Γ) (t : ℕ) (hr : ∀ r ∈ X.rels, t ≤ r.1 → eval gen r.2 = 1) :
    Voltage ((graph X t).induce (verts X t)) Γ where
  g a b := eval gen (lab X a.1 b.1)
  self a := by
    have e : ((X.nb a.1.1).find? fun e ↦ e.v == a.1.1) = none := by
      rw [List.find?_eq_none]
      intro e he
      simpa using (entry_spec G a.1 he).2.1
    simp [lab, e, eval]
  symm a b h := by
    obtain ⟨e, he, hv, -⟩ := exists_of_adjb (show adjb X t a.1 b.1 = true from h.2.1)
    obtain ⟨-, -, -, ⟨f, hf, f1, -, f3⟩, -⟩ := entry_spec G a.1 he
    rw [hv] at hf
    have e1 : lab X a.1 b.1 = e.w := by simp [lab, ← hv, find_of_mem G a.1 he]
    have e2 : lab X b.1 a.1 = f.w := by simp [lab, ← f1, find_of_mem G b.1 hf]
    rw [e1, e2, f3, eval_reverse_inv]
  tri x y z hxy hyz hxz := by
    have a1 : adjb X t x.1 y.1 = true := hxy.2.1
    have a2 : adjb X t y.1 z.1 = true := hyz.2.1
    have a3 : adjb X t x.1 z.1 = true := hxz.2.1
    obtain ⟨e, he, ev, ed⟩ := exists_of_adjb a1
    obtain ⟨f, hf, fv, fd⟩ := exists_of_adjb a3
    obtain ⟨m, hm, mv, md⟩ := exists_of_adjb a2
    have dm : death X e.v f.v = m.d := by
      rw [ev, fv]
      simp [death, ← mv, find_of_mem G y.1 hm]
    have h := G.tri x.1.1 x.1.2
    have h' := List.all_eq_true.1 (List.all_eq_true.1 h e he) f hf
    have a0 : adjb X 0 e.v f.v = true := by
      rw [ev, fv]
      exact List.any_eq_true.2 ⟨m, hm, by simp [mv]⟩
    rw [a0, Bool.not_true, Bool.false_or, dm, ev, fv] at h'
    have vx := (mem_verts X).1 x.2
    have vy := (mem_verts X).1 y.2
    have vz := (mem_verts X).1 z.2
    have hd : t ≤ min (min (X.vt x.1.1) (min (X.vt y.1.1) (X.vt z.1.1)))
        (min e.d (min f.d m.d)) :=
      le_min (le_min vx (le_min vy vz)) (le_min ed (le_min fd md))
    have one : eval gen (lab X x.1 y.1 ++ lab X y.1 z.1 ++ lab X z.1 x.1) = 1 := by
      refine (eval_red gen _).symm.trans (eval_of_strip gen
        (lab X x.1 y.1 ++ lab X y.1 z.1 ++ lab X z.1 x.1).length _ ?_)
      unfold okWord at h'
      rw [Bool.or_eq_true] at h'
      rcases h' with h' | h'
      · rw [beq_iff_eq] at h'
        rw [h', eval_nil]
      · obtain ⟨r, hr1, hr2⟩ := List.any_eq_true.1 h'
        rw [Bool.and_eq_true, decide_eq_true_eq] at hr2
        obtain ⟨k, -, hk⟩ := List.any_eq_true.1 hr2.2
        have one := eval_rotate gen r.2 k (hr r hr1 (hd.trans hr2.1))
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hk
        rcases hk with hk | hk
        · rw [hk, one]
        · rw [hk, eval_reverse_inv, one, inv_one]
    have inv3 : eval gen (lab X z.1 x.1) = (eval gen (lab X x.1 z.1))⁻¹ := by
      obtain ⟨-, -, -, ⟨g, hg, g1, -, g3⟩, -⟩ := entry_spec G x.1 hf
      rw [fv] at hg
      have e1 : lab X x.1 z.1 = f.w := by simp [lab, ← fv, find_of_mem G x.1 hf]
      have e2 : lab X z.1 x.1 = g.w := by simp [lab, ← g1, find_of_mem G z.1 hg]
      rw [e1, e2, g3, eval_reverse_inv]
    rw [eval_append, eval_append, inv3, mul_inv_eq_one] at one
    exact one

end SmoothAsphericalDimFour.Aspherical.Timed

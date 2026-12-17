import GroupApproximation.Stirring.Hull.Filled
import GroupApproximation.Stirring.Hull.Rim

/-!
# The filled hulls of the blocks of a finite set

* `hullLemma`: Lemma 6.1 in OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
  (2026), in every dimension `d ≥ 2`, with a radius `r ≥ 2` in place of `4`.
* `boxSize`: the size of the enlarged box around a thickened block.
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ} {r : ℤ} {Z C C' : Set (Site d)}

/-! ## Blocks -/

theorem exists_block {z : Site d} (hz : z ∈ Z) : ∃ C, IsBlock r Z C ∧ z ∈ C :=
  ⟨_, ⟨z, hz, rfl⟩, hz, Linked.refl z⟩

theorem IsBlock.subset (hC : IsBlock r Z C) : C ⊆ Z := by
  obtain ⟨c, -, rfl⟩ := hC
  exact fun _ h ↦ h.1

theorem IsBlock.nonempty (hC : IsBlock r Z C) : C.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := hC
  exact ⟨c, hc, Linked.refl c⟩

theorem IsBlock.linked (hC : IsBlock r Z C) {x y : Site d} (hx : x ∈ C) (hy : y ∈ C) :
    Linked (Near (2 * r)) Z x y := by
  obtain ⟨c, -, rfl⟩ := hC
  exact (hx.2.symm fun _ _ ↦ near_symm).trans hy.2

/-- A blocked site that is near a site of a block belongs to the block. -/
theorem IsBlock.absorb (hC : IsBlock r Z C) {x y : Site d} (hx : x ∈ C) (hy : y ∈ Z)
    (h : Near (2 * r) x y) : y ∈ C := by
  obtain ⟨c, -, rfl⟩ := hC
  exact ⟨hy, hx.2.tail hx.1 hy h⟩

theorem IsBlock.eq_of_mem (hC : IsBlock r Z C) (hC' : IsBlock r Z C') {x : Site d} (hx : x ∈ C)
    (hx' : x ∈ C') : C = C' := by
  have key : ∀ {D D' : Set (Site d)}, IsBlock r Z D → IsBlock r Z D' → x ∈ D → x ∈ D' → D ⊆ D' := by
    intro D D' hD hD' h h' y hy
    refine (hD.linked h hy).induct (P := fun z ↦ z ∈ D') h' fun a b _ hb hab ha ↦ ?_
    exact hD'.absorb ha hb hab
  exact (key hC hC' hx hx').antisymm (key hC' hC hx' hx)

/-! ## Thickened blocks -/

theorem thick_finite (hC : C.Finite) : (thick r C).Finite := by
  refine (hC.biUnion fun c _ ↦ Set.finite_Icc (fun i ↦ c i - r) fun i ↦ c i + r).subset ?_
  rintro z ⟨c, hc, h⟩
  refine Set.mem_biUnion hc ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h' := near_iff.1 h i
    show c i - r ≤ z i
    omega
  · have h' := near_iff.1 h i
    show z i ≤ c i + r
    omega

theorem subset_thick (hr : 0 ≤ r) (C : Set (Site d)) : C ⊆ thick r C := fun c hc ↦
  ⟨c, hc, near_refl hr c⟩

/-- A site near `c` is joined to `c` inside the cube around `c`. -/
theorem linked_center {c z : Site d} (hc : c ∈ C) (h : Near r z c) : Linked Adj (thick r C) z c :=
  linked_coords fun p hp k hk ↦ linked_to fun m hm ↦ ⟨c, hc, near_iff.2 fun j ↦ by
    by_cases hj : j = k
    · have h' := near_iff.1 h k
      rw [hj, Function.update_self]
      omega
    · have h' := near_iff.1 h j
      rw [Function.update_of_ne hj]
      rcases hp j with e | e <;> omega⟩

theorem IsBlock.thick_conn (hC : IsBlock r Z C) : IsConn Adj (thick r C) := by
  have key : ∀ c ∈ C, ∀ c' ∈ C, Linked Adj (thick r C) c c' := by
    intro c hc c' hc'
    refine ((hC.linked hc hc').induct (P := fun z ↦ z ∈ C ∧ Linked Adj (thick r C) c z)
      ⟨hc, Linked.refl c⟩ fun a b _ hb hab ih ↦ ?_).2
    have hbC : b ∈ C := hC.absorb ih.1 hb hab
    -- The cubes around `a` and `b` meet in the middle.
    obtain ⟨m, hm⟩ : ∃ m : Site d, ∀ i, m i = (a i + b i) / 2 := ⟨_, fun _ ↦ rfl⟩
    have h1 : Near r m a := near_iff.2 fun i ↦ by
      have h := near_iff.1 hab i
      rw [hm]
      omega
    have h2 : Near r m b := near_iff.2 fun i ↦ by
      have h := near_iff.1 hab i
      rw [hm]
      omega
    exact ⟨hbC, (ih.2.trans ((linked_center ih.1 h1).symm fun _ _ ↦ adj_symm)).trans
      (linked_center hbC h2)⟩
  rintro x ⟨c, hc, hx⟩ y ⟨c', hc', hy⟩
  exact ((linked_center hc hx).trans (key c hc c' hc')).trans
    ((linked_center hc' hy).symm fun _ _ ↦ adj_symm)

theorem IsBlock.thick_disjoint (hC : IsBlock r Z C) (hC' : IsBlock r Z C') (hne : C ≠ C') :
    Disjoint (thick r C) (thick r C') := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨c, hc, h⟩ ⟨c', hc', h'⟩
  exact hne (hC.eq_of_mem hC'
    (hC.absorb hc (hC'.subset hc') (near_trans (near_symm h) h' (by omega))) hc')

/-! ## Clearance -/

theorem mem_box {m : ℤ} {z : Site d} :
    z ∈ box m C ↔ ∀ i, ∃ a ∈ C, ∃ b ∈ C, a i - m ≤ z i ∧ z i ≤ b i + m := Iff.rfl

/-- The two ends of an edge that leads out of the hull of a block. -/
theorem clearance {u v : Site d} (hu : u ∈ filled r C) (hv : v ∉ filled r C) (h : Adj u v) :
    ((∃ c ∈ C, Near r u c) ∧ ∀ c ∈ C, ¬ Near (r - 1) u c) ∧
      (∃ c ∈ C, Near (r + 1) v c) ∧ ∀ c ∈ C, ¬ Near r v c := by
  obtain ⟨c, hc, hcu⟩ : u ∈ thick r C := mem_of_hull hu hv h
  have hfar : ∀ c ∈ C, ¬ Near r v c := fun c hc h' ↦ hv (subset_hull _ ⟨c, hc, h'⟩)
  exact ⟨⟨⟨c, hc, hcu⟩, fun c hc h' ↦
      hfar c hc (near_trans (near_symm h.near) h' (by omega))⟩,
    ⟨c, hc, near_trans (near_symm h.near) hcu (by omega)⟩, hfar⟩

/-- A site that is not far from a block, but not in its interior, is not blocked. -/
theorem IsBlock.notMem (hC : IsBlock r Z C) (hr : 2 ≤ r) {p : Site d}
    (h1 : ∃ c ∈ C, Near (r + 2) p c) (h2 : ∀ c ∈ C, ¬ Near (r - 1) p c) : p ∉ Z := by
  obtain ⟨c, hc, h⟩ := h1
  intro hp
  exact h2 p (hC.absorb hc hp (near_mono (by omega) (near_symm h))) (near_refl (by omega) p)

theorem IsBlock.unblocked (hC : IsBlock r Z C) (hr : 2 ≤ r) {u v : Site d}
    (hu : u ∈ filled r C) (hv : v ∉ filled r C) (h : Adj u v) : u ∉ Z ∧ v ∉ Z := by
  obtain ⟨⟨⟨c, hc, h1⟩, h2⟩, ⟨c', hc', h3⟩, h4⟩ := clearance hu hv h
  exact ⟨hC.notMem hr ⟨c, hc, near_mono (by omega) h1⟩ h2,
    hC.notMem hr ⟨c', hc', near_mono (by omega) h3⟩ fun c hc h' ↦
      h4 c hc (near_mono (by omega) h')⟩

/-! ## The outer boundary of a hull -/

theorem rim_box (hd : 2 ≤ d) (hC : C.Finite) {a : Site d} (ha : a ∈ rim (filled r C)) :
    a ∈ box 1 (thick r C) := by
  obtain ⟨-, u, hu, hua⟩ := ha
  refine mem_box.2 fun i ↦ ?_
  obtain ⟨b, hb, b', hb', h1, h2⟩ := hull_box hd (thick_finite hC) hu i
  have h3 := near_iff.1 hua.near i
  exact ⟨b, hb, b', hb', by omega, by omega⟩

/-- A step of sup norm at most one along the outer boundary can be replaced by a nearest-neighbour
path that avoids the blocked sites. -/
theorem IsBlock.rim_step (hC : IsBlock r Z C) (hd : 2 ≤ d) (hr : 2 ≤ r) (hZ : Z.Finite)
    {a b : Site d} (ha : a ∈ rim (filled r C)) (hb : b ∈ rim (filled r C)) (hab : Near 1 a b) :
    Linked Adj (Zᶜ ∩ box 1 (thick r C)) a b := by
  have hCf : C.Finite := hZ.subset hC.subset
  -- All sites whose coordinates are taken from `a` and `b` are allowed.
  have key : ∀ q : Site d, (∀ j, q j = a j ∨ q j = b j) → q ∈ Zᶜ ∩ box 1 (thick r C) := by
    intro q hq
    have hqa : Near 1 q a := near_iff.2 fun j ↦ by
      have h := near_iff.1 hab j
      rcases hq j with e | e <;> omega
    obtain ⟨hav, u, hu, hua⟩ := ha
    obtain ⟨-, ⟨c, hc, h1⟩, h2⟩ := clearance hu hav hua
    refine ⟨hC.notMem hr ⟨c, hc, near_trans hqa h1 (by omega)⟩ fun c hc h ↦
      h2 c hc (near_trans (near_symm hqa) h (by omega)), mem_box.2 fun j ↦ ?_⟩
    rcases hq j with e | e
    · rw [e]
      exact mem_box.1 (rim_box hd hCf ⟨hav, u, hu, hua⟩) j
    · rw [e]
      exact mem_box.1 (rim_box hd hCf hb) j
  refine linked_coords fun p hp k hk ↦ linked_to fun m hm ↦ key _ fun j ↦ ?_
  by_cases hj : j = k
  · have h := near_iff.1 hab k
    rw [hj, Function.update_self]
    omega
  · rw [Function.update_of_ne hj]
    exact hp j

theorem filled_finite (hd : 2 ≤ d) (hC : C.Finite) : (filled r C).Finite :=
  hull_finite hd (thick_finite hC)

theorem filled_compl_conn (hd : 2 ≤ d) (hC : C.Finite) : IsConn Adj (filled r C)ᶜ := by
  unfold filled
  rw [hull_compl]
  exact outside_conn hd (thick_finite hC)

theorem subset_filled (hr : 0 ≤ r) (C : Set (Site d)) : C ⊆ filled r C :=
  (subset_thick hr C).trans (subset_hull _)

theorem IsBlock.filled_conn (hC : IsBlock r Z C) (hr : 0 ≤ r) : IsConn Adj (filled r C) :=
  hull_conn hC.thick_conn (hC.nonempty.mono (subset_thick hr C))

theorem IsBlock.rim_conn (hC : IsBlock r Z C) (hd : 2 ≤ d) (hr : 0 ≤ r) (hZ : Z.Finite) :
    IsConn (Near 1) (rim (filled r C)) :=
  Hull.rim_conn (hC.filled_conn hr) (filled_compl_conn hd (hZ.subset hC.subset))

theorem IsBlock.rim_linked (hC : IsBlock r Z C) (hd : 2 ≤ d) (hr : 2 ≤ r) (hZ : Z.Finite)
    {a b : Site d} (ha : a ∈ rim (filled r C)) (hb : b ∈ rim (filled r C)) :
    Linked Adj (Zᶜ ∩ box 1 (thick r C)) a b :=
  (hC.rim_conn hd (by omega) hZ a ha b hb).induct
    (P := fun z ↦ Linked Adj (Zᶜ ∩ box 1 (thick r C)) a z) (Linked.refl a)
    fun _ _ hu hv huv ih ↦ ih.trans (hC.rim_step hd hr hZ hu hv huv)

/-! ## The lemma -/

/-- **Filled hulls of finite blocked sets**: the statement `HullLemma`. -/
theorem hullLemma : HullLemma := by
  intro d r Z hd hr hZ
  have hr0 : 0 ≤ r := by omega
  have hf : ∀ {C}, IsBlock r Z C → C.Finite := fun hC ↦ hZ.subset hC.subset
  exact
    { exists_block := fun _ hz ↦ exists_block hz
      subset_filled := fun C _ ↦ subset_filled hr0 C
      thick_disjoint := fun _ _ hC hC' hne ↦ hC.thick_disjoint hC' hne
      thick_conn := fun _ hC ↦ hC.thick_conn
      finite := fun _ hC ↦ filled_finite hd (hf hC)
      conn := fun _ hC ↦ hC.filled_conn hr0
      compl_conn := fun _ hC ↦ filled_compl_conn hd (hf hC)
      subset_box := fun _ hC ↦ hull_box hd (thick_finite (hf hC))
      laminar := fun C C' hC hC' ↦ by
        by_cases hne : C = C'
        · rw [hne]
          exact Or.inr (Or.inl subset_rfl)
        · exact hull_laminar hC.thick_conn (hC.nonempty.mono (subset_thick hr0 C)) hC'.thick_conn
            (hC.thick_disjoint hC' hne)
      inner := fun _ _ _ hu _ hv h ↦ (clearance hu hv h).1
      outer := fun _ _ _ hu _ hv h ↦ (clearance hu hv h).2
      unblocked := fun _ hC _ hu _ hv h ↦ hC.unblocked hr hu hv h
      rim_nonempty := fun C hC ↦ rim_nonempty hd (filled_finite hd (hf hC))
        (hC.nonempty.mono (subset_filled hr0 C))
      rim_conn := fun _ hC ↦ hC.rim_conn hd hr0 hZ
      rim_step := fun _ hC _ ha _ hb hab ↦ hC.rim_step hd hr hZ ha hb hab
      rim_linked := fun _ hC _ ha _ hb ↦ hC.rim_linked hd hr hZ ha hb }

/-- **The size of the enlarged box** around a thickened set: the statement `BoxSize`. -/
theorem boxSize : BoxSize := by
  intro d r D C hC x hx y hy
  refine near_iff.2 fun i ↦ ?_
  obtain ⟨a, ⟨p, hp, ha⟩, b, ⟨q, hq, hb⟩, h1, h2⟩ := hx i
  obtain ⟨a', ⟨p', hp', ha'⟩, b', ⟨q', hq', hb'⟩, h1', h2'⟩ := hy i
  have e1 := near_iff.1 ha i
  have e2 := near_iff.1 hb i
  have e3 := near_iff.1 ha' i
  have e4 := near_iff.1 hb' i
  have e5 := near_iff.1 (hC q hq p' hp') i
  have e6 := near_iff.1 (hC q' hq' p hp) i
  omega

end Stirring.Hull

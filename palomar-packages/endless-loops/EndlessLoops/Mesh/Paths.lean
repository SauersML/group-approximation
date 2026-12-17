import EndlessLoops.Mesh.LineStatements

/-!
# One line of the stirring during a short time

A line of the stirring is a function of time that is constant between finitely many jumps and
follows the swap rule: when an edge at its site rings, it goes to the other end of this edge
(`IsPathOn`, from Armstrong and Bou-Rabee, `elboim-sly`). Such a line is determined by its starting
point (`IsPathOn.eq_of_left` there). So it suffices to write down a line with the right start:

* if no edge at the starting point rings, the constant line (`isPathOn_const`);
* if one edge at the starting point rings once, and nothing else rings at its two ends, the line
  that changes its end at this time (`isPathOn_step`).

A line without jumps is constant (`path_eq_of_no_jump`): it is a line for the configuration without
any ring. Hence a line meets only finitely many sites in a finite time (`path_finite_image`): its
starting point, and the sites at its jump times.
-/

namespace EndlessLoops

open MeasureTheory Filter Topology ElboimSly ElboimSly.Interchange
open scoped ENNReal

variable {d : ℕ} {β : ℝ} {ν : Measure (RingSpace d β)}

/-- The constant line, as long as no edge at its site rings. -/
theorem isPathOn_const {a b : ℝ} {x : Fin d → ℤ} (h : ∀ t ∈ Set.Ioc a b, ¬ RingAt ν x t) :
    IsPathOn ν a b (fun _ => x) := by
  have hx : ∀ t, IsLeftLimitAbove a (fun _ => x) t x := fun t =>
    Eventually.of_forall fun _ _ => rfl
  refine ⟨fun t _ => Eventually.of_forall fun _ _ => rfl, fun t _ => ⟨x, hx t⟩, ?_,
    fun t ht z hz => ?_⟩
  · refine Set.finite_empty.subset ?_
    rintro t ⟨ht, z, hz, hne⟩
    exact absurd (hz.unique ht.1 (hx t)) hne
  · rw [hz.unique ht.1 (hx t)]
    exact swapRule_self (h t ht)

/-- A line stays at its starting point as long as no edge there rings. -/
theorem path_eq_start {a b : ℝ} {f : ℝ → Fin d → ℤ} (hab : a ≤ b) (hf : IsPathOn ν a b f)
    (h : ∀ t ∈ Set.Ioc a b, ¬ RingAt ν (f a) t) : ∀ t ∈ Set.Icc a b, f t = f a :=
  hf.eq_of_left hab (isPathOn_const h) rfl

/-- The line that is at `x` before the time `τ` and at `y` from then on, if the edge between `x` and
`y` rings at `τ` and no other ring touches `x` or `y`. -/
theorem isPathOn_step {a b τ : ℝ} {x y : Fin d → ℤ} {e : Edge d} {g : ℝ → Fin d → ℤ}
    (hlt : ∀ t, t < τ → g t = x) (hge : ∀ t, τ ≤ t → g t = y) (hτ : τ ∈ Set.Ioc a b)
    (he : e.1 = s(x, y)) (hr : Rings ν e τ)
    (h : ∀ t ∈ Set.Ioc a b, ∀ e' : Edge d, e'.Mem x ∨ e'.Mem y → Rings ν e' t →
      t = τ ∧ e' = e) : IsPathOn ν a b g := by
  have left : ∀ t, t ≤ τ → IsLeftLimitAbove a g t x := by
    intro t ht
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Set.Iio t)] with u hu _
    exact hlt u ((Set.mem_Iio.mp hu).trans_le ht)
  have right : ∀ t, τ < t → IsLeftLimitAbove a g t y := by
    intro t ht
    have hev : ∀ᶠ u in 𝓝[<] t, τ < u := nhdsWithin_le_nhds (lt_mem_nhds ht)
    filter_upwards [hev] with u hu _
    exact hge u hu.le
  refine ⟨fun t _ => ?_, fun t _ => ?_, ?_, fun t ht z hz => ?_⟩
  · rcases lt_or_ge t τ with h1 | h1
    · have hev : ∀ᶠ u in 𝓝[≥] t, u < τ := nhdsWithin_le_nhds (gt_mem_nhds h1)
      filter_upwards [hev] with u hu _
      rw [hlt u hu, hlt t h1]
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := Set.Ici t)] with u hu _
      rw [hge u (le_trans h1 (Set.mem_Ici.mp hu)), hge t h1]
  · rcases le_or_gt t τ with h1 | h1
    · exact ⟨x, left t h1⟩
    · exact ⟨y, right t h1⟩
  · refine (Set.finite_singleton τ).subset ?_
    rintro t ⟨ht, z, hz, hne⟩
    rcases lt_trichotomy t τ with h1 | h1 | h1
    · exact absurd ((hz.unique ht.1 (left t h1.le)).trans (hlt t h1).symm) hne
    · exact Set.mem_singleton_iff.mpr h1
    · exact absurd ((hz.unique ht.1 (right t h1)).trans (hge t h1.le).symm) hne
  · rcases lt_trichotomy t τ with h1 | h1 | h1
    · rw [hz.unique ht.1 (left t h1.le), hlt t h1]
      refine swapRule_self ?_
      rintro ⟨e', h2, h3⟩
      exact h1.ne (h t ht e' (Or.inl h2) h3).1
    · rw [h1] at hz ⊢
      rw [hz.unique hτ.1 (left τ le_rfl), hge τ le_rfl]
      refine ⟨fun e' h2 h3 => ?_, fun hn => (hn ⟨e, ?_, hr⟩).elim⟩
      · rw [(h τ hτ e' (Or.inl h2) h3).2]
        exact he
      · unfold Edge.Mem
        rw [he]
        exact Sym2.mem_mk_left _ _
    · rw [hz.unique ht.1 (right t h1), hge t h1.le]
      refine swapRule_self ?_
      rintro ⟨e', h2, h3⟩
      exact h1.ne' (h t ht e' (Or.inr h2) h3).1

/-- A line does not move between two times without a jump in between. -/
theorem path_eq_of_no_jump {a b c t : ℝ} {f : ℝ → Fin d → ℤ} (hf : IsPathOn ν a b f)
    (hac : a ≤ c) (hct : c ≤ t) (htb : t ≤ b)
    (h : ∀ u ∈ Set.Ioc c t, ∀ z, IsLeftLimitAbove a f u z → z = f u) : f t = f c := by
  have h0 : ∀ (z : Fin d → ℤ) (u : ℝ), ¬ RingAt (0 : Measure (RingSpace d β)) z u := by
    rintro z u ⟨e, -, hu⟩
    have hu' : (1 : ℝ≥0∞) ≤ (0 : Measure (RingSpace d β)) {(e, (u : AddCircle β))} := hu
    simp at hu'
  have h1 : IsPathOn (0 : Measure (RingSpace d β)) c t f := by
    have h2 := hf.mono hac htb
    refine ⟨h2.1, h2.2.1, h2.2.2.1, fun u hu z hz => ?_⟩
    rw [h u hu z ((isLeftLimitAbove_iff hac hu.1).mp hz)]
    exact swapRule_self (h0 _ _)
  exact path_eq_start hct h1 (fun u _ => h0 _ u) t ⟨hct, le_rfl⟩

/-- A line meets only finitely many sites in a finite time. -/
theorem path_finite_image {a b : ℝ} {f : ℝ → Fin d → ℤ} (hf : IsPathOn ν a b f) :
    (f '' Set.Icc a b).Finite := by
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ,
      J = {t | t ∈ Set.Ioc a b ∧ ∃ z, IsLeftLimitAbove a f t z ∧ z ≠ f t} := ⟨_, rfl⟩
  have hfin : (insert a J).Finite := by
    rw [hJ]
    exact hf.2.2.1.insert a
  refine (hfin.image f).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  -- the last jump up to the time `t`, or the start
  have hfin' : (insert a J ∩ Set.Iic t).Finite := hfin.subset Set.inter_subset_left
  obtain ⟨c, hc, hmax⟩ := hfin'.isCompact.exists_isGreatest ⟨a, Set.mem_insert _ _, ht.1⟩
  have hac : a ≤ c := hmax ⟨Set.mem_insert _ _, ht.1⟩
  refine ⟨c, hc.1, (path_eq_of_no_jump hf hac hc.2 ht.2 fun u hu z hz => ?_).symm⟩
  by_contra hne
  have huJ : u ∈ J := by
    rw [hJ]
    exact ⟨⟨hac.trans_lt hu.1, hu.2.trans ht.2⟩, z, hz, hne⟩
  have huc : u ≤ c := hmax ⟨Set.mem_insert_of_mem _ huJ, hu.2⟩
  exact absurd huc (not_le.mpr hu.1)

/-- **One line during a round.** Without a ring at its site it stays. With exactly one ring near it,
it stays until this ring and is at the other end of the edge afterwards. In a finite time it meets
finitely many sites. -/
theorem pathInARound (d : ℕ) : PathInARound d := by
  intro β _ ν a b f hab hf
  refine ⟨fun h => path_eq_start hab.le hf ?_, fun τ e y hτ he hr h => ?_, path_finite_image hf⟩
  · rintro t ht ⟨e, he, hr⟩
    exact h t ht e he hr
  · obtain ⟨g, hlt, hge⟩ : ∃ g : ℝ → Fin d → ℤ,
        (∀ t, t < τ → g t = f a) ∧ ∀ t, τ ≤ t → g t = y := by
      classical
      refine ⟨fun t => if t < τ then f a else y, fun t ht => ?_, fun t ht => ?_⟩
      · simp [ht]
      · simp [not_lt.mpr ht]
    have hg : IsPathOn ν a b g := isPathOn_step hlt hge hτ he hr h
    have heq := hf.eq_of_left hab.le hg (hlt a hτ.1).symm
    exact ⟨fun t ht => (heq t ⟨ht.1, ht.2.le.trans hτ.2⟩).trans (hlt t ht.2),
      fun t ht => (heq t ⟨hτ.1.le.trans ht.1, ht.2⟩).trans (hge t ht.1)⟩

end EndlessLoops

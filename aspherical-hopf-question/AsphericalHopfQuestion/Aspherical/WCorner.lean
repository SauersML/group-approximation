/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CornerAt
public import AsphericalHopfQuestion.Aspherical.PartF

/-!
# `W` has corner coordinates at every point

`cornerAt_W`: near each of its points `W` is a corner of `ℝ^n`, `n = |I| - 2`, and the walls of the corner are the mirrors.
This is what the reflection theorem asks for (`Davis.lean`).

The coordinates are those of `CornerChart.lean`, read in another way. Let `s` be the set of cells whose mirror contains the
point. The numbers `sg s y r`, `r ∈ s`, are the mirror functions, by a formula that makes sense beyond the boundary too.
Together with the point `adj s y 0`, at which they are all `0`, they are coordinates of the cone (`exists_beyond`). The part
`‖y‖ ≤ 1` is the part where all `sg s y r ≥ 0` (`norm_le_one_iff`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

namespace HalfCube

open Corner

variable {G : Type*} [Fintype G] [Nonempty G] (s : Finset (Cell G)) [Nonempty s]

/-- The points of `K` near the boundary at which all mirror functions of the cells of `s` are `0`. -/
def Wall (K : Set (G → ℝ)) : Set (G → ℝ) := {y | y ∈ K ∧ Near s y ∧ sg s y = 0}

theorem norm_le_one_iff (y : G → ℝ) : ‖y‖ ≤ 1 ↔ ∀ r : s, 0 ≤ sg s y r := by
  have h1 : bot (sg s y) = 1 - ‖y‖ := by
    show bot (fun r : s => (tops s y + (1 - ‖y‖)) - cellWt r.1 y) = _
    rw [bot_sub]
    show (tops s y + (1 - ‖y‖)) - tops s y = _
    ring
  constructor
  · intro h r
    have h2 := bot_le (sg s y) r
    linarith
  · intro h
    have h2 : 0 ≤ bot (sg s y) := Finset.le_inf' _ _ fun r _ => h r
    linarith

/-- Near `s` no other mirror is met. -/
theorem mem_of_mir_eq_zero {y : G → ℝ} (hN : Near s y) (h1 : ‖y‖ ≤ 1) {r : Cell G} (h : mir r y = 0) : r ∈ s := by
  by_contra hr
  obtain ⟨r₀, h2⟩ := exists_top fun r : s => cellWt r.1 y
  have h3 : tops s y = cellWt r₀.1 y := h2
  have h4 := hN.small ⟨r, hr⟩
  have h5 := ((mir_eq_zero_iff h1 r).1 h).2
  have h6 := cellWt_le_iSup r₀.1 y
  rw [h3, h5] at h4
  exact absurd h6 (not_le.2 h4)

theorem fits_zero {y : G → ℝ} (hN : Near s y) : Fits s y 0 := by
  have hb : bot (0 : s → ℝ) = 0 := bot_zero
  have ha : avg (0 : s → ℝ) = 0 := avg_zero
  refine ⟨?_, fun r => ?_⟩
  · rw [hb]
    norm_num
  · rw [ha, Pi.zero_apply, sub_zero, add_zero]
    exact avg_pos hN.pos

/-- A point of the boundary is near the set of all cells whose mirror contains it, and there the mirror functions are `0`. -/
theorem near_of_norm_eq_one {y : G → ℝ} (h0 : ∀ v, 0 ≤ y v) (h1 : ‖y‖ = 1) (hs : ∀ r, r ∈ s ↔ mir r y = 0) :
    Near s y ∧ sg s y = 0 := by
  have hb : (9 / 10 : ℝ) < ‖y‖ := by
    rw [h1]
    norm_num
  have hsup : ∀ r : s, cellWt r.1 y = ⨆ r', cellWt r' y := fun r =>
    ((mir_eq_zero_iff h1.le r.1).1 ((hs r.1).1 r.2)).2
  have htop : tops s y = ⨆ r', cellWt r' y := by
    obtain ⟨r, hr⟩ := exists_top fun r : s => cellWt r.1 y
    exact hr.trans (hsup r)
  have hN : Near s y := by
    refine ⟨hb, fun r => ?_, fun r => ?_⟩
    · rw [hsup r]
      exact iSup_pos h0 hb.le
    · rw [htop]
      refine lt_of_le_of_ne (cellWt_le_iSup r.1 y) fun h => r.2 ?_
      exact (hs r.1).2 ((mir_eq_zero_iff h1.le r.1).2 ⟨h1, h⟩)
  exact ⟨hN, funext fun r => (mir_eq_sg s hN r).symm.trans ((hs r.1).1 r.2)⟩

variable [DecidableEq G]

/-- **Coordinates of `K` across the boundary**: the mirror functions of the cells of `s`, and a point of the wall. -/
theorem exists_beyond {K : Set (G → ℝ)} (hK : Stable K) (o : Wall s K) :
    ∃ E : OpenPartialHomeomorph K ((s → ℝ) × Wall s K), (⟨o.1, o.2.1⟩ : K) ∈ E.source ∧
      E ⟨o.1, o.2.1⟩ = (0, o) ∧ ∀ y ∈ E.source, Near s y ∧ (E y).1 = sg s y := by
  obtain ⟨y₀, hy, hN, hsg⟩ := o
  have hF := fits_zero s hN
  have hadj : adj s y₀ 0 = y₀ := by
    rw [← hsg]
    exact adj_sg (hK.nonneg y₀ hy) hN
  have hN' : Near s (adj s y₀ 0) := by
    rw [hadj]
    exact hN
  have c0 : Continuous fun y : G → ℝ => (y, (0 : s → ℝ)) := continuous_id.prodMk continuous_const
  have c1 : Continuous fun p : (s → ℝ) × (G → ℝ) => (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have c2 : Continuous fun y : G → ℝ => adj s y 0 := (continuous_adj s).comp c0
  have c3 : Continuous fun p : (s → ℝ) × (G → ℝ) => adj s p.2 p.1 := (continuous_adj s).comp c1
  have hback : ∀ p : (s → ℝ) × (G → ℝ), p.2 ∈ Wall s K → Fits s p.2 p.1 → adj s p.2 p.1 ∈ K :=
    fun p hp h => adj_mem hK hp.1 hp.2.1 h
  have hthere : ∀ p : (s → ℝ) × (G → ℝ), p.2 ∈ Wall s K → Fits s p.2 p.1 →
      (sg s (adj s p.2 p.1), adj s (adj s p.2 p.1) 0) = p := fun p hp h => by
    have h0 := hK.nonneg p.2 hp.1
    refine Prod.ext (sg_adj h0 hp.2.1 h) ?_
    show adj s (adj s p.2 p.1) 0 = p.2
    rw [adj_adj h0 hp.2.1 h, ← hp.2.2]
    exact adj_sg h0 hp.2.1
  obtain ⟨e, h1, h2, h3⟩ := Looks.exists_ofSets (A := K) (B := {p : (s → ℝ) × (G → ℝ) | p.2 ∈ Wall s K})
    (U := {y | Near s y} ∩ ({y | Fits s y 0} ∩ {y | Near s (adj s y 0)}))
    (V := {p | Near s p.2} ∩ ({p | Fits s p.2 p.1} ∩ {p | Near s (adj s p.2 p.1)}))
    (f := fun y => (sg s y, adj s y 0)) (g := fun p => adj s p.2 p.1)
    ((isOpen_near s).inter (((isOpen_fits s).preimage c0).inter ((isOpen_near s).preimage c2)))
    (((isOpen_near s).preimage continuous_snd).inter
      (((isOpen_fits s).preimage c1).inter ((isOpen_near s).preimage c3)))
    ((continuous_sg s).prodMk c2).continuousOn c3.continuousOn
    (fun y hy h _ => ⟨adj_mem hK hy h.1 h.2.1, h.2.2, sg_adj (hK.nonneg y hy) h.1 h.2.1⟩)
    (fun p hp h _ => hback p hp h.2.1)
    (fun y hy h _ => (adj_adj (hK.nonneg y hy) h.1 h.2.1 (sg s y)).trans (adj_sg (hK.nonneg y hy) h.1))
    (fun p hp h _ => hthere p hp h.2.1) ⟨y₀, hy⟩ ⟨hN, hF, hN'⟩ ⟨(0, y₀), hy, hN, hsg⟩ (Prod.ext hsg hadj)
    ⟨hN, hF, hN'⟩
  refine ⟨e.trans (sndHomeo (s → ℝ) (Wall s K)).toOpenPartialHomeomorph, ?_, ?_, fun y hy' => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h1, Set.mem_univ _⟩
  · show sndHomeo (s → ℝ) (Wall s K) (e ⟨y₀, hy⟩) = _
    rw [h2]
    rfl
  · rw [OpenPartialHomeomorph.trans_source] at hy'
    obtain ⟨h4, h5⟩ := h3 y hy'.1
    exact ⟨h4.1, congrArg Prod.fst h5⟩

end HalfCube

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]

omit [Fintype V] [Nonempty V] [Fintype I] in
/-- The local model of `W` lies in the product of the `ℂ`'s with the core. -/
theorem isEmbedding_model (C : Finset V) (y₀ : V) :
    Topology.IsEmbedding fun q : S.Model C y₀ => (q.1.1, (⟨q.1.2, q.2.1⟩ : S.Core C)) := by
  have h1 : Continuous fun q : S.Model C y₀ => (q.1.1, (⟨q.1.2, q.2.1⟩ : S.Core C)) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  have h2 : Continuous fun q : (↥(C.erase y₀) → ℂ) × S.Core C => (q.1, (q.2 : S.U → ℝ)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  exact Topology.IsEmbedding.of_comp h1 h2 Topology.IsEmbedding.subtypeVal

omit [Fintype V] in
/-- **Corner coordinates of the local model**, at a point of the boundary. The mirrors are numbered by a set `J` with a map
to the cells, and every mirror through the point has a number (`hJ`). -/
theorem cornerAt_model {C : Finset V} {y₀ : V} (h₀ : y₀ ∈ C) (hC : G.IsClique (C : Set V)) {J : Type}
    (cell : J → HalfCube.Cell S.U) (hcell : Function.Injective cell) (q : S.Model C y₀) (h1 : ‖q.1.2‖ = 1)
    (hJ : ∀ r, S.mir r q.1.2 = 0 → ∃ j, cell j = r) :
    CornerAt S.dim (fun j => {q : S.Model C y₀ | S.mir (cell j) q.1.2 = 0}) q := by
  classical
  have h0 : ∀ v, 0 ≤ q.1.2 v := q.2.1.1.1
  obtain ⟨s, hs⟩ : ∃ s : Finset (HalfCube.Cell S.U), ∀ r, r ∈ s ↔ S.mir r q.1.2 = 0 :=
    ⟨Finset.univ.filter fun r => S.mir r q.1.2 = 0, fun r => by simp⟩
  haveI : Nonempty s := by
    obtain ⟨r, hr⟩ := HalfCube.exists_iSup q.1.2
    exact ⟨⟨r, (hs r).2 ((HalfCube.mir_eq_zero_iff h1.le r).2 ⟨h1, hr⟩)⟩⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : s → J, ∀ r, cell (κ r) = r.1 :=
    ⟨fun r => (hJ r.1 ((hs r.1).1 r.2)).choose, fun r => (hJ r.1 ((hs r.1).1 r.2)).choose_spec⟩
  have hinj : Function.Injective κ := fun r r' h => Subtype.ext (by rw [← hκ r, ← hκ r', h])
  obtain ⟨hN, hsg⟩ := HalfCube.near_of_norm_eq_one s h0 h1 hs
  obtain ⟨E, hE, _, hE'⟩ := HalfCube.exists_beyond s (S.stable_core C) ⟨q.1.2, q.2.1, hN, hsg⟩
  obtain ⟨E₂, h2, h3⟩ := exists_prod_left (↥(C.erase y₀) → ℂ) E
  have h4 : ∀ y, y ∈ E₂.source → HalfCube.Near s y.2.1 ∧ (E₂ y).1 = HalfCube.sg s y.2.1 := fun y hy =>
    ⟨(hE' y.2 ((h2 y).1 hy)).1, (h3 y).trans (hE' y.2 ((h2 y).1 hy)).2⟩
  refine CornerAt.of_half (S.isEmbedding_model C y₀) E₂ hinj (fun y hy => ?_) (fun q' hq' r => ?_)
    (fun q' hq' j hj => ?_) (fun o => ?_) ((h2 _).2 hE)
  · have h5 : y ∈ Set.range (fun q : S.Model C y₀ => (q.1.1, (⟨q.1.2, q.2.1⟩ : S.Core C))) ↔
        ‖(y.2 : S.U → ℝ)‖ ≤ 1 := by
      refine ⟨?_, fun h => ⟨⟨(y.1, y.2), y.2.2, h⟩, rfl⟩⟩
      rintro ⟨q', rfl⟩
      exact q'.2.2
    rw [(h4 y hy).2]
    exact h5.trans (HalfCube.norm_le_one_iff s y.2.1)
  · obtain ⟨h5, h6⟩ := h4 _ hq'
    have h7 : S.mir (cell (κ r)) q'.1.2 = (E₂ (q'.1.1, ⟨q'.1.2, q'.2.1⟩)).1 r := by
      rw [hκ r]
      exact (HalfCube.mir_eq_sg s h5 r).trans (congrFun h6 r).symm
    show S.mir (cell (κ r)) q'.1.2 = 0 ↔ (E₂ (q'.1.1, ⟨q'.1.2, q'.2.1⟩)).1 r = 0
    rw [h7]
  · obtain ⟨h5, _⟩ := h4 _ hq'
    have h8 : HalfCube.mir (cell j) q'.1.2 = 0 := hj
    have h6 : cell j ∈ s := HalfCube.mem_of_mir_eq_zero s h5 q'.2.2 h8
    exact ⟨⟨cell j, h6⟩, hcell (hκ _)⟩
  · obtain ⟨p, o⟩ := o
    obtain ⟨E', h5, h6, _⟩ := HalfCube.exists_beyond s (S.stable_core C) o
    obtain ⟨hc, ⟨e₁⟩⟩ := S.goodLinks C ⟨y₀, h₀⟩ hC
    obtain ⟨e₂⟩ := S.model_euclid h₀ hc e₁
    have L1 : Looks (⟨o.1, o.2.1⟩ : S.Core C) ((0 : s → ℝ), o) := ⟨E', h5, h6⟩
    have L2 := ((Looks.refl p).prod L1).trans
      (Looks.ofHomeo (middleFirst (↥(C.erase y₀) → ℂ) (s → ℝ) (HalfCube.Wall s (S.Core C))) _)
    obtain ⟨e, he, _⟩ := L2.symm.trans (Looks.ofHomeo e₂ _)
    exact ⟨e, he⟩

omit [Fintype V] [Nonempty V] in
/-- A chart of the local model inside. -/
theorem exists_inside {C : Finset V} {y₀ : V} (h₀ : y₀ ∈ C) (hC : G.IsClique (C : Set V)) (q : S.Model C y₀)
    (h1 : ‖q.1.2‖ < 1) :
    ∃ e : OpenPartialHomeomorph (S.Model C y₀) (EuclideanSpace ℝ (Fin S.dim)), q ∈ e.source := by
  obtain ⟨hc, ⟨e₁⟩⟩ := S.goodLinks C ⟨y₀, h₀⟩ hC
  obtain ⟨e₂⟩ := S.model_euclid h₀ hc e₁
  have hV : IsOpen {q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) | ‖q.2‖ < 1} :=
    isOpen_lt continuous_snd.norm continuous_const
  have L : Looks q (⟨q.1, q.2.1⟩ : ↥{q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) | q.2 ∈ S.Core C}) :=
    Looks.ofSets (A := S.Model C y₀) (B := {q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) | q.2 ∈ S.Core C})
      (U := Set.univ) (V := {q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) | ‖q.2‖ < 1})
      (f := fun q => q) (g := fun q => q) isOpen_univ hV continuousOn_id continuousOn_id
      (fun _ h _ _ => h.1) (fun q h h' _ => ⟨h, le_of_lt (h' : ‖q.2‖ < 1)⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) q (Set.mem_univ _) _ rfl h1
  have L' := L.trans (Looks.ofHomeo (sndHomeo (↥(C.erase y₀) → ℂ) (S.Core C)) _)
  obtain ⟨e, he, _⟩ := L'.trans (Looks.ofHomeo e₂ _)
  exact ⟨e, he⟩

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- **`W` has corner coordinates at every point**, and the walls are its mirrors. -/
theorem cornerAt_W (x₀ : S.W γ l) :
    CornerAt S.dim (fun r : S.Mirror γ l => {x : S.W γ l | S.mir r.1 x = 0}) x₀ := by
  have hnn : ∀ x : S.W γ l, ∀ v, 0 ≤ (x : S.U → ℝ) v := fun x => x.2.1.1.1.1
  have hle : ∀ x : S.W γ l, ‖(x : S.U → ℝ)‖ ≤ 1 := fun x => S.norm_le_one x.2.1.1
  rcases (hle x₀).lt_or_eq with h | h
  · -- inside
    obtain ⟨C, y₀, e, h₀, hC, hxe, he⟩ := S.exists_chart_W γ l x₀ (O := {x | ‖x‖ < 1})
      (isOpen_lt continuous_norm continuous_const) h
    have h1 : ‖(e x₀).1.2‖ < 1 := by
      rw [(he x₀ hxe).2.2]
      exact S.norm_flat_lt (hnn x₀) h
    obtain ⟨e', he'⟩ := S.exists_inside h₀ hC (e x₀) h1
    refine CornerAt.of_inside (e.trans e') (fun x hx r hr => ?_) ?_
    · rw [OpenPartialHomeomorph.trans_source] at hx
      have h2 : ‖(x : S.U → ℝ)‖ < 1 := (he x hx.1).1
      exact h2.ne ((HalfCube.mir_eq_zero_iff (hle x) r.1).1 hr).1
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hxe, he'⟩
  · -- at the boundary
    have h9 : 9 / 10 < ‖(x₀ : S.U → ℝ)‖ := by
      rw [h]
      norm_num
    obtain ⟨C, y₀, e, h₀, hC, hxe, he⟩ := S.exists_chart_W γ l x₀ (O := {x | 9 / 10 < ‖x‖})
      (isOpen_lt continuous_const continuous_norm) h9
    have hflat : ∀ x ∈ e.source, (∀ r, S.mir r (e x).1.2 = S.mir r x) ∧ ‖(e x).1.2‖ = ‖(x : S.U → ℝ)‖ := by
      intro x hx
      obtain ⟨h3, h4, h5⟩ := he x hx
      have h3' : 9 / 10 ≤ ‖(x : S.U → ℝ)‖ := le_of_lt h3
      have h6 : ∀ v, 0 ≤ (e x).1.2 v := (e x).2.1.1.1
      rw [h5] at h6 ⊢
      exact ⟨fun r => HalfCube.mir_congr (hnn x) h6 h3' (S.flat_change h4) r,
        HalfCube.norm_congr (hnn x) h6 h3' (S.flat_change h4)⟩
    refine CornerAt.of_chart (F' := fun r : S.Mirror γ l => {q : S.Model C y₀ | S.mir r.1 q.1.2 = 0}) e
      (fun x hx r => ?_) hxe ?_
    · show S.mir r.1 x = 0 ↔ S.mir r.1 (e x).1.2 = 0
      rw [(hflat x hx).1 r.1]
    · refine S.cornerAt_model h₀ hC (fun r : S.Mirror γ l => r.1) Subtype.val_injective (e x₀)
        ((hflat x₀ hxe).2.trans h) fun r hr => ?_
      rw [(hflat x₀ hxe).1 r] at hr
      exact ⟨⟨r, x₀, x₀.2, hr⟩, rfl⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical

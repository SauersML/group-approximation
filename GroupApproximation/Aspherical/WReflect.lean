import GroupApproximation.Aspherical.WChart

/-!
# `W`, reflected in its mirrors, is locally `ℝ^n`

`locEuc_reflect`: every point of the reflected space of `W` has a neighbourhood that is homeomorphic to an open piece of
`ℝ^n`, `n = |I| - 2`. The proof puts together

* the chart of `W` near a point (`exists_chart_W`): a product of `ℂ`'s with the part `‖b‖ ≤ 1` of `Core C`;
* `looks_reflect`: a chart of a space gives one of the reflected space;
* `looks_corner`: the part `‖b‖ ≤ 1` of `Core C`, reflected, looks like `Core C`.

About the space of the fan only two things are used, for every clique `C` that is not empty: `2 |C| ≤ |I|`, and `Core C` is
`ℝ^(|I| - 2 |C|)`. They are proved in `PartF.lean`, from the links of the fan.

Paper version: `incoming/aspherical/F-paper.md`, section 6.
-/

namespace GroupApproximation.Aspherical

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- What is used about the space of the fan. -/
def GoodLinks [Fintype I] : Prop := ∀ C : Finset V, C.Nonempty → G.IsClique (C : Set V) →
  2 * C.card ≤ Fintype.card I ∧ Nonempty (S.Core C ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card)))

variable [DecidableEq V]

/-- The local model, reflected, is a product. -/
def unpack [Nonempty V] (C : Finset V) (y₀ : V) (s : Finset (HalfCube.Cell S.U)) :
    Reflect (fun (r : s) (q : S.Model C y₀) => S.mir r.1 q.1.2) ≃ₜ
      (↥(C.erase y₀) → ℂ) × HalfCube.Refl (S.Core C) s where
  toFun p := (p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.1.1.2.1, p.1.1.2.2, p.2⟩)
  invFun q := ⟨(⟨(q.1, q.2.1.1), q.2.2.1, q.2.2.2.1⟩, q.2.1.2), q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun p : Reflect (fun (r : s) (q : S.Model C y₀) => S.mir r.1 q.1.2) => p.1.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (continuous_fst.comp h).prodMk
      (((continuous_snd.comp h).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := by
    have h : Continuous fun q : (↥(C.erase y₀) → ℂ) × HalfCube.Refl (S.Core C) s => q.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact (((continuous_fst.prodMk (continuous_fst.comp h)).subtype_mk _).prodMk
      (continuous_snd.comp h)).subtype_mk _

/-- The product of the `ℂ`'s with the core is `ℝ^n`. -/
theorem model_euclid [Fintype I] {C : Finset V} {y₀ : V} (h₀ : y₀ ∈ C) (hc : 2 * C.card ≤ Fintype.card I)
    (e : S.Core C ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card))) :
    Nonempty (((↥(C.erase y₀) → ℂ) × S.Core C) ≃ₜ EuclideanSpace ℝ (Fin S.dim)) := by
  have h1 : Module.finrank ℝ (↥(C.erase y₀) → ℂ) = (C.card - 1) * 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.card_erase_of_mem h₀]
  have h2 : 0 < C.card := Finset.card_pos.2 ⟨y₀, h₀⟩
  have h : Module.finrank ℝ ((↥(C.erase y₀) → ℂ) ×
      EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card))) = Module.finrank ℝ (EuclideanSpace ℝ (Fin S.dim)) := by
    rw [Module.finrank_prod, h1, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    unfold dim
    omega
  exact ⟨((Homeomorph.refl _).prodCongr e).trans (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph⟩

omit [DecidableEq V] in
theorem norm_flat_lt [Nonempty V] {C : Finset V} {x : S.U → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : ‖x‖ < 1) :
    ‖S.flat C (1 / 2) x‖ < 1 := by
  refine (pi_norm_lt_iff one_pos).2 fun v => ?_
  by_cases hv : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · obtain ⟨y, hy, b, rfl⟩ := hv
    rw [S.flat_pair C _ x hy b]
    norm_num
  · rw [S.flat_other C _ x hv, Real.norm_of_nonneg (h0 v)]
    exact (HalfCube.coord_le_norm h0 v).trans_lt h

variable [Fintype V] [Nonempty V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

omit [DecidableEq V] in
theorem finite_mirror : Finite (S.Mirror γ l) := by
  unfold Mirror
  infer_instance

/-- **The reflected space of `W` is locally `ℝ^n`.** -/
theorem locEuc_reflect [Fintype I] (hlink : S.GoodLinks) :
    LocEuc S.dim (Reflect fun (r : S.Mirror γ l) (x : S.W γ l) => S.mir r.1 x) := by
  classical
  haveI := S.finite_mirror γ l
  intro p
  have hT := p.1.1.2.1
  have h0 : ∀ v, 0 ≤ (p.1.1 : S.U → ℝ) v := hT.1.1.1
  have h1 : ‖(p.1.1 : S.U → ℝ)‖ ≤ 1 := S.norm_le_one hT.1
  obtain ⟨s, hs⟩ : ∃ s : Finset (HalfCube.Cell S.U), ∀ r, r ∈ s ↔ S.mir r p.1.1 = 0 :=
    ⟨Finset.univ.filter fun r => S.mir r p.1.1 = 0, fun r => by simp⟩
  obtain ⟨O, hO, h0O, hO'⟩ : ∃ O : Set (S.U → ℝ), IsOpen O ∧ (p.1.1 : S.U → ℝ) ∈ O ∧
      ∀ r ∈ s, ∀ x ∈ O, 9 / 10 ≤ ‖x‖ := by
    rcases h1.lt_or_eq with h | h
    · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun r hr => ?_⟩
      exact absurd ((HalfCube.mir_eq_zero_iff h1 r).1 ((hs r).1 hr)).1 h.ne
    · refine ⟨{x | 9 / 10 < ‖x‖}, isOpen_lt continuous_const continuous_norm, ?_, fun r _ x hx => ?_⟩
      · show 9 / 10 < ‖(p.1.1 : S.U → ℝ)‖
        rw [h]
        norm_num
      · have hx' : 9 / 10 < ‖x‖ := hx
        exact hx'.le
  obtain ⟨C, y₀, e, h₀, hcl, hxe, he⟩ := S.exists_chart_W γ l p.1.1 hO h0O
  -- in the chart the mirror functions depend only on the core
  have hcore : ∀ x ∈ e.source, ∀ r, 9 / 10 ≤ ‖(x : S.U → ℝ)‖ → S.mir r (e x).1.2 = S.mir r x := by
    intro x hx r h9
    obtain ⟨_, h4, h5⟩ := he x hx
    have h6 : ∀ v, 0 ≤ (e x).1.2 v := (e x).2.1.1.1
    rw [h5] at h6 ⊢
    exact HalfCube.mir_congr x.2.1.1.1.1 h6 h9 (S.flat_change h4) r
  have hmn : ∀ r ∈ s, ∀ x ∈ e.source, S.mir r x = S.mir r (e x).1.2 := fun r hr x hx =>
    (hcore x hx r (hO' r hr x (he x hx).1)).symm
  obtain ⟨κ, hκ⟩ : ∃ κ : s → S.Mirror γ l, ∀ r, (κ r).1 = r.1 :=
    ⟨fun r => ⟨r.1, p.1.1, p.1.1.2, (hs r.1).1 r.2⟩, fun _ => rfl⟩
  have hinj : Function.Injective κ := fun r r' h => Subtype.ext (by rw [← hκ r, ← hκ r', h])
  have hσ : ∀ r : s, |p.1.2 (κ r)| = S.mir r.1 p.1.1 := fun r => (p.2 (κ r)).trans
    (congrArg (fun c : HalfCube.Cell S.U => S.mir c (p.1.1 : S.U → ℝ)) (hκ r))
  let q : Reflect (fun (r : s) (q : S.Model C y₀) => S.mir r.1 q.1.2) :=
    ⟨(e p.1.1, fun r => p.1.2 (κ r)), fun r => (hσ r).trans (hmn r.1 r.2 _ hxe)⟩
  have L1 : Looks p q := by
    refine looks_reflect e (m := fun (r : S.Mirror γ l) (x : S.W γ l) => S.mir r.1 x)
      (fun r => (HalfCube.continuous_mir r.1).comp continuous_subtype_val)
      (fun r x => HalfCube.mir_nonneg (S.norm_le_one x.2.1.1) r.1) hinj
      (n := fun (r : s) (q : S.Model C y₀) => S.mir r.1 q.1.2) (fun r x hx => ?_) p hxe (fun j hj h => ?_) q rfl
    · show S.mir (κ r).1 x = S.mir r.1 (e x).1.2
      rw [hκ r]
      exact hmn r.1 r.2 x hx
    · exact hj ⟨j.1, (hs j.1).2 h⟩ (Subtype.ext (hκ _))
  have L2 : Looks q (S.unpack C y₀ s q) := Looks.ofHomeo (S.unpack C y₀ s) q
  have hb : (e p.1.1).1.2 ∈ S.Core C := (e p.1.1).2.1
  have hflat : (e p.1.1).1.2 = S.flat C (1 / 2) p.1.1 := (he p.1.1 hxe).2.2
  have L3 : Looks (S.unpack C y₀ s q).2 (⟨(e p.1.1).1.2, hb⟩ : S.Core C) := by
    rcases h1.lt_or_eq with h | h
    · have hs' : IsEmpty s := ⟨fun r => absurd ((HalfCube.mir_eq_zero_iff h1 r.1).1 ((hs r.1).1 r.2)).1 h.ne⟩
      refine HalfCube.looks_inside s hb ?_ hs' _ rfl
      rw [hflat]
      exact S.norm_flat_lt h0 h
    · have h9 : 9 / 10 ≤ ‖(p.1.1 : S.U → ℝ)‖ := by
        rw [h]
        norm_num
      haveI : Nonempty s := by
        obtain ⟨r, hr⟩ := HalfCube.exists_iSup (p.1.1 : S.U → ℝ)
        exact ⟨⟨r, (hs r).2 ((HalfCube.mir_eq_zero_iff h1 r).2 ⟨h, hr⟩)⟩⟩
      have hn : ‖(e p.1.1).1.2‖ = 1 := by
        have h6 : ∀ v, 0 ≤ (e p.1.1).1.2 v := hb.1.1
        rw [hflat] at h6 ⊢
        exact (HalfCube.norm_congr h0 h6 h9 (S.flat_change (he p.1.1 hxe).2.1)).trans h
      refine HalfCube.looks_corner s (S.stable_core C) hb hn (fun r => ?_) _ ?_
      · rw [hs r]
        have h7 : HalfCube.mir r (e p.1.1).1.2 = S.mir r p.1.1 := hcore p.1.1 hxe r h9
        rw [h7]
      · exact Prod.ext rfl (funext fun r => abs_eq_zero.1 ((hσ r).trans ((hs r.1).1 r.2)))
  obtain ⟨hc, ⟨E⟩⟩ := hlink C ⟨y₀, h₀⟩ hcl
  obtain ⟨E'⟩ := S.model_euclid h₀ hc E
  have L4 := Looks.prod (Looks.refl (S.unpack C y₀ s q).1) L3
  exact ⟨_, ((L1.trans L2).trans L4).trans (Looks.ofHomeo E' _)⟩

end Sphere

end

end GroupApproximation.Aspherical

import GroupApproximation.Brown.Collar
import GroupApproximation.Brown.Schoenflies
import GroupApproximation.SmoothCAT.ConicParts

/-!
# Almost all balls in a conic CAT(1) sphere are discs

`discsOfSteps` proves `DiscsOfSteps`: `StepOfSpheres m` gives `BallsAreDiscs m`, and for `m = 0` no hypothesis is
needed.

Let `Y` be a conic CAT(1) space that is a sphere of dimension `n + 1`, and let `o` be a point of `Y`.

* A small sphere around `o` is homeomorphic to the link of `o` (`exists_sphere_homeo`), so it is a sphere of
  dimension `n`.
* `StepOfSpheres` gives a homeomorphism from the sphere of radius `θ` to a small sphere, for all `θ` outside a
  finite set. It also gives collars at all points, on both sides.
* The theorem of Brown on collars, used on each side, gives one collar on both sides (`exists_bicollar`).
* The generalized Schoenflies theorem shows that both sides are discs (`exists_discs`).
-/

open Set Metric Topology

namespace SmoothCAT

/-! ### From local collars to a collar on both sides -/

section Collars

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S A B : Set Y}

/-- Collars of `S` at all its points, on both sides, give a collar of all of `S` in the side `B`. -/
theorem exists_half (hB : IsClosed B) (hS : IsClosed S) (hSB : S ⊆ B)
    (h : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding c ∧
      (∀ p, (p.2 : ℝ) = 0 → c p = (p.1 : S)) ∧ ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ)) :
    ∃ c : S × Ico (0 : ℝ) 1 → B, IsOpenEmbedding c ∧ ∀ p, (p.2 : ℝ) = 0 → (c p : Y) = p.1 := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  -- `S` as a subset of `B`
  have j1 : Continuous fun s : S => (⟨(s : Y), hSB s.2⟩ : B) := continuous_subtype_val.subtype_mk _
  have j2 : Continuous fun b : (((↑) : B → Y) ⁻¹' S) => ((b : B) : Y) :=
    continuous_subtype_val.comp continuous_subtype_val
  let j : S ≃ₜ (((↑) : B → Y) ⁻¹' S) :=
    { toFun := fun s => ⟨⟨(s : Y), hSB s.2⟩, s.2⟩
      invFun := fun b => ⟨((b : B) : Y), b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := j1.subtype_mk _
      continuous_invFun := j2.subtype_mk _ }
  have hloc : ∀ b : (((↑) : B → Y) ⁻¹' S), ∃ V : Set (((↑) : B → Y) ⁻¹' S), IsOpen V ∧ b ∈ V ∧
      ∃ d : V × Ico (0 : ℝ) 1 → B, IsOpenEmbedding d ∧
        ∀ v : V, d (v, ⟨0, by norm_num⟩) = ((v : (((↑) : B → Y) ⁻¹' S)) : B) := by
    intro b
    obtain ⟨U, hU, hbU, c, hc, h0, hcB⟩ := h (j.symm b)
    have hI : ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => ⟨by linarith [t.2.1], t.2.2⟩
    obtain ⟨m, hm⟩ : ∃ m : (j.symm ⁻¹' U) × Ico (0 : ℝ) 1 → U × Ioo (-1 : ℝ) 1,
        ∀ q, m q = ((⟨j.symm q.1, q.1.2⟩, ⟨(q.2 : ℝ), hI q.2⟩) : U × Ioo (-1 : ℝ) 1) := ⟨_, fun _ => rfl⟩
    have hmc : Continuous m := by
      rw [funext hm]
      exact ((j.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have hme : IsEmbedding m := by
      have k1 : IsEmbedding (Prod.map (fun v : (j.symm ⁻¹' U) => j.symm v.1) fun t : Ico (0 : ℝ) 1 => (t : ℝ)) :=
        (j.symm.isEmbedding.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
      have k2 : (Prod.map (fun u : U => (u : S)) fun t : Ioo (-1 : ℝ) 1 => (t : ℝ)) ∘ m =
          Prod.map (fun v : (j.symm ⁻¹' U) => j.symm v.1) fun t : Ico (0 : ℝ) 1 => (t : ℝ) :=
        funext fun q => congrArg (Prod.map (fun u : U => (u : S)) fun t : Ioo (-1 : ℝ) 1 => (t : ℝ)) (hm q)
      have k3 : Continuous (Prod.map (fun u : U => (u : S)) fun t : Ioo (-1 : ℝ) 1 => (t : ℝ)) :=
        continuous_subtype_val.prodMap continuous_subtype_val
      refine IsEmbedding.of_comp hmc k3 ?_
      rw [k2]
      exact k1
    have hm1 : ∀ q, (((m q).1 : S) : Y) = (((q.1 : (((↑) : B → Y) ⁻¹' S)) : B) : Y) := fun q =>
      congrArg (fun z : U × Ioo (-1 : ℝ) 1 => ((z.1 : S) : Y)) (hm q)
    have hm2 : ∀ q, ((m q).2 : ℝ) = q.2 := fun q =>
      congrArg (fun z : U × Ioo (-1 : ℝ) 1 => (z.2 : ℝ)) (hm q)
    obtain ⟨d, hd⟩ : ∃ d : (j.symm ⁻¹' U) × Ico (0 : ℝ) 1 → B, ∀ q, (d q : Y) = c (m q) :=
      ⟨fun q => ⟨c (m q), (hcB (m q)).2 (q.2.2.1.trans_eq (hm2 q).symm)⟩, fun _ => rfl⟩
    have hcm : ((↑) : B → Y) ∘ d = c ∘ m := funext hd
    have k1 : Continuous (((↑) : B → Y) ∘ d) := by
      rw [hcm]
      exact hc.continuous.comp hmc
    have k2 : IsEmbedding (((↑) : B → Y) ∘ d) := by
      rw [hcm]
      exact hc.toIsEmbedding.comp hme
    have hdr : range d = ((↑) : B → Y) ⁻¹' range c := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨m q, (hd q).symm⟩
      · rintro ⟨p, hp⟩
        have h1 : 0 ≤ (p.2 : ℝ) := (hcB p).1 (by rw [hp]; exact y.2)
        have h2 : j (p.1 : S) ∈ j.symm ⁻¹' U := by
          rw [mem_preimage, j.symm_apply_apply]
          exact p.1.2
        refine ⟨(⟨j (p.1 : S), h2⟩, ⟨(p.2 : ℝ), h1, p.2.2.2⟩), Subtype.ext ?_⟩
        refine (hd _).trans ((congrArg c ((hm _).trans ?_)).trans hp)
        exact Prod.ext (Subtype.ext (j.symm_apply_apply (p.1 : S))) rfl
    have hdo : IsOpen (range d) := by
      rw [hdr]
      exact hc.isOpen_range.preimage continuous_subtype_val
    have hdc : Continuous d := continuous_induced_rng.2 k1
    refine ⟨j.symm ⁻¹' U, hU.preimage j.symm.continuous, hbU, d,
      ⟨IsEmbedding.of_comp hdc continuous_subtype_val k2, hdo⟩, fun v => Subtype.ext ?_⟩
    exact (hd (v, ⟨0, hz⟩)).trans ((h0 (m (v, ⟨0, hz⟩)) (hm2 (v, ⟨0, hz⟩))).trans (hm1 (v, ⟨0, hz⟩)))
  obtain ⟨c, hc, h0⟩ := Brown.exists_collar (B := ((↑) : B → Y) ⁻¹' S) (hS.preimage continuous_subtype_val) hloc
  refine ⟨c ∘ ⇑(j.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))),
    hc.comp (j.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))).isOpenEmbedding, fun p hp => ?_⟩
  have e : (j.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))) p =
      ((j p.1, ⟨0, hz⟩) : (((↑) : B → Y) ⁻¹' S) × Ico (0 : ℝ) 1) := Prod.ext rfl (Subtype.ext hp)
  exact congrArg Subtype.val ((congrArg c e).trans (h0 (j p.1)))

omit [CompactSpace Y] [T2Space Y] in
/-- A collar of `S` in the side `A` and one in the side `B` form together a collar on both sides. -/
theorem glue_halves (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hS : A ∩ B = S)
    {a : S × Ico (0 : ℝ) 1 → A} (ha : IsOpenEmbedding a) (ha0 : ∀ p, (p.2 : ℝ) = 0 → (a p : Y) = p.1)
    {b : S × Ico (0 : ℝ) 1 → B} (hb : IsOpenEmbedding b) (hb0 : ∀ p, (p.2 : ℝ) = 0 → (b p : Y) = p.1) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding c ∧ (∀ p, (p.2 : ℝ) = 0 → c p = p.1) ∧
      (∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) ∧ ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ) := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have haB : ∀ q, (a q : Y) ∈ B → (q.2 : ℝ) = 0 := fun q hq => by
    have hs : (a q : Y) ∈ S := by
      rw [← hS]
      exact ⟨(a q).2, hq⟩
    have k : a (⟨_, hs⟩, ⟨0, hz⟩) = a q := Subtype.ext (ha0 (⟨_, hs⟩, ⟨0, hz⟩) rfl)
    exact (congrArg (fun z : S × Ico (0 : ℝ) 1 => (z.2 : ℝ)) (ha.injective k)).symm
  have hbA : ∀ q, (b q : Y) ∈ A → (q.2 : ℝ) = 0 := fun q hq => by
    have hs : (b q : Y) ∈ S := by
      rw [← hS]
      exact ⟨hq, (b q).2⟩
    have k : b (⟨_, hs⟩, ⟨0, hz⟩) = b q := Subtype.ext (hb0 (⟨_, hs⟩, ⟨0, hz⟩) rfl)
    exact (congrArg (fun z : S × Ico (0 : ℝ) 1 => (z.2 : ℝ)) (hb.injective k)).symm
  -- the two halves of `S × (-1, 1)`
  have hI1 : ∀ t : Ico (0 : ℝ) 1, -(t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hI2 : ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => ⟨by linarith [t.2.1], t.2.2⟩
  obtain ⟨u, hu⟩ : ∃ u : S × Ico (0 : ℝ) 1 → S × Ioo (-1 : ℝ) 1,
      ∀ q, u q = ((q.1, ⟨-(q.2 : ℝ), hI1 q.2⟩) : S × Ioo (-1 : ℝ) 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : S × Ico (0 : ℝ) 1 → S × Ioo (-1 : ℝ) 1,
      ∀ q, v q = ((q.1, ⟨(q.2 : ℝ), hI2 q.2⟩) : S × Ioo (-1 : ℝ) 1) :=
    ⟨_, fun _ => rfl⟩
  have hsnd : Continuous fun q : S × Ico (0 : ℝ) 1 => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have huc : Continuous u := by
    rw [funext hu]
    exact continuous_fst.prodMk (hsnd.neg.subtype_mk _)
  have hvc : Continuous v := by
    rw [funext hv]
    exact continuous_fst.prodMk (hsnd.subtype_mk _)
  have hu1 : ∀ q, (u q).1 = q.1 := fun q => congrArg Prod.fst (hu q)
  have hv1 : ∀ q, (v q).1 = q.1 := fun q => congrArg Prod.fst (hv q)
  have hu2 : ∀ q, ((u q).2 : ℝ) = -(q.2 : ℝ) := fun q =>
    congrArg (fun z : S × Ioo (-1 : ℝ) 1 => (z.2 : ℝ)) (hu q)
  have hv2 : ∀ q, ((v q).2 : ℝ) = q.2 := fun q =>
    congrArg (fun z : S × Ioo (-1 : ℝ) 1 => (z.2 : ℝ)) (hv q)
  have hus : ∀ p : S × Ioo (-1 : ℝ) 1, (p.2 : ℝ) ≤ 0 → ∃ q, u q = p := fun p hp => by
    have h1 : -1 < (p.2 : ℝ) := p.2.2.1
    refine ⟨(p.1, ⟨-(p.2 : ℝ), by linarith, by linarith⟩), Prod.ext (hu1 _) (Subtype.ext ((hu2 _).trans ?_))⟩
    exact neg_neg (p.2 : ℝ)
  have hvs : ∀ p : S × Ioo (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) → ∃ q, v q = p := fun p hp =>
    ⟨(p.1, ⟨(p.2 : ℝ), hp, p.2.2.2⟩), Prod.ext (hv1 _) (Subtype.ext (hv2 _))⟩
  -- the collar
  have hm1 : ∀ p : S × Ioo (-1 : ℝ) 1, max (-(p.2 : ℝ)) 0 ∈ Ico (0 : ℝ) 1 := fun p => by
    have h1 : -1 < (p.2 : ℝ) := p.2.2.1
    exact ⟨le_max_right _ _, max_lt (by linarith) one_pos⟩
  have hm2 : ∀ p : S × Ioo (-1 : ℝ) 1, max (p.2 : ℝ) 0 ∈ Ico (0 : ℝ) 1 := fun p =>
    ⟨le_max_right _ _, max_lt p.2.2.2 one_pos⟩
  obtain ⟨c, hc⟩ : ∃ c : S × Ioo (-1 : ℝ) 1 → Y, ∀ p : S × Ioo (-1 : ℝ) 1, c p =
      if (p.2 : ℝ) ≤ 0 then (a (p.1, ⟨_, hm1 p⟩) : Y) else (b (p.1, ⟨_, hm2 p⟩) : Y) := ⟨_, fun _ => rfl⟩
  have hca : ∀ p : S × Ioo (-1 : ℝ) 1, (p.2 : ℝ) ≤ 0 → c p = (a (p.1, ⟨_, hm1 p⟩) : Y) := fun p hp =>
    (hc p).trans (if_pos hp)
  have hglue : ∀ p : S × Ioo (-1 : ℝ) 1, (p.2 : ℝ) = 0 →
      (a (p.1, ⟨_, hm1 p⟩) : Y) = (b (p.1, ⟨_, hm2 p⟩) : Y) := fun p hp => by
    have h1 : max (-(p.2 : ℝ)) 0 = 0 := max_eq_right (by linarith)
    have h2 : max (p.2 : ℝ) 0 = 0 := max_eq_right (by linarith)
    exact (ha0 (p.1, ⟨_, hm1 p⟩) h1).trans (hb0 (p.1, ⟨_, hm2 p⟩) h2).symm
  have hcb : ∀ p : S × Ioo (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) → c p = (b (p.1, ⟨_, hm2 p⟩) : Y) := fun p hp => by
    rcases hp.eq_or_lt with h0 | h0
    · exact (hca p h0.symm.le).trans (hglue p h0.symm)
    · exact (hc p).trans (if_neg (not_le.2 h0))
  have hcc : Continuous c := by
    have hs : Continuous fun p : S × Ioo (-1 : ℝ) 1 => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    rw [funext hc]
    refine Continuous.if_le ?_ ?_ hs continuous_const hglue
    · exact continuous_subtype_val.comp (ha.continuous.comp
        (continuous_fst.prodMk ((hs.neg.max continuous_const).subtype_mk hm1)))
    · exact continuous_subtype_val.comp (hb.continuous.comp
        (continuous_fst.prodMk ((hs.max continuous_const).subtype_mk hm2)))
  have kA : ∀ q, c (u q) = (a q : Y) := fun q => by
    have h0 : 0 ≤ (q.2 : ℝ) := q.2.2.1
    have h1 : max (-((u q).2 : ℝ)) 0 = (q.2 : ℝ) := by
      rw [hu2 q, neg_neg]
      exact max_eq_left h0
    have h2 : ((u q).2 : ℝ) ≤ 0 := by
      rw [hu2 q]
      exact neg_nonpos.2 h0
    have h3 : ((u q).1, (⟨_, hm1 (u q)⟩ : Ico (0 : ℝ) 1)) = q := Prod.ext (hu1 q) (Subtype.ext h1)
    exact (hca (u q) h2).trans (congrArg (fun z => (a z : Y)) h3)
  have kB : ∀ q, c (v q) = (b q : Y) := fun q => by
    have h0 : 0 ≤ (q.2 : ℝ) := q.2.2.1
    have h1 : max ((v q).2 : ℝ) 0 = (q.2 : ℝ) := by
      rw [hv2 q]
      exact max_eq_left h0
    have h3 : ((v q).1, (⟨_, hm2 (v q)⟩ : Ico (0 : ℝ) 1)) = q := Prod.ext (hv1 q) (Subtype.ext h1)
    exact (hcb (v q) (h0.trans_eq (hv2 q).symm)).trans (congrArg (fun z => (b z : Y)) h3)
  have hcA : ∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0 := fun p => by
    constructor
    · intro k
      by_contra hn
      obtain ⟨q, rfl⟩ := hvs p (not_le.1 hn).le
      rw [kB q] at k
      exact hn ((hv2 q).trans (hbA q k)).le
    · intro k
      obtain ⟨q, rfl⟩ := hus p k
      rw [kA q]
      exact (a q).2
  have hcB : ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ) := fun p => by
    constructor
    · intro k
      by_contra hn
      obtain ⟨q, rfl⟩ := hus p (not_le.1 hn).le
      rw [kA q] at k
      have h1 : ((u q).2 : ℝ) = 0 := by rw [hu2 q, haB q k, neg_zero]
      exact hn h1.ge
    · intro k
      obtain ⟨q, rfl⟩ := hvs p k
      rw [kB q]
      exact (b q).2
  have hinj : Function.Injective c := by
    intro p p' hpp
    rcases le_total (p.2 : ℝ) 0 with h1 | h1
    · have h2 : (p'.2 : ℝ) ≤ 0 := (hcA p').1 (by rw [← hpp]; exact (hcA p).2 h1)
      obtain ⟨q, rfl⟩ := hus p h1
      obtain ⟨q', rfl⟩ := hus p' h2
      rw [kA q, kA q'] at hpp
      exact congrArg u (ha.injective (Subtype.ext hpp))
    · have h2 : 0 ≤ (p'.2 : ℝ) := (hcB p').1 (by rw [← hpp]; exact (hcB p).2 h1)
      obtain ⟨q, rfl⟩ := hvs p h1
      obtain ⟨q', rfl⟩ := hvs p' h2
      rw [kB q, kB q'] at hpp
      exact congrArg v (hb.injective (Subtype.ext hpp))
  have hopen : IsOpenMap c := by
    intro W hW
    obtain ⟨P, hP, hP'⟩ := isOpen_induced_iff.1 (ha.isOpenMap _ (hW.preimage huc))
    obtain ⟨Q, hQ, hQ'⟩ := isOpen_induced_iff.1 (hb.isOpenMap _ (hW.preimage hvc))
    have hPa : ((↑) : A → Y) ⁻¹' P = a '' (u ⁻¹' W) := hP'
    have hQb : ((↑) : B → Y) ⁻¹' Q = b '' (v ⁻¹' W) := hQ'
    have a1 : ∀ q, c (u q) ∈ P ↔ u q ∈ W := fun q => by
      have k : a q ∈ ((↑) : A → Y) ⁻¹' P ↔ q ∈ u ⁻¹' W := by
        rw [hPa]
        exact ha.injective.mem_set_image
      rw [kA q]
      exact k
    have b1 : ∀ q, c (v q) ∈ Q ↔ v q ∈ W := fun q => by
      have k : b q ∈ ((↑) : B → Y) ⁻¹' Q ↔ q ∈ v ⁻¹' W := by
        rw [hQb]
        exact hb.injective.mem_set_image
      rw [kB q]
      exact k
    have a2 : ∀ y ∈ A, y ∈ P → y ∈ c '' W := fun y hy hyP => by
      have k : (⟨y, hy⟩ : A) ∈ a '' (u ⁻¹' W) := by
        rw [← hPa]
        exact hyP
      obtain ⟨q, hq, hqy⟩ := k
      exact ⟨u q, hq, (kA q).trans (congrArg Subtype.val hqy)⟩
    have b2 : ∀ y ∈ B, y ∈ Q → y ∈ c '' W := fun y hy hyQ => by
      have k : (⟨y, hy⟩ : B) ∈ b '' (v ⁻¹' W) := by
        rw [← hQb]
        exact hyQ
      obtain ⟨q, hq, hqy⟩ := k
      exact ⟨v q, hq, (kB q).trans (congrArg Subtype.val hqy)⟩
    have hor : ∀ y : Y, y ∈ A ∨ y ∈ B := fun y => by
      have k : y ∈ A ∪ B := by
        rw [hAB]
        exact mem_univ y
      exact k
    have e : c '' W = P ∩ Bᶜ ∪ Q ∩ Aᶜ ∪ P ∩ Q := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpP : (p.2 : ℝ) ≤ 0 → c p ∈ P := fun h1 => by
          obtain ⟨q, rfl⟩ := hus p h1
          exact (a1 q).2 hp
        have hpQ : 0 ≤ (p.2 : ℝ) → c p ∈ Q := fun h1 => by
          obtain ⟨q, rfl⟩ := hvs p h1
          exact (b1 q).2 hp
        rcases lt_trichotomy (p.2 : ℝ) 0 with h1 | h1 | h1
        · exact Or.inl (Or.inl ⟨hpP h1.le, fun k => not_le.2 h1 ((hcB p).1 k)⟩)
        · exact Or.inr ⟨hpP h1.le, hpQ h1.ge⟩
        · exact Or.inl (Or.inr ⟨hpQ h1.le, fun k => not_le.2 h1 ((hcA p).1 k)⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact a2 y ((hor y).resolve_right h2) h1
        · exact b2 y ((hor y).resolve_left h2) h1
        · rcases hor y with h3 | h3
          · exact a2 y h3 h1
          · exact b2 y h3 h2
    rw [e]
    exact ((hP.inter hB.isOpen_compl).union (hQ.inter hA.isOpen_compl)).union (hP.inter hQ)
  refine ⟨c, IsOpenEmbedding.of_continuous_injective_isOpenMap hcc hinj hopen, fun p hp => ?_, hcA, hcB⟩
  obtain ⟨q, rfl⟩ := hvs p hp.ge
  exact (kB q).trans ((hb0 q ((hv2 q).symm.trans hp)).trans (congrArg Subtype.val (hv1 q).symm))

/-- If `S` is the intersection of two closed sets that cover `Y`, then collars of `S` at all its points, on both
sides, give a collar of all of `S` on both sides. -/
theorem exists_bicollar (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hS : A ∩ B = S)
    (h : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding c ∧
      (∀ p, (p.2 : ℝ) = 0 → c p = (p.1 : S)) ∧ (∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) ∧
        ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ)) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding c ∧ (∀ p, (p.2 : ℝ) = 0 → c p = p.1) ∧
      (∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) ∧ ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ) := by
  have hSc : IsClosed S := by
    rw [← hS]
    exact hA.inter hB
  have hSA : S ⊆ A := by
    rw [← hS]
    exact inter_subset_left
  have hSB : S ⊆ B := by
    rw [← hS]
    exact inter_subset_right
  -- the two halves
  obtain ⟨b, hb, hb0⟩ := exists_half hB hSc hSB fun x => by
    obtain ⟨U, hU, hx, c, hc, h0, -, hcB⟩ := h x
    exact ⟨U, hU, hx, c, hc, h0, hcB⟩
  obtain ⟨a, ha, ha0⟩ := exists_half hA hSc hSA fun x => by
    obtain ⟨U, hU, hx, c, hc, h0, hcA, -⟩ := h x
    obtain ⟨σ, hσ⟩ := Brown.exists_flip U
    refine ⟨U, hU, hx, c ∘ ⇑σ, hc.comp σ.isOpenEmbedding, fun p hp => ?_, fun p => ?_⟩
    · have k : ((σ p).2 : ℝ) = 0 := by rw [(hσ p).2, hp, neg_zero]
      exact (h0 (σ p) k).trans (congrArg (fun u : U => ((u : S) : Y)) (hσ p).1)
    · have k : ((σ p).2 : ℝ) ≤ 0 ↔ 0 ≤ (p.2 : ℝ) := by
        rw [(hσ p).2]
        exact neg_nonpos
      exact (hcA (σ p)).trans k
  exact glue_halves hA hB hAB hS ha ha0 hb hb0

/-- If `S` is a sphere of dimension `n` in a sphere of dimension `n + 1`, with collars on both sides at all its
points, then the two sides of `S` are discs. -/
theorem exists_discs {n : ℕ} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hS : A ∩ B = S)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (f : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (h : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding c ∧
      (∀ p, (p.2 : ℝ) = 0 → c p = (p.1 : S)) ∧ (∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) ∧
        ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ)) :
    (∃ g : A ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ x : A, (x : Y) ∈ B ↔ ‖(g x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1) ∧
    ∃ g : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ x : B, (x : Y) ∈ A ↔ ‖(g x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  obtain ⟨c, hc, h0, hcA, hcB⟩ := exists_bicollar hA hB hAB hS h
  let k := e.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have iA : ∀ x, x ∈ A ↔ f x ∈ f.symm ⁻¹' A := fun x => by
    rw [mem_preimage, f.symm_apply_apply]
  have iB : ∀ x, x ∈ B ↔ f x ∈ f.symm ⁻¹' B := fun x => by
    rw [mem_preimage, f.symm_apply_apply]
  have jA : ∀ p, (⇑f ∘ c ∘ ⇑k) p ∈ f.symm ⁻¹' A ↔ (p.2 : ℝ) ≤ 0 := fun p => (iA (c (k p))).symm.trans (hcA (k p))
  have jB : ∀ p, (⇑f ∘ c ∘ ⇑k) p ∈ f.symm ⁻¹' B ↔ 0 ≤ (p.2 : ℝ) := fun p => (iB (c (k p))).symm.trans (hcB (k p))
  have hu : f.symm ⁻¹' A ∪ f.symm ⁻¹' B = univ := by rw [← preimage_union, hAB, preimage_univ]
  have hi : f.symm ⁻¹' A ∩ f.symm ⁻¹' B = (⇑f ∘ c ∘ ⇑k) '' {p | (p.2 : ℝ) = 0} := by
    ext y
    constructor
    · intro hy
      have hs : f.symm y ∈ S := by
        rw [← hS]
        exact ⟨hy.1, hy.2⟩
      have k1 : k (e ⟨_, hs⟩, ⟨0, hz⟩) = ((⟨_, hs⟩, ⟨0, hz⟩) : S × Ioo (-1 : ℝ) 1) :=
        Prod.ext (e.symm_apply_apply _) rfl
      refine ⟨(e ⟨_, hs⟩, ⟨0, hz⟩), (show (0 : ℝ) = 0 from rfl), ?_⟩
      exact (congrArg (⇑f) ((congrArg c k1).trans (h0 (⟨_, hs⟩, ⟨0, hz⟩) rfl))).trans (f.apply_symm_apply y)
    · rintro ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℝ) = 0 := hp
      exact ⟨(jA p).2 hp'.le, (jB p).2 hp'.ge⟩
  obtain ⟨⟨g₁, h₁⟩, g₂, h₂⟩ := Brown.schoenflies (hA.preimage f.symm.continuous) (hB.preimage f.symm.continuous) hu
    (⇑f ∘ c ∘ ⇑k) (f.isOpenEmbedding.comp (hc.comp k.isOpenEmbedding)) hi jA jB
  let φ : A ≃ₜ (f.symm ⁻¹' A) := f.subtype iA
  let ψ : B ≃ₜ (f.symm ⁻¹' B) := f.subtype iB
  exact ⟨⟨φ.trans g₁, fun x => (iB x).trans (h₁ (φ x))⟩, ⟨ψ.trans g₂, fun x => (iA x).trans (h₂ (ψ x))⟩⟩

end Collars

/-! ### Small spheres are links -/

/-- In a cone over the compact space `L` the spheres around the apex are homeomorphic to `L`. -/
theorem exists_sphere_homeo {Y L : Type*} [MetricSpace Y] [MetricSpace L] [CompactSpace L] {z : Y} {R r : ℝ}
    {dir : Y → L} (h : IsConeAt sphLaw z R dir) (h0 : 0 < r) (hR : r < R) (h2 : r < Real.pi / 2) :
    Nonempty (sphere z r ≃ₜ L) := by
  have law : IsLaw sphLaw (Real.pi / 2) := isLaw_sphLaw le_rfl
  have hp : ∀ ξ, ∃ y, dist z y = r ∧ dir y = ξ := fun ξ => h.point ξ r h0 hR
  choose g hg using hp
  have hd : ∀ x : sphere z r, dist z (x : Y) = r := fun x => by
    rw [dist_comm]
    exact x.2
  have hgd : ∀ ξ y, dist z y = r → dist (g ξ) y = sphLaw r r (dist ξ (dir y)) := fun ξ y hy => by
    rw [h.dist_eq (g ξ) y (by rw [(hg ξ).1]; exact hR) (by rw [hy]; exact hR), (hg ξ).1, (hg ξ).2, hy]
  let e : L ≃ sphere z r :=
    { toFun := fun ξ => ⟨g ξ, by rw [mem_sphere, dist_comm]; exact (hg ξ).1⟩
      invFun := fun x => dir x
      left_inv := fun ξ => (hg ξ).2
      right_inv := fun x => by
        refine Subtype.ext (dist_eq_zero.1 ?_)
        show dist (g (dir x)) (x : Y) = 0
        rw [hgd _ _ (hd x), dist_self]
        exact law.diag r h0.le h2 }
  have he : Continuous e := by
    refine continuous_iff_continuousAt.2 fun ξ => tendsto_iff_dist_tendsto_zero.2 ?_
    have k1 : Continuous fun η => sphLaw r r (dist η ξ) :=
      (law.cont r r h0.le h2 h0.le h2).comp (continuous_id.dist continuous_const)
    have k2 : ∀ η, sphLaw r r (dist η ξ) = dist (e η) (e ξ) := fun η => by
      show _ = dist (g η) (g ξ)
      rw [hgd η (g ξ) (hg ξ).1, (hg ξ).2]
    have k3 : sphLaw r r (dist ξ ξ) = 0 := by
      rw [dist_self]
      exact law.diag r h0.le h2
    have k4 : Filter.Tendsto (fun η => sphLaw r r (dist η ξ)) (𝓝 ξ) (𝓝 (sphLaw r r (dist ξ ξ))) := k1.tendsto ξ
    rw [k3] at k4
    exact k4.congr k2
  exact ⟨(Continuous.homeoOfEquivCompactToT2 he).symm⟩

/-! ### The theorem -/

/-- A set with exactly one point is a disc of dimension 0, and has no boundary. -/
theorem exists_point {Y : Type*} [TopologicalSpace Y] {T : Set Y} {t : Y} (ht : ∀ x, x ∈ T ↔ x = t) {P : Y → Prop}
    (hP : ¬P t) : ∃ f : T ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1,
      ∀ x : T, P x ↔ ‖(f x : EuclideanSpace ℝ (Fin 0))‖ = 1 := by
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun v => PiLp.ext fun i => i.elim0
  refine ⟨{ toFun := fun _ => ⟨0, mem_closedBall_self zero_le_one⟩
            invFun := fun _ => ⟨t, (ht t).2 rfl⟩
            left_inv := fun x => Subtype.ext ((ht x).1 x.2).symm
            right_inv := fun v => Subtype.ext (h0 v).symm
            continuous_toFun := continuous_const
            continuous_invFun := continuous_const }, fun x => ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [(ht x).1 x.2] at k
    exact absurd k hP
  · have k' : ‖(0 : EuclideanSpace ℝ (Fin 0))‖ = 1 := k
    rw [norm_zero] at k'
    exact absurd k' zero_ne_one

/-- In dimension 0 all balls of radius less than `π / 2`, and their complements, are points. -/
theorem ballsAreDiscs_zero : BallsAreDiscs 0 := by
  intro Y _ _ _ hc _ o
  obtain ⟨a, b, hab, hy⟩ := hc
  obtain ⟨o', h1, h2⟩ : ∃ o' : Y, dist o' o = Real.pi ∧ ∀ y, y = o ∨ y = o' := by
    rcases hy o with h | h
    · refine ⟨b, ?_, fun y => ?_⟩
      · rw [h, dist_comm]
        exact hab
      · rw [h]
        exact hy y
    · refine ⟨a, ?_, fun y => ?_⟩
      · rw [h]
        exact hab
      · rw [h]
        exact (hy y).symm
  refine ⟨∅, finite_empty, fun θ h3 h4 _ => ⟨?_, ?_⟩⟩
  · refine exists_point (t := o) (P := fun x => dist x o = θ) (fun x => ⟨fun k => ?_, fun k => ?_⟩) ?_
    · have k' : dist x o ≤ θ := k
      refine (h2 x).resolve_right fun hx => ?_
      rw [hx, h1] at k'
      linarith [Real.pi_pos]
    · show dist x o ≤ θ
      rw [k, dist_self]
      exact h3.le
    · intro k
      have k' : dist o o = θ := k
      rw [dist_self] at k'
      exact h3.ne k'
  · refine exists_point (t := o') (P := fun x => dist x o = θ) (fun x => ⟨fun k => ?_, fun k => ?_⟩) ?_
    · have k' : θ ≤ dist x o := k
      refine (h2 x).resolve_left fun hx => ?_
      rw [hx, dist_self] at k'
      exact not_le.2 h3 k'
    · show θ ≤ dist x o
      rw [k, h1]
      linarith [Real.pi_pos]
    · intro k
      have k' : dist o' o = θ := k
      rw [h1] at k'
      linarith [Real.pi_pos]

/-- The step from dimension `n` to dimension `n + 1`. -/
theorem ballsAreDiscs_succ {n : ℕ} (hstep : StepOfSpheres (n + 1)) : BallsAreDiscs (n + 1) := by
  intro Y _ _ hY hc hf o
  obtain ⟨f⟩ := hf
  obtain ⟨C, hC, hC'⟩ := hstep sphLaw Y (Or.inr ⟨rfl, hY⟩) hc o
  obtain ⟨L, hL, R, dir, hcomp, -, -, ⟨e⟩, hcone⟩ := hc o
  have hE : ((fun z => dist z o) '' (C ∩ closedBall o (Real.pi / 2))).Finite :=
    (hC (Real.pi / 2) fun _ => le_rfl).image _
  refine ⟨_, hE, fun θ h0 h1 hθ => ?_⟩
  have hreg : ∀ ρ, ρ ≤ Real.pi / 2 → ρ ∉ (fun z => dist z o) '' (C ∩ closedBall o (Real.pi / 2)) →
      ∀ z ∈ C, dist z o ≠ ρ := fun ρ h h' z hz hzρ => by
    refine h' ⟨z, ⟨hz, ?_⟩, hzρ⟩
    rw [mem_closedBall, hzρ]
    exact h
  -- a small regular radius
  obtain ⟨r, hr, hrE⟩ := ((Ioo_infinite (lt_min h0 hcone.pos)).sdiff hE).nonempty
  have hrθ : r < θ := hr.2.trans_le (min_le_left _ _)
  have hrR : r < R := hr.2.trans_le (min_le_right _ _)
  have hr2 : r < Real.pi / 2 := hrθ.trans h1
  obtain ⟨j⟩ := exists_sphere_homeo hcone hr.1 hrR hr2
  obtain ⟨s, -⟩ := (hC' r hr.1 (fun _ => hr2) (hreg r hr2.le hrE)).2 θ hrθ (fun _ => h1) (hreg θ h1.le hθ) 1 one_pos
  have hflat := (hC' θ h0 (fun _ => h1) (hreg θ h1.le hθ)).1
  -- the two sides
  have hd : Continuous fun x : Y => dist x o := continuous_id.dist continuous_const
  have hA : IsClosed {x : Y | dist x o ≤ θ} := isClosed_le hd continuous_const
  have hB : IsClosed {x : Y | θ ≤ dist x o} := isClosed_le continuous_const hd
  have hAB : {x : Y | dist x o ≤ θ} ∪ {x : Y | θ ≤ dist x o} = univ :=
    eq_univ_of_forall fun x => le_total (dist x o) θ
  have hS : {x : Y | dist x o ≤ θ} ∩ {x : Y | θ ≤ dist x o} = sphere o θ :=
    Set.ext fun x => ⟨fun k => mem_sphere.2 (le_antisymm k.1 k.2),
      fun k => ⟨(mem_sphere.1 k).le, (mem_sphere.1 k).ge⟩⟩
  obtain ⟨⟨g₁, k₁⟩, g₂, k₂⟩ := exists_discs hA hB hAB hS ((s.trans j).trans e) f hflat
  exact ⟨⟨g₁, fun x => ⟨fun k => (k₁ x).1 k.ge, fun k => le_antisymm x.2 ((k₁ x).2 k)⟩⟩,
    ⟨g₂, fun x => ⟨fun k => (k₂ x).1 k.le, fun k => le_antisymm ((k₂ x).2 k) x.2⟩⟩⟩

/-- `StepOfSpheres m` gives `BallsAreDiscs m`, for `m = 0` without the hypothesis. -/
theorem discsOfSteps : DiscsOfSteps := by
  intro m hm
  cases m with
  | zero => exact ballsAreDiscs_zero
  | succ n => exact ballsAreDiscs_succ (hm (Nat.le_add_left 1 n))

end SmoothCAT

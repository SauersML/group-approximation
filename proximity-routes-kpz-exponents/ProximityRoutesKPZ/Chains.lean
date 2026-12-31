/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Campbell

/-!
# No infinite descending chains, and routes exist

Almost surely a Poisson process has no infinite sequence of different points with strictly
decreasing steps. Then the relative neighbourhood graph, hence every network covered, is connected,
also after finitely many points are added, and a shortest route exists.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set Filter Relation
open scoped Nat ENNReal Topology

namespace ProximityRoutesKPZ

universe u

/-- There is no infinite sequence of different points of `V` with strictly decreasing steps. -/
def NoChain (V : Set ℂ) : Prop :=
  ¬ ∃ x : ℕ → ℂ, Function.Injective x ∧ (∀ n, x n ∈ V) ∧ StrictAnti fun n => dist (x n) (x (n + 1))

/-- Adding finitely many points creates no infinite chain. -/
lemma NoChain.union_finite {V F : Set ℂ} (h : NoChain V) (hF : F.Finite) : NoChain (V ∪ F) := by
  rintro ⟨x, hinj, hmem, hanti⟩
  have hfin : (x ⁻¹' F).Finite := hF.preimage hinj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine h ⟨fun n => x (n + (N + 1)), fun a b hab => ?_, fun n => ?_, fun a b hab => ?_⟩
  · exact Nat.add_right_cancel (hinj hab)
  · rcases hmem (n + (N + 1)) with h' | h'
    · exact h'
    · have := hN h'
      omega
  · have := hanti (show a + (N + 1) < b + (N + 1) by omega)
    simpa only [Nat.add_right_comm] using this

/-- **Without infinite descending chains the relative neighbourhood graph is connected.** -/
theorem rng_reachable_of_noChain {V : Set ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hN : NoChain V) {u v : ℂ} (hu : u ∈ V) (hv : v ∈ V) :
    ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ rngAdj V a b) u v := by
  classical
  set R := fun a b => a ∈ V ∧ b ∈ V ∧ rngAdj V a b with hR
  by_contra hcon
  -- A pair of points which are not joined gives a shorter such pair with a common point.
  set Bad := {q : ℂ × ℂ // q.1 ∈ V ∧ q.2 ∈ V ∧ ¬ ReflTransGen R q.1 q.2} with hBad
  set len : Bad → ℝ := fun q => dist q.1.1 q.1.2 with hlen
  set Has : Bad → ℂ → Prop := fun q z => z = q.1.1 ∨ z = q.1.2 with hHas
  have hstep : ∀ q : Bad, ∃ q' : Bad, len q' < len q ∧ ∃ z, Has q z ∧ Has q' z := by
    rintro ⟨⟨a, b⟩, ha, hb, hab⟩
    have hne : a ≠ b := fun h => hab (h ▸ ReflTransGen.refl)
    have hadj : ¬ rngAdj V a b := fun h => hab (ReflTransGen.single ⟨ha, hb, h⟩)
    have : ¬ Disjoint (ball a (dist a b) ∩ ball b (dist a b)) V := fun h => hadj ⟨hne, h⟩
    obtain ⟨p, ⟨hp1, hp2⟩, hpV⟩ := not_disjoint_iff.1 this
    rw [mem_ball] at hp1 hp2
    by_cases h1 : ReflTransGen R a p
    · have h2 : ¬ ReflTransGen R p b := fun h2 => hab (h1.trans h2)
      exact ⟨⟨(p, b), hpV, hb, h2⟩, hp2, b, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨⟨(a, p), ha, hpV, h1⟩, by simpa [len, dist_comm] using hp1, a, Or.inl rfl,
        Or.inl rfl⟩
  choose next hnext hshare using hstep
  set e : ℕ → Bad := fun n => next^[n] ⟨(u, v), hu, hv, hcon⟩ with he
  have hsucc : ∀ n, e (n + 1) = next (e n) := fun n => Function.iterate_succ_apply' next n _
  have hanti : StrictAnti fun n => len (e n) :=
    strictAnti_nat_of_succ_lt fun n => by rw [hsucc]; exact hnext _
  have hsh : ∀ n, ∃ z, Has (e n) z ∧ Has (e (n + 1)) z := fun n => by
    rw [hsucc]; exact hshare _
  -- Every point lies in only finitely many of the pairs.
  have hinj : Function.Injective e := fun a b hab =>
    hanti.injective (congrArg len hab)
  have hfin : ∀ z, {n | Has (e n) z}.Finite := by
    intro z
    set d := len (e 0) with hd
    set W := V ∩ closedBall 0 (‖z‖ + d) with hW
    have hWfin : W.Finite := hV _
    have hsub : {n | Has (e n) z} ⊆ (fun n => (e n).1) ⁻¹' (W ×ˢ W) := by
      intro n hn
      have hle : len (e n) ≤ d := hanti.antitone (Nat.zero_le n)
      have hz : z ∈ V := by
        rcases hn with rfl | rfl
        · exact (e n).2.1
        · exact (e n).2.2.1
      have near : ∀ w ∈ V, dist z w ≤ d → w ∈ W := by
        intro w hw hdist
        refine ⟨hw, mem_closedBall_zero_iff.2 ?_⟩
        have : ‖w‖ ≤ ‖z‖ + dist z w := by
          rw [dist_comm, dist_eq_norm]
          exact norm_le_norm_add_norm_sub' w z
        linarith
      have h0 : 0 ≤ d := dist_nonneg.trans hle
      rcases hn with h | h
      · refine ⟨near _ (e n).2.1 ?_, near _ (e n).2.2.1 ?_⟩
        · rw [h, dist_self]; exact h0
        · rw [h]; exact hle
      · refine ⟨near _ (e n).2.1 ?_, near _ (e n).2.2.1 ?_⟩
        · rw [h, dist_comm]; exact hle
        · rw [h, dist_self]; exact h0
    refine (Set.Finite.preimage ?_ (hWfin.prod hWfin)).subset hsub
    exact fun a _ b _ hab => hinj (Subtype.ext hab)
  -- The last pair which has a common point with the `n`-th one.
  set Meets : ℕ → ℕ → Prop := fun n m => ∃ z, Has (e n) z ∧ Has (e m) z with hMeets
  have hMfin : ∀ n, {m | Meets n m}.Finite := by
    intro n
    refine ((hfin (e n).1.1).union (hfin (e n).1.2)).subset fun m hm => ?_
    obtain ⟨z, h1, h2⟩ := hm
    rcases h1 with rfl | rfl
    · exact Or.inl h2
    · exact Or.inr h2
  have hex : ∀ n, ∃ m, Meets n m ∧ ∀ j, Meets n j → j ≤ m := by
    intro n
    obtain ⟨m, hm, hmax⟩ := (hMfin n).exists_maximalFor id _ ⟨n + 1, hsh n⟩
    refine ⟨m, hm, fun j hj => ?_⟩
    rcases le_total j m with h | h
    · exact h
    · exact hmax hj h
  choose L hL hLmax using hex
  have hLgt : ∀ n, n < L n := fun n => hLmax n (n + 1) (hsh n)
  set i : ℕ → ℕ := fun k => L^[k] 0 with hi
  have hisucc : ∀ k, i (k + 1) = L (i k) := fun k => Function.iterate_succ_apply' L k 0
  have himono : StrictMono i := strictMono_nat_of_lt_succ fun k => by rw [hisucc]; exact hLgt _
  have hz : ∀ k, ∃ z, Has (e (i k)) z ∧ Has (e (i (k + 1))) z := fun k => by
    rw [hisucc]; exact hL _
  choose z hz1 hz2 using hz
  have hzV : ∀ k, z k ∈ V := by
    intro k
    rcases hz1 k with h | h <;> rw [h]
    · exact (e (i k)).2.1
    · exact (e (i k)).2.2.1
  have hzne : ∀ k l, k < l → z k ≠ z l := by
    intro k l hkl heq
    have hm : Meets (i k) (i (l + 1)) := ⟨z k, hz1 k, heq ▸ hz2 l⟩
    have h1 := hLmax _ _ hm
    rw [← hisucc] at h1
    exact absurd (himono (show k + 1 < l + 1 by omega)) (not_lt.2 h1)
  have hzinj : Function.Injective z := by
    intro k l h
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact (hzne k l hkl h).elim
    · exact hkl
    · exact (hzne l k hkl h.symm).elim
  have hdist : ∀ k, dist (z k) (z (k + 1)) = len (e (i (k + 1))) := by
    intro k
    have hne : z k ≠ z (k + 1) := hzne k (k + 1) (Nat.lt_succ_self k)
    rcases hz2 k with h1 | h1 <;> rcases hz1 (k + 1) with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
    · exact (hne (h1.trans h2.symm)).elim
  refine hN ⟨z, hzinj, hzV, fun a b hab => ?_⟩
  simp only [hdist]
  exact hanti (himono (Nat.succ_lt_succ hab))

/-- The steps of a tuple. -/
noncomputable def steps {n : ℕ} (f : Fin (n + 1) → ℂ) : Fin n → ℂ := fun i => f i.succ - f i.castSucc

lemma steps_cons {n : ℕ} (x : ℂ) (g : Fin (n + 1) → ℂ) :
    steps (Fin.cons x g : Fin (n + 2) → ℂ) = Fin.cons (g 0 - x) (steps g) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [steps]
  | succ i => simp [steps, ← Fin.succ_castSucc]

/-- Passing to the first point and the steps keeps the volume. -/
lemma measurePreserving_steps (n : ℕ) :
    MeasurePreserving (fun f : Fin (n + 1) → ℂ => (f 0, steps f)) volume volume := by
  have hsplit : ∀ m : ℕ, MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0) volume volume :=
    fun m => volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0
  induction n with
  | zero =>
    have e : (fun f : Fin 1 → ℂ => (f 0, steps f))
        = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℂ) 0 := by
      funext f
      exact Prod.ext rfl (Subsingleton.elim _ _)
    rw [e]
    exact hsplit 0
  | succ n ih =>
    have h1 : MeasurePreserving (Prod.map (id : ℂ → ℂ) fun g : Fin (n + 1) → ℂ => (g 0, steps g))
        volume volume := (MeasurePreserving.id volume).prod ih
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ)
        (γ := Fin n → ℂ)).symm volume volume :=
      (volume_preserving_prodAssoc (α₁ := ℂ) (β₁ := ℂ) (γ₁ := Fin n → ℂ)).symm _
    have h3 : MeasurePreserving (Prod.map (fun z : ℂ × ℂ => (z.1, z.2 - z.1))
        (id : (Fin n → ℂ) → Fin n → ℂ)) volume volume :=
      (measurePreserving_prod_sub (volume : Measure ℂ) volume).prod (MeasurePreserving.id volume)
    have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ))
        volume volume := volume_preserving_prodAssoc
    have h5 : MeasurePreserving (Prod.map (id : ℂ → ℂ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm) volume volume :=
      (MeasurePreserving.id volume).prod ((hsplit n).symm _)
    have h := h5.comp (h4.comp (h3.comp (h2.comp (h1.comp (hsplit (n + 1))))))
    have e : (fun f : Fin (n + 2) → ℂ => (f 0, steps f))
        = Prod.map (id : ℂ → ℂ) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm
          ∘ MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ)
          ∘ Prod.map (fun z : ℂ × ℂ => (z.1, z.2 - z.1)) (id : (Fin n → ℂ) → Fin n → ℂ)
          ∘ (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ)).symm
          ∘ Prod.map (id : ℂ → ℂ) (fun g : Fin (n + 1) → ℂ => (g 0, steps g))
          ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℂ) 0 := by
      funext f
      obtain ⟨x, g, rfl⟩ : ∃ x g, f = Fin.cons x g := ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
      have ha : ∀ (m : ℕ) (f : Fin (m + 1) → ℂ),
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0 f = (f 0, Fin.tail f) := by
        intro m f
        change (f 0, Fin.removeNth 0 f) = _
        rw [Fin.removeNth_zero]
      have hb : ∀ (m : ℕ) (y : ℂ) (k : Fin m → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm (y, k)
            = Fin.cons y k := by
        intro m y k
        change Fin.insertNth (α := fun _ => ℂ) 0 y k = _
        rw [Fin.insertNth_zero']
      rw [steps_cons]
      simp only [Function.comp_apply, Prod.map_apply, id_eq, ha, Fin.cons_zero, Fin.tail_cons]
      exact Prod.ext rfl (hb n _ _).symm
    rw [e]
    exact h

/-- Steps shorter than `s` with strictly decreasing lengths. -/
noncomputable def descSteps (n : ℕ) (s : ℝ) : Set (Fin n → ℂ) :=
  {y | (∀ i, ‖y i‖ < s) ∧ StrictAnti fun i => ‖y i‖}

lemma measurableSet_descSteps (n : ℕ) (s : ℝ) : MeasurableSet (descSteps n s) := by
  have e : descSteps n s = (⋂ i, {y : Fin n → ℂ | ‖y i‖ < s})
      ∩ ⋂ i, ⋂ j, ⋂ _ : i < j, {y : Fin n → ℂ | ‖y j‖ < ‖y i‖} := by
    ext y
    simp only [descSteps, mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [e]
  have hm : ∀ i : Fin n, Measurable fun y : Fin n → ℂ => ‖y i‖ :=
    fun i => (measurable_pi_apply i).norm
  exact (MeasurableSet.iInter fun i => measurableSet_lt (hm i) measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hm j) (hm i))

/-- The decreasing order costs a factor `n!`. -/
lemma factorial_mul_volume_descSteps (n : ℕ) (s : ℝ) :
    (n ! : ℝ≥0∞) * volume (descSteps n s) ≤ volume (ball (0 : ℂ) s) ^ n := by
  set D : Equiv.Perm (Fin n) → Set (Fin n → ℂ) := fun σ => {y | y ∘ σ ∈ descSteps n s} with hD
  have hvol : ∀ σ, volume (D σ) = volume (descSteps n s) := by
    intro σ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℂ) σ.symm
    have e : D σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℂ) σ.symm) ⁻¹' descSteps n s := by
      ext y
      have : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℂ) σ.symm) y = y ∘ σ := by
        funext i
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℂ) σ.symm y (σ i)
        simpa using this
      simp only [hD, mem_setOf_eq, mem_preimage, this]
    rw [e]
    exact hmp.measure_preimage (measurableSet_descSteps n s).nullMeasurableSet
  have hm : ∀ σ, MeasurableSet (D σ) := fun σ =>
    measurableSet_descSteps n s |>.preimage
      (Measurable.of_eval fun i => measurable_pi_apply (σ i))
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro σ τ hne
    refine Set.disjoint_left.2 fun y hσ hτ => hne ?_
    have key : StrictMono (σ.symm ∘ τ) := by
      intro a b hab
      have h1 : ‖y (τ b)‖ < ‖y (τ a)‖ := hτ.2 hab
      rcases lt_trichotomy (σ.symm (τ a)) (σ.symm (τ b)) with h | h | h
      · exact h
      · rw [σ.symm.injective h] at h1
        exact (lt_irrefl _ h1).elim
      · have h2 := hσ.2 h
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
        exact (lt_asymm h1 h2).elim
    have hid : σ.symm ∘ τ = id := by
      have hsurj : Function.Surjective (σ.symm ∘ τ) := σ.symm.surjective.comp τ.surjective
      exact congrArg DFunLike.coe
        (Subsingleton.elim (key.orderIsoOfSurjective _ hsurj) (OrderIso.refl (Fin n)))
    refine Equiv.ext fun a => ?_
    have := congrArg σ (congrFun hid a)
    simpa using this.symm
  have hU : (⋃ σ, D σ) ⊆ Set.univ.pi fun _ : Fin n => ball (0 : ℂ) s := by
    refine iUnion_subset fun σ y hy i _ => mem_ball_zero_iff.2 ?_
    simpa using hy.1 (σ.symm i)
  have h := measure_mono (μ := volume) hU
  rw [measure_iUnion hdisj hm, volume_pi_pi] at h
  simp only [hvol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Finset.prod_const] at h
  exact h

/-- Chains of `n` steps which start in the disc of radius `R`. -/
noncomputable def chainSet (n : ℕ) (R s : ℝ) : Set (Fin (n + 1) → ℂ) :=
  (fun f => (f 0, steps f)) ⁻¹' (closedBall (0 : ℂ) R ×ˢ descSteps n s)

lemma measurableSet_chainSet (n : ℕ) (R s : ℝ) : MeasurableSet (chainSet n R s) :=
  (measurableSet_closedBall.prod (measurableSet_descSteps n s)).preimage
    (measurePreserving_steps n).measurable

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

/-- **Almost surely there is no infinite descending chain.** -/
theorem IsPoissonProcess.ae_noChain (h : IsPoissonProcess P ω) : ∀ᵐ a ∂P, NoChain (ω a) := by
  have key : ∀ R s : ℕ, ∀ᵐ a ∂P, ∀ x : ℕ → ℂ, Function.Injective x → (∀ n, x n ∈ ω a) →
      (StrictAnti fun n => dist (x n) (x (n + 1))) → ‖x 0‖ ≤ R → dist (x 0) (x 1) < s → False := by
    intro R s
    set Bad : Set Ω := {a | ∀ n, (tuples (ω a) (n + 1) ∩ chainSet n R s).Nonempty} with hBad
    have hb : P Bad = 0 := by
      set c := volume (closedBall (0 : ℂ) R) with hc
      set d := volume (ball (0 : ℂ) s) with hd
      have hcfin : c ≠ ∞ := isBounded_closedBall.measure_lt_top.ne
      have hdfin : d ≠ ∞ := isBounded_ball.measure_lt_top.ne
      have hle : ∀ n : ℕ, P Bad ≤ c * ENNReal.ofReal (d.toReal ^ n / (n)!) := by
        intro n
        have h1 : P Bad ≤ volume (chainSet n R s) :=
          (measure_mono (show Bad ⊆ {a | (tuples (ω a) (n + 1) ∩ chainSet n R s).Nonempty}
            from fun a ha => ha n)).trans
            (h.measure_exists_tuple_le (measurableSet_chainSet n R s))
        have h2 : volume (chainSet n R s) = c * volume (descSteps n s) := by
          rw [chainSet, (measurePreserving_steps n).measure_preimage
            (measurableSet_closedBall.prod (measurableSet_descSteps n s)).nullMeasurableSet,
            Measure.volume_eq_prod, Measure.prod_prod]
        have h3 : volume (descSteps n s) ≤ ENNReal.ofReal (d.toReal ^ n / (n)!) := by
          have hf : (0 : ℝ) < (n)! := by positivity
          rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hdfin, ENNReal.ofReal_natCast]
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.factorial_ne_zero n)))
            (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
          exact factorial_mul_volume_descSteps n s
        exact h1.trans (h2.le.trans (mul_le_mul_right h3 c))
      have hlim : Tendsto (fun n : ℕ => c * ENNReal.ofReal (d.toReal ^ n / (n)!)) atTop (𝓝 0) := by
        have h0 := ENNReal.tendsto_ofReal
          (FloorSemiring.tendsto_pow_div_factorial_atTop d.toReal)
        rw [ENNReal.ofReal_zero] at h0
        have := ENNReal.Tendsto.const_mul h0 (Or.inr hcfin)
        rwa [mul_zero] at this
      exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hb] with a ha x hinj hmem hanti h0 h1
    refine ha fun n => ⟨fun i => x i, ⟨hinj.comp Fin.val_injective, fun i => hmem _⟩, ?_⟩
    have hstep : ∀ i : Fin n, ‖steps (fun j : Fin (n + 1) => x j) i‖ = dist (x i) (x (i + 1)) := by
      intro i
      rw [dist_comm, dist_eq_norm]
      rfl
    refine ⟨mem_closedBall_zero_iff.2 h0, fun i => ?_, fun i j hij => ?_⟩
    · rw [hstep]
      exact (hanti.antitone (Nat.zero_le _)).trans_lt h1
    · simp only [hstep]
      exact hanti hij
  have : ∀ᵐ a ∂P, ∀ R s : ℕ, ∀ x : ℕ → ℂ, Function.Injective x → (∀ n, x n ∈ ω a) →
      (StrictAnti fun n => dist (x n) (x (n + 1))) → ‖x 0‖ ≤ R → dist (x 0) (x 1) < s → False :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun s => key R s
  filter_upwards [this] with a ha
  rintro ⟨x, hinj, hmem, hanti⟩
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x 0‖
  obtain ⟨s, hs⟩ := exists_nat_gt (dist (x 0) (x 1))
  exact ha R s x hinj hmem hanti hR hs

/-- **Almost surely every network covered is connected**, also with finitely many added points, and
then a shortest route exists from any finite set of starts. -/
theorem IsPoissonProcess.ae_exists_shortest (h : IsPoissonProcess P ω)
    {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) :
    ∀ᵐ a ∂P, ∀ F : Set ℂ, F.Finite → ∀ s t : Set ℂ, s.Finite → s ⊆ ω a ∪ F → t ⊆ ω a ∪ F →
      s.Nonempty → t.Nonempty →
      ∃ l, Connects E (ω a ∪ F) s t l ∧ pathLength l = routeDist E (ω a ∪ F) s t := by
  filter_upwards [h.ae_noChain] with a ha F hF s t hs hsV htV ⟨x, hx⟩ ⟨y, hy⟩
  have hfin : ∀ R : ℝ, ((ω a ∪ F) ∩ closedBall 0 R).Finite := by
    intro R
    rw [union_inter_distrib_right]
    exact (h.locallyFinite a R).union (hF.inter_of_left _)
  refine exists_shortest hfin hs ?_
  have hr := rng_reachable_of_noChain hfin (ha.union_finite hF) (hsV hx) (htV hy)
  obtain ⟨l, hl⟩ := exists_route_of_reflTransGen (E := E) (hsV hx)
    (ReflTransGen.mono (fun _ _ q => ⟨q.1, q.2.1, hE.of_rngAdj q.2.2⟩) _ _ hr)
  obtain ⟨x', hx', hxh⟩ := hl.head
  obtain ⟨y', hy', hyl⟩ := hl.last
  rw [mem_singleton_iff] at hx' hy'
  exact ⟨l, hl.mem, hl.chain, ⟨x, hx, hx' ▸ hxh⟩, ⟨y, hy, hy' ▸ hyl⟩⟩

end ProximityRoutesKPZ

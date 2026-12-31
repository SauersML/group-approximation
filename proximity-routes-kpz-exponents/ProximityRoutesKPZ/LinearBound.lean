/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Assembly
public import ProximityRoutesKPZ.Peierls
public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Planarity
public import ProximityRoutesKPZ.Void

/-!
# Routes are at most linear, with exponential tails (Theorem 1 of Part 1)

For a Poisson process of rate `1` there are constants with
`P (D (y, z) > K (|y - z| + t)) ≤ B exp (-c t)` for all `y`, `z` and `t ≥ 1`, where `D` is the route
length between the points nearest to `y` and to `z`, in any of the networks.
-/

@[expose] public section

set_option autoImplicit false

open Set Relation Metric MeasureTheory ProbabilityTheory Filter
open ProximityRoutesKPZ.Grid
open scoped ENNReal Nat Topology

namespace ProximityRoutesKPZ
namespace Linear

/-! ### Grown sets -/

lemma grown_of_chain {k : ℕ} {root : ℤ × ℤ} (l : List (ℤ × ℤ)) (hc : l.IsChain (Near k))
    (hh : l.head? = some root) : Grown k root l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => simp at hh
  | append_singleton l a ih =>
    rcases eq_or_ne l [] with rfl | hl
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact Grown.base
    have hh' : l.head? = some root := by
      cases l with
      | nil => exact (hl rfl).elim
      | cons b l => simpa using hh
    have ih' := ih hc.left_of_append hh'
    have e : (l ++ [a]).toFinset = insert a l.toFinset := by
      ext x
      simp [or_comm]
    rw [e]
    by_cases ha : a ∈ l.toFinset
    · rwa [Finset.insert_eq_of_mem ha]
    refine ih'.add (u := l.getLast hl) (List.mem_toFinset.2 (List.getLast_mem hl)) ha ?_
    exact (List.isChain_append.1 hc).2.2 _ (List.getLast?_eq_some_getLast hl) _ rfl

lemma grown_extend {k : ℕ} {root : ℤ × ℤ} {S : Finset (ℤ × ℤ)} (hS : Grown k root S)
    (hne : S.Nonempty) (hk : 0 < k) {n : ℕ} (hn : S.card ≤ n) :
    ∃ W, S ⊆ W ∧ Grown k root W ∧ W.card = n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨S, subset_rfl, hS, rfl⟩
  | succ n _ ih =>
    obtain ⟨W, hSW, hW, hc⟩ := ih
    obtain ⟨u, hu, hmax⟩ := W.exists_max_image (fun c => c.1) (hne.mono hSW)
    set w : ℤ × ℤ := (u.1 + 1, u.2) with hw
    have hwW : w ∉ W := fun h => by
      have := hmax w h
      simp only [hw] at this
      omega
    refine ⟨insert w W, hSW.trans (Finset.subset_insert _ _), hW.add hu hwW ?_, ?_⟩
    · have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
      exact ⟨by simpa [hw] using hk', by simp [hw]⟩
    · rw [Finset.card_insert_of_notMem hwW, hc]

lemma grown_cluster {k : ℕ} {root : ℤ × ℤ} {S : Finset (ℤ × ℤ)} (hS : Grown k root S)
    {B : Set (ℤ × ℤ)} {C : Finset (ℤ × ℤ)} (hC : ∀ q, q ∈ C ↔ Cluster k S B q) :
    Grown k root C := by
  classical
  have hSC : S ⊆ C := fun q hq => (hC q).2 (Cluster.base hq)
  set F := C.powerset.filter fun T => S ⊆ T ∧ Grown k root T with hF
  have hSF : S ∈ F := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSC, subset_rfl, hS⟩
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image Finset.card ⟨S, hSF⟩
  obtain ⟨hTC, hST, hTg⟩ := Finset.mem_filter.1 hT
  rw [Finset.mem_powerset] at hTC
  have : C ⊆ T := by
    intro q hq
    have key : ∀ q, Cluster k S B q → q ∈ T := by
      intro q hq
      induction hq with
      | base h => exact hST h
      | @step u w hu hwB huw ih =>
        by_contra hwT
        have hwC : w ∈ C := (hC w).2 (hu.step hwB huw)
        have : insert w T ∈ F := Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.insert_subset hwC hTC),
            hST.trans (Finset.subset_insert _ _), hTg.add ih hwT huw⟩
        have := hmax _ this
        rw [Finset.card_insert_of_notMem hwT] at this
        omega
    exact key q ((hC q).1 hq)
  rwa [(Finset.Subset.antisymm this hTC : C = T)]

/-! ### Small squares -/

lemma square_eq (s : ℝ) (hs : 0 < s) (i : ℤ × ℤ) :
    {p | idx s p = i} = Complex.measurableEquivRealProd ⁻¹'
      (Ico (s * i.1) (s * (i.1 + 1)) ×ˢ Ico (s * i.2) (s * (i.2 + 1))) := by
  have key : ∀ (x : ℝ) (k : ℤ), ⌊x / s⌋ = k ↔ x ∈ Ico (s * k) (s * (k + 1)) := by
    intro x k
    rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs, mem_Ico, mul_comm s, mul_comm s]
  ext p
  change idx s p = i ↔ p.re ∈ _ ∧ p.im ∈ _
  rw [← key, ← key, idx, Prod.ext_iff]

lemma measurableSet_square {s : ℝ} (hs : 0 < s) (i : ℤ × ℤ) : MeasurableSet {p | idx s p = i} := by
  rw [square_eq s hs]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

lemma volume_square {s : ℝ} (hs : 0 < s) (i : ℤ × ℤ) :
    volume {p | idx s p = i} = ENNReal.ofReal (s ^ 2) := by
  rw [square_eq s hs, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ENNReal.ofReal_pow hs.le, sq]
  congr 2 <;> ring

lemma isBounded_square {s : ℝ} (hs : 0 < s) (i : ℤ × ℤ) :
    Bornology.IsBounded {p | idx s p = i} := by
  rcases Set.eq_empty_or_nonempty {p | idx s p = i} with h | ⟨w, hw⟩
  · rw [h]
    exact Bornology.isBounded_empty
  refine (isBounded_iff_subset_closedBall w).2 ⟨3 / 2 * ((0 + 1) * s), fun p hp => ?_⟩
  have h : Near 0 (idx s p) (idx s w) := by
    rw [show idx s p = i from hp, show idx s w = i from hw]
    exact near_refl _ _
  have := (dist_lt_of_near hs h).le
  exact mem_closedBall.2 (by simpa using this)

/-- The places whose big square is near `q`. -/
def around5 (m : ℕ) (q : ℤ × ℤ) : Set ℂ := {p | Near 5 q (big m p)}

lemma isBounded_blocks {m : ℕ} (hm : 0 < m) (j : ℕ) (T : Finset (ℤ × ℤ)) :
    Bornology.IsBounded {p | ∃ c ∈ T, Near j c (big m p)} := by
  have e : {p | ∃ c ∈ T, Near j c (big m p)} = ⋃ c ∈ T, {p | Near j c (big m p)} := by
    ext p
    simp
  rw [e, Bornology.isBounded_biUnion_finset]
  intro c _
  exact (isBounded_iff_subset_closedBall (ctr m c)).2
    ⟨_, fun p hp => mem_closedBall.2 (dist_ctr_le hm hp)⟩

lemma measurableSet_big {m : ℕ} (hm : 0 < m) (b : ℤ × ℤ) : MeasurableSet {p | big m p = b} :=
  measurableSet_square (side_pos hm) b

lemma measurableSet_blocks {m : ℕ} (hm : 0 < m) (j : ℕ) (T : Finset (ℤ × ℤ)) :
    MeasurableSet {p | ∃ c ∈ T, Near j c (big m p)} := by
  have e : {p | ∃ c ∈ T, Near j c (big m p)} = ⋃ b ∈ around T j, {p | big m p = b} := by
    ext p
    simp only [mem_iUnion, mem_setOf_eq, exists_prop, exists_eq_right', mem_around, Nb]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun b _ => measurableSet_big hm b

/-! ### Events decided by a region -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- What the points in `U` tell. -/
@[implicit_reducible]
noncomputable def seen (ω : Ω → Set ℂ) (U : Set ℂ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun a (A : Inside U) => (ω a ∩ A.1).ncard) inferInstance

lemma seen_mono {U V : Set ℂ} (h : U ⊆ V) : seen ω U ≤ seen ω V := by
  have : Measurable[seen ω V] fun a (A : Inside U) => (ω a ∩ A.1).ncard := by
    refine @Measurable.of_eval _ _ _ (seen ω V) _ _ fun A => ?_
    exact (measurable_pi_apply (⟨A.1, A.2.1, A.2.2.1, A.2.2.2.trans h⟩ : Inside V)).comp
      (comap_measurable fun a (A : Inside V) => (ω a ∩ A.1).ncard)
  exact this.comap_le

lemma seen_le (h : IsPoissonProcess P ω) (U : Set ℂ) : seen ω U ≤ ‹MeasurableSpace Ω› :=
  (Measurable.of_eval fun A : Inside U => h.measurable_count _ A.2.1 A.2.2.1).comap_le

lemma seen_exists (h : IsPoissonProcess P ω) {U A : Set ℂ} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hAU : A ⊆ U) :
    MeasurableSet[seen ω U] {a | ∃ v ∈ ω a, v ∈ A} := by
  have e : {a | ∃ v ∈ ω a, v ∈ A} = {a | 1 ≤ (ω a ∩ A).ncard} := by
    ext a
    exact ((ncard_pos (h.finite_inter a hAb)).trans Iff.rfl).symm
  have hm : Measurable[seen ω U] fun a => (ω a ∩ A).ncard :=
    (measurable_pi_apply (⟨A, hA, hAb, hAU⟩ : Inside U)).comp
      (comap_measurable fun a (A : Inside U) => (ω a ∩ A.1).ncard)
  rw [e]
  exact hm (measurableSet_Ici (a := 1))

/-- An open condition on tuples of points of `U` is decided by the points in `U`. -/
lemma seen_tuples (h : IsPoissonProcess P ω) {U : Set ℂ} {k : ℕ} {B : Set (Fin k → ℂ)}
    (hB : IsOpen B) (hBU : ∀ x ∈ B, ∀ i, x i ∈ U) :
    MeasurableSet[seen ω U] {a | ∃ x ∈ tuples (ω a) k, x ∈ B} := by
  classical
  set d := TopologicalSpace.denseSeq ℂ with hd
  set Q : (Fin k → ℕ) × ℕ → Fin k → Set ℂ := fun p i => ball (d (p.1 i)) (1 / (p.2 + 1)) with hQ
  set I : Set ((Fin k → ℕ) × ℕ) := {p | (univ.pi (Q p)) ⊆ B ∧
    Pairwise (Function.onFun Disjoint (Q p))} with hI
  have e : {a | ∃ x ∈ tuples (ω a) k, x ∈ B} = ⋃ p ∈ I, ⋂ i, {a | ∃ v ∈ ω a, v ∈ Q p i} := by
    ext a
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
    constructor
    · rintro ⟨x, hx, hxB⟩
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ball x ε ⊆ B := by
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hB x hxB
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        exact (ball_subset_ball hε.2.le).trans hsub
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ε ≤ dist (x i) (x j) := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => (h hij).elim
        have hpos : 0 < dist (x i) (x j) := dist_pos.2 fun e => hij (hx.1 e)
        filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε _
        linarith [hε.2]
      obtain ⟨ε, ⟨hε1, hε2⟩, hε0 : 0 < ε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε0)
      have hr : (0 : ℝ) < 1 / (n + 1) := by positivity
      have : ∀ i, ∃ c, dist (x i) (d c) < 1 / (n + 1) := fun i =>
        (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt (x i) hr
      choose c hc using this
      have hsub : ∀ i, Q (c, n) i ⊆ ball (x i) ε := by
        intro i z hz
        have hz' : dist z (d (c i)) < 1 / (n + 1) := hz
        have := dist_triangle z (d (c i)) (x i)
        rw [dist_comm (d (c i)) (x i)] at this
        have := hc i
        exact mem_ball.2 (by linarith)
      refine ⟨(c, n), ⟨fun z hz => hε1 ?_, fun i j hij => ?_⟩, fun i => ⟨x i, hx.2 i, hc i⟩⟩
      · rw [ball_pi x hε0]
        exact fun i hi => hsub i (hz i hi)
      · exact (ball_disjoint_ball (by linarith [hε2 i j hij])).mono (hsub i) (hsub j)
    · rintro ⟨p, ⟨hpB, hpd⟩, hpts⟩
      choose x hxω hxQ using hpts
      refine ⟨x, ⟨fun i j hij => ?_, hxω⟩, hpB fun i _ => hxQ i⟩
      by_contra hne
      exact Set.disjoint_left.1 (hpd hne) (hxQ i) (hij ▸ hxQ j)
  rw [e]
  refine @MeasurableSet.biUnion _ _ (seen ω U) _ _ I.to_countable fun p hp => ?_
  refine @MeasurableSet.iInter _ _ (seen ω U) _ _ fun i => ?_
  refine seen_exists h measurableSet_ball isBounded_ball fun z hz => ?_
  have hmem : Function.update (fun j => d (p.1 j)) i z ∈ B := by
    refine hp.1 fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact mem_ball_self (by positivity)
  have := hBU _ hmem i
  rwa [Function.update_self] at this

lemma isOpen_chains (m : ℕ) (q : ℤ × ℤ) : IsOpen (chains m q) := by
  have hstep : ∀ i : Fin (len m),
      Continuous fun x : Fin (len m + 1) → ℂ => ‖steps x i‖ := fun i =>
    ((continuous_apply i.succ).sub (continuous_apply i.castSucc)).norm
  have e : chains m q = {x | dist (x 0) (ctr m q) < 5 * side m} ∩
      (⋂ i, {x | ‖steps x i‖ < 3 * m}) ∩
      ⋂ i, ⋂ j, ⋂ _ : i < j, {x | ‖steps x j‖ < ‖steps x i‖} := by
    ext x
    simp only [chains, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
    exact Iff.rfl
  rw [e]
  refine (IsOpen.inter (isOpen_lt ((continuous_apply 0).dist continuous_const) continuous_const)
    (isOpen_iInter_of_finite fun i => isOpen_lt (hstep i) continuous_const)).inter ?_
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (hstep j) (hstep i)

lemma chains_near {m : ℕ} (hm : 0 < m) {q : ℤ × ℤ} {x : Fin (len m + 1) → ℂ}
    (hx : x ∈ chains m q) (i : Fin (len m + 1)) : Near 5 q (big m (x i)) := by
  have key : ∀ (n : ℕ) (hn : n < len m + 1), dist (x ⟨n, hn⟩) (x 0) ≤ n * (3 * m) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 : dist (x ⟨n + 1, hn⟩) (x ⟨n, by omega⟩) ≤ 3 * m := by
        rw [dist_eq_norm]
        exact (hx.2.1 ⟨n, by omega⟩).le
      have h3 := dist_triangle (x ⟨n + 1, hn⟩) (x ⟨n, by omega⟩) (x 0)
      push_cast
      linarith
  refine near_big_of_dist_ctr hm ?_
  have h1 := key i.1 i.2
  have h2 : (i.1 : ℝ) * (3 * m) ≤ len m * (3 * m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 i.2) (by positivity)
  have h3 : (len m : ℝ) * (3 * m) = side m / 2 := by rw [mul_comm]; exact len_mul m
  have h4 := dist_triangle (x i) (x 0) (ctr m q)
  have h5 := hx.1
  have h6 := side_pos hm
  simp only [Fin.eta] at h1
  linarith

/-- A square is bad when it is not good. -/
def bad (ω : Ω → Set ℂ) (m : ℕ) (q : ℤ × ℤ) : Set Ω := {a | ¬ Good m (ω a) q}

lemma bad_eq (m : ℕ) (q : ℤ × ℤ) : bad ω m q =
    (⋃ i ∈ {i : ℤ × ℤ | Near 4 q (up m i)}, {a | ∃ v ∈ ω a, v ∈ {p | idx m p = i}}ᶜ) ∪
      {a | ∃ x ∈ tuples (ω a) (len m + 1), x ∈ chains m q} := by
  ext a
  simp only [bad, mem_setOf_eq, mem_union, mem_iUnion, mem_compl_iff, exists_prop]
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_exists, not_exists] at hc
    refine h ⟨fun i hi => ?_, fun x hx hxc => hc.2 x ⟨hx, hxc⟩⟩
    by_contra hv
    exact hc.1 i ⟨hi, fun ⟨v, hv1, hv2⟩ => hv ⟨v, hv1, hv2⟩⟩
  · rintro (⟨i, hi, hv⟩ | ⟨x, hx, hxc⟩) hg
    · obtain ⟨v, hv1, hv2⟩ := hg.full i hi
      exact hv ⟨v, hv1, hv2⟩
    · exact hg.noChain x hx hxc

lemma seen_bad (h : IsPoissonProcess P ω) {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    MeasurableSet[seen ω (around5 m q)] (bad ω m q) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [bad_eq]
  refine @MeasurableSet.union _ (seen ω (around5 m q)) _ _ ?_
    (seen_tuples h (isOpen_chains m q) fun x hx i => chains_near hm hx i)
  refine @MeasurableSet.biUnion _ _ (seen ω (around5 m q)) _ _ (to_countable _) fun i hi => ?_
  refine (seen_exists h (measurableSet_square hm0 i) (isBounded_square hm0 i)
    fun p hp => ?_).compl
  change Near 5 q (big m p)
  rw [big_eq_up hm, show idx m p = i from hp]
  exact ⟨le_trans hi.1 (by norm_num), le_trans hi.2 (by norm_num)⟩

/-- Squares far from each other are bad independently. -/
lemma measure_bad_far [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {m : ℕ} (hm : 0 < m)
    {p : ℝ≥0∞} (hp : ∀ q, P (bad ω m q) ≤ p) (T : Finset (ℤ × ℤ))
    (hT : (T : Set (ℤ × ℤ)).Pairwise fun a b => ¬ Near 10 a b) :
    P (⋂ q ∈ T, bad ω m q) ≤ p ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hT
    set U := around5 m q with hU
    have h1 : MeasurableSet[seen ω U] (bad ω m q) := seen_bad h hm q
    have h2 : MeasurableSet[seen ω Uᶜ] (⋂ b ∈ T, bad ω m b) := by
      refine @Finset.measurableSet_biInter _ _ (seen ω Uᶜ) _ T fun b hb => ?_
      refine seen_mono (U := around5 m b) (V := Uᶜ)
        (show around5 m b ⊆ Uᶜ from fun z hz hzq => ?_) _ (seen_bad h hm b)
      have hne : q ≠ b := fun e => hq (e ▸ hb)
      refine (hT.2 b hb hne).1 ?_
      have a1 := abs_le.1 hzq.1
      have a2 := abs_le.1 hzq.2
      have b1 := abs_le.1 hz.1
      have b2 := abs_le.1 hz.2
      constructor <;> rw [abs_le] <;> push_cast at * <;> omega
    obtain ⟨S1, hS1, e1⟩ := MeasurableSpace.measurableSet_comap.1 h1
    obtain ⟨S2, hS2, e2⟩ := MeasurableSpace.measurableSet_comap.1 h2
    have key := (indepFun_iff_measure_inter_preimage_eq_mul.1 (h.indepFun_counts U)) S1 S2 hS1 hS2
    rw [e1, e2] at key
    rw [Finset.set_biInter_insert, key, Finset.card_insert_of_notMem hq, pow_succ']
    exact mul_le_mul' (hp q) (ih hT.1)

/-! ### A square is rarely bad -/

/-- The bound for the probability that a square is bad. -/
noncomputable def badBound (m : ℕ) : ℝ :=
  ((9 * ratio m) ^ 2 : ℕ) * Real.exp (-(m : ℝ) ^ 2) +
    (5 * side m) ^ 2 * Real.pi * (((3 * m) ^ 2 * Real.pi) ^ len m / (len m)!)

lemma badBound_nonneg (m : ℕ) : 0 ≤ badBound m := by
  unfold badBound
  positivity

lemma measure_bad_le [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {m : ℕ} (hm : 0 < m)
    (q : ℤ × ℤ) : P (bad ω m q) ≤ ENNReal.ofReal (badBound m) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (0 : ℤ) < (ratio m : ℤ) := by
    have : 0 < ratio m := by unfold ratio; positivity
    exact_mod_cast this
  set M : ℤ := (ratio m : ℤ) with hM
  set J : ℤ → Finset ℤ := fun a => Finset.Ico (M * (a - 4)) (M * (a + 5)) with hJ
  have hJc : ∀ a, (J a).card = 9 * ratio m := by
    intro a
    have e : M * (a + 5) - M * (a - 4) = ((9 * ratio m : ℕ) : ℤ) := by
      rw [hM]
      push_cast
      ring
    rw [hJ]
    dsimp only
    rw [Int.card_Ico, e, Int.toNat_natCast]
  have hsub : bad ω m q ⊆ (⋃ i ∈ J q.1 ×ˢ J q.2, {a | (ω a ∩ {p | idx m p = i}).ncard = 0}) ∪
      {a | (tuples (ω a) (len m + 1) ∩ chains m q).Nonempty} := by
    rw [bad_eq]
    refine union_subset_union ?_ fun a ha => ha
    refine iUnion₂_subset fun i hi a ha => ?_
    refine mem_iUnion₂.2 ⟨i, ?_, ?_⟩
    · have key : ∀ a b : ℤ, |a - b / M| ≤ ((4 : ℕ) : ℤ) → b ∈ J a := by
        intro a b hab
        rw [abs_le] at hab
        push_cast at hab
        refine Finset.mem_Ico.2 ⟨?_, ?_⟩
        · rw [mul_comm]
          exact (Int.le_ediv_iff_mul_le hr).1 (by omega)
        · rw [mul_comm]
          exact (Int.ediv_lt_iff_lt_mul hr).1 (by omega)
      exact Finset.mem_product.2 ⟨key _ _ hi.1, key _ _ hi.2⟩
    · have : ω a ∩ {p | idx m p = i} = ∅ :=
        eq_empty_of_forall_notMem fun v hv => ha ⟨v, hv.1, hv.2⟩
      simp [this]
  have h1 : ∀ i : ℤ × ℤ, P {a | (ω a ∩ {p | idx m p = i}).ncard = 0}
      = ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)) := by
    intro i
    rw [h.void (measurableSet_square hm0 i) (isBounded_square hm0 i), volume_square hm0,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have h2 : P {a | (tuples (ω a) (len m + 1) ∩ chains m q).Nonempty}
      ≤ ENNReal.ofReal ((5 * side m) ^ 2 * Real.pi *
          (((3 * m) ^ 2 * Real.pi) ^ len m / (len m)!)) := by
    refine (h.measure_exists_tuple_le (isOpen_chains m q).measurableSet).trans ?_
    set c : Fin (len m + 1) → ℂ := fun _ => -ctr m q with hc
    have hsub : chains m q ⊆ (fun x => x + c) ⁻¹' chainSet (len m) (5 * side m) (3 * m) := by
      intro x hx
      have hst : steps (x + c) = steps x := by
        funext i
        simp only [steps, hc, Pi.add_apply, add_sub_add_right_eq_sub]
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · have := hx.1.le
        rw [dist_eq_norm] at this
        simpa [hc, ← sub_eq_add_neg] using this
      · change steps (x + c) ∈ descSteps (len m) (3 * m)
        rw [hst]
        exact hx.2
    refine (measure_mono hsub).trans ?_
    rw [measure_preimage_add_right, chainSet,
      (measurePreserving_steps (len m)).measure_preimage
        (measurableSet_closedBall.prod (measurableSet_descSteps _ _)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    have hL := side_pos hm
    have hpi : ((NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have hball : volume (closedBall (0 : ℂ) (5 * side m))
        = ENNReal.ofReal ((5 * side m) ^ 2 * Real.pi) := by
      rw [Complex.volume_closedBall, hpi, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    have hsmall : volume (ball (0 : ℂ) (3 * m)) = ENNReal.ofReal ((3 * m) ^ 2 * Real.pi) := by
      rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    have hdesc : volume (descSteps (len m) (3 * m))
        ≤ ENNReal.ofReal (((3 * m) ^ 2 * Real.pi) ^ len m / (len m)!) := by
      have hf : (0 : ℝ) < (len m)! := by positivity
      rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_pow (by positivity), ← hsmall,
        ENNReal.ofReal_natCast]
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.factorial_ne_zero _)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
      exact factorial_mul_volume_descSteps _ _
    rw [hball, ENNReal.ofReal_mul (p := (5 * side m) ^ 2 * Real.pi) (by positivity)]
    exact mul_le_mul_right hdesc _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold badBound
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((measure_biUnion_finset_le _ _).trans ?_) h2
  simp only [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_product, hJc]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact le_of_eq (by rw [sq (9 * ratio m)])

/-- `x ^ n / n ! ≤ (e x / n) ^ n`. -/
lemma pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n ! ≤ (Real.exp 1 * x / n) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
  have e : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [e, div_le_iff₀ (by positivity)] at h
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h (pow_nonneg hx n)
  linarith

lemma exists_badBound_lt {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ badBound m ≤ ε := by
  set ρ : ℝ := 9 * Real.pi * Real.exp 1 / 100 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.exp_one_lt_d9
    have h3 := mul_le_mul h1.le h2.le (Real.exp_pos 1).le (by norm_num : (0 : ℝ) ≤ 3.15)
    rw [hρ, div_lt_one (by norm_num)]
    nlinarith
  have hsq : Tendsto (fun m : ℕ => m ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have t1 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.2 (by norm_num))).comp hsq
  have t2 := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (pow_nonneg hρ0 100)
    (pow_lt_one₀ hρ0 hρ1 (by norm_num))).comp hsq
  have t := (t1.const_mul (5400 ^ 2 : ℝ)).add (t2.const_mul (3000 ^ 2 * Real.pi))
  rw [mul_zero, mul_zero, add_zero] at t
  obtain ⟨m, hm, hm0⟩ := ((t.eventually (eventually_le_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨m, hm0, le_trans ?_ hm⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  simp only [Function.comp_apply, Nat.cast_pow]
  unfold badBound
  refine add_le_add (le_of_eq ?_) ?_
  · have e : Real.exp (-(m : ℝ) ^ 2) = Real.exp (-1) ^ (m ^ 2) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [e]
    simp only [ratio]
    push_cast
    ring
  · have hk : ((len m : ℕ) : ℝ) = 100 * (m : ℝ) ^ 2 := by
      simp only [len]
      push_cast
      ring
    have hstep := pow_div_factorial_le (x := (3 * m) ^ 2 * Real.pi) (by positivity) (len m)
    have er : Real.exp 1 * ((3 * m) ^ 2 * Real.pi) / (len m : ℕ) = ρ := by
      rw [hk, hρ]
      field_simp
      ring
    rw [er] at hstep
    have ep : ρ ^ len m = (ρ ^ 100) ^ (m ^ 2) := by rw [← pow_mul]; rfl
    rw [ep] at hstep
    have e5 : (5 * side m) ^ 2 * Real.pi = 3000 ^ 2 * Real.pi * ((m : ℝ) ^ 2) ^ 3 := by
      unfold side
      ring
    rw [e5, mul_assoc (3000 ^ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity))
      (by positivity)

/-! ### Tails -/

/-- A region of area `v` holds at least `j` points with probability at most `v ^ j / j !`. -/
lemma measure_many_le [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {A : Set ℂ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) (j : ℕ) :
    (j ! : ℝ≥0∞) * P {a | j ≤ (ω a ∩ A).ncard} ≤ volume A ^ j := by
  classical
  set B : Set (Fin j → ℂ) := univ.pi fun _ => A with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => hA
  obtain ⟨hm, hv⟩ := h.campbell (k := j) hBm
  have hsub : {a | j ≤ (ω a ∩ A).ncard}
      ⊆ {a | (j ! : ℝ≥0∞) ≤ Measure.count (tuples (ω a) j ∩ B)} := by
    intro a ha
    have hfin := h.finite_inter a hAb
    have hcard : Fintype.card (Fin j) ≤ hfin.toFinset.card := by
      rw [Fintype.card_fin, ← ncard_eq_toFinset_card _ hfin]
      exact ha
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin j) ≤ Fintype.card hfin.toFinset by
        rwa [Fintype.card_coe])
    set f : Equiv.Perm (Fin j) → (Fin j → ℂ) := fun σ i => (g (σ i)).1 with hf
    have hinj : Function.Injective f := by
      intro σ τ e
      exact Equiv.ext fun i => g.injective (Subtype.ext (congrFun e i))
    have himg : ((Finset.univ.image f : Finset (Fin j → ℂ)) : Set (Fin j → ℂ))
        ⊆ tuples (ω a) j ∩ B := by
      intro x hx
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hmem : ∀ i, (g (σ i)).1 ∈ ω a ∩ A := fun i => hfin.mem_toFinset.1 (g (σ i)).2
      refine ⟨⟨fun i k e => σ.injective (g.injective (Subtype.ext e)), fun i => (hmem i).1⟩,
        fun i _ => (hmem i).2⟩
    have := measure_mono (μ := Measure.count) himg
    rw [Measure.count_apply_finset, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] at this
    exact this
  refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
  refine (mul_meas_ge_le_lintegral (μ := P) hm _).trans ?_
  rw [hv, hB, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Almost surely different pairs of points have different distances. -/
lemma ae_generalDist [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) :
    ∀ᵐ a ∂P, GeneralDist (ω a) := by
  set B3 : Set (Fin 3 → ℂ) := {f | dist (f 0) (f 1) = dist (f 0) (f 2)} with hB3
  set B4 : Set (Fin 4 → ℂ) := {f | dist (f 0) (f 1) = dist (f 2) (f 3)} with hB4
  have m3 : MeasurableSet B3 := measurableSet_eq_fun
    ((measurable_pi_apply 0).dist (measurable_pi_apply 1))
    ((measurable_pi_apply 0).dist (measurable_pi_apply 2))
  have m4 : MeasurableSet B4 := measurableSet_eq_fun
    ((measurable_pi_apply 0).dist (measurable_pi_apply 1))
    ((measurable_pi_apply 2).dist (measurable_pi_apply 3))
  have v3 : volume B3 = 0 := by
    refine volume_eq_zero_of_sections m3 (ae_of_all _ fun g => ?_)
    refine measure_mono_null (t := sphere (g 0) (dist (g 0) (g 1))) (fun d hd => ?_)
      (Measure.addHaar_sphere volume _ _)
    have h' : dist (g 0) (g 1) = dist (g 0) d := hd
    exact mem_sphere'.2 h'.symm
  have v4 : volume B4 = 0 := by
    refine volume_eq_zero_of_sections m4 (ae_of_all _ fun g => ?_)
    refine measure_mono_null (t := sphere (g 2) (dist (g 0) (g 1))) (fun d hd => ?_)
      (Measure.addHaar_sphere volume _ _)
    have h' : dist (g 0) (g 1) = dist (g 2) d := hd
    exact mem_sphere'.2 h'.symm
  filter_upwards [h.ae_tuples_notMem m3 v3, h.ae_tuples_notMem m4 v4] with a h3 h4
  intro x hx y hy z hz w hw hxy hzw e
  have three : ∀ p q r : ℂ, p ∈ ω a → q ∈ ω a → r ∈ ω a → p ≠ q → p ≠ r → q ≠ r →
      dist p q ≠ dist p r := by
    intro p q r hp hq hr hpq hpr hqr e'
    refine h3 ![p, q, r] ⟨?_, ?_⟩ e'
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i
      fin_cases i <;> assumption
  by_cases hxz : x = z
  · subst hxz
    by_cases hyw : y = w
    · exact Or.inl ⟨rfl, hyw⟩
    · exact (three x y w hx hy hw hxy hzw hyw e).elim
  by_cases hxw : x = w
  · subst hxw
    by_cases hyz : y = z
    · exact Or.inr ⟨rfl, hyz⟩
    · rw [dist_comm z x] at e
      exact (three x y z hx hy hz hxy (Ne.symm hzw) hyz e).elim
  by_cases hyz : y = z
  · subst hyz
    rw [dist_comm x y] at e
    exact (three y x w hy hx hw hxy.symm hzw hxw e).elim
  by_cases hyw : y = w
  · subst hyw
    rw [dist_comm x y, dist_comm z y] at e
    exact (three y x z hy hx hz hxy.symm (Ne.symm hzw) hxz e).elim
  refine (h4 ![x, y, z, w] ⟨?_, ?_⟩ e).elim
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> assumption

/-! ### The theorem -/

/-- **Theorem 1.** Between the points nearest to `y` and `z` there is a route of length at most
linear in the distance, except with exponentially small probability. -/
theorem exists_linear_route : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (y z : ℂ) (t : ℝ), 1 ≤ t →
        P {a | ¬ ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l ∧
            pathLength l ≤ K * (dist y z + t)}
          ≤ ENNReal.ofReal (B * Real.exp (-c * t)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 11 ^ 3528 := ⟨_, rfl⟩
  have hA0 : (0 : ℝ) < A := by
    have : 0 < A := hA ▸ pow_pos (by norm_num) _
    exact_mod_cast this
  obtain ⟨m, hm, hbad⟩ := exists_badBound_lt (ε := 1 / (2 * A)) (by positivity)
  have hL := side_pos hm
  set M0 : ℕ := ⌈6 * 1681 * side m ^ 2⌉₊ + 30 with hM0
  set K1 : ℝ := lenConst m with hK1
  have hK10 : 0 < K1 := by
    rw [hK1]
    unfold lenConst
    positivity
  refine ⟨K1 * (1 + M0) * 882 * 5, 2, Real.log 2, by positivity, two_pos,
    Real.log_pos (by norm_num), ?_⟩
  intro Ω _ P _ ω h E hE y z t ht
  -- the squares between `y` and `z`
  set N : ℕ := ⌈dist y z / side m⌉₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set γ : ℕ → ℂ := fun i => AffineMap.lineMap y z ((i : ℝ) / N) with hγ
  set l := (List.range (N + 1)).map fun i => big m (γ i) with hl
  set S := l.toFinset with hS
  have hg0 : γ 0 = y := by simp [hγ]
  have hgN : γ N = z := by simp only [hγ, div_self hN0.ne', AffineMap.lineMap_apply_one]
  have hyS : big m y ∈ S := by
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by rw [hg0]⟩)
  have hzS : big m z ∈ S := by
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨N, List.mem_range.2 (by omega), by rw [hgN]⟩)
  have hlc : l.IsChain (Near 5) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    simp only [hl, List.getElem_map, List.getElem_range]
    refine near_idx hL ?_
    have hstep : dist (γ i) (γ (i + 1)) = 1 / N * dist y z := by
      rw [hγ]
      simp only [dist_lineMap_lineMap, Real.dist_eq]
      rw [← sub_div, abs_div, abs_of_pos hN0]
      push_cast
      rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
    rw [hstep, one_div_mul_eq_div, div_le_iff₀ hN0]
    have h1 := Nat.le_ceil (dist y z / side m)
    rw [div_le_iff₀ hL] at h1
    have h2 : (⌈dist y z / side m⌉₊ : ℝ) ≤ N := by
      rw [hN]
      push_cast
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hL.le
    have h4 : (0 : ℝ) ≤ side m * N := by positivity
    push_cast
    linarith
  have hlh : l.head? = some (big m y) := by
    rw [hl, List.range_succ_eq_map, List.map_cons, List.head?_cons, hg0]
  have hSg : Grown 5 (big m y) S := grown_of_chain l hlc hlh
  have hScard : (S.card : ℝ) ≤ dist y z + 3 := by
    have h1 : S.card ≤ N + 1 := (List.toFinset_card_le l).trans (by simp [hl])
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ dist y z / side m from div_nonneg dist_nonneg hL.le)
    have h3 : dist y z / side m ≤ dist y z := by
      refine div_le_self dist_nonneg ?_
      have h6 := six_le_side hm
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h4 : (S.card : ℝ) ≤ N + 1 := by exact_mod_cast h1
    have h5 : (N : ℝ) = ⌈dist y z / side m⌉₊ + 1 := by rw [hN]; push_cast; ring
    linarith
  set T : ℕ := ⌈t⌉₊ with hT
  set s : ℕ := S.card + T with hs
  set n : ℕ := 882 * s with hn
  have hSn : S.card ≤ n := by omega
  -- the cluster is rarely large
  set E1 : Set Ω := {a | (n : ℕ∞) ≤ {q | Cluster 5 S {q | a ∈ bad ω m q} q}.encard} with hE1
  have hp : ∀ q, P (bad ω m q) ≤ ENNReal.ofReal (1 / (2 * A)) := fun q =>
    (measure_bad_le h hm q).trans (ENNReal.ofReal_le_ofReal hbad)
  have h11 : ∀ k : ℕ, ((2 : ℝ≥0∞) * (5 : ℕ) + 1) ^ (4 * (882 * k)) = (A : ℝ≥0∞) ^ k := by
    intro k
    have e : ((2 : ℝ≥0∞) * (5 : ℕ) + 1) = ((11 : ℕ) : ℝ≥0∞) := by norm_num
    rw [e, hA, Nat.cast_pow, ← pow_mul]
    congr 1
    ring
  have hP1 : P E1 ≤ ENNReal.ofReal ((1 / 2) ^ s) := by
    have hp1 : ENNReal.ofReal (1 / (2 * A)) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ A := by
        have : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast this
      linarith
    refine (measure_le_cluster (P := P) (k := 5) (r := 10) hSg (bad ω m) _ hp1
      (fun T hT => measure_bad_far h hm hp T hT) hSn).trans ?_
    have hexp : s ≤ (n - S.card) / (2 * 10 + 1) ^ 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    refine (mul_le_mul_right (pow_le_pow_of_le_one zero_le hp1 hexp) _).trans (le_of_eq ?_)
    rw [hn, h11, ← mul_pow, ← ENNReal.ofReal_natCast A, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_pow (by positivity)]
    congr 2
    field_simp
  -- few points near the cluster
  obtain ⟨F, hF, hmem, hFcard⟩ := exists_finset_grown 5 n (big m y)
  set U : Finset (ℤ × ℤ) → Set ℂ := fun W => {p | ∃ c ∈ W, Near 20 c (big m p)} with hU
  set j : ℕ := M0 * n with hj
  set E2 : Set Ω := ⋃ W ∈ F, {a | j ≤ (ω a ∩ U W).ncard} with hE2
  have hn0 : 0 < n := by
    have : 0 < T := Nat.ceil_pos.2 (by linarith)
    omega
  have hP2 : P E2 ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
    have hterm : ∀ W ∈ F, P {a | j ≤ (ω a ∩ U W).ncard} ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
      intro W hW
      set μ : ℝ := n * 1681 * side m ^ 2 with hμ
      have hvol : volume (U W) ≤ ENNReal.ofReal μ := by
        have hsub : U W ⊆ ⋃ β ∈ around W 20, {p | big m p = β} := by
          rintro p ⟨c, hc, hcp⟩
          exact mem_iUnion₂.2 ⟨big m p, mem_around.2 ⟨c, hc, hcp⟩, rfl⟩
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => volume_block hm β).trans ?_
        have hc : (around W 20).card ≤ n * 1681 := by
          have h := card_around (C := W) 20
          rwa [hFcard W hW] at h
        have e : ENNReal.ofReal μ = ((n * 1681 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (side m) ^ 2 := by
          rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_natCast (n * 1681),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hμ]
          push_cast
          ring_nf
        rw [e, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hc) _
      have hmany := measure_many_le h (measurableSet_blocks hm 20 W) (isBounded_blocks hm 20 W) j
      have hreal : μ ^ j / j ! ≤ (1 / 2) ^ j := by
        refine (pow_div_factorial_le (by positivity) j).trans
          (pow_le_pow_left₀ (by positivity) ?_ j)
        have hj0 : (0 : ℝ) < (j : ℕ) := by
          have : 0 < j := Nat.mul_pos (by omega) hn0
          exact_mod_cast this
        rw [div_le_iff₀ hj0]
        have h1 : 6 * 1681 * side m ^ 2 ≤ (M0 : ℝ) := by
          refine (Nat.le_ceil _).trans ?_
          rw [hM0]
          push_cast
          linarith
        have h2 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ μ by positivity)
        have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
        have ej : ((j : ℕ) : ℝ) = M0 * n := by rw [hj]; push_cast; ring
        rw [ej]
        rw [hμ] at h3 ⊢
        linarith
      have hf : (0 : ℝ) < j ! := by positivity
      have hfac : (j ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have h5 : (j ! : ℝ≥0∞) * P {a | j ≤ (ω a ∩ U W).ncard}
          ≤ (j ! : ℝ≥0∞) * ENNReal.ofReal ((1 / 2) ^ j) := by
        refine hmany.trans ((pow_le_pow_left₀ zero_le hvol j).trans ?_)
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast (j !),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hf, mul_comm] at hreal
        exact hreal
      exact (ENNReal.mul_le_mul_iff_right hfac (ENNReal.natCast_ne_top _)).1 h5
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    have hcount : (F.card : ℝ) * (1 / 2) ^ j ≤ (1 / 2) ^ n := by
      have h1 : (F.card : ℝ) ≤ (2 ^ 14) ^ n := by
        have h2 : F.card ≤ (2 ^ 14) ^ n := by
          refine hF.trans ?_
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by norm_num) n
        exact_mod_cast h2
      have h3 : ((1 : ℝ) / 2) ^ j ≤ ((1 / 2) ^ 15) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.mul_le_mul_right n (by omega))
      refine (mul_le_mul h1 h3 (by positivity) (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) n
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcount
  -- outside the two events the route is short
  have hgood : ∀ᵐ a ∂P, (¬ ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l ∧
      pathLength l ≤ K1 * (1 + M0) * 882 * 5 * (dist y z + t)) → a ∈ E1 ∪ E2 := by
    filter_upwards [ae_generalDist h, h.ae_nonempty] with a hd hne hlt
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hsmall : {q | Cluster 5 S {q | a ∈ bad ω m q} q}.encard < (n : ℕ∞) := not_le.1 h1
    have hfin : {q | Cluster 5 S {q | a ∈ bad ω m q} q}.Finite :=
      finite_of_encard_le_coe hsmall.le
    set C := hfin.toFinset with hC
    have hCmem : ∀ q, q ∈ C ↔ Cluster 5 S {q | a ∈ bad ω m q} q := fun q => hfin.mem_toFinset
    have hCn : C.card ≤ n := by
      have h' := hsmall.le
      rw [hfin.encard_eq_coe_toFinset_card] at h'
      exact_mod_cast h'
    have hCg : Grown 5 (big m y) C := grown_cluster hSg hCmem
    have hSC : S ⊆ C := fun q hq => (hCmem q).2 (Cluster.base hq)
    have hset : Setting m (ω a) C :=
      { pos := hm
        locFin := h.locallyFinite a
        dists := hd
        closed := fun c hc q hcq hq => (hCmem q).2 (((hCmem c).1 hc).step hq hcq)
        conn := ⟨_, hCg⟩ }
    obtain ⟨k, hkV, hkc, ⟨u, hu, hkh⟩, ⟨v, hv, hkg⟩, hlen⟩ :=
      hset.exists_route (hSC hyS) (hSC hzS) hne
    obtain ⟨W, hCW, hWg, hWc⟩ := grown_extend hCg ⟨_, hSC hyS⟩ (by norm_num) hCn
    have hWF : W ∈ F := hmem W hWg hWc
    have hpts : (nearPts m (ω a) C).ncard < j := by
      have h3 : ¬ j ≤ (ω a ∩ U W).ncard := fun h' => h2 (mem_iUnion₂.2 ⟨W, hWF, h'⟩)
      refine lt_of_le_of_lt (ncard_le_ncard ?_ (h.finite_inter a (isBounded_blocks hm 20 W)))
        (not_le.1 h3)
      rintro w ⟨hw, c, hc, hcw⟩
      exact ⟨hw, c, hCW hc, hcw⟩
    have hcon' : Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) k :=
      ⟨hkV, hkc.imp fun _ _ h => hE.of_rngAdj h, ⟨u, hu, hkh⟩, ⟨v, hv, hkg⟩⟩
    have hbound : pathLength k ≤ K1 * (1 + M0) * 882 * 5 * (dist y z + t) := by
      refine hlen.trans ?_
      have h3 : (C.card : ℝ) + ((nearPts m (ω a) C).ncard : ℝ) ≤ (1 + M0) * n := by
        have h4 : (C.card : ℝ) ≤ n := by exact_mod_cast hCn
        have h5 : ((nearPts m (ω a) C).ncard : ℝ) ≤ M0 * n := by
          have : (nearPts m (ω a) C).ncard ≤ M0 * n := hpts.le
          exact_mod_cast this
        linarith
      have h6 : (n : ℝ) ≤ 882 * 5 * (dist y z + t) := by
        have h7 : (T : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
        have e : (n : ℝ) = 882 * ((S.card : ℝ) + T) := by rw [hn, hs]; push_cast; ring
        have h8 : (0 : ℝ) ≤ dist y z := dist_nonneg
        rw [e]
        linarith
      rw [← hK1]
      refine (mul_le_mul_of_nonneg_left h3 hK10.le).trans ?_
      have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ K1 * (1 + M0) by positivity)
      calc K1 * ((1 + M0) * n) = K1 * (1 + M0) * n := by ring
        _ ≤ K1 * (1 + M0) * (882 * 5 * (dist y z + t)) := h9
        _ = K1 * (1 + M0) * 882 * 5 * (dist y z + t) := by ring
    exact hlt ⟨k, hcon', hbound⟩
  refine (measure_mono_ae (hgood.mono fun a ha h => ha h)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hTt : t ≤ T := Nat.le_ceil t
  have key : ∀ k : ℕ, T ≤ k → ((1 : ℝ) / 2) ^ k ≤ Real.exp (-Real.log 2 * t) := by
    intro k hk
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans ?_
    have e : ((1 : ℝ) / 2) ^ T = Real.exp (-Real.log 2 * T) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hTt (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith
  have k1 := key s (by omega)
  have k2 := key n (by omega)
  linarith

/-- **Theorem 1** for the length of a shortest route. -/
theorem exists_linear_bound : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (y z : ℂ) (t : ℝ), 1 ≤ t →
        P {a | K * (dist y z + t) < routeDist E (ω a) (nearest (ω a) y) (nearest (ω a) z)}
          ≤ ENNReal.ofReal (B * Real.exp (-c * t)) := by
  obtain ⟨K, B, c, hK, hB, hc, h⟩ := exists_linear_route
  refine ⟨K, B, c, hK, hB, hc, fun Ω _ P _ ω hω E hE y z t ht => ?_⟩
  refine (measure_mono ?_).trans (h Ω P ω hω E hE y z t ht)
  rintro a ha ⟨l, hl, hlen⟩
  have : routeDist E (ω a) (nearest (ω a) y) (nearest (ω a) z) ≤ pathLength l :=
    csInf_le ⟨0, by rintro _ ⟨l', -, rfl⟩; exact pathLength_nonneg l'⟩ ⟨l, hl, rfl⟩
  exact absurd (this.trans hlen) (not_le.2 ha)

end Linear
end ProximityRoutesKPZ

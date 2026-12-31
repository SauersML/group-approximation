/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.PinTest
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The stirring on the whole grid

On short time intervals the edges that ring form finite clusters only. So almost surely every
particle makes finitely many jumps, `Carries` is a permutation, and it agrees with the stirring of a
large cube.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset Filter Topology
open Equiv (Perm)

namespace RandomStirring

variable {d : ℕ}

/-! ### Clusters on a short interval -/

/-- The time interval number `m` of `M`. -/
def slab (M m : ℕ) : Set ℝ := Set.Ioc ((m : ℝ) / M) ((m + 1 : ℝ) / M)

/-- The graph of the edges that ring in interval `m`. -/
def slabGraph (ω : Rings d) (M m : ℕ) : SimpleGraph (Site d) :=
  SimpleGraph.fromRel fun x y => ∃ e : Edge d, e.1 = x ∧ edgeHead e = y ∧ ω e ∈ Occ (slab M m)

/-- The end of the path with the directions `s` after `i` steps. -/
def walkPt {n : ℕ} (x : Site d) (s : Fin n → Fin d × Bool) : ℕ → Site d
  | 0 => x
  | i + 1 => if h : i < n then
      walkPt x s i + (if (s ⟨i, h⟩).2 then Pi.single (s ⟨i, h⟩).1 1
        else -Pi.single (s ⟨i, h⟩).1 1)
    else walkPt x s i

/-- The edge used in step `i`. -/
def walkEdge {n : ℕ} (x : Site d) (s : Fin n → Fin d × Bool) (i : Fin n) : Edge d :=
  (if (s i).2 then walkPt x s i else walkPt x s (i + 1), (s i).1)

/-- There is a self-avoiding path of `n` edges from `x` that all ring in interval `m`. -/
def LongPath (M m n : ℕ) (x : Site d) : Set (Rings d) :=
  {ω | ∃ s : Fin n → Fin d × Bool, Set.InjOn (walkPt x s) (Set.Iic n) ∧
    ∀ i, ω (walkEdge x s i) ∈ Occ (slab M m)}

lemma walkPt_succ {n : ℕ} (x : Site d) (s : Fin n → Fin d × Bool) (i : Fin n) :
    walkPt x s (i + 1) = walkPt x s i + (if (s i).2 then Pi.single (s i).1 1
      else -Pi.single (s i).1 1) := by
  rw [walkPt, dif_pos i.isLt]

lemma walkEdge_ends {n : ℕ} (x : Site d) (s : Fin n → Fin d × Bool) (i : Fin n) :
    ((walkEdge x s i).1 = walkPt x s i ∧ edgeHead (walkEdge x s i) = walkPt x s (i + 1)) ∨
      ((walkEdge x s i).1 = walkPt x s (i + 1) ∧ edgeHead (walkEdge x s i) = walkPt x s i) := by
  unfold walkEdge edgeHead
  rw [walkPt_succ]
  cases h : (s i).2
  · right
    simp [h]
  · left
    simp [h]

lemma walkEdge_injective {n : ℕ} {x : Site d} {s : Fin n → Fin d × Bool}
    (h : Set.InjOn (walkPt x s) (Set.Iic n)) : Function.Injective (walkEdge x s) := by
  intro i j e
  have inj : ∀ a b : ℕ, a ≤ n → b ≤ n → walkPt x s a = walkPt x s b → a = b :=
    fun a b ha hb => h ha hb
  have hi := i.isLt
  have hj := j.isLt
  have e1 := congrArg Prod.fst e
  have e2 := congrArg edgeHead e
  apply Fin.ext
  rcases walkEdge_ends x s i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases walkEdge_ends x s j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    · rw [a1, b1] at e1
      rw [a2, b2] at e2
      have := inj _ _ (by omega) (by omega) e1
      have := inj _ _ (by omega) (by omega) e2
      omega

lemma prob_occ_le (β : ℝ) {M m : ℕ} (hM : 0 < M) :
    (clockLaw β).real (Occ (slab M m)) ≤ ((β / 2).toNNReal : ℝ) / M := by
  set r : ℝ := ((β / 2).toNNReal : ℝ) with hr
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hU : MeasurableSet (slab M m) := measurableSet_Ioc
  have v : unif.real (slab M m) ≤ 1 / M := by
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    refine (measureReal_mono_null ?_ rfl).trans ?_ |>.trans_eq rfl
    · exact Set.Subset.rfl
    · rw [unif, measureReal_restrict_apply hU]
      refine (measureReal_mono Set.inter_subset_left
        (by rw [slab]; exact measure_Ioc_lt_top.ne)).trans ?_
      rw [slab, Real.volume_real_Ioc_of_le
        (div_le_div_of_nonneg_right (by linarith) hMR.le)]
      rw [div_sub_div_same, add_sub_cancel_left]
  have c := clockLaw_compl_occ β hU
  rw [probReal_compl_eq_one_sub (measurableSet_occ hU), ← hr] at c
  have e := Real.add_one_le_exp (-r * unif.real (slab M m))
  have v' := mul_le_mul_of_nonneg_left v hr0
  rw [mul_one_div] at v'
  linarith

lemma prob_longPath (β : ℝ) {M : ℕ} (hM : 0 < M) (m n : ℕ) (x : Site d) :
    (stirLaw d β).real (LongPath M m n x)
      ≤ ((2 * d : ℕ) * (((β / 2).toNNReal : ℝ) / M)) ^ n := by
  classical
  set c : ℝ := ((β / 2).toNNReal : ℝ) / M with hc
  have c0 : 0 ≤ c := div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  set A : (Fin n → Fin d × Bool) → Set (Rings d) := fun s =>
    {ω | Set.InjOn (walkPt x s) (Set.Iic n) ∧ ∀ i, ω (walkEdge x s i) ∈ Occ (slab M m)} with hA
  have U : LongPath M m n x = ⋃ s ∈ (univ : Finset (Fin n → Fin d × Bool)), A s := by
    ext ω; simp [LongPath, hA]
  have one : ∀ s, (stirLaw d β).real (A s) ≤ c ^ n := by
    intro s
    by_cases h : Set.InjOn (walkPt x s) (Set.Iic n)
    swap
    · have : A s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => h hω.1
      rw [this, measureReal_empty]
      exact pow_nonneg c0 n
    have e : A s = Set.pi (univ.image (walkEdge x s)) fun _ => Occ (slab M m) := by
      ext ω
      simp [hA, h, Set.mem_pi]
    rw [e, measureReal_def]
    unfold stirLaw
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_occ (U := slab M m) measurableSet_Ioc,
      prod_const, card_image_of_injective _ (walkEdge_injective h), card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def]
    exact pow_le_pow_left₀ measureReal_nonneg (prob_occ_le β hM) n
  rw [U]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun s _ => one s).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_comm d 2]
  push_cast
  ring

/-- With enough intervals almost surely no interval has infinitely long paths. -/
lemma ae_short (β : ℝ) : ∃ M : ℕ, 0 < M ∧ ∀ᵐ ω ∂stirLaw d β,
    ∀ m : ℕ, ∀ x : Site d, ∃ n, ω ∉ LongPath M m n x := by
  set r : ℝ := ((β / 2).toNNReal : ℝ) with hr
  set M := ⌊(2 * d : ℕ) * r⌋₊ + 1 with hM
  have hM0 : 0 < M := by omega
  refine ⟨M, hM0, ?_⟩
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro x
  have q1 : (2 * d : ℕ) * (r / M) < 1 := by
    rw [mul_div_assoc', div_lt_one (by exact_mod_cast hM0)]
    rw [hM]; push_cast
    exact_mod_cast Nat.lt_floor_add_one (((2 * d : ℕ) : ℝ) * r)
  have q0 : 0 ≤ (2 * d : ℕ) * (r / M) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _))
  have null : (stirLaw d β).real (⋂ n, LongPath M m n x) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1) fun n => ?_
    exact (measureReal_mono (Set.iInter_subset _ n)).trans (prob_longPath β hM0 m n x)
  rw [measureReal_eq_zero_iff] at null
  refine measure_mono_null (fun ω hω => ?_) null
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not] at hω
  exact Set.mem_iInter.2 hω

/-- A point of the cluster is near when there are no long paths. -/
lemma cluster_near {ω : Rings d} {M m n : ℕ} {x y : Site d} (h : ω ∉ LongPath M m n x)
    (hr : (slabGraph ω M m).Reachable x y) : ∀ k, |y k - x k| ≤ n := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have step : ∀ i < p.length, ∃ t : Fin d × Bool,
      p.getVert (i + 1) = p.getVert i + (if t.2 then Pi.single t.1 1 else -Pi.single t.1 1) ∧
      ω (if t.2 then p.getVert i else p.getVert (i + 1), t.1) ∈ Occ (slab M m) := by
    intro i hi
    have adj := p.adj_getVert_succ hi
    rcases adj.2 with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
    · refine ⟨(e.2, true), ?_, ?_⟩
      · rw [if_pos rfl, ← h2, ← h1]; rfl
      · simp only [if_true]
        rw [← h1]; exact h3
    · refine ⟨(e.2, false), ?_, ?_⟩
      · simp only [Bool.false_eq_true, if_false]
        rw [← h2, ← h1]
        simp [edgeHead]
      · simp only [Bool.false_eq_true, if_false]
        rw [← h1]; exact h3
  have hlen : p.length < n := by
    by_contra hn
    rw [not_lt] at hn
    apply h
    choose t ht using fun i : Fin n => step i.val (lt_of_lt_of_le i.isLt hn)
    have pts : ∀ i ≤ n, walkPt x t i = p.getVert i := by
      intro i
      induction i with
      | zero => intro _; simp [walkPt]
      | succ i ih =>
        intro hi
        have := walkPt_succ x t ⟨i, hi⟩
        simp only at this
        rw [this, ih (by omega)]
        exact ((ht ⟨i, hi⟩).1).symm
    refine ⟨t, fun a ha b hb e => ?_, fun i => ?_⟩
    · rw [pts a ha, pts b hb] at e
      exact hp.getVert_injOn (le_trans ha hn) (le_trans hb hn) e
    · have hi := i.isLt
      unfold walkEdge
      rw [pts _ hi.le, pts _ hi]
      exact (ht i).2
  have near : ∀ i ≤ p.length, ∀ k, |p.getVert i k - x k| ≤ i := by
    intro i
    induction i with
    | zero => intro _ k; simp
    | succ i ih =>
      intro hi k
      obtain ⟨t, e, -⟩ := step i (by omega)
      have a := ih (by omega) k
      have b : |(if t.2 then (Pi.single t.1 1 : Site d) else -Pi.single t.1 1) k| ≤ 1 := by
        rcases eq_or_ne k t.1 with hk | hk <;> cases t.2 <;> simp [hk]
      rw [e, Pi.add_apply, add_sub_right_comm]
      refine (abs_add_le _ _).trans ?_
      push_cast
      exact add_le_add a b
  intro k
  have := near p.length le_rfl k
  rw [p.getVert_length] at this
  exact this.trans (by exact_mod_cast hlen.le)

lemma cluster_finite {ω : Rings d} {M m : ℕ} {x : Site d} (h : ∃ n, ω ∉ LongPath M m n x) :
    {y | (slabGraph ω M m).Reachable x y}.Finite := by
  obtain ⟨n, hn⟩ := h
  refine (Fintype.piFinset fun k => Finset.Icc (x k - n) (x k + n)).finite_toSet.subset
    fun y hy => ?_
  rw [mem_coe, Fintype.mem_piFinset]
  intro k
  have := abs_le.1 (cluster_near hn hy k)
  exact mem_Icc.2 ⟨by omega, by omega⟩

/-! ### The flow in a cube stays in the clusters -/

variable {N : ℕ}

lemma Good.apart {ω : Rings d} (h : Good ω) : Apart ω N 0 := by
  refine ⟨fun e i _ => h.1 _ _, fun e i _ e' i' _ hle => ?_⟩
  have z := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))
  obtain ⟨e1, e2⟩ := h.2 _ _ _ _ z
  have h1 := congrArg Prod.fst e1
  have h2 := congrArg Prod.snd e1
  exact ⟨Subtype.ext (Prod.ext (Subtype.ext h1) h2), e2⟩

/-- Induction over the rings in `(a, b]`, from the latest one. -/
lemma flow_induction {ω : Rings d} (h : Good ω) {a b : ℝ} (hab : a ≤ b)
    (P : Perm (Box d N) → Prop) (h0 : P (flow ω N a))
    (hs : ∀ (r : Σ _ : BoxEdge d N, ℕ) (u : ℝ), r.2 < (ω r.1.edge).1 → a ≤ u →
      u < ringTime ω r → ringTime ω r ≤ b → flow ω N (ringTime ω r) = r.1.swap * flow ω N u →
      P (flow ω N u) → P (flow ω N (ringTime ω r))) : P (flow ω N b) := by
  classical
  have key : ∀ (n : ℕ) (c : ℝ), a ≤ c → c ≤ b →
      ((boxRings ω N c).filter fun r => a < ringTime ω r).card = n → P (flow ω N c) := by
    intro n
    induction n with
    | zero =>
      intro c hac _ hn
      rw [flow_no_ring ω hac]
      · exact h0
      intro s hs'
      by_contra hlt
      have : s ∈ (boxRings ω N c).filter fun r => a < ringTime ω r :=
        mem_filter.2 ⟨hs', not_le.1 hlt⟩
      rw [card_eq_zero.1 hn] at this
      exact notMem_empty _ this
    | succ n ih =>
      intro c hac hcb hn
      set R := (boxRings ω N c).filter fun r => a < ringTime ω r with hR
      obtain ⟨r, hr, hmax⟩ := R.exists_max_image (ringTime ω) (card_pos.1 (by omega))
      obtain ⟨hrc, har⟩ := mem_filter.1 hr
      obtain ⟨hcount, hpos, hle⟩ := mem_boxRings.1 hrc
      have lt_of : ∀ s ∈ R, s ≠ r → ringTime ω s < ringTime ω r := by
        intro s hs' hne
        refine lt_of_le_of_ne (hmax s hs') fun e => hne ?_
        obtain ⟨e1, e2⟩ := h.2 _ _ _ _ e
        have h1 := congrArg Prod.fst e1
        have h2 := congrArg Prod.snd e1
        exact Sigma.ext (Subtype.ext (Prod.ext (Subtype.ext h1) h2)) (heq_of_eq e2)
      -- the time of the ring before `r`, or `a`
      set T := insert a ((R.erase r).image (ringTime ω)) with hT
      set u := T.max' (insert_nonempty _ _) with hu
      have au : a ≤ u := T.le_max' _ (mem_insert_self _ _)
      have ur : u < ringTime ω r := by
        refine (T.max'_lt_iff _).2 fun t ht => ?_
        rcases mem_insert.1 ht with rfl | ht
        · exact har
        obtain ⟨s, hs', rfl⟩ := mem_image.1 ht
        exact lt_of s (mem_of_mem_erase hs') (ne_of_mem_erase hs')
      have before : ∀ s ∈ boxRings ω N c, s ≠ r → ringTime ω s ≤ u := by
        intro s hs' hne
        by_cases has : a < ringTime ω s
        · refine T.le_max' _ (mem_insert_of_mem (mem_image_of_mem _ ?_))
          exact mem_erase.2 ⟨hne, mem_filter.2 ⟨hs', has⟩⟩
        · exact (not_lt.1 has).trans au
      have fc : flow ω N c = flow ω N (ringTime ω r) := by
        refine flow_no_ring ω hle fun s hs' => ?_
        by_cases hsr : s = r
        · rw [hsr]
        · exact (before s hs' hsr).trans ur.le
      have step : flow ω N (ringTime ω r) = r.1.swap * flow ω N u := by
        refine flow_add_ring ω h.apart le_rfl ur.le r hcount ur le_rfl fun s hs' hus => ?_
        by_contra hsr
        obtain ⟨s1, s2, s3⟩ := mem_boxRings.1 hs'
        exact absurd (before s (mem_boxRings.2 ⟨s1, s2, s3.trans hle⟩) hsr) (not_le.2 hus)
      have cardu : ((boxRings ω N u).filter fun s => a < ringTime ω s) = R.erase r := by
        ext s
        rw [mem_filter, mem_erase, hR, mem_filter, mem_boxRings, mem_boxRings]
        constructor
        · rintro ⟨⟨s1, s2, s3⟩, s4⟩
          refine ⟨fun e => ?_, ⟨s1, s2, s3.trans (ur.le.trans hle)⟩, s4⟩
          rw [e] at s3
          exact absurd s3 (not_le.2 ur)
        · rintro ⟨hne, ⟨s1, s2, s3⟩, s4⟩
          exact ⟨⟨s1, s2, before s (mem_boxRings.2 ⟨s1, s2, s3⟩) hne⟩, s4⟩
      rw [fc]
      refine hs r u hcount au ur (hle.trans hcb) step (ih u au (ur.le.trans (hle.trans hcb)) ?_)
      rw [cardu, card_erase_of_mem hr, hn]
      rfl
  exact key _ b hab le_rfl rfl

/-- Between two times of one interval the particle stays in one cluster. -/
lemma reach_in_slab {ω : Rings d} (h : Good ω) {M m : ℕ} {u : ℝ} (w : Box d N)
    (h1 : (m : ℝ) / M ≤ u) (h2 : u ≤ (m + 1 : ℝ) / M) :
    (slabGraph ω M m).Reachable (flow ω N ((m : ℝ) / M) w).1 (flow ω N u w).1 := by
  refine flow_induction h h1
    (fun F => (slabGraph ω M m).Reachable (flow ω N ((m : ℝ) / M) w).1 (F w).1)
    (SimpleGraph.Reachable.refl _) fun r t hr ht htr hru step ih => ?_
  rw [step, Perm.mul_apply]
  set z := flow ω N t w with hz
  have occ : ω r.1.edge ∈ Occ (slab M m) :=
    ⟨r.2, hr, lt_of_le_of_lt ht htr, hru.trans h2⟩
  by_cases hsw : r.1.swap z = z
  · rwa [hsw]
  refine ih.trans (SimpleGraph.Adj.reachable ⟨fun e => hsw (Subtype.ext e.symm), ?_⟩)
  unfold BoxEdge.swap at hsw ⊢
  by_cases c1 : z = r.1.1.1
  · left
    refine ⟨r.1.edge, ?_, ?_, occ⟩
    · rw [c1]; rfl
    · rw [c1, Equiv.swap_apply_left]
  by_cases c2 : z = ⟨edgeHead r.1.edge, r.1.2⟩
  · right
    refine ⟨r.1.edge, ?_, ?_, occ⟩
    · rw [c2, Equiv.swap_apply_right]; rfl
    · rw [c2]
  exact absurd (Equiv.swap_apply_of_ne_of_ne c1 c2) hsw

/-- All clusters that touch `K`, over all intervals. -/
def Grow (ω : Rings d) (M : ℕ) (K : Set (Site d)) : Set (Site d) :=
  K ∪ ⋃ m ∈ Set.Iio M, ⋃ z ∈ K, {y | (slabGraph ω M m).Reachable z y}

lemma grow_finite {ω : Rings d} {M : ℕ}
    (h : ∀ m : ℕ, ∀ x : Site d, ∃ n, ω ∉ LongPath M m n x) {K : Set (Site d)} (hK : K.Finite)
    (j : ℕ) : ((Grow ω M)^[j] K).Finite := by
  induction j with
  | zero => exact hK
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.union ((Set.finite_Iio M).biUnion fun m _ => ih.biUnion fun z _ =>
      cluster_finite (h m z))

lemma subset_grow (ω : Rings d) (M : ℕ) (K : Set (Site d)) : K ⊆ Grow ω M K :=
  Set.subset_union_left

lemma iterate_grow_mono (ω : Rings d) (M : ℕ) (K : Set (Site d)) {i j : ℕ} (h : i ≤ j) :
    (Grow ω M)^[i] K ⊆ (Grow ω M)^[j] K := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_grow _ _ _)

lemma mem_grow {ω : Rings d} {M m : ℕ} {K : Set (Site d)} {j : ℕ} {z y : Site d} (hm : m < M)
    (hz : z ∈ (Grow ω M)^[j] K) (hr : (slabGraph ω M m).Reachable z y) :
    y ∈ (Grow ω M)^[j + 1] K := by
  rw [Function.iterate_succ_apply']
  exact Or.inr (Set.mem_biUnion (Set.mem_Iio.2 hm) (Set.mem_biUnion hz hr))

/-- Where a particle of a cube is at one time, it is found from where it is at any other time by
at most `M + 2` clusters. -/
lemma flow_mem_grow {ω : Rings d} (h : Good ω) {M : ℕ} (hM : 0 < M) (w : Box d N) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (flow ω N v w).1 ∈ (Grow ω M)^[M + 2] {(flow ω N u w).1} := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have index : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ m < M, (m : ℝ) / M ≤ t ∧ t ≤ (m + 1 : ℝ) / M := by
    intro t ht
    set m := min ⌊t * M⌋₊ (M - 1) with hm
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hMR]
      exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg ht.1 hMR.le))
    · rw [le_div_iff₀ hMR]
      rcases le_total ⌊t * M⌋₊ (M - 1) with c | c
      · rw [hm, min_eq_left c]
        exact (Nat.lt_floor_add_one _).le
      · rw [hm, min_eq_right c]
        have : ((M - 1 : ℕ) : ℝ) + 1 = M := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]
        exact mul_le_of_le_one_left hMR.le ht.2
  obtain ⟨mu, hmu, u1, u2⟩ := index u hu
  obtain ⟨mv, hmv, v1, v2⟩ := index v hv
  set g : ℕ → Site d := fun m => (flow ω N ((m : ℝ) / M) w).1 with hg
  have adj : ∀ m, (slabGraph ω M m).Reachable (g m) (g (m + 1)) := by
    intro m
    have := reach_in_slab (N := N) (M := M) (m := m) (u := (m + 1 : ℝ) / M) h w
      (div_le_div_of_nonneg_right (by linarith) hMR.le) le_rfl
    simpa [hg] using this
  set K : Set (Site d) := {(flow ω N u w).1} with hK
  have start : g mu ∈ (Grow ω M)^[1] K :=
    mem_grow hmu (j := 0) rfl (reach_in_slab h w u1 u2).symm
  have walk : ∀ i, (∀ m, m < M → g m ∈ (Grow ω M)^[i + 1] K →
      (m + 1 < M → g (m + 1) ∈ (Grow ω M)^[i + 2] K) ∧
      (∀ m', m' + 1 = m → g m' ∈ (Grow ω M)^[i + 2] K)) := by
    intro i m hm hg'
    refine ⟨fun _ => mem_grow hm hg' (adj m), fun m' e => ?_⟩
    subst e
    exact mem_grow (show m' < M by omega) hg' (adj m').symm
  have up : ∀ i, mu + i < M → g (mu + i) ∈ (Grow ω M)^[i + 1] K := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      exact (walk i (mu + i) (by omega) (ih (by omega))).1 (by omega)
  have down : ∀ i, i ≤ mu → g (mu - i) ∈ (Grow ω M)^[i + 1] K := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      exact (walk i (mu - i) (by omega) (ih (by omega))).2 _ (by omega)
  have atv : g mv ∈ (Grow ω M)^[M + 1] K := by
    rcases le_total mu mv with c | c
    · have := up (mv - mu) (by omega)
      rw [show mu + (mv - mu) = mv by omega] at this
      exact iterate_grow_mono _ _ _ (by omega) this
    · have := down (mu - mv) (by omega)
      rw [show mu - (mu - mv) = mv by omega] at this
      exact iterate_grow_mono _ _ _ (by omega) this
  exact mem_grow (j := M + 1) hmv atv (reach_in_slab h w v1 v2)

/-! ### `Carries` -/

/-- The properties of a picture that hold almost surely. -/
def Nice (M : ℕ) (ω : Rings d) : Prop :=
  Good ω ∧ ∀ m : ℕ, ∀ x : Site d, ∃ n, ω ∉ LongPath M m n x

lemma ae_nice (β : ℝ) : ∃ M : ℕ, 0 < M ∧ ∀ᵐ ω ∂stirLaw d β, Nice M ω := by
  obtain ⟨M, hM, h⟩ := ae_short (d := d) β
  exact ⟨M, hM, (ae_good d β).and h⟩

/-- The particle that is at `y` at some time in some cube stays within distance `R` of the
origin, at all times and in all cubes. -/
lemma bounded {M : ℕ} (hM : 0 < M) {ω : Rings d} (h : Nice M ω) (y : Site d) :
    ∃ R : ℕ, (∀ k, |y k| ≤ R) ∧ ∀ (N : ℕ) (w : Box d N) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → (flow ω N u w).1 = y → ∀ k, |(flow ω N v w).1 k| ≤ R := by
  classical
  have fin := grow_finite (M := M) h.2 (Set.finite_singleton y) (M + 2)
  set S := insert y fin.toFinset with hS
  set R := S.sup fun z => univ.sup fun k => (z k).natAbs with hR
  have bd : ∀ z ∈ S, ∀ k, |z k| ≤ R := by
    intro z hz k
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans (Finset.le_sup (f := fun k => (z k).natAbs) (mem_univ k))
      (Finset.le_sup (f := fun z : Site d => univ.sup fun k => (z k).natAbs) hz)
  refine ⟨R, bd y (mem_insert_self _ _), fun N w u v hu hv e k => ?_⟩
  refine bd _ (mem_insert_of_mem (fin.mem_toFinset.2 ?_)) k
  rw [← e]
  exact flow_mem_grow h.1 hM w hu hv

lemma Carries.extend {ω : Rings d} {z y : Site d} {t s : ℝ} (h : Carries ω z s y) (hts : t ≤ s)
    (hs : s ≤ 1) (none : ∀ z' v, t < v → v ≤ s → ¬ RingsAt ω z z' v) : Carries ω z t y := by
  cases h with
  | stay h' =>
    refine Carries.stay fun z' v h1 h2 => ?_
    rcases le_or_gt v s with c | c
    · exact none z' v h1 c
    · exact h' z' v c h2
  | jump hr htu hu hfirst h' =>
    refine Carries.jump hr (lt_of_le_of_lt hts htu) hu (fun z' v h1 h2 => ?_) h'
    rcases le_or_gt v s with c | c
    · exact none z' v h1 c
    · exact hfirst z' v c h2

/-- A ring at an inner point of the cube is a ring of the cube. -/
lemma ring_in_box {ω : Rings d} (hg : Good ω) {z : Box d N} (hz : ∀ k, |z.1 k| < (N : ℤ))
    {z' : Site d} {v : ℝ} (h : RingsAt ω z.1 z' v) :
    ∃ r : Σ _ : BoxEdge d N, ℕ, r.2 < (ω r.1.edge).1 ∧ ringTime ω r = v ∧
      ∃ w : Box d N, w.1 = z' ∧ r.1.swap z = w ∧ w ≠ z := by
  obtain ⟨e, ends, i, hi, ht⟩ := h
  have inbox : ∀ q : Site d, (∀ k, |q k - z.1 k| ≤ 1) → q ∈ box d N := by
    intro q hq
    unfold box
    rw [Fintype.mem_piFinset]
    intro k
    have a := abs_lt.1 (hz k)
    have b := abs_le.1 (hq k)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have unit : ∀ k, |(Pi.single e.2 1 : Site d) k| ≤ 1 := by
    intro k
    rcases eq_or_ne k e.2 with c | c <;> simp [c]
  have near : (∀ k, |e.1 k - z.1 k| ≤ 1) ∧ ∀ k, |edgeHead e k - z.1 k| ≤ 1 := by
    rcases ends with ⟨h1, _⟩ | ⟨_, h2⟩
    · refine ⟨fun k => by simp [h1], fun k => ?_⟩
      rw [edgeHead, h1, Pi.add_apply, add_sub_cancel_left]; exact unit k
    · refine ⟨fun k => ?_, fun k => by simp [h2]⟩
      have : e.1 k - z.1 k = -(Pi.single e.2 1 : Site d) k := by
        rw [← h2, edgeHead, Pi.add_apply]; ring
      rw [this, abs_neg]; exact unit k
  have m1 := inbox _ near.1
  have m2 := inbox _ near.2
  have ne : e.1 ≠ edgeHead e := by
    intro c
    have := congrFun c e.2
    simp [edgeHead] at this
  set be : BoxEdge d N := ⟨(⟨e.1, m1⟩, e.2), m2⟩ with hbe
  refine ⟨⟨be, i⟩, hi, ht, ?_⟩
  unfold BoxEdge.swap
  rcases ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ez : z = be.1.1 := Subtype.ext h1.symm
    refine ⟨⟨edgeHead be.edge, be.2⟩, h2, ?_, fun c => ?_⟩
    · rw [ez, Equiv.swap_apply_left]
    · exact ne (h1.trans (congrArg Subtype.val c).symm)
  · have ez : z = ⟨edgeHead be.edge, be.2⟩ := Subtype.ext h2.symm
    refine ⟨be.1.1, h1, ?_, fun c => ?_⟩
    · rw [ez, Equiv.swap_apply_right]
    · exact ne ((congrArg Subtype.val c).trans h2.symm)

/-- A particle that stays inside the cube is carried as in the cube. -/
lemma carries_flow {ω : Rings d} (h : Good ω) (x : Box d N)
    (inner : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k, |(flow ω N u x).1 k| < (N : ℤ)) :
    Carries ω x.1 0 (flow ω N 1 x).1 := by
  classical
  have key : ∀ (n : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
      ((boxRings ω N 1).filter fun r => a < ringTime ω r).card = n →
      Carries ω (flow ω N a x).1 a (flow ω N 1 x).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a a0 a1 hn
      set R := (boxRings ω N 1).filter fun r => a < ringTime ω r with hR
      have hz := inner a ⟨a0, a1⟩
      set z := flow ω N a x with hzdef
      rcases R.eq_empty_or_nonempty with he | hne
      · have same : flow ω N 1 = flow ω N a := by
          refine flow_no_ring ω a1 fun s hs => ?_
          by_contra c
          have : s ∈ R := mem_filter.2 ⟨hs, not_le.1 c⟩
          rw [he] at this
          exact notMem_empty _ this
        rw [same]
        refine Carries.stay fun z' v h1 h2 hr => ?_
        obtain ⟨r, r1, r2, -⟩ := ring_in_box h hz hr
        have : r ∈ R := mem_filter.2 ⟨mem_boxRings.2 ⟨r1, by rw [r2]; exact a0.trans_lt h1,
          by rw [r2]; exact h2⟩, by rw [r2]; exact h1⟩
        rw [he] at this
        exact notMem_empty _ this
      obtain ⟨r, hr, hmin⟩ := R.exists_min_image (ringTime ω) hne
      obtain ⟨hr1, har⟩ := mem_filter.1 hr
      obtain ⟨hcount, hpos, hle⟩ := mem_boxRings.1 hr1
      set v := ringTime ω r with hv
      have only : ∀ s ∈ boxRings ω N v, a < ringTime ω s → s = r := by
        intro s hs has
        obtain ⟨s1, s2, s3⟩ := mem_boxRings.1 hs
        have sR : s ∈ R := mem_filter.2 ⟨mem_boxRings.2 ⟨s1, s2, s3.trans hle⟩, has⟩
        have e : ringTime ω s = ringTime ω r := le_antisymm s3 (hmin s sR)
        obtain ⟨e1, e2⟩ := h.2 _ _ _ _ e
        have q1 := congrArg Prod.fst e1
        have q2 := congrArg Prod.snd e1
        exact Sigma.ext (Subtype.ext (Prod.ext (Subtype.ext q1) q2)) (heq_of_eq e2)
      have step : flow ω N v = r.1.swap * flow ω N a :=
        flow_add_ring ω h.apart le_rfl har.le r hcount har le_rfl only
      have rest : Carries ω (flow ω N v x).1 v (flow ω N 1 x).1 := by
        refine ih _ ?_ v hpos.le hle rfl
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun s hs => ?_).2 ⟨r, hr, fun c => ?_⟩)
        · obtain ⟨s1, s2⟩ := mem_filter.1 hs
          exact mem_filter.2 ⟨s1, har.trans s2⟩
        · exact lt_irrefl _ (mem_filter.1 c).2
      have noring : ∀ z' w, a < w → w < v → ¬ RingsAt ω z.1 z' w := by
        intro z' w h1 h2 hr'
        obtain ⟨s, s1, s2, -⟩ := ring_in_box h hz hr'
        have : s ∈ R := mem_filter.2 ⟨mem_boxRings.2 ⟨s1, by rw [s2]; exact a0.trans_lt h1,
          by rw [s2]; exact h2.le.trans hle⟩, by rw [s2]; exact h1⟩
        have := hmin s this
        rw [s2] at this
        exact absurd h2 (not_lt.2 this)
      rw [step, Perm.mul_apply, ← hzdef] at rest
      by_cases hsw : r.1.swap z = z
      · rw [hsw] at rest
        refine rest.extend har.le hle fun z' w h1 h2 hr' => ?_
        rcases h2.eq_or_lt with c | c
        swap
        · exact noring z' w h1 c hr'
        obtain ⟨s, s1, s2, q, -, q2, q3⟩ := ring_in_box h hz hr'
        have : s = r := by
          have e : ringTime ω s = ringTime ω r := s2.trans c
          obtain ⟨e1, e2⟩ := h.2 _ _ _ _ e
          have p1 := congrArg Prod.fst e1
          have p2 := congrArg Prod.snd e1
          exact Sigma.ext (Subtype.ext (Prod.ext (Subtype.ext p1) p2)) (heq_of_eq e2)
        rw [this, hsw] at q2
        exact q3 q2.symm
      -- the particle jumps
      refine Carries.jump (z := (r.1.swap z).1) ⟨r.1.edge, ?_, r.2, hcount, rfl⟩ har hle
        noring rest
      unfold BoxEdge.swap at hsw ⊢
      by_cases c1 : z = r.1.1.1
      · left
        rw [c1, Equiv.swap_apply_left]
        exact ⟨rfl, rfl⟩
      by_cases c2 : z = ⟨edgeHead r.1.edge, r.1.2⟩
      · right
        rw [c2, Equiv.swap_apply_right]
        exact ⟨rfl, rfl⟩
      exact absurd (Equiv.swap_apply_of_ne_of_ne c1 c2) hsw
  have := key _ 0 le_rfl zero_le_one rfl
  rwa [flow_zero] at this

lemma Carries.unique {ω : Rings d} (h : Good ω) {x y y' : Site d} {t : ℝ}
    (h1 : Carries ω x t y) (h2 : Carries ω x t y') : y = y' := by
  induction h1 generalizing y' with
  | stay h1' =>
    cases h2 with
    | stay _ => rfl
    | jump hr htu hu _ _ => exact absurd hr (h1' _ _ htu hu)
  | @jump x z y t u hr htu hu hfirst _ ih =>
    cases h2 with
    | stay h2' => exact absurd hr (h2' _ _ htu hu)
    | @jump _ z' _ _ u' hr' htu' hu' hfirst' h'' =>
      have eu : u = u' := by
        rcases lt_trichotomy u u' with c | c | c
        · exact absurd hr (hfirst' _ _ htu c)
        · exact c
        · exact absurd hr' (hfirst _ _ htu' c)
      subst eu
      have ez : z = z' := by
        obtain ⟨e, ends, i, hi, ht⟩ := hr
        obtain ⟨e', ends', i', hi', ht'⟩ := hr'
        obtain ⟨ee, -⟩ := h.2 e i e' i' (ht.trans ht'.symm)
        subst ee
        rcases ends with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ends' with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact a2.symm.trans b2
        · exact absurd (a1.trans b2.symm) (by
            intro c
            have := congrFun c e.2
            simp [edgeHead] at this)
        · exact absurd (b1.trans a2.symm) (by
            intro c
            have := congrFun c e.2
            simp [edgeHead] at this)
        · exact a1.symm.trans b1
      subst ez
      exact ih h''

lemma mem_box {N : ℕ} {x : Site d} (h : ∀ k, |x k| ≤ (N : ℤ)) : x ∈ box d N := by
  unfold box
  rw [Fintype.mem_piFinset]
  intro k
  have := abs_le.1 (h k)
  exact mem_Icc.2 ⟨this.1, this.2⟩

/-- In a large cube the particle of `x` moves as on the grid. -/
lemma carries_large {M : ℕ} (hM : 0 < M) {ω : Rings d} (h : Nice M ω) (x : Site d) :
    ∃ R : ℕ, (∀ k, |x k| ≤ R) ∧ ∀ N, R < N → ∀ hx : x ∈ box d N,
      Carries ω x 0 (flow ω N 1 ⟨x, hx⟩).1 ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ k, |(flow ω N u ⟨x, hx⟩).1 k| ≤ R := by
  obtain ⟨R, hx, hb⟩ := bounded hM h x
  refine ⟨R, hx, fun N hN hxN => ?_⟩
  have stay : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k, |(flow ω N u ⟨x, hxN⟩).1 k| ≤ R := by
    intro u hu
    refine hb N ⟨x, hxN⟩ 0 u ⟨le_rfl, zero_le_one⟩ hu ?_
    rw [flow_zero]; rfl
  refine ⟨carries_flow h.1 ⟨x, hxN⟩ fun u hu k => ?_, stay⟩
  exact lt_of_le_of_lt (stay u hu k) (by exact_mod_cast hN)

/-- `Carries` is a permutation. -/
lemma exists_perm {M : ℕ} (hM : 0 < M) {ω : Rings d} (h : Nice M ω) :
    ∃ σ : Perm (Site d), ∀ x y, Carries ω x 0 y ↔ y = σ x := by
  have big : ∀ (x : Site d), ∃ R : ℕ, ∀ N, R < N → ∃ hx : x ∈ box d N,
      Carries ω x 0 (flow ω N 1 ⟨x, hx⟩).1 := by
    intro x
    obtain ⟨R, hx, hb⟩ := carries_large hM h x
    refine ⟨R, fun N hN => ?_⟩
    have m : x ∈ box d N := mem_box fun k => (hx k).trans (by exact_mod_cast hN.le)
    exact ⟨m, (hb N hN m).1⟩
  have ex : ∀ x : Site d, ∃ y, Carries ω x 0 y := by
    intro x
    obtain ⟨R, hR⟩ := big x
    obtain ⟨_, c⟩ := hR (R + 1) (Nat.lt_succ_self R)
    exact ⟨_, c⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x x' e
    obtain ⟨R, hR⟩ := big x
    obtain ⟨R', hR'⟩ := big x'
    set N := max R R' + 1 with hN
    obtain ⟨m, c⟩ := hR N (by omega)
    obtain ⟨m', c'⟩ := hR' N (by omega)
    have e1 := (hf x).unique h.1 c
    have e2 := (hf x').unique h.1 c'
    have : (⟨x, m⟩ : Box d N) = ⟨x', m'⟩ :=
      (flow ω N 1).injective (Subtype.ext (e1.symm.trans (e.trans e2)))
    exact congrArg Subtype.val this
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨R, hy, hb⟩ := bounded hM h y
    set N := R + 1 with hN
    have my : y ∈ box d N := mem_box fun k => (hy k).trans (by exact_mod_cast Nat.le_succ R)
    set w := (flow ω N 1).symm ⟨y, my⟩ with hw
    have ew : flow ω N 1 w = ⟨y, my⟩ := Equiv.apply_symm_apply _ _
    have stay : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k, |(flow ω N u w).1 k| < (N : ℤ) := by
      intro u hu k
      refine lt_of_le_of_lt (hb N w 1 u ⟨zero_le_one, le_rfl⟩ hu (by rw [ew]) k) ?_
      exact_mod_cast Nat.lt_succ_self R
    have c := carries_flow h.1 w stay
    rw [ew] at c
    exact ⟨w.1, (hf w.1).unique h.1 c⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun x y => ?_⟩
  exact ⟨fun c => c.unique h.1 (hf x), fun e => e ▸ hf x⟩

/-- A finite cycle of the origin misses the boundary of all large cubes. -/
lemma finite_cycle_misses {M : ℕ} (hM : 0 < M) {ω : Rings d} (h : Nice M ω)
    (fin : (cycleOf ω 0).Finite) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h0 : (0 : Site d) ∈ box d N,
      Misses ω N (boundary d N) (⟨0, h0⟩, 0) := by
  classical
  choose R hR using fun x : Site d => carries_large hM h x
  refine ⟨fin.toFinset.sup R + 1, fun N hN h0 => ?_⟩
  have big : ∀ z ∈ cycleOf ω 0, R z < N := fun z hz =>
    lt_of_le_of_lt (Finset.le_sup (fin.mem_toFinset.2 hz)) hN
  have inbox : ∀ z ∈ cycleOf ω 0, z ∈ box d N := fun z hz =>
    mem_box fun k => ((hR z).1 k).trans (by exact_mod_cast (big z hz).le)
  have orbit : ∀ n : ℕ, ((flow ω N 1 ^ n) ⟨0, h0⟩).1 ∈ cycleOf ω 0 := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      set z := (flow ω N 1 ^ n) ⟨0, h0⟩ with hz
      have c := ((hR z.1).2 N (big _ ih) z.2).1
      rw [pow_succ', Perm.mul_apply, ← hz]
      exact ih.tail c
  have zero : label ω N (⟨0, h0⟩, 0) = ⟨0, h0⟩ := by
    simp [label, flow_zero]
  intro e he same
  rw [zero] at same
  obtain ⟨n, -, -, hn⟩ := same.exists_pow_eq'
  obtain ⟨⟨k, hk⟩, u0, u1⟩ := he
  set z := (flow ω N 1 ^ n) ⟨0, h0⟩ with hz
  have hzc := orbit n
  rw [← hz] at hzc
  have stay := ((hR z.1).2 N (big _ hzc) z.2).2 e.2 ⟨u0, u1⟩ k
  have pos : flow ω N e.2 z = e.1 := by
    rw [hn]; exact Equiv.apply_symm_apply _ _
  rw [Subtype.coe_eta, pos, hk] at stay
  exact absurd (big _ hzc) (not_lt.2 (by exact_mod_cast stay))

end RandomStirring

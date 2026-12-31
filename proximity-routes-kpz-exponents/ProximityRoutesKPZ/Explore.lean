/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Walks
public import ProximityRoutesKPZ.Relabel
public import ProximityRoutesKPZ.Shift
public import ProximityRoutesKPZ.Tiles
public import ProximityRoutesKPZ.Poisson

/-!
# The exploration (Proposition 8.1 of chapter 1)

The contents of the cells are revealed one by one. The next cell is near the unknown cell of the
strip which is reached first from the two sources, through cells which are known already. It gets
the label of the source which reaches that cell first. Cells of the first source are copied one step
up.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Relabel

variable {I β : Type*} [DecidableEq I] [MeasurableSpace β]

/-- The source and the place of the step `m`. -/
def trace : Strategy I β → (I → β) → ℕ → I × Option I
  | σ, _, 0 => σ 0 Fin.elim0
  | σ, x, m + 1 => trace (σ.tail (x σ.src)) x m

lemma trace_eq (x : I → β) : ∀ (m : ℕ) (σ : Strategy I β) (h : Fin m → β),
    (∀ i : Fin m, h i = x (σ i.val fun k => h (Fin.castLE i.isLt.le k)).1) →
      trace σ x m = σ m h
  | 0, σ, h, _ => by
    have e : h = Fin.elim0 := funext fun i => i.elim0
    rw [e]
    rfl
  | m + 1, σ, h, c => by
    have h0 : h 0 = x σ.src := by
      refine (c 0).trans ?_
      have e : (fun k => h (Fin.castLE (0 : Fin (m + 1)).isLt.le k)) = Fin.elim0 :=
        funext fun k => k.elim0
      exact congrArg (fun g => x (σ 0 g).1) e
    have hc : h = Fin.cons (x σ.src) (Fin.tail h) := by
      rw [← h0, Fin.cons_self_tail]
    have ih := trace_eq x m (σ.tail (x σ.src)) (Fin.tail h) fun i => by
      refine (c i.succ).trans ?_
      have e : (fun k => h (Fin.castLE i.succ.isLt.le k))
          = Fin.cons (x σ.src) fun k => Fin.tail h (Fin.castLE i.isLt.le k) := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · rw [Fin.cons_zero]
          exact h0
        · rw [Fin.cons_succ]
          rfl
      exact congrArg (fun g => x (σ (i.val + 1) g).1) e
    change trace (σ.tail (x σ.src)) x m = σ (m + 1) h
    rw [ih]
    exact congrArg (σ (m + 1)) hc.symm

lemma run_first (x : I → β) {i t : I} : ∀ (m : ℕ) (σ : Strategy I β) (n : ℕ) (y : I → β)
    (F : Finset I), trace σ x m = (i, some t) → m < n → t ∉ F →
      (∀ k < m, (trace σ x k).2 ≠ some t) →
        (run n σ x y F).1 t = x i ∧ t ∈ (run n σ x y F).2
  | 0, σ, n + 1, y, F, h, _, tF, _ => by
    have hs : σ.src = i := congrArg Prod.fst h
    have ht : σ.tgt = some t := congrArg Prod.snd h
    simp only [run, hs, ht, write, if_neg tF]
    obtain ⟨e, mem⟩ := run_written (x i) n (σ.tail (x i)) x (Function.update y t (x i))
      (insert t F) (Finset.mem_insert_self _ _)
    rw [Function.update_idem] at e
    refine ⟨?_, mem⟩
    have := congrFun e t
    rwa [Function.update_self] at this
  | m + 1, σ, n + 1, y, F, h, hm, tF, first => by
    have ne : σ.tgt ≠ some t := first 0 (Nat.succ_pos m)
    have tF' : t ∉ (write σ.tgt (x σ.src) y F).2 := by
      rcases ht : σ.tgt with _ | s
      · exact tF
      have st : t ≠ s := fun e => ne (e ▸ ht)
      simp only [write]
      split
      · exact tF
      · rw [Finset.mem_insert, not_or]
        exact ⟨st, tF⟩
    simp only [run]
    exact run_first x m (σ.tail (x σ.src)) n _ _ h (Nat.lt_of_succ_lt_succ hm) tF'
      fun k hk => first (k + 1) (Nat.succ_lt_succ hk)

/-- **The first content written at a place stays there.** -/
lemma final_first [Countable I] (σ : Strategy I β) (x z : I → β) {i t : I} {m : ℕ}
    (h : trace σ x m = (i, some t)) (first : ∀ k < m, (trace σ x k).2 ≠ some t) :
    final σ x z t = x i := by
  obtain ⟨n, hn, hm⟩ := ((eventually_run σ x z t).and (eventually_gt_atTop m)).exists
  rw [← hn]
  exact (run_first x m σ n z ∅ h hm (Finset.notMem_empty t) first).1

end Relabel

namespace PoissonContent

/-- A law of the content of a cell. -/
noncomputable def nu : Measure Law.Config :=
  Law.tileLaw PoissonConstruction.configLaw PoissonConstruction.isPoisson

instance : IsProbabilityMeasure nu :=
  Law.isProbabilityMeasure_tileLaw PoissonConstruction.isPoisson

lemma isPoisson : IsPoissonProcess (Measure.infinitePi fun _ : ℤ × ℤ => nu) Law.glue :=
  Law.isPoisson_glue PoissonConstruction.isPoisson

lemma randomPoints : Meas.RandomPoints Law.glue :=
  ⟨isPoisson.locallyFinite, isPoisson.measurable_count⟩

end PoissonContent

namespace Explore

open ProximityRoutesKPZ.Cut

/-! ### Cells near a cell -/

/-- The cells whose centres are near the centre of `q`. -/
noncomputable def nbr (q : ℤ × ℤ) (r : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (q.1 - (⌈r⌉ + 2), q.2 - (⌈r⌉ + 2)) (q.1 + (⌈r⌉ + 2), q.2 + (⌈r⌉ + 2))).filter
    fun w => dist (xc w) (xc q) < r + 1

lemma mem_nbr {q w : ℤ × ℤ} {r : ℝ} : w ∈ nbr q r ↔ dist (xc w) (xc q) < r + 1 := by
  unfold nbr
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  have key : ∀ a b : ℤ, |(a : ℝ) - b| < r + 1 → b - (⌈r⌉ + 2) ≤ a ∧ a ≤ b + (⌈r⌉ + 2) := by
    intro a b hab
    have hr := Int.le_ceil r
    have h2 : |(a : ℝ) - b| < ((⌈r⌉ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [abs_lt] at h2
    have u : a - b < ⌈r⌉ + 2 := by exact_mod_cast h2.2
    have l : -(⌈r⌉ + 2) < a - b := by exact_mod_cast h2.1
    omega
  have re : |(w.1 : ℝ) - q.1| < r + 1 := by
    have := (Complex.abs_re_le_norm (xc w - xc q)).trans_lt (dist_eq_norm (xc w) (xc q) ▸ h)
    have e : (xc w - xc q).re = (w.1 : ℝ) - q.1 := by
      simp [xc]
    rwa [e] at this
  have im : |(w.2 : ℝ) - q.2| < r + 1 := by
    have := (Complex.abs_im_le_norm (xc w - xc q)).trans_lt (dist_eq_norm (xc w) (xc q) ▸ h)
    have e : (xc w - xc q).im = (w.2 : ℝ) - q.2 := by
      simp [xc]
    rwa [e] at this
  rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
  exact ⟨⟨(key _ _ re).1, (key _ _ im).1⟩, (key _ _ re).2, (key _ _ im).2⟩

lemma nbr_mono (q : ℤ × ℤ) {r r' : ℝ} (h : r ≤ r') : nbr q r ⊆ nbr q r' := by
  intro w hw
  rw [mem_nbr] at hw ⊢
  linarith

lemma tileOf_mem_nbr {q : ℤ × ℤ} {r : ℝ} {v : ℂ} (h : dist v (xc q) < r) : tileOf v ∈ nbr q r := by
  rw [mem_nbr]
  have h1 := dist_le_of_csq (tile_subset_csq (tileOf v) rfl)
  have h2 := dist_triangle (xc (tileOf v)) v (xc q)
  rw [dist_comm (xc (tileOf v)) v] at h2
  linarith

lemma exists_near (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    ∃ w, w ∉ R ∧ ∀ w' ∉ R, dist (xc w) (xc p) ≤ dist (xc w') (xc p) := by
  obtain ⟨w0, h0⟩ := Infinite.exists_notMem_finset R
  set C := (nbr p (dist (xc w0) (xc p))).filter fun w => w ∉ R with hC
  have m0 : w0 ∈ C := Finset.mem_filter.2 ⟨mem_nbr.2 (lt_add_one _), h0⟩
  obtain ⟨w, hw, low⟩ := C.exists_min_image (fun w => dist (xc w) (xc p)) ⟨w0, m0⟩
  refine ⟨w, (Finset.mem_filter.1 hw).2, fun w' hw' => ?_⟩
  by_cases c : w' ∈ C
  · exact low w' c
  have far : ¬ dist (xc w') (xc p) < dist (xc w0) (xc p) + 1 := fun h =>
    c (Finset.mem_filter.2 ⟨mem_nbr.2 h, hw'⟩)
  have := low w0 m0
  linarith

/-- The nearest cell which is not revealed. -/
noncomputable def near (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ × ℤ := (exists_near R p).choose

lemma near_notMem (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : near R p ∉ R :=
  (exists_near R p).choose_spec.1

lemma near_le {R : Finset (ℤ × ℤ)} {p w : ℤ × ℤ} (hw : w ∉ R) :
    dist (xc (near R p)) (xc p) ≤ dist (xc w) (xc p) :=
  (exists_near R p).choose_spec.2 w hw

/-! ### The choice of the next cell -/

variable (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)

/-- The cut map of a set of points. -/
def mapOf (V : Set ℂ) : Map := ⟨E, V, N, μ, K⟩

/-- Steps within one of the cells of `F`. -/
def within (F : Finset (ℤ × ℤ)) : Set (ℂ × ℂ) := ⋃ k ∈ F, csq k ×ˢ csq k

/-- Ends in the cell `q`. -/
def endIn (q : ℤ × ℤ) : Set (ℂ × ℂ) := {p | p.2 ∈ csq q}

lemma isClosed_within (F : Finset (ℤ × ℤ)) : IsClosed (within F) :=
  F.finite_toSet.isClosed_biUnion fun k _ => (isClosed_csq k).prod (isClosed_csq k)

lemma mem_within {F : Finset (ℤ × ℤ)} {a b : ℂ} :
    (a, b) ∈ within F ↔ ∃ k ∈ F, a ∈ csq k ∧ b ∈ csq k := by
  simp only [within, mem_iUnion, mem_prod, exists_prop]

lemma isClosed_endIn (q : ℤ × ℤ) : IsClosed (endIn q) := (isClosed_csq q).preimage continuous_snd

/-- The cost from `o` to the cell `q` along steps within the cells of `F`. -/
noncomputable def alpha (M : Map) (F : Finset (ℤ × ℤ)) (o : ℂ) (q : ℤ × ℤ) : ℝ≥0∞ :=
  ⨅ s : ℚ, ⨅ _ : WithinT M (within F) (endIn q) o 0 s, ENNReal.ofReal s

lemma alpha_le {M : Map} (h : Valid M) {F : Finset (ℤ × ℤ)} {o b : ℂ} {q : ℤ × ℤ} {l : List ℂ}
    (w : Walk M o b l) (c : l.IsChain fun a b => (a, b) ∈ within F) (hb : b ∈ csq q) :
    alpha M F o q ≤ ENNReal.ofReal (cost M l) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (lt_add_of_pos_right (cost M l) hε')
  refine (iInf₂_le s ⟨b, hb, l, w, c, s1.le⟩).trans ?_
  refine (ENNReal.ofReal_le_ofReal s2.le).trans ?_
  rw [ENNReal.ofReal_add (cost_nonneg h l) hε'.le, ENNReal.ofReal_coe_nnreal]

lemma exists_of_alpha_lt {M : Map} {F : Finset (ℤ × ℤ)} {o : ℂ} {q : ℤ × ℤ} {x : ℝ≥0∞}
    (h : alpha M F o q < x) : ∃ b ∈ csq q, ∃ l, Walk M o b l ∧
      (l.IsChain fun a b => (a, b) ∈ within F) ∧ ENNReal.ofReal (cost M l) < x := by
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 h
  obtain ⟨⟨b, hb, l, w, c, le⟩, lt⟩ := iInf_lt_iff.1 hs
  exact ⟨b, hb, l, w, c, (ENNReal.ofReal_le_ofReal le).trans_lt lt⟩

/-- The delay of the first source. -/
noncomputable def lag₁ : ℝ≥0∞ := ENNReal.ofReal (max (S.c₁ - S.c₂) 0)

/-- The delay of the second source. -/
noncomputable def lag₂ : ℝ≥0∞ := ENNReal.ofReal (max (S.c₂ - S.c₁) 0)

/-- The cell is known: all cells which decide its edges are revealed. -/
def Known (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  ∃ s : ℕ, 10 ≤ s ∧ Occ V q s ∧ nbr q (22 * s) ⊆ R

open Classical in
/-- The known cells. -/
noncomputable def known (V : Set ℂ) (R : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  R.filter (Known V R)

/-- When the first source reaches the cell. -/
noncomputable def timeA (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : ℝ≥0∞ :=
  alpha (mapOf E N μ K V) (known V R) S.o₁ q + lag₁ S

/-- When the second source reaches the cell. -/
noncomputable def timeB (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : ℝ≥0∞ :=
  alpha (mapOf E N μ K V) (known V R) S.o₂ q + lag₂ S

/-- When the cell is reached. -/
noncomputable def val (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : ℝ≥0∞ :=
  min (timeA E N μ K S V R q) (timeB E N μ K S V R q)

/-- A cell of the strip which is not known. -/
def Unknown (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  0 ≤ q.1 ∧ q.1 < N ∧ q ∉ known V R

/-- The unknown cell which is reached first. -/
def Best (V : Set ℂ) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  Unknown N V R q ∧ val E N μ K S V R q ≠ ⊤ ∧ ∀ q', Unknown N V R q' →
    val E N μ K S V R q < val E N μ K S V R q' ∨
      (val E N μ K S V R q = val E N μ K S V R q' ∧ Encodable.encode q ≤ Encodable.encode q')

lemma Best.unique {V : Set ℂ} {R : Finset (ℤ × ℤ)} {q q' : ℤ × ℤ} (h : Best E N μ K S V R q)
    (h' : Best E N μ K S V R q') : q = q' := by
  rcases h.2.2 q' h'.1 with a | ⟨a, b⟩
  · rcases h'.2.2 q h.1 with c | ⟨c, -⟩
    · exact absurd (a.trans c) (lt_irrefl _)
    · exact absurd (c ▸ a) (lt_irrefl _)
  · rcases h'.2.2 q h.1 with c | ⟨-, d⟩
    · exact absurd (a ▸ c) (lt_irrefl _)
    · exact Encodable.encode_injective (le_antisymm b d)

open Classical in
/-- The next cell, with its label: `true` for the first source. -/
noncomputable def choice (V : Set ℂ) (R : Finset (ℤ × ℤ)) : (ℤ × ℤ) × Bool :=
  if h : ∃ q, Best E N μ K S V R q then
    (near R h.choose, decide (timeA E N μ K S V R h.choose ≤ timeB E N μ K S V R h.choose))
  else (near R (0, 0), true)

lemma choice_notMem (V : Set ℂ) (R : Finset (ℤ × ℤ)) : (choice E N μ K S V R).1 ∉ R := by
  unfold choice
  split <;> exact near_notMem _ _

lemma choice_of_best {V : Set ℂ} {R : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (h : Best E N μ K S V R q) :
    choice E N μ K S V R
      = (near R q, decide (timeA E N μ K S V R q ≤ timeB E N μ K S V R q)) := by
  have ex : ∃ q, Best E N μ K S V R q := ⟨q, h⟩
  unfold choice
  rw [dif_pos ex]
  have e : ex.choose = q := Best.unique E N μ K S ex.choose_spec h
  rw [e]

/-! ### The strategy -/

/-- The revealed cells. -/
def srcs (P : List ((ℤ × ℤ) × Bool)) : Finset (ℤ × ℤ) := (P.map Prod.fst).toFinset

/-- No points. -/
def none' : Law.Config := ⟨∅, fun R => by simp⟩

/-- The contents of the cells, from the contents in the order of revealing. -/
noncomputable def cfill (P : List ((ℤ × ℤ) × Bool)) {n : ℕ} (h : Fin n → Law.Config)
    (q : ℤ × ℤ) : Law.Config :=
  if hq : (P.map Prod.fst).idxOf q < n then h ⟨_, hq⟩ else none'

/-- The next step after the steps `P`. -/
noncomputable def pick (P : List ((ℤ × ℤ) × Bool)) {n : ℕ} (h : Fin n → Law.Config) :
    (ℤ × ℤ) × Bool :=
  choice E N μ K S (Law.glue (cfill P h)) (srcs P)

/-- The steps, from the contents which were revealed. -/
noncomputable def slog : (n : ℕ) → (Fin n → Law.Config) → List ((ℤ × ℤ) × Bool)
  | 0, _ => []
  | n + 1, h =>
    slog n (fun i => h i.castSucc) ++ [pick E N μ K S (slog n fun i => h i.castSucc)
      fun i => h i.castSucc]

/-- The place of the content of a cell: one step up for the first source. -/
def place (it : (ℤ × ℤ) × Bool) : ℤ × ℤ := if it.2 then it.1 + (0, 1) else it.1

/-- The exploration. -/
noncomputable def strat : Strategy (ℤ × ℤ) Law.Config := fun n h =>
  ((pick E N μ K S (slog E N μ K S n h) h).1, some (place (pick E N μ K S (slog E N μ K S n h) h)))

lemma slog_length : ∀ (n : ℕ) (h : Fin n → Law.Config), (slog E N μ K S n h).length = n
  | 0, _ => rfl
  | n + 1, h => by simp [slog, slog_length n]

lemma pick_mem_slog : ∀ (n : ℕ) (h : Fin n → Law.Config) (m : ℕ) (hm : m < n),
    pick E N μ K S (slog E N μ K S m fun i => h (Fin.castLE hm.le i))
      (fun i => h (Fin.castLE hm.le i)) ∈ slog E N μ K S n h
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, h, m, hm => by
    rw [slog, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | c
    · exact Or.inl (pick_mem_slog n (fun i => h i.castSucc) m c)
    · subst c
      exact Or.inr (List.mem_singleton.2 rfl)

lemma fresh_strat : Fresh ∅ (strat E N μ K S) := by
  intro n h
  refine ⟨Finset.notMem_empty _, fun m hm e => ?_⟩
  refine choice_notMem E N μ K S (Law.glue (cfill (slog E N μ K S n h) h))
    (srcs (slog E N μ K S n h)) ?_
  change (strat E N μ K S n h).1 ∈ srcs (slog E N μ K S n h)
  rw [e]
  exact List.mem_toFinset.2 (List.mem_map_of_mem (pick_mem_slog E N μ K S n h m hm))

/-! ### Measurability -/

lemma measurable_cfill (P : List ((ℤ × ℤ) × Bool)) (n : ℕ) :
    Measurable fun h : Fin n → Law.Config => cfill P h := by
  refine Measurable.of_eval fun q => ?_
  unfold cfill
  split
  · exact measurable_pi_apply _
  · exact measurable_const

variable {E N μ K S}

lemma measurable_pick (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅)) (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) (P : List ((ℤ × ℤ) × Bool)) (n : ℕ) (it : (ℤ × ℤ) × Bool) :
    MeasurableSet {h : Fin n → Law.Config | pick E N μ K S P h = it} := by
  classical
  set R := srcs P with hR
  set V : (Fin n → Law.Config) → Set ℂ := fun h => Law.glue (cfill P h) with hV
  have rp : Meas.RandomPoints V :=
    ⟨fun h => PoissonContent.randomPoints.locFin _,
      fun A hA hAb => (PoissonContent.randomPoints.count A hA hAb).comp (measurable_cfill P n)⟩
  have occ : ∀ (q : ℤ × ℤ) (s : ℕ), 10 ≤ s → MeasurableSet {h | Occ (V h) q s} := by
    intro q s hs
    have s0 : (0 : ℝ) < s := by
      have : 0 < s := by omega
      exact_mod_cast this
    exact (measurableSet_occ PoissonContent.isPoisson q s0).preimage (measurable_cfill P n)
  have kn : ∀ q, MeasurableSet {h | Known (V h) R q} := by
    intro q
    have e : {h | Known (V h) R q}
        = ⋃ s : ℕ, ⋃ _ : 10 ≤ s, ⋃ _ : nbr q (22 * s) ⊆ R, {h | Occ (V h) q s} := by
      ext h
      simp only [mem_iUnion, mem_setOf_eq, Known]
      exact exists_congr fun s => ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨a, b, c⟩⟩
    rw [e]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun hs =>
      MeasurableSet.iUnion fun _ => occ q s hs
  have knf : ∀ F : Finset (ℤ × ℤ), MeasurableSet {h | known (V h) R = F} := by
    intro F
    by_cases sub : F ⊆ R
    swap
    · have e : {h | known (V h) R = F} = ∅ :=
        eq_empty_of_forall_notMem fun h (c : known (V h) R = F) =>
          sub (c ▸ Finset.filter_subset _ _)
      rw [e]
      exact MeasurableSet.empty
    have e : {h | known (V h) R = F} = ⋂ q ∈ R, {h | Known (V h) R q ↔ q ∈ F} := by
      ext h
      simp only [mem_iInter, mem_setOf_eq]
      constructor
      · intro c q hq
        rw [← c, known, Finset.mem_filter, and_iff_right hq]
      · intro c
        ext q
        rw [known, Finset.mem_filter]
        exact ⟨fun ⟨a, b⟩ => (c q a).1 b, fun a => ⟨sub a, (c q (sub a)).2 a⟩⟩
    rw [e]
    refine R.measurableSet_biInter fun q _ => ?_
    have e2 : {h | Known (V h) R q ↔ q ∈ F}
        = if q ∈ F then {h | Known (V h) R q} else {h | Known (V h) R q}ᶜ := by
      split <;> rename_i c <;> ext h <;> simp [c]
    rw [e2]
    split
    · exact kn q
    · exact (kn q).compl
  have al : ∀ (o : ℂ), o.re = 0 → ∀ q,
      Measurable fun h => alpha (mapOf E N μ K (V h)) (known (V h) R) o q := by
    intro o ho q
    have fixed : ∀ F : Finset (ℤ × ℤ),
        Measurable fun h => alpha (mapOf E N μ K (V h)) F o q := by
      intro F
      refine Measurable.iInf fun s => ?_
      have m : MeasurableSet {h | WithinT (mapOf E N μ K (V h)) (within F) (endIn q) o 0 s} :=
        measurableSet_withinT (ω := V) (n := (N : ℝ)) (μ := μ) (K := K) rp hE
          ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩ (isClosed_within F) (isClosed_endIn q)
          (f := id) measurable_id (x := fun _ => o) (y := fun _ => 0) measurable_const
          measurable_const (fun _ => ⟨ho.ge, ho.le.trans hv.n_nonneg⟩) s
      have e : (fun h => ⨅ _ : WithinT (mapOf E N μ K (V h)) (within F) (endIn q) o 0 s,
          ENNReal.ofReal s)
          = fun h => if WithinT (mapOf E N μ K (V h)) (within F) (endIn q) o 0 s
              then ENNReal.ofReal s else ⊤ := by
        funext h
        exact iInf_eq_if _
      rw [e]
      exact Measurable.ite m measurable_const measurable_const
    refine measurable_of_Iio fun t => ?_
    have e : (fun h => alpha (mapOf E N μ K (V h)) (known (V h) R) o q) ⁻¹' Iio t
        = ⋃ F : Finset (ℤ × ℤ), {h | known (V h) R = F} ∩
          (fun h => alpha (mapOf E N μ K (V h)) F o q) ⁻¹' Iio t := by
      ext h
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun c => ⟨_, rfl, c⟩, fun ⟨F, e, c⟩ => e ▸ c⟩
    rw [e]
    exact MeasurableSet.iUnion fun F => (knf F).inter (fixed F measurableSet_Iio)
  have mA : ∀ q, Measurable fun h => timeA E N μ K S (V h) R q :=
    fun q => (al _ s1 q).add measurable_const
  have mB : ∀ q, Measurable fun h => timeB E N μ K S (V h) R q :=
    fun q => (al _ s2 q).add measurable_const
  have mv : ∀ q, Measurable fun h => val E N μ K S (V h) R q := fun q => (mA q).min (mB q)
  have un : ∀ q, MeasurableSet {h | Unknown N (V h) R q} := by
    intro q
    have m : MeasurableSet {h | q ∉ known (V h) R} := by
      have e : {h | q ∉ known (V h) R} = {h | q ∈ R ∧ Known (V h) R q}ᶜ := by
        ext h
        simp [known]
      rw [e]
      exact ((MeasurableSet.const _).inter (kn q)).compl
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter m)
  have best : ∀ q, MeasurableSet {h | Best E N μ K S (V h) R q} := by
    intro q
    have e : {h | Best E N μ K S (V h) R q}
        = {h | Unknown N (V h) R q} ∩ ({h | val E N μ K S (V h) R q = ⊤}ᶜ ∩
          ⋂ q', ({h | Unknown N (V h) R q'}ᶜ ∪
            ({h | val E N μ K S (V h) R q < val E N μ K S (V h) R q'} ∪
              ({h | val E N μ K S (V h) R q = val E N μ K S (V h) R q'} ∩
                {_h | Encodable.encode q ≤ Encodable.encode q'})))) := by
      ext h
      simp only [Best, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_setOf_eq,
        ← imp_iff_not_or]
    rw [e]
    refine (un q).inter (((mv q) (measurableSet_singleton _)).compl.inter
      (MeasurableSet.iInter fun q' => (un q').compl.union
        ((measurableSet_lt (mv q) (mv q')).union
          ((measurableSet_eq_fun (mv q) (mv q')).inter (MeasurableSet.const _)))))
  have e : {h : Fin n → Law.Config | pick E N μ K S P h = it}
      = (⋃ q, {h | Best E N μ K S (V h) R q} ∩ {_h | near R q = it.1} ∩
          {h | timeA E N μ K S (V h) R q ≤ timeB E N μ K S (V h) R q ↔ it.2 = true}) ∪
        ((⋃ q, {h | Best E N μ K S (V h) R q})ᶜ ∩ {_h | (near R (0, 0), true) = it}) := by
    ext h
    change choice E N μ K S (V h) R = it ↔ _
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
    by_cases ex : ∃ q, Best E N μ K S (V h) R q
    · obtain ⟨q, hq⟩ := ex
      rw [choice_of_best E N μ K S hq]
      constructor
      · intro c
        refine Or.inl ⟨q, ⟨hq, (congrArg Prod.fst c)⟩, ?_⟩
        rw [← c]
        exact (decide_eq_true_iff).symm
      · rintro (⟨q', ⟨hq', e1⟩, e2⟩ | ⟨no, -⟩)
        · have := Best.unique E N μ K S hq' hq
          subst this
          refine Prod.ext e1 ?_
          rw [Bool.eq_iff_iff]
          exact (decide_eq_true_iff).trans e2
        · exact absurd ⟨q, hq⟩ no
    · have c : choice E N μ K S (V h) R = (near R (0, 0), true) := dif_neg ex
      rw [c]
      constructor
      · exact fun a => Or.inr ⟨ex, a⟩
      · rintro (⟨q, ⟨hq, -⟩, -⟩ | ⟨-, a⟩)
        · exact absurd ⟨q, hq⟩ ex
        · exact a
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun q =>
    ((best q).inter (MeasurableSet.const _)).inter ?_)
    ((MeasurableSet.iUnion best).compl.inter (MeasurableSet.const _))
  have le := measurableSet_le (mA q) (mB q)
  by_cases c : it.2 = true
  · simp only [c, iff_true]
    exact le
  · simp only [c, Bool.false_eq_true, iff_false]
    exact le.compl

lemma measurableSet_slog (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅))
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) : ∀ (n : ℕ) (P : List ((ℤ × ℤ) × Bool)),
    MeasurableSet {h : Fin n → Law.Config | slog E N μ K S n h = P}
  | 0, P => by
    have e : {h : Fin 0 → Law.Config | slog E N μ K S 0 h = P} = {_h | [] = P} := rfl
    rw [e]
    exact MeasurableSet.const _
  | n + 1, P => by
    have m : Measurable fun (h : Fin (n + 1) → Law.Config) (i : Fin n) => h i.castSucc :=
      Measurable.of_eval fun i => measurable_pi_apply _
    have e : {h : Fin (n + 1) → Law.Config | slog E N μ K S (n + 1) h = P}
        = ⋃ P' : List ((ℤ × ℤ) × Bool), ⋃ it : (ℤ × ℤ) × Bool, ⋃ _ : P' ++ [it] = P,
          (fun (h : Fin (n + 1) → Law.Config) (i : Fin n) => h i.castSucc) ⁻¹'
            ({h | slog E N μ K S n h = P'} ∩ {h | pick E N μ K S P' h = it}) := by
      ext h
      simp only [mem_iUnion, mem_preimage, mem_inter_iff, mem_setOf_eq, exists_prop]
      constructor
      · exact fun c => ⟨_, _, c, rfl, rfl⟩
      · rintro ⟨P', it, c, e1, e2⟩
        rw [slog, e1, e2]
        exact c
    rw [e]
    exact MeasurableSet.iUnion fun P' => MeasurableSet.iUnion fun it =>
      MeasurableSet.iUnion fun _ =>
        ((measurableSet_slog hE hv s1 s2 n P').inter (measurable_pick hE hv s1 s2 P' n it)).preimage
          m

lemma measurableSet_strat (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅))
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) (n : ℕ) (s : (ℤ × ℤ) × Option (ℤ × ℤ)) :
    MeasurableSet {h : Fin n → Law.Config | strat E N μ K S n h = s} := by
  have e : {h : Fin n → Law.Config | strat E N μ K S n h = s}
      = ⋃ P : List ((ℤ × ℤ) × Bool), ⋃ it : (ℤ × ℤ) × Bool, ⋃ _ : (it.1, some (place it)) = s,
        {h | slog E N μ K S n h = P} ∩ {h | pick E N μ K S P h = it} := by
    ext h
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, exists_prop]
    constructor
    · exact fun c => ⟨_, _, c, rfl, rfl⟩
    · rintro ⟨P, it, c, e1, e2⟩
      unfold strat
      rw [e1, e2]
      exact c
  rw [e]
  exact MeasurableSet.iUnion fun P => MeasurableSet.iUnion fun it => MeasurableSet.iUnion fun _ =>
    (measurableSet_slog hE hv s1 s2 n P).inter (measurable_pick hE hv s1 s2 P n it)

end Explore
end ProximityRoutesKPZ

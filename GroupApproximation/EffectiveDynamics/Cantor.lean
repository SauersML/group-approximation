import GroupApproximation.EffectiveDynamics.Statement
import GroupApproximation.EffectiveDynamics.Enumerable

/-!
# The space of sequences of zeros and ones as a computable metric space

The distance of two different sequences is `(1/2)^n`, where `n` is the first place where they
differ. We show

* `cantor`: this is a computable metric space;
* `cantor_isRecursivelyCompact`: a set of sequences is recursively compact if a program lists
  finite patterns such that the set consists of the sequences that avoid all of them;
* `cantor_isComputableOn`: a map that only permutes or repeats coordinates, in a primitive
  recursive way, is computable.
-/

namespace EffectiveDynamics

open Encodable Topology

/-! ### Sequences and finite words -/

/-- The word `w`, followed by zeros. -/
def pad (w : List Bool) : ℕ → Bool := fun n => w.getD n false

/-- The first `n` members of a sequence. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

@[simp] theorem length_pre (x : ℕ → Bool) (n : ℕ) : (pre x n).length = n := by
  simp [pre]

theorem pad_pre (x : ℕ → Bool) {n j : ℕ} (h : j < n) : pad (pre x n) j = x j := by
  simp [pad, pre, h]

theorem pre_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ j < n, x j = y j) : pre x n = pre y n :=
  List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

theorem pre_succ (x : ℕ → Bool) (n : ℕ) : pre x (n + 1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

/-- All words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [w ++ [false], w ++ [true]]

theorem length_of_mem_words {n : ℕ} : ∀ {w : List Bool}, w ∈ words n → w.length = n := by
  induction n with
  | zero =>
    intro w hw
    obtain rfl := List.mem_singleton.1 hw
    rfl
  | succ n ih =>
    intro w hw
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
    have h : w = v ++ [false] ∨ w = v ++ [true] := by simpa using hw
    rcases h with rfl | rfl <;> simp [ih hv]

theorem pre_mem_words (x : ℕ → Bool) (n : ℕ) : pre x n ∈ words n := by
  induction n with
  | zero => exact List.mem_singleton.2 rfl
  | succ n ih =>
    rw [pre_succ]
    refine List.mem_flatMap.2 ⟨pre x n, ih, ?_⟩
    cases x n <;> simp

theorem primrec_words : Primrec words := by
  have h : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      L.flatMap fun w => [w ++ [false], w ++ [true]] := by
    have h1 : ∀ b : Bool, Primrec fun q : (ℕ × List (List Bool)) × List Bool => q.2 ++ [b] :=
      fun b => Primrec.list_append.comp Primrec.snd (Primrec.const [b])
    have h2 : Primrec fun q : (ℕ × List (List Bool)) × List Bool =>
        [q.2 ++ [false], q.2 ++ [true]] :=
      Primrec.list_cons.comp (h1 false) (Primrec.list_cons.comp (h1 true) (Primrec.const []))
    exact Primrec.list_flatMap Primrec.snd h2.to₂
  refine (Primrec.nat_rec₁ [[]] h).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun L : List (List Bool) =>
      L.flatMap fun w => [w ++ [false], w ++ [true]]) ih

theorem exists_bound (l : List ℕ) : ∃ N, ∀ n ∈ l, n < N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a + 1), fun n hn => ?_⟩
    rcases List.mem_cons.1 hn with h | h
    · omega
    · have := hN n h
      omega

/-- The value at one place depends continuously on the function. -/
theorem continuous_eval {I A : Type*} [TopologicalSpace A] (i : I) :
    Continuous fun f : I → A => f i := continuous_apply i

/-! ### Balls and patterns, seen on finite words -/

/-- Every continuation of the word `w` lies in the ball with number `b`. -/
def Inside (b : BallIndex) (w : List Bool) : Prop :=
  b.2.2 + 1 < (b.2.1 + 1) * 2 ^ w.length ∧
    ∀ j < w.length, pad w j = pad ((decode b.1).getD []) j ∨
      b.2.2 + 1 < (b.2.1 + 1) * 2 ^ j

/-- The pattern `c` can be seen in the word `w`. -/
def HoldsOn (c : List (ℕ × Bool)) (w : List Bool) : Prop :=
  ∀ q ∈ c, q.1 < w.length ∧ pad w q.1 = q.2

/-- The word `w` contains one of the patterns in `D`, or it lies in one of the balls in `l`. -/
def Okay (l : List BallIndex) (D : List (List (ℕ × Bool))) (w : List Bool) : Prop :=
  (∃ c ∈ D, HoldsOn c w) ∨ ∃ b ∈ l, Inside b w

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_pad : Primrec₂ pad := Primrec.list_getD false

theorem primrec_inside : PrimrecRel Inside := by
  -- `(b, j) ↦ b.2.2 + 1 < (b.2.1 + 1) * 2 ^ j`
  have h1 : PrimrecPred fun q : BallIndex × ℕ => q.1.2.2 + 1 < (q.1.2.1 + 1) * 2 ^ q.2 := by
    have hb : Primrec fun q : BallIndex × ℕ => q.1.2.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have ha : Primrec fun q : BallIndex × ℕ => q.1.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hp : Primrec fun q : BallIndex × ℕ => 2 ^ q.2 :=
      primrec_pow.comp (Primrec.const 2) Primrec.snd
    exact Primrec.nat_lt.comp hb (Primrec.nat_mul.comp ha hp)
  have hc : Primrec fun b : BallIndex => (decode (α := List Bool) b.1).getD [] :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const [])
  have h2 : PrimrecRel fun (j : ℕ) (q : BallIndex × List Bool) =>
      pad q.2 j = pad ((decode q.1.1).getD []) j ∨ q.1.2.2 + 1 < (q.1.2.1 + 1) * 2 ^ j := by
    have h3 : PrimrecPred fun t : ℕ × BallIndex × List Bool =>
        pad t.2.2 t.1 = pad ((decode t.2.1.1).getD []) t.1 :=
      Primrec.eq.comp (primrec_pad.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (primrec_pad.comp (hc.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
    have h4 : PrimrecPred fun t : ℕ × BallIndex × List Bool =>
        t.2.1.2.2 + 1 < (t.2.1.2.1 + 1) * 2 ^ t.1 :=
      h1.comp (f := fun t : ℕ × BallIndex × List Bool => (t.2.1, t.1))
        ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)
    exact h3.or h4
  have h5 : PrimrecPred fun q : BallIndex × List Bool =>
      q.1.2.2 + 1 < (q.1.2.1 + 1) * 2 ^ q.2.length :=
    h1.comp (f := fun q : BallIndex × List Bool => (q.1, q.2.length))
      (Primrec.fst.pair (Primrec.list_length.comp Primrec.snd))
  have h6 : PrimrecPred fun q : BallIndex × List Bool => ∀ j < q.2.length,
      pad q.2 j = pad ((decode q.1.1).getD []) j ∨ q.1.2.2 + 1 < (q.1.2.1 + 1) * 2 ^ j :=
    (primrecRel_forall_lt h2).comp (f := fun q : BallIndex × List Bool => q.2.length)
      (g := fun q => q) (Primrec.list_length.comp Primrec.snd) Primrec.id
  exact h5.and h6

theorem primrec_holdsOn : PrimrecRel HoldsOn := by
  have h1 : PrimrecRel fun (q : ℕ × Bool) (w : List Bool) =>
      q.1 < w.length ∧ pad w q.1 = q.2 := by
    have h2 : PrimrecPred fun t : (ℕ × Bool) × List Bool => t.1.1 < t.2.length :=
      Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
    have h3 : PrimrecPred fun t : (ℕ × Bool) × List Bool => pad t.2 t.1.1 = t.1.2 :=
      Primrec.eq.comp (primrec_pad.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)
    exact h2.and h3
  exact h1.forall_mem_list

theorem primrec_okay : PrimrecRel fun (w : List Bool)
    (q : List BallIndex × List (List (ℕ × Bool))) => Okay q.1 q.2 w := by
  have h1 := primrec_holdsOn.exists_mem_list
  have h2 := primrec_inside.exists_mem_list
  have h3 : PrimrecPred fun t : List Bool × List BallIndex × List (List (ℕ × Bool)) =>
      ∃ c ∈ t.2.2, HoldsOn c t.1 :=
    h1.comp (f := fun t : List Bool × List BallIndex × List (List (ℕ × Bool)) => t.2.2)
      (g := fun t => t.1) (Primrec.snd.comp Primrec.snd) Primrec.fst
  have h4 : PrimrecPred fun t : List Bool × List BallIndex × List (List (ℕ × Bool)) =>
      ∃ b ∈ t.2.1, Inside b t.1 :=
    h2.comp (f := fun t : List Bool × List BallIndex × List (List (ℕ × Bool)) => t.2.1)
      (g := fun t => t.1) (Primrec.fst.comp Primrec.snd) Primrec.fst
  exact h3.or h4

theorem mul_two_pow_mono {a q i j : ℕ} (hij : i ≤ j) (h : q < a * 2 ^ i) : q < a * 2 ^ j :=
  lt_of_lt_of_le h (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by norm_num) hij))

theorem inside_mono {b : BallIndex} {x : ℕ → Bool} {n m : ℕ} (hnm : n ≤ m)
    (h : Inside b (pre x n)) : Inside b (pre x m) := by
  obtain ⟨h1, h2⟩ := h
  rw [length_pre] at h1
  refine ⟨?_, fun j hj => ?_⟩
  · rw [length_pre]
    exact mul_two_pow_mono hnm h1
  · rw [length_pre] at hj
    rw [pad_pre x hj]
    by_cases hjn : j < n
    · have h3 := h2 j (by rw [length_pre]; exact hjn)
      rwa [pad_pre x hjn] at h3
    · exact Or.inr (mul_two_pow_mono (not_lt.1 hjn) h1)

theorem holdsOn_mono {c : List (ℕ × Bool)} {x : ℕ → Bool} {n m : ℕ} (hnm : n ≤ m)
    (h : HoldsOn c (pre x n)) : HoldsOn c (pre x m) := by
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  rw [length_pre] at h1
  have h3 : q.1 < m := lt_of_lt_of_le h1 hnm
  rw [pad_pre x h1] at h2
  exact ⟨by rw [length_pre]; exact h3, by rw [pad_pre x h3]; exact h2⟩

theorem okay_mono {l : List BallIndex} {D D' : List (List (ℕ × Bool))} {x : ℕ → Bool} {n m : ℕ}
    (hD : ∀ c ∈ D, c ∈ D') (hnm : n ≤ m) (h : Okay l D (pre x n)) : Okay l D' (pre x m) := by
  rcases h with ⟨c, hc, h⟩ | ⟨b, hb, h⟩
  · exact Or.inl ⟨c, hD c hc, holdsOn_mono hnm h⟩
  · exact Or.inr ⟨b, hb, inside_mono hnm h⟩

/-- **Compactness.** Suppose that every sequence contains one of the patterns `c` with `Bad c`, or
has a beginning that lies in one of the balls in `l`. Then this is seen on the words of some
length, with finitely many patterns. -/
theorem exists_okay {Bad : List (ℕ × Bool) → Prop} {l : List BallIndex}
    (h : ∀ x : ℕ → Bool, (∃ c, Bad c ∧ ∀ q ∈ c, x q.1 = q.2) ∨ ∃ b ∈ l, ∃ n, Inside b (pre x n)) :
    ∃ (D : List (List (ℕ × Bool))) (N : ℕ), (∀ c ∈ D, Bad c) ∧
      ∀ x : ℕ → Bool, Okay l D (pre x N) := by
  have key : ∃ (D : List (List (ℕ × Bool))) (N : ℕ), (∀ c ∈ D, Bad c) ∧
      ∀ x ∈ (Set.univ : Set (ℕ → Bool)), Okay l D (pre x N) := by
    refine IsCompact.induction_on (p := fun S : Set (ℕ → Bool) =>
      ∃ (D : List (List (ℕ × Bool))) (N : ℕ), (∀ c ∈ D, Bad c) ∧ ∀ x ∈ S, Okay l D (pre x N))
      isCompact_univ ?_ ?_ ?_ ?_
    · exact ⟨[], 0, by simp, by simp⟩
    · rintro S T hST ⟨D, N, h1, h2⟩
      exact ⟨D, N, h1, fun x hx => h2 x (hST hx)⟩
    · rintro S T ⟨D, N, h1, h2⟩ ⟨D', N', h1', h2'⟩
      refine ⟨D ++ D', max N N', fun c hc => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact h1 c hc
        · exact h1' c hc
      · rcases hx with hx | hx
        · exact okay_mono (fun c hc => List.mem_append.2 (Or.inl hc)) (le_max_left _ _) (h2 x hx)
        · exact okay_mono (fun c hc => List.mem_append.2 (Or.inr hc)) (le_max_right _ _) (h2' x hx)
    · intro x _
      have hopen : ∀ n, {y : ℕ → Bool | ∀ j < n, y j = x j} ∈ 𝓝 x := by
        intro n
        have h1 := (PiNat.isOpen_cylinder (E := fun _ => Bool) x n).mem_nhds
          (PiNat.self_mem_cylinder x n)
        exact Filter.mem_of_superset h1 fun y hy j hj => hy j hj
      rcases h x with ⟨c, hc, hx⟩ | ⟨b, hb, n, hn⟩
      · obtain ⟨n, hn⟩ := exists_bound (c.map Prod.fst)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen n), [c], n, by simpa using hc,
          fun y hy => Or.inl ⟨c, by simp, fun q hq => ?_⟩⟩
        have hqn : q.1 < n := hn q.1 (List.mem_map_of_mem hq)
        rw [length_pre, pad_pre y hqn]
        exact ⟨hqn, (hy q.1 hqn).trans (hx q hq)⟩
      · refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen n), [], n, by simp,
          fun y hy => Or.inr ⟨b, hb, ?_⟩⟩
        rw [pre_congr hy]
        exact hn
  obtain ⟨D, N, h1, h2⟩ := key
  exact ⟨D, N, h1, fun x => h2 x (Set.mem_univ x)⟩

/-- A set that is given by forbidden patterns is compact. -/
theorem isCompact_of_forbidden {Bad : List (ℕ × Bool) → Prop} {K : Set (ℕ → Bool)}
    (hK : ∀ x, x ∈ K ↔ ∀ c, Bad c → ∃ q ∈ c, x q.1 ≠ q.2) : IsCompact K := by
  have h : K = ⋂ c : {c // Bad c}, (⋂ q : {q // q ∈ c.1}, {x : ℕ → Bool | x q.1.1 = q.1.2})ᶜ := by
    ext x
    rw [hK]
    constructor
    · intro h
      refine Set.mem_iInter.2 fun c hcx => ?_
      obtain ⟨q, hq, hne⟩ := h c.1 c.2
      exact hne (Set.mem_iInter.1 hcx ⟨q, hq⟩)
    · intro h c hc
      by_contra hno
      refine Set.mem_iInter.1 h ⟨c, hc⟩ (Set.mem_iInter.2 fun q => ?_)
      by_contra hne
      exact hno ⟨q.1, q.2, hne⟩
  have hclosed : IsClosed K := by
    rw [h]
    refine isClosed_iInter fun c => (isOpen_iInter_of_finite fun q => ?_).isClosed_compl
    exact (isOpen_discrete ({q.1.2} : Set Bool)).preimage (continuous_eval q.1.1)
  exact hclosed.isCompact

/-! ### The metric -/

/-- The metric on sequences of zeros and ones: `(1/2)^n`, where `n` is the first difference. -/
@[reducible] noncomputable def cantorMetric : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpace (E := fun _ => Bool)

attribute [local instance] cantorMetric

theorem cantor_dist_self (x : ℕ → Bool) : dist x x = 0 := dist_self x

theorem cantor_dist_of_ne {x y : ℕ → Bool} (h : x ≠ y) :
    dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff (E := fun _ => Bool) x y :=
  PiNat.dist_eq_of_ne (E := fun _ => Bool) h

theorem half_pow_anti {i j : ℕ} (h : i ≤ j) : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem cantor_dist_lt_iff {x y : ℕ → Bool} {r : ℝ} (hr : 0 < r) :
    dist x y < r ↔ ∀ j, x j = y j ∨ (1 / 2 : ℝ) ^ j < r := by
  by_cases h : x = y
  · rw [h, cantor_dist_self]
    exact ⟨fun _ _ => Or.inl rfl, fun _ => hr⟩
  · rw [cantor_dist_of_ne h]
    constructor
    · intro hd j
      by_cases hj : j < PiNat.firstDiff (E := fun _ => Bool) x y
      · exact Or.inl (PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Bool) hj)
      · exact Or.inr (lt_of_le_of_lt (half_pow_anti (not_lt.1 hj)) hd)
    · intro hd
      exact (hd _).resolve_left (PiNat.apply_firstDiff_ne (E := fun _ => Bool) h)

/-- The largest `k ≤ N` such that `x` and `y` agree before `k`. -/
def agree (x y : ℕ → Bool) (N : ℕ) : ℕ := Nat.findGreatest (fun k => ∀ j < k, x j = y j) N

theorem abs_dist_sub_le (x y : ℕ → Bool) (N : ℕ) :
    |dist x y - (1 / 2 : ℝ) ^ agree x y N| ≤ (1 / 2) ^ N := by
  have hN : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  by_cases h : x = y
  · have ha : agree x y N = N :=
      Nat.findGreatest_eq (P := fun k => ∀ j < k, x j = y j) fun j _ => by rw [h]
    rw [ha, h, cantor_dist_self, zero_sub, abs_neg, abs_of_nonneg hN]
  · rw [cantor_dist_of_ne h]
    by_cases hf : N ≤ PiNat.firstDiff (E := fun _ => Bool) x y
    · have ha : agree x y N = N :=
        Nat.findGreatest_eq (P := fun k => ∀ j < k, x j = y j) fun j hj =>
          PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Bool) (lt_of_lt_of_le hj hf)
      have h1 := half_pow_anti hf
      have h2 : (0 : ℝ) ≤ (1 / 2) ^ PiNat.firstDiff (E := fun _ => Bool) x y := by positivity
      rw [ha, abs_le]
      constructor <;> linarith
    · have hlt := not_le.1 hf
      have ha : agree x y N = PiNat.firstDiff (E := fun _ => Bool) x y := by
        refine Nat.findGreatest_eq_iff.2 ⟨hlt.le, fun _ j hj =>
          PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Bool) hj, fun n hn _ hall => ?_⟩
        exact PiNat.apply_firstDiff_ne (E := fun _ => Bool) h (hall _ hn)
      rw [ha, sub_self, abs_zero]
      exact hN

/-- The dense sequence: the finite words, followed by zeros. -/
def cantorPt (i : ℕ) : ℕ → Bool := pad ((decode i).getD [])

theorem primrec_cantorPt : Primrec₂ cantorPt := by
  have hc : Primrec fun i : ℕ => (decode (α := List Bool) i).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  exact primrec_pad.comp (hc.comp Primrec.fst) Primrec.snd

theorem primrec_agree :
    Primrec fun q : ℕ × ℕ × ℕ => agree (cantorPt q.1) (cantorPt q.2.1) q.2.2 := by
  have h1 : PrimrecRel fun (j : ℕ) (q : ℕ × ℕ × ℕ) => cantorPt q.1 j = cantorPt q.2.1 j :=
    Primrec.eq.comp (f := fun t : ℕ × ℕ × ℕ × ℕ => cantorPt t.2.1 t.1)
      (g := fun t => cantorPt t.2.2.1 t.1)
      (primrec_cantorPt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (primrec_cantorPt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
  have h2 : PrimrecRel fun (q : ℕ × ℕ × ℕ) (k : ℕ) =>
      ∀ j < k, cantorPt q.1 j = cantorPt q.2.1 j :=
    (primrecRel_forall_lt h1).comp (f := fun t : (ℕ × ℕ × ℕ) × ℕ => t.2) (g := fun t => t.1)
      Primrec.snd Primrec.fst
  exact Primrec.nat_findGreatest (f := fun q : ℕ × ℕ × ℕ => q.2.2)
    (p := fun q k => ∀ j < k, cantorPt q.1 j = cantorPt q.2.1 j)
    (Primrec.snd.comp Primrec.snd) h2

/-- **The sequences of zeros and ones form a computable metric space.** -/
noncomputable def cantor : ComputableMetric (ℕ → Bool) where
  pt := cantorPt
  dense := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨encode (pre x n), (cantor_dist_lt_iff hr).2 fun j => ?_⟩
    by_cases hj : j < n
    · refine Or.inl ?_
      unfold cantorPt
      rw [encodek, Option.getD_some, pad_pre x hj]
    · exact Or.inr (lt_of_le_of_lt (half_pow_anti (not_lt.1 hj)) hn)
  approx q := (1, 2 ^ agree (cantorPt q.1) (cantorPt q.2.1) q.2.2 - 1)
  computable_approx := by
    have h : Primrec fun q : ℕ × ℕ × ℕ =>
        2 ^ agree (cantorPt q.1) (cantorPt q.2.1) q.2.2 - 1 :=
      Primrec.nat_sub.comp (primrec_pow.comp (Primrec.const 2) primrec_agree) (Primrec.const 1)
    exact ((Primrec.const 1).pair h).to_comp
  abs_sub_le i j n := by
    have h1 : 1 ≤ 2 ^ agree (cantorPt i) (cantorPt j) n := Nat.one_le_two_pow
    have h2 : ((2 ^ agree (cantorPt i) (cantorPt j) n - 1 : ℕ) : ℝ) + 1 =
        2 ^ agree (cantorPt i) (cantorPt j) n := by
      exact_mod_cast Nat.sub_add_cancel h1
    have h3 := abs_dist_sub_le (cantorPt i) (cantorPt j) n
    rw [one_div_pow (2 : ℝ) (agree (cantorPt i) (cantorPt j) n), ← h2] at h3
    change |dist (cantorPt i) (cantorPt j) - ((1 : ℕ) : ℝ) /
      (((2 ^ agree (cantorPt i) (cantorPt j) n - 1 : ℕ) : ℝ) + 1)| ≤ _
    rw [Nat.cast_one]
    exact h3

theorem half_pow_lt_iff (a q j : ℕ) :
    (1 / 2 : ℝ) ^ j < ((a : ℝ) + 1) / ((q : ℝ) + 1) ↔ q + 1 < (a + 1) * 2 ^ j := by
  rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Iff.rfl

theorem mem_cantor_ball {b : BallIndex} {x : ℕ → Bool} :
    x ∈ cantor.ball b ↔
      ∀ j, x j = cantorPt b.1 j ∨ b.2.2 + 1 < (b.2.1 + 1) * 2 ^ j := by
  have h1 : x ∈ cantor.ball b ↔
      dist x (cantorPt b.1) < ((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1) := Iff.rfl
  rw [h1, cantor_dist_lt_iff (by positivity)]
  exact forall_congr' fun j => or_congr Iff.rfl (half_pow_lt_iff _ _ _)

theorem mem_cantor_ball_iff_inside {b : BallIndex} {x : ℕ → Bool} :
    x ∈ cantor.ball b ↔ ∃ n, Inside b (pre x n) := by
  rw [mem_cantor_ball]
  constructor
  · intro h
    refine ⟨b.2.2 + 1, ?_, fun j hj => ?_⟩
    · rw [length_pre]
      calc b.2.2 + 1 < 2 ^ (b.2.2 + 1) := Nat.lt_two_pow_self
        _ ≤ (b.2.1 + 1) * 2 ^ (b.2.2 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [length_pre] at hj
      rw [pad_pre x hj]
      exact h j
  · rintro ⟨n, h1, h2⟩ j
    rw [length_pre] at h1
    by_cases hj : j < n
    · have h3 := h2 j (by rw [length_pre]; exact hj)
      rwa [pad_pre x hj] at h3
    · exact Or.inr (mul_two_pow_mono (not_lt.1 hj) h1)

/-! ### Recursively compact sets and computable maps -/

/-- **A set of sequences that is given by a list of forbidden patterns is recursively compact.** -/
theorem cantor_isRecursivelyCompact {Bad : List (ℕ × Bool) → Prop} (hBad : REPred Bad)
    {K : Set (ℕ → Bool)} (hK : ∀ x, x ∈ K ↔ ∀ c, Bad c → ∃ q ∈ c, x q.1 ≠ q.2) :
    cantor.IsRecursivelyCompact K := by
  refine ⟨isCompact_of_forbidden hK, ?_⟩
  have h1 : REPred fun t : List BallIndex × List (List (ℕ × Bool)) × ℕ =>
      ∀ c ∈ t.2.1, Bad c := by
    have h := re_forall_mem (α := Unit) (p := fun (c : List (ℕ × Bool)) _ => Bad c)
      (re_comp hBad Computable.fst)
    exact re_comp h ((Computable.fst.comp Computable.snd).pair (Computable.const ()))
  have h2 : REPred fun t : List BallIndex × List (List (ℕ × Bool)) × ℕ =>
      ∀ w ∈ words t.2.2, Okay t.1 t.2.1 w :=
    re_of_primrec (primrec_okay.forall_mem_list.comp
      (f := fun t : List BallIndex × List (List (ℕ × Bool)) × ℕ => words t.2.2)
      (g := fun t => (t.1, t.2.1))
      (primrec_words.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  refine (re_exists (p := fun (l : List BallIndex) (t : List (List (ℕ × Bool)) × ℕ) =>
    (∀ c ∈ t.1, Bad c) ∧ ∀ w ∈ words t.2, Okay l t.1 w) (re_and h1 h2)).of_eq fun l => ?_
  constructor
  · rintro ⟨⟨D, N⟩, hD, hw⟩ x hx
    rcases hw (pre x N) (pre_mem_words x N) with ⟨c, hc, h⟩ | ⟨b, hb, h⟩
    · obtain ⟨q, hq, hne⟩ := (hK x).1 hx c (hD c hc)
      obtain ⟨h3, h4⟩ := h q hq
      rw [length_pre] at h3
      rw [pad_pre x h3] at h4
      exact absurd h4 hne
    · exact Set.mem_iUnion₂.2 ⟨b, hb, mem_cantor_ball_iff_inside.2 ⟨N, h⟩⟩
  · intro hl
    have h3 : ∀ x : ℕ → Bool, (∃ c, Bad c ∧ ∀ q ∈ c, x q.1 = q.2) ∨
        ∃ b ∈ l, ∃ n, Inside b (pre x n) := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 (hl hx)
        exact Or.inr ⟨b, hb, mem_cantor_ball_iff_inside.1 hxb⟩
      · refine Or.inl ?_
        by_contra hno
        refine hx ((hK x).2 fun c hc => ?_)
        by_contra hall
        refine hno ⟨c, hc, fun q hq => ?_⟩
        by_contra hne
        exact hall ⟨q, hq, hne⟩
    obtain ⟨D, N, hD, h4⟩ := exists_okay h3
    refine ⟨(D, N), hD, fun w hw => ?_⟩
    have hlen : w.length = N := length_of_mem_words hw
    have h5 : pre (pad w) N = w := by
      apply List.ext_getElem
      · rw [length_pre, hlen]
      · intro i h1 h2
        simp [pre, pad, h2]
    have h6 := h4 (pad w)
    rw [h5] at h6
    exact h6

/-- The number of the ball of all sequences that begin with `v`. -/
def cylinderIndex (v : List Bool) : BallIndex := (encode v, 1, 2 ^ v.length - 1)

theorem mem_ball_cylinderIndex {v : List Bool} {x : ℕ → Bool} :
    x ∈ cantor.ball (cylinderIndex v) ↔ ∀ j < v.length, x j = pad v j := by
  have h1 : 2 ^ v.length - 1 + 1 = 2 ^ v.length := Nat.sub_add_cancel Nat.one_le_two_pow
  have h2 : ∀ j, (2 ^ v.length - 1 + 1 < (1 + 1) * 2 ^ j ↔ v.length ≤ j) := by
    intro j
    rw [h1]
    have h3 : (1 + 1) * 2 ^ j = 2 ^ (j + 1) := by ring
    rw [h3, Nat.pow_lt_pow_iff_right (by norm_num)]
    omega
  have h4 : cantorPt (cylinderIndex v).1 = pad v := by
    change pad ((decode (encode v)).getD []) = pad v
    rw [encodek, Option.getD_some]
  rw [mem_cantor_ball, h4]
  constructor
  · intro h j hj
    exact (h j).resolve_right fun h5 => absurd ((h2 j).1 h5) (not_le.2 hj)
  · intro h j
    by_cases hj : j < v.length
    · exact Or.inl (h j hj)
    · exact Or.inr ((h2 j).2 (not_lt.1 hj))

theorem primrec_cylinderIndex : Primrec cylinderIndex := by
  have h : Primrec fun v : List Bool => 2 ^ v.length - 1 :=
    Primrec.nat_sub.comp (primrec_pow.comp (Primrec.const 2) Primrec.list_length)
      (Primrec.const 1)
  exact Primrec.encode.pair ((Primrec.const 1).pair h)

/-- **A map that permutes or repeats coordinates is computable.** -/
theorem cantor_isComputableOn {K : Set (ℕ → Bool)} {f : K → K} {τ : ℕ → ℕ} (hτ : Primrec τ)
    (hf : ∀ x n, (f x).1 n = x.1 (τ n)) : cantor.IsComputableOn K f := by
  have hpre : ∀ (x : K) (v : List Bool) (N : ℕ), (∀ j ∈ List.range N, τ j < v.length) →
      (∀ j < v.length, x.1 j = pad v j) →
      (List.range N).map (fun j => pad v (τ j)) = pre (f x).1 N := by
    intro x v N hN hx
    refine List.map_congr_left fun j hj => ?_
    rw [hf, hx _ (hN j hj)]
  refine ⟨fun q => ∃ t : List Bool × ℕ, q.2 = cylinderIndex t.1 ∧
    (∀ j ∈ List.range t.2, τ j < t.1.length) ∧
    Inside q.1 ((List.range t.2).map fun j => pad t.1 (τ j)), ?_, fun m x => ?_⟩
  · have h1 : REPred fun r : (BallIndex × BallIndex) × List Bool × ℕ =>
        r.1.2 = cylinderIndex r.2.1 :=
      re_eq (Computable.snd.comp Computable.fst)
        (primrec_cylinderIndex.to_comp.comp (Computable.fst.comp Computable.snd))
    have h2 : REPred fun r : (BallIndex × BallIndex) × List Bool × ℕ =>
        ∀ j ∈ List.range r.2.2, τ j < r.2.1.length := by
      have h3 : PrimrecRel fun (j : ℕ) (v : List Bool) => τ j < v.length :=
        Primrec.nat_lt.comp (f := fun q : ℕ × List Bool => τ q.1) (g := fun q => q.2.length)
          (hτ.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
      exact re_of_primrec (h3.forall_mem_list.comp
        (f := fun r : (BallIndex × BallIndex) × List Bool × ℕ => List.range r.2.2)
        (g := fun r => r.2.1)
        (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))
    have h4 : REPred fun r : (BallIndex × BallIndex) × List Bool × ℕ =>
        Inside r.1.1 ((List.range r.2.2).map fun j => pad r.2.1 (τ j)) := by
      have h5 : Primrec₂ fun (r : (BallIndex × BallIndex) × List Bool × ℕ) (j : ℕ) =>
          pad r.2.1 (τ j) :=
        primrec_pad.comp (f := pad)
          (g := fun q : ((BallIndex × BallIndex) × List Bool × ℕ) × ℕ => q.1.2.1)
          (h := fun q => τ q.2)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (hτ.comp Primrec.snd)
      have h6 : Primrec fun r : (BallIndex × BallIndex) × List Bool × ℕ => List.range r.2.2 :=
        Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)
      exact re_of_primrec (primrec_inside.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_map h6 h5))
    exact re_exists (p := fun (q : BallIndex × BallIndex) (t : List Bool × ℕ) =>
      q.2 = cylinderIndex t.1 ∧ (∀ j ∈ List.range t.2, τ j < t.1.length) ∧
        Inside q.1 ((List.range t.2).map fun j => pad t.1 (τ j))) (re_and h1 (re_and h2 h4))
  · rw [mem_cantor_ball_iff_inside]
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨L, hL⟩ := exists_bound ((List.range N).map τ)
      have h1 : ∀ j ∈ List.range N, τ j < (pre x.1 L).length := by
        intro j hj
        rw [length_pre]
        exact hL _ (List.mem_map_of_mem hj)
      have h2 : ∀ j < (pre x.1 L).length, x.1 j = pad (pre x.1 L) j := by
        intro j hj
        rw [length_pre] at hj
        exact (pad_pre x.1 hj).symm
      have h3 : Inside m ((List.range N).map fun j => pad (pre x.1 L) (τ j)) := by
        rw [hpre x _ N h1 h2]
        exact hN
      exact ⟨cylinderIndex (pre x.1 L), ⟨(pre x.1 L, N), rfl, h1, h3⟩,
        mem_ball_cylinderIndex.2 h2⟩
    · rintro ⟨b, ⟨⟨v, N⟩, hb, h1, h2⟩, hx⟩
      have h3 : b = cylinderIndex v := hb
      rw [h3] at hx
      refine ⟨N, ?_⟩
      rw [← hpre x v N h1 (mem_ball_cylinderIndex.1 hx)]
      exact h2

end EffectiveDynamics

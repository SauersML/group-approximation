import GroupApproximation.EffectiveDynamics.Statement
import GroupApproximation.EffectiveDynamics.Enumerable
import GroupApproximation.EffectiveDynamics.Words

/-!
# Clopen sets of an effective dynamical system can be searched

Let `X` be an effective dynamical system, on a recursively compact subset of any computable metric
space. A clopen subset of `X` and its complement can be covered by two finite lists of basic balls
such that the balls of the first list are visibly far from the balls of the second one. Such pairs
of lists can be enumerated, and a program can confirm that a generator maps one of these clopen
sets onto another one. This gives the theorem `re_invariant_clopen`: for given clopen sets
`V₁, V₂, V₃`, a program can confirm for the element `g` that some invariant clopen set contains
`V₁ ∩ g V₂` and does not meet `V₃`.
-/

namespace EffectiveDynamics

open Topology

/-- Membership in a finite list can be confirmed. -/
theorem re_mem {β : Type*} [Primcodable β] : REPred fun q : β × List β => q.1 ∈ q.2 := by
  have h := (Primrec.eq (α := β)).exists_mem_list
  refine (re_of_primrec (h.comp Primrec.snd Primrec.fst)).of_eq fun q => ?_
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h]
    exact ha
  · intro h
    exact ⟨_, h, rfl⟩

section Lists

variable {β : Type*} [Primcodable β] {I : β × β → Prop}

/-- A program can confirm that `r.1` is in the first list or is connected by `I` with a member of
the second list. -/
theorem re_linked (hI : REPred I) : REPred fun r : β × List β × List β =>
    r.1 ∈ r.2.1 ∨ ∃ m, m ∈ r.2.2 ∧ I (m, r.1) := by
  have h1 := re_comp (f := fun r : β × List β × List β => (r.1, r.2.1)) re_mem
    (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
  have h2 := re_comp (f := fun r : (β × List β × List β) × β => (r.2, r.1.2.2)) re_mem
    (Computable.pair Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have h3 := re_comp (f := fun r : (β × List β × List β) × β => (r.2, r.1.1)) hI
    (Computable.pair Computable.snd (Computable.fst.comp Computable.fst))
  have h4 := re_exists (p := fun (r : β × List β × List β) (m : β) => m ∈ r.2.2 ∧ I (m, r.1))
    (re_and h2 h3)
  exact (re_or h1 h4).of_eq fun _ => Iff.rfl

/-- A program can search a list with the property `K` whose members are all in the first list or
connected by `I` with a member of the second list. -/
theorem re_search (hI : REPred I) {K : List β → Prop} (hK : REPred K) :
    REPred fun q : List β × List β =>
      ∃ l : List β, (∀ b ∈ l, b ∈ q.1 ∨ ∃ m, m ∈ q.2 ∧ I (m, b)) ∧ K l := by
  have h1 := re_forall_mem (p := fun (b : β) (q : List β × List β) =>
    b ∈ q.1 ∨ ∃ m, m ∈ q.2 ∧ I (m, b)) (re_linked hI)
  have h2 := re_comp (f := fun r : (List β × List β) × List β => (r.2, r.1)) h1
    (Computable.pair Computable.snd Computable.fst)
  have h3 := re_comp (f := fun r : (List β × List β) × List β => r.2) hK Computable.snd
  exact re_exists (p := fun (q : List β × List β) (l : List β) =>
    (∀ b ∈ l, b ∈ q.1 ∨ ∃ m, m ∈ q.2 ∧ I (m, b)) ∧ K l) (re_and h2 h3)

end Lists

/-! ### Balls that are visibly far from each other -/

/-- The inequality of `sum_le_iff`, written with natural numbers. -/
def Far (a q a' q' n c d : ℕ) : Prop :=
  (((a + 1) * (q' + 1) + (q + 1) * (a' + 1)) * 2 ^ n + (q + 1) * (q' + 1) * 1) * (d + 1) ≤
    c * ((q + 1) * (q' + 1) * 2 ^ n)

section Far

variable {α : Type*} [Primcodable α]

theorem primrec_mul_succ {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => (f x + 1) * (g x + 1) :=
  Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg)

theorem primrec_two_pow {n : α → ℕ} (hn : Primrec n) : Primrec fun x => 2 ^ n x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hn

theorem primrecPred_far {a q a' q' n c d : α → ℕ} (ha : Primrec a) (hq : Primrec q)
    (ha' : Primrec a') (hq' : Primrec q') (hn : Primrec n) (hc : Primrec c) (hd : Primrec d) :
    PrimrecPred fun x => Far (a x) (q x) (a' x) (q' x) (n x) (c x) (d x) := by
  have h1 : Primrec fun x => (a x + 1) * (q' x + 1) + (q x + 1) * (a' x + 1) :=
    Primrec.nat_add.comp (primrec_mul_succ ha hq') (primrec_mul_succ hq ha')
  have h2 : Primrec fun x => ((a x + 1) * (q' x + 1) + (q x + 1) * (a' x + 1)) * 2 ^ n x :=
    Primrec.nat_mul.comp h1 (primrec_two_pow hn)
  have h3 : Primrec fun x => (q x + 1) * (q' x + 1) * 1 :=
    Primrec.nat_mul.comp (primrec_mul_succ hq hq') (Primrec.const 1)
  have h4 : Primrec fun x => (((a x + 1) * (q' x + 1) + (q x + 1) * (a' x + 1)) * 2 ^ n x +
      (q x + 1) * (q' x + 1) * 1) * (d x + 1) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp h2 h3) (Primrec.succ.comp hd)
  have h5 : Primrec fun x => c x * ((q x + 1) * (q' x + 1) * 2 ^ n x) :=
    Primrec.nat_mul.comp hc
      (Primrec.nat_mul.comp (primrec_mul_succ hq hq') (primrec_two_pow hn))
  exact (Primrec.nat_le.comp h4 h5).of_eq fun _ => Iff.rfl

theorem re_far {b b' : α → BallIndex} {n : α → ℕ} {g : α → ℕ × ℕ} (hb : Primrec b)
    (hb' : Primrec b') (hn : Primrec n) (hg : Computable g) :
    REPred fun x =>
      Far (b x).2.1 (b x).2.2 (b' x).2.1 (b' x).2.2 (n x) (g x).1 (g x).2 := by
  have h1 : Primrec fun t : α × ℕ × ℕ => (b t.1).2 := Primrec.snd.comp (hb.comp Primrec.fst)
  have h2 : Primrec fun t : α × ℕ × ℕ => (b' t.1).2 := Primrec.snd.comp (hb'.comp Primrec.fst)
  have h3 : PrimrecPred fun t : α × ℕ × ℕ =>
      Far (b t.1).2.1 (b t.1).2.2 (b' t.1).2.1 (b' t.1).2.2 (n t.1) t.2.1 t.2.2 :=
    primrecPred_far (Primrec.fst.comp h1) (Primrec.snd.comp h1) (Primrec.fst.comp h2)
      (Primrec.snd.comp h2) (hn.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact (re_comp (f := fun x : α => (x, g x)) (re_of_primrec h3)
    (Computable.pair Computable.id hg)).of_eq fun _ => Iff.rfl

theorem primrec_centres {β γ δ ε : Type*} [Primcodable β] [Primcodable γ] [Primcodable δ]
    [Primcodable ε] :
    Primrec fun r : ((α × β) × γ × δ) × ε => (r.1.1.1, r.1.2.1, r.2) :=
  Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

end Far

theorem sum_le_iff (a q a' q' n c d : ℕ) :
    ((a : ℝ) + 1) / ((q : ℝ) + 1) + ((a' : ℝ) + 1) / ((q' : ℝ) + 1) + (1 / 2) ^ n ≤
        (c : ℝ) / ((d : ℝ) + 1) ↔ Far a q a' q' n c d := by
  unfold Far
  have h1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((q' : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((q : ℝ) + 1) * ((q' : ℝ) + 1) ≠ 0 := mul_ne_zero h1 h2
  have h4 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [one_div_pow, div_add_div _ _ h1 h2, div_add_div _ _ h3 h4,
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

section Codes

variable {M : Type*} [MetricSpace M] (C : ComputableMetric M)

/-- The algorithm of the metric shows that the balls number `q.1` and `q.2` are disjoint. -/
def Apart (q : BallIndex × BallIndex) : Prop :=
  ∃ n : ℕ, Far q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2 n (C.approx (q.1.1, q.2.1, n)).1
    (C.approx (q.1.1, q.2.1, n)).2

theorem computable_approx_centres : Computable fun r : (BallIndex × BallIndex) × ℕ =>
    C.approx (r.1.1.1, r.1.2.1, r.2) :=
  C.computable_approx.comp (Primrec.to_comp primrec_centres)

theorem re_apart : REPred (Apart C) := by
  have h := re_far (b := fun r : (BallIndex × BallIndex) × ℕ => r.1.1) (b' := fun r => r.1.2)
    (n := fun r => r.2) (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
    (computable_approx_centres C)
  exact (re_exists (p := fun (q : BallIndex × BallIndex) (n : ℕ) =>
    Far q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2 n (C.approx (q.1.1, q.2.1, n)).1
      (C.approx (q.1.1, q.2.1, n)).2) h).of_eq fun _ => Iff.rfl

variable {C}

theorem not_mem_of_apart {b b' : BallIndex} (h : Apart C (b, b')) {y : M} (hy : y ∈ C.ball b)
    (hy' : y ∈ C.ball b') : False := by
  obtain ⟨n, hn⟩ := h
  have h1 := (sum_le_iff b.2.1 b.2.2 b'.2.1 b'.2.2 n (C.approx (b.1, b'.1, n)).1
    (C.approx (b.1, b'.1, n)).2).2 hn
  have h2 := abs_le.1 (C.abs_sub_le b.1 b'.1 n)
  have h3 : dist y (C.pt b.1) < ((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1) := hy
  have h4 : dist y (C.pt b'.1) < ((b'.2.1 : ℝ) + 1) / ((b'.2.2 : ℝ) + 1) := hy'
  have h5 := dist_triangle_left (C.pt b.1) (C.pt b'.1) y
  linarith [h2.1, h2.2]

theorem apart_of_lt {b b' : BallIndex}
    (h : ((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1) + ((b'.2.1 : ℝ) + 1) / ((b'.2.2 : ℝ) + 1) <
      dist (C.pt b.1) (C.pt b'.1)) : Apart C (b, b') := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (dist (C.pt b.1) (C.pt b'.1) - (((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1) +
      ((b'.2.1 : ℝ) + 1) / ((b'.2.2 : ℝ) + 1))) / 2 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := abs_le.1 (C.abs_sub_le b.1 b'.1 n)
  refine ⟨n, (sum_le_iff b.2.1 b.2.2 b'.2.1 b'.2.2 n (C.approx (b.1, b'.1, n)).1
    (C.approx (b.1, b'.1, n)).2).1 ?_⟩
  linarith [h2.1, h2.2]

theorem mem_small_ball {i q : ℕ} {y : M} :
    y ∈ C.ball (i, 0, q) ↔ dist y (C.pt i) < 1 / ((q : ℝ) + 1) := by
  change dist y (C.pt i) < (((0 : ℕ) : ℝ) + 1) / ((q : ℝ) + 1) ↔ _
  rw [Nat.cast_zero, zero_add]

/-- A compact set can be covered by finitely many small basic balls that come close to it. -/
theorem exists_cover {A : Set M} (hA : IsCompact A) (q : ℕ) :
    ∃ l : List BallIndex, (∀ y ∈ A, ∃ b ∈ l, y ∈ C.ball b) ∧
      ∀ b ∈ l, b.2 = (0, q) ∧ ∃ y ∈ A, dist y (C.pt b.1) < 1 / ((q : ℝ) + 1) := by
  have hq : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
  obtain ⟨t, ht, hfin, hcov⟩ := hA.elim_finite_subcover_image
    (b := {i : ℕ | ∃ y ∈ A, dist y (C.pt i) < 1 / ((q : ℝ) + 1)})
    (c := fun i => C.ball (i, 0, q)) (fun i _ => Metric.isOpen_ball) (fun y hy => by
      obtain ⟨i, hi⟩ := C.dense.exists_dist_lt y hq
      exact Set.mem_iUnion₂.2 ⟨i, ⟨y, hy, hi⟩, mem_small_ball.2 hi⟩)
  refine ⟨hfin.toFinset.toList.map fun i => (i, 0, q), fun y hy => ?_, fun b hb => ?_⟩
  · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (hcov hy)
    exact ⟨(i, 0, q), List.mem_map.2 ⟨i, Finset.mem_toList.2 (hfin.mem_toFinset.2 hi), rfl⟩, hyi⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ⟨rfl, ht (hfin.mem_toFinset.1 (Finset.mem_toList.1 hi))⟩

/-- A map into `M` is continuous if the preimages of the basic balls are open. -/
theorem continuous_of_balls {Y : Type*} [TopologicalSpace Y] {f : Y → M}
    (h : ∀ m, IsOpen (f ⁻¹' C.ball m)) : Continuous f := by
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU (f x) hx
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨i, hi⟩ := C.dense.exists_dist_lt (f x) (show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity)
  refine Filter.mem_of_superset ((h (i, 0, q)).mem_nhds (mem_small_ball.2 hi)) fun y hy => hεU ?_
  have h1 : dist (f y) (C.pt i) < 1 / ((q : ℝ) + 1) := mem_small_ball.1 hy
  have h2 := dist_triangle_right (f y) (f x) (C.pt i)
  exact Metric.mem_ball.2 (by linarith)

/-! ### Codes of clopen sets -/

/-- A pair of finite lists of basic balls. -/
abbrev ClopenCode := List BallIndex × List BallIndex

variable (C) {X : Type*} (e : X → M)

/-- The point `x` of `X`, seen in `M` by the map `e`, lies in one of the balls in `l`. -/
def Hit (l : List BallIndex) (x : X) : Prop := ∃ b ∈ l, e x ∈ C.ball b

/-- The two lists together cover `X`, and the balls of the first list are visibly far from the
balls of the second list. -/
def Good (P : ClopenCode) : Prop :=
  (∀ x, Hit C e (P.1 ++ P.2) x) ∧ ∀ b ∈ P.1, ∀ b' ∈ P.2, Apart C (b, b')

variable {C e}

theorem hit_append {l l' : List BallIndex} {x : X} :
    Hit C e (l ++ l') x ↔ Hit C e l x ∨ Hit C e l' x := by
  constructor
  · rintro ⟨b, hb, hx⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact Or.inl ⟨b, hb, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  · rintro (⟨b, hb, hx⟩ | ⟨b, hb, hx⟩)
    · exact ⟨b, List.mem_append.2 (Or.inl hb), hx⟩
    · exact ⟨b, List.mem_append.2 (Or.inr hb), hx⟩

theorem Good.hit_snd_iff {P : ClopenCode} (h : Good C e P) (x : X) :
    Hit C e P.2 x ↔ ¬ Hit C e P.1 x := by
  constructor
  · rintro ⟨b', hb', hx'⟩ ⟨b, hb, hx⟩
    exact not_mem_of_apart (h.2 b hb b' hb') hx hx'
  · exact (hit_append.1 (h.1 x)).resolve_left

theorem re_good (hcov : REPred fun l => ∀ x, Hit C e l x) : REPred (Good C e) := by
  have h1 : REPred fun q : List BallIndex × BallIndex => ∀ b' ∈ q.1, Apart C (q.2, b') :=
    re_forall_mem (p := fun b' b => Apart C (b, b'))
      (re_comp (re_apart C) (Computable.snd.pair Computable.fst))
  have h2 : REPred fun q : List BallIndex × List BallIndex =>
      ∀ b ∈ q.1, ∀ b' ∈ q.2, Apart C (b, b') :=
    re_forall_mem (p := fun b L => ∀ b' ∈ L, Apart C (b, b'))
      (re_comp h1 (Computable.snd.pair Computable.fst))
  have h3 : REPred fun q : List BallIndex × List BallIndex => ∀ x, Hit C e (q.1 ++ q.2) x :=
    re_comp hcov (Primrec.list_append.comp Primrec.fst Primrec.snd).to_comp
  exact re_and h3 h2

section Topological

variable [TopologicalSpace X]

theorem isOpen_hit (he : Continuous e) (l : List BallIndex) : IsOpen {x | Hit C e l x} := by
  have h : {x | Hit C e l x} = ⋃ b ∈ {b | b ∈ l}, e ⁻¹' C.ball b := by
    ext x
    constructor
    · rintro ⟨b, hb, hx⟩
      exact Set.mem_iUnion₂.2 ⟨b, hb, hx⟩
    · intro hx
      obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨b, hb, hx⟩
  rw [h]
  exact isOpen_biUnion fun b _ => Metric.isOpen_ball.preimage he

theorem Good.isClopen (he : Continuous e) {P : ClopenCode} (h : Good C e P) :
    IsClopen {x | Hit C e P.1 x} := by
  refine ⟨isOpen_compl_iff.1 ?_, isOpen_hit he P.1⟩
  have h1 : {x | Hit C e P.1 x}ᶜ = {x | Hit C e P.2 x} := Set.ext fun x => (h.hit_snd_iff x).symm
  rw [h1]
  exact isOpen_hit he P.2

/-- **Every clopen set has a code.** -/
theorem exists_good [CompactSpace X] (he : Continuous e) (hi : Function.Injective e) {A : Set X}
    (hA : IsClopen A) : ∃ P, Good C e P ∧ ∀ x, x ∈ A ↔ Hit C e P.1 x := by
  have hc1 : IsCompact (e '' A) := hA.isClosed.isCompact.image he
  have hc2 : IsCompact (e '' Aᶜ) := hA.compl.isClosed.isCompact.image he
  have hd : Disjoint (e '' A) (e '' Aᶜ) :=
    (Set.disjoint_image_iff hi).2 disjoint_compl_right
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings hc1 hc2.isClosed
  have hsep : ∀ y ∈ e '' A, ∀ z ∈ e '' Aᶜ, δ ≤ dist y z := by
    intro y hy z hz
    by_contra h
    exact Set.disjoint_left.1 hdis (Metric.self_subset_thickening hδ _ hy)
      (Metric.mem_thickening_iff.2 ⟨z, hz, not_le.1 h⟩)
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < δ / 8 by linarith)
  obtain ⟨l1, h1, h1'⟩ := exists_cover (C := C) hc1 q
  obtain ⟨l2, h2, h2'⟩ := exists_cover (C := C) hc2 q
  have hgood : Good C e (l1, l2) := by
    refine ⟨fun x => hit_append.2 ?_, fun b hb b' hb' => apart_of_lt ?_⟩
    · by_cases hx : x ∈ A
      · exact Or.inl (h1 (e x) ⟨x, hx, rfl⟩)
      · exact Or.inr (h2 (e x) ⟨x, hx, rfl⟩)
    · obtain ⟨hb2, y, hy, hyd⟩ := h1' b hb
      obtain ⟨hb2', z, hz, hzd⟩ := h2' b' hb'
      have e1 : b.2.1 = 0 := congrArg Prod.fst hb2
      have e2 : b.2.2 = q := congrArg Prod.snd hb2
      have e3 : b'.2.1 = 0 := congrArg Prod.fst hb2'
      have e4 : b'.2.2 = q := congrArg Prod.snd hb2'
      rw [e1, e2, e3, e4, Nat.cast_zero, zero_add]
      have h3 := hsep y hy z hz
      have h4 := dist_triangle4 y (C.pt b.1) (C.pt b'.1) z
      rw [dist_comm (C.pt b'.1) z] at h4
      linarith
  refine ⟨(l1, l2), hgood, fun x => ⟨fun hx => h1 (e x) ⟨x, hx, rfl⟩, fun hx => ?_⟩⟩
  by_contra hxA
  exact (hgood.hit_snd_iff x).1 (h2 (e x) ⟨x, hxA, rfl⟩) hx

/-- For a computable map `a` a program can confirm: every point lies in a ball of the first list,
or its image lies in a ball of the second list. -/
theorem re_preimage_cover [CompactSpace X] (he : Continuous e)
    (hcov : REPred fun l => ∀ x, Hit C e l x) {a : X → X} {I : BallIndex × BallIndex → Prop}
    (hI : REPred I) (hIa : ∀ m x, e (a x) ∈ C.ball m ↔ ∃ b, I (m, b) ∧ e x ∈ C.ball b) :
    REPred fun q : List BallIndex × List BallIndex =>
      ∀ x, Hit C e q.1 x ∨ Hit C e q.2 (a x) := by
  refine (re_search (K := fun l => ∀ x, Hit C e l x) hI hcov).of_eq fun q => ?_
  constructor
  · rintro ⟨l, hl, hc⟩ x
    obtain ⟨b, hb, hx⟩ := hc x
    rcases hl b hb with h | ⟨m, hm, h⟩
    · exact Or.inl ⟨b, h, hx⟩
    · exact Or.inr ⟨m, hm, (hIa m x).2 ⟨b, h, hx⟩⟩
  · intro h
    obtain ⟨t, ht, hfin, hc⟩ := (isCompact_univ (X := X)).elim_finite_subcover_image
      (b := {b : BallIndex | b ∈ q.1 ∨ ∃ m, m ∈ q.2 ∧ I (m, b)})
      (c := fun b => e ⁻¹' C.ball b) (fun b _ => Metric.isOpen_ball.preimage he) (fun x _ => by
        rcases h x with ⟨b, hb, hx⟩ | ⟨m, hm, hx⟩
        · exact Set.mem_iUnion₂.2 ⟨b, Or.inl hb, hx⟩
        · obtain ⟨b, hb, hx⟩ := (hIa m x).1 hx
          exact Set.mem_iUnion₂.2 ⟨b, Or.inr ⟨m, hm, hb⟩, hx⟩)
    refine ⟨hfin.toFinset.toList, fun b hb => ht (hfin.mem_toFinset.1 (Finset.mem_toList.1 hb)),
      fun x => ?_⟩
    obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.1 (hc (Set.mem_univ x))
    exact ⟨b, Finset.mem_toList.2 (hfin.mem_toFinset.2 hb), hx⟩

end Topological

/-- Two covering conditions together say that the map `f` takes the clopen set with code `P` to
the clopen set with code `Q`, and its complement to the complement. -/
theorem cross_iff {P Q : ClopenCode} (hP : Good C e P) (hQ : Good C e Q) (f : X → X) :
    ((∀ x, Hit C e P.2 x ∨ Hit C e Q.1 (f x)) ∧ ∀ x, Hit C e P.1 x ∨ Hit C e Q.2 (f x)) ↔
      ∀ x, Hit C e P.1 x ↔ Hit C e Q.1 (f x) := by
  constructor
  · rintro ⟨h1, h2⟩ x
    constructor
    · intro hx
      exact (h1 x).resolve_left fun h => (hP.hit_snd_iff x).1 h hx
    · intro hx
      by_contra h
      exact (hQ.hit_snd_iff _).1 ((h2 x).resolve_left h) hx
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : Hit C e P.1 x
      · exact Or.inr ((h x).1 hx)
      · exact Or.inl ((hP.hit_snd_iff x).2 hx)
    · by_cases hx : Hit C e P.1 x
      · exact Or.inl hx
      · exact Or.inr ((hQ.hit_snd_iff _).2 fun h' => hx ((h x).2 h'))

/-! ### The action on codes -/

section Action

variable {G : Type*} [Group G] [MulAction G X] {N : ℕ} {a : Fin N → G}

variable (C e a) in
/-- The letter `t.1` takes the clopen set with code `t.2.1` to the one with code `t.2.2`. -/
def Step (t : (Fin N × Bool) × ClopenCode × ClopenCode) : Prop :=
  Good C e t.2.1 ∧ Good C e t.2.2 ∧
    ∀ x : X, Hit C e t.2.1.1 x ↔ Hit C e t.2.2.1 (letterValue a t.1 • x)

theorem re_step (hgood : REPred (Good C e))
    (hpre : ∀ i, REPred fun q : List BallIndex × List BallIndex =>
      ∀ x : X, Hit C e q.1 x ∨ Hit C e q.2 (a i • x)) : REPred (Step C e a) := by
  have hfin : REPred fun r : Fin N × List BallIndex × List BallIndex =>
      ∀ x : X, Hit C e r.2.1 x ∨ Hit C e r.2.2 (a r.1 • x) :=
    re_fin (p := fun i (q : List BallIndex × List BallIndex) =>
      ∀ x : X, Hit C e q.1 x ∨ Hit C e q.2 (a i • x)) hpre
  have ci : Computable fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.1.1 :=
    Computable.fst.comp Computable.fst
  have cb : Computable fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.1.2 :=
    Computable.snd.comp Computable.fst
  have cP : Computable fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.2.1 :=
    Computable.fst.comp Computable.snd
  have cQ : Computable fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.2.2 :=
    Computable.snd.comp Computable.snd
  have h1 : REPred fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.1.2 = true ∧
      (∀ x : X, Hit C e t.2.1.2 x ∨ Hit C e t.2.2.1 (a t.1.1 • x)) ∧
        ∀ x : X, Hit C e t.2.1.1 x ∨ Hit C e t.2.2.2 (a t.1.1 • x) :=
    re_and (re_eq cb (Computable.const true)) (re_and
      (re_comp hfin (ci.pair ((Computable.snd.comp cP).pair (Computable.fst.comp cQ))))
      (re_comp hfin (ci.pair ((Computable.fst.comp cP).pair (Computable.snd.comp cQ)))))
  have h2 : REPred fun t : (Fin N × Bool) × ClopenCode × ClopenCode => t.1.2 = false ∧
      (∀ x : X, Hit C e t.2.2.2 x ∨ Hit C e t.2.1.1 (a t.1.1 • x)) ∧
        ∀ x : X, Hit C e t.2.2.1 x ∨ Hit C e t.2.1.2 (a t.1.1 • x) :=
    re_and (re_eq cb (Computable.const false)) (re_and
      (re_comp hfin (ci.pair ((Computable.snd.comp cQ).pair (Computable.fst.comp cP))))
      (re_comp hfin (ci.pair ((Computable.fst.comp cQ).pair (Computable.snd.comp cP)))))
  refine (re_and (re_comp hgood cP) (re_and (re_comp hgood cQ) (re_or h1 h2))).of_eq fun t => ?_
  obtain ⟨⟨i, b⟩, P, Q⟩ := t
  refine and_congr_right fun hP => and_congr_right fun hQ => ?_
  have hP' : Good C e P := hP
  have hQ' : Good C e Q := hQ
  cases b with
  | true =>
    change (true = true ∧ _) ∨ (true = false ∧ _) ↔
      ∀ x : X, Hit C e P.1 x ↔ Hit C e Q.1 (a i • x)
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (cross_iff hP' hQ' fun x => a i • x).1 h
      · exact absurd h (by decide)
    · intro h
      exact Or.inl ⟨rfl, (cross_iff hP' hQ' fun x => a i • x).2 h⟩
  | false =>
    change (false = true ∧ _) ∨ (false = false ∧ _) ↔
      ∀ x : X, Hit C e P.1 x ↔ Hit C e Q.1 ((a i)⁻¹ • x)
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · intro x
        have h3 := (cross_iff hQ' hP' fun x => a i • x).1 h ((a i)⁻¹ • x)
        rw [smul_inv_smul] at h3
        exact h3.symm
    · intro h
      refine Or.inr ⟨rfl, (cross_iff hQ' hP' fun x => a i • x).2 fun x => ?_⟩
      have h3 := h (a i • x)
      rw [inv_smul_smul] at h3
      exact h3.symm

/-- A chain of steps describes the action of the value of a word. -/
theorem chain_sound {w : Word N} {P Q : ClopenCode} (hP : Good C e P)
    (h : Chain (Step C e a) w P Q) :
    Good C e Q ∧ ∀ x : X, Hit C e P.1 x ↔ Hit C e Q.1 (wordValue a w • x) := by
  induction w generalizing Q with
  | nil =>
    have h' : P = Q := h
    rw [← h']
    refine ⟨hP, fun x => ?_⟩
    rw [wordValue_nil, one_smul]
  | cons p w ih =>
    obtain ⟨R, hR, -, hQ, hstep⟩ := h
    refine ⟨hQ, fun x => ?_⟩
    rw [wordValue_cons, mul_smul]
    exact ((ih hR).2 x).trans (hstep (wordValue a w • x))

/-- If the action is continuous, then there is a chain of steps for every word. -/
theorem exists_chain [TopologicalSpace X] [CompactSpace X] (he : Continuous e)
    (hi : Function.Injective e) (hact : ∀ g : G, Continuous fun x : X => g • x) (w : Word N)
    {P : ClopenCode} (hP : Good C e P) : ∃ Q, Chain (Step C e a) w P Q := by
  induction w with
  | nil => exact ⟨P, rfl⟩
  | cons p w ih =>
    obtain ⟨R, hR⟩ := ih
    have hRg := (chain_sound hP hR).1
    obtain ⟨Q, hQ, hQR⟩ := exists_good (C := C) he hi
      ((hRg.isClopen he).preimage (hact (letterValue a p)⁻¹))
    refine ⟨Q, R, hR, hRg, hQ, fun x => ?_⟩
    have h1 := hQR (letterValue a p • x)
    rw [Set.mem_preimage, inv_smul_smul] at h1
    exact h1

/-- The search, for an effective system that is given by a map `e` into a computable metric
space. -/
theorem re_invariant_clopen_aux [TopologicalSpace X] [CompactSpace X] (he : Continuous e)
    (hi : Function.Injective e) (hcov : REPred fun l => ∀ x, Hit C e l x)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hact : ∀ g : G, Continuous fun x : X => g • x)
    (hcomp : ∀ i, ∃ I : BallIndex × BallIndex → Prop, REPred I ∧
      ∀ m (x : X), e (a i • x) ∈ C.ball m ↔ ∃ b, I (m, b) ∧ e x ∈ C.ball b)
    {k : ℕ} (s : Fin k → G) {u : ℕ → Word k} (hu : Computable u) {V₁ V₂ V₃ : Set X}
    (h₁ : IsClopen V₁) (h₂ : IsClopen V₂) (h₃ : IsClopen V₃) :
    REPred fun n => ∃ B : Set X, IsClopen B ∧ (∀ (g : G) (x : X), g • x ∈ B ↔ x ∈ B) ∧
      (∀ x ∈ V₁, (wordValue s (u n))⁻¹ • x ∈ V₂ → x ∈ B) ∧ ∀ x ∈ V₃, x ∉ B := by
  have hgood : REPred (Good C e) := re_good hcov
  have hstep : REPred (Step C e a) := by
    refine re_step hgood fun i => ?_
    obtain ⟨I, hI, hIa⟩ := hcomp i
    exact re_preimage_cover (a := fun x : X => a i • x) he hcov hI hIa
  -- words in the letters `s` are translated into words in the letters `a`
  choose W hW using fun p : Fin k × Bool => exists_word (s := a) ha (letterValue s p)
  have htr : ∀ w : Word k, wordValue a (w.flatMap W) = wordValue s w := by
    intro w
    induction w with
    | nil => rfl
    | cons p w ih => rw [List.flatMap_cons, wordValue_append, hW, ih, wordValue_cons]
  have ptr : Primrec fun w : Word k => w.flatMap W :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite W).comp Primrec.snd).to₂
  obtain ⟨P₁, g₁, hV₁⟩ := exists_good (C := C) he hi h₁
  obtain ⟨P₂, g₂, hV₂⟩ := exists_good (C := C) he hi h₂
  obtain ⟨P₃, g₃, hV₃⟩ := exists_good (C := C) he hi h₃
  -- the search: `t.1` is a code of the invariant set `B`, and `t.2` is a code of `g V₂`
  have r1 : REPred fun r : ℕ × ClopenCode × ClopenCode => Good C e r.2.1 :=
    re_comp hgood (Computable.fst.comp Computable.snd)
  have r2 : REPred fun r : ℕ × ClopenCode × ClopenCode =>
      ∀ i ∈ List.finRange N, Step C e a ((i, true), r.2.1, r.2.1) := by
    have h := re_forall_mem (p := fun (i : Fin N) (B : ClopenCode) => Step C e a ((i, true), B, B))
      (re_comp hstep ((Computable.fst.pair (Computable.const true)).pair
        (Computable.snd.pair Computable.snd)))
    exact re_comp h ((Computable.const (List.finRange N)).pair
      (Computable.fst.comp Computable.snd))
  have r3 : REPred fun r : ℕ × ClopenCode × ClopenCode =>
      Chain (Step C e a) ((u r.1).flatMap W) P₂ r.2.2 :=
    re_comp (re_chain hstep) (((ptr.to_comp.comp hu).comp Computable.fst).pair
      ((Computable.const P₂).pair (Computable.snd.comp Computable.snd)))
  have r4 : REPred fun r : ℕ × ClopenCode × ClopenCode =>
      ∀ x, Hit C e (P₁.2 ++ r.2.2.2 ++ r.2.1.1) x :=
    re_comp hcov (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const P₁.2)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).to_comp
  have r5 : REPred fun r : ℕ × ClopenCode × ClopenCode => ∀ x, Hit C e (P₃.2 ++ r.2.1.2) x :=
    re_comp hcov (Primrec.list_append.comp (Primrec.const P₃.2)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to_comp
  refine (re_exists (p := fun (n : ℕ) (t : ClopenCode × ClopenCode) =>
    Good C e t.1 ∧ (∀ i ∈ List.finRange N, Step C e a ((i, true), t.1, t.1)) ∧
      Chain (Step C e a) ((u n).flatMap W) P₂ t.2 ∧
      (∀ x, Hit C e (P₁.2 ++ t.2.2 ++ t.1.1) x) ∧ ∀ x, Hit C e (P₃.2 ++ t.1.2) x)
    (re_and r1 (re_and r2 (re_and r3 (re_and r4 r5))))).of_eq fun n => ?_
  constructor
  · rintro ⟨⟨B, Q⟩, hB, hinv, hch, hc1, hc2⟩
    obtain ⟨hQ, hQ'⟩ := chain_sound g₂ hch
    have hinv' : ∀ (g : G) (x : X), Hit C e B.1 (g • x) ↔ Hit C e B.1 x := by
      intro g
      have hg : g ∈ Subgroup.closure (Set.range a) := by
        rw [ha]
        exact Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        exact fun x => ((hinv i (List.mem_finRange i)).2.2 x).symm
      | one =>
        intro x
        rw [one_smul]
      | mul g h _ _ hg hh =>
        intro x
        rw [mul_smul]
        exact (hg _).trans (hh x)
      | inv g _ hg =>
        intro x
        have h := hg (g⁻¹ • x)
        rw [smul_inv_smul] at h
        exact h.symm
    refine ⟨{x | Hit C e B.1 x}, Good.isClopen he hB, hinv', fun x hx hx' => ?_, fun x hx hxB => ?_⟩
    · rcases hit_append.1 (hc1 x) with h | h
      · rcases hit_append.1 h with h | h
        · exact absurd ((hV₁ x).1 hx) ((g₁.hit_snd_iff x).1 h)
        · have h4 := (hQ' _).1 ((hV₂ _).1 hx')
          rw [htr, smul_inv_smul] at h4
          exact absurd h4 ((hQ.hit_snd_iff x).1 h)
      · exact h
    · rcases hit_append.1 (hc2 x) with h | h
      · exact (g₃.hit_snd_iff x).1 h ((hV₃ x).1 hx)
      · exact (Good.hit_snd_iff hB x).1 h hxB
  · rintro ⟨B', hB', hinv, hV, hV'⟩
    obtain ⟨B, hB, hBB⟩ := exists_good (C := C) he hi hB'
    obtain ⟨Q, hch⟩ := exists_chain (a := a) he hi hact ((u n).flatMap W) g₂
    obtain ⟨hQ, hQ'⟩ := chain_sound g₂ hch
    refine ⟨(B, Q), hB, fun i _ => ⟨hB, hB, fun x => ?_⟩, hch, fun x => ?_, fun x => ?_⟩
    · exact (hBB x).symm.trans ((hinv (a i) x).symm.trans (hBB _))
    · by_cases hx1 : x ∈ V₁
      · by_cases hx2 : (wordValue s (u n))⁻¹ • x ∈ V₂
        · exact hit_append.2 (Or.inr ((hBB x).1 (hV x hx1 hx2)))
        · refine hit_append.2 (Or.inl (hit_append.2 (Or.inr ((hQ.hit_snd_iff x).2 fun h => ?_))))
          refine hx2 ((hV₂ _).2 ((hQ' _).2 ?_))
          rw [htr, smul_inv_smul]
          exact h
      · exact hit_append.2 (Or.inl (hit_append.2 (Or.inl ((g₁.hit_snd_iff x).2 fun h =>
          hx1 ((hV₁ x).2 h)))))
    · by_cases hx3 : x ∈ V₃
      · exact hit_append.2 (Or.inr ((hB.hit_snd_iff x).2 fun h => hV' x hx3 ((hBB x).2 h)))
      · exact hit_append.2 (Or.inl ((g₃.hit_snd_iff x).2 fun h => hx3 ((hV₃ x).2 h)))

end Action

end Codes

/-- **The search theorem.** Let `V₁, V₂, V₃` be clopen subsets of an effective dynamical system.
A program can confirm for the element `g`, which is given by a word, that some invariant clopen
set contains `V₁ ∩ g V₂` and does not meet `V₃`. -/
theorem re_invariant_clopen {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (hX : IsEDS G X) {k : ℕ} (s : Fin k → G) {u : ℕ → Word k} (hu : Computable u)
    {V₁ V₂ V₃ : Set X} (h₁ : IsClopen V₁) (h₂ : IsClopen V₂) (h₃ : IsClopen V₃) :
    REPred fun n => ∃ B : Set X, IsClopen B ∧ (∀ (g : G) (x : X), g • x ∈ B ↔ x ∈ B) ∧
      (∀ x ∈ V₁, (wordValue s (u n))⁻¹ • x ∈ V₂ → x ∈ B) ∧ ∀ x ∈ V₃, x ∉ B := by
  obtain ⟨M, instM, C, K, φ, S, ⟨hK, hcov⟩, hS, hcomp⟩ := hX
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : CompactSpace X := φ.symm.compactSpace
  haveI : T2Space X := φ.symm.t2Space
  have he : IsEmbedding fun x : X => (φ x : M) := IsEmbedding.subtypeVal.comp φ.isEmbedding
  have hcov' : REPred fun l => ∀ x, Hit C (fun x : X => (φ x : M)) l x := by
    refine hcov.of_eq fun l => ⟨fun h x => ?_, fun h y hy => ?_⟩
    · obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.1 (h (φ x).2)
      exact ⟨b, hb, hx⟩
    · obtain ⟨b, hb, hx⟩ := h (φ.symm ⟨y, hy⟩)
      have hx' : (φ (φ.symm ⟨y, hy⟩) : M) ∈ C.ball b := hx
      rw [φ.apply_symm_apply] at hx'
      exact Set.mem_iUnion₂.2 ⟨b, hb, hx'⟩
  have hrange : Set.range (fun i : Fin S.card => (S.equivFin.symm i : G)) = (S : Set G) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hg
      exact ⟨S.equivFin ⟨g, hg⟩, congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨g, hg⟩)⟩
  have ha : Subgroup.closure (Set.range fun i : Fin S.card => (S.equivFin.symm i : G)) = ⊤ := by
    rw [hrange]
    exact hS
  have hcomp' : ∀ i : Fin S.card, ∃ I : BallIndex × BallIndex → Prop, REPred I ∧
      ∀ m (x : X), (φ ((S.equivFin.symm i : G) • x) : M) ∈ C.ball m ↔
        ∃ b, I (m, b) ∧ (φ x : M) ∈ C.ball b := by
    intro i
    obtain ⟨I, hI, h⟩ := hcomp (S.equivFin.symm i : G) (S.equivFin.symm i).2
    refine ⟨I, hI, fun m x => ?_⟩
    have h' : (φ ((S.equivFin.symm i : G) • φ.symm (φ x)) : M) ∈ C.ball m ↔
        ∃ b, I (m, b) ∧ (φ x : M) ∈ C.ball b := h m (φ x)
    rw [φ.symm_apply_apply] at h'
    exact h'
  have hgen : ∀ i : Fin S.card, Continuous fun x : X => (S.equivFin.symm i : G) • x := by
    intro i
    obtain ⟨I, -, hIa⟩ := hcomp' i
    refine he.continuous_iff.2 (continuous_of_balls (C := C) fun m => ?_)
    have h : ((fun x : X => (φ x : M)) ∘ fun x : X => (S.equivFin.symm i : G) • x) ⁻¹' C.ball m =
        ⋃ b ∈ {b | I (m, b)}, (fun x : X => (φ x : M)) ⁻¹' C.ball b := by
      ext x
      refine (hIa m x).trans ⟨?_, fun hx => ?_⟩
      · rintro ⟨b, hb, hx⟩
        exact Set.mem_iUnion₂.2 ⟨b, hb, hx⟩
      · obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨b, hb, hx⟩
    rw [h]
    exact isOpen_biUnion fun b _ => Metric.isOpen_ball.preimage he.continuous
  have hact : ∀ g : G, Continuous fun x : X => g • x := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range fun i : Fin S.card => (S.equivFin.symm i : G)) := by
      rw [ha]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact hgen i
    | one => exact continuous_id.congr fun x => (one_smul G x).symm
    | mul g h _ _ hg hh => exact (hg.comp hh).congr fun x => (mul_smul g h x).symm
    | inv g _ hg =>
      exact Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := (MulAction.toPerm g : Equiv.Perm X)) hg
  exact re_invariant_clopen_aux (C := C) he.continuous he.injective hcov' ha hact hcomp' s hu
    h₁ h₂ h₃

end EffectiveDynamics

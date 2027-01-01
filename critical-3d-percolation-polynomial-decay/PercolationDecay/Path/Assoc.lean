/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Net
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Conditional positive association of the two clusters

The theorem of J. van den Berg, O. Häggström and J. Kahn (Random Structures
Algorithms 29, 2006, Theorem 2.1, for percolation): given that `X` is not
connected to `Y`, two events that increase with the open cluster of `X` and
decrease with the open cluster of `Y` are positively correlated. The proof
resamples the edges away from `X`, then the edges away from `Y`, and repeats.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Harris inequality for two increasing functions with values in `[0, 1]`. -/
theorem harris {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hf : Monotone f) (hg : Monotone g) :
    ex p f * ex p g ≤ ex p (fun ω => f ω * g ω) := by
  have hmod : ∀ a b : E → Bool, wt p a * wt p b ≤ wt p (a ⊓ b) * wt p (a ⊔ b) := by
    intro a b
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine le_of_eq (prod_congr rfl fun e _ => ?_)
    have h1 : (a ⊓ b) e = (a e && b e) := rfl
    have h2 : (a ⊔ b) e = (a e || b e) := rfl
    rw [h1, h2]
    cases a e <;> cases b e <;> simp [mul_comm]
  have h := fkg f g (wt p) (fun ω => wt_nonneg hp ω) hf0 hg0 hf hg hmod
  rw [sum_wt, one_mul] at h
  exact h

/-- Harris inequality for two decreasing functions with values in `[0, 1]`. -/
theorem harris_anti {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (hf1 : ∀ ω, f ω ≤ 1) (hg1 : ∀ ω, g ω ≤ 1) (hf : Antitone f) (hg : Antitone g) :
    ex p f * ex p g ≤ ex p (fun ω => f ω * g ω) := by
  have h := harris hp (f := fun ω => 1 - f ω) (g := fun ω => 1 - g ω)
    (fun ω => by linarith [hf1 ω]) (fun ω => by linarith [hg1 ω])
    (fun a b hab => by have := hf hab; simp only; linarith)
    (fun a b hab => by have := hg hab; simp only; linarith)
  have e : (fun ω => (1 - f ω) * (1 - g ω))
      = fun ω => (1 - f ω - g ω) + f ω * g ω := by
    funext ω; ring
  rw [e, ex_add, ex_sub, ex_sub, ex_sub, ex_sub, ex_const] at h
  nlinarith [h]

variable (ends : E → V × V)

/-- `v` is connected to the set `X`. -/
def Reach (X : Set V) (ω : E → Bool) (v : V) : Prop := ∃ x ∈ X, Conn ends ω x v

/-- The edge belongs to the open cluster of `X`. -/
def InCluster (X : Set V) (ω : E → Bool) (e : E) : Prop :=
  ω e = true ∧ Reach ends X ω (ends e).1

/-- The edge has an end in the cluster of `X`. -/
def Touch (X : Set V) (ω : E → Bool) (e : E) : Prop :=
  Reach ends X ω (ends e).1 ∨ Reach ends X ω (ends e).2

/-- No open path from `X` to `Y`. -/
def Sep (X Y : Set V) (ω : E → Bool) : Prop := ∀ y ∈ Y, ¬ Reach ends X ω y

/-- Keep the edges that touch the cluster of `X`, take the others from `ω'`. -/
noncomputable def merge (X : Set V) (ω ω' : E → Bool) : E → Bool :=
  fun e => if Touch ends X ω e then ω e else ω' e

variable {ends} {X Y : Set V} {ω ω' : E → Bool}

theorem reach_step {v w : V} (h : Reach ends X ω v) (a : Adj ends ω v w) :
    Reach ends X ω w := by
  obtain ⟨x, hx, c⟩ := h
  exact ⟨x, hx, c.tail a⟩

theorem touch_of_adj {v w : V} {e : E} (h : Reach ends X ω v)
    (he : ends e = (v, w) ∨ ends e = (w, v)) : Touch ends X ω e := by
  rcases he with he | he
  · exact Or.inl (by rw [he]; exact h)
  · exact Or.inr (by rw [he]; exact h)

theorem reach_merge (ω' : E → Bool) (v : V) :
    Reach ends X (merge ends X ω ω') v ↔ Reach ends X ω v := by
  constructor
  · rintro ⟨x, hx, c⟩
    induction c with
    | refl => exact ⟨x, hx, .refl _ _ _⟩
    | @tail b c _ a ih =>
      obtain ⟨e, he, hee⟩ := a
      have ht : Touch ends X ω e := touch_of_adj ih hee
      rw [merge, if_pos ht] at he
      exact reach_step ih ⟨e, he, hee⟩
  · rintro ⟨x, hx, c⟩
    have : Reach ends X ω v ∧ Reach ends X (merge ends X ω ω') v := by
      induction c with
      | refl => exact ⟨⟨x, hx, .refl _ _ _⟩, ⟨x, hx, .refl _ _ _⟩⟩
      | @tail b c _ a ih =>
        obtain ⟨e, he, hee⟩ := a
        have ht : Touch ends X ω e := touch_of_adj ih.1 hee
        refine ⟨reach_step ih.1 ⟨e, he, hee⟩, reach_step ih.2 ⟨e, ?_, hee⟩⟩
        rw [merge, if_pos ht]
        exact he
    exact this.2

theorem touch_merge (ω' : E → Bool) (e : E) :
    Touch ends X (merge ends X ω ω') e ↔ Touch ends X ω e := by
  unfold Touch
  rw [reach_merge, reach_merge]

theorem sep_merge (ω' : E → Bool) :
    Sep ends X Y (merge ends X ω ω') ↔ Sep ends X Y ω := by
  unfold Sep
  simp only [reach_merge]

theorem inCluster_merge (ω' : E → Bool) (e : E) :
    InCluster ends X (merge ends X ω ω') e ↔ InCluster ends X ω e := by
  unfold InCluster
  rw [reach_merge]
  refine and_congr_left fun h => ?_
  have ht : Touch ends X ω e := Or.inl h
  rw [merge, if_pos ht]

theorem sep_symm : Sep ends X Y ω ↔ Sep ends Y X ω := by
  constructor
  · rintro h x hx ⟨y, hy, c⟩
    exact h y hy ⟨x, hx, c.symm⟩
  · rintro h y hy ⟨x, hx, c⟩
    exact h x hx ⟨y, hy, c.symm⟩

/-- The expectation of `h` on the event of separation. -/
noncomputable def sepEx (ends : E → V × V) (X Y : Set V) (p : E → ℝ)
    (h : (E → Bool) → ℝ) : ℝ :=
  ex p fun ω => ind (Sep ends X Y ω) * h ω

/-- Resampling the edges away from `X` keeps the law given separation. -/
theorem sepEx_resample (p : E → ℝ) (h : (E → Bool) → ℝ) :
    sepEx ends X Y p (fun ω => ex p fun ω' => h (merge ends X ω ω'))
      = sepEx ends X Y p h := by
  let φ : (E → Bool) × (E → Bool) → (E → Bool) × (E → Bool) :=
    fun q => (merge ends X q.1 q.2,
      fun e => if Touch ends X q.1 e then q.2 e else q.1 e)
  have hφ : Function.Involutive φ := by
    intro q
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · by_cases ht : Touch ends X q.1 e
      · simp only [φ, merge, if_pos ht, if_pos ((touch_merge _ _).2 ht)]
      · have ht' : ¬ Touch ends X (merge ends X q.1 q.2) e :=
          fun c => ht ((touch_merge _ _).1 c)
        simp only [φ]
        rw [merge, if_neg ht', if_neg ht]
    · by_cases ht : Touch ends X q.1 e
      · simp only [φ, if_pos ((touch_merge _ _).2 ht), if_pos ht]
      · have ht' : ¬ Touch ends X (merge ends X q.1 q.2) e :=
          fun c => ht ((touch_merge _ _).1 c)
        simp only [φ, if_neg ht', merge, if_neg ht]
  have hwt : ∀ q : (E → Bool) × (E → Bool),
      wt p (φ q).1 * wt p (φ q).2 = wt p q.1 * wt p q.2 := by
    intro q
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases ht : Touch ends X q.1 e
    · simp only [φ, merge, if_pos ht]
    · simp only [φ, merge, if_neg ht, mul_comm]
  let F : (E → Bool) × (E → Bool) → ℝ :=
    fun q => wt p q.1 * wt p q.2 * (ind (Sep ends X Y q.1) * h q.1)
  have key : ∑ q, F (φ q) = ∑ q, F q := Equiv.sum_comp hφ.toPerm F
  have lhs : sepEx ends X Y p (fun ω => ex p fun ω' => h (merge ends X ω ω'))
      = ∑ q, F (φ q) := by
    rw [sepEx, ex, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ex, mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have hs : Sep ends X Y (merge ends X a b) = Sep ends X Y a :=
      propext (sep_merge b)
    have hw := hwt (a, b)
    simp only [F]
    rw [hw]
    simp only [φ, hs]
    ring
  have rhs : sepEx ends X Y p h = ∑ q, F q := by
    rw [sepEx, ex, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have : ∑ b, F (a, b) = (wt p a * (ind (Sep ends X Y a) * h a)) * ∑ b, wt p b := by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by simp only [F]; ring
    rw [this, sum_wt, mul_one]
  rw [lhs, rhs, key]

/-- A larger cluster of `X` and fewer edges elsewhere give a smaller cluster
of `Y`. -/
theorem cluster_merge_anti {ω₁ ω₁' : E → Bool}
    (hs : Sep ends X Y ω) (hs' : Sep ends X Y ω')
    (hX : ∀ e, InCluster ends X ω e → InCluster ends X ω' e)
    (h1 : ∀ e, ω₁' e = true → ω₁ e = true) (e : E)
    (he : InCluster ends Y (merge ends X ω' ω₁') e) :
    InCluster ends Y (merge ends X ω ω₁) e := by
  have hreach : ∀ v, Reach ends X ω v → Reach ends X ω' v := by
    rintro v ⟨x, hx, c⟩
    have : Reach ends X ω v ∧ Reach ends X ω' v := by
      induction c with
      | refl => exact ⟨⟨x, hx, .refl _ _ _⟩, ⟨x, hx, .refl _ _ _⟩⟩
      | @tail b c _ a ih =>
        obtain ⟨f, hf, hfe⟩ := a
        have h1r : Reach ends X ω (ends f).1 := by
          rcases hfe with h | h
          · rw [h]; exact ih.1
          · rw [h]; exact reach_step ih.1 ⟨f, hf, Or.inr h⟩
        have hf' := hX f ⟨hf, h1r⟩
        exact ⟨reach_step ih.1 ⟨f, hf, hfe⟩, reach_step ih.2 ⟨f, hf'.1, hfe⟩⟩
    exact this.2
  have hsm : Sep ends X Y (merge ends X ω' ω₁') := (sep_merge _).2 hs'
  -- an open edge at a vertex of the new cluster of `Y` is open before, too
  have hedge : ∀ v w f, Reach ends Y (merge ends X ω' ω₁') v →
      merge ends X ω' ω₁' f = true → (ends f = (v, w) ∨ ends f = (w, v)) →
      merge ends X ω ω₁ f = true := by
    intro v w f hv hf hfe
    have hnot : ∀ u, Reach ends Y (merge ends X ω' ω₁') u → ¬ Reach ends X ω' u := by
      rintro u ⟨y, hy, c⟩ hu
      have hu' := (reach_merge (X := X) ω₁' u).2 hu
      obtain ⟨x, hx, c'⟩ := hu'
      exact hsm y hy ⟨x, hx, c'.trans c.symm⟩
    have hw : Reach ends Y (merge ends X ω' ω₁') w := reach_step hv ⟨f, hf, hfe⟩
    have ht' : ¬ Touch ends X ω' f := by
      intro ht
      rcases hfe with h | h <;> rcases ht with ht | ht <;> rw [h] at ht
      · exact hnot _ hv ht
      · exact hnot _ hw ht
      · exact hnot _ hw ht
      · exact hnot _ hv ht
    have ht : ¬ Touch ends X ω f := fun ht =>
      ht' (ht.imp (hreach _) (hreach _))
    rw [merge, if_neg ht]
    rw [merge, if_neg ht'] at hf
    exact h1 _ hf
  have hmove : ∀ v, Reach ends Y (merge ends X ω' ω₁') v →
      Reach ends Y (merge ends X ω ω₁) v := by
    rintro v ⟨y, hy, c⟩
    have : Reach ends Y (merge ends X ω' ω₁') v ∧
        Reach ends Y (merge ends X ω ω₁) v := by
      induction c with
      | refl => exact ⟨⟨y, hy, .refl _ _ _⟩, ⟨y, hy, .refl _ _ _⟩⟩
      | @tail b c _ a ih =>
        obtain ⟨f, hf, hfe⟩ := a
        exact ⟨reach_step ih.1 ⟨f, hf, hfe⟩,
          reach_step ih.2 ⟨f, hedge _ _ f ih.1 hf hfe, hfe⟩⟩
    exact this.2
  exact ⟨hedge _ (ends e).2 e he.2 he.1 (Or.inl rfl), hmove _ he.2⟩

/-- One step of the chain: resample away from `X`, then away from `Y`. -/
noncomputable def stepOp (ends : E → V × V) (X Y : Set V) (p : E → ℝ)
    (h : (E → Bool) → ℝ) (ω : E → Bool) : ℝ :=
  ex p fun ω₁ => ex p fun ω₂ => h (merge ends Y (merge ends X ω ω₁) ω₂)

theorem sepEx_stepOp (p : E → ℝ) (h : (E → Bool) → ℝ) :
    sepEx ends X Y p (stepOp ends X Y p h) = sepEx ends X Y p h := by
  have e1 := sepEx_resample (ends := ends) (X := X) (Y := Y) p
    (fun ω => ex p fun ω₂ => h (merge ends Y ω ω₂))
  have e2 := sepEx_resample (ends := ends) (X := Y) (Y := X) p h
  have hsep : ∀ f : (E → Bool) → ℝ, sepEx ends Y X p f = sepEx ends X Y p f := by
    intro f
    refine ex_congr fun ω _ => ?_
    rw [show Sep ends Y X ω = Sep ends X Y ω from propext sep_symm]
  rw [hsep, hsep] at e2
  exact e1.trans e2

/-- Monotonicity for the order "more in the cluster of `X`, less in that of `Y`",
on separated configurations. -/
def ClusterMono (ends : E → V × V) (X Y : Set V) (h : (E → Bool) → ℝ) : Prop :=
  ∀ ω ω', Sep ends X Y ω → Sep ends X Y ω' →
    (∀ e, InCluster ends X ω e → InCluster ends X ω' e) →
    (∀ e, InCluster ends Y ω' e → InCluster ends Y ω e) → h ω ≤ h ω'

/-- A function with values in `[0, 1]` that is monotone for this order. -/
def Good (ends : E → V × V) (X Y : Set V) (h : (E → Bool) → ℝ) : Prop :=
  (∀ ω, 0 ≤ h ω) ∧ (∀ ω, h ω ≤ 1) ∧ ClusterMono ends X Y h

theorem sep_step (ω₁ ω₂ : E → Bool) (hs : Sep ends X Y ω) :
    Sep ends X Y (merge ends Y (merge ends X ω ω₁) ω₂) :=
  sep_symm.1 ((sep_merge _).2 (sep_symm.1 ((sep_merge _).2 hs)))

/-- The new state is monotone in the old one and in the two fresh samples. -/
theorem step_mono {ω₁ ω₁' ω₂ ω₂' : E → Bool}
    (hs : Sep ends X Y ω) (hs' : Sep ends X Y ω')
    (hX : ∀ e, InCluster ends X ω e → InCluster ends X ω' e)
    (h1 : ∀ e, ω₁' e = true → ω₁ e = true)
    (h2 : ∀ e, ω₂ e = true → ω₂' e = true) {h : (E → Bool) → ℝ}
    (hh : ClusterMono ends X Y h) :
    h (merge ends Y (merge ends X ω ω₁) ω₂)
      ≤ h (merge ends Y (merge ends X ω' ω₁') ω₂') := by
  have ha : Sep ends X Y (merge ends X ω ω₁) := (sep_merge _).2 hs
  have ha' : Sep ends X Y (merge ends X ω' ω₁') := (sep_merge _).2 hs'
  have hY : ∀ e, InCluster ends Y (merge ends X ω' ω₁') e →
      InCluster ends Y (merge ends X ω ω₁) e :=
    fun e he => cluster_merge_anti hs hs' hX h1 e he
  refine hh _ _ (sep_step _ _ hs) (sep_step _ _ hs') (fun e he => ?_) (fun e he => ?_)
  · exact cluster_merge_anti (X := Y) (Y := X) (sep_symm.1 ha') (sep_symm.1 ha) hY h2 e he
  · rw [inCluster_merge] at he ⊢
    exact hY e he

theorem ex_unit {p : E → ℝ} (hp : IsProb p) {f : (E → Bool) → ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) : 0 ≤ ex p f ∧ ex p f ≤ 1 :=
  ⟨ex_nonneg hp h0,
    (ex_mono hp fun ω _ => h1 ω).trans_eq (ex_const p 1)⟩

theorem good_stepOp {p : E → ℝ} (hp : IsProb p) {h : (E → Bool) → ℝ}
    (hh : Good ends X Y h) : Good ends X Y (stepOp ends X Y p h) := by
  have u : ∀ ω ω₁, 0 ≤ ex p (fun ω₂ => h (merge ends Y (merge ends X ω ω₁) ω₂)) ∧
      ex p (fun ω₂ => h (merge ends Y (merge ends X ω ω₁) ω₂)) ≤ 1 :=
    fun ω ω₁ => ex_unit hp (fun _ => hh.1 _) (fun _ => hh.2.1 _)
  refine ⟨fun ω => (ex_unit hp (fun ω₁ => (u ω ω₁).1) fun ω₁ => (u ω ω₁).2).1,
    fun ω => (ex_unit hp (fun ω₁ => (u ω ω₁).1) fun ω₁ => (u ω ω₁).2).2, ?_⟩
  intro ω ω' hs hs' hX _
  exact ex_mono hp fun ω₁ _ => ex_mono hp fun ω₂ _ =>
    step_mono hs hs' hX (fun _ h => h) (fun _ h => h) hh.2.2

theorem stepOp_mul {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (hf : Good ends X Y f) (hg : Good ends X Y g) (hs : Sep ends X Y ω) :
    stepOp ends X Y p f ω * stepOp ends X Y p g ω
      ≤ stepOp ends X Y p (fun ω => f ω * g ω) ω := by
  have inner : ∀ ω₁,
      ex p (fun ω₂ => f (merge ends Y (merge ends X ω ω₁) ω₂))
        * ex p (fun ω₂ => g (merge ends Y (merge ends X ω ω₁) ω₂))
      ≤ ex p (fun ω₂ => f (merge ends Y (merge ends X ω ω₁) ω₂)
          * g (merge ends Y (merge ends X ω ω₁) ω₂)) := by
    intro ω₁
    have m : ∀ h : (E → Bool) → ℝ, ClusterMono ends X Y h →
        Monotone fun ω₂ => h (merge ends Y (merge ends X ω ω₁) ω₂) := by
      intro h hh a b hab
      exact step_mono hs hs (fun _ h => h) (fun _ h => h)
        (fun e he => le_antisymm le_top (he ▸ hab e)) hh
    exact harris hp (fun _ => hf.1 _) (fun _ => hg.1 _) (m f hf.2.2) (m g hg.2.2)
  have anti : ∀ h : (E → Bool) → ℝ, ClusterMono ends X Y h →
      Antitone fun ω₁ => ex p (fun ω₂ => h (merge ends Y (merge ends X ω ω₁) ω₂)) := by
    intro h hh a b hab
    exact ex_mono hp fun ω₂ _ => step_mono hs hs (fun _ h => h)
      (fun e he => le_antisymm le_top (he ▸ hab e)) (fun _ h => h) hh
  have outer := harris_anti hp
    (f := fun ω₁ => ex p (fun ω₂ => f (merge ends Y (merge ends X ω ω₁) ω₂)))
    (g := fun ω₁ => ex p (fun ω₂ => g (merge ends Y (merge ends X ω ω₁) ω₂)))
    (fun _ => (ex_unit hp (fun _ => hf.1 _) (fun _ => hf.2.1 _)).2)
    (fun _ => (ex_unit hp (fun _ => hg.1 _) (fun _ => hg.2.1 _)).2)
    (anti f hf.2.2) (anti g hg.2.2)
  exact outer.trans (ex_mono hp fun ω₁ _ => inner ω₁)

theorem good_iterate {p : E → ℝ} (hp : IsProb p) {h : (E → Bool) → ℝ}
    (hh : Good ends X Y h) (n : ℕ) : Good ends X Y ((stepOp ends X Y p)^[n] h) := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact good_stepOp hp ih

theorem sepEx_iterate (p : E → ℝ) (h : (E → Bool) → ℝ) (n : ℕ) :
    sepEx ends X Y p ((stepOp ends X Y p)^[n] h) = sepEx ends X Y p h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sepEx_stepOp, ih]

theorem iterate_mul {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (hf : Good ends X Y f) (hg : Good ends X Y g) (n : ℕ) :
    ∀ ω, Sep ends X Y ω →
      (stepOp ends X Y p)^[n] f ω * (stepOp ends X Y p)^[n] g ω
        ≤ (stepOp ends X Y p)^[n] (fun ω => f ω * g ω) ω := by
  induction n with
  | zero => intro ω _; exact le_rfl
  | succ n ih =>
    intro ω hs
    simp only [Function.iterate_succ_apply']
    refine (stepOp_mul hp (good_iterate hp hf n) (good_iterate hp hg n) hs).trans ?_
    refine ex_mono hp fun ω₁ _ => ex_mono hp fun ω₂ _ => ?_
    exact ih _ (sep_step _ _ hs)

/-- All edges closed. -/
def closed : E → Bool := fun _ => false

theorem merge_closed (hs : Sep ends X Y ω) :
    merge ends Y (merge ends X ω closed) closed = (closed : E → Bool) := by
  funext e
  show (if Touch ends Y (merge ends X ω closed) e then
    merge ends X ω closed e else false) = false
  split_ifs with hY
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    have hopen := hc
    unfold merge at hc
    split_ifs at hc with hX
    · have hsa : Sep ends X Y (merge ends X ω closed) := (sep_merge _).2 hs
      have hadj : Adj ends (merge ends X ω closed) (ends e).1 (ends e).2 :=
        ⟨e, hopen, Or.inl rfl⟩
      have hx1 : Reach ends X (merge ends X ω closed) (ends e).1 := by
        rcases hX with h | h
        · exact (reach_merge _ _).2 h
        · exact reach_step ((reach_merge _ _).2 h) hadj.symm
      have hy1 : Reach ends Y (merge ends X ω closed) (ends e).1 := by
        rcases hY with h | h
        · exact h
        · exact reach_step h hadj.symm
      obtain ⟨x, hx, cx⟩ := hx1
      obtain ⟨y, hy, cy⟩ := hy1
      exact hsa y hy ⟨x, hx, cx.trans cy.symm⟩
    · exact (Bool.false_ne_true hc).elim
  · rfl

theorem wt_closed_pos {p : E → ℝ} (hp1 : ∀ e, p e < 1) :
    0 < wt p (closed : E → Bool) :=
  prod_pos fun e _ => by
    simp only [closed, Bool.false_eq_true, if_false]
    linarith [hp1 e]

/-- The chain forgets its start at a geometric rate. -/
theorem iterate_osc {p : E → ℝ} (hp : IsProb p) {f : (E → Bool) → ℝ}
    (hf : Good ends X Y f) (n : ℕ) :
    ∃ m : ℝ, ∀ ω, Sep ends X Y ω →
      m ≤ (stepOp ends X Y p)^[n] f ω ∧
      (stepOp ends X Y p)^[n] f ω
        ≤ m + (1 - wt p (closed : E → Bool) * wt p (closed : E → Bool)) ^ n := by
  set δ := wt p (closed : E → Bool) * wt p (closed : E → Bool) with hδ
  induction n with
  | zero =>
    exact ⟨0, fun ω _ => ⟨hf.1 ω, by simpa using hf.2.1 ω⟩⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    set h := (stepOp ends X Y p)^[n] f with hh
    refine ⟨δ * h closed + (1 - δ) * m, fun ω hs => ?_⟩
    rw [Function.iterate_succ_apply']
    have key : ∀ g : (E → Bool) → ℝ,
        (∀ ω, Sep ends X Y ω → 0 ≤ g ω) → δ * g closed ≤ stepOp ends X Y p g ω := by
      intro g hg
      have inner : ∀ ω₁,
          0 ≤ ex p (fun ω₂ => g (merge ends Y (merge ends X ω ω₁) ω₂)) := by
        intro ω₁
        exact sum_nonneg fun ω₂ _ =>
          mul_nonneg (wt_nonneg hp _) (hg _ (sep_step _ _ hs))
      have h1 : wt p (closed : E → Bool)
            * ex p (fun ω₂ => g (merge ends Y (merge ends X ω closed) ω₂))
          ≤ stepOp ends X Y p g ω :=
        single_le_sum (f := fun ω₁ => wt p ω₁
          * ex p (fun ω₂ => g (merge ends Y (merge ends X ω ω₁) ω₂)))
          (fun ω₁ _ => mul_nonneg (wt_nonneg hp _) (inner ω₁)) (mem_univ closed)
      have h2 : wt p (closed : E → Bool)
            * g (merge ends Y (merge ends X ω closed) closed)
          ≤ ex p (fun ω₂ => g (merge ends Y (merge ends X ω closed) ω₂)) :=
        single_le_sum (f := fun ω₂ => wt p ω₂
          * g (merge ends Y (merge ends X ω closed) ω₂))
          (fun ω₂ _ => mul_nonneg (wt_nonneg hp _) (hg _ (sep_step _ _ hs)))
          (mem_univ closed)
      rw [merge_closed hs] at h2
      calc δ * g closed = wt p (closed : E → Bool) * (wt p closed * g closed) := by
            rw [hδ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (wt_nonneg hp _)
        _ ≤ _ := h1
    have lin : ∀ a b : ℝ, stepOp ends X Y p (fun ω => a + b * h ω) ω
        = a + b * stepOp ends X Y p h ω := by
      intro a b
      simp only [stepOp, ex_add, ex_mul_left, ex_const]
    have lo := key (fun ω => (-m) + 1 * h ω) fun ω hs => by linarith [(hm ω hs).1]
    have hi := key (fun ω => (m + (1 - δ) ^ n) + (-1) * h ω)
      fun ω hs => by linarith [(hm ω hs).2]
    rw [lin] at lo hi
    constructor
    · nlinarith [lo]
    · rw [pow_succ]
      nlinarith [hi]

theorem assoc_of_lt_one {p : E → ℝ} (hp : IsProb p) (hp1 : ∀ e, p e < 1)
    {f g : (E → Bool) → ℝ} (hf : Good ends X Y f) (hg : Good ends X Y g) :
    sepEx ends X Y p f * sepEx ends X Y p g
      ≤ sepEx ends X Y p (fun ω => f ω * g ω) * sepEx ends X Y p (fun _ => 1) := by
  set Z := sepEx ends X Y p (fun _ => 1) with hZ
  have hnn : ∀ h : (E → Bool) → ℝ, (∀ ω, Sep ends X Y ω → 0 ≤ h ω) →
      0 ≤ sepEx ends X Y p h := by
    intro h hh
    refine sum_nonneg fun ω _ => mul_nonneg (wt_nonneg hp _) ?_
    by_cases hs : Sep ends X Y ω
    · exact mul_nonneg (ind_nonneg _) (hh ω hs)
    · simp [ind_false hs]
  have hmono : ∀ h k : (E → Bool) → ℝ, (∀ ω, Sep ends X Y ω → h ω ≤ k ω) →
      sepEx ends X Y p h ≤ sepEx ends X Y p k := by
    intro h k hh
    refine ex_mono hp fun ω _ => ?_
    by_cases hs : Sep ends X Y ω
    · exact mul_le_mul_of_nonneg_left (hh ω hs) (ind_nonneg _)
    · simp [ind_false hs]
  have hconst : ∀ c : ℝ, sepEx ends X Y p (fun _ => c) = c * Z := by
    intro c
    rw [hZ, sepEx, sepEx, ← ex_mul_left]
    exact ex_congr fun ω _ => by ring
  have hZ0 : 0 ≤ Z := hnn _ fun _ _ => zero_le_one
  have hfg : 0 ≤ sepEx ends X Y p (fun ω => f ω * g ω) :=
    hnn _ fun ω _ => mul_nonneg (hf.1 ω) (hg.1 ω)
  rcases eq_or_lt_of_le hZ0 with hz | hz
  · have : sepEx ends X Y p f ≤ 0 := by
      have := hmono f (fun _ => 1) fun ω _ => hf.2.1 ω
      rw [← hZ, ← hz] at this
      exact this
    have f0 : sepEx ends X Y p f = 0 := le_antisymm this (hnn _ fun ω _ => hf.1 ω)
    rw [f0, ← hz]
    simp
  set δ := wt p (closed : E → Bool) * wt p (closed : E → Bool) with hδ
  have hw0 := wt_closed_pos (p := p) hp1
  have hw1 : wt p (closed : E → Bool) ≤ 1 := by
    rw [← sum_wt p]
    exact single_le_sum (fun ω _ => wt_nonneg hp ω) (mem_univ _)
  have hδ0 : 0 < δ := mul_pos hw0 hw0
  have hδ1 : δ ≤ 1 := mul_le_one₀ hw1 hw0.le hw1
  set a := sepEx ends X Y p f / Z with ha
  set b := sepEx ends X Y p g / Z with hb
  have bound : ∀ n : ℕ, max 0 (a - (1 - δ) ^ n) * max 0 (b - (1 - δ) ^ n) * Z
      ≤ sepEx ends X Y p (fun ω => f ω * g ω) := by
    intro n
    have low : ∀ h : (E → Bool) → ℝ, Good ends X Y h → ∀ ω, Sep ends X Y ω →
        max 0 (sepEx ends X Y p h / Z - (1 - δ) ^ n)
          ≤ (stepOp ends X Y p)^[n] h ω := by
      intro h hh ω hs
      refine max_le ((good_iterate hp hh n).1 ω) ?_
      obtain ⟨m, hm⟩ := iterate_osc hp hh n
      have hup := hmono _ (fun _ => m + (1 - δ) ^ n) fun ω hs => (hm ω hs).2
      rw [sepEx_iterate, hconst] at hup
      have : sepEx ends X Y p h / Z ≤ m + (1 - δ) ^ n := (div_le_iff₀ hz).2 hup
      linarith [(hm ω hs).1]
    have := hmono (fun _ => max 0 (a - (1 - δ) ^ n) * max 0 (b - (1 - δ) ^ n))
      ((stepOp ends X Y p)^[n] fun ω => f ω * g ω) fun ω hs =>
        (mul_le_mul (low f hf ω hs) (low g hg ω hs) (le_max_left _ _)
          ((good_iterate hp hf n).1 ω)).trans (iterate_mul hp hf hg n ω hs)
    rwa [hconst, sepEx_iterate] at this
  have lim : Filter.Tendsto (fun n : ℕ => (1 - δ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have lim' : ∀ c : ℝ, Filter.Tendsto (fun n : ℕ => max 0 (c - (1 - δ) ^ n))
      Filter.atTop (nhds (max 0 c)) := by
    intro c
    have := (tendsto_const_nhds (x := c)).sub lim
    rw [sub_zero] at this
    exact (tendsto_const_nhds (x := (0 : ℝ))).max this
  have final : max 0 a * max 0 b * Z ≤ sepEx ends X Y p (fun ω => f ω * g ω) :=
    le_of_tendsto' (((lim' a).mul (lim' b)).mul_const Z) bound
  have a0 : 0 ≤ a := div_nonneg (hnn _ fun ω _ => hf.1 ω) hz.le
  have b0 : 0 ≤ b := div_nonneg (hnn _ fun ω _ => hg.1 ω) hz.le
  rw [max_eq_right a0, max_eq_right b0] at final
  have e : a * b * Z * Z = sepEx ends X Y p f * sepEx ends X Y p g := by
    rw [ha, hb]; field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_right final hz.le

/-- **van den Berg–Häggström–Kahn.** -/
theorem assoc {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (hf : Good ends X Y f) (hg : Good ends X Y g) :
    sepEx ends X Y p f * sepEx ends X Y p g
      ≤ sepEx ends X Y p (fun ω => f ω * g ω) * sepEx ends X Y p (fun _ => 1) := by
  set c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hc
  have c01 : ∀ n, 0 ≤ c n ∧ c n < 1 := by
    intro n
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one h2]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos h2
    constructor <;> simp only [hc] <;> linarith
  have climit : Filter.Tendsto c Filter.atTop (nhds 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr fun n => ?_
    simp only [hc, Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have plim : Filter.Tendsto (fun n => fun e => c n * p e) Filter.atTop (nhds p) := by
    rw [tendsto_pi_nhds]
    intro e
    simpa using climit.mul_const (p e)
  have cont : ∀ h : (E → Bool) → ℝ,
      Filter.Tendsto (fun n => sepEx ends X Y (fun e => c n * p e) h) Filter.atTop
        (nhds (sepEx ends X Y p h)) :=
    fun h => ((continuous_ex _).tendsto p).comp plim
  refine le_of_tendsto_of_tendsto' ((cont f).mul (cont g))
    ((cont _).mul (cont _)) fun n => ?_
  refine assoc_of_lt_one (fun e => ?_) (fun e => ?_) hf hg
  · exact ⟨mul_nonneg (c01 n).1 (hp e).1,
      mul_le_one₀ (c01 n).2.le (hp e).1 (hp e).2⟩
  · calc c n * p e ≤ c n * 1 := mul_le_mul_of_nonneg_left (hp e).2 (c01 n).1
      _ < 1 := by rw [mul_one]; exact (c01 n).2

end PercolationDecay.Net

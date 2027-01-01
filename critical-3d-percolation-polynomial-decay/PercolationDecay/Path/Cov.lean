/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Colour

/-!
# A negative correlation between `T` meeting `S` and `y` being blue

Obtained from the van den Berg–Häggström–Kahn theorem on a larger network with
two new vertices, one joined to the red and one to the blue vertices.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem conn_closed {ends : E → V × V} {ω : E → Bool} {P : V → Prop}
    (hP : ∀ u v, Adj ends ω u v → P u → P v) {x y : V} (h : Conn ends ω x y)
    (hx : P x) : P y := by
  induction h with
  | refl => exact hx
  | tail _ a ih => exact hP _ _ a ih

theorem reach_of_inCluster {ends : E → V × V} {X : Set V} {ω ω' : E → Bool}
    (h : ∀ e, InCluster ends X ω e → ω' e = true) {v : V} (hv : Reach ends X ω v) :
    Reach ends X ω' v := by
  obtain ⟨x, hx, c⟩ := hv
  have : Reach ends X ω v ∧ Reach ends X ω' v := by
    induction c with
    | refl => exact ⟨⟨x, hx, .refl _ _ _⟩, ⟨x, hx, .refl _ _ _⟩⟩
    | @tail b c _ a ih =>
      obtain ⟨f, hf, hfe⟩ := a
      have h1 : Reach ends X ω (ends f).1 := by
        rcases hfe with h | h
        · rw [h]; exact ih.1
        · rw [h]; exact reach_step ih.1 ⟨f, hf, Or.inr h⟩
      exact ⟨reach_step ih.1 ⟨f, hf, hfe⟩, reach_step ih.2 ⟨f, h f ⟨hf, h1⟩, hfe⟩⟩
  exact this.2

section Aux

variable (ends : E → V × V)

/-- Two new vertices: `inr false` for red, `inr true` for blue. -/
def auxEnds : E ⊕ V × Bool → (V ⊕ Bool) × (V ⊕ Bool) :=
  Sum.elim (fun e => (.inl (ends e).1, .inl (ends e).2))
    (fun q => (.inl q.1, .inr q.2))

variable {ends}

theorem adj_aux {ω : E → Bool} {κ : V × Bool → Bool} {a b : V ⊕ Bool} :
    Adj (auxEnds ends) (Sum.elim ω κ) a b ↔
      (∃ u v, a = .inl u ∧ b = .inl v ∧ Adj ends ω u v) ∨
      (∃ u c, a = .inl u ∧ b = .inr c ∧ κ (u, c) = true) ∨
      (∃ u c, a = .inr c ∧ b = .inl u ∧ κ (u, c) = true) := by
  constructor
  · rintro ⟨e | ⟨u, c⟩, he, h⟩
    · left
      rcases h with h | h <;>
        simp only [auxEnds, Sum.elim_inl, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · exact ⟨_, _, rfl, rfl, e, he, Or.inl rfl⟩
      · exact ⟨_, _, rfl, rfl, e, he, Or.inr rfl⟩
    · right
      rcases h with h | h <;>
        simp only [auxEnds, Sum.elim_inr, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · exact Or.inl ⟨u, c, rfl, rfl, he⟩
      · exact Or.inr ⟨u, c, rfl, rfl, he⟩
  · rintro (⟨u, v, rfl, rfl, e, he, h⟩ | ⟨u, c, rfl, rfl, h⟩ | ⟨u, c, rfl, rfl, h⟩)
    · refine ⟨.inl e, he, ?_⟩
      rcases h with h | h
      · left; simp [auxEnds, h]
      · right; simp [auxEnds, h]
    · exact ⟨.inr (u, c), h, Or.inl rfl⟩
    · exact ⟨.inr (u, c), h, Or.inr rfl⟩

theorem conn_aux_inl {ω : E → Bool} {κ : V × Bool → Bool} {u v : V}
    (h : Conn ends ω u v) :
    Conn (auxEnds ends) (Sum.elim ω κ) (.inl u) (.inl v) := by
  induction h with
  | refl => exact .refl _ _ _
  | tail _ a ih =>
    exact ih.tail (adj_aux.2 (Or.inl ⟨_, _, rfl, rfl, a⟩))

end Aux

variable {ends : E → V × V} {ω : E → Bool} {S A T : Set V} {σ : V → Bool}

/-- The new edges that encode the colouring `σ`. -/
noncomputable def kap (S A : Set V) (σ : V → Bool) : V × Bool → Bool :=
  fun q => if q.2 then σ q.1 else decide ((q.1 ∈ S ∧ q.1 ∉ A) ∧ σ q.1 = false)

/-- The separation event of the larger network. -/
def AuxSep (ends : E → V × V) (A : Set V) (ω : E → Bool) (κ : V × Bool → Bool) : Prop :=
  Sep (auxEnds ends) (Sum.inl '' A ∪ {Sum.inr false}) {Sum.inr true} (Sum.elim ω κ)

theorem auxSep_iff_legal (hσ : ∀ v, σ v = true → v ∈ S ∧ v ∉ A) :
    AuxSep ends A ω (kap S A σ) ↔ Legal ends S A ω σ := by
  have kt : ∀ v, kap S A σ (v, true) = σ v := fun v => by simp [kap]
  have kf : ∀ v, kap S A σ (v, false) = true ↔ (v ∈ S ∧ v ∉ A) ∧ σ v = false :=
    fun v => by simp [kap]
  constructor
  · intro h
    have key : ∀ x ∈ (Sum.inl '' A ∪ {Sum.inr false} : Set (V ⊕ Bool)), ∀ v,
        σ v = true → ¬ Conn (auxEnds ends) (Sum.elim ω (kap S A σ)) x (.inl v) := by
      intro x hx v hv c
      have bedge : Adj (auxEnds ends) (Sum.elim ω (kap S A σ)) (.inl v) (.inr true) :=
        adj_aux.2 (Or.inr (Or.inl ⟨v, true, rfl, rfl, by rw [kt]; exact hv⟩))
      exact h (.inr true) rfl ⟨x, hx, c.tail bedge⟩
    refine ⟨fun v hv => (hσ v hv).1, fun v u hv c hu => ?_, fun v u hv c hu => ?_⟩
    · exact key (.inl u) (Or.inl ⟨u, hu, rfl⟩) v hv (conn_aux_inl c)
    · by_contra hc
      rw [Bool.not_eq_true] at hc
      have huA : u ∉ A := fun ha =>
        key (.inl u) (Or.inl ⟨u, ha, rfl⟩) v hv (conn_aux_inl c)
      have redge : Adj (auxEnds ends) (Sum.elim ω (kap S A σ)) (.inr false) (.inl u) :=
        adj_aux.2 (Or.inr (Or.inr ⟨u, false, rfl, rfl, (kf u).2 ⟨⟨hu, huA⟩, hc⟩⟩))
      exact key (.inr false) (Or.inr rfl) v hv
        ((Conn.refl _ _ _ |>.tail redge).trans (conn_aux_inl c))
  · rintro hl y hy ⟨x, hx, c⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    let P : V ⊕ Bool → Prop := Sum.elim
      (fun u => ¬ ∃ v, σ v = true ∧ Conn ends ω u v) (fun c => c = false)
    have hP : ∀ a b, Adj (auxEnds ends) (Sum.elim ω (kap S A σ)) a b → P a → P b := by
      intro a b hab ha
      rcases adj_aux.1 hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, c, rfl, rfl, hk⟩ |
        ⟨u, c, rfl, rfl, hk⟩
      · rintro ⟨w, hw, cw⟩
        exact ha ⟨w, hw, (Conn.refl _ _ _ |>.tail huv).trans cw⟩
      · cases c
        · rfl
        · rw [kt] at hk
          exact (ha ⟨u, hk, .refl _ _ _⟩).elim
      · simp only [P, Sum.elim_inr] at ha
        subst ha
        obtain ⟨⟨huS, _⟩, hu⟩ := (kf u).1 hk
        rintro ⟨w, hw, cw⟩
        have := hl.2.2 w u hw cw huS
        rw [hu] at this
        exact Bool.false_ne_true this
    have hx' : P x := by
      rcases hx with ⟨a, ha, rfl⟩ | rfl
      · rintro ⟨w, hw, cw⟩
        exact hl.2.1 w a hw cw ha
      · rfl
    have := conn_closed hP c hx'
    exact Bool.noConfusion this

theorem auxBlue_iff (hσ : ∀ v, σ v = true → v ∈ S ∧ v ∉ A)
    (hl : Legal ends S A ω σ) (y : V) :
    Reach (auxEnds ends) {Sum.inr true} (Sum.elim ω (kap S A σ)) (.inl y)
      ↔ Blue ends ω σ y := by
  have kt : ∀ v, kap S A σ (v, true) = σ v := fun v => by simp [kap]
  constructor
  · rintro ⟨x, hx, c⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    let P : V ⊕ Bool → Prop := Sum.elim (fun u => Blue ends ω σ u) (fun c => c = true)
    have hP : ∀ a b, Adj (auxEnds ends) (Sum.elim ω (kap S A σ)) a b → P a → P b := by
      intro a b hab ha
      rcases adj_aux.1 hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, c, rfl, rfl, hk⟩ |
        ⟨u, c, rfl, rfl, hk⟩
      · obtain ⟨w, hw, cw⟩ := ha
        exact ⟨w, hw, (Conn.refl _ _ _ |>.tail huv.symm).trans cw⟩
      · cases c
        · have hk' : (u ∈ S ∧ u ∉ A) ∧ σ u = false := by simpa [kap] using hk
          obtain ⟨w, hw, cw⟩ := ha
          have := hl.2.2 w u hw cw hk'.1.1
          rw [hk'.2] at this
          exact (Bool.false_ne_true this).elim
        · rfl
      · simp only [P, Sum.elim_inr] at ha
        subst ha
        rw [kt] at hk
        exact ⟨u, hk, .refl _ _ _⟩
    exact conn_closed hP c rfl
  · rintro ⟨v, hv, c⟩
    have bedge : Adj (auxEnds ends) (Sum.elim ω (kap S A σ)) (.inr true) (.inl v) :=
      adj_aux.2 (Or.inr (Or.inr ⟨v, true, rfl, rfl, by rw [kt]; exact hv⟩))
    exact ⟨_, rfl, (Conn.refl _ _ _ |>.tail bedge).trans (conn_aux_inl c.symm)⟩

/-- The weight of the two new edges at one vertex. -/
def vw (S A : Set V) (l : ℝ) (v : V) (b : Bool × Bool) : ℝ :=
  if v ∈ S ∧ v ∉ A then
    (if b.1 then (if b.2 then 0 else 1) else (if b.2 then 1 else l))
  else (if b.1 = false ∧ b.2 = false then 1 else 0)

/-- The weight of the new edges. -/
noncomputable def kw (S A : Set V) (l : ℝ) (κ : V × Bool → Bool) : ℝ :=
  ∏ v, vw S A l v (κ (v, false), κ (v, true))

/-- The sum over the new edges on the separation event. -/
noncomputable def auxSum (ends : E → V × V) (p : E → ℝ) (S A : Set V) (l : ℝ)
    (h : (E → Bool) → (V × Bool → Bool) → ℝ) : ℝ :=
  ∑ ω, wt p ω * ∑ κ : V × Bool → Bool, kw S A l κ * (ind (AuxSep ends A ω κ) * h ω κ)

theorem continuous_auxSum (p : E → ℝ) (h : (E → Bool) → (V × Bool → Bool) → ℝ) :
    Continuous fun l => auxSum ends p S A l h := by
  refine continuous_finsetSum _ fun ω _ => continuous_const.mul
    (continuous_finsetSum _ fun κ _ => Continuous.mul ?_ continuous_const)
  refine continuous_finsetProd _ fun v _ => ?_
  unfold vw
  split_ifs <;> first | exact continuous_const | exact continuous_id

/-- The larger network turns `auxSum` into a product measure. -/
theorem sepEx_aux (p : E → ℝ) {l : ℝ} (hl : 0 < l)
    (h : (E → Bool) → (V × Bool → Bool) → ℝ) :
    sepEx (auxEnds ends) (Sum.inl '' A ∪ {Sum.inr false}) {Sum.inr true}
        (Sum.elim p fun q => if q.1 ∈ S ∧ q.1 ∉ A then 1 / (1 + l) else 0)
        (fun ω' => h (ω' ∘ Sum.inl) (ω' ∘ Sum.inr))
      = (∏ v : V, if v ∈ S ∧ v ∉ A then l / (1 + l) ^ 2 else 1)
          * auxSum ends p S A l h := by
  have h1l : (1 + l) ≠ 0 := by positivity
  set q : V × Bool → ℝ := fun q => if q.1 ∈ S ∧ q.1 ∉ A then 1 / (1 + l) else 0 with hq
  have hwt : ∀ (ω : E → Bool) (κ : V × Bool → Bool),
      wt (Sum.elim p q) (Sum.elim ω κ) = wt p ω * wt q κ := by
    intro ω κ
    unfold wt
    rw [Fintype.prod_sum_type]
    rfl
  have hq' : ∀ (ω : E → Bool) (κ : V × Bool → Bool),
      wt q κ * ind (AuxSep ends A ω κ)
        = (∏ v : V, if v ∈ S ∧ v ∉ A then l / (1 + l) ^ 2 else 1)
            * (kw S A l κ * ind (AuxSep ends A ω κ)) := by
    intro ω κ
    by_cases hs : AuxSep ends A ω κ
    swap
    · simp [ind_false hs]
    rw [ind_true hs, mul_one, mul_one]
    unfold wt kw
    rw [Fintype.prod_prod_type, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    have nb : ¬ (κ (v, false) = true ∧ κ (v, true) = true) := by
      rintro ⟨hf, ht⟩
      have redge : Adj (auxEnds ends) (Sum.elim ω κ) (.inr false) (.inl v) :=
        adj_aux.2 (Or.inr (Or.inr ⟨v, false, rfl, rfl, hf⟩))
      have bedge : Adj (auxEnds ends) (Sum.elim ω κ) (.inl v) (.inr true) :=
        adj_aux.2 (Or.inr (Or.inl ⟨v, true, rfl, rfl, ht⟩))
      exact hs (.inr true) rfl
        ⟨.inr false, Or.inr rfl, (Conn.refl _ _ _ |>.tail redge).tail bedge⟩
    rw [Fintype.prod_bool]
    by_cases hv : v ∈ S ∧ v ∉ A
    · simp only [hq, if_pos hv, vw]
      cases hf : κ (v, false) <;> cases ht : κ (v, true)
      · simp only [Bool.false_eq_true, if_false]; field_simp; ring
      · simp only [Bool.false_eq_true, if_false, if_true]; field_simp; ring
      · simp only [Bool.false_eq_true, if_false, if_true]; field_simp; ring
      · exact (nb ⟨hf, ht⟩).elim
    · simp only [hq, if_neg hv, vw]
      cases κ (v, false) <;> cases κ (v, true) <;> simp
  rw [sepEx, ex, auxSum, mul_sum]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow E (V × Bool) Bool).symm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  have e : (Equiv.sumArrowEquivProdArrow E (V × Bool) Bool).symm (ω, κ)
      = Sum.elim ω κ := by
    funext x
    cases x <;> rfl
  rw [e, hwt]
  have := hq' ω κ
  unfold AuxSep at this ⊢
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  linear_combination (wt p ω * h ω κ) * this

/-- At `l = 0` the new edges are exactly the colourings. -/
theorem sum_kw_zero (ω : E → Bool) (G : (V × Bool → Bool) → ℝ) :
    ∑ κ : V × Bool → Bool, kw S A 0 κ * (ind (AuxSep ends A ω κ) * G κ)
      = ∑ σ : V → Bool, ind (Legal ends S A ω σ) * G (kap S A σ) := by
  let good : Finset (V → Bool) :=
    univ.filter fun σ => ∀ v, σ v = true → v ∈ S ∧ v ∉ A
  have rhs : ∑ σ : V → Bool, ind (Legal ends S A ω σ) * G (kap S A σ)
      = ∑ σ ∈ good, ind (Legal ends S A ω σ) * G (kap S A σ) := by
    refine (sum_subset (filter_subset _ _) fun σ _ hσ => ?_).symm
    rw [ind_false, zero_mul]
    intro hl
    refine hσ (mem_filter.2 ⟨mem_univ _, fun v hv => ⟨hl.1 v hv, ?_⟩⟩)
    exact hl.2.1 v v hv (.refl _ _ _)
  have kw1 : ∀ σ ∈ good, kw S A 0 (kap S A σ) = 1 := by
    intro σ hσ
    have hσ' := (mem_filter.1 hσ).2
    refine prod_eq_one fun v _ => ?_
    unfold vw kap
    by_cases hv : v ∈ S ∧ v ∉ A
    · cases hs : σ v <;> simp [hv]
    · have : σ v = false := by
        by_contra hc
        exact hv (hσ' v (by simpa using hc))
      simp [hv, this]
  have shape : ∀ κ : V × Bool → Bool, kw S A 0 κ ≠ 0 →
      (fun v => κ (v, true)) ∈ good ∧ kap S A (fun v => κ (v, true)) = κ := by
    intro κ hκ
    have hv : ∀ v, vw S A 0 v (κ (v, false), κ (v, true)) ≠ 0 :=
      fun v => (prod_ne_zero_iff.1 hκ) v (mem_univ _)
    constructor
    · refine mem_filter.2 ⟨mem_univ _, fun v ht => ?_⟩
      by_contra hc
      have := hv v
      simp only [vw, if_neg hc, ht] at this
      simp at this
    · funext ⟨v, c⟩
      cases c
      swap
      · simp [kap]
      have := hv v
      unfold vw at this
      unfold kap
      by_cases hs : v ∈ S ∧ v ∉ A
      · rw [if_pos hs] at this
        cases hf : κ (v, false) <;> cases ht : κ (v, true) <;>
          simp [hf, ht, hs] at this ⊢
      · rw [if_neg hs] at this
        cases hf : κ (v, false) <;> cases ht : κ (v, true) <;>
          simp [hf, ht, hs] at this ⊢
  rw [rhs]
  have lhs : ∑ κ : V × Bool → Bool, kw S A 0 κ * (ind (AuxSep ends A ω κ) * G κ)
      = ∑ κ ∈ good.image (kap S A),
          kw S A 0 κ * (ind (AuxSep ends A ω κ) * G κ) := by
    refine (sum_subset (subset_univ _) fun κ _ hκ => ?_).symm
    by_cases h0 : kw S A 0 κ = 0
    · rw [h0, zero_mul]
    · exact (hκ (mem_image.2 ⟨_, (shape κ h0).1, (shape κ h0).2⟩)).elim
  rw [lhs, sum_image]
  · refine sum_congr rfl fun σ hσ => ?_
    have e : ind (AuxSep ends A ω (kap S A σ)) = ind (Legal ends S A ω σ) :=
      congrArg ind (propext (auxSep_iff_legal (mem_filter.1 hσ).2))
    rw [kw1 σ hσ, one_mul, e]
  · intro a _ b _ hab
    funext v
    have := congrFun hab (v, true)
    simpa [kap] using this

/-- `T` meets `S` and `y` is blue are negatively correlated. -/
theorem cov_colour {p : E → ℝ} (hp : IsProb p) (hT : T ⊆ A) (y : V) :
    (∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        (ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) * ind (Blue ends ω σ y)))
      * (∑ ω, wt p ω * count ends S A ω)
    ≤ (∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s))
      * (∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        ind (Blue ends ω σ y)) := by
  set X : Set (V ⊕ Bool) := Sum.inl '' A ∪ {Sum.inr false} with hX
  set Y : Set (V ⊕ Bool) := {Sum.inr true} with hY
  set f : (E → Bool) → (V × Bool → Bool) → ℝ :=
    fun ω _ => ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) with hf
  set g : (E → Bool) → (V × Bool → Bool) → ℝ :=
    fun ω κ => ind (Reach (auxEnds ends) Y (Sum.elim ω κ) (.inl y)) with hg
  have ineq : ∀ l : ℝ, 0 < l →
      auxSum ends p S A l (fun ω κ => f ω κ * g ω κ) * auxSum ends p S A l (fun _ _ => 1)
        ≤ auxSum ends p S A l f * auxSum ends p S A l g := by
    intro l hl
    set p' : E ⊕ V × Bool → ℝ :=
      Sum.elim p fun q => if q.1 ∈ S ∧ q.1 ∉ A then 1 / (1 + l) else 0 with hp'
    have hp'' : IsProb p' := by
      rintro (e | q)
      · exact hp e
      · simp only [hp', Sum.elim_inr]
        split_ifs
        · refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          linarith
        · norm_num
    set F : (E ⊕ V × Bool → Bool) → ℝ := fun ω' => f (ω' ∘ Sum.inl) (ω' ∘ Sum.inr) with hF
    set H : (E ⊕ V × Bool → Bool) → ℝ := fun ω' => g (ω' ∘ Sum.inl) (ω' ∘ Sum.inr) with hH
    have Fg : Good (auxEnds ends) X Y F := by
      refine ⟨fun _ => ind_nonneg _, fun _ => ind_le_one _, fun a b _ _ hab _ => ?_⟩
      refine ind_mono fun ⟨t, ht, s, hs, c⟩ => ⟨t, ht, s, hs, ?_⟩
      have htX : Sum.inl t ∈ X := Or.inl ⟨t, hT ht, rfl⟩
      clear hs
      have : Reach (auxEnds ends) X a (.inl s) ∧
          Conn ends (b ∘ Sum.inl) t s := by
        induction c with
        | refl => exact ⟨⟨_, htX, .refl _ _ _⟩, .refl _ _ _⟩
        | @tail u v _ e ih =>
          obtain ⟨k, hk, hke⟩ := e
          have adj : Adj (auxEnds ends) a (.inl u) (.inl v) := by
            refine ⟨.inl k, hk, ?_⟩
            rcases hke with h | h
            · left; simp [auxEnds, h]
            · right; simp [auxEnds, h]
          have h1 : Reach (auxEnds ends) X a (auxEnds ends (.inl k)).1 := by
            rcases hke with h | h
            · simpa [auxEnds, h] using ih.1
            · simpa [auxEnds, h] using reach_step ih.1 adj
          have open_b := hab (.inl k) ⟨hk, h1⟩
          exact ⟨reach_step ih.1 adj, ih.2.tail ⟨k, open_b.1, hke⟩⟩
      exact this.2
    have Gg : Good (auxEnds ends) X Y (fun ω' => 1 - H ω') := by
      refine ⟨fun _ => sub_nonneg.2 (ind_le_one _),
        fun _ => sub_le_self _ (ind_nonneg _), fun a b _ _ _ hab => ?_⟩
      refine sub_le_sub_left (ind_mono fun h => ?_) _
      have e : ∀ c : E ⊕ V × Bool → Bool,
          Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) = c := fun c => Sum.elim_comp_inl_inr c
      simp only [e] at h ⊢
      exact reach_of_inCluster (fun k hk => (hab k hk).1) h
    have key := assoc hp'' Fg Gg
    have sub1 : sepEx (auxEnds ends) X Y p' (fun ω' => 1 - H ω')
        = sepEx (auxEnds ends) X Y p' (fun _ => 1) - sepEx (auxEnds ends) X Y p' H := by
      simp only [sepEx, mul_sub, ex_sub]
    have sub2 : sepEx (auxEnds ends) X Y p' (fun ω' => F ω' * (1 - H ω'))
        = sepEx (auxEnds ends) X Y p' F
          - sepEx (auxEnds ends) X Y p' (fun ω' => F ω' * H ω') := by
      simp only [sepEx, mul_sub, mul_one, ex_sub]
    rw [sub1, sub2] at key
    have key' : sepEx (auxEnds ends) X Y p' (fun ω' => F ω' * H ω')
          * sepEx (auxEnds ends) X Y p' (fun _ => 1)
        ≤ sepEx (auxEnds ends) X Y p' F * sepEx (auxEnds ends) X Y p' H := by
      nlinarith [key]
    have t1 := sepEx_aux (ends := ends) (S := S) (A := A) p hl (fun ω κ => f ω κ * g ω κ)
    have t2 := sepEx_aux (ends := ends) (S := S) (A := A) p hl (fun _ _ => 1)
    have t3 := sepEx_aux (ends := ends) (S := S) (A := A) p hl f
    have t4 := sepEx_aux (ends := ends) (S := S) (A := A) p hl g
    rw [← hX, ← hY, ← hp'] at t1 t2 t3 t4
    rw [show sepEx (auxEnds ends) X Y p' (fun ω' => F ω' * H ω') = _ from t1,
      show sepEx (auxEnds ends) X Y p' (fun _ => 1) = _ from t2,
      show sepEx (auxEnds ends) X Y p' F = _ from t3,
      show sepEx (auxEnds ends) X Y p' H = _ from t4] at key'
    set c := ∏ v : V, if v ∈ S ∧ v ∉ A then l / (1 + l) ^ 2 else 1 with hc
    have hc0 : 0 < c := by
      refine prod_pos fun v _ => ?_
      split_ifs
      · positivity
      · exact one_pos
    refine le_of_mul_le_mul_left ?_ (mul_pos hc0 hc0)
    nlinarith [key']
  have zero : auxSum ends p S A 0 (fun ω κ => f ω κ * g ω κ)
        * auxSum ends p S A 0 (fun _ _ => 1)
      ≤ auxSum ends p S A 0 f * auxSum ends p S A 0 g := by
    have lim : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have t : ∀ h : (E → Bool) → (V × Bool → Bool) → ℝ,
        Filter.Tendsto (fun n : ℕ => auxSum ends p S A (1 / ((n : ℝ) + 1)) h)
          Filter.atTop (nhds (auxSum ends p S A 0 h)) :=
      fun h => ((continuous_auxSum p h).tendsto 0).comp lim
    exact le_of_tendsto_of_tendsto' ((t _).mul (t _)) ((t _).mul (t _))
      fun n => ineq _ (by positivity)
  have conv : ∀ h : (E → Bool) → (V × Bool → Bool) → ℝ, auxSum ends p S A 0 h
      = ∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) * h ω (kap S A σ) :=
    fun h => sum_congr rfl fun ω _ => by rw [sum_kw_zero]
  have gσ : ∀ ω (σ : V → Bool), ind (Legal ends S A ω σ) * g ω (kap S A σ)
      = ind (Legal ends S A ω σ) * ind (Blue ends ω σ y) := by
    intro ω σ
    by_cases hl : Legal ends S A ω σ
    swap
    · simp [ind_false hl]
    have hσ : ∀ v, σ v = true → v ∈ S ∧ v ∉ A :=
      fun v hv => ⟨hl.1 v hv, hl.2.1 v v hv (.refl _ _ _)⟩
    congr 1
    exact congrArg ind (propext (auxBlue_iff hσ hl y))
  have e1 : auxSum ends p S A 0 (fun ω κ => f ω κ * g ω κ)
      = ∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        (ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) * ind (Blue ends ω σ y)) := by
    rw [conv]
    refine sum_congr rfl fun ω _ => congrArg _ (sum_congr rfl fun σ _ => ?_)
    have := gσ ω σ
    simp only [hf]
    linear_combination (ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s)) * this
  have e2 : auxSum ends p S A 0 (fun _ _ => 1)
      = ∑ ω, wt p ω * count ends S A ω := by
    rw [conv]
    simp only [mul_one, count]
  have e3 : auxSum ends p S A 0 f
      = ∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        ind (∃ t ∈ T, ∃ s ∈ S, Conn ends ω t s) := by
    rw [conv]
  have e4 : auxSum ends p S A 0 g
      = ∑ ω, wt p ω * ∑ σ : V → Bool, ind (Legal ends S A ω σ) *
        ind (Blue ends ω σ y) := by
    rw [conv]
    exact sum_congr rfl fun ω _ => congrArg _ (sum_congr rfl fun σ _ => gσ ω σ)
  rw [e1, e2, e3, e4] at zero
  exact zero

end PercolationDecay.Net

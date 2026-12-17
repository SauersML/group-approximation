import Mathlib

/-!
# Local collars give a collar

M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962), 331-341: a closed
subset `B` of a compact Hausdorff space `A` that has a collar near each of its points has a collar
(`exists_collar`).

The proof is the one of R. Connelly, *A new proof of Brown's collaring theorem*, Proc. Amer. Math. Soc. 27
(1971), 180-182. Attach a collar from outside: `Outer B` is the subspace of the points `(a, s)` of `A × ℝ` with
`0 ≤ s`, and `a ∈ B` or `s = 0`. A local collar `c` over `U ⊆ B` and the lines `{u} × [0, ∞)` form together
the lines `ψ (u, r)` with `-δ < r`, where `ψ (u, r) = (u, r)` for `0 ≤ r` and `ψ (u, r) = (c (u, -r), 0)` for
`r ≤ 0` (`exists_line`). Stretching these lines gives a homeomorphism of `Outer B` that sends `(b, s)` to
`(b, f b + s)` for all `b ∈ B` and `0 ≤ s`, for a function `f` with support in `U` (`exists_raise`). The
composition of finitely many of them does the same for a function `f` that is positive everywhere
(`exists_raises`). Its inverse pushes the part of the outer collar below `f` into `A`, and this is the collar
(`exists_collar_of_raises`).
-/

open Filter Topology Set

namespace Brown

/-! ### Two general lemmas -/

/-- A continuous map with a continuous inverse on an open set is an open embedding. -/
theorem isOpenEmbedding_of_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ψ : Y → X}
    (hψ : Continuous ψ) {O : Set X} (hO : IsOpen O) {q : O → Y} (hq : Continuous q) (h1 : ∀ y, ψ y ∈ O)
    (h2 : ∀ y, q ⟨ψ y, h1 y⟩ = y) (h3 : ∀ x : O, ψ (q x) = x) : IsOpenEmbedding ψ := by
  have hc : Continuous fun y => (⟨ψ y, h1 y⟩ : O) := hψ.subtype_mk h1
  have he : IsEmbedding (q ∘ fun y => (⟨ψ y, h1 y⟩ : O)) := by
    have e : (q ∘ fun y => (⟨ψ y, h1 y⟩ : O)) = id := funext h2
    rw [e]
    exact IsEmbedding.id
  refine ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hc hq he), ?_⟩
  have e : range ψ = O := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact h1 y
    · intro hx
      exact ⟨q ⟨x, hx⟩, h3 ⟨x, hx⟩⟩
  rw [e]
  exact hO

/-- A permutation of the domain of an open embedding, extended by the identity, is continuous if it is the
identity outside a closed set. -/
theorem continuous_viaEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ψ : Y → X}
    (hψ : IsOpenEmbedding ψ) (e : Equiv.Perm Y) (he : Continuous e) {Z : Set X} (hZ : IsClosed Z)
    (hZr : Z ⊆ range ψ) (hid : ∀ y, ψ y ∉ Z → e y = y) :
    Continuous (e.viaEmbedding ⟨ψ, hψ.injective⟩) := by
  have h1 : ∀ y, e.viaEmbedding ⟨ψ, hψ.injective⟩ (ψ y) = ψ (e y) := fun y =>
    Equiv.Perm.viaEmbedding_apply e ⟨ψ, hψ.injective⟩ y
  have h2 : ∀ x, x ∉ range ψ → e.viaEmbedding ⟨ψ, hψ.injective⟩ x = x := fun x hx =>
    Equiv.Perm.viaEmbedding_apply_of_notMem e ⟨ψ, hψ.injective⟩ x hx
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Z
  · obtain ⟨y, rfl⟩ := hZr hx
    refine hψ.continuousAt_iff.1 ?_
    have k : (e.viaEmbedding ⟨ψ, hψ.injective⟩) ∘ ψ = ψ ∘ e := funext h1
    rw [k]
    exact (hψ.continuous.comp he).continuousAt
  · refine continuousAt_id.congr ?_
    filter_upwards [hZ.isOpen_compl.mem_nhds hx] with z hz
    by_cases hr : z ∈ range ψ
    · obtain ⟨y, rfl⟩ := hr
      exact ((h1 y).trans (congrArg ψ (hid y hz))).symm
    · exact (h2 z hr).symm

/-- A homeomorphism of the domain of an open embedding extends by the identity if it is the identity outside
a closed set. -/
theorem exists_extend_of_eq_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ψ : Y → X}
    (hψ : IsOpenEmbedding ψ) (g : Y ≃ₜ Y) {Z : Set X} (hZ : IsClosed Z) (hZr : Z ⊆ range ψ)
    (hid : ∀ y, ψ y ∉ Z → g y = y) :
    ∃ G : X ≃ₜ X, (∀ y, G (ψ y) = ψ (g y)) ∧ ∀ x, x ∉ range ψ → G x = x := by
  have h1 : ∀ (e : Equiv.Perm Y) (y : Y), e.viaEmbedding ⟨ψ, hψ.injective⟩ (ψ y) = ψ (e y) := fun e y =>
    Equiv.Perm.viaEmbedding_apply e ⟨ψ, hψ.injective⟩ y
  have h2 : ∀ (e : Equiv.Perm Y) (x : X), x ∉ range ψ → e.viaEmbedding ⟨ψ, hψ.injective⟩ x = x := fun e x hx =>
    Equiv.Perm.viaEmbedding_apply_of_notMem e ⟨ψ, hψ.injective⟩ x hx
  have hid' : ∀ y, ψ y ∉ Z → g.symm y = y := fun y hy => (g.symm_apply_eq).2 (hid y hy).symm
  refine ⟨{ toFun := Equiv.Perm.viaEmbedding g.toEquiv ⟨ψ, hψ.injective⟩
            invFun := Equiv.Perm.viaEmbedding g.symm.toEquiv ⟨ψ, hψ.injective⟩
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            continuous_toFun := continuous_viaEmbedding hψ g.toEquiv g.continuous hZ hZr hid
            continuous_invFun := continuous_viaEmbedding hψ g.symm.toEquiv g.symm.continuous hZ hZr hid' },
    h1 g.toEquiv, h2 g.toEquiv⟩
  · by_cases hr : x ∈ range ψ
    · obtain ⟨y, rfl⟩ := hr
      rw [h1 g.toEquiv y, h1 g.symm.toEquiv]
      exact congrArg ψ (g.symm_apply_apply y)
    · rw [h2 g.toEquiv x hr, h2 g.symm.toEquiv x hr]
  · by_cases hr : x ∈ range ψ
    · obtain ⟨y, rfl⟩ := hr
      rw [h1 g.symm.toEquiv y, h1 g.toEquiv]
      exact congrArg ψ (g.apply_symm_apply y)
    · rw [h2 g.symm.toEquiv x hr, h2 g.toEquiv x hr]

/-! ### Stretching a line -/

/-- The homeomorphism of the line that fixes the points `r ≤ -ε` and sends `r ≥ 0` to `r + w * ε`. -/
noncomputable def up (ε w r : ℝ) : ℝ := min (max r (r + w * (r + ε))) (r + w * ε)

/-- The inverse of `up`. -/
noncomputable def down (ε w r : ℝ) : ℝ := max (min r ((r - w * ε) / (1 + w))) (r - w * ε)

section Line

variable {ε w r : ℝ}

theorem up_of_le (hε : 0 < ε) (hw : 0 ≤ w) (h : r ≤ -ε) : up ε w r = r := by
  have h1 : w * (r + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have h2 : 0 ≤ w * ε := mul_nonneg hw hε.le
  unfold up
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem up_mid (hw : 0 ≤ w) (h : -ε ≤ r) (h' : r ≤ 0) : up ε w r = r + w * (r + ε) := by
  have h1 : 0 ≤ w * (r + ε) := mul_nonneg hw (by linarith)
  have h2 : w * (r + ε) ≤ w * ε := mul_le_mul_of_nonneg_left (by linarith) hw
  unfold up
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem up_of_nonneg (hε : 0 < ε) (hw : 0 ≤ w) (h : 0 ≤ r) : up ε w r = r + w * ε := by
  have h1 : 0 ≤ w * (r + ε) := mul_nonneg hw (by linarith)
  have h2 : w * ε ≤ w * (r + ε) := mul_le_mul_of_nonneg_left (by linarith) hw
  unfold up
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]

theorem up_zero : up ε 0 r = r := by
  unfold up
  rw [zero_mul, zero_mul, add_zero, max_self, min_self]

theorem le_up (hε : 0 < ε) (hw : 0 ≤ w) : r ≤ up ε w r :=
  le_min (le_max_left _ _) (by linarith [mul_nonneg hw hε.le])

theorem down_of_le (hε : 0 < ε) (hw : 0 ≤ w) (h : r ≤ -ε) : down ε w r = r := by
  have h1 : w * (r + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have h2 : 0 ≤ w * ε := mul_nonneg hw hε.le
  have h3 : r ≤ (r - w * ε) / (1 + w) := (le_div_iff₀ (by linarith)).2 (by linarith)
  unfold down
  rw [min_eq_left h3, max_eq_left (by linarith)]

theorem down_mid (hw : 0 ≤ w) (h : -ε ≤ r) (h' : r ≤ w * ε) : down ε w r = (r - w * ε) / (1 + w) := by
  have h1 : 0 ≤ w * (r + ε) := mul_nonneg hw (by linarith)
  have h2 : w * (r - w * ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have h3 : (r - w * ε) / (1 + w) ≤ r := (div_le_iff₀ (by linarith)).2 (by linarith)
  have h4 : r - w * ε ≤ (r - w * ε) / (1 + w) := (le_div_iff₀ (by linarith)).2 (by linarith)
  unfold down
  rw [min_eq_right h3, max_eq_left h4]

theorem down_of_ge (hw : 0 ≤ w) (h : w * ε ≤ r) : down ε w r = r - w * ε := by
  have h1 : (r - w * ε) / (1 + w) ≤ r - w * ε := div_le_self (by linarith) (by linarith)
  unfold down
  exact max_eq_right ((min_le_right _ _).trans h1)

theorem down_up (hε : 0 < ε) (hw : 0 ≤ w) : down ε w (up ε w r) = r := by
  have hw' : 1 + w ≠ 0 := by linarith
  rcases le_total r (-ε) with h | h
  · rw [up_of_le hε hw h, down_of_le hε hw h]
  · rcases le_total r 0 with h' | h'
    · have h1 : 0 ≤ w * (r + ε) := mul_nonneg hw (by linarith)
      have h2 : w * (r + ε) ≤ w * ε := mul_le_mul_of_nonneg_left (by linarith) hw
      rw [up_mid hw h h', down_mid hw (by linarith) (by linarith), div_eq_iff hw']
      ring
    · rw [up_of_nonneg hε hw h', down_of_ge hw (by linarith), add_sub_cancel_right]

theorem up_down (hε : 0 < ε) (hw : 0 ≤ w) : up ε w (down ε w r) = r := by
  have hw' : 1 + w ≠ 0 := by linarith
  rcases le_total r (-ε) with h | h
  · rw [down_of_le hε hw h, up_of_le hε hw h]
  · rcases le_total r (w * ε) with h' | h'
    · have h2 : -ε ≤ (r - w * ε) / (1 + w) := (le_div_iff₀ (by linarith)).2 (by linarith)
      have h3 : (r - w * ε) / (1 + w) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have k : (r - w * ε) / (1 + w) * (1 + w) = r - w * ε := div_mul_cancel₀ _ hw'
      rw [down_mid hw h h', up_mid hw h2 h3]
      linear_combination k
    · rw [down_of_ge hw h', up_of_nonneg hε hw (by linarith), sub_add_cancel]

theorem min_le_down (hε : 0 < ε) (hw : 0 ≤ w) : min r (-ε) ≤ down ε w r := by
  rcases le_total r (-ε) with h | h
  · rw [down_of_le hε hw h]
    exact min_le_left _ _
  · have h2 : -ε ≤ (r - w * ε) / (1 + w) := (le_div_iff₀ (by linarith)).2 (by linarith)
    exact (min_le_right _ _).trans (le_max_of_le_left (le_min h h2))

theorem continuous_up {X : Type*} [TopologicalSpace X] {v s : X → ℝ} (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => up ε (v x) (s x) :=
  (hs.max (hs.add (hv.mul (hs.add continuous_const)))).min (hs.add (hv.mul continuous_const))

theorem continuous_down {X : Type*} [TopologicalSpace X] {v s : X → ℝ} (hv : Continuous v) (hs : Continuous s)
    (h0 : ∀ x, 0 ≤ v x) : Continuous fun x => down ε (v x) (s x) := by
  have h : ∀ x, 1 + v x ≠ 0 := fun x => by linarith [h0 x]
  have k := hs.sub (hv.mul (continuous_const : Continuous fun _ : X => ε))
  exact (hs.min (k.div (continuous_const.add hv) h)).max k

/-- The two coordinates on a line are found again from their difference. -/
theorem max_sub_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s = 0 ∨ t = 0) :
    max (-(s - t)) 0 = t ∧ max (s - t) 0 = s := by
  rcases h with rfl | rfl
  · rw [zero_sub, neg_neg]
    exact ⟨max_eq_left ht, max_eq_right (neg_nonpos.2 ht)⟩
  · rw [sub_zero]
    exact ⟨max_eq_right (neg_nonpos.2 hs), max_eq_left hs⟩

end Line

/-! ### The outer collar -/

variable {A : Type*} [TopologicalSpace A]

/-- The space `A` with the outer collar `B × [0, ∞)`. -/
def Outer (B : Set A) : Set (A × ℝ) := {p | 0 ≤ p.2 ∧ (p.1 ∈ B ∨ p.2 = 0)}

variable {B : Set A}

theorem continuous_outer_fst : Continuous fun p : Outer B => p.1.1 := continuous_fst.comp continuous_subtype_val

theorem continuous_outer_snd : Continuous fun p : Outer B => p.1.2 := continuous_snd.comp continuous_subtype_val

/-- A local collar and the outer collar form together the lines `ψ (u, r)`, `-δ < r`. -/
theorem exists_line {U : Set B} {δ : ℝ} {c : U × Ico (0 : ℝ) δ → A} (hδ : 0 < δ) (hc : IsOpenEmbedding c)
    (h0 : ∀ q, (q.2 : ℝ) = 0 → c q = ((q.1 : B) : A)) (hB : ∀ q, c q ∈ B → (q.2 : ℝ) = 0) :
    ∃ ψ : U × Ioi (-δ) → Outer B, IsOpenEmbedding ψ ∧
      (∀ y (h : max (-(y.2 : ℝ)) 0 ∈ Ico (0 : ℝ) δ), (ψ y).1 = (c (y.1, ⟨_, h⟩), max (y.2 : ℝ) 0)) ∧
      ∀ p : Outer B, p.1.1 ∈ range c → p ∈ range ψ := by
  have hm : ∀ y : U × Ioi (-δ), max (-(y.2 : ℝ)) 0 ∈ Ico (0 : ℝ) δ := fun y => by
    have h : -δ < (y.2 : ℝ) := y.2.2
    exact ⟨le_max_right _ _, max_lt (by linarith) hδ⟩
  have ho : ∀ y : U × Ioi (-δ), (c (y.1, ⟨_, hm y⟩), max (y.2 : ℝ) 0) ∈ Outer B := fun y => by
    refine ⟨le_max_right _ _, ?_⟩
    rcases le_total (y.2 : ℝ) 0 with h | h
    · exact Or.inr (max_eq_right h)
    · refine Or.inl ?_
      show c (y.1, ⟨_, hm y⟩) ∈ B
      rw [h0 (y.1, ⟨_, hm y⟩) (max_eq_right (neg_nonpos.2 h))]
      exact (y.1 : B).2
  have hr : Continuous fun y : U × Ioi (-δ) => (y.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hψ : Continuous fun y : U × Ioi (-δ) => (⟨_, ho y⟩ : Outer B) :=
    ((hc.continuous.comp (continuous_fst.prodMk ((hr.neg.max continuous_const).subtype_mk hm))).prodMk
      (hr.max continuous_const)).subtype_mk ho
  -- the inverse of the local collar
  obtain ⟨i, hi, hci⟩ : ∃ i : range c → U × Ico (0 : ℝ) δ, Continuous i ∧ ∀ a, c (i a) = a :=
    ⟨hc.toIsEmbedding.toHomeomorph.symm, hc.toIsEmbedding.toHomeomorph.symm.continuous, fun a =>
      congrArg Subtype.val (hc.toIsEmbedding.toHomeomorph.apply_symm_apply a)⟩
  have hO : IsOpen {p : Outer B | p.1.1 ∈ range c} := hc.isOpen_range.preimage continuous_outer_fst
  have hj : Continuous fun p : {p : Outer B | p.1.1 ∈ range c} => i ⟨p.1.1.1, p.2⟩ :=
    hi.comp ((continuous_outer_fst.comp continuous_subtype_val).subtype_mk fun p => p.2)
  have hl : ∀ p : {p : Outer B | p.1.1 ∈ range c}, p.1.1.2 - ((i ⟨p.1.1.1, p.2⟩).2 : ℝ) ∈ Ioi (-δ) := fun p => by
    have h1 : ((i ⟨p.1.1.1, p.2⟩).2 : ℝ) < δ := (i ⟨p.1.1.1, p.2⟩).2.2.2
    have h2 : 0 ≤ p.1.1.2 := p.1.2.1
    show -δ < _
    linarith
  have hq : Continuous fun p : {p : Outer B | p.1.1 ∈ range c} =>
      (((i ⟨p.1.1.1, p.2⟩).1, ⟨_, hl p⟩) : U × Ioi (-δ)) :=
    (continuous_fst.comp hj).prodMk (((continuous_outer_snd.comp continuous_subtype_val).sub
      (continuous_subtype_val.comp (continuous_snd.comp hj))).subtype_mk hl)
  have h3 : ∀ p : {p : Outer B | p.1.1 ∈ range c},
      (⟨_, ho ((i ⟨p.1.1.1, p.2⟩).1, ⟨_, hl p⟩)⟩ : Outer B) = p := fun p => by
    have hst : p.1.1.2 = 0 ∨ ((i ⟨p.1.1.1, p.2⟩).2 : ℝ) = 0 := by
      rcases p.1.2.2 with h | h
      · refine Or.inr (hB _ ?_)
        rw [hci]
        exact h
      · exact Or.inl h
    obtain ⟨k1, k2⟩ := max_sub_eq p.1.2.1 (i ⟨p.1.1.1, p.2⟩).2.2.1 hst
    refine Subtype.ext (Prod.ext ?_ k2)
    refine Eq.trans ?_ (hci ⟨p.1.1.1, p.2⟩)
    exact congrArg c (Prod.ext rfl (Subtype.ext k1))
  have h1 : ∀ y, (⟨_, ho y⟩ : Outer B) ∈ {p : Outer B | p.1.1 ∈ range c} := fun y => ⟨(y.1, ⟨_, hm y⟩), rfl⟩
  refine ⟨fun y => ⟨_, ho y⟩, ?_, fun _ _ => rfl,
    fun p hp => ⟨((i ⟨p.1.1, hp⟩).1, ⟨_, hl ⟨p, hp⟩⟩), h3 ⟨p, hp⟩⟩⟩
  refine isOpenEmbedding_of_inverse hψ hO hq h1 (fun y => ?_) h3
  have k : i ⟨c (y.1, ⟨_, hm y⟩), mem_range_self _⟩ = (y.1, ⟨_, hm y⟩) := hc.injective (hci _)
  have k1 := congrArg Prod.fst k
  have k2' := congrArg (fun q : U × Ico (0 : ℝ) δ => (q.2 : ℝ)) k
  have k2 : ((i ⟨c (y.1, ⟨_, hm y⟩), mem_range_self _⟩).2 : ℝ) = max (-(y.2 : ℝ)) 0 := k2'
  refine Prod.ext k1 (Subtype.ext ?_)
  show max (y.2 : ℝ) 0 - ((i ⟨c (y.1, ⟨_, hm y⟩), mem_range_self _⟩).2 : ℝ) = y.2
  rw [k2]
  rcases le_total (y.2 : ℝ) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]

/-- There is a homeomorphism of `Outer B` that raises the outer collar by `f`. -/
def Raises (f : B → ℝ) : Prop :=
  ∃ Θ : Outer B ≃ₜ Outer B, ∀ (b : B) (s : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ f b + s),
    Θ ⟨((b : A), s), hs, Or.inl b.2⟩ = ⟨((b : A), f b + s), hs', Or.inl b.2⟩

theorem raises_zero : Raises fun _ : B => (0 : ℝ) :=
  ⟨Homeomorph.refl _, fun _ s _ _ => Subtype.ext (Prod.ext rfl (zero_add s).symm)⟩

theorem Raises.add {f g : B → ℝ} (hf : Raises f) (hg : Raises g) (h0 : ∀ b, 0 ≤ g b) :
    Raises fun b => f b + g b := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨G.trans F, fun b s hs hs' => ?_⟩
  have h1 : 0 ≤ g b + s := add_nonneg (h0 b) hs
  have h2 : 0 ≤ f b + (g b + s) := by
    have h : 0 ≤ f b + g b + s := hs'
    linarith
  refine (congrArg F (hG b s hs h1)).trans ((hF b (g b + s) h1 h2).trans ?_)
  exact Subtype.ext (Prod.ext rfl (add_assoc (f b) (g b) s).symm)

/-- A local collar over `U` raises the outer collar by a function with support in `U`. -/
theorem exists_raise [T2Space A] [CompactSpace B] {U : Set B} {δ : ℝ} {c : U × Ico (0 : ℝ) δ → A} (hδ : 0 < δ)
    (hc : IsOpenEmbedding c) (h0 : ∀ q, (q.2 : ℝ) = 0 → c q = ((q.1 : B) : A))
    (hB : ∀ q, c q ∈ B → (q.2 : ℝ) = 0) {w : B → ℝ} (hw : Continuous w) (hw0 : ∀ b, 0 ≤ w b)
    (hwU : tsupport w ⊆ U) : Raises fun b => w b * (δ / 2) := by
  obtain ⟨ψ, hψ, hval, hrange⟩ := exists_line hδ hc h0 hB
  have hε : 0 < δ / 2 := by linarith
  have hr : Continuous fun y : U × Ioi (-δ) => (y.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hv : Continuous fun y : U × Ioi (-δ) => w y.1 := hw.comp (continuous_subtype_val.comp continuous_fst)
  have hu : ∀ y : U × Ioi (-δ), up (δ / 2) (w y.1) y.2 ∈ Ioi (-δ) := fun y => by
    have h : -δ < (y.2 : ℝ) := y.2.2
    exact h.trans_le (le_up hε (hw0 _))
  have hd : ∀ y : U × Ioi (-δ), down (δ / 2) (w y.1) y.2 ∈ Ioi (-δ) := fun y => by
    have h : -δ < (y.2 : ℝ) := y.2.2
    exact (lt_min h (by linarith)).trans_le (min_le_down hε (hw0 _))
  let g : U × Ioi (-δ) ≃ₜ U × Ioi (-δ) :=
    { toFun := fun y => (y.1, ⟨_, hu y⟩)
      invFun := fun y => (y.1, ⟨_, hd y⟩)
      left_inv := fun y => Prod.ext rfl (Subtype.ext (down_up hε (hw0 _)))
      right_inv := fun y => Prod.ext rfl (Subtype.ext (up_down hε (hw0 _)))
      continuous_toFun := continuous_fst.prodMk ((continuous_up hv hr).subtype_mk hu)
      continuous_invFun := continuous_fst.prodMk ((continuous_down hv hr fun _ => hw0 _).subtype_mk hd) }
  -- outside a closed set the map `g` is the identity
  have hK1 : IsCompact ((↑) ⁻¹' tsupport w : Set U) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (isClosed_tsupport w).isCompact
    rw [Subtype.range_coe]
    exact hwU
  have hK2 : IsCompact ((↑) ⁻¹' Icc (0 : ℝ) (δ / 2) : Set (Ico (0 : ℝ) δ)) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc
    rw [Subtype.range_coe]
    exact fun t ht => ⟨ht.1, ht.2.trans_lt (by linarith)⟩
  have hZ : IsClosed {p : Outer B | p.1.1 ∈ c '' (((↑) ⁻¹' tsupport w : Set U) ×ˢ
      ((↑) ⁻¹' Icc (0 : ℝ) (δ / 2) : Set (Ico (0 : ℝ) δ)))} :=
    ((hK1.prod hK2).image hc.continuous).isClosed.preimage continuous_outer_fst
  have hm : ∀ y : U × Ioi (-δ), max (-(y.2 : ℝ)) 0 ∈ Ico (0 : ℝ) δ := fun y => by
    have h : -δ < (y.2 : ℝ) := y.2.2
    exact ⟨le_max_right _ _, max_lt (by linarith) hδ⟩
  have hid : ∀ y, ψ y ∉ {p : Outer B | p.1.1 ∈ c '' (((↑) ⁻¹' tsupport w : Set U) ×ˢ
      ((↑) ⁻¹' Icc (0 : ℝ) (δ / 2) : Set (Ico (0 : ℝ) δ)))} → g y = y := by
    intro y hy
    have k : up (δ / 2) (w y.1) y.2 = y.2 := by
      by_cases h : (y.1 : B) ∈ tsupport w
      · refine up_of_le hε (hw0 _) (not_lt.1 fun hlt => hy ?_)
        refine ⟨(y.1, ⟨_, hm y⟩), ⟨h, le_max_right _ _, max_le (by linarith) hε.le⟩, ?_⟩
        exact (congrArg Prod.fst (hval y (hm y))).symm
      · rw [image_eq_zero_of_notMem_tsupport h]
        exact up_zero
    exact Prod.ext rfl (Subtype.ext k)
  obtain ⟨Θ, h1, h2⟩ := exists_extend_of_eq_self hψ g hZ (fun p hp => hrange p (image_subset_range _ _ hp)) hid
  refine ⟨Θ, fun b s hs hs' => ?_⟩
  by_cases hb : b ∈ U
  · have hl : ∀ s : ℝ, 0 ≤ s → s ∈ Ioi (-δ) := fun s hs => by
      show -δ < s
      linarith
    have e : ∀ (s : ℝ) (hs : 0 ≤ s), ψ (⟨b, hb⟩, ⟨s, hl s hs⟩) = ⟨((b : A), s), hs, Or.inl b.2⟩ := by
      intro s hs
      have k := hval (⟨b, hb⟩, ⟨s, hl s hs⟩) (hm (⟨b, hb⟩, ⟨s, hl s hs⟩))
      refine Subtype.ext (k.trans (Prod.ext ?_ (max_eq_left hs)))
      exact h0 (⟨b, hb⟩, ⟨_, hm (⟨b, hb⟩, ⟨s, hl s hs⟩)⟩) (max_eq_right (neg_nonpos.2 hs))
    refine (congrArg Θ (e s hs)).symm.trans ((h1 _).trans (Eq.trans ?_ (e _ hs')))
    refine congrArg ψ (Prod.ext rfl (Subtype.ext ?_))
    show up (δ / 2) (w b) s = w b * (δ / 2) + s
    rw [up_of_nonneg hε (hw0 b) hs, add_comm]
  · have hn : (⟨((b : A), s), hs, Or.inl b.2⟩ : Outer B) ∉ range ψ := by
      rintro ⟨y, hy⟩
      have k : c (y.1, ⟨_, hm y⟩) = b :=
        (congrArg Prod.fst (hval y (hm y))).symm.trans (congrArg (fun p : Outer B => p.1.1) hy)
      have k' : ((y.1 : B) : A) = b := by
        refine (h0 (y.1, ⟨_, hm y⟩) (hB (y.1, ⟨_, hm y⟩) ?_)).symm.trans k
        rw [k]
        exact b.2
      have k'' : (y.1 : B) = b := Subtype.ext k'
      exact hb (k'' ▸ y.1.2)
    have hwb : w b = 0 := image_eq_zero_of_notMem_tsupport fun h => hb (hwU h)
    refine (h2 _ hn).trans (Subtype.ext (Prod.ext rfl ?_))
    show s = w b * (δ / 2) + s
    rw [hwb, zero_mul, zero_add]

/-! ### Finitely many local collars -/

/-- A smaller local collar near a point meets `B` only in its base. -/
theorem exists_good {U : Set B} (hU : IsOpen U) {c : U × Ico (0 : ℝ) 1 → A} (hc : IsOpenEmbedding c)
    (h0 : ∀ q, (q.2 : ℝ) = 0 → c q = ((q.1 : B) : A)) {b : B} (hb : b ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ c' : V × Ico (0 : ℝ) δ → A, IsOpenEmbedding c' ∧
      (∀ q, (q.2 : ℝ) = 0 → c' q = ((q.1 : B) : A)) ∧ ∀ q, c' q ∈ B → (q.2 : ℝ) = 0 := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  have hUW : ∀ x : B, x ∈ U ↔ (x : A) ∈ W := fun x => by
    rw [← hWU]
    exact Iff.rfl
  have z0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hn : c ⁻¹' W ∈ 𝓝 ((⟨b, hb⟩, ⟨0, z0⟩) : U × Ico (0 : ℝ) 1) := by
    refine (hW.preimage hc.continuous).mem_nhds ?_
    show c (⟨b, hb⟩, ⟨0, z0⟩) ∈ W
    rw [h0 (⟨b, hb⟩, ⟨0, z0⟩) rfl]
    exact (hUW b).1 hb
  obtain ⟨V₁, hV₁, T, hT, hVT⟩ := mem_nhds_prod_iff.1 hn
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.1 hV₁
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  have hs : Subtype.val '' V ⊆ U := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  have ht : Ico (0 : ℝ) (min ε 1) ⊆ Ico (0 : ℝ) 1 := fun t h => ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
  have hVo' : IsOpen (Subtype.val '' V : Set B) := hU.isOpenEmbedding_subtypeVal.isOpenMap V hVo
  have hi1 : IsOpenEmbedding (inclusion hs) := IsOpenEmbedding.inclusion hs (hVo'.preimage continuous_subtype_val)
  have hi2 : IsOpenEmbedding (inclusion ht) := by
    refine IsOpenEmbedding.inclusion ht ?_
    have e : (Subtype.val ⁻¹' Ico (0 : ℝ) (min ε 1) : Set (Ico (0 : ℝ) 1)) = Subtype.val ⁻¹' Iio (min ε 1) := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.2.1, h⟩⟩
    rw [e]
    exact isOpen_Iio.preimage continuous_subtype_val
  refine ⟨Subtype.val '' V, hVo', ⟨⟨b, hb⟩, hbV, rfl⟩, min ε 1, lt_min hε one_pos,
    c ∘ Prod.map (inclusion hs) (inclusion ht), hc.comp (hi1.prodMap hi2),
    fun q hq => h0 (Prod.map (inclusion hs) (inclusion ht) q) hq, fun q hq => ?_⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = Prod.map (inclusion hs) (inclusion ht) q := ⟨_, rfl⟩
  have hq2 : (q'.2 : ℝ) = q.2 := by
    rw [hq']
    rfl
  have hcB : c q' ∈ B := by
    rw [hq']
    exact hq
  have hcW : q' ∈ c ⁻¹' W := by
    refine hVT ⟨hV ?_, hεT ?_⟩
    · obtain ⟨u, hu, he⟩ := q.1.2
      have e : q'.1 = u := by
        rw [hq']
        exact Subtype.ext he.symm
      rw [e]
      exact hu
    · have h1 : |(q'.2 : ℝ) - 0| < ε := by
        rw [sub_zero, hq2, abs_of_nonneg q.2.2.1]
        exact q.2.2.2.trans_le (min_le_left _ _)
      exact h1
  have k : c (⟨⟨c q', hcB⟩, (hUW _).2 hcW⟩, ⟨0, z0⟩) = c q' :=
    h0 (⟨⟨c q', hcB⟩, (hUW _).2 hcW⟩, ⟨0, z0⟩) rfl
  have k' : (0 : ℝ) = q'.2 := congrArg (fun q : U × Ico (0 : ℝ) 1 => (q.2 : ℝ)) (hc.injective k)
  rw [← hq2, ← k']

/-- The outer collar can be raised by a positive function. -/
theorem exists_raises [CompactSpace A] [T2Space A] (hB : IsClosed B)
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → A, IsOpenEmbedding c ∧
      ∀ q, (q.2 : ℝ) = 0 → c q = ((q.1 : B) : A)) :
    ∃ f : B → ℝ, Continuous f ∧ (∀ b, 0 < f b) ∧ Raises f := by
  classical
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have key : ∀ b : B, ∃ w : B → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ 0 < w b ∧ Raises w := by
    intro b
    obtain ⟨U, hU, hbU, c, hc, h0⟩ := h b
    obtain ⟨V, hV, hbV, δ, hδ, c', hc', h0', hB'⟩ := exists_good hU hc h0 hbU
    obtain ⟨φ, h1, -, h2, h3⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hV (singleton_subset_iff.2 hbV)
    have hb : φ b = 1 := h1 (mem_singleton b)
    refine ⟨fun x => φ x * (δ / 2), φ.continuous.mul continuous_const,
      fun x => mul_nonneg (h3 x).1 (by linarith), ?_,
      exists_raise hδ hc' h0' hB' φ.continuous (fun x => (h3 x).1) h2⟩
    show 0 < φ b * (δ / 2)
    rw [hb]
    linarith
  choose w hwc hw0 hwb hwr using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun b => {x | 0 < w b x})
    fun b _ => (isOpen_lt continuous_const (hwc b)).mem_nhds (hwb b)
  refine ⟨fun x => ∑ b ∈ t, w b x, continuous_finsetSum t fun b _ => hwc b, fun x => ?_, ?_⟩
  · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact Finset.sum_pos' (fun b _ => hw0 b x) ⟨b, hb, hx⟩
  · have k : ∀ t : Finset B, Raises fun x => ∑ b ∈ t, w b x := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        have e : (fun x : B => ∑ b ∈ (∅ : Finset B), w b x) = fun _ => 0 := funext fun x => Finset.sum_empty
        rw [e]
        exact raises_zero
      | insert a t ha ih =>
        have e : (fun x : B => ∑ b ∈ insert a t, w b x) = fun x => w a x + ∑ b ∈ t, w b x :=
          funext fun x => Finset.sum_insert ha
        rw [e]
        exact (hwr a).add ih fun x => Finset.sum_nonneg fun b _ => hw0 b x
    exact k t

/-! ### The collar -/

/-- If the outer collar can be raised by a positive function, then `B` has a collar. -/
theorem exists_collar_of_raises {f : B → ℝ} (hf : Continuous f) (hf0 : ∀ b, 0 < f b) (h : Raises f) :
    ∃ c : B × Ico (0 : ℝ) 1 → A, IsOpenEmbedding c ∧ ∀ b : B, c (b, ⟨0, by norm_num⟩) = (b : A) := by
  obtain ⟨Θ, hΘ⟩ := h
  -- the points of the outer collar below `f`, and the points of `A`
  have hj0 : ∀ y : B × Ico (0 : ℝ) 1, ((y.1 : A), f y.1 * (1 - (y.2 : ℝ))) ∈ Outer B := fun y =>
    ⟨mul_nonneg (hf0 _).le (sub_nonneg.2 y.2.2.2.le), Or.inl y.1.2⟩
  obtain ⟨j, hj⟩ : ∃ j : B × Ico (0 : ℝ) 1 → Outer B, ∀ y, j y = ⟨_, hj0 y⟩ := ⟨_, fun _ => rfl⟩
  have hi0 : ∀ a : A, (a, (0 : ℝ)) ∈ Outer B := fun a => ⟨le_rfl, Or.inr rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : A → Outer B, ∀ a, i a = ⟨_, hi0 a⟩ := ⟨_, fun _ => rfl⟩
  have hjc : Continuous j := by
    rw [funext hj]
    exact ((continuous_subtype_val.comp continuous_fst).prodMk ((hf.comp continuous_fst).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))).subtype_mk hj0
  have hic : Continuous i := by
    rw [funext hi]
    exact (continuous_id.prodMk continuous_const).subtype_mk hi0
  -- the inverse of `Θ` sends the points below `f` to `A`
  have low : ∀ p : Outer B, (∀ b : B, p.1.1 = b → p.1.2 ≤ f b) → (Θ.symm p).1.2 = 0 := by
    intro p hp
    by_contra hne
    have hm : (Θ.symm p).1.1 ∈ B := (Θ.symm p).2.2.resolve_right hne
    have hs : 0 ≤ (Θ.symm p).1.2 := (Θ.symm p).2.1
    have hpos : 0 < (Θ.symm p).1.2 := lt_of_le_of_ne hs (Ne.symm hne)
    have k : p = ⟨((Θ.symm p).1.1, f ⟨_, hm⟩ + (Θ.symm p).1.2), add_nonneg (hf0 _).le hs, Or.inl hm⟩ :=
      (Θ.apply_symm_apply p).symm.trans (hΘ ⟨_, hm⟩ (Θ.symm p).1.2 hs (add_nonneg (hf0 _).le hs))
    have k1' := congrArg (fun z : Outer B => z.1.1) k
    have k2' := congrArg (fun z : Outer B => z.1.2) k
    have k1 : p.1.1 = (Θ.symm p).1.1 := k1'
    have k2 : p.1.2 = f ⟨_, hm⟩ + (Θ.symm p).1.2 := k2'
    have k3 := hp ⟨_, hm⟩ k1
    linarith
  have hc1 : ∀ y, i (Θ.symm (j y)).1.1 = Θ.symm (j y) := by
    intro y
    have k : (Θ.symm (j y)).1.2 = 0 := by
      refine low _ fun b hb => ?_
      rw [hj] at hb ⊢
      have e : y.1 = b := Subtype.ext hb
      show f y.1 * (1 - (y.2 : ℝ)) ≤ f b
      rw [← e]
      exact mul_le_of_le_one_right (hf0 _).le (by linarith [y.2.2.1])
    rw [hi]
    exact Subtype.ext (Prod.ext rfl k.symm)
  have hc2 : ∀ y, Θ (i (Θ.symm (j y)).1.1) = j y := fun y =>
    (congrArg Θ (hc1 y)).trans (Θ.apply_symm_apply _)
  -- the points of `A` that come from there
  have hO : IsOpen {a | 0 < (Θ (i a)).1.2} :=
    isOpen_lt continuous_const (continuous_outer_snd.comp (Θ.continuous.comp hic))
  have hpos : ∀ a : {a | 0 < (Θ (i a)).1.2}, 0 < (Θ (i a)).1.2 := fun a => a.2
  have hm : ∀ a : {a | 0 < (Θ (i a)).1.2}, (Θ (i a)).1.1 ∈ B := fun a =>
    (Θ (i a)).2.2.resolve_right (hpos a).ne'
  have hle : ∀ a : {a | 0 < (Θ (i a)).1.2}, (Θ (i a)).1.2 ≤ f ⟨_, hm a⟩ := by
    intro a
    refine not_lt.1 fun hlt => ?_
    have hs : 0 ≤ (Θ (i a)).1.2 - f ⟨_, hm a⟩ := by linarith
    have hs' : 0 ≤ f ⟨_, hm a⟩ + ((Θ (i a)).1.2 - f ⟨_, hm a⟩) := by linarith [hf0 ⟨_, hm a⟩]
    have k : Θ ⟨((Θ (i a)).1.1, (Θ (i a)).1.2 - f ⟨_, hm a⟩), hs, Or.inl (hm a)⟩ = Θ (i a) :=
      (hΘ ⟨_, hm a⟩ _ hs hs').trans (Subtype.ext (Prod.ext rfl (add_sub_cancel _ _)))
    have k1' := congrArg (fun z : Outer B => z.1.2) (Θ.injective k)
    have k2' := congrArg (fun z : Outer B => z.1.2) (hi a)
    have k1 : (Θ (i a)).1.2 - f ⟨_, hm a⟩ = (i a).1.2 := k1'
    have k2 : (i a).1.2 = 0 := k2'
    linarith
  have hq0 : ∀ a : {a | 0 < (Θ (i a)).1.2}, 1 - (Θ (i a)).1.2 / f ⟨_, hm a⟩ ∈ Ico (0 : ℝ) 1 := fun a =>
    ⟨sub_nonneg.2 ((div_le_one (hf0 _)).2 (hle a)), sub_lt_self _ (div_pos (hpos a) (hf0 _))⟩
  have hΘi : Continuous fun a : {a | 0 < (Θ (i a)).1.2} => Θ (i a) :=
    Θ.continuous.comp (hic.comp continuous_subtype_val)
  have hq1 : Continuous fun a : {a | 0 < (Θ (i a)).1.2} => (⟨_, hm a⟩ : B) :=
    (continuous_outer_fst.comp hΘi).subtype_mk hm
  have hq : Continuous fun a : {a | 0 < (Θ (i a)).1.2} => (((⟨_, hm a⟩ : B), ⟨_, hq0 a⟩) : B × Ico (0 : ℝ) 1) :=
    hq1.prodMk ((continuous_const.sub ((continuous_outer_snd.comp hΘi).div (hf.comp hq1)
      fun _ => (hf0 _).ne')).subtype_mk hq0)
  have hy1 : ∀ y : B × Ico (0 : ℝ) 1, (Θ (i (Θ.symm (j y)).1.1)).1.1 = y.1 := fun y => by
    have k := congrArg (fun z : Outer B => z.1.1) ((hc2 y).trans (hj y))
    exact k
  have hy2 : ∀ y : B × Ico (0 : ℝ) 1, (Θ (i (Θ.symm (j y)).1.1)).1.2 = f y.1 * (1 - (y.2 : ℝ)) := fun y => by
    have k := congrArg (fun z : Outer B => z.1.2) ((hc2 y).trans (hj y))
    exact k
  have h1 : ∀ y : B × Ico (0 : ℝ) 1, (Θ.symm (j y)).1.1 ∈ {a | 0 < (Θ (i a)).1.2} := fun y => by
    show 0 < (Θ (i (Θ.symm (j y)).1.1)).1.2
    rw [hy2]
    exact mul_pos (hf0 _) (sub_pos.2 y.2.2.2)
  refine ⟨fun y => (Θ.symm (j y)).1.1, ?_, fun b => ?_⟩
  · refine isOpenEmbedding_of_inverse (continuous_outer_fst.comp (Θ.symm.continuous.comp hjc)) hO hq h1
      (fun y => ?_) fun a => ?_
    · have e1 : (⟨_, hm ⟨_, h1 y⟩⟩ : B) = y.1 := Subtype.ext (hy1 y)
      refine Prod.ext e1 (Subtype.ext ?_)
      show 1 - (Θ (i (Θ.symm (j y)).1.1)).1.2 / f ⟨_, hm ⟨_, h1 y⟩⟩ = y.2
      rw [e1, hy2, mul_div_cancel_left₀ _ (hf0 _).ne', sub_sub_cancel]
    · have k : j (⟨_, hm a⟩, ⟨_, hq0 a⟩) = Θ (i a) := by
        rw [hj]
        refine Subtype.ext (Prod.ext rfl ?_)
        show f ⟨_, hm a⟩ * (1 - (1 - (Θ (i a)).1.2 / f ⟨_, hm a⟩)) = (Θ (i a)).1.2
        rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ (hf0 _).ne']
      have k' := congrArg (fun z : Outer B => z.1.1)
        (((congrArg Θ.symm k).trans (Θ.symm_apply_apply _)).trans (hi a))
      exact k'
  · have k : Θ (i b) = j (b, ⟨0, by norm_num⟩) := by
      rw [hi, hj]
      refine (hΘ b 0 le_rfl (by linarith [hf0 b])).trans (Subtype.ext (Prod.ext rfl ?_))
      show f b + 0 = f b * (1 - 0)
      rw [add_zero, sub_zero, mul_one]
    have k' := congrArg (fun z : Outer B => z.1.1)
      (((congrArg Θ.symm k.symm).trans (Θ.symm_apply_apply _)).trans (hi b))
    exact k'

/-- **Brown's collar theorem.** A closed subset of a compact Hausdorff space that has a collar near each of its
points has a collar. -/
theorem exists_collar [CompactSpace A] [T2Space A] (hB : IsClosed B)
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → A, IsOpenEmbedding c ∧
      ∀ u : U, c (u, ⟨0, by norm_num⟩) = ((u : B) : A)) :
    ∃ c : B × Ico (0 : ℝ) 1 → A, IsOpenEmbedding c ∧ ∀ b : B, c (b, ⟨0, by norm_num⟩) = (b : A) := by
  obtain ⟨f, hf, hf0, hr⟩ := exists_raises hB fun b => by
    obtain ⟨U, hU, hbU, c, hc, h0⟩ := h b
    refine ⟨U, hU, hbU, c, hc, fun q hq => (congrArg c ?_).trans (h0 q.1)⟩
    exact Prod.ext rfl (Subtype.ext hq)
  exact exists_collar_of_raises hf hf0 hr

end Brown

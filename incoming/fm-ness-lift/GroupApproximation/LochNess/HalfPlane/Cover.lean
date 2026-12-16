import Mathlib
import GroupApproximation.LochNess.HalfPlane.Fold
import GroupApproximation.LochNess.HalfPlane.Lifting
import GroupApproximation.LochNess.Surface

/-!
# The surface `w² = sin (π z)` as the quotient of the upper half-plane by `F`

The map `base : Dom → Surface`, `d ↦ (foldZ d, rootW d)`, covers one sheet of the surface. The half turns
exchange the two sheets, and so `base` extends to a map `cover : ℍ → Surface` with
`cover (turn n • z) = swap (cover z)`.

* `isQuotientCoveringMap_cover`: `cover` is the covering map of the free action of `F`.
* `quotientHomeomorph`: the quotient of the upper half-plane by `F` is the surface.
* `exists_lift_surface`, `exists_isotopy_lift_surface`: homeomorphisms and isotopies of the surface lift.
-/

open Topology unitInterval
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace GroupApproximation.LochNess.HalfPlane

/-! ### The exchange of the sheets -/

/-- The exchange of the two sheets, `(z, w) ↦ (z, -w)`. -/
def swap (x : Surface) : Surface := ⟨(x.1.1, -x.1.2), (neg_sq _).trans x.2⟩

theorem swap_swap (x : Surface) : swap (swap x) = x :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

theorem continuous_swap : Continuous swap :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

/-- The `k`-th power of `swap`. -/
def sheet (k : ℕ) (x : Surface) : Surface := if k % 2 = 0 then x else swap x

theorem sheet_of_even {k : ℕ} (h : k % 2 = 0) (x : Surface) : sheet k x = x := if_pos h

theorem sheet_of_odd {k : ℕ} (h : k % 2 = 1) (x : Surface) : sheet k x = swap x :=
  if_neg (by omega)

theorem sheet_congr {a b : ℕ} (h : a % 2 = b % 2) (x : Surface) : sheet a x = sheet b x := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [sheet_of_even ha, sheet_of_even (h.symm.trans ha)]
  · rw [sheet_of_odd ha, sheet_of_odd (h.symm.trans ha)]

theorem sheet_add (a b : ℕ) (x : Surface) : sheet (a + b) x = sheet a (sheet b x) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [sheet_of_even (k := a + b) (by omega), sheet_of_even ha, sheet_of_even hb]
  · rw [sheet_of_odd (k := a + b) (by omega), sheet_of_even ha, sheet_of_odd hb]
  · rw [sheet_of_odd (k := a + b) (by omega), sheet_of_odd ha, sheet_of_even hb]
  · rw [sheet_of_even (k := a + b) (by omega), sheet_of_odd ha, sheet_of_odd hb, swap_swap]

theorem continuous_sheet (k : ℕ) : Continuous (sheet k) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [funext (sheet_of_even h)]
    exact continuous_id
  · rw [funext (sheet_of_odd h)]
    exact continuous_swap

theorem sheet_fst (k : ℕ) (x : Surface) : (sheet k x).1.1 = x.1.1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [sheet_of_even h]
  · rw [sheet_of_odd h]
    rfl

theorem swap_eq_of_sheet_eq {a b : ℕ} (hab : (a + b) % 2 = 1) {x : Surface}
    (h : sheet a x = sheet b x) : swap x = x := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [sheet_of_even ha, sheet_of_odd (k := b) (by omega)] at h
    exact h.symm
  · rw [sheet_of_odd ha, sheet_of_even (k := b) (by omega)] at h
    exact h

/-! ### One sheet -/

/-- The map from `Dom` onto one sheet. -/
def base (d : Dom) : Surface := ⟨(foldZ d.1, rootW d.1), rootW_sq d.2⟩

theorem continuous_base : Continuous base :=
  ((continuous_foldZ.comp continuous_subtype_val).prodMk continuous_rootW).subtype_mk _

theorem base_turn {n : ℤ} {d d' : Dom} (h : nsq n d.1 = 1 / 4) (h' : d'.1 = turn n • d.1) :
    base d' = swap (base d) := by
  apply Subtype.ext
  change (foldZ d'.1, rootW d'.1) = (foldZ d.1, -rootW d.1)
  rw [h', foldZ_turn h, rootW_turn h]

/-- Every point of the surface lies on this sheet or on the other one. -/
theorem exists_base (x : Surface) : ∃ d, base d = x ∨ base d = swap x := by
  obtain ⟨d, hd, hZ⟩ := exists_foldZ_eq x.1.1
  have h1 : rootW d ^ 2 = x.1.2 ^ 2 := by rw [rootW_sq hd, hZ, x.2]
  refine ⟨⟨d, hd⟩, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
  · exact Or.inl (Subtype.ext (Prod.ext hZ h2))
  · exact Or.inr (Subtype.ext (Prod.ext hZ h2))

/-- The map onto one sheet is proper. -/
theorem isProperMap_base : IsProperMap base := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_base, fun K hK => ?_⟩
  have h1 : IsCompact ((fun x : Surface => x.1.1) '' K) :=
    hK.image (continuous_fst.comp continuous_subtype_val)
  have h2 := isClosed_dom.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_foldZ h1)
  exact h2.of_isClosed_subset (hK.isClosed.preimage continuous_base)
    fun d hd => ⟨d.2, base d, hd, rfl⟩

/-! ### The covering map -/

/-- The covering map from the upper half-plane onto the surface: `base` on `Dom`, continued by the half
turns, which exchange the sheets. -/
def cover (z : ℍ) : Surface :=
  sheet (exists_act_eq z).choose.length
    (base ⟨(exists_act_eq z).choose_spec.choose, (exists_act_eq z).choose_spec.choose_spec.1⟩)

/-- The value does not depend on the word. -/
theorem sheet_base_eq {l l' : List ℤ} {d d' : Dom} (h : act l d.1 = act l' d'.1) :
    sheet l.length (base d) = sheet l'.length (base d') := by
  obtain ⟨w, hw, hwp, hwa⟩ := exists_red_act (l'.reverse ++ l)
  have h1 : act w d.1 = d'.1 := by rw [← hwa, act_append, h, act_reverse_act]
  rw [List.length_append, List.length_reverse] at hwp
  rcases act_mem_dom hw d.2 (by rw [h1]; exact d'.2) with h2 | ⟨n, h2, h3⟩
  · subst h2
    have h4 : d = d' := Subtype.ext h1
    rw [List.length_nil] at hwp
    rw [h4]
    exact sheet_congr (by omega) _
  · subst h2
    have h4 : base d' = swap (base d) := base_turn h3 h1.symm
    simp only [List.length_cons, List.length_nil] at hwp
    rw [h4, ← sheet_of_odd (k := 1) (by norm_num), ← sheet_add]
    exact sheet_congr (by omega) _

theorem cover_act_dom (l : List ℤ) (d : Dom) : cover (act l d.1) = sheet l.length (base d) :=
  sheet_base_eq (exists_act_eq (act l d.1)).choose_spec.choose_spec.2

theorem cover_dom (d : Dom) : cover d.1 = base d :=
  (cover_act_dom [] d).trans (sheet_of_even rfl _)

theorem cover_act (l : List ℤ) (z : ℍ) : cover (act l z) = sheet l.length (cover z) := by
  obtain ⟨m, d, hd, rfl⟩ := exists_act_eq z
  rw [← act_append, cover_act_dom (l ++ m) ⟨d, hd⟩, cover_act_dom m ⟨d, hd⟩, List.length_append,
    sheet_add]

theorem cover_turn (n : ℤ) (z : ℍ) : cover (turn n • z) = swap (cover z) :=
  (cover_act [n] z).trans (sheet_of_odd rfl _)

/-! ### Continuity -/

/-- Near a point over `[n, n + 1)` only the `n`-th half circle is close. -/
theorem eventually_lt_nsq {n : ℤ} {d : ℍ} (h1 : (n : ℝ) ≤ d.re) (h2 : d.re < n + 1) :
    ∀ᶠ z in 𝓝 d, ∀ k : ℤ, k ≠ n → 1 / 4 < nsq k z := by
  have hy : 0 < d.im ^ 2 := pow_pos d.im_pos 2
  have e1 : ∀ᶠ z : ℍ in 𝓝 d, (n : ℝ) - 1 < z.re :=
    (UpperHalfPlane.continuous_re.tendsto d).eventually_const_lt (by linarith)
  have e2 : ∀ᶠ z : ℍ in 𝓝 d, z.re < n + 1 :=
    (UpperHalfPlane.continuous_re.tendsto d).eventually_lt_const h2
  have e3 : ∀ᶠ z : ℍ in 𝓝 d, 1 / 4 < nsq (n - 1) z := by
    refine ((continuous_nsq (n - 1)).tendsto d).eventually_const_lt ?_
    have h3 : 1 / 2 ≤ d.re - (((n - 1 : ℤ) : ℝ) + 1 / 2) := by
      push_cast
      linarith
    unfold nsq
    nlinarith
  filter_upwards [e1, e2, e3] with z a1 a2 a3 k hk
  have hz : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  rcases lt_or_gt_of_ne hk with h3 | h3
  · rcases (by omega : k = n - 1 ∨ k + 2 ≤ n) with h4 | h4
    · rw [h4]
      exact a3
    · have h5 : (k : ℝ) + 2 ≤ n := by exact_mod_cast h4
      have h6 : 1 / 2 < z.re - (k + 1 / 2) := by linarith
      unfold nsq
      nlinarith
  · have h5 : (n : ℝ) + 1 ≤ k := by exact_mod_cast h3
    have h6 : z.re - (k + 1 / 2) < -(1 / 2) := by linarith
    unfold nsq
    nlinarith

/-- The image of `Dom` under the `n`-th half turn. -/
def TurnDom (n : ℤ) : Set ℍ := {z | turn n • z ∈ Dom}

theorem isClosed_turnDom (n : ℤ) : IsClosed (TurnDom n) :=
  isClosed_dom.preimage (continuous_const_smul (turn n))

/-- A point of `Dom` has a neighbourhood that is covered by `Dom` and one of its images. -/
theorem exists_union_mem_nhds {d : ℍ} (hd : d ∈ Dom) : ∃ n, Dom ∪ TurnDom n ∈ 𝓝 d := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊d.re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ d.re := hn ▸ Int.floor_le d.re
  have a2 : d.re < n + 1 := hn ▸ Int.lt_floor_add_one d.re
  have e1 := eventually_lt_nsq a1 a2
  refine ⟨n, ?_⟩
  rcases (hd n).lt_or_eq with h | h
  · filter_upwards [e1, ((continuous_nsq n).tendsto d).eventually_const_lt h] with z h1 h2
    left
    intro k
    by_cases hk : k = n
    · rw [hk]
      exact h2.le
    · exact (h1 k hk).le
  · have h3 := nsq_turn_of_eq h.symm
    have hy := pow_pos (turn n • d).im_pos 2
    have b1 : (n : ℝ) ≤ (turn n • d).re := (strip_of_nsq_le h3.le).1
    have b2 : (turn n • d).re < n + 1 := by
      unfold nsq at h3
      nlinarith
    have e2 : ∀ᶠ z in 𝓝 d, ∀ k : ℤ, k ≠ n → 1 / 4 < nsq k (turn n • z) :=
      ((continuous_const_smul (turn n)).tendsto d).eventually (eventually_lt_nsq b1 b2)
    filter_upwards [e1, e2] with z h1 h2
    by_cases hz : 1 / 4 ≤ nsq n z
    · left
      intro k
      by_cases hk : k = n
      · rw [hk]
        exact hz
      · exact (h1 k hk).le
    · right
      intro k
      by_cases hk : k = n
      · rw [hk]
        rw [not_le] at hz
        have h4 := nsq_turn_mul n z
        have h5 := nsq_pos n z
        by_contra h6
        rw [not_le] at h6
        nlinarith [mul_pos (sub_pos.mpr h6) h5]
      · exact (h2 k hk).le

theorem continuousOn_cover_dom : ContinuousOn cover Dom := by
  rw [continuousOn_iff_continuous_restrict]
  have h : Dom.restrict cover = base := funext cover_dom
  rw [h]
  exact continuous_base

theorem continuousOn_cover_turnDom (n : ℤ) : ContinuousOn cover (TurnDom n) := by
  have h1 : ContinuousOn (fun z => cover (turn n • z)) (TurnDom n) :=
    continuousOn_cover_dom.comp (continuous_const_smul (turn n)).continuousOn fun _ hz => hz
  refine (continuous_swap.comp_continuousOn h1).congr fun z _ => ?_
  change cover z = swap (cover (turn n • z))
  rw [cover_turn, swap_swap]

theorem continuousAt_cover_dom {d : ℍ} (hd : d ∈ Dom) : ContinuousAt cover d := by
  obtain ⟨n, hn⟩ := exists_union_mem_nhds hd
  exact (continuousOn_cover_dom.union_of_isClosed (continuousOn_cover_turnDom n) isClosed_dom
    (isClosed_turnDom n)).continuousAt hn

theorem continuous_cover : Continuous cover := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨l, d, hd, rfl⟩ := exists_act_eq z
  have h1 : cover = sheet l.length ∘ (cover ∘ act l.reverse) := by
    funext w
    change cover w = sheet l.length (cover (act l.reverse w))
    rw [← cover_act, act_act_reverse]
  have h2 : ContinuousAt cover (act l.reverse (act l d)) := by
    rw [act_reverse_act]
    exact continuousAt_cover_dom hd
  have h3 : ContinuousAt (cover ∘ act l.reverse) (act l d) :=
    ContinuousAt.comp h2 (continuous_act l.reverse).continuousAt
  rw [h1]
  exact ContinuousAt.comp (continuous_sheet l.length).continuousAt h3

/-! ### The quotient -/

theorem surjective_cover : Function.Surjective cover := by
  intro x
  obtain ⟨d, hd | hd⟩ := exists_base x
  · exact ⟨d.1, (cover_dom d).trans hd⟩
  · exact ⟨turn 0 • d.1, by rw [cover_turn, cover_dom, hd, swap_swap]⟩

theorem isQuotientMap_cover : IsQuotientMap cover := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨surjective_cover, fun s => ⟨fun h => h.preimage continuous_cover, fun h => ?_⟩⟩
  have key : ∀ t : Set Surface, IsClosed (cover ⁻¹' t) → IsClosed (base '' (base ⁻¹' t)) := by
    intro t ht
    have h1 : base ⁻¹' t = Subtype.val ⁻¹' (cover ⁻¹' t) := by
      ext d
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, cover_dom]
    rw [h1]
    exact isProperMap_base.isClosedMap _ (ht.preimage continuous_subtype_val)
  have h2 : IsClosed (cover ⁻¹' (swap ⁻¹' s)) := by
    have h3 : cover ⁻¹' (swap ⁻¹' s) = (fun z : ℍ => turn 0 • z) ⁻¹' (cover ⁻¹' s) := by
      ext z
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, cover_turn]
    rw [h3]
    exact h.preimage (continuous_const_smul (turn 0))
  have h4 : s = base '' (base ⁻¹' s) ∪ swap ⁻¹' (base '' (base ⁻¹' (swap ⁻¹' s))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨d, hd | hd⟩ := exists_base x
      · refine Or.inl ⟨d, ?_, hd⟩
        rw [Set.mem_preimage, hd]
        exact hx
      · refine Or.inr ⟨d, ?_, hd⟩
        rw [Set.mem_preimage, Set.mem_preimage, hd, swap_swap]
        exact hx
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, hd'⟩)
      · exact hd
      · have h5 : swap (base d) ∈ s := hd
        rw [hd', swap_swap] at h5
        exact h5
  rw [h4]
  exact (key s h).union ((key _ h2).preimage continuous_swap)

/-- Two points have the same image exactly when an even word carries one to the other. -/
theorem cover_eq_iff_act {z z' : ℍ} :
    cover z = cover z' ↔ ∃ l : List ℤ, l.length % 2 = 0 ∧ act l z = z' := by
  constructor
  · intro h
    obtain ⟨l, d, hd, rfl⟩ := exists_act_eq z
    obtain ⟨l', d', hd', rfl⟩ := exists_act_eq z'
    rw [cover_act_dom l ⟨d, hd⟩, cover_act_dom l' ⟨d', hd'⟩] at h
    have hZ : foldZ d = foldZ d' := by
      have h1 := congrArg (fun x : Surface => x.1.1) h
      simp only [sheet_fst] at h1
      exact h1
    -- a word `m` from `d` to `d'`
    obtain ⟨m, hm⟩ : ∃ m : List ℤ, act m d = d' := by
      rcases foldZ_inj hd hd' hZ with h1 | ⟨n, -, h1⟩
      · exact ⟨[], h1.symm⟩
      · exact ⟨[n], h1.symm⟩
    have h2 : base ⟨d', hd'⟩ = sheet m.length (base ⟨d, hd⟩) := by
      rw [← cover_dom, ← cover_act_dom]
      exact congrArg cover hm.symm
    rw [h2, ← sheet_add] at h
    rcases Nat.mod_two_eq_zero_or_one (l.length + (l'.length + m.length)) with hp | hp
    · refine ⟨l' ++ (m ++ l.reverse), ?_, ?_⟩
      · rw [List.length_append, List.length_append, List.length_reverse]
        omega
      · rw [act_append, act_append, act_reverse_act, hm]
    · -- the parity is wrong, so `d` lies over a branch point, and one more half turn fixes it
      have h3 := swap_eq_of_sheet_eq hp h
      have h4 : -rootW d = rootW d := congrArg (fun x : Surface => x.1.2) h3
      obtain ⟨n, -, h5⟩ := exists_of_rootW_eq_zero hd (self_eq_neg.mp h4.symm)
      have h6 : act [n] d = d := h5
      refine ⟨l' ++ (m ++ ([n] ++ l.reverse)), ?_, ?_⟩
      · rw [List.length_append, List.length_append, List.length_append, List.length_reverse,
          List.length_singleton]
        omega
      · rw [act_append, act_append, act_append, act_reverse_act, h6, hm]
  · rintro ⟨l, hl, rfl⟩
    rw [cover_act, sheet_of_even hl]

theorem cover_eq_iff {z z' : ℍ} : cover z = cover z' ↔ z ∈ MulAction.orbit F z' := by
  rw [eq_comm, cover_eq_iff_act, ← exists_smul_eq_iff_act]
  exact Iff.rfl

instance properlyDiscontinuousSMul_F : ProperlyDiscontinuousSMul F ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL(2, ℤ)) hK hL
    exact h1.preimage (f := ((↑) : F → SL(2, ℤ))) Subtype.val_injective.injOn

/-- The surface `w² = sin (π z)` is the quotient of the upper half-plane by the free, properly
discontinuous action of `F`, and `cover` is the covering map. -/
theorem isQuotientCoveringMap_cover : IsQuotientCoveringMap cover F :=
  isQuotientMap_cover.isQuotientCoveringMap_of_properlyDiscontinuousSMul cover_eq_iff

/-- The bijection between the orbits of `F` and the points of the surface. -/
def quotientEquiv : MulAction.orbitRel.Quotient F ℍ ≃ Surface :=
  Equiv.ofBijective (Quotient.lift cover fun _ _ h => cover_eq_iff.mpr h) ⟨by
    rintro ⟨z⟩ ⟨z'⟩ h
    exact Quotient.sound (cover_eq_iff.mp h), fun x => by
    obtain ⟨z, rfl⟩ := surjective_cover x
    exact ⟨Quotient.mk (MulAction.orbitRel F ℍ) z, rfl⟩⟩

/-- The quotient of the upper half-plane by `F` is homeomorphic to the surface. -/
def quotientHomeomorph : MulAction.orbitRel.Quotient F ℍ ≃ₜ Surface where
  toEquiv := quotientEquiv
  continuous_toFun := continuous_cover.quotient_lift _
  continuous_invFun := by
    refine isQuotientMap_cover.continuous_iff.mpr ?_
    have h : quotientEquiv.symm ∘ cover = Quotient.mk (MulAction.orbitRel F ℍ) :=
      funext fun z => quotientEquiv.symm_apply_apply (Quotient.mk (MulAction.orbitRel F ℍ) z)
    change Continuous (quotientEquiv.symm ∘ cover)
    rw [h]
    exact continuous_quot_mk

/-! ### Homeomorphisms and isotopies of the surface -/

/-- Every homeomorphism of the surface lifts to the upper half-plane, and the lift normalizes `F`. -/
theorem exists_lift_surface (h : Surface ≃ₜ Surface) :
    ∃ k : ℍ ≃ₜ ℍ, Lifts cover k h ∧ ∃ φ : F ≃* F, ∀ (g : F) z, k (g • z) = φ g • k z := by
  obtain ⟨k, hk⟩ := exists_lifts isQuotientCoveringMap_cover h
  exact ⟨k, hk, exists_mulEquiv_of_lifts isQuotientCoveringMap_cover hk⟩

/-- An isotopy of the surface that starts at the identity lifts to an isotopy of the upper half-plane
that starts at the identity and commutes with `F`. -/
theorem exists_isotopy_lift_surface {H : I → (Surface ≃ₜ Surface)}
    (hH : Continuous fun q : I × Surface => H q.1 q.2) (h0 : H 0 = 1) :
    ∃ K : I → (ℍ ≃ₜ ℍ), Continuous (fun q : I × ℍ => K q.1 q.2) ∧ K 0 = 1 ∧
      (∀ t, Lifts cover (K t) (H t)) ∧ ∀ t (g : F) z, K t (g • z) = g • K t z :=
  exists_isotopy_lift_commute isQuotientCoveringMap_cover hH h0

/-- A homeomorphism of the surface that is isotopic to the identity, while the points of `P` stay fixed,
has a lift that commutes with `F` and is isotopic to the identity, while the points over `P` stay
fixed. -/
theorem exists_lift_commute_surface {P : Set Surface} {h : Surface ≃ₜ Surface} (hh : h ∈ isotopic P) :
    ∃ k ∈ isotopic (cover ⁻¹' P), Lifts cover k h ∧ ∀ (g : F) z, k (g • z) = g • k z :=
  exists_lift_commute isQuotientCoveringMap_cover hh

end GroupApproximation.LochNess.HalfPlane

end

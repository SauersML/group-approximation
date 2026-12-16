import GroupApproximation.Aspherical.NullToPaths
import GroupApproximation.Aspherical.Shear
import GroupApproximation.Aspherical.Slices

/-!
# The complement of a compact set whose double cone is contractible

Let `K` be a compact subset of a finite dimensional real vector space `E`, and `a ∈ K`.  The double
cone of `K` in `E × ℝ` consists of the points `(a + (1 - |s|) (k - a), s)` with `k ∈ K` and
`|s| ≤ 1`.

* `contractibleSpace_doubleCone`: if every map from `K` to a space of paths is homotopic to a
  constant map, the double cone is contractible.
* `inclIso_compl_compact`: **in this case the inclusion `E ∖ K → E ∖ {a}` is an isomorphism on
  homology in every positive degree.**

The two halves of the double cone are star-shaped, and they meet in `K × {0}`.  The theorem of
`Shear.lean` applies to both halves and to the whole, and Mayer-Vietoris gives the homology of the
complement of `K × {0} × {(a, 0)}` in `(E × ℝ) × (E × ℝ)`.  The desuspension of `Slices.lean` leads
back to `E`.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace GroupApproximation.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open GroupApproximation.HopfDegreeOne
open scoped unitInterval

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. The double cone and its halves -/

/-- The point at height `s` on the way from `k` to the apex. -/
def coneMap (a : E) (q : E × ℝ) : E × ℝ := (a + (1 - |q.2|) • (q.1 - a), q.2)

/-- The part of the double cone with heights in `J`. -/
def cone (K : Set E) (a : E) (J : Set ℝ) : Set (E × ℝ) := coneMap a '' (K ×ˢ J)

/-- The heights with absolute value at most one. -/
def arms : Set ℝ := {t | |t| ≤ 1}

/-- The heights of sign `ε`. -/
def arm (ε : ℝ) : Set ℝ := {t | ε * |t| = t ∧ |t| ≤ 1}

theorem arm_union : arm 1 ∪ arm (-1) = arms := by
  ext t
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2
  · intro h
    rcases abs_choice t with e | e
    · exact Or.inl ⟨by rw [one_mul, e], h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [e]
      ring

theorem zero_mem_arm (ε : ℝ) : (0 : ℝ) ∈ arm ε :=
  ⟨by rw [abs_zero, mul_zero], by rw [abs_zero]; exact zero_le_one⟩

theorem isCompact_arms : IsCompact arms := by
  have h : arms = Set.Icc (-1) 1 := Set.ext fun _ => abs_le
  rw [h]
  exact isCompact_Icc

theorem isCompact_arm (ε : ℝ) : IsCompact (arm ε) :=
  isCompact_arms.of_isClosed_subset
    ((isClosed_eq (continuous_const.mul continuous_abs) continuous_id).inter
      (isClosed_le continuous_abs continuous_const)) fun _ h => h.2

theorem continuous_coneMap (a : E) : Continuous (coneMap a) :=
  (continuous_const.add ((continuous_const.sub (continuous_abs.comp continuous_snd)).smul
    (continuous_fst.sub continuous_const))).prodMk continuous_snd

theorem isCompact_cone {K : Set E} (hK : IsCompact K) (a : E) {J : Set ℝ} (hJ : IsCompact J) :
    IsCompact (cone K a J) :=
  (hK.prod hJ).image (continuous_coneMap a)

theorem coneMap_of_height_zero (a : E) {p : E × ℝ} (h : p.2 = 0) : coneMap a p = p := by
  refine Prod.ext ?_ rfl
  show a + (1 - |p.2|) • (p.1 - a) = p.1
  rw [h, abs_zero, sub_zero, one_smul, add_sub_cancel]

theorem coneMap_of_height_one (a x : E) {s : ℝ} (h : |s| = 1) : coneMap a (x, s) = (a, s) := by
  refine Prod.ext ?_ rfl
  show a + (1 - |s|) • (x - a) = a
  rw [h, sub_self, zero_smul, add_zero]

theorem base_mem_cone {K : Set E} {a : E} (ha : a ∈ K) {J : Set ℝ} (hJ : (0 : ℝ) ∈ J) :
    ((a, 0) : E × ℝ) ∈ cone K a J :=
  ⟨(a, 0), ⟨ha, hJ⟩, coneMap_of_height_zero a rfl⟩

theorem cone_union (K : Set E) (a : E) :
    cone K a (arm 1) ∪ cone K a (arm (-1)) = cone K a arms := by
  unfold cone
  rw [← Set.image_union, ← Set.prod_union, arm_union]

theorem cone_inter (K : Set E) (a : E) :
    cone K a (arm 1) ∩ cone K a (arm (-1)) = K ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨⟨q, ⟨hq, h₁⟩, e⟩, ⟨q', ⟨_, h₂⟩, e'⟩⟩
    have t₁ : q.2 = p.2 := congrArg Prod.snd e
    have t₂ : q'.2 = p.2 := congrArg Prod.snd e'
    have h₃ : 1 * |q.2| = q.2 := h₁.1
    have h₄ : -1 * |q'.2| = q'.2 := h₂.1
    rw [t₁] at h₃
    rw [t₂] at h₄
    have h₅ : p.2 = 0 := by linarith
    have h₆ : p = q := e.symm.trans (coneMap_of_height_zero a (t₁.trans h₅))
    refine ⟨?_, h₅⟩
    rw [h₆]
    exact hq
  · rintro ⟨h₁, h₂⟩
    have h₂' : p.2 = 0 := h₂
    have h₃ : ∀ ε : ℝ, p.2 ∈ arm ε := fun ε => by
      rw [h₂']
      exact zero_mem_arm ε
    exact ⟨⟨p, ⟨h₁, h₃ 1⟩, coneMap_of_height_zero a h₂'⟩,
      ⟨p, ⟨h₁, h₃ (-1)⟩, coneMap_of_height_zero a h₂'⟩⟩

/-- Each half is star-shaped around its apex. -/
theorem contractibleSpace_cone_arm {K : Set E} (hne : K.Nonempty) (a : E) {ε : ℝ}
    (hε : |ε| = 1) : ContractibleSpace (cone K a (arm ε)) := by
  have hstar : StarConvex ℝ ((a, ε) : E × ℝ) (cone K a (arm ε)) := by
    rintro _ ⟨⟨k, t⟩, ⟨hk, ht, ht₁⟩, rfl⟩ μ ν hμ hν hμν
    have ht' : ε * |t| = t := ht
    have ht₁' : |t| ≤ 1 := ht₁
    have h₁ : μ * ε + ν * t = ε * (μ + ν * |t|) := by linear_combination (-ν) * ht'
    have h₀ : 0 ≤ μ + ν * |t| := add_nonneg hμ (mul_nonneg hν (abs_nonneg t))
    have h₂ : |μ * ε + ν * t| = μ + ν * |t| := by
      rw [h₁, abs_mul, hε, one_mul, abs_of_nonneg h₀]
    refine ⟨(k, μ * ε + ν * t), ⟨hk, ?_, ?_⟩, ?_⟩
    · show ε * |μ * ε + ν * t| = μ * ε + ν * t
      rw [h₂, h₁]
    · show |μ * ε + ν * t| ≤ 1
      have h := mul_le_mul_of_nonneg_left ht₁' hν
      rw [h₂]
      linarith
    · refine Prod.ext ?_ rfl
      show a + (1 - |μ * ε + ν * t|) • (k - a) = μ • a + ν • (a + (1 - |t|) • (k - a))
      have h₃ : 1 - (μ + ν * |t|) = ν * (1 - |t|) := by linear_combination -hμν
      rw [h₂, h₃, smul_add, smul_smul, ← add_assoc, ← add_smul, hμν, one_smul]
  obtain ⟨k, hk⟩ := hne
  refine hstar.contractibleSpace ⟨coneMap a (k, ε), ⟨(k, ε), ⟨hk, ?_, ?_⟩, rfl⟩⟩
  · show ε * |ε| = ε
    rw [hε, mul_one]
  · exact hε.le

/-! ## 2. The double cone is contractible -/

/-- **If all maps from `K` to spaces of paths are homotopic to constant maps, then the double cone
of `K` is contractible.**  The lines from one apex to the other are a map from `K` to a space of
paths.  Its homotopy to a constant map moves the double cone into one path. -/
theorem contractibleSpace_doubleCone {K : Set E} (hK : IsCompact K) {a : E} (ha : a ∈ K)
    (hn : NullToPaths K) : ContractibleSpace (cone K a arms) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hh : ∀ t : I, |2 * (t : ℝ) - 1| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  let q : K × I → cone K a arms := fun z =>
    ⟨coneMap a ((z.1 : E), 2 * (z.2 : ℝ) - 1), ⟨((z.1 : E), 2 * (z.2 : ℝ) - 1),
      ⟨z.1.2, hh z.2⟩, rfl⟩⟩
  have qc : Continuous q := ((continuous_coneMap a).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)).sub continuous_const))).subtype_mk _
  have qs : Function.Surjective q := by
    rintro ⟨_, ⟨⟨k, s⟩, ⟨hk, hs⟩, rfl⟩⟩
    have h := abs_le.1 (show |s| ≤ 1 from hs)
    refine ⟨(⟨k, hk⟩, ⟨(s + 1) / 2, by linarith [h.1], by linarith [h.2]⟩), Subtype.ext ?_⟩
    show coneMap a (k, 2 * ((s + 1) / 2) - 1) = coneMap a (k, s)
    rw [show 2 * ((s + 1) / 2) - 1 = s by ring]
  -- the lines between the two apexes
  have a₀ : |2 * ((0 : I) : ℝ) - 1| = 1 := by
    rw [show ((0 : I) : ℝ) = 0 from rfl]
    norm_num
  have a₁ : |2 * ((1 : I) : ℝ) - 1| = 1 := by
    rw [show ((1 : I) : ℝ) = 1 from rfl]
    norm_num
  let S : cone K a arms := q (⟨a, ha⟩, 0)
  let N : cone K a arms := q (⟨a, ha⟩, 1)
  let γ : C(K, Path S N) :=
    { toFun := fun k =>
        { toFun := fun t => q (k, t)
          continuous_toFun := qc.comp (continuous_const.prodMk continuous_id)
          source' := Subtype.ext ((coneMap_of_height_one a (k : E) a₀).trans
            (coneMap_of_height_one a a a₀).symm)
          target' := Subtype.ext ((coneMap_of_height_one a (k : E) a₁).trans
            (coneMap_of_height_one a a a₁).symm) }
      continuous_toFun := Path.continuous_uncurry_iff.mp qc }
  obtain ⟨p₁, ⟨H⟩⟩ := hn (cone K a arms) S N γ
  -- the homotopy, pushed down to the double cone
  let r := Function.surjInv qs
  let G : I × cone K a arms → cone K a arms := fun x => H (x.1, (r x.2).1) (r x.2).2
  have key : ∀ (u : I) (z : K × I), G (u, q z) = H (u, z.1) z.2 := by
    intro u z
    have e : q (r (q z)) = q z := Function.surjInv_eq qs (q z)
    show H (u, (r (q z)).1) (r (q z)).2 = H (u, z.1) z.2
    obtain ⟨z', hz'⟩ : ∃ z', z' = r (q z) := ⟨_, rfl⟩
    rw [← hz'] at e ⊢
    have e₁ : coneMap a ((z'.1 : E), 2 * (z'.2 : ℝ) - 1)
        = coneMap a ((z.1 : E), 2 * (z.2 : ℝ) - 1) := congrArg Subtype.val e
    have h₂ : 2 * (z'.2 : ℝ) - 1 = 2 * (z.2 : ℝ) - 1 := congrArg Prod.snd e₁
    have h₃ : z'.2 = z.2 := Subtype.ext (by linarith)
    rw [h₃]
    by_cases h₀ : z.2 = 0
    · rw [h₀, Path.source, Path.source]
    by_cases h₁ : z.2 = 1
    · rw [h₁, Path.target, Path.target]
    have l₀ : 0 < (z.2 : ℝ) := lt_of_le_of_ne z.2.2.1 fun h => h₀ (Subtype.ext h.symm)
    have l₁ : (z.2 : ℝ) < 1 := lt_of_le_of_ne z.2.2.2 fun h => h₁ (Subtype.ext h)
    have hlt : |2 * (z.2 : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h₄ : a + (1 - |2 * (z'.2 : ℝ) - 1|) • ((z'.1 : E) - a)
        = a + (1 - |2 * (z.2 : ℝ) - 1|) • ((z.1 : E) - a) := congrArg Prod.fst e₁
    rw [h₂] at h₄
    have hc : 1 - |2 * (z.2 : ℝ) - 1| ≠ 0 := (sub_pos.2 hlt).ne'
    have h₅ : (z'.1 : E) - a = (z.1 : E) - a := by
      have h := congrArg (fun x : E => (1 - |2 * (z.2 : ℝ) - 1|)⁻¹ • x) (add_left_cancel h₄)
      simpa only [inv_smul_smul₀ hc] using h
    have h₆ : z'.1 = z.1 := Subtype.ext (sub_left_inj.1 h₅)
    rw [h₆]
  have hQ : IsQuotientMap fun x : I × (K × I) => (x.1, q x.2) := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_fst.prodMk (qc.comp continuous_snd))
    rintro ⟨u, b⟩
    obtain ⟨z, rfl⟩ := qs b
    exact ⟨(u, z), rfl⟩
  have hG : Continuous G := by
    refine hQ.continuous_iff.2 ?_
    have e : (G ∘ fun x : I × (K × I) => (x.1, q x.2)) = fun x => H (x.1, x.2.1) x.2.2 :=
      funext fun x => key x.1 x.2
    rw [e]
    exact (continuous_uncurry_path (map_continuous H)).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  -- the end of the homotopy depends on the height only
  have ch : Continuous fun b : cone K a arms => ((b : E × ℝ).2 + 1) / 2 :=
    ((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const 2
  let m : C(cone K a arms, cone K a arms) :=
    ⟨fun b => p₁ (clamp (((b : E × ℝ).2 + 1) / 2)), p₁.continuous.comp (clamp.continuous.comp ch)⟩
  have key₂ : ∀ z : K × I, clamp (((q z : E × ℝ).2 + 1) / 2) = z.2 := by
    intro z
    show clamp ((2 * (z.2 : ℝ) - 1 + 1) / 2) = z.2
    rw [show (2 * (z.2 : ℝ) - 1 + 1) / 2 = (z.2 : ℝ) by ring, clamp_coe]
  have h₁ : (ContinuousMap.id (cone K a arms)).Homotopic m := Nonempty.intro {
    toFun := G
    continuous_toFun := hG
    map_zero_left := fun b => by
      obtain ⟨z, rfl⟩ := qs b
      exact (key 0 z).trans (congrArg (fun p : Path S N => p z.2) (H.apply_zero z.1))
    map_one_left := fun b => by
      obtain ⟨z, rfl⟩ := qs b
      exact (key 1 z).trans ((congrArg (fun p : Path S N => p z.2) (H.apply_one z.1)).trans
        (congrArg p₁ (key₂ z).symm)) }
  have h₂ : m.Homotopic (ContinuousMap.const (cone K a arms) S) := Nonempty.intro {
    toFun := fun x => p₁ (clamp ((1 - (x.1 : ℝ)) * (((x.2 : E × ℝ).2 + 1) / 2)))
    continuous_toFun := p₁.continuous.comp (clamp.continuous.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul (ch.comp continuous_snd)))
    map_zero_left := fun b => congrArg (fun s : ℝ => p₁ (clamp s))
      (show (1 - (0 : ℝ)) * (((b : E × ℝ).2 + 1) / 2) = ((b : E × ℝ).2 + 1) / 2 by
        rw [sub_zero, one_mul])
    map_one_left := fun b => by
      show p₁ (clamp ((1 - (1 : ℝ)) * (((b : E × ℝ).2 + 1) / 2))) = S
      rw [sub_self, zero_mul, clamp_of_nonpos le_rfl, p₁.source] }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨S, h₁.trans h₂⟩

/-! ## 3. The complement of `K` -/

/-- `(x, (s, (y, u))) ↦ ((x, s), (y + a, u))`. -/
def regroup (a : E) : E × (ℝ × (E × ℝ)) ≃ₜ (E × ℝ) × (E × ℝ) where
  toFun p := ((p.1, p.2.1), (p.2.2.1 + a, p.2.2.2))
  invFun q := (q.1.1, (q.1.2, (q.2.1 - a, q.2.2)))
  left_inv _ := Prod.ext rfl (Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl))
  right_inv _ := Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_regroup (a : E) (B : Set E) (p : E × (ℝ × (E × ℝ))) :
    p ∈ (B ×ˢ ({0} : Set (ℝ × (E × ℝ))))ᶜ ↔
      regroup a p ∈ ((B ×ˢ ({0} : Set ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have h₂ : p.2 = 0 := h.2
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · show p.2.1 = 0
      rw [h₂]
      rfl
    · show (p.2.2.1 + a, p.2.2.2) = (a, (0 : ℝ))
      rw [h₂]
      exact Prod.ext (zero_add a) rfl
  · have h₁ : p.2.1 = 0 := h.1.2
    have h₂ : (p.2.2.1 + a, p.2.2.2) = (a, (0 : ℝ)) := h.2
    have h₃ : p.2.2.1 = 0 := add_eq_right.1 (congrArg Prod.fst h₂)
    exact ⟨h.1.1, Prod.ext h₁ (Prod.ext h₃ (congrArg Prod.snd h₂))⟩

variable [FiniteDimensional ℝ E]

/-- The complement of `K × {0} × {(a, 0)}`, by Mayer-Vietoris for the two halves of the double
cone. -/
theorem inclIso_compl_doubled {K : Set E} (hK : IsCompact K) {a : E} (ha : a ∈ K)
    (hn : NullToPaths K) (j : ℕ) :
    InclIso (j + 1) (((K ×ˢ ({0} : Set ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ : Set ((E × ℝ) × (E × ℝ)))
      ((({a} : Set E) ×ˢ ({0} : Set ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ := by
  have hP : ((({(a, 0)} : Set (E × ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ : Set ((E × ℝ) × (E × ℝ)))
      = ((({a} : Set E) ×ˢ ({0} : Set ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ :=
    congrArg (fun T : Set (E × ℝ) => (T ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ)
      Set.singleton_prod_singleton.symm
  haveI := contractibleSpace_cone_arm ⟨a, ha⟩ a (ε := 1) abs_one
  haveI := contractibleSpace_cone_arm ⟨a, ha⟩ a (ε := -1) (by rw [abs_neg, abs_one])
  haveI := contractibleSpace_doubleCone hK ha hn
  have c₁ := isCompact_cone hK a (isCompact_arm 1)
  have c₂ := isCompact_cone hK a (isCompact_arm (-1))
  have c₃ := isCompact_cone hK a isCompact_arms
  have m₁ := base_mem_cone ha (zero_mem_arm 1)
  have m₂ := base_mem_cone ha (zero_mem_arm (-1))
  have m₃ : ((a, 0) : E × ℝ) ∈ cone K a arms :=
    base_mem_cone ha (show |(0 : ℝ)| ≤ 1 by rw [abs_zero]; exact zero_le_one)
  have hinter : ((cone K a (arm 1) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ ∩
      (cone K a (arm (-1)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ : Set ((E × ℝ) × (E × ℝ)))
      = (cone K a arms ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ := by
    rw [← Set.compl_union, ← Set.union_prod, cone_union]
  have hunion : ((cone K a (arm 1) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ ∪
      (cone K a (arm (-1)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ : Set ((E × ℝ) × (E × ℝ)))
      = ((K ×ˢ ({0} : Set ℝ)) ×ˢ ({(a, 0)} : Set (E × ℝ)))ᶜ := by
    rw [← Set.compl_inter, ← Set.inter_prod, cone_inter]
  have h := InclIso.union (i := j) (c₁.isClosed.prod isClosed_singleton).isOpen_compl
    (c₂.isClosed.prod isClosed_singleton).isOpen_compl
    (isClosed_singleton.prod isClosed_singleton).isOpen_compl
    (inclIso_compl_prod_singleton (j + 1) c₁ m₁) (inclIso_compl_prod_singleton (j + 1) c₂ m₂)
    (by rw [hinter]; exact inclIso_compl_prod_singleton (j + 1) c₃ m₃)
    (by rw [hinter]; exact inclIso_compl_prod_singleton j c₃ m₃)
  rw [hunion, hP] at h
  exact h

/-- **The complement of a compact set.**  Let `K` be a compact subset of a finite dimensional space
`E` such that all maps from `K` to spaces of paths are homotopic to constant maps, and `a ∈ K`.
Then `E ∖ K → E ∖ {a}` is an isomorphism on homology in every positive degree. -/
theorem inclIso_compl_compact {K : Set E} (hK : IsCompact K) {a : E} (ha : a ∈ K)
    (hn : NullToPaths K) {i : ℕ} (hi : 1 ≤ i) : InclIso i Kᶜ ({a} : Set E)ᶜ := by
  refine InclIso.of_slice (V := ℝ × (E × ℝ)) hK.isClosed isClosed_singleton
    (Set.singleton_subset_iff.2 ha) hi ?_
  obtain ⟨j, hj⟩ : ∃ j, i + Module.finrank ℝ (ℝ × (E × ℝ)) = j + 1 :=
    ⟨i + Module.finrank ℝ (ℝ × (E × ℝ)) - 1, by omega⟩
  rw [hj]
  exact InclIso.of_homeo (regroup a) (mem_regroup a K) (mem_regroup a {a})
    (inclIso_compl_doubled hK ha hn j)

end

end GroupApproximation.Aspherical

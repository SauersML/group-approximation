import Mathlib
import GroupApproximation.Ising.CappedGroups
import GroupApproximation.Ising.GroupRelax

/-!
# The groups of walls of a flat interface relax, and they are rare

Two statements of `Ising/Frame/Surface` are proved here, for the law of a flat interface in a long
cylinder.

* `groupsRelax`: a function `g` of the interface has a variance of at most twice the mean of the sum
  over all groups `G` of the square of the change of `g` when `G` is removed.
* `rareGroups`: the probability that given groups are all present is at most the product of the
  numbers `exp (-(β - 1) * m)`, where `m` is the excess of a group.

An interface is determined by its groups, so its law is a law on families of groups
(`exists_family_law`), and the theorems of `Ising/GroupRelax` apply.  Three facts about interfaces
are used.

* `Removal`: removing a group multiplies the weight by a factor that is exponential in the excess.
* `Influence`: this factor hardly depends on the other groups.
* `Joining`: two groups that are not close to each other can be added together.
-/

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site)

variable {k : ℕ}

/-- **Joining.**  If `G` can be added to the groups in `𝒮`, and so can `G'`, and if these two groups
are not close to each other, then both can be added together. -/
def Joining (k : ℕ) : Prop :=
  open scoped Classical in
  ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
    ∀ U ∈ capped M (cylinder Q H H), ∀ U' ∈ capped M (cylinder Q H H),
      ∀ (𝒮 : Finset (Finset (Walls.Cell k → Walls.Col))) (G G' : Finset (Walls.Cell k → Walls.Col)),
        groupsOf U = insert G 𝒮 → groupsOf U' = insert G' 𝒮 → G ≠ G' →
          Groups.FarApart Groups.plaqs (Groups.root k) G G' →
            ∃ V ∈ capped M (cylinder Q H H), groupsOf V = insert G (insert G' 𝒮)

/-! ## Nearness as a finite sum -/

theorem load_ne_zero_iff {G : Finset (Walls.Cell k → Walls.Col)}
    (hG : ∀ b ∈ G, Walls.IsStandard b) {u : Walls.Cell k} :
    Groups.load Groups.plaqs G u ≠ 0 ↔ u ∈ G.biUnion Groups.support := by
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    by_contra hcon
    refine h (Finset.sum_eq_zero fun b hb ↦ ?_)
    by_contra hb'
    exact hcon ⟨b, hb, (Groups.mem_support (hG b hb).config).2
      ((Groups.plaqs_ne_zero (hG b hb).config).1 hb')⟩
  · rintro ⟨b, hb, hu⟩ h
    have h₁ := Groups.one_le_load (n := Groups.plaqs) hb
      ((Groups.plaqs_ne_zero (hG b hb).config).2 ((Groups.mem_support (hG b hb).config).1 hu))
    rw [h] at h₁
    exact absurd h₁ (by norm_num)

theorem nearness_eq {G G' : Finset (Walls.Cell k → Walls.Col)}
    (hG : ∀ b ∈ G, Walls.IsStandard b) (hG' : ∀ b ∈ G', Walls.IsStandard b) (α : ℝ) :
    nearness α G G' = ∑ u ∈ G.biUnion Groups.support, ∑ u' ∈ G'.biUnion Groups.support,
      Real.exp (-(α * dist u u')) := by
  obtain ⟨f, hf⟩ : ∃ f : Site k → Site k → ℝ, ∀ u u', f u u' =
      if Groups.load Groups.plaqs G u ≠ 0 ∧ Groups.load Groups.plaqs G' u' ≠ 0 then
        Real.exp (-(α * dist u u')) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have h₁ : nearness α G G' = ∑ᶠ u : Site k, ∑ᶠ u' : Site k, f u u' :=
    finsum_congr fun u ↦ finsum_congr fun u' ↦ (hf u u').symm
  have h₂ : ∀ u, ∑ᶠ u' : Site k, f u u' = ∑ u' ∈ G'.biUnion Groups.support, f u u' := by
    intro u
    refine finsum_eq_sum_of_support_subset _ fun u' hu' ↦ ?_
    by_contra hcon
    exact hu' ((hf u u').trans
      (if_neg fun h ↦ hcon (Finset.mem_coe.2 ((load_ne_zero_iff hG').1 h.2))))
  have h₃ : ∑ᶠ u : Site k, ∑ u' ∈ G'.biUnion Groups.support, f u u' =
      ∑ u ∈ G.biUnion Groups.support, ∑ u' ∈ G'.biUnion Groups.support, f u u' := by
    refine finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_
    by_contra hcon
    exact hu (Finset.sum_eq_zero fun u' _ ↦ (hf u u').trans
      (if_neg fun h ↦ hcon (Finset.mem_coe.2 ((load_ne_zero_iff hG).1 h.1))))
  rw [h₁, finsum_congr h₂, h₃]
  exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun u' hu' ↦ (hf u u').trans
    (if_pos ⟨(load_ne_zero_iff hG).2 hu, (load_ne_zero_iff hG').2 hu'⟩)

/-! ## The law on families of groups -/

/-- **The law of an interface as a law on families of groups.**  `F` is the set of the families, `w`
their weight, and `g'` is the function `g` of the interface as a function of the family. -/
theorem exists_family_law (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))}
    {F₀ : Finset (Finset (Site (k + 1)))} (hflat : ∀ U ∈ F₀, U ∈ flatInterfaces Λ)
    (W g : Finset (Site (k + 1)) → ℝ) :
    ∃ (F : Finset (Finset (Finset (Walls.Cell k → Walls.Col))))
      (w g' : Finset (Finset (Walls.Cell k → Walls.Col)) → ℝ),
      (∀ 𝒮, 𝒮 ∈ F ↔ ∃ U ∈ F₀, groupsOf U = 𝒮) ∧ (∀ U ∈ F₀, w (groupsOf U) = W U) ∧
        (∀ U ∈ F₀, g' (groupsOf U) = g U) ∧
          ∀ φ : Finset (Finset (Walls.Cell k → Walls.Col)) → ℝ,
            ∑ 𝒮 ∈ F, φ 𝒮 = ∑ U ∈ F₀, φ (groupsOf U) := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Finset (Finset (Walls.Cell k → Walls.Col)) → Finset (Site (k + 1)),
      ∀ U ∈ F₀, ψ (groupsOf U) = U := by
    refine ⟨Function.invFunOn groupsOf (F₀ : Set (Finset (Site (k + 1)))), fun U hU ↦ ?_⟩
    have hinj : Set.InjOn groupsOf (F₀ : Set (Finset (Site (k + 1)))) := fun U hU V hV h ↦
      eq_of_groupsOf_eq hk (hflat U hU) (hflat V hV) h
    exact hinj.leftInvOn_invFunOn hU
  exact ⟨F₀.image groupsOf, fun 𝒮 ↦ W (ψ 𝒮), fun 𝒮 ↦ g (ψ 𝒮), fun 𝒮 ↦ Finset.mem_image,
    fun U hU ↦ congrArg W (hψ U hU), fun U hU ↦ congrArg g (hψ U hU),
    fun φ ↦ Finset.sum_image fun U hU V hV h ↦
      (hψ U hU).symm.trans ((congrArg ψ h).trans (hψ V hV))⟩

/-! ## The theorems -/

/-- **The groups relax**, for a base of dimension at least two. -/
theorem groupsRelax (hk : 2 ≤ k) (hremoval : Removal k) (hinfluence : Influence k)
    (hjoining : Joining k) : GroupsRelax k := by
  classical
  obtain ⟨c₀, hd⟩ := Groups.exists_countData hk
  obtain ⟨β₁, hremoval⟩ := hremoval
  obtain ⟨c, hc, β₂, hinfluence⟩ := hinfluence
  obtain ⟨T, hT⟩ : ∃ T, T = GroupRelax.threshold k c₀ (5 ^ k) (3 ^ k) := ⟨_, rfl⟩
  refine ⟨max (max β₁ β₂) (max (max 1 (c * k)) (3 / 2 * T + 1)), fun β hβ L H M Q hQ g ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₃ : 1 ≤ β :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβ₄ : c * k ≤ β :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβ₅ : 3 / 2 * T + 1 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hrem := hremoval β hβ₁ L H M Q hQ
  have hinf := hinfluence β hβ₂ L H M Q hQ
  have hjoi := hjoining L H M Q hQ
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = capped M (cylinder Q H H) := ⟨_, rfl⟩
  rw [← hF₀] at hrem hinf hjoi ⊢
  have hflat : ∀ U ∈ F₀, U ∈ flatInterfaces (cylinder Q H H) := by
    intro U hU
    rw [hF₀] at hU
    exact (Finset.mem_filter.1 hU).1
  -- the weights
  obtain ⟨W, hW⟩ : ∃ W, W = surfaceWeight β Q H := ⟨_, rfl⟩
  have hW₀ : ∀ U, 0 < W U := fun U ↦ by
    rw [hW]
    exact Real.exp_pos _
  have hlog : ∀ U V, Real.log (W U / W V) = surfaceEnergy β (cylinder Q H H) (H / 4) V -
      surfaceEnergy β (cylinder Q H H) (H / 4) U := by
    intro U V
    rw [hW]
    unfold surfaceWeight
    rw [← Real.exp_sub, Real.log_exp]
    ring
  rw [← hW] at hrem ⊢
  -- removing a group removes it from the family
  have hstep : ∀ U ∈ F₀, ∀ G ∈ groupsOf U,
      remove U G ∈ F₀ ∧ groupsOf (remove U G) = (groupsOf U).erase G := by
    intro U hU G hG
    obtain ⟨-, h₁, h₂, -⟩ := (hrem U hU).2 G hG
    exact ⟨h₁, Finset.ext fun A ↦ (h₂ A).trans (and_comm.trans Finset.mem_erase.symm)⟩
  obtain ⟨F, w, g', hmem, hw, hg', hsum⟩ := exists_family_law hk hflat W g
  -- taking a group away from a family
  have hdown : ∀ 𝒮 G, G ∉ 𝒮 → insert G 𝒮 ∈ F → ∃ U ∈ F₀, groupsOf U = insert G 𝒮 ∧
      G ∈ groupsOf U ∧ remove U G ∈ F₀ ∧ groupsOf (remove U G) = 𝒮 := by
    intro 𝒮 G hG h
    obtain ⟨U, hU, e⟩ := (hmem _).1 h
    have hGU : G ∈ groupsOf U := by
      rw [e]
      exact Finset.mem_insert_self G 𝒮
    obtain ⟨h₁, h₂⟩ := hstep U hU G hGU
    exact ⟨U, hU, e, hGU, h₁, by rw [h₂, e, Finset.erase_insert hG]⟩
  have hstd : ∀ U ∈ F₀, ∀ G ∈ groupsOf U, ∀ b ∈ G, Walls.IsStandard b ∧ Walls.IsInterface b :=
    fun U hU G hG b hb ↦ (walls_of_interface hk (hflat U hU)).2.2 b
      ((mem_groupsOf.1 hG).subset hb)
  have key := GroupRelax.groups_relax hd (𝒫 := F.biUnion id) (F := F) (w := w)
    (rate := 2 / 3 * (β - 1)) (a := β / c)
    (by
      intro G hG
      obtain ⟨𝒮, h𝒮, hG𝒮⟩ := Finset.mem_biUnion.1 hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      have hGU : G ∈ groupsOf U := by
        rw [e]
        exact hG𝒮
      exact ⟨(mem_groupsOf.1 hGU).isStd (Groups.one_le_root hk), hstd U hU G hGU⟩)
    (fun 𝒮 h𝒮 G hG ↦ Finset.mem_biUnion.2 ⟨𝒮, h𝒮, hG⟩)
    (by
      intro 𝒮 h𝒮 G hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      obtain ⟨h₁, h₂⟩ := hstep U hU G (by rw [e]; exact hG)
      exact (hmem _).2 ⟨remove U G, h₁, by rw [h₂, e]⟩)
    (by
      intro 𝒮 G G' h h' hne hfar
      obtain ⟨U, hU, e⟩ := (hmem _).1 h
      obtain ⟨U', hU', e'⟩ := (hmem _).1 h'
      obtain ⟨V, hV, e''⟩ := hjoi U hU U' hU' 𝒮 G G' e e' hne hfar
      exact (hmem _).2 ⟨V, hV, e''⟩)
    (by
      intro 𝒮 h𝒮
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      rw [← e, hw U hU]
      exact hW₀ U)
    (by
      -- the price of one group
      intro 𝒮 G hG h
      obtain ⟨U, hU, e, hGU, h₁, h₂⟩ := hdown 𝒮 G hG h
      have h₃ : W U ≤ Real.exp (-((β - 1) * groupExcess G)) * W (remove U G) :=
        ((hrem U hU).2 G hGU).2.2.2.2
      have e₁ : w (insert G 𝒮) = W U := by
        rw [← e]
        exact hw U hU
      have e₂ : w 𝒮 = W (remove U G) := by
        have h₄ := hw _ h₁
        rwa [h₂] at h₄
      rw [e₁, e₂]
      refine h₃.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (hW₀ _).le)
      have h₄ : 2 * ((∑ b ∈ G, Walls.size b : ℕ) : ℤ) ≤ 3 * groupExcess G :=
        Groups.two_mul_sum_size_le fun b hb ↦ (hstd U hU G hGU b hb).1.config
      have h₅ : (2 : ℝ) * ((∑ b ∈ G, Walls.size b : ℕ) : ℝ) ≤ 3 * (groupExcess G : ℝ) := by
        have h₆ : ((2 * ((∑ b ∈ G, Walls.size b : ℕ) : ℤ) : ℤ) : ℝ) ≤
            ((3 * groupExcess G : ℤ) : ℝ) := Int.cast_le.2 h₄
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h₆
      have h₆ := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 hβ₃)
      linarith)
    (by
      -- the influence of one group on another
      intro 𝒮 G G' hG hG' hne h
      have hGn : G ∉ insert G' 𝒮 := fun h' ↦ (Finset.mem_insert.1 h').elim hne hG
      have hGn' : G' ∉ insert G 𝒮 := fun h' ↦ (Finset.mem_insert.1 h').elim (Ne.symm hne) hG'
      obtain ⟨U, hU, e, hGU, h₁, h₂⟩ := hdown (insert G' 𝒮) G hGn h
      have hGU' : G' ∈ groupsOf U := by
        rw [e]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self G' 𝒮)
      obtain ⟨h₃, h₄⟩ := hstep U hU G' hGU'
      rw [e, Finset.insert_comm, Finset.erase_insert hGn'] at h₄
      obtain ⟨h₅, h₆⟩ := hstep (remove U G) h₁ G' (by
        rw [h₂]
        exact Finset.mem_insert_self G' 𝒮)
      rw [h₂, Finset.erase_insert hG'] at h₆
      have h₇ : remove (remove U G) G' = remove U (G ∪ G') := by
        refine eq_remove_union hk (hflat _ h₅) hGU hGU' fun A ↦ ?_
        rw [h₆, e, Finset.mem_insert, Finset.mem_insert]
        constructor
        · intro hA
          exact ⟨Or.inr (Or.inr hA), fun e' ↦ hG (by rw [← e']; exact hA),
            fun e' ↦ hG' (by rw [← e']; exact hA)⟩
        · rintro ⟨hA | hA | hA, h₇, h₈⟩
          · exact absurd hA h₇
          · exact absurd hA h₈
          · exact hA
      have e₁ : w (insert G (insert G' 𝒮)) = W U := by
        rw [← e]
        exact hw U hU
      have e₂ : w (insert G' 𝒮) = W (remove U G) := by
        rw [← h₂]
        exact hw _ h₁
      have e₃ : w (insert G 𝒮) = W (remove U G') := by
        rw [← h₄]
        exact hw _ h₃
      have e₄ : w 𝒮 = W (remove U (G ∪ G')) := by
        have h₈ := hw _ h₅
        rwa [h₆, h₇] at h₈
      have h₈ := hinf U hU G hGU G' hGU' hne
      rw [nearness_eq (fun b hb ↦ (hstd U hU G hGU b hb).1)
        fun b hb ↦ (hstd U hU G' hGU' b hb).1] at h₈
      rw [e₁, e₂, e₃, e₄, hlog, hlog]
      refine le_trans (le_of_eq ?_) h₈
      rw [← abs_neg]
      congr 1
      ring)
    ((le_div_iff₀ hc).2 (by linarith))
    (by
      rw [← hT]
      linarith)
    g'
  -- back to interfaces
  have hZ : ∑ 𝒮 ∈ F, w 𝒮 = ∑ U ∈ F₀, W U :=
    (hsum fun 𝒮 ↦ w 𝒮).trans (Finset.sum_congr rfl fun U hU ↦ hw U hU)
  have hm : ∑ 𝒮 ∈ F, w 𝒮 * g' 𝒮 = ∑ U ∈ F₀, W U * g U := by
    have h : ∑ 𝒮 ∈ F, w 𝒮 * g' 𝒮 = ∑ U ∈ F₀, w (groupsOf U) * g' (groupsOf U) :=
      hsum fun 𝒮 ↦ w 𝒮 * g' 𝒮
    rw [h]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [hw U hU, hg' U hU]
  have hl : ∀ m : ℝ, ∑ 𝒮 ∈ F, w 𝒮 * (g' 𝒮 - m) ^ 2 = ∑ U ∈ F₀, W U * (g U - m) ^ 2 := by
    intro m
    have h : ∑ 𝒮 ∈ F, w 𝒮 * (g' 𝒮 - m) ^ 2 =
        ∑ U ∈ F₀, w (groupsOf U) * (g' (groupsOf U) - m) ^ 2 :=
      hsum fun 𝒮 ↦ w 𝒮 * (g' 𝒮 - m) ^ 2
    rw [h]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [hw U hU, hg' U hU]
  have hr : ∑ 𝒮 ∈ F, ∑ G ∈ 𝒮, w 𝒮 * (g' 𝒮 - g' (𝒮.erase G)) ^ 2 =
      ∑ U ∈ F₀, W U * ∑ G ∈ groupsOf U, (g U - g (remove U G)) ^ 2 := by
    have h : ∑ 𝒮 ∈ F, ∑ G ∈ 𝒮, w 𝒮 * (g' 𝒮 - g' (𝒮.erase G)) ^ 2 =
        ∑ U ∈ F₀, ∑ G ∈ groupsOf U,
          w (groupsOf U) * (g' (groupsOf U) - g' ((groupsOf U).erase G)) ^ 2 :=
      hsum fun 𝒮 ↦ ∑ G ∈ 𝒮, w 𝒮 * (g' 𝒮 - g' (𝒮.erase G)) ^ 2
    rw [h]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    obtain ⟨h₁, h₂⟩ := hstep U hU G hG
    rw [hw U hU, hg' U hU, ← h₂, hg' _ h₁]
  rw [hZ, hm, hl, hr] at key
  have h₀ : 0 ≤ ∑ U ∈ F₀, W U := Finset.sum_nonneg fun U _ ↦ (hW₀ U).le
  exact (div_le_div_of_nonneg_right key h₀).trans (le_of_eq (mul_div_assoc _ _ _))

/-- **Groups are rare**, for a base of dimension at least two. -/
theorem rareGroups (hk : 2 ≤ k) (hremoval : Removal k) : RareGroups k := by
  classical
  obtain ⟨β₁, hremoval⟩ := hremoval
  refine ⟨β₁, fun β hβ L H M Q hQ T ↦ ?_⟩
  have hrem := hremoval β hβ L H M Q hQ
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = capped M (cylinder Q H H) := ⟨_, rfl⟩
  rw [← hF₀] at hrem ⊢
  have hflat : ∀ U ∈ F₀, U ∈ flatInterfaces (cylinder Q H H) := by
    intro U hU
    rw [hF₀] at hU
    exact (Finset.mem_filter.1 hU).1
  obtain ⟨W, hW⟩ : ∃ W, W = surfaceWeight β Q H := ⟨_, rfl⟩
  have hW₀ : ∀ U, 0 < W U := fun U ↦ by
    rw [hW]
    exact Real.exp_pos _
  rw [← hW] at hrem ⊢
  have hstep : ∀ U ∈ F₀, ∀ G ∈ groupsOf U,
      remove U G ∈ F₀ ∧ groupsOf (remove U G) = (groupsOf U).erase G := by
    intro U hU G hG
    obtain ⟨-, h₁, h₂, -⟩ := (hrem U hU).2 G hG
    exact ⟨h₁, Finset.ext fun A ↦ (h₂ A).trans (and_comm.trans Finset.mem_erase.symm)⟩
  obtain ⟨F, w, _, hmem, hw, -, hsum⟩ := exists_family_law hk hflat W W
  have key : ∑ 𝒮 ∈ F with T ⊆ 𝒮, w 𝒮 ≤
      (∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G))) * ∑ 𝒮 ∈ F, w 𝒮 := by
    refine GroupRelax.sum_containing_le ?_ ?_ (fun _ ↦ (Real.exp_pos _).le) ?_ T
    · intro 𝒮 h𝒮 G hG
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      obtain ⟨h₁, h₂⟩ := hstep U hU G (by rw [e]; exact hG)
      exact (hmem _).2 ⟨remove U G, h₁, by rw [h₂, e]⟩
    · intro 𝒮 h𝒮
      obtain ⟨U, hU, e⟩ := (hmem 𝒮).1 h𝒮
      rw [← e, hw U hU]
      exact (hW₀ U).le
    · intro 𝒮 G hG h
      obtain ⟨U, hU, e⟩ := (hmem _).1 h
      have hGU : G ∈ groupsOf U := by
        rw [e]
        exact Finset.mem_insert_self G 𝒮
      obtain ⟨h₁, h₂⟩ := hstep U hU G hGU
      rw [e, Finset.erase_insert hG] at h₂
      have h₃ : W U ≤ Real.exp (-((β - 1) * groupExcess G)) * W (remove U G) :=
        ((hrem U hU).2 G hGU).2.2.2.2
      rw [← hw U hU, ← hw _ h₁, h₂, e] at h₃
      exact h₃
  have hZ : ∑ 𝒮 ∈ F, w 𝒮 = ∑ U ∈ F₀, W U :=
    (hsum fun 𝒮 ↦ w 𝒮).trans (Finset.sum_congr rfl fun U hU ↦ hw U hU)
  have hA : chance F₀ W (fun U ↦ T ⊆ groupsOf U) =
      (∑ 𝒮 ∈ F with T ⊆ 𝒮, w 𝒮) / ∑ U ∈ F₀, W U := by
    have h : ∑ 𝒮 ∈ F, (if T ⊆ 𝒮 then w 𝒮 else 0) =
        ∑ U ∈ F₀, (if T ⊆ groupsOf U then w (groupsOf U) else 0) :=
      hsum fun 𝒮 ↦ if T ⊆ 𝒮 then w 𝒮 else 0
    rw [Finset.sum_filter, h]
    unfold chance avg
    refine congrArg (fun t : ℝ ↦ t / ∑ U ∈ F₀, W U) (Finset.sum_congr rfl fun U hU ↦ ?_)
    by_cases hT : T ⊆ groupsOf U
    · exact ((congrArg (fun t : ℝ ↦ W U * t) (if_pos hT)).trans (mul_one _)).trans
        ((hw U hU).symm.trans (if_pos hT).symm)
    · exact ((congrArg (fun t : ℝ ↦ W U * t) (if_neg hT)).trans (mul_zero _)).trans
        (if_neg hT).symm
  rw [hZ] at key
  rw [hA]
  exact div_le_of_le_mul₀ (Finset.sum_nonneg fun U _ ↦ (hW₀ U).le)
    (Finset.prod_nonneg fun G _ ↦ (Real.exp_pos _).le) key

end ColdIsing.Frame

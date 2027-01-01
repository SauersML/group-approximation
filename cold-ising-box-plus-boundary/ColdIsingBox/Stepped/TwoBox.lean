/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Bound
public import ColdIsingBox.Stepped.Plane
public import ColdIsingBox.ClusterExpansion.Perturb

/-!
# `Θ_R` in two boxes

Lemma L9 of `DESIGN-P7.md`: for `Q ⊆ Q'` and `R` at distance `d` from the complement of `Q`,
`|Θ^Q_R - Θ^{Q'}_R| ≤ exp (-c |R| / 8) · n_R · exp (-β d / 32)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site Bond bd spins cost contours mem_contours Escapes)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)

variable {k H L L' M Rm Rm' : ℕ} {g : Cell k → ℤ} {Q Q' : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {G : Finset (Cell k → Col)} {β : ℝ}

theorem cylinder_mono_base (h : Q ⊆ Q') (p q : ℕ) : cylinder Q p q ⊆ cylinder Q' p q :=
  fun _ hx ↦ mem_cylinder_iff.2 ⟨(mem_cylinder_iff.1 hx).1, h (mem_cylinder_iff.1 hx).2⟩

theorem Phi_mono (h : Q ⊆ Q') : Phi Q H ⊆ Phi Q' H := by
  intro F hF
  obtain ⟨hF, hp⟩ := mem_filter.1 hF
  obtain ⟨K, hK, e⟩ := mem_image.1 hF
  exact mem_filter.2 ⟨mem_image.2 ⟨K, mem_powerset.2 ((mem_powerset.1 hK).trans
    (contours_mono (cylinder_mono_base h _ _))), e⟩, hp⟩

theorem mem_Phi_of_subset {F : Finset (Site k)} (hF : F ∈ Phi Q' H) (h : F ⊆ Q) : F ∈ Phi Q H := by
  obtain ⟨hF, hp⟩ := mem_filter.1 hF
  obtain ⟨K, hK, e⟩ := mem_image.1 hF
  refine mem_filter.2 ⟨mem_image.2 ⟨K, mem_powerset.2 fun Γ hΓ ↦ ?_, e⟩, hp⟩
  obtain ⟨⟨V, hV, eV⟩, h'⟩ := mem_contours.1 (mem_powerset.1 hK hΓ)
  refine mem_contours.2 ⟨⟨V, (subset_cylinder_of_bdry (F := F) hV fun b hb ↦ ?_).trans
    (cylinder_mono_base h _ _), eV⟩, h'⟩
  rw [← e]
  exact mem_image_of_mem _ (mem_biUnion.2 ⟨Γ, hΓ, eV ▸ hb⟩)

theorem fC_two (hQ : Q ⊆ Q') {F : Finset (Site k)} (h : F ⊆ Q)
    (T : Finset (Finset (Cell k → Col))) :
    fC H Q β b₀ S F T = fC H Q' β b₀ S F T := by
  unfold fC
  rw [fval_eq_plane h, fval_eq_plane (h.trans hQ)]

theorem DC_two (hQ : Q ⊆ Q') {F : Finset (Site k)} (h : F ⊆ Q) :
    DC H Q β F G = DC H Q' β F G := by
  unfold DC
  rw [fC_two hQ h, fC_two hQ h]

/-- A group of the larger box whose walls lie over the smaller one is a group of the smaller. -/
theorem isAllowed_of_support (hk : 2 ≤ k) (hS : Sizes k L H M Q) (hG : IsAllowed Q' M G)
    (hsup : ∀ b ∈ G, Groups.support b ⊆ Q) : IsAllowed Q M G := by
  refine ⟨hG.std, hG.separate, hG.connected, fun b hb x hx ↦ ?_, hG.cap⟩
  have P := facts_of_two_le hk
  have c := (hG.separate.1 b hb).config
  have out : ∀ y ∉ Q, y ∉ near (bad b) := fun y hy hn ↦ hy (hsup b hb ((Groups.mem_support c).2 hn))
  have step : ∀ p q, ColdIsing.Frame.OutStep Q p q → b p = b q := by
    have face : ∀ (p : Cell k) (i : Fin k), p ∉ Q → b p = b (p + dir i) := by
      intro p i hp
      by_contra hne
      have hv : p + dir i ∈ (Piece.face p i).verts := by
        refine (P.mem_face).2 ⟨?_, ?_⟩
        all_goals
          intro j
          rw [dir, Pi.add_apply, Pi.single_apply]
          split_ifs <;> omega
      exact out p hp ⟨p + dir i, ⟨Piece.face p i, hne, hv⟩, (P.mem_face.1 hv).1⟩
    rintro p q ⟨hp, hq, i, e | e⟩
    · rw [e]
      exact face p i hp
    · rw [e]
      exact (face q i hq).symm
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := Finset.exists_notMem (Q ∪ Q')
  rw [mem_union, not_or] at hz
  have path := hS.connected hk x hx z hz.1
  have same : b x = b z := by
    clear hz
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step _ _ h)
  rw [same]
  exact hG.outside b hb z hz.2

/-- A linked foot is longer than the distance between any two of its cells. -/
theorem gap_lt_card {F : Finset (Site k)} (hF : FootLinked F) {y z : Site k} (hy : y ∈ F)
    (hz : z ∈ F) : Groups.gap y z < F.card := by
  have pos : 0 < F.card := card_pos.2 ⟨y, hy⟩
  have key : Groups.gap y z ≤ F.card - 1 := by
    refine Groups.gap_le_iff.2 fun j ↦ ?_
    have line : ∀ a ∈ F, ∀ b ∈ F, a j ≤ b j → (b j - a j).toNat + 1 ≤ F.card := by
      intro a ha b hb hab
      have sub : Finset.Icc (a j) (b j) ⊆ F.image fun w ↦ w j := by
        intro c hc
        obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hc
        exact mem_image.2 (exists_coord_eq hF ha hb j h₁ h₂)
      have := (card_le_card sub).trans card_image_le
      rw [Int.card_Icc] at this
      omega
    rcases le_total (y j) (z j) with h | h
    · have := line y hy z hz h
      omega
    · have := line z hz y hy h
      omega
  omega

theorem load_le_sum_size (hG : ∀ b ∈ G, IsConfig 0 b) (v : Site k) :
    Groups.load Groups.plaqs G v ≤ ∑ b ∈ G, Walls.size b := by
  unfold Groups.load
  refine sum_le_sum fun b hb ↦ ?_
  exact Set.ncard_le_ncard (fun q hq ↦ ⟨hq.1, hq.2.1⟩) (Groups.finite_own (hG b hb))

/-- The constant of the bound for the feet that reach far from a group. -/
noncomputable def farC (k : ℕ) : ℝ := 192 * ((k + 1 : ℕ) : ℝ) * 45 ^ k

theorem farC_nonneg (k : ℕ) : 0 ≤ farC k := by
  unfold farC
  positivity

/-- **The long feet of one group have a small total.** -/
theorem exists_sum_DC_far_le (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → ∀ G ∈ pool g Q H M b₀ S, ∀ d : ℕ,
      ∑ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G), |DC H Q β F G| ≤
        farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3 * 3 ^ k := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  refine ⟨max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (1 + Real.log q)),
    fun β hβ g Q H L M Rm b₀ S h G hG d ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (1 + Real.log q) ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ₁
  have hA := allowed_of_pool hk h hG
  have h0 := flat_env hk h
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ b ∈ G, Walls.size b := ⟨_, rfl⟩
  have hc : ∀ b ∈ G, IsConfig 0 b := allowed_config hA
  have load : ∀ v, Groups.load Groups.plaqs G v ≤ m := fun v ↦ hm ▸ load_le_sum_size hc v
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * (1 + m) *
      Real.exp (-(β * d / 8)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₀ := by
    rw [hK₀]
    positivity
  have each : ∀ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G),
      |DC H Q β F G| ≤ K₀ * q⁻¹ ^ F.card := by
    intro F hF
    obtain ⟨-, hd, -⟩ := mem_filter.1 hF
    have b₁ : |fC H Q β flatB ∅ F {G}| ≤ footB k β F.card m := by
      refine abs_fC_le hk h0 (admissible_flat_single hA) hβ₁ fun v _ ↦ ?_
      rw [singleton_biUnion, id_eq, empty_union]
      exact (load_flat_insert G v).trans (load v)
    have b₂ : |fC H Q β flatB ∅ F ∅| ≤ footB k β F.card m := by
      refine abs_fC_le hk h0 (admissible_empty _ _) hβ₁ fun v _ ↦ ?_
      rw [biUnion_empty, union_empty]
      refine (load_flat_insert ∅ v).trans ?_
      unfold Groups.load
      rw [sum_empty]
      exact Nat.zero_le _
    have two : |DC H Q β F G| ≤ 2 * footB k β F.card m := by
      unfold DC
      exact (abs_sub _ _).trans (by linarith)
    have dec : (F.card : ℝ) * Real.exp (-β / 4 * F.card) ≤
        Real.exp (-(β * d / 8)) * q⁻¹ ^ F.card := by
      have n0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
      have dn : (d : ℝ) ≤ F.card := by exact_mod_cast hd.le
      have a : (F.card : ℝ) ≤ Real.exp F.card := by linarith [Real.add_one_le_exp (F.card : ℝ)]
      have e : q⁻¹ ^ F.card = Real.exp (F.card * -Real.log q) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hq0]
      rw [e, ← Real.exp_add]
      refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₁ := mul_le_mul_of_nonneg_right hβ₂ n0
      have h₂ := mul_le_mul_of_nonneg_left dn hβ0
      nlinarith
    refine two.trans ?_
    have e : 2 * footB k β F.card m = 32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * (1 + m) *
        ((F.card : ℝ) * Real.exp (-β / 4 * F.card)) := by
      unfold footB
      rw [Nat.cast_mul (F.card) (3 ^ k), Nat.cast_pow 3 k, Nat.cast_ofNat]
      ring
    rw [e, hK₀, mul_assoc (32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * (1 + m))]
    exact mul_le_mul_of_nonneg_left dec (by positivity)
  have total : ∑ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G), q⁻¹ ^ F.card ≤
      (thick G).card := by
    have cover : ∀ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G),
        q⁻¹ ^ F.card ≤ ∑ x ∈ thick G, if x ∈ F then q⁻¹ ^ F.card else 0 := by
      intro F hF
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (mem_filter.1 hF).2.2
      have one := single_le_sum (f := fun x ↦ if x ∈ F then q⁻¹ ^ F.card else 0)
        (fun y _ ↦ by
          split_ifs
          · exact pow_nonneg (inv_nonneg.2 hq0.le) _
          · exact le_rfl) hx'
      rwa [if_pos hx] at one
    refine (sum_le_sum cover).trans ?_
    rw [sum_comm]
    have each' : ∀ x ∈ thick G, (∑ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G),
        if x ∈ F then q⁻¹ ^ F.card else 0) ≤ 1 := by
      intro x _
      rw [← sum_filter, hq]
      refine Groups.sum_linked_le_one x _ fun F hF ↦ ⟨(mem_filter.1 hF).2, ?_⟩
      exact (mem_filter.1 (mem_filter.1 (mem_filter.1 hF).1).1).2.2
    refine (sum_le_sum each').trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]
  have size : 2 * (m : ℝ) ≤ 3 * (groupExcess G : ℝ) := by
    have h₂ := Groups.two_mul_sum_size_le (G := G) hc
    rw [← hm] at h₂
    unfold groupExcess
    exact_mod_cast h₂
  have one : (1 : ℝ) ≤ (groupExcess G : ℝ) := by exact_mod_cast one_le_groupExcess hk hA
  have cells : ((thick G).card : ℝ) ≤ 15 ^ k * m := by
    refine le_trans (Nat.cast_le.2 (card_le_card (thick_subset_fat hk G))) ?_
    rw [hm]
    exact card_fat_allowed hk hA
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (total.trans cells) hK0).trans ?_
  have e45 : (45 : ℝ) ^ k = 3 ^ k * 15 ^ k := by
    rw [← mul_pow]
    norm_num
  have prod : (1 + (m : ℝ)) * m ≤ 6 * (groupExcess G : ℝ) ^ 2 := by
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h₁ : 1 + (m : ℝ) ≤ 3 * (groupExcess G : ℝ) := by linarith
    have h₂ : (m : ℝ) ≤ 2 * (groupExcess G : ℝ) := by linarith
    have := mul_le_mul h₁ h₂ m0 (by linarith)
    nlinarith
  have := mul_le_mul_of_nonneg_left prod
    (show 0 ≤ 32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * 15 ^ k * Real.exp (-(β * d / 8)) by positivity)
  rw [hK₀]
  unfold farC
  rw [e45]
  nlinarith [this]

/-- The change in the sum of the interactions of one group alone. -/
noncomputable def shiftD (H : ℕ) (Q Q' : Finset (Site k)) (β : ℝ)
    (G : Finset (Cell k → Col)) : ℝ :=
  ∑ F ∈ Phi Q' H, DC H Q' β F G - ∑ F ∈ Phi Q H, DC H Q β F G

theorem abs_shiftD_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (h' : Env g Q' H L' M Rm' b₀ S)
    (hQ : Q ⊆ Q') (hG : G ∈ pool g Q H M b₀ S) (hG' : G ∈ pool g Q' H M b₀ S) {d : ℕ}
    {R : Finset (Site k)} (hR : R ⊆ Q) (hd : ∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z)
    (ht : thick G ⊆ R)
    (far : ∑ F ∈ (Phi Q H).filter (fun F ↦ d < F.card ∧ Meets F G), |DC H Q β F G| ≤
        farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8)))
    (far' : ∑ F ∈ (Phi Q' H).filter (fun F ↦ d < F.card ∧ Meets F G), |DC H Q' β F G| ≤
        farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8))) :
    |shiftD H Q Q' β G| ≤ 2 * farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8)) := by
  have inner : (Phi Q' H).filter (fun F ↦ F ⊆ Q) = (Phi Q H).filter (fun F ↦ F ⊆ Q) := by
    ext F
    simp only [mem_filter]
    exact and_congr_left fun hF ↦ ⟨fun h₁ ↦ mem_Phi_of_subset h₁ hF, fun h₁ ↦ Phi_mono hQ h₁⟩
  have same : ∑ F ∈ (Phi Q' H).filter (fun F ↦ F ⊆ Q), DC H Q' β F G =
      ∑ F ∈ (Phi Q H).filter (fun F ↦ F ⊆ Q), DC H Q β F G := by
    rw [inner]
    exact sum_congr rfl fun F hF ↦ (DC_two hQ (mem_filter.1 hF).2).symm
  have outer : ∀ (P : Finset (Site k)) (Lp Rp : ℕ), Env g P H Lp M Rp b₀ S →
      G ∈ pool g P H M b₀ S →
      ∑ F ∈ (Phi P H).filter (fun F ↦ d < F.card ∧ Meets F G), |DC H P β F G| ≤
        farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8)) →
      |∑ F ∈ (Phi P H).filter (fun F ↦ ¬ F ⊆ Q), DC H P β F G| ≤
        farC k * (groupExcess G : ℝ) ^ 2 * Real.exp (-(β * d / 8)) := by
    intro P Lp Rp e hP hfar
    have e₁ : ∑ F ∈ (Phi P H).filter (fun F ↦ ¬ F ⊆ Q), DC H P β F G =
        ∑ F ∈ (Phi P H).filter (fun F ↦ ¬ F ⊆ Q ∧ Meets F G), DC H P β F G := by
      refine (sum_subset (monotone_filter_right _ fun _ _ h ↦ h.1) fun F hF hF' ↦ ?_).symm
      obtain ⟨hF, hn⟩ := mem_filter.1 hF
      exact DC_eq_zero hk e hP fun hm ↦ hF' (mem_filter.2 ⟨hF, hn, hm⟩)
    rw [e₁]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hfar)
    refine sum_le_sum_of_subset_of_nonneg (fun F hF ↦ ?_) fun _ _ _ ↦ abs_nonneg _
    obtain ⟨hF, hn, hm⟩ := mem_filter.1 hF
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hm
    obtain ⟨z, hz, hz'⟩ := not_subset.1 hn
    have long := gap_lt_card (mem_filter.1 hF).2.2 hx hz
    exact mem_filter.2 ⟨hF, lt_of_le_of_lt (hd x (ht hx') z hz') long, hm⟩
  have a := outer Q L Rm h hG far
  have b := outer Q' L' Rm' h' hG' far'
  unfold shiftD
  rw [← sum_filter_add_sum_filter_not (Phi Q' H) (fun F ↦ F ⊆ Q),
    ← sum_filter_add_sum_filter_not (Phi Q H) (fun F ↦ F ⊆ Q), same, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ((add_le_add b a).trans (le_of_eq ?_))
  ring

theorem abs_exp_sub_one_le_mul (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  have a := Real.add_one_le_exp t
  have b := Real.add_one_le_exp (-t)
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
    have c := mul_le_mul_of_nonneg_right b (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at c
    nlinarith
  · have le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    have c : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_left c (show 0 ≤ -t by linarith)
    linarith

/-- The change of one polymer's weight. -/
theorem abs_weight_change {α φ : Type*} [DecidableEq α] [DecidableEq φ]
    (A : Finset (α ⊕ φ)) (v v' : α ⊕ φ → ℝ) (e D : α → ℝ) (ρ σ : α ⊕ φ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (he : ∀ G ∈ A.toLeft, 0 ≤ e G)
    (hl : ∀ G ∈ A.toLeft, v' (.inl G) = v (.inl G) * Real.exp (-D G))
    (hr : ∀ F ∈ A.toRight, v' (.inr F) = v (.inr F))
    (hv : ∀ x ∈ A, |v x| ≤ ρ x) (hρ : ∀ x ∈ A, 0 ≤ ρ x)
    (hD₁ : ∀ G ∈ A.toLeft, |D G| ≤ 2 * e G) (hD₂ : ∀ G ∈ A.toLeft, |D G| ≤ K * e G ^ 2)
    (hσl : ∀ G ∈ A.toLeft, ρ (.inl G) * Real.exp (4 * e G) ≤ σ (.inl G))
    (hσr : ∀ F ∈ A.toRight, ρ (.inr F) ≤ σ (.inr F)) :
    |∏ x ∈ A, v' x - ∏ x ∈ A, v x| ≤ K * ∏ x ∈ A, σ x := by
  have split : ∀ f : α ⊕ φ → ℝ,
      ∏ x ∈ A, f x = (∏ G ∈ A.toLeft, f (.inl G)) * ∏ F ∈ A.toRight, f (.inr F) := by
    intro f
    conv_lhs => rw [← toLeft_disjSum_toRight (u := A)]
    rw [prod_disjSum]
  obtain ⟨t, ht⟩ : ∃ t, t = -∑ G ∈ A.toLeft, D G := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ G ∈ A.toLeft, e G := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ sum_nonneg he
  have change : ∏ x ∈ A, v' x = (∏ x ∈ A, v x) * Real.exp t := by
    rw [split v', split v, ht, ← sum_neg_distrib, Real.exp_sum, prod_congr rfl hl,
      prod_congr rfl hr, prod_mul_distrib]
    ring
  have t₁ : |t| ≤ 2 * E := by
    rw [ht, abs_neg, hE, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hD₁)
  have t₂ : |t| ≤ K * E ^ 2 := by
    rw [ht, abs_neg, hE]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hD₂).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg he) hK
  have x : |Real.exp t - 1| ≤ K * Real.exp (4 * E) := by
    refine (abs_exp_sub_one_le_mul t).trans ?_
    have sq : E ^ 2 ≤ Real.exp (2 * E) := by
      have a : E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
      have b : Real.exp (2 * E) = Real.exp E ^ 2 := by
        rw [sq, ← Real.exp_add, two_mul]
      rw [b]
      exact pow_le_pow_left₀ E0 a 2
    have h₁ : |t| ≤ K * Real.exp (2 * E) := t₂.trans (mul_le_mul_of_nonneg_left sq hK)
    have h₂ := mul_le_mul h₁ (Real.exp_le_exp.2 t₁) (Real.exp_pos _).le
      (mul_nonneg hK (Real.exp_pos _).le)
    refine h₂.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have w : |∏ y ∈ A, v y| ≤ ∏ y ∈ A, ρ y := by
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hv
  have grow : (∏ y ∈ A, ρ y) * Real.exp (4 * E) ≤ ∏ y ∈ A, σ y := by
    rw [split ρ, split σ, hE, mul_sum, Real.exp_sum, mul_right_comm, ← prod_mul_distrib]
    refine mul_le_mul (prod_le_prod₀ (fun G hG ↦ ?_) hσl)
      (prod_le_prod₀ (fun F hF ↦ hρ _ (mem_toRight.1 hF)) hσr)
      (prod_nonneg fun F hF ↦ hρ _ (mem_toRight.1 hF)) (prod_nonneg fun G hG ↦ ?_)
    · exact mul_nonneg (hρ _ (mem_toLeft.1 hG)) (Real.exp_pos _).le
    · exact le_trans (mul_nonneg (hρ _ (mem_toLeft.1 hG)) (Real.exp_pos _).le) (hσl G hG)
  rw [change, ← mul_sub_one, abs_mul]
  refine (mul_le_mul w x (abs_nonneg _) (prod_nonneg hρ)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left grow hK

set_option maxHeartbeats 1000000 in
-- the two boxes have to be compared polymer by polymer
/-- **The clusters with the cells `R` hardly see how large the box is.** -/
theorem exists_abs_clC_sub_le (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q Q' : Finset (Site k)) (H L L' M Rm Rm' : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → Env g Q' H L' M Rm' b₀ S → Q ⊆ Q' →
      ∀ (R : Finset (Site k)) (d : ℕ), 1 ≤ d → (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |clC g Q H M β b₀ S R - clC g Q' H M β b₀ S R| ≤
        2 ^ R.card * (2 * farC k * R.card * Real.exp (-(β * d / 8))) := by
  obtain ⟨β₁, h64, hDC⟩ := exists_abs_DC_le (k := k) hk
  obtain ⟨β₂, hrest⟩ := exists_abs_rest_le (k := k) hk
  obtain ⟨β₃, hsum⟩ := exists_sum_le (k := k) hk (c := 0) le_rfl
  obtain ⟨β₄, hfar⟩ := exists_sum_DC_far_le (k := k) hk
  refine ⟨max β₁ (max β₂ (max (β₃ + 4) (max β₄ (16 * farC k)))),
    fun β hβ g Q Q' H L L' M Rm Rm' b₀ S h h' hQ R d hd1 hd ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ' := (le_max_right _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans hβ'
  have hβ'' := (le_max_right _ _).trans hβ'
  have h₃ : β₃ + 4 ≤ β := (le_max_left _ _).trans hβ''
  have hβ''' := (le_max_right _ _).trans hβ''
  have h₄ : β₄ ≤ β := (le_max_left _ _).trans hβ'''
  have h₅ : 16 * farC k ≤ β := (le_max_right _ _).trans hβ'''
  have hRQ : R ⊆ Q := by
    intro y hy
    by_contra hy'
    have := hd y hy y hy'
    rw [Groups.gap_self] at this
    omega
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = (polyC g Q H M b₀ S).filter fun A ↦ psupp suppC A ⊆ R := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wC H Q β b₀ S := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = wC H Q' β b₀ S := ⟨_, rfl⟩
  -- what the polymers with cells in `R` consist of
  have parts : ∀ A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k)), psupp suppC A ⊆ R →
      (∀ G, Sum.inl G ∈ A →
        Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R) ∧
      ∀ F, Sum.inr F ∈ A → F ⊆ R := fun A hA ↦
    ⟨fun G hG y hy ↦ hA (mem_biUnion.2 ⟨_, hG, hy⟩),
      fun F hF y hy ↦ hA (mem_biUnion.2 ⟨_, hF, hy⟩)⟩
  have sup : ∀ G : Finset (Cell k → Col),
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      ∀ b ∈ G, Groups.support b ⊆ Q := fun G hG b hb ↦
    ((Groups.subset_fat hb).trans hG).trans hRQ
  have poolQ : ∀ G : Finset (Cell k → Col),
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      (G ∈ pool g Q H M b₀ S ↔ G ∈ pool g Q' H M b₀ S) := by
    intro G hG
    rw [mem_pool_iff hk h, mem_pool_iff hk h']
    refine and_congr_left fun _ ↦ ⟨fun a ↦ ?_, fun a ↦
      isAllowed_of_support hk h.sizes a (sup G hG)⟩
    exact ⟨a.std, a.separate, a.connected,
      fun b hb x hx ↦ a.outside b hb x fun c ↦ hx (hQ c), a.cap⟩
  have same : 𝒮 = (polyC g Q' H M b₀ S).filter fun A ↦ psupp suppC A ⊆ R := by
    rw [h𝒮]
    ext A
    simp only [mem_filter]
    refine and_congr_left fun hA ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · refine mem_polys_of_subset hp fun v hv ↦ ?_
      have hsub := (mem_polys.1 hp).1
      cases v with
      | inl G =>
        exact inl_mem_disjSum.2 ((poolQ G ((parts A hA).1 G hv)).1 (inl_mem_disjSum.1 (hsub hv)))
      | inr F => exact inr_mem_disjSum.2 (Phi_mono hQ (inr_mem_disjSum.1 (hsub hv)))
    · refine mem_polys_of_subset hp fun v hv ↦ ?_
      have hsub := (mem_polys.1 hp).1
      cases v with
      | inl G =>
        exact inl_mem_disjSum.2 ((poolQ G ((parts A hA).1 G hv)).2 (inl_mem_disjSum.1 (hsub hv)))
      | inr F =>
        exact inr_mem_disjSum.2 (mem_Phi_of_subset (inr_mem_disjSum.1 (hsub hv))
          (((parts A hA).2 F hv).trans hRQ))
  have mem𝒮 : ∀ A ∈ 𝒮, A ∈ polyC g Q H M b₀ S ∧ A ∈ polyC g Q' H M b₀ S ∧
      psupp suppC A ⊆ R := by
    intro A hA
    have a := hA
    rw [h𝒮] at a
    have b := hA
    rw [same] at b
    exact ⟨(mem_filter.1 a).1, (mem_filter.1 b).1, (mem_filter.1 a).2⟩
  -- the bounds for the factors
  have hP : ∀ G ∈ pool g Q H M b₀ S, IsAllowed Q M G := fun G hG ↦ allowed_of_pool hk h hG
  have hΦ : ∀ F ∈ Phi Q H, F.Nonempty ∧ FootLinked F := fun F hF ↦ (mem_filter.1 hF).2
  have hne := suppC_nonempty (M := M) (Q := Q) hk _ _ hP fun F hF ↦ (hΦ F hF).1
  have hbad := suppC_meet (M := M) (Q := Q) hk _ _ hP fun F hF ↦ (hΦ F hF).1
  have vb := abs_vw_le hk h (h64.trans h₁) (hDC β h₁ g Q H L M Rm b₀ S h) (hrest β h₂)
  have vb' := abs_vw_le hk h' (h64.trans h₁) (hDC β h₁ g Q' H L' M Rm' b₀ S h') (hrest β h₂)
  have ρ0 : ∀ (γ : ℝ) (v : Finset (Cell k → Col) ⊕ Finset (Site k)), 0 ≤ rhoC γ v := by
    intro γ v
    cases v <;> exact (Real.exp_pos _).le
  have β0 : 0 ≤ β := le_trans (mul_nonneg (by norm_num) (farC_nonneg k)) h₅
  have mono : ∀ A ∈ polyC g Q H M b₀ S, ∀ v ∈ A, rhoC β v ≤ rhoC (β - 4) v := by
    intro A hA v hv
    cases v with
    | inl G =>
      have hG := hP G (inl_mem_disjSum.1 ((mem_polys.1 hA).1 hv))
      have e1 : (0 : ℝ) ≤ (groupExcess G : ℝ) := by
        have := one_le_groupExcess hk hG
        exact_mod_cast (by omega : (0 : ℤ) ≤ groupExcess G)
      refine Real.exp_le_exp.2 ?_
      change -((β - 1) * (groupExcess G : ℝ)) ≤ -((β - 4 - 1) * (groupExcess G : ℝ))
      nlinarith
    | inr F =>
      refine Real.exp_le_exp.2 ?_
      change -(β / 8) * F.card ≤ -((β - 4) / 8) * F.card
      have := Nat.cast_nonneg (α := ℝ) F.card
      nlinarith
  have bw : ∀ A ∈ polyC g Q H M b₀ S, |w A| ≤ ∏ v ∈ A, rhoC (β - 4) v := by
    intro A hA
    rw [hw]
    unfold wC wgt
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun v hv ↦ (vb A hA v hv).trans (mono A hA v hv)
  have bw' : ∀ A ∈ 𝒮, |w' A| ≤ ∏ v ∈ A, rhoC (β - 4) v := by
    intro A hA
    rw [hw']
    unfold wC wgt
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun v hv ↦
      (vb' A (mem𝒮 A hA).2.1 v hv).trans (mono A (mem𝒮 A hA).1 v hv)
  have small := hsum (β - 4) (by linarith) Q M _ _ hP hΦ
  have tot := sum_polys_le (P := pool g Q H M b₀ S) (Φ := Phi Q H) (close := Close)
    (meets := Meets) suppC (rhoC (β - 4)) (ρ0 _) (fun A ↦ ∏ v ∈ A, rhoC (β - 4) v)
    (fun A _ ↦ (abs_of_nonneg (prod_nonneg fun v _ ↦ ρ0 _ v)).le) hbad (c := 0) le_rfl small
  -- the change of one weight
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * farC k * Real.exp (-(β * d / 8)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg zero_le_two (farC_nonneg k)) (Real.exp_pos _).le
  have D1 : D ≤ 1 := by
    have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have le : 2 * farC k ≤ β * d / 8 := by
      have := mul_le_mul_of_nonneg_left d1 β0
      linarith
    rw [hD]
    exact mul_exp_neg_le_one le
  have change : ∀ A ∈ 𝒮, |w' A - w A| ≤ D * ∏ v ∈ A, rhoC (β - 4) v := by
    intro A hA
    obtain ⟨hA₁, hA₂, hAR⟩ := mem𝒮 A hA
    have hl : ∀ G ∈ A.toLeft, G ∈ pool g Q H M b₀ S ∧ G ∈ pool g Q' H M b₀ S ∧
        Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R := fun G hG ↦
      have m := mem_toLeft.1 hG
      ⟨inl_mem_disjSum.1 ((mem_polys.1 hA₁).1 m), inl_mem_disjSum.1 ((mem_polys.1 hA₂).1 m),
        (parts A hAR).1 G m⟩
    have exc : ∀ G ∈ A.toLeft, (0 : ℝ) ≤ (groupExcess G : ℝ) := by
      intro G hG
      have := one_le_groupExcess hk (hP G (hl G hG).1)
      exact_mod_cast (by omega : (0 : ℤ) ≤ groupExcess G)
    rw [hw, hw']
    unfold wC wgt
    refine abs_weight_change A _ _ (fun G ↦ (groupExcess G : ℝ)) (shiftD H Q Q' β) (rhoC β) _
      D0 exc (fun G _ ↦ ?_) (fun F hF ↦ ?_) (fun v hv ↦ vb A hA₁ v hv) (fun v _ ↦ ρ0 _ v)
      (fun G hG ↦ ?_) (fun G hG ↦ ?_) (fun G hG ↦ ?_)
      (fun F hF ↦ mono A hA₁ _ (mem_toRight.1 hF))
    · rw [vw_inl, vw_inl]
      unfold act shiftD
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · have hFR := ((parts A hAR).2 F (mem_toRight.1 hF)).trans hRQ
      rw [vw_inr, vw_inr]
      unfold PolymerGas.Interaction.rest
      rw [fC_two hQ hFR, fC_two hQ hFR, sum_congr rfl fun G _ ↦ DC_two (G := G) hQ hFR]
    · unfold shiftD
      have a := hDC β h₁ g Q H L M Rm b₀ S h G (hl G hG).1
      have b := hDC β h₁ g Q' H L' M Rm' b₀ S h' G (hl G hG).2.1
      exact (abs_sub _ _).trans (by linarith)
    · refine (abs_shiftD_le hk h h' hQ (hl G hG).1 (hl G hG).2.1 hRQ hd
        ((thick_subset_fat hk G).trans (hl G hG).2.2)
        (hfar β h₄ g Q H L M Rm b₀ S h G (hl G hG).1 d)
        (hfar β h₄ g Q' H L' M Rm' b₀ S h' G (hl G hG).2.1 d)).trans (le_of_eq ?_)
      rw [hD]
      ring
    · change Real.exp (-((β - 1) * (groupExcess G : ℝ))) *
        Real.exp (4 * (groupExcess G : ℝ)) ≤ Real.exp (-((β - 4 - 1) * (groupExcess G : ℝ)))
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (le_of_eq (by ring))
  -- the change of the logarithm
  have logs : ∀ R' ⊆ R,
      |Real.log (Z (Inc Close Meets) w' (𝒮.filter fun A ↦ psupp suppC A ⊆ R')) -
        Real.log (Z (Inc Close Meets) w (𝒮.filter fun A ↦ psupp suppC A ⊆ R'))| ≤
          D * R.card := by
    intro R' hR'
    obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = 𝒮.filter fun A ↦ psupp suppC A ⊆ R' := ⟨_, rfl⟩
    rw [← h𝒯]
    have t𝒮 : 𝒯 ⊆ 𝒮 := h𝒯 ▸ filter_subset _ _
    have tQ : 𝒯 ⊆ polyC g Q H M b₀ S := fun A hA ↦ (mem𝒮 A (t𝒮 hA)).1
    have ne : ∀ A ∈ polyC g Q H M b₀ S, (psupp suppC A).Nonempty := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_polys.1 hA).2.1
      obtain ⟨x, hx⟩ := hne v ((mem_polys.1 hA).1 hv)
      exact ⟨x, mem_biUnion.2 ⟨v, hv, hx⟩⟩
    have gas : ∀ T ⊆ 𝒯, _ := fun T hT ↦
      gas_expansion_weight (P := pool g Q H M b₀ S) (Φ := Phi Q H) (close := Close)
        (meets := Meets) suppC close_symm (rhoC (β - 4)) (ρ0 _)
        (fun q ↦ if q ∈ T then w' q else w q) (fun A hA ↦ by
          split_ifs with c
          · exact bw' A (t𝒮 (hT c))
          · exact bw A hA) hne hbad (c := 0) le_rfl small
    have ratio : ∀ T ⊆ 𝒯, ∀ p ∈ 𝒯,
        |Z (Inc Close Meets) (fun q ↦ if q ∈ T then w' q else w q)
          (free (Inc Close Meets) 𝒯 p)| ≤ Real.exp (psupp suppC p).card *
            Z (Inc Close Meets) (fun q ↦ if q ∈ T then w' q else w q) 𝒯 := by
      intro T hT p hp
      refine abs_Z_free_le _ (psupp suppC) (polyC g Q H M b₀ S) (gas T hT).1 (fun x ↦ ?_) 𝒯 tQ p
        fun q hq c ↦ ?_
      · refine le_trans (le_of_eq (sum_congr rfl fun K _ ↦ ?_)) ((gas T hT).2 x)
        rw [zero_mul, Real.exp_zero, mul_one]
      · rcases c with e | ⟨u, hu, v, hv, b⟩ | ⟨u, hu, v, hv, b⟩
        · obtain ⟨x, hx⟩ := ne p (tQ hp)
          exact ⟨x, hx, e.symm ▸ hx⟩
        · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1
            (hbad u ((mem_polys.1 (tQ hp)).1 hu) v ((mem_polys.1 (tQ hq)).1 hv) b)
          exact ⟨x, mem_biUnion.2 ⟨u, hu, hx⟩, mem_biUnion.2 ⟨v, hv, hx'⟩⟩
        · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1
            (hbad u ((mem_polys.1 (tQ hq)).1 hu) v ((mem_polys.1 (tQ hp)).1 hv) b)
          exact ⟨x, mem_biUnion.2 ⟨v, hv, hx'⟩, mem_biUnion.2 ⟨u, hu, hx⟩⟩
    have each : ∀ p ∈ 𝒯, |w' p - w p| * Real.exp (psupp suppC p).card ≤
        D * ((∏ v ∈ p, rhoC (β - 4) v) * Real.exp ((0 + 1) * (psupp suppC p).card)) := by
      intro p hp
      rw [zero_add, one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (change p (t𝒮 hp)) (Real.exp_pos _).le
    have term0 : ∀ p : Finset (Finset (Cell k → Col) ⊕ Finset (Site k)),
        0 ≤ |∏ v ∈ p, rhoC (β - 4) v| * Real.exp ((0 + 1) * (psupp suppC p).card) := fun p ↦
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have absρ : ∀ p : Finset (Finset (Cell k → Col) ⊕ Finset (Site k)),
        |∏ v ∈ p, rhoC (β - 4) v| = ∏ v ∈ p, rhoC (β - 4) v := fun p ↦
      abs_of_nonneg (prod_nonneg fun v _ ↦ ρ0 _ v)
    have all : ∑ p ∈ 𝒯, (∏ v ∈ p, rhoC (β - 4) v) *
        Real.exp ((0 + 1) * (psupp suppC p).card) ≤ R.card * (1 / 2) := by
      have cover : ∀ p ∈ 𝒯, (∏ v ∈ p, rhoC (β - 4) v) *
          Real.exp ((0 + 1) * (psupp suppC p).card) ≤ ∑ x ∈ R, if x ∈ psupp suppC p then
            |∏ v ∈ p, rhoC (β - 4) v| * Real.exp ((0 + 1) * (psupp suppC p).card) else 0 := by
        intro p hp
        obtain ⟨x, hx⟩ := ne p (tQ hp)
        have one := single_le_sum (f := fun x ↦ if x ∈ psupp suppC p then
            |∏ v ∈ p, rhoC (β - 4) v| * Real.exp ((0 + 1) * (psupp suppC p).card) else 0)
          (fun y _ ↦ by
            split_ifs
            · exact term0 p
            · exact le_rfl) ((mem𝒮 p (t𝒮 hp)).2.2 hx)
        rw [if_pos hx, absρ] at one
        rw [absρ]
        exact one
      refine (sum_le_sum cover).trans ?_
      rw [sum_comm]
      have col : ∀ x ∈ R, (∑ p ∈ 𝒯, if x ∈ psupp suppC p then
          |∏ v ∈ p, rhoC (β - 4) v| * Real.exp ((0 + 1) * (psupp suppC p).card) else 0) ≤
            1 / 2 := by
        intro x _
        rw [← sum_filter]
        exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ tQ)
          fun p _ _ ↦ term0 p) (tot x)
      refine (sum_le_sum col).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul]
    have half : ∀ p ∈ 𝒯, |w' p - w p| * Real.exp (psupp suppC p).card ≤ 1 / 2 := by
      intro p hp
      obtain ⟨x, hx⟩ := ne p (tQ hp)
      have one := single_le_sum (f := fun p ↦ |∏ v ∈ p, rhoC (β - 4) v| *
          Real.exp ((0 + 1) * (psupp suppC p).card))
        (s := (polyC g Q H M b₀ S).filter fun p ↦ x ∈ psupp suppC p) (fun q _ ↦ term0 q)
        (mem_filter.2 ⟨tQ hp, hx⟩)
      rw [absρ] at one
      have := mul_le_mul D1 (one.trans (tot x))
        (mul_nonneg (prod_nonneg fun v _ ↦ ρ0 _ v) (Real.exp_pos _).le) zero_le_one
      exact (each p hp).trans (by linarith)
    refine (abs_log_Z_sub_le w w' 𝒯 (fun p ↦ Real.exp (psupp suppC p).card)
      (fun T hT ↦ (gas T hT).1 _ tQ) ratio half).trans ?_
    rw [← mul_sum]
    have := (sum_le_sum each).trans_eq (mul_sum _ _ _).symm
    have h2 := this.trans (mul_le_mul_of_nonneg_left all D0)
    linarith
  -- the clusters
  have sets : ∀ (X : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k)))),
      (X.filter fun A ↦ psupp suppC A ⊆ R) = 𝒮 →
      X.powerset.filter (fun K ↦ csupp suppC K = R) =
        𝒮.powerset.filter (fun K ↦ K.biUnion (psupp suppC) = R) := by
    intro X hX
    ext K
    simp only [mem_filter, mem_powerset]
    refine and_congr_left fun e ↦ ⟨fun hK A hA ↦ ?_, fun hK A hA ↦ ?_⟩
    · rw [← hX]
      refine mem_filter.2 ⟨hK hA, fun y hy ↦ ?_⟩
      rw [← e]
      exact mem_biUnion.2 ⟨A, hA, hy⟩
    · have := hK hA
      rw [← hX] at this
      exact (mem_filter.1 this).1
  have e₁ : clC g Q H M β b₀ S R = ∑ K ∈ 𝒮.powerset.filter (fun K ↦ K.biUnion (psupp suppC) = R),
      cluster (Inc Close Meets) w K := by
    unfold clC
    rw [sets _ h𝒮.symm, hw]
  have e₂ : clC g Q' H M β b₀ S R = ∑ K ∈ 𝒮.powerset.filter (fun K ↦ K.biUnion (psupp suppC) = R),
      cluster (Inc Close Meets) w' K := by
    unfold clC
    rw [sets _ same.symm, hw']
  rw [e₁, e₂, abs_sub_comm]
  refine (abs_sum_fiber_cluster_sub_le w (psupp suppC) w' 𝒮 R logs).trans (le_of_eq ?_)
  rw [hD]
  ring

/-- `Θ_R` in two boxes, through the clusters. -/
theorem exists_abs_theta_sub_le_clusters (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q Q' : Finset (Site k)) (H L L' M Rm Rm' : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → Env g Q' H L' M Rm' b₀ S → Q ⊆ Q' →
      ∀ (R : Finset (Site k)) (d : ℕ), 1 ≤ d → (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |Theta g Q H M β b₀ S R - Theta g Q' H M β b₀ S R| ≤
        4 * farC k * 4 ^ R.card * Real.exp (-(β * d / 8)) := by
  obtain ⟨β₀, hc⟩ := exists_abs_clC_sub_le (k := k) hk
  refine ⟨β₀, fun β hβ g Q Q' H L L' M Rm Rm' b₀ S h h' hQ R d hd1 hd ↦ ?_⟩
  have hRQ : R ⊆ Q := by
    intro y hy
    by_contra hy'
    have := hd y hy y hy'
    rw [Groups.gap_self] at this
    omega
  have own : ownC Q H β b₀ S R = ownC Q' H β b₀ S R := by
    have iff : R ∈ Phi Q H ↔ R ∈ Phi Q' H :=
      ⟨fun a ↦ Phi_mono hQ a, fun a ↦ mem_Phi_of_subset a hRQ⟩
    unfold ownC
    exact if_congr iff (by rw [fC_two hQ hRQ, fC_two hQ hRQ]) rfl
  have a := hc β hβ g Q Q' H L L' M Rm Rm' b₀ S h h' hQ R d hd1 hd
  have b := hc β hβ _ Q Q' H L L' M 1 1 _ _ (flat_env hk h) (flat_env hk h') hQ R d hd1 hd
  have e : Theta g Q H M β b₀ S R - Theta g Q' H M β b₀ S R =
      (clC g Q H M β b₀ S R - clC g Q' H M β b₀ S R) -
        (clC (fun _ ↦ 0) Q H M β flatB ∅ R - clC (fun _ ↦ 0) Q' H M β flatB ∅ R) := by
    unfold Theta
    rw [own]
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
  have two : (2 : ℝ) ^ R.card * R.card ≤ 4 ^ R.card := by
    have c : (R.card : ℝ) ≤ 2 ^ R.card := by exact_mod_cast R.card.lt_two_pow_self.le
    have d4 : (4 : ℝ) ^ R.card = 2 ^ R.card * 2 ^ R.card := by
      rw [← mul_pow]
      norm_num
    rw [d4]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have := mul_le_mul_of_nonneg_left two
    (show 0 ≤ 4 * farC k * Real.exp (-(β * d / 8)) by
      exact mul_nonneg (mul_nonneg (by norm_num) (farC_nonneg k)) (Real.exp_pos _).le)
  nlinarith [this]

/-- **L9.**  `Θ_R` in a box and in a larger one differ little if `R` is far from the complement of
the smaller box. -/
theorem abs_theta_two_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q Q' : Finset (Site 2)) (H L L' M Rm Rm' : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → Env g Q' H L' M Rm' b₀ S → Q ⊆ Q' →
      ∀ (r N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ r → ∀ (R : Finset (Site 2)) (d : ℕ), 1 ≤ d →
      (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |Theta g Q H M β b₀ S R - Theta g Q' H M β b₀ S R| ≤
        Real.exp (-(c / 8) * R.card) * relevance r N₀ b₀ S R * Real.exp (-(β * d / 32)) := by
  obtain ⟨β₁, hθ⟩ := abs_theta_le hc
  obtain ⟨β₂, hcl⟩ := exists_abs_theta_sub_le_clusters (k := 2) le_rfl
  refine ⟨max β₁ (max β₂ (max 0 (256 * farC 2))),
    fun β hβ g Q Q' H L L' M Rm Rm' b₀ S h h' hQ r N₀ hr R d hd1 hd ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ' := (le_max_right _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans hβ'
  have hβ'' := (le_max_right _ _).trans hβ'
  have β0 : 0 ≤ β := (le_max_left _ _).trans hβ''
  have h₃ : 256 * farC 2 ≤ β := (le_max_right _ _).trans hβ''
  obtain ⟨n, hn⟩ : ∃ n, n = relevance r N₀ b₀ S R := ⟨_, rfl⟩
  have a := hθ β h₁ g Q H L M Rm b₀ S h r N₀ hr R
  have a' := hθ β h₁ g Q' H L' M Rm' b₀ S h' r N₀ hr R
  have b := hcl β h₂ g Q Q' H L L' M Rm Rm' b₀ S h h' hQ R d hd1 hd
  rw [← hn] at a a' ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = |Theta g Q H M β b₀ S R - Theta g Q' H M β b₀ S R| := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ abs_nonneg _
  have xa : x ≤ 2 * Real.exp (-(c / 2) * R.card) * n := by
    rw [hx]
    exact (abs_sub _ _).trans (by linarith)
  rw [← hx] at b ⊢
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · rw [n0, Nat.cast_zero, mul_zero] at xa
    rw [n0, Nat.cast_zero, mul_zero, zero_mul]
    exact xa
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have m0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(c / 8) * R.card) * n * Real.exp (-(β * d / 32)) :=
    ⟨_, rfl⟩
  have y0 : 0 ≤ y := by
    rw [hy]
    positivity
  rw [← hy]
  have prod : x * x ≤ y * y := by
    have f0 := farC_nonneg 2
    have step := mul_le_mul xa b x0 (by positivity)
    refine step.trans ?_
    have four : (4 : ℝ) ^ R.card ≤ Real.exp (c / 4 * R.card) := by
      have e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have e : (2 : ℝ) = 1 + 1 := by norm_num
        rw [e, Real.exp_add]
        have := Real.add_one_le_exp (1 : ℝ)
        nlinarith
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) e2 R.card
      rw [← Real.exp_nat_mul] at this
      refine this.trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_right (show 2 ≤ c / 4 by linarith) m0
      linarith
    have tail : 8 * farC 2 * Real.exp (-(β * d / 16)) ≤ 1 := by
      have le : 8 * farC 2 ≤ β * d / 16 := by
        have := mul_le_mul_of_nonneg_left d1 β0
        linarith
      exact mul_exp_neg_le_one le
    have e₁ : 2 * Real.exp (-(c / 2) * R.card) * n *
        (4 * farC 2 * 4 ^ R.card * Real.exp (-(β * d / 8))) =
        (8 * farC 2 * Real.exp (-(β * d / 16))) * n *
          (4 ^ R.card * Real.exp (-(c / 2) * R.card) * Real.exp (-(β * d / 16))) := by
      have e : Real.exp (-(β * d / 8)) =
          Real.exp (-(β * d / 16)) * Real.exp (-(β * d / 16)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      ring
    have e₂ : y * y = n * n *
        (Real.exp (c / 4 * R.card) * Real.exp (-(c / 2) * R.card) * Real.exp (-(β * d / 16))) := by
      have e : Real.exp (-(c / 8) * R.card) * Real.exp (-(c / 8) * R.card) =
          Real.exp (c / 4 * R.card) * Real.exp (-(c / 2) * R.card) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      have e' : Real.exp (-(β * d / 32)) * Real.exp (-(β * d / 32)) =
          Real.exp (-(β * d / 16)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hy, ← e, ← e']
      ring
    rw [e₁, e₂]
    have nn : (8 * farC 2 * Real.exp (-(β * d / 16))) * n ≤ (n : ℝ) * n :=
      mul_le_mul_of_nonneg_right (tail.trans n1) (by positivity)
    refine mul_le_mul nn ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right four (Real.exp_pos _).le) (Real.exp_pos _).le
  exact le_of_not_gt fun lt ↦ absurd prod (not_le.2 (mul_self_lt_mul_self y0 lt))

end ColdIsing.Stepped

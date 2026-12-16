import GroupApproximation.RayGraphs.Letters

/-!
# Normal subgroups of automorphism groups that respect the ends

The letters are the loops `(j, k)` of a graph: the `k`-th loop on the way to the `j`-th end. An
automorphism of the free group on these letters is called `Asymptotic` if it carries the loops far
out near one end to words in loops far out near one end, up to one conjugation for each end.
Automorphisms that come from proper maps have this property.

* `eq_conj_of_commutes`: an asymptotic automorphism that commutes with all transvections up to
  inner automorphisms is inner.
* `exists_commuting_changes`: a group of asymptotic automorphisms that is normalised by the
  transvections and is not contained in the inner automorphisms contains two automorphisms
  `y ↦ y c`, `y' ↦ y' c`, with the same `c ≠ 1` and with `y ≠ y'`.
* `not_isFreeGroup_of_data`: so a group that acts faithfully by outer automorphisms of this kind,
  among them the transvections, has no free normal subgroup except `1`.
* `exists_free_normal`: a group that acts faithfully by automorphisms, one of them inner, has one.
-/

open Set

namespace RayGraphs

variable {ι : Type*}

/-! ## Loops far out -/

/-- The loops near the end `j`, from the `K`-th one on. -/
def tail (j : ι) (K : ℕ) : Set (ι × ℕ) := {b | b.1 = j ∧ K ≤ b.2}

/-- The loops before the `L`-th one, near all ends. -/
def low (L : ℕ) : Set (ι × ℕ) := {b | b.2 < L}

/-- Loops far out near an end go to words in loops far out near an end, up to a conjugation. -/
def Asymptotic (a : FreeGroup (ι × ℕ) → FreeGroup (ι × ℕ)) : Prop :=
  ∀ (K : ℕ) (j : ι), ∃ (v : FreeGroup (ι × ℕ)) (j' : ι) (K' : ℕ), ∀ k, K' ≤ k →
    v⁻¹ * a (FreeGroup.of (j, k)) * v ∈ letters (tail j' K)

theorem low_mono {L M : ℕ} (h : L ≤ M) : (low L : Set (ι × ℕ)) ⊆ low M :=
  fun b hb ↦ lt_of_lt_of_le (show b.2 < L from hb) h

theorem low_subset_compl {L : ℕ} {y : ι × ℕ} (h : L ≤ y.2) :
    (low L : Set (ι × ℕ)) ⊆ {y}ᶜ := by
  intro b hb hby
  have h1 : b = y := hby
  have h2 : b.2 < L := hb
  rw [h1] at h2
  omega

theorem exists_low (w : FreeGroup (ι × ℕ)) : ∃ L, w ∈ letters (low L : Set (ι × ℕ)) := by
  obtain ⟨S, hS⟩ := exists_finset_letters w
  refine ⟨S.sup Prod.snd + 1, letters_mono ?_ hS⟩
  intro b hb
  change b.2 < S.sup Prod.snd + 1
  exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) (Finset.mem_coe.1 hb))

theorem exists_low_family {α : Type*} [Finite α] (f : α → FreeGroup (ι × ℕ)) :
    ∃ L, ∀ i, f i ∈ letters (low L : Set (ι × ℕ)) := by
  classical
  cases nonempty_fintype α
  choose L hL using fun i ↦ exists_low (f i)
  exact ⟨Finset.univ.sup L, fun i ↦
    letters_mono (low_mono (Finset.le_sup (Finset.mem_univ i))) (hL i)⟩

/-! ## Commuting with all transvections -/

/-- An asymptotic automorphism that commutes with all transvections up to inner automorphisms is
inner. -/
theorem eq_conj_of_commutes [Nonempty ι] (a : MulAut (FreeGroup (ι × ℕ))) (hE : Asymptotic a)
    (hc : ∀ (y x : ι × ℕ) (h : x ≠ y), ∃ v, ∀ z,
      a (transvection y x h z) = v * transvection y x h (a z) * v⁻¹) :
    ∃ s, a = MulAut.conj s := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨b₀, b₁, hb₀₁⟩ : ∃ b₀ b₁ : ι × ℕ, b₀ ≠ b₁ := ⟨(i₀, 0), (i₀, 1), by simp⟩
  obtain ⟨S₀, hS₀⟩ := exists_finset_letters (a (FreeGroup.of b₀))
  obtain ⟨S₁, hS₁⟩ := exists_finset_letters (a (FreeGroup.of b₁))
  obtain ⟨S, hSb₀, hSb₁, hSS₀, hSS₁⟩ : ∃ S : Finset (ι × ℕ), b₀ ∈ S ∧ b₁ ∈ S ∧ S₀ ⊆ S ∧ S₁ ⊆ S := by
    refine ⟨insert b₀ (insert b₁ (S₀ ∪ S₁)), by simp, by simp, ?_, ?_⟩
    · intro b hb
      simp [hb]
    · intro b hb
      simp [hb]
  -- Step 1: for letters `y` outside `S`, `a` commutes with `y ↦ y x` exactly.
  have step1 : ∀ y, y ∉ S → ∀ (x : ι × ℕ) (h : x ≠ y) (z : FreeGroup (ι × ℕ)),
      a (transvection y x h z) = transvection y x h (a z) := by
    intro y hy x h z
    obtain ⟨v, hv⟩ := hc y x h
    have aux : ∀ b, b ≠ y → a (FreeGroup.of b) ∈ letters ({y}ᶜ : Set (ι × ℕ)) →
        Commute (a⁻¹ v) (FreeGroup.of b) := by
      intro b hb hab
      have h1 := hv (FreeGroup.of b)
      rw [transvection_apply, transvection_apply, tweak_of_ne hb, tweak_eq_self _ hab,
        eq_mul_inv_iff_mul_eq] at h1
      change a⁻¹ v * FreeGroup.of b = FreeGroup.of b * a⁻¹ v
      apply a.injective
      rw [map_mul, map_mul, MulAut.apply_inv_self, h1]
    have hv1 : a⁻¹ v = 1 := by
      refine eq_one_of_commute_of hb₀₁ (aux b₀ ?_ ?_) (aux b₁ ?_ ?_)
      · intro h2
        exact hy (h2 ▸ hSb₀)
      · exact mem_letters_compl (fun h2 ↦ hy (hSS₀ h2)) hS₀
      · intro h2
        exact hy (h2 ▸ hSb₁)
      · exact mem_letters_compl (fun h2 ↦ hy (hSS₁ h2)) hS₁
    have hv2 : v = 1 := by
      rw [← MulAut.apply_inv_self _ a v, hv1, map_one]
    rw [hv z, hv2, one_mul, inv_one, mul_one]
  -- Step 2: the images of the other letters do not contain such a letter `y`.
  have step2 : ∀ y, y ∉ S → ∀ z, z ≠ y →
      a (FreeGroup.of z) ∈ letters ({y}ᶜ : Set (ι × ℕ)) := by
    intro y hy z hz
    obtain ⟨T, hT⟩ := exists_finset_letters (a (FreeGroup.of z))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert y T)
    have hxy : x ≠ y := by
      rintro rfl
      exact hx (Finset.mem_insert_self _ _)
    have hxT : x ∉ T := fun h ↦ hx (Finset.mem_insert_of_mem h)
    have h1 := step1 y hy x hxy (FreeGroup.of z)
    rw [transvection_apply, transvection_apply, tweak_of_ne hz] at h1
    exact mem_letters_compl_of_fixed hxy hT hxT h1.symm
  -- Step 3: one letter `y` far out goes to `s y ^ m s⁻¹`, where `s` does not contain `y`.
  obtain ⟨K, hK⟩ : ∃ K, ∀ p ∈ S, p.2 < K :=
    ⟨S.sup Prod.snd + 1, fun p hp ↦ Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)⟩
  obtain ⟨v, j', K', hv⟩ := hE K i₀
  obtain ⟨M, hM⟩ := exists_low v
  obtain ⟨k, hk₁, hk₂, hk₃⟩ : ∃ k, K' ≤ k ∧ K ≤ k ∧ M ≤ k :=
    ⟨K' + K + M, by omega, by omega, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : ι × ℕ, y = (i₀, k) := ⟨_, rfl⟩
  have hyk : y.2 = k := by rw [hy]
  have hyS : y ∉ S := fun h ↦ by
    have := hK y h
    omega
  obtain ⟨r, hr⟩ : ∃ r, r = v⁻¹ * a (FreeGroup.of y) * v := ⟨_, rfl⟩
  have hr' : r ∈ letters (tail j' K) := by
    rw [hr, hy]
    exact hv k hk₁
  have hay : a (FreeGroup.of y) ∈ letters ((S : Set (ι × ℕ)) ∪ {y}) := by
    obtain ⟨T, hT⟩ := exists_finset_letters (a (FreeGroup.of y))
    refine mem_letters_of_forall T (letters_mono subset_union_left hT) fun z _ hz ↦ ?_
    refine step2 z (fun h ↦ hz (Or.inl h)) y ?_
    intro h
    exact hz (Or.inr h.symm)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, FreeGroup.of y ^ m = keep ((S : Set (ι × ℕ)) ∪ {y}) r := by
    refine Subgroup.mem_zpowers_iff.1 (map_mem_of_mem_letters (fun b hb ↦ ?_) hr')
    by_cases hby : b = y
    · have hy' : y ∈ (S : Set (ι × ℕ)) ∪ {y} := Or.inr rfl
      rw [hby, keep_of_mem hy']
      exact Subgroup.mem_zpowers _
    · rw [keep_of_notMem]
      · exact one_mem _
      · rintro (h | h)
        · have h1 := hK b h
          have h2 : K ≤ b.2 := hb.2
          omega
        · exact hby h
  obtain ⟨s, hs⟩ : ∃ s, s = keep ((S : Set (ι × ℕ)) ∪ {y}) v := ⟨_, rfl⟩
  have hsy : s ∈ letters ({y}ᶜ : Set (ι × ℕ)) := by
    rw [hs]
    refine map_mem_of_mem_letters (fun b hb ↦ ?_) hM
    have hby : b ∈ ({y}ᶜ : Set (ι × ℕ)) := low_subset_compl (by omega) hb
    by_cases h : b ∈ (S : Set (ι × ℕ)) ∪ {y}
    · rw [keep_of_mem h]
      exact of_mem_letters hby
    · rw [keep_of_notMem h]
      exact one_mem _
  have hay' : a (FreeGroup.of y) = s * FreeGroup.of y ^ m * s⁻¹ := by
    have h1 : a (FreeGroup.of y) = v * r * v⁻¹ := by
      rw [hr]
      group
    have h2 := keep_eq_self hay
    rw [h1, map_mul, map_mul, map_inv, ← hs, ← hm] at h2
    rw [h1, ← h2]
  -- Step 4: so every letter `x` goes to `s x ^ m s⁻¹`.
  have hyx : ∀ x (_ : x ≠ y), a (FreeGroup.of y) * a (FreeGroup.of x) =
      s * (FreeGroup.of y * FreeGroup.of x) ^ m * s⁻¹ := by
    intro x hxy
    have h1 := step1 y hyS x hxy (FreeGroup.of y)
    rw [transvection_apply, transvection_apply, tweak_self, map_mul] at h1
    rw [h1, hay', map_mul, map_mul, map_inv, map_zpow, tweak_self, tweak_eq_self _ hsy]
  have step4 : ∀ x, a (FreeGroup.of x) = s * FreeGroup.of x ^ m * s⁻¹ := by
    intro x
    by_cases hxy : x = y
    · rw [hxy]
      exact hay'
    · have h1 := congrArg (keep ({y}ᶜ : Set (ι × ℕ))) (hyx x hxy)
      have h2 : y ∉ ({y}ᶜ : Set (ι × ℕ)) := by simp
      have h3 : x ∈ ({y}ᶜ : Set (ι × ℕ)) := hxy
      rw [hay'] at h1
      simp only [map_mul, map_inv, map_zpow, keep_eq_self hsy, keep_of_notMem h2, keep_of_mem h3,
        keep_eq_self (step2 y hyS x hxy), one_zpow, mul_one, mul_inv_cancel, one_mul] at h1
      exact h1
  -- The exponent is `1`.
  have hm1 : m = 1 ∨ m = -1 := by
    obtain ⟨w, hw⟩ := a.surjective (FreeGroup.of b₀)
    have h1 : (expo b₀).comp a.toMonoidHom = (zpowGroupHom m).comp (expo b₀) := by
      refine FreeGroup.ext_hom _ _ fun c ↦ ?_
      change expo b₀ (a (FreeGroup.of c)) = (expo b₀ (FreeGroup.of c)) ^ m
      rw [step4, map_mul, map_mul, map_inv, map_zpow, mul_right_comm, mul_inv_cancel, one_mul]
    have h2 : expo b₀ (a w) = (expo b₀ w) ^ m := DFunLike.congr_fun h1 w
    rw [hw, expo_self] at h2
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_ofAdd, toAdd_zpow, smul_eq_mul] at h3
    exact Int.eq_one_or_neg_one_of_mul_eq_one h3.symm
  rcases hm1 with hm1 | hm1
  · refine ⟨s, mulAut_ext fun c ↦ ?_⟩
    rw [step4, hm1, zpow_one, MulAut.conj_apply]
  · exfalso
    have hb₀y : b₀ ≠ y := by
      rintro rfl
      exact hyS hSb₀
    have h1 := hyx b₀ hb₀y
    rw [hay', step4 b₀, hm1] at h1
    have h2 := congrArg (fun w ↦ (s⁻¹ * w * s)⁻¹) h1
    refine of_mul_of_ne hb₀y ?_
    simpa [mul_assoc] using h2

/-! ## Two commuting one-letter changes -/

/-- A group of asymptotic automorphisms that is normalised by the transvections and contains an
automorphism that is not inner contains `y ↦ y c` and `y' ↦ y' c`, for one word `c ≠ 1` and two
different letters `y`, `y'` that do not occur in `c`. -/
theorem exists_commuting_changes [Finite ι] [Nonempty ι] (N : Subgroup (MulAut (FreeGroup (ι × ℕ))))
    (hconj : ∀ a ∈ N, ∀ (y x : ι × ℕ) (h : x ≠ y),
      transvection y x h * a * (transvection y x h)⁻¹ ∈ N)
    (hE : ∀ a ∈ N, Asymptotic a) {a : MulAut (FreeGroup (ι × ℕ))} (ha : a ∈ N)
    (hna : ∀ s, a ≠ MulAut.conj s) :
    ∃ (y y' : ι × ℕ) (c : FreeGroup (ι × ℕ)) (hc : c ∈ letters ({y}ᶜ : Set (ι × ℕ)))
      (hc' : c ∈ letters ({y'}ᶜ : Set (ι × ℕ))),
      y ≠ y' ∧ c ≠ 1 ∧ tweakHom y ⟨c, hc⟩ ∈ N ∧ tweakHom y' ⟨c, hc'⟩ ∈ N := by
  classical
  -- Some transvection does not commute with `a` modulo inner automorphisms.
  have hbad : ∃ (y x : ι × ℕ) (h : x ≠ y), ∀ v, ¬ ∀ z,
      a (transvection y x h z) = v * transvection y x h (a z) * v⁻¹ := by
    by_contra hcon
    refine (eq_conj_of_commutes a (hE a ha) fun y x h ↦ ?_).elim hna
    by_contra hv
    exact hcon ⟨y, x, h, fun v hz ↦ hv ⟨v, hz⟩⟩
  obtain ⟨y₁, x₁, h₁, hbad⟩ := hbad
  obtain ⟨T, hT⟩ : ∃ T, T = transvection y₁ x₁ h₁ := ⟨_, rfl⟩
  rw [← hT] at hbad
  obtain ⟨A, hAdef⟩ : ∃ A, A = a * (T * a⁻¹ * T⁻¹) := ⟨_, rfl⟩
  have hAapp : ∀ z, A z = a (T (a⁻¹ (T⁻¹ z))) := by
    intro z
    rw [hAdef]
    rfl
  have hA : A ∈ N := by
    rw [hAdef, hT]
    exact mul_mem ha (hconj _ (inv_mem ha) y₁ x₁ h₁)
  have hAna : ∀ s, A ≠ MulAut.conj s := by
    intro s hs
    refine hbad s fun z ↦ ?_
    have h1 := hAapp (T (a z))
    rw [MulAut.inv_apply_self, MulAut.inv_apply_self, hs, MulAut.conj_apply] at h1
    exact h1.symm
  -- `A` conjugates the letters far out.
  have hw : ∀ j : ι, ∃ (w : FreeGroup (ι × ℕ)) (K₁ : ℕ), ∀ k, K₁ ≤ k →
      A (FreeGroup.of (j, k)) = w * FreeGroup.of (j, k) * w⁻¹ := by
    intro j
    obtain ⟨v, j', K', hv⟩ := hE a⁻¹ (inv_mem ha) (y₁.2 + 1) j
    refine ⟨a (T v) * (a v)⁻¹, max K' (y₁.2 + 1), fun k hk ↦ ?_⟩
    have hk₁ : K' ≤ k := le_trans (le_max_left _ _) hk
    have hk₂ : y₁.2 + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hb : ((j, k) : ι × ℕ) ≠ y₁ := by
      intro h
      rw [← h] at hk₂
      exact absurd hk₂ (by simp)
    obtain ⟨r, hr⟩ : ∃ r, r = v⁻¹ * a⁻¹ (FreeGroup.of (j, k)) * v := ⟨_, rfl⟩
    have hr' : r ∈ letters (tail j' (y₁.2 + 1)) := by
      rw [hr]
      exact hv k hk₁
    have e1 : a⁻¹ (FreeGroup.of (j, k)) = v * r * v⁻¹ := by
      rw [hr]
      group
    have e2 : T⁻¹ (FreeGroup.of (j, k)) = FreeGroup.of (j, k) := by
      rw [hT, transvection_inv_apply, tweak_of_ne hb]
    have e3 : T r = r := by
      rw [hT, transvection_apply]
      refine tweak_eq_self _ (letters_mono ?_ hr')
      intro b hb' hby
      have h2 : b = y₁ := hby
      have h3 : y₁.2 + 1 ≤ b.2 := hb'.2
      rw [h2] at h3
      omega
    have e4 : FreeGroup.of (j, k) = a v * a r * (a v)⁻¹ := by
      have h2 := congrArg a e1
      rw [MulAut.apply_inv_self, map_mul, map_mul, map_inv] at h2
      exact h2
    have e5 : T (v * r * v⁻¹) = T v * r * (T v)⁻¹ := by rw [map_mul, map_mul, map_inv, e3]
    rw [hAapp, e2, e1, e5, map_mul, map_mul, map_inv, e4]
    group
  choose w K₁ hwK using hw
  have hAinv : ∀ j k, K₁ j ≤ k → A⁻¹ (FreeGroup.of (j, k)) =
      A⁻¹ (w j)⁻¹ * FreeGroup.of (j, k) * (A⁻¹ (w j)⁻¹)⁻¹ := by
    intro j k hk
    apply A.injective
    rw [map_mul, map_mul, map_inv A, MulAut.apply_inv_self, MulAut.apply_inv_self, hwK j k hk]
    group
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  -- All words that matter lie below one level `L`.
  obtain ⟨M, hM⟩ : ∃ M, ∀ j, K₁ j ≤ M := by
    cases nonempty_fintype ι
    exact ⟨Finset.univ.sup K₁, fun j ↦ Finset.le_sup (Finset.mem_univ j)⟩
  obtain ⟨L₁, hL₁⟩ := exists_low_family fun j ↦ A⁻¹ (w j)⁻¹
  obtain ⟨L₂, hL₂⟩ := exists_low_family fun p : ι × Fin M ↦ A⁻¹ (FreeGroup.of (p.1, (p.2 : ℕ)))
  obtain ⟨L₃, hL₃⟩ := exists_low (w j₀)
  obtain ⟨x, hx⟩ : ∃ x, A (FreeGroup.of x) ≠ w j₀ * FreeGroup.of x * (w j₀)⁻¹ := by
    by_contra hcon
    refine hAna (w j₀) (mulAut_ext fun c ↦ ?_)
    rw [MulAut.conj_apply]
    by_contra hc
    exact hcon ⟨c, hc⟩
  obtain ⟨L₄, hL₄⟩ := exists_low (A (FreeGroup.of x))
  obtain ⟨L, hLM, hLL₁, hLL₂, hLL₃, hLL₄, hLx⟩ :
      ∃ L, M ≤ L ∧ L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧ L₄ ≤ L ∧ x.2 < L :=
    ⟨M + L₁ + L₂ + L₃ + L₄ + x.2 + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = FreeGroup.of x * (w j₀)⁻¹ * (A (FreeGroup.of x))⁻¹ * w j₀ := ⟨_, rfl⟩
  have hw₀ : w j₀ ∈ letters (low L : Set (ι × ℕ)) := letters_mono (low_mono hLL₃) hL₃
  have hAx : A (FreeGroup.of x) ∈ letters (low L : Set (ι × ℕ)) :=
    letters_mono (low_mono hLL₄) hL₄
  have hcL : c ∈ letters (low L : Set (ι × ℕ)) := by
    rw [hc]
    exact mul_mem (mul_mem (mul_mem (of_mem_letters hLx) (inv_mem hw₀)) (inv_mem hAx)) hw₀
  have hc1 : c ≠ 1 := by
    intro h
    apply hx
    have h2 : A (FreeGroup.of x) = w j₀ * (c⁻¹ * FreeGroup.of x) * (w j₀)⁻¹ := by
      rw [hc]
      group
    rw [h2, h, inv_one, one_mul]
  -- The two commutators.
  have key : ∀ k, L ≤ k → ∀ hcY : c ∈ letters ({(j₀, k)}ᶜ : Set (ι × ℕ)),
      tweakHom (j₀, k) ⟨c, hcY⟩ ∈ N := by
    intro k hk hcY
    obtain ⟨Y, hY⟩ : ∃ Y : ι × ℕ, Y = (j₀, k) := ⟨_, rfl⟩
    have hYk : L ≤ Y.2 := by rw [hY]; exact hk
    have hlow : letters (low L : Set (ι × ℕ)) ≤ letters ({Y}ᶜ : Set (ι × ℕ)) :=
      letters_mono (low_subset_compl hYk)
    have hxY : x ≠ Y := by
      intro h
      rw [← h] at hYk
      omega
    have h1 : tweakHom (j₀, k) ⟨c, hcY⟩ =
        transvection Y x hxY * A * (transvection Y x hxY)⁻¹ * A⁻¹ := by
      refine mulAut_ext fun b ↦ ?_
      change tweak (j₀, k) c (FreeGroup.of b) =
        transvection Y x hxY (A ((transvection Y x hxY)⁻¹ (A⁻¹ (FreeGroup.of b))))
      rw [transvection_apply, transvection_inv_apply, ← hY]
      by_cases hb : b = Y
      · obtain ⟨q, hq⟩ : ∃ q, q = A⁻¹ (w j₀)⁻¹ := ⟨_, rfl⟩
        have hAq : A q = (w j₀)⁻¹ := by rw [hq, MulAut.apply_inv_self]
        have hqY : q ∈ letters ({Y}ᶜ : Set (ι × ℕ)) := by
          rw [hq]
          exact hlow (letters_mono (low_mono hLL₁) (hL₁ j₀))
        have h2 : A⁻¹ (FreeGroup.of Y) = q * FreeGroup.of Y * q⁻¹ := by
          rw [hY, hq]
          exact hAinv j₀ k (le_trans (hM j₀) (le_trans hLM hk))
        have h3 : A (FreeGroup.of Y) = w j₀ * FreeGroup.of Y * (w j₀)⁻¹ := by
          rw [hY]
          exact hwK j₀ k (le_trans (hM j₀) (le_trans hLM hk))
        have e1 : tweak Y (FreeGroup.of x)⁻¹ (A⁻¹ (FreeGroup.of Y)) =
            q * (FreeGroup.of Y * (FreeGroup.of x)⁻¹) * q⁻¹ := by
          rw [h2, map_mul, map_mul, map_inv, tweak_eq_self _ hqY, tweak_self]
        have e2 : A (q * (FreeGroup.of Y * (FreeGroup.of x)⁻¹) * q⁻¹) =
            (w j₀)⁻¹ * (w j₀ * FreeGroup.of Y * (w j₀)⁻¹ * (A (FreeGroup.of x))⁻¹) * w j₀ := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, hAq, h3, inv_inv]
        have e3 : tweak Y (FreeGroup.of x) ((w j₀)⁻¹ *
              (w j₀ * FreeGroup.of Y * (w j₀)⁻¹ * (A (FreeGroup.of x))⁻¹) * w j₀) =
            (w j₀)⁻¹ * (w j₀ * (FreeGroup.of Y * FreeGroup.of x) * (w j₀)⁻¹ *
              (A (FreeGroup.of x))⁻¹) * w j₀ := by
          simp only [map_mul, map_inv, tweak_eq_self _ (hlow hw₀), tweak_eq_self _ (hlow hAx),
            tweak_self]
        rw [hb, tweak_self, e1, e2, e3, hc]
        group
      · have h2 : A⁻¹ (FreeGroup.of b) ∈ letters ({Y}ᶜ : Set (ι × ℕ)) := by
          by_cases hbM : b.2 < M
          · exact hlow (letters_mono (low_mono hLL₂) (hL₂ (b.1, ⟨b.2, hbM⟩)))
          · have h3 : A⁻¹ (w b.1)⁻¹ ∈ letters ({Y}ᶜ : Set (ι × ℕ)) :=
              hlow (letters_mono (low_mono hLL₁) (hL₁ b.1))
            have h4 : A⁻¹ (FreeGroup.of b) =
                A⁻¹ (w b.1)⁻¹ * FreeGroup.of b * (A⁻¹ (w b.1)⁻¹)⁻¹ :=
              hAinv b.1 b.2 (le_trans (hM b.1) (not_lt.1 hbM))
            rw [h4]
            exact mul_mem (mul_mem h3 (of_mem_letters hb)) (inv_mem h3)
        rw [tweak_of_ne hb, tweak_eq_self _ h2, MulAut.apply_inv_self, tweak_of_ne hb]
    rw [h1]
    exact mul_mem (hconj A hA Y x hxY) (inv_mem hA)
  have hcY : ∀ k, L ≤ k → c ∈ letters ({(j₀, k)}ᶜ : Set (ι × ℕ)) :=
    fun k hk ↦ letters_mono (low_subset_compl (y := (j₀, k)) hk) hcL
  exact ⟨(j₀, L), (j₀, L + 1), c, hcY L le_rfl, hcY (L + 1) (Nat.le_succ L), by simp, hc1,
    key L le_rfl _, key (L + 1) (Nat.le_succ L) _⟩

/-- Powers of two such changes agree up to an inner automorphism only if they are trivial. -/
theorem zpow_tweakHom_independent {B : Type*} [Infinite B] {y y' : B} {c v : FreeGroup B}
    (hc : c ∈ letters ({y}ᶜ : Set B)) (hc' : c ∈ letters ({y'}ᶜ : Set B)) (hyy : y ≠ y')
    (hc1 : c ≠ 1) {k i : ℤ}
    (h : tweakHom y ⟨c, hc⟩ ^ k = MulAut.conj v * tweakHom y' ⟨c, hc'⟩ ^ i) : k = 0 ∧ i = 0 := by
  classical
  have h1 : ∀ w, tweak y (c ^ k) w = v * tweak y' (c ^ i) w * v⁻¹ := by
    intro w
    rw [← map_zpow, ← map_zpow] at h
    exact DFunLike.congr_fun h w
  have hcomm : ∀ b, b ≠ y → b ≠ y' → Commute v (FreeGroup.of b) := by
    intro b hb hb'
    have h2 := h1 (FreeGroup.of b)
    rw [tweak_of_ne hb, tweak_of_ne hb', eq_mul_inv_iff_mul_eq] at h2
    exact h2.symm
  obtain ⟨b₁, hb₁⟩ := Infinite.exists_notMem_finset ({y, y'} : Finset B)
  obtain ⟨b₂, hb₂⟩ := Infinite.exists_notMem_finset ({b₁, y, y'} : Finset B)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₁ hb₂
  have hv : v = 1 :=
    eq_one_of_commute_of (Ne.symm hb₂.1) (hcomm b₁ hb₁.1 hb₁.2) (hcomm b₂ hb₂.2.1 hb₂.2.2)
  constructor
  · have h2 := h1 (FreeGroup.of y)
    rw [tweak_self, tweak_of_ne hyy, hv, one_mul, inv_one, mul_one, mul_eq_left] at h2
    exact eq_zero_of_zpow_eq_one hc1 h2
  · have h2 := h1 (FreeGroup.of y')
    rw [tweak_self, tweak_of_ne hyy.symm, hv, one_mul, inv_one, mul_one, left_eq_mul] at h2
    exact eq_zero_of_zpow_eq_one hc1 h2

/-! ## Groups without free normal subgroups, and with them -/

/-- A relation between a group `G` and the automorphisms of a free group that amounts to a
homomorphism from `G` to the outer automorphisms. -/
structure OuterData (G : Type*) [Group G] (B : Type*) where
  /-- `a` represents the outer automorphism that belongs to `g` -/
  Rel : G → MulAut (FreeGroup B) → Prop
  /-- every element has a representative -/
  exists_rel : ∀ g, ∃ a, Rel g a
  /-- products -/
  mul : ∀ {g h a b}, Rel g a → Rel h b → Rel (g * h) (a * b)
  /-- the representatives of `1` are the inner automorphisms -/
  one : ∀ a, Rel 1 a ↔ ∃ v, a = MulAut.conj v

namespace OuterData

variable {G : Type*} [Group G] {B : Type*} (D : OuterData G B)

/-- The relation as a subgroup of the product. -/
def graph : Subgroup (G × MulAut (FreeGroup B)) where
  carrier := {p | D.Rel p.1 p.2}
  mul_mem' := by
    rintro ⟨g, a⟩ ⟨h, b⟩ hp hq
    have hp' : D.Rel g a := hp
    have hq' : D.Rel h b := hq
    exact D.mul hp' hq'
  one_mem' := by
    change D.Rel 1 1
    exact (D.one 1).2 ⟨1, (map_one _).symm⟩
  inv_mem' := by
    rintro ⟨g, a⟩ hp
    have hp' : D.Rel g a := hp
    obtain ⟨b, hb⟩ := D.exists_rel g⁻¹
    have h1 := D.mul hp' hb
    rw [mul_inv_cancel] at h1
    obtain ⟨v, hv⟩ := (D.one _).1 h1
    have h2 : D.Rel 1 (MulAut.conj v)⁻¹ := (D.one _).2 ⟨v⁻¹, (map_inv _ _).symm⟩
    have h3 := D.mul hb h2
    have h4 : b * (MulAut.conj v)⁻¹ = a⁻¹ := by
      rw [← hv]
      group
    rw [mul_one, h4] at h3
    exact h3

theorem mem_graph {g : G} {a : MulAut (FreeGroup B)} : (g, a) ∈ D.graph ↔ D.Rel g a := Iff.rfl

theorem zpow {g : G} {a : MulAut (FreeGroup B)} (h : D.Rel g a) (n : ℤ) :
    D.Rel (g ^ n) (a ^ n) := by
  have h1 : (g, a) ^ n ∈ D.graph := zpow_mem (D.mem_graph.2 h) n
  have h2 : ((g, a) : G × MulAut (FreeGroup B)) ^ n = (g ^ n, a ^ n) :=
    Prod.ext (map_zpow (MonoidHom.fst G (MulAut (FreeGroup B))) (g, a) n)
      (map_zpow (MonoidHom.snd G (MulAut (FreeGroup B))) (g, a) n)
  rw [h2] at h1
  exact h1

theorem inv {g : G} {a : MulAut (FreeGroup B)} (h : D.Rel g a) : D.Rel g⁻¹ a⁻¹ := by
  have h1 := D.zpow h (-1)
  rwa [zpow_neg_one, zpow_neg_one] at h1

/-- Two representatives of one element differ by an inner automorphism. -/
theorem exists_conj {g : G} {a b : MulAut (FreeGroup B)} (ha : D.Rel g a) (hb : D.Rel g b) :
    ∃ v, a = MulAut.conj v * b := by
  have h1 := D.mul ha (D.inv hb)
  rw [mul_inv_cancel] at h1
  obtain ⟨v, hv⟩ := (D.one _).1 h1
  exact ⟨v, by rw [← hv]; group⟩

end OuterData

/-- A group that acts faithfully on a free group by outer automorphisms, all of them asymptotic and
all transvections among them, has no free normal subgroup besides the trivial one. -/
theorem not_isFreeGroup_of_data [Finite ι] [Nonempty ι] {G : Type*} [Group G]
    (D : OuterData G (ι × ℕ)) (hinj : ∀ g v, D.Rel g (MulAut.conj v) → g = 1)
    (htrans : ∀ (y x : ι × ℕ) (h : x ≠ y), ∃ g, D.Rel g (transvection y x h))
    (hE : ∀ g a, D.Rel g a → Asymptotic a) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ¬ IsFreeGroup N := by
  intro hfree
  let N' : Subgroup (MulAut (FreeGroup (ι × ℕ))) :=
    { carrier := {a | ∃ g ∈ N, D.Rel g a}
      mul_mem' := by
        rintro a b ⟨g, hg, ha⟩ ⟨h, hh, hb⟩
        exact ⟨g * h, mul_mem hg hh, D.mul ha hb⟩
      one_mem' := ⟨1, one_mem _, (D.one 1).2 ⟨1, (map_one _).symm⟩⟩
      inv_mem' := by
        rintro a ⟨g, hg, ha⟩
        exact ⟨g⁻¹, inv_mem hg, D.inv ha⟩ }
  have hN' : ∀ a, a ∈ N' ↔ ∃ g ∈ N, D.Rel g a := fun _ ↦ Iff.rfl
  obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN
  obtain ⟨a, ha⟩ := D.exists_rel g
  have hna : ∀ s, a ≠ MulAut.conj s := by
    intro s hs
    rw [hs] at ha
    exact hg1 (Subtype.ext (hinj g s ha))
  obtain ⟨y, y', c, hc, hc', hyy, hc1, ⟨g₁, hg₁, hD₁⟩, ⟨g₂, hg₂, hD₂⟩⟩ :=
    exists_commuting_changes N'
      (by
        rintro b ⟨h, hh, hb⟩ y x hxy
        obtain ⟨t, ht⟩ := htrans y x hxy
        exact (hN' _).2 ⟨t * h * t⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› h hh t,
          D.mul (D.mul ht hb) (D.inv ht)⟩)
      (by
        rintro b ⟨h, -, hb⟩
        exact hE h b hb)
      (a := a) ((hN' a).2 ⟨g, hg, ha⟩) hna
  -- The two changes commute, so the two group elements commute.
  have hcomm : tweakHom y ⟨c, hc⟩ * tweakHom y' ⟨c, hc'⟩ =
      tweakHom y' ⟨c, hc'⟩ * tweakHom y ⟨c, hc⟩ := by
    refine mulAut_ext fun b ↦ ?_
    change tweak y c (tweak y' c (FreeGroup.of b)) = tweak y' c (tweak y c (FreeGroup.of b))
    by_cases hb : b = y
    · rw [hb, tweak_of_ne hyy, tweak_self, map_mul, tweak_of_ne hyy, tweak_eq_self _ hc']
    · by_cases hb' : b = y'
      · rw [hb', tweak_self, map_mul, tweak_of_ne hyy.symm, tweak_eq_self _ hc, tweak_self]
      · rw [tweak_of_ne hb', tweak_of_ne hb, tweak_of_ne hb']
  have hgg : g₁ * g₂ = g₂ * g₁ := by
    have h1 := D.mul (D.mul hD₁ hD₂) (D.inv (D.mul hD₂ hD₁))
    rw [hcomm, mul_inv_cancel] at h1
    have h2 := hinj _ 1 (by rw [map_one]; exact h1)
    exact mul_inv_eq_one.1 h2
  have hgg' : Commute (⟨g₁, hg₁⟩ : N) ⟨g₂, hg₂⟩ := Subtype.ext hgg
  obtain ⟨d, i, k, hi, hk, -⟩ := exists_zpow_of_commute hgg'
  have h1 : g₁ ^ k = g₂ ^ i := by
    have h2 : (⟨g₁, hg₁⟩ : N) ^ k = (⟨g₂, hg₂⟩ : N) ^ i := by
      rw [hi, hk, ← zpow_mul, ← zpow_mul, mul_comm]
    exact congrArg Subtype.val h2
  have h2 := D.zpow hD₁ k
  rw [h1] at h2
  obtain ⟨v, hv⟩ := D.exists_conj h2 (D.zpow hD₂ i)
  obtain ⟨-, hi0⟩ := zpow_tweakHom_independent hc hc' hyy hc1 hv
  have hg₁1 : g₁ = 1 := by
    have h3 := congrArg Subtype.val hi
    rw [hi0, zpow_zero] at h3
    exact h3
  rw [hg₁1] at hD₁
  obtain ⟨u, hu⟩ := (D.one _).1 hD₁
  have h4 : tweakHom y ⟨c, hc⟩ ^ (1 : ℤ) = MulAut.conj u * tweakHom y' ⟨c, hc'⟩ ^ (0 : ℤ) := by
    rw [zpow_one, zpow_zero, mul_one, hu]
  exact one_ne_zero (zpow_tweakHom_independent hc hc' hyy hc1 h4).1

/-- Only `1` acts trivially by conjugation. -/
theorem conj_injective {B : Type*} [Nontrivial B] :
    Function.Injective (MulAut.conj : FreeGroup B →* MulAut (FreeGroup B)) := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦ ?_
  obtain ⟨b, c, hbc⟩ := exists_pair_ne B
  have h : ∀ d : B, Commute v (FreeGroup.of d) := by
    intro d
    have h1 := DFunLike.congr_fun hv (FreeGroup.of d)
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  exact eq_one_of_commute_of hbc (h b) (h c)

/-- A group that acts faithfully on a free group by automorphisms, one of which is inner and not
trivial, has a free normal subgroup that is not trivial. -/
theorem exists_free_normal {G B : Type*} [Group G] [Nontrivial B]
    (Θ : G →* MulAut (FreeGroup B)) (hΘ : Function.Injective Θ) {g : G} {v : FreeGroup B}
    (hv : v ≠ 1) (hg : Θ g = MulAut.conj v) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsFreeGroup N := by
  let N : Subgroup G := (MulAut.conj : FreeGroup B →* MulAut (FreeGroup B)).range.comap Θ
  refine ⟨N, ⟨?_⟩, ?_, ?_⟩
  · rintro h ⟨u, hu⟩ t
    change ∃ w, MulAut.conj w = Θ (t * h * t⁻¹)
    refine ⟨Θ t u, ?_⟩
    rw [map_mul, map_mul, map_inv, ← hu]
    refine MulEquiv.ext fun w ↦ ?_
    change Θ t u * w * (Θ t u)⁻¹ = Θ t (u * (Θ t)⁻¹ w * u⁻¹)
    rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]
  · intro hbot
    have h1 : g ∈ N := show ∃ w, MulAut.conj w = Θ g from ⟨v, hg.symm⟩
    rw [hbot, Subgroup.mem_bot] at h1
    rw [h1, map_one] at hg
    exact hv (conj_injective (hg.symm.trans (map_one _).symm))
  · let e := MonoidHom.ofInjective (conj_injective (B := B))
    let φ : N →* FreeGroup B := e.symm.toMonoidHom.comp
      (Θ.subgroupComap (MulAut.conj : FreeGroup B →* MulAut (FreeGroup B)).range)
    have hφ : Function.Injective φ := by
      intro s t hst
      have h1 : Θ.subgroupComap (MulAut.conj : FreeGroup B →* MulAut (FreeGroup B)).range s =
          Θ.subgroupComap (MulAut.conj : FreeGroup B →* MulAut (FreeGroup B)).range t :=
        e.symm.injective hst
      exact Subtype.ext (hΘ (congrArg Subtype.val h1))
    exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hφ).symm

end RayGraphs

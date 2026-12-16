import GroupApproximation.Manuscript.SimpleKazhdanSofic.Full.LVSuperperfect.Superperfect
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.IsPerfect

/-!
# A presentation of a superperfect group that is adapted to its homology

Let `H` be a finitely presented group that is perfect and superperfect, and let `p : F → H` be a
surjection from a free group on finitely many letters `h_i`, with kernel `N`.

* `exists_mem_ker_mul_inv_mem_commutator`: since `H` is perfect, every element of `F` agrees with
  an element of `N` modulo `[F, F]`.
* `ker_inf_commutator_le`: since `H` is also superperfect, `N ∩ [F, F] ≤ [F, N]`.  This is the
  half of Hopf's formula that is needed here.
* `exists_good_presentation`: `N` is the normal closure of finitely many words `Q_i` and `R_k` such
  that `Q_i` agrees with the letter `h_i` modulo `[F, F]`, and `R_k` lies in `[F, N]`.

In the presentation complex, the discs `Q_i` cancel the loops `h_i` in homology, and each disc `R_k`
can be completed to a sphere.
-/

namespace GroupApproximation.HopfDegreeOne

open GroupApproximation.Full.LVSuperperfect (IsSuperperfect)

section Central

variable {E : Type*} [Group E]

/-- A central factor on the left does not change a commutator. -/
theorem commutatorElement_mul_central_left {z : E} (hz : z ∈ Subgroup.center E) (d e : E) :
    ⁅d * z, e⁆ = ⁅d, e⁆ := by
  have h : z * e = e * z := (Subgroup.mem_center_iff.mp hz e).symm
  calc ⁅d * z, e⁆ = d * (z * e) * z⁻¹ * d⁻¹ * e⁻¹ := by
        rw [commutatorElement_def]; group
    _ = d * (e * z) * z⁻¹ * d⁻¹ * e⁻¹ := by rw [h]
    _ = ⁅d, e⁆ := by rw [commutatorElement_def]; group

/-- A central factor on the right does not change a commutator. -/
theorem commutatorElement_mul_central_right {z : E} (hz : z ∈ Subgroup.center E) (d e : E) :
    ⁅d, e * z⁆ = ⁅d, e⁆ := by
  rw [← commutatorElement_inv (e * z) d, commutatorElement_mul_central_left hz,
    commutatorElement_inv]

end Central

section Hopf

variable {F : Type} {H : Type*} [Group F] [Group H] (p : F →* H)

/-- A surjection maps the commutator subgroup onto the commutator subgroup. -/
theorem map_commutator_top {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    (⁅(⊤ : Subgroup A), ⊤⁆).map f = ⁅(⊤ : Subgroup B), ⊤⁆ := by
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]

/-- If `H` is perfect, every element of `H` is the image of an element of `[F, F]`. -/
theorem exists_mem_commutator_map_eq [Group.IsPerfect H] (hp : Function.Surjective p) (h : H) :
    ∃ c ∈ ⁅(⊤ : Subgroup F), ⊤⁆, p c = h := by
  have hh : h ∈ ⁅(⊤ : Subgroup H), ⊤⁆ := (Group.IsPerfect.mem_commutator : h ∈ commutator H)
  rw [← map_commutator_top p hp] at hh
  exact Subgroup.mem_map.mp hh

/-- If `H` is perfect, every element of `F` agrees with an element of the kernel modulo
`[F, F]`. -/
theorem exists_mem_ker_mul_inv_mem_commutator [Group.IsPerfect H] (hp : Function.Surjective p)
    (x : F) : ∃ n, n ∈ p.ker ∧ n * x⁻¹ ∈ ⁅(⊤ : Subgroup F), ⊤⁆ := by
  obtain ⟨c, hc, hcx⟩ := exists_mem_commutator_map_eq p hp (p x)
  refine ⟨c⁻¹ * x, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hcx, inv_mul_cancel]
  · rw [mul_inv_cancel_right]
    exact Subgroup.inv_mem _ hc

/-- **Half of Hopf's formula.**  If `H` is perfect and superperfect and `N` is the kernel of a
surjection `F → H`, then `N ∩ [F, F] ≤ [F, N]`.  The commutator subgroup of `F / [F, N]` is a
perfect central extension of `H`, so it is `H`. -/
theorem ker_inf_commutator_le [Group.IsPerfect H] (hH : IsSuperperfect H)
    (hp : Function.Surjective p) :
    p.ker ⊓ ⁅(⊤ : Subgroup F), ⊤⁆ ≤ ⁅(⊤ : Subgroup F), p.ker⁆ := by
  let B : Subgroup F := ⁅(⊤ : Subgroup F), p.ker⁆
  have hB : B ≤ p.ker := Subgroup.commutator_le_right ⊤ p.ker
  let q : F →* F ⧸ B := QuotientGroup.mk' B
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective B
  let π : F ⧸ B →* H := QuotientGroup.lift B p fun x hx ↦ MonoidHom.mem_ker.mp (hB hx)
  have hπ : ∀ f : F, π (q f) = p f := fun _ ↦ rfl
  -- the kernel of `π` is central
  have hcen : ∀ x : F ⧸ B, π x = 1 → x ∈ Subgroup.center (F ⧸ B) := by
    intro x hx
    obtain ⟨f, rfl⟩ := hq x
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨g, rfl⟩ := hq y
    have hgf : ⁅g, f⁆ ∈ B :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (MonoidHom.mem_ker.mpr hx)
    have h1 : q ⁅g, f⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hgf
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  let D : Subgroup (F ⧸ B) := ⁅(⊤ : Subgroup (F ⧸ B)), ⊤⁆
  have hqD : ∀ c ∈ ⁅(⊤ : Subgroup F), ⊤⁆, q c ∈ D := by
    intro c hc
    have h1 : q c ∈ (⁅(⊤ : Subgroup F), ⊤⁆).map q := Subgroup.mem_map_of_mem q hc
    rwa [map_commutator_top q hq] at h1
  -- every element is a product of an element of `D` and a central one
  have hsplit : ∀ x : F ⧸ B, ∃ d ∈ D, ∃ z ∈ Subgroup.center (F ⧸ B), x = d * z := by
    intro x
    obtain ⟨c, hc, hcx⟩ := exists_mem_commutator_map_eq p hp (π x)
    refine ⟨q c, hqD c hc, (q c)⁻¹ * x, hcen _ ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [map_mul, map_inv, hπ, hcx, inv_mul_cancel]
  have hDD : D ≤ ⁅D, D⁆ := by
    refine Subgroup.commutator_le.mpr fun x _ y _ ↦ ?_
    obtain ⟨d, hd, z, hz, rfl⟩ := hsplit x
    obtain ⟨d', hd', z', hz', rfl⟩ := hsplit y
    rw [commutatorElement_mul_central_left hz, commutatorElement_mul_central_right hz']
    exact Subgroup.commutator_mem_commutator hd hd'
  have hperf : commutator D = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have h1 : (d : F ⧸ B) ∈ (⁅(⊤ : Subgroup D), ⊤⁆).map D.subtype := by
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hDD d.2
    obtain ⟨d', hd', hdd⟩ := Subgroup.mem_map.mp h1
    have h2 : d' = d := Subtype.ext hdd
    exact h2 ▸ hd'
  let P : CentralExtension D H :=
    { projection := π.comp D.subtype
      surjective := fun h ↦ by
        obtain ⟨c, hc, hch⟩ := exists_mem_commutator_map_eq p hp h
        exact ⟨⟨q c, hqD c hc⟩, hch⟩
      ker_le_center := fun d hd ↦ by
        have h1 := Subgroup.mem_center_iff.mp (hcen (d : F ⧸ B) (MonoidHom.mem_ker.mp hd))
        exact Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (h1 (y : F ⧸ B)) }
  have hinj : Function.Injective P.projection := hH D P hperf
  intro x hx
  obtain ⟨hxN, hxc⟩ := Subgroup.mem_inf.mp hx
  have h1 : (⟨q x, hqD x hxc⟩ : D) = 1 := by
    apply hinj
    rw [map_one]
    exact MonoidHom.mem_ker.mp hxN
  exact (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h1)

end Hopf

/-- **A good presentation.**  A finitely presented group that is perfect and superperfect is the
quotient of a free group on letters `h_i` by finitely many words `Q_i` and `R_k`, where `Q_i` agrees
with `h_i` modulo `[F, F]` and `R_k` lies in `[F, N]`, for `N` the kernel. -/
theorem exists_good_presentation (H : Type*) [Group H] [Group.IsFinitelyPresented H]
    [Group.IsPerfect H] (hH : IsSuperperfect H) :
    ∃ (n m : ℕ) (p : FreeGroup (Fin n) →* H) (Q : Fin n → FreeGroup (Fin n))
      (R : Fin m → FreeGroup (Fin n)),
      Function.Surjective p ∧
      Subgroup.normalClosure (Set.range Q ∪ Set.range R) = p.ker ∧
      (∀ i, Q i * (FreeGroup.of i)⁻¹ ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))), ⊤⁆) ∧
      ∀ k, R k ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))), p.ker⁆ := by
  obtain ⟨n, p, hp, S, hS, hSN⟩ := Group.IsFinitelyPresented.out (G := H)
  obtain ⟨m, T, _, hT⟩ := hS.fin_param
  choose Q hQN hQ using fun i : Fin n ↦
    exists_mem_ker_mul_inv_mem_commutator p hp (FreeGroup.of i)
  -- `[F, F]` and the words `Q_i` generate everything
  have htop : ⁅(⊤ : Subgroup (FreeGroup (Fin n))), ⊤⁆ ⊔ Subgroup.closure (Set.range Q) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin n), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have h1 : FreeGroup.of i = (Q i * (FreeGroup.of i)⁻¹)⁻¹ * Q i := by group
    rw [SetLike.mem_coe, h1]
    exact Subgroup.mul_mem_sup (Subgroup.inv_mem _ (hQ i))
      (Subgroup.subset_closure (Set.mem_range_self i))
  -- so every relator can be moved into `[F, F]` by a product of the `Q_i`
  have hcorr : ∀ k : Fin m, ∃ c ∈ Subgroup.closure (Set.range Q),
      T k * c ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))), ⊤⁆ := by
    intro k
    have h1 : T k ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))), ⊤⁆ ⊔ Subgroup.closure (Set.range Q) :=
      htop ▸ Subgroup.mem_top (T k)
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.mp h1
    refine ⟨z⁻¹, Subgroup.inv_mem _ hz, ?_⟩
    rw [← hyz, mul_inv_cancel_right]
    exact hy
  choose c hc hcT using hcorr
  have hcN : ∀ k, c k ∈ p.ker := fun k ↦
    (Subgroup.closure_le p.ker).mpr (Set.range_subset_iff.mpr hQN) (hc k)
  have hTN : ∀ k, T k ∈ p.ker := fun k ↦ by
    rw [← hSN]
    exact Subgroup.subset_normalClosure (hT ▸ Set.mem_range_self k)
  refine ⟨n, m, p, Q, fun k ↦ T k * c k, hp, le_antisymm ?_ ?_, hQ, fun k ↦ ?_⟩
  · refine Subgroup.normalClosure_le_normal (Set.union_subset ?_ ?_)
    · exact Set.range_subset_iff.mpr hQN
    · exact Set.range_subset_iff.mpr fun k ↦ Subgroup.mul_mem _ (hTN k) (hcN k)
  · rw [← hSN]
    refine Subgroup.normalClosure_le_normal ?_
    rw [← hT]
    refine Set.range_subset_iff.mpr fun k ↦ ?_
    have h1 : T k * c k ∈
        Subgroup.normalClosure (Set.range Q ∪ Set.range fun k ↦ T k * c k) :=
      Subgroup.subset_normalClosure (Or.inr (Set.mem_range_self k))
    have h2 : c k ∈ Subgroup.normalClosure (Set.range Q ∪ Set.range fun k ↦ T k * c k) :=
      Subgroup.normalClosure_mono Set.subset_union_left
        (Subgroup.closure_le_normalClosure (hc k))
    have h3 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
    rwa [mul_inv_cancel_right] at h3
  · exact ker_inf_commutator_le p hH hp
      (Subgroup.mem_inf.mpr ⟨Subgroup.mul_mem _ (hTN k) (hcN k), hcT k⟩)

end GroupApproximation.HopfDegreeOne

/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Pairs

/-!
# Triangular matrices extended by order automorphisms

`F` is a group of order automorphisms of `ι` and `Ω` an `F`-invariant subset.

* `Big P F Ω`: all products `A * perm b` with `A` a triangular matrix that lives on a finite subset
  of `Ω`, and `b` in `F`.
* `Gam P F Ω C Q`: the members `g` of `Big P F Ω` with `g.1 (e q) = e q` for `q` in `Q` (columns)
  and `g.2 (e x) = e x` for `x` in `C` (rows).
* `gam_split`: the two factors of a member of `Gam P F Ω C Q`.
* `exists_centre_equiv`: let `R` be a domain, `Ω` infinite and `a < c` in `Ω`, and suppose that `P`
  has a member other than `1` and that only the identity of `F` fixes all points of `Ω`. Then the
  centre of `Gam P F Ω {c} {a}` is isomorphic to the additive group of `R`: it consists of the
  matrices that differ from the identity only in the entry `(a, c)`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

variable {ι R : Type*} [LinearOrder ι] [CommRing R] {P : Subgroup Rˣ}

lemma perm_inv (b : ι ≃o ι) : (perm b : Amb ι R)⁻¹ = perm b.symm := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← perm_mul]
  have h : b.symm * b = 1 := inv_mul_cancel b
  rw [h, perm_one]

/-- Conjugation with a permutation matrix moves the indices. -/
lemma perm_conj (b : ι ≃o ι) {T : Finset ι} {A : Amb ι R} (hA : A ∈ Tri P T) :
    perm b * A * (perm b)⁻¹ ∈ (Tri P (T.map b.toEquiv.toEmbedding) : Subgroup (Amb ι R)) := by
  have hc : ∀ (v : ι →₀ R) (s : ι), (perm b : Amb ι R).1 v s = v (b.symm s) := by
    intro v s
    conv_lhs => rw [← b.apply_symm_apply s]
    exact perm_coord b v _
  rw [perm_inv]
  refine ⟨⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (perm_mem_pres b) hA.1.1) (perm_mem_pres _),
    fun x => ?_⟩, fun x hx => ?_⟩
  · rw [mul_fst, mul_fst, perm_e]
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hc]
      exact upper_low hA.1 _ _ (b.symm.lt_iff_lt.2 hs)
    · obtain ⟨d, hd, h1, _⟩ := upper_diag hA.1 (b.symm x)
      exact ⟨d, hd, by rw [hc, h1]⟩
  · have h1 : b.symm x ∉ T := fun h => hx (Finset.mem_map_equiv.2 h)
    have h2 := hA.2 _ h1
    constructor
    · rw [mul_fst, mul_fst, perm_e, h2.1, perm_e, b.apply_symm_apply]
    · rw [mul_snd, mul_snd, perm_e', h2.2, perm_e', b.apply_symm_apply]

/-- All products of a triangular matrix on a finite subset of `Ω` and a member of `F`. -/
def Big (P : Subgroup Rˣ) (F : Subgroup (ι ≃o ι)) (Ω : Set ι) (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω) :
    Subgroup (Amb ι R) where
  carrier := {g | ∃ T : Finset ι, (∀ x ∈ T, x ∈ Ω) ∧ ∃ A ∈ (Tri P T : Subgroup (Amb ι R)),
    ∃ b ∈ F, g = A * perm b}
  one_mem' := ⟨∅, by simp, 1, Subgroup.one_mem _, 1, F.one_mem, by rw [perm_one, one_mul]⟩
  mul_mem' := by
    classical
    rintro _ _ ⟨T, hT, A, hA, b, hb, rfl⟩ ⟨T', hT', A', hA', b', hb', rfl⟩
    refine ⟨T ∪ T'.map b.toEquiv.toEmbedding, fun x hx => ?_, A * (perm b * A' * (perm b)⁻¹),
      Subgroup.mul_mem _ (tri_mono Finset.subset_union_left hA)
        (tri_mono Finset.subset_union_right (perm_conj b hA')), b * b', F.mul_mem hb hb', ?_⟩
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hT x hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact hΩ b hb y (hT' y hy)
    · rw [perm_mul]
      group
  inv_mem' := by
    rintro _ ⟨T, hT, A, hA, b, hb, rfl⟩
    refine ⟨T.map (b.symm).toEquiv.toEmbedding, fun x hx => ?_,
      perm b.symm * A⁻¹ * (perm b.symm)⁻¹, perm_conj b.symm (Subgroup.inv_mem _ hA), b.symm,
      F.inv_mem hb, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact hΩ b.symm (F.inv_mem hb) y (hT y hy)
    · rw [← perm_inv]
      group

/-- The members of `Big P F Ω` with trivial columns at `Q` and trivial rows at `C`. -/
def Gam (P : Subgroup Rˣ) (F : Subgroup (ι ≃o ι)) (Ω : Set ι) (hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω)
    (C Q : Finset ι) : Subgroup (Amb ι R) where
  carrier := {g | g ∈ Big P F Ω hΩ ∧ (∀ q ∈ Q, g.1 (e q) = e q) ∧ ∀ x ∈ C, g.2 (e x) = e x}
  one_mem' := ⟨Subgroup.one_mem _, fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨Subgroup.mul_mem _ h1 h1', fun q hq => ?_, fun x hx => ?_⟩
    · rw [mul_fst, h2' q hq, h2 q hq]
    · rw [mul_snd, h3' x hx, h3 x hx]
  inv_mem' := by
    rintro g ⟨h1, h2, h3⟩
    refine ⟨Subgroup.inv_mem _ h1, fun q hq => ?_, fun x hx => ?_⟩
    · conv_lhs => rw [← h2 q hq]
      exact inv_fst g _
    · conv_lhs => rw [← h3 x hx]
      exact inv_snd g _

variable {F : Subgroup (ι ≃o ι)} {Ω : Set ι} {hΩ : ∀ b ∈ F, ∀ x ∈ Ω, b x ∈ Ω} {C Q : Finset ι}

/-- The two factors of a member of `Gam P F Ω C Q`. -/
lemma gam_split [Nontrivial R] {g : Amb ι R} (hg : g ∈ Gam P F Ω hΩ C Q) :
    ∃ T : Finset ι, (∀ x ∈ T, x ∈ Ω) ∧ ∃ A ∈ (Tri P T : Subgroup (Amb ι R)), ∃ b ∈ F,
      g = A * perm b ∧ (∀ x, x ∈ C ∨ x ∈ Q → b x = x) ∧ (∀ q ∈ Q, A.1 (e q) = e q) ∧
        ∀ x ∈ C, A.2 (e x) = e x := by
  obtain ⟨⟨T, hT, A, hA, b, hb, rfl⟩, h2, h3⟩ := hg
  have hQ : ∀ q ∈ Q, b q = q := by
    intro q hq
    by_contra h
    have h4 := h2 q hq
    rw [mul_fst, perm_e] at h4
    obtain ⟨d, _, h5, _⟩ := upper_diag hA.1 (b q)
    rw [h4, e_ne (Ne.symm h)] at h5
    exact d.ne_zero h5.symm
  have hC : ∀ x ∈ C, b x = x := by
    intro x hx
    by_contra h
    have h4 := h3 x hx
    rw [mul_snd, perm_e'] at h4
    obtain ⟨d, _, _, h5⟩ := upper_diag hA.1 (b x)
    rw [h4, e_ne (Ne.symm h)] at h5
    exact (d⁻¹).ne_zero h5.symm
  refine ⟨T, hT, A, hA, b, hb, rfl, fun x hx => hx.elim (hC x) (hQ x), fun q hq => ?_,
    fun x hx => ?_⟩
  · have h4 := h2 q hq
    rwa [mul_fst, perm_e, hQ q hq] at h4
  · have h4 := h3 x hx
    rwa [mul_snd, perm_e', hC x hx] at h4

lemma tri_mem_big {T : Finset ι} (hT : ∀ x ∈ T, x ∈ Ω) {A : Amb ι R} (hA : A ∈ Tri P T) :
    A ∈ (Big P F Ω hΩ : Subgroup (Amb ι R)) :=
  ⟨T, hT, A, hA, 1, F.one_mem, by rw [perm_one, mul_one]⟩

lemma perm_mem_big {b : ι ≃o ι} (hb : b ∈ F) : (perm b : Amb ι R) ∈ Big P F Ω hΩ :=
  ⟨∅, by simp, 1, Subgroup.one_mem _, b, hb, by rw [one_mul]⟩

/-! ## Matrices with one entry -/

/-- The matrix that differs from the identity by `r` at the place `(x, y)`, where `x < y`. -/
noncomputable def ent (x y : ι) (hxy : x < y) (r : R) : Amb ι R :=
  one (r • e y) (e x) 1 (by
    rw [pair_e_right, Finsupp.smul_apply, e_ne (ne_of_gt hxy), smul_zero, add_zero, Units.val_one])

lemma ent_fst (x y : ι) (hxy : x < y) (r : R) (v : ι →₀ R) :
    (ent x y hxy r).1 v = v + (r * v y) • e x := by
  rw [ent, one_fst, pair_smul_left, pair_e_left]

lemma ent_snd (x y : ι) (hxy : x < y) (r : R) (w : ι →₀ R) :
    (ent x y hxy r).2 w = w - (r * w x) • e y := by
  rw [ent, one_snd, inv_one, Units.val_one, one_mul, pair_e_right, smul_smul, mul_comm]

lemma ent_mem (x y : ι) (hxy : x < y) (r : R) :
    ent x y hxy r ∈ (Tri P {x, y} : Subgroup (Amb ι R)) := by
  refine ⟨one_mem_upper fun s => ?_, one_mem_fix fun s hs => ?_⟩
  · by_cases h : y = s
    · subst h
      refine Or.inr ⟨fun s hs => low_e x s (hxy.trans hs), 1, P.one_mem, ?_⟩
      rw [e_ne (ne_of_lt hxy), mul_zero, add_zero, Units.val_one]
    · left
      rw [Finsupp.smul_apply, e_ne h, smul_zero]
  · have h1 : ¬ (s = x ∨ s = y) := fun h => hs (by simpa using h)
    rw [Finsupp.smul_apply, e_ne fun h => h1 (Or.inr h.symm), e_ne fun h => h1 (Or.inl h.symm),
      smul_zero]
    exact ⟨rfl, rfl⟩

/-- The diagonal matrix with entry `d` at `x`. -/
noncomputable def dia (x : ι) (d : Rˣ) : Amb ι R :=
  one (((d : R) - 1) • e x) (e x) d (by
    rw [pair_e_right, Finsupp.smul_apply, e_same, smul_eq_mul]
    ring)

omit [LinearOrder ι] in
lemma dia_fst (x : ι) (d : Rˣ) (v : ι →₀ R) :
    (dia x d).1 v = v + (((d : R) - 1) * v x) • e x := by
  rw [dia, one_fst, pair_smul_left, pair_e_left]

omit [LinearOrder ι] in
lemma dia_snd (x : ι) (d : Rˣ) (w : ι →₀ R) (hw : w x = 0) : (dia x d).2 w = w := by
  rw [dia, one_snd, pair_e_right, hw, mul_zero, zero_smul, sub_zero]

lemma dia_mem (x : ι) {d : Rˣ} (hd : d ∈ P) :
    dia x d ∈ (Tri P {x} : Subgroup (Amb ι R)) := by
  refine ⟨one_mem_upper fun s => ?_, one_mem_fix fun s hs => ?_⟩
  · by_cases h : x = s
    · subst h
      refine Or.inr ⟨low_e x, d, hd, ?_⟩
      rw [Finsupp.smul_apply, e_same, smul_eq_mul]
      ring
    · left
      rw [Finsupp.smul_apply, e_ne h, smul_zero]
  · have h1 : x ≠ s := fun h => hs (by simp [h])
    rw [Finsupp.smul_apply, e_ne h1, smul_zero]
    exact ⟨rfl, rfl⟩

/-! ## The centre -/

section Centre

variable {a c : ι}

lemma ent_mem_gam (hac : a < c) (ha : a ∈ Ω) (hc : c ∈ Ω) (r : R) :
    ent a c hac r ∈ (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) := by
  refine ⟨tri_mem_big (T := {a, c}) (fun x hx => ?_) (ent_mem a c hac r), fun q hq => ?_,
    fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]
      exact hc
  · rw [Finset.mem_singleton.1 hq, ent_fst, e_ne (ne_of_lt hac), mul_zero, zero_smul, add_zero]
  · rw [Finset.mem_singleton.1 hx, ent_snd, e_ne (ne_of_gt hac), mul_zero, zero_smul, sub_zero]

/-- The matrices with one entry at `(a, c)` are central. -/
lemma ent_comm (hac : a < c) (r : R) {g : Amb ι R} (hg : g ∈ Gam P F Ω hΩ {c} {a}) :
    g * ent a c hac r = ent a c hac r * g := by
  obtain ⟨⟨T, hT, A, hA, b, hb, rfl⟩, h2, h3⟩ := hg
  have hp : A * perm b ∈ Pres ι R := Subgroup.mul_mem _ hA.1.1 (perm_mem_pres b)
  refine pres_ext (Subgroup.mul_mem _ hp (ent_mem (P := P) a c hac r).1.1)
    (Subgroup.mul_mem _ (ent_mem (P := P) a c hac r).1.1 hp) fun x => ?_
  rw [mul_fst, mul_fst (ent a c hac r), ent_fst, ent_fst, map_add, map_smul,
    h2 a (Finset.mem_singleton_self a), fst_coord hp (h3 c (Finset.mem_singleton_self c))]

/-- A central element is a matrix with one entry at `(a, c)`. -/
lemma eq_ent_of_central [IsDomain R] (hac : a < c) {d : Rˣ} (hdP : d ∈ P) (hd : (d : R) ≠ 1)
    (hinf : Ω.Infinite) (hF : ∀ b ∈ F, (∀ x ∈ Ω, b x = x) → b = 1) {g : Amb ι R}
    (hg : g ∈ Gam P F Ω hΩ {c} {a})
    (hcen : ∀ h ∈ (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)), g * h = h * g) :
    ∃ r : R, g = ent a c hac r := by
  classical
  obtain ⟨T, hT, A, hA, b, hb, rfl, hb1, hAa, hAc⟩ := gam_split hg
  have hd' : (d : R) - 1 ≠ 0 := sub_ne_zero.2 hd
  -- diagonal matrices in the group
  have hdia : ∀ x ∈ Ω, x ≠ a → x ≠ c → ∀ v, ((A * perm b).1 v) + (((d : R) - 1) *
      (A * perm b).1 v x) • e x = (A * perm b).1 (v + (((d : R) - 1) * v x) • e x) := by
    intro x hx hxa hxc v
    have h1 : dia x d ∈ (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) := by
      refine ⟨tri_mem_big (T := {x}) (fun y hy => ?_) (dia_mem x hdP), fun q hq => ?_,
        fun y hy => ?_⟩
      · rw [Finset.mem_singleton.1 hy]
        exact hx
      · rw [Finset.mem_singleton.1 hq, dia_fst, e_ne (Ne.symm hxa), mul_zero, zero_smul, add_zero]
      · rw [Finset.mem_singleton.1 hy, dia_snd x d _ (e_ne (Ne.symm hxc))]
    have h2 := congrArg (fun g : Amb ι R => g.1 v) (hcen _ h1)
    simp only [mul_fst (A * perm b), mul_fst (dia x d), dia_fst] at h2
    exact h2.symm
  -- basis vectors in `Ω - {a, c}` are eigenvectors
  have heig : ∀ x ∈ Ω, x ≠ a → x ≠ c → ∀ s, s ≠ x → (A * perm b).1 (e x) s = 0 := by
    intro x hx hxa hxc s hs
    have h1 := congrArg (fun v : ι →₀ R => v s) (hdia x hx hxa hxc (e x))
    simp only [e_same, mul_one, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      e_ne (Ne.symm hs), smul_eq_mul, mul_zero, add_zero] at h1
    have h2 : ((d : R) - 1) * (A * perm b).1 (e x) s = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left hd'
  have hb2 : b = 1 := by
    refine hF b hb fun x hx => ?_
    by_cases hxa : x = a
    · exact hb1 x (Or.inr (by rw [hxa]; exact Finset.mem_singleton_self a))
    by_cases hxc : x = c
    · exact hb1 x (Or.inl (by rw [hxc]; exact Finset.mem_singleton_self c))
    by_contra h
    have h1 := heig x hx hxa hxc (b x) h
    obtain ⟨d', _, h2, _⟩ := upper_diag hA.1 (b x)
    rw [mul_fst, perm_e, h2] at h1
    exact d'.ne_zero h1
  subst hb2
  rw [perm_one, mul_one] at hdia heig hcen ⊢
  have hAp : A ∈ Pres ι R := hA.1.1
  -- an index in `Ω` that does not occur in `A`
  obtain ⟨y, hyΩ, hy⟩ := hinf.exists_notMem_finset (T ∪ {a, c})
  have hyT : y ∉ T := fun h => hy (Finset.mem_union_left _ h)
  have hya : y ≠ a := fun h => hy (Finset.mem_union_right _ (by simp [h]))
  have hyc : y ≠ c := fun h => hy (Finset.mem_union_right _ (by simp [h]))
  have hAy := (hA.2 y hyT).1
  -- all eigenvalues are `1`
  have hone : ∀ x ∈ Ω, x ≠ a → x ≠ c → A.1 (e x) = e x := by
    intro x hx hxa hxc
    have hmem : ∀ (s t : ι) (hst : s < t), s ∈ Ω → t ∈ Ω → t ≠ a → s ≠ c →
        ent s t hst 1 ∈ (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) := by
      intro s t hst hs ht hta hsc
      refine ⟨tri_mem_big (T := {s, t}) (fun z hz => ?_) (ent_mem s t hst 1), fun q hq => ?_,
        fun z hz => ?_⟩
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hs
        · rw [Finset.mem_singleton.1 hz]
          exact ht
      · rw [Finset.mem_singleton.1 hq, ent_fst, e_ne (Ne.symm hta), mul_zero, zero_smul, add_zero]
      · rw [Finset.mem_singleton.1 hz, ent_snd, e_ne (Ne.symm hsc), mul_zero, zero_smul, sub_zero]
    have hval : A.1 (e x) = A.1 (e x) x • e x := by
      refine Finsupp.ext fun s => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases hs : s = x
      · rw [hs, e_same, mul_one]
      · rw [heig x hx hxa hxc s hs, e_ne (Ne.symm hs), mul_zero]
    rcases lt_trichotomy x y with h | h | h
    · have h1 := congrArg (fun g : Amb ι R => g.1 (e y))
        (hcen _ (hmem x y h hx hyΩ hya hxc))
      simp only [mul_fst A, mul_fst (ent x y h (1 : R)), ent_fst, hAy, e_same, map_add, mul_one,
        one_smul] at h1
      exact add_left_cancel h1
    · rw [h]
      exact hAy
    · have h1 := congrArg (fun g : Amb ι R => g.1 (e x) y)
        (hcen _ (hmem y x h hyΩ hx hxa hyc))
      simp only [mul_fst A, mul_fst (ent y x h (1 : R)), ent_fst, hAy, e_same, map_add, mul_one,
        one_smul, one_mul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have h2 : A.1 (e x) x = 1 := (add_left_cancel h1).symm
      rw [hval, h2, one_smul]
  -- the column at `c`
  refine ⟨A.1 (e c) a, pres_ext hAp (ent_mem (P := P) a c hac _).1.1 fun x => ?_⟩
  rw [ent_fst]
  by_cases hxc : x = c
  · subst hxc
    rw [e_same, mul_one]
    refine Finsupp.ext fun s => ?_
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hsa : s = a
    · subst hsa
      rw [e_same, mul_one, e_ne (ne_of_gt hac), zero_add]
    rw [e_ne (Ne.symm hsa), mul_zero, add_zero]
    by_cases hsc : s = x
    · subst hsc
      rw [fst_coord hAp (hAc s (Finset.mem_singleton_self s))]
    by_cases hsΩ : s ∈ Ω
    · have h1 := congrArg (fun v : ι →₀ R => v s) (hdia s hsΩ hsa hsc (e x))
      simp only [e_ne (Ne.symm hsc), mul_zero, zero_smul, add_zero, Finsupp.add_apply,
        Finsupp.smul_apply, e_same, smul_eq_mul, mul_one, add_eq_left] at h1
      rw [(mul_eq_zero.1 h1).resolve_left hd', e_ne (Ne.symm hsc)]
    · exact fst_coord hAp (hA.2 s fun h => hsΩ (hT s h)).2 (e x)
  · rw [e_ne hxc, mul_zero, zero_smul, add_zero]
    by_cases hxa : x = a
    · rw [hxa]
      exact hAa a (Finset.mem_singleton_self a)
    by_cases hxΩ : x ∈ Ω
    · exact hone x hxΩ hxa hxc
    · exact (hA.2 x fun h => hxΩ (hT x h)).1

/-- **The centre** of `Gam P F Ω {c} {a}` is isomorphic to the additive group of `R`. -/
theorem exists_centre_equiv [IsDomain R] (hac : a < c) (ha : a ∈ Ω) (hc : c ∈ Ω) {d : Rˣ}
    (hdP : d ∈ P) (hd : (d : R) ≠ 1) (hinf : Ω.Infinite)
    (hF : ∀ b ∈ F, (∀ x ∈ Ω, b x = x) → b = 1) :
    Nonempty (Subgroup.center (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) ≃* Multiplicative R) := by
  let z : Multiplicative R →* Subgroup.center (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) :=
    MonoidHom.mk' (fun r => ⟨⟨ent a c hac (Multiplicative.toAdd r), ent_mem_gam hac ha hc _⟩,
      Subgroup.mem_center_iff.2 fun g => Subtype.ext (ent_comm hac _ g.2)⟩) (fun r s => by
        refine Subtype.ext (Subtype.ext (pres_ext (ent_mem (P := P) a c hac _).1.1
          (Subgroup.mul_mem _ (ent_mem (P := P) a c hac _).1.1
            (ent_mem (P := P) a c hac _).1.1) fun x => ?_))
        change (ent a c hac (Multiplicative.toAdd (r * s))).1 (e x) =
          (ent a c hac (Multiplicative.toAdd r)).1 ((ent a c hac (Multiplicative.toAdd s)).1 (e x))
        rw [ent_fst, ent_fst, ent_fst, Finsupp.add_apply, Finsupp.smul_apply,
          e_ne (ne_of_lt hac), smul_zero, add_zero, toAdd_mul, add_assoc, ← add_smul]
        congr 2
        ring)
  have hz : ∀ r, (((z r : Subgroup.center (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R))) :
      (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R))) : Amb ι R) =
      ent a c hac (Multiplicative.toAdd r) := fun r => rfl
  refine ⟨(MulEquiv.ofBijective z ⟨fun r s hrs => ?_, fun g => ?_⟩).symm⟩
  · have h1 : ent a c hac (Multiplicative.toAdd r) = ent a c hac (Multiplicative.toAdd s) := by
      rw [← hz, ← hz, hrs]
    have h2 := congrArg (fun g : Amb ι R => g.1 (e c) a) h1
    simp only [ent_fst, e_same, mul_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      add_right_inj] at h2
    exact Multiplicative.toAdd.injective h2
  · obtain ⟨r, hr⟩ := eq_ent_of_central hac hdP hd hinf hF g.1.2 fun h hh =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 g.2 ⟨h, hh⟩).symm
    exact ⟨Multiplicative.ofAdd r, Subtype.ext (Subtype.ext hr.symm)⟩

end Centre

end BieriCentre

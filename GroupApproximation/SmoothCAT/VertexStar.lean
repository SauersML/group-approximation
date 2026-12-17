import GroupApproximation.SmoothCAT.GramForm
import GroupApproximation.SmoothCAT.Spherical

/-!
# The star of a vertex is a suspension of its link

Let `L` be a complex of spherical simplices with the Gram matrix `G`, and `u` a vertex. `Star L G u` is
the set of unit vectors `c` whose support lies, together with `u`, in a simplex, and whose coordinates
are `≥ 0`, except perhaps at `u`. So it contains the unit vectors of `L` with a positive coordinate at
`u`.

A point of the suspension of the link is a triple `p = (T, ρ, ζ)` with `ρ ≥ 0`, `T² + ρ² = 1` and `ζ` in
the link (`Pt`). It gives the vector `p.star = ρ ζ + γ e_u` whose height in the direction `u` is `T`.

* `Pt.ang_le_of_chain`: a chain in the star is not shorter than the distance `p.ang q` in the suspension.
* `Pt.exists_chain`: there are chains that are almost as short.
* `Pt.exists_between`: if the link is CAT(1), then the inequality of CAT(1) holds in the suspension.
-/

open Filter Real
open scoped Topology

namespace SmoothCAT

theorem Chain.length_nonneg {P : Type*} {cell : P → P → Prop} {len : P → P → ℝ} (h : ∀ x y, 0 ≤ len x y)
    {x y : P} {a : ℝ} (k : Chain cell len x y a) : 0 ≤ a := by
  induction k with
  | nil _ => exact le_rfl
  | cons _ _ ih => exact add_nonneg (h _ _) ih

theorem Chain.of_cell {P : Type*} {cell : P → P → Prop} {len : P → P → ℝ} {x y : P} {a : ℝ}
    (h : cell x y) (e : len x y = a) : Chain cell len x y a := by
  have k := Chain.cons (len := len) h (Chain.nil y)
  rwa [add_zero, e] at k

/-- A chain is not shorter than the distance of its ends. -/
theorem IsCutChainMetric.dist_le_length {P : Type*} {d : MetricSpace P} {cell : P → P → Prop}
    {len : P → P → ℝ} (h : IsCutChainMetric d cell len) {x y : P} {a : ℝ}
    (k : Chain cell len x y a) : dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (h.le _ _ h1) ih)

section Star

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Heights -/

omit [DecidableEq U] in
theorem height_add (G : Matrix U U ℝ) (u : U) (c e : U → ℝ) :
    height G u (c + e) = height G u c + height G u e := by
  unfold height
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, add_mul]

omit [DecidableEq U] in
theorem height_smul (G : Matrix U U ℝ) (u : U) (t : ℝ) (c : U → ℝ) :
    height G u (t • c) = t * height G u c := by
  unfold height
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem height_single (G : Matrix U U ℝ) (u : U) (t : ℝ) :
    height G u (Pi.single u t) = t * √(G u u) := by
  have e : ∑ a, (Pi.single u t : U → ℝ) a * G a u = t * G u u := by
    rw [Fintype.sum_eq_single u, Pi.single_eq_same]
    intro a ha
    rw [Pi.single_eq_of_ne ha, zero_mul]
  unfold height
  rw [e, mul_div_assoc, div_sqrt]

/-- The vector with the height `T` in the direction `u` that is `ρ ζ` in the other coordinates. -/
noncomputable def starVec (G : Matrix U U ℝ) (u : U) (T ρ : ℝ) (ζ : U → ℝ) : U → ℝ :=
  ρ • ζ + Pi.single u ((T - ρ * height G u ζ) / √(G u u))

theorem starVec_apply (G : Matrix U U ℝ) {u a : U} (h : a ≠ u) (T ρ : ℝ) (ζ : U → ℝ) :
    starVec G u T ρ ζ a = ρ * ζ a := by
  unfold starVec
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h, add_zero]

variable {G : Matrix U U ℝ} {u : U}

theorem height_starVec (hu : 0 < G u u) (T ρ : ℝ) (ζ : U → ℝ) :
    height G u (starVec G u T ρ ζ) = T := by
  have s : √(G u u) ≠ 0 := (sqrt_pos.2 hu).ne'
  unfold starVec
  rw [height_add, height_smul, height_single, div_mul_cancel₀ _ s]
  ring

theorem gramForm_starVec (h : ∀ a b, G a b = G b a) (hu : 0 < G u u) (T ρ T' ρ' : ℝ)
    (ζ ζ' : U → ℝ) : gramForm G (starVec G u T ρ ζ) (starVec G u T' ρ' ζ') =
      T * T' + ρ * ρ' * gramForm (linkMatrix G u) ζ ζ' := by
  have k : gramForm (linkMatrix G u) (starVec G u T ρ ζ) (starVec G u T' ρ' ζ') =
      gramForm (linkMatrix G u) (ρ • ζ) (ρ' • ζ') :=
    gramForm_linkMatrix_congr hu (fun a ha => starVec_apply G ha T ρ ζ)
      (fun a ha => starVec_apply G ha T' ρ' ζ')
  rw [gramForm_eq h hu, height_starVec hu, height_starVec hu, k, gramForm_smul_left,
    gramForm_smul_right]
  ring

/-- The vector `c`, moved in the direction `u` to the height `0`. -/
noncomputable def flat (G : Matrix U U ℝ) (u : U) (c : U → ℝ) : U → ℝ :=
  c + Pi.single u (-(height G u c / √(G u u)))

theorem flat_apply (G : Matrix U U ℝ) {u a : U} (h : a ≠ u) (c : U → ℝ) : flat G u c a = c a := by
  unfold flat
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem gramForm_flat (h : ∀ a b, G a b = G b a) (hu : 0 < G u u) (c : U → ℝ) :
    gramForm G (flat G u c) (flat G u c) = gramForm (linkMatrix G u) c c := by
  have s : √(G u u) ≠ 0 := (sqrt_pos.2 hu).ne'
  have z : height G u (flat G u c) = 0 := by
    unfold flat
    rw [height_add, height_single, neg_mul, div_mul_cancel₀ _ s, add_neg_cancel]
  rw [gramForm_eq h hu, z, zero_mul, zero_add]
  exact gramForm_linkMatrix_congr hu (fun a ha => flat_apply G ha c) fun a ha => flat_apply G ha c

theorem carries_flat {L : Cx U} {c : U → ℝ} (hc : ∃ s ∈ L.faces, u ∈ s ∧ ∀ a, c a ≠ 0 → a ∈ s) :
    Carries L (flat G u c) := by
  obtain ⟨s, hs, hus, k⟩ := hc
  refine ⟨s, hs, fun a ha => ?_⟩
  by_cases e : a = u
  · rw [e]
    exact hus
  · exact k a (by rwa [flat_apply G e] at ha)

/-- The matrix of the link is a Gram matrix. -/
theorem IsGram.link {L : Cx U} (h : IsGram L G) (hu : 0 < G u u) :
    IsGram (linkCx L u) (linkMatrix G u) where
  symm a b := by
    show G a b - G a u * G u b / G u u = G b a - G b u * G u a / G u u
    rw [h.symm a b, h.symm a u, h.symm u b, mul_comm (G u a)]
  pos t ht c hc hne := by
    obtain ⟨-, hut, hins⟩ := ht
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have hat : a ∈ t := hc a ha
    have hau : a ≠ u := fun e => hut (e ▸ hat)
    have sup : ∀ b, flat G u c b ≠ 0 → b ∈ insert u t := by
      intro b hb
      by_cases e : b = u
      · rw [e]
        exact Finset.mem_insert_self _ _
      · rw [flat_apply G e] at hb
        exact Finset.mem_insert_of_mem (hc b hb)
    rw [← gramForm_flat h.symm hu]
    refine h.pos _ hins _ sup fun e => ha ?_
    have k := congrFun e a
    rwa [flat_apply G hau] at k

/-! ### The star -/

/-- The unit vectors in the star of the vertex `u`. The coordinate at `u` may be negative. -/
def starSet (G : Matrix U U ℝ) (u : U) (L : Cx U) : Set (U → ℝ) :=
  {c | gramForm G c c = 1 ∧ (∀ a, a ≠ u → 0 ≤ c a) ∧ ∃ s ∈ L.faces, u ∈ s ∧ ∀ a, c a ≠ 0 → a ∈ s}

/-- The star of the vertex `u`, extended beyond the faces that do not contain `u`. -/
def Star (G : Matrix U U ℝ) (u : U) (L : Cx U) : Type _ := {c : U → ℝ // c ∈ starSet G u L}

variable {L : Cx U}

/-- Two points lie in a common simplex that contains `u`. -/
def Star.cell (c c' : Star G u L) : Prop :=
  ∃ s ∈ L.faces, u ∈ s ∧ (∀ a, c.1 a ≠ 0 → a ∈ s) ∧ ∀ a, c'.1 a ≠ 0 → a ∈ s

/-- Their distance in this simplex. -/
noncomputable def Star.len (c c' : Star G u L) : ℝ := arccos (gramForm G c.1 c'.1)

/-- The points of the link. -/
abbrev Lk (L : Cx U) (G : Matrix U U ℝ) (u : U) : Type _ := Sph (linkCx L u) (linkMatrix G u)

theorem Lk.apply_self (ζ : Lk L G u) : ζ.1 u = 0 := by
  obtain ⟨⟨-, h | ⟨t, ht, k⟩⟩, -⟩ := ζ.2
  · exact congrFun h u
  · by_contra n
    exact ht.2.1 (k u n)

theorem Lk.exists_ne (ζ : Lk L G u) : ∃ a, a ≠ u ∧ ζ.1 a ≠ 0 := by
  by_contra n
  push Not at n
  have z : ζ.1 = 0 := by
    funext a
    by_cases e : a = u
    · rw [e]
      exact ζ.apply_self
    · exact n a e
  have k := ζ.2.2
  rw [z, gramForm_zero_left] at k
  exact zero_ne_one k

theorem Lk.exists_face (ζ : Lk L G u) : ∃ s ∈ L.faces, u ∈ s ∧ ∀ a, ζ.1 a ≠ 0 → a ∈ s := by
  obtain ⟨⟨-, h | ⟨t, ht, k⟩⟩, -⟩ := ζ.2
  · obtain ⟨a, -, ha⟩ := ζ.exists_ne
    exact absurd (congrFun h a) ha
  · exact ⟨insert u t, ht.2.2, Finset.mem_insert_self _ _, fun a ha =>
      Finset.mem_insert_of_mem (k a ha)⟩

/-! ### The suspension -/

/-- The points of the suspension of the link, in polar coordinates. -/
structure Pt (L : Cx U) (G : Matrix U U ℝ) (u : U) where
  T : ℝ
  ρ : ℝ
  ζ : Lk L G u
  nonneg : 0 ≤ ρ
  unit : T ^ 2 + ρ ^ 2 = 1

theorem starVec_mem (hs : ∀ a b, G a b = G b a) (hu : 0 < G u u) (p : Pt L G u) :
    starVec G u p.T p.ρ p.ζ.1 ∈ starSet G u L := by
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · rw [gramForm_starVec hs hu, p.ζ.2.2]
    linear_combination p.unit
  · rw [starVec_apply G ha]
    exact mul_nonneg p.nonneg (p.ζ.2.1.1 a)
  · obtain ⟨s, h1, h2, h3⟩ := p.ζ.exists_face
    refine ⟨s, h1, h2, fun a ha => ?_⟩
    by_cases e : a = u
    · rw [e]
      exact h2
    · rw [starVec_apply G e] at ha
      exact h3 a (right_ne_zero_of_mul ha)

/-- The vector in the star of `u` that belongs to a point of the suspension. -/
noncomputable def Pt.star (hs : ∀ a b, G a b = G b a) (hu : 0 < G u u) (p : Pt L G u) : Star G u L :=
  ⟨starVec G u p.T p.ρ p.ζ.1, starVec_mem hs hu p⟩

variable (hs : ∀ a b, G a b = G b a) (hu : 0 < G u u)

theorem Pt.star_supp (p : Pt L G u) {s : Finset U} (h : u ∈ s) (k : ∀ a, p.ζ.1 a ≠ 0 → a ∈ s) :
    ∀ a, (p.star hs hu).1 a ≠ 0 → a ∈ s := by
  intro a ha
  by_cases e : a = u
  · rw [e]
    exact h
  · have ha' : starVec G u p.T p.ρ p.ζ.1 a ≠ 0 := ha
    rw [starVec_apply G e] at ha'
    exact k a (right_ne_zero_of_mul ha')

theorem Pt.pole_supp (p : Pt L G u) (h0 : p.ρ = 0) {s : Finset U} (h : u ∈ s) :
    ∀ a, (p.star hs hu).1 a ≠ 0 → a ∈ s := by
  intro a ha
  by_cases e : a = u
  · rw [e]
    exact h
  · have ha' : starVec G u p.T p.ρ p.ζ.1 a ≠ 0 := ha
    rw [starVec_apply G e, h0, zero_mul] at ha'
    exact absurd rfl ha'

theorem Pt.len_star (p q : Pt L G u) : Star.len (p.star hs hu) (q.star hs hu) =
    arccos (p.T * q.T + p.ρ * q.ρ * gramForm (linkMatrix G u) p.ζ.1 q.ζ.1) := by
  show arccos (gramForm G (starVec G u p.T p.ρ p.ζ.1) (starVec G u q.T q.ρ q.ζ.1)) = _
  rw [gramForm_starVec hs hu]

theorem Pt.star_inj {p q : Pt L G u} (h : p.star hs hu = q.star hs hu) :
    p.T = q.T ∧ p.ρ = q.ρ ∧ (p.ρ ≠ 0 → p.ζ = q.ζ) := by
  have e : starVec G u p.T p.ρ p.ζ.1 = starVec G u q.T q.ρ q.ζ.1 := congrArg Subtype.val h
  have h1 : p.T = q.T := by
    have k := congrArg (height G u) e
    rwa [height_starVec hu, height_starVec hu] at k
  have h2 : p.ρ = q.ρ := by
    refine (pow_left_inj₀ p.nonneg q.nonneg two_ne_zero).1 ?_
    have k1 := p.unit
    have k2 := q.unit
    rw [h1] at k1
    linarith
  refine ⟨h1, h2, fun h0 => Subtype.ext (funext fun a => ?_)⟩
  by_cases ha : a = u
  · rw [ha, p.ζ.apply_self, q.ζ.apply_self]
  · have k := congrFun e a
    rw [starVec_apply G ha, starVec_apply G ha, ← h2] at k
    exact mul_left_cancel₀ h0 k

section Rep

variable {κ M : ℝ} (H : Good L κ M G) (hκ : 0 < κ)
include H hκ hu

/-- If `c` has a part orthogonal to `u`, then this part has a direction in the link. -/
theorem exists_direction {c : U → ℝ} (hc : c ∈ starSet G u L) :
    0 ≤ gramForm (linkMatrix G u) c c ∧ (gramForm (linkMatrix G u) c c = 0 →
      ∀ a, a ≠ u → c a = 0) ∧ (gramForm (linkMatrix G u) c c ≠ 0 →
        ∃ ζ : Lk L G u, ∀ a, a ≠ u → √(gramForm (linkMatrix G u) c c) * ζ.1 a = c a) := by
  obtain ⟨-, c2, s, hsL, hus, c3⟩ := hc
  have car : Carries L (flat G u c) := carries_flat ⟨s, hsL, hus, c3⟩
  have e := gramForm_flat H.symm hu c
  have m0 : 0 ≤ gramForm (linkMatrix G u) c c := by
    rw [← e]
    exact H.nonneg hκ car
  refine ⟨m0, fun h0 a ha => ?_, fun hne => ?_⟩
  · have k := H.low _ car
    rw [e, h0] at k
    have z : ∑ b, flat G u c b ^ 2 = 0 := le_antisymm
      (by
        by_contra n
        push Not at n
        exact absurd k (not_le.2 (mul_pos hκ n)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have k2 := congrFun (eq_zero_of_sum_sq z) a
    rwa [flat_apply G ha] at k2
  · obtain ⟨m, hm⟩ : ∃ m, m = gramForm (linkMatrix G u) c c := ⟨_, rfl⟩
    rw [← hm] at m0 hne ⊢
    have mpos : 0 < m := lt_of_le_of_ne m0 (Ne.symm hne)
    have r : 0 < √m := sqrt_pos.2 mpos
    obtain ⟨z, hz⟩ : ∃ z : U → ℝ, z = fun a => if a = u then 0 else (√m)⁻¹ * c a := ⟨_, rfl⟩
    have zu : z u = 0 := by
      rw [hz]
      exact if_pos rfl
    have za : ∀ a, a ≠ u → z a = (√m)⁻¹ * c a := by
      intro a ha
      rw [hz]
      exact if_neg ha
    have form : gramForm (linkMatrix G u) z z = 1 := by
      have k : gramForm (linkMatrix G u) z z =
          gramForm (linkMatrix G u) ((√m)⁻¹ • c) ((√m)⁻¹ • c) :=
        gramForm_linkMatrix_congr hu za za
      rw [k, gramForm_smul_left, gramForm_smul_right, ← hm, ← mul_assoc, ← mul_inv,
        mul_self_sqrt m0, inv_mul_cancel₀ hne]
    have ne : ∃ a, a ≠ u ∧ c a ≠ 0 := by
      by_contra n
      push Not at n
      have k : gramForm (linkMatrix G u) c c = gramForm (linkMatrix G u) 0 c :=
        gramForm_linkMatrix_congr hu (fun a ha => n a ha) fun _ _ => rfl
      rw [gramForm_zero_left, ← hm] at k
      exact hne k
    have cone : z ∈ (linkCx L u).cone := by
      refine ⟨fun a => ?_, Or.inr ⟨s.erase u, ⟨?_, Finset.notMem_erase _ _, ?_⟩, fun a ha => ?_⟩⟩
      · by_cases ha : a = u
        · rw [ha, zu]
        · rw [za a ha]
          exact mul_nonneg (inv_nonneg.2 r.le) (c2 a ha)
      · obtain ⟨a, h1, h2⟩ := ne
        exact ⟨a, Finset.mem_erase.2 ⟨h1, c3 a h2⟩⟩
      · rw [Finset.insert_erase hus]
        exact hsL
      · have hau : a ≠ u := by
          rintro rfl
          exact ha zu
        rw [za a hau] at ha
        exact Finset.mem_erase.2 ⟨hau, c3 a (right_ne_zero_of_mul ha)⟩
    refine ⟨⟨z, cone, form⟩, fun a ha => ?_⟩
    show √m * z a = c a
    rw [za a ha, ← mul_assoc, mul_inv_cancel₀ r.ne', one_mul]

/-- Every point of the star comes from the suspension. -/
theorem Pt.exists_star [Nonempty (Lk L G u)] (c : Star G u L) :
    ∃ p : Pt L G u, p.star H.symm hu = c := by
  obtain ⟨m0, h0, h1⟩ := exists_direction hu H hκ c.2
  obtain ⟨m, hm⟩ : ∃ m, m = gramForm (linkMatrix G u) c.1 c.1 := ⟨_, rfl⟩
  rw [← hm] at m0 h0 h1
  have s : √(G u u) ≠ 0 := (sqrt_pos.2 hu).ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Lk L G u, ∀ a, a ≠ u → √m * ζ.1 a = c.1 a := by
    by_cases e : m = 0
    · refine ⟨Classical.arbitrary _, fun a ha => ?_⟩
      rw [e, sqrt_zero, zero_mul, h0 e a ha]
    · exact h1 e
  have dec : c.1 = √m • ζ.1 + Pi.single u (c.1 u) := by
    funext a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = u
    · rw [ha, ζ.apply_self, mul_zero, zero_add, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ha, add_zero, hζ a ha]
  have ht : height G u c.1 = √m * height G u ζ.1 + c.1 u * √(G u u) := by
    have k := congrArg (height G u) dec
    rwa [height_add, height_smul, height_single] at k
  have un : height G u c.1 ^ 2 + √m ^ 2 = 1 := by
    have k := gramForm_eq H.symm hu c.1 c.1
    rw [c.2.1, ← hm] at k
    rw [sq_sqrt m0]
    linarith
  refine ⟨⟨height G u c.1, √m, ζ, sqrt_nonneg m, un⟩, Subtype.ext ?_⟩
  show √m • ζ.1 + Pi.single u ((height G u c.1 - √m * height G u ζ.1) / √(G u u)) = c.1
  have e : (height G u c.1 - √m * height G u ζ.1) / √(G u u) = c.1 u := by
    rw [ht, add_sub_cancel_left, mul_div_cancel_right₀ _ s]
  rw [e]
  exact dec.symm

omit hu in
/-- The form of two directions in a common simplex lies between `-1` and `1`. -/
theorem Lk.form_mem (hu' : 0 < G u u) {ζ ζ' : Lk L G u} (h : Sph.cell ζ ζ') :
    -1 ≤ gramForm (linkMatrix G u) ζ.1 ζ'.1 ∧ gramForm (linkMatrix G u) ζ.1 ζ'.1 ≤ 1 := by
  obtain ⟨t, ht, k1, k2⟩ := h
  have un : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  obtain ⟨p, hp⟩ : ∃ p : Pt L G u, p = ⟨0, 1, ζ, zero_le_one, un⟩ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Pt L G u, q = ⟨0, 1, ζ', zero_le_one, un⟩ := ⟨_, rfl⟩
  have e : gramForm G (p.star H.symm hu').1 (q.star H.symm hu').1 =
      gramForm (linkMatrix G u) ζ.1 ζ'.1 := by
    show gramForm G (starVec G u p.T p.ρ p.ζ.1) (starVec G u q.T q.ρ q.ζ.1) = _
    rw [gramForm_starVec H.symm hu', hp, hq]
    ring
  rw [← e]
  refine H.form_mem hκ ⟨insert u t, ht.2.2, ?_, ?_⟩ (p.star H.symm hu').2.1 (q.star H.symm hu').2.1
  · refine p.star_supp H.symm hu' (Finset.mem_insert_self _ _) fun a ha => ?_
    rw [hp] at ha
    exact Finset.mem_insert_of_mem (k1 a ha)
  · refine q.star_supp H.symm hu' (Finset.mem_insert_self _ _) fun a ha => ?_
    rw [hq] at ha
    exact Finset.mem_insert_of_mem (k2 a ha)

end Rep

/-! ### Distances in the suspension -/

variable [d : MetricSpace (Lk L G u)]

/-- The cosine of the distance in the suspension. -/
noncomputable def Pt.cosAng (p q : Pt L G u) : ℝ := p.T * q.T + p.ρ * q.ρ * cos (dist p.ζ q.ζ)

/-- The distance in the suspension. -/
noncomputable def Pt.ang (p q : Pt L G u) : ℝ := arccos (p.cosAng q)

theorem Pt.cosAng_mem (p q : Pt L G u) : -1 ≤ p.cosAng q ∧ p.cosAng q ≤ 1 := by
  have h := mul_nonneg p.nonneg q.nonneg
  have k1 := mul_le_mul_of_nonneg_left (cos_le_one (dist p.ζ q.ζ)) h
  have k2 := mul_le_mul_of_nonneg_left (neg_one_le_cos (dist p.ζ q.ζ)) h
  have e1 := p.unit
  have e2 := q.unit
  unfold Pt.cosAng
  constructor
  · nlinarith [sq_nonneg (p.T + q.T), sq_nonneg (p.ρ - q.ρ)]
  · nlinarith [sq_nonneg (p.T - q.T), sq_nonneg (p.ρ - q.ρ)]

theorem Pt.cos_ang (p q : Pt L G u) : cos (p.ang q) = p.cosAng q :=
  cos_arccos (p.cosAng_mem q).1 (p.cosAng_mem q).2

theorem Pt.ang_nonneg (p q : Pt L G u) : 0 ≤ p.ang q := arccos_nonneg _

theorem Pt.cosAng_comm (p q : Pt L G u) : p.cosAng q = q.cosAng p := by
  unfold Pt.cosAng
  rw [dist_comm]
  ring

theorem Pt.ang_comm (p q : Pt L G u) : p.ang q = q.ang p := by
  unfold Pt.ang
  rw [p.cosAng_comm]

theorem Pt.ang_eq_zero {p q : Pt L G u} (h : p.star hs hu = q.star hs hu) : p.ang q = 0 := by
  obtain ⟨h1, h2, h3⟩ := Pt.star_inj hs hu h
  have e : p.cosAng q = 1 := by
    unfold Pt.cosAng
    by_cases h0 : p.ρ = 0
    · have k := p.unit
      rw [h0] at k ⊢
      rw [← h1]
      linarith
    · rw [h3 h0, dist_self, cos_zero, ← h1, ← h2]
      linarith [p.unit]
  unfold Pt.ang
  rw [e, arccos_one]

variable (hd : IsLinkMetric (linkCx L u) (linkMatrix G u) d)
include hd

theorem Pt.ang_triangle (p r q : Pt L G u) : p.ang q ≤ p.ang r + r.ang q :=
  susp_tri p.nonneg r.nonneg q.nonneg p.unit r.unit q.unit (hd.le_pi _ _) dist_nonneg
    (hd.le_pi _ _) dist_nonneg (hd.le_pi _ _) (dist_triangle _ _ _)

section Rep

variable {κ M : ℝ} (H : Good L κ M G) (hκ : 0 < κ)
include H hκ

theorem Pt.ang_le_len {p q : Pt L G u} (h : Star.cell (p.star H.symm hu) (q.star H.symm hu)) :
    p.ang q ≤ Star.len (p.star H.symm hu) (q.star H.symm hu) := by
  rw [Pt.len_star]
  refine arccos_le_arccos ?_
  unfold Pt.cosAng
  by_cases h0 : p.ρ * q.ρ = 0
  · exact le_of_eq (by rw [h0, zero_mul, zero_mul])
  have p0 : p.ρ ≠ 0 := left_ne_zero_of_mul h0
  have q0 : q.ρ ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  have sup : ∀ r : Pt L G u, r.ρ ≠ 0 → (∀ a, (r.star H.symm hu).1 a ≠ 0 → a ∈ s) →
      ∀ a, r.ζ.1 a ≠ 0 → a ∈ s.erase u := by
    intro r r0 k a ha
    have hau : a ≠ u := by
      rintro rfl
      exact ha r.ζ.apply_self
    refine Finset.mem_erase.2 ⟨hau, k a ?_⟩
    show starVec G u r.T r.ρ r.ζ.1 a ≠ 0
    rw [starVec_apply G hau]
    exact mul_ne_zero r0 ha
  have c : Sph.cell p.ζ q.ζ := by
    refine ⟨s.erase u, ⟨?_, Finset.notMem_erase _ _, ?_⟩, sup p p0 h3, sup q q0 h4⟩
    · obtain ⟨a, -, ha⟩ := p.ζ.exists_ne
      exact ⟨a, sup p p0 h3 a ha⟩
    · rw [Finset.insert_erase h2]
      exact h1
  have m := Lk.form_mem H hκ hu c
  have k : cos (Sph.len p.ζ q.ζ) ≤ cos (dist p.ζ q.ζ) :=
    cos_le_cos_of_nonneg_of_le_pi dist_nonneg (arccos_le_pi _) (hd.le _ _ c)
  have e : cos (Sph.len p.ζ q.ζ) = gramForm (linkMatrix G u) p.ζ.1 q.ζ.1 := cos_arccos m.1 m.2
  rw [e] at k
  linarith [mul_le_mul_of_nonneg_left k (mul_nonneg p.nonneg q.nonneg)]

/-- A chain in the star is not shorter than the distance in the suspension. -/
theorem Pt.ang_le_of_chain {c c' : Star G u L} {a : ℝ} (k : Chain Star.cell Star.len c c' a) :
    ∀ p q : Pt L G u, p.star H.symm hu = c → q.star H.symm hu = c' → p.ang q ≤ a := by
  induction k with
  | nil _ =>
    intro p q hp hq
    exact (Pt.ang_eq_zero H.symm hu (hp.trans hq.symm)).le
  | @cons _ y _ _ h1 _ ih =>
    intro p q hp hq
    haveI : Nonempty (Lk L G u) := ⟨p.ζ⟩
    obtain ⟨r, hr⟩ := Pt.exists_star hu H hκ y
    rw [← hp, ← hr] at h1 ⊢
    exact (Pt.ang_triangle hd p r q).trans
      (add_le_add (Pt.ang_le_len hu hd H hκ h1) (ih r q hr hq))

omit hd d in
/-- A chain in the link can be lifted to the suspension. -/
theorem Pt.lift_chain {ζ ζ' : Lk L G u} {θ : ℝ} (k : Chain Sph.cell Sph.len ζ ζ' θ) :
    θ < π → ∀ p q : Pt L G u, p.ζ = ζ → q.ζ = ζ' →
      Chain Star.cell Star.len (p.star H.symm hu) (q.star H.symm hu)
        (arccos (p.T * q.T + p.ρ * q.ρ * cos θ)) := by
  induction k with
  | nil x =>
    intro _ p q hp hq
    obtain ⟨s, h1, h2, h3⟩ := Lk.exists_face x
    refine Chain.of_cell ⟨s, h1, h2, p.star_supp H.symm hu h2 (by rw [hp]; exact h3),
      q.star_supp H.symm hu h2 (by rw [hq]; exact h3)⟩ ?_
    rw [Pt.len_star, hp, hq, x.2.2, cos_zero]
  | @cons x y _ a h1 h2 ih =>
    intro hθ p q hp hq
    have a0 : 0 ≤ a := h2.length_nonneg fun _ _ => arccos_nonneg _
    have l0 : 0 ≤ Sph.len x y := arccos_nonneg _
    obtain ⟨T, ρ, r0, un, e⟩ := susp_split p.nonneg q.nonneg p.unit q.unit l0 a0 hθ
    obtain ⟨r, hr⟩ : ∃ r : Pt L G u, r = ⟨T, ρ, y, r0, un⟩ := ⟨_, rfl⟩
    have ry : r.ζ = y := by rw [hr]
    have rT : r.T = T := by rw [hr]
    have rρ : r.ρ = ρ := by rw [hr]
    have m := Lk.form_mem H hκ hu h1
    have ce : Star.cell (p.star H.symm hu) (r.star H.symm hu) := by
      obtain ⟨t, ht, k1, k2⟩ := h1
      refine ⟨insert u t, ht.2.2, Finset.mem_insert_self _ _,
        p.star_supp H.symm hu (Finset.mem_insert_self _ _) fun b hb => ?_,
        r.star_supp H.symm hu (Finset.mem_insert_self _ _) fun b hb => ?_⟩
      · rw [hp] at hb
        exact Finset.mem_insert_of_mem (k1 b hb)
      · rw [ry] at hb
        exact Finset.mem_insert_of_mem (k2 b hb)
    have k := Chain.cons (len := Star.len) ce (ih (by linarith) r q ry hq)
    have e' : cos (Sph.len x y) = gramForm (linkMatrix G u) x.1 y.1 := cos_arccos m.1 m.2
    rw [Pt.len_star, hp, ry, rT, rρ, ← e', e] at k
    exact k

omit hd d hκ in
/-- A chain through one of the poles. -/
theorem Pt.pole_chain (p q : Pt L G u) : Chain Star.cell Star.len (p.star H.symm hu)
    (q.star H.symm hu) (arccos (p.T * q.T - p.ρ * q.ρ)) := by
  obtain ⟨T, h1, h2⟩ := susp_pole p.nonneg q.nonneg p.unit q.unit
  obtain ⟨r, hr⟩ : ∃ r : Pt L G u, r = ⟨T, 0, p.ζ, le_rfl, by rw [h1]; norm_num⟩ := ⟨_, rfl⟩
  have rT : r.T = T := by rw [hr]
  have rρ : r.ρ = 0 := by rw [hr]
  obtain ⟨s, s1, s2, s3⟩ := p.ζ.exists_face
  obtain ⟨t, t1, t2, t3⟩ := q.ζ.exists_face
  have k1 : Chain Star.cell Star.len (r.star H.symm hu) (q.star H.symm hu) (arccos (T * q.T)) := by
    refine Chain.of_cell ⟨t, t1, t2, r.pole_supp H.symm hu rρ t2, q.star_supp H.symm hu t2 t3⟩ ?_
    rw [Pt.len_star, rT, rρ, zero_mul, zero_mul, add_zero]
  have k2 : Star.cell (p.star H.symm hu) (r.star H.symm hu) :=
    ⟨s, s1, s2, p.star_supp H.symm hu s2 s3, r.pole_supp H.symm hu rρ s2⟩
  have k := Chain.cons (len := Star.len) k2 k1
  rw [Pt.len_star, rT, rρ, mul_zero, zero_mul, add_zero, h2] at k
  exact k

/-- There are chains in the star that are almost as short as the distance in the suspension. -/
theorem Pt.exists_chain (p q : Pt L G u) {ε : ℝ} (hε : 0 < ε) :
    ∃ a < p.ang q + ε, Chain Star.cell Star.len (p.star H.symm hu) (q.star H.symm hu) a := by
  rcases lt_or_eq_of_le (hd.le_pi p.ζ q.ζ) with h | h
  · have c0 : Continuous fun θ : ℝ => p.T * q.T + p.ρ * q.ρ * cos θ :=
      continuous_const.add (continuous_const.mul continuous_cos)
    have ct : Continuous fun θ : ℝ => arccos (p.T * q.T + p.ρ * q.ρ * cos θ) :=
      continuous_arccos.comp c0
    have at0 : arccos (p.T * q.T + p.ρ * q.ρ * cos (dist p.ζ q.ζ)) < p.ang q + ε :=
      lt_add_of_pos_right (p.ang q) hε
    have ev : ∀ᶠ θ in 𝓝 (dist p.ζ q.ζ), arccos (p.T * q.T + p.ρ * q.ρ * cos θ) < p.ang q + ε :=
      (isOpen_lt ct continuous_const).mem_nhds at0
    obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.1 ev
    obtain ⟨b, hb, c⟩ := hd.chain p.ζ q.ζ h (min π (dist p.ζ q.ζ + δ))
      (lt_min h (lt_add_of_pos_right _ hδ))
    have low := hd.dist_le_length c
    refine ⟨arccos (p.T * q.T + p.ρ * q.ρ * cos b), k ?_,
      Pt.lift_chain hu H hκ c (hb.trans_le (min_le_left _ _)) p q rfl rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 low)]
    linarith [hb.trans_le (min_le_right π (dist p.ζ q.ζ + δ))]
  · refine ⟨arccos (p.T * q.T - p.ρ * q.ρ), ?_, Pt.pole_chain hu H p q⟩
    have e : p.ang q = arccos (p.T * q.T - p.ρ * q.ρ) := by
      unfold Pt.ang Pt.cosAng
      rw [h, cos_pi]
      congr 1
      ring
    rw [e]
    exact lt_add_of_pos_right _ hε

end Rep

/-! ### The inequality in the suspension -/

omit hd in
/-- **The suspension of a CAT(1) space is CAT(1).** On a segment from `p` to `q` of length `l < π` there
is a point at the distance `s` from `p` for which the inequality holds. -/
theorem Pt.exists_between (hL : IsSpherical (Lk L G u)) (p q : Pt L G u) {l s : ℝ} (l0 : 0 < l)
    (l1 : l < π) (hl : p.cosAng q = cos l) (s0 : 0 ≤ s) (s1 : s ≤ l) :
    ∃ w : Pt L G u, p.cosAng w = cos s ∧ w.cosAng q = cos (l - s) ∧
      ∀ v : Pt L G u, sin (l - s) * p.cosAng v + sin s * q.cosAng v ≤ sin l * w.cosAng v := by
  have S0 : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 l1
  obtain ⟨S, hS⟩ : ∃ S, S = sin l := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = sin (l - s) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = sin s := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cos (l - s) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = cos s := ⟨_, rfl⟩
  have q₁ : S₁ ^ 2 + c₁ ^ 2 = 1 := by rw [hc₁, hS₁, sin_sq_add_cos_sq]
  have q₂ : S₂ ^ 2 + c₂ ^ 2 = 1 := by rw [hc₂, hS₂, sin_sq_add_cos_sq]
  have eS : S = S₁ * c₂ + c₁ * S₂ := by
    have := sin_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS, hS₁, hS₂, hc₁, hc₂, this]
  have ec : cos l = c₁ * c₂ - S₁ * S₂ := by
    have := cos_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS₁, hS₂, hc₁, hc₂, this]
  have p₁ : 0 ≤ S₁ := by
    rw [hS₁]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith only [s1]) (by linarith only [s0, l1])
  have p₂ : 0 ≤ S₂ := by
    rw [hS₂]
    exact sin_nonneg_of_nonneg_of_le_pi s0 (by linarith only [s1, l1])
  rw [← hS] at S0 ⊢
  rw [← hS₁, ← hS₂, ← hc₁, ← hc₂]
  obtain ⟨A, hA⟩ : ∃ A, A = S₁ * p.ρ / S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = S₂ * q.ρ / S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S₁ * p.T + S₂ * q.T) / S := ⟨_, rfl⟩
  have A' : A * S = S₁ * p.ρ := by rw [hA, div_mul_cancel₀ _ S0.ne']
  have B' : B * S = S₂ * q.ρ := by rw [hB, div_mul_cancel₀ _ S0.ne']
  have T' : T * S = S₁ * p.T + S₂ * q.T := by rw [hT, div_mul_cancel₀ _ S0.ne']
  obtain ⟨ρ, ζ, ρ0, e1, -, e2, e3, e4⟩ := hL.exists_add p.ζ q.ζ (A := A) (B := B)
    (by rw [hA]; exact div_nonneg (mul_nonneg p₁ p.nonneg) S0.le)
    (by rw [hB]; exact div_nonneg (mul_nonneg p₂ q.nonneg) S0.le)
  have hxy : cos l = p.T * q.T + p.ρ * q.ρ * cos (dist p.ζ q.ζ) := hl.symm
  obtain ⟨k, hk⟩ : ∃ k, k = cos (dist p.ζ q.ζ) := ⟨_, rfl⟩
  rw [← hk] at hxy e1 e2 e3
  have x2 := p.unit
  have y2 := q.unit
  have unit : T ^ 2 + ρ ^ 2 = 1 := by
    have : S ^ 2 * (T ^ 2 + ρ ^ 2 - 1) = 0 := by
      calc S ^ 2 * (T ^ 2 + ρ ^ 2 - 1)
          = (T * S) ^ 2 + ((A * S) ^ 2 + (B * S) ^ 2 + 2 * (A * S) * (B * S) * k) - S ^ 2 := by
            rw [e1]
            ring
        _ = S₁ ^ 2 + S₂ ^ 2 + 2 * S₁ * S₂ * cos l - S ^ 2 := by
            rw [T', A', B', hxy]
            linear_combination S₁ ^ 2 * x2 + S₂ ^ 2 * y2
        _ = 0 := by
            rw [ec, eS]
            linear_combination (-S₁ ^ 2) * q₂ - S₂ ^ 2 * q₁
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 S0.ne')
    linarith only [this]
  refine ⟨⟨T, ρ, ζ, ρ0, unit⟩, ?_, ?_, fun v => ?_⟩
  · refine mul_right_cancel₀ S0.ne' ?_
    show (p.T * T + p.ρ * ρ * cos (dist p.ζ ζ)) * S = c₂ * S
    calc (p.T * T + p.ρ * ρ * cos (dist p.ζ ζ)) * S
        = p.T * (T * S) + p.ρ * S * (ρ * cos (dist p.ζ ζ)) := by ring
      _ = p.T * (T * S) + p.ρ * (A * S + B * S * k) := by
          rw [e2]
          ring
      _ = S₁ + S₂ * cos l := by
          rw [T', A', B', hxy]
          linear_combination S₁ * x2
      _ = c₂ * S := by
          rw [ec, eS]
          linear_combination (-S₁) * q₂
  · refine mul_right_cancel₀ S0.ne' ?_
    show (T * q.T + ρ * q.ρ * cos (dist ζ q.ζ)) * S = c₁ * S
    calc (T * q.T + ρ * q.ρ * cos (dist ζ q.ζ)) * S
        = q.T * (T * S) + q.ρ * S * (ρ * cos (dist q.ζ ζ)) := by
          rw [dist_comm ζ q.ζ]
          ring
      _ = q.T * (T * S) + q.ρ * (A * S * k + B * S) := by
          rw [e3]
          ring
      _ = S₁ * cos l + S₂ := by
          rw [T', A', B', hxy]
          linear_combination S₂ * y2
      _ = c₁ * S := by
          rw [ec, eS]
          linear_combination (-S₂) * q₁
  · show S₁ * (p.T * v.T + p.ρ * v.ρ * cos (dist p.ζ v.ζ)) +
        S₂ * (q.T * v.T + q.ρ * v.ρ * cos (dist q.ζ v.ζ)) ≤
      S * (T * v.T + ρ * v.ρ * cos (dist ζ v.ζ))
    have k1 := mul_le_mul_of_nonneg_left (e4 v.ζ) (mul_nonneg v.nonneg S0.le)
    calc S₁ * (p.T * v.T + p.ρ * v.ρ * cos (dist p.ζ v.ζ)) +
          S₂ * (q.T * v.T + q.ρ * v.ρ * cos (dist q.ζ v.ζ))
        = v.T * (T * S) + v.ρ * (A * S * cos (dist p.ζ v.ζ) + B * S * cos (dist q.ζ v.ζ)) := by
          rw [T', A', B']
          ring
      _ = v.T * (T * S) + v.ρ * S * (A * cos (dist p.ζ v.ζ) + B * cos (dist q.ζ v.ζ)) := by ring
      _ ≤ v.T * (T * S) + v.ρ * S * (ρ * cos (dist ζ v.ζ)) := by linarith only [k1]
      _ = S * (T * v.T + ρ * v.ρ * cos (dist ζ v.ζ)) := by ring

end Star

end SmoothCAT

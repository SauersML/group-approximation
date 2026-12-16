import GroupApproximation.Tiles.CompletionStatement
import GroupApproximation.Tiles.Fibres
import GroupApproximation.Tiles.PingPong
import GroupApproximation.Tiles.Roots
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A finite normal subgroup costs its order

Let `π : G → Q` be a surjective homomorphism with a finite kernel of order `k`.

* `le_of_completesWith`: if `Q` has at least three elements, then the completion number of `G` is at least `k`.
* `completesWith_card_ker`: if `Q` has many independent directions, then it is at most `k`.

*The lower bound.*  Let `R` be a finite subset of `Q` with `1 ∉ R` such that for every `r ∈ R` there is an `r' ∈ R` with
`r r' ∈ R`.  Let `F` be the set of all elements over `R`.  In a tiling of `G` take one translate `c₀ T`, where `T`
contains `F`.  There is a hole in `c₀ F`, the `k` elements `c₀ κ` with `κ` in the kernel, and no other `c F` can reach
into this hole.  So the elements of the hole are covered by added elements, `c₀ κ = c z`.  Each added element `z` covers
only one of them.  If it covered two, then the two translates of `F` would lie on top of each other.

*The upper bound.*  Add `k` elements `z i` over long elements of `Q` that lead in independent directions.  Call `i` *bad*
for `y ∈ Q` if `y⁻¹` lies in the direction of the inverse of `z i`.  At most one `i` is bad for `y`.  Go through the
fibres of `π` from below.  At most `k` elements over `y` are not covered yet.  If no `i` is bad for `y`, cover them by
translates in which they are at the positions of different `z i`.  If one `i` is bad, only `k - 1` of the `z i` can be
used.  So if all `k` elements are not covered yet, cover the first one by the translate in which it is at the position
of `1`.
-/

set_option autoImplicit false

open Function

namespace GroupApproximation.Tiles

variable {G : Type*} [Group G] {Q : Type*} [Group Q]

/-! ### The lower bound -/

/-- A group with at least three elements has a finite subset `R`, not empty and without `1`, such that every `r ∈ R` can
be multiplied by some `r' ∈ R` such that the product is in `R` again. -/
theorem exists_hole {a b : Q} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    ∃ R : Set Q, R.Finite ∧ R.Nonempty ∧ 1 ∉ R ∧ ∀ r ∈ R, ∃ r' ∈ R, r * r' ∈ R := by
  by_cases h : ∃ c : Q, c * c ≠ 1
  · obtain ⟨c, hc⟩ := h
    have hc1 : c ≠ 1 := fun h' => hc (by rw [h', mul_one])
    refine ⟨{c, c⁻¹, c * c, c⁻¹ * c⁻¹}, Set.toFinite _, ⟨c, Set.mem_insert _ _⟩, ?_, ?_⟩
    · rintro (h' | h' | h' | h')
      · exact hc1 h'.symm
      · exact hc1 (inv_eq_one.1 h'.symm)
      · exact hc h'.symm
      · have h2 : (c * c)⁻¹ = 1 := by rw [mul_inv_rev]; exact Eq.symm h'
        exact hc (inv_eq_one.1 h2)
    · rintro r (h' | h' | h' | h')
      · exact ⟨c, Or.inl rfl, Or.inr (Or.inr (Or.inl (by rw [h'])))⟩
      · refine ⟨c⁻¹, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr ?_))⟩
        show r * c⁻¹ = c⁻¹ * c⁻¹
        rw [h']
      · exact ⟨c⁻¹, Or.inr (Or.inl rfl), Or.inl (by rw [h', mul_inv_cancel_right])⟩
      · have h2 : r = c⁻¹ * c⁻¹ := h'
        exact ⟨c, Or.inl rfl, Or.inr (Or.inl (by rw [h2, inv_mul_cancel_right]))⟩
  · have hsq : ∀ c : Q, c * c = 1 := fun c => by
      by_contra hc
      exact h ⟨c, hc⟩
    refine ⟨{a, b, a * b}, Set.toFinite _, ⟨a, Set.mem_insert _ _⟩, ?_, ?_⟩
    · rintro (h' | h' | h')
      · exact ha h'.symm
      · exact hb h'.symm
      · have h2 : a * b = a * a := (Eq.symm h').trans (hsq a).symm
        exact hab (mul_left_cancel h2).symm
    · have hcomm : b * a = a * b := by
        have h1 : a * b * (b * a) = a * b * (a * b) := by
          rw [hsq (a * b), mul_assoc a b, ← mul_assoc b b, hsq b, one_mul, hsq a]
        exact mul_left_cancel h1
      rintro r (rfl | rfl | h')
      · exact ⟨b, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨a, Or.inl rfl, Or.inr (Or.inr hcomm)⟩
      · have h2 : r = a * b := h'
        refine ⟨b, Or.inr (Or.inl rfl), Or.inl ?_⟩
        rw [h2, mul_assoc, hsq b, mul_one]

/-- **The lower bound.** -/
theorem le_of_completesWith (π : G →* Q) (hπ : Surjective π) [Finite π.ker] {a b : Q} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) {n : ℕ} (hn : CompletesWith G n) : Nat.card π.ker ≤ n := by
  classical
  obtain ⟨R, hR, ⟨r₀, hr₀⟩, h1R, hRR⟩ := exists_hole ha hb hab
  -- the set of all elements over `R`
  have hfin : (π ⁻¹' R).Finite := by
    refine hR.preimage' fun r _ => ?_
    obtain ⟨g, rfl⟩ := hπ r
    refine ((Set.toFinite (π.ker : Set G)).image fun κ => g * κ).subset fun x hx => ?_
    have hx' : π x = π g := hx
    refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
    show π (g⁻¹ * x) = 1
    rw [map_mul, map_inv, hx', inv_mul_cancel]
  let F : Finset G := hfin.toFinset
  have hF : ∀ x, x ∈ F ↔ π x ∈ R := fun x => hfin.mem_toFinset
  obtain ⟨f₀, hf₀⟩ := hπ r₀
  have hf₀F : f₀ ∈ F := (hF f₀).2 (by rw [hf₀]; exact hr₀)
  obtain ⟨T, hFT, hT, C, hC⟩ := hn F ⟨f₀, hf₀F⟩
  have huniq : ∀ c ∈ C, ∀ c' ∈ C, ∀ t ∈ T, ∀ t' ∈ T, c * t = c' * t' → c = c' ∧ t = t' := by
    intro c hc c' hc' t ht t' ht' e
    obtain ⟨p, -, hp⟩ := hC (c' * t')
    have h1 : (c, t) = p := hp (c, t) ⟨hc, ht, e⟩
    have h2 : (c', t') = p := hp (c', t') ⟨hc', ht', rfl⟩
    have h3 : (c, t) = (c', t') := h1.trans h2.symm
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have hcov : ∀ g, ∃ c ∈ C, ∃ t ∈ T, c * t = g := by
    intro g
    obtain ⟨p, ⟨h1, h2, h3⟩, -⟩ := hC g
    exact ⟨p.1, h1, p.2, h2, h3⟩
  obtain ⟨c₀, hc₀, -⟩ := hcov 1
  -- the elements of the hole are covered by added elements
  have hhole : ∀ κ : π.ker, ∃ c ∈ C, ∃ t ∈ T \ F, c * t = c₀ * κ := by
    intro κ
    have hκ : π (κ : G) = 1 := κ.2
    obtain ⟨c, hc, t, ht, e⟩ := hcov (c₀ * κ)
    refine ⟨c, hc, t, Finset.mem_sdiff.2 ⟨ht, fun htF => ?_⟩, e⟩
    obtain ⟨r', hr', hrr⟩ := hRR (π t) ((hF t).1 htF)
    obtain ⟨g, rfl⟩ := hπ r'
    have h1 : (κ : G) * g ∈ F := (hF _).2 (by rw [map_mul, hκ, one_mul]; exact hr')
    have h2 : t * g ∈ F := (hF _).2 (by rw [map_mul]; exact hrr)
    have h3 := (huniq c₀ hc₀ c hc _ (hFT h1) _ (hFT h2) (by rw [← mul_assoc, ← mul_assoc, e])).2
    have h4 : (κ : G) = t := mul_right_cancel h3
    refine h1R ?_
    rw [← hκ, h4]
    exact (hF t).1 htF
  choose c hc z hz e using hhole
  have hinj : Injective z := by
    intro κ μ hz'
    have hκ : π (κ : G) = 1 := κ.2
    have hμ : π (μ : G) = 1 := μ.2
    have h1 : π (c κ) = π (c μ) := by
      have h2 := congrArg π (e κ)
      have h3 := congrArg π (e μ)
      rw [map_mul, map_mul, hκ, mul_one] at h2
      rw [map_mul, map_mul, hμ, mul_one, ← hz'] at h3
      exact mul_right_cancel (h2.trans h3.symm)
    have h4 : (c κ)⁻¹ * c μ * f₀ ∈ F := (hF _).2 (by
      rw [map_mul, map_mul, map_inv, h1, inv_mul_cancel, one_mul, hf₀]
      exact hr₀)
    have h5 := (huniq (c κ) (hc κ) (c μ) (hc μ) _ (hFT h4) f₀ (hFT hf₀F) (by
      rw [mul_assoc, mul_inv_cancel_left])).1
    have h6 : c₀ * (κ : G) = c₀ * μ := by rw [← e κ, ← e μ, h5, hz']
    exact Subtype.ext (mul_left_cancel h6)
  have hcard : Nat.card π.ker ≤ (T \ F).card := by
    let z' : π.ker → (T \ F : Finset G) := fun κ => ⟨z κ, hz κ⟩
    have h1 : Injective z' := fun κ μ h => hinj (congrArg Subtype.val h)
    have h2 := Nat.card_le_card_of_injective z' h1
    rwa [Nat.card_eq_fintype_card (α := (T \ F : Finset G)), Fintype.card_coe] at h2
  have h1 : (T \ F).card + F.card = T.card := Finset.card_sdiff_add_card_eq_card hFT
  omega

/-! ### The upper bound: what happens in `Q` -/

section Upper

variable {len : Q → ℕ} {B : Set Q} {K : ℕ} {ι : Type*} (D : Directions len B K ι)

/-- `i` is bad for `y`. -/
def IsBad (y : Q) (i : ι) : Prop := y⁻¹ ∈ D.V i false

/-- `γ` is the image of the base point of a translate in which an element over `y` has the position `ρ`.  Here `ρ` is a
`z i` that is not bad for `y`, or it is `1` and some `i` is bad for `y`. -/
def IsCentre (y γ ρ : Q) : Prop :=
  (∃ i, ¬ IsBad D y i ∧ ρ = D.z i ∧ γ = y * (D.z i)⁻¹) ∨ ((∃ i, IsBad D y i) ∧ ρ = 1 ∧ γ = y)

variable {D}

theorem bad_unique (hB : (1 : Q) ∈ B) {y : Q} {i j : ι} (hi : IsBad D y i) (hj : IsBad D y j) : i = j :=
  (D.eq_of_mem hB hi hj).1

theorem IsCentre.mul_eq {y γ ρ : Q} (h : IsCentre D y γ ρ) : γ * ρ = y := by
  rcases h with ⟨i, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact inv_mul_cancel_right _ _
  · exact mul_one _

/-- The base point looks in one of the directions. -/
theorem IsCentre.look_mem {y γ ρ : Q} (h : IsCentre D y γ ρ) :
    (∃ i, ρ = D.z i ∧ γ⁻¹ ∈ D.V i true) ∨ (ρ = 1 ∧ ∃ i, γ⁻¹ ∈ D.V i false) := by
  rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨⟨i, hi⟩, rfl, rfl⟩
  · refine Or.inl ⟨i, rfl, ?_⟩
    rw [mul_inv_rev, inv_inv]
    exact (D.push i _ hi).1
  · exact Or.inr ⟨rfl, i, hi⟩

theorem IsCentre.look_mem' {y γ ρ : Q} (h : IsCentre D y γ ρ) : ∃ i e, γ⁻¹ ∈ D.V i e := by
  rcases h.look_mem with ⟨i, -, hi⟩ | ⟨-, i, hi⟩
  · exact ⟨i, true, hi⟩
  · exact ⟨i, false, hi⟩

/-- At the position of another `z j` one looks in the direction of the inverse of `z j`, and it is further out. -/
theorem IsCentre.look_z (hB : (1 : Q) ∈ B) {y γ ρ : Q} (h : IsCentre D y γ ρ) {j : ι} (hj : D.z j ≠ ρ) :
    (γ * D.z j)⁻¹ ∈ D.V j false ∧ len γ⁻¹ + K ≤ len (γ * D.z j)⁻¹ := by
  have h1 : γ⁻¹ ∉ D.V j true := by
    intro hp
    rcases h.look_mem with ⟨i, hρ, hi⟩ | ⟨-, i, hi⟩
    · exact hj (by rw [hρ, (D.eq_of_mem hB hi hp).1])
    · exact Bool.false_ne_true (D.eq_of_mem hB hi hp).2
  rw [mul_inv_rev]
  exact D.pull j _ h1

/-- If two directions fit together, then the element between them is `1`. -/
theorem eq_one_of_look {b x : Q} (hb : b ∈ B) (h : ∃ i e, x ∈ D.V i e) (h' : ∃ i e, b * x ∈ D.V i e) : b = 1 := by
  by_contra hne
  obtain ⟨i, e, hi⟩ := h
  obtain ⟨j, e', hj⟩ := h'
  exact D.apart b hb i j e e' (Or.inl hne) x hi hj

/-- An old position `s ∈ S` of one translate and a new position `z j` of another one are never at the same place, if
none of them is the chosen one. -/
theorem old_ne_z (hB : (1 : Q) ∈ B) {S : Set Q} (hS : ∀ s ∈ S, s⁻¹ ∈ B) {y y' γ γ' ρ ρ' : Q} (h : IsCentre D y γ ρ)
    (h' : IsCentre D y' γ' ρ') {s : Q} (hs : s ∈ S) {j : ι} (hsρ : s ≠ ρ) (hj : D.z j ≠ ρ') :
    γ * s ≠ γ' * D.z j := by
  intro e
  have h1 : s⁻¹ * γ⁻¹ ∈ D.V j false := by
    rw [← mul_inv_rev, e]
    exact (h'.look_z hB hj).1
  have hs1 : s = 1 := inv_eq_one.1 (eq_one_of_look (hS s hs) h.look_mem' ⟨j, false, h1⟩)
  rw [hs1, inv_one, one_mul] at h1
  rcases h.look_mem with ⟨i, -, hi⟩ | ⟨hρ, -⟩
  · exact Bool.false_ne_true (D.eq_of_mem hB hi h1).2.symm
  · exact hsρ (hs1.trans hρ.symm)

/-- **Translates that meet away from the chosen positions have the same base point in `Q`.** -/
theorem centre_unique (hB : (1 : Q) ∈ B) {S : Set Q} (hS : ∀ s ∈ S, ∀ s' ∈ S, s * s'⁻¹ ∈ B) (h1S : (1 : Q) ∈ S)
    {y y' γ γ' ρ ρ' : Q} (h : IsCentre D y γ ρ) (h' : IsCentre D y' γ' ρ') {s s' : Q}
    (hs : s ∈ S ∨ ∃ j, s = D.z j) (hs' : s' ∈ S ∨ ∃ j, s' = D.z j) (hsρ : s ≠ ρ) (hsρ' : s' ≠ ρ')
    (e : γ * s = γ' * s') : γ = γ' := by
  have hS1 : ∀ s ∈ S, s⁻¹ ∈ B := fun s hs => by
    have h1 := hS 1 h1S s hs
    rwa [one_mul] at h1
  rcases hs with hs | ⟨j, rfl⟩
  · rcases hs' with hs' | ⟨j', rfl⟩
    · have h1 : s * s'⁻¹ * γ'⁻¹ = γ⁻¹ := by
        have h2 : γ' = γ * s * s'⁻¹ := by rw [e, mul_inv_cancel_right]
        rw [h2]
        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
      have h2 : s * s'⁻¹ = 1 := eq_one_of_look (hS s hs s' hs') h'.look_mem' (by rw [h1]; exact h.look_mem')
      rw [h2, one_mul] at h1
      exact (inv_injective h1).symm
    · exact (old_ne_z hB hS1 h h' hs hsρ hsρ' e).elim
  · rcases hs' with hs' | ⟨j', rfl⟩
    · exact (old_ne_z hB hS1 h' h hs' hsρ' hsρ e.symm).elim
    · have h1 := (h.look_z hB hsρ).1
      have h2 := (h'.look_z hB hsρ').1
      rw [e] at h1
      rw [(D.eq_of_mem hB h1 h2).1] at e
      exact mul_right_cancel e

/-- The elements `z i` are different. -/
theorem z_injective (hB : (1 : Q) ∈ B) : Injective D.z := by
  intro i j hij
  by_contra hne
  by_cases h : ∃ k, (1 : Q) ∈ D.V k false
  · obtain ⟨k, hk⟩ := h
    have h1 : ∀ i, (1 : Q) ∉ D.V i true := fun i hi => Bool.false_ne_true (D.eq_of_mem hB hk hi).2
    have h2 := (D.pull i 1 (h1 i)).1
    have h3 := (D.pull j 1 (h1 j)).1
    rw [← hij] at h3
    exact hne (D.eq_of_mem hB h2 h3).1
  · have h1 : ∀ i, (1 : Q) ∉ D.V i false := fun i hi => h ⟨i, hi⟩
    have h2 := (D.push i 1 (h1 i)).1
    have h3 := (D.push j 1 (h1 j)).1
    rw [← hij] at h3
    exact hne (D.eq_of_mem hB h2 h3).1

/-- Short elements are not among the `z i`. -/
theorem z_ne (hB : (1 : Q) ∈ B) {s : Q} (h1 : len s < len 1 + K) (h2 : len s⁻¹ < len 1 + K) (i : ι) : D.z i ≠ s := by
  intro h
  by_cases h3 : (1 : Q) ∈ D.V i false
  · have h4 : (1 : Q) ∉ D.V i true := fun hi => Bool.false_ne_true (D.eq_of_mem hB h3 hi).2
    have h5 := (D.pull i 1 h4).2
    rw [mul_one, h] at h5
    omega
  · have h5 := (D.push i 1 h3).2
    rw [mul_one, h] at h5
    omega

end Upper

/-! ### The upper bound -/

/-- **The upper bound, if `F` contains `1`.** -/
theorem exists_tile_of_ker (π : G →* Q) (hπ : Surjective π) [Finite π.ker] {len : Q → ℕ}
    (hlen : ∀ b : Q, ∃ M, ∀ g, len g ≤ len (b * g) + M)
    (hD : ∀ B : Set Q, B.Finite → ∀ K, Nonempty (Directions len B K (Fin (Nat.card π.ker)))) {F : Finset G}
    (hF : 1 ∈ F) : ∃ T : Finset G, F ⊆ T ∧ T.card ≤ F.card + Nat.card π.ker ∧ IsTile T := by
  classical
  -- the set of images of elements of `F`, and bounds for the lengths
  let S : Set Q := π '' (F : Set G)
  have hSfin : S.Finite := F.finite_toSet.image π
  have h1S : (1 : Q) ∈ S := ⟨1, Finset.mem_coe.2 hF, map_one π⟩
  obtain ⟨B, hBfin, hB, hS⟩ : ∃ B : Set Q, B.Finite ∧ (1 : Q) ∈ B ∧ ∀ s ∈ S, ∀ s' ∈ S, s * s'⁻¹ ∈ B := by
    refine ⟨Set.image2 (fun s s' => s * s'⁻¹) S S, hSfin.image2 _ hSfin, ⟨1, h1S, 1, h1S, ?_⟩, fun s hs s' hs' =>
      ⟨s, hs, s', hs', rfl⟩⟩
    show (1 : Q) * 1⁻¹ = 1
    rw [inv_one, mul_one]
  choose m hm using hlen
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ s ∈ S, m s⁻¹ ≤ M ∧ len s ≤ M ∧ len s⁻¹ ≤ M := by
    obtain ⟨M₁, h1⟩ := (hSfin.image fun s => m s⁻¹).bddAbove
    obtain ⟨M₂, h2⟩ := (hSfin.image len).bddAbove
    obtain ⟨M₃, h3⟩ := (hSfin.image fun s => len s⁻¹).bddAbove
    refine ⟨M₁ + M₂ + M₃, fun s hs => ⟨?_, ?_, ?_⟩⟩
    · have h : m s⁻¹ ≤ M₁ := h1 (Set.mem_image_of_mem _ hs)
      omega
    · have h : len s ≤ M₂ := h2 (Set.mem_image_of_mem _ hs)
      omega
    · have h : len s⁻¹ ≤ M₃ := h3 (Set.mem_image_of_mem _ hs)
      omega
  obtain ⟨D⟩ := hD B hBfin (2 * M + 2)
  -- the new elements
  choose z hz using fun i => hπ (D.z i)
  let N : Finset G := Finset.univ.image z
  have hN : N.card ≤ Nat.card π.ker := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
  let T : Finset G := F ∪ N
  have hFT : ∀ t ∈ F, t ∈ T := fun t ht => Finset.mem_union_left _ ht
  have hzT : ∀ i, z i ∈ T := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hT : ∀ t ∈ T, t ∈ F ∨ ∃ i, t = z i := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact Or.inl h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨i, hi.symm⟩
  have hT' : ∀ t ∈ T, π t ∈ S ∨ ∃ i, π t = D.z i := by
    intro t ht
    rcases hT t ht with h | ⟨i, rfl⟩
    · exact Or.inl ⟨t, Finset.mem_coe.2 h, rfl⟩
    · exact Or.inr ⟨i, hz i⟩
  have hzS : ∀ i, D.z i ∉ S := fun i hi =>
    z_ne hB (lt_of_le_of_lt (hM _ hi).2.1 (by omega)) (lt_of_le_of_lt (hM _ hi).2.2 (by omega)) i rfl
  -- `z i` is the only element of `T` over `D.z i`
  have hzu : ∀ t ∈ T, ∀ i, π t = D.z i → t = z i := by
    intro t ht i hi
    rcases hT t ht with h | ⟨j, rfl⟩
    · exact (hzS i (hi ▸ ⟨t, Finset.mem_coe.2 h, rfl⟩)).elim
    · rw [hz j] at hi
      rw [z_injective hB hi]
  -- the height
  let h : Q → ℕ := fun y => len y⁻¹ + if ∃ i, IsBad D y i then 0 else M + 1
  have hle : ∀ y, len y⁻¹ ≤ h y := fun y => Nat.le_add_right _ _
  have hle' : ∀ y, h y ≤ len y⁻¹ + (M + 1) := by
    intro y
    show len y⁻¹ + (if ∃ i, IsBad D y i then 0 else M + 1) ≤ len y⁻¹ + (M + 1)
    split
    · omega
    · exact le_rfl
  have hold : ∀ γ, ∀ s ∈ S, len γ⁻¹ ≤ len (γ * s)⁻¹ + M := by
    intro γ s hs
    have h1 := hm s⁻¹ γ⁻¹
    rw [← mul_inv_rev] at h1
    have h2 := (hM s hs).1
    omega
  refine ⟨T, fun t ht => hFT t ht, (Finset.card_union_le F N).trans (Nat.add_le_add_left hN _),
    isTile_of_fibres π h (fun y c => ∃ ρ, IsCentre D y (π c) ρ) ?_ ?_ ?_⟩
  · -- the translates that cover a set `U` of elements over `y`
    intro y U hU
    -- a set `U` with an injective choice of positions
    have fill : ∀ (U : Set G) (p : U → Fin (Nat.card π.ker)), (∀ x ∈ U, π x = y) → Injective p →
        (∀ x, ¬ IsBad D y (p x)) → ∃ E : Set G, (∀ c ∈ E, ∃ i, IsCentre D y (π c) (D.z i)) ∧ Covers T π y U E := by
      intro U p hU hp hgood
      have hcen : ∀ x : U, IsCentre D y (π (x * (z (p x))⁻¹)) (D.z (p x)) := fun x =>
        Or.inl ⟨p x, hgood x, rfl, by rw [map_mul, map_inv, hz, hU x x.2]⟩
      -- over `y` there is only the element itself
      have hover : ∀ x : U, ∀ t ∈ T, π (x * (z (p x))⁻¹ * t) = y → (x : G) * (z (p x))⁻¹ * t = x := by
        intro x t ht hπy
        have h1 : π t = D.z (p x) := by
          rw [map_mul, ← (hcen x).mul_eq] at hπy
          exact mul_left_cancel hπy
        rw [hzu t ht (p x) h1, inv_mul_cancel_right]
      refine ⟨Set.range fun x : U => (x : G) * (z (p x))⁻¹, ?_, ⟨?_, ?_, ?_⟩⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨p x, hcen x⟩
      · intro x hx
        exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, z (p ⟨x, hx⟩), hzT _, inv_mul_cancel_right _ _⟩
      · rintro _ ⟨x, rfl⟩ t ht hπy
        have h1 : (x : G) * (z (p x))⁻¹ * t = x := hover x t ht hπy
        show (x : G) * (z (p x))⁻¹ * t ∈ U
        rw [h1]
        exact x.2
      · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hne t ht t' ht' e
        have e' : (x : G) * (z (p x))⁻¹ * t = x' * (z (p x'))⁻¹ * t' := e
        have hxx : x ≠ x' := fun h' => hne (by rw [h'])
        by_cases hπy : π (x * (z (p x))⁻¹ * t) = y
        · have h1 := hover x t ht hπy
          have h2 := hover x' t' ht' (by rw [← e']; exact hπy)
          exact hxx (Subtype.ext (h1.symm.trans (e'.trans h2)))
        · have h1 : π t ≠ D.z (p x) := fun h' => hπy (by rw [map_mul, h', (hcen x).mul_eq])
          have h2 : π t' ≠ D.z (p x') := fun h' => hπy (by rw [e', map_mul, h', (hcen x').mul_eq])
          have h3 := centre_unique hB hS h1S (hcen x) (hcen x') (hT' t ht) (hT' t' ht') h1 h2 (by
            rw [← map_mul, ← map_mul, e'])
          have h4 : D.z (p x) = D.z (p x') := by
            have h5 := (hcen x).mul_eq.trans (hcen x').mul_eq.symm
            rw [h3] at h5
            exact mul_left_cancel h5
          exact hxx (hp (z_injective hB h4))
    -- the fibre has as many elements as the kernel
    obtain ⟨g, hg⟩ := hπ y
    let φ : π.ker → G := fun κ => g * κ
    have hφ : ∀ x, π x = y → ∃ κ, φ κ = x := by
      intro x hx
      refine ⟨⟨g⁻¹ * x, ?_⟩, mul_inv_cancel_left g x⟩
      show π (g⁻¹ * x) = 1
      rw [map_mul, map_inv, hg, hx, inv_mul_cancel]
    have hψ : ∀ V : Set G, (∀ x ∈ V, π x = y) → ∃ q : V → π.ker, Injective q ∧ ∀ x, φ (q x) = x := by
      intro V hV
      choose q hq using fun x : V => hφ x (hV x x.2)
      exact ⟨q, fun x x' hxx => Subtype.ext (by rw [← hq x, ← hq x', hxx]), hq⟩
    let eqv : π.ker ≃ Fin (Nat.card π.ker) := Finite.equivFin _
    -- fewer elements than the kernel has fit on the positions other than `i₀`
    have fit : ∀ (V : Set G), (∀ x ∈ V, π x = y) → ∀ x₀, π x₀ = y → x₀ ∉ V → ∀ i₀,
        ∃ p : V → Fin (Nat.card π.ker), Injective p ∧ ∀ x, p x ≠ i₀ := by
      intro V hV x₀ hx₀ hx₀V i₀
      obtain ⟨q, hq, hqφ⟩ := hψ V hV
      obtain ⟨κ₀, hκ₀⟩ := hφ x₀ hx₀
      refine ⟨fun x => Equiv.swap (eqv κ₀) i₀ (eqv (q x)), fun x x' hxx => ?_, fun x hx => ?_⟩
      · exact hq (eqv.injective ((Equiv.swap (eqv κ₀) i₀).injective hxx))
      · have h1 : Equiv.swap (eqv κ₀) i₀ (eqv (q x)) = Equiv.swap (eqv κ₀) i₀ (eqv κ₀) := by
          rw [Equiv.swap_apply_left]
          exact hx
        have h2 : q x = κ₀ := eqv.injective ((Equiv.swap (eqv κ₀) i₀).injective h1)
        have h3 : x₀ = x := by rw [← hκ₀, ← hqφ x, h2]
        exact hx₀V (h3 ▸ x.2)
    by_cases hy : ∃ i, IsBad D y i
    · obtain ⟨i₀, hi₀⟩ := hy
      have hgood : ∀ i, i ≠ i₀ → ¬ IsBad D y i := fun i hi hi' => hi (bad_unique hB hi' hi₀)
      by_cases hall : ∀ x, π x = y → x ∈ U
      · -- nothing over `y` is covered: first the translate `g * T`
        let V : Set G := {x | x ∈ U ∧ ∀ t ∈ T, g * t ≠ x}
        have hgV : g ∉ V := fun h' => h'.2 1 (hFT 1 hF) (mul_one g)
        obtain ⟨p, hp, hpi⟩ := fit V (fun x hx => hU x hx.1) g hg hgV i₀
        obtain ⟨E, hE, hEc⟩ := fill V p (fun x hx => hU x hx.1) hp fun x => hgood _ (hpi x)
        have hgcen : IsCentre D y (π g) 1 := Or.inr ⟨⟨i₀, hi₀⟩, rfl, hg⟩
        -- it is disjoint from the others
        have hdis : ∀ c ∈ E, ∀ t ∈ T, ∀ t' ∈ T, g * t ≠ c * t' := by
          intro c hcE t ht t' ht' e
          obtain ⟨i, hi⟩ := hE c hcE
          by_cases hπy : π (c * t') = y
          · exact (hEc.only c hcE t' ht' hπy).2 t ht e
          · have h1 : π t ≠ 1 := fun h' => hπy (by rw [← e, map_mul, h', mul_one, hg])
            have h2 : π t' ≠ D.z i := fun h' => hπy (by rw [map_mul, h', hi.mul_eq])
            have h3 := centre_unique hB hS h1S hgcen hi (hT' t ht) (hT' t' ht') h1 h2 (by
              rw [← map_mul, ← map_mul, e])
            have h5 := hgcen.mul_eq.trans hi.mul_eq.symm
            rw [h3] at h5
            exact hzS i (mul_left_cancel h5 ▸ h1S)
        refine ⟨insert g E, ?_, ⟨?_, ?_, ?_⟩⟩
        · intro c hcE
          rcases hcE with rfl | hcE
          · exact ⟨1, hgcen⟩
          · obtain ⟨i, hi⟩ := hE c hcE
            exact ⟨D.z i, hi⟩
        · intro x hx
          by_cases hxg : ∃ t ∈ T, g * t = x
          · exact ⟨g, Set.mem_insert _ _, hxg⟩
          · obtain ⟨c, hcE, h1⟩ := hEc.cover x ⟨hx, fun t ht e => hxg ⟨t, ht, e⟩⟩
            exact ⟨c, Set.mem_insert_of_mem _ hcE, h1⟩
        · intro c hcE t ht hπy
          rcases hcE with rfl | hcE
          · exact hall _ hπy
          · exact (hEc.only c hcE t ht hπy).1
        · intro c hcE c' hcE' hne t ht t' ht'
          rcases hcE with rfl | hcE
          · rcases hcE' with rfl | hcE'
            · exact absurd rfl hne
            · exact hdis c' hcE' t ht t' ht'
          · rcases hcE' with rfl | hcE'
            · exact (hdis c hcE t' ht' t ht).symm
            · exact hEc.disjoint c hcE c' hcE' hne t ht t' ht'
      · -- one element over `y` is already covered
        obtain ⟨x₀, hx₀, hx₀U⟩ : ∃ x₀, π x₀ = y ∧ x₀ ∉ U := by
          by_contra hcon
          exact hall fun x hx => by
            by_contra hxU
            exact hcon ⟨x, hx, hxU⟩
        obtain ⟨p, hp, hpi⟩ := fit U hU x₀ hx₀ hx₀U i₀
        obtain ⟨E, hE, hEc⟩ := fill U p hU hp fun x => hgood _ (hpi x)
        refine ⟨E, fun c hcE => ?_, hEc⟩
        obtain ⟨i, hi⟩ := hE c hcE
        exact ⟨D.z i, hi⟩
    · -- no position is bad
      obtain ⟨q, hq, -⟩ := hψ U hU
      obtain ⟨E, hE, hEc⟩ := fill U (fun x => eqv (q x)) hU (eqv.injective.comp hq) fun x hx => hy ⟨_, hx⟩
      refine ⟨E, fun c hcE => ?_, hEc⟩
      obtain ⟨i, hi⟩ := hE c hcE
      exact ⟨D.z i, hi⟩
  · -- the other elements of a translate are higher
    rintro y c ⟨ρ, hρ⟩ t ht hne
    have htρ : π t ≠ ρ := fun h' => hne (by rw [map_mul, h', hρ.mul_eq])
    rw [map_mul] at hne ⊢
    rcases hρ with ⟨i, hi, rfl, hγ⟩ | ⟨hbad, rfl, hγ⟩
    · -- the position of `y` is `z i`
      have hcen : IsCentre D y (π c) (D.z i) := Or.inl ⟨i, hi, rfl, hγ⟩
      have h1 : len y⁻¹ + (2 * M + 2) ≤ len (π c)⁻¹ := by
        rw [hγ, mul_inv_rev, inv_inv]
        exact (D.push i _ hi).2
      have h2 := hle' y
      have h3 := hle (π c * π t)
      rcases hT' t ht with hs | ⟨j, hj⟩
      · have h4 := hold (π c) (π t) hs
        omega
      · have h4 := (hcen.look_z hB (j := j) (by rw [← hj]; exact htρ)).2
        rw [← hj] at h4
        omega
    · -- the position of `y` is `1`
      have hcen : IsCentre D y (π c) 1 := Or.inr ⟨hbad, rfl, hγ⟩
      have h1 : h y = len y⁻¹ := by
        show len y⁻¹ + (if ∃ i, IsBad D y i then 0 else M + 1) = len y⁻¹
        rw [if_pos hbad, add_zero]
      rw [h1, ← hγ]
      rcases hT' t ht with hs | ⟨j, hj⟩
      · have hgood : ¬ ∃ i, IsBad D (π c * π t) i := by
          rintro ⟨i, hi⟩
          have h2 : (π c * π t)⁻¹ ∈ D.V i false := hi
          rw [mul_inv_rev] at h2
          have h3 : (π t)⁻¹ ∈ B := by
            have h4 := hS 1 h1S (π t) hs
            rwa [one_mul] at h4
          exact htρ (inv_eq_one.1 (eq_one_of_look h3 hcen.look_mem' ⟨i, false, h2⟩))
        have h2 : h (π c * π t) = len (π c * π t)⁻¹ + (M + 1) := by
          show len (π c * π t)⁻¹ + (if ∃ i, IsBad D (π c * π t) i then 0 else M + 1) = _
          rw [if_neg hgood]
        have h4 := hold (π c) (π t) hs
        omega
      · have h3 := hle (π c * π t)
        have h4 := (hcen.look_z hB (j := j) (by rw [← hj]; exact htρ)).2
        rw [← hj] at h4
        omega
  · -- translates over different elements of `Q`
    rintro y y' c c' ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ hyy t ht t' ht' e
    by_contra hcon
    have h1 : π (c * t) ≠ y := fun h' => hcon (Or.inl h')
    have h2 : π (c * t) ≠ y' := fun h' => hcon (Or.inr h')
    have htρ : π t ≠ ρ := fun h' => h1 (by rw [map_mul, h', hρ.mul_eq])
    have htρ' : π t' ≠ ρ' := fun h' => h2 (by rw [e, map_mul, h', hρ'.mul_eq])
    have h3 : π c = π c' := centre_unique hB hS h1S hρ hρ' (hT' t ht) (hT' t' ht') htρ htρ' (by
      rw [← map_mul, ← map_mul, e])
    -- the base point knows which position was chosen
    have h4 : ρ = ρ' := by
      rcases hρ.look_mem with ⟨i, hi, hi'⟩ | ⟨hi, i, hi'⟩
      · rcases hρ'.look_mem with ⟨j, hj, hj'⟩ | ⟨hj, j, hj'⟩
        · rw [← h3] at hj'
          rw [hi, hj, (D.eq_of_mem hB hi' hj').1]
        · rw [← h3] at hj'
          exact (Bool.false_ne_true (D.eq_of_mem hB hi' hj').2.symm).elim
      · rcases hρ'.look_mem with ⟨j, hj, hj'⟩ | ⟨hj, j, hj'⟩
        · rw [← h3] at hj'
          exact (Bool.false_ne_true (D.eq_of_mem hB hi' hj').2).elim
        · rw [hi, hj]
    exact hyy (by rw [← hρ.mul_eq, ← hρ'.mul_eq, h3, h4])

end GroupApproximation.Tiles

import GroupApproximation.RandomWalk.SpectralRadii.Gens
import GroupApproximation.RandomWalk.SpectralRadii.Greedy
import Mathlib

/-!
# An interval of spectral radii for a fixed number of generators

The walks `HI I` have the same weights for all `I`, so they have one common denominator, and the sets of
generators that belong to them can be chosen with the same number of elements. Hence the interval of
`exists_interval` is an interval of spectral radii of groups with a fixed number of generators, and this
number can be multiplied by any `j ≥ 1` (`exists_interval_mul`). Two consequences:

* for every number `k ≥ 465920` of generators the spectral radii contain an interval
  (`exists_interval_card`). To get from one number to a larger one, add some new commuting generators of
  order 2; this changes the radius as if the walk stood still now and then (`exists_finset_add`);
* every large real number is `|S| * ρ(G,S)`, the growth rate of the number of closed paths
  (`exists_card_mul_spectralRadius_eq`), because for large `j` the intervals for `j` and `j + 1`
  overlap.
-/

open Finset RatioLimit

namespace SpectralRadii

/-! ### Lists of generators -/

/-- The inverses of a symmetric set, as a permutation of the set. -/
theorem exists_perm_inv {G : Type*} [Group G] {S : Finset G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) :
    ∃ τ : Equiv.Perm S, ∀ x : S, ((τ x : S) : G) = (x : G)⁻¹ :=
  ⟨⟨fun x => ⟨(x : G)⁻¹, hinv _ x.2⟩, fun x => ⟨(x : G)⁻¹, hinv _ x.2⟩,
    fun _ => Subtype.ext (inv_inv _), fun _ => Subtype.ext (inv_inv _)⟩, fun _ => rfl⟩

/-- A finite symmetric set of generators is a symmetric list of generators. -/
theorem isSymmGen_coe {G : Type*} [Group G] {S : Finset G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : IsSymmGen fun x : S => (x : G) := by
  refine ⟨exists_perm_inv hinv, ?_⟩
  have h : Set.range (fun x : S => (x : G)) = (S : Set G) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [h, hgen]

/-- The names of the generators do not matter, only their number. -/
theorem mem_XRhoK {G ι : Type} [Group G] [Fintype ι] [Nonempty ι] {s : ι → G} (h : IsSymmGen s) :
    spectralRadius s ∈ XRhoK (Fintype.card ι) := by
  have hk : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨⟨τ, hτ⟩, hgen⟩ := h
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hτ' : ∃ τ' : Equiv.Perm (Fin (Fintype.card ι)), ∀ i, s (e (τ' i)) = (s (e i))⁻¹ := by
    refine ⟨(e.trans τ).trans e.symm, fun i => ?_⟩
    show s (e (e.symm (τ (e i)))) = _
    rw [e.apply_symm_apply, hτ]
  refine ⟨G, inferInstance, fun i => s (e i), ⟨hτ', ?_⟩, ?_⟩
  · have h2 : Set.range (fun i => s (e i)) = Set.range s := e.surjective.range_comp s
    rw [h2, hgen]
  · obtain ⟨q, -, hq⟩ := exists_isRad (uni s)
    have h2 : spectralRadius s = q := spectralRadius_eq (uni_symm ⟨τ, hτ⟩) (fun _ => rfl) hq
    rw [h2]
    refine spectralRadius_eq (uni_symm ⟨τ, hτ⟩) (fun n => ?_) hq
    rw [prob_eq_of_equiv (L := uni fun i => s (e i)) (K := uni s) e
      (fun _ => by
        show 1 / (Fintype.card ι : ℝ) = 1 / (Fintype.card (Fin (Fintype.card ι)) : ℝ)
        rw [Fintype.card_fin]) (fun _ => rfl) n]

/-! ### More generators -/

/-- There are `i` different elements of order 2 in a finite group. -/
theorem exists_involutions (i : ℕ) : ∃ t : Fin i → (Fin i → ℤˣ),
    Function.Injective t ∧ (∀ j, t j ≠ 1) ∧ ∀ j, t j = (t j)⁻¹ := by
  refine ⟨fun j l => if l = j then -1 else 1, fun j j' h => ?_, fun j h => ?_, fun j => ?_⟩
  · by_contra hne
    have h1 : (if j = j then (-1 : ℤˣ) else 1) = if j = j' then -1 else 1 := congrFun h j
    rw [if_pos rfl, if_neg hne] at h1
    exact absurd h1 (by decide)
  · have h1 : (if j = j then (-1 : ℤˣ) else 1) = 1 := congrFun h j
    rw [if_pos rfl] at h1
    exact absurd h1 (by decide)
  · exact funext fun l => (Int.units_inv_eq_self _).symm

/-- **More generators.** A symmetric set of `k` generators without `1`, with the spectral radius `r`,
can be enlarged by `i` new commuting generators of order 2. The spectral radius becomes the average
`(k * r + i) / (k + i)` of `r` and `1`. -/
theorem exists_finset_add {G : Type} [Group G] {S : Finset G} (hne : S.Nonempty) (h1 : (1 : G) ∉ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {i : ℕ} (hi : 0 < i) :
    ∃ (G' : Type) (_ : Group G') (S' : Finset G'),
      (1 : G') ∉ S' ∧ (∀ x ∈ S', x⁻¹ ∈ S') ∧ Subgroup.closure (S' : Set G') = ⊤ ∧
        S'.card = S.card + i ∧ spectralRadius (fun x : S' => (x : G')) =
          (S.card * spectralRadius (fun x : S => (x : G)) + i) / (S.card + i) := by
  have hne1 : Nonempty S := hne.to_subtype
  have hne2 : Nonempty (S ⊕ Fin i) := ⟨Sum.inl hne1.some⟩
  have hk0 : (0 : ℝ) < S.card := Nat.cast_pos.2 (card_pos.2 hne)
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have hki : (0 : ℝ) < S.card + i := add_pos hk0 hi0
  obtain ⟨τ, hτ⟩ := exists_perm_inv hinv
  obtain ⟨t, ht, ht1, ht2⟩ := exists_involutions i
  -- the longer list
  obtain ⟨x, hx⟩ : ∃ x : S ⊕ Fin i → G × (Fin i → ℤˣ),
      x = Sum.elim (fun s : S => ((s : G), 1)) fun j => (1, t j) := ⟨_, rfl⟩
  have hxi : Function.Injective x := by
    rw [hx]
    exact Function.Injective.sumElim (fun a b h => Subtype.ext (congrArg Prod.fst h))
      (fun a b h => ht (congrArg Prod.snd h)) fun a b h => ht1 b (congrArg Prod.snd h).symm
  have hx1 : ∀ y, x y ≠ 1 := by
    rw [hx]
    rintro (s | j) h
    · have h2 : (s : G) = 1 := congrArg Prod.fst h
      exact h1 (by rw [← h2]; exact s.2)
    · exact ht1 j (congrArg Prod.snd h)
  have hxτ : ∃ τ' : Equiv.Perm (S ⊕ Fin i), ∀ y, x (τ' y) = (x y)⁻¹ := by
    refine ⟨Equiv.sumCongr τ (Equiv.refl _), ?_⟩
    rw [hx]
    rintro (s | j)
    · exact Prod.ext (hτ s) inv_one.symm
    · exact Prod.ext inv_one.symm (ht2 j)
  -- its walk on the first coordinate is a lazy version of the old one
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = i / (S.card + i) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos hi0 hki
  have hp1 : 1 - p = S.card / (S.card + i) := by
    rw [hp, eq_div_iff hki.ne', sub_mul, div_mul_cancel₀ _ hki.ne']
    ring
  have hpl : p < 1 := by
    have h2 : 0 < 1 - p := by rw [hp1]; exact div_pos hk0 hki
    linarith
  have hT : ∀ f y, ((uni x).map (MonoidHom.fst G (Fin i → ℤˣ))).T f y =
      (slow (uni fun s : S => (s : G)) p hp0 hpl).T f y := by
    intro f y
    have e1 : ((uni x).map (MonoidHom.fst G (Fin i → ℤˣ))).T f y =
        ∑ s : S, 1 / (Fintype.card (S ⊕ Fin i) : ℝ) * f ((s : G)⁻¹ * y) +
          ∑ _j : Fin i, 1 / (Fintype.card (S ⊕ Fin i) : ℝ) * f ((1 : G)⁻¹ * y) := by
      rw [hx]
      exact Fintype.sum_sum_type fun z : S ⊕ Fin i => 1 / (Fintype.card (S ⊕ Fin i) : ℝ) *
        f ((Sum.elim (fun s : S => ((s : G), (1 : Fin i → ℤˣ))) (fun j => (1, t j)) z).1⁻¹ * y)
    have e2 : (uni fun s : S => (s : G)).T f y =
        ∑ s : S, 1 / (Fintype.card S : ℝ) * f ((s : G)⁻¹ * y) := rfl
    have e3 : (slow (uni fun s : S => (s : G)) p hp0 hpl).T f y =
        p * f y + (1 - p) * (uni fun s : S => (s : G)).T f y :=
      congrFun (slow_T hp0 hpl (uni fun s : S => (s : G)) f) y
    rw [e3, e2, e1, hp1, hp]
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, inv_one, one_mul, Nat.cast_add]
    linear_combination (-(1 / ((S.card : ℝ) + i) * ∑ s : S, f ((s : G)⁻¹ * y))) *
      mul_one_div_cancel hk0.ne'
  obtain ⟨q, -, hq⟩ := exists_isRad (uni fun s : S => (s : G))
  have h2 : spectralRadius (fun s : S => (s : G)) = q :=
    spectralRadius_eq (uni_symm ⟨τ, hτ⟩) (fun _ => rfl) hq
  have h3 : IsRad (uni x) ((1 - p) * q + p) :=
    isRad_of_fst (slow_symm hp0 hpl (uni_symm ⟨τ, hτ⟩)) (uni_symm hxτ)
      (fun n => congrFun (prob_eq_of_T hT n) 1) (slow_isRad hp0 hpl (uni_symm ⟨τ, hτ⟩) hq)
  obtain ⟨G', hG', S', h4, h5, h6, h7, h8⟩ := exists_finset_of_injective hxi hx1 hxτ h3
  refine ⟨G', hG', S', h4, h5, h6, ?_, ?_⟩
  · rw [h7, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  · rw [h8, h2, hp1, hp, div_mul_eq_mul_div, ← add_div]

/-! ### The interval -/

/-- The weights of all walks `HI I` have one common denominator. -/
theorem HI_weights (I : Set ℕ) : ∃ m : (HI I).ι → ℕ, ∀ s, (HI I).w s = m s / ((232960 : ℕ) : ℝ) := by
  have h : ∀ s : (HI I).ι, ∃ m : ℕ, (HI I).w s = m / ((232960 : ℕ) : ℝ) := by
    rintro ⟨i, s⟩
    cases i with
    | false =>
      refine ⟨14, ?_⟩
      show (1 / 256 : ℝ) * (1 / 65) = _
      norm_num
    | true =>
      refine ⟨5525, ?_⟩
      show (255 / 256 : ℝ) * (1 / 2 * (1 / 21)) = _
      norm_num
  choose m hm using h
  exact ⟨m, hm⟩

/-- There are `a < b` such that for every `j ≥ 1` each number between `a` and `b` is the spectral radius
of a group with a symmetric set of exactly `465920 * j` generators. -/
theorem exists_interval_mul : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < 1 ∧
    ∀ j : ℕ, 0 < j → ∀ r, a < r → r < b → ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        S.card = 465920 * j ∧ spectralRadius (fun x : S => (x : G)) = r := by
  obtain ⟨a, b, ha, hab, hb, hI⟩ := exists_interval
  refine ⟨a, b, ha, hab, hb, fun j hj r h1 h2 => ?_⟩
  obtain ⟨I, hr⟩ := hI r h1 h2
  obtain ⟨m, hm⟩ := HI_weights I
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj.ne'
  have hm' : ∀ s, (HI I).w s = ((m s * j : ℕ) : ℝ) / ((232960 * j : ℕ) : ℝ) := fun s => by
    rw [hm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hj0]
  obtain ⟨G, hG, S, h3, h4, h5, h6, h7⟩ :=
    exists_finset_card (m := fun s => m s * j) (HI_symm I) (Nat.mul_pos (by norm_num) hj) hm' hr
  exact ⟨G, hG, S, h3, h4, h5, by omega, h7⟩

/-- **An interval of spectral radii for every large number of generators.** For every `k ≥ 465920` there
are `a < b` such that each number between `a` and `b` is the spectral radius of a group with a finite
symmetric set `S` of exactly `k` generators, without `1`. -/
theorem exists_interval_card : ∀ k : ℕ, 465920 ≤ k → ∃ a b : ℝ, a < b ∧
    ∀ r, a < r → r < b → ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        S.card = k ∧ spectralRadius (fun x : S => (x : G)) = r := by
  intro k hk
  obtain ⟨a, b, -, hab, -, h⟩ := exists_interval_mul
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨a, b, hab, fun r h1 h2 => ?_⟩
    obtain ⟨G, hG, S, k1, k2, k3, k4, k5⟩ := h 1 one_pos r h1 h2
    exact ⟨G, hG, S, k1, k2, k3, by omega, k5⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((465920 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact Nat.cast_pos.2 (by norm_num)
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have hKi : 0 < K + i := add_pos hK0 hi0
  refine ⟨(K * a + i) / (K + i), (K * b + i) / (K + i), ?_, fun y h2 h3 => ?_⟩
  · rw [div_lt_div_iff_of_pos_right hKi]
    linarith [mul_lt_mul_of_pos_left hab hK0]
  · rw [div_lt_iff₀ hKi] at h2
    rw [lt_div_iff₀ hKi] at h3
    have h4 : a < (y * (K + i) - i) / K := by
      rw [lt_div_iff₀ hK0]
      linarith
    have h5 : (y * (K + i) - i) / K < b := by
      rw [div_lt_iff₀ hK0]
      linarith
    obtain ⟨G, _, S, h6, h7, -, h8, h9⟩ := h 1 one_pos _ h4 h5
    rw [mul_one] at h8
    have hne : S.Nonempty := by
      rw [← card_pos, h8]
      norm_num
    obtain ⟨G', hG', S', k1, k2, k3, k4, k5⟩ := exists_finset_add hne h6 h7 hi
    refine ⟨G', hG', S', k1, k2, k3, by rw [k4, h8], ?_⟩
    rw [k5, h9, h8, ← hK, mul_div_cancel₀ _ hK0.ne', sub_add_cancel, mul_div_cancel_right₀ _ hKi.ne']

/-- **Every large real number is a growth rate of closed paths**, that is, `|S| * ρ(G,S)` for a group `G`
with a finite symmetric set `S` of generators, without `1`. -/
theorem exists_card_mul_spectralRadius_eq :
    ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        (S.card : ℝ) * spectralRadius (fun x : S => (x : G)) = y := by
  obtain ⟨a, b, ha, hab, -, h⟩ := exists_interval_mul
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((465920 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Nat.cast_pos.2 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  have hac : 0 < c - a := by linarith
  have hcb : c < b := by linarith
  have hc0 : 0 < c := by linarith
  have hMc : 0 < M * c := mul_pos hM0 hc0
  refine ⟨(c / (c - a) + 1) * (M * c), fun y hy => ?_⟩
  -- the number `j` is the least one with `y ≤ j * M * c`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = y / (M * c) := ⟨_, rfl⟩
  have hyt : y = t * (M * c) := by rw [ht, div_mul_cancel₀ _ hMc.ne']
  have ht1 : c / (c - a) + 1 ≤ t := by rw [ht, le_div_iff₀ hMc]; exact hy
  have ht2 : c < (c - a) * t := by
    have h1 := mul_le_mul_of_nonneg_left ht1 hac.le
    rw [mul_add, mul_div_cancel₀ _ hac.ne'] at h1
    linarith
  have ht0 : 0 < t := by
    have h1 : 0 < c / (c - a) := div_pos hc0 hac
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈t⌉₊ := ⟨_, rfl⟩
  have hj1 : t ≤ j := by rw [hj]; exact Nat.le_ceil t
  have hj2 : (j : ℝ) < t + 1 := by rw [hj]; exact Nat.ceil_lt_add_one ht0.le
  have hj0 : (0 : ℝ) < j := ht0.trans_le hj1
  have hMj : 0 < M * j := mul_pos hM0 hj0
  have h1 : a < y / (M * j) := by
    rw [lt_div_iff₀ hMj, hyt]
    have h2 : a * j ≤ a * (t + 1) := mul_le_mul_of_nonneg_left hj2.le ha
    have h3 : a * j < c * t := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 hM0
    linarith
  have h2 : y / (M * j) < b := by
    rw [div_lt_iff₀ hMj, hyt]
    have h3 := mul_le_mul_of_nonneg_right hj1 hMc.le
    have h4 := mul_lt_mul_of_pos_right hcb hMj
    linarith
  obtain ⟨G, hG, S, h3, h4, h5, h6, h7⟩ := h j (Nat.cast_pos.1 hj0) _ h1 h2
  refine ⟨G, hG, S, h3, h4, h5, ?_⟩
  have h8 : ((465920 * j : ℕ) : ℝ) = M * j := by rw [hM, Nat.cast_mul]
  rw [h7, h6, h8, mul_div_cancel₀ _ hMj.ne']

end SpectralRadii

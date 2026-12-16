import GroupApproximation.KassabovPak.Basic

/-!
# The free group of rank two, and the product of two copies

* `norm_letter_mul_one`, `norm_letter_mul_cons`: one letter in front makes a reduced word
  longer by one, except for exactly one letter, which makes it shorter by one.
* `not_isAmenable_F2`: the free group of rank two is not amenable.
* `kernel`: the second factor of the product of two free groups, as the kernel of the first
  projection. It is finitely generated and not amenable.
-/

namespace KassabovPak

/-- The free group of rank two. -/
abbrev F2 : Type := FreeGroup (Fin 2)

/-- The four letters: a generator, and a sign (`true` for the generator, `false` for its
inverse). -/
abbrev Letter : Type := Fin 2 × Bool

/-- A letter as an element of the free group. -/
def letter (x : Letter) : F2 := FreeGroup.mk [x]

/-- The inverse letter. -/
def opp (x : Letter) : Letter := (x.1, !x.2)

theorem opp_opp (x : Letter) : opp (opp x) = x := by
  simp [opp]

theorem card_letter : Fintype.card Letter = 4 := by
  simp [Letter]

theorem letter_opp (x : Letter) : letter (opp x) = (letter x)⁻¹ :=
  (FreeGroup.inv_mk : (FreeGroup.mk [x])⁻¹ = _).symm

/-! ### One letter in front of a reduced word -/

theorem toWord_letter (x : Letter) : FreeGroup.toWord (letter x) = [x] :=
  FreeGroup.toWord_mk.trans (FreeGroup.reduce_singleton x)

theorem letter_injective : Function.Injective letter := by
  intro x y h
  have h' : [x] = [y] := by rw [← toWord_letter, h, toWord_letter]
  exact (List.cons.inj h').1

theorem letter_ne_one (x : Letter) : letter x ≠ 1 := by
  intro e
  have h := toWord_letter x
  rw [e, FreeGroup.toWord_one] at h
  exact List.cons_ne_nil _ _ h.symm

theorem toWord_letter_mul (x : Letter) (g : F2) :
    FreeGroup.toWord (letter x * g) = FreeGroup.reduce (x :: FreeGroup.toWord g) := by
  have h := FreeGroup.toWord_mul (letter x) g
  rw [toWord_letter] at h
  exact h

theorem toWord_letter_mul_cons {g : F2} {y : Letter} {l : List Letter}
    (h : FreeGroup.toWord g = y :: l) (x : Letter) :
    FreeGroup.toWord (letter x * g) = if x = opp y then l else x :: y :: l := by
  have hr : FreeGroup.reduce (y :: l) = y :: l := by
    rw [← h]
    exact FreeGroup.reduce_toWord g
  have hc : (x.1 = y.1 ∧ x.2 = !y.2) ↔ x = opp y :=
    ⟨fun e => Prod.ext e.1 e.2, fun e => by subst e; exact ⟨rfl, rfl⟩⟩
  rw [toWord_letter_mul, h, FreeGroup.reduce.cons, hr]
  show (if x.1 = y.1 ∧ x.2 = !y.2 then l else x :: y :: l) = _
  exact if_congr hc rfl rfl

theorem norm_letter_mul_one (x : Letter) : FreeGroup.norm (letter x * 1) = 1 := by
  rw [mul_one]
  exact congrArg List.length (toWord_letter x)

theorem norm_letter_mul_cons {g : F2} {y : Letter} {l : List Letter}
    (h : FreeGroup.toWord g = y :: l) (x : Letter) :
    FreeGroup.norm (letter x * g) = if x = opp y then l.length else l.length + 2 := by
  have h' : FreeGroup.norm (letter x * g) = (if x = opp y then l else x :: y :: l).length :=
    congrArg List.length (toWord_letter_mul_cons h x)
  rw [h']
  split_ifs
  · rfl
  · rfl

theorem exists_cons {g : F2} (hg : g ≠ 1) :
    ∃ (y : Letter) (l : List Letter),
      FreeGroup.toWord g = y :: l ∧ FreeGroup.norm g = l.length + 1 := by
  obtain ⟨y, l, h⟩ :=
    List.exists_cons_of_ne_nil fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
  exact ⟨y, l, h, congrArg List.length h⟩

/-- The sum of a function of the length over the four neighbours of `1`. -/
theorem sum_letter_mul_one (φ : ℕ → ℝ) :
    ∑ x : Letter, φ (FreeGroup.norm (letter x * 1)) = 4 * φ 1 := by
  have h : ∀ x : Letter, φ (FreeGroup.norm (letter x * 1)) = φ 1 :=
    fun x => congrArg φ (norm_letter_mul_one x)
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, card_letter,
    nsmul_eq_mul]
  norm_num

/-- The sum of a function of the length over the four neighbours of an element of length
`n + 1`: three of them are longer, one is shorter. -/
theorem sum_letter_mul (φ : ℕ → ℝ) {g : F2} {n : ℕ} (h : FreeGroup.norm g = n + 1) :
    ∑ x : Letter, φ (FreeGroup.norm (letter x * g)) = 3 * φ (n + 2) + φ n := by
  have hg : g ≠ 1 := by
    intro e
    rw [e, FreeGroup.norm_one] at h
    omega
  obtain ⟨y, l, h1, h2⟩ := exists_cons hg
  have hl : l.length = n := by omega
  have h3 : ∀ x : Letter, φ (FreeGroup.norm (letter x * g)) =
      φ (n + 2) + if x = opp y then φ n - φ (n + 2) else 0 := by
    intro x
    rw [norm_letter_mul_cons h1, hl]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_letter, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    nsmul_eq_mul]
  push_cast
  ring

/-! ### One letter behind a word: exactly one letter makes it shorter -/

theorem norm_mul_letter (g : F2) (x : Letter) :
    FreeGroup.norm (g * letter x) = FreeGroup.norm (letter (opp x) * g⁻¹) := by
  have h : letter (opp x) * g⁻¹ = (g * letter x)⁻¹ := by rw [mul_inv_rev, letter_opp]
  rw [h, FreeGroup.norm_inv_eq]

theorem eq_opp_of_norm_lt {g : F2} {y : Letter} {l : List Letter}
    (hg : FreeGroup.toWord g = y :: l) {x : Letter}
    (h : FreeGroup.norm (letter x * g) < FreeGroup.norm g) : x = opp y := by
  by_contra hne
  have h1 : FreeGroup.norm g = l.length + 1 := congrArg List.length hg
  rw [norm_letter_mul_cons hg, if_neg hne] at h
  omega

theorem shorter_unique {g : F2} {x x' : Letter}
    (h : FreeGroup.norm (g * letter x) < FreeGroup.norm g)
    (h' : FreeGroup.norm (g * letter x') < FreeGroup.norm g) : x = x' := by
  have hi : FreeGroup.norm g⁻¹ = FreeGroup.norm g := FreeGroup.norm_inv_eq
  rw [norm_mul_letter, ← hi] at h h'
  have hk : g⁻¹ ≠ 1 := by
    intro hk
    rw [hk, FreeGroup.norm_one] at h
    exact Nat.not_lt_zero _ h
  obtain ⟨y, l, hy, -⟩ := exists_cons hk
  have e := congrArg opp ((eq_opp_of_norm_lt hy h).trans (eq_opp_of_norm_lt hy h').symm)
  rwa [opp_opp, opp_opp] at e

theorem norm_mul_letter_ne (g : F2) (x : Letter) :
    FreeGroup.norm (g * letter x) ≠ FreeGroup.norm g := by
  have hi : FreeGroup.norm g⁻¹ = FreeGroup.norm g := FreeGroup.norm_inv_eq
  rw [norm_mul_letter, ← hi]
  by_cases hk : g⁻¹ = 1
  · rw [hk, norm_letter_mul_one, FreeGroup.norm_one]
    exact one_ne_zero
  · obtain ⟨y, l, hy, h2⟩ := exists_cons hk
    rw [norm_letter_mul_cons hy, h2]
    split_ifs <;> omega

/-! ### The free group is not amenable -/

/-- The elements whose reduced word starts with the letter `x`. -/
def startsWith (x : Letter) : Set F2 := {g | (FreeGroup.toWord g).head? = some x}

/-- Elements that start with `i`, and `i` times the elements that start with `i⁻¹`: together
this is everything. -/
theorem univ_subset_startsWith (i : Fin 2) :
    (Set.univ : Set F2) ⊆
      startsWith (i, true) ∪ (fun g => letter (i, true) * g) '' startsWith (i, false) := by
  intro g _
  by_cases h : g ∈ startsWith (i, true)
  · exact Or.inl h
  refine Or.inr ⟨letter (i, false) * g, ?_, ?_⟩
  · show (FreeGroup.toWord (letter (i, false) * g)).head? = some (i, false)
    by_cases hg : g = 1
    · rw [hg, mul_one]
      exact congrArg List.head? (toWord_letter (i, false))
    · obtain ⟨y, l, hy, -⟩ := exists_cons hg
      have hne : (i, false) ≠ opp y := by
        intro e
        have e' : y = (i, true) := by
          have e2 := congrArg opp e
          rw [opp_opp] at e2
          exact e2.symm
        exact h ((congrArg List.head? hy).trans (congrArg some e'))
      exact congrArg List.head? ((toWord_letter_mul_cons hy (i, false)).trans (if_neg hne))
  · have e : letter (i, false) = (letter (i, true))⁻¹ := letter_opp (i, true)
    show letter (i, true) * (letter (i, false) * g) = g
    rw [e, mul_inv_cancel_left]

theorem not_isAmenable_F2 : ¬ IsAmenable F2 := by
  rintro ⟨m, h0, h1, hadd, hinv⟩
  have mono : ∀ A B : Set F2, A ⊆ B → m A ≤ m B := by
    intro A B h
    have e := hadd A (B \ A) disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel h] at e
    have := h0 (B \ A)
    linarith
  have sub : ∀ A B : Set F2, m (A ∪ B) ≤ m A + m B := by
    intro A B
    have e := hadd A (B \ A) disjoint_sdiff_self_right
    rw [Set.union_sdiff_self] at e
    have := mono (B \ A) B fun _ hx => hx.1
    linarith
  have one : ∀ i : Fin 2, 1 ≤ m (startsWith (i, true)) + m (startsWith (i, false)) := by
    intro i
    have e1 := mono _ _ (univ_subset_startsWith i)
    have e2 := sub (startsWith (i, true))
      ((fun g => letter (i, true) * g) '' startsWith (i, false))
    rw [hinv] at e2
    linarith
  have disj : ∀ x y : Letter, x ≠ y → Disjoint (startsWith x) (startsWith y) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun g hx hy => hxy ?_
    have hx' : (FreeGroup.toWord g).head? = some x := hx
    have hy' : (FreeGroup.toWord g).head? = some y := hy
    exact Option.some.inj (hx'.symm.trans hy')
  have e1 := hadd _ _ (disj (0, true) (0, false) (by decide))
  have e2 := hadd _ _ (disj (1, true) (1, false) (by decide))
  have e3 := hadd (startsWith (0, true) ∪ startsWith (0, false))
    (startsWith (1, true) ∪ startsWith (1, false))
    (Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr
        ⟨disj _ _ (by decide), disj _ _ (by decide)⟩,
      Set.disjoint_union_right.mpr
        ⟨disj _ _ (by decide), disj _ _ (by decide)⟩⟩)
  have e4 := mono _ _ (Set.subset_univ (startsWith (0, true) ∪ startsWith (0, false) ∪
    (startsWith (1, true) ∪ startsWith (1, false))))
  have e5 := one 0
  have e6 := one 1
  linarith

/-- A quotient of an amenable group is amenable. -/
theorem IsAmenable.of_surjective {G H : Type*} [Group G] [Group H] (hG : IsAmenable G)
    (f : G →* H) (hf : Function.Surjective f) : IsAmenable H := by
  obtain ⟨m, h0, h1, hadd, hinv⟩ := hG
  refine ⟨fun A => m (f ⁻¹' A), fun A => h0 _, h1,
    fun A B hAB => hadd _ _ (hAB.preimage f), fun h A => ?_⟩
  obtain ⟨g, rfl⟩ := hf h
  have e : f ⁻¹' ((fun x => f g * x) '' A) = (fun x => g * x) '' (f ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨a, ha, hx⟩
      have hx' : f g * a = f x := hx
      refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
      show f (g⁻¹ * x) ∈ A
      rw [map_mul, map_inv, ← hx', inv_mul_cancel_left]
      exact ha
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, hy, (map_mul f g y).symm⟩
  show m (f ⁻¹' ((fun x => f g * x) '' A)) = m (f ⁻¹' A)
  rw [e, hinv]

/-! ### The product of two free groups, and its second factor -/

/-- The product of two free groups of rank two. -/
abbrev G2 : Type := F2 × F2

/-- The normal subgroup `1 × F₂`: the kernel of the projection to the first factor. -/
abbrev kernel : Subgroup G2 := (MonoidHom.fst F2 F2).ker

theorem kernel_fg : kernel.FG := by
  refine (Subgroup.fg_iff kernel).mpr
    ⟨MonoidHom.inr F2 F2 '' Set.range FreeGroup.of, ?_, (Set.finite_range _).image _⟩
  rw [← MonoidHom.map_closure, FreeGroup.closure_range_of]
  ext ⟨q, n⟩
  constructor
  · intro h
    obtain ⟨y, -, hy⟩ := Subgroup.mem_map.mp h
    exact MonoidHom.mem_ker.mpr (congrArg Prod.fst hy).symm
  · intro h
    have hq : q = 1 := MonoidHom.mem_ker.mp h
    exact Subgroup.mem_map.mpr ⟨n, Subgroup.mem_top n, Prod.ext hq.symm rfl⟩

theorem kernel_not_isAmenable : ¬ IsAmenable kernel := fun h =>
  not_isAmenable_F2 (h.of_surjective ((MonoidHom.snd F2 F2).comp kernel.subtype)
    fun y => ⟨⟨(1, y), MonoidHom.mem_ker.mpr rfl⟩, rfl⟩)

/-- A subgroup of the product that contains the letters of both factors is everything. -/
theorem eq_top_of_letters {K : Subgroup G2} (h1 : ∀ x, (letter x, (1 : F2)) ∈ K)
    (h2 : ∀ x, ((1 : F2), letter x) ∈ K) : K = ⊤ := by
  have e1 : K.comap (MonoidHom.inl F2 F2) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h1 (i, true)
  have e2 : K.comap (MonoidHom.inr F2 F2) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h2 (i, true)
  rw [eq_top_iff]
  rintro ⟨q, n⟩ -
  have a : (q, (1 : F2)) ∈ K := by
    have h : q ∈ K.comap (MonoidHom.inl F2 F2) := by
      rw [e1]
      exact Subgroup.mem_top q
    exact h
  have b : ((1 : F2), n) ∈ K := by
    have h : n ∈ K.comap (MonoidHom.inr F2 F2) := by
      rw [e2]
      exact Subgroup.mem_top n
    exact h
  have h := K.mul_mem a b
  rwa [Prod.mk_mul_mk, mul_one, one_mul] at h

/-! ### Generating sets in which every generator moves the first coordinate by one letter

Both examples have this form: the generators are listed by a letter `x` and an index `m`, and
the first coordinate of the generator `(x, m)` is the letter `x`. -/

section Rider

variable {μ : Type} (s : Letter × μ → G2)

/-- The image of the generator `(x, m)` in the quotient; it does not depend on `m`. -/
def quotientLetter (x : Letter) : G2 ⧸ kernel := ((letter x, (1 : F2)) : G2)

variable {s}

theorem proj_eq_quotientLetter (hs : ∀ p, (s p).1 = letter p.1) (p : Letter × μ) :
    proj kernel s p = quotientLetter p.1 := by
  refine QuotientGroup.eq.mpr (MonoidHom.mem_ker.mpr ?_)
  show (s p).1⁻¹ * letter p.1 = 1
  rw [hs, inv_mul_cancel]

/-- The projection to the first factor, as a map on the quotient. -/
def toF2 : G2 ⧸ kernel →* F2 := QuotientGroup.kerLift (MonoidHom.fst F2 F2)

theorem toF2_quotientLetter (x : Letter) : toF2 (quotientLetter x) = letter x := rfl

theorem quotientLetter_injective : Function.Injective quotientLetter := fun x y h =>
  letter_injective (by rw [← toF2_quotientLetter, h, toF2_quotientLetter])

end Rider

end KassabovPak

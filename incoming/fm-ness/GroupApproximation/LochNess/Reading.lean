import GroupApproximation.LochNess.ProjectionStrong

/-!
# Reading words in a strong projection system

LEMMAS about abstract groups, for the finite quotients of the mapping class group of the Loch Ness
monster surface. Nothing here is about surfaces.

`ProjectionParity.lean` counts, modulo two, the elements `w` with `d w x y = l`. Here we multiply.
The elements `w` that are far out between `x` and `y` are linearly ordered on the way from `x` to
`y` (`Arrow`). Let `Λ` be a set of levels, and let every such `w` have a label `f w x y` in a group
`Q`. The word `word Λ f x y` is the product of all labels `f w x y` with `d w x y` in `Λ`, in this
order. The labels have to be compatible with the projections (`ProjSystem.Labels`): the label on the
way back is the inverse, and the label does not change if `y` is replaced by an element that `w`
sees alike.

* `word_triangle`: `word x z = word x y * word y z` as long as `Λ` avoids at most 9 exceptional
  levels (`exists_exceptional_set`). The elements between `x` and `y` are first those that see `y`
  and `z` alike and then those that see `x` and `z` alike. The second part comes back in reverse
  order and with inverse labels on the way from `y` to `z`, and there it cancels.
* `word_symm`: the word from `y` to `x` is the inverse of the word from `x` to `y`. The proof below
  does not use this.
* `exists_hom_of_words`: a limit over many sets of levels is a homomorphism to the finite group `Q`.
* `exists_hom_of_twists`: so a finite group `Q` is a quotient, in the situation of
  `exists_index_two_of_twists`, if there are labels for a set of generators of `Q`.

There are two sources of labels for a generator `q`. If `q * q = 1`, then the label can be `q`
everywhere (`WeakSystem.labels_of_sq`). If the distances have a direction that the group keeps
(`WeakSystem.Sign`), then the label is `q` in one direction and `q⁻¹` in the other one
(`WeakSystem.Sign.labels`), and there is no condition on `q`.
-/

namespace GroupApproximation.LochNess.Twist

/-! ### Lists -/

section Lists

variable {α : Type*} {R : α → α → Prop}

/-- A finite set with a total and transitive relation can be written as an ordered list. -/
theorem exists_ordered_list {S : Set α} (hS : S.Finite)
    (tot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b ∨ R b a)
    (tr : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, R a b → R b c → R a c) :
    ∃ L : List α, (∀ a, a ∈ L ↔ a ∈ S) ∧ L.Pairwise R := by
  classical
  have key : ∀ T : Finset α, (∀ a ∈ T, a ∈ S) →
      ∃ L : List α, (∀ a, a ∈ L ↔ a ∈ T) ∧ L.Pairwise R := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨[], fun a => by simp, List.Pairwise.nil⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨L, hL, hR⟩ := ih fun b hb => hT b (Finset.mem_insert_of_mem hb)
      have haS := hT a (Finset.mem_insert_self a T)
      have hLS : ∀ b ∈ L, b ∈ S := fun b hb => hT b (Finset.mem_insert_of_mem ((hL b).1 hb))
      have h1 : ∀ b, b ∈ L.filter (fun b => R b a) ↔ b ∈ L ∧ R b a := fun b => by
        simp only [List.mem_filter, decide_eq_true_eq]
      have h2 : ∀ b, b ∈ L.filter (fun b => ¬ R b a) ↔ b ∈ L ∧ ¬ R b a := fun b => by
        simp only [List.mem_filter, decide_eq_true_eq]
      have h3 : ∀ b ∈ L, ¬ R b a → R a b := fun b hb h =>
        (tot b (hLS b hb) a haS fun e => ha ((hL a).1 (by rw [← e]; exact hb))).resolve_left h
      refine ⟨L.filter (fun b => R b a) ++ a :: L.filter (fun b => ¬ R b a), fun b => ?_, ?_⟩
      · rw [List.mem_append, List.mem_cons, h1, h2, hL, Finset.mem_insert]
        tauto
      · refine List.pairwise_append.2 ⟨hR.filter _, List.pairwise_cons.2 ⟨fun b hb => ?_,
          hR.filter _⟩, fun b hb c hc => ?_⟩
        · obtain ⟨h4, h5⟩ := (h2 b).1 hb
          exact h3 b h4 h5
        · obtain ⟨h4, h5⟩ := (h1 b).1 hb
          rcases List.mem_cons.1 hc with h6 | h6
          · rw [h6]
            exact h5
          · obtain ⟨h7, h8⟩ := (h2 c).1 h6
            exact tr b (hLS b h4) a haS c (hLS c h7) h5 (h3 c h7 h8)
  obtain ⟨L, h1, h2⟩ := key hS.toFinset fun a ha => hS.mem_toFinset.1 ha
  exact ⟨L, fun a => (h1 a).trans hS.mem_toFinset, h2⟩

/-- Two ordered lists with the same elements are equal. -/
theorem ordered_list_unique {L L' : List α} (hR : L.Pairwise R) (hR' : L'.Pairwise R)
    (h : ∀ a, a ∈ L ↔ a ∈ L') (as : ∀ a ∈ L, ∀ b ∈ L, R a b → R b a → False) : L = L' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons b L' => exact absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | cons a L ih =>
    cases L' with
    | nil => exact absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
    | cons b L' =>
      rw [List.pairwise_cons] at hR hR'
      have hab : a = b := by
        by_contra hne
        have h1 : a ∈ L' := (List.mem_cons.1 ((h a).1 List.mem_cons_self)).resolve_left hne
        have h2 : b ∈ L :=
          (List.mem_cons.1 ((h b).2 List.mem_cons_self)).resolve_left (Ne.symm hne)
        exact as a List.mem_cons_self b (List.mem_cons_of_mem a h2) (hR.1 b h2) (hR'.1 a h1)
      subst hab
      have irr : ¬ R a a := fun h1 => as a List.mem_cons_self a List.mem_cons_self h1 h1
      have h3 : ∀ c, c ∈ L ↔ c ∈ L' := by
        intro c
        constructor
        · intro hc
          refine (List.mem_cons.1 ((h c).1 (List.mem_cons_of_mem a hc))).resolve_left fun e => ?_
          have h4 := hR.1 c hc
          rw [e] at h4
          exact irr h4
        · intro hc
          refine (List.mem_cons.1 ((h c).2 (List.mem_cons_of_mem a hc))).resolve_left fun e => ?_
          have h4 := hR'.1 c hc
          rw [e] at h4
          exact irr h4
      rw [ih hR.2 hR'.2 h3 fun c hc d hd =>
        as c (List.mem_cons_of_mem a hc) d (List.mem_cons_of_mem a hd)]

/-- A product cancels with the product of the inverse elements in reverse order. -/
theorem prod_mul_prod_reverse {Q : Type*} [Group Q] (f f' : α → Q) (L : List α)
    (hf : ∀ a ∈ L, f a * f' a = 1) : (L.map f).prod * (L.reverse.map f').prod = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 : ((a :: L).map f).prod = f a * (L.map f).prod := by
      rw [List.map_cons, List.prod_cons]
    have h2 : ((a :: L).reverse.map f').prod = (L.reverse.map f').prod * f' a := by
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
    rw [h1, h2, mul_assoc, ← mul_assoc (L.map f).prod,
      ih fun b hb => hf b (List.mem_cons_of_mem a hb), one_mul, hf a List.mem_cons_self]

end Lists

namespace ProjSystem

variable {G W : Type*} [Group G] [MulAction G W] (P : ProjSystem G W)

/-! ### The order on the way from `x` to `y` -/

theorem Same.le {P : ProjSystem G W} {w x y : W} (h : P.Same w x y) (hy : w ≠ y) :
    P.d w x y ≤ P.t := by
  rw [h y hy.symm]
  exact P.self_le w y hy.symm

theorem arrow_asymm {x y w w' : W} (hy : w ≠ y) (hl : P.t < P.d w x y) (h : P.Arrow x y w w')
    (h' : P.Arrow x y w' w) : False := by
  have e1 := h'.1 y hy.symm
  have e2 := h.2 y hy.symm
  have e3 := P.self_le w y hy.symm
  omega

theorem arrow_trans {x y a b c : W} (hax : a ≠ x) (hay : a ≠ y) (hcx : c ≠ x) (hcy : c ≠ y)
    (la : 2 * P.t < P.d a x y) (lc : 2 * P.t < P.d c x y) (h1 : P.Arrow x y a b)
    (h2 : P.Arrow x y b c) : P.Arrow x y a c := by
  have hac : a ≠ c := by
    intro e
    rw [← e] at h2
    exact P.arrow_asymm hay (by omega) h1 h2
  have hab : a ≠ b := by
    intro e
    rw [← e] at h1
    exact P.arrow_asymm hay (by omega) h1 h1
  have hbc : b ≠ c := by
    intro e
    rw [e] at h2
    exact P.arrow_asymm hcy (by omega) h2 h2
  rcases P.arrow_or_arrow hax hay hcx hcy hac la lc with h | h
  · exact h
  exfalso
  have i1 := h1.2 c hac.symm
  have i2 := P.symm a y c
  have i3 := h.1 y hay.symm
  have s := P.strong a b c hab hac hbc (by omega) y hcy.symm
  have i4 := h2.1 y hcy.symm
  have i5 := h.2 y hcy.symm
  have i6 := P.self_le c y hcy.symm
  omega

theorem arrow_smul (g : G) {x y a b : W} (h : P.Arrow x y a b) :
    P.Arrow (g • x) (g • y) (g • a) (g • b) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v', v = g • v' := ⟨g⁻¹ • v, (smul_inv_smul g v).symm⟩
    rw [P.equiv, P.equiv]
    exact h.1 v fun e => hv (by rw [e])
  · obtain ⟨v, rfl⟩ : ∃ v', v = g • v' := ⟨g⁻¹ • v, (smul_inv_smul g v).symm⟩
    rw [P.equiv, P.equiv]
    exact h.2 v fun e => hv (by rw [e])

/-- An element that sees `y` and `z` alike comes before one that sees `x` and `z` alike. -/
theorem arrow_of_same {x y z a b : W} (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x)
    (hby : b ≠ y) (hbz : b ≠ z) (la : 2 * P.t < P.d a x y) (lb : 2 * P.t < P.d b x y)
    (ha : P.Same a y z) (hb : P.Same b x z) : P.Arrow x y a b := by
  have hab : a ≠ b := by
    intro e
    rw [← e] at hb
    have h1 := hb y hay.symm
    have h2 := ha y hay.symm
    have h3 := P.self_le a y hay.symm
    omega
  rcases P.arrow_or_arrow hax hay hbx hby hab la lb with h | h
  · exact h
  exfalso
  have i1 := h.1 z haz.symm
  have i2 := P.symm a x z
  have i3 := ha x hax.symm
  have i4 := P.symm a y x
  have i5 := P.symm a b z
  have s := P.strong a z b haz hab hbz.symm (by omega) y hby.symm
  have i6 := hb y hby.symm
  have i7 := h.2 y hby.symm
  have i8 := P.self_le b y hby.symm
  omega

/-! ### Words -/

/-- `L` lists all `w` with `d w x y` in `Λ`, in the order in which they lie on the way from `x` to
`y`. -/
def Reads (Λ : Set ℕ) (x y : W) (L : List W) : Prop :=
  (∀ w, w ∈ L ↔ w ≠ x ∧ w ≠ y ∧ P.d w x y ∈ Λ) ∧ L.Pairwise (P.Arrow x y)

section Words

variable {Λ : Set ℕ} (hΛ : ∀ l ∈ Λ, 2 * P.t < l)
include hΛ

theorem exists_reads (x y : W) : ∃ L, P.Reads Λ x y L := by
  have hS : {w | w ≠ x ∧ w ≠ y ∧ P.d w x y ∈ Λ}.Finite := by
    refine (P.fin x y).subset ?_
    rintro w ⟨h1, h2, h3⟩
    have := hΛ _ h3
    exact ⟨h1, h2, by omega⟩
  obtain ⟨L, h1, h2⟩ := exists_ordered_list (R := P.Arrow x y) hS
    (fun a ha b hb hab => P.arrow_or_arrow ha.1 ha.2.1 hb.1 hb.2.1 hab (hΛ _ ha.2.2) (hΛ _ hb.2.2))
    (fun a ha b _ c hc => P.arrow_trans ha.1 ha.2.1 hc.1 hc.2.1 (hΛ _ ha.2.2) (hΛ _ hc.2.2))
  exact ⟨L, h1, h2⟩

theorem reads_unique {x y : W} {L L' : List W} (h : P.Reads Λ x y L) (h' : P.Reads Λ x y L') :
    L = L' := by
  refine ordered_list_unique h.2 h'.2 (fun a => (h.1 a).trans (h'.1 a).symm) ?_
  intro a ha b _
  obtain ⟨-, h1, h2⟩ := (h.1 a).1 ha
  have := hΛ _ h2
  exact P.arrow_asymm h1 (by omega)

end Words

/-- Labels `f w x y` for all `w` with `d w x y` in `Λ`. The group keeps them, the label on the way
back is the inverse, and `w` gives the same label to two elements that it sees alike. -/
structure Labels {Q : Type*} [Group Q] (Λ : Set ℕ) (f : W → W → W → Q) : Prop where
  equiv : ∀ (g : G) (w x y : W), f (g • w) (g • x) (g • y) = f w x y
  back : ∀ w x y, w ≠ x → w ≠ y → P.d w x y ∈ Λ → f w x y * f w y x = 1
  same : ∀ w x y z, w ≠ x → w ≠ y → w ≠ z → P.d w x y ∈ Λ → P.Same w y z → f w x z = f w x y

open Classical in
/-- The product of all labels `f w x y` with `d w x y` in `Λ`, on the way from `x` to `y`. -/
noncomputable def word {Q : Type*} [Group Q] (Λ : Set ℕ) (f : W → W → W → Q) (x y : W) : Q :=
  if h : ∃ L, P.Reads Λ x y L then (h.choose.map fun w => f w x y).prod else 1

section Words

variable {Q : Type*} [Group Q] {Λ : Set ℕ} (hΛ : ∀ l ∈ Λ, 2 * P.t < l) (f : W → W → W → Q)
include hΛ

theorem word_eq {x y : W} {L : List W} (h : P.Reads Λ x y L) :
    P.word Λ f x y = (L.map fun w => f w x y).prod := by
  have h' : ∃ L, P.Reads Λ x y L := ⟨L, h⟩
  unfold word
  rw [dif_pos h', P.reads_unique hΛ h'.choose_spec h]

theorem word_self (x : W) : P.word Λ f x x = 1 := by
  have h : P.Reads Λ x x [] := by
    refine ⟨fun w => ⟨fun h => absurd h List.not_mem_nil, ?_⟩, List.Pairwise.nil⟩
    rintro ⟨h1, -, h3⟩
    have h4 := P.self_le w x h1.symm
    have h5 := hΛ _ h3
    omega
  rw [P.word_eq hΛ f h, List.map_nil, List.prod_nil]

variable {f} in
theorem word_smul (hf : P.Labels Λ f) (g : G) (x y : W) :
    P.word Λ f (g • x) (g • y) = P.word Λ f x y := by
  obtain ⟨L, hL, oL⟩ := P.exists_reads hΛ x y
  have h : P.Reads Λ (g • x) (g • y) (L.map fun w => g • w) := by
    refine ⟨fun w => ?_, List.pairwise_map.2 (oL.imp fun h => P.arrow_smul g h)⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨h1, h2, h3⟩ := (hL u).1 hu
      have e' : g • u = w := e
      rw [← e', P.equiv]
      exact ⟨fun h => h1 (smul_left_cancel g h), fun h => h2 (smul_left_cancel g h), h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨g⁻¹ • w, (hL _).2 ⟨fun e => h1 ?_, fun e => h2 ?_, ?_⟩, smul_inv_smul g w⟩
      · rw [← e, smul_inv_smul]
      · rw [← e, smul_inv_smul]
      · rw [← P.equiv g, smul_inv_smul]
        exact h3
  rw [P.word_eq hΛ f h, P.word_eq hΛ f ⟨hL, oL⟩, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
  exact hf.equiv g w x y

variable {f} in
/-- **Words multiply**, if no exceptional level is in `Λ`. -/
theorem word_triangle (hf : P.Labels Λ f) {x y z : W} (h1 : P.d x y z ∉ Λ)
    (h2 : P.d y x z ∉ Λ) (h3 : P.d z x y ∉ Λ)
    (hb : ∀ w, P.Bad x y z w → P.d w x y ∉ Λ ∧ P.d w y z ∉ Λ ∧ P.d w x z ∉ Λ) :
    P.word Λ f x z = P.word Λ f x y * P.word Λ f y z := by
  classical
  obtain ⟨L, hL, oL⟩ := P.exists_reads hΛ x y
  obtain ⟨M, hM, oM⟩ := P.exists_reads hΛ y z
  -- the three kinds of elements
  have cls : ∀ w, w ≠ x → w ≠ y → w ≠ z → (P.d w x y ∈ Λ ∨ P.d w y z ∈ Λ ∨ P.d w x z ∈ Λ) →
      P.Same w x y ∨ P.Same w y z ∨ P.Same w x z := by
    intro w wx wy wz h
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨b1, b2, b3⟩ := hb w ⟨wx, wy, wz, hc.1, hc.2.1, hc.2.2⟩
    exact h.elim b1 fun h => h.elim b2 b3
  have vA : ∀ w, w ≠ x → P.Same w y z → P.d w x y = P.d w x z := fun w wx s => by
    rw [P.symm w x y, s x wx.symm, P.symm w z x]
  have vB : ∀ w, w ≠ y → P.Same w x z → P.d w x y = P.d w y z := fun w wy s => by
    rw [s y wy.symm, P.symm w z y]
  have vC : ∀ w, w ≠ z → P.Same w x y → P.d w x z = P.d w y z := fun w wz s => s z wz.symm
  have no : ∀ w u v, w ≠ v → P.Same w u v → P.d w u v ∉ Λ := fun w u v wv s h => by
    have h4 := s.le wv
    have h5 := hΛ _ h
    omega
  have nx : ∀ w, P.d w y z ∈ Λ → w ≠ x := fun w h e => h1 (by rw [← e]; exact h)
  have ny : ∀ w, P.d w x z ∈ Λ → w ≠ y := fun w h e => h2 (by rw [← e]; exact h)
  have nz : ∀ w, P.d w x y ∈ Λ → w ≠ z := fun w h e => h3 (by rw [← e]; exact h)
  obtain ⟨A, mA, oA⟩ : ∃ A : List W, (∀ w, w ∈ A ↔ (w ≠ x ∧ w ≠ y ∧ P.d w x y ∈ Λ) ∧ P.Same w y z) ∧
      A.Pairwise (P.Arrow x y) :=
    ⟨L.filter fun w => P.Same w y z, fun w => by
      simp only [List.mem_filter, decide_eq_true_eq, hL], oL.filter _⟩
  obtain ⟨B, mB, oB⟩ : ∃ B : List W, (∀ w, w ∈ B ↔ (w ≠ x ∧ w ≠ y ∧ P.d w x y ∈ Λ) ∧ P.Same w x z) ∧
      B.Pairwise (P.Arrow x y) :=
    ⟨L.filter fun w => P.Same w x z, fun w => by
      simp only [List.mem_filter, decide_eq_true_eq, hL], oL.filter _⟩
  obtain ⟨C, mC, oC⟩ : ∃ C : List W, (∀ w, w ∈ C ↔ (w ≠ y ∧ w ≠ z ∧ P.d w y z ∈ Λ) ∧ P.Same w x y) ∧
      C.Pairwise (P.Arrow y z) :=
    ⟨M.filter fun w => P.Same w x y, fun w => by
      simp only [List.mem_filter, decide_eq_true_eq, hM], oM.filter _⟩
  have rxy : P.Reads Λ x y (A ++ B) := by
    refine ⟨fun w => ?_, List.pairwise_append.2 ⟨oA, oB, fun a ha b hb => ?_⟩⟩
    · rw [List.mem_append, mA, mB]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro h
        rcases cls w h.1 h.2.1 (nz w h.2.2) (Or.inl h.2.2) with s | s | s
        · exact absurd h.2.2 (no w x y h.2.1 s)
        · exact Or.inl ⟨h, s⟩
        · exact Or.inr ⟨h, s⟩
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := (mA a).1 ha
      obtain ⟨⟨b1, b2, b3⟩, b4⟩ := (mB b).1 hb
      exact P.arrow_of_same a1 a2 (nz a a3) b1 b2 (nz b b3) (hΛ _ a3) (hΛ _ b3) a4 b4
  have ryz : P.Reads Λ y z (B.reverse ++ C) := by
    refine ⟨fun w => ?_, List.pairwise_append.2 ⟨List.pairwise_reverse.2
      (oB.imp_of_mem fun {a b} _ hb h => ?_), oC, fun b hb c hc => ?_⟩⟩
    · rw [List.mem_append, List.mem_reverse, mB, mC]
      constructor
      · rintro (⟨⟨w1, w2, w3⟩, s⟩ | h)
        · exact ⟨w2, nz w w3, by rw [← vB w w2 s]; exact w3⟩
        · exact h.1
      · intro h
        rcases cls w (nx w h.2.2) h.1 h.2.1 (Or.inr (Or.inl h.2.2)) with s | s | s
        · exact Or.inr ⟨h, s⟩
        · exact absurd h.2.2 (no w y z h.2.1 s)
        · exact Or.inl ⟨⟨nx w h.2.2, h.1, by rw [vB w h.1 s]; exact h.2.2⟩, s⟩
    · obtain ⟨-, b4⟩ := (mB b).1 hb
      exact ⟨fun v hv => (h.2 v hv).symm, fun v hv => (h.1 v hv).symm.trans (b4 v hv)⟩
    · obtain ⟨⟨b1, b2, b3⟩, b4⟩ := (mB b).1 (List.mem_reverse.1 hb)
      obtain ⟨⟨c1, c2, c3⟩, c4⟩ := (mC c).1 hc
      have b5 : P.d b y z ∈ Λ := by
        rw [← vB b b2 b4]
        exact b3
      exact P.arrow_of_same b2 (nz b b3) b1 c1 c2 (nx c c3) (hΛ _ b5) (hΛ _ c3) b4.symm c4.symm
  have rxz : P.Reads Λ x z (A ++ C) := by
    refine ⟨fun w => ?_, List.pairwise_append.2 ⟨oA.imp_of_mem fun {a b} ha _ h => ?_,
      oC.imp_of_mem fun {a b} _ hb h => ?_, fun a ha c hc => ?_⟩⟩
    · rw [List.mem_append, mA, mC]
      constructor
      · rintro (⟨⟨w1, w2, w3⟩, s⟩ | ⟨⟨w1, w2, w3⟩, s⟩)
        · exact ⟨w1, nz w w3, by rw [← vA w w1 s]; exact w3⟩
        · exact ⟨nx w w3, w2, by rw [vC w w2 s]; exact w3⟩
      · intro h
        rcases cls w h.1 (ny w h.2.2) h.2.1 (Or.inr (Or.inr h.2.2)) with s | s | s
        · exact Or.inr ⟨⟨ny w h.2.2, h.2.1, by rw [← vC w h.2.1 s]; exact h.2.2⟩, s⟩
        · exact Or.inl ⟨⟨h.1, ny w h.2.2, by rw [vA w h.1 s]; exact h.2.2⟩, s⟩
        · exact absurd h.2.2 (no w x z h.2.1 s)
    · obtain ⟨-, a4⟩ := (mA a).1 ha
      exact ⟨h.1, fun v hv => (h.2 v hv).trans (a4 v hv)⟩
    · obtain ⟨-, b4⟩ := (mC b).1 hb
      exact ⟨fun v hv => (b4 v hv).trans (h.1 v hv), h.2⟩
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := (mA a).1 ha
      obtain ⟨⟨c1, c2, c3⟩, c4⟩ := (mC c).1 hc
      have a5 : P.d a x z ∈ Λ := by
        rw [← vA a a1 a4]
        exact a3
      have c5 : P.d c x z ∈ Λ := by
        rw [vC c c2 c4]
        exact c3
      exact P.arrow_of_same a1 (nz a a3) a2 (nx c c3) c2 c1 (hΛ _ a5) (hΛ _ c5) a4.symm c4
  -- the products
  have eA : A.map (fun w => f w x z) = A.map fun w => f w x y :=
    List.map_congr_left fun w hw => by
      obtain ⟨⟨w1, w2, w3⟩, s⟩ := (mA w).1 hw
      exact hf.same w x y z w1 w2 (nz w w3) w3 s
  have eC : C.map (fun w => f w x z) = C.map fun w => f w y z :=
    List.map_congr_left fun w hw => by
      obtain ⟨⟨w1, w2, w3⟩, s⟩ := (mC w).1 hw
      have h4 : P.d w z y ∈ Λ := by
        rw [P.symm w z y]
        exact w3
      have h5 : P.d w z x ∈ Λ := by
        rw [P.symm w z x, vC w w2 s]
        exact w3
      have h6 : f w z x = f w z y := hf.same w z y x w2 w1 (nx w w3) h4 s.symm
      have h7 := hf.back w z y w2 w1 h4
      have h8 := hf.back w z x w2 (nx w w3) h5
      rw [h6] at h8
      exact (eq_inv_of_mul_eq_one_right h8).trans (eq_inv_of_mul_eq_one_right h7).symm
  have hB : (B.map fun w => f w x y).prod * (B.reverse.map fun w => f w y z).prod = 1 :=
    prod_mul_prod_reverse (fun w => f w x y) (fun w => f w y z) B fun w hw => by
      obtain ⟨⟨w1, w2, w3⟩, s⟩ := (mB w).1 hw
      have h4 : P.d w y x ∈ Λ := by
        rw [P.symm w y x]
        exact w3
      have h5 : f w y z = f w y x := hf.same w y x z w2 w1 (nz w w3) h4 s
      change f w x y * f w y z = 1
      rw [h5]
      exact hf.back w x y w1 w2 w3
  have key : ∀ a b b' c : Q, b * b' = 1 → a * c = a * b * (b' * c) := fun a b b' c h => by
    rw [mul_assoc, ← mul_assoc b, h, one_mul]
  rw [P.word_eq hΛ f rxz, P.word_eq hΛ f rxy, P.word_eq hΛ f ryz, List.map_append, List.map_append,
    List.map_append, List.prod_append, List.prod_append, List.prod_append, eA, eC]
  exact key _ _ _ _ hB

variable {f} in
/-- The word on the way back is the inverse. -/
theorem word_symm (hf : P.Labels Λ f) (x y : W) : P.word Λ f x y * P.word Λ f y x = 1 := by
  obtain ⟨L, hL, oL⟩ := P.exists_reads hΛ x y
  have h : P.Reads Λ y x L.reverse := by
    refine ⟨fun w => ?_, List.pairwise_reverse.2 (oL.imp fun h =>
      ⟨fun v hv => (h.2 v hv).symm, fun v hv => (h.1 v hv).symm⟩)⟩
    rw [List.mem_reverse, hL, P.symm w x y]
    tauto
  rw [P.word_eq hΛ f ⟨hL, oL⟩, P.word_eq hΛ f h]
  exact prod_mul_prod_reverse (fun w => f w x y) (fun w => f w y x) L fun w hw => by
    obtain ⟨w1, w2, w3⟩ := (hL w).1 hw
    exact hf.back w x y w1 w2 w3

end Words

/-- At most 9 levels are exceptional for a triangle, whatever the threshold is. -/
theorem exists_exceptional_set (x y z : W) : ∃ E : Finset ℕ, E.card ≤ 9 ∧ P.d x y z ∈ E ∧
    P.d y x z ∈ E ∧ P.d z x y ∈ E ∧ ∀ w, P.Bad x y z w →
      (2 * P.t < P.d w x y → P.d w x y ∈ E) ∧ (2 * P.t < P.d w y z → P.d w y z ∈ E) ∧
        (2 * P.t < P.d w x z → P.d w x z ∈ E) := by
  classical
  let A₁ := (P.side_finite x y z).toFinset
  let A₂ := (P.side_finite y z x).toFinset
  let A₃ := (P.side_finite x z y).toFinset
  have c₁ : A₁.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite x y z)]
    exact P.ncard_side_le x y z
  have c₂ : A₂.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite y z x)]
    exact P.ncard_side_le y z x
  have c₃ : A₃.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite x z y)]
    exact P.ncard_side_le x z y
  let I₁ := A₁.image fun w => P.d w x y
  let I₂ := A₂.image fun w => P.d w y z
  let I₃ := A₃.image fun w => P.d w x z
  let S : Finset ℕ := {P.d x y z, P.d y x z, P.d z x y}
  have i₁ : I₁.card ≤ A₁.card := Finset.card_image_le
  have i₂ : I₂.card ≤ A₂.card := Finset.card_image_le
  have i₃ : I₃.card ≤ A₃.card := Finset.card_image_le
  have s₃ : S.card ≤ 3 := Finset.card_le_three
  refine ⟨I₁ ∪ I₂ ∪ I₃ ∪ S, ?_, Finset.mem_union_right _ (by simp [S]),
    Finset.mem_union_right _ (by simp [S]), Finset.mem_union_right _ (by simp [S]), ?_⟩
  · have u1 := Finset.card_union_le (I₁ ∪ I₂ ∪ I₃) S
    have u2 := Finset.card_union_le (I₁ ∪ I₂) I₃
    have u3 := Finset.card_union_le I₁ I₂
    omega
  · intro w hw
    have hw' := hw
    obtain ⟨wx, wy, wz, m1, m2, m3⟩ := hw'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 : w ∈ A₁ := (Set.Finite.mem_toFinset _).2 ⟨hw, h⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨w, h1, rfl⟩)))
    · have h1 : w ∈ A₂ := (Set.Finite.mem_toFinset _).2
        ⟨⟨wy, wz, wx, m2, fun s => m3 s.symm, fun s => m1 s.symm⟩, h⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨w, h1, rfl⟩)))
    · have h1 : w ∈ A₃ := (Set.Finite.mem_toFinset _).2
        ⟨⟨wx, wz, wy, m3, fun s => m2 s.symm, m1⟩, h⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨w, h1, rfl⟩))

/-! ### Products of two twists -/

/-- For every threshold `R'` there is a product `f` of two "twists" such that exactly `k` elements
`w` have `R < d w b (f • b)`. Their levels are different, and all are larger than `R'`. -/
theorem exists_chain {a b : W} (hab : a ≠ b) {Ta Tb : G} (ha : Ta • a = a) (hb : Tb • b = b)
    (ua : ∀ R, ∃ m : ℕ, R < P.d a b (Ta ^ m • b)) (ub : ∀ R, ∃ m : ℕ, R < P.d b a (Tb ^ m • a)) :
    ∃ R, 2 * P.t ≤ R ∧ ∀ R', R ≤ R' → ∀ k, Odd k →
      ∃ f ∈ Subgroup.closure ({Ta, Tb} : Set G), ∃ (ℓ : ℕ → ℕ) (Y : ℕ → W), StrictMono ℓ ∧
        (∀ j, R' < ℓ j) ∧ (∀ j, j < k → Y j ≠ b ∧ Y j ≠ f • b ∧ P.d (Y j) b (f • b) = ℓ j) ∧
          ∀ w, w ≠ b → w ≠ f • b → R < P.d w b (f • b) → ∃ j, j < k ∧ w = Y j := by
  classical
  -- a common bound for the pair `a, b`
  obtain ⟨R, hR, hRab⟩ : ∃ R, 2 * P.t ≤ R ∧ ∀ w, w ≠ a → w ≠ b → P.d w a b ≤ R := by
    refine ⟨2 * P.t + ∑ w ∈ (P.fin a b).toFinset, P.d w a b, by omega, fun w wa wb => ?_⟩
    by_cases hw : P.t < P.d w a b
    · have hm : w ∈ (P.fin a b).toFinset := (Set.Finite.mem_toFinset _).2 ⟨wa, wb, hw⟩
      have := Finset.single_le_sum (f := fun w => P.d w a b) (fun _ _ => Nat.zero_le _) hm
      omega
    · omega
  refine ⟨R, hR, fun R' hR' k hk => ?_⟩
  -- the alternating circles and twists
  let c : ℕ → W := fun j => if Even j then b else a
  let T : ℕ → G := fun j => if Even j then Tb else Ta
  have hc2 : ∀ j, c (j + 2) = c j := by
    intro j
    simp only [c, Nat.even_add, even_two, iff_true]
  have hTc : ∀ j, T j • c j = c j := by
    intro j
    by_cases hj : Even j
    · simp only [c, T, if_pos hj, hb]
    · simp only [c, T, if_neg hj, ha]
  have hTpow : ∀ j (m : ℕ), T j ^ m • c j = c j := by
    intro j m
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, hTc, ih]
  have hTmem : ∀ j, T j ∈ Subgroup.closure ({Ta, Tb} : Set G) := by
    intro j
    apply Subgroup.subset_closure
    by_cases hj : Even j
    · simp [T, hj]
    · simp [T, hj]
  have hcne : ∀ j, c j ≠ c (j + 1) := by
    intro j
    by_cases hj : Even j
    · have : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simp only [c, if_pos hj, if_neg this]
      exact hab.symm
    · have : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simp only [c, if_neg hj, if_pos this]
      exact hab
  have hcsmall : ∀ j w, w ≠ c j → w ≠ c (j + 1) → P.d w (c j) (c (j + 1)) ≤ R := by
    intro j w
    by_cases hj : Even j
    · have : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simp only [c, if_pos hj, if_neg this]
      intro h1 h2
      rw [P.symm]
      exact hRab w h2 h1
    · have : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simp only [c, if_neg hj, if_pos this]
      exact fun h1 h2 => hRab w h1 h2
  -- the value at the `j`-th place for the exponent `m`
  let v : ℕ → ℕ → ℕ := fun j m => P.d (c (j + 1)) (c j) (T (j + 1) ^ m • c j)
  have hv : ∀ j r, ∃ m, r < v j m := by
    intro j r
    by_cases hj : Even j
    · have h1 : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simpa only [v, c, T, if_pos hj, if_neg h1] using ua r
    · have h1 : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simpa only [v, c, T, if_neg hj, if_pos h1] using ub r
  choose e he using hv
  let m : ℕ → ℕ := fun j => Nat.rec (e 0 R') (fun i r => e (i + 1) (max R' (v i r))) j
  have m0 : m 0 = e 0 R' := rfl
  have ms : ∀ i, m (i + 1) = e (i + 1) (max R' (v i (m i))) := fun _ => rfl
  have hmR : ∀ j, R' < v j (m j) := by
    intro j
    cases j with
    | zero => rw [m0]; exact he 0 R'
    | succ i =>
      rw [ms]
      exact lt_of_le_of_lt (le_max_left _ _) (he (i + 1) _)
  have hmono : StrictMono fun j => v j (m j) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    change v i (m i) < v (i + 1) (m (i + 1))
    rw [ms]
    exact lt_of_le_of_lt (le_max_right _ _) (he (i + 1) _)
  -- the partial products
  let u : ℕ → G := fun j => Nat.rec 1 (fun i g => g * T (i + 1) ^ m i) j
  have u0 : u 0 = 1 := rfl
  have us : ∀ i, u (i + 1) = u i * T (i + 1) ^ m i := fun _ => rfl
  have humem : ∀ j, u j ∈ Subgroup.closure ({Ta, Tb} : Set G) := by
    intro j
    induction j with
    | zero => rw [u0]; exact Subgroup.one_mem _
    | succ i ih => rw [us]; exact Subgroup.mul_mem _ ih (Subgroup.pow_mem _ (hTmem _) _)
  let X : ℕ → W := fun j => u j • c j
  have X1 : ∀ j, X (j + 1) = u j • c (j + 1) := by
    intro j
    change u (j + 1) • c (j + 1) = _
    rw [us, mul_smul, hTpow]
  have X2 : ∀ j, X (j + 2) = u j • T (j + 1) ^ m j • c j := by
    intro j
    rw [X1 (j + 1), us, mul_smul, hc2]
  have hval : ∀ j, P.d (X (j + 1)) (X j) (X (j + 2)) = v j (m j) := by
    intro j
    rw [X1, X2]
    exact P.equiv _ _ _ _
  have hadj : ∀ j, j ≤ k → X j ≠ X (j + 1) := by
    intro j _ h
    rw [X1] at h
    exact hcne j (smul_left_cancel _ h)
  have hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2)) := by
    intro j _
    rw [hval]
    exact lt_of_le_of_lt hR' (hmR j)
  have hsmall : ∀ j, j ≤ k → ∀ w, w ≠ X j → w ≠ X (j + 1) → P.d w (X j) (X (j + 1)) ≤ R := by
    intro j _ w h1 h2
    obtain ⟨w, rfl⟩ : ∃ w', w = u j • w' := ⟨(u j)⁻¹ • w, (smul_inv_smul _ _).symm⟩
    rw [X1] at h2 ⊢
    change P.d (u j • w) (u j • c j) (u j • c (j + 1)) ≤ R
    rw [P.equiv]
    exact hcsmall j w (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  have hX0 : X 0 = b := by
    change u 0 • c 0 = b
    rw [u0, one_smul]
    simp [c]
  have hXk : X (k + 1) = u k • b := by
    rw [X1]
    have : Even (k + 1) := hk.add_one
    simp only [c, if_pos this]
  refine ⟨u k, humem k, fun j => v j (m j), fun j => X (j + 1), hmono, hmR, fun j hj => ?_,
    fun w w0 w1 hw => ?_⟩
  · obtain ⟨n1, n2, n3⟩ := chain_value hR hadj hbig hj
    rw [hX0] at n1 n3
    rw [hXk] at n2 n3
    exact ⟨n1, n2, n3.trans (hval j)⟩
  · by_contra hc
    have hx : ∀ j, j ≤ k + 1 → w ≠ X j := by
      intro j hj hwj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, hX0] at hwj
        exact w0 hwj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.lt_or_ge i k with hlt | hge
      · exact hc ⟨i, hlt, hwj⟩
      · have h1 : i = k := by omega
        rw [h1, hXk] at hwj
        exact w1 hwj
    have h2 := chain_other hR hadj hbig hsmall hx
    rw [hX0, hXk] at h2
    omega

/-- For every `k` there are products `f 0, f 1, ...` of two "twists" and pairwise different levels
`ℓ i j`, `j < k`, such that on the way from `b` to `f i • b` one meets exactly one element whose
level is one of the levels `ℓ 0 r, ℓ 1 r, ...`, and this level is `ℓ i r`. -/
theorem exists_levels {a b : W} (hab : a ≠ b) {Ta Tb : G} (ha : Ta • a = a) (hb : Tb • b = b)
    (ua : ∀ R, ∃ m : ℕ, R < P.d a b (Ta ^ m • b)) (ub : ∀ R, ∃ m : ℕ, R < P.d b a (Tb ^ m • a))
    {k : ℕ} (hk : Odd k) : ∃ (f : ℕ → G) (ℓ : ℕ → ℕ → ℕ),
      (∀ i, f i ∈ Subgroup.closure ({Ta, Tb} : Set G)) ∧ (∀ i j, 2 * P.t < ℓ i j) ∧
        (∀ i j i' j', j < k → j' < k → ℓ i j = ℓ i' j' → i = i' ∧ j = j') ∧
          ∀ i r, r < k → ∀ Λ : Set ℕ, (∀ l ∈ Λ, ∃ i', l = ℓ i' r) → ℓ i r ∈ Λ →
            ∃ w, P.Reads Λ b (f i • b) [w] ∧ P.d w b (f i • b) = ℓ i r := by
  obtain ⟨R, hR, h⟩ := P.exists_chain hab ha hb ua ub
  have h' := fun R' : ℕ => h (max R R') (le_max_left _ _) k hk
  choose f hf ℓ Y h1 h2 h3 h4 using h'
  let s : ℕ → ℕ := fun i => Nat.rec 0 (fun _ r => ℓ r k) i
  have ss : ∀ i, s (i + 1) = ℓ (s i) k := fun _ => rfl
  have lt1 : ∀ r j, R < ℓ r j := fun r j => lt_of_le_of_lt (le_max_left _ _) (h2 r j)
  have lt2 : ∀ r j, r < ℓ r j := fun r j => lt_of_le_of_lt (le_max_right _ _) (h2 r j)
  have sm : StrictMono s := strictMono_nat_of_lt_succ fun i => by
    rw [ss]
    exact lt2 _ _
  have sep : ∀ i i' j j', i < i' → j < k → ℓ (s i) j < ℓ (s i') j' := by
    intro i i' j j' hi hj
    have a1 := h1 (s i) hj
    have a2 : s (i + 1) ≤ s i' := sm.monotone hi
    have a3 := lt2 (s i') j'
    rw [ss] at a2
    exact a1.trans (lt_of_le_of_lt a2 a3)
  have inj : ∀ i j i' j', j < k → j' < k → ℓ (s i) j = ℓ (s i') j' → i = i' ∧ j = j' := by
    intro i j i' j' hj hj' e
    rcases lt_trichotomy i i' with hi | hi | hi
    · exact absurd e (sep i i' j j' hi hj).ne
    · rw [hi] at e
      exact ⟨hi, (h1 _).injective e⟩
    · exact absurd e (sep i' i j' j hi hj').ne'
  refine ⟨fun i => f (s i), fun i => ℓ (s i), fun i => hf _,
    fun i j => lt_of_le_of_lt hR (lt1 _ _), inj, ?_⟩
  intro i r hr Λ hΛ hi
  obtain ⟨y1, y2, y3⟩ := h3 (s i) r hr
  refine ⟨Y (s i) r, ⟨fun w => ?_, List.pairwise_singleton _ _⟩, y3⟩
  rw [List.mem_singleton]
  constructor
  · intro e
    rw [e]
    refine ⟨y1, y2, ?_⟩
    have h5 : P.d (Y (s i) r) b (f (s i) • b) ∈ Λ := by
      rw [y3]
      exact hi
    exact h5
  · rintro ⟨w1, w2, w3⟩
    obtain ⟨i', hi'⟩ := hΛ _ w3
    have h5 : P.d w b (f (s i) • b) = ℓ (s i') r := hi'
    obtain ⟨j, hj, h6⟩ := h4 (s i) w w1 w2 (by rw [h5]; exact lt1 _ _)
    rw [h6] at h5
    rw [h6, (inj i j i' r hj hr ((h3 (s i) j hj).2.2.symm.trans h5)).2]

end ProjSystem

/-! ### The limit -/

/-- **A limit of words is a homomorphism.** Let a group act on infinitely many strong projection
systems with base points `o n`. For every `n` let there be pairwise disjoint sets `Λ n r` of levels,
for `r < n`, and labels `f n r` in a finite group `Q`. Then there is a homomorphism `ρ` to `Q` such
that `ρ F` is one of the words from `o n` to `F • o n`: it has every property `p` that all these
words have. It is trivial on the elements that fix almost all `o n`.
-/
theorem exists_hom_of_words {G : Type*} [Group G] {W : ℕ → Type*} [∀ n, MulAction G (W n)]
    (P : ∀ n, ProjSystem G (W n)) (o : ∀ n, W n) {Q : Type*} [Group Q] [Finite Q]
    (Λ : ℕ → ℕ → Set ℕ) (f : ∀ n, ℕ → W n → W n → W n → Q)
    (hf : ∀ n r, (P n).Labels (Λ n r) (f n r))
    (hΛ : ∀ n r, ∀ l ∈ Λ n r, 2 * (P n).t < l)
    (hdis : ∀ n r r' l, r < n → r' < n → l ∈ Λ n r → l ∈ Λ n r' → r = r') :
    ∃ ρ : G →* Q,
      (∀ (F : G) (p : Q → Prop),
        (∀ n r, r < n → p ((P n).word (Λ n r) (f n r) (o n) (F • o n))) → p (ρ F)) ∧
        ∀ h : G, (∃ N, ∀ n, N ≤ n → h • o n = o n) → ρ h = 1 := by
  classical
  haveI := bddFilter_neBot (L := Finset.range) fun n => (Finset.card_range n).ge
  let U : Ultrafilter ((n : ℕ) × {l // l ∈ Finset.range n}) :=
    Ultrafilter.of (bddFilter Finset.range)
  have hU : (U : Filter ((n : ℕ) × {l // l ∈ Finset.range n})) ≤ bddFilter Finset.range :=
    Ultrafilter.of_le _
  let V : G → ((n : ℕ) × {l // l ∈ Finset.range n}) → Q :=
    fun g i => (P i.1).word (Λ i.1 i.2.1) (f i.1 i.2.1) (o i.1) (g • o i.1)
  have hlim : ∀ g, ∃ c : Q, ∀ᶠ i in (U : Filter _), V g i = c := by
    intro g
    by_contra hc
    have h1 : ∀ c, ∀ᶠ i in (U : Filter _), ¬ V g i = c := fun c =>
      (U.em fun i => V g i = c).resolve_left fun h => hc ⟨c, h⟩
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 h1).exists
    exact hi _ rfl
  choose χ hχ using hlim
  have huniq : ∀ g c, (∀ᶠ i in (U : Filter _), V g i = c) → χ g = c := by
    intro g c h
    obtain ⟨i, h1, h2⟩ := ((hχ g).and h).exists
    exact h1.symm.trans h2
  have hmul : ∀ g h, χ (g * h) = χ g * χ h := by
    intro g h
    have hgood : {i | V (g * h) i = V g i * V h i} ∈ bddFilter Finset.range := by
      refine ⟨9, fun n => ?_⟩
      obtain ⟨E, hE, e1, e2, e3, e4⟩ :=
        (P n).exists_exceptional_set (o n) (g • o n) ((g * h) • o n)
      -- a level of `Λ n r` that is exceptional, if there is one
      have hex : ∀ r : {l // l ∈ Finset.range n}, ∃ l : ℕ,
          ¬ V (g * h) ⟨n, r⟩ = V g ⟨n, r⟩ * V h ⟨n, r⟩ → l ∈ Λ n r.1 ∧ l ∈ E := by
        intro r
        by_cases hr : ∃ l, l ∈ Λ n r.1 ∧ l ∈ E
        · obtain ⟨l, hl⟩ := hr
          exact ⟨l, fun _ => hl⟩
        refine ⟨0, fun hne => absurd ?_ hne⟩
        have ho : ∀ l ∈ E, l ∉ Λ n r.1 := fun l h1 h2 => hr ⟨l, h2, h1⟩
        have ho' : ∀ l, (2 * (P n).t < l → l ∈ E) → l ∉ Λ n r.1 := fun l h1 h2 =>
          ho l (h1 (hΛ n r.1 l h2)) h2
        have h1 := (P n).word_triangle (hΛ n r.1) (hf n r.1) (ho _ e1) (ho _ e2)
          (ho _ e3) fun w hw => ⟨ho' _ (e4 w hw).1, ho' _ (e4 w hw).2.1, ho' _ (e4 w hw).2.2⟩
        have h2 : (P n).word (Λ n r.1) (f n r.1) (g • o n) ((g * h) • o n) =
            (P n).word (Λ n r.1) (f n r.1) (o n) (h • o n) := by
          rw [mul_smul]
          exact (P n).word_smul (hΛ n r.1) (hf n r.1) g _ _
        rw [h2] at h1
        exact h1
      choose l hl using hex
      refine le_trans ?_ hE
      rw [← Set.ncard_coe_finset E]
      refine Set.ncard_le_ncard_of_injOn l (fun r hr => (hl r hr).2) ?_ (Finset.finite_toSet E)
      intro r hr r' hr' e
      have h1 := (hl r hr).1
      rw [e] at h1
      exact Subtype.ext (hdis n r.1 r'.1 _ (Finset.mem_range.1 r.2) (Finset.mem_range.1 r'.2) h1
        (hl r' hr').1)
    apply huniq
    filter_upwards [hU hgood, hχ g, hχ h] with i h1 h2 h3
    rw [← h2, ← h3]
    exact h1
  refine ⟨MonoidHom.mk' χ hmul, fun F p hF => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (hχ F).exists
    have h1 : p (V F i) := hF i.1 i.2.1 (Finset.mem_range.1 i.2.2)
    rw [hi] at h1
    exact h1
  · rintro h ⟨N, hN⟩
    refine huniq h 1 (hU ?_)
    refine ⟨N, fun n => ?_⟩
    rcases Nat.lt_or_ge n N with hn | hn
    · refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_range]
      exact hn.le
    · have h1 : {r : {l // l ∈ Finset.range n} |
          (⟨n, r⟩ : (n : ℕ) × {l // l ∈ Finset.range n}) ∉ {i | V h i = 1}} = ∅ := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        change (P n).word (Λ n r.1) (f n r.1) (o n) (h • o n) = 1
        rw [hN n hn]
        exact (P n).word_self (hΛ n r.1) _ _
      have h2 : {r : {l // l ∈ Finset.range n} |
          (⟨n, r⟩ : (n : ℕ) × {l // l ∈ Finset.range n}) ∉ {i | V h i = 1}}.ncard ≤ N := by
        rw [h1, Set.ncard_empty]
        exact Nat.zero_le _
      exact h2

/-! ### Labels for the weak axioms -/

namespace WeakSystem

variable {G W : Type*} [Group G] [MulAction G W] (P : WeakSystem G W)

/-- The same distances with a larger projection constant. -/
def raise (k : ℕ) : WeakSystem G W where
  d := P.d
  c := P.c + k
  symm := P.symm
  tri := P.tri
  self_le w x h := (P.self_le w x h).trans (Nat.le_add_right _ _)
  behr w x z h1 h2 h3 h :=
    (P.behr w x z h1 h2 h3 (lt_of_le_of_lt (Nat.le_add_right _ _) h)).trans (Nat.le_add_right _ _)
  fin x z := by
    refine (P.fin x z).subset ?_
    rintro w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, lt_of_le_of_lt (Nat.le_add_right _ _) h3⟩
  equiv := P.equiv

/-- Labels `q` and `q⁻¹` for large distances. The group keeps them, the label on the way back is the
inverse, and the label does not change if `y` is replaced by an element `z` that is much closer to
`y` than `x` is, seen from `w`. -/
structure Labels {Q : Type*} [Group Q] (q : Q) (c : W → W → W → Q) : Prop where
  mem : ∀ w x y, c w x y = q ∨ c w x y = q⁻¹
  equiv : ∀ (g : G) (w x y : W), c (g • w) (g • x) (g • y) = c w x y
  back : ∀ w x y, w ≠ x → w ≠ y → P.c < P.d w x y → c w y x = (c w x y)⁻¹
  near : ∀ w x y z, w ≠ x → w ≠ y → w ≠ z → P.d w y z + P.c < P.d w x y → c w x z = c w x y

/-- An element with square one is a label for all distances. -/
theorem labels_of_sq {Q : Type*} [Group Q] {q : Q} (hq : q * q = 1) :
    P.Labels q fun _ _ _ => q where
  mem _ _ _ := Or.inl rfl
  equiv _ _ _ _ := rfl
  back _ _ _ _ _ _ := eq_inv_of_mul_eq_one_left hq
  near _ _ _ _ _ _ _ _ := rfl

/-- **A direction for the large distances**: `e w x y` is `1` or `-1`. The group keeps it, it
changes if `x` and `y` are exchanged, and it does not change if `y` is replaced by an element `z`
that is much closer to `y` than `x` is, seen from `w`. -/
structure Sign (e : W → W → W → ℤˣ) : Prop where
  equiv : ∀ (g : G) (w x y : W), e (g • w) (g • x) (g • y) = e w x y
  back : ∀ w x y, w ≠ x → w ≠ y → P.c < P.d w x y → e w y x = -e w x y
  near : ∀ w x y z, w ≠ x → w ≠ y → w ≠ z → P.d w y z + P.c < P.d w x y → e w x z = e w x y

variable {P} in
/-- With a direction there are labels for every element of every group. -/
theorem Sign.labels {e : W → W → W → ℤˣ} (h : P.Sign e) {Q : Type*} [Group Q] (q : Q) :
    P.Labels q fun w x y => q ^ ((e w x y : ℤˣ) : ℤ) := by
  refine ⟨fun w x y => ?_, fun g w x y => ?_, fun w x y wx wy h1 => ?_,
    fun w x y z wx wy wz h1 => ?_⟩
  · change q ^ ((e w x y : ℤˣ) : ℤ) = q ∨ q ^ ((e w x y : ℤˣ) : ℤ) = q⁻¹
    rcases Int.units_eq_one_or (e w x y) with h1 | h1
    · left
      rw [h1, Units.val_one, zpow_one]
    · right
      rw [h1, Units.val_neg, Units.val_one, zpow_neg_one]
  · change q ^ ((e (g • w) (g • x) (g • y) : ℤˣ) : ℤ) = q ^ ((e w x y : ℤˣ) : ℤ)
    rw [h.equiv]
  · change q ^ ((e w y x : ℤˣ) : ℤ) = (q ^ ((e w x y : ℤˣ) : ℤ))⁻¹
    rw [h.back w x y wx wy h1, Units.val_neg, zpow_neg]
  · change q ^ ((e w x z : ℤˣ) : ℤ) = q ^ ((e w x y : ℤˣ) : ℤ)
    rw [h.near w x y z wx wy wz h1]

end WeakSystem

/-- **Finite quotients, from the weak axioms.** The assumptions are those of
`exists_index_two_of_twists`, and the infinite products can be found in a subgroup `N`. Let `Q` be a
finite group that is generated by elements `s i`, and let there be labels for every `s i` in every
system. Then there is a homomorphism to `Q` that maps `N` onto `Q` and is trivial on every element
that fixes almost all `b n`. -/
theorem exists_hom_of_twists {G : Type*} [Group G] {W : ℕ → Type*} [∀ n, MulAction G (W n)]
    (P : ∀ n, WeakSystem G (W n)) (a b : ∀ n, W n) (hab : ∀ n, a n ≠ b n) (Ta Tb : ℕ → G)
    (ha : ∀ n, Ta n • a n = a n) (hb : ∀ n, Tb n • b n = b n)
    (ua : ∀ n R, ∃ m : ℕ, R < (P n).d (a n) (b n) (Ta n ^ m • b n))
    (ub : ∀ n R, ∃ m : ℕ, R < (P n).d (b n) (a n) (Tb n ^ m • a n)) (N : Subgroup G)
    (hprod : ∀ f : ℕ → G, (∀ n, f n ∈ Subgroup.closure ({Ta n, Tb n} : Set G)) →
      ∃ F ∈ N, ∀ n, F • b n = f n • b n)
    {Q : Type*} [Group Q] [Finite Q] {m : ℕ} (s : Fin m → Q)
    (hs : ∀ n i, ∃ c, (P n).Labels (s i) c) (hQ : Subgroup.closure (Set.range s) = ⊤) :
    ∃ ρ : G →* Q, (∀ q, ∃ F ∈ N, ρ F = q) ∧
      ∀ h : G, (∃ N₀, ∀ n, N₀ ≤ n → h • b n = b n) → ρ h = 1 := by
  classical
  have fixes : ∀ (n : ℕ) (T : G) (x : W n), T • x = x → ∀ m : ℕ, T ^ m • x = x := by
    intro n T x h m
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, h, ih]
  have moved : ∀ (n : ℕ) (T : G) (x y : W n), T • x = x → y ≠ x → ∀ m : ℕ, T ^ m • y ≠ x := by
    intro n T x y h hy m he
    apply hy
    apply smul_left_cancel (T ^ m)
    rw [he, fixes n T x h m]
  have h := fun n => (P n).toStrong.exists_levels (hab n) (ha n) (hb n)
    (fun R => (ua n R).imp fun m hm =>
      lt_of_lt_of_le hm ((P n).le_D (hab n).symm (moved n _ _ _ (ha n) (hab n).symm m)))
    (fun R => (ub n R).imp fun m hm =>
      lt_of_lt_of_le hm ((P n).le_D (hab n) (moved n _ _ _ (hb n) (hab n) m)))
    (k := 2 * n + 1) ⟨n, rfl⟩
  choose f ℓ hf hℓ inj hw using h
  choose c hc using hs
  -- the levels of the `r`-th word, one for every generator, and the labels at a level `l`
  let Λ : ℕ → ℕ → Set ℕ := fun n r => {l | ∃ i : Fin m, l = ℓ n i r}
  let g : ∀ n, ℕ → ℕ → W n → W n → W n → Q := fun n r l =>
    if h : ∃ i : Fin m, l = ℓ n i r then c n h.choose else fun _ _ _ => 1
  have hΛ : ∀ n r, ∀ l ∈ Λ n r, 2 * (P n).toStrong.t < l := fun n r l hl => by
    obtain ⟨i, rfl⟩ := hl
    exact hℓ n i r
  have hg : ∀ n r l, l ∈ Λ n r → ∃ i, g n r l = c n i := fun n r l hl => by
    have h : ∃ i : Fin m, l = ℓ n i r := hl
    exact ⟨h.choose, dif_pos h⟩
  have hgs : ∀ n r (i : Fin m), r < n → g n r (ℓ n i r) = c n i := by
    intro n r i hr
    have h : ∃ i' : Fin m, ℓ n i r = ℓ n i' r := ⟨i, rfl⟩
    have h1 : i = h.choose := Fin.ext (inj n i r h.choose r (by omega) (by omega) h.choose_spec).1
    have h2 : g n r (ℓ n i r) = c n h.choose := dif_pos h
    rw [h2, ← h1]
  have hge : ∀ n r l (γ : G) (w x y : W n), g n r l (γ • w) (γ • x) (γ • y) = g n r l w x y := by
    intro n r l γ w x y
    by_cases h : ∃ i : Fin m, l = ℓ n i r
    · have h1 : g n r l = c n h.choose := dif_pos h
      rw [h1]
      exact (hc n _).equiv γ w x y
    · have h1 : ∀ u v v', g n r l u v v' = 1 := fun u v v' =>
        congrFun (congrFun (congrFun (dif_neg h : g n r l = fun _ _ _ => 1) u) v) v'
      rw [h1, h1]
  -- they are labels for the corrected distances
  have big : ∀ n r (w x y : W n), w ≠ x → w ≠ y → (P n).toStrong.d w x y ∈ Λ n r →
      18 * (P n).c < (P n).d w x y := fun n r w x y wx wy h => by
    have h1 : 2 * (11 * (P n).c) < (P n).D w x y := hΛ n r _ h
    have h2 := (P n).D_le wx.symm wy.symm
    omega
  have hf : ∀ n r, (P n).toStrong.Labels (Λ n r)
      fun w x y => g n r ((P n).toStrong.d w x y) w x y := by
    intro n r
    refine ⟨fun γ w x y => ?_, fun w x y wx wy h => ?_, fun w x y z wx wy wz h h1 => ?_⟩
    · change g n r ((P n).toStrong.d (γ • w) (γ • x) (γ • y)) (γ • w) (γ • x) (γ • y) =
        g n r ((P n).toStrong.d w x y) w x y
      rw [(P n).toStrong.equiv]
      exact hge n r _ γ w x y
    · change g n r ((P n).toStrong.d w x y) w x y * g n r ((P n).toStrong.d w y x) w y x = 1
      have h2 := big n r w x y wx wy h
      obtain ⟨i, e⟩ := hg n r _ h
      rw [(P n).toStrong.symm w y x, e, (hc n i).back w x y wx wy (by omega), mul_inv_cancel]
    · change g n r ((P n).toStrong.d w x z) w x z = g n r ((P n).toStrong.d w x y) w x y
      have h2 := big n r w x y wx wy h
      have h3 : (P n).D w y z ≤ 11 * (P n).c := h1.le wz
      have h4 := (P n).le_D wy.symm wz.symm
      have h5 : (P n).toStrong.d w x z = (P n).toStrong.d w x y := by
        rw [(P n).toStrong.symm w x z, ← h1 x wx.symm, (P n).toStrong.symm w y x]
      obtain ⟨i, e⟩ := hg n r _ h
      rw [h5, e]
      exact (hc n i).near w x y z wx wy wz (by omega)
  obtain ⟨ρ, h1, h2⟩ := exists_hom_of_words (fun n => (P n).toStrong) b Λ _ hf hΛ
    (fun n r r' l hr hr' hl hl' => by
      obtain ⟨i, hi⟩ := hl
      obtain ⟨i', hi'⟩ := hl'
      exact (inj n i r i' r' (by omega) (by omega) (hi.symm.trans hi')).2)
  refine ⟨ρ, ?_, h2⟩
  have hgen : ∀ i, s i ∈ N.map ρ := by
    intro i
    obtain ⟨F, hF, hFf⟩ := hprod (fun n => f n i) fun n => hf n i
    have h3 : ρ F = s i ∨ ρ F = (s i)⁻¹ := h1 F (fun q => q = s i ∨ q = (s i)⁻¹) fun n r hr => by
      obtain ⟨w, w1, w2⟩ := hw n i r (by omega) (Λ n r)
        (fun l hl => by
          obtain ⟨i', hi'⟩ := hl
          exact ⟨i', hi'⟩) ⟨i, rfl⟩
      have h4 : (P n).toStrong.word (Λ n r) (fun w x y => g n r ((P n).toStrong.d w x y) w x y)
          (b n) (F • b n) = c n i w (b n) (f n i • b n) := by
        have h5 : F • b n = f n i • b n := hFf n
        rw [h5, (P n).toStrong.word_eq (hΛ n r) _ w1, List.map_singleton, List.prod_singleton]
        change g n r ((P n).toStrong.d w (b n) (f n i • b n)) w (b n) (f n i • b n) = _
        rw [w2, hgs n r i hr]
      exact ((hc n i).mem w (b n) (f n i • b n)).imp h4.trans h4.trans
    have h4 : ρ F ∈ N.map ρ := Subgroup.mem_map_of_mem ρ hF
    rcases h3 with h3 | h3
    · rwa [h3] at h4
    · rw [h3] at h4
      exact inv_mem_iff.1 h4
  intro q
  have h3 : Subgroup.closure (Set.range s) ≤ N.map ρ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have h4 : q ∈ N.map ρ := h3 (by rw [hQ]; exact Subgroup.mem_top q)
  exact Subgroup.mem_map.1 h4

end GroupApproximation.LochNess.Twist

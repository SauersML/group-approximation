import GroupApproximation.StrictCat.Maps

/-!
# Closed parts of a complex

A set `S` of basis elements of `K` that contains the boundaries of its elements is again a complex
with a basis (`DirCx.part`). It is good if `K` is good (`DirCx.part_good`), because the atom of an
element of `S` lies in `S`. If `L` is a closed part of `K` and not all of `K`, then there is a
closed part of `K` with exactly one element more than `L` (`DirCx.Incl.exists_step`): add an
element of the smallest dimension that is missing.

The notions are R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237, sections 2
and 3.
-/

set_option autoImplicit false

namespace Simpson

namespace DirCx

/-! ### Arrows that lie in a part -/

section Push

variable {L K : DirCx} (i : Incl L K)

/-- An arrow of `νK` that is zero outside of `L` comes from `νL`. -/
theorem Incl.exists_push_of_zero (x : K.Cell)
    (h0 : ∀ e c, c ∉ Set.range i.toFun → x.x e c = 0) : ∃ y : L.Cell, i.push y = x := by
  refine ⟨⟨fun e a => x.x e (i.toFun a), fun e => ?_, fun e a => ?_⟩, cell_eq fun e c => ?_⟩
  · refine Eq.trans ?_ (x.aug e)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_of_injective i.toFun i.inj _ _ (fun c hc => ?_) fun a => ?_
    · rw [h0 e c hc, ite_self]
    · rw [i.dim_eq]
  · refine Eq.trans ?_ (x.bdry e (i.toFun a))
    refine Fintype.sum_of_injective i.toFun i.inj _ _ (fun c hc => ?_) fun b => ?_
    · rw [h0 e c hc, Nat.cast_zero, zero_mul]
    · rw [i.d_eq]
  · by_cases hc : c ∈ Set.range i.toFun
    · obtain ⟨a, rfl⟩ := hc
      exact i.push_f _ e a
    · rw [i.push_out _ e hc, h0 e c hc]

/-- An inclusion that reaches every element has an inverse. -/
theorem Incl.exists_inverse (h : Function.Surjective i.toFun) :
    ∃ j : Incl K L, i.trans j = Incl.refl L ∧ j.trans i = Incl.refl K := by
  choose j hj using h
  have hj' : ∀ a, j (i.toFun a) = a := fun a => i.inj (hj _)
  exact ⟨{ toFun := j
           inj := fun c c' e => by rw [← hj c, e, hj]
           dim_eq := fun c => by rw [← i.dim_eq, hj]
           bd_eq := fun e c c' => by rw [← i.bd_eq, hj, hj]
           closed := fun _ _ a _ => ⟨i.toFun a, hj' a⟩ },
    Incl.ext' hj', Incl.ext' hj⟩

end Push

/-! ### The part on a closed set -/

variable {K : DirCx} {S : Finset K.B}

variable (K S) in
/-- The part of `K` on a set of basis elements that contains the boundaries of its elements. -/
def part (hS : ∀ e b a, b ∈ S → K.bd e b a ≠ 0 → a ∈ S) : DirCx where
  B := {b // b ∈ S}
  dim b := K.dim b.1
  bd e b a := K.bd e b.1 a.1
  bd_dim e b a := K.bd_dim e b.1 a.1
  bd_disj b a := K.bd_disj b.1 a.1
  bd_bd c a := by
    refine Eq.trans ?_ (K.bd_bd c.1 a.1)
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun b hb => ?_)
      fun _ => rfl
    have h (e : Bool) : K.bd e c.1 b = 0 :=
      Classical.byContradiction fun h => hb ⟨⟨b, hS e c.1 b c.2 h⟩, rfl⟩
    rw [h, h, sub_self, zero_mul]
  aug b hb := by
    have key (e : Bool) : ∑ a : {a // a ∈ S}, K.bd e b.1 a.1 = ∑ a, K.bd e b.1 a :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun a ha => Classical.byContradiction fun h => ha ⟨⟨a, hS e b.1 a b.2 h⟩, rfl⟩)
        fun _ => rfl
    exact (key true).trans ((K.aug b.1 hb).trans (key false).symm)

variable (hS : ∀ e b a, b ∈ S → K.bd e b a ≠ 0 → a ∈ S)

/-- The inclusion of a part. -/
def partIncl : Incl (K.part S hS) K where
  toFun b := b.1
  inj := Subtype.val_injective
  dim_eq _ := rfl
  bd_eq _ _ _ := rfl
  closed e a c h := ⟨⟨c, hS e a.1 c a.2 h⟩, rfl⟩

/-- An inclusion whose values lie in the part. -/
def Incl.toPart {L : DirCx} (i : Incl L K) (h : ∀ a, i.toFun a ∈ S) :
    Incl L (K.part S hS) where
  toFun a := ⟨i.toFun a, h a⟩
  inj _ _ e := i.inj (congrArg Subtype.val e)
  dim_eq a := i.dim_eq a
  bd_eq e a a' := i.bd_eq e a a'
  closed e a c hc := by
    obtain ⟨a', ha'⟩ := i.closed e a c.1 hc
    exact ⟨a', Subtype.ext ha'⟩

include hS

theorem low_mem {b : K.B} (hb : b ∈ S) (e : Bool) (j : ℕ) {a : K.B}
    (h : K.low b e j a ≠ 0) : a ∈ S := by
  induction j generalizing a with
  | zero =>
    rw [low_zero] at h
    have hab : a = b := by
      by_contra hne
      exact h (if_neg hne)
    rw [hab]
    exact hb
  | succ j ih =>
    cases e
    · rw [low_succ_false] at h
      obtain ⟨c, hc, hca⟩ := exists_of_bdz_neg (u := K.low b false j) (a := a) (by omega)
      exact hS false c a (ih hc) hca
    · rw [low_succ_true] at h
      obtain ⟨c, hc, hca⟩ := exists_of_bdz_pos (u := K.low b true j) (a := a) (by omega)
      exact hS true c a (ih hc) hca

/-- The atom of an element of a closed set lies in the set. -/
theorem atomX_mem {b : K.B} (hb : b ∈ S) (e : Bool) {a : K.B} (h : K.atomX b e a ≠ 0) :
    a ∈ S := by
  rcases Nat.lt_or_ge (K.dim b) (K.dim a) with hd | hd
  · exact absurd (atomX_gt e hd) h
  · rw [atomX, if_pos hd] at h
    exact low_mem hS hb e _ h

/-- A closed part of a good complex is good. -/
theorem part_good (hK : K.Good) : (K.part S hS).Good where
  pos e b hb := by
    obtain ⟨a, ha⟩ := hK.pos e b.1 hb
    exact ⟨⟨a, hS e b.1 a b.2 ha⟩, ha⟩
  order := by
    obtain ⟨r, hr⟩ := hK.order
    exact ⟨fun b => r b.1, fun a b => hr a.1 b.1⟩
  unital e b := by
    obtain ⟨y, hy⟩ := (partIncl hS).exists_push_of_zero (atom hK b.1) fun e c hc =>
      Classical.byContradiction fun h => hc ⟨⟨c, atomX_mem hS b.2 e h⟩, rfl⟩
    have hx (e : Bool) (a : (K.part S hS).B) : y.x e a = K.atomX b.1 e a.1 :=
      ((partIncl hS).push_f y e a).symm.trans (congrFun (congrFun (congrArg Cell.x hy) e) _)
    have hy' : IsAtom y b := by
      refine ⟨fun e a h => (hx e a).trans (atomX_gt e h), fun e a h => ?_, fun a h => ?_⟩
      · refine (hx e a).trans ((atomX_top e h).trans ?_)
        by_cases hab : a = b
        · rw [if_pos hab, if_pos (congrArg Subtype.val hab)]
        · rw [if_neg hab, if_neg fun h' => hab (Subtype.ext h')]
      · rw [hx, hx]
        exact (atomX_disj h).symm
    exact hy'.unital e

omit hS

/-! ### One element more -/

/-- If something is missing, there is a closed part with exactly one element more. -/
theorem Incl.exists_step {L : DirCx} (i : Incl L K) (hK : K.Good)
    (h : ¬Function.Surjective i.toFun) :
    ∃ (M : DirCx) (_ : M.Good) (i' : Incl L M) (j : Incl M K) (b : M.B),
      (∀ a, a ∈ Set.range i'.toFun ↔ a ≠ b) ∧ i'.trans j = i ∧
        Fintype.card M.B = Fintype.card L.B + 1 := by
  classical
  obtain ⟨b₀, hb₀⟩ := not_forall.1 h
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c => c ∉ Set.range i.toFun) K.dim
    ⟨b₀, Finset.mem_filter.2 ⟨Finset.mem_univ b₀, hb₀⟩⟩
  have hbi : b ∉ Set.range i.toFun := (Finset.mem_filter.1 hb).2
  obtain ⟨S, hmem, hcard⟩ : ∃ S : Finset K.B, (∀ c, c ∈ S ↔ c = b ∨ c ∈ Set.range i.toFun) ∧
      S.card = Fintype.card L.B + 1 := by
    have hmap : ∀ c : K.B, c ∈ Finset.univ.map ⟨i.toFun, i.inj⟩ ↔ c ∈ Set.range i.toFun := by
      intro c
      constructor
      · intro hc
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hc
        exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩
    refine ⟨insert b (Finset.univ.map ⟨i.toFun, i.inj⟩), fun c => ?_, ?_⟩
    · rw [Finset.mem_insert, hmap]
    · rw [Finset.card_insert_of_notMem fun hc => hbi ((hmap b).1 hc), Finset.card_map,
        Finset.card_univ]
  have hS : ∀ e c a, c ∈ S → K.bd e c a ≠ 0 → a ∈ S := by
    intro e c a hc hca
    by_contra haS
    have ha : a ∉ Set.range i.toFun := fun ha => haS ((hmem a).2 (Or.inr ha))
    rcases (hmem c).1 hc with rfl | ⟨a', rfl⟩
    · have h1 := K.bd_dim e _ _ hca
      have h2 := hmin a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
      omega
    · exact ha (i.closed e a' a hca)
  refine ⟨K.part S hS, part_good hS hK, i.toPart hS fun a => (hmem _).2 (Or.inr ⟨a, rfl⟩),
    partIncl hS, ⟨b, (hmem b).2 (Or.inl rfl)⟩, fun a => ⟨?_, fun hab => ?_⟩,
    Incl.ext' fun _ => rfl, (Fintype.card_coe S).trans hcard⟩
  · rintro ⟨a', rfl⟩ hab
    exact hbi ⟨a', congrArg Subtype.val hab⟩
  · rcases (hmem a.1).1 a.2 with h1 | ⟨a', ha'⟩
    · exact absurd (Subtype.ext h1) hab
    · exact ⟨a', Subtype.ext ha'⟩

end DirCx

end Simpson

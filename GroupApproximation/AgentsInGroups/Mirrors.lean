import GroupApproximation.AgentsInGroups.SelfKnowledge

/-!
# Agents in groups, Theorems 2 and 3: when there are mirrors, and when there are none

* `oneMarkIsNotEnough`: if the group is not abelian and any two marks commute, some place has a
  mirror. The reason is a symmetry: conjugation by an element that commutes with all marks.
* `generatingMarksAreEnough`: if the marks generate the group, an agent can build every place.
* `enoughRoom`: if the marks can make small movements everywhere in a space on which the group acts,
  no place has a mirror. By asking which movements commute, an agent finds out what its place does
  to the open sets.
-/

namespace AgentsInGroups

open Encodable

section Marks

variable {G : Type*} [Group G] {n k : ℕ} {s : Fin n → G} {c : Fin k → G}

/-! ## Theorem 2 -/

/-- A symmetry of the group that fixes the marks and moves `p` gives a mirror of `p`. -/
theorem hasMirror_of_mulEquiv (φ : G ≃* G) (hφ : ∀ i, φ (c i) = c i) {p : G} (hp : φ p ≠ p) :
    HasMirror c p := by
  refine ⟨φ p, hp, fun q => ?_⟩
  have h : φ (value (fun o : Option (Fin k) => o.elim p c) q) =
      value (fun o : Option (Fin k) => o.elim (φ p) c) q := by
    refine (map_value φ.toMonoidHom (fun o : Option (Fin k) => o.elim p c) q).trans ?_
    congr 1
    funext o
    cases o with
    | none => rfl
    | some i => exact hφ i
  change value (fun o : Option (Fin k) => o.elim (φ p) c) q = 1 ↔
    value (fun o : Option (Fin k) => o.elim p c) q = 1
  rw [← h]
  exact map_eq_one_iff φ φ.injective

/-- If `z` commutes with all marks and not with `g`, then `g` and `z g z⁻¹` are mirrors. -/
theorem hasMirror_of_commute {z g : G} (hz : ∀ i, z * c i = c i * z) (hzg : z * g ≠ g * z) :
    HasMirror c g :=
  hasMirror_of_mulEquiv (MulAut.conj z) (fun i => mul_inv_eq_iff_eq_mul.2 (hz i))
    fun h => hzg (mul_inv_eq_iff_eq_mul.1 h)

theorem FindsItself.namesItselfInTheLimit (h : FindsItself s c) : NamesItselfInTheLimit s c := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun g => ?_⟩
  obtain ⟨v, hv, h⟩ := he g
  exact ⟨v, hv, h.endsWith⟩

/-- **Theorem 2.** One mark is never enough in a group that is not abelian. -/
theorem oneMarkIsNotEnough : OneMarkIsNotEnough s c := by
  rintro ⟨a, b, hab⟩ hc
  have h : ∃ p, HasMirror c p := by
    by_cases hz : ∃ i g, c i * g ≠ g * c i
    · obtain ⟨i, g, hg⟩ := hz
      exact ⟨g, hasMirror_of_commute (hc i) hg⟩
    · have hz' : ∀ i g, c i * g = g * c i := fun i g => by_contra fun h => hz ⟨i, g, h⟩
      exact ⟨b, hasMirror_of_commute (fun i => (hz' i a).symm) hab⟩
  obtain ⟨p, hp⟩ := h
  have h₁ : ¬ NamesItselfInTheLimit s c := fun h => h.not_hasMirror p hp
  exact ⟨⟨p, hp⟩, fun h => h₁ h.namesItselfInTheLimit, h₁⟩

/-- A word in the marks, read as a part of a question. -/
def lift (u : Word (Fin k)) : Question k := u.map fun l => (some l.1, l.2)

@[simp] theorem value_lift (f : Option (Fin k) → G) (u : Word (Fin k)) :
    value f (lift u) = value (fun i => f (some i)) u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    change (if l.2 then f (some l.1) else (f (some l.1))⁻¹) * value f (lift u) = _
    rw [ih, value_cons]

theorem primrec_lift : Primrec (lift : Word (Fin k) → Question k) :=
  (Primrec.list_map Primrec.id ((Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

/-- **Theorem 2, second part.** If the marks generate the group, the descriptions "`x = u`", for all
words `u` in the marks, are a list of descriptions of all places. -/
theorem generatingMarksAreEnough : GeneratingMarksAreEnough s c := by
  intro hs hc
  apply HasListOfDescriptions.findsItself
  choose m hm using fun i => hs (c i)
  have hname : ∀ u : Word (Fin k),
      value s (put (fun o : Option (Fin k) => o.elim [] m) (lift u)) = value c u := by
    intro u
    rw [value_put, value_lift]
    congr 1
    funext i
    exact hm i
  have hL : Computable fun i : ℕ => ((put (fun o : Option (Fin k) => o.elim [] m)
      (lift (wordAt (Fin k) i)),
      [((none, true) :: back (lift (wordAt (Fin k) i)), true)]) : Name n × Description k) := by
    have h₁ : Primrec fun i : ℕ => lift (wordAt (Fin k) i) := primrec_lift.comp primrec_wordAt
    exact (((primrec_put_elim m).comp ((Primrec.const []).pair h₁)).pair
      (Primrec.list_cons.comp ((Primrec.list_cons.comp (Primrec.const (none, true))
        (primrec_back.comp h₁)).pair (Primrec.const true)) (Primrec.const []))).to_comp
  refine ⟨_, hL, fun g => ?_, fun i g => ?_⟩
  · obtain ⟨u, hu⟩ := exists_word (f := c) (g := g) (by
      change g ∈ marked c
      rw [hc]
      exact Subgroup.mem_top g)
    refine ⟨encode u, ?_⟩
    change value s (put (fun o : Option (Fin k) => o.elim [] m)
      (lift (wordAt (Fin k) (encode u)))) = g
    rw [hname, wordAt_encode, hu]
  · change TrueAt c [((none, true) :: back (lift (wordAt (Fin k) i)), true)] g ↔
      g = value s (put (fun o : Option (Fin k) => o.elim [] m) (lift (wordAt (Fin k) i)))
    rw [hname]
    generalize wordAt (Fin k) i = u
    have h₁ : value (fun o : Option (Fin k) => o.elim g c) ((none, true) :: back (lift u)) =
        g * (value c u)⁻¹ := by
      rw [value_cons, value_back, value_lift]
      rfl
    have h₂ : TrueAt c [((none, true) :: back (lift u), true)] g ↔
        Yes c g ((none, true) :: back (lift u)) := by
      simp [TrueAt]
    rw [h₂, Yes, h₁, mul_inv_eq_one]

end Marks

/-! ## Theorem 3 -/

section Room

variable {G : Type*} [Group G] {n k : ℕ} {s : Fin n → G} {c : Fin k → G}

/-- The movement `g h g⁻¹` as a part of a question, for a word `u` in the marks that spells `h`. -/
def conjWord (u : Word (Fin k)) : Question k := (none, true) :: (lift u ++ [(none, false)])

theorem value_conjWord (g : G) (u : Word (Fin k)) :
    value (fun o : Option (Fin k) => o.elim g c) (conjWord u) = g * value c u * g⁻¹ := by
  rw [conjWord, value_cons, value_append, value_lift, value_cons, value_nil, mul_one, mul_assoc]
  rfl

/-- "`x h x⁻¹` commutes with `h'`" is a question, if `h` and `h'` can be built from the marks. So
mirrors give the same answer to it. -/
theorem commute_iff_of_mirror {p p' h h' : G} (hq : ∀ q : Question k, Yes c p' q ↔ Yes c p q)
    (hh : h ∈ marked c) (hh' : h' ∈ marked c) :
    Commute (p' * h * p'⁻¹) h' ↔ Commute (p * h * p⁻¹) h' := by
  obtain ⟨u, rfl⟩ := exists_word hh
  obtain ⟨u', rfl⟩ := exists_word hh'
  have key : ∀ g : G, Yes c g ((conjWord u ++ lift u') ++ back (lift u' ++ conjWord u)) ↔
      Commute (g * value c u * g⁻¹) (value c u') := by
    intro g
    have h₁ : value (fun o : Option (Fin k) => o.elim g c) (lift u') = value c u' :=
      value_lift _ u'
    rw [Yes, value_append, value_back, mul_inv_eq_one, value_append, value_append,
      value_conjWord, h₁]
    exact Iff.rfl
  rw [← key p', ← key p]
  exact hq _

/-- "`x h x⁻¹ = h'`" is a question, if `h` and `h'` can be built from the marks. -/
theorem conj_eq_iff_of_mirror {p p' h h' : G} (hq : ∀ q : Question k, Yes c p' q ↔ Yes c p q)
    (hh : h ∈ marked c) (hh' : h' ∈ marked c) : p' * h * p'⁻¹ = h' ↔ p * h * p⁻¹ = h' := by
  obtain ⟨u, rfl⟩ := exists_word hh
  obtain ⟨u', rfl⟩ := exists_word hh'
  have key : ∀ g : G, Yes c g (conjWord u ++ back (lift u')) ↔
      g * value c u * g⁻¹ = value c u' := by
    intro g
    have h₁ : value (fun o : Option (Fin k) => o.elim g c) (lift u') = value c u' :=
      value_lift _ u'
    rw [Yes, value_append, value_back, mul_inv_eq_one, value_conjWord, h₁]
  rw [← key p', ← key p]
  exact hq _

variable {X : Type*} [MulAction G X]

/-- The element `h` moves points of `U` only. -/
def MovesOnly (U : Set X) (h : G) : Prop := ∀ x ∉ U, h • x = x

variable [FaithfulSMul G X]

/-- A nontrivial element that moves points of `U` only moves some point of `U`. -/
theorem MovesOnly.exists_moved {U : Set X} {h : G} (hU : MovesOnly U h) (h1 : h ≠ 1) :
    ∃ y ∈ U, h • y ≠ y := by
  by_contra H
  refine h1 (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => ?_)
  rw [one_smul]
  by_contra hx
  exact H ⟨x, by_contra fun hxU => hx (hU x hxU), hx⟩

/-- If `g` takes no point of `A` into `B`, a movement in `A`, carried over by `g`, commutes with
every movement in `B`. -/
theorem commute_of_disjoint {A B : Set X} {g h h' : G} (hg : ∀ x ∈ A, g • x ∉ B)
    (hA : MovesOnly A h) (hB : MovesOnly B h') : Commute (g * h * g⁻¹) h' := by
  have hk : ∀ x ∈ B, (g * h * g⁻¹) • x = x := by
    intro x hx
    have hx' : g⁻¹ • x ∉ A := fun hxA => hg _ hxA (by rwa [smul_inv_smul])
    rw [mul_smul, mul_smul, hA _ hx', smul_inv_smul]
  generalize g * h * g⁻¹ = f at hk ⊢
  change f * h' = h' * f
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => ?_
  rw [mul_smul, mul_smul]
  by_cases hx : x ∈ B
  · have hx' : h' • x ∈ B := by
      by_contra h₁
      have h₂ : h' • x = x := smul_left_cancel h' (hB _ h₁)
      exact h₁ (by rwa [h₂])
    rw [hk x hx, hk _ hx']
  · have hx' : f • x ∉ B := by
      intro h₁
      have h₂ : f • x = x := smul_left_cancel f (hk _ h₁)
      exact hx (by rwa [h₂] at h₁)
    rw [hB x hx, hB _ hx']

variable [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X]

/-- If `g` takes some point of the open set `A` into the open set `B`, a movement in `A` and a
movement in `B` can be found that show it. -/
theorem exists_not_commute (hroom : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ h ∈ marked c, h ≠ 1 ∧ ∀ x ∉ U, h • x = x)
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {g : G} {x₀ : X} (hx₀ : x₀ ∈ A)
    (hgx₀ : g • x₀ ∈ B) :
    ∃ h ∈ marked c, ∃ h' ∈ marked c, MovesOnly A h ∧ MovesOnly B h' ∧
      ¬ Commute (g * h * g⁻¹) h' := by
  obtain ⟨h, hh, h1, hU⟩ := hroom (A ∩ (fun x => g • x) ⁻¹' B)
    (hA.inter (hB.preimage (continuous_const_smul g))) ⟨x₀, hx₀, hgx₀⟩
  obtain ⟨y, hyU, hy⟩ := MovesOnly.exists_moved hU h1
  have hk : (g * h * g⁻¹) • (g • y) ≠ g • y := by
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact fun H => hy (smul_left_cancel g H)
  obtain ⟨V, V', hV, hV', hyV, hyV', hVV'⟩ := t2_separation hk
  -- near `g • y` the movement `g h g⁻¹` takes a small set `W` off itself
  obtain ⟨h', hh', h1', hW⟩ := hroom (B ∩ (V' ∩ (fun x => (g * h * g⁻¹) • x) ⁻¹' V))
    (hB.inter (hV'.inter (hV.preimage (continuous_const_smul _))))
    ⟨g • y, hyU.2, hyV', hyV⟩
  obtain ⟨y', hyW, hy'⟩ := MovesOnly.exists_moved hW h1'
  refine ⟨h, hh, h', hh', fun x hx => hU x fun H => hx H.1, fun x hx => hW x fun H => hx H.1,
    fun hc => hy' (smul_left_cancel (g * h * g⁻¹) ?_)⟩
  have hout : (g * h * g⁻¹) • y' ∉ B ∩ (V' ∩ (fun x => (g * h * g⁻¹) • x) ⁻¹' V) :=
    fun H => Set.disjoint_left.1 hVV' hyW.2.2 H.2.1
  calc (g * h * g⁻¹) • (h' • y') = h' • ((g * h * g⁻¹) • y') := by
        rw [← mul_smul, ← mul_smul, hc.eq]
    _ = (g * h * g⁻¹) • y' := hW _ hout

/-- **Theorem 3.** With enough room to look around no place has a mirror. -/
theorem not_hasMirror_of_room (hroom : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ h ∈ marked c, h ≠ 1 ∧ ∀ x ∉ U, h • x = x) (p : G) : ¬ HasMirror c p := by
  rintro ⟨p', hne, hq⟩
  obtain ⟨y, hy⟩ : ∃ y : X, p • y ≠ p' • y := by
    by_contra H
    refine hne (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => ?_)
    by_contra hx
    exact H ⟨x, fun h => hx h.symm⟩
  obtain ⟨B, B', hB, hB', hyB, hyB', hBB'⟩ := t2_separation hy
  -- `A` is a neighbourhood of `y` that `p` takes into `B` and `p'` into `B'`
  obtain ⟨h, hh, h', hh', hA, hB₁, hc⟩ := exists_not_commute hroom
    (A := (fun x => p • x) ⁻¹' B ∩ (fun x => p' • x) ⁻¹' B')
    ((hB.preimage (continuous_const_smul p)).inter (hB'.preimage (continuous_const_smul p')))
    hB' (g := p') (x₀ := y) ⟨hyB, hyB'⟩ hyB'
  refine hc ((commute_iff_of_mirror hq hh hh').2 (commute_of_disjoint (fun x hx hx' => ?_) hA hB₁))
  exact Set.disjoint_left.1 hBB' hx.1 hx'

theorem enoughRoom : EnoughRoom s c X := by
  intro hs hm hroom
  have h := not_hasMirror_of_room (c := c) hroom
  exact ⟨h, namesItselfInTheLimit hs hm h⟩

end Room

end AgentsInGroups

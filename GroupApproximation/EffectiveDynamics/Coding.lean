import GroupApproximation.EffectiveDynamics.Cantor
import GroupApproximation.EffectiveDynamics.Words

/-!
# Subshifts with an enumerable list of forbidden patterns are effective

* `isEDS_of_coding`: an action on a compact space is an effective dynamical system if its points
  can be written as sequences of zeros and ones such that the set of these sequences is given by
  an enumerable list of forbidden patterns and every generator only moves coordinates.
* `ofForbidden`: the subshift that is given by a set of forbidden patterns.
* `isEffective_ofForbidden`: it is effective if the word problem is decidable and a program lists
  the patterns. This is the well-known description of effective subshifts.
-/

namespace EffectiveDynamics

open Encodable

/-- **A criterion for effective dynamical systems in dimension zero.** -/
theorem isEDS_of_coding {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] {Bad : List (ℕ × Bool) → Prop} (hBad : REPred Bad) (ψ : X → ℕ → Bool)
    (hc : Continuous ψ) (hi : Function.Injective ψ)
    (hr : ∀ z, z ∈ Set.range ψ ↔ ∀ c, Bad c → ∃ q ∈ c, z q.1 ≠ q.2)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hτ : ∀ g ∈ S, ∃ τ : ℕ → ℕ, Primrec τ ∧ ∀ x n, ψ (g • x) n = ψ x (τ n)) : IsEDS G X := by
  have he : Topology.IsEmbedding ψ := (hc.isClosedEmbedding hi).toIsEmbedding
  have hval : ∀ x, (he.toHomeomorph x).1 = ψ x := fun _ => rfl
  refine ⟨ℕ → Bool, cantorMetric, cantor, Set.range ψ, he.toHomeomorph, S,
    cantor_isRecursivelyCompact hBad hr, hS, fun g hg => ?_⟩
  obtain ⟨τ, hτ1, hτ2⟩ := hτ g hg
  refine cantor_isComputableOn hτ1 fun x n => ?_
  have h1 : (he.toHomeomorph (g • he.toHomeomorph.symm x)).1 n =
      (he.toHomeomorph (he.toHomeomorph.symm x)).1 (τ n) := by
    rw [hval, hval, hτ2]
  rw [Homeomorph.apply_symm_apply] at h1
  exact h1

variable {G : Type*} [Group G] {k m : ℕ}

/-- The subshift with `m` colours that is given by the set `F` of forbidden patterns. A pattern is
a finite list of pairs `(w, a)`, which means "at the place `w` stands the colour `a`". -/
def ofForbidden (s : Fin k → G) (m : ℕ) (F : List (Word k × Fin m) → Prop) : Subshift G m where
  carrier := {y | ∀ g p, F p → ∃ q ∈ p, y (g * wordValue s q.1) ≠ q.2}
  isClosed := by
    have h : {y : G → Fin m | ∀ g p, F p → ∃ q ∈ p, y (g * wordValue s q.1) ≠ q.2} =
        ⋂ g : G, ⋂ p : {p // F p}, ⋃ q ∈ {q | q ∈ p.1},
          {y : G → Fin m | y (g * wordValue s q.1) ≠ q.2} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.forall, exists_prop]
    rw [h]
    refine isClosed_iInter fun g => isClosed_iInter fun p =>
      (List.finite_toSet p.1).isClosed_biUnion fun q _ => ?_
    exact (isClosed_discrete ({q.2}ᶜ : Set (Fin m))).preimage
      (continuous_eval (g * wordValue s q.1))
  shift_mem a y hy g p hp := by
    obtain ⟨q, hq, h⟩ := hy (a⁻¹ * g) p hp
    rw [mul_assoc] at h
    exact ⟨q, hq, h⟩

theorem mem_ofForbidden {s : Fin k → G} {F : List (Word k × Fin m) → Prop} {y : G → Fin m} :
    y ∈ (ofForbidden s m F).carrier ↔
      ∀ g p, F p → ∃ q ∈ p, y (g * wordValue s q.1) ≠ q.2 := Iff.rfl

/-! ### Configurations as sequences of zeros and ones -/

/-- The configuration `y` as a sequence: at the number of the pair `(w, a)` stands the answer to
the question whether `y` has the colour `a` at the place `w`. -/
def code (s : Fin k → G) (y : G → Fin m) (n : ℕ) : Bool :=
  ((decode₂ (Word k × Fin m) n).map fun q => decide (y (wordValue s q.1) = q.2)).getD false

variable {s : Fin k → G}

theorem code_encode (y : G → Fin m) (q : Word k × Fin m) :
    code s y (encode q) = decide (y (wordValue s q.1) = q.2) := by
  unfold code
  rw [decode₂_encode]
  rfl

theorem code_of_none (y : G → Fin m) {n : ℕ} (h : decode₂ (Word k × Fin m) n = none) :
    code s y n = false := by
  unfold code
  rw [h]
  rfl

theorem code_true_iff (y : G → Fin m) (w : Word k) (a : Fin m) :
    code s y (encode ((w, a) : Word k × Fin m)) = true ↔ y (wordValue s w) = a := by
  rw [code_encode, decide_eq_true_iff]

/-- The number of the place that is asked when the generator `i` has moved the configuration. -/
def shiftCode (m : ℕ) (i : Fin k) (n : ℕ) : ℕ :=
  ((decode₂ (Word k × Fin m) n).map fun q =>
    encode (((i, false) :: q.1, q.2) : Word k × Fin m)).getD n

theorem shiftCode_of_none {i : Fin k} {n : ℕ} (h : decode₂ (Word k × Fin m) n = none) :
    shiftCode m i n = n := by
  unfold shiftCode
  rw [h]
  rfl

theorem shiftCode_of_some {i : Fin k} {n : ℕ} {q : Word k × Fin m}
    (h : decode₂ (Word k × Fin m) n = some q) :
    shiftCode m i n = encode (((i, false) :: q.1, q.2) : Word k × Fin m) := by
  unfold shiftCode
  rw [h]
  rfl

theorem primrec_shiftCode (i : Fin k) : Primrec (shiftCode m i) := by
  have h1 : Primrec fun q : ℕ × (Word k × Fin m) =>
      encode (((i, false) :: q.2.1, q.2.2) : Word k × Fin m) :=
    Primrec.encode.comp ((Primrec.list_cons.comp (Primrec.const (i, false))
      (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))
  exact Primrec.option_getD.comp (Primrec.option_map Primrec.decode₂ h1.to₂) Primrec.id

/-- The patterns of zeros and ones that do not occur in the sequence of a configuration of the
subshift that is given by `F`. -/
def CodeBad (s : Fin k → G) (F : List (Word k × Fin m) → Prop) (c : List (ℕ × Bool)) : Prop :=
  (∃ n : ℕ, decode₂ (Word k × Fin m) n = none ∧ c = [(n, true)]) ∨
  (∃ t : Word k × Fin m × Fin m, t.2.1 ≠ t.2.2 ∧
    c = [(encode ((t.1, t.2.1) : Word k × Fin m), true),
      (encode ((t.1, t.2.2) : Word k × Fin m), true)]) ∨
  (∃ w : Word k, w = w ∧
    c = (List.finRange m).map fun a => (encode ((w, a) : Word k × Fin m), false)) ∨
  (∃ t : (Word k × Word k) × Fin m, wordValue s t.1.1 = wordValue s t.1.2 ∧
    c = [(encode ((t.1.1, t.2) : Word k × Fin m), true),
      (encode ((t.1.2, t.2) : Word k × Fin m), false)]) ∨
  (∃ t : Word k × List (Word k × Fin m), F t.2 ∧
    c = t.2.map fun q => (encode ((t.1 ++ q.1, q.2) : Word k × Fin m), true))

section Patterns

/-! A program lists each of the five kinds of patterns. The lemmas are stated for general types. -/

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem primrec_two {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) (b c : Bool) :
    Primrec fun t => [(f t, b), (g t, c)] :=
  Primrec.list_cons.comp (Primrec.pair hf (Primrec.const b))
    (Primrec.list_cons.comp (Primrec.pair hg (Primrec.const c)) (Primrec.const []))

theorem re_bad_none : REPred fun c : List (ℕ × Bool) =>
    ∃ n : ℕ, decode₂ α n = none ∧ c = [(n, true)] := by
  have h1 : PrimrecPred fun n : ℕ => decode₂ α n = none :=
    Primrec.eq.comp Primrec.decode₂ (Primrec.const none)
  have h2 : Primrec fun n : ℕ => [(n, true)] :=
    Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const true)) (Primrec.const [])
  exact re_image (re_of_primrec h1) (Primrec.to_comp h2)

theorem re_bad_colours : REPred fun c : List (ℕ × Bool) => ∃ t : α × β × β, t.2.1 ≠ t.2.2 ∧
    c = [(encode ((t.1, t.2.1) : α × β), true), (encode ((t.1, t.2.2) : α × β), true)] := by
  have h1 : PrimrecPred fun t : α × β × β => t.2.1 = t.2.2 :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec fun t : α × β × β => encode ((t.1, t.2.1) : α × β) :=
    Primrec.encode.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h3 : Primrec fun t : α × β × β => encode ((t.1, t.2.2) : α × β) :=
    Primrec.encode.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact re_image (re_of_primrec h1.not) (Primrec.to_comp (primrec_two h2 h3 true true))

theorem re_bad_empty (L : List β) : REPred fun c : List (ℕ × Bool) =>
    ∃ w : α, w = w ∧ c = L.map fun a => (encode ((w, a) : α × β), false) := by
  have h1 : REPred fun w : α => w = w := re_eq Computable.id Computable.id
  have h2 : Primrec fun q : α × β => (encode q, false) :=
    Primrec.pair Primrec.encode (Primrec.const false)
  have h3 : Primrec₂ fun (w : α) (a : β) => (encode ((w, a) : α × β), false) := h2.to₂
  exact re_image h1 (Primrec.to_comp (Primrec.list_map (Primrec.const L) h3))

theorem re_bad_places {E : α × α → Prop} (hE : REPred E) : REPred fun c : List (ℕ × Bool) =>
    ∃ t : (α × α) × β, E t.1 ∧
      c = [(encode ((t.1.1, t.2) : α × β), true), (encode ((t.1.2, t.2) : α × β), false)] := by
  have h1 : REPred fun t : (α × α) × β => E t.1 := re_comp hE Computable.fst
  have h2 : Primrec fun t : (α × α) × β => encode ((t.1.1, t.2) : α × β) :=
    Primrec.encode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h3 : Primrec fun t : (α × α) × β => encode ((t.1.2, t.2) : α × β) :=
    Primrec.encode.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact re_image h1 (Primrec.to_comp (primrec_two h2 h3 true false))

theorem re_bad_pattern {F : List (List γ × β) → Prop} (hF : REPred F) :
    REPred fun c : List (ℕ × Bool) => ∃ t : List γ × List (List γ × β), F t.2 ∧
      c = t.2.map fun q => (encode ((t.1 ++ q.1, q.2) : List γ × β), true) := by
  have h1 : REPred fun t : List γ × List (List γ × β) => F t.2 := re_comp hF Computable.snd
  have h2 : Primrec fun r : (List γ × List (List γ × β)) × (List γ × β) =>
      (r.1.1 ++ r.2.1, r.2.2) :=
    Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec fun r : (List γ × List (List γ × β)) × (List γ × β) =>
      (encode ((r.1.1 ++ r.2.1, r.2.2) : List γ × β), true) :=
    Primrec.pair (Primrec.encode.comp h2) (Primrec.const true)
  exact re_image h1 (Primrec.to_comp (Primrec.list_map Primrec.snd h3.to₂))

end Patterns

theorem re_codeBad (hW : ComputablePred fun w : Word k => wordValue s w = 1)
    {F : List (Word k × Fin m) → Prop} (hF : REPred F) : REPred (CodeBad s F) :=
  (re_or (re_bad_none (α := Word k × Fin m))
    (re_or (re_bad_colours (α := Word k) (β := Fin m))
      (re_or (re_bad_empty (α := Word k) (List.finRange m))
        (re_or (re_bad_places (β := Fin m) (re_wordValue_eq hW))
          (re_bad_pattern hF))))).of_eq fun _ => Iff.rfl

/-- A sequence of zeros and ones belongs to a configuration of the subshift if and only if it
contains none of the patterns of `CodeBad`. -/
theorem exists_code_eq_iff (hs : Subgroup.closure (Set.range s) = ⊤)
    {F : List (Word k × Fin m) → Prop} (z : ℕ → Bool) :
    (∃ y ∈ (ofForbidden s m F).carrier, code s y = z) ↔
      ∀ c, CodeBad s F c → ∃ q ∈ c, z q.1 ≠ q.2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ c hc
    rcases hc with ⟨n, hn, rfl⟩ | ⟨⟨w, a, b⟩, hab, rfl⟩ | ⟨w, -, rfl⟩ | ⟨⟨⟨w, w'⟩, a⟩, hw, rfl⟩ |
      ⟨⟨v, p⟩, hp, rfl⟩
    · exact ⟨(n, true), List.mem_singleton.2 rfl,
        fun h' => Bool.false_ne_true ((code_of_none y hn).symm.trans h')⟩
    · by_cases h : y (wordValue s w) = a
      · exact ⟨_, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)),
          fun h' => hab (h.symm.trans ((code_true_iff y w b).1 h'))⟩
      · exact ⟨_, List.mem_cons.2 (Or.inl rfl), fun h' => h ((code_true_iff y w a).1 h')⟩
    · exact ⟨_, List.mem_map.2 ⟨y (wordValue s w), List.mem_finRange _, rfl⟩,
        fun h' => Bool.false_ne_true (h'.symm.trans ((code_true_iff y w _).2 rfl))⟩
    · have hw' : wordValue s w = wordValue s w' := hw
      by_cases h : y (wordValue s w) = a
      · rw [hw'] at h
        exact ⟨_, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)),
          fun h' => Bool.false_ne_true (h'.symm.trans ((code_true_iff y w' a).2 h))⟩
      · exact ⟨_, List.mem_cons.2 (Or.inl rfl), fun h' => h ((code_true_iff y w a).1 h')⟩
    · obtain ⟨q, hq, hne⟩ := mem_ofForbidden.1 hy (wordValue s v) p hp
      refine ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, fun h' => hne ?_⟩
      rw [← wordValue_append]
      exact (code_true_iff y (v ++ q.1) q.2).1 h'
  · intro hz
    have z0 : ∀ n, decode₂ (Word k × Fin m) n = none → z n = false := by
      intro n hn
      obtain ⟨q, hq, h⟩ := hz _ (Or.inl ⟨n, hn, rfl⟩)
      rw [List.mem_singleton.1 hq] at h
      exact Bool.eq_false_of_not_eq_true h
    have z1 : ∀ (w : Word k) (a b : Fin m), z (encode ((w, a) : Word k × Fin m)) = true →
        z (encode ((w, b) : Word k × Fin m)) = true → a = b := by
      intro w a b ha hb
      by_contra hab
      obtain ⟨q, hq, h⟩ := hz _ (Or.inr (Or.inl ⟨(w, a, b), hab, rfl⟩))
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at h
        exact h ha
      · rw [List.mem_singleton.1 hq] at h
        exact h hb
    have z2 : ∀ w : Word k, ∃ a : Fin m, z (encode ((w, a) : Word k × Fin m)) = true := by
      intro w
      obtain ⟨q, hq, h⟩ := hz _ (Or.inr (Or.inr (Or.inl ⟨w, rfl, rfl⟩)))
      obtain ⟨a, -, hq⟩ := List.mem_map.1 hq
      rw [← hq] at h
      refine ⟨a, ?_⟩
      by_contra h'
      exact h (Bool.eq_false_of_not_eq_true h')
    have z3 : ∀ (w w' : Word k) (a : Fin m), wordValue s w = wordValue s w' →
        z (encode ((w, a) : Word k × Fin m)) = true →
          z (encode ((w', a) : Word k × Fin m)) = true := by
      intro w w' a hw ha
      obtain ⟨q, hq, h⟩ := hz _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨((w, w'), a), hw, rfl⟩))))
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at h
        exact absurd ha h
      · rw [List.mem_singleton.1 hq] at h
        by_contra h'
        exact h (Bool.eq_false_of_not_eq_true h')
    choose word hword using exists_word (s := s) hs
    choose col hcol using z2
    have hy : ∀ (w : Word k) (a : Fin m), z (encode ((w, a) : Word k × Fin m)) = true ↔
        col (word (wordValue s w)) = a := by
      intro w a
      constructor
      · intro h
        exact z1 _ _ _ (hcol _) (z3 w (word (wordValue s w)) a (hword _).symm h)
      · intro h
        rw [← h]
        exact z3 (word (wordValue s w)) w _ (hword _) (hcol _)
    refine ⟨fun g => col (word g), mem_ofForbidden.2 fun g p hp => ?_, funext fun n => ?_⟩
    · obtain ⟨q', hq', h⟩ := hz _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨(word g, p), hp, rfl⟩))))
      obtain ⟨q, hq, hqq⟩ := List.mem_map.1 hq'
      rw [← hqq] at h
      refine ⟨q, hq, fun h' => h ((hy (word g ++ q.1) q.2).2 ?_)⟩
      rw [wordValue_append, hword]
      exact h'
    · cases hn : decode₂ (Word k × Fin m) n with
      | none => rw [code_of_none _ hn, z0 n hn]
      | some q =>
        obtain ⟨w, a⟩ := q
        have hq : encode ((w, a) : Word k × Fin m) = n := decode₂_eq_some.1 hn
        rw [← hq]
        by_cases h : col (word (wordValue s w)) = a
        · rw [(hy w a).2 h]
          exact (code_true_iff _ w a).2 h
        · have h1 : z (encode ((w, a) : Word k × Fin m)) = false :=
            Bool.eq_false_of_not_eq_true fun h' => h ((hy w a).1 h')
          rw [h1]
          exact Bool.eq_false_of_not_eq_true fun h' => h ((code_true_iff _ w a).1 h')

/-- **If the word problem is decidable and a program lists the forbidden patterns, then the
subshift is effective.** -/
theorem isEffective_ofForbidden (hs : Subgroup.closure (Set.range s) = ⊤)
    (hW : ComputablePred fun w : Word k => wordValue s w = 1)
    {F : List (Word k × Fin m) → Prop} (hF : REPred F) : (ofForbidden s m F).IsEffective := by
  classical
  haveI : CompactSpace (ofForbidden s m F).carrier :=
    isCompact_iff_compactSpace.1 (ofForbidden s m F).isClosed.isCompact
  refine isEDS_of_coding (re_codeBad hW hF) (fun y => code s y.1) ?_ ?_ (fun z => ?_)
    (Finset.univ.image s) ?_ fun g hg => ?_
  · refine continuous_pi fun n => ?_
    cases hn : decode₂ (Word k × Fin m) n with
    | none =>
      have h : (fun y : (ofForbidden s m F).carrier => code s y.1 n) = fun _ => false :=
        funext fun y => code_of_none y.1 hn
      rw [h]
      exact continuous_const
    | some q =>
      have hq : encode q = n := decode₂_eq_some.1 hn
      have h : (fun y : (ofForbidden s m F).carrier => code s y.1 n) =
          (fun a : Fin m => decide (a = q.2)) ∘ fun y => y.1 (wordValue s q.1) := by
        funext y
        rw [← hq]
        exact code_encode y.1 q
      rw [h]
      exact continuous_of_discreteTopology.comp
        ((continuous_eval (wordValue s q.1)).comp continuous_subtype_val)
  · intro y y' h
    have h2 : code s y.1 = code s y'.1 := h
    refine Subtype.ext (funext fun g => ?_)
    obtain ⟨w, rfl⟩ := exists_word hs g
    have h1 : code s y'.1 (encode ((w, y'.1 (wordValue s w)) : Word k × Fin m)) = true :=
      (code_true_iff _ _ _).2 rfl
    rw [← h2] at h1
    exact (code_true_iff _ _ _).1 h1
  · rw [← exists_code_eq_iff hs]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y.1, y.2, hy⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨⟨y, hy⟩, h⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hs
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    refine ⟨shiftCode m i, primrec_shiftCode i, fun y n => ?_⟩
    cases hn : decode₂ (Word k × Fin m) n with
    | none =>
      rw [shiftCode_of_none hn]
      exact (code_of_none _ hn).trans (code_of_none _ hn).symm
    | some q =>
      have hq : encode q = n := decode₂_eq_some.1 hn
      rw [shiftCode_of_some hn, ← hq]
      refine (code_encode _ q).trans (Eq.trans ?_ (code_encode _ _).symm)
      change decide (y.1 ((s i)⁻¹ * wordValue s q.1) = q.2) =
        decide (y.1 (wordValue s ((i, false) :: q.1)) = q.2)
      rw [wordValue_cons, letterValue_false]

end EffectiveDynamics

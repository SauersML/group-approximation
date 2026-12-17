import GroupApproximation.AgentsInGroups.Runs

/-!
# Agents in groups, Theorem 1: what self-knowledge gives

The theorem is `selfKnowledge`. The idea of all four parts: a run depends only on the answers, and
an agent that stops has heard finitely many of them. So what it knows when it stops is a
description. Conversely an agent that asks all questions in order meets, sooner or later, every
description that is true at its place, and sooner or later it sees every difference to a place that
is not a mirror of its own.
-/

namespace AgentsInGroups

open Encodable

/-! ## Descriptions and lists of answers -/

section Fits

variable {k : ℕ}

/-- The list `h` of answers to the first questions contains every answer that the description `D`
prescribes. -/
def fits (D : Description k) (h : List Bool) : Bool :=
  D.foldr (fun d b => decide (h[encode d.1]? = some d.2) && b) true

theorem fits_iff (D : Description k) (h : List Bool) :
    fits D h = true ↔ ∀ d ∈ D, h[encode d.1]? = some d.2 := by
  induction D with
  | nil => simp [fits]
  | cons d D ih =>
    have : fits (d :: D) h = (decide (h[encode d.1]? = some d.2) && fits D h) := rfl
    rw [this, Bool.and_eq_true, ih, decide_eq_true_eq, List.forall_mem_cons]

theorem primrec_fits : Primrec fun p : Description k × List Bool => fits p.1 p.2 := by
  have h : Primrec fun p : (Description k × List Bool) × ((Question k × Bool) × Bool) =>
      (decide (p.1.2[encode p.2.1.1]? = some p.2.1.2) && p.2.2) :=
    Primrec.and.comp
      (Primrec.eq.decide.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.encode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.fst (Primrec.const true) h.to₂).of_eq fun _ => rfl

variable {G : Type*} [Group G] (c : Fin k → G) (g : G)

theorem fits_answers_iff (D : Description k) (t : ℕ) :
    fits D (answers c g t) = true ↔ TrueAt c D g ∧ ∀ d ∈ D, encode d.1 < t := by
  classical
  have key : ∀ (q : Question k) (b : Bool), (answers c g t)[encode q]? = some b ↔
      (Yes c g q ↔ b = true) ∧ encode q < t := by
    intro q b
    by_cases hd : encode q < t
    · rw [answers_getElem? c g hd, question_encode, Option.some_inj]
      cases b <;> simp [hd]
    · simp [hd]
  rw [fits_iff]
  simp only [key]
  exact ⟨fun h => ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩,
    fun h d hd => ⟨h.1 d hd, h.2 d hd⟩⟩

/-- All questions of a description have numbers below some bound. -/
theorem exists_bound (D : Description k) : ∃ N, ∀ d ∈ D, encode d.1 < N := by
  induction D with
  | nil => exact ⟨0, by simp⟩
  | cons d D ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (encode d.1 + 1), fun d' hd' => ?_⟩
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hN d' hd') (le_max_left _ _)

end Fits

/-- Writing down the values of a computable function at `0, ..., t - 1` is computable. -/
theorem computable_tabulate {α β : Type} [Primcodable α] [Primcodable β] {f : α → ℕ → β}
    (hf : Computable₂ f) : Computable₂ fun a t => (List.range t).map (f a) := by
  have h₁ : Computable fun x : (α × ℕ) × (ℕ × List β) => x.2.2 :=
    Computable.snd.comp Computable.snd
  have h₂ : Computable fun x : (α × ℕ) × (ℕ × List β) => f x.1.1 x.2.1 :=
    hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have h₃ : Computable fun x : (α × ℕ) × (ℕ × List β) => [f x.1.1 x.2.1] :=
    Computable.list_cons.comp h₂ (Computable.const [])
  have h₄ : Computable fun x : (α × ℕ) × (ℕ × List β) => x.2.2 ++ [f x.1.1 x.2.1] :=
    Computable.list_append.comp h₁ h₃
  have h₅ : Computable₂ fun (p : α × ℕ) (x : ℕ × List β) => x.2 ++ [f p.1 x.1] := h₄
  have h : Computable fun p : α × ℕ =>
      Nat.rec (motive := fun _ => List β) [] (fun i l => l ++ [f p.1 i]) p.2 :=
    Computable.nat_rec (h := fun (p : α × ℕ) (x : ℕ × List β) => x.2 ++ [f p.1 x.1])
      Computable.snd (Computable.const []) h₅
  refine h.of_eq fun p => ?_
  obtain ⟨a, t⟩ := p
  induction t with
  | zero => rfl
  | succ t ih =>
    change Nat.rec (motive := fun _ => List β) [] (fun i l => l ++ [f a i]) t ++ [f a t] =
      (List.range (t + 1)).map (f a)
    rw [List.range_succ, List.map_append]
    exact congrArg (· ++ [f a t]) ih

section Theorem1

variable {G : Type*} [Group G] {n k : ℕ} {s : Fin n → G} {c : Fin k → G} {p : G}

/-! ## Part 1: to be sure of a place -/

theorem canBeSure_of_recognisable (h : Recognisable c p) : CanBeSure c p := by
  classical
  obtain ⟨D, hD⟩ := h
  obtain ⟨N, hN⟩ := exists_bound D
  have hJ : Computable fun h : List Bool => (fits D h, decide (N ≤ h.length)) :=
    ((primrec_fits.comp ((Primrec.const D).pair Primrec.id)).pair
      (Primrec.nat_le.decide.comp (Primrec.const N) Primrec.list_length)).to_comp
  obtain ⟨e, he⟩ := exists_patient (k := k) _ hJ
  refine ⟨e, fun g => patient_stops he ⟨N, by simp⟩ fun t ht => ?_⟩
  have hNt : N ≤ t := by simpa using ht
  have h₁ : fits D (answers c g t) = true ↔ g = p := by
    rw [fits_answers_iff, hD g]
    exact ⟨fun h => h.1, fun h => ⟨h, fun d hd => (hN d hd).trans_le hNt⟩⟩
  change fits D (answers c g t) = decide (g = p)
  rw [Bool.eq_iff_iff, h₁, decide_eq_true_eq]

theorem recognisable_of_canBeSure (h : CanBeSure c p) : Recognisable c p := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨h, H, m⟩ := he p
  obtain ⟨D, -, -, hp, hD⟩ := H.exists_description (fun _ => True) trivial
    fun _ _ _ _ _ => trivial
  refine ⟨D, fun g => ⟨fun hg => ?_, fun hg => hg ▸ hp⟩⟩
  have h₁ : StopsWith Bool c g e (decide (p = p)) := ⟨h, hD g hg, m⟩
  have h₂ := (he g).unique h₁
  simpa using h₂

/-! ## Part 2: to be right about a place in the end -/

theorem not_hasMirror_of_canBeRight (h : CanBeRight c p) : ¬ HasMirror c p := by
  classical
  rintro ⟨p', hne, hq⟩
  obtain ⟨e, he⟩ := h
  have := (he p').unique ((he p).congr hq)
  simp [hne] at this

/-- Two places with different answers are told apart by the answers to the first questions, from
some time on. -/
theorem exists_answers_ne {g g' : G} (h : ¬ ∀ q : Question k, Yes c g q ↔ Yes c g' q) :
    ∃ t₀, ∀ t ≥ t₀, answers c g t ≠ answers c g' t := by
  classical
  obtain ⟨q, hq⟩ := not_forall.1 h
  refine ⟨encode q + 1, fun t ht he => hq ?_⟩
  have ht' : encode q < t := ht
  have h₁ := answers_getElem? c g ht'
  rw [he, answers_getElem? c g' ht', question_encode, Option.some_inj, decide_eq_decide] at h₁
  exact h₁.symm

/-- With a map, an algorithm computes the answers to the first questions at a place whose name is
given. -/
theorem exists_computable_answers (hs : Generates s) (hm : HasMap s) (c : Fin k → G) :
    ∃ f : Name n → ℕ → List Bool, Computable₂ f ∧ ∀ v t, f v t = answers c (value s v) t := by
  classical
  obtain ⟨a, ha, has⟩ := exists_ask hs hm c
  have h : Computable₂ fun (v : Name n) (i : ℕ) => a v (question k i) :=
    ha.comp Computable.fst (primrec_wordAt.to_comp.comp Computable.snd)
  refine ⟨_, computable_tabulate h, fun v t => ?_⟩
  refine List.map_congr_left fun i _ => ?_
  rw [Bool.eq_iff_iff, has, decide_eq_true_eq]

theorem canBeRight_of_not_hasMirror (hs : Generates s) (hm : HasMap s) (h : ¬ HasMirror c p) :
    CanBeRight c p := by
  classical
  obtain ⟨f, hf, hfs⟩ := exists_computable_answers hs hm c
  obtain ⟨v, rfl⟩ := hs p
  have hJ : Computable fun h : List Bool => (decide (h = f v h.length), false) :=
    (Primrec.eq.decide.to_comp.comp Computable.id
      (hf.comp (Computable.const v) Computable.list_length)).pair (Computable.const false)
  obtain ⟨e, he⟩ := exists_patient (k := k) _ hJ
  refine ⟨e, fun g => ?_⟩
  have h₁ : ∀ t, (decide (answers c g t = f v (answers c g t).length), false).1 =
      decide (answers c g t = answers c (value s v) t) := by
    intro t
    simp only [hfs, length_answers]
  by_cases hg : g = value s v
  · refine patient_ends (t₀ := 0) he (fun _ => rfl) fun t _ => (h₁ t).trans ?_
    simp [hg]
  · have h₂ : ¬ ∀ q : Question k, Yes c g q ↔ Yes c (value s v) q := fun hq => h ⟨g, hg, hq⟩
    obtain ⟨t₀, ht₀⟩ := exists_answers_ne h₂
    refine patient_ends (t₀ := t₀) he (fun _ => rfl) fun t ht => (h₁ t).trans ?_
    simp [hg, ht₀ t ht]

/-! ## Part 3: to find oneself -/

/-- (a) gives (b): first find a name of the place, then compute the rule for this name. -/
theorem FindsItself.followsRules (h : FindsItself s c) : FollowsRules s c := by
  intro F hF hv
  obtain ⟨e₀, he₀⟩ := h
  obtain ⟨e, he⟩ := exists_relabel (k := k) F hF e₀
  refine ⟨e, fun v => ?_⟩
  obtain ⟨w, hw, hs⟩ := he₀ (value s v)
  rw [← hv e w v hw]
  exact hs.relabel he

/-- (b) gives (a): the rule is "say the first name of your place". -/
theorem FollowsRules.findsItself (hs : Generates s) (hm : HasMap s) (h : FollowsRules s c) :
    FindsItself s c := by
  classical
  have h₁ : ComputablePred fun p : Name n × ℕ => value s (wordAt (Fin n) p.2) = value s p.1 := by
    obtain ⟨b, hb, hbs⟩ := ComputablePred.computable_iff.1 (computablePred_same hm)
    refine ComputablePred.computable_iff.2 ⟨fun p => b (wordAt (Fin n) p.2, p.1),
      hb.comp ((primrec_wordAt.to_comp.comp Computable.snd).pair Computable.fst), ?_⟩
    funext p
    exact congrFun hbs (wordAt (Fin n) p.2, p.1)
  have h₂ : ∀ v : Name n, ∃ m, value s (wordAt (Fin n) m) = value s v :=
    fun v => ⟨encode v, by rw [wordAt_encode]⟩
  have h₃ : Computable₂ fun (_ : Agent) (v : Name n) => Nat.find (h₂ v) :=
    (Computable.find (P := fun v m => value s (wordAt (Fin n) m) = value s v) h₁ h₂).comp
      Computable.snd
  have h₄ : ∀ v w : Name n, value s v = value s w → Nat.find (h₂ v) = Nat.find (h₂ w) :=
    fun v w hvw => (Nat.find_eq_iff _).2 ⟨(Nat.find_spec (h₂ w)).trans hvw.symm,
      fun m hm hm' => Nat.find_min (h₂ w) hm (hm'.trans hvw)⟩
  obtain ⟨e₀, he₀⟩ := h _ h₃ fun _ => h₄
  obtain ⟨e, he⟩ := exists_relabel (k := k) (fun (_ : Agent) (m : ℕ) => wordAt (Fin n) m)
    (primrec_wordAt.to_comp.comp Computable.snd) e₀
  refine ⟨e, fun g => ?_⟩
  obtain ⟨v, rfl⟩ := hs g
  exact ⟨_, Nat.find_spec (h₂ v), (he₀ v).relabel he⟩

/-- (a) gives (c): let the agent run at a place whose name is given, and write down what it hears.
The map gives the answers. -/
theorem FindsItself.hasList (hs : Generates s) (hm : HasMap s) (h : FindsItself s c) :
    HasListOfDescriptions s c := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha, has⟩ := exists_ask hs hm c
  -- one step of the simulated run at the place with the name `v`; `D` is what has been heard
  let f : Name n × Description k →. Description k ⊕ (Name n × Description k) := fun x =>
    (e.next (Name n) k (x.2.map Prod.snd)).map fun m =>
      Option.casesOn (motive := fun _ => Description k ⊕ (Name n × Description k)) m.2
        (Sum.inl x.2) fun q => Sum.inr (x.1, x.2 ++ [(q, a x.1 q)])
  have hf : Partrec f := by
    have h₁ : Computable₂ fun (x : Name n × Description k) (m : Move (Name n) k) =>
        Option.casesOn (motive := fun _ => Description k ⊕ (Name n × Description k)) m.2
          (Sum.inl x.2) fun q => Sum.inr (x.1, x.2 ++ [(q, a x.1 q)]) := by
      have hx : Computable fun y : ((Name n × Description k) × Move (Name n) k) × Question k =>
          y.1.1 := Computable.fst.comp Computable.fst
      exact Computable.option_casesOn (Computable.snd.comp Computable.snd)
        (Primrec.sumInl.to_comp.comp (Computable.snd.comp Computable.fst))
        (Primrec.sumInr.to_comp.comp ((Computable.fst.comp hx).pair
          (Computable.list_append.comp (Computable.snd.comp hx)
            (Computable.list_cons.comp (Computable.snd.pair
              (ha.comp (Computable.fst.comp hx) Computable.snd)) (Computable.const []))))).to₂
    have h₂ : Computable fun x : Name n × Description k => x.2.map Prod.snd :=
      (Primrec.list_map Primrec.snd (Primrec.snd.comp Primrec.snd).to₂).to_comp
    exact (Agent.next_partrec.comp (Computable.const e) h₂).map h₁
  -- the simulated run ends with a description of the place
  have key : ∀ v : Name n, ∃ D, D ∈ PFun.fix f (v, []) ∧ ∀ g, TrueAt c D g ↔ g = value s v := by
    intro v
    obtain ⟨w, hw, h, H, m⟩ := he (value s v)
    obtain ⟨D, rfl, hR, ht, hD⟩ := H.exists_description
      (fun D => ∀ r, r ∈ PFun.fix f (v, D) → r ∈ PFun.fix f (v, [])) (fun _ h => h) (by
        intro D b q hR hq r hr
        refine hR r (PFun.mem_fix_iff.2 (Or.inr ⟨(v, D ++ [(q, a v q)]), ?_, ?_⟩))
        · exact (Part.mem_map_iff _).2 ⟨_, hq, rfl⟩
        · have : a v q = decide (Yes c (value s v) q) := by
            rw [Bool.eq_iff_iff, has, decide_eq_true_eq]
          rw [this]
          exact hr)
    refine ⟨D, hR D (PFun.mem_fix_iff.2 (Or.inl ?_)), fun g => ⟨fun hg => ?_, fun hg => hg ▸ ht⟩⟩
    · exact (Part.mem_map_iff _).2 ⟨_, m, rfl⟩
    · obtain ⟨w', hw', h'⟩ := he g
      have : w' = w := h'.unique ⟨_, hD g hg, m⟩
      rw [← hw', this, hw]
  choose D hD hDs using key
  have hDc : Computable D :=
    ((Partrec.fix hf).comp (Computable.id.pair (Computable.const []))).of_eq_tot hD
  refine ⟨fun i => (wordAt (Fin n) i, D (wordAt (Fin n) i)),
    primrec_wordAt.to_comp.pair (hDc.comp primrec_wordAt.to_comp), fun g => ?_, fun i g => hDs _ g⟩
  obtain ⟨v, rfl⟩ := hs g
  exact ⟨encode v, congrArg (value s) (wordAt_encode v)⟩

/-- (c) gives (a): go through the list and stop at the first description that is true. The time `t`
is the code of a pair `(i, j)`; at this time the description with the number `i` is looked at. -/
theorem HasListOfDescriptions.findsItself (h : HasListOfDescriptions s c) : FindsItself s c := by
  obtain ⟨L, hL, hall, hone⟩ := h
  have h₁ : Computable fun h : List Bool => L h.length.unpair.1 :=
    hL.comp (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.list_length))
  have hJ : Computable fun h : List Bool =>
      ((L h.length.unpair.1).1, fits (L h.length.unpair.1).2 h) :=
    (Computable.fst.comp h₁).pair
      (primrec_fits.to_comp.comp ((Computable.snd.comp h₁).pair Computable.id))
  obtain ⟨e, he⟩ := exists_patient (k := k) _ hJ
  refine ⟨e, fun g => ?_⟩
  -- the first time at which a description is found to be true
  have hs : ∃ t, fits (L (answers c g t).length.unpair.1).2 (answers c g t) = true := by
    obtain ⟨i, hi⟩ := hall g
    obtain ⟨N, hN⟩ := exists_bound (L i).2
    refine ⟨Nat.pair i N, ?_⟩
    rw [length_answers, Nat.unpair_pair, fits_answers_iff]
    exact ⟨(hone i g).2 hi.symm, fun d hd => (hN d hd).trans_le (Nat.right_le_pair i N)⟩
  have ht := Nat.find_spec hs
  refine ⟨(L (answers c g (Nat.find hs)).length.unpair.1).1, ?_, ?_⟩
  · exact ((hone _ g).1 ((fits_answers_iff c g _ _).1 ht).1).symm
  · refine ⟨answers c g (Nat.find hs), patient_moment_answers he _ fun i hi =>
      Bool.eq_false_iff.2 (Nat.find_min hs hi), ?_⟩
    rw [he]
    exact Part.mem_some_iff.2 (by simp only [patientMove, ht, cond_true])

/-! ## Part 4: to name one's place in the end -/

theorem NamesItselfInTheLimit.not_hasMirror (h : NamesItselfInTheLimit s c) (p : G) :
    ¬ HasMirror c p := by
  rintro ⟨p', hne, hq⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨v, hv, h₁⟩ := he p
  obtain ⟨v', hv', h₂⟩ := he p'
  have : v' = v := h₂.unique (h₁.congr hq)
  exact hne (by rw [← hv', this, hv])

/-- Without mirrors: always say the first name that still fits all answers. -/
theorem namesItselfInTheLimit (hs : Generates s) (hm : HasMap s) (h : ∀ p, ¬ HasMirror c p) :
    NamesItselfInTheLimit s c := by
  classical
  obtain ⟨f, hf, hfs⟩ := exists_computable_answers hs hm c
  -- the name with the number `i` still fits, or the search is given up
  let P : List Bool → ℕ → Prop := fun h i => h = f (wordAt (Fin n) i) h.length ∨ h.length ≤ i
  have hP : ComputablePred fun p : List Bool × ℕ => P p.1 p.2 := by
    have hl : Computable fun p : List Bool × ℕ => p.1.length :=
      Computable.list_length.comp Computable.fst
    have h₁ : Computable fun p : List Bool × ℕ =>
        (decide (p.1 = f (wordAt (Fin n) p.2) p.1.length) || decide (p.1.length ≤ p.2)) :=
      Primrec.or.to_comp.comp
        (Primrec.eq.decide.to_comp.comp Computable.fst
          (hf.comp (primrec_wordAt.to_comp.comp Computable.snd) hl))
        (Primrec.nat_le.decide.to_comp.comp hl Computable.snd)
    exact Computable.computablePred (h₁.of_eq fun p => by simp [P])
  have hex : ∀ h, ∃ i, P h i := fun h => ⟨h.length, Or.inr le_rfl⟩
  have hJ : Computable fun h : List Bool => (wordAt (Fin n) (Nat.find (hex h)), false) :=
    (primrec_wordAt.to_comp.comp (Computable.find hP hex)).pair (Computable.const false)
  obtain ⟨e, he⟩ := exists_patient (k := k) _ hJ
  refine ⟨e, fun g => ?_⟩
  have hg : ∃ i, value s (wordAt (Fin n) i) = g := by
    obtain ⟨v, hv⟩ := hs g
    exact ⟨encode v, by rw [wordAt_encode, hv]⟩
  -- each earlier name is ruled out from some time on
  have hout : ∀ i ∈ Finset.range (Nat.find hg), ∀ᶠ t in Filter.atTop,
      answers c g t ≠ answers c (value s (wordAt (Fin n) i)) t := by
    intro i hi
    have hne : value s (wordAt (Fin n) i) ≠ g := Nat.find_min hg (Finset.mem_range.1 hi)
    have h₂ : ¬ ∀ q : Question k, Yes c g q ↔ Yes c (value s (wordAt (Fin n) i)) q :=
      fun hq => h g ⟨_, hne, fun q => (hq q).symm⟩
    obtain ⟨t₀, ht₀⟩ := exists_answers_ne h₂
    exact Filter.eventually_atTop.2 ⟨t₀, ht₀⟩
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1
    (((Filter.eventually_all_finset _).2 hout).and (Filter.eventually_gt_atTop (Nat.find hg)))
  refine ⟨wordAt (Fin n) (Nat.find hg), Nat.find_spec hg,
    patient_ends (t₀ := t₀) he (fun _ => rfl) fun t ht => ?_⟩
  obtain ⟨h₃, h₄⟩ := ht₀ t ht
  refine congrArg (wordAt (Fin n)) ((Nat.find_eq_iff _).2 ⟨Or.inl ?_, fun i hi => ?_⟩)
  · rw [hfs, length_answers, Nat.find_spec hg]
  · rintro (h₅ | h₅)
    · rw [hfs, length_answers] at h₅
      exact h₃ i (Finset.mem_range.2 hi) h₅
    · rw [length_answers] at h₅
      exact absurd (h₅.trans_lt (hi.trans h₄)) (lt_irrefl t)

/-- **Theorem 1.** What an agent can know about its place, in a group with a map. -/
theorem selfKnowledge : SelfKnowledge s c := fun hs hm =>
  ⟨fun _ => ⟨recognisable_of_canBeSure, canBeSure_of_recognisable⟩,
    fun _ => ⟨not_hasMirror_of_canBeRight, canBeRight_of_not_hasMirror hs hm⟩,
    ⟨FindsItself.followsRules, FollowsRules.findsItself hs hm⟩,
    ⟨FindsItself.hasList hs hm, HasListOfDescriptions.findsItself⟩,
    ⟨NamesItselfInTheLimit.not_hasMirror, namesItselfInTheLimit hs hm⟩⟩

end Theorem1

end AgentsInGroups

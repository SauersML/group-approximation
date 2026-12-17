import GroupApproximation.AgentsInGroups.Words

/-!
# Agents in groups: what happens when an agent runs

* `exists_agent`: for every computable plan that may speak about the text of the agent there is an
  agent that follows the plan about its own text (Kleene's recursion theorem).
* `Moment.eq_of_length`, `StopsWith.unique`, `EndsWith.unique`: a run is determined by the place,
  and there is at most one answer.
* `Moment.congr`: places with the same answers give the same run.
* `Moment.exists_description`: what an agent has heard is a description, and wherever it is true,
  the agent comes to the same moment.
* `exists_patient`: agents that ask all questions, one after the other.
-/

namespace AgentsInGroups

open Encodable

section Programs

variable {A : Type} [Primcodable A] {k : ℕ}

theorem Agent.next_partrec : Partrec₂ (Agent.next A k) := by
  have h : Partrec fun p : Agent × List Bool => (p.1.eval (encode p.2)).bind fun m =>
      Part.ofOption (decode (α := Move A k) m) :=
    (Nat.Partrec.Code.eval_part.comp Computable.fst (Computable.encode.comp Computable.snd)).bind
      (Computable.decode.comp Computable.snd).ofOption.to₂
  exact h

/-- **An agent can have its own text.** Let `P e h` be a computable plan: what to do when the text
is `e` and the answers so far are `h`. Then some agent `e` does what `P` says about `e` itself. -/
theorem exists_agent (P : Agent → List Bool →. Move A k) (hP : Partrec₂ P) :
    ∃ e : Agent, ∀ h, e.next A k h = P e h := by
  have hf : Partrec₂ fun (e : Nat.Partrec.Code) (m : ℕ) =>
      (Part.ofOption (decode (α := List Bool) m)).bind fun h => (P e h).map encode := by
    have h : Partrec fun p : Nat.Partrec.Code × ℕ =>
        (Part.ofOption (decode (α := List Bool) p.2)).bind fun h => (P p.1 h).map encode :=
      (Computable.decode.comp Computable.snd).ofOption.bind
        ((hP.comp (Computable.fst.comp Computable.fst) Computable.snd).map
          (Computable.encode.comp Computable.snd).to₂).to₂
    exact h
  obtain ⟨e, he⟩ := Nat.Partrec.Code.fixed_point₂ hf
  refine ⟨e, fun h => ?_⟩
  have h₁ : e.eval (encode h) = (P e h).map encode := by
    have h₃ : e.eval (encode h) = (Part.ofOption (decode (α := List Bool) (encode h))).bind
        fun h => (P e h).map encode := congrFun he (encode h)
    rw [h₃, encodek]
    exact Part.bind_some _ _
  have h₂ : (fun m : Move A k => Part.ofOption (decode (α := Move A k) (encode m))) =
      Part.some := by
    funext m
    rw [encodek]
    rfl
  rw [Agent.next, h₁, Part.bind_map]
  exact (congrArg (fun F => (P e h).bind F) h₂).trans (Part.bind_some_right _)

/-- The same agent, but with other words on its board: it says `φ e a` instead of `a`, where `e` is
its own text. -/
theorem exists_relabel {B : Type} [Primcodable B] (φ : Agent → A → B) (hφ : Computable₂ φ)
    (e₀ : Agent) :
    ∃ e : Agent, ∀ h, e.next B k h = (e₀.next A k h).map fun m => (φ e m.1, m.2) := by
  have h : Partrec fun p : Agent × List Bool =>
      (e₀.next A k p.2).map fun m => ((φ p.1 m.1, m.2) : Move B k) :=
    (Agent.next_partrec.comp (Computable.const e₀) Computable.snd).map
      ((hφ.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)).to₂
  have h₂ : Partrec₂ fun (e : Agent) (h : List Bool) =>
      (e₀.next A k h).map fun m => ((φ e m.1, m.2) : Move B k) := h
  exact exists_agent _ h₂

end Programs

section Runs

variable {A : Type} [Primcodable A] {G : Type*} [Group G] {k : ℕ} {c : Fin k → G} {g g' : G}
  {e : Agent} {h h' : List Bool} {a b : A}

theorem Moment.eq_of_length (H : Moment A c g e h) (H' : Moment A c g e h')
    (hl : h.length = h'.length) : h = h' := by
  induction H generalizing h' with
  | start => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | @ask h₁ a q _ m ih =>
    cases H' with
    | start => simp at hl
    | @ask h₂ a' q' H₂ m' =>
      obtain rfl := ih H₂ (by simpa using hl)
      have := Part.mem_unique m m'
      simp only [Prod.mk.injEq, Option.some.injEq] at this
      rw [this.2]

theorem Moment.of_prefix (H : Moment A c g e h) (hp : h' <+: h) : Moment A c g e h' := by
  induction H generalizing h' with
  | start =>
    rw [List.prefix_nil.1 hp]
    exact .start
  | ask before move ih =>
    rcases List.prefix_concat_iff.1 hp with rfl | hp
    · exact .ask before move
    · exact ih hp

theorem Moment.prefix_of_length_le (H : Moment A c g e h) (H' : Moment A c g e h')
    (hl : h.length ≤ h'.length) : h <+: h' := by
  have := H.eq_of_length (H'.of_prefix (List.take_prefix h.length h'))
    (by rw [List.length_take, min_eq_left hl])
  rw [this]
  exact List.take_prefix _ _

/-- After the agent has stopped nothing more happens. -/
theorem Moment.eq_of_stop (H' : Moment A c g e h') (m : (a, none) ∈ e.next A k h)
    (hp : h <+: h') : h' = h := by
  induction H' with
  | start => exact (List.prefix_nil.1 hp).symm
  | ask before move ih =>
    rcases List.prefix_concat_iff.1 hp with hp | hp
    · exact hp.symm
    · obtain rfl := ih hp
      have := Part.mem_unique m move
      simp at this

theorem StopsWith.unique (ha : StopsWith A c g e a) (hb : StopsWith A c g e b) : a = b := by
  obtain ⟨h, H, m⟩ := ha
  obtain ⟨h', H', m'⟩ := hb
  have : h = h' := by
    rcases le_total h.length h'.length with hl | hl
    · exact (H'.eq_of_stop m (H.prefix_of_length_le H' hl)).symm
    · exact H.eq_of_stop m' (H'.prefix_of_length_le H hl)
  subst this
  exact congrArg Prod.fst (Part.mem_unique m m')

theorem EndsWith.unique (ha : EndsWith A c g e a) (hb : EndsWith A c g e b) : a = b := by
  obtain ⟨d, h, H, ha⟩ := ha
  obtain ⟨-, h', H', hb⟩ := hb
  have key : ∀ h₁, Moment A c g e h₁ → h <+: h₁ → h' <+: h₁ → a = b := by
    intro h₁ H₁ p p'
    have hm := Part.get_mem (d h₁ H₁)
    exact (ha h₁ H₁ p _ hm).symm.trans (hb h₁ H₁ p' _ hm)
  rcases le_total h.length h'.length with hl | hl
  · exact key h' H' (H.prefix_of_length_le H' hl) (List.prefix_refl _)
  · exact key h H (List.prefix_refl _) (H'.prefix_of_length_le H hl)

/-- An agent that stops is also right in the limit with the same answer. -/
theorem StopsWith.endsWith (ha : StopsWith A c g e a) : EndsWith A c g e a := by
  obtain ⟨h, H, m⟩ := ha
  have key : ∀ h₁, Moment A c g e h₁ → h <+: h₁ → h₁ = h := fun h₁ H₁ hp => H₁.eq_of_stop m hp
  refine ⟨fun h₁ H₁ => ?_, h, H, fun h₁ H₁ hp m₁ hm₁ => ?_⟩
  · rcases le_total h.length h₁.length with hl | hl
    · rw [key h₁ H₁ (H.prefix_of_length_le H₁ hl)]
      exact Part.dom_iff_mem.2 ⟨_, m⟩
    · obtain ⟨t, rfl⟩ := H₁.prefix_of_length_le H hl
      cases t with
      | nil =>
        rw [List.append_nil] at m
        exact Part.dom_iff_mem.2 ⟨_, m⟩
      | cons b t =>
        have H₂ : Moment A c g e (h₁ ++ [b]) := H.of_prefix ⟨t, by simp⟩
        generalize hx : h₁ ++ [b] = x at H₂
        cases H₂ with
        | start => simp at hx
        | @ask h₂ a₂ q₂ _ m₂ =>
          rw [(List.append_inj' hx rfl).1]
          exact Part.dom_iff_mem.2 ⟨_, m₂⟩
  · rw [key h₁ H₁ hp] at hm₁
    exact congrArg Prod.fst (Part.mem_unique hm₁ m)

open Classical in
/-- Two places with the same answers to all questions give the same run. -/
theorem Moment.congr (hq : ∀ q : Question k, Yes c g' q ↔ Yes c g q) (H : Moment A c g e h) :
    Moment A c g' e h := by
  induction H with
  | start => exact .start
  | @ask h a q before move ih =>
    have := Moment.ask ih move
    rwa [decide_eq_decide.2 (hq q)] at this

theorem EndsWith.congr (hq : ∀ q : Question k, Yes c g' q ↔ Yes c g q)
    (H : EndsWith A c g e a) : EndsWith A c g' e a := by
  have hq' : ∀ q : Question k, Yes c g q ↔ Yes c g' q := fun q => (hq q).symm
  obtain ⟨d, h₀, H₀, hr⟩ := H
  exact ⟨fun h hh => d h (hh.congr hq'), h₀, H₀.congr hq, fun h hh => hr h (hh.congr hq')⟩

open Classical in
/-- What an agent has heard is a description `D`: it is true at the place of the agent, and at every
place at which it is true the agent comes to the same moment. The predicate `R` carries along
whatever else is known about the run. -/
theorem Moment.exists_description (H : Moment A c g e h) (R : Description k → Prop)
    (h₀ : R []) (h₁ : ∀ D a q, R D → (a, some q) ∈ e.next A k (D.map Prod.snd) →
      R (D ++ [(q, decide (Yes c g q))])) :
    ∃ D : Description k, D.map Prod.snd = h ∧ R D ∧ TrueAt c D g ∧
      ∀ g', TrueAt c D g' → Moment A c g' e h := by
  induction H with
  | start => exact ⟨[], rfl, h₀, by simp [TrueAt], fun _ _ => .start⟩
  | @ask h a q before move ih =>
    obtain ⟨D, rfl, hR, ht, hg⟩ := ih
    refine ⟨D ++ [(q, decide (Yes c g q))], by simp, h₁ D a q hR move, ?_, fun g' h' => ?_⟩
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · exact ht d hd
      · rw [List.mem_singleton.1 hd]
        simp
    · have h₂ : TrueAt c D g' := fun d hd => h' d (List.mem_append_left _ hd)
      have h₃ : Yes c g' q ↔ Yes c g q := by
        have := h' (q, decide (Yes c g q)) (List.mem_append_right _ (List.mem_singleton.2 rfl))
        simpa using this
      have := Moment.ask (hg g' h₂) move
      rwa [decide_eq_decide.2 h₃] at this

/-- If the board of `e` is that of `e₀` with other words, `e` stops where `e₀` stops. -/
theorem StopsWith.relabel {B : Type} [Primcodable B] {φ : A → B} {e₀ : Agent}
    (he : ∀ h, e.next B k h = (e₀.next A k h).map fun m => (φ m.1, m.2))
    (H : StopsWith A c g e₀ a) : StopsWith B c g e (φ a) := by
  have hm : ∀ h, Moment A c g e₀ h → Moment B c g e h := by
    intro h H
    induction H with
    | start => exact .start
    | @ask h a q before move ih =>
      refine .ask (a := φ a) ih ?_
      rw [he]
      exact Part.mem_map _ move
  obtain ⟨h, H, m⟩ := H
  refine ⟨h, hm h H, ?_⟩
  rw [he]
  exact Part.mem_map _ m

end Runs

/-! ## Patient agents -/

section Patient

variable {A : Type} [Primcodable A] {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (g : G)

/-- The question with the number `t`, in a fixed computable list of all questions. -/
abbrev question (k t : ℕ) : Question k := wordAt (Option (Fin k)) t

theorem question_encode (q : Question k) : question k (encode q) = q := wordAt_encode q

open Classical in
/-- The true answers at `g` to the first `t` questions. -/
noncomputable def answers (t : ℕ) : List Bool :=
  (List.range t).map fun i => decide (Yes c g (question k i))

@[simp] theorem length_answers (t : ℕ) : (answers c g t).length = t := by
  simp [answers]

open Classical in
theorem answers_succ (t : ℕ) :
    answers c g (t + 1) = answers c g t ++ [decide (Yes c g (question k t))] := by
  simp [answers, List.range_succ]

open Classical in
theorem answers_getElem? {i t : ℕ} (hi : i < t) :
    (answers c g t)[i]? = some (decide (Yes c g (question k i))) := by
  rw [answers, List.getElem?_map, List.getElem?_range hi]
  rfl

variable {c g}

/-- The plan of a patient agent: `J h` says what is to be said when the answers `h` have come, and
whether to stop. If not, the next question of the list is asked. -/
def patientMove (J : List Bool → A × Bool) (h : List Bool) : Move A k :=
  ((J h).1, bif (J h).2 then none else some (question k h.length))

/-- For every computable plan there is a patient agent. -/
theorem exists_patient (J : List Bool → A × Bool) (hJ : Computable J) :
    ∃ e : Agent, ∀ h, e.next A k h = Part.some (patientMove J h) := by
  have hJ' : Computable fun p : Agent × List Bool => J p.2 := hJ.comp Computable.snd
  have h : Computable fun p : Agent × List Bool =>
      (((J p.2).1, bif (J p.2).2 then none else some (question k p.2.length)) : Move A k) :=
    (Computable.fst.comp hJ').pair (Computable.cond (Computable.snd.comp hJ')
      (Computable.const none) (Computable.option_some.comp
        (primrec_wordAt.to_comp.comp (Computable.list_length.comp Computable.snd))))
  exact exists_agent (fun _ h => Part.some (patientMove J h)) h.partrec

variable {J : List Bool → A × Bool} {e : Agent} {h : List Bool} {a : A}

/-- What a patient agent has heard is the list of the true answers to the first questions. -/
theorem patient_moment (he : ∀ h, e.next A k h = Part.some (patientMove J h))
    (H : Moment A c g e h) : h = answers c g h.length := by
  induction H with
  | start => rfl
  | @ask h a q before move ih =>
    rw [he, Part.mem_some_iff, patientMove] at move
    cases hb : (J h).2 with
    | true => simp [hb] at move
    | false =>
      have hq : q = question k h.length := by
        have := congrArg Prod.snd move
        rw [hb] at this
        exact Option.some.inj this
      subst hq
      rw [List.length_append, List.length_singleton, answers_succ, ← ih]

theorem patient_moment_answers (he : ∀ h, e.next A k h = Part.some (patientMove J h)) (t : ℕ)
    (hJ : ∀ i < t, (J (answers c g i)).2 = false) : Moment A c g e (answers c g t) := by
  induction t with
  | zero => exact .start
  | succ t ih =>
    have h₁ : (J (answers c g t)).2 = false := hJ t (Nat.lt_succ_self t)
    rw [answers_succ]
    refine .ask (a := (J (answers c g t)).1)
      (ih fun i hi => hJ i (hi.trans (Nat.lt_succ_self t))) ?_
    rw [he]
    exact Part.mem_some_iff.2 (by simp [patientMove, h₁])

/-- If the plan says "stop" at some time, and `a` whenever it says so, the agent stops with `a`. -/
theorem patient_stops (he : ∀ h, e.next A k h = Part.some (patientMove J h))
    (hs : ∃ t, (J (answers c g t)).2 = true)
    (ha : ∀ t, (J (answers c g t)).2 = true → (J (answers c g t)).1 = a) :
    StopsWith A c g e a := by
  have h := Nat.find_spec hs
  refine ⟨answers c g (Nat.find hs), patient_moment_answers he _ fun i hi =>
    Bool.eq_false_iff.2 (Nat.find_min hs hi), ?_⟩
  rw [he]
  exact Part.mem_some_iff.2 (by simp [patientMove, h, ha _ h])

/-- If the plan never says "stop", and says `a` from some time on, the agent is right in the limit
with `a`. -/
theorem patient_ends (he : ∀ h, e.next A k h = Part.some (patientMove J h))
    (hs : ∀ h, (J h).2 = false) {t₀ : ℕ} (ha : ∀ t ≥ t₀, (J (answers c g t)).1 = a) :
    EndsWith A c g e a := by
  refine ⟨fun h _ => ?_, answers c g t₀, patient_moment_answers he _ fun i _ => hs _,
    fun h H hp m hm => ?_⟩
  · rw [he]
    exact trivial
  · rw [he, Part.mem_some_iff] at hm
    have hl : t₀ ≤ h.length := by simpa using hp.length_le
    have := ha _ hl
    rw [← patient_moment he H] at this
    rw [hm]
    exact this

end Patient

end AgentsInGroups

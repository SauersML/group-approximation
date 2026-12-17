import GroupApproximation.AgentsInGroups.Mirrors

/-!
# Agents in groups: small tests of the definitions

Each statement here says that a definition means what the words say.
-/

namespace AgentsInGroups

open Encodable

variable {G : Type*} [Group G] {n k : ℕ} {s : Fin n → G} {c : Fin k → G}

/-! ## Words and maps -/

/-- The word `a b⁻¹` spells `a b⁻¹`. -/
example (s : Fin 2 → G) : value s [(0, true), (1, false)] = s 0 * (s 1)⁻¹ := by
  simp

/-- Every place has a name if and only if the elements `s i` generate the group. -/
theorem generates_iff : Generates s ↔ Subgroup.closure (Set.range s) = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro g _
    obtain ⟨v, rfl⟩ := h g
    exact value_mem s v
  · intro h g
    refine exists_word ?_
    rw [h]
    exact Subgroup.mem_top g

/-- A map says which names name the same place. -/
theorem hasMap_iff : HasMap s ↔
    ComputablePred fun p : Name n × Name n => value s p.1 = value s p.2 := by
  refine ⟨computablePred_same, fun h => ?_⟩
  obtain ⟨b, hb, hbs⟩ := ComputablePred.computable_iff.1 h
  refine ComputablePred.computable_iff.2 ⟨fun v => b (v, []),
    hb.comp (Computable.id.pair (Computable.const [])), ?_⟩
  funext v
  exact congrFun hbs (v, [])

/-! ## Agents -/

/-- Some agent knows its own text: wherever it stands, it stops with its text. -/
theorem exists_agent_stops_with_its_text (k : ℕ) :
    ∃ e : Agent, ∀ (c : Fin k → G) (g : G), StopsWith ℕ c g e (encode e) := by
  have h : Computable fun p : Agent × List Bool => ((encode p.1, none) : Move ℕ k) :=
    (Computable.encode.comp Computable.fst).pair (Computable.const none)
  obtain ⟨e, he⟩ := exists_agent (fun e _ => Part.some ((encode e, none) : Move ℕ k)) h.partrec
  refine ⟨e, fun c g => ⟨[], .start, ?_⟩⟩
  rw [he]
  exact Part.mem_some _

/-- An agent never gives two answers. -/
example {e : Agent} {g : G} {a b : ℕ} (ha : StopsWith ℕ c g e a) (hb : StopsWith ℕ c g e b) :
    a = b :=
  ha.unique hb

/-- Going for a walk gives no new kind of question. Suppose that the agent goes from `g` to the
place `u` that is spelled by a word in the marks and `x = g`. A question asked there is a question
about `g`. -/
theorem yes_after_walk (g : G) (u q : Question k) :
    Yes c (value (fun o : Option (Fin k) => o.elim g c) u) q ↔
      Yes c g (put (fun o : Option (Fin k) => o.elim u fun i => [(some i, true)]) q) := by
  have : (fun o : Option (Fin k) => value (fun o : Option (Fin k) => o.elim g c)
      (o.elim u fun i => [(some i, true)])) =
      fun o : Option (Fin k) => o.elim (value (fun o : Option (Fin k) => o.elim g c) u) c := by
    funext o
    cases o with
    | none => rfl
    | some i => simp
  change _ = 1 ↔ value (fun o : Option (Fin k) => o.elim g c) (put _ q) = 1
  rw [value_put, this]

/-! ## Places -/

/-- Every place that can be built from the marks is recognisable. -/
theorem recognisable_of_mem {p : G} (hp : p ∈ marked c) : Recognisable c p := by
  obtain ⟨u, rfl⟩ := exists_word hp
  refine ⟨[((none, true) :: back (lift u), true)], fun g => ?_⟩
  have h₁ : value (fun o : Option (Fin k) => o.elim g c) ((none, true) :: back (lift u)) =
      g * (value c u)⁻¹ := by
    rw [value_cons, value_back, value_lift]
    rfl
  have h₂ : TrueAt c [((none, true) :: back (lift u), true)] g ↔
      Yes c g ((none, true) :: back (lift u)) := by
    simp [TrueAt]
  rw [h₂, Yes, h₁, mul_inv_eq_one]

/-- A recognisable place has no mirror. -/
theorem Recognisable.not_hasMirror {p : G} (hp : Recognisable c p) : ¬ HasMirror c p := by
  rintro ⟨p', hne, hq⟩
  obtain ⟨D, hD⟩ := hp
  exact hne ((hD p').1 fun d hd => (hq d.1).trans ((hD p).2 rfl d hd))

/-- On the infinite cyclic group without any mark, the place `1` (written `ofAdd 1`) has a mirror:
nobody can tell left from right. -/
example : HasMirror (fun i : Fin 0 => i.elim0) (Multiplicative.ofAdd (1 : ℤ)) :=
  hasMirror_of_mulEquiv (MulEquiv.inv (Multiplicative ℤ)) (fun i => i.elim0) fun h =>
    absurd (congrArg Multiplicative.toAdd h : (-1 : ℤ) = 1) (by decide)

/-- With one mark, `ofAdd 1`, every place of the infinite cyclic group is recognisable. -/
example (p : Multiplicative ℤ) :
    Recognisable (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) p := by
  refine recognisable_of_mem ?_
  have h : Multiplicative.ofAdd (1 : ℤ) ∈
      marked (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have := zpow_mem h (Multiplicative.toAdd p)
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at this

/-- One mark is never enough in a group that is not abelian. -/
example (c : Fin 1 → G) (h : ∃ a b : G, a * b ≠ b * a) : ∃ p, HasMirror c p :=
  (oneMarkIsNotEnough (s := s) h fun i j => by rw [Subsingleton.elim i j]).1

end AgentsInGroups

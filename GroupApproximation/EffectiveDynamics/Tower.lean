import GroupApproximation.EffectiveDynamics.Coding

/-!
# The sequence of subshifts

Let `γ_0, γ_1, …` be different elements of the group `G`, all different from 1, given by a
computable sequence of words. A configuration has at every place one of the four flags `0, 1, 2, 3`
and, at level `n`, also `n` bits. The rules of level `n` are:

* (A) if flag `1` stands at `g`, flag `2` at `g γ_e` and flag `3` at `g v`, then machine `e` stops
  after at most `|v|` steps;
* (B) every bit has the same value at all places;
* (C) if machine `i < n` never stops, and flag `1` stands at `g` and flag `2` at `g γ_i`, then bit
  `i` is `true`;
* (D) if machine `i < n` never stops and flag `3` stands somewhere, then bit `i` is `false`.

A program lists the patterns that are forbidden by (A) and (B). The rules (C) and (D) forbid only
finitely many patterns at each level, so every level is effective, although no program does this
for all levels at once. This is where the sequence need not be uniform.
-/

namespace EffectiveDynamics

open Encodable

variable {G : Type*} [Group G] {k : ℕ} {s : Fin k → G} {u : ℕ → Word k} {n : ℕ}

/-! ### Colours and rules -/

/-- A colour of level `n`: a flag and `n` bits. -/
abbrev Colour (n : ℕ) := Fin 4 × (Fin n → Bool)

/-- The number of colours of level `n`. -/
noncomputable def numColours (n : ℕ) : ℕ := Fintype.card (Colour n)

/-- The colours of level `n` are numbered. -/
noncomputable def paint (n : ℕ) : Colour n ≃ Fin (numColours n) := Fintype.equivFin (Colour n)

/-- Rule (A), for flags alone. -/
def Legal (s : Fin k → G) (u : ℕ → Word k) (x : G → Fin 4) : Prop :=
  ∀ (g : G) (e : ℕ) (v : Word k), x g = 1 → x (g * wordValue s (u e)) = 2 →
    x (g * wordValue s v) = 3 → halts e v.length

/-- The rules (A), (B), (C), (D) of level `n`. -/
def Allowed (s : Fin k → G) (u : ℕ → Word k) (n : ℕ) (y : G → Colour n) : Prop :=
  (∀ (g : G) (e : ℕ) (v : Word k), (y g).1 = 1 → (y (g * wordValue s (u e))).1 = 2 →
    (y (g * wordValue s v)).1 = 3 → halts e v.length) ∧
  (∀ (g : G) (v : Word k) (i : Fin n), (y g).2 i = (y (g * wordValue s v)).2 i) ∧
  (∀ (g : G) (i : Fin n), Never i → (y g).1 = 1 → (y (g * wordValue s (u i))).1 = 2 →
    (y g).2 i = true) ∧
  (∀ (g : G) (i : Fin n), Never i → (y g).1 = 3 → (y g).2 i = false)

/-- The forbidden patterns of level `n`. -/
def Forbidden (u : ℕ → Word k) (n : ℕ) (p : List (Word k × Fin (numColours n))) : Prop :=
  (∃ t : (ℕ × Word k) × (Fin (numColours n) × Fin (numColours n) × Fin (numColours n)),
    (¬ halts t.1.1 t.1.2.length ∧ ((paint n).symm t.2.1).1 = 1 ∧
      ((paint n).symm t.2.2.1).1 = 2 ∧ ((paint n).symm t.2.2.2).1 = 3) ∧
    p = [([], t.2.1), (u t.1.1, t.2.2.1), (t.1.2, t.2.2.2)]) ∨
  (∃ t : Word k × (Fin (numColours n) × Fin (numColours n) × Fin n),
    ((paint n).symm t.2.1).2 t.2.2.2 ≠ ((paint n).symm t.2.2.1).2 t.2.2.2 ∧
    p = [([], t.2.1), (t.1, t.2.2.1)]) ∨
  (∃ t : Fin n × Fin (numColours n) × Fin (numColours n),
    (Never t.1 ∧ ((paint n).symm t.2.1).1 = 1 ∧ ((paint n).symm t.2.2).1 = 2 ∧
      ((paint n).symm t.2.1).2 t.1 = false) ∧
    p = [([], t.2.1), (u t.1, t.2.2)]) ∨
  (∃ t : Fin n × Fin (numColours n),
    (Never t.1 ∧ ((paint n).symm t.2).1 = 3 ∧ ((paint n).symm t.2).2 t.1 = true) ∧
    p = [([], t.2)])

section Patterns

/-! A program lists each of the four kinds of patterns. The lemmas are stated for general types. -/

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem re_not_halts : REPred fun t : ℕ × List α => ¬ halts t.1 t.2.length := by
  have h : PrimrecPred fun t : ℕ × List α => halts t.1 t.2.length :=
    primrec_halts.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)
  exact re_of_primrec h.not

theorem re_three {E : ℕ × α → Prop} (hE : REPred E) {D : β × β × β → Prop} (hD : REPred D)
    (w : α) {u : ℕ → α} (hu : Computable u) : REPred fun p : List (α × β) =>
      ∃ t : (ℕ × α) × (β × β × β), (E t.1 ∧ D t.2) ∧
        p = [(w, t.2.1), (u t.1.1, t.2.2.1), (t.1.2, t.2.2.2)] := by
  have h1 : REPred fun t : (ℕ × α) × (β × β × β) => E t.1 ∧ D t.2 :=
    re_and (re_comp hE Computable.fst) (re_comp hD Computable.snd)
  have c1 : Computable fun t : (ℕ × α) × (β × β × β) => (w, t.2.1) :=
    Computable.pair (Computable.const w) (Computable.fst.comp Computable.snd)
  have c2 : Computable fun t : (ℕ × α) × (β × β × β) => (u t.1.1, t.2.2.1) :=
    Computable.pair (hu.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have c3 : Computable fun t : (ℕ × α) × (β × β × β) => (t.1.2, t.2.2.2) :=
    Computable.pair (Computable.snd.comp Computable.fst)
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact re_image h1 (Computable.list_cons.comp c1 (Computable.list_cons.comp c2
    (Computable.list_cons.comp c3 (Computable.const []))))

theorem re_two {D : β × β × γ → Prop} (hD : REPred D) (w : α) :
    REPred fun p : List (α × β) => ∃ t : α × (β × β × γ), D t.2 ∧
      p = [(w, t.2.1), (t.1, t.2.2.1)] := by
  have h1 : REPred fun t : α × (β × β × γ) => D t.2 := re_comp hD Computable.snd
  have c1 : Computable fun t : α × (β × β × γ) => (w, t.2.1) :=
    Computable.pair (Computable.const w) (Computable.fst.comp Computable.snd)
  have c2 : Computable fun t : α × (β × β × γ) => (t.1, t.2.2.1) :=
    Computable.pair Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd))
  exact re_image h1 (Computable.list_cons.comp c1 (Computable.list_cons.comp c2
    (Computable.const [])))

theorem re_two_of_index {D : γ × β × β → Prop} (hD : REPred D) (w : α) {v : γ → α}
    (hv : Computable v) : REPred fun p : List (α × β) => ∃ t : γ × β × β, D t ∧
      p = [(w, t.2.1), (v t.1, t.2.2)] := by
  have c1 : Computable fun t : γ × β × β => (w, t.2.1) :=
    Computable.pair (Computable.const w) (Computable.fst.comp Computable.snd)
  have c2 : Computable fun t : γ × β × β => (v t.1, t.2.2) :=
    Computable.pair (hv.comp Computable.fst) (Computable.snd.comp Computable.snd)
  exact re_image hD (Computable.list_cons.comp c1 (Computable.list_cons.comp c2
    (Computable.const [])))

theorem re_one {D : γ × β → Prop} (hD : REPred D) (w : α) :
    REPred fun p : List (α × β) => ∃ t : γ × β, D t ∧ p = [(w, t.2)] := by
  have c1 : Computable fun t : γ × β => (w, t.2) :=
    Computable.pair (Computable.const w) Computable.snd
  exact re_image hD (Computable.list_cons.comp c1 (Computable.const []))

end Patterns

/-- For every single `n` a program lists the forbidden patterns of level `n`. -/
theorem re_forbidden (hu : Computable u) (n : ℕ) : REPred (Forbidden u n) := by
  have hv : Computable fun i : Fin n => u i := hu.comp (Primrec.to_comp Primrec.fin_val)
  have hA := re_three (α := Word k) (re_not_halts (α := Fin k × Bool)) (re_of_finite
    fun a : Fin (numColours n) × Fin (numColours n) × Fin (numColours n) =>
      ((paint n).symm a.1).1 = 1 ∧ ((paint n).symm a.2.1).1 = 2 ∧ ((paint n).symm a.2.2).1 = 3)
    [] hu
  have hB := re_two (α := Word k) (re_of_finite
    fun a : Fin (numColours n) × Fin (numColours n) × Fin n =>
      ((paint n).symm a.1).2 a.2.2 ≠ ((paint n).symm a.2.1).2 a.2.2) []
  have hC := re_two_of_index (α := Word k) (re_of_finite
    fun t : Fin n × Fin (numColours n) × Fin (numColours n) =>
      Never t.1 ∧ ((paint n).symm t.2.1).1 = 1 ∧ ((paint n).symm t.2.2).1 = 2 ∧
        ((paint n).symm t.2.1).2 t.1 = false) [] hv
  have hD := re_one (α := Word k) (re_of_finite fun t : Fin n × Fin (numColours n) =>
    Never t.1 ∧ ((paint n).symm t.2).1 = 3 ∧ ((paint n).symm t.2).2 t.1 = true) []
  exact (re_or hA (re_or hB (re_or hC hD))).of_eq fun _ => Iff.rfl

/-- The subshift of level `n`. -/
noncomputable def level (s : Fin k → G) (u : ℕ → Word k) (n : ℕ) : Subshift G (numColours n) :=
  ofForbidden s (numColours n) (Forbidden u n)

/-- The subshift of level `n` is given by the four rules. -/
theorem mem_level {y : G → Fin (numColours n)} :
    y ∈ (level s u n).carrier ↔ Allowed s u n fun g => (paint n).symm (y g) := by
  have key0 : ∀ g, y (g * wordValue s []) = y g := fun g => by rw [wordValue_nil, mul_one]
  constructor
  · intro h
    have h' : ∀ g p, Forbidden u n p → ∃ q ∈ p, y (g * wordValue s q.1) ≠ q.2 := h
    refine ⟨fun g e v h1 h2 h3 => ?_, fun g v i => ?_, fun g i hi h1 h2 => ?_,
      fun g i hi h1 => ?_⟩
    · by_contra hh
      obtain ⟨q, hq, hne⟩ := h' g _ (Or.inl ⟨((e, v), y g, y (g * wordValue s (u e)),
        y (g * wordValue s v)), ⟨hh, h1, h2, h3⟩, rfl⟩)
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at hne
        exact hne (key0 g)
      · rcases List.mem_cons.1 hq with hq | hq
        · rw [hq] at hne
          exact hne rfl
        · rw [List.mem_singleton.1 hq] at hne
          exact hne rfl
    · by_contra hh
      obtain ⟨q, hq, hne⟩ := h' g _ (Or.inr (Or.inl ⟨(v, y g, y (g * wordValue s v), i),
        hh, rfl⟩))
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at hne
        exact hne (key0 g)
      · rw [List.mem_singleton.1 hq] at hne
        exact hne rfl
    · by_contra hh
      obtain ⟨q, hq, hne⟩ := h' g _ (Or.inr (Or.inr (Or.inl
        ⟨(i, y g, y (g * wordValue s (u i))),
          ⟨hi, h1, h2, Bool.eq_false_of_not_eq_true hh⟩, rfl⟩)))
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at hne
        exact hne (key0 g)
      · rw [List.mem_singleton.1 hq] at hne
        exact hne rfl
    · by_contra hh
      obtain ⟨q, hq, hne⟩ := h' g _ (Or.inr (Or.inr (Or.inr
        ⟨(i, y g), ⟨hi, h1, Bool.eq_true_of_not_eq_false hh⟩, rfl⟩)))
      rw [List.mem_singleton.1 hq] at hne
      exact hne (key0 g)
  · rintro ⟨hA, hB, hC, hD⟩
    change ∀ g p, Forbidden u n p → ∃ q ∈ p, y (g * wordValue s q.1) ≠ q.2
    intro g p hp
    by_contra hno
    have H : ∀ q ∈ p, y (g * wordValue s q.1) = q.2 :=
      fun q hq => by_contra fun h => hno ⟨q, hq, h⟩
    rcases hp with ⟨⟨⟨e, v⟩, a1, a2, a3⟩, ⟨hh, h1, h2, h3⟩, hp⟩ | ⟨⟨v, a1, a2, i⟩, hne, hp⟩ |
      ⟨⟨i, a1, a2⟩, ⟨hi, h1, h2, h3⟩, hp⟩ | ⟨⟨i, a⟩, ⟨hi, h1, h2⟩, hp⟩
    · rw [hp] at H
      have e1 : y g = a1 := (key0 g).symm.trans (H ([], a1) (List.mem_cons.2 (Or.inl rfl)))
      have e2 : y (g * wordValue s (u e)) = a2 :=
        H (u e, a2) (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
      have e3 : y (g * wordValue s v) = a3 :=
        H (v, a3) (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)))))
      rw [← e1] at h1
      rw [← e2] at h2
      rw [← e3] at h3
      exact hh (hA g e v h1 h2 h3)
    · rw [hp] at H
      have e1 : y g = a1 := (key0 g).symm.trans (H ([], a1) (List.mem_cons.2 (Or.inl rfl)))
      have e2 : y (g * wordValue s v) = a2 :=
        H (v, a2) (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [← e1, ← e2] at hne
      exact hne (hB g v i)
    · rw [hp] at H
      have e1 : y g = a1 := (key0 g).symm.trans (H ([], a1) (List.mem_cons.2 (Or.inl rfl)))
      have e2 : y (g * wordValue s (u i)) = a2 :=
        H (u i, a2) (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [← e1] at h1 h3
      rw [← e2] at h2
      exact Bool.false_ne_true (h3.symm.trans (hC g i hi h1 h2))
    · rw [hp] at H
      have e1 : y g = a := (key0 g).symm.trans (H ([], a) (List.mem_singleton.2 rfl))
      rw [← e1] at h1 h2
      exact Bool.false_ne_true ((hD g i hi h1).symm.trans h2)

theorem mem_level_paint {y : G → Colour n} :
    (fun g => paint n (y g)) ∈ (level s u n).carrier ↔ Allowed s u n y := by
  rw [mem_level]
  simp only [Equiv.symm_apply_apply]

/-! ### The bit that a configuration of flags asks for -/

open Classical in
/-- The bit number `e` that belongs to the flags `x`. -/
noncomputable def mark (s : Fin k → G) (u : ℕ → Word k) (x : G → Fin 4) (e : ℕ) : Bool :=
  decide (Never e ∧ ∃ g, x g = 1 ∧ x (g * wordValue s (u e)) = 2)

open Classical in
theorem mark_of_carries {x : G → Fin 4} {e : ℕ} {g : G} (he : Never e) (h1 : x g = 1)
    (h2 : x (g * wordValue s (u e)) = 2) : mark s u x e = true := by
  unfold mark
  exact decide_eq_true ⟨he, g, h1, h2⟩

open Classical in
theorem mark_of_three (hs : Subgroup.closure (Set.range s) = ⊤) {x : G → Fin 4}
    (hx : Legal s u x) {e : ℕ} {g : G} (he : Never e) (h3 : x g = 3) :
    mark s u x e = false := by
  unfold mark
  refine decide_eq_false ?_
  rintro ⟨-, g', h1, h2⟩
  obtain ⟨v, hv⟩ := exists_word hs (g'⁻¹ * g)
  refine he v.length (hx g' e v h1 h2 ?_)
  rw [hv, mul_inv_cancel_left]
  exact h3

/-! ### The maps between the levels -/

/-- Forget the last bit. -/
noncomputable def forget (n : ℕ) (a : Fin (numColours (n + 1))) : Fin (numColours n) :=
  paint n (((paint (n + 1)).symm a).1, fun i => ((paint (n + 1)).symm a).2 i.castSucc)

theorem paint_symm_forget (a : Fin (numColours (n + 1))) :
    (paint n).symm (forget n a) =
      (((paint (n + 1)).symm a).1, fun i => ((paint (n + 1)).symm a).2 i.castSucc) :=
  (paint n).symm_apply_apply _

theorem forget_paint (a : Colour (n + 1)) :
    forget n (paint (n + 1) a) = paint n (a.1, fun i => a.2 i.castSucc) := by
  unfold forget
  rw [Equiv.symm_apply_apply]

theorem Allowed.forget {y : G → Colour (n + 1)} (h : Allowed s u (n + 1) y) :
    Allowed s u n fun g => ((y g).1, fun i => (y g).2 i.castSucc) :=
  ⟨h.1, fun g v i => h.2.1 g v i.castSucc, fun g i hi h1 h2 => h.2.2.1 g i.castSucc hi h1 h2,
    fun g i hi h1 => h.2.2.2 g i.castSucc hi h1⟩

theorem forget_mem {y : G → Fin (numColours (n + 1))} (h : y ∈ (level s u (n + 1)).carrier) :
    (fun g => forget n (y g)) ∈ (level s u n).carrier :=
  mem_level_paint.2 (mem_level.1 h).forget

/-- Add one more bit. -/
def addBit (a : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) : Bool :=
  if h : i.1 < n then a ⟨i.1, h⟩ else b

theorem addBit_of_lt {a : Fin n → Bool} {b : Bool} {i : Fin (n + 1)} (h : i.1 < n) :
    addBit a b i = a ⟨i.1, h⟩ := dif_pos h

theorem addBit_of_not_lt {a : Fin n → Bool} {b : Bool} {i : Fin (n + 1)} (h : ¬ i.1 < n) :
    addBit a b i = b := dif_neg h

theorem Allowed.addBit (hs : Subgroup.closure (Set.range s) = ⊤) {y : G → Colour n}
    (h : Allowed s u n y) : Allowed s u (n + 1) fun g =>
      ((y g).1, EffectiveDynamics.addBit (y g).2 (mark s u (fun g => (y g).1) n)) := by
  obtain ⟨hA, hB, hC, hD⟩ := h
  have hlast : ∀ i : Fin (n + 1), ¬ i.1 < n → i.1 = n := fun i hi => by
    have := i.2
    omega
  refine ⟨hA, fun g v i => ?_, fun g i hi h1 h2 => ?_, fun g i hi h1 => ?_⟩
  · by_cases h : i.1 < n
    · exact (addBit_of_lt h).trans ((hB g v ⟨i.1, h⟩).trans (addBit_of_lt h).symm)
    · exact (addBit_of_not_lt h).trans (addBit_of_not_lt h).symm
  · by_cases h : i.1 < n
    · exact (addBit_of_lt h).trans (hC g ⟨i.1, h⟩ hi h1 h2)
    · rw [hlast i h] at hi h2
      exact (addBit_of_not_lt h).trans (mark_of_carries (x := fun g => (y g).1) hi h1 h2)
  · by_cases h : i.1 < n
    · exact (addBit_of_lt h).trans (hD g ⟨i.1, h⟩ hi h1)
    · rw [hlast i h] at hi
      exact (addBit_of_not_lt h).trans (mark_of_three hs (x := fun g => (y g).1) hA hi h1)

/-- **The sequence of subshifts.** -/
noncomputable def tower (hs : Subgroup.closure (Set.range s) = ⊤) (u : ℕ → Word k) :
    SubshiftTower G where
  colours := numColours
  space := level s u
  map n y := ⟨fun g => forget n (y.1 g), forget_mem y.2⟩
  continuous_map n := by
    refine Continuous.subtype_mk (continuous_pi fun g => ?_) _
    exact (continuous_of_discreteTopology (f := forget n)).comp
      ((continuous_eval g).comp continuous_subtype_val)
  surjective_map n := by
    intro y
    have h : Allowed s u n fun g => (paint n).symm (y.1 g) := mem_level.1 y.2
    refine ⟨⟨_, mem_level_paint.2 (h.addBit hs)⟩, Subtype.ext (funext fun g => ?_)⟩
    refine (forget_paint _).trans ?_
    refine Eq.trans (congrArg (paint n) ?_) ((paint n).apply_symm_apply (y.1 g))
    exact Prod.ext rfl (funext fun i => addBit_of_lt (i := i.castSucc) i.2)
  map_smul _ _ _ := Subtype.ext rfl

theorem isEffective_tower (hs : Subgroup.closure (Set.range s) = ⊤)
    (hW : ComputablePred fun w : Word k => wordValue s w = 1) (hu : Computable u) (n : ℕ) :
    ((tower hs u).space n).IsEffective :=
  isEffective_ofForbidden hs hW (re_forbidden hu n)

/-! ### Points of the inverse limit -/

/-- The point of the inverse limit that belongs to flags which obey rule (A). -/
noncomputable def point (hs : Subgroup.closure (Set.range s) = ⊤) (x : G → Fin 4)
    (hx : Legal s u x) : (tower hs u).limit :=
  ⟨fun n => ⟨fun g => paint n (x g, fun i => mark s u x i), mem_level_paint.2
    ⟨hx, fun _ _ _ => rfl, fun _ _ hi h1 h2 => mark_of_carries hi h1 h2,
      fun _ _ hi h3 => mark_of_three hs hx hi h3⟩⟩,
    fun _ => Subtype.ext (funext fun _ => forget_paint _)⟩

/-- The flag of a point of the inverse limit at the place 1. -/
noncomputable def flagAt {hs : Subgroup.closure (Set.range s) = ⊤} (p : (tower hs u).limit) :
    Fin 4 :=
  ((paint 0).symm ((p.1 0).1 1)).1

/-- The bit number `e` of a point of the inverse limit, read at the place 1. -/
noncomputable def bitAt {hs : Subgroup.closure (Set.range s) = ⊤} (e : ℕ)
    (p : (tower hs u).limit) : Bool :=
  ((paint (e + 1)).symm ((p.1 (e + 1)).1 1)).2 ⟨e, Nat.lt_succ_self e⟩

variable {hs : Subgroup.closure (Set.range s) = ⊤}

theorem continuous_place (n : ℕ) (g : G) :
    Continuous fun p : (tower hs u).limit => (p.1 n).1 g := by
  have h : Continuous fun p : (tower hs u).limit => p.1 n :=
    (continuous_apply n).comp continuous_subtype_val
  exact (continuous_eval g).comp (continuous_subtype_val.comp h)

theorem continuous_flagAt : Continuous (flagAt : (tower hs u).limit → Fin 4) :=
  (continuous_of_discreteTopology
    (f := fun a : Fin (numColours 0) => ((paint 0).symm a).1)).comp (continuous_place 0 1)

theorem continuous_bitAt (e : ℕ) : Continuous (bitAt e : (tower hs u).limit → Bool) :=
  (continuous_of_discreteTopology (f := fun a : Fin (numColours (e + 1)) =>
    ((paint (e + 1)).symm a).2 ⟨e, Nat.lt_succ_self e⟩)).comp (continuous_place (e + 1) 1)

/-- All levels of a point have the same flags. -/
theorem flag_eq (p : (tower hs u).limit) (n : ℕ) (g : G) :
    ((paint n).symm ((p.1 n).1 g)).1 = ((paint 0).symm ((p.1 0).1 g)).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : forget n ((p.1 (n + 1)).1 g) = (p.1 n).1 g :=
      congrFun (congrArg Subtype.val (p.2 n)) g
    have h1 := (congrArg Prod.fst (paint_symm_forget ((p.1 (n + 1)).1 g))).symm
    exact (h1.trans (congrArg (fun a => ((paint n).symm a).1) h)).trans ih

theorem flagAt_inv_smul (g : G) (p : (tower hs u).limit) :
    flagAt (g⁻¹ • p) = ((paint 0).symm ((p.1 0).1 g)).1 := by
  change ((paint 0).symm ((p.1 0).1 ((g⁻¹)⁻¹ * 1))).1 = _
  rw [inv_inv, mul_one]

theorem allowed_point (p : (tower hs u).limit) (n : ℕ) :
    Allowed s u n fun g => (paint n).symm ((p.1 n).1 g) :=
  mem_level.1 (p.1 n).2

/-- The bits do not change under the action. -/
theorem bitAt_smul (e : ℕ) (g : G) (p : (tower hs u).limit) : bitAt e (g • p) = bitAt e p := by
  obtain ⟨v, hv⟩ := exists_word hs g⁻¹
  have h : ((paint (e + 1)).symm ((p.1 (e + 1)).1 1)).2 ⟨e, Nat.lt_succ_self e⟩ =
      ((paint (e + 1)).symm ((p.1 (e + 1)).1 (1 * wordValue s v))).2 ⟨e, Nat.lt_succ_self e⟩ :=
    (allowed_point p (e + 1)).2.1 1 v ⟨e, Nat.lt_succ_self e⟩
  rw [hv, one_mul] at h
  change ((paint (e + 1)).symm ((p.1 (e + 1)).1 (g⁻¹ * 1))).2 ⟨e, Nat.lt_succ_self e⟩ = _
  rw [mul_one]
  exact h.symm

/-- If machine `e` never stops, then its bit is `true` in every point with flag `1` at the
place `1` and flag `2` at the place `γ_e`. -/
theorem bitAt_of_carries {e : ℕ} (he : Never e) {p : (tower hs u).limit} (h1 : flagAt p = 1)
    (h2 : flagAt ((wordValue s (u e))⁻¹ • p) = 2) : bitAt e p = true := by
  refine (allowed_point p (e + 1)).2.2.1 1 ⟨e, Nat.lt_succ_self e⟩ he
    ((flag_eq p (e + 1) 1).trans h1) ?_
  rw [flagAt_inv_smul] at h2
  rw [one_mul]
  exact (flag_eq p (e + 1) _).trans h2

/-- If machine `e` never stops, then its bit is `false` in every point with flag `3`. -/
theorem bitAt_of_three {e : ℕ} (he : Never e) {p : (tower hs u).limit} (h3 : flagAt p = 3) :
    bitAt e p = false :=
  (allowed_point p (e + 1)).2.2.2 1 ⟨e, Nat.lt_succ_self e⟩ he ((flag_eq p (e + 1) 1).trans h3)

theorem flag_point {x : G → Fin 4} (hx : Legal s u x) (g : G) :
    ((paint 0).symm (((point hs x hx).1 0).1 g)).1 = x g :=
  congrArg Prod.fst ((paint 0).symm_apply_apply (x g, fun i => mark s u x i))

/-- The inverse limit is not empty. -/
theorem nonempty_limit : Nonempty (tower hs u).limit := by
  have h0 : ¬ (0 : Fin 4) = 1 := by decide
  exact ⟨point hs (fun _ => 0) fun _ _ _ h => absurd h h0⟩

/-- **If machine `e` stops, then some point has flag `1` at `1`, flag `2` at `γ_e`, and flag `3`
somewhere far away.** -/
theorem exists_point [Infinite G]
    (hinj : ∀ a b, wordValue s (u a) = wordValue s (u b) → a = b)
    (hne : ∀ e, wordValue s (u e) ≠ 1) {e : ℕ} (he : ¬ Never e) :
    ∃ p : (tower hs u).limit, flagAt p = 1 ∧ flagAt ((wordValue s (u e))⁻¹ • p) = 2 ∧
      ∃ l : G, flagAt (l⁻¹ • p) = 3 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, halts e t := not_forall_not.1 he
  have hfin : (wordValue s '' {w : Word k | w.length < t} ∪ {1, wordValue s (u e)}).Finite :=
    ((List.finite_length_lt (Fin k × Bool) t).image _).union
      ((Set.finite_singleton _).insert _)
  obtain ⟨l, hl⟩ := hfin.exists_notMem
  have hl0 : ∀ w : Word k, wordValue s w = l → t ≤ w.length := fun w hw =>
    not_lt.1 fun h => hl (Or.inl ⟨w, h, hw⟩)
  have hl1 : l ≠ 1 := fun h => hl (Or.inr (Or.inl h))
  have hl2 : l ≠ wordValue s (u e) := fun h => hl (Or.inr (Or.inr h))
  obtain ⟨x, hx⟩ : ∃ x : G → Fin 4, ∀ g, x g =
      if g = 1 then 1 else if g = wordValue s (u e) then 2 else if g = l then 3 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hall : ∀ g, (g = 1 ∧ x g = 1) ∨ (g = wordValue s (u e) ∧ x g = 2) ∨
      (g = l ∧ x g = 3) ∨ x g = 0 := by
    intro g
    by_cases h1 : g = 1
    · exact Or.inl ⟨h1, by rw [hx, if_pos h1]⟩
    · by_cases h2 : g = wordValue s (u e)
      · exact Or.inr (Or.inl ⟨h2, by rw [hx, if_neg h1, if_pos h2]⟩)
      · by_cases h3 : g = l
        · exact Or.inr (Or.inr (Or.inl ⟨h3, by rw [hx, if_neg h1, if_neg h2, if_pos h3]⟩))
        · exact Or.inr (Or.inr (Or.inr (by rw [hx, if_neg h1, if_neg h2, if_neg h3])))
  have i1 : ∀ g, x g = 1 → g = 1 := by
    intro g hg
    rcases hall g with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact h
    all_goals
      rw [h] at hg
      exact absurd hg (by decide)
  have i2 : ∀ g, x g = 2 → g = wordValue s (u e) := by
    intro g hg
    rcases hall g with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | h
    · rw [h] at hg
      exact absurd hg (by decide)
    · exact h
    all_goals
      rw [h] at hg
      exact absurd hg (by decide)
  have i3 : ∀ g, x g = 3 → g = l := by
    intro g hg
    rcases hall g with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | h
    · rw [h] at hg
      exact absurd hg (by decide)
    · rw [h] at hg
      exact absurd hg (by decide)
    · exact h
    · rw [h] at hg
      exact absurd hg (by decide)
  have hL : Legal s u x := by
    intro g e' v h1 h2 h3
    rw [i1 g h1, one_mul] at h2 h3
    rw [hinj e' e (i2 _ h2)]
    exact halts_mono (hl0 v (i3 _ h3)) ht
  refine ⟨point hs x hL, (flag_point hL 1).trans ?_, ?_, l, ?_⟩
  · rw [hx, if_pos rfl]
  · rw [flagAt_inv_smul]
    refine (flag_point hL _).trans ?_
    rw [hx, if_neg (hne e), if_pos rfl]
  · rw [flagAt_inv_smul]
    refine (flag_point hL _).trans ?_
    rw [hx, if_neg hl1, if_neg hl2, if_pos rfl]

end EffectiveDynamics

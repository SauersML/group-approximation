import GroupApproximation.EffectiveDynamics.Words

/-!
# The integers have decidable word problem and decidable domino problem

This is well known. It is here because it shows that Question 5.2 of Barbieri and Poirier is about
at least one infinite group, so that the literal answer to the question is "no".

The idea for the domino problem: let `L` be a bound for the size of the forbidden patterns, let `m`
be the number of colours and `N = m ^ (2 L) + 2 L + 1`. If a row of `N` integers can be coloured
without a forbidden pattern, then two windows of length `2 L` in it have the same colours, and the
part between them can be repeated periodically. So it is enough to try all colourings of a row of
length `N`.
-/

namespace EffectiveDynamics

/-- The generator of the integers, written multiplicatively. -/
def unit (_ : Fin 1) : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem closure_unit : Subgroup.closure (Set.range unit) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have h : g = unit 0 ^ Multiplicative.toAdd g := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow]
    change _ = Multiplicative.toAdd g • (1 : ℤ)
    rw [smul_eq_mul, mul_one]
  have h0 : unit 0 ∈ Set.range unit := ⟨0, rfl⟩
  rw [h]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure h0) _

/-- The number of letters `+1` in a word. -/
def ups (w : Word 1) : ℕ := w.foldr (fun p n => bif p.2 then n + 1 else n) 0

/-- The number of letters `-1` in a word. -/
def downs (w : Word 1) : ℕ := w.foldr (fun p n => bif p.2 then n else n + 1) 0

theorem primrec_ups : Primrec ups := by
  have h : Primrec fun q : Word 1 × (Fin 1 × Bool) × ℕ => bif q.2.1.2 then q.2.2 + 1 else q.2.2 :=
    Primrec.cond (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (f := fun w : Word 1 => w) (g := fun _ => 0)
    (h := fun _ q => bif q.1.2 then q.2 + 1 else q.2) Primrec.id (Primrec.const 0) h

theorem primrec_downs : Primrec downs := by
  have h : Primrec fun q : Word 1 × (Fin 1 × Bool) × ℕ => bif q.2.1.2 then q.2.2 else q.2.2 + 1 :=
    Primrec.cond (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr (f := fun w : Word 1 => w) (g := fun _ => 0)
    (h := fun _ q => bif q.1.2 then q.2 else q.2 + 1) Primrec.id (Primrec.const 0) h

theorem ups_add_downs (w : Word 1) : ups w + downs w = w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [List.length_cons, ← ih]
    cases b
    · change ups w + (downs w + 1) = ups w + downs w + 1
      omega
    · change ups w + 1 + downs w = ups w + downs w + 1
      omega

theorem toAdd_wordValue (w : Word 1) :
    Multiplicative.toAdd (wordValue unit w) = (ups w : ℤ) - (downs w : ℤ) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [wordValue_cons, toAdd_mul, ih]
    cases b
    · change (-1 : ℤ) + ((ups w : ℤ) - (downs w : ℤ)) = (ups w : ℤ) - ((downs w + 1 : ℕ) : ℤ)
      push_cast
      ring
    · change (1 : ℤ) + ((ups w : ℤ) - (downs w : ℤ)) = ((ups w + 1 : ℕ) : ℤ) - (downs w : ℤ)
      push_cast
      ring

/-- **The integers have decidable word problem.** -/
theorem hasDecidableWordProblem_int : HasDecidableWordProblem (Multiplicative ℤ) := by
  refine ⟨1, unit, closure_unit, ?_⟩
  refine (Primrec.eq.comp primrec_ups primrec_downs).computablePred.of_eq fun w => ?_
  constructor
  · intro h
    have h1 : Multiplicative.toAdd (wordValue unit w) = 0 := by
      rw [toAdd_wordValue, h, sub_self]
    exact Multiplicative.toAdd.injective h1
  · intro h
    have h1 := toAdd_wordValue w
    rw [h] at h1
    have h2 : (0 : ℤ) = (ups w : ℤ) - (downs w : ℤ) := h1
    omega

/-! ### Colourings of a row -/

/-- All lists of length `N` with members below `m`. -/
def allRows (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | N + 1 => (allRows m N).flatMap fun v => (List.range m).map fun a => a :: v

theorem mem_allRows {m N : ℕ} {v : List ℕ} :
    v ∈ allRows m N ↔ v.length = N ∧ ∀ a ∈ v, a < m := by
  induction N generalizing v with
  | zero =>
    constructor
    · intro h
      rw [List.mem_singleton.1 h]
      exact ⟨rfl, by simp⟩
    · rintro ⟨h, -⟩
      rw [List.length_eq_zero_iff.1 h]
      exact List.mem_singleton.2 rfl
  | succ N ih =>
    constructor
    · intro h
      obtain ⟨v', hv', h⟩ := List.mem_flatMap.1 h
      obtain ⟨a, ha, h⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := ih.1 hv'
      rw [← h]
      refine ⟨by rw [List.length_cons, h1], fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with hb | hb
      · rw [hb]
        exact List.mem_range.1 ha
      · exact h2 b hb
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v =>
        have h3 : v.length = N := by simpa using h1
        exact List.mem_flatMap.2 ⟨v, ih.2 ⟨h3, fun b hb => h2 b (List.mem_cons_of_mem _ hb)⟩,
          List.mem_map.2 ⟨a, List.mem_range.2 (h2 a (List.mem_cons.2 (Or.inl rfl))), rfl⟩⟩

theorem primrec_allRows : Primrec₂ allRows := by
  have h1 : Primrec₂ fun (r : (ℕ × ℕ × List (List ℕ)) × List ℕ) (a : ℕ) => a :: r.2 :=
    (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  have h2 : Primrec₂ fun (q : ℕ × ℕ × List (List ℕ)) (v : List ℕ) =>
      (List.range q.1).map fun a => a :: v :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) h1).to₂
  have h3 : Primrec₂ fun (m : ℕ) (q : ℕ × List (List ℕ)) =>
      q.2.flatMap fun v => (List.range m).map fun a => a :: v :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) h2).to₂
  refine (Primrec.nat_rec (f := fun _ : ℕ => [[]]) (Primrec.const [[]]) h3).of_eq
    fun m N => ?_
  induction N with
  | zero => rfl
  | succ N ih =>
    exact congrArg (fun R : List (List ℕ) =>
      R.flatMap fun v => (List.range m).map fun a => a :: v) ih

/-- A pattern: at the place of the word stands the number. -/
abbrev RowPattern := List (Word 1 × ℕ)

/-- An upper bound for the length of all words in all patterns. -/
def reach (P : List RowPattern) : ℕ := P.flatten.foldr (fun c n => c.1.length + n) 0

theorem primrec_reach : Primrec reach := by
  have h : Primrec fun q : List RowPattern × (Word 1 × ℕ) × ℕ => q.2.1.1.length + q.2.2 :=
    Primrec.nat_add.comp
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (f := fun P : List RowPattern => P.flatten) (g := fun _ => 0)
    (h := fun _ q => q.1.1.length + q.2) Primrec.list_flatten (Primrec.const 0) h

theorem length_le_reach {P : List RowPattern} {p : RowPattern} (hp : p ∈ P) {c : Word 1 × ℕ}
    (hc : c ∈ p) : c.1.length ≤ reach P := by
  have key : ∀ l : RowPattern, c ∈ l → c.1.length ≤ l.foldr (fun c n => c.1.length + n) 0 := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons d l ih =>
      intro h
      rw [List.foldr_cons]
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        omega
      · have := ih h
        omega
  exact key _ (List.mem_flatten.2 ⟨p, hp, hc⟩)

/-- The place of the word `w` in a row, if the pattern stands at the place `n + L`. -/
def place (L n : ℕ) (w : Word 1) : ℕ := n + ups w + (L - downs w)

/-- The row `v` contains none of the patterns. -/
def Avoids (P : List RowPattern) (r : ℕ × List ℕ) : Prop :=
  ∀ p ∈ P, ∀ n ∈ List.range (r.2.length - 2 * r.1),
    ¬ ∀ c ∈ p, r.2.getD (place r.1 n c.1) 0 = c.2

theorem primrec_avoids : PrimrecRel Avoids := by
  have h1 : PrimrecRel fun (c : Word 1 × ℕ) (t : ℕ × ℕ × List ℕ) =>
      t.2.2.getD (place t.2.1 t.1 c.1) 0 = c.2 := by
    have hw : Primrec fun q : (Word 1 × ℕ) × ℕ × ℕ × List ℕ => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hp : Primrec fun q : (Word 1 × ℕ) × ℕ × ℕ × List ℕ => place q.2.2.1 q.2.1 q.1.1 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (primrec_ups.comp hw))
        (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (primrec_downs.comp hw))
    exact Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hp)
      (Primrec.snd.comp Primrec.fst)
  have h2 : PrimrecRel fun (p : RowPattern) (t : ℕ × ℕ × List ℕ) =>
      ¬ ∀ c ∈ p, t.2.2.getD (place t.2.1 t.1 c.1) 0 = c.2 := h1.forall_mem_list.not
  have h3 : PrimrecRel fun (n : ℕ) (r : RowPattern × ℕ × List ℕ) =>
      ¬ ∀ c ∈ r.1, r.2.2.getD (place r.2.1 n c.1) 0 = c.2 :=
    h2.comp (f := fun q : ℕ × RowPattern × ℕ × List ℕ => q.2.1)
      (g := fun q => (q.1, q.2.2)) (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have h4 : PrimrecRel fun (p : RowPattern) (r : ℕ × List ℕ) =>
      ∀ n ∈ List.range (r.2.length - 2 * r.1),
        ¬ ∀ c ∈ p, r.2.getD (place r.1 n c.1) 0 = c.2 :=
    h3.forall_mem_list.comp
      (f := fun q : RowPattern × ℕ × List ℕ => List.range (q.2.2.length - 2 * q.2.1))
      (g := fun q => q)
      (Primrec.list_range.comp (Primrec.nat_sub.comp
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))))
      Primrec.id
  exact h4.forall_mem_list

/-- The length of the rows that are tried. -/
def rowLength (m L : ℕ) : ℕ := m ^ (2 * L) + 2 * L + 1

/-- Two windows with the same colours give a periodic colouring that agrees with the row up to the
end of the second window. -/
theorem periodic_eq {v : ℕ → ℕ} {T W : ℕ} (hT : 0 < T) (h : ∀ t < W, v t = v (T + t)) :
    ∀ r, r < T + W → v (r % T) = v r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    by_cases hrT : r < T
    · rw [Nat.mod_eq_of_lt hrT]
    · obtain ⟨t, rfl⟩ : ∃ t, r = T + t := ⟨r - T, by omega⟩
      rw [Nat.add_mod_left, ih t (by omega) (by omega)]
      exact h t (by omega)

/-- **It is enough to try all colourings of one long row.** -/
theorem exists_colouring_iff (m : ℕ) (P : List RowPattern) :
    (∃ x : Multiplicative ℤ → ℕ, (∀ g, x g < m) ∧
        ∀ p ∈ P, ∀ g, ¬ ∀ c ∈ p, x (g * wordValue unit c.1) = c.2) ↔
      ∃ v ∈ allRows m (rowLength m (reach P)), Avoids P (reach P, v) := by
  have hplace : ∀ {p : RowPattern}, p ∈ P → ∀ {c : Word 1 × ℕ}, c ∈ p →
      downs c.1 ≤ reach P ∧ ups c.1 ≤ reach P := by
    intro p hp c hc
    have h1 := length_le_reach hp hc
    have h2 := ups_add_downs c.1
    omega
  constructor
  · rintro ⟨x, hx, hP⟩
    refine ⟨(List.range (rowLength m (reach P))).map fun i : ℕ => x (Multiplicative.ofAdd (i : ℤ)),
      mem_allRows.2 ⟨by simp, fun a ha => ?_⟩, fun p hp n hn hall => ?_⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 ha
      rw [← hi]
      exact hx _
    · refine hP p hp (Multiplicative.ofAdd ((n : ℤ) + (reach P : ℤ))) fun c hc => ?_
      obtain ⟨h1, h2⟩ := hplace hp hc
      have hn' : n < rowLength m (reach P) - 2 * reach P := by simpa using hn
      have h3 : place (reach P) n c.1 < rowLength m (reach P) := by
        unfold place
        omega
      have h4 := hall c hc
      have h5 : ((List.range (rowLength m (reach P))).map fun i : ℕ =>
          x (Multiplicative.ofAdd (i : ℤ))).getD (place (reach P) n c.1) 0 =
            x (Multiplicative.ofAdd ((place (reach P) n c.1 : ℕ) : ℤ)) := by
        simp [h3]
      rw [← h4]
      refine Eq.trans (congrArg x ?_) h5.symm
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_wordValue, toAdd_ofAdd, toAdd_ofAdd]
      unfold place
      omega
  · rintro ⟨u, hu, hP⟩
    obtain ⟨hlen, hum⟩ := mem_allRows.1 hu
    obtain ⟨L, hL⟩ : ∃ L, L = reach P := ⟨_, rfl⟩
    rw [← hL] at hlen hP hplace
    have hlen' : u.length = m ^ (2 * L) + 2 * L + 1 := hlen
    have hent : ∀ i, i < u.length → u.getD i 0 < m := by
      intro i hi
      rw [List.getD_eq_getElem u 0 hi]
      exact hum _ (List.getElem_mem hi)
    -- two windows with the same colours
    obtain ⟨i, j, hij, hj, hwin⟩ : ∃ i j, i < j ∧ j ≤ m ^ (2 * L) ∧
        ∀ t < 2 * L, u.getD (i + t) 0 = u.getD (j + t) 0 := by
      let F : Fin (m ^ (2 * L) + 1) → Fin (2 * L) → Fin m := fun i t =>
        ⟨u.getD (i.1 + t.1) 0, hent _ (by have := i.2; have := t.2; omega)⟩
      have hcard : Fintype.card (Fin (2 * L) → Fin m) <
          Fintype.card (Fin (m ^ (2 * L) + 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        exact Nat.lt_succ_self _
      obtain ⟨i, j, hne, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
      have hF' : ∀ t < 2 * L, u.getD (i.1 + t) 0 = u.getD (j.1 + t) 0 := fun t ht =>
        congrArg Fin.val (congrFun hF ⟨t, ht⟩)
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hi := i.2
      have hj := j.2
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact ⟨i.1, j.1, h, by omega, hF'⟩
      · exact ⟨j.1, i.1, h, by omega, fun t ht => (hF' t ht).symm⟩
    obtain ⟨T, rfl⟩ : ∃ T, j = i + T + 1 := ⟨j - i - 1, by omega⟩
    have hT : 0 < T + 1 := Nat.succ_pos T
    have hper := periodic_eq (v := fun r => u.getD (i + r) 0) hT (W := 2 * L) fun t ht => by
      have h := hwin t ht
      have e : i + T + 1 + t = i + (T + 1 + t) := by omega
      rw [e] at h
      exact h
    refine ⟨fun g => u.getD (i + (Multiplicative.toAdd g % ((T + 1 : ℕ) : ℤ)).toNat) 0,
      fun g => ?_, fun p hp g hall => ?_⟩
    · apply hent
      have h1 := Int.emod_lt_of_pos (Multiplicative.toAdd g)
        (show (0 : ℤ) < ((T + 1 : ℕ) : ℤ) by omega)
      omega
    · obtain ⟨z, hz⟩ : ∃ z : ℤ, z = Multiplicative.toAdd g - (L : ℤ) := ⟨_, rfl⟩
      have hpos : (0 : ℤ) < ((T + 1 : ℕ) : ℤ) := by omega
      have h1 := Int.emod_lt_of_pos z hpos
      have h0 := Int.emod_nonneg z (ne_of_gt hpos)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = z % ((T + 1 : ℕ) : ℤ) :=
        ⟨(z % ((T + 1 : ℕ) : ℤ)).toNat, Int.toNat_of_nonneg h0⟩
      refine hP p hp (i + n) (List.mem_range.2 ?_) fun c hc => ?_
      · change i + n < u.length - 2 * L
        omega
      · obtain ⟨h2, h3⟩ := hplace hp hc
        have h4 := hall c hc
        change u.getD (place L (i + n) c.1) 0 = c.2
        rw [← h4]
        obtain ⟨r, hr⟩ : ∃ r : ℕ, r = n + ups c.1 + (L - downs c.1) := ⟨_, rfl⟩
        have h5 : place L (i + n) c.1 = i + r := by
          unfold place
          omega
        have h6 : Multiplicative.toAdd (g * wordValue unit c.1) =
            (r : ℤ) + ((T + 1 : ℕ) : ℤ) * (z / ((T + 1 : ℕ) : ℤ)) := by
          have h7 := Int.emod_def z ((T + 1 : ℕ) : ℤ)
          have h8 : (r : ℤ) = n + ups c.1 + (L - downs c.1) := by omega
          rw [toAdd_mul, toAdd_wordValue, h8]
          linarith
        have h9 : (Multiplicative.toAdd (g * wordValue unit c.1) % ((T + 1 : ℕ) : ℤ)).toNat =
            r % (T + 1) := by
          rw [h6, Int.add_mul_emod_self_left, ← Int.natCast_mod, Int.toNat_natCast]
        change u.getD (place L (i + n) c.1) 0 =
          u.getD (i + (Multiplicative.toAdd (g * wordValue unit c.1) % ((T + 1 : ℕ) : ℤ)).toNat) 0
        rw [h5, h9]
        exact (hper r (by omega)).symm

/-- **The integers have decidable domino problem.** -/
theorem hasDecidableDominoProblem_int : HasDecidableDominoProblem (Multiplicative ℤ) := by
  refine ⟨1, unit, closure_unit, ?_⟩
  have hL : Primrec fun q : ℕ × List RowPattern => reach q.2 := primrec_reach.comp Primrec.snd
  have hN : Primrec fun q : ℕ × List RowPattern => rowLength q.1 (reach q.2) := by
    have h2 : Primrec fun q : ℕ × List RowPattern => 2 * reach q.2 :=
      Primrec.nat_mul.comp (Primrec.const 2) hL
    exact Primrec.succ.comp (Primrec.nat_add.comp
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.fst h2) h2)
  have h1 : PrimrecRel fun (v : List ℕ) (P : List RowPattern) => Avoids P (reach P, v) :=
    primrec_avoids.comp (f := fun q : List ℕ × List RowPattern => q.2)
      (g := fun q => (reach q.2, q.1)) Primrec.snd
      ((primrec_reach.comp Primrec.snd).pair Primrec.fst)
  have h2 : PrimrecPred fun q : ℕ × List RowPattern =>
      ∃ v ∈ allRows q.1 (rowLength q.1 (reach q.2)), Avoids q.2 (reach q.2, v) :=
    h1.exists_mem_list.comp (primrec_allRows.comp Primrec.fst hN) Primrec.snd
  exact h2.computablePred.of_eq fun q => (exists_colouring_iff q.1 q.2).symm

end EffectiveDynamics

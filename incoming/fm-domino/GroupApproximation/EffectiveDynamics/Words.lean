import GroupApproximation.EffectiveDynamics.Statement
import GroupApproximation.EffectiveDynamics.Enumerable

/-!
# Words over a finite generating set

Every element is the value of a word. If the word problem is decidable, then equality and
inequality of the values of two words can be confirmed; and if moreover the group is infinite,
then a program lists words with pairwise different values.
-/

namespace EffectiveDynamics

open Encodable

variable {G : Type*} [Group G] {k : ℕ} {s : Fin k → G}

@[simp] theorem wordValue_nil : wordValue s [] = 1 := rfl

theorem wordValue_cons (p : Fin k × Bool) (w : Word k) :
    wordValue s (p :: w) = letterValue s p * wordValue s w := by
  unfold wordValue
  rw [List.map_cons, List.prod_cons]

theorem wordValue_append (v w : Word k) :
    wordValue s (v ++ w) = wordValue s v * wordValue s w := by
  induction v with
  | nil => rw [List.nil_append, wordValue_nil, one_mul]
  | cons p v ih => rw [List.cons_append, wordValue_cons, wordValue_cons, ih, mul_assoc]

theorem letterValue_true (i : Fin k) : letterValue s (i, true) = s i := rfl

theorem letterValue_false (i : Fin k) : letterValue s (i, false) = (s i)⁻¹ := rfl

theorem letterValue_not (p : Fin k × Bool) :
    letterValue s (p.1, !p.2) = (letterValue s p)⁻¹ := by
  obtain ⟨i, b⟩ := p
  cases b
  · change s i = ((s i)⁻¹)⁻¹
    rw [inv_inv]
  · rfl

/-- The inverse word. -/
def invWord (w : Word k) : Word k := (w.map fun p => (p.1, !p.2)).reverse

theorem wordValue_invWord (w : Word k) : wordValue s (invWord w) = (wordValue s w)⁻¹ := by
  induction w with
  | nil => exact (inv_one (G := G)).symm
  | cons p w ih =>
    have h : invWord (p :: w) = invWord w ++ [(p.1, !p.2)] := by
      unfold invWord
      rw [List.map_cons, List.reverse_cons]
    rw [h, wordValue_append, ih, wordValue_cons, wordValue_cons, wordValue_nil, mul_one,
      letterValue_not, mul_inv_rev]

theorem primrec_invWord : Primrec (invWord : Word k → Word k) := by
  have h : Primrec fun q : Word k × (Fin k × Bool) => (q.2.1, !q.2.2) :=
    (Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_reverse.comp (Primrec.list_map Primrec.id h.to₂)

theorem exists_word (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : Word k, wordValue s w = g := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by
    rw [hs]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[(i, true)], by rw [wordValue_cons, wordValue_nil, mul_one, letterValue_true]⟩
  | one => exact ⟨[], wordValue_nil⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v ++ w, by rw [wordValue_append, hv, hw]⟩
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    exact ⟨invWord w, by rw [wordValue_invWord, hw]⟩

/-! ### Consequences of a decidable word problem -/

theorem computable_wordDiff :
    Computable fun q : Word k × Word k => invWord q.2 ++ q.1 :=
  (Primrec.list_append.comp (primrec_invWord.comp Primrec.snd) Primrec.fst).to_comp

theorem wordDiff_iff (q : Word k × Word k) :
    wordValue s (invWord q.2 ++ q.1) = 1 ↔ wordValue s q.1 = wordValue s q.2 := by
  rw [wordValue_append, wordValue_invWord, inv_mul_eq_one, eq_comm]

theorem re_wordValue_eq (hW : ComputablePred fun w : Word k => wordValue s w = 1) :
    REPred fun q : Word k × Word k => wordValue s q.1 = wordValue s q.2 :=
  (re_comp hW.to_re computable_wordDiff).of_eq wordDiff_iff

theorem re_wordValue_ne (hW : ComputablePred fun w : Word k => wordValue s w = 1) :
    REPred fun q : Word k × Word k => wordValue s q.1 ≠ wordValue s q.2 :=
  (re_comp hW.not.to_re computable_wordDiff).of_eq fun q => not_congr (wordDiff_iff q)

/-- Word number `n`. -/
def wordNumber (k n : ℕ) : Word k := ((decode n : Option (Word k))).getD []

theorem primrec_wordNumber : Primrec (wordNumber k) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem wordNumber_encode (w : Word k) : wordNumber k (encode w) = w := by
  unfold wordNumber
  rw [encodek, Option.getD_some]

/-- The word with number `n` has a value that is not 1 and does not occur before. -/
def Fresh (s : Fin k → G) (n : ℕ) : Prop :=
  wordValue s (wordNumber k n) ≠ 1 ∧
    ∀ m ∈ List.range n, wordValue s (wordNumber k m) ≠ wordValue s (wordNumber k n)

theorem computablePred_fresh (hW : ComputablePred fun w : Word k => wordValue s w = 1) :
    ComputablePred (Fresh s) := by
  have hu : Computable (wordNumber k) := primrec_wordNumber.to_comp
  have hr : Computable fun n : ℕ => (List.range n, n) :=
    (Primrec.list_range.pair Primrec.id).to_comp
  have hp : Computable fun q : ℕ × ℕ => (wordNumber k q.1, wordNumber k q.2) :=
    (hu.comp Computable.fst).pair (hu.comp Computable.snd)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · have h1 : REPred fun n : ℕ => ¬ wordValue s (wordNumber k n) = 1 :=
      re_comp hW.not.to_re hu
    have h2 : REPred fun q : ℕ × ℕ =>
        wordValue s (wordNumber k q.1) ≠ wordValue s (wordNumber k q.2) :=
      re_comp (re_wordValue_ne hW) hp
    have h3 := re_forall_mem
      (p := fun m n => wordValue s (wordNumber k m) ≠ wordValue s (wordNumber k n)) h2
    exact re_and h1 (re_comp h3 hr)
  · have h1 : REPred fun n : ℕ => wordValue s (wordNumber k n) = 1 := re_comp hW.to_re hu
    have h2 : REPred fun q : ℕ × ℕ =>
        wordValue s (wordNumber k q.1) = wordValue s (wordNumber k q.2) :=
      re_comp (re_wordValue_eq hW) hp
    have h4 : REPred fun q : ℕ × ℕ => q.2 < q.1 :=
      re_of_primrec (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    have h5 : REPred fun q : ℕ × ℕ =>
        wordValue s (wordNumber k q.2) = wordValue s (wordNumber k q.1) :=
      re_comp h2 (Computable.snd.pair Computable.fst)
    have h6 := re_exists (p := fun n m => m < n ∧
      wordValue s (wordNumber k m) = wordValue s (wordNumber k n)) (re_and h4 h5)
    refine (re_or h1 h6).of_eq fun n => ?_
    unfold Fresh
    constructor
    · rintro (h | ⟨m, hm, h⟩) hn
      · exact hn.1 h
      · exact hn.2 m (List.mem_range.2 hm) h
    · intro h
      by_contra hn
      rw [not_or] at hn
      exact h ⟨hn.1, fun m hm hmn => hn.2 ⟨m, List.mem_range.1 hm, hmn⟩⟩

theorem infinite_fresh [Infinite G] (hs : Subgroup.closure (Set.range s) = ⊤) :
    (setOf (Fresh s)).Infinite := by
  classical
  intro hfin
  have huniv : (Set.univ : Set G) ⊆
      insert 1 ((fun n => wordValue s (wordNumber k n)) '' setOf (Fresh s)) := by
    intro g _
    have hex : ∃ n, wordValue s (wordNumber k n) = g := by
      obtain ⟨w, hw⟩ := exists_word hs g
      exact ⟨encode w, by rw [wordNumber_encode, hw]⟩
    by_cases hg : g = 1
    · exact Set.mem_insert_iff.2 (Or.inl hg)
    · refine Set.mem_insert_iff.2 (Or.inr ⟨Nat.find hex, ⟨?_, ?_⟩, Nat.find_spec hex⟩)
      · rw [Nat.find_spec hex]
        exact hg
      · intro m hm
        rw [Nat.find_spec hex]
        exact Nat.find_min hex (List.mem_range.1 hm)
  exact Set.infinite_univ (((hfin.image _).insert 1).subset huniv)

/-- **In an infinite group with decidable word problem a program lists words with pairwise
different values, all different from 1.** -/
theorem exists_computable_distinct [Infinite G] (hs : Subgroup.closure (Set.range s) = ⊤)
    (hW : ComputablePred fun w : Word k => wordValue s w = 1) :
    ∃ u : ℕ → Word k, Computable u ∧ (∀ a b, wordValue s (u a) = wordValue s (u b) → a = b) ∧
      ∀ e, wordValue s (u e) ≠ 1 := by
  classical
  have hF := computablePred_fresh hW
  have hFd : Computable fun n => decide (Fresh s n) := hF.decide
  have hinf := infinite_fresh hs
  have hc : ∀ n, Nat.rec (motive := fun _ => ℕ) 0
      (fun y IH => cond (decide (Fresh s y)) (IH + 1) IH) n = Nat.count (Fresh s) n := by
    intro n
    induction n with
    | zero => exact (Nat.count_zero _).symm
    | succ n ih =>
      change cond (decide (Fresh s n)) (Nat.rec (motive := fun _ => ℕ) 0
        (fun y IH => cond (decide (Fresh s y)) (IH + 1) IH) n + 1) (Nat.rec (motive := fun _ => ℕ) 0
        (fun y IH => cond (decide (Fresh s y)) (IH + 1) IH) n) = _
      rw [ih, Nat.count_succ]
      by_cases h : Fresh s n <;> simp [h]
  have hcount : Computable fun n => Nat.count (Fresh s) n := by
    have hh : Computable fun q : ℕ × ℕ × ℕ =>
        cond (decide (Fresh s q.2.1)) (q.2.2 + 1) q.2.2 :=
      Computable.cond (hFd.comp (Computable.fst.comp Computable.snd))
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
    exact (Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => 0)
      (h := fun _ q => cond (decide (Fresh s q.1)) (q.2 + 1) q.2)
      Computable.id (Computable.const 0) hh).of_eq hc
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → ℕ → Prop, ∀ e n, P e n ↔
      Fresh s n ∧ Nat.count (Fresh s) n = e := ⟨_, fun _ _ => Iff.rfl⟩
  have hP : ComputablePred fun q : ℕ × ℕ => P q.1 q.2 := by
    have h0 : Computable fun r : ℕ × ℕ => decide (r.1 = r.2) :=
      Primrec.to_comp (PrimrecRel.decide (Primrec.eq (α := ℕ)))
    have h1 : Computable fun q : ℕ × ℕ => decide (Nat.count (Fresh s) q.2 = q.1) :=
      h0.comp ((hcount.comp Computable.snd).pair Computable.fst)
    have h2 : Computable fun q : ℕ × ℕ =>
        (decide (Fresh s q.2) && decide (Nat.count (Fresh s) q.2 = q.1)) :=
      Computable.comp (f := fun r : Bool × Bool => (r.1 && r.2)) (Primrec.to_comp Primrec.and)
        ((hFd.comp Computable.snd).pair h1)
    have h3 : ComputablePred fun q : ℕ × ℕ =>
        Fresh s q.2 ∧ Nat.count (Fresh s) q.2 = q.1 :=
      Computable.computablePred (h2.of_eq fun q => (Bool.decide_and _ _).symm)
    exact h3.of_eq fun q => (hPdef q.1 q.2).symm
  have hex : ∀ e, ∃ n, P e n := fun e =>
    ⟨Nat.nth (Fresh s) e, (hPdef _ _).2
      ⟨Nat.nth_mem_of_infinite hinf e, Nat.count_nth_of_infinite hinf e⟩⟩
  have hν : Computable fun e => Nat.find (hex e) := Computable.find hP hex
  have hspec : ∀ e, Fresh s (Nat.find (hex e)) ∧ Nat.count (Fresh s) (Nat.find (hex e)) = e :=
    fun e => (hPdef _ _).1 (Nat.find_spec (hex e))
  refine ⟨fun e => wordNumber k (Nat.find (hex e)), primrec_wordNumber.to_comp.comp hν, ?_,
    fun e => (hspec e).1.1⟩
  have hlt : ∀ a b, wordValue s (wordNumber k (Nat.find (hex a))) =
      wordValue s (wordNumber k (Nat.find (hex b))) → ¬ Nat.find (hex a) < Nat.find (hex b) :=
    fun a b hab h => (hspec b).1.2 _ (List.mem_range.2 h) hab
  intro a b hab
  have h := le_antisymm (not_lt.1 (hlt b a hab.symm)) (not_lt.1 (hlt a b hab))
  have h' := (hspec a).2
  rw [h, (hspec b).2] at h'
  exact h'.symm

end EffectiveDynamics

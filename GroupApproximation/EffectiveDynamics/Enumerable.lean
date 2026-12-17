import Mathlib

/-!
# Closure properties of recursively enumerable predicates

A predicate is recursively enumerable if and only if it is of the form "there is an `n` with
`R a n`" with a primitive recursive relation `R` (Kleene). From this normal form it follows that
these predicates are closed under "and", "or", "there is", "for all members of a finite list", and
"there is a chain".
-/

namespace EffectiveDynamics

open Encodable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- **The normal form of a recursively enumerable predicate.** -/
theorem rePred_iff {p : α → Prop} :
    REPred p ↔ ∃ R : α → ℕ → Prop, PrimrecRel R ∧ ∀ a, p a ↔ ∃ n, R a n := by
  constructor
  · intro h
    have h' : Nat.Partrec fun n => Part.bind (decode (α := α) n) fun a =>
        (Part.assert (p a) fun _ => Part.some ()).map encode := h
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h'
    have h2 : ∀ a : α, c.eval (encode a) =
        (Part.assert (p a) fun _ => Part.some ()).map encode := by
      intro a
      rw [hc]
      simp only [encodek, Part.coe_some, Part.bind_some]
    have h3 : ∀ a : α, p a ↔ (c.eval (encode a)).Dom := by
      intro a
      rw [h2]
      exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩
    refine ⟨fun a n => (Nat.Partrec.Code.evaln n c (encode a)).isSome = true, ?_, fun a => ?_⟩
    · have h1 : Primrec fun q : α × ℕ => (Nat.Partrec.Code.evaln q.2 c (encode q.1)).isSome :=
        Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
          ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
      exact Primrec.eq.comp h1 (Primrec.const true)
    · rw [h3]
      constructor
      · intro hp
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hp
        obtain ⟨n, hn⟩ := Nat.Partrec.Code.evaln_complete.1 hy
        exact ⟨n, Option.isSome_iff_exists.2 ⟨y, hn⟩⟩
      · rintro ⟨n, hn⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
        exact Part.dom_iff_mem.2 ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
  · rintro ⟨R, hR, H⟩
    classical
    have h0 : Computable fun q : α × ℕ => decide (R q.1 q.2) := Primrec.to_comp hR.decide
    have h1 : Partrec fun a : α => Nat.rfind fun n => Part.some (decide (R a n)) :=
      Partrec.rfind h0.partrec
    refine h1.dom_re.of_eq fun a => ?_
    rw [H, Nat.rfind_dom]
    constructor
    · rintro ⟨n, hn, -⟩
      exact ⟨n, by simpa using hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by simpa using hn, fun _ => trivial⟩

theorem re_comp {p : β → Prop} (hp : REPred p) {f : α → β} (hf : Computable f) :
    REPred fun a => p (f a) :=
  Partrec.comp (f := fun b => Part.assert (p b) fun _ => Part.some ()) hp hf

theorem re_of_primrec {p : α → Prop} (hp : PrimrecPred p) : REPred p :=
  hp.computablePred.to_re

theorem re_of_finite [Finite α] (p : α → Prop) : REPred p := by
  classical
  exact re_of_primrec (Primrec.dom_finite fun a => decide (p a)).primrecPred

theorem re_and {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∧ q a := by
  obtain ⟨R, hR, h1⟩ := rePred_iff.1 hp
  obtain ⟨S, hS, h2⟩ := rePred_iff.1 hq
  refine rePred_iff.2 ⟨fun a n => R a n.unpair.1 ∧ S a n.unpair.2, ?_, fun a => ?_⟩
  · have hu : Primrec fun t : α × ℕ => t.2.unpair := Primrec.unpair.comp Primrec.snd
    exact (hR.comp Primrec.fst (Primrec.fst.comp hu)).and
      (hS.comp Primrec.fst (Primrec.snd.comp hu))
  · rw [h1, h2]
    constructor
    · rintro ⟨⟨m, hm⟩, n, hn⟩
      refine ⟨Nat.pair m n, ?_⟩
      change R a (Nat.pair m n).unpair.1 ∧ S a (Nat.pair m n).unpair.2
      rw [Nat.unpair_pair]
      exact ⟨hm, hn⟩
    · rintro ⟨n, hm, hn⟩
      exact ⟨⟨_, hm⟩, _, hn⟩

theorem re_or {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  obtain ⟨R, hR, h1⟩ := rePred_iff.1 hp
  obtain ⟨S, hS, h2⟩ := rePred_iff.1 hq
  refine rePred_iff.2 ⟨fun a n => R a n ∨ S a n, ?_, fun a => ?_⟩
  · exact PrimrecPred.or (p := fun t : α × ℕ => R t.1 t.2) (q := fun t => S t.1 t.2) hR hS
  · rw [h1, h2]
    exact exists_or.symm

theorem re_exists {p : α → β → Prop} (hp : REPred fun q : α × β => p q.1 q.2) :
    REPred fun a => ∃ b, p a b := by
  obtain ⟨R, hR, h⟩ := rePred_iff.1 hp
  refine rePred_iff.2 ⟨fun a n =>
    ∃ b ∈ (decode (α := β) n.unpair.1).toList, R (a, b) n.unpair.2, ?_, fun a => ?_⟩
  · have h1 : PrimrecRel fun (b : β) (c : α × ℕ) => R (c.1, b) c.2 :=
      hR.comp (f := fun q : β × α × ℕ => (q.2.1, q.1)) (g := fun q => q.2.2)
        ((Primrec.fst.comp Primrec.snd).pair Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have h2 := h1.exists_mem_list
    have hu : Primrec fun t : α × ℕ => t.2.unpair := Primrec.unpair.comp Primrec.snd
    have h3 : Primrec fun q : α × ℕ => (decode (α := β) q.2.unpair.1).toList :=
      Primrec.optionToList.comp (Primrec.decode.comp (Primrec.fst.comp hu))
    have h4 : Primrec fun q : α × ℕ => (q.1, q.2.unpair.2) :=
      Primrec.fst.pair (Primrec.snd.comp hu)
    exact h2.comp h3 h4
  · constructor
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := (h (a, b)).1 hb
      refine ⟨Nat.pair (encode b) n, b, ?_, ?_⟩
      · rw [Nat.unpair_pair]
        simp
      · rw [Nat.unpair_pair]
        exact hn
    · rintro ⟨n, b, -, hb⟩
      exact ⟨b, (h (a, b)).2 ⟨_, hb⟩⟩

theorem primrecRel_exists_lt {R : ℕ → α → Prop} (h : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (a : α) => ∃ j < n, R j a :=
  (h.exists_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun q => by simp

theorem primrecRel_forall_lt {R : ℕ → α → Prop} (h : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (a : α) => ∀ j < n, R j a :=
  (h.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun q => by simp

theorem re_forall_mem {p : β → α → Prop} (hp : REPred fun q : β × α => p q.1 q.2) :
    REPred fun q : List β × α => ∀ b ∈ q.1, p b q.2 := by
  obtain ⟨R, hR, h⟩ := rePred_iff.1 hp
  refine rePred_iff.2 ⟨fun q N => ∀ b ∈ q.1, ∃ n < N, R (b, q.2) n, ?_, fun q => ?_⟩
  · have h1 : PrimrecRel fun (n : ℕ) (c : β × α) => R c n :=
      hR.comp (f := fun q : ℕ × β × α => q.2) (g := fun q => q.1) Primrec.snd Primrec.fst
    have h2 := primrecRel_exists_lt h1
    have h3 : PrimrecRel fun (b : β) (c : α × ℕ) => ∃ n < c.2, R (b, c.1) n :=
      h2.comp (f := fun q : β × α × ℕ => q.2.2) (g := fun q => (q.1, q.2.1))
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
    have h4 := h3.forall_mem_list
    exact h4.comp (f := fun q : (List β × α) × ℕ => q.1.1) (g := fun q => (q.1.2, q.2))
      (Primrec.fst.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  · constructor
    · intro H
      have key : ∀ l : List β, (∀ b ∈ l, p b q.2) → ∃ N, ∀ b ∈ l, ∃ n < N, R (b, q.2) n := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨0, by simp⟩
        | cons b l ih =>
          intro hl
          obtain ⟨N, hN⟩ := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
          obtain ⟨n, hn⟩ := (h (b, q.2)).1 (hl b (by simp))
          refine ⟨max N (n + 1), fun c hc => ?_⟩
          rcases List.mem_cons.1 hc with hc | hc
          · rw [hc]
            exact ⟨n, by omega, hn⟩
          · obtain ⟨m, hm, hr⟩ := hN c hc
            exact ⟨m, lt_of_lt_of_le hm (le_max_left _ _), hr⟩
      exact key q.1 H
    · rintro ⟨N, H⟩ b hb
      obtain ⟨n, -, hn⟩ := H b hb
      exact (h (b, q.2)).2 ⟨n, hn⟩

theorem re_eq {f g : α → β} (hf : Computable f) (hg : Computable g) :
    REPred fun a => f a = g a := by
  have he : REPred fun q : β × β => q.1 = q.2 :=
    re_of_primrec (p := fun q : β × β => q.1 = q.2) Primrec.eq
  exact re_comp he (hf.pair hg)

/-- The image of a recursively enumerable set under a computable map. -/
theorem re_image {N : β → Prop} (hN : REPred N) {f : β → α} (hf : Computable f) :
    REPred fun a => ∃ b, N b ∧ a = f b :=
  re_exists (p := fun a b => N b ∧ a = f b)
    (re_and (re_comp hN Computable.snd) (re_eq Computable.fst (hf.comp Computable.snd)))

/-- Finitely many recursively enumerable predicates are uniformly recursively enumerable. -/
theorem re_fin {m : ℕ} {p : Fin m → β → Prop} (h : ∀ i, REPred (p i)) :
    REPred fun q : Fin m × β => p q.1 q.2 := by
  choose R hR H using fun i => rePred_iff.1 (h i)
  refine rePred_iff.2 ⟨fun q n => R q.1 q.2 n, ?_, fun q => H q.1 q.2⟩
  classical
  have h1 : Primrec₂ fun (i : Fin m) (c : β × ℕ) => decide (R i c.1 c.2) :=
    Primrec.fin_curry₁.2 fun i => (hR i).decide
  have h2 : Primrec fun q : (Fin m × β) × ℕ => decide (R q.1.1 q.1.2 q.2) :=
    h1.comp (Primrec.fst.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact h2.primrecPred

/-! ### Chains -/

/-- A chain of steps from `P` to `Q`, one for each member of the list, beginning at its end. -/
def Chain (T : β × γ × γ → Prop) : List β → γ → γ → Prop
  | [], P, Q => P = Q
  | b :: w, P, Q => ∃ R, Chain T w P R ∧ T (b, R, Q)

/-- Follow a list of steps, beginning at its end. The result is `none` if they do not fit. -/
def run [DecidableEq γ] (P : γ) (L : List (β × γ × γ)) : Option γ :=
  L.foldr (fun t s => if s = some t.2.1 then some t.2.2 else none) (some P)

theorem primrec_run [DecidableEq γ] : Primrec fun q : γ × List (β × γ × γ) => run q.1 q.2 := by
  have h : Primrec fun q : (γ × List (β × γ × γ)) × (β × γ × γ) × Option γ =>
      if q.2.2 = some q.2.1.2.1 then some q.2.1.2.2 else none := by
    have ht : Primrec fun q : (γ × List (β × γ × γ)) × (β × γ × γ) × Option γ => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.fst.comp ht)))
      (Primrec.option_some.comp (Primrec.snd.comp ht)) (Primrec.const none)
  exact Primrec.list_foldr (f := fun q : γ × List (β × γ × γ) => q.2)
    (g := fun q => some q.1)
    (h := fun _ q => if q.2 = some q.1.2.1 then some q.1.2.2 else none)
    Primrec.snd (Primrec.option_some.comp Primrec.fst) h

omit [Primcodable β] [Primcodable γ] in
theorem chain_iff [DecidableEq γ] {T : β × γ × γ → Prop} {w : List β} {P Q : γ} :
    Chain T w P Q ↔
      ∃ L : List (β × γ × γ), (∀ t ∈ L, T t) ∧ L.map Prod.fst = w ∧ run P L = some Q := by
  induction w generalizing Q with
  | nil =>
    constructor
    · intro h
      exact ⟨[], by simp, rfl, congrArg some h⟩
    · rintro ⟨L, -, hL, hr⟩
      obtain rfl := List.map_eq_nil_iff.1 hL
      exact Option.some.inj hr
  | cons b w ih =>
    constructor
    · rintro ⟨R, hR, ht⟩
      obtain ⟨L, h1, h2, h3⟩ := ih.1 hR
      refine ⟨(b, R, Q) :: L, ?_, by rw [List.map_cons, h2], ?_⟩
      · intro t ht'
        rcases List.mem_cons.1 ht' with h | h
        · rw [h]
          exact ht
        · exact h1 t h
      · change (if run P L = some R then some Q else none) = some Q
        rw [if_pos h3]
    · rintro ⟨L, h1, h2, h3⟩
      cases L with
      | nil => simp at h2
      | cons t L =>
        rw [List.map_cons, List.cons.injEq] at h2
        change (if run P L = some t.2.1 then some t.2.2 else none) = some Q at h3
        by_cases h4 : run P L = some t.2.1
        · rw [if_pos h4] at h3
          have h5 : t.2.2 = Q := Option.some.inj h3
          refine ⟨t.2.1, ih.2 ⟨L, fun u hu => h1 u (List.mem_cons_of_mem _ hu), h2.2, h4⟩, ?_⟩
          rw [← h2.1, ← h5]
          exact h1 t (by simp)
        · rw [if_neg h4] at h3
          exact absurd h3 (by simp)

/-- If the single steps can be confirmed, then chains can be confirmed. -/
theorem re_chain {T : β × γ × γ → Prop} (hT : REPred T) :
    REPred fun q : List β × γ × γ => Chain T q.1 q.2.1 q.2.2 := by
  classical
  have h1 : REPred fun r : (List β × γ × γ) × List (β × γ × γ) => ∀ t ∈ r.2, T t := by
    have h := re_forall_mem (α := Unit) (p := fun (t : β × γ × γ) _ => T t)
      (re_comp hT Computable.fst)
    exact re_comp h (Computable.snd.pair (Computable.const ()))
  have g2 : Primrec fun r : (List β × γ × γ) × List (β × γ × γ) => r.2.map Prod.fst :=
    Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂
  have h2 : REPred fun r : (List β × γ × γ) × List (β × γ × γ) => r.2.map Prod.fst = r.1.1 :=
    re_eq g2.to_comp (Computable.fst.comp Computable.fst)
  have g3 : Primrec fun r : (List β × γ × γ) × List (β × γ × γ) => run r.1.2.1 r.2 :=
    primrec_run.comp (f := fun q : γ × List (β × γ × γ) => run q.1 q.2)
      (g := fun r : (List β × γ × γ) × List (β × γ × γ) => (r.1.2.1, r.2))
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  have g4 : Primrec fun r : (List β × γ × γ) × List (β × γ × γ) => some r.1.2.2 :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have h3 : REPred fun r : (List β × γ × γ) × List (β × γ × γ) =>
      run r.1.2.1 r.2 = some r.1.2.2 := re_eq g3.to_comp g4.to_comp
  refine (re_exists (p := fun (q : List β × γ × γ) (L : List (β × γ × γ)) =>
    (∀ t ∈ L, T t) ∧ L.map Prod.fst = q.1 ∧ run q.2.1 L = some q.2.2)
    (re_and h1 (re_and h2 h3))).of_eq fun q => chain_iff.symm

/-! ### The halting problem -/

/-- Machine number `e`, started on the number `0`, has stopped after at most `t` steps. -/
def halts (e t : ℕ) : Prop :=
  (Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) 0).isSome = true

/-- Machine number `e` never stops. -/
def Never (e : ℕ) : Prop := ∀ t, ¬ halts e t

theorem primrec_halts : PrimrecRel halts :=
  Primrec.eq.comp (f := fun q : ℕ × ℕ =>
      (Nat.Partrec.Code.evaln q.2 (Denumerable.ofNat Nat.Partrec.Code q.1) 0).isSome)
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair
        (Primrec.const 0)))) (Primrec.const true)

theorem halts_mono {e t t' : ℕ} (h : t ≤ t') (ht : halts e t) : halts e t' := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
  exact Option.isSome_iff_exists.2 ⟨y, Nat.Partrec.Code.evaln_mono h hy⟩

/-- No program lists the machines that never stop. -/
theorem not_rePred_never : ¬ REPred Never := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  refine (re_comp h (Computable.encode (α := Nat.Partrec.Code))).of_eq fun c => ?_
  have hc : ∀ t, halts (encode c) t ↔ ∃ y, y ∈ Nat.Partrec.Code.evaln t c 0 := by
    intro t
    unfold halts
    rw [Denumerable.ofNat_encode]
    exact Option.isSome_iff_exists
  constructor
  · intro hn hd
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    exact hn t ((hc t).2 ⟨y, ht⟩)
  · intro hd t ht
    obtain ⟨y, hy⟩ := (hc t).1 ht
    exact hd (Part.dom_iff_mem.2 ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)

end EffectiveDynamics

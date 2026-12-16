import GroupApproximation.CoRecursive.Statement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A property that a machine confirms from a program

The letters are `x = 0`, `t = 1`, `c = 2`.  The words are `relWord k = [x, t^k x t^-k]` and
`testWord k = c · relWord k`.  The list `testList n` consists of `testWord 0, …, testWord n` and `relWord (n + 1)`.

For every program `e` we look for a number `n ≥ 2 e` such that `e` stops on all words of `testList n`.  The first one
that is found is called special (`Special`).  At most `k` special numbers are below `2 k`, because only the programs
`e < k` can find them.  So infinitely many numbers are not special (`exists_not_special`).

A marked group is `Rich` if all words `testWord k` are different from `1` in it, or all words of `testList n` for some
special `n`.  The machine that confirms it (`Accepts`) waits until the program has stopped on the words of `testList n`
for some special `n`, or on `testWord 0, …, testWord (2 e)`, where `e` is the number of the program.
-/

namespace GroupApproximation.CoRecursive

open Nat.Partrec Encodable
open scoped commutatorElement

/-! ### The words -/

/-- Words in three letters and their inverses. -/
abbrev Word : Type := List (Fin 3 × Bool)

/-- `t^k` for `b = true` and `t^-k` for `b = false`. -/
def power (k : ℕ) (b : Bool) : Word := (List.range k).map fun _ => ((1 : Fin 3), b)

/-- The commutator of `x` and `t^k x t^-k`. -/
def relWord (k : ℕ) : Word :=
  (0, true) :: (power k true ++ (0, true) :: (power k false ++
    (0, false) :: (power k true ++ (0, false) :: power k false)))

/-- The letter `c`, followed by the commutator of `x` and `t^k x t^-k`. -/
def testWord (k : ℕ) : Word := (2, true) :: relWord k

/-- The words `testWord 0, …, testWord n` and `relWord (n + 1)`. -/
def testList (n : ℕ) : List Word := relWord (n + 1) :: (List.range (n + 1)).map testWord

section Values

variable {G : Type*} [Group G] (s : Fin 3 → G)

theorem lift_cons (i : Fin 3) (b : Bool) (w : Word) : FreeGroup.lift s (FreeGroup.mk ((i, b) :: w))
    = cond b (s i) (s i)⁻¹ * FreeGroup.lift s (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons]

theorem lift_cons_true (i : Fin 3) (w : Word) :
    FreeGroup.lift s (FreeGroup.mk ((i, true) :: w)) = s i * FreeGroup.lift s (FreeGroup.mk w) :=
  lift_cons s i true w

theorem lift_cons_false (i : Fin 3) (w : Word) :
    FreeGroup.lift s (FreeGroup.mk ((i, false) :: w)) = (s i)⁻¹ * FreeGroup.lift s (FreeGroup.mk w) :=
  lift_cons s i false w

theorem lift_append (w w' : Word) : FreeGroup.lift s (FreeGroup.mk (w ++ w'))
    = FreeGroup.lift s (FreeGroup.mk w) * FreeGroup.lift s (FreeGroup.mk w') := by
  rw [← FreeGroup.mul_mk, map_mul]

theorem lift_power (k : ℕ) (b : Bool) :
    FreeGroup.lift s (FreeGroup.mk (power k b)) = cond b (s 1) (s 1)⁻¹ ^ k := by
  rw [FreeGroup.lift_mk, power, List.map_map]
  change (List.map (fun _ => cond b (s 1) (s 1)⁻¹) (List.range k)).prod = _
  rw [List.map_const', List.prod_replicate, List.length_range]

theorem lift_power_true (k : ℕ) : FreeGroup.lift s (FreeGroup.mk (power k true)) = s 1 ^ k := lift_power s k true

theorem lift_power_false (k : ℕ) : FreeGroup.lift s (FreeGroup.mk (power k false)) = (s 1)⁻¹ ^ k :=
  lift_power s k false

theorem lift_relWord (k : ℕ) :
    FreeGroup.lift s (FreeGroup.mk (relWord k)) = ⁅s 0, s 1 ^ k * s 0 * (s 1 ^ k)⁻¹⁆ := by
  simp only [relWord, lift_cons_true, lift_cons_false, lift_append, lift_power_true, lift_power_false, inv_pow,
    commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]

theorem lift_testWord (k : ℕ) :
    FreeGroup.lift s (FreeGroup.mk (testWord k)) = s 2 * ⁅s 0, s 1 ^ k * s 0 * (s 1 ^ k)⁻¹⁆ := by
  rw [testWord, lift_cons_true, lift_relWord]

end Values

theorem mk_relWord_zero : FreeGroup.mk (relWord 0) = 1 := by
  change (FreeGroup.of 0 * FreeGroup.of 0 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹ : FreeGroup (Fin 3)) = 1
  rw [mul_inv_cancel_right, mul_inv_cancel]

/-- If `testWord k` is `1` and `c = testWord 0` is not, then `relWord k = c⁻¹` is not. -/
theorem relWord_notMem {N : Subgroup (FreeGroup (Fin 3))} {k : ℕ} (h0 : FreeGroup.mk (testWord 0) ∉ N)
    (hk : FreeGroup.mk (testWord k) ∈ N) : FreeGroup.mk (relWord k) ∉ N := by
  intro h
  have h1 : ∀ j, (FreeGroup.mk (testWord j) : FreeGroup (Fin 3))
      = FreeGroup.mk [((2 : Fin 3), true)] * FreeGroup.mk (relWord j) := fun _ => rfl
  rw [h1, N.mul_mem_cancel_right h] at hk
  rw [h1, mk_relWord_zero, mul_one] at h0
  exact h0 hk

/-! ### Special numbers -/

/-- After `s` steps the program `e` has stopped on all words of the list. -/
def StopsOn (e : Code) (s : ℕ) (L : List Word) : Prop := ∀ w ∈ L, (Code.evaln s e (encode w)).isSome = true

/-- The number `m` codes a pair `(n, s)` with `n ≥ 2 e` such that after `s` steps `e` has stopped on all words of
`testList n`. -/
def Found (e : Code) (m : ℕ) : Prop := 2 * encode e ≤ m.unpair.1 ∧ StopsOn e m.unpair.2 (testList m.unpair.1)

/-- The first pair that is found for `e`. -/
def First (e : Code) (m : ℕ) : Prop := Found e m ∧ ∀ m' < m, ¬ Found e m'

/-- The number `n` is found first for some program. -/
def Special (n : ℕ) : Prop := ∃ (e : Code) (m : ℕ), First e m ∧ m.unpair.1 = n

theorem First.unique {e : Code} {m m' : ℕ} (h : First e m) (h' : First e m') : m = m' := by
  rcases lt_trichotomy m m' with h1 | h1 | h1
  · exact absurd h.1 (h'.2 m h1)
  · exact h1
  · exact absurd h'.1 (h.2 m' h1)

/-- **Infinitely many numbers are not special.** -/
theorem exists_not_special (K : ℕ) : ∃ n, K ≤ n ∧ ¬ Special n := by
  by_contra hcon
  have h : ∀ n, K ≤ n → ∃ (e : Code) (m : ℕ), First e m ∧ m.unpair.1 = n := fun n hn => by
    by_contra h1
    exact hcon ⟨n, hn, h1⟩
  choose! e m hf hm using h
  have hcard : (Finset.Ico K (2 * K + 2)).card ≤ (Finset.range (K + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => encode (e n)) (fun n hn => ?_) (fun n hn n' hn' hnn => ?_)
    · have h1 := Finset.mem_Ico.1 (Finset.mem_coe.1 hn)
      have h2 := (hf n h1.1).1.1
      rw [hm n h1.1] at h2
      have h3 : encode (e n) < K + 1 := by omega
      exact Finset.mem_coe.2 (Finset.mem_range.2 h3)
    · have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hn)).1
      have h2 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hn')).1
      have h3 : e n = e n' := encode_injective hnn
      have h4 := hf n h1
      rw [h3] at h4
      exact (hm n h1).symm.trans ((congrArg (fun j => j.unpair.1) (h4.unique (hf n' h2))).trans (hm n' h2))
  rw [Nat.card_Ico, Finset.card_range] at hcard
  omega

/-! ### The property and the machine -/

/-- **The property**: all `testWord k` are different from `1`, or all words of `testList n` for some special `n`. -/
def Rich (N : Subgroup (FreeGroup (Fin 3))) : Prop :=
  (∀ k, FreeGroup.mk (testWord k) ∉ N) ∨ ∃ n, Special n ∧ ∀ w ∈ testList n, FreeGroup.mk w ∉ N

/-- What the machine looks for. -/
def Sees (e : Code) (b : Code × ℕ × ℕ) : Prop :=
  StopsOn e b.2.2 ((List.range (2 * encode e + 1)).map testWord) ∨
    (First b.1 b.2.1 ∧ StopsOn e b.2.2 (testList b.2.1.unpair.1))

/-- The machine stops on the program `e`. -/
def Accepts (e : Code) : Prop := ∃ b, Sees e b

theorem isSome_mono {k k' : ℕ} (hk : k ≤ k') {e : Code} {n : ℕ} (h : (Code.evaln k e n).isSome = true) :
    (Code.evaln k' e n).isSome = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono hk hy⟩

section Names

variable {c : Code} {N : Subgroup (FreeGroup (Fin 3))} (hc : IsCoRecursivePresentation c N)

include hc

theorem notMem_of_stopsOn {s : ℕ} {L : List Word} (h : StopsOn c s L) : ∀ w ∈ L, FreeGroup.mk w ∉ N := by
  intro w hw
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h w hw)
  exact (hc w).1 (Part.dom_iff_mem.2 ⟨y, Code.evaln_sound hy⟩)

theorem exists_stopsOn (L : List Word) (h : ∀ w ∈ L, FreeGroup.mk w ∉ N) : ∃ s, StopsOn c s L := by
  induction L with
  | nil => exact ⟨0, fun w hw => absurd hw List.not_mem_nil⟩
  | cons w L ih =>
    obtain ⟨s, hs⟩ := ih fun w' hw' => h w' (List.mem_cons_of_mem w hw')
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ((hc w).2 (h w List.mem_cons_self))
    obtain ⟨s', hs'⟩ := Code.evaln_complete.1 hy
    refine ⟨max s s', fun w' hw' => ?_⟩
    rcases List.mem_cons.1 hw' with rfl | h1
    · exact isSome_mono (le_max_right s s') (Option.isSome_iff_exists.2 ⟨y, hs'⟩)
    · exact isSome_mono (le_max_left s s') (hs w' h1)

/-- **The machine is right.** -/
theorem accepts_iff : Accepts c ↔ Rich N := by
  classical
  constructor
  · rintro ⟨b, h | ⟨h1, h2⟩⟩
    · have h1 := notMem_of_stopsOn hc h
      have h2 : ∀ k ≤ 2 * encode c, FreeGroup.mk (testWord k) ∉ N := fun k hk =>
        h1 _ (List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩)
      by_cases h3 : ∃ k, FreeGroup.mk (testWord k) ∈ N
      · -- let `n + 1` be the first `k` such that `testWord k` is `1`
        obtain ⟨n, hn⟩ : ∃ n, Nat.find h3 = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h4 => by
          have h5 := Nat.find_spec h3
          rw [h4] at h5
          exact h2 0 (Nat.zero_le _) h5
        have h4 : FreeGroup.mk (testWord (n + 1)) ∈ N := by
          have h5 := Nat.find_spec h3
          rwa [hn] at h5
        have h5 : ∀ k < n + 1, FreeGroup.mk (testWord k) ∉ N := fun k hk => Nat.find_min h3 (hk.trans_eq hn.symm)
        have h6 : 2 * encode c ≤ n := by
          by_contra h7
          exact h2 (n + 1) (by omega) h4
        have h7 : ∀ w ∈ testList n, FreeGroup.mk w ∉ N := by
          intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact relWord_notMem (h5 0 n.succ_pos) h4
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
            exact h5 k (List.mem_range.1 hk)
        obtain ⟨s, hs⟩ := exists_stopsOn hc (testList n) h7
        have h8 : ∃ m, Found c m := ⟨Nat.pair n s, by rw [Found, Nat.unpair_pair]; exact ⟨h6, hs⟩⟩
        exact Or.inr ⟨(Nat.find h8).unpair.1, ⟨c, Nat.find h8, ⟨Nat.find_spec h8, fun m hm => Nat.find_min h8 hm⟩, rfl⟩,
          notMem_of_stopsOn hc (Nat.find_spec h8).2⟩
      · exact Or.inl fun k hk => h3 ⟨k, hk⟩
    · exact Or.inr ⟨b.2.1.unpair.1, ⟨b.1, b.2.1, h1, rfl⟩, notMem_of_stopsOn hc h2⟩
  · rintro (h | ⟨n, ⟨e, m, hf, rfl⟩, h⟩)
    · obtain ⟨s, hs⟩ := exists_stopsOn hc ((List.range (2 * encode c + 1)).map testWord) fun w hw => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hw
        exact h k
      exact ⟨(c, 0, s), Or.inl hs⟩
    · obtain ⟨s, hs⟩ := exists_stopsOn hc _ h
      exact ⟨(e, m, s), Or.inr ⟨hf, hs⟩⟩

end Names

/-! ### The machine is a machine -/

theorem primrec_power (b : Bool) : Primrec fun k => power k b :=
  Primrec.list_map Primrec.list_range (Primrec₂.const ((1 : Fin 3), b))

theorem primrec_relWord : Primrec relWord :=
  Primrec.list_cons.comp (Primrec.const ((0 : Fin 3), true)) (Primrec.list_append.comp (primrec_power true)
    (Primrec.list_cons.comp (Primrec.const ((0 : Fin 3), true)) (Primrec.list_append.comp (primrec_power false)
      (Primrec.list_cons.comp (Primrec.const ((0 : Fin 3), false)) (Primrec.list_append.comp (primrec_power true)
        (Primrec.list_cons.comp (Primrec.const ((0 : Fin 3), false)) (primrec_power false)))))))

theorem primrec_testWord : Primrec testWord :=
  Primrec.list_cons.comp (Primrec.const ((2 : Fin 3), true)) primrec_relWord

theorem primrec_testList : Primrec testList :=
  Primrec.list_cons.comp (primrec_relWord.comp Primrec.succ)
    (Primrec.list_map (Primrec.list_range.comp Primrec.succ) (primrec_testWord.comp Primrec.snd).to₂)

theorem primrecRel_stopsOn : PrimrecRel fun (L : List Word) (p : Code × ℕ) => StopsOn p.1 p.2 L := by
  have h : PrimrecRel fun (w : Word) (p : Code × ℕ) => (Code.evaln p.2 p.1 (encode w)).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)) (Primrec.encode.comp Primrec.fst))))
      (Primrec.const true)
  exact h.forall_mem_list

theorem primrecRel_found : PrimrecRel fun (m : ℕ) (e : Code) => Found e m :=
  PrimrecPred.and
    (Primrec.nat_le.comp (Primrec.nat_double.comp (Primrec.encode.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
    (primrecRel_stopsOn.comp (primrec_testList.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))

theorem primrecRel_first : PrimrecRel fun (m : ℕ) (e : Code) => First e m := by
  have h1 : PrimrecRel fun (m : ℕ) (e : Code) => ¬ Found e m := PrimrecPred.not primrecRel_found
  have h2 : PrimrecPred fun p : ℕ × Code => ∀ m' ∈ List.range p.1, ¬ Found p.2 m' :=
    h1.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd
  refine (PrimrecPred.and primrecRel_found h2).of_eq fun p => ?_
  simp only [First, List.mem_range]

theorem primrecPred_sees : PrimrecPred fun p : Code × Code × ℕ × ℕ => Sees p.1 p.2 :=
  PrimrecPred.or
    (primrecRel_stopsOn.comp
      (Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_double.comp (Primrec.encode.comp Primrec.fst))))
        (primrec_testWord.comp Primrec.snd).to₂)
      (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (PrimrecPred.and
      (primrecRel_first.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
      (primrecRel_stopsOn.comp
        (primrec_testList.comp (Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

/-- A search for an object with a primitive recursive property is semi-decidable. -/
theorem rePred_exists {α β : Type*} [Primcodable α] [Primcodable β] {p : α × β → Prop} (hp : PrimrecPred p) :
    REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨_, h⟩ := hp
  have h1 : Computable₂ fun (a : α) (n : ℕ) =>
      (decode (α := β) n).bind fun b => bif decide (p (a, b)) then some b else none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact Computable.cond (h.to_comp.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.option_some.comp Computable.snd) (Computable.const none)
  refine (Partrec.rfindOpt h1).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    obtain ⟨b', _, h2⟩ := Option.bind_eq_some_iff.1 hb
    by_cases h3 : p (a, b')
    · exact ⟨b', h3⟩
    · simp [h3] at h2
  · rintro ⟨b, hb⟩
    exact ⟨encode b, b, by simp [encodek, hb]⟩

theorem rePred_accepts : REPred Accepts := rePred_exists primrecPred_sees

/-- **The property is semi-decidable from co-recursive presentations.** -/
theorem semidecidable_rich : SemidecidableFromCoRP Rich :=
  ⟨Accepts, rePred_accepts, fun _ _ _ hc => accepts_iff hc⟩

end GroupApproximation.CoRecursive

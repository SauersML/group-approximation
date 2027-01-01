/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Basic
public import FiniteRangeExclusion.Order.Massey
public import FiniteRangeExclusion.Order.Words

/-!
# A small perturbation keeps order ([FR], Section 3, Lemma 3)

On a window of `m + 1` steps let `B = K - 1` be the strong move, where `K` makes `N` independent
choices among "nothing", "up ring at `i`" and "down ring at `i`". Let `V` connect only patterns with
the same number of particles and have row sums `0`. Then for `N` large and `0 ≤ k ≤ k₀` the
semigroup of `B + k V` maps increasing functions of the heights to increasing functions, although
`V` may have negative entries and need not keep order. The proof uses the bound `|V| ≤ const` only.
-/

@[expose] public section

namespace FiniteRangeExclusion

open Matrix Finset

variable {m : ℕ}

/-- A move of the window: nothing, or one ring. -/
abbrev Move (m : ℕ) : Type := Option (Fin m × Bool)

/-- The ring of a move, on words. -/
def Move.toNat (o : Move m) : Option (ℕ × Bool) := o.map fun p => (p.1.val, p.2)

/-- A list of moves, applied to a pattern. -/
def runM (ms : List (Move m)) (w : Pattern m) : Pattern m := fun j =>
  (runL (ms.filterMap Move.toNat) (List.ofFn w))[j.val]'(by
    rw [runL_length, List.length_ofFn]; exact j.isLt)

theorem ofFn_runM (ms : List (Move m)) (w : Pattern m) :
    List.ofFn (runM ms w) = runL (ms.filterMap Move.toNat) (List.ofFn w) := by
  refine List.ext_getElem (by rw [runL_length, List.length_ofFn, List.length_ofFn]) ?_
  intro i h1 h2
  rw [List.getElem_ofFn]
  rfl

theorem ringL_of_le (b : Bool) (i : ℕ) (l : List Bool) (h : l.length ≤ i + 1) : ringL b i l = l := by
  induction i generalizing l with
  | zero =>
    match l, h with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, h => simp at h
  | succ i ih =>
    match l, h with
    | [], _ => rfl
    | x :: t, h => rw [ringL, ih t (by simpa using h)]

/-- Every ring word acts on the window as a list of moves. -/
theorem exists_moves (ws : List (ℕ × Bool)) :
    ∃ ms : List (Move m), ∀ w : Pattern m, List.ofFn (runM ms w) = runL ws (List.ofFn w) := by
  refine ⟨ws.map fun r => if h : r.1 < m then some (⟨r.1, h⟩, r.2) else none, fun w => ?_⟩
  rw [ofFn_runM]
  have : ∀ l : List Bool, l.length = m + 1 →
      runL ((ws.map fun r => if h : r.1 < m then some (⟨r.1, h⟩, r.2) else none).filterMap
        Move.toNat) l = runL ws l := by
    induction ws with
    | nil => intro l _; rfl
    | cons r ws ih =>
      intro l hl
      by_cases h : r.1 < m
      · rw [List.map_cons, dif_pos h, List.filterMap_cons_some (b := (r.1, r.2)) (by rfl),
          runL_cons, runL_cons]
        exact ih _ (by rw [ringL_length, hl])
      · rw [List.map_cons, dif_neg h, List.filterMap_cons_none (by rfl), runL_cons,
          ringL_of_le r.2 r.1 l (by omega)]
        exact ih l hl
  exact this _ (List.length_ofFn)

theorem runM_pad (ms : List (Move m)) (k : ℕ) (w : Pattern m) :
    runM (ms ++ List.replicate k none) w = runM ms w := by
  apply List.ofFn_injective
  have : (List.replicate k (none : Move m)).filterMap Move.toNat = [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.filterMap_cons_none (by rfl), ih]
  rw [ofFn_runM, ofFn_runM, List.filterMap_append, this, List.append_nil]

theorem ringL_perm (b : Bool) (i : ℕ) (l : List Bool) : (ringL b i l).Perm l := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => exact .refl _
    | [_] => exact .refl _
    | x :: y :: t =>
      simp only [ringL]
      split
      · exact List.Perm.swap _ _ _
      · exact .refl _
  | succ i ih =>
    match l with
    | [] => exact .refl _
    | x :: t => exact (ih t).cons x

theorem runL_perm (ws : List (ℕ × Bool)) (l : List Bool) : (runL ws l).Perm l := by
  induction ws generalizing l with
  | nil => exact .refl _
  | cons r ws ih => exact (ih _).trans (ringL_perm r.2 r.1 l)

theorem count_ofFn {n : ℕ} (w : Fin n → Bool) :
    (List.ofFn w).count true = (univ.filter fun i => w i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ']
    cases w 0 <;> simp [Function.comp_def, add_comm]

/-- Finitely many demands that some list of moves meets are all met by lists of one length. -/
theorem exists_length {D : Type*} [Finite D] (Pr : D → List (Move m) → Prop)
    (hpad : ∀ d l k, Pr d l → Pr d (l ++ List.replicate k none)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d, (∃ l, Pr d l) → ∃ c : Fin N → Move m, Pr d (List.ofFn c) := by
  classical
  have := Fintype.ofFinite D
  set f : D → List (Move m) := fun d => if h : ∃ l, Pr d l then h.choose else [] with hf
  refine ⟨univ.sup fun d => (f d).length, fun N hN d h => ?_⟩
  have hle : (f d).length ≤ N := (le_sup (f := fun d => (f d).length) (mem_univ d)).trans hN
  have hPr : Pr d (f d) := by
    simp only [hf, dif_pos h]; exact h.choose_spec
  set l := f d ++ List.replicate (N - (f d).length) none with hl
  have hlen : l.length = N := by simp [hl]; omega
  refine ⟨fun i => l[i.val]'(by rw [hlen]; exact i.isLt), ?_⟩
  have : List.ofFn (fun i : Fin N => l[i.val]'(by rw [hlen]; exact i.isLt)) = l := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by rw [List.getElem_ofFn]
  rw [this]
  exact hpad d (f d) _ hPr

/-! ## The strong move -/

/-- The proportion of the `N`-tuples of moves that take `w` into `G`. -/
noncomputable def strongSet (N : ℕ) (w : Pattern m) (G : Finset (Pattern m)) : ℝ :=
  ((univ.filter fun c : Fin N → Move m => runM (List.ofFn c) w ∈ G).card : ℝ) /
    (Fintype.card (Move m) : ℝ) ^ N

/-- The kernel of the strong move. -/
noncomputable def strongKernel (N : ℕ) (w u : Pattern m) : ℝ := strongSet N w {u}

/-- The generator `B + k V` on the window. -/
noncomputable def windowGen (N : ℕ) (k : ℝ) (V : Pattern m → Pattern m → ℝ) :
    Matrix (Pattern m) (Pattern m) ℝ :=
  Matrix.of fun w u => strongKernel N w u - (if w = u then 1 else 0) + k * V w u

theorem card_move_pos : (0 : ℝ) < Fintype.card (Move m) := by
  exact_mod_cast Fintype.card_pos

theorem strongSet_nonneg (N : ℕ) (w : Pattern m) (G : Finset (Pattern m)) :
    0 ≤ strongSet N w G := by
  unfold strongSet; positivity

theorem sum_strongKernel (N : ℕ) (w : Pattern m) (G : Finset (Pattern m)) :
    ∑ u ∈ G, strongKernel N w u = strongSet N w G := by
  unfold strongKernel strongSet
  rw [← sum_div, ← Nat.cast_sum]
  congr 2
  rw [card_eq_sum_card_fiberwise (f := fun c : Fin N → Move m => runM (List.ofFn c) w)
    (s := univ.filter fun c => runM (List.ofFn c) w ∈ G) (t := G)
    (fun c hc => (mem_filter.1 hc).2)]
  refine sum_congr rfl fun u hu => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun c _ => ?_
  simp only [mem_singleton]
  exact ⟨fun h => ⟨h ▸ hu, h⟩, fun h => h.2⟩

theorem strongSet_univ (N : ℕ) (w : Pattern m) : strongSet N w univ = 1 := by
  unfold strongSet
  rw [filter_true_of_mem (fun _ _ => mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact div_self (pow_ne_zero _ card_move_pos.ne')

theorem strongSet_mono {N : ℕ} {w w' : Pattern m} {G G' : Finset (Pattern m)}
    (h : ∀ c : Fin N → Move m, runM (List.ofFn c) w ∈ G → runM (List.ofFn c) w' ∈ G') :
    strongSet N w G ≤ strongSet N w' G' := by
  unfold strongSet
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg card_move_pos.le _)
  exact_mod_cast card_le_card fun c hc =>
    mem_filter.2 ⟨mem_univ _, h c (mem_filter.1 hc).2⟩

theorem strongSet_strict {N : ℕ} {w w' : Pattern m} {G G' : Finset (Pattern m)}
    (h : ∀ c : Fin N → Move m, runM (List.ofFn c) w ∈ G → runM (List.ofFn c) w' ∈ G')
    (c : Fin N → Move m) (h1 : runM (List.ofFn c) w ∉ G) (h2 : runM (List.ofFn c) w' ∈ G') :
    strongSet N w G + 1 / (Fintype.card (Move m) : ℝ) ^ N ≤ strongSet N w' G' := by
  unfold strongSet
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg card_move_pos.le _)
  have : (univ.filter fun c : Fin N → Move m => runM (List.ofFn c) w ∈ G).card <
      (univ.filter fun c : Fin N → Move m => runM (List.ofFn c) w' ∈ G').card := by
    refine card_lt_card ⟨fun c hc => mem_filter.2 ⟨mem_univ _, h c (mem_filter.1 hc).2⟩, ?_⟩
    intro hsub
    exact h1 (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ c, h2⟩))).2
  exact_mod_cast this

/-! ## Climbing to the top of a class -/

theorem sum_stepOf (l : List Bool) :
    (l.map stepOf).sum = (l.count false : ℤ) - l.count true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x <;> simp [ih, stepOf_true, stepOf_false] <;> ring

theorem sorted_of_no_descent (l : List Bool)
    (h : ∀ pre post, l ≠ pre ++ true :: false :: post) :
    l = List.replicate (l.count false) false ++ List.replicate (l.count true) true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have htail := ih fun pre post e => h (x :: pre) post (by rw [e]; rfl)
    cases x
    · simp only [List.count_cons_self, List.count_cons_of_ne (Bool.false_ne_true),
        List.replicate_succ, List.cons_append]
      exact congrArg _ htail
    · have h0 : l.count false = 0 := by
        by_contra hc
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
        cases ht' : l.count true with
        | zero =>
          rw [hk, ht', List.replicate_zero, List.append_nil, List.replicate_succ] at htail
          exact h [] (List.replicate k false) (by rw [htail]; rfl)
        | succ t =>
          rw [hk, List.replicate_succ, List.cons_append] at htail
          exact h [] _ (by rw [htail]; rfl)
      simp only [List.count_cons_self, List.count_cons_of_ne (Bool.false_ne_true.symm), h0,
        List.replicate_zero, List.nil_append, List.replicate_succ]
      rw [h0, List.replicate_zero, List.nil_append] at htail
      exact congrArg _ htail

theorem ht_le_add (a : ℤ) (l : List Bool) (j : ℕ) : ht a l j ≤ a + j := by
  induction l generalizing a j with
  | nil => simp [ht]
  | cons x l ih =>
    cases j with
    | zero => simp [ht_zero]
    | succ j =>
      rw [ht_cons]
      have := ih (a + stepOf x) j
      have : stepOf x ≤ 1 := by cases x <;> decide
      push_cast
      omega

theorem neg_le_sum_stepOf (l : List Bool) : -(l.length : ℤ) ≤ (l.map stepOf).sum := by
  rw [sum_stepOf]
  have := List.count_true_add_count_false l
  omega

/-- The word with all empty places first is the highest of its class. -/
theorem below_top (a : ℤ) (u : List Bool) {e t : ℕ} (he : u.count false = e)
    (ht' : u.count true = t) :
    Below a u a (List.replicate e false ++ List.replicate t true) := by
  have hlen : u.length = e + t := by
    have := List.count_true_add_count_false u
    omega
  refine ⟨by simp [hlen], by simp, fun j => ?_⟩
  have hsplit : ((u.take j).map stepOf).sum + ((u.drop j).map stepOf).sum = (e : ℤ) - t := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop, sum_stepOf, he, ht']
  have h1 : ((u.take j).map stepOf).sum ≤ (j : ℤ) := by
    have := ht_le_add 0 u j
    simpa [ht] using this
  have h2 := neg_le_sum_stepOf (u.drop j)
  rw [List.length_drop, hlen] at h2
  have h3 : ((u.take j).map stepOf).sum ≤ (e : ℤ) := by
    rw [sum_stepOf]
    have := (List.take_sublist j u).count_le false
    omega
  have top : (((List.replicate e false ++ List.replicate t true).take j).map stepOf).sum =
      (min j e : ℕ) - (min (j - e) t : ℕ) := by
    rw [List.take_append, List.take_replicate, List.take_replicate, List.length_replicate,
      List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
      List.sum_replicate, List.sum_replicate, stepOf_false, stepOf_true]
    simp
    ring
  simp only [ht]
  rw [top]
  omega

/-- Between a configuration outside an increasing set and one inside, in the same class, there is a
flip that enters the set. -/
theorem climb (a : ℤ) (P : List Bool → Prop) (hP : ∀ v v', Below a v a v' → P v → P v')
    (w u : List Bool) (hw : ¬ P w) (hu : P u) (hperm : u.Perm w) :
    ∃ pre post : List Bool, (pre ++ true :: false :: post).Perm w ∧
      ¬ P (pre ++ true :: false :: post) ∧ P (pre ++ false :: true :: post) := by
  set Φ : List Bool → ℕ := fun v =>
    ∑ j ∈ range (v.length + 1), ((v.length : ℤ) - ht 0 v j).toNat with hΦ
  suffices H : ∀ n (v : List Bool), Φ v = n → ¬ P v → u.Perm v →
      ∃ pre post : List Bool, (pre ++ true :: false :: post).Perm v ∧
        ¬ P (pre ++ true :: false :: post) ∧ P (pre ++ false :: true :: post) from
    H _ w rfl hw hperm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hv hp
    by_cases h : ∃ pre post, v = pre ++ true :: false :: post
    · obtain ⟨pre, post, rfl⟩ := h
      by_cases hnext : P (pre ++ false :: true :: post)
      · exact ⟨pre, post, .refl _, hv, hnext⟩
      · have hb := below_flip 0 pre post
        have hperm' : (pre ++ false :: true :: post).Perm (pre ++ true :: false :: post) :=
          List.Perm.append_left pre (List.Perm.swap _ _ _)
        have hlt : Φ (pre ++ false :: true :: post) < n := by
          rw [← hn]
          simp only [hΦ]
          rw [hperm'.length_eq]
          refine sum_lt_sum (fun j _ => Int.toNat_le_toNat (by have := hb.le j; omega))
            ⟨pre.length + 1, mem_range.2 (by simp), ?_⟩
          have e : ht 0 (pre ++ false :: true :: post) (pre.length + 1) =
              ht 0 (pre ++ true :: false :: post) (pre.length + 1) + 2 := by
            have h1 := ht_remove 0 pre (false :: post) (pre.length + 1)
            have h2 := ht_remove 0 (pre ++ [false]) post (pre.length + 1)
            simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
              List.length_cons, List.length_nil] at h2
            rw [h1] at h2
            split_ifs at h2 <;> omega
          have hle := ht_le_add 0 (pre ++ false :: true :: post) (pre.length + 1)
          have hl : pre.length + 1 ≤ (pre ++ true :: false :: post).length := by simp
          omega
        obtain ⟨p, q, h1, h2, h3⟩ := ih _ hlt _ rfl hnext (hp.trans hperm'.symm)
        exact ⟨p, q, h1.trans hperm', h2, h3⟩
    · refine absurd (hP u v ?_ hu) hv
      have hs := sorted_of_no_descent v fun pre post e => h ⟨pre, post, e⟩
      rw [hs]
      exact below_top a u (hp.count_eq false) (hp.count_eq true)

/-- The same from above: a flip that leaves the set downwards. -/
theorem climb_down (a : ℤ) (P : List Bool → Prop) (hP : ∀ v v', Below a v a v' → P v → P v')
    (w u : List Bool) (hw : P w) (hu : ¬ P u) (hperm : u.Perm w) :
    ∃ pre post : List Bool, (pre ++ true :: false :: post).Perm w ∧
      ¬ P (pre ++ true :: false :: post) ∧ P (pre ++ false :: true :: post) := by
  have hQ : ∀ v v', Below (-a) v (-a) v' → ¬ P (v.map (!·)) → ¬ P (v'.map (!·)) := by
    intro v v' h h1 h2
    have := h.mirror
    rw [neg_neg] at this
    exact h1 (hP _ _ this h2)
  obtain ⟨pre, post, h1, h2, h3⟩ := climb (-a) (fun v => ¬ P (v.map (!·))) hQ (w.map (!·))
    (u.map (!·)) (by rw [map_not_not]; exact not_not_intro hw) (by rw [map_not_not]; exact hu)
    (hperm.map _)
  refine ⟨pre.map (!·), post.map (!·), ?_, ?_, ?_⟩
  · have h4 := h1.map (!·)
    rw [map_not_not] at h4
    have h5 : (pre.map (!·) ++ true :: false :: post.map (!·)).Perm
        (pre.map (!·) ++ false :: true :: post.map (!·)) :=
      List.Perm.append_left _ (List.Perm.swap _ _ _)
    exact h5.trans (by simpa using h4)
  · simpa using h3
  · simpa using h2

/-! ## Lemma 3 -/

/-- The states of the window with a left height in `A`, ordered by their heights. -/
def WinState (m : ℕ) (A : Finset ℤ) : Type := Pattern m × A

instance (m : ℕ) (A : Finset ℤ) : Fintype (WinState m A) :=
  inferInstanceAs (Fintype (Pattern m × A))

instance (m : ℕ) (A : Finset ℤ) : DecidableEq (WinState m A) :=
  inferInstanceAs (DecidableEq (Pattern m × A))

/-- The heights of a state. -/
def winHeights {A : Finset ℤ} (s : WinState m A) : Fin (m + 2) → ℤ :=
  fun j => ht s.2.1 (List.ofFn s.1) j.val

theorem winHeights_injective {A : Finset ℤ} :
    Function.Injective (winHeights (m := m) (A := A)) := by
  intro s s' h
  have h0 : s.2.1 = s'.2.1 := by
    have := congrFun h 0
    simpa [winHeights, ht_zero] using this
  have hw : List.ofFn s.1 = List.ofFn s'.1 := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < m + 1 := by simpa using h1
    have e1 := congrFun h ⟨j, by omega⟩
    have e2 := congrFun h ⟨j + 1, by omega⟩
    simp only [winHeights] at e1 e2
    rw [ht_succ _ _ _ h1, ht_succ _ _ _ h2, e1] at e2
    have e3 : stepOf (List.ofFn s.1)[j] = stepOf (List.ofFn s'.1)[j] := by omega
    revert e3
    cases (List.ofFn s.1)[j] <;> cases (List.ofFn s'.1)[j] <;> simp [stepOf]
  exact Prod.ext (List.ofFn_injective hw) (Subtype.ext h0)

instance (m : ℕ) (A : Finset ℤ) : PartialOrder (WinState m A) :=
  PartialOrder.lift winHeights winHeights_injective

/-- **[FR], Lemma 3.** A small perturbation of the strong move keeps order. -/
theorem smallPerturbation_keepsOrder (V : Pattern m → Pattern m → ℝ)
    (sameClass : ∀ u v : Pattern m,
      (univ.filter fun i => u i = true).card ≠ (univ.filter fun i => v i = true).card → V u v = 0)
    (rows : ∀ u, ∑ v, V u v = 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k, 0 ≤ k → k ≤ k₀ → ∀ t : ℝ, 0 ≤ t →
      ∀ F : ℤ → Pattern m → ℝ,
        (∀ a a' w w', Below a (List.ofFn w) a' (List.ofFn w') → F a w ≤ F a' w') →
        ∀ a a' w w', Below a (List.ofFn w) a' (List.ofFn w') →
          (NormedSpace.exp (t • windowGen N k V) *ᵥ F a) w ≤
            (NormedSpace.exp (t • windowGen N k V) *ᵥ F a') w' := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_length (m := m)
    (D := (Pattern m × Pattern m) ⊕
      (Pattern m × Pattern m × Finset (Pattern m) × Finset (Pattern m)))
    (fun d l => match d with
      | .inl (w, u) => runM l w = u
      | .inr (w, w', G, G') => runM l w ∉ G ∧ runM l w' ∈ G')
    (by
      rintro (⟨w, u⟩ | ⟨w, w', G, G'⟩) l j h
      · simpa only [runM_pad] using h
      · simpa only [runM_pad] using h)
  refine ⟨N₀, fun N hNN => ?_⟩
  have hN := hN₀ N hNN
  set c₀ : ℝ := 1 / (Fintype.card (Move m) : ℝ) ^ N with hc₀
  have c₀pos : 0 < c₀ := div_pos one_pos (pow_pos card_move_pos _)
  set M : ℝ := ∑ u, ∑ v, |V u v| with hM
  have M0 : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hVbound : ∀ (w : Pattern m) (G : Finset (Pattern m)), |∑ u ∈ G, V w u| ≤ M := by
    intro w G
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ G) fun _ _ _ => abs_nonneg _).trans ?_
    exact single_le_sum (f := fun w => ∑ u, |V w u|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ w)
  refine ⟨c₀ / (2 * M + 1), div_pos c₀pos (by linarith), ?_⟩
  intro k hk0 hk t ht0 F hF a a' w w' hb
  have hkM : k * M + k * M ≤ c₀ := by
    rw [le_div_iff₀ (by linarith)] at hk
    nlinarith
  have hkV : ∀ (w : Pattern m) (G : Finset (Pattern m)), |k * ∑ u ∈ G, V w u| ≤ k * M := by
    intro w G
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left (hVbound w G) hk0
  -- the rows of the generator
  have hsumQ : ∀ (w : Pattern m) (G : Finset (Pattern m)), ∑ u ∈ G, windowGen N k V w u =
      strongSet N w G - (if w ∈ G then 1 else 0) + k * ∑ u ∈ G, V w u := by
    intro w G
    simp only [windowGen, Matrix.of_apply, sum_add_distrib, sum_sub_distrib, sum_strongKernel,
      sum_ite_eq, mul_sum]
  have hcount : ∀ (w u : Pattern m), (List.ofFn u).count true ≠ (List.ofFn w).count true →
      V w u = 0 := by
    intro w u h
    refine sameClass w u fun e => h ?_
    rw [count_ofFn, count_ofFn, e]
  have hoffQ : ∀ w u : Pattern m, w ≠ u → 0 ≤ windowGen N k V w u := by
    intro w u hne
    simp only [windowGen, Matrix.of_apply, if_neg hne, sub_zero]
    by_cases hc : (List.ofFn u).count true = (List.ofFn w).count true
    · have hp : (List.ofFn w).Perm (List.ofFn u) :=
        perm_of_count (by simp) hc.symm
      obtain ⟨ws, hws⟩ := exists_word_class hp
      obtain ⟨ms, hms⟩ := exists_moves (m := m) ws
      have hr : runM ms w = u := List.ofFn_injective (by rw [hms, hws])
      obtain ⟨c, hc'⟩ := hN (.inl (w, u)) ⟨ms, hr⟩
      have h1 : c₀ ≤ strongKernel N w u := by
        have := strongSet_strict (N := N) (w := w) (w' := w) (G := ∅) (G' := {u})
          (by simp) c (by simp) (by simpa using hc')
        have e0 : strongSet N w (∅ : Finset (Pattern m)) = 0 := by simp [strongSet]
        rw [e0, zero_add] at this
        exact this
      have h2 := (abs_le.1 (hkV w {u})).1
      rw [sum_singleton] at h2
      have : 0 ≤ k * M := mul_nonneg hk0 M0
      linarith
    · rw [hcount w u hc, mul_zero, add_zero]
      exact strongSet_nonneg _ _ _
  set A : Finset ℤ := {a, a'} with hA
  have hAeven : ∀ x y : A, Even (y.1 - x.1) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [hA, mem_insert, mem_singleton] at hx hy
    have e := hb.even
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact e
    · rw [← neg_sub]; exact e.neg
    · simp
  -- the finite ordered set of states
  have hle : ∀ s s' : WinState m A, s ≤ s' ↔
      Below s.2.1 (List.ofFn s.1) s'.2.1 (List.ofFn s'.1) := by
    intro s s'
    constructor
    · intro h
      refine ⟨by simp, hAeven _ _, fun j => ?_⟩
      by_cases hj : j < m + 2
      · exact h ⟨j, hj⟩
      · have h1 := h ⟨m + 1, by omega⟩
        simp only [winHeights] at h1
        rw [ht_of_le _ _ j (by simp; omega), ht_of_le s'.2.1 _ j (by simp; omega)]
        simpa using h1
    · intro h j
      exact h.le j.val
  set Q : Matrix (WinState m A) (WinState m A) ℝ :=
    Matrix.blockDiagonal (fun _ : A => windowGen N k V) with hQ
  have hQsum0 : ∀ (s : Pattern m × A) (Γ : Finset (Pattern m × A)),
      ∑ s' ∈ Γ, Q s s' =
        ∑ u ∈ univ.filter (fun u => (u, s.2) ∈ Γ), windowGen N k V s.1 u := by
    intro s Γ
    rw [sum_filter, ← sum_ite_mem_eq Γ, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single s.2]
    · simp [hQ, Matrix.blockDiagonal_apply]
    · intro b _ hbne
      simp [hQ, Matrix.blockDiagonal_apply, Ne.symm hbne]
    · simp
  have hQsum : ∀ (s : WinState m A) (Γ : Finset (WinState m A)),
      ∑ s' ∈ Γ, Q s s' =
        ∑ u ∈ univ.filter (fun u => ((u, s.2) : WinState m A) ∈ Γ), windowGen N k V s.1 u :=
    fun s Γ => hQsum0 s Γ
  -- increasing sets of states, class by class
  have up : ∀ (Γ : Finset (WinState m A)), IsUpperSet (Γ : Set (WinState m A)) →
      ∀ (x y : A) (u v : Pattern m), Below x.1 (List.ofFn u) y.1 (List.ofFn v) →
        ((u, x) : WinState m A) ∈ Γ → ((v, y) : WinState m A) ∈ Γ := by
    intro Γ hΓ x y u v h hu
    exact hΓ (a := ((u, x) : WinState m A)) (b := ((v, y) : WinState m A)) ((hle _ _).2 h) hu
  have lift : ∀ (Γ : Finset (WinState m A)), IsUpperSet (Γ : Set (WinState m A)) →
      ∀ (x : A) (v v' : List Bool), Below x.1 v x.1 v' →
        (∃ u, List.ofFn u = v ∧ ((u, x) : WinState m A) ∈ Γ) → ∃ u, List.ofFn u = v' ∧ ((u, x) : WinState m A) ∈ Γ := by
    rintro Γ hΓ x v v' h ⟨u, rfl, hu⟩
    have hlen : v'.length = m + 1 := by rw [← h.length]; simp
    obtain ⟨u', rfl⟩ : ∃ u' : Pattern m, List.ofFn u' = v' := by
      refine ⟨fun i => v'[i.val]'(by rw [hlen]; exact i.isLt), ?_⟩
      exact List.ext_getElem (by simp [hlen]) fun i h1 h2 => by rw [List.getElem_ofFn]
    exact ⟨u', rfl, up Γ hΓ x x u u' h hu⟩
  -- a word that separates, as a tuple of moves
  have sep : ∀ (Γ : Finset (WinState m A)), IsUpperSet (Γ : Set (WinState m A)) →
      ∀ (x y : A) (u v : Pattern m) (z : A) (pre post ws) ,
        (∀ r, Below z.1 (List.ofFn r) z.1 (List.ofFn r) → True) →
        ¬ (∃ r, List.ofFn r = pre ++ true :: false :: post ∧ ((r, z) : WinState m A) ∈ Γ) →
        (∃ r, List.ofFn r = pre ++ false :: true :: post ∧ ((r, z) : WinState m A) ∈ Γ) →
        (pre ++ true :: false :: post).length = m + 1 →
        Below x.1 (runL ws (List.ofFn u)) z.1 (pre ++ true :: false :: post) →
        Below z.1 (pre ++ false :: true :: post) y.1 (runL ws (List.ofFn v)) →
        ∃ c : Fin N → Move m, ((runM (List.ofFn c) u, x) : WinState m A) ∉ Γ ∧
          ((runM (List.ofFn c) v, y) : WinState m A) ∈ Γ := by
    intro Γ hΓ x y u v z pre post ws _ hlo hhi hlen h1 h2
    obtain ⟨ms, hms⟩ := exists_moves (m := m) ws
    rw [← hms] at h1 h2
    have o1 : ((runM ms u, x) : WinState m A) ∉ Γ := by
      intro hin
      obtain ⟨r, hr⟩ : ∃ r : Pattern m, List.ofFn r = pre ++ true :: false :: post := by
        refine ⟨fun i => (pre ++ true :: false :: post)[i.val]'(by rw [hlen]; exact i.isLt), ?_⟩
        exact List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i _ _ => by rw [List.getElem_ofFn]
      exact hlo ⟨r, hr, up Γ hΓ x z _ r (by rw [hr]; exact h1) hin⟩
    have o2 : ((runM ms v, y) : WinState m A) ∈ Γ := by
      obtain ⟨r, hr, hrΓ⟩ := hhi
      exact up Γ hΓ z y r _ (by rw [hr]; exact h2) hrΓ
    obtain ⟨c, hc1, hc2⟩ := hN (.inr (u, v, univ.filter (fun r => ((r, x) : WinState m A) ∈ Γ),
      univ.filter (fun r => ((r, y) : WinState m A) ∈ Γ))) ⟨ms, by simpa using o1, by simpa using o2⟩
    exact ⟨c, by simpa using hc1, by simpa using hc2⟩
  have main := massey_keepsOrder Q
    (by
      rintro ⟨w, x⟩ ⟨u, y⟩ hne
      by_cases hxy : x = y
      · subst hxy
        simp only [hQ, Matrix.blockDiagonal_apply_eq]
        exact hoffQ w u fun e => hne (by rw [e])
      · simp [hQ, Matrix.blockDiagonal_apply_ne _ _ _ hxy])
    (by
      intro s
      rw [hQsum]
      simp only [mem_univ, filter_true, hsumQ, strongSet_univ, if_true, rows, mul_zero,
        sub_self, add_zero])
    (by
      -- both outside
      rintro Γ hΓ ⟨w, x⟩ ⟨w', y⟩ hss hs hs'
      rcases eq_or_ne ((w, x) : WinState m A) ((w', y) : WinState m A) with e | hne
      · rw [e]
      have hbel := (hle _ _).1 hss
      simp only at hbel
      rw [hQsum, hQsum]
      simp only
      set G := univ.filter (fun u => ((u, x) : WinState m A) ∈ Γ) with hG
      set G' := univ.filter (fun u => ((u, y) : WinState m A) ∈ Γ) with hG'
      have hwG : w ∉ G := by simpa [hG] using hs
      have hwG' : w' ∉ G' := by simpa [hG'] using hs'
      by_cases hcl : ∃ u ∈ G, (List.ofFn u).count true = (List.ofFn w).count true
      · obtain ⟨u, huG, huc⟩ := hcl
        obtain ⟨pre, post, hp, hlo, hhi⟩ := climb x.1
          (fun v => ∃ u, List.ofFn u = v ∧ ((u, x) : WinState m A) ∈ Γ) (lift Γ hΓ x) (List.ofFn w) (List.ofFn u)
          (by
            rintro ⟨r, hr, hrΓ⟩
            exact hs (List.ofFn_injective hr ▸ hrΓ))
          ⟨u, rfl, by simpa [hG] using huG⟩ (perm_of_count (by simp) huc)
        have hne' : x.1 ≠ y.1 ∨ List.ofFn w ≠ List.ofFn w' := by
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          exact hne (Prod.ext (α := Pattern m) (β := A) (List.ofFn_injective hc.2) (Subtype.ext hc.1))
        obtain ⟨ws, h1, h2⟩ := separate_low hbel hne' pre post hp
        obtain ⟨c, hc1, hc2⟩ := sep Γ hΓ x y w w' x pre post ws (fun _ _ => trivial) hlo hhi
          (by rw [hp.length_eq]; simp) h1 h2
        have hstrict := strongSet_strict (N := N) (w := w) (w' := w') (G := G) (G' := G')
          (fun c h => by
            have := up Γ hΓ x y (runM (List.ofFn c) w) (runM (List.ofFn c) w')
              (by rw [ofFn_runM, ofFn_runM]; exact hbel.run _) (by simpa [hG] using h)
            simpa [hG'] using this)
          c (by simpa [hG] using hc1) (by simpa [hG'] using hc2)
        rw [hsumQ, hsumQ, if_neg hwG, if_neg hwG', sub_zero, sub_zero]
        have e1 := (abs_le.1 (hkV w G)).2
        have e2 := (abs_le.1 (hkV w' G')).1
        linarith
      · have hzero : ∑ u ∈ G, windowGen N k V w u = 0 := by
          refine sum_eq_zero fun u hu => ?_
          have hc : (List.ofFn u).count true ≠ (List.ofFn w).count true :=
            fun e => hcl ⟨u, hu, e⟩
          have hK : strongKernel N w u = 0 := by
            have : (univ.filter fun c : Fin N → Move m => runM (List.ofFn c) w ∈
                ({u} : Finset (Pattern m))) = ∅ := by
              refine filter_false_of_mem fun c _ h => hc ?_
              rw [mem_singleton] at h
              rw [← h, ofFn_runM]
              exact (runL_perm _ _).count_eq _
            simp [strongKernel, strongSet, this]
          have hwu : w ≠ u := fun e => hwG (e ▸ hu)
          simp [windowGen, hK, hwu, hcount w u hc]
        rw [hzero]
        exact sum_nonneg fun u hu => hoffQ w' u fun e => hwG' (e ▸ hu))
    (by
      -- both inside
      rintro Γ hΓ ⟨w, x⟩ ⟨w', y⟩ hss hs hs'
      rcases eq_or_ne ((w, x) : WinState m A) ((w', y) : WinState m A) with e | hne
      · rw [e]
      have hbel := (hle _ _).1 hss
      simp only at hbel
      rw [hQsum, hQsum]
      simp only [mem_compl]
      set G := univ.filter (fun u => ((u, x) : WinState m A) ∈ Γ) with hG
      set G' := univ.filter (fun u => ((u, y) : WinState m A) ∈ Γ) with hG'
      have eG : univ.filter (fun u => ((u, x) : WinState m A) ∉ Γ) = Gᶜ := by ext; simp [hG]
      have eG' : univ.filter (fun u => ((u, y) : WinState m A) ∉ Γ) = G'ᶜ := by ext; simp [hG']
      rw [eG, eG']
      have hwG : w ∈ G := by simpa [hG] using hs
      have hwG' : w' ∈ G' := by simpa [hG'] using hs'
      have hmono : ∀ c : Fin N → Move m, runM (List.ofFn c) w' ∈ G'ᶜ →
          runM (List.ofFn c) w ∈ Gᶜ := by
        intro c h
        rw [mem_compl] at h ⊢
        intro h'
        apply h
        have := up Γ hΓ x y (runM (List.ofFn c) w) (runM (List.ofFn c) w')
          (by rw [ofFn_runM, ofFn_runM]; exact hbel.run _) (by simpa [hG] using h')
        simpa [hG'] using this
      by_cases hcl : ∃ u ∈ G'ᶜ, (List.ofFn u).count true = (List.ofFn w').count true
      · obtain ⟨u, huG, huc⟩ := hcl
        obtain ⟨pre, post, hp, hlo, hhi⟩ := climb_down y.1
          (fun v => ∃ u, List.ofFn u = v ∧ ((u, y) : WinState m A) ∈ Γ) (lift Γ hΓ y) (List.ofFn w')
          (List.ofFn u) ⟨w', rfl, hs'⟩
          (by
            rintro ⟨r, hr, hrΓ⟩
            rw [mem_compl] at huG
            exact huG (by simpa [hG'] using List.ofFn_injective hr ▸ hrΓ))
          (perm_of_count (by simp) huc)
        have hne' : x.1 ≠ y.1 ∨ List.ofFn w ≠ List.ofFn w' := by
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          exact hne (Prod.ext (α := Pattern m) (β := A) (List.ofFn_injective hc.2) (Subtype.ext hc.1))
        obtain ⟨ws, h1, h2⟩ := separate_high hbel hne' pre post hp
        obtain ⟨c, hc1, hc2⟩ := sep Γ hΓ x y w w' y pre post ws (fun _ _ => trivial) hlo hhi
          (by rw [hp.length_eq]; simp) h1 h2
        have hstrict := strongSet_strict (N := N) (w := w') (w' := w) (G := G'ᶜ) (G' := Gᶜ)
          hmono c (by rw [mem_compl, not_not]; simpa [hG'] using hc2)
          (by rw [mem_compl]; simpa [hG] using hc1)
        have n1 : w ∉ Gᶜ := by simpa using hwG
        have n2 : w' ∉ G'ᶜ := by simpa using hwG'
        rw [hsumQ, hsumQ, if_neg n1, if_neg n2, sub_zero, sub_zero]
        have e1 := (abs_le.1 (hkV w' G'ᶜ)).2
        have e2 := (abs_le.1 (hkV w Gᶜ)).1
        linarith
      · have hzero : ∑ u ∈ G'ᶜ, windowGen N k V w' u = 0 := by
          refine sum_eq_zero fun u hu => ?_
          have hc : (List.ofFn u).count true ≠ (List.ofFn w').count true :=
            fun e => hcl ⟨u, hu, e⟩
          have hK : strongKernel N w' u = 0 := by
            have : (univ.filter fun c : Fin N → Move m => runM (List.ofFn c) w' ∈
                ({u} : Finset (Pattern m))) = ∅ := by
              refine filter_false_of_mem fun c _ h => hc ?_
              rw [mem_singleton] at h
              rw [← h, ofFn_runM]
              exact (runL_perm _ _).count_eq _
            simp [strongKernel, strongSet, this]
          have hwu : w' ≠ u := fun e => (mem_compl.1 hu) (e ▸ hwG')
          simp [windowGen, hK, hwu, hcount w' u hc]
        rw [hzero]
        exact sum_nonneg fun u hu => hoffQ w u fun e => (mem_compl.1 hu) (e ▸ hwG))
    t ht0
  have hFmono : Monotone fun s : WinState m A => F s.2.1 s.1 := by
    intro s s' h
    exact hF _ _ _ _ ((hle _ _).1 h)
  have hxa : a ∈ A := by simp [hA]
  have hxa' : a' ∈ A := by simp [hA]
  have hss : ((w, ⟨a, hxa⟩) : WinState m A) ≤ ((w', ⟨a', hxa'⟩) : WinState m A) :=
    (hle _ _).2 hb
  have key := main _ hFmono hss
  have hexp : NormedSpace.exp (t • Q) =
      Matrix.blockDiagonal (fun _ : A => NormedSpace.exp (t • windowGen N k V)) := by
    have e1 : t • Q = Matrix.blockDiagonal (fun _ : A => t • windowGen N k V) := by
      rw [hQ, ← Matrix.blockDiagonal_smul]; rfl
    rw [e1, Matrix.exp_blockDiagonal]
    congr 1
    funext i
    rw [Pi.coe_exp]
  have hval0 : ∀ (v : Pattern m) (x : A),
      (NormedSpace.exp (t • Q) *ᵥ fun s : Pattern m × A => F s.2.1 s.1) (v, x) =
        (NormedSpace.exp (t • windowGen N k V) *ᵥ F x.1) v := by
    intro v x
    rw [hexp]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single x]
    · simp [Matrix.blockDiagonal_apply]
    · intro b _ hbne
      simp [Matrix.blockDiagonal_apply, Ne.symm hbne]
    · simp
  have hval : ∀ (v : Pattern m) (x : A),
      (NormedSpace.exp (t • Q) *ᵥ fun s : WinState m A => F s.2.1 s.1)
          ((v, x) : WinState m A) =
        (NormedSpace.exp (t • windowGen N k V) *ᵥ F x.1) v := fun v x => hval0 v x
  rw [hval, hval] at key
  exact key

end FiniteRangeExclusion

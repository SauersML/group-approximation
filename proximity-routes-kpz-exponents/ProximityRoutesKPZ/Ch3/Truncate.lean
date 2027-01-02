/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Separate

/-!
# Stopping the routes at the discs

Each route is followed from its far end towards its contact and stopped at the first point of the
closed disc around it. The stopped routes of the two contacts, joined at the far ends, are the
three walks which `no_three_discs` forbids.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace ProximityRoutesKPZ
namespace Ch3

/-- **The first point of a closed disc on a walk.** -/
lemma exists_stop {c : ℂ} {R : ℝ} : ∀ (l : List ℂ) (f g : ℂ), l.head? = some f →
    l.getLast? = some g → R < dist f c → dist g c ≤ R →
    ∃ m : List ℂ, ∃ a : ℂ, m.head? = some f ∧ m.getLast? = some a ∧ dist a c = R ∧
      Trace m ⊆ Trace l ∧ ∀ z ∈ Trace m, dist z c ≤ R → z = a
  | [], _, _, h, _, _, _ => by simp at h
  | [x], f, g, h, h', hf, hg => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    rw [← h, h'] at hf
    exact absurd hg (not_le.2 hf)
  | x :: d :: r, f, g, h, h', hf, hg => by
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [← h] at hf ⊢
    have h'' : (d :: r).getLast? = some g := by simpa using h'
    set γ : ℝ → ℂ := fun t => x + t * (d - x) with hγ
    have γc : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have seg : ∀ z, z ∈ segment ℝ x d ↔ ∃ t ∈ Icc (0 : ℝ) 1, γ t = z := by
      intro z
      rw [segment_eq_image']
      simp only [mem_image, hγ, Complex.real_smul]
    set S : Set ℝ := Icc 0 1 ∩ {t | dist (γ t) c ≤ R} with hS
    by_cases ne : S.Nonempty
    · have comp : IsCompact S :=
        isCompact_Icc.inter_right (isClosed_le (γc.dist continuous_const) continuous_const)
      obtain ⟨t, tS, low⟩ := comp.exists_isLeast ne
      have g0 : γ 0 = x := by simp [hγ]
      have t0 : 0 < t := by
        rcases tS.1.1.eq_or_lt with e | e
        · have := tS.2
          rw [mem_setOf_eq, ← e, g0] at this
          exact absurd this (not_le.2 hf)
        · exact e
      have da : dist (γ t) c = R := by
        refine le_antisymm tS.2 (not_lt.1 fun lt => ?_)
        have cont : ContinuousOn (fun s => dist (γ s) c) (Icc 0 t) :=
          (γc.dist continuous_const).continuousOn
        have mem : R ∈ Icc (dist (γ t) c) (dist (γ 0) c) := ⟨lt.le, by rw [g0]; exact hf.le⟩
        obtain ⟨s, hs, e⟩ := intermediate_value_Icc' t0.le cont mem
        have e' : dist (γ s) c = R := e
        have sS : s ∈ S := ⟨⟨hs.1, hs.2.trans tS.1.2⟩, e'.le⟩
        have : s = t := le_antisymm hs.2 (low sS)
        rw [this] at e'
        exact lt.ne e'
      have part : ∀ z ∈ segment ℝ x (γ t), ∃ s ∈ Icc (0 : ℝ) t, γ s = z := by
        intro z hz
        rw [segment_eq_image'] at hz
        obtain ⟨u, hu, e⟩ := hz
        refine ⟨u * t, ⟨mul_nonneg hu.1 t0.le, mul_le_of_le_one_left t0.le hu.2⟩, ?_⟩
        rw [← e]
        change γ (u * t) = x + u • (γ t - x)
        rw [Complex.real_smul, hγ]
        dsimp only
        push_cast
        ring
      have sub : segment ℝ x (γ t) ⊆ segment ℝ x d :=
        (convex_segment x d).segment_subset (left_mem_segment ℝ x d) ((seg _).2 ⟨t, tS.1, rfl⟩)
      have tr : Trace [x, γ t] = segment ℝ x (γ t) := by
        change segment ℝ x (γ t) ∪ {γ t} = _
        exact union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ _ _))
      refine ⟨[x, γ t], γ t, rfl, rfl, da, ?_, fun z hz zc => ?_⟩
      · rw [tr]
        exact sub.trans subset_union_left
      · rw [tr] at hz
        obtain ⟨s, hs, e⟩ := part z hz
        have sS : s ∈ S := ⟨⟨hs.1, hs.2.trans tS.1.2⟩, by rw [mem_setOf_eq, e]; exact zc⟩
        rw [← e, le_antisymm hs.2 (low sS)]
    · have out : ∀ z ∈ segment ℝ x d, R < dist z c := by
        intro z hz
        obtain ⟨t, ht, e⟩ := (seg z).1 hz
        refine not_le.1 fun h => ne ⟨t, ht, ?_⟩
        rw [mem_setOf_eq, e]
        exact h
      obtain ⟨m, a, mh, ml, ma, msub, mo⟩ := exists_stop (d :: r) d g rfl h''
        (out d (right_mem_segment ℝ x d)) hg
      obtain ⟨t, rfl⟩ : ∃ t, m = d :: t := by
        rcases m with _ | ⟨y, t⟩
        · simp at mh
        · simp only [List.head?_cons, Option.some.injEq] at mh
          exact ⟨t, by rw [mh]⟩
      refine ⟨x :: d :: t, a, rfl, by simpa using ml, ma, ?_, fun z hz zc => ?_⟩
      · exact union_subset_union_right _ msub
      · rcases hz with hz | hz
        · exact absurd zc (not_le.2 (out z hz))
        · exact mo z hz zc

lemma trace_append : ∀ (l m : List ℂ) (x y : ℂ), l.getLast? = some x → m.head? = some y →
    Trace (l ++ m) = Trace l ∪ segment ℝ x y ∪ Trace m
  | [], _, _, _, h, _ => by simp at h
  | [a], [], _, _, _, h => by simp at h
  | [a], b :: m, x, y, h, h' => by
    simp only [List.getLast?_singleton, Option.some.injEq, List.head?_cons] at h h'
    subst x y
    have e : Trace [a] ∪ segment ℝ a b = segment ℝ a b :=
      union_eq_right.2 (singleton_subset_iff.2 (left_mem_segment ℝ a b))
    rw [e]
    rfl
  | a :: b :: l, m, x, y, h, h' => by
    have ih := trace_append (b :: l) m x y (by simpa using h) h'
    change segment ℝ a b ∪ Trace (b :: l ++ m) = segment ℝ a b ∪ Trace (b :: l) ∪ _ ∪ _
    rw [ih]
    simp only [union_assoc]

lemma trace_reverse : ∀ l : List ℂ, Trace l.reverse = Trace l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := trace_reverse (b :: l)
    have last : (b :: l).reverse.getLast? = some b := by rw [List.getLast?_reverse]; rfl
    rw [List.reverse_cons, trace_append _ [a] b a last rfl, ih]
    change Trace (b :: l) ∪ segment ℝ b a ∪ {a} = segment ℝ a b ∪ Trace (b :: l)
    rw [union_assoc, union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ b a)),
      union_comm, segment_symm]

/-- **Lemma 1.1, the map.** Three routes from far away to each of two places, each route keeping
out of the disc around the other place, which meet one another only inside the disc around their
own place, do not exist. -/
theorem no_two_places {c c' : ℂ} {R : ℝ} (R0 : 0 < R) (far : 2 * R < dist c c')
    (l l' : Fin 3 → List ℂ) (f f' g g' : Fin 3 → ℂ)
    (head : ∀ k, (l k).head? = some (f k)) (last : ∀ k, (l k).getLast? = some (g k))
    (head' : ∀ k, (l' k).head? = some (f' k)) (last' : ∀ k, (l' k).getLast? = some (g' k))
    (fo : ∀ k, R < dist (f k) c) (fo' : ∀ k, R < dist (f' k) c')
    (gi : ∀ k, dist (g k) c ≤ R) (gi' : ∀ k, dist (g' k) c' ≤ R)
    (away : ∀ k, ∀ z ∈ Trace (l k), R < dist z c')
    (away' : ∀ k, ∀ z ∈ Trace (l' k), R < dist z c)
    (join : ∀ k, ∀ z ∈ segment ℝ (f k) (f' k), R < dist z c ∧ R < dist z c')
    (meet : ∀ i j, i ≠ j → ∀ z ∈ Trace (l i), z ∈ Trace (l j) → dist z c < R)
    (meet' : ∀ i j, i ≠ j → ∀ z ∈ Trace (l' i), z ∈ Trace (l' j) → dist z c' < R)
    (cross : ∀ i j, i ≠ j → ∀ z ∈ Trace (l i), z ∉ Trace (l' j))
    (jl : ∀ i j, i ≠ j → ∀ z ∈ segment ℝ (f i) (f' i),
      z ∉ Trace (l j) ∧ z ∉ Trace (l' j) ∧ z ∉ segment ℝ (f j) (f' j))
    (X : Fin 3 → Set ℂ) (conn : ∀ k, IsPreconnected (X k)) (start : ∀ k, f k ∈ X k)
    (unb : ∀ k, ∀ ρ : ℝ, ∃ y ∈ X k, ρ < dist y c)
    (Xfar : ∀ k, ∀ z ∈ X k, R < dist z c ∧ R < dist z c')
    (Xd : ∀ i j, i ≠ j → ∀ z ∈ X i,
      z ∉ Trace (l j) ∧ z ∉ Trace (l' j) ∧ z ∉ segment ℝ (f j) (f' j)) : False := by
  choose m a mh ml ma msub mo using fun k => exists_stop (c := c) (R := R) (l k) (f k) (g k)
    (head k) (last k) (fo k) (gi k)
  choose m' a' mh' ml' ma' msub' mo' using fun k => exists_stop (c := c') (R := R) (l' k) (f' k)
    (g' k) (head' k) (last' k) (fo' k) (gi' k)
  set w : Fin 3 → List ℂ := fun k => (m k).reverse ++ m' k with hw
  have tr : ∀ k, Trace (w k) = Trace (m k) ∪ segment ℝ (f k) (f' k) ∪ Trace (m' k) := by
    intro k
    have e : (m k).reverse.getLast? = some (f k) := by rw [List.getLast?_reverse]; exact mh k
    rw [hw]
    dsimp only
    rw [trace_append _ _ _ _ e (mh' k), trace_reverse]
  refine no_three_discs R0 far w a a' (fun k => ?_) (fun k => ?_) ma ma' (fun k z hz zc => ?_)
    (fun k z hz zc => ?_) (fun i j ij z hi hj => ?_) X conn (fun k => ?_) unb Xfar
    (fun i j ij z hz => ?_)
  · rw [hw]
    dsimp only
    rw [List.head?_append, List.head?_reverse, ml k]
    rfl
  · rw [hw]
    dsimp only
    rw [List.getLast?_append, ml' k]
    rfl
  · rw [tr] at hz
    rcases hz with (hz | hz) | hz
    · exact mo k z hz zc
    · exact absurd zc (not_le.2 (join k z hz).1)
    · exact absurd zc (not_le.2 (away' k z (msub' k hz)))
  · rw [tr] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd zc (not_le.2 (away k z (msub k hz)))
    · exact absurd zc (not_le.2 (join k z hz).2)
    · exact mo' k z hz zc
  · rw [tr] at hi hj
    rcases hi with (hi | hi) | hi
    · rcases hj with (hj | hj) | hj
      · have lt := meet i j ij z (msub i hi) (msub j hj)
        have e := mo i z hi lt.le
        rw [e, ma i] at lt
        exact lt.false
      · exact (jl j i (Ne.symm ij) z hj).1 (msub i hi)
      · exact cross i j ij z (msub i hi) (msub' j hj)
    · rcases hj with (hj | hj) | hj
      · exact (jl i j ij z hi).1 (msub j hj)
      · exact (jl i j ij z hi).2.2 hj
      · exact (jl i j ij z hi).2.1 (msub' j hj)
    · rcases hj with (hj | hj) | hj
      · exact cross j i (Ne.symm ij) z (msub j hj) (msub' i hi)
      · exact (jl j i (Ne.symm ij) z hj).2.1 (msub' i hi)
      · have lt := meet' i j ij z (msub' i hi) (msub' j hj)
        have e := mo' i z hi lt.le
        rw [e, ma' i] at lt
        exact lt.false
  · refine ⟨f k, ?_, start k⟩
    rw [tr]
    exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
  · obtain ⟨h1, h2, h3⟩ := Xd i j ij z hz
    rw [tr]
    rintro ((h | h) | h)
    · exact h1 (msub j h)
    · exact h3 h
    · exact h2 (msub' j h)

end Ch3
end ProximityRoutesKPZ

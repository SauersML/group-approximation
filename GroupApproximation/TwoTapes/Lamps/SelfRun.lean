import GroupApproximation.TwoTapes.Lamps.Programs

/-!
# A program that runs itself

`T` consists of infinitely many copies of itself (`Letters T`).  Let `P` be a set of copies, and let `u i` be programs
of square `1`.  Then `L.selfRun P u hu` is a program `h` that runs `u i` in every copy `i` outside `P`, and `h` itself
in the copies in `P`.

It reads a word from the left and skips all letters in `P` at the beginning.  If then comes a letter `i` outside `P`,
it runs `u i` on the rest of the word.  If all letters are in `P`, it does nothing.

* `selfStep n`: the same, but it gives up after `n` letters;
* `Leaves P t`: some letter of `t` is not in `P`;
* `exists_stop`: for every word there is a number of letters after which nothing changes any more;
* `selfRun_eq`: the program runs itself in the copies in `P`, and `u i` in every other copy `i`;
* `selfRun_of_not_leaves`: it does nothing to a word with all letters in `P`;
* `selfRun_sq`: its square is `1`.
-/

namespace GroupApproximation.TwoTapes.Lamps.Letters

open Equiv SPerm

variable {T : Type*} (L : Letters T) (P : Set ℕ) (u : ℕ → SPerm T)

open Classical in
/-- What the program does if it gives up after `n` letters. -/
noncomputable def selfStep : ℕ → SPerm T
  | 0 => 1
  | n + 1 => L.fan fun i => if i ∈ P then selfStep n else u i

/-- Some letter of the word is not in `P`. -/
inductive Leaves : T → Prop
  | now {i : ℕ} {t : T} (hi : i ∉ P) : Leaves (L.cons (i, t))
  | later {i : ℕ} {t : T} (hi : i ∈ P) (ht : Leaves t) : Leaves (L.cons (i, t))

variable {P}

theorem selfStep_perm_of_mem {i : ℕ} (hi : i ∈ P) (n : ℕ) (t : T) :
    (L.selfStep P u (n + 1)).perm (L.cons (i, t)) = L.cons (i, (L.selfStep P u n).perm t) := by
  rw [selfStep, fan_perm, if_pos hi]

theorem selfStep_sgn_of_mem {i : ℕ} (hi : i ∈ P) (n : ℕ) (t : T) :
    (L.selfStep P u (n + 1)).sgn (L.cons (i, t)) = (L.selfStep P u n).sgn t := by
  rw [selfStep, fan_sgn, if_pos hi]

theorem selfStep_perm_of_notMem {i : ℕ} (hi : i ∉ P) (n : ℕ) (t : T) :
    (L.selfStep P u (n + 1)).perm (L.cons (i, t)) = L.cons (i, (u i).perm t) := by
  rw [selfStep, fan_perm, if_neg hi]

theorem selfStep_sgn_of_notMem {i : ℕ} (hi : i ∉ P) (n : ℕ) (t : T) :
    (L.selfStep P u (n + 1)).sgn (L.cons (i, t)) = (u i).sgn t := by
  rw [selfStep, fan_sgn, if_neg hi]

/-- A word with all letters in `P` stays as it is. -/
theorem selfStep_of_not_leaves : ∀ (n : ℕ) (t : T), ¬ L.Leaves P t →
    (L.selfStep P u n).perm t = t ∧ (L.selfStep P u n).sgn t = 1
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, t, h => by
    obtain ⟨⟨i, s⟩, rfl⟩ := L.cons.surjective t
    have hi : i ∈ P := by_contra fun hi => h (Leaves.now hi)
    have h1 := selfStep_of_not_leaves n s fun hs => h (Leaves.later hi hs)
    exact ⟨by rw [selfStep_perm_of_mem L u hi, h1.1], by rw [selfStep_sgn_of_mem L u hi, h1.2]⟩

/-- For every word there is a number of letters after which nothing changes any more. -/
theorem exists_stop (t : T) : ∃ N, ∀ n, N ≤ n → (L.selfStep P u n).perm t = (L.selfStep P u N).perm t ∧
    (L.selfStep P u n).sgn t = (L.selfStep P u N).sgn t := by
  by_cases h : L.Leaves P t
  · induction h with
    | @now i s hi =>
      refine ⟨0 + 1, fun n hn => ?_⟩
      cases n with
      | zero => exact absurd hn (by omega)
      | succ n => exact ⟨by rw [selfStep_perm_of_notMem L u hi, selfStep_perm_of_notMem L u hi],
          by rw [selfStep_sgn_of_notMem L u hi, selfStep_sgn_of_notMem L u hi]⟩
    | @later i s hi _ ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + 1, fun n hn => ?_⟩
      cases n with
      | zero => exact absurd hn (by omega)
      | succ n =>
        have h1 := hN n (by omega)
        exact ⟨by rw [selfStep_perm_of_mem L u hi, selfStep_perm_of_mem L u hi, h1.1],
          by rw [selfStep_sgn_of_mem L u hi, selfStep_sgn_of_mem L u hi, h1.2]⟩
  · refine ⟨0, fun n _ => ?_⟩
    have h1 := selfStep_of_not_leaves L u n t h
    have h2 := selfStep_of_not_leaves L u 0 t h
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

variable (P)

/-- A number of letters after which nothing changes any more. -/
noncomputable def stop (t : T) : ℕ := (L.exists_stop (P := P) u t).choose

/-- Where the program sends the word `t`. -/
noncomputable def selfFun (t : T) : T := (L.selfStep P u (L.stop P u t)).perm t

/-- The sign at the word `t`. -/
noncomputable def selfSgn (t : T) : ℤˣ := (L.selfStep P u (L.stop P u t)).sgn t

variable {P}

theorem selfStep_eq {t : T} {n : ℕ} (h : L.stop P u t ≤ n) :
    (L.selfStep P u n).perm t = L.selfFun P u t ∧ (L.selfStep P u n).sgn t = L.selfSgn P u t :=
  (L.exists_stop (P := P) u t).choose_spec n h

variable {u}

theorem selfStep_sq (hu : ∀ i, u i * u i = 1) : ∀ n, L.selfStep P u n * L.selfStep P u n = 1
  | 0 => one_mul 1
  | n + 1 => by
    have ih := selfStep_sq hu n
    rw [selfStep, ← map_mul]
    refine (congrArg L.fan (funext fun i => ?_)).trans (map_one L.fan)
    by_cases hi : i ∈ P
    · simp only [Pi.mul_apply, if_pos hi, ih, Pi.one_apply]
    · simp only [Pi.mul_apply, if_neg hi, hu, Pi.one_apply]

theorem selfFun_selfFun (hu : ∀ i, u i * u i = 1) (t : T) :
    L.selfFun P u (L.selfFun P u t) = t ∧ L.selfSgn P u t * L.selfSgn P u (L.selfFun P u t) = 1 := by
  obtain ⟨n, h1, h2⟩ : ∃ n, L.stop P u t ≤ n ∧ L.stop P u (L.selfFun P u t) ≤ n :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h3 := L.selfStep_eq u h1
  have h4 := L.selfStep_eq u h2
  have h5 := L.selfStep_sq (P := P) hu n
  have h6 : (L.selfStep P u n).perm ((L.selfStep P u n).perm t) = t := congrArg (fun v : SPerm T => v.perm t) h5
  have h7 : (L.selfStep P u n).sgn t * (L.selfStep P u n).sgn ((L.selfStep P u n).perm t) = 1 :=
    congrArg (fun v : SPerm T => v.sgn t) h5
  rw [h3.1] at h6 h7
  rw [h4.1] at h6
  rw [h3.2, h4.2] at h7
  exact ⟨h6, h7⟩

variable (P u)

/-- **The program that runs itself** in the copies in `P`, and `u i` in every other copy `i`. -/
noncomputable def selfRun (hu : ∀ i, u i * u i = 1) : SPerm T :=
  ⟨Function.Involutive.toPerm (L.selfFun P u) fun t => (L.selfFun_selfFun hu t).1, L.selfSgn P u⟩

variable {P u}

theorem selfRun_sq (hu : ∀ i, u i * u i = 1) : L.selfRun P u hu * L.selfRun P u hu = 1 :=
  SPerm.ext (Equiv.ext fun t => (L.selfFun_selfFun hu t).1) (funext fun t => (L.selfFun_selfFun hu t).2)

theorem selfStep_eq_selfRun (hu : ∀ i, u i * u i = 1) {t : T} {n : ℕ} (h : L.stop P u t ≤ n) :
    (L.selfStep P u n).perm t = (L.selfRun P u hu).perm t ∧
      (L.selfStep P u n).sgn t = (L.selfRun P u hu).sgn t := L.selfStep_eq u h

/-- The program runs itself in the copies in `P`, and `u i` in every other copy `i`. -/
theorem selfRun_eq (hu : ∀ i, u i * u i = 1) {φ : ℕ → SPerm T} (h1 : ∀ i, i ∈ P → φ i = L.selfRun P u hu)
    (h2 : ∀ i, i ∉ P → φ i = u i) : L.selfRun P u hu = L.fan φ := by
  have key : ∀ i t, (L.selfRun P u hu).perm (L.cons (i, t)) = (L.fan φ).perm (L.cons (i, t)) ∧
      (L.selfRun P u hu).sgn (L.cons (i, t)) = (L.fan φ).sgn (L.cons (i, t)) := by
    intro i t
    obtain ⟨n, h3, h4⟩ : ∃ n, L.stop P u (L.cons (i, t)) ≤ n + 1 ∧ L.stop P u t ≤ n :=
      ⟨max (L.stop P u (L.cons (i, t))) (L.stop P u t), (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
    have h5 := L.selfStep_eq_selfRun hu h3
    have h6 := L.selfStep_eq_selfRun hu h4
    rw [← h5.1, ← h5.2, fan_perm, fan_sgn]
    by_cases hi : i ∈ P
    · rw [selfStep_perm_of_mem L u hi, selfStep_sgn_of_mem L u hi, h1 i hi, h6.1, h6.2]
      exact ⟨rfl, rfl⟩
    · rw [selfStep_perm_of_notMem L u hi, selfStep_sgn_of_notMem L u hi, h2 i hi]
      exact ⟨rfl, rfl⟩
  exact ext_of_equiv L.cons (fun q => (key q.1 q.2).1) fun q => (key q.1 q.2).2

/-- The program does nothing to a word with all letters in `P`. -/
theorem selfRun_of_not_leaves (hu : ∀ i, u i * u i = 1) {t : T} (h : ¬ L.Leaves P t) :
    (L.selfRun P u hu).perm t = t ∧ (L.selfRun P u hu).sgn t = 1 := by
  have h1 := L.selfStep_eq_selfRun hu (le_refl (L.stop P u t))
  have h2 := L.selfStep_of_not_leaves u (L.stop P u t) t h
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

end GroupApproximation.TwoTapes.Lamps.Letters

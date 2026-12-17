import GroupApproximation.Branch.Branch
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# A quasimorphism on `L` gives one on the group

Let `f : L → ℝ` be a quasimorphism with defect `D`. The theorem `exists_quasimorphism_grp` gives a function `F` on
`grp N` with the same bound `D` for the defect and with `F (diag N l) = f l` for all `l`.

**The cocycle.** `Far J l w w'` says that from place `J` on the letters of `w'` are those of `w` with the second entry
multiplied by `l`. If every element of `L` other than `1` lies in only finitely many of the normal subgroups `N j`, then
`l` is determined by `w` and `w'` (`Fine.unique`). The word `still N` has only letters `(3, 1)`. A word is *quiet* if it
is far out equal to `still N`, up to the multiplication by one element of `L`. For every `g` in `grp N` and every quiet
word `w` there is an `l` with `Far J l w (g w)` for some `J`. It is called `coc g w`, and
`coc (g h) w = coc g (h w) * coc h w`.

**The average.** `Stop N n` is the finite set of all words that are equal to `still N` from place `n` on. `avg f g n` is
the average of `f (coc g w)` over all `w` in `Stop N n`. In `avg f (g h) n` the words `h w` occur in place of `w`. They
have the same beginnings as the words of `Stop N n`, in another order, but other ends. This matters only if the
beginning of length `n` does not determine the cocycle, and the number of these *bad* beginnings is bounded for each
`g`, while `Stop N n` has more than `n` elements. So the error goes to `0`, and `F g` is the limit of `avg f g n` along
an ultrafilter.
-/

set_option autoImplicit false

open Equiv Filter Topology
open scoped Classical

noncomputable section

namespace BranchGroup

variable {L : Type} [Group L] {N : ℕ → Subgroup L}

/-! ### Common beginnings -/

theorem agree_refl (n : ℕ) (x : Path N) : Agree n x x := fun _ _ => rfl

theorem agree_symm {n : ℕ} {x y : Path N} (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm

theorem agree_trans {n : ℕ} {x y z : Path N} (h : Agree n x y) (h' : Agree n y z) : Agree n x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem agree_mono {m n : ℕ} (hmn : m ≤ n) {x y : Path N} (h : Agree n x y) : Agree m x y :=
  fun i hi => h i (lt_of_lt_of_le hi hmn)

/-! ### The cocycle -/

/-- From place `J` on the letters of `w'` are those of `w`, with the second entry multiplied by `l`. -/
def Far (J : ℕ) (l : L) (w w' : Path N) : Prop := ∀ j, J ≤ j → w' j = ((w j).1, l • (w j).2)

theorem Far.mono {J K : ℕ} {l : L} {w w' : Path N} (h : Far J l w w') (hJK : J ≤ K) : Far K l w w' :=
  fun j hj => h j (hJK.trans hj)

theorem Far.trans {J : ℕ} {l l' : L} {w w' w'' : Path N} (h : Far J l w w') (h' : Far J l' w' w'') :
    Far J (l' * l) w w'' := fun j hj => by
  have h1 := h j hj
  have h2 : (w' j).1 = (w j).1 := congrArg Prod.fst h1
  have h3 : (w' j).2 = l • (w j).2 := congrArg Prod.snd h1
  rw [h' j hj, h2, h3, mul_smul]

theorem Far.cons {J : ℕ} {l : L} {x y : Letter (N 0)} {v v' : Path (shift N)} (h : Far J l v v') :
    Far (J + 1) l (BranchGroup.cons x v : Path N) (BranchGroup.cons y v') := fun j hj => by
  cases j with
  | zero => exact absurd hj (Nat.not_succ_le_zero J)
  | succ j => exact h j (Nat.le_of_succ_le_succ hj)

theorem far_refl (w : Path N) : Far 0 1 w w := fun j _ => Prod.ext rfl (one_smul L (w j).2).symm

theorem far_diag (l : L) (w : Path N) : Far 0 l w (diag N l w) := fun _ _ => rfl

theorem far_rt (p : Alt5 × L) (w : Path N) : Far 1 1 w (rt N p w) := by
  obtain ⟨x, v, rfl⟩ := exists_cons w
  rw [rt_apply, root_cons]
  exact (far_refl v).cons

variable (N) in
/-- The subgroups are normal, and every element other than `1` lies in only finitely many of them. -/
structure Fine : Prop where
  /-- The subgroups are normal. -/
  normal : ∀ j, (N j).Normal
  /-- Every element other than `1` lies in only finitely many of them. -/
  separated : ∀ g : L, g ≠ 1 → ∃ n₀, ∀ n, n₀ ≤ n → g ∉ N n

theorem Fine.unique (hN : Fine N) {J K : ℕ} {l l' : L} {w w' : Path N} (h : Far J l w w') (h' : Far K l' w w') :
    l = l' := by
  by_contra hne
  have h1 : l⁻¹ * l' ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  obtain ⟨n₀, hn₀⟩ := hN.separated _ h1
  obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, n₀ ≤ j ∧ J ≤ j ∧ K ≤ j := ⟨n₀ + J + K, by omega, by omega, by omega⟩
  have h2 : l • (w j).2 = l' • (w j).2 := congrArg Prod.snd ((h j hj2).symm.trans (h' j hj3))
  obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (w j).2
  rw [← hc] at h2
  have h6 : ((l * c : L) : L ⧸ N j) = ((l' * c : L) : L ⧸ N j) := h2
  have h3 : (l * c)⁻¹ * (l' * c) ∈ N j := QuotientGroup.eq.1 h6
  have h4 := (hN.normal j).conj_mem _ h3 c
  have h5 : c * ((l * c)⁻¹ * (l' * c)) * c⁻¹ = l⁻¹ * l' := by group
  rw [h5] at h4
  exact hn₀ j hj1 h4

/-- The element of `L` by which `g` multiplies the second entries of the letters of `w` far out, or `1` if there is
none. -/
def coc (g : Perm (Path N)) (w : Path N) : L := if h : ∃ l, ∃ J, Far J l w (g w) then h.choose else 1

theorem Fine.coc_eq (hN : Fine N) {g : Perm (Path N)} {w : Path N} {J : ℕ} {l : L} (h : Far J l w (g w)) :
    coc g w = l := by
  have h1 : ∃ l, ∃ J, Far J l w (g w) := ⟨l, J, h⟩
  rw [coc, dif_pos h1]
  obtain ⟨K, hK⟩ := h1.choose_spec
  exact hN.unique hK h

/-! ### Quiet words -/

variable (N) in
/-- The word with all letters `(3, 1)`. -/
def still : Path N := fun j => (3, unit (N j))

/-- The words that are far out equal to `still N`, up to the multiplication by one element of `L`. -/
def Quiet (w : Path N) : Prop := ∃ (J : ℕ) (l : L), Far J l (still N) w

theorem Quiet.far {w w' : Path N} (hw : Quiet w) {J : ℕ} {l : L} (h : Far J l w w') : Quiet w' := by
  obtain ⟨K, k, hk⟩ := hw
  exact ⟨K + J, l * k, (hk.mono (Nat.le_add_right K J)).trans (h.mono (Nat.le_add_left J K))⟩

variable (N) in
/-- The words that are equal to `still N` from place `n` on. -/
abbrev Stop (n : ℕ) : Type := {w : Path N // ∀ j, n ≤ j → w j = still N j}

theorem Stop.quiet {n : ℕ} (w : Stop N n) : Quiet w.1 :=
  ⟨n, 1, fun j hj => (w.2 j hj).trans (Prod.ext rfl (one_smul L (still N j).2).symm)⟩

theorem Stop.eq_of_agree {n : ℕ} {w w' : Stop N n} (h : Agree n w.1 w'.1) : w = w' :=
  Subtype.ext (funext fun j => by
    rcases lt_or_ge j n with hj | hj
    · exact h j hj
    · exact (w.2 j hj).trans (w'.2 j hj).symm)

instance finite_stop [∀ j, (N j).FiniteIndex] (n : ℕ) : Finite (Stop N n) :=
  Finite.of_injective (fun (w : Stop N n) (i : Fin n) => (w.1 i : Letter (N i))) fun _ _ h =>
    Stop.eq_of_agree fun i hi => congrFun h ⟨i, hi⟩

instance fintypeStop [∀ j, (N j).FiniteIndex] (n : ℕ) : Fintype (Stop N n) := Fintype.ofFinite _

/-- The first `n` letters of `w`, and then letters `(3, 1)`. -/
def stopAt (n : ℕ) (w : Path N) : Stop N n :=
  ⟨fun j => if j < n then w j else still N j, fun _ hj => if_neg (not_lt.2 hj)⟩

theorem agree_stopAt (n : ℕ) (w : Path N) : Agree n w (stopAt n w).1 := fun _ hi => (if_pos hi).symm

variable (N) in
/-- `i` letters `(4, 1)`, and then letters `(3, 1)`. -/
def step (n : ℕ) (i : Fin (n + 1)) : Stop N n :=
  ⟨fun j => if j < i.1 then (4, unit (N j)) else still N j, fun _ hj =>
    if_neg (not_lt.2 ((Nat.le_of_lt_succ i.2).trans hj))⟩

theorem step_ne {n : ℕ} {i i' : Fin (n + 1)} (hlt : i.1 < i'.1) : step N n i ≠ step N n i' := by
  intro h
  have h1 : (if i.1 < i.1 then (4, unit (N i.1)) else still N i.1 : Letter (N i.1)) =
      if i.1 < i'.1 then (4, unit (N i.1)) else still N i.1 := congrFun (congrArg Subtype.val h) i.1
  rw [if_neg (lt_irrefl _), if_pos hlt] at h1
  have h2 : (3 : Fin 5) = 4 := congrArg Prod.fst h1
  exact absurd h2 (by decide)

theorem succ_le_card [∀ j, (N j).FiniteIndex] (n : ℕ) : n + 1 ≤ Fintype.card (Stop N n) := by
  have h : Function.Injective (step N n) := fun i i' h => Fin.ext (by
    rcases lt_trichotomy i.1 i'.1 with h1 | h1 | h1
    · exact absurd h (step_ne h1)
    · exact h1
    · exact absurd h.symm (step_ne h1))
  have h1 := Fintype.card_le_of_injective _ h
  rwa [Fintype.card_fin] at h1

/-! ### Bad beginnings -/

/-- The first `n` letters of `w` determine by which element `g` multiplies the second entries far out. -/
def Good (g : Perm (Path N)) (n : ℕ) (w : Path N) : Prop := ∃ l, ∀ w', Agree n w w' → Far (n + 1) l w' (g w')

/-- The permutation of the beginnings of length `n`. -/
def move (h : Perm (Path N)) (n : ℕ) (w : Stop N n) : Stop N n := stopAt n (h w.1)

theorem move_injective {h : Perm (Path N)} (hh : h ∈ grp N) (n : ℕ) : Function.Injective (move h n) := by
  intro w w' he
  have h1 : Agree n (h w.1) (h w'.1) := by
    refine agree_trans (agree_stopAt n (h w.1)) (agree_trans ?_ (agree_symm (agree_stopAt n (h w'.1))))
    have h2 : stopAt n (h w.1) = stopAt n (h w'.1) := he
    rw [h2]
    exact agree_refl n _
  have h3 := grp_agree n N ((grp N).inv_mem hh) _ _ h1
  have h4 : ∀ v : Path N, h⁻¹ (h v) = v := fun v => h.symm_apply_apply v
  rw [h4, h4] at h3
  exact Stop.eq_of_agree h3

theorem good_mul {g h : Perm (Path N)} (hh : h ∈ grp N) {n : ℕ} {w : Stop N n} (h1 : Good h n w.1)
    (h2 : Good g n (move h n w).1) : Good (g * h) n w.1 := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨l', hl'⟩ := h2
  refine ⟨l' * l, fun w' hw' => (hl w' hw').trans (hl' (h w') ?_)⟩
  exact agree_trans (agree_symm (agree_stopAt n (h w.1))) (grp_agree n N hh _ _ hw')

theorem far_place (p : Alt5 × L) {x : Letter (N 0)} (hx : x ≠ (0, unit (N 0))) :
    ∃ l, (l = 1 ∨ l = p.2) ∧ ∀ v, Far 1 l v (place N (sections N p) x v) := by
  by_cases h : x.2 = unit (N 0)
  · have e : place N (sections N p) x =
        pick x.1 (mark (shift N) p) (rt (shift N) p) (diag (shift N) p.2) 1 := place_unit N _ h
    rcases pick_cases x.1 with h1 | h1 | h1 | h1
    · exact (hx (Prod.ext h1 h)).elim
    · refine ⟨1, Or.inl rfl, fun v => ?_⟩
      rw [e, h1, pick_one]
      exact far_rt p v
    · refine ⟨p.2, Or.inr rfl, fun v => ?_⟩
      rw [e, h1, pick_two]
      exact (far_diag p.2 v).mono (Nat.zero_le 1)
    · refine ⟨1, Or.inl rfl, fun v => ?_⟩
      rw [e, pick_else h1, Perm.one_apply]
      exact (far_refl v).mono (Nat.zero_le 1)
  · refine ⟨1, Or.inl rfl, fun v => ?_⟩
    rw [place_ne N _ h, Perm.one_apply]
    exact (far_refl v).mono (Nat.zero_le 1)

theorem far_mark_first (p : Alt5 × L) (j : ℕ) {x : Letter (N 0)} (hx : x ≠ (0, unit (N 0))) (v : Path (shift N)) :
    ∃ l, (l = 1 ∨ l = p.2) ∧ ∀ w' : Path N, Agree (j + 1) (cons x v) w' → Far (j + 2) l w' (mark N p w') := by
  obtain ⟨l, hl, h⟩ := far_place p hx
  refine ⟨l, hl, fun w' hw' => ?_⟩
  obtain ⟨y, u, rfl⟩ := exists_cons w'
  have hxy : x = y := (agree_cons.1 hw').1
  rw [mark_cons, ← hxy]
  exact (h u).cons.mono (Nat.le_add_left 2 j)

/-- As soon as a letter is not `(0, 1)`, the cocycle of `mark N p` is determined. -/
theorem far_mark (p : Alt5 × L) (j : ℕ) : ∀ (N : ℕ → Subgroup L) (w : Path N), w j ≠ (0, unit (N j)) →
    ∃ l, (l = 1 ∨ l = p.2) ∧ ∀ w', Agree (j + 1) w w' → Far (j + 2) l w' (mark N p w') := by
  induction j with
  | zero =>
    intro N w hw
    obtain ⟨x, v, rfl⟩ := exists_cons w
    exact far_mark_first p 0 (x := x) hw v
  | succ j ih =>
    intro N w hw
    obtain ⟨x, v, rfl⟩ := exists_cons w
    by_cases hx : x = (0, unit (N 0))
    · obtain ⟨l, hl, h⟩ := ih (shift N) v hw
      refine ⟨l, hl, fun w' hw' => ?_⟩
      obtain ⟨y, u, rfl⟩ := exists_cons w'
      obtain ⟨hxy, h2⟩ := agree_cons.1 hw'
      have h3 : place N (sections N p) y = mark (shift N) p := by
        rw [← hxy, hx]
        exact (place_unit N _ (x := (0, unit (N 0))) rfl).trans (pick_zero _ _ _ _)
      rw [mark_cons, h3]
      exact (h u h2).cons
    · exact far_mark_first p (j + 1) hx v

section Bad

variable [∀ j, (N j).FiniteIndex]

/-- The words in `Stop N n` for which the first `n` letters do not determine this. -/
def bad (g : Perm (Path N)) (n : ℕ) : Finset (Stop N n) := Finset.univ.filter fun w : Stop N n => ¬ Good g n w.1

theorem mem_bad {g : Perm (Path N)} {n : ℕ} {w : Stop N n} : w ∈ bad g n ↔ ¬ Good g n w.1 := by
  rw [bad, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

theorem card_moved_le {g h : Perm (Path N)} (hh : h ∈ grp N) (n : ℕ) :
    (Finset.univ.filter fun w : Stop N n => move h n w ∈ bad g n).card ≤ (bad g n).card :=
  Finset.card_le_card_of_injOn (move h n)
    (fun _ hw => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2)
    fun _ _ _ _ he => move_injective hh n he

theorem card_bad_mul_le {g h : Perm (Path N)} (hh : h ∈ grp N) (n : ℕ) :
    (bad (g * h) n).card ≤ (bad h n).card + (bad g n).card := by
  have h1 : bad (g * h) n ⊆ bad h n ∪ Finset.univ.filter fun w : Stop N n => move h n w ∈ bad g n := by
    intro w hw
    rw [Finset.mem_union]
    by_contra hcon
    obtain ⟨h2, h3⟩ := not_or.1 hcon
    have h4 : Good h n w.1 := by_contra fun h' => h2 (mem_bad.2 h')
    have h5 : Good g n (move h n w).1 := by_contra fun h' =>
      h3 (Finset.mem_filter.2 ⟨Finset.mem_univ w, mem_bad.2 h'⟩)
    exact mem_bad.1 hw (good_mul hh h4 h5)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_moved_le hh n) _))

theorem card_bad_le_one {g : Perm (Path N)} {n : ℕ}
    (h : ∀ w w' : Stop N n, ¬ Good g n w.1 → ¬ Good g n w'.1 → w = w') : (bad g n).card ≤ 1 :=
  Finset.card_le_one.2 fun w hw w' hw' => h w w' (mem_bad.1 hw) (mem_bad.1 hw')

/-! ### Tame permutations -/

/-- What we need to know about the elements of the group: the cocycle exists for all quiet words, `f` is bounded on its
values, and the number of bad beginnings is bounded. -/
structure Tame (f : L → ℝ) (g : Perm (Path N)) : Prop where
  /-- The cocycle exists for all quiet words. -/
  far : ∀ w, Quiet w → ∃ J l, Far J l w (g w)
  /-- `f` is bounded on the values of the cocycle. -/
  bounded : ∃ M : ℝ, ∀ w, Quiet w → ∀ J l, Far J l w (g w) → |f l| ≤ M
  /-- The number of bad beginnings is bounded. -/
  few : ∃ C : ℕ, ∀ n, (bad g n).card ≤ C

theorem Fine.tame_of_far (hN : Fine N) (f : L → ℝ) {g : Perm (Path N)} {l : L} (h : ∀ w, Far 1 l w (g w)) :
    Tame f g where
  far := fun w _ => ⟨1, l, h w⟩
  bounded := ⟨|f l|, fun w _ _ _ hl' => (congrArg (fun k => |f k|) (hN.unique hl' (h w))).le⟩
  few := ⟨1, fun n => card_bad_le_one fun _ _ hw _ =>
    (hw ⟨l, fun w' _ => (h w').mono (Nat.le_add_left 1 n)⟩).elim⟩

theorem Fine.tame_rt (hN : Fine N) (f : L → ℝ) (p : Alt5 × L) : Tame f (rt N p) := hN.tame_of_far f (far_rt p)

theorem Fine.tame_diag (hN : Fine N) (f : L → ℝ) (l : L) : Tame f (diag N l) :=
  hN.tame_of_far f fun w => (far_diag l w).mono (Nat.zero_le 1)

theorem Fine.tame_mark (hN : Fine N) (f : L → ℝ) (p : Alt5 × L) : Tame f (mark N p) := by
  have h1 : ∀ w : Path N, Quiet w → ∃ J l, (l = 1 ∨ l = p.2) ∧ Far J l w (mark N p w) := by
    rintro w ⟨J, k, hk⟩
    have h2 : w J ≠ (0, unit (N J)) := fun h => by
      have h3 := hk J le_rfl
      rw [h] at h3
      have h4 : (0 : Fin 5) = 3 := congrArg Prod.fst h3
      exact absurd h4 (by decide)
    obtain ⟨l, hl, h⟩ := far_mark p J N w h2
    exact ⟨J + 2, l, hl, h w (agree_refl _ w)⟩
  have h2 : ∀ (n : ℕ) (w : Stop N n), ¬ Good (mark N p) n w.1 → ∀ i, i < n → w.1 i = (0, unit (N i)) := by
    intro n w hw i hi
    by_contra hne
    obtain ⟨l, _, h⟩ := far_mark p i N w.1 hne
    exact hw ⟨l, fun w' hw' => (h w' (agree_mono hi hw')).mono (Nat.succ_le_succ hi)⟩
  refine ⟨fun w hw => ?_, ⟨|f 1| + |f p.2|, fun w hw J l hl => ?_⟩, ⟨1, fun n => card_bad_le_one fun w w' hw hw' => ?_⟩⟩
  · obtain ⟨J, l, _, h⟩ := h1 w hw
    exact ⟨J, l, h⟩
  · obtain ⟨K, k, hk, h⟩ := h1 w hw
    rw [hN.unique hl h]
    rcases hk with hk | hk
    · rw [hk]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [hk]
      exact le_add_of_nonneg_left (abs_nonneg _)
  · exact Stop.eq_of_agree fun i hi => (h2 n w hw i hi).trans (h2 n w' hw' i hi).symm

theorem Fine.tame_mul (hN : Fine N) {f : L → ℝ} {D : ℝ} (hf : ∀ x y, |f (x * y) - f x - f y| ≤ D)
    {g h : Perm (Path N)} (hh : h ∈ grp N) (tg : Tame f g) (th : Tame f h) : Tame f (g * h) := by
  have key : ∀ w, Quiet w → ∃ J l J' l' K, Far J l w (h w) ∧ Quiet (h w) ∧ Far J' l' (h w) (g (h w)) ∧
      Far K (l' * l) w ((g * h) w) := by
    intro w hw
    obtain ⟨J, l, h1⟩ := th.far w hw
    obtain ⟨J', l', h2⟩ := tg.far (h w) (hw.far h1)
    exact ⟨J, l, J', l', J + J', h1, hw.far h1, h2,
      (h1.mono (Nat.le_add_right J J')).trans (h2.mono (Nat.le_add_left J' J))⟩
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · obtain ⟨_, l, _, l', K, _, _, _, h1⟩ := key w hw
    exact ⟨K, l' * l, h1⟩
  · obtain ⟨M, hM⟩ := tg.bounded
    obtain ⟨M', hM'⟩ := th.bounded
    refine ⟨M + M' + D, fun w hw J₀ l₀ h₀ => ?_⟩
    obtain ⟨J, l, J', l', K, h1, h2, h3, h4⟩ := key w hw
    rw [hN.unique h₀ h4]
    have a1 := abs_le.1 (hf l' l)
    have a2 := abs_le.1 (hM _ h2 J' l' h3)
    have a3 := abs_le.1 (hM' w hw J l h1)
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [a1.1, a2.1, a3.1]
    · linarith [a1.2, a2.2, a3.2]
  · obtain ⟨C, hC⟩ := tg.few
    obtain ⟨C', hC'⟩ := th.few
    exact ⟨C' + C, fun n => (card_bad_mul_le hh n).trans (Nat.add_le_add (hC' n) (hC n))⟩

/-- The tame elements of the group whose inverse is tame. -/
def Fine.tameGroup (hN : Fine N) {f : L → ℝ} {D : ℝ} (hf : ∀ x y, |f (x * y) - f x - f y| ≤ D) :
    Subgroup (Perm (Path N)) where
  carrier := {g | g ∈ grp N ∧ Tame f g ∧ Tame f g⁻¹}
  one_mem' := by
    have h := hN.tame_rt f 1
    rw [map_one] at h
    refine ⟨(grp N).one_mem, h, ?_⟩
    rw [inv_one]
    exact h
  mul_mem' := by
    rintro g h ⟨hg, tg, tg'⟩ ⟨hh, th, th'⟩
    refine ⟨(grp N).mul_mem hg hh, hN.tame_mul hf hh tg th, ?_⟩
    rw [mul_inv_rev]
    exact hN.tame_mul hf ((grp N).inv_mem hg) th' tg'
  inv_mem' := by
    rintro g ⟨hg, tg, tg'⟩
    refine ⟨(grp N).inv_mem hg, tg', ?_⟩
    rw [inv_inv]
    exact tg

theorem Fine.tame (hN : Fine N) {f : L → ℝ} {D : ℝ} (hf : ∀ x y, |f (x * y) - f x - f y| ≤ D) {g : Perm (Path N)}
    (hg : g ∈ grp N) : Tame f g := by
  have h : grp N ≤ hN.tameGroup hf := by
    refine grp_le (fun p => ⟨rt_mem N p, hN.tame_rt f p, ?_⟩) (fun p => ⟨mark_mem N p, hN.tame_mark f p, ?_⟩)
      fun l => ⟨diag_mem N l, hN.tame_diag f l, ?_⟩
    · rw [← map_inv]
      exact hN.tame_rt f p⁻¹
    · rw [← map_inv]
      exact hN.tame_mark f p⁻¹
    · rw [← map_inv]
      exact hN.tame_diag f l⁻¹
  exact (h hg).2.1

/-! ### Averages -/

/-- The sum of `f (coc g w)` over all `w` in `Stop N n`. -/
def sumAt (f : L → ℝ) (g : Perm (Path N)) (n : ℕ) : ℝ := ∑ w : Stop N n, f (coc g w.1)

/-- The average of `f (coc g w)` over all `w` in `Stop N n`. -/
def avg (f : L → ℝ) (g : Perm (Path N)) (n : ℕ) : ℝ := sumAt f g n / (Fintype.card (Stop N n) : ℝ)

theorem cast_card_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (Stop N n) : ℝ) :=
  Nat.cast_pos.2 (lt_of_lt_of_le n.succ_pos (succ_le_card n))

theorem Fine.abs_avg_le (hN : Fine N) {f : L → ℝ} {g : Perm (Path N)} (tg : Tame f g) :
    ∃ M : ℝ, ∀ n, |avg f g n| ≤ M := by
  obtain ⟨M, hM⟩ := tg.bounded
  refine ⟨M, fun n => ?_⟩
  have h1 : ∀ w : Stop N n, |f (coc g w.1)| ≤ M := fun w => by
    obtain ⟨J, l, h⟩ := tg.far w.1 w.quiet
    rw [hN.coc_eq h]
    exact hM w.1 w.quiet J l h
  have h2 : |sumAt f g n| ≤ M * (Fintype.card (Stop N n) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => h1 w).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [avg, abs_div, abs_of_pos (cast_card_pos (N := N) n), div_le_iff₀ (cast_card_pos (N := N) n)]
  exact h2

theorem Fine.sumAt_mul (hN : Fine N) {f : L → ℝ} {D : ℝ} (hf : ∀ x y, |f (x * y) - f x - f y| ≤ D)
    {g h : Perm (Path N)} (hh : h ∈ grp N) (tg : Tame f g) (th : Tame f h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, |sumAt f (g * h) n - sumAt f g n - sumAt f h n| ≤
      D * (Fintype.card (Stop N n) : ℝ) + K := by
  obtain ⟨M, hM⟩ := tg.bounded
  obtain ⟨C, hC⟩ := tg.few
  have hM0 : M ≤ |M| := le_abs_self M
  refine ⟨2 * |M| * C, by positivity, fun n => ?_⟩
  have h1 : sumAt f g n = ∑ w : Stop N n, f (coc g (move h n w).1) :=
    (Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 (move_injective hh n))
      fun w : Stop N n => f (coc g w.1)).symm
  have h2 : ∀ w : Stop N n, |f (coc (g * h) w.1) - f (coc g (move h n w).1) - f (coc h w.1)| ≤
      D + 2 * |M| * (if move h n w ∈ bad g n then 1 else 0) := by
    intro w
    obtain ⟨J, l, e1⟩ := th.far w.1 w.quiet
    have hq := w.quiet.far e1
    obtain ⟨J', l', e2⟩ := tg.far (h w.1) hq
    have e3 : Far (J + J') (l' * l) w.1 ((g * h) w.1) :=
      (e1.mono (Nat.le_add_right J J')).trans (e2.mono (Nat.le_add_left J' J))
    obtain ⟨J₂, k, e4⟩ := tg.far (move h n w).1 (move h n w).quiet
    rw [hN.coc_eq e1, hN.coc_eq e3, hN.coc_eq e4]
    have a1 := abs_le.1 (hf l' l)
    by_cases hb : move h n w ∈ bad g n
    · rw [if_pos hb]
      have a2 := abs_le.1 (hM _ hq J' l' e2)
      have a3 := abs_le.1 (hM _ (move h n w).quiet J₂ k e4)
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [a1.1, a2.1, a3.2]
      · linarith [a1.2, a2.2, a3.1]
    · have h3 : Good g n (move h n w).1 := by_contra fun h' => hb (mem_bad.2 h')
      obtain ⟨m, hm⟩ := h3
      have h4 : k = m := hN.unique e4 (hm _ (agree_refl n _))
      have h5 : l' = m := hN.unique e2 (hm _ (agree_symm (agree_stopAt n (h w.1))))
      rw [if_neg hb, h4, ← h5, mul_zero, add_zero]
      exact hf l' l
  have h3 : ((Finset.univ.filter fun w : Stop N n => move h n w ∈ bad g n).card : ℝ) ≤ C :=
    Nat.cast_le.2 ((card_moved_le hh n).trans (hC n))
  calc |sumAt f (g * h) n - sumAt f g n - sumAt f h n|
      = |∑ w : Stop N n, (f (coc (g * h) w.1) - f (coc g (move h n w).1) - f (coc h w.1))| := by
        rw [h1, sumAt, sumAt, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    _ ≤ ∑ w : Stop N n, |f (coc (g * h) w.1) - f (coc g (move h n w).1) - f (coc h w.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Stop N n, (D + 2 * |M| * (if move h n w ∈ bad g n then 1 else 0)) :=
        Finset.sum_le_sum fun w _ => h2 w
    _ = D * (Fintype.card (Stop N n) : ℝ) +
          2 * |M| * ((Finset.univ.filter fun w : Stop N n => move h n w ∈ bad g n).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, Finset.card_univ,
          nsmul_eq_mul]
        ring
    _ ≤ D * (Fintype.card (Stop N n) : ℝ) + 2 * |M| * C :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **A quasimorphism on `L` gives a quasimorphism on the group with the same values on the diagonal copy of `L`.** -/
theorem Fine.exists_quasimorphism_grp (hN : Fine N) {f : L → ℝ} {D : ℝ} (hf : ∀ x y, |f (x * y) - f x - f y| ≤ D) :
    ∃ F : grp N → ℝ, (∀ g h, |F (g * h) - F g - F h| ≤ D) ∧ ∀ l, F ⟨diag N l, diag_mem N l⟩ = f l := by
  have hlim : ∀ g : grp N, ∃ x : ℝ, Tendsto (fun n => avg f g.1 n) (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
    intro g
    obtain ⟨M, hM⟩ := hN.abs_avg_le (hN.tame hf g.2)
    have h1 : (Ultrafilter.map (fun n => avg f g.1 n) (hyperfilter ℕ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      refine Filter.mem_map.2 (Filter.univ_mem' fun n => ?_)
      show avg f g.1 n ∈ Set.Icc (-M) M
      exact Set.mem_Icc.2 (abs_le.1 (hM n))
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
    rw [Ultrafilter.coe_map] at hx
    exact ⟨x, hx⟩
  choose F hF using hlim
  refine ⟨F, fun g h => ?_, fun l => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := hN.sumAt_mul hf h.2 (hN.tame hf g.2) (hN.tame hf h.2)
    have h1 := (((hF (g * h)).sub (hF g)).sub (hF h)).abs
    have h2 : Tendsto (fun n : ℕ => D + K * (1 / ((n : ℝ) + 1))) (hyperfilter ℕ : Filter ℕ) (𝓝 (D + K * 0)) :=
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left
        Nat.hyperfilter_le_atTop).const_mul K).const_add D
    rw [mul_zero, add_zero] at h2
    refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
    show |avg f (g.1 * h.1) n - avg f g.1 n - avg f h.1 n| ≤ D + K * (1 / ((n : ℝ) + 1))
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card (Stop N n) : ℝ) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      exact cast_card_pos n
    have hc1 : (n : ℝ) + 1 ≤ c := by
      rw [hc]
      exact_mod_cast succ_le_card (N := N) n
    have h3 := hK n
    rw [avg, avg, avg, ← hc, ← sub_div, ← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    rw [← hc] at h3
    have h4 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h5 : K ≤ K * (c / ((n : ℝ) + 1)) := le_mul_of_one_le_right hK0 ((one_le_div h4).2 hc1)
    calc |sumAt f (g.1 * h.1) n - sumAt f g.1 n - sumAt f h.1 n| ≤ D * c + K := h3
      _ ≤ D * c + K * (c / ((n : ℝ) + 1)) := add_le_add (le_refl _) h5
      _ = (D + K * (1 / ((n : ℝ) + 1))) * c := by ring
  · refine tendsto_nhds_unique (hF ⟨diag N l, diag_mem N l⟩) (tendsto_const_nhds.congr fun n => ?_)
    show f l = avg f (diag N l) n
    have h1 : sumAt f (diag N l) n = (Fintype.card (Stop N n) : ℝ) * f l := by
      have h2 : ∀ w : Stop N n, f (coc (diag N l) w.1) = f l := fun w => by rw [hN.coc_eq (far_diag l w.1)]
      rw [sumAt, Finset.sum_congr rfl fun w _ => h2 w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [avg, h1, mul_div_cancel_left₀ _ (ne_of_gt (cast_card_pos (N := N) n))]

end Bad

end BranchGroup

end

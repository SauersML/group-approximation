/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.RandomPath

/-!
# The path comparison

If every path from `o` to `A` misses `T` with probability at most `c ^ 3`, then
`P(o ↔ A, o ↮ T) ≤ c * P(o ↔ A)`. After Yu Feng, arXiv:2612.24674, Theorem 1.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (ends : E → V × V)

/-- The two vertices are consecutive in the list. -/
def Consec (l : List V) (a b : V) : Prop := [a, b] <:+: l ∨ [b, a] <:+: l

noncomputable def pathEdges (l : List V) : Finset E :=
  univ.filter fun e => Consec l (ends e).1 (ends e).2

/-- Close the edges in `s`. -/
def closeOn (s : Finset E) (ω : E → Bool) : E → Bool :=
  fun e => if e ∈ s then false else ω e

noncomputable def zeroOn (s : Finset E) (p : E → ℝ) : E → ℝ :=
  fun e => if e ∈ s then 0 else p e

noncomputable def nbrs (x : V) : Finset V := univ.filter fun y => y ≠ x ∧ SAdj ends x y

variable {ends} {ω : E → Bool} {A T : Set V} {U : Finset V} {x y : V}

theorem consec_comm {l : List V} {a b : V} : Consec l a b ↔ Consec l b a := Or.comm

theorem consec_mem {l : List V} {a b : V} (h : Consec l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with h | h <;> have := h.subset <;> simp only [List.cons_subset,
    List.nil_subset, and_true] at this
  · exact this
  · exact this.symm

theorem adj_close {l : List V} {a b : V} :
    Adj ends (closeOn (pathEdges ends l) ω) a b ↔ Adj ends ω a b ∧ ¬ Consec l a b := by
  have iff : ∀ e, (ends e = (a, b) ∨ ends e = (b, a)) →
      (e ∈ pathEdges ends l ↔ Consec l a b) := by
    intro e h
    rw [pathEdges, mem_filter]
    rcases h with h | h <;> rw [h]
    · exact and_iff_right (mem_univ _)
    · exact (and_iff_right (mem_univ _)).trans consec_comm
  constructor
  · rintro ⟨e, he, h⟩
    unfold closeOn at he
    split_ifs at he with hc
    exact ⟨⟨e, he, h⟩, fun c => hc ((iff e h).2 c)⟩
  · rintro ⟨⟨e, he, h⟩, hc⟩
    refine ⟨e, ?_, h⟩
    unfold closeOn
    rw [if_neg (fun c => hc ((iff e h).1 c)), he]

/-- A way from `x` to `Z` can be taken to leave `x` once and avoid the dead
ends in `U`. -/
theorem leave {U : Finset V} {x z : V} {Z : Set V}
    (dead : ∀ u ∈ U, ∀ c c', c ≠ u → c' ≠ u → Adj ends ω u c → Adj ends ω u c' → c = c')
    (h : Conn ends ω x z) (hz : z ∈ Z) (hxZ : x ∉ Z) (hxU : x ∉ U)
    (hUZ : ∀ u ∈ U, u ∉ Z) :
    ∃ y, y ≠ x ∧ y ∉ U ∧ Adj ends ω x y ∧
      ∃ z' ∈ Z, Conn ends (avoid ends (insert x U) ω) y z' := by
  by_contra hno
  let C : V → Prop := fun b => b ∉ insert x U ∧
    ∃ y, y ≠ x ∧ y ∉ U ∧ Adj ends ω x y ∧ Conn ends (avoid ends (insert x U) ω) y b
  let W : V → Prop := fun b => b = x ∨ C b ∨
    (b ∈ U ∧ ∀ d, Adj ends ω b d → d = b ∨ d = x ∨ C d)
  have closed : ∀ b c, Adj ends ω b c → W b → W c := by
    intro b c hbc hb
    by_cases hcb : c = b
    · rwa [hcb]
    rcases hb with rfl | hb | ⟨_, hb⟩
    · by_cases hcU : c ∈ U
      · refine Or.inr (Or.inr ⟨hcU, fun d hd => ?_⟩)
        by_cases hdc : d = c
        · exact Or.inl hdc
        · exact Or.inr (Or.inl
            (dead c hcU d b hdc (Ne.symm hcb) hd hbc.symm))
      · refine Or.inr (Or.inl ⟨?_, c, hcb, hcU, hbc, .refl _ _ _⟩)
        rw [mem_insert, not_or]
        exact ⟨hcb, hcU⟩
    · obtain ⟨hbU, y, hyx, hyU, hxy, hyb⟩ := hb
      by_cases hcx : c = x
      · exact Or.inl hcx
      have hbU' := hbU
      rw [mem_insert, not_or] at hbU'
      by_cases hcU : c ∈ U
      · refine Or.inr (Or.inr ⟨hcU, fun d hd => ?_⟩)
        by_cases hdc : d = c
        · exact Or.inl hdc
        have : d = b := dead c hcU d b hdc (Ne.symm hcb) hd hbc.symm
        exact Or.inr (Or.inr (this ▸ ⟨hbU, y, hyx, hyU, hxy, hyb⟩))
      · have hci : c ∉ insert x U := by
          rw [mem_insert, not_or]
          exact ⟨hcx, hcU⟩
        exact Or.inr (Or.inl ⟨hci, y, hyx, hyU, hxy,
          hyb.tail (adj_avoid.2 ⟨hbc, hbU, hci⟩)⟩)
    · rcases hb c hbc with h | h | h
      · exact (hcb h).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hW : W z := conn_closed closed h (Or.inl rfl)
  rcases hW with rfl | ⟨_, y, hyx, hyU, hxy, hyz⟩ | ⟨hzU, _⟩
  · exact hxZ hz
  · exact hno ⟨y, hyx, hyU, hxy, z, hz, hyz⟩
  · exact hUZ z hzU hz

theorem infix_pair_split {pre suf : List V} {x z : V} (h : (pre ++ x :: suf).Nodup)
    (hc : Consec (pre ++ x :: suf) x z) :
    suf.head? = some z ∨ pre.getLast? = some z := by
  have key : ∀ a b : V, [a, b] <:+: pre ++ x :: suf →
      (a = x → suf.head? = some b) ∧ (b = x → pre.getLast? = some a) := by
    rintro a b ⟨s, t, e⟩
    have e' : s ++ a :: b :: t = pre ++ x :: suf := by simpa using e
    have hn : (s ++ a :: b :: t).Nodup := e' ▸ h
    constructor
    · rintro rfl
      have hx : a ∉ s := fun m => by
        rw [List.nodup_middle, List.nodup_cons] at hn
        exact hn.1 (List.mem_append_left _ m)
      have hx' : a ∉ pre := fun m => by
        rw [List.nodup_middle, List.nodup_cons] at h
        exact h.1 (List.mem_append_left _ m)
      obtain ⟨-, hs⟩ : s = pre ∧ b :: t = suf := by
        rcases List.append_eq_append_iff.1 e' with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
        · cases c with
          | nil => simp only [List.nil_append, List.cons.injEq] at h2
                   exact ⟨by simpa using h1.symm, h2.2⟩
          | cons d c =>
            simp only [List.cons_append, List.cons.injEq] at h2
            exact (hx' (by rw [h1, h2.1]; simp)).elim
        · cases c with
          | nil => simp only [List.nil_append, List.cons.injEq] at h2
                   exact ⟨by simpa using h1, h2.2.symm⟩
          | cons d c =>
            simp only [List.cons_append, List.cons.injEq] at h2
            exact (hx (by rw [h1, h2.1]; simp)).elim
      rw [← hs]
      rfl
    · rintro rfl
      have e'' : (s ++ [a]) ++ b :: t = pre ++ b :: suf := by simpa using e'
      have hn' : ((s ++ [a]) ++ b :: t).Nodup := e'' ▸ h
      have hx : b ∉ s ++ [a] := fun m => by
        rw [List.nodup_middle, List.nodup_cons] at hn'
        exact hn'.1 (List.mem_append_left _ m)
      have hx' : b ∉ pre := fun m => by
        rw [List.nodup_middle, List.nodup_cons] at h
        exact h.1 (List.mem_append_left _ m)
      have hs : s ++ [a] = pre := by
        rcases List.append_eq_append_iff.1 e'' with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
        · cases c with
          | nil => simpa using h1.symm
          | cons d c =>
            simp only [List.cons_append, List.cons.injEq] at h2
            exact (hx' (by rw [h1, h2.1]; simp)).elim
        · cases c with
          | nil => simpa using h1
          | cons d c =>
            simp only [List.cons_append, List.cons.injEq] at h2
            exact (hx (by rw [h1, h2.1]; simp)).elim
      rw [← hs]
      simp
  rcases hc with hc | hc
  · exact Or.inl ((key x z hc).1 rfl)
  · exact Or.inr ((key z x hc).2 rfl)

/-- Along an open path one stays connected, off the visited set. -/
theorem conn_along {U : Finset V} {y a : V} {r : List V}
    (ho : Opn ends ω (y :: r)) (hU : ∀ v ∈ y :: r, v ∉ U)
    (ha : (y :: r).getLast? = some a) :
    Conn ends (avoid ends U ω) y a := by
  induction r generalizing y with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at ha
    rw [ha]
    exact .refl _ _ _
  | cons z r ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 ho
    rw [List.getLast?_cons_cons] at ha
    have s : Adj ends (avoid ends U ω) y z :=
      adj_avoid.2 ⟨h1, hU y List.mem_cons_self,
        hU z (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    exact ((Conn.refl _ _ _).tail s).trans
      (ih h2 (fun v hv => hU v (List.mem_cons_of_mem _ hv)) ha)

/-- The numbers of choices along an open path count the colourings of the
network without the path. -/
theorem count_prodC {o : V} (deg : ∀ v, (nbrs ends v).card ≤ 3)
    (dego : (nbrs ends o).card ≤ 2) {l : List V} (hl : l.Nodup)
    (hp : IsPath ends A ∅ o l) (ho : Opn ends ω l) :
    ∀ pre x suf, l = pre ++ x :: suf →
      count ends ↑(x :: suf).toFinset A (closeOn (pathEdges ends l) ω)
        * prodC ends A ω pre.toFinset x suf = 2 ^ suf.length := by
  set ω' := closeOn (pathEdges ends l) ω with hω'
  obtain ⟨hhead, -, -, ⟨a, ha, hlast⟩, hfirst⟩ := hp
  have noA : ∀ pre x y r, l = pre ++ x :: y :: r → x ∉ A := by
    intro pre x y r e
    refine hfirst x ?_
    rw [e, List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_cons]
    simp
  have headpre : ∀ pre x suf, l = pre ++ x :: suf → ∀ b, b ∈ pre →
      (nbrs ends b).card ≤ 2 ∨ ∃ c d, c ≠ d ∧ Consec l b c ∧ Consec l b d ∧
        c ≠ b ∧ d ≠ b ∧ SAdj ends b c ∧ SAdj ends b d := by
    intro pre x suf e b hb
    obtain ⟨s, t, hst⟩ := List.append_of_mem hb
    have e' : l = s ++ b :: (t ++ x :: suf) := by
      rw [e, hst]
      simp
    rcases List.eq_nil_or_concat s with hs | ⟨s', c, hs⟩
    · left
      rw [e', hs, List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      rw [hhead]
      exact dego
    right
    obtain ⟨d, w, hd⟩ : ∃ d w, t ++ x :: suf = d :: w := by
      cases t with
      | nil => exact ⟨x, suf, rfl⟩
      | cons d t => exact ⟨d, t ++ x :: suf, rfl⟩
    have e'' : l = s' ++ c :: b :: d :: w := by
      rw [e', hs, hd]
      simp
    have hnd : (c :: b :: d :: w).Nodup := by
      rw [e''] at hl
      exact hl.sublist (List.sublist_append_right _ _)
    have i1 : [c, b] <:+: l := ⟨s', d :: w, by rw [e'']; simp⟩
    have i2 : [b, d] <:+: l := ⟨s' ++ [c], w, by rw [e'']; simp⟩
    have adj : ∀ u v, [u, v] <:+: l → SAdj ends u v := by
      intro u v h
      have := ho.infix h
      simp only [Opn, List.isChain_cons_cons, List.isChain_singleton, and_true] at this
      exact this.sadj
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    refine ⟨c, d, hnd.1.2.1, Or.inr i1, Or.inl i2, hnd.1.1, Ne.symm hnd.2.1.1, ?_,
      adj _ _ i2⟩
    obtain ⟨g, hg⟩ := adj _ _ i1
    exact ⟨g, hg.symm⟩
  intro pre x suf
  induction suf generalizing pre x with
  | nil =>
    intro e
    rw [e, List.getLast?_append_cons, List.getLast?_singleton, Option.some.injEq]
      at hlast
    have hx : x ∈ A := hlast ▸ ha
    rw [show [x].toFinset = {x} by simp, count_singleton_mem hx]
    simp [prodC]
  | cons y r ih =>
    intro e
    set U := pre.toFinset with hU
    set S' := (y :: r).toFinset with hS'
    have hnd : (pre ++ x :: y :: r).Nodup := e ▸ hl
    have hnd' := hnd
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd'
    have xS : x ∉ S' := by rw [hS', List.mem_toFinset]; exact hnd'.1.2
    have xU : x ∉ U := by rw [hU, List.mem_toFinset]; exact hnd'.1.1
    have xA : x ∉ A := noA pre x y r e
    have disj : ∀ v ∈ y :: r, v ∉ insert x U := by
      intro v hv
      rw [mem_insert, not_or]
      refine ⟨fun h => xS (by rw [hS', List.mem_toFinset]; exact h ▸ hv), fun h => ?_⟩
      rw [hU, List.mem_toFinset] at h
      exact (List.disjoint_of_nodup_append hnd) h (List.mem_cons_of_mem _ hv)
    have hsuf : Opn ends ω (x :: y :: r) :=
      ho.infix ⟨pre, [], by rw [e]; simp⟩
    obtain ⟨hxy, hyr⟩ := List.isChain_cons_cons.1 hsuf
    have hlast' : (y :: r).getLast? = some a := by
      rw [e, List.getLast?_append_cons, List.getLast?_cons_cons] at hlast
      exact hlast
    have yC : y ∈ cands ends A U x ω :=
      mem_filter.2 ⟨mem_univ _, hxy, disj y List.mem_cons_self, a, ha,
        conn_along hyr disj hlast'⟩
    have xycons : Consec l x y := Or.inl ⟨pre, r, by rw [e]; simp⟩
    have only : ∀ z, Consec l x z → z = y ∨ z ∈ U := by
      intro z hz
      rw [e] at hz
      rcases infix_pair_split hnd hz with h | h
      · exact Or.inl (Option.some.inj h).symm
      · exact Or.inr (by rw [hU, List.mem_toFinset]; exact List.mem_of_getLast? h)
    set J := ∃ z, (z ∈ S' ∨ z ∈ A) ∧ Conn ends ω' x z with hJ
    -- other candidates than `y` are the ways back to the rest of the path
    have dead : ∀ u ∈ U, ∀ c c', c ≠ u → c' ≠ u → Adj ends ω' u c →
        Adj ends ω' u c' → c = c' := by
      intro u hu c c' hc hc' h h'
      rw [hU, List.mem_toFinset] at hu
      rw [hω', adj_close] at h h'
      have mem : ∀ w, w ≠ u → SAdj ends u w → w ∈ nbrs ends u :=
        fun w hw s => mem_filter.2 ⟨mem_univ _, hw, s⟩
      by_contra hcc
      rcases headpre pre x (y :: r) e u hu with hd | ⟨d, d', hdd, k, k', du, du', s, s'⟩
      · -- `u` is the start, which has a path neighbour
        obtain ⟨w, hw, kw, wu⟩ : ∃ w, SAdj ends u w ∧ Consec l u w ∧ w ≠ u := by
          obtain ⟨s, t, hst⟩ := List.append_of_mem hu
          obtain ⟨d, w, hd'⟩ : ∃ d w, t ++ x :: y :: r = d :: w := by
            cases t with
            | nil => exact ⟨x, y :: r, rfl⟩
            | cons d t => exact ⟨d, t ++ x :: y :: r, rfl⟩
          have i : [u, d] <:+: l := ⟨s, w, by rw [e, hst]; simp [hd']⟩
          have hn : (u :: d :: w).Nodup := by
            have : l = s ++ u :: d :: w := by rw [e, hst]; simp [hd']
            rw [this] at hl
            exact hl.sublist (List.sublist_append_right _ _)
          have := ho.infix i
          simp only [Opn, List.isChain_cons_cons, List.isChain_singleton,
            and_true] at this
          simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          exact ⟨d, this.sadj, Or.inl i, Ne.symm hn.1.1⟩
        have cw : c ≠ w := fun q => h.2 (q ▸ kw)
        have cw' : c' ≠ w := fun q => h'.2 (q ▸ kw)
        have : ({c, c', w} : Finset V) ⊆ nbrs ends u := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact mem _ hc h.1.sadj
          · exact mem _ hc' h'.1.sadj
          · exact mem _ wu hw
        have card : ({c, c', w} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simpa using cw'
          · simpa only [mem_insert, mem_singleton, not_or] using ⟨hcc, cw⟩
        have := card_le_card this
        omega
      · have cd : c ≠ d := fun q => h.2 (q ▸ k)
        have cd' : c ≠ d' := fun q => h.2 (q ▸ k')
        have c'd : c' ≠ d := fun q => h'.2 (q ▸ k)
        have c'd' : c' ≠ d' := fun q => h'.2 (q ▸ k')
        have : ({c, c', d, d'} : Finset V) ⊆ nbrs ends u := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact mem _ hc h.1.sadj
          · exact mem _ hc' h'.1.sadj
          · exact mem _ du s
          · exact mem _ du' s'
        have card : ({c, c', d, d'} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
            card_singleton]
          · simpa using hdd
          · simpa only [mem_insert, mem_singleton, not_or] using ⟨c'd, c'd'⟩
          · simpa only [mem_insert, mem_singleton, not_or] using ⟨hcc, cd, cd'⟩
        have := card_le_card this
        have := deg u
        omega
    -- from a vertex off the visited set, a way to `A` meets the rest first
    have forward : ∀ z, z ∉ insert x U → ∀ b ∈ A,
        Conn ends (avoid ends (insert x U) ω) z b →
        ∃ w, (w ∈ S' ∨ w ∈ A) ∧ Conn ends ω' z w := by
      intro z hz b hb c
      revert hz
      refine Relation.ReflTransGen.head_induction_on c
        (fun _ => ⟨b, Or.inr hb, .refl _ _ _⟩) fun {u v} s _ ih' hu => ?_
      by_cases hul : u ∈ l
      · refine ⟨u, Or.inl ?_, .refl _ _ _⟩
        rw [e, List.mem_append, List.mem_cons] at hul
        rw [mem_insert, not_or] at hu
        rcases hul with h | h | h
        · exact (hu.2 (by rw [hU, List.mem_toFinset]; exact h)).elim
        · exact (hu.1 h).elim
        · rw [hS', List.mem_toFinset]; exact h
      rw [adj_avoid] at s
      obtain ⟨w, hw, c'⟩ := ih' s.2.2
      have s' : Adj ends ω' u v := by
        rw [hω', adj_close]
        exact ⟨s.1, fun k => hul (consec_mem k).1⟩
      exact ⟨w, hw, ((Conn.refl _ _ _).tail s').trans c'⟩
    have iffJ : (∃ z ∈ cands ends A U x ω, z ≠ y) ↔ J := by
      constructor
      · rintro ⟨z, hz, zy⟩
        obtain ⟨hxz, hzU, b, hb, c⟩ := (mem_filter.1 hz).2
        have nz : ¬ Consec l x z := fun k => by
          rcases only z k with h | h
          · exact zy h
          · exact hzU (mem_insert_of_mem h)
        have s : Adj ends ω' x z := by
          rw [hω', adj_close]
          exact ⟨hxz, nz⟩
        obtain ⟨w, hw, c'⟩ := forward z hzU b hb c
        exact ⟨w, hw, ((Conn.refl _ _ _).tail s).trans c'⟩
      · rintro ⟨z, hz, c⟩
        have xZ : x ∉ {w | w ∈ S' ∨ w ∈ A} := fun h => h.elim xS xA
        have UZ : ∀ u ∈ U, u ∉ {w | w ∈ S' ∨ w ∈ A} := by
          intro u hu h
          rw [hU, List.mem_toFinset] at hu
          rcases h with h | h
          · rw [hS', List.mem_toFinset] at h
            exact disj u h (mem_insert_of_mem (by rw [hU, List.mem_toFinset]; exact hu))
          · refine hfirst u ?_ h
            rw [e, List.dropLast_append_of_ne_nil (by simp)]
            exact List.mem_append_left _ hu
        obtain ⟨y', y'x, y'U, s, z', hz', c'⟩ :=
          leave (Z := {w | w ∈ S' ∨ w ∈ A}) dead c hz xZ xU UZ
        have y'i : y' ∉ insert x U := by
          rw [mem_insert, not_or]
          exact ⟨y'x, y'U⟩
        rw [hω', adj_close] at s
        have back : Conn ends (avoid ends (insert x U) ω) y' z' := by
          refine c'.mono fun g hg => ?_
          unfold avoid at hg ⊢
          split_ifs at hg ⊢
          rw [hω'] at hg
          unfold closeOn at hg
          split_ifs at hg
          exact hg
        refine ⟨y', mem_filter.2 ⟨mem_univ _, s.1, y'i, ?_⟩, fun h => s.2 (h ▸ xycons)⟩
        rcases hz' with h | h
        · rw [hS', List.mem_toFinset] at h
          obtain ⟨s1, t1, hst⟩ := List.append_of_mem h
          have tail : Opn ends ω (z' :: t1) :=
            hyr.infix ⟨s1, [], by rw [hst]; simp⟩
          have al : (z' :: t1).getLast? = some a := by
            rw [hst, List.getLast?_append_cons] at hlast'
            exact hlast'
          refine ⟨a, ha, back.trans (conn_along tail (fun v hv => disj v ?_) al)⟩
          rw [hst]
          exact List.mem_append_right _ hv
        · exact ⟨z', h, back⟩
    have few : ∀ z ∈ cands ends A U x ω, ∀ z' ∈ cands ends A U x ω,
        z ≠ y → z' ≠ y → z = z' := by
      intro z hz z' hz' zy z'y
      by_contra hne
      have data : ∀ w ∈ cands ends A U x ω, w ∈ nbrs ends x ∧ w ∉ U := by
        intro w hw
        obtain ⟨h1, h2, -⟩ := (mem_filter.1 hw).2
        rw [mem_insert, not_or] at h2
        exact ⟨mem_filter.2 ⟨mem_univ _, h2.1, h1.sadj⟩, h2.2⟩
      have three : ({z, z', y} : Finset V) ⊆ nbrs ends x := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [(data _ hz).1, (data _ hz').1, (data _ yC).1]
      have c3 : ({z, z', y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using z'y
        · simpa only [mem_insert, mem_singleton, not_or] using ⟨hne, zy⟩
      rcases List.eq_nil_or_concat pre with hpre | ⟨s, prev, hpre⟩
      · have : x = o := by
          rw [e, hpre, List.nil_append, List.head?_cons, Option.some.injEq] at hhead
          exact hhead
        have := card_le_card three
        rw [‹x = o›] at this
        omega
      have pU : prev ∈ U := by rw [hU, List.mem_toFinset, hpre]; simp
      have i : [prev, x] <:+: l := ⟨s, y :: r, by rw [e, hpre]; simp⟩
      have padj := ho.infix i
      simp only [Opn, List.isChain_cons_cons, List.isChain_singleton, and_true] at padj
      have px : prev ≠ x := fun h => xU (h ▸ pU)
      have pmem : prev ∈ nbrs ends x :=
        mem_filter.2 ⟨mem_univ _, px, padj.symm.sadj⟩
      have four : ({prev, z, z', y} : Finset V) ⊆ nbrs ends x :=
        insert_subset pmem three
      have c4 : ({prev, z, z', y} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, c3]
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => (data _ hz).2 (h ▸ pU), fun h => (data _ hz').2 (h ▸ pU),
          fun h => disj y List.mem_cons_self (mem_insert_of_mem (h ▸ pU))⟩
      have := card_le_card four
      have := deg x
      omega
    have card : ((cands ends A U x ω).card : ℝ) = if J then 2 else 1 := by
      by_cases hj : J
      · rw [if_pos hj]
        obtain ⟨z, hz, zy⟩ := iffJ.2 hj
        have : cands ends A U x ω = {z, y} := by
          ext w
          rw [mem_insert, mem_singleton]
          constructor
          · intro hw
            by_cases wy : w = y
            · exact Or.inr wy
            · exact Or.inl (few w hw z hz wy zy)
          · rintro (rfl | rfl)
            exacts [hz, yC]
        rw [this, card_pair zy]
        norm_num
      · rw [if_neg hj]
        have : cands ends A U x ω = {y} := by
          refine eq_singleton_iff_unique_mem.2 ⟨yC, fun w hw => ?_⟩
          by_contra wy
          exact hj (iffJ.1 ⟨w, hw, wy⟩)
        rw [this, card_singleton, Nat.cast_one]
    have IH := ih (pre ++ [x]) y (by rw [e]; simp)
    have es : (pre ++ [x]).toFinset = insert x U := by
      rw [hU, List.toFinset_append, union_comm, insert_eq]
      simp
    rw [es] at IH
    rw [show (x :: y :: r).toFinset = insert x S' by rw [hS', List.toFinset_cons],
      count_insert xS xA, prodC, card, List.length_cons, pow_succ, ← IH]
    simp only [hJ]
    split_ifs <;> ring

/-- Conditioning a path to be open closes nothing else. -/
theorem ex_open (s : Finset E) (p : E → ℝ) (g : (E → Bool) → ℝ) :
    ex p (fun ω => ind (∀ e ∈ s, ω e = true) * g (closeOn s ω))
      = (∏ e ∈ s, p e) * ex (zeroOn s p) g := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have e1 : ∀ ω : E → Bool, closeOn ∅ ω = ω := fun ω => by
      funext e; simp [closeOn]
    have e2 : zeroOn ∅ p = p := by funext e; simp [zeroOn]
    rw [prod_empty, one_mul, e2]
    refine ex_congr fun ω _ => ?_
    rw [e1, ind_true (by simp), one_mul]
  | insert a s ha ih =>
    set p0 := Function.update p a 0 with hp0
    have z : ex p0 (fun ω => ind (∀ e ∈ insert a s, ω e = true)
        * g (closeOn (insert a s) ω)) = 0 := by
      rw [← ex_const p0 0]
      refine ex_congr fun ω hω => ?_
      have : ω a = false := by
        have := prod_ne_zero_iff.1 hω a (mem_univ _)
        by_contra h
        rw [Bool.not_eq_false] at h
        simp [hp0, h] at this
      rw [ind_false, zero_mul]
      intro h
      have := h a (mem_insert_self _ _)
      simp_all
    have o : ex (Function.update p a 1) (fun ω => ind (∀ e ∈ insert a s, ω e = true)
          * g (closeOn (insert a s) ω))
        = ex p0 (fun ω => ind (∀ e ∈ s, ω e = true) * g (closeOn s ω)) := by
      rw [ex_update_one, ← hp0]
      refine ex_congr fun ω hω => ?_
      have wa : ω a = false := by
        have := prod_ne_zero_iff.1 hω a (mem_univ _)
        by_contra h
        rw [Bool.not_eq_false] at h
        simp [hp0, h] at this
      have e1 : (∀ e ∈ insert a s, Function.update ω a true e = true)
          ↔ ∀ e ∈ s, ω e = true := by
        constructor
        · intro h e he
          have := h e (mem_insert_of_mem he)
          rwa [Function.update_of_ne (fun q : e = a => ha (q ▸ he))] at this
        · intro h e he
          rcases mem_insert.1 he with rfl | he
          · simp
          · rw [Function.update_of_ne (fun q : e = a => ha (q ▸ he))]
            exact h e he
      have e2 : closeOn (insert a s) (Function.update ω a true) = closeOn s ω := by
        funext e
        unfold closeOn
        by_cases hea : e = a
        · subst hea
          simp [ha, wa]
        · simp [hea, Function.update_of_ne hea]
      rw [show ind (∀ e ∈ insert a s, Function.update ω a true e = true)
        = ind (∀ e ∈ s, ω e = true) from congrArg ind (propext e1), e2]
    have zz : zeroOn s p0 = zeroOn (insert a s) p := by
      funext e
      unfold zeroOn
      by_cases hea : e = a
      · subst hea
        simp [ha, hp0]
      · simp [hea, hp0, Function.update_of_ne hea]
    have pr : ∏ e ∈ s, p0 e = ∏ e ∈ s, p e :=
      prod_congr rfl fun e he => Function.update_of_ne (fun q : e = a => ha (q ▸ he)) _ _
    rw [ex_affine p a, z, o, mul_zero, zero_add, ih p0, pr, zz, prod_insert ha]
    ring

/-- The path comparison on a simple network of degree at most three. -/
theorem comparison_of_deg {p : E → ℝ} (hp : IsProb p) {o : V}
    (simple : ∀ e e' : E, (ends e = ends e' ∨ ends e = (ends e').swap) → e = e')
    (deg : ∀ v, (nbrs ends v).card ≤ 3) (dego : (nbrs ends o).card ≤ 2)
    (A T : Set V) {c : ℝ} (hc : 0 ≤ c)
    (hpath : ∀ l : List V, l.head? = some o → (∃ a ∈ A, a ∈ l) →
      l.IsChain (SAdj ends) → ex p (fun ω => ind (Sep ends T {v | v ∈ l} ω)) ≤ c ^ 3) :
    ex p (fun ω => ind ((∃ a ∈ A, Conn ends ω o a) ∧ ¬ ∃ t ∈ T, Conn ends ω o t))
      ≤ c * ex p (fun ω => ind (∃ a ∈ A, Conn ends ω o a)) := by
  set P := paths ends A ∅ o with hP
  set f : {l : List V // l.Nodup} → (E → Bool) → ℝ :=
    fun l ω => ind (Opn ends ω l.1) / prodC ends A ω ∅ o l.1.tail with hf
  have total : ∀ ω, ∑ l ∈ P, f l ω = ind (∃ a ∈ A, Conn ends ω o a) := by
    intro ω
    have e : avoid ends ∅ ω = ω := by funext g; simp [avoid]
    have := sum_paths (ends := ends) (A := A) (U := ∅) (x := o) ω (by simp)
    rwa [e] at this
  have lhs : ex p (fun ω => ind ((∃ a ∈ A, Conn ends ω o a) ∧ ¬ ∃ t ∈ T, Conn ends ω o t))
      = ∑ l ∈ P, ex p (fun ω => f l ω * ind (¬ ∃ t ∈ T, Conn ends ω o t)) := by
    rw [← ex_sum]
    refine ex_congr fun ω _ => ?_
    rw [ind_and, ← total, sum_mul]
  have rhs : ex p (fun ω => ind (∃ a ∈ A, Conn ends ω o a)) = ∑ l ∈ P, ex p (f l) := by
    rw [← ex_sum]
    exact ex_congr fun ω _ => (total ω).symm
  rw [lhs, rhs, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have path := (mem_filter.1 hl).2
  obtain ⟨r, hr⟩ := path.head_eq
  set s := pathEdges ends l.1 with hs
  set S : Set V := ↑l.1.toFinset with hS
  have opn : ∀ ω, Opn ends ω l.1 ↔ ∀ e ∈ s, ω e = true := by
    intro ω
    constructor
    · intro h e he
      have k := (mem_filter.1 he).2
      have adj : Adj ends ω (ends e).1 (ends e).2 := by
        rcases k with k | k
        · have := h.infix k
          simpa [Opn] using this
        · have := h.infix k
          simp only [Opn, List.isChain_cons_cons, List.isChain_singleton,
            and_true] at this
          exact this.symm
      obtain ⟨e', he', h'⟩ := adj
      have : e' = e := simple e' e (h'.imp (fun q => q) (fun q => q))
      rwa [this] at he'
    · intro h
      refine List.isChain_iff_getElem.2 fun i hi => ?_
      have k : [l.1[i], l.1[i + 1]] <:+: l.1 := by
        refine ⟨l.1.take i, l.1.drop (i + 2), ?_⟩
        conv_rhs => rw [← List.take_append_drop i l.1]
        rw [List.drop_eq_getElem_cons (show i < l.1.length by omega),
          List.drop_eq_getElem_cons hi]
        simp
      have sadj := List.isChain_iff_getElem.1 path.2.1 i hi
      obtain ⟨e, he⟩ := sadj
      refine ⟨e, h e (mem_filter.2 ⟨mem_univ _, ?_⟩), he⟩
      rcases he with he | he <;> rw [he]
      · exact Or.inl k
      · exact Or.inr k
  set g : (E → Bool) → ℝ := fun ω => count ends S A ω / 2 ^ r.length with hg
  have key : ∀ ω, f l ω = ind (∀ e ∈ s, ω e = true) * g (closeOn s ω) := by
    intro ω
    simp only [hf]
    by_cases h : Opn ends ω l.1
    swap
    · rw [ind_false h, ind_false (fun k => h ((opn ω).2 k)), zero_div, zero_mul]
    rw [ind_true h, ind_true ((opn ω).1 h), one_mul]
    have cp := count_prodC (ω := ω) deg dego l.2 path h [] o r (by simpa using hr)
    have eS : (o :: r).toFinset = l.1.toFinset := by rw [hr]
    rw [eS, List.toFinset_nil] at cp
    rw [show l.1.tail = r by rw [hr]; rfl]
    simp only [hg, hS, hs]
    have two : (0 : ℝ) < 2 ^ r.length := pow_pos two_pos _
    have hpr : prodC ends A ω ∅ o r ≠ 0 := by
      intro z
      rw [z, mul_zero] at cp
      exact two.ne cp
    rw [div_eq_div_iff hpr two.ne', one_mul, cp]
  have sepc : ∀ ω, Sep ends T S (closeOn s ω) ↔ Sep ends T S ω := by
    intro ω
    constructor
    · intro h v hv ⟨t, ht, c'⟩
      have : ∀ u, Conn ends ω u v → u = t →
          ∃ w ∈ S, Reach ends T (closeOn s ω) w := by
        intro u c1
        refine Relation.ReflTransGen.head_induction_on c1
          (fun q => ⟨v, hv, t, ht, q ▸ .refl _ _ _⟩) fun {a b} st rest _ qa => ?_
        -- walk from `a` until the path is met
        have walk : ∀ u, Conn ends ω u v → Reach ends T (closeOn s ω) u →
            ∃ w ∈ S, Reach ends T (closeOn s ω) w := by
          intro u c2
          refine Relation.ReflTransGen.head_induction_on c2
            (fun q => ⟨v, hv, q⟩) fun {a' b'} st' _ ih' q => ?_
          by_cases ha' : a' ∈ S
          · exact ⟨a', ha', q⟩
          refine ih' (reach_step q ?_)
          rw [hs, adj_close]
          refine ⟨st', fun k => ha' ?_⟩
          rw [hS, List.coe_toFinset]
          exact (consec_mem k).1
        exact walk a (Relation.ReflTransGen.head st rest)
          ⟨t, ht, by rw [qa]; exact .refl _ _ _⟩
      obtain ⟨w, hw, rw'⟩ := this t c' rfl
      exact h w hw rw'
    · intro h v hv ⟨t, ht, c'⟩
      refine h v hv ⟨t, ht, c'.mono fun e he => ?_⟩
      unfold closeOn at he
      split_ifs at he
      exact he
  have miss : ∀ ω, (∀ e ∈ s, ω e = true) →
      (¬ ∃ t ∈ T, Conn ends ω o t) → Sep ends T S ω := by
    intro ω h no v hv ⟨t, ht, c'⟩
    refine no ⟨t, ht, ?_⟩
    have opath := (opn ω).2 h
    have ov : Conn ends ω o v := by
      rw [hS, List.coe_toFinset] at hv
      have hv' : v ∈ l.1 := hv
      obtain ⟨a1, a2, e12⟩ := List.append_of_mem hv'
      have pre : Opn ends ω (a1 ++ [v]) :=
        opath.infix ⟨[], a2, by rw [e12]; simp⟩
      obtain ⟨w, hw⟩ : ∃ w, a1 ++ [v] = o :: w := by
        cases a1 with
        | nil =>
          rw [hr, List.nil_append, List.cons.injEq] at e12
          exact ⟨[], by rw [← e12.1]; rfl⟩
        | cons b a1 =>
          rw [hr, List.cons_append, List.cons.injEq] at e12
          exact ⟨a1 ++ [v], by rw [← e12.1]; rfl⟩
      have e0 : avoid ends ∅ ω = ω := by funext g'; simp [avoid]
      have := conn_along (ends := ends) (U := ∅) (y := o) (r := w) (a := v)
        (ω := ω) (hw ▸ pre) (by simp) (by rw [← hw]; simp)
      rwa [e0] at this
    exact ov.trans c'.symm
  have step1 : ex p (fun ω => f l ω * ind (¬ ∃ t ∈ T, Conn ends ω o t))
      ≤ ex p (fun ω => ind (∀ e ∈ s, ω e = true)
          * (fun η => g η * ind (Sep ends T S η)) (closeOn s ω)) := by
    refine ex_mono hp fun ω _ => ?_
    rw [key]
    by_cases h : ∀ e ∈ s, ω e = true
    swap
    · simp [ind_false h]
    rw [ind_true h, one_mul, one_mul]
    refine mul_le_mul_of_nonneg_left (ind_mono fun no => (sepc ω).2 (miss ω h no))
      (div_nonneg (zero_le_one.trans one_le_count) (by positivity))
  have step2 : ex p (f l) = (∏ e ∈ s, p e) * ex (zeroOn s p) g := by
    rw [← ex_open]
    exact ex_congr fun ω _ => key ω
  set p0 := zeroOn s p with hp0def
  have hp0 : IsProb p0 := by
    intro e
    simp only [hp0def, zeroOn]
    split_ifs
    · norm_num
    · exact hp e
  have sepp : ex p0 (fun ω => ind (Sep ends T S ω)) ≤ c ^ 3 := by
    have le : ex p0 (fun ω => ind (Sep ends T S ω))
        ≤ ex p (fun ω => ind (Sep ends T S ω)) := by
      -- closing edges can only help to separate, and the path edges do not matter
      have mono : ∀ (s' : Finset E) (q : E → ℝ), IsProb q →
          ∀ h : (E → Bool) → ℝ, (∀ ω, h (closeOn s' ω) = h ω) →
          ex (zeroOn s' q) h = ex q h := by
        intro s'
        induction s' using Finset.induction_on with
        | empty =>
          intro q _ h _
          have : zeroOn ∅ q = q := by funext e; simp [zeroOn]
          rw [this]
        | insert a s' ha ih =>
          intro q hq h inv
          have inva : ∀ ω, h (Function.update ω a false) = h ω := by
            intro ω
            rw [← inv, ← inv ω]
            congr 1
            funext e
            unfold closeOn
            by_cases hea : e = a
            · subst hea; simp
            · simp [hea, Function.update_of_ne hea]
          have invs : ∀ ω, h (closeOn s' ω) = h ω := by
            intro ω
            rw [← inv, ← inv ω]
            congr 1
            funext e
            unfold closeOn
            by_cases hea : e = a
            · subst hea; simp
            · simp [hea]
          have zz : zeroOn (insert a s') q
              = zeroOn s' (Function.update q a 0) := by
            funext e
            unfold zeroOn
            by_cases hea : e = a
            · subst hea; simp [ha]
            · simp [hea, Function.update_of_ne hea]
          have q0 : IsProb (Function.update q a 0) := by
            intro e
            by_cases hea : e = a
            · subst hea; simp
            · rw [Function.update_of_ne hea]; exact hq e
          rw [zz, ih _ q0 h invs, ex_affine q a h]
          have : ex (Function.update q a 1) h = ex (Function.update q a 0) h := by
            rw [ex_update_one]
            refine ex_congr fun ω hω => ?_
            have wa : ω a = false := by
              have := prod_ne_zero_iff.1 hω a (mem_univ _)
              by_contra k
              rw [Bool.not_eq_false] at k
              simp [k] at this
            have : Function.update ω a false = ω := by
              rw [← wa]; exact Function.update_eq_self a ω
            rw [← inva (Function.update ω a true), Function.update_idem, this]
          rw [this]
          ring
      exact le_of_eq (mono s p hp _ fun ω => congrArg ind (propext (sepc ω)))
    refine le.trans ?_
    have := hpath l.1 path.1 (by
      obtain ⟨a, ha, h⟩ := path.2.2.2.1
      exact ⟨a, ha, List.mem_of_getLast? h⟩) path.2.1
    have e : S = {v | v ∈ l.1} := by
      rw [hS, List.coe_toFinset]
    rw [e]
    exact this
  have main : ex p0 (fun ω => g ω * ind (Sep ends T S ω)) ≤ c * ex p0 g := by
    have cb := cube (ends := ends) (S := S) (A := A) hp0 T
    set N := ex p0 (count ends S A) with hN
    set Ns := ex p0 (fun ω => count ends S A ω * ind (Sep ends T S ω)) with hNs
    have N0 : 0 ≤ N := ex_nonneg hp0 fun _ => zero_le_one.trans one_le_count
    have le : Ns ^ 3 ≤ (c * N) ^ 3 := by
      rw [mul_pow]
      exact cb.trans (mul_le_mul_of_nonneg_right sepp (pow_nonneg N0 3))
    have le' : Ns ≤ c * N :=
      le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg hc N0) le
    have e1 : ex p0 (fun ω => g ω * ind (Sep ends T S ω)) = (1 / 2 ^ r.length) * Ns := by
      rw [hNs, ← ex_mul_left]
      exact ex_congr fun ω _ => by simp only [hg]; ring
    have e2 : ex p0 g = (1 / 2 ^ r.length) * N := by
      rw [hN, ← ex_mul_left]
      exact ex_congr fun ω _ => by simp only [hg]; ring
    rw [e1, e2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left le' (by positivity)
  refine step1.trans ?_
  refine le_of_eq_of_le (ex_open s p (fun η => g η * ind (Sep ends T S η))) ?_
  rw [step2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left main (prod_nonneg fun e _ => (hp e).1)

end PercolationDecay.Net

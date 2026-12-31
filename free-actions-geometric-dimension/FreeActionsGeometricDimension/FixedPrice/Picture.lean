/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import FreeActionsGeometricDimension.FixedPrice.CycleCount
public import FreeActionsGeometricDimension.FixedPrice.Words

/-!
# Pictures of words on a sphere

`Fill ws` says that the words of the list `ws` can be placed around the vertices of a graph on a sphere
(or on several spheres) such that every edge joins a letter to an inverse letter.  The edges are the pairs
of an involution `α`, the vertices the cycles of a permutation `σ`, and the sphere is the property `Sph`.

The set of darts stays the same when an edge is removed: its two darts then form a *dead* pair, on which
`σ` and `α` agree.  All moves are multiplications by transpositions.

The main result is `exists_fill`: a word that lies in the normal closure of the words `R c` can be placed
on a sphere together with copies of the words `R c` and their inverses.  This is van Kampen's lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv

/-! ### Runs: consecutive points of a cycle -/

section Runs

variable {D : Type} {σ τ : Perm D}

/-- `Run σ x l y`: the list `l` is `x, σ x, σ (σ x), …`, and the point after its last one is `y`. -/
def Run (σ : Perm D) : D → List D → D → Prop
  | x, [], y => x = y
  | x, a :: l, y => a = x ∧ Run σ (σ x) l y

theorem run_cons {a x y : D} {l : List D} :
    Run σ x (a :: l) y ↔ a = x ∧ Run σ (σ x) l y := Iff.rfl

theorem run_append : ∀ (l₁ l₂ : List D) (x y : D),
    Run σ x (l₁ ++ l₂) y ↔ ∃ z, Run σ x l₁ z ∧ Run σ z l₂ y
  | [], l₂, x, y => by simp [Run]
  | a :: l₁, l₂, x, y => by
    simp only [List.cons_append, Run, run_append l₁ l₂, and_assoc, exists_and_left]

theorem run_concat (l : List D) (p x y : D) :
    Run σ x (l ++ [p]) y ↔ Run σ x l p ∧ σ p = y := by
  rw [run_append]
  constructor
  · rintro ⟨z, h1, h2, h3⟩
    rw [h2]
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, h1, rfl, h2⟩

theorem run_congr : ∀ (l : List D) (x y : D), (∀ a ∈ l, τ a = σ a) → Run σ x l y → Run τ x l y
  | [], _, _, _, h => h
  | a :: l, x, y, hl, ⟨h1, h2⟩ => by
    have h3 : τ x = σ x := by
      rw [← h1]
      exact hl a List.mem_cons_self
    refine ⟨h1, ?_⟩
    rw [h3]
    exact run_congr l _ _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h2

theorem run_sameCycle : ∀ (l : List D) (x y : D), Run σ x l y → ∀ a ∈ l, σ.SameCycle x a
  | [], _, _, _, a, ha => absurd ha List.not_mem_nil
  | b :: l, x, y, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with h | h
    · rw [h, h1]
    · exact Perm.sameCycle_apply_left.1 (run_sameCycle l _ _ h2 a h)

theorem run_apply_mem : ∀ (l : List D) (x y : D), Run σ x l y → ∀ a ∈ l, σ a ∈ l ∨ σ a = y
  | [], _, _, _, a, ha => absurd ha List.not_mem_nil
  | b :: l, x, y, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with h | h
    · rw [h, h1]
      cases l with
      | nil => exact Or.inr h2
      | cons c l =>
        left
        rw [← (run_cons.1 h2).1]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases run_apply_mem l _ _ h2 a h with h3 | h3
      · exact Or.inl (List.mem_cons_of_mem _ h3)
      · exact Or.inr h3

/-- The list `r` is a full cycle of `σ` (or empty). -/
def Cyc (σ : Perm D) (r : List D) : Prop :=
  r = [] ∨ ∃ x, Run σ x r x

theorem Cyc.rot {u v : List D} (h : Cyc σ (u ++ v)) : Cyc σ (v ++ u) := by
  rcases h with h | ⟨x, h⟩
  · rw [List.append_eq_nil_iff] at h
    exact Or.inl (by rw [h.1, h.2, List.append_nil])
  · obtain ⟨z, h1, h2⟩ := (run_append u v x x).1 h
    exact Or.inr ⟨z, (run_append v u z z).2 ⟨x, h2, h1⟩⟩

theorem Cyc.congr {r : List D} (h : Cyc σ r) (hr : ∀ a ∈ r, τ a = σ a) : Cyc τ r := by
  rcases h with h | ⟨x, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, run_congr r x x hr h⟩

theorem Cyc.head {a : D} {t : List D} (h : Cyc σ (a :: t)) : Run σ a (a :: t) a := by
  rcases h with h | ⟨x, h⟩
  · exact absurd h (List.cons_ne_nil a t)
  · have h1 : a = x := (run_cons.1 h).1
    rw [h1] at h ⊢
    exact h

theorem Cyc.apply_mem {r : List D} (h : Cyc σ r) {a : D} (ha : a ∈ r) : σ a ∈ r := by
  cases r with
  | nil => exact absurd ha List.not_mem_nil
  | cons b t =>
    rcases run_apply_mem _ _ _ h.head a ha with h1 | h1
    · exact h1
    · rw [h1]
      exact List.mem_cons_self

theorem Cyc.apply_mem_iff [Finite D] {r : List D} (h : Cyc σ r) {a : D} : σ a ∈ r ↔ a ∈ r := by
  refine ⟨fun ha => ?_, h.apply_mem⟩
  have key : ∀ n : ℕ, (σ ^ n) (σ a) ∈ r := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact h.apply_mem ih
  obtain ⟨n, hn⟩ := (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ a)).exists_nat_pow_eq
  rw [← hn]
  exact key n

theorem Cyc.sameCycle {r : List D} (h : Cyc σ r) {a b : D} (ha : a ∈ r) (hb : b ∈ r) :
    σ.SameCycle a b := by
  rcases h with h | ⟨x, h⟩
  · rw [h] at ha
    exact absurd ha List.not_mem_nil
  · exact (run_sameCycle r x x h a ha).symm.trans (run_sameCycle r x x h b hb)

theorem notMem_of_nodup_append_cons {a : D} {l₁ l₂ : List D} (h : (l₁ ++ a :: l₂).Nodup) :
    a ∉ l₁ ∧ a ∉ l₂ := by
  have h1 := (List.nodup_cons.1 (List.nodup_middle.1 h)).1
  rw [List.mem_append, not_or] at h1
  exact h1

end Runs

/-! ### Pictures -/

universe u

section Pictures

variable {A : Type u}

/-- The darts carry the letters `lab`; the lists `vs` are the vertices, all other darts are dead. -/
structure IsPic {D : Type} [Fintype D] (lab : D → A × Bool) (σ α : Perm D) (vs : List (List D)) :
    Prop where
  inv : ∀ d, α (α d) = d
  lab_inv : ∀ d, lab (α d) = bar (lab d)
  nodup : vs.flatten.Nodup
  cyc : ∀ r ∈ vs, Cyc σ r
  dead : ∀ d, d ∉ vs.flatten → σ d = α d
  sph : Sph σ α

variable {D : Type} [Fintype D] {lab : D → A × Bool} {σ α : Perm D} {vs : List (List D)}

theorem IsPic.alpha_ne (h : IsPic lab σ α vs) (d : D) : α d ≠ d := fun e =>
  bar_ne (lab d) (by rw [← h.lab_inv, e])

theorem IsPic.live_iff (h : IsPic lab σ α vs) {a : D} : σ a ∈ vs.flatten ↔ a ∈ vs.flatten := by
  simp only [List.mem_flatten]
  constructor
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, hr, (h.cyc r hr).apply_mem_iff.1 ha⟩
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, hr, (h.cyc r hr).apply_mem ha⟩

theorem IsPic.alpha_live (h : IsPic lab σ α vs) {a : D} (ha : a ∈ vs.flatten) :
    α a ∈ vs.flatten := by
  by_contra h1
  have h2 := h.dead _ h1
  rw [h.inv] at h2
  exact h1 (h.live_iff.1 (by rw [h2]; exact ha))

/-- The vertices can be listed in another order and from another starting point. -/
theorem IsPic.reshape (h : IsPic lab σ α vs) {vs' : List (List D)}
    (hp : vs'.flatten.Perm vs.flatten) (hc : ∀ r ∈ vs', Cyc σ r) : IsPic lab σ α vs' where
  inv := h.inv
  lab_inv := h.lab_inv
  nodup := hp.nodup_iff.2 h.nodup
  cyc := hc
  dead := fun d hd => h.dead d fun h1 => hd (hp.mem_iff.2 h1)
  sph := h.sph

/-- A vertex with the word `u v` can be split into two with the words `u` and `v`. -/
theorem IsPic.split [DecidableEq D] {s₁ s₂ : List D} {p q : D} {rest : List (List D)}
    (h : IsPic lab σ α (((s₁ ++ [p]) ++ (s₂ ++ [q])) :: rest)) :
    IsPic lab (σ * swap p q) α ((s₁ ++ [p]) :: (s₂ ++ [q]) :: rest) := by
  have hf : ((s₁ ++ [p]) :: (s₂ ++ [q]) :: rest).flatten =
      (((s₁ ++ [p]) ++ (s₂ ++ [q])) :: rest).flatten := by
    simp only [List.flatten_cons, List.append_assoc]
  have hN := h.nodup
  have hP := notMem_of_nodup_append_cons (a := p) (l₁ := s₁) (l₂ := s₂ ++ q :: rest.flatten)
    (by simpa only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      using hN)
  have hQ := notMem_of_nodup_append_cons (a := q) (l₁ := s₁ ++ p :: s₂) (l₂ := rest.flatten)
    (by simpa only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      using hN)
  simp only [List.mem_append, List.mem_cons, not_or] at hP hQ
  have hpq : p ≠ q := hP.2.2.1
  have hoff : ∀ a, a ≠ p → a ≠ q → (σ * swap p q) a = σ a := fun a h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hC := h.cyc _ List.mem_cons_self
  have hsc : σ.SameCycle p q := hC.sameCycle (by simp) (by simp)
  obtain ⟨x, hx⟩ : ∃ x, Run σ x ((s₁ ++ [p]) ++ (s₂ ++ [q])) x := by
    rcases hC with h1 | h1
    · simp at h1
    · exact h1
  obtain ⟨z, h1, h2⟩ := (run_append _ _ _ _).1 hx
  rw [run_concat] at h1 h2
  refine ⟨h.inv, h.lab_inv, by rw [hf]; exact hN, ?_, ?_, h.sph.split hpq hsc⟩
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr₁
    · refine Or.inr ⟨x, (run_concat _ _ _ _).2 ⟨run_congr _ _ _ (fun a ha => hoff a ?_ ?_) h1.1, ?_⟩⟩
      · rintro rfl
        exact hP.1 ha
      · rintro rfl
        exact hQ.1.1 ha
      · rw [Perm.mul_apply, swap_apply_left, h2.2]
    rcases List.mem_cons.1 hr₁ with rfl | hr₂
    · refine Or.inr ⟨z, (run_concat _ _ _ _).2 ⟨run_congr _ _ _ (fun a ha => hoff a ?_ ?_) h2.1, ?_⟩⟩
      · rintro rfl
        exact hP.2.1 ha
      · rintro rfl
        exact hQ.1.2.2 ha
      · rw [Perm.mul_apply, swap_apply_right, h1.2]
    · refine (h.cyc r (List.mem_cons_of_mem _ hr₂)).congr fun a ha => hoff a ?_ ?_
      · rintro rfl
        exact hP.2.2.2 (List.mem_flatten_of_mem hr₂ ha)
      · rintro rfl
        exact hQ.2 (List.mem_flatten_of_mem hr₂ ha)
  · intro d hd
    rw [hf] at hd
    rw [hoff d, h.dead d hd]
    · rintro rfl
      exact hd (by simp)
    · rintro rfl
      exact hd (by simp)

/-- Two vertices can be joined, if the pair stays spherical. -/
theorem IsPic.merge [DecidableEq D] {s₁ s₂ : List D} {p q : D} {rest : List (List D)}
    (h : IsPic lab σ α ((s₁ ++ [p]) :: (s₂ ++ [q]) :: rest)) (hs : Sph (σ * swap p q) α) :
    IsPic lab (σ * swap p q) α (((s₁ ++ [p]) ++ (s₂ ++ [q])) :: rest) := by
  have hf : (((s₁ ++ [p]) ++ (s₂ ++ [q])) :: rest).flatten =
      ((s₁ ++ [p]) :: (s₂ ++ [q]) :: rest).flatten := by
    simp only [List.flatten_cons, List.append_assoc]
  have hN := h.nodup
  have hP := notMem_of_nodup_append_cons (a := p) (l₁ := s₁) (l₂ := s₂ ++ q :: rest.flatten)
    (by simpa only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      using hN)
  have hQ := notMem_of_nodup_append_cons (a := q) (l₁ := s₁ ++ p :: s₂) (l₂ := rest.flatten)
    (by simpa only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      using hN)
  simp only [List.mem_append, List.mem_cons, not_or] at hP hQ
  have hoff : ∀ a, a ≠ p → a ≠ q → (σ * swap p q) a = σ a := fun a h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨x, hx⟩ : ∃ x, Run σ x (s₁ ++ [p]) x := by
    rcases h.cyc _ List.mem_cons_self with h1 | h1
    · simp at h1
    · exact h1
  obtain ⟨z, hz⟩ : ∃ z, Run σ z (s₂ ++ [q]) z := by
    rcases h.cyc _ (List.mem_cons_of_mem _ List.mem_cons_self) with h1 | h1
    · simp at h1
    · exact h1
  rw [run_concat] at hx hz
  refine ⟨h.inv, h.lab_inv, by rw [hf]; exact hN, ?_, ?_, hs⟩
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr₁
    · refine Or.inr ⟨x, (run_append _ _ _ _).2 ⟨z, (run_concat _ _ _ _).2
        ⟨run_congr _ _ _ (fun a ha => hoff a ?_ ?_) hx.1, ?_⟩, (run_concat _ _ _ _).2
        ⟨run_congr _ _ _ (fun a ha => hoff a ?_ ?_) hz.1, ?_⟩⟩⟩
      · rintro rfl
        exact hP.1 ha
      · rintro rfl
        exact hQ.1.1 ha
      · rw [Perm.mul_apply, swap_apply_left, hz.2]
      · rintro rfl
        exact hP.2.1 ha
      · rintro rfl
        exact hQ.1.2.2 ha
      · rw [Perm.mul_apply, swap_apply_right, hx.2]
    · refine (h.cyc r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr₁))).congr
        fun a ha => hoff a ?_ ?_
      · rintro rfl
        exact hP.2.2.2 (List.mem_flatten_of_mem hr₁ ha)
      · rintro rfl
        exact hQ.2 (List.mem_flatten_of_mem hr₁ ha)
  · intro d hd
    rw [hf] at hd
    rw [hoff d, h.dead d hd]
    · rintro rfl
      exact hd (by simp)
    · rintro rfl
      exact hd (by simp)

/-- Two inverse neighbours `d, σ d` can be paired with each other. -/
theorem IsPic.repair (h : IsPic lab σ α vs) {d : D} (hdl : d ∈ vs.flatten) (hd : σ d ≠ d)
    (hl : lab (σ d) = bar (lab d)) : ∃ β : Perm D, IsPic lab σ β vs ∧ β d = σ d := by
  classical
  by_cases hAe : α d = σ d
  · exact ⟨α, h, hAe⟩
  have hA := h.alpha_ne d
  have hB := h.alpha_ne (σ d)
  have hAB : α d ≠ α (σ d) := fun e => hd (α.injective e).symm
  have hsw : ∀ x y : D, α x = y → x = α y := fun x y e => by rw [← e, h.inv]
  obtain ⟨β, hs, v1, v2, v3, v4, v5⟩ : ∃ β : Perm D, Sph σ β ∧ β d = σ d ∧ β (σ d) = d ∧
      β (α d) = α (σ d) ∧ β (α (σ d)) = α d ∧
      ∀ z, z ≠ d → z ≠ σ d → z ≠ α d → z ≠ α (σ d) → β z = α z := by
    refine ⟨_, h.sph.repair h.inv hd hB hAe, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hA hAB, swap_apply_right]
    · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right,
        swap_apply_of_ne_of_ne hd.symm hA.symm]
    · rw [Perm.mul_apply, Perm.mul_apply, h.inv, swap_apply_left,
        swap_apply_of_ne_of_ne hB hAB.symm]
    · rw [Perm.mul_apply, Perm.mul_apply, h.inv, swap_apply_of_ne_of_ne hd hB.symm,
        swap_apply_left]
    · intro z h1 h2 h3 h4
      rw [Perm.mul_apply, Perm.mul_apply,
        swap_apply_of_ne_of_ne (fun e => h3 (hsw _ _ e)) (fun e => h2 (α.injective e)),
        swap_apply_of_ne_of_ne (fun e => h4 (hsw _ _ e)) (fun e => h1 (α.injective e))]
  have hel : σ d ∈ vs.flatten := h.live_iff.2 hdl
  refine ⟨β, ⟨?_, ?_, h.nodup, h.cyc, ?_, hs⟩, v1⟩
  · intro z
    by_cases h1 : z = d
    · rw [h1, v1, v2]
    by_cases h2 : z = σ d
    · rw [h2, v2, v1]
    by_cases h3 : z = α d
    · rw [h3, v3, v4]
    by_cases h4 : z = α (σ d)
    · rw [h4, v4, v3]
    rw [v5 z h1 h2 h3 h4, v5 (α z) (fun e => h3 (hsw _ _ e)) (fun e => h4 (hsw _ _ e))
      (fun e => h1 (α.injective e)) (fun e => h2 (α.injective e)), h.inv]
  · intro z
    by_cases h1 : z = d
    · rw [h1, v1, hl]
    by_cases h2 : z = σ d
    · rw [h2, v2, hl, bar_bar]
    by_cases h3 : z = α d
    · rw [h3, v3, h.lab_inv, h.lab_inv, hl]
    by_cases h4 : z = α (σ d)
    · rw [h4, v4, h.lab_inv, h.lab_inv, hl, bar_bar]
    rw [v5 z h1 h2 h3 h4, h.lab_inv]
  · intro z hz
    have hne : ∀ w ∈ vs.flatten, z ≠ w := fun w hw e => hz (e ▸ hw)
    rw [v5 z (hne _ hdl) (hne _ hel) (hne _ (h.alpha_live hdl)) (hne _ (h.alpha_live hel))]
    exact h.dead z hz

/-- A vertex with two darts that are joined to each other can be declared dead. -/
theorem IsPic.drop {d e : D} {rest : List (List D)} (h : IsPic lab σ α ([d, e] :: rest))
    (hde : α d = e) : IsPic lab σ α rest := by
  have hN := h.nodup
  rw [List.flatten_cons] at hN
  obtain ⟨-, h1, h2⟩ := (h.cyc _ List.mem_cons_self).head
  have hsd : σ d = e := h1.symm
  have hse : σ e = d := by
    rw [← hsd]
    exact h2
  refine ⟨h.inv, h.lab_inv, hN.of_append_right, fun r hr => h.cyc r (List.mem_cons_of_mem _ hr),
    fun z hz => ?_, h.sph⟩
  by_cases h1 : z = d
  · rw [h1, hsd, hde]
  by_cases h2 : z = e
  · rw [h2, hse, ← hde, h.inv]
  · refine h.dead z ?_
    rw [List.flatten_cons, List.mem_append, not_or]
    exact ⟨by simp [h1, h2], hz⟩

/-- Two neighbouring inverse letters cancel. -/
theorem IsPic.cancel {d e : D} {s : List D} {rest : List (List D)}
    (h : IsPic lab σ α ((d :: e :: s) :: rest)) (hl : lab e = bar (lab d)) :
    ∃ σ' α' : Perm D, IsPic lab σ' α' (s :: rest) := by
  classical
  obtain ⟨-, h0, -⟩ := (h.cyc _ List.mem_cons_self).head
  have hsd : σ d = e := h0.symm
  have hde : e ≠ d := fun h1 => bar_ne (lab d) (by rw [← hl, h1])
  obtain ⟨β, hβ, hβd⟩ := h.repair (d := d) (by simp) (by rw [hsd]; exact hde) (by rw [hsd]; exact hl)
  rw [hsd] at hβd
  rcases List.eq_nil_or_concat' s with rfl | ⟨s₂, q, rfl⟩
  · refine ⟨σ, β, (hβ.drop hβd).reshape (by simp) ?_⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact Or.inl rfl
    · exact h.cyc r (List.mem_cons_of_mem _ hr)
  · have h1 : IsPic lab σ β ((([d] ++ [e]) ++ (s₂ ++ [q])) :: rest) := hβ
    have h2 : IsPic lab _ β ([d, e] :: (s₂ ++ [q]) :: rest) := h1.split
    exact ⟨_, β, h2.drop hβd⟩

/-- An edge between two vertices can be contracted. -/
theorem IsPic.contract {a b : D} {u v : List D} {rest : List (List D)}
    (h : IsPic lab σ α ((a :: u) :: (b :: v) :: rest)) (hab : α a = b) :
    ∃ σ' α' : Perm D, IsPic lab σ' α' ((u ++ v) :: rest) := by
  classical
  obtain ⟨s₁, p, hsp⟩ : ∃ s₁ p, a :: u = s₁ ++ [p] := by
    rcases List.eq_nil_or_concat' (a :: u) with h1 | h1
    · exact absurd h1 (List.cons_ne_nil a u)
    · exact h1
  have h1 : IsPic lab σ α ((s₁ ++ [p]) :: (v ++ [b]) :: rest) := by
    refine h.reshape ?_ ?_
    · rw [← hsp]
      simp only [List.flatten_cons]
      refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
      exact List.perm_append_comm
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rw [← hsp]
        exact h.cyc _ List.mem_cons_self
      rcases List.mem_cons.1 hr with rfl | hr
      · exact Cyc.rot (u := [b]) (h.cyc _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact h.cyc r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hpa : σ p = a := by
    have h2 := (h.cyc _ List.mem_cons_self).head
    rw [hsp, run_concat] at h2
    exact h2.2
  have hbs : b ∉ s₁ ++ [p] := by
    have h2 := h.nodup
    rw [List.flatten_cons, List.nodup_append'] at h2
    intro h3
    rw [← hsp] at h3
    exact h2.2.2 h3 (by simp)
  have hc : ¬ σ.SameCycle p b := by
    intro hs
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have hC := h1.cyc _ List.mem_cons_self
    have key : ∀ n : ℕ, (σ ^ n) p ∈ s₁ ++ [p] := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hC.apply_mem ih
    exact hbs (hn ▸ key n)
  have hF : (α * σ).SameCycle p b := by
    have h2 : (α * σ) p = b := by rw [Perm.mul_apply, hpa, hab]
    rw [← h2]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have h2 := h1.merge (h1.sph.merge_face hc hF)
  have h3 : IsPic lab (σ * swap p b) α ((b :: a :: (u ++ v)) :: rest) := by
    have h4 : (s₁ ++ [p]) ++ (v ++ [b]) = (a :: (u ++ v)) ++ [b] := by
      rw [← hsp]
      simp
    rw [h4] at h2
    refine h2.reshape ?_ ?_
    · simp only [List.flatten_cons]
      exact List.Perm.append_right _ (List.perm_append_comm (l₁ := [b]))
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (h2.cyc _ List.mem_cons_self).rot
      · exact h2.cyc r (List.mem_cons_of_mem _ hr)
  exact h3.cancel (by rw [← hab, h.lab_inv, bar_bar])

/-- A separate vertex with the word `x x⁻¹` can be added. -/
theorem IsPic.add_edge (h : IsPic lab σ α vs) (x : A × Bool) :
    IsPic (Sum.elim lab fun b => (x.1, b)) (Perm.sumCongr σ Equiv.boolNot) (Perm.sumCongr α Equiv.boolNot)
      ([Sum.inr x.2, Sum.inr (!x.2)] :: vs.map (List.map Sum.inl)) := by
  classical
  have hf : (vs.map (List.map (Sum.inl : D → D ⊕ Bool))).flatten = vs.flatten.map Sum.inl :=
    List.map_flatten.symm
  have hrun : ∀ (l : List D) (y z : D), Run σ y l z →
      Run (Perm.sumCongr σ Equiv.boolNot) (Sum.inl y) (l.map Sum.inl) (Sum.inl z) := by
    intro l
    induction l with
    | nil => intro y z h1; exact congrArg Sum.inl h1
    | cons a l ih =>
      intro y z h1
      exact ⟨congrArg Sum.inl (run_cons.1 h1).1, ih _ _ (run_cons.1 h1).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, h.sph.add_edge⟩
  · rintro (z | b)
    · exact congrArg Sum.inl (h.inv z)
    · cases b <;> rfl
  · rintro (z | b)
    · exact h.lab_inv z
    · rfl
  · rw [List.flatten_cons, hf, List.nodup_append']
    refine ⟨?_, h.nodup.map Sum.inl_injective, ?_⟩
    · cases x.2 <;> simp
    · intro z h1 h2
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 h2
      simp at h1
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine Or.inr ⟨Sum.inr x.2, rfl, rfl, ?_⟩
      cases x.2 <;> exact rfl
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      rcases h.cyc s hs with h1 | ⟨y, h1⟩
      · exact Or.inl (by rw [h1, List.map_nil])
      · exact Or.inr ⟨Sum.inl y, hrun s y y h1⟩
  · rintro (z | b) hz
    · rw [List.flatten_cons, hf, List.mem_append, not_or] at hz
      exact congrArg Sum.inl (h.dead z fun h1 => hz.2 (List.mem_map_of_mem h1))
    · rfl

end Pictures

/-! ### Words on spheres -/

section Fill

variable {A : Type u}

/-- The words of the list `ws` can be placed around the vertices of a graph on a sphere. -/
def Fill (ws : List (List (A × Bool))) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (lab : D → A × Bool) (σ α : Perm D) (vs : List (List D)),
    IsPic lab σ α vs ∧ vs.map (List.map lab) = ws

theorem fill_nil : Fill ([] : List (List (A × Bool))) :=
  ⟨Empty, inferInstance, fun z => z.elim, 1, 1, [],
    ⟨fun z => z.elim, fun z => z.elim, List.nodup_nil, fun _ hr => absurd hr List.not_mem_nil,
      fun z => z.elim, Sph.of_isEmpty _ _⟩, rfl⟩

theorem Fill.nil_cons {ws : List (List (A × Bool))} (h : Fill ws) : Fill ([] :: ws) := by
  obtain ⟨D, _, lab, σ, α, vs, h, rfl⟩ := h
  refine ⟨D, inferInstance, lab, σ, α, [] :: vs, h.reshape (by simp) ?_, rfl⟩
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact Or.inl rfl
  · exact h.cyc r hr

theorem Fill.of_nil_cons {ws : List (List (A × Bool))} (h : Fill ([] :: ws)) : Fill ws := by
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨r, rest, rfl, hr, rfl⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hr
  exact ⟨D, inferInstance, lab, σ, α, rest,
    h.reshape (by simp) fun r hr => h.cyc r (List.mem_cons_of_mem _ hr), rfl⟩

theorem Fill.rot {u v : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : Fill ((u ++ v) :: ws)) : Fill ((v ++ u) :: ws) := by
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨r, rest, rfl, hr, rfl⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨r₁, r₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hr
  refine ⟨D, inferInstance, lab, σ, α, (r₂ ++ r₁) :: rest, h.reshape ?_ ?_, ?_⟩
  · simp only [List.flatten_cons]
    exact List.Perm.append_right _ List.perm_append_comm
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (h.cyc _ List.mem_cons_self).rot
    · exact h.cyc r (List.mem_cons_of_mem _ hr)
  · rw [List.map_cons, List.map_append]

theorem exists_perm_map {β γ : Type*} (f : β → γ) {l₁ l₂ : List γ} (h : l₁.Perm l₂) :
    ∀ l : List β, l.map f = l₁ → ∃ l' : List β, l'.Perm l ∧ l'.map f = l₂ := by
  induction h with
  | nil => exact fun l hl => ⟨l, List.Perm.refl l, hl⟩
  | cons x _ ih =>
    intro l hl
    obtain ⟨a, t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨t', h1, h2⟩ := ih t ht
    exact ⟨a :: t', h1.cons a, by rw [List.map_cons, h2]⟩
  | swap x y l₀ =>
    intro l hl
    obtain ⟨a, t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨b, t', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 ht
    exact ⟨b :: a :: t', List.Perm.swap a b t', rfl⟩
  | trans _ _ ih₁ ih₂ =>
    intro l hl
    obtain ⟨l', h1, h2⟩ := ih₁ l hl
    obtain ⟨l'', h3, h4⟩ := ih₂ l' h2
    exact ⟨l'', h3.trans h1, h4⟩

theorem Fill.perm {ws ws' : List (List (A × Bool))} (h : Fill ws) (hp : ws.Perm ws') :
    Fill ws' := by
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨vs', h1, h2⟩ := exists_perm_map (List.map lab) hp vs hw
  exact ⟨D, inferInstance, lab, σ, α, vs',
    h.reshape h1.flatten fun r hr => h.cyc r (h1.mem_iff.1 hr), h2⟩

theorem Fill.split {u v : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : Fill ((u ++ v) :: ws)) (hu : u ≠ []) (hv : v ≠ []) : Fill (u :: v :: ws) := by
  classical
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨r, rest, rfl, hr, rfl⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨r₁, r₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hr
  rcases List.eq_nil_or_concat' r₁ with rfl | ⟨s₁, p, rfl⟩
  · exact (hu rfl).elim
  rcases List.eq_nil_or_concat' r₂ with rfl | ⟨s₂, q, rfl⟩
  · exact (hv rfl).elim
  exact ⟨D, inferInstance, lab, _, α, _, h.split, rfl⟩

theorem Fill.cancel {x : A × Bool} {t : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : Fill ((x :: bar x :: t) :: ws)) : Fill (t :: ws) := by
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨r, rest, rfl, hr, rfl⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨d, r', rfl, rfl, hr'⟩ := List.map_eq_cons_iff.1 hr
  obtain ⟨e, s, rfl, he, rfl⟩ := List.map_eq_cons_iff.1 hr'
  obtain ⟨σ', α', h1⟩ := h.cancel he
  exact ⟨D, inferInstance, lab, σ', α', s :: rest, h1, rfl⟩

theorem Fill.insert (x : A × Bool) {t : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : Fill (t :: ws)) : Fill ((x :: bar x :: t) :: ws) := by
  classical
  obtain ⟨D, _, lab, σ, α, vs, h, hw⟩ := h
  obtain ⟨r, rest, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hw
  have h1 := h.add_edge x
  have hlab : ∀ l : List D,
      (l.map Sum.inl).map (Sum.elim lab fun b => (x.1, b)) = l.map lab := fun l => by
    rw [List.map_map]
    rfl
  have hrest : (rest.map (List.map Sum.inl)).map (List.map (Sum.elim lab fun b => (x.1, b))) =
      rest.map (List.map lab) := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => hlab l
  rcases List.eq_nil_or_concat' r with rfl | ⟨s₂, q, rfl⟩
  · refine ⟨D ⊕ Bool, inferInstance, _, _, _,
      [Sum.inr x.2, Sum.inr (!x.2)] :: rest.map (List.map Sum.inl), h1.reshape (by simp) ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h1.cyc _ List.mem_cons_self
      · exact h1.cyc r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    · rw [List.map_cons, hrest]
      rfl
  · have h2 : IsPic (Sum.elim lab fun b => (x.1, b)) (Perm.sumCongr σ Equiv.boolNot)
        (Perm.sumCongr α Equiv.boolNot) (([Sum.inr x.2] ++ [Sum.inr (!x.2)]) ::
          (s₂.map Sum.inl ++ [Sum.inl q]) :: rest.map (List.map Sum.inl)) := by
      have h3 : (s₂ ++ [q]).map (Sum.inl : D → D ⊕ Bool) = s₂.map Sum.inl ++ [Sum.inl q] := by
        rw [List.map_append, List.map_cons, List.map_nil]
      rw [← h3]
      exact h1
    have h3 := h2.merge (h2.sph.merge_comp (fun z => z.isRight)
      (by rintro (z | b) <;> rfl) (by rintro (z | b) <;> rfl) (by simp))
    refine ⟨D ⊕ Bool, inferInstance, _, _, _, _, h3, ?_⟩
    rw [List.map_cons, hrest]
    congr 1
    simp only [List.map_append, hlab]
    rfl

theorem Fill.of_step {o o' : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : FreeGroup.Red.Step o o') : Fill (o :: ws) ↔ Fill (o' :: ws) := by
  cases h with
  | @not L₁ L₂ x b =>
    constructor
    · intro h1
      exact (Fill.cancel (x := (x, b)) (t := L₂ ++ L₁) h1.rot).rot
    · intro h1
      exact Fill.rot (u := (x, b) :: (x, !b) :: L₂) (Fill.insert (x, b) h1.rot)

theorem Fill.of_red {o o' : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : FreeGroup.Red o o') : Fill (o :: ws) ↔ Fill (o' :: ws) := by
  change Relation.ReflTransGen FreeGroup.Red.Step o o' at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ h2 ih => exact ih.trans (Fill.of_step h2)

/-- Only the element of the free group matters. -/
theorem Fill.congr {o o' : List (A × Bool)} {ws : List (List (A × Bool))}
    (h : FreeGroup.mk o = FreeGroup.mk o') (h1 : Fill (o :: ws)) : Fill (o' :: ws) := by
  obtain ⟨c, h2, h3⟩ := FreeGroup.Red.exact.1 h
  exact (Fill.of_red h3).2 ((Fill.of_red h2).1 h1)

theorem exists_mk_eq (g : FreeGroup A) : ∃ L, FreeGroup.mk L = g :=
  Quot.exists_rep g

/-- A conjugate of `ρ` can be inserted if `ρ⁻¹` is added as a new vertex. -/
theorem Fill.insert_conj {K ρ o o' : List (A × Bool)} {ws : List (List (A × Bool))}
    (hρ : ρ ≠ []) (ho : FreeGroup.mk o' =
      FreeGroup.mk K * FreeGroup.mk ρ * (FreeGroup.mk K)⁻¹ * FreeGroup.mk o)
    (h : Fill (o :: ws)) : Fill (o' :: FreeGroup.invRev ρ :: ws) := by
  have h1 : Fill (((K ++ ρ) ++ (FreeGroup.invRev ρ ++ (FreeGroup.invRev K ++ o))) :: ws) := by
    refine h.congr ?_
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have h2 : Fill ((FreeGroup.invRev ρ ++ ((FreeGroup.invRev K ++ o) ++ (K ++ ρ))) :: ws) := by
    have h3 := h1.rot
    rwa [List.append_assoc] at h3
  have hρ' : FreeGroup.invRev ρ ≠ [] := fun e => hρ (by
    rw [← FreeGroup.invRev_invRev (L₁ := ρ), e]
    rfl)
  have h3 := (h2.split hρ' (by simp [hρ])).perm (List.Perm.swap _ _ _)
  refine h3.rot.congr ?_
  rw [ho]
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  group

/-- The word of a cell, read forwards (`true`) or backwards (`false`). -/
def cellWord {C : Type*} (R : C → List (A × Bool)) (c : C × Bool) : List (A × Bool) :=
  if c.2 then R c.1 else FreeGroup.invRev (R c.1)

theorem cellWord_not {C : Type*} (R : C → List (A × Bool)) (c : C) (s : Bool) :
    cellWord R (c, !s) = FreeGroup.invRev (cellWord R (c, s)) := by
  cases s
  · simp [cellWord, FreeGroup.invRev_invRev]
  · simp [cellWord]

/-- The element `g` can be multiplied to the first word of a picture, if cells are added. -/
def Insertable {C : Type*} (R : C → List (A × Bool)) (g : FreeGroup A) : Prop :=
  ∀ (o : List (A × Bool)) (ws : List (List (A × Bool))),
    Fill (o :: ws) → ∃ rows : List (C × Bool), ∀ o' : List (A × Bool),
      FreeGroup.mk o' = g * FreeGroup.mk o → Fill (o' :: (rows.map (cellWord R) ++ ws))

/-- **Van Kampen's lemma.**  A word in the normal closure of the words `R c` bounds a picture whose other
vertices are copies of the words `R c` and their inverses. -/
theorem exists_fill {C : Type*} (R : C → List (A × Bool)) (hR : ∀ c, R c ≠ [])
    (o : List (A × Bool))
    (ho : FreeGroup.mk o ∈ Subgroup.normalClosure (Set.range fun c => FreeGroup.mk (R c))) :
    ∃ rows : List (C × Bool), Fill (o :: rows.map (cellWord R)) := by
  have hQ1 : Insertable R 1 := fun o ws h => ⟨[], fun o' ho' => h.congr (by rw [ho', one_mul])⟩
  have hQm : ∀ g g', Insertable R g → Insertable R g' → Insertable R (g * g') := by
    intro g g' hg hg' o ws h
    obtain ⟨rows', h1⟩ := hg' o ws h
    obtain ⟨o₁, ho₁⟩ := exists_mk_eq (g' * FreeGroup.mk o)
    obtain ⟨rows, h2⟩ := hg o₁ _ (h1 o₁ ho₁)
    refine ⟨rows ++ rows', fun o' ho' => ?_⟩
    have h3 := h2 o' (by rw [ho', ho₁, mul_assoc])
    rwa [← List.append_assoc, ← List.map_append] at h3
  have hQc : ∀ (c : C) (k : FreeGroup A), Insertable R (k * FreeGroup.mk (R c) * k⁻¹) ∧
      Insertable R (k * FreeGroup.mk (R c) * k⁻¹)⁻¹ := by
    intro c k
    obtain ⟨K, rfl⟩ := exists_mk_eq k
    constructor
    · intro o ws h
      exact ⟨[(c, false)], fun o' ho' => h.insert_conj (hR c) ho'⟩
    · intro o ws h
      refine ⟨[(c, true)], fun o' ho' => ?_⟩
      have h1 : FreeGroup.invRev (R c) ≠ [] := fun e => hR c (by
        rw [← FreeGroup.invRev_invRev (L₁ := R c), e]
        rfl)
      have h2 := h.insert_conj (K := K) (o' := o') h1 (by
        rw [ho', ← FreeGroup.inv_mk]
        group)
      rw [FreeGroup.invRev_invRev] at h2
      exact h2
  have key : ∀ g ∈ Subgroup.normalClosure (Set.range fun c => FreeGroup.mk (R c)),
      Insertable R g ∧ Insertable R g⁻¹ := by
    intro g hg
    have hg' : g ∈ Subgroup.closure
        (Group.conjugatesOfSet (Set.range fun c => FreeGroup.mk (R c))) := hg
    refine Subgroup.closure_induction
      (p := fun g _ => Insertable R g ∧ Insertable R g⁻¹) ?_ ?_ ?_ ?_ hg'
    · intro x hx
      obtain ⟨y, ⟨c, rfl⟩, hy⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨k, rfl⟩ := isConj_iff.1 hy
      exact hQc c k
    · exact ⟨hQ1, by rw [inv_one]; exact hQ1⟩
    · intro x y _ _ hx hy
      exact ⟨hQm x y hx.1 hy.1, by rw [mul_inv_rev]; exact hQm _ _ hy.2 hx.2⟩
    · intro x _ hx
      exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  obtain ⟨rows, h1⟩ := (key _ ho).1 [] [] fill_nil.nil_cons
  refine ⟨rows, ?_⟩
  have h2 := h1 o (by rw [← FreeGroup.one_eq_mk, mul_one])
  rwa [List.append_nil] at h2

end Fill

end FreeActionsGeometricDimension.FixedPrice
